module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Tan, Zhen Zhang, Qing-Long Zhou, "Metric
   Poissonian Pair Correlation Property Part 1: The Case \(n+\log n\)", arXiv:2610.22836 (v2),
   https://arxiv.org/abs/2610.22836. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import PaperLib.NumberTheory.ExponentialSum.VanDerCorput
import Papers.arxiv_2610_22836.SecondDerivative

/-!
# Uniform Third-Derivative Exponential Sum Bounds and Logarithmic Partial Sums

This module formalizes Subsection 3.3 ("The integer frequency sum", Lemma 3.3 and the initial
dyadic logarithmic partial-sum bound in the proof of Lemma 3.4) of Bo Tan, Zhen Zhang, and
Qing-Long Zhou, *Metric Poissonian Pair Correlation Property Part 1: The Case $n + \log n$*
(`arXiv:2610.22836v2`).

Combining Weyl--van der Corput differencing (`CircleMethod.norm_sum_Ioc_nat_sq_le_weylVanDerCorput`)
with `Papers.arxiv_2610_22836.norm_sum_stdExp_second_deriv_Ioo_le`, we prove:

1. **Uniform $C^3$ third-derivative bound**
   (`Papers.arxiv_2610_22836.norm_sum_stdExp_third_deriv_Ioo_le`,
   `Papers.arxiv_2610_22836.exists_norm_sum_stdExp_third_deriv_le`,
   `Papers.arxiv_2610_22836.exists_norm_sum_stdExp_third_derivWithin_le`): for any $C^3$ phase
   $q$ on $[u + 1, u + M]$ satisfying $\lambda \le |q'''(x)| \le A_0 \lambda$,
   $$\left|\sum_{m=1}^M e(q(u + m))\right| \ll_{A_0} M \lambda^{1/6} + M^{1/2} \lambda^{-1/6},$$
   uniformly in $u \in \mathbb{Z}$, $M \ge 1$, and $\lambda > 0$.
2. **Dyadic logarithmic partial-sum bound**
   (`Papers.arxiv_2610_22836.exists_norm_sum_Icc_exp_log_le`): for $1 \le J \le v < 2 J$ and
   $t > 0$, applying the third-derivative estimate to $q(x) = t \log x / (2 \pi)$ with $A_0 = 8$
   and $\lambda = t / (8 \pi J^3)$ yields
   $$\left|\sum_{j=J}^v \exp(i t \log j)\right| \ll J^{1/2} t^{1/6} + J t^{-1/6}.$$

## Main declarations

- `Papers.arxiv_2610_22836.norm_sum_stdExp_third_deriv_Ioo_le`: explicit-constant $C^3$
  third-derivative exponential sum bound on $(u + 1, u + M)$.
- `Papers.arxiv_2610_22836.exists_norm_sum_stdExp_third_deriv_le`: Lemma 3.3 with ambient
  `iteratedDeriv 3` bounds on $[u + 1, u + M]$.
- `Papers.arxiv_2610_22836.exists_norm_sum_stdExp_third_derivWithin_le`: Lemma 3.3 with intrinsic
  domain `iteratedDerivWithin 3` bounds on $[u + 1, u + M]$.
- `Papers.arxiv_2610_22836.exists_norm_sum_Icc_exp_log_le`: uniform bound for
  $\sum_{J \le j \le v} j^{i t}$ over initial segments of $[J, 2 J)$.

## Source correspondence

- Subsection 3.3, Lemma 3.3 (`\label{lem:third-derivative}`,
  lines 878--927): `Papers.arxiv_2610_22836.norm_sum_stdExp_third_deriv_Ioo_le`,
  `Papers.arxiv_2610_22836.exists_norm_sum_stdExp_third_deriv_le`,
  `Papers.arxiv_2610_22836.exists_norm_sum_stdExp_third_derivWithin_le`.
- Subsection 3.3, logarithmic partial-sum estimate in Lemma 3.4 (`\label{lem:frequency}`,
  lines 940--955): `Papers.arxiv_2610_22836.exists_norm_sum_Icc_exp_log_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22836

private lemma iteratedDeriv_two_eq_deriv_deriv (f : ℝ → ℝ) :
    iteratedDeriv 2 f = deriv (deriv f) := by
  ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]

/-! ### Uniform $C^3$ third-derivative bounds -/

section ThirdDerivative

private lemma sum_Ico_rpow_neg_half_le (Q : ℕ) :
    ∑ r ∈ Finset.Ico 1 Q, (r : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (Q : ℝ) ^ (1 / 2 : ℝ) := by
  suffices h : ∀ K : ℕ,
      ∑ r ∈ Finset.Ico 1 (K + 1), (r : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt K by
    rcases Nat.eq_zero_or_pos Q with rfl | hQ
    · simp
    · obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hQ
      exact (h K).trans ((mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ K))) zero_le_two).trans_eq
        (by rw [Real.sqrt_eq_rpow]))
  intro K; induction K with
  | zero => simp
  | succ k ih =>
    rw [show Finset.Ico 1 (k + 1 + 1) = insert (k + 1) (Finset.Ico 1 (k + 1)) by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hsqrt_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
    have hterm_eq : ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_neg hk1_pos.le, ← Real.sqrt_eq_rpow, inv_eq_one_div]
    have hstep : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
      rw [div_le_iff₀ hsqrt_pos]
      have hdiff_nn : 0 ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ k)))
      have hprod : (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) = 1 := by
        nlinarith [Real.sq_sqrt hk1_pos.le, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k),
          show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
      have hsum_le : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤
          2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by linarith [hdiff_nn]
      have hm := mul_le_mul_of_nonneg_right hsum_le hdiff_nn
      linarith
    linarith [hterm_eq]

private lemma diff_phase_contDiffOn_and_second_deriv_bounds {A₀ lam : ℝ} (u : ℤ) {M r : ℕ}
    {q : ℝ → ℝ} (hr1 : 1 ≤ r) (hrM : r < M)
    (hcd : ContDiffOn ℝ 3 q (Set.Icc ((u : ℝ) + 1) ((u : ℝ) + (M : ℝ))))
    (hd3 : ∀ x ∈ Set.Ioo ((u : ℝ) + 1) ((u : ℝ) + (M : ℝ)),
      lam ≤ |iteratedDeriv 3 q x| ∧ |iteratedDeriv 3 q x| ≤ A₀ * lam) :
    ContDiffOn ℝ 2 (fun x ↦ q (x + (r : ℝ)) - q x)
        (Set.Icc ((u : ℝ) + 1) ((u : ℝ) + ((M - r : ℕ) : ℝ))) ∧
      ∀ x ∈ Set.Ioo ((u : ℝ) + 1) ((u : ℝ) + ((M - r : ℕ) : ℝ)),
        (r : ℝ) * lam ≤ |iteratedDeriv 2 (fun z ↦ q (z + (r : ℝ)) - q z) x| ∧
          |iteratedDeriv 2 (fun z ↦ q (z + (r : ℝ)) - q z) x| ≤ A₀ * ((r : ℝ) * lam) := by
  have hcd2 : ContDiffOn ℝ 2 q (Set.Icc ((u : ℝ) + 1) ((u : ℝ) + (M : ℝ))) :=
    hcd.of_le (by norm_num)
  have hMr_add : ((M - r : ℕ) : ℝ) + (r : ℝ) = (M : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hrM.le
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hcd_diff : ContDiffOn ℝ 2 (fun x ↦ q (x + (r : ℝ)) - q x)
      (Set.Icc ((u : ℝ) + 1) ((u : ℝ) + ((M - r : ℕ) : ℝ))) := by
    refine (hcd2.comp (f := fun x : ℝ ↦ x + (r : ℝ)) (by fun_prop) fun x hx ↦ ?_).sub
      (hcd2.mono (Set.Icc_subset_Icc le_rfl (by linarith [hr_pos])))
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨hcd_diff, fun x hx ↦ ?_⟩
  have hsub_Ioo : Set.Icc x (x + (r : ℝ)) ⊆ Set.Ioo ((u : ℝ) + 1) ((u : ℝ) + (M : ℝ)) :=
    fun y hy ↦ ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  have hx_in := hsub_Ioo ⟨le_rfl, by linarith⟩
  have hxr_in := hsub_Ioo ⟨by linarith, le_rfl⟩
  have hq2_x : ContDiffAt ℝ 2 q x :=
    (hcd.contDiffAt (Icc_mem_nhds hx_in.1 hx_in.2)).of_le (by norm_num)
  have hq2_shift : ContDiffAt ℝ 2 (fun z ↦ q (z + (r : ℝ))) x :=
    ((hcd.contDiffAt (Icc_mem_nhds hxr_in.1 hxr_in.2)).of_le (by norm_num)).comp x (by fun_prop)
  have hiter_sub : iteratedDeriv 2 (fun z ↦ q (z + (r : ℝ)) - q z) x =
      iteratedDeriv 2 q (x + (r : ℝ)) - iteratedDeriv 2 q x := by
    rw [iteratedDeriv_fun_sub hq2_shift hq2_x, iteratedDeriv_comp_add_const]
  have hcd1_q2 : ∀ y ∈ Set.Icc x (x + (r : ℝ)), ContDiffAt ℝ 1 (iteratedDeriv 2 q) y :=
    fun y hy ↦ by
      rw [iteratedDeriv_two_eq_deriv_deriv]
      have hy3 : ContDiffAt ℝ 3 q y := hcd.contDiffAt (Icc_mem_nhds (hsub_Ioo hy).1 (hsub_Ioo hy).2)
      exact ContDiffAt.derivWithin (m := (1 : ℕ))
        (ContDiffAt.derivWithin (m := (2 : ℕ)) hy3 (by norm_num)) (by norm_num)
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (iteratedDeriv 2 q)
    (by linarith : x < x + (r : ℝ))
    (fun y hy ↦ (hcd1_q2 y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦
      ((hcd1_q2 y ⟨hy.1.le, hy.2.le⟩).differentiableAt one_ne_zero).differentiableWithinAt)
  have hmvt : iteratedDeriv 2 q (x + (r : ℝ)) - iteratedDeriv 2 q x =
      (r : ℝ) * iteratedDeriv 3 q c := by
    rw [← iteratedDeriv_succ, show x + (r : ℝ) - x = (r : ℝ) by ring,
      eq_div_iff hr_pos.ne'] at hslope
    linarith
  rw [hiter_sub, hmvt, abs_mul, abs_of_pos hr_pos]
  obtain ⟨hlo, hhi⟩ := hd3 c (hsub_Ioo ⟨hc.1.le, hc.2.le⟩)
  exact ⟨mul_le_mul_of_nonneg_left hlo hr_pos.le,
    (mul_le_mul_of_nonneg_left hhi hr_pos.le).trans_eq (by ring)⟩

private lemma norm_sum_Ioc_zero_stdExp_sq_le_weyl_step {A₀ lam : ℝ} (hA₀ : 1 ≤ A₀) (u : ℤ)
    {M Q : ℕ} (hQ_ge1 : 1 ≤ Q) (hQM : Q < M) (hlam : 0 < lam) {q : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 3 q (Set.Icc ((u : ℝ) + 1) ((u : ℝ) + (M : ℝ))))
    (hd3 : ∀ x ∈ Set.Ioo ((u : ℝ) + 1) ((u : ℝ) + (M : ℝ)),
      lam ≤ |iteratedDeriv 3 q x| ∧ |iteratedDeriv 3 q x| ≤ A₀ * lam) :
    ‖∑ m ∈ Finset.Ioc 0 M, CircleMethod.stdExp (q ((u : ℝ) + (m : ℝ)))‖ ^ 2 ≤
      2 * (M : ℝ) ^ 2 / Q +
        4 * (9 * A₀ + 32) * (M : ℝ) ^ 2 * lam ^ (1 / 2 : ℝ) * (Q : ℝ) ^ (1 / 2 : ℝ) +
        8 * (9 * A₀ + 32) * (M : ℝ) * lam ^ (-(1 / 2 : ℝ)) * (Q : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ_ge1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hIcc_eq : ∀ K : ℕ, Finset.Icc 1 K = Finset.Ioc 0 K := fun K ↦ by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  set ξ : ℕ → ℂ := fun m ↦ CircleMethod.stdExp (q ((u : ℝ) + (m : ℝ)))
  have hvdc := CircleMethod.norm_sum_Ioc_nat_sq_le_weylVanDerCorput (M₁ := 0) (M₂ := M)
    (H := Q) (ξ := ξ) hQ_ge1
  have hdiag : ∑ m ∈ Finset.Ioc 0 M, ‖ξ m‖ ^ 2 = (M : ℝ) := by simp [ξ, Nat.card_Ioc]
  have hMQ_ratio : (((M - 0 : ℕ) + Q : ℝ) / Q) ≤ 2 * (M : ℝ) / Q := by
    rw [Nat.sub_zero]; refine div_le_div_of_nonneg_right ?_ hQ_pos.le
    linarith [show (Q : ℝ) ≤ M by exact_mod_cast hQM.le]
  set C₂ : ℝ := 9 * A₀ + 32
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; linarith
  have hinner : ∀ r ∈ Finset.Ico 1 Q,
      (1 - (r : ℝ) / Q) * (∑ m ∈ Finset.Ioc 0 (M - r), ξ (m + r) * star (ξ m)).re ≤
        C₂ * ((M : ℝ) * lam ^ (1 / 2 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ) +
          lam ^ (-(1 / 2 : ℝ)) * (r : ℝ) ^ (-(1 / 2 : ℝ))) := fun r hr ↦ by
    rw [Finset.mem_Ico] at hr
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr.1
    have hrM : r < M := lt_trans hr.2 hQM
    have hMr1 : 1 ≤ M - r := by omega
    have hw_nn : 0 ≤ 1 - (r : ℝ) / Q :=
      sub_nonneg.mpr ((div_le_one hQ_pos).mpr (by exact_mod_cast hr.2.le))
    have hw_le1 : 1 - (r : ℝ) / Q ≤ 1 := sub_le_self _ (by positivity)
    have hsum_id : ∑ m ∈ Finset.Ioc 0 (M - r), ξ (m + r) * star (ξ m) =
        ∑ m ∈ Finset.Icc 1 (M - r),
          CircleMethod.stdExp (q ((u : ℝ) + (m : ℝ) + (r : ℝ)) - q ((u : ℝ) + (m : ℝ))) := by
      rw [hIcc_eq (M - r)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      change CircleMethod.stdExp (q ((u : ℝ) + ((m + r : ℕ) : ℝ))) *
        star (CircleMethod.stdExp (q ((u : ℝ) + (m : ℝ)))) = _
      rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add, Nat.cast_add, ← add_assoc,
        sub_eq_add_neg]
    obtain ⟨hcd_r, hd2_r⟩ := diff_phase_contDiffOn_and_second_deriv_bounds u hr.1 hrM hcd hd3
    have hSr := norm_sum_stdExp_second_deriv_Ioo_le hA₀ u hMr1 (mul_pos hr_pos hlam) hcd_r hd2_r
    have hMr_le : ((M - r : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.sub_le M r
    have hle1 : (1 - (r : ℝ) / Q) * (∑ m ∈ Finset.Ioc 0 (M - r), ξ (m + r) * star (ξ m)).re ≤
        ‖∑ m ∈ Finset.Icc 1 (M - r),
          CircleMethod.stdExp (q ((u : ℝ) + (m : ℝ) + (r : ℝ)) - q ((u : ℝ) + (m : ℝ)))‖ := by
      rw [← hsum_id]
      exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hw_nn).trans
        ((mul_le_mul_of_nonneg_right hw_le1 (norm_nonneg _)).trans_eq (one_mul _))
    refine (hle1.trans hSr).trans ?_
    rw [Real.mul_rpow hr_pos.le hlam.le, Real.mul_rpow hr_pos.le hlam.le]
    calc C₂ * (((M - r : ℕ) : ℝ) * ((r : ℝ) ^ (1 / 2 : ℝ) * lam ^ (1 / 2 : ℝ)) +
            (r : ℝ) ^ (-(1 / 2 : ℝ)) * lam ^ (-(1 / 2 : ℝ)))
        ≤ C₂ * ((M : ℝ) * ((r : ℝ) ^ (1 / 2 : ℝ) * lam ^ (1 / 2 : ℝ)) +
            (r : ℝ) ^ (-(1 / 2 : ℝ)) * lam ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = _ := by ring
  have hsum_pos_half : ∑ r ∈ Finset.Ico 1 Q, (r : ℝ) ^ (1 / 2 : ℝ) ≤
      (Q : ℝ) * (Q : ℝ) ^ (1 / 2 : ℝ) :=
    calc ∑ r ∈ Finset.Ico 1 Q, (r : ℝ) ^ (1 / 2 : ℝ)
        ≤ ∑ _r ∈ Finset.Ico 1 Q, (Q : ℝ) ^ (1 / 2 : ℝ) := Finset.sum_le_sum fun r hr ↦
          Real.rpow_le_rpow (Nat.cast_nonneg r)
            (by rw [Finset.mem_Ico] at hr; exact_mod_cast hr.2.le) (by norm_num)
      _ = ((Finset.Ico 1 Q).card : ℝ) * (Q : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q : ℝ) * (Q : ℝ) ^ (1 / 2 : ℝ) := by
          gcongr; rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le Q 1
  have hsum_inner : ∑ r ∈ Finset.Ico 1 Q,
        (1 - (r : ℝ) / Q) * (∑ m ∈ Finset.Ioc 0 (M - r), ξ (m + r) * star (ξ m)).re ≤
      C₂ * ((M : ℝ) * lam ^ (1 / 2 : ℝ) * ((Q : ℝ) * (Q : ℝ) ^ (1 / 2 : ℝ)) +
        lam ^ (-(1 / 2 : ℝ)) * (2 * (Q : ℝ) ^ (1 / 2 : ℝ))) := by
    calc _ ≤ ∑ r ∈ Finset.Ico 1 Q,
              C₂ * ((M : ℝ) * lam ^ (1 / 2 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ) +
                lam ^ (-(1 / 2 : ℝ)) * (r : ℝ) ^ (-(1 / 2 : ℝ))) :=
            Finset.sum_le_sum hinner
      _ = C₂ * ((M : ℝ) * lam ^ (1 / 2 : ℝ) * (∑ r ∈ Finset.Ico 1 Q, (r : ℝ) ^ (1 / 2 : ℝ)) +
            lam ^ (-(1 / 2 : ℝ)) * (∑ r ∈ Finset.Ico 1 Q, (r : ℝ) ^ (-(1 / 2 : ℝ)))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := by gcongr; exact sum_Ico_rpow_neg_half_le Q
  have h2MQ_ratio : 2 * ((M - 0 : ℕ) + Q : ℝ) / Q ≤ 4 * (M : ℝ) / Q := by
    rw [show 2 * ((M - 0 : ℕ) + Q : ℝ) / Q = 2 * (((M - 0 : ℕ) + Q : ℝ) / Q) by ring,
      show 4 * (M : ℝ) / Q = 2 * (2 * (M : ℝ) / Q) by ring]
    exact mul_le_mul_of_nonneg_left hMQ_ratio zero_le_two
  have hstep1 : ‖∑ m ∈ Finset.Ioc 0 M, ξ m‖ ^ 2 ≤
      (2 * (M : ℝ) / Q) * (M : ℝ) +
        (4 * (M : ℝ) / Q) *
          (C₂ * ((M : ℝ) * lam ^ (1 / 2 : ℝ) * ((Q : ℝ) * (Q : ℝ) ^ (1 / 2 : ℝ)) +
            lam ^ (-(1 / 2 : ℝ)) * (2 * (Q : ℝ) ^ (1 / 2 : ℝ)))) := by
    rw [hdiag] at hvdc
    refine hvdc.trans (add_le_add (mul_le_mul_of_nonneg_right hMQ_ratio hM_pos.le) ?_)
    have hsum_nn : 0 ≤ C₂ * ((M : ℝ) * lam ^ (1 / 2 : ℝ) * ((Q : ℝ) * (Q : ℝ) ^ (1 / 2 : ℝ)) +
        lam ^ (-(1 / 2 : ℝ)) * (2 * (Q : ℝ) ^ (1 / 2 : ℝ))) := by positivity
    exact (mul_le_mul_of_nonneg_left hsum_inner (by positivity)).trans
      (mul_le_mul_of_nonneg_right h2MQ_ratio hsum_nn)
  refine hstep1.trans_eq ?_
  have hQ_div : (Q : ℝ) ^ (1 / 2 : ℝ) / Q = (Q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    conv_lhs => rhs; rw [← Real.rpow_one (Q : ℝ)]
    rw [← Real.rpow_sub hQ_pos]; norm_num
  rw [show (2 * (M : ℝ) / Q) * (M : ℝ) +
      (4 * (M : ℝ) / Q) *
        (C₂ * ((M : ℝ) * lam ^ (1 / 2 : ℝ) * ((Q : ℝ) * (Q : ℝ) ^ (1 / 2 : ℝ)) +
          lam ^ (-(1 / 2 : ℝ)) * (2 * (Q : ℝ) ^ (1 / 2 : ℝ)))) =
    2 * (M : ℝ) ^ 2 / Q +
      4 * C₂ * (M : ℝ) ^ 2 * lam ^ (1 / 2 : ℝ) * ((Q : ℝ) / Q) * (Q : ℝ) ^ (1 / 2 : ℝ) +
      8 * C₂ * (M : ℝ) * lam ^ (-(1 / 2 : ℝ)) * ((Q : ℝ) ^ (1 / 2 : ℝ) / Q) by ring,
    div_self hQ_pos.ne', mul_one, hQ_div]

/-- **Uniform $C^3$ third-derivative exponential sum bound on $(u + 1, u + M)$**: if $A_0 \ge 1$,
$u \in \mathbb{Z}$, $M \ge 1$, $\lambda > 0$, and $q : \mathbb{R} \to \mathbb{R}$ is $C^3$ on
$[u + 1, u + M]$ with $\lambda \le |q'''(x)| \le A_0 \lambda$ for all $x \in (u + 1, u + M)$, then
$$\left|\sum_{m=1}^M e(q(u + m))\right| \le
(12 A_0 + 24)\bigl(M \lambda^{1/6} + M^{1/2} \lambda^{-1/6}\bigr).$$ -/
theorem norm_sum_stdExp_third_deriv_Ioo_le {A₀ : ℝ} (hA₀ : 1 ≤ A₀) (u : ℤ) {M : ℕ}
    (hM : 1 ≤ M) {lam : ℝ} (hlam : 0 < lam) {q : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 3 q (Set.Icc ((u : ℝ) + 1) ((u : ℝ) + (M : ℝ))))
    (hd3 : ∀ x ∈ Set.Ioo ((u : ℝ) + 1) ((u : ℝ) + (M : ℝ)),
      lam ≤ |iteratedDeriv 3 q x| ∧ |iteratedDeriv 3 q x| ≤ A₀ * lam) :
    ‖∑ m ∈ Finset.Icc 1 M, CircleMethod.stdExp (q ((u : ℝ) + (m : ℝ)))‖ ≤
      (12 * A₀ + 24) *
        ((M : ℝ) * lam ^ (1 / 6 : ℝ) + (M : ℝ) ^ (1 / 2 : ℝ) * lam ^ (-(1 / 6 : ℝ))) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set B : ℝ := (M : ℝ) * lam ^ (1 / 6 : ℝ) + (M : ℝ) ^ (1 / 2 : ℝ) * lam ^ (-(1 / 6 : ℝ))
  have hB_pos : 0 < B := by positivity
  have htriv : ‖∑ m ∈ Finset.Icc 1 M, CircleMethod.stdExp (q ((u : ℝ) + (m : ℝ)))‖ ≤ M := by
    calc ‖∑ m ∈ Finset.Icc 1 M, CircleMethod.stdExp (q ((u : ℝ) + (m : ℝ)))‖
        ≤ ((Finset.Icc 1 M).card : ℝ) := (norm_sum_le _ _).trans_eq (by simp)
      _ = M := by rw [Nat.card_Icc]; exact_mod_cast (show M + 1 - 1 = M by omega)
  by_cases hlam1 : 1 ≤ lam
  · have hM_le_B : (M : ℝ) ≤ B := by
      have : (M : ℝ) ≤ (M : ℝ) * lam ^ (1 / 6 : ℝ) :=
        le_mul_of_one_le_right hM_pos.le (Real.one_le_rpow hlam1 (by norm_num))
      dsimp [B]
      linarith [show (0 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) * lam ^ (-(1 / 6 : ℝ)) by positivity]
    exact htriv.trans (hM_le_B.trans (by nlinarith))
  push Not at hlam1
  by_cases hlam_small : lam * (M : ℝ) ^ 3 ≤ 1
  · have hprod_le : (M : ℝ) ^ (1 / 2 : ℝ) * lam ^ (1 / 6 : ℝ) ≤ 1 := by
      have hM3 : (M : ℝ) ^ (3 : ℝ) = (M : ℝ) ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h1 : ((M : ℝ) ^ (3 : ℝ) * lam) ^ (1 / 6 : ℝ) ≤ 1 :=
        Real.rpow_le_one (by positivity) (by rw [hM3]; linarith) (by norm_num)
      rwa [Real.mul_rpow (by positivity) hlam.le, ← Real.rpow_mul hM_pos.le,
        show (3 : ℝ) * (1 / 6 : ℝ) = 1 / 2 by norm_num] at h1
    have hM_le_term2 : (M : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) * lam ^ (-(1 / 6 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right hprod_le
        (by positivity : 0 ≤ (M : ℝ) ^ (1 / 2 : ℝ) * lam ^ (-(1 / 6 : ℝ)))
      have hlhs : ((M : ℝ) ^ (1 / 2 : ℝ) * lam ^ (1 / 6 : ℝ)) *
          ((M : ℝ) ^ (1 / 2 : ℝ) * lam ^ (-(1 / 6 : ℝ))) = (M : ℝ) := by
        rw [show ((M : ℝ) ^ (1 / 2 : ℝ) * lam ^ (1 / 6 : ℝ)) *
            ((M : ℝ) ^ (1 / 2 : ℝ) * lam ^ (-(1 / 6 : ℝ))) =
          ((M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ)) *
            (lam ^ (1 / 6 : ℝ) * lam ^ (-(1 / 6 : ℝ))) by ring,
          ← Real.rpow_add hM_pos, ← Real.rpow_add hlam]
        norm_num
      linarith
    have hM_le_B : (M : ℝ) ≤ B := by
      dsimp [B]; linarith [show (0 : ℝ) ≤ (M : ℝ) * lam ^ (1 / 6 : ℝ) by positivity]
    exact htriv.trans (hM_le_B.trans (by nlinarith))
  push Not at hlam_small
  set L : ℝ := lam ^ (-(1 / 3 : ℝ))
  have hL_pos : 0 < L := by positivity
  have hL_gt_one : 1 < L := by
    dsimp [L]; rw [Real.rpow_neg hlam.le]
    exact one_lt_inv₀ (Real.rpow_pos_of_pos hlam _) |>.mpr
      (Real.rpow_lt_one hlam.le hlam1 (by norm_num))
  have hL_lt_M : L < (M : ℝ) := by
    have hinv_lt : lam⁻¹ < (M : ℝ) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact (inv_lt_iff_one_lt_mul₀ hlam).mpr (by linarith)
    calc L = (lam⁻¹) ^ (1 / 3 : ℝ) := by
          dsimp [L]; rw [Real.rpow_neg hlam.le, Real.inv_rpow hlam.le]
      _ < ((M : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_lt_rpow (by positivity) hinv_lt (by norm_num)
      _ = (M : ℝ) := by rw [← Real.rpow_mul hM_pos.le]; norm_num
  set Q : ℕ := ⌊L⌋₊
  have hQ_ge1 : 1 ≤ Q := Nat.le_floor (by exact_mod_cast hL_gt_one.le)
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ_ge1
  have hQ_le_L : (Q : ℝ) ≤ L := Nat.floor_le hL_pos.le
  have hQM : Q < M := Nat.cast_lt.mp (hQ_le_L.trans_lt hL_lt_M)
  have hL_lt_2Q : L < 2 * (Q : ℝ) := by
    linarith [Nat.lt_floor_add_one L, Nat.one_le_cast (α := ℝ) |>.mpr hQ_ge1]
  rw [show Finset.Icc 1 M = Finset.Ioc 0 M by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega]
  set C₂ : ℝ := 9 * A₀ + 32
  have hvdc2 := norm_sum_Ioc_zero_stdExp_sq_le_weyl_step hA₀ u hQ_ge1 hQM hlam hcd hd3
  have ht1 : 2 * (M : ℝ) ^ 2 / Q ≤ 4 * (M : ℝ) ^ 2 * lam ^ (1 / 3 : ℝ) := by
    have h1 : 1 / (Q : ℝ) ≤ 2 * lam ^ (1 / 3 : ℝ) := by
      rw [div_le_iff₀ hQ_pos]
      have hL_inv : L * lam ^ (1 / 3 : ℝ) = 1 := by dsimp [L]; rw [← Real.rpow_add hlam]; norm_num
      nlinarith [Real.rpow_pos_of_pos hlam (1 / 3 : ℝ)]
    calc 2 * (M : ℝ) ^ 2 / Q = 2 * (M : ℝ) ^ 2 * (1 / (Q : ℝ)) := by ring
      _ ≤ 2 * (M : ℝ) ^ 2 * (2 * lam ^ (1 / 3 : ℝ)) := by gcongr
      _ = 4 * (M : ℝ) ^ 2 * lam ^ (1 / 3 : ℝ) := by ring
  have ht2 : lam ^ (1 / 2 : ℝ) * (Q : ℝ) ^ (1 / 2 : ℝ) ≤ lam ^ (1 / 3 : ℝ) := by
    have hQ_half : (Q : ℝ) ^ (1 / 2 : ℝ) ≤ lam ^ (-(1 / 6 : ℝ)) :=
      (Real.rpow_le_rpow hQ_pos.le hQ_le_L (by norm_num)).trans_eq
        (by dsimp [L]; rw [← Real.rpow_mul hlam.le]; norm_num)
    exact (mul_le_mul_of_nonneg_left hQ_half (by positivity)).trans_eq
      (by rw [← Real.rpow_add hlam]; norm_num)
  have ht3 : lam ^ (-(1 / 2 : ℝ)) * (Q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * lam ^ (-(1 / 3 : ℝ)) := by
    have hQ_neg_half : (Q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * lam ^ (1 / 6 : ℝ) := by
      calc (Q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (L / 2) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * lam ^ (1 / 6 : ℝ) := by
            rw [div_eq_mul_inv, Real.mul_rpow hL_pos.le (by norm_num),
              Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
            dsimp [L]; rw [← Real.rpow_mul hlam.le]; norm_num
        _ ≤ 2 * lam ^ (1 / 6 : ℝ) := by
            have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
              conv_rhs => rw [← Real.rpow_one 2]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            gcongr
    exact (mul_le_mul_of_nonneg_left hQ_neg_half (by positivity)).trans_eq
      (by rw [← mul_assoc, mul_comm (lam ^ (-(1 / 2 : ℝ))) 2, mul_assoc, ← Real.rpow_add hlam]
          norm_num)
  have hsq_sum_le : ‖∑ m ∈ Finset.Ioc 0 M, CircleMethod.stdExp (q ((u : ℝ) + (m : ℝ)))‖ ^ 2 ≤
      ((12 * A₀ + 24) * B) ^ 2 := by
    have h1 : ‖∑ m ∈ Finset.Ioc 0 M, CircleMethod.stdExp (q ((u : ℝ) + (m : ℝ)))‖ ^ 2 ≤
        16 * C₂ * ((M : ℝ) ^ 2 * lam ^ (1 / 3 : ℝ) + (M : ℝ) * lam ^ (-(1 / 3 : ℝ))) := by
      have hm2 := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ 4 * C₂ * (M : ℝ) ^ 2 by positivity)
      have hm3 := mul_le_mul_of_nonneg_left ht3 (show 0 ≤ 8 * C₂ * (M : ℝ) by positivity)
      have hC₂_ge1 : 1 ≤ C₂ := by dsimp [C₂]; linarith
      dsimp [C₂] at hm2 hm3 ⊢
      nlinarith [show (0 : ℝ) ≤ (M : ℝ) ^ 2 * lam ^ (1 / 3 : ℝ) by positivity,
        show (0 : ℝ) ≤ (M : ℝ) * lam ^ (-(1 / 3 : ℝ)) by positivity]
    have hB_sq : (M : ℝ) ^ 2 * lam ^ (1 / 3 : ℝ) + (M : ℝ) * lam ^ (-(1 / 3 : ℝ)) ≤ B ^ 2 := by
      have hsq1 : ((M : ℝ) * lam ^ (1 / 6 : ℝ)) ^ 2 = (M : ℝ) ^ 2 * lam ^ (1 / 3 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (lam ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul hlam.le]
        norm_num
      have hsq2 : ((M : ℝ) ^ (1 / 2 : ℝ) * lam ^ (-(1 / 6 : ℝ))) ^ 2 =
          (M : ℝ) * lam ^ (-(1 / 3 : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hM_pos.le,
          ← Real.rpow_natCast (lam ^ (-(1 / 6 : ℝ))) 2, ← Real.rpow_mul hlam.le]
        norm_num
      have hcross : 0 ≤ 2 * ((M : ℝ) * lam ^ (1 / 6 : ℝ)) *
          ((M : ℝ) ^ (1 / 2 : ℝ) * lam ^ (-(1 / 6 : ℝ))) := by positivity
      dsimp [B]
      linarith [show ((M : ℝ) * lam ^ (1 / 6 : ℝ) +
          (M : ℝ) ^ (1 / 2 : ℝ) * lam ^ (-(1 / 6 : ℝ))) ^ 2 =
        ((M : ℝ) * lam ^ (1 / 6 : ℝ)) ^ 2 +
          ((M : ℝ) ^ (1 / 2 : ℝ) * lam ^ (-(1 / 6 : ℝ))) ^ 2 +
          2 * ((M : ℝ) * lam ^ (1 / 6 : ℝ)) *
            ((M : ℝ) ^ (1 / 2 : ℝ) * lam ^ (-(1 / 6 : ℝ))) by ring]
    have hconst_sq : 16 * C₂ ≤ (12 * A₀ + 24) ^ 2 := by dsimp [C₂]; nlinarith
    calc ‖∑ m ∈ Finset.Ioc 0 M, CircleMethod.stdExp (q ((u : ℝ) + (m : ℝ)))‖ ^ 2
        ≤ 16 * C₂ * B ^ 2 := h1.trans (mul_le_mul_of_nonneg_left hB_sq (by dsimp [C₂]; positivity))
      _ ≤ (12 * A₀ + 24) ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_right hconst_sq (sq_nonneg B)
      _ = ((12 * A₀ + 24) * B) ^ 2 := (mul_pow _ _ 2).symm
  exact le_of_sq_le_sq hsq_sum_le (by positivity)

/-- **Uniform $C^3$ third-derivative exponential sum bound (ambient derivative form)**: for every
$A_0 \ge 1$, there exists a constant $C > 0$ such that for all $u \in \mathbb{Z}$, $M \ge 1$,
$\lambda > 0$, and $q : \mathbb{R} \to \mathbb{R}$ that is $C^3$ on $[u + 1, u + M]$ with
$\lambda \le |q'''(x)| \le A_0 \lambda$ for all $x \in [u + 1, u + M]$,
$$\left|\sum_{m=1}^M e(q(u + m))\right| \le
C\bigl(M \lambda^{1/6} + M^{1/2} \lambda^{-1/6}\bigr).$$ -/
theorem exists_norm_sum_stdExp_third_deriv_le (A₀ : ℝ) (hA₀ : 1 ≤ A₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℤ) (M : ℕ), 1 ≤ M → ∀ (lam : ℝ), 0 < lam →
      ∀ (q : ℝ → ℝ), ContDiffOn ℝ 3 q (Set.Icc ((u : ℝ) + 1) ((u : ℝ) + (M : ℝ))) →
        (∀ x ∈ Set.Icc ((u : ℝ) + 1) ((u : ℝ) + (M : ℝ)),
          lam ≤ |iteratedDeriv 3 q x| ∧ |iteratedDeriv 3 q x| ≤ A₀ * lam) →
        ‖∑ m ∈ Finset.Icc 1 M, CircleMethod.stdExp (q ((u : ℝ) + (m : ℝ)))‖ ≤
          C * ((M : ℝ) * lam ^ (1 / 6 : ℝ) + (M : ℝ) ^ (1 / 2 : ℝ) * lam ^ (-(1 / 6 : ℝ))) :=
  ⟨12 * A₀ + 24, by linarith, fun u _ hM _ hlam _ hcd hd3 ↦
    norm_sum_stdExp_third_deriv_Ioo_le hA₀ u hM hlam hcd fun x hx ↦ hd3 x ⟨hx.1.le, hx.2.le⟩⟩

/-- **Uniform $C^3$ third-derivative exponential sum bound (intrinsic domain-derivative form)**:
for every $A_0 \ge 1$, there exists a constant $C > 0$ such that for all $u \in \mathbb{Z}$,
$M \ge 1$, $\lambda > 0$, and $q : \mathbb{R} \to \mathbb{R}$ that is $C^3$ on $[u + 1, u + M]$
whose third derivative within $[u + 1, u + M]$ satisfies $\lambda \le |q'''(x)| \le A_0 \lambda$
for all $x \in [u + 1, u + M]$,
$$\left|\sum_{m=1}^M e(q(u + m))\right| \le
C\bigl(M \lambda^{1/6} + M^{1/2} \lambda^{-1/6}\bigr).$$ -/
theorem exists_norm_sum_stdExp_third_derivWithin_le (A₀ : ℝ) (hA₀ : 1 ≤ A₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℤ) (M : ℕ), 1 ≤ M → ∀ (lam : ℝ), 0 < lam →
      ∀ (q : ℝ → ℝ), ContDiffOn ℝ 3 q (Set.Icc ((u : ℝ) + 1) ((u : ℝ) + (M : ℝ))) →
        (∀ x ∈ Set.Icc ((u : ℝ) + 1) ((u : ℝ) + (M : ℝ)),
          lam ≤ |iteratedDerivWithin 3 q (Set.Icc ((u : ℝ) + 1) ((u : ℝ) + (M : ℝ))) x| ∧
            |iteratedDerivWithin 3 q (Set.Icc ((u : ℝ) + 1) ((u : ℝ) + (M : ℝ))) x| ≤
              A₀ * lam) →
        ‖∑ m ∈ Finset.Icc 1 M, CircleMethod.stdExp (q ((u : ℝ) + (m : ℝ)))‖ ≤
          C * ((M : ℝ) * lam ^ (1 / 6 : ℝ) + (M : ℝ) ^ (1 / 2 : ℝ) * lam ^ (-(1 / 6 : ℝ))) := by
  refine ⟨12 * A₀ + 24, by linarith, fun u M hM lam hlam q hcd hd3 ↦
    norm_sum_stdExp_third_deriv_Ioo_le hA₀ u hM hlam hcd fun x hx ↦ ?_⟩
  have hmem : x ∈ Set.Icc ((u : ℝ) + 1) ((u : ℝ) + (M : ℝ)) := ⟨hx.1.le, hx.2.le⟩
  have heq : iteratedDerivWithin 3 q (Set.Icc ((u : ℝ) + 1) ((u : ℝ) + (M : ℝ))) x =
      iteratedDeriv 3 q x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (lt_trans hx.1 hx.2))
      (hcd.contDiffAt (Icc_mem_nhds hx.1 hx.2)) hmem
  simpa only [heq] using hd3 x hmem

end ThirdDerivative

/-! ### Dyadic logarithmic partial-sum bound -/

section LogarithmicPartialSum

private lemma iteratedDeriv_three_log {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 3 Real.log x = 2 / x ^ 3 := by
  have hd2 : ∀ {y : ℝ}, 0 < y → iteratedDeriv 2 Real.log y = (-1 : ℝ) * y ^ (-2 : ℤ) :=
    fun {y} hy ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hev : deriv Real.log =ᶠ[nhds y] fun z : ℝ ↦ z⁻¹ := by
        filter_upwards [isOpen_Ioi.mem_nhds hy] with z _
        exact Real.deriv_log z
      rw [hev.deriv_eq, deriv_inv, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
      ring
  rw [iteratedDeriv_succ]
  have hev2 : iteratedDeriv 2 Real.log =ᶠ[nhds x] fun y : ℝ ↦ (-1 : ℝ) * y ^ (-2 : ℤ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact hd2 hy
  rw [hev2.deriv_eq, ((hasDerivAt_zpow (-2 : ℤ) x (Or.inl hx.ne')).const_mul (-1 : ℝ)).deriv,
    show (-2 : ℤ) - 1 = -((3 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have hx_ne : x ≠ 0 := hx.ne'
  push_cast; field_simp [hx_ne]

/-- **Dyadic logarithmic partial-sum bound**: there exists an absolute constant $C > 0$ such that
for all integers $J, v \in \mathbb{N}$ with $1 \le J \le v < 2 J$ and all real $t > 0$,
$$\left|\sum_{j=J}^v \exp(i t \log j)\right| \le
C\bigl(J^{1/2} t^{1/6} + J t^{-1/6}\bigr).$$ -/
theorem exists_norm_sum_Icc_exp_log_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (J v : ℕ), 1 ≤ J → J ≤ v → v < 2 * J → ∀ (t : ℝ), 0 < t →
      ‖∑ j ∈ Finset.Icc J v,
          Complex.exp (Complex.I * (t : ℂ) * (Real.log (j : ℝ) : ℂ))‖ ≤
        C * ((J : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) + (J : ℝ) * t ^ (-(1 / 6 : ℝ))) := by
  set K : ℝ := (8 * Real.pi) ^ (1 / 6 : ℝ)
  have h8pi_pos : 0 < 8 * Real.pi := by positivity
  have h8pi_ge1 : 1 ≤ 8 * Real.pi := by linarith [Real.two_le_pi]
  have hK_ge1 : 1 ≤ K := Real.one_le_rpow h8pi_ge1 (by norm_num)
  refine ⟨120 * K, by positivity, fun J v hJ hJv hv2J t ht ↦ ?_⟩
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  set u : ℤ := (J : ℤ) - 1
  set M : ℕ := v - J + 1
  have hM : 1 ≤ M := by omega
  have hMJ : M ≤ J := by omega
  have hu1 : (u : ℝ) + 1 = (J : ℝ) := by dsimp [u]; push_cast; ring
  have huM : (u : ℝ) + (M : ℝ) = (v : ℝ) := by
    dsimp [u, M]; rw [Nat.cast_add, Nat.cast_sub hJv]; push_cast; ring
  set q : ℝ → ℝ := fun x ↦ (t / (2 * Real.pi)) * Real.log x
  have hsum_eq : ∑ j ∈ Finset.Icc J v,
        Complex.exp (Complex.I * (t : ℂ) * (Real.log (j : ℝ) : ℂ)) =
      ∑ m ∈ Finset.Icc 1 M, CircleMethod.stdExp (q ((u : ℝ) + (m : ℝ))) := by
    symm
    refine Finset.sum_nbij (fun m ↦ J + (m - 1))
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
      (fun m₁ hm₁ m₂ hm₂ e ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂; dsimp only at e; omega)
      (fun j hj ↦ ?_) (fun m hm ↦ ?_)
    · rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨j - J + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by omega⟩
    · rw [Finset.mem_Icc] at hm
      have harg : (u : ℝ) + (m : ℝ) = ((J + (m - 1) : ℕ) : ℝ) := by
        dsimp [u]; rw [Nat.cast_add, Nat.cast_sub hm.1]; push_cast; ring
      rw [harg, CircleMethod.stdExp_def]
      dsimp [q]
      congr 1
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi_ne]
  have hcd : ContDiffOn ℝ 3 q (Set.Icc ((u : ℝ) + 1) ((u : ℝ) + (M : ℝ))) := fun x hx ↦ by
    have hx_pos : 0 < x := by rw [hu1] at hx; linarith [hx.1]
    have hlog : ContDiffAt ℝ 3 Real.log x := Real.contDiffAt_log.mpr hx_pos.ne'
    exact (contDiffAt_const.mul hlog).contDiffWithinAt
  set lam : ℝ := t / (8 * Real.pi * (J : ℝ) ^ 3)
  have hlam : 0 < lam := by positivity
  have hd3 : ∀ x ∈ Set.Ioo ((u : ℝ) + 1) ((u : ℝ) + (M : ℝ)),
      lam ≤ |iteratedDeriv 3 q x| ∧ |iteratedDeriv 3 q x| ≤ 8 * lam := fun x hx ↦ by
    rw [hu1, huM] at hx
    have hx_pos : 0 < x := lt_trans hJ_pos hx.1
    have hx_lt_2J : x < 2 * (J : ℝ) := lt_trans hx.2 (by exact_mod_cast hv2J)
    have hq3 : iteratedDeriv 3 q x = t / (Real.pi * x ^ 3) := by
      dsimp [q]
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_three_log hx_pos]
      field_simp [Real.pi_ne_zero, hx_pos.ne']
    rw [hq3, abs_of_pos (by positivity)]
    have hx3_lo : (J : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hJ_pos.le hx.1.le 3
    have hx3_hi : x ^ 3 ≤ 8 * (J : ℝ) ^ 3 := by
      calc x ^ 3 ≤ (2 * (J : ℝ)) ^ 3 := pow_le_pow_left₀ hx_pos.le hx_lt_2J.le 3
        _ = 8 * (J : ℝ) ^ 3 := by ring
    dsimp [lam]
    exact ⟨by rw [show 8 * Real.pi * (J : ℝ) ^ 3 = Real.pi * (8 * (J : ℝ) ^ 3) by ring]; gcongr,
      (div_le_div_of_nonneg_left ht.le (by positivity)
        (mul_le_mul_of_nonneg_left hx3_lo Real.pi_pos.le)).trans_eq
        (by field_simp [Real.pi_ne_zero, hJ_pos.ne'])⟩
  have h3 := norm_sum_stdExp_third_deriv_Ioo_le (A₀ := 8) (by norm_num) u hM hlam hcd hd3
  rw [show (12 * (8 : ℝ) + 24) = 120 by norm_num] at h3
  have hJ3_eq : (J : ℝ) ^ (3 : ℝ) = (J : ℝ) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hterm1 : (M : ℝ) * lam ^ (1 / 6 : ℝ) ≤ K * ((J : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ)) := by
    have hlam_le : lam ≤ t * (J : ℝ) ^ (-3 : ℝ) := by
      rw [Real.rpow_neg hJ_pos.le, hJ3_eq, ← div_eq_mul_inv]; dsimp [lam]
      exact div_le_div_of_nonneg_left ht.le (by positivity)
        (le_mul_of_one_le_left (by positivity) h8pi_ge1)
    have hlam_rpow : lam ^ (1 / 6 : ℝ) ≤ (J : ℝ) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 6 : ℝ) :=
      (Real.rpow_le_rpow hlam.le hlam_le (by norm_num)).trans_eq
        (by rw [Real.mul_rpow ht.le (by positivity), ← Real.rpow_mul hJ_pos.le, mul_comm]; norm_num)
    refine (mul_le_mul (Nat.cast_le.mpr hMJ) hlam_rpow (by positivity) hJ_pos.le).trans ?_
    rw [show (J : ℝ) * ((J : ℝ) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 6 : ℝ)) =
      ((J : ℝ) ^ (1 : ℝ) * (J : ℝ) ^ (-(1 / 2 : ℝ))) * t ^ (1 / 6 : ℝ) by rw [Real.rpow_one]; ring,
      ← Real.rpow_add hJ_pos, show (1 : ℝ) + -(1 / 2 : ℝ) = 1 / 2 by norm_num]
    exact le_mul_of_one_le_left (by positivity) hK_ge1
  have hterm2 : (M : ℝ) ^ (1 / 2 : ℝ) * lam ^ (-(1 / 6 : ℝ)) ≤
      K * ((J : ℝ) * t ^ (-(1 / 6 : ℝ))) := by
    have hlam_neg_rpow : lam ^ (-(1 / 6 : ℝ)) =
        K * (J : ℝ) ^ (1 / 2 : ℝ) * t ^ (-(1 / 6 : ℝ)) := by
      calc lam ^ (-(1 / 6 : ℝ)) = (lam⁻¹) ^ (1 / 6 : ℝ) := by
            rw [Real.rpow_neg hlam.le, Real.inv_rpow hlam.le]
        _ = (8 * Real.pi * (J : ℝ) ^ (3 : ℝ) * t⁻¹) ^ (1 / 6 : ℝ) := by
            dsimp [lam]; rw [inv_div, hJ3_eq, div_eq_mul_inv]
        _ = K * (J : ℝ) ^ (1 / 2 : ℝ) * t ^ (-(1 / 6 : ℝ)) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow h8pi_pos.le (by positivity),
              ← Real.rpow_mul hJ_pos.le, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
            dsimp [K]; norm_num
    have hMJ_half : (M : ℝ) ^ (1 / 2 : ℝ) ≤ (J : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg M) (Nat.cast_le.mpr hMJ) (by norm_num)
    calc (M : ℝ) ^ (1 / 2 : ℝ) * lam ^ (-(1 / 6 : ℝ))
        ≤ (J : ℝ) ^ (1 / 2 : ℝ) * (K * (J : ℝ) ^ (1 / 2 : ℝ) * t ^ (-(1 / 6 : ℝ))) := by
          rw [hlam_neg_rpow]; gcongr
      _ = K * ((J : ℝ) * t ^ (-(1 / 6 : ℝ))) := by
          rw [show (J : ℝ) ^ (1 / 2 : ℝ) * (K * (J : ℝ) ^ (1 / 2 : ℝ) * t ^ (-(1 / 6 : ℝ))) =
            K * (((J : ℝ) ^ (1 / 2 : ℝ) * (J : ℝ) ^ (1 / 2 : ℝ)) * t ^ (-(1 / 6 : ℝ))) by ring,
            ← Real.rpow_add hJ_pos]
          norm_num
  rw [hsum_eq]
  exact h3.trans (by linarith)

end LogarithmicPartialSum

end Papers.arxiv_2610_22836
