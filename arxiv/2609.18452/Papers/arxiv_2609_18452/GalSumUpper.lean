module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahammad Mostafa Hossain, "Extreme Values of
   Quadratic Dirichlet $L$-functions over Monic Irreducible Polynomials in $\mathbb{F}_q[t]$",
   arXiv:2609.18452v3, https://arxiv.org/abs/2609.18452. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18452.GalSumMatrix

import PaperLib.FieldTheory.Finite.IrreducibleCount
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sharp Upper Bound for Squarefree Gál Sums over $\mathbb{F}_q[t]$ and Refutation of Proposition 3.1

Proves the sharp universal upper bound
$$S_\sigma(\mathfrak{M}) / |\mathfrak{M}|
  \le \exp\!\left((2 e^{-\kappa} + \varepsilon)\sqrt{\frac{\ln N \ln_3 N}{\ln_2 N}}\right)$$
for every family of $N$ monic squarefree polynomials over any finite field `F` and
$\sigma = 1/2 + \kappa / \ln_2 N$, uniformly for $\kappa \in [0, K]$ (`galSumSigma_sqf_upper_bound`,
and its $\kappa = 0$ specialization `galSum_sqf_upper_bound`). Because
$2 < \sqrt{\frac{\sqrt{q}+1}{\sqrt{q}-1}\ln q}$ for every real $q > 1$, this refutes
Proposition 3.1 of `arXiv:2609.18452v3` (`New_version.tex`) for every $\kappa \ge 0$ and every
finite field `F` (`prop31_refutation_sigma`, `prop31_refutation`).
-/

public section

open Polynomial

namespace Papers.arxiv_2609_18452

private lemma one_sub_exp_neg_ge_div {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ≤ 1 - Real.exp (-x) := by
  have h1 := Real.add_one_le_exp x
  rw [Real.exp_neg, ← one_div, le_sub_iff_add_le]
  have h2 : 1 / Real.exp x ≤ 1 / (1 + x) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have h3 : x / (1 + x) + 1 / (1 + x) = 1 := by field_simp [(by linarith : 1 + x ≠ 0)]; ring
  linarith

/-! ### 4. Sharp Global Upper Bound on Squarefree Gál Sums -/

private lemma sum_Ioc_inv_mul_sub_le {D d₁ : ℕ} {d₀ : ℝ}
    (hd₀ : 0 < d₀) (hgap : (⌊d₀⌋₊ : ℝ) + 2 ≤ d₁) :
    ∑ d ∈ Finset.Ioc d₁ D, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - d₀)) ≤ Real.log d₁ / d₀ := by
  set m : ℕ := ⌊d₀⌋₊ + 1
  have hd₀_lt_m : d₀ < (m : ℝ) := by push_cast [m]; exact Nat.lt_floor_add_one d₀
  have hm_lt_d₁ : m + 1 ≤ d₁ := by
    exact_mod_cast (by push_cast [m]; linarith : (m : ℝ) + 1 ≤ (d₁ : ℝ))
  have hterm : ∀ d ∈ Finset.Ioc d₁ D, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - d₀)) ≤
      (1 / d₀) * ((1 : ℝ) / ((d - m : ℕ) : ℝ) - (1 : ℝ) / (d : ℝ)) := fun d hd ↦ by
    have hd_gt : d₁ < d := (Finset.mem_Ioc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hdm_pos : (0 : ℝ) < ((d - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - m)
    have hdm_cast : ((d - m : ℕ) : ℝ) = (d : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
    have hdd₀_pos : 0 < (d : ℝ) - d₀ := by linarith
    rw [show (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - d₀)) =
      (1 / d₀) * ((1 : ℝ) / ((d : ℝ) - d₀) - (1 : ℝ) / (d : ℝ)) by field_simp; ring]
    gcongr; linarith
  have hharm : ∀ a b : ℕ, 2 ≤ a → a ≤ b →
      ∑ j ∈ Finset.Icc a b, (1 : ℝ) / (j : ℝ) ≤
        Real.log (b : ℝ) - Real.log ((a - 1 : ℕ) : ℝ) := fun a b ha hab ↦ by
    have hstep : ∀ k : ℕ, 2 ≤ k →
        (1 : ℝ) / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := fun k hk ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have h := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      rw [Real.log_div hk1_pos.ne' hk_pos.ne', Nat.cast_sub (by omega : 1 ≤ k)] at h
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
      have heq : ((k : ℝ) - 1) / (k : ℝ) - 1 = -(1 / (k : ℝ)) := by field_simp; ring
      push_cast at h ⊢; linarith
    induction b, hab using Nat.le_induction with
    | base => simpa using hstep a ha
    | succ k hak ih =>
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (Nat.le_succ_of_le hak),
        Finset.sum_insert (by simp)]
      have hk := hstep (k + 1) (by omega)
      rw [show k + 1 - 1 = k by omega] at hk; linarith
  calc ∑ d ∈ Finset.Ioc d₁ D, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - d₀))
      ≤ (1 / d₀) * ((∑ d ∈ Finset.Ioc d₁ D, (1 : ℝ) / ((d - m : ℕ) : ℝ)) -
          ∑ d ∈ Finset.Ioc d₁ D, (1 : ℝ) / (d : ℝ)) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ (1 / d₀) * ∑ j ∈ Finset.Icc (d₁ + 1 - m) d₁, (1 : ℝ) / (j : ℝ) := by
        gcongr; by_cases hD : D ≤ d₁
        · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, Finset.sum_empty, sub_self]
          exact Finset.sum_nonneg fun _ _ ↦ by positivity
        · have hD' : d₁ < D := not_le.mp hD
          rw [show ∑ d ∈ Finset.Ioc d₁ D, (1 : ℝ) / ((d - m : ℕ) : ℝ) =
              ∑ j ∈ Finset.Icc (d₁ + 1 - m) (D - m), (1 : ℝ) / (j : ℝ) from
            Finset.sum_bij (fun d _ ↦ d - m)
              (fun d hd ↦ by simp only [Finset.mem_Ioc, Finset.mem_Icc] at hd ⊢; omega)
              (fun a ha b hb hab ↦ by simp only [Finset.mem_Ioc] at ha hb; omega)
              (fun j hj ↦ by simp only [Finset.mem_Icc] at hj
                             exact ⟨j + m, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩)
              (fun _ _ ↦ rfl)]
          have hle_u := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ ↦ (1 : ℝ) / (j : ℝ))
            (show Finset.Icc (d₁ + 1 - m) (D - m) ⊆
              Finset.Icc (d₁ + 1 - m) d₁ ∪ Finset.Ioc d₁ D from fun j hj ↦ by
              simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc] at hj ⊢; omega)
            (fun _ _ _ ↦ by positivity)
          rw [Finset.sum_union (Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
            simp only [Finset.mem_Icc, Finset.mem_Ioc] at hj₁ hj₂; omega)] at hle_u
          linarith
    _ ≤ Real.log d₁ / d₀ := by
        rw [show Real.log (d₁ : ℝ) / d₀ = (1 / d₀) * Real.log (d₁ : ℝ) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 := hharm (d₁ + 1 - m) d₁ (by omega) (by omega)
        have h2 : 0 ≤ Real.log ((d₁ + 1 - m - 1 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d₁ + 1 - m - 1))
        linarith

private lemma sum_Icc_pow_div_le {r : ℝ} (hr : 1 < r) {d₁ : ℕ} (hd₁ : 2 ≤ d₁) :
    ∑ d ∈ Finset.Icc 1 d₁, r ^ d / (d : ℝ) ≤
      r ^ (d₁ / 2 + 1) / (r - 1) + (2 / (d₁ : ℝ)) * (r ^ (d₁ + 1) / (r - 1)) := by
  have hgeom : ∀ n : ℕ, ∑ d ∈ Finset.range n, r ^ d ≤ r ^ n / (r - 1) := fun n ↦ by
    rw [geom_sum_eq hr.ne']; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  rw [show Finset.Icc 1 d₁ = Finset.Icc 1 (d₁ / 2) ∪ Finset.Ioc (d₁ / 2) d₁ by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun d h1 h2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega)]
  have h1 : ∑ d ∈ Finset.Icc 1 (d₁ / 2), r ^ d / (d : ℝ) ≤ r ^ (d₁ / 2 + 1) / (r - 1) :=
    (Finset.sum_le_sum fun d hd ↦
      div_le_self (by positivity) (by exact_mod_cast (Finset.mem_Icc.mp hd).1)).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg
        (fun d hd ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hd).2; omega))
        (fun _ _ _ ↦ by positivity)).trans (hgeom _))
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : 0 < d₁)
  have h2 : ∑ d ∈ Finset.Ioc (d₁ / 2) d₁, r ^ d / (d : ℝ) ≤
      (2 / (d₁ : ℝ)) * (r ^ (d₁ + 1) / (r - 1)) := by
    calc ∑ d ∈ Finset.Ioc (d₁ / 2) d₁, r ^ d / (d : ℝ)
      _ ≤ ∑ d ∈ Finset.Ioc (d₁ / 2) d₁, (2 / (d₁ : ℝ)) * r ^ d :=
          Finset.sum_le_sum fun d hd ↦ by
            have hdm : d₁ / 2 < d := (Finset.mem_Ioc.mp hd).1
            have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
            have hinv : 1 / (d : ℝ) ≤ 2 / (d₁ : ℝ) := by
              rw [div_le_div_iff₀ hd_pos hd₁_pos]
              linarith [show (d₁ : ℝ) ≤ 2 * (d : ℝ) by exact_mod_cast (by omega : d₁ ≤ 2 * d)]
            rw [div_eq_mul_inv, mul_comm, ← one_div]
            exact mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = (2 / (d₁ : ℝ)) * ∑ d ∈ Finset.Ioc (d₁ / 2) d₁, r ^ d := by rw [← Finset.mul_sum]
      _ ≤ (2 / (d₁ : ℝ)) * (r ^ (d₁ + 1) / (r - 1)) :=
          mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
            (fun d hd ↦ Finset.mem_range.mpr (by have := (Finset.mem_Ioc.mp hd).2; omega))
            (fun _ _ _ ↦ by positivity)).trans (hgeom _)) (by positivity)
  linarith

private lemma gal_small_deg_bound {q K₀ L₁ L₂ L₃ δ Q ε' : ℝ} {d₁ : ℕ}
    (hq_ge2 : 2 ≤ q) (hK₀ : 2 ≤ K₀) (hL₁_625 : (625 : ℝ) ^ 5 ≤ L₁)
    (hL₂_pos : 0 < L₂) (hL₃_ge1 : 1 ≤ L₃) (hL₃_lt_L₂ : L₃ < L₂)
    (hL₂_eq : L₂ = Real.log L₁) (hδ_pos : 0 < δ) (hδ_le : δ ≤ Real.sqrt (L₃ / (L₁ * L₂)))
    (hQ_eq : L₃ / (δ * L₂) = Q) (hε'₀ : 0 < ε')
    (hd₁_ge2 : 2 ≤ d₁) (hd₁_low : L₂ / Real.log q ≤ (d₁ : ℝ))
    (hd₁_hi : (d₁ : ℝ) < 2 * Real.log (1 / δ) / Real.log q + K₀ + 1)
    (hL₃_S1 : (q ^ ((K₀ + 2) / 2) / (Real.sqrt q - 1) * (1 + 2 * Real.log q)) / ε' ≤ L₃) :
    ∑ d ∈ Finset.Icc 1 d₁, Real.sqrt q ^ d / (d : ℝ) ≤ ε' * Q := by
  have hq_pos : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos (by linarith)
  have hL₁_pos : 0 < L₁ := by linarith [show (0 : ℝ) < (625 : ℝ) ^ 5 by positivity]
  have hsqrtq_gt1 : 1 < Real.sqrt q := by rw [Real.lt_sqrt zero_le_one]; nlinarith
  set Aq : ℝ := q ^ ((K₀ + 2) / 2) / (Real.sqrt q - 1)
  have hAq_pos : 0 < Aq := by positivity
  have hL₂_pow4 : L₂ ^ 4 ≤ L₁ := by
    have h1 : L₁ = (L₁ ^ (1 / 5 : ℝ)) ^ (5 : ℝ) := by rw [← Real.rpow_mul hL₁_pos.le]; norm_num
    have h5 : L₂ ≤ 5 * L₁ ^ (1 / 5 : ℝ) := by
      have h2 : L₂ = 5 * Real.log (L₁ ^ (1 / 5 : ℝ)) := by
        rw [hL₂_eq]; conv_lhs => rw [h1]; rw [Real.log_rpow (by positivity)]
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL₁_pos (1 / 5 : ℝ))]
    have h625 : (625 : ℝ) ≤ L₁ ^ (1 / 5 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hL₁_625 (by positivity : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_natCast (625 : ℝ) 5, ← Real.rpow_mul (by norm_num)] at h
      simpa [show ((5 : ℕ) : ℝ) * (1 / 5) = 1 by norm_num] using h
    calc L₂ ^ 4 ≤ 625 * (L₁ ^ (1 / 5 : ℝ)) ^ 4 := by
          rw [show 625 * (L₁ ^ (1 / 5 : ℝ)) ^ 4 = (5 * L₁ ^ (1 / 5 : ℝ)) ^ 4 by ring]; gcongr
      _ ≤ L₁ ^ (1 / 5 : ℝ) * (L₁ ^ (1 / 5 : ℝ)) ^ 4 := by gcongr
      _ = L₁ := by rw [← pow_succ', ← Real.rpow_natCast, ← Real.rpow_mul hL₁_pos.le]; norm_num
  have hsqrt_inv_δ : Real.sqrt (1 / δ) ≤ 1 / (δ * L₂) := by
    have hδL₂ : δ * L₂ ^ 2 ≤ 1 := by
      have h1 : L₃ / (L₁ * L₂) * L₂ ^ 4 ≤ 1 := by
        rw [show L₃ / (L₁ * L₂) * L₂ ^ 4 = L₂ ^ 3 * L₃ / L₁ by field_simp, div_le_one hL₁_pos]
        exact (mul_le_mul_of_nonneg_left hL₃_lt_L₂.le (pow_nonneg hL₂_pos.le 3)).trans
          (by rw [← pow_succ]; exact hL₂_pow4)
      have h2 : Real.sqrt (L₃ / (L₁ * L₂)) * L₂ ^ 2 ≤ 1 := by
        rw [← Real.sqrt_sq (sq_nonneg L₂), ← Real.sqrt_mul (by positivity),
          show (L₂ ^ 2) ^ 2 = L₂ ^ 4 by ring]
        exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_one])
      exact (mul_le_mul_of_nonneg_right hδ_le (sq_nonneg L₂)).trans h2
    have hsq_le : 1 / δ ≤ (1 / (δ * L₂)) ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ hδ_pos (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hδL₂ hδ_pos.le,
        show (δ * L₂) ^ 2 = δ * L₂ ^ 2 * δ by ring]
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
  set d₀ : ℝ := 2 * Real.log (1 / δ) / Real.log q
  have hq_d₀ : q ^ (d₀ / 2) = 1 / δ := by
    rw [Real.rpow_def_of_pos hq_pos,
      show Real.log q * (d₀ / 2) = Real.log (1 / δ) by dsimp [d₀]; field_simp,
      Real.exp_log (by positivity)]
  have hqd₁ : Real.sqrt q ^ (d₁ + 1) ≤ (1 / δ) * q ^ ((K₀ + 2) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (q ^ (1 / 2 : ℝ)) (d₁ + 1),
      ← Real.rpow_mul hq_pos.le]
    exact (Real.rpow_le_rpow_of_exponent_le (z := d₀ / 2 + (K₀ + 2) / 2) (by linarith)
      (by push_cast; linarith)).trans (by rw [Real.rpow_add hq_pos, hq_d₀])
  have hqhalf : Real.sqrt q ^ (d₁ / 2 + 1) ≤ Real.sqrt (1 / δ) * q ^ ((K₀ + 2) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (q ^ (1 / 2 : ℝ)) (d₁ / 2 + 1),
      ← Real.rpow_mul hq_pos.le]
    have hnat : 2 * ((d₁ / 2 : ℕ) : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast Nat.mul_div_le d₁ 2
    have hq4 : q ^ (d₀ / 4) = Real.sqrt (1 / δ) := by
      rw [← hq_d₀, Real.sqrt_eq_rpow, ← Real.rpow_mul hq_pos.le]; congr 1; ring
    exact (Real.rpow_le_rpow_of_exponent_le (z := d₀ / 4 + (K₀ + 2) / 2) (by linarith)
      (by push_cast; linarith)).trans (by rw [Real.rpow_add hq_pos, hq4])
  have h2d₁ : 2 / (d₁ : ℝ) ≤ 2 * Real.log q / L₂ := by
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < d₁)) hL₂_pos]
    linarith [(div_le_iff₀ hlogq).mp hd₁_low]
  have htermA : Real.sqrt q ^ (d₁ / 2 + 1) / (Real.sqrt q - 1) ≤ Aq / (δ * L₂) :=
    (div_le_div_of_nonneg_right hqhalf (by linarith)).trans (by
      rw [show Real.sqrt (1 / δ) * q ^ ((K₀ + 2) / 2) / (Real.sqrt q - 1) =
          Real.sqrt (1 / δ) * Aq by dsimp [Aq]; ring,
        show Aq / (δ * L₂) = (1 / (δ * L₂)) * Aq by ring]
      exact mul_le_mul_of_nonneg_right hsqrt_inv_δ hAq_pos.le)
  have htermB : (2 / (d₁ : ℝ)) * (Real.sqrt q ^ (d₁ + 1) / (Real.sqrt q - 1)) ≤
      (2 * Aq * Real.log q) / (δ * L₂) :=
    (show (2 / (d₁ : ℝ)) * (Real.sqrt q ^ (d₁ + 1) / (Real.sqrt q - 1)) ≤
      (2 * Real.log q / L₂) * (((1 / δ) * q ^ ((K₀ + 2) / 2)) / (Real.sqrt q - 1)) by
        gcongr).trans (by dsimp [Aq]; ring_nf; rfl)
  calc ∑ d ∈ Finset.Icc 1 d₁, Real.sqrt q ^ d / (d : ℝ)
      ≤ Aq * (1 + 2 * Real.log q) / (δ * L₂) := by
        linarith [sum_Icc_pow_div_le hsqrtq_gt1 hd₁_ge2,
          show Aq / (δ * L₂) + (2 * Aq * Real.log q) / (δ * L₂) =
            Aq * (1 + 2 * Real.log q) / (δ * L₂) by ring]
    _ = (Aq * (1 + 2 * Real.log q) / L₃) * Q := by rw [← hQ_eq]; field_simp
    _ ≤ ε' * Q := by
        have hQ_pos : 0 < Q := by rw [← hQ_eq]; positivity
        gcongr; rw [div_le_iff₀ (by linarith)]; rw [div_le_iff₀ hε'₀] at hL₃_S1; linarith

private lemma gal_deg_sum_le {F : Type*} [Field F] [Finite F] [DecidableEq F[X]]
    {D d₁ : ℕ} {δ d₀ ε' C : ℝ} (hδ₀ : 0 < δ) (hδ1 : δ < 1) (hd₀_lt : d₀ < (d₁ : ℝ))
    (hε'₀ : 0 < ε') (hC₀ : 0 < C)
    (hd₀_eq : d₀ = 2 * Real.log (1 / δ) / Real.log (Nat.card F : ℝ)) :
    let q : ℝ := (Nat.card F : ℝ)
    let tFun : F[X] → ℝ := fun P ↦ (Polynomial.polyNorm P : ℝ) ^ (-(1 / 2 : ℝ))
    let wFun : F[X] → ℝ := fun P ↦ if P.natDegree ≤ d₁ then tFun P
      else (1 + ε') * tFun P ^ 2 / (2 * δ * Real.log (δ / tFun P)) + C * tFun P ^ (2 / (1 - δ))
    ∑ P ∈ (Finset.Icc 1 D).biUnion (Polynomial.monicIrreduciblesFinset F), wFun P ≤
      (∑ d ∈ Finset.Icc 1 d₁, Real.sqrt q ^ d / (d : ℝ)) +
      ((1 + ε') / (δ * Real.log q)) *
        (∑ d ∈ Finset.Ioc d₁ D, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - d₀))) +
      C * (∑ d ∈ Finset.Ioc d₁ D, (q ^ (-δ)) ^ d / (d : ℝ)) := by
  classical
  intro q tFun wFun
  have hq_ge2 : (2 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast (Finite.one_lt_card (α := F))
  have hq_pos : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos (by linarith)
  rw [Finset.sum_biUnion (fun _ _ _ _ hne ↦ Polynomial.disjoint_monicIrreduciblesFinset hne)]
  have htot : ∑ d ∈ Finset.Icc 1 D, ∑ P ∈ Polynomial.monicIrreduciblesFinset F d, wFun P ≤
      ∑ d ∈ Finset.Icc 1 D, if d ≤ d₁ then Real.sqrt q ^ d / (d : ℝ)
        else ((1 + ε') / (δ * Real.log q)) * ((1 : ℝ) / ((d : ℝ) * ((d : ℝ) - d₀))) +
          C * ((q ^ (-δ)) ^ d / (d : ℝ)) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hcnt : ((Polynomial.monicIrreduciblesFinset F d).card : ℝ) ≤ q ^ d / (d : ℝ) := by
      rw [Polynomial.card_monicIrreduciblesFinset, le_div_iff₀ (by positivity)]
      have h : (d : ℝ) * (Polynomial.monicIrreducibleCount F d : ℝ) ≤ (Nat.card F : ℝ) ^ d := by
        exact_mod_cast Polynomial.mul_monicIrreducibleCount_le_natCard_pow F hd_pos
      dsimp [q]; linarith
    have ht_eq : ∀ P ∈ Polynomial.monicIrreduciblesFinset F d,
        tFun P = q ^ (-(d : ℝ) / 2) := fun P hP ↦ by
      have ⟨hm, _, hdP⟩ := Polynomial.mem_monicIrreduciblesFinset.mp hP
      dsimp [tFun]; rw [hm.polyNorm, hdP, Nat.cast_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul hq_pos.le]; congr 1; ring
    split_ifs with hle
    · rw [Finset.sum_congr rfl fun P hP ↦ show wFun P = q ^ (-(d : ℝ) / 2) by
          have hdP := (Polynomial.mem_monicIrreduciblesFinset.mp hP).2.2
          dsimp [wFun]; simp only [hdP.symm ▸ hle, ↓reduceIte]; exact ht_eq P hP,
        Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hcnt (by positivity)).trans (le_of_eq (by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast q d,
          ← Real.rpow_natCast (q ^ (1 / 2 : ℝ)) d, ← Real.rpow_mul hq_pos.le,
          div_mul_eq_mul_div, ← Real.rpow_add hq_pos]; congr 2; ring))
    · have hgt : d₁ < d := not_le.mp hle
      have hdd₀ : 0 < (d : ℝ) - d₀ := by linarith [show (d₁ : ℝ) < (d : ℝ) by exact_mod_cast hgt]
      have hconst : ∀ P ∈ Polynomial.monicIrreduciblesFinset F d,
          wFun P ≤ (1 + ε') * q ^ (-(d : ℝ)) / (δ * ((d : ℝ) - d₀) * Real.log q) +
            C * q ^ (-(d : ℝ) * (1 + δ)) := fun P hP ↦ by
        have hdP := (Polynomial.mem_monicIrreduciblesFinset.mp hP).2.2
        have hnot : ¬P.natDegree ≤ d₁ := by omega
        dsimp [wFun]; simp only [hnot, ↓reduceIte]; rw [ht_eq P hP]
        have hlogδ : Real.log δ = -(d₀ * Real.log q / 2) := by
          have hne : Real.log q ≠ 0 := hlogq.ne'
          rw [hd₀_eq, one_div, Real.log_inv]; dsimp [q] at hne ⊢; field_simp
        have hlog_eq : Real.log (δ / q ^ (-(d : ℝ) / 2)) = ((d : ℝ) - d₀) * (Real.log q / 2) := by
          rw [Real.log_div hδ₀.ne' (Real.rpow_pos_of_pos hq_pos _).ne', Real.log_rpow hq_pos,
            hlogδ]; ring
        have hsq : (q ^ (-(d : ℝ) / 2)) ^ 2 = q ^ (-(d : ℝ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le]; congr 1; ring
        rw [hlog_eq, show (1 + ε') * (q ^ (-(d : ℝ) / 2)) ^ 2 /
            (2 * δ * (((d : ℝ) - d₀) * (Real.log q / 2))) =
            (1 + ε') * q ^ (-(d : ℝ)) / (δ * ((d : ℝ) - d₀) * Real.log q) by rw [hsq]; ring]
        gcongr; rw [← Real.rpow_mul hq_pos.le]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        have h1 : 1 + δ ≤ (2 / (1 - δ)) / 2 := by
          rw [le_div_iff₀ two_pos, le_div_iff₀ (by linarith)]; nlinarith only [hδ₀, hδ1]
        linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (d : ℝ))]
      have hc1 : q ^ d * q ^ (-(d : ℝ)) = 1 := by
        rw [← Real.rpow_natCast q d, ← Real.rpow_add hq_pos, add_neg_cancel, Real.rpow_zero]
      have hc2 : q ^ d * q ^ (-(d : ℝ) * (1 + δ)) = (q ^ (-δ)) ^ d := by
        rw [← Real.rpow_natCast q d, ← Real.rpow_add hq_pos,
          ← Real.rpow_natCast (q ^ (-δ)) d, ← Real.rpow_mul hq_pos.le]; congr 1; ring
      calc ∑ P ∈ Polynomial.monicIrreduciblesFinset F d, wFun P
          ≤ (q ^ d / (d : ℝ)) *
              ((1 + ε') * q ^ (-(d : ℝ)) / (δ * ((d : ℝ) - d₀) * Real.log q) +
                C * q ^ (-(d : ℝ) * (1 + δ))) := by
            have h := Finset.sum_le_sum hconst; rw [Finset.sum_const, nsmul_eq_mul] at h
            exact h.trans (mul_le_mul_of_nonneg_right hcnt (by positivity))
        _ = ((1 + ε') / (δ * Real.log q)) * ((1 : ℝ) / ((d : ℝ) * ((d : ℝ) - d₀))) +
              C * ((q ^ (-δ)) ^ d / (d : ℝ)) := by
            rw [mul_add, show q ^ d / (d : ℝ) *
                ((1 + ε') * q ^ (-(d : ℝ)) / (δ * ((d : ℝ) - d₀) * Real.log q)) =
                (q ^ d * q ^ (-(d : ℝ))) *
                  (((1 + ε') / (δ * Real.log q)) * (1 / ((d : ℝ) * ((d : ℝ) - d₀)))) by
              field_simp, hc1, one_mul, show q ^ d / (d : ℝ) * (C * q ^ (-(d : ℝ) * (1 + δ))) =
                C * ((q ^ (-δ)) ^ d / (d : ℝ)) by rw [← hc2]; ring]
  rw [Finset.sum_ite, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    show (Finset.Icc 1 D).filter (fun d ↦ ¬d ≤ d₁) = Finset.Ioc d₁ D by
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega] at htot
  have hle1 : ∑ d ∈ (Finset.Icc 1 D).filter (· ≤ d₁), Real.sqrt q ^ d / (d : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 d₁, Real.sqrt q ^ d / (d : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
    (fun d hd ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢; omega)
    (fun _ _ _ ↦ by positivity)
  linarith

private lemma gal_large_deg_err_bound {q L₂ L₃ δ Q ε' C : ℝ} {D d₁ : ℕ}
    (hq_ge2 : 2 ≤ q) (hδ₀ : 0 < δ) (hδ1 : δ < 1) (hL₂_pos : 0 < L₂) (hL₃_pos : 0 < L₃)
    (hQ_eq : L₃ / (δ * L₂) = Q) (hε'₀ : 0 < ε') (hC₀ : 0 < C)
    (hd₁_low : L₂ / Real.log q ≤ (d₁ : ℝ)) (hL₃_S3 : C * (1 + Real.log q) / ε' ≤ L₃) :
    C * (∑ d ∈ Finset.Ioc d₁ D, (q ^ (-δ)) ^ d / (d : ℝ)) ≤ ε' * Q := by
  have hq_pos : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos (by linarith)
  have hqδ_lt1 : q ^ (-δ) < 1 := by
    rw [Real.rpow_def_of_pos hq_pos, Real.exp_lt_one_iff]; nlinarith
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := lt_of_lt_of_le (by positivity) hd₁_low
  have hgeom : ∑ d ∈ Finset.Ioc d₁ D, (q ^ (-δ)) ^ d ≤ (1 + Real.log q) / (δ * Real.log q) := by
    have h1 : ∑ d ∈ Finset.Ioc d₁ D, (q ^ (-δ)) ^ d ≤ 1 / (1 - q ^ (-δ)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (D + 1))
        (fun d hd ↦ Finset.mem_range.mpr (by have := (Finset.mem_Ioc.mp hd).2; omega))
        (fun _ _ _ ↦ by positivity)).trans (by
          rw [show ∑ d ∈ Finset.range (D + 1), (q ^ (-δ)) ^ d =
              (1 - (q ^ (-δ)) ^ (D + 1)) / (1 - q ^ (-δ)) by
            have : q ^ (-δ) - 1 ≠ 0 := by linarith
            have : 1 - q ^ (-δ) ≠ 0 := by linarith
            rw [geom_sum_eq hqδ_lt1.ne]; field_simp; ring]
          exact div_le_div_of_nonneg_right
            (by linarith [pow_nonneg (Real.rpow_pos_of_pos hq_pos (-δ)).le (D + 1)]) (by linarith))
    have hx : δ * Real.log q / (1 + δ * Real.log q) ≤ 1 - q ^ (-δ) := by
      rw [Real.rpow_def_of_pos hq_pos, show Real.log q * -δ = -(δ * Real.log q) by ring]
      exact one_sub_exp_neg_ge_div (by positivity)
    exact h1.trans (by
      rw [div_le_div_iff₀ (by linarith) (by positivity), one_mul]
      have h2 := (div_le_iff₀ (by positivity)).mp hx
      have h3 : 1 + δ * Real.log q ≤ 1 + Real.log q := by nlinarith only [hδ1, hlogq]
      nlinarith only [h2, h3, hqδ_lt1])
  have hinv_d₁ : 1 / (d₁ : ℝ) ≤ Real.log q / L₂ := by
    rw [div_le_div_iff₀ hd₁_pos hL₂_pos]; linarith [(div_le_iff₀ hlogq).mp hd₁_low]
  calc C * (∑ d ∈ Finset.Ioc d₁ D, (q ^ (-δ)) ^ d / (d : ℝ))
      ≤ C * (1 / (d₁ : ℝ)) * ∑ d ∈ Finset.Ioc d₁ D, (q ^ (-δ)) ^ d := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC₀.le
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [div_eq_mul_inv, mul_comm, one_div]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ hd₁_pos (by exact_mod_cast (Finset.mem_Ioc.mp hd).1.le)) (by positivity)
    _ ≤ C * (Real.log q / L₂) * ((1 + Real.log q) / (δ * Real.log q)) := by gcongr
    _ = (C * (1 + Real.log q) / L₃) * Q := by rw [← hQ_eq]; field_simp
    _ ≤ ε' * Q := by
        have hQ_pos : 0 < Q := by rw [← hQ_eq]; positivity
        gcongr; rw [div_le_iff₀ hL₃_pos]; rw [div_le_iff₀ hε'₀] at hL₃_S3; linarith

/-- **Sharp global upper bound on squarefree Gál sums**: for every finite field `F` and every
`ε > 0`, for all sufficiently large `N` and every family `M ⊆ F[X]` of `N` monic squarefree
polynomials,
$$S(M) / N \le \exp\!\left((2 + \varepsilon)\sqrt{\frac{\ln N \ln_3 N}{\ln_2 N}}\right).$$ -/
theorem galSum_sqf_upper_bound {F : Type*} [Field F] [Finite F] {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ M : Finset F[X],
      (∀ A ∈ M, A.Monic ∧ Squarefree A) → M.card = N →
      galSum M / (N : ℝ) ≤
        Real.exp ((2 + ε) * Real.sqrt (Real.log N * Real.log (Real.log (Real.log N)) /
          Real.log (Real.log N))) := by
  classical
  set q : ℝ := (Nat.card F : ℝ)
  have hq_ge2 : (2 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast (Finite.one_lt_card (α := F))
  have hq_pos : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos (by linarith)
  set ε' : ℝ := min (ε / 8) (1 / 20)
  have hε'₀ : 0 < ε' := lt_min (by positivity) (by norm_num)
  have h8ε' : 8 * ε' ≤ ε := by linarith [min_le_left (ε / 8) (1 / 20)]
  obtain ⟨c, hc₀, C, hC₀, δ₀, ⟨hδ₀_pos, hδ₀_le⟩, hsharp⟩ :=
    twoByTwo_lp_lqp_sharp hε'₀ ((min_le_right _ _).trans_lt (by norm_num))
  set K₀ : ℝ := max 2 (2 * Real.log (1 / c) / Real.log q + 2)
  have hK₀_ge2 : 2 ≤ K₀ := le_max_left _ _
  set Aq : ℝ := q ^ ((K₀ + 2) / 2) / (Real.sqrt q - 1)
  set T₁ : ℝ := max (625 ^ 5) (1 / δ₀ ^ 2); set T₂ : ℝ := (K₀ + 1) * Real.log q
  set T₃ : ℝ := max 1 (max (Aq * (1 + 2 * Real.log q) / ε')
    (max (Real.log (3 / Real.log q) / ε') (C * (1 + Real.log q) / ε')))
  set Rthr : ℝ := max 1 (max T₁ (max T₂ T₃))
  refine ⟨⌈Real.exp (Real.exp (Real.exp Rthr))⌉₊ + 1, fun N hN M hM hMcard ↦ ?_⟩
  have hN_gt : Real.exp (Real.exp (Real.exp Rthr)) < (N : ℝ) :=
    (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (by omega))
  set L₁ : ℝ := Real.log (N : ℝ); set L₂ : ℝ := Real.log L₁; set L₃ : ℝ := Real.log L₂
  have hL₁_gt : Real.exp (Real.exp Rthr) < L₁ := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hN_gt
  have hL₂_gt : Real.exp Rthr < L₂ := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hL₁_gt
  have hL₃_gt : Rthr < L₃ := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hL₂_gt
  have hL₂_pos : 0 < L₂ := (Real.exp_pos _).trans hL₂_gt
  have hL₁_pos : 0 < L₁ := (Real.exp_pos _).trans hL₁_gt
  have hN_pos : (0 : ℝ) < (N : ℝ) := (Real.exp_pos _).trans hN_gt
  have hL₃_lt_L₂ : L₃ < L₂ := by linarith [Real.log_le_sub_one_of_pos hL₂_pos]
  have hL₂_lt_L₁ : L₂ < L₁ := by linarith [Real.log_le_sub_one_of_pos hL₁_pos]
  have hL₃_ge_T₃ : T₃ ≤ L₃ :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL₃_gt.le
  have hL₂_ge_T₂ : T₂ ≤ L₂ :=
    (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL₃_gt.le).trans
      hL₃_lt_L₂.le
  have hL₁_ge_T₁ : T₁ ≤ L₁ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans hL₃_gt.le).trans
      (hL₃_lt_L₂.le.trans hL₂_lt_L₁.le)
  have hL₃_ge1 : 1 ≤ L₃ := (le_max_left _ _).trans hL₃_ge_T₃
  set Q : ℝ := Real.sqrt (L₁ * L₃ / L₂); set δ : ℝ := Real.sqrt (L₃ / (L₁ * L₂))
  have hQ_pos : 0 < Q := Real.sqrt_pos.mpr (by positivity)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_le_δ₀ : δ ≤ δ₀ := by
    have hT := (le_max_right (625 ^ 5 : ℝ) (1 / δ₀ ^ 2)).trans hL₁_ge_T₁
    rw [div_le_iff₀ (by positivity)] at hT
    have h1 : L₃ / (L₁ * L₂) ≤ 1 / L₁ := by
      rw [div_le_div_iff₀ (by positivity) hL₁_pos]; nlinarith only [hL₃_lt_L₂, hL₁_pos]
    have h2 : 1 / L₁ ≤ δ₀ ^ 2 := by rw [div_le_iff₀ hL₁_pos]; linarith
    exact (Real.sqrt_le_sqrt (h1.trans h2)).trans_eq (Real.sqrt_sq hδ₀_pos.le)
  have hδ_lt1 : δ < 1 := hδ_le_δ₀.trans_lt (by linarith)
  have hδL₁ : δ * L₁ = Q := by
    rw [← Real.sqrt_sq hL₁_pos.le, ← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  have hQ_eq : L₃ / (δ * L₂) = Q := by
    rw [div_eq_iff (by positivity), ← mul_assoc,
      show Q * δ = L₃ / L₂ by rw [← Real.sqrt_mul (by positivity),
        show L₁ * L₃ / L₂ * (L₃ / (L₁ * L₂)) = (L₃ / L₂) ^ 2 by field_simp,
        Real.sqrt_sq (by positivity)], div_mul_cancel₀ _ hL₂_pos.ne']
  set D : ℕ := M.sup Polynomial.natDegree
  set S : Finset F[X] := (Finset.Icc 1 D).biUnion (Polynomial.monicIrreduciblesFinset F)
  have hS : ∀ P ∈ S, P.Monic ∧ Irreducible P := fun P hP ↦ by
    obtain ⟨_, _, hPd⟩ := Finset.mem_biUnion.mp hP
    exact ⟨(Polynomial.mem_monicIrreduciblesFinset.mp hPd).1,
      (Polynomial.mem_monicIrreduciblesFinset.mp hPd).2.1⟩
  have hMfac : ∀ A ∈ M, ∀ P : F[X], P.Monic → Irreducible P → P ∣ A → P ∈ S :=
    fun A hA P hPm hPi hPd ↦ Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr
      ⟨hPi.natDegree_pos, (Polynomial.natDegree_le_of_dvd hPd (hM A hA).1.ne_zero).trans
        (Finset.le_sup (f := Polynomial.natDegree) hA)⟩,
      Polynomial.mem_monicIrreduciblesFinset.mpr ⟨hPm, hPi, rfl⟩⟩
  set p : ℝ := 2 / (1 + δ); set p' : ℝ := 2 / (1 - δ)
  have hpq : p.HolderConjugate p' := Real.holderConjugate_iff.mpr
    ⟨by dsimp [p]; rw [one_lt_div (by linarith)]; linarith, by dsimp [p, p']; field_simp; ring⟩
  set d₀ : ℝ := 2 * Real.log (1 / δ) / Real.log q
  have hd₀_eq : d₀ = (L₂ + L₃ - Real.log L₃) / Real.log q := by
    have h1 : 1 / δ = Real.sqrt (L₁ * L₂ / L₃) := by
      rw [Real.sqrt_div (by positivity), one_div,
        show δ = Real.sqrt L₃ / Real.sqrt (L₁ * L₂) from Real.sqrt_div (by positivity) _, inv_div]
    dsimp [d₀]; rw [h1, Real.sqrt_eq_rpow, Real.log_rpow (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_mul hL₁_pos.ne' hL₂_pos.ne']; ring
  have hd₀_ge : L₂ / Real.log q ≤ d₀ := by
    rw [hd₀_eq]; exact div_le_div_of_nonneg_right
      (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < L₃ by linarith)]) hlogq.le
  have hd₀_le : d₀ ≤ 2 * L₂ / Real.log q := by
    rw [hd₀_eq]; exact div_le_div_of_nonneg_right (by linarith [Real.log_nonneg hL₃_ge1]) hlogq.le
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (by positivity) hd₀_ge
  set d₁ : ℕ := ⌈d₀ + K₀⌉₊
  have hd₁_ge : d₀ + K₀ ≤ (d₁ : ℝ) := Nat.le_ceil _
  have hd₁_lt : (d₁ : ℝ) < d₀ + K₀ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hd₁_ge2 : 2 ≤ d₁ := by exact_mod_cast (show (2 : ℝ) ≤ (d₁ : ℝ) by linarith)
  have hd₁_le3 : (d₁ : ℝ) ≤ 3 * L₂ / Real.log q := by
    have hK : K₀ + 1 ≤ L₂ / Real.log q := (le_div_iff₀ hlogq).mpr hL₂_ge_T₂
    linarith [show 2 * L₂ / Real.log q + L₂ / Real.log q = 3 * L₂ / Real.log q by ring]
  let tFun : F[X] → ℝ := fun P ↦ (Polynomial.polyNorm P : ℝ) ^ (-(1 / 2 : ℝ))
  let wFun : F[X] → ℝ := fun P ↦ if P.natDegree ≤ d₁ then tFun P
    else (1 + ε') * tFun P ^ 2 / (2 * δ * Real.log (δ / tFun P)) + C * tFun P ^ p'
  have htFun_eq : ∀ P ∈ S, tFun P = q ^ (-(P.natDegree : ℝ) / 2) := fun P hP ↦ by
    dsimp [tFun]; rw [(hS P hP).1.polyNorm, Nat.cast_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hq_pos.le]; congr 1; ring
  have htFun_le_cδ : ∀ P ∈ S, d₁ < P.natDegree → tFun P ≤ c * δ := fun P hP hgt ↦ by
    rw [htFun_eq P hP, Real.rpow_def_of_pos hq_pos]
    have h1 : (d₁ : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hgt.le
    have h2 : 2 * Real.log (1 / c) / Real.log q ≤ K₀ := by
      linarith [le_max_right (2 : ℝ) (2 * Real.log (1 / c) / Real.log q + 2)]
    have h3 : (2 * Real.log (1 / δ) + 2 * Real.log (1 / c)) / Real.log q ≤ (P.natDegree : ℝ) := by
      dsimp [d₀] at hd₁_ge
      linarith [show 2 * Real.log (1 / δ) / Real.log q + 2 * Real.log (1 / c) / Real.log q =
        (2 * Real.log (1 / δ) + 2 * Real.log (1 / c)) / Real.log q by ring]
    rw [div_le_iff₀ hlogq, one_div, Real.log_inv, one_div, Real.log_inv] at h3
    exact (Real.exp_le_exp.mpr (by rw [Real.log_mul hc₀.ne' hδ_pos.ne']; linarith)).trans
      (le_of_eq (Real.exp_log (mul_pos hc₀ hδ_pos)))
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let φ : F[X] → (Fin S.card → Bool) := fun A j ↦ decide ((e j).1 ∣ A)
  have hφ_inj : Set.InjOn φ M := fun A hA B hB hEq ↦
    sqf_dvd_indicator_injective hS ⟨(hM A hA).1, (hM A hA).2, hMfac A hA⟩
      ⟨(hM B hB).1, (hM B hB).2, hMfac B hB⟩
      (funext fun P ↦ by simpa [φ] using congrFun hEq (e.symm P))
  have htensor : galSum M ≤ (∏ P ∈ S, Real.exp (wFun P)) * (N : ℝ) ^ (2 / p) := by
    have hgal_eq : galSum M = ∑ x ∈ M.image φ, ∑ y ∈ M.image φ,
        (∏ j : Fin S.card, if x j = y j then (1 : ℝ) else tFun (e j).1) := by
      rw [galSum_def, Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      rw [Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      rw [sqrt_polyNorm_gcd_div_lcm_eq_prod hS (hM A hA).1 (hM A hA).2 (hMfac A hA)
        (hM B hB).1 (hM B hB).2 (hMfac B hB), ← Finset.prod_coe_sort S, ← Equiv.prod_comp e]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [φ, tFun, decide_eq_decide]
    rw [hgal_eq, ← hMcard, ← Finset.card_image_of_injOn hφ_inj]
    have hb := tensor_indicator_sum_le hpq (fun j ↦ tFun (e j).1)
      (fun j ↦ Real.exp (wFun (e j).1))
      (fun j ↦ by rw [htFun_eq _ (e j).2]; positivity) (fun j ↦ (Real.exp_pos _).le)
      (fun j u₀ u₁ hu₀ hu₁ ↦ by
        dsimp only [wFun]; split_ifs with hdeg
        · exact twoByTwo_lp_lqp_le_exp hδ_pos hδ_lt1
            (by rw [htFun_eq _ (e j).2]; positivity) hu₀ hu₁
        · exact hsharp δ ⟨hδ_pos, hδ_le_δ₀⟩ (tFun (e j).1)
            ⟨by rw [htFun_eq _ (e j).2]; positivity, htFun_le_cδ _ (e j).2 (not_le.mp hdeg)⟩
            u₀ u₁ hu₀ hu₁) (M.image φ)
    rwa [show ∏ j : Fin S.card, Real.exp (wFun (e j).1) = ∏ P ∈ S, Real.exp (wFun P) by
      rw [← Finset.prod_coe_sort S, ← Equiv.prod_comp e]] at hb
  have hdiv_le : galSum M / (N : ℝ) ≤ Real.exp (δ * L₁ + ∑ P ∈ S, wFun P) := by
    have hNpow : (N : ℝ) ^ (2 / p) / (N : ℝ) = Real.exp (δ * L₁) := by
      rw [show (N : ℝ) ^ (2 / p) / (N : ℝ) = (N : ℝ) ^ ((2 / p) - 1) by
          rw [Real.rpow_sub hN_pos, Real.rpow_one],
        show (2 / p) - 1 = δ by dsimp [p]; field_simp; ring, Real.rpow_def_of_pos hN_pos]
      congr 1; dsimp [L₁]; ring
    exact (div_le_div_of_nonneg_right htensor hN_pos.le).trans (by
      rw [mul_div_assoc, hNpow, ← Real.exp_sum, ← Real.exp_add, add_comm])
  refine hdiv_le.trans (Real.exp_le_exp.mpr ?_)
  have hsum_deg := gal_deg_sum_le (F := F) (D := D) (d₁ := d₁) hδ_pos hδ_lt1 (by linarith)
    hε'₀ hC₀ rfl
  have hS₁ : ∑ d ∈ Finset.Icc 1 d₁, Real.sqrt q ^ d / (d : ℝ) ≤ ε' * Q :=
    gal_small_deg_bound hq_ge2 hK₀_ge2 ((le_max_left _ _).trans hL₁_ge_T₁) hL₂_pos hL₃_ge1
      hL₃_lt_L₂ rfl hδ_pos le_rfl hQ_eq hε'₀ hd₁_ge2 (hd₀_ge.trans (by linarith)) hd₁_lt
      (((le_max_left _ _).trans (le_max_right _ _)).trans hL₃_ge_T₃)
  have hS₂ : ((1 + ε') / (δ * Real.log q)) *
      (∑ d ∈ Finset.Ioc d₁ D, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - d₀))) ≤ (1 + 3 * ε') * Q := by
    have hlogd₁ : Real.log (d₁ : ℝ) ≤ (1 + ε') * L₃ := by
      have hL₃_S2 : Real.log (3 / Real.log q) / ε' ≤ L₃ :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL₃_ge_T₃
      rw [div_le_iff₀ hε'₀] at hL₃_S2
      have hd₁_mul : (d₁ : ℝ) ≤ L₂ * (3 / Real.log q) := by
        linarith [hd₁_le3, show 3 * L₂ / Real.log q = L₂ * (3 / Real.log q) by ring]
      exact (Real.log_le_log (by positivity) hd₁_mul).trans
        (by rw [Real.log_mul hL₂_pos.ne' (by positivity)]; linarith)
    have hd₀q : L₂ ≤ d₀ * Real.log q := (div_le_iff₀ hlogq).mp hd₀_ge
    calc ((1 + ε') / (δ * Real.log q)) *
          (∑ d ∈ Finset.Ioc d₁ D, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - d₀)))
        ≤ ((1 + ε') / (δ * Real.log q)) * (Real.log (d₁ : ℝ) / d₀) := by
          gcongr; exact sum_Ioc_inv_mul_sub_le hd₀_pos (by linarith [Nat.floor_le hd₀_pos.le])
      _ = (1 + ε') * Real.log (d₁ : ℝ) / (δ * (d₀ * Real.log q)) := by ring
      _ ≤ (1 + ε') * ((1 + ε') * L₃) / (δ * L₂) := by gcongr
      _ = (1 + ε') ^ 2 * Q := by rw [← hQ_eq]; ring
      _ ≤ (1 + 3 * ε') * Q := by gcongr; nlinarith only [hε'₀, min_le_right (ε / 8) (1 / 20)]
  have hS₃ : C * (∑ d ∈ Finset.Ioc d₁ D, (q ^ (-δ)) ^ d / (d : ℝ)) ≤ ε' * Q :=
    gal_large_deg_err_bound hq_ge2 hδ_pos hδ_lt1 hL₂_pos (by linarith) hQ_eq hε'₀ hC₀
      (hd₀_ge.trans (by linarith))
      (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL₃_ge_T₃)
  have h5ε' : (2 + 5 * ε') * Q ≤ (2 + ε) * Q := by gcongr; linarith
  linarith

/-- Corollary for the squarefree extremal function `gammaSupSqf`. -/
theorem gammaSupSqf_le_exp {F : Type*} [Field F] [Finite F] {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, gammaSupSqf F N ≤
      Real.exp ((2 + ε) * Real.sqrt (Real.log N * Real.log (Real.log (Real.log N)) /
        Real.log (Real.log N))) := by
  obtain ⟨N₀, hN₀⟩ := galSum_sqf_upper_bound (F := F) hε
  exact ⟨N₀, fun N hN ↦ Real.sSup_le (by rintro x ⟨M, hM, hcard, rfl⟩; exact hN₀ N hN M hM hcard)
    (Real.exp_pos _).le⟩

/-! ### 5. Strict Constant Separation and Refutation of Proposition 3.1 -/

/-- For every real `q > 1`, the true sharp squarefree Gál-sum constant `2` is strictly smaller
than the constant `√(((√q + 1) / (√q - 1)) * ln q)` claimed in Proposition 3.1 of
`arXiv:2609.18452v3` (`New_version.tex`) at `σ = 1/2` (`κ = 0`). -/
theorem two_lt_prop31_const {q : ℝ} (hq : 1 < q) :
    (2 : ℝ) < Real.sqrt ((Real.sqrt q + 1) / (Real.sqrt q - 1) * Real.log q) := by
  set y : ℝ := Real.log q / 4
  have hy : 0 < y := by have := Real.log_pos hq; positivity
  let f : ℝ → ℝ := fun x ↦ x * (Real.exp x + Real.exp (-x)) - (Real.exp x - Real.exp (-x))
  have hf_mono : StrictMonoOn f (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun x hx ↦ by
      rw [interior_Ici] at hx
      have hd : HasDerivAt f (x * (Real.exp x - Real.exp (-x))) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp t + Real.exp (-t))
            (Real.exp x - Real.exp (-x)) x := by
          convert (Real.hasDerivAt_exp x).add (hasDerivAt_neg x).exp using 1; ring
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp t - Real.exp (-t))
            (Real.exp x + Real.exp (-x)) x := by
          convert (Real.hasDerivAt_exp x).sub (hasDerivAt_neg x).exp using 1; ring
        have h3 : HasDerivAt (fun t : ℝ ↦ t * (Real.exp t + Real.exp (-t)))
            (1 * (Real.exp x + Real.exp (-x)) + x * (Real.exp x - Real.exp (-x))) x :=
          (hasDerivAt_id x).mul h1
        have h4 : HasDerivAt f
            (1 * (Real.exp x + Real.exp (-x)) + x * (Real.exp x - Real.exp (-x)) -
              (Real.exp x + Real.exp (-x))) x := h3.sub h2
        convert h4 using 1; ring
      rw [hd.deriv]
      exact mul_pos (Set.mem_Ioi.mp hx)
        (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [Set.mem_Ioi.mp hx])))
  have hfy : 0 < f y := by
    rw [← show f 0 = 0 by dsimp [f]; norm_num]; exact hf_mono (Set.mem_Ici.mpr le_rfl) hy.le hy
  have hsqrtq : Real.sqrt q = Real.exp (2 * y) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]; congr 1; dsimp [y]; ring
  have hden_pos : 0 < Real.sqrt q - 1 := by rw [sub_pos, Real.lt_sqrt zero_le_one]; simpa using hq
  have hfour_lt : (4 : ℝ) < (Real.sqrt q + 1) / (Real.sqrt q - 1) * Real.log q := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hden_pos, hsqrtq,
      show Real.log q = 4 * y by dsimp [y]; ring]
    have h1 : Real.exp y * Real.exp y = Real.exp (2 * y) := by rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp y * Real.exp (-y) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmul : Real.exp y * f y = y * (Real.exp (2 * y) + 1) - (Real.exp (2 * y) - 1) := by
      dsimp [f]; linear_combination (y - 1) * h1 + (y + 1) * h2
    linarith [mul_pos (Real.exp_pos y) hfy]
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)

private lemma gal_scale_pos {N : ℕ} (hN : ⌈Real.exp (Real.exp (Real.exp 1))⌉₊ + 1 ≤ N) :
    0 < Real.sqrt (Real.log N * Real.log (Real.log (Real.log N)) / Real.log (Real.log N)) := by
  have hN_gt : Real.exp (Real.exp (Real.exp 1)) < (N : ℝ) :=
    (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (by omega))
  have hL₁ : Real.exp (Real.exp 1) < Real.log (N : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hN_gt
  have hL₂ : Real.exp 1 < Real.log (Real.log (N : ℝ)) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hL₁
  have hL₃ : 1 < Real.log (Real.log (Real.log (N : ℝ))) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hL₂
  have h1 : 0 < Real.log (N : ℝ) := (Real.exp_pos _).trans hL₁
  have h2 : 0 < Real.log (Real.log (N : ℝ)) := (Real.exp_pos _).trans hL₂
  exact Real.sqrt_pos.mpr (by positivity)

private lemma prop31_const_gt_two (F : Type*) [Field F] [Finite F] :
    (2 : ℝ) < Real.sqrt ((Real.sqrt (Nat.card F) + 1) / (Real.sqrt (Nat.card F) - 1) *
      Real.log (Nat.card F)) :=
  two_lt_prop31_const (by exact_mod_cast (Finite.one_lt_card (α := F)))

/-- **Refutation of Proposition 3.1 (`arXiv:2609.18452v3`, `New_version.tex`, at `σ = 1/2`, `κ = 0`)
for every finite field `F`**: there is a positive gap `c > 0` such that for all sufficiently large
`N`, every family `M ⊆ F[X]` of `N` monic squarefree polynomials satisfies
`galSum M / N < exp((C_prop - c) √(ln N ln_3 N / ln_2 N))`. -/
theorem prop31_refutation {F : Type*} [Field F] [Finite F] :
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ M : Finset F[X],
      (∀ A ∈ M, A.Monic ∧ Squarefree A) → M.card = N →
      galSum M / (N : ℝ) <
        Real.exp ((Real.sqrt ((Real.sqrt (Nat.card F) + 1) / (Real.sqrt (Nat.card F) - 1) *
          Real.log (Nat.card F)) - c) *
          Real.sqrt (Real.log N * Real.log (Real.log (Real.log N)) / Real.log (Real.log N))) := by
  set Cprop := Real.sqrt ((Real.sqrt (Nat.card F) + 1) / (Real.sqrt (Nat.card F) - 1) *
    Real.log (Nat.card F))
  have hc : 0 < (Cprop - 2) / 3 := by linarith [prop31_const_gt_two F]
  obtain ⟨N₁, hN₁⟩ := galSum_sqf_upper_bound (F := F) hc
  exact ⟨(Cprop - 2) / 3, hc, max N₁ (⌈Real.exp (Real.exp (Real.exp 1))⌉₊ + 1),
    fun N hN M hM hcard ↦ (hN₁ N ((le_max_left _ _).trans hN) M hM hcard).trans_lt
      (Real.exp_strictMono (mul_lt_mul_of_pos_right (by linarith)
        (gal_scale_pos ((le_max_right N₁ _).trans hN))))⟩

/-- Supremum version of `prop31_refutation` for `gammaSupSqf`. -/
theorem gammaSupSqf_lt_prop31_exp {F : Type*} [Field F] [Finite F] :
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀,
      gammaSupSqf F N <
        Real.exp ((Real.sqrt ((Real.sqrt (Nat.card F) + 1) / (Real.sqrt (Nat.card F) - 1) *
          Real.log (Nat.card F)) - c) *
          Real.sqrt (Real.log N * Real.log (Real.log (Real.log N)) / Real.log (Real.log N))) := by
  set Cprop := Real.sqrt ((Real.sqrt (Nat.card F) + 1) / (Real.sqrt (Nat.card F) - 1) *
    Real.log (Nat.card F))
  have hc : 0 < (Cprop - 2) / 3 := by linarith [prop31_const_gt_two F]
  obtain ⟨N₁, hN₁⟩ := gammaSupSqf_le_exp (F := F) hc
  exact ⟨(Cprop - 2) / 3, hc, max N₁ (⌈Real.exp (Real.exp (Real.exp 1))⌉₊ + 1), fun N hN ↦
    (hN₁ N ((le_max_left _ _).trans hN)).trans_lt
      (Real.exp_strictMono (mul_lt_mul_of_pos_right (by linarith)
        (gal_scale_pos ((le_max_right N₁ _).trans hN))))⟩

/-! ### 6. Sharp Uniform Upper Bound and All-$\kappa \ge 0$ Refutation for $S_\sigma$ -/

private lemma gal_deg_sum_sigma_le {F : Type*} [Field F] [Finite F] [DecidableEq F[X]]
    {D d₁ : ℕ} {δ d₀ ε' C σ κ L₂ : ℝ} (hδ₀ : 0 < δ) (hδ1 : δ < 1)
    (hκ₀ : 0 ≤ κ) (hL₂_pos : 0 < L₂) (hσ_eq : σ = 1 / 2 + κ / L₂)
    (hd₀_ge : L₂ / Real.log (Nat.card F : ℝ) ≤ d₀) (hd₀_lt : d₀ < (d₁ : ℝ))
    (hε'₀ : 0 < ε') (hC₀ : 0 < C)
    (hd₀_eq : d₀ = Real.log (1 / δ) / (σ * Real.log (Nat.card F : ℝ))) :
    let q : ℝ := (Nat.card F : ℝ)
    let tFun : F[X] → ℝ := fun P ↦ (Polynomial.polyNorm P : ℝ) ^ (-σ)
    let wFun : F[X] → ℝ := fun P ↦ if P.natDegree ≤ d₁ then tFun P
      else (1 + ε') * tFun P ^ 2 / (2 * δ * Real.log (δ / tFun P)) + C * tFun P ^ (2 / (1 - δ))
    ∑ P ∈ (Finset.Icc 1 D).biUnion (Polynomial.monicIrreduciblesFinset F), wFun P ≤
      (∑ d ∈ Finset.Icc 1 d₁, Real.sqrt q ^ d / (d : ℝ)) +
      ((1 + ε') * Real.exp (-2 * κ) / (δ * Real.log q)) *
        (∑ d ∈ Finset.Ioc d₁ D, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - d₀))) +
      C * (∑ d ∈ Finset.Ioc d₁ D, (q ^ (-δ)) ^ d / (d : ℝ)) := by
  classical
  intro q tFun wFun
  have hq_ge2 : (2 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast (Finite.one_lt_card (α := F))
  have hq_pos : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos (by linarith)
  have hσ_ge : 1 / 2 ≤ σ := by rw [hσ_eq]; linarith [div_nonneg hκ₀ hL₂_pos.le]
  have hσ_pos : 0 < σ := by linarith
  rw [Finset.sum_biUnion (fun _ _ _ _ hne ↦ Polynomial.disjoint_monicIrreduciblesFinset hne)]
  have htot : ∑ d ∈ Finset.Icc 1 D, ∑ P ∈ Polynomial.monicIrreduciblesFinset F d, wFun P ≤
      ∑ d ∈ Finset.Icc 1 D, if d ≤ d₁ then Real.sqrt q ^ d / (d : ℝ)
        else ((1 + ε') * Real.exp (-2 * κ) / (δ * Real.log q)) *
            ((1 : ℝ) / ((d : ℝ) * ((d : ℝ) - d₀))) +
          C * ((q ^ (-δ)) ^ d / (d : ℝ)) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hcnt : ((Polynomial.monicIrreduciblesFinset F d).card : ℝ) ≤ q ^ d / (d : ℝ) := by
      rw [Polynomial.card_monicIrreduciblesFinset, le_div_iff₀ (by positivity)]
      have h : (d : ℝ) * (Polynomial.monicIrreducibleCount F d : ℝ) ≤ (Nat.card F : ℝ) ^ d := by
        exact_mod_cast Polynomial.mul_monicIrreducibleCount_le_natCard_pow F hd_pos
      dsimp [q]; linarith
    have ht_eq : ∀ P ∈ Polynomial.monicIrreduciblesFinset F d,
        tFun P = q ^ (-(d : ℝ) * σ) := fun P hP ↦ by
      have ⟨hm, _, hdP⟩ := Polynomial.mem_monicIrreduciblesFinset.mp hP
      dsimp [tFun]; rw [hm.polyNorm, hdP, Nat.cast_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul hq_pos.le]; congr 1; ring
    split_ifs with hle
    · rw [Finset.sum_congr rfl fun P hP ↦ show wFun P = q ^ (-(d : ℝ) * σ) by
          have hdP := (Polynomial.mem_monicIrreduciblesFinset.mp hP).2.2
          dsimp [wFun]; simp only [hdP.symm ▸ hle, ↓reduceIte]; exact ht_eq P hP,
        Finset.sum_const, nsmul_eq_mul]
      have ht_le : q ^ (-(d : ℝ) * σ) ≤ q ^ (-(d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
      exact (mul_le_mul hcnt ht_le (by positivity) (by positivity)).trans (le_of_eq (by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast q d,
          ← Real.rpow_natCast (q ^ (1 / 2 : ℝ)) d, ← Real.rpow_mul hq_pos.le,
          div_mul_eq_mul_div, ← Real.rpow_add hq_pos]; congr 2; ring))
    · have hgt : d₁ < d := not_le.mp hle
      have hdd₀ : 0 < (d : ℝ) - d₀ := by linarith [show (d₁ : ℝ) < (d : ℝ) by exact_mod_cast hgt]
      have hdq_ge : L₂ ≤ (d : ℝ) * Real.log q := by
        have h1 : L₂ ≤ d₀ * Real.log q := (div_le_iff₀ hlogq).mp hd₀_ge
        nlinarith [show d₀ < (d : ℝ) by linarith]
      have hdecay : q ^ d * q ^ (-2 * σ * (d : ℝ)) ≤ Real.exp (-2 * κ) := by
        rw [← Real.rpow_natCast q d, ← Real.rpow_add hq_pos, Real.rpow_def_of_pos hq_pos]
        apply Real.exp_le_exp.mpr
        have h1 : Real.log q * ((d : ℝ) + -2 * σ * (d : ℝ)) =
            -(2 * κ) * ((d : ℝ) * Real.log q / L₂) := by
          rw [hσ_eq]; field_simp [hL₂_pos.ne']; ring
        rw [h1]
        have hrat : 1 ≤ (d : ℝ) * Real.log q / L₂ := (one_le_div hL₂_pos).mpr hdq_ge
        nlinarith
      have hconst : ∀ P ∈ Polynomial.monicIrreduciblesFinset F d,
          wFun P ≤ (1 + ε') * q ^ (-2 * σ * (d : ℝ)) / (δ * ((d : ℝ) - d₀) * Real.log q) +
            C * q ^ (-(d : ℝ) * (1 + δ)) := fun P hP ↦ by
        have hdP := (Polynomial.mem_monicIrreduciblesFinset.mp hP).2.2
        have hnot : ¬P.natDegree ≤ d₁ := by omega
        dsimp [wFun]; simp only [hnot, ↓reduceIte]; rw [ht_eq P hP]
        have hlogδ : Real.log δ = -(d₀ * σ * Real.log q) := by
          have hne : Real.log q ≠ 0 := hlogq.ne'
          rw [hd₀_eq, one_div, Real.log_inv]; dsimp [q] at hne ⊢
          field_simp [hσ_pos.ne', hne]
        have hlog_eq : Real.log (δ / q ^ (-(d : ℝ) * σ)) =
            ((d : ℝ) - d₀) * (σ * Real.log q) := by
          rw [Real.log_div hδ₀.ne' (Real.rpow_pos_of_pos hq_pos _).ne', Real.log_rpow hq_pos,
            hlogδ]; ring
        have hsq : (q ^ (-(d : ℝ) * σ)) ^ 2 = q ^ (-2 * σ * (d : ℝ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le]; congr 1; ring
        rw [hlog_eq, hsq]
        have hmain_le : (1 + ε') * q ^ (-2 * σ * (d : ℝ)) /
              (2 * δ * (((d : ℝ) - d₀) * (σ * Real.log q))) ≤
            (1 + ε') * q ^ (-2 * σ * (d : ℝ)) / (δ * ((d : ℝ) - d₀) * Real.log q) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          have h2σ : 1 ≤ 2 * σ := by linarith
          have hfac : 0 ≤ δ * ((d : ℝ) - d₀) * Real.log q := by positivity
          nlinarith
        have herr_le : C * (q ^ (-(d : ℝ) * σ)) ^ (2 / (1 - δ)) ≤
            C * q ^ (-(d : ℝ) * (1 + δ)) := by
          gcongr; rw [← Real.rpow_mul hq_pos.le]
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          have h1 : 1 + δ ≤ σ * (2 / (1 - δ)) := by
            have h12 : 1 + δ ≤ (1 / 2) * (2 / (1 - δ)) := by
              rw [show (1 / 2 : ℝ) * (2 / (1 - δ)) = 1 / (1 - δ) by ring,
                le_div_iff₀ (by linarith)]
              nlinarith only [hδ₀, hδ1]
            exact h12.trans (mul_le_mul_of_nonneg_right hσ_ge (by positivity))
          nlinarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
        linarith
      have hc2 : q ^ d * q ^ (-(d : ℝ) * (1 + δ)) = (q ^ (-δ)) ^ d := by
        rw [← Real.rpow_natCast q d, ← Real.rpow_add hq_pos,
          ← Real.rpow_natCast (q ^ (-δ)) d, ← Real.rpow_mul hq_pos.le]; congr 1; ring
      calc ∑ P ∈ Polynomial.monicIrreduciblesFinset F d, wFun P
          ≤ (q ^ d / (d : ℝ)) *
              ((1 + ε') * q ^ (-2 * σ * (d : ℝ)) / (δ * ((d : ℝ) - d₀) * Real.log q) +
                C * q ^ (-(d : ℝ) * (1 + δ))) := by
            have h := Finset.sum_le_sum hconst; rw [Finset.sum_const, nsmul_eq_mul] at h
            exact h.trans (mul_le_mul_of_nonneg_right hcnt (by positivity))
        _ = (q ^ d * q ^ (-2 * σ * (d : ℝ))) *
              (((1 + ε') / (δ * Real.log q)) * ((1 : ℝ) / ((d : ℝ) * ((d : ℝ) - d₀)))) +
              C * ((q ^ (-δ)) ^ d / (d : ℝ)) := by
            rw [mul_add, show q ^ d / (d : ℝ) *
                ((1 + ε') * q ^ (-2 * σ * (d : ℝ)) / (δ * ((d : ℝ) - d₀) * Real.log q)) =
                (q ^ d * q ^ (-2 * σ * (d : ℝ))) *
                  (((1 + ε') / (δ * Real.log q)) * (1 / ((d : ℝ) * ((d : ℝ) - d₀)))) by
              field_simp, show q ^ d / (d : ℝ) * (C * q ^ (-(d : ℝ) * (1 + δ))) =
                C * ((q ^ (-δ)) ^ d / (d : ℝ)) by rw [← hc2]; ring]
        _ ≤ Real.exp (-2 * κ) *
              (((1 + ε') / (δ * Real.log q)) * ((1 : ℝ) / ((d : ℝ) * ((d : ℝ) - d₀)))) +
              C * ((q ^ (-δ)) ^ d / (d : ℝ)) := by gcongr
        _ = ((1 + ε') * Real.exp (-2 * κ) / (δ * Real.log q)) *
              ((1 : ℝ) / ((d : ℝ) * ((d : ℝ) - d₀))) +
              C * ((q ^ (-δ)) ^ d / (d : ℝ)) := by ring
  rw [Finset.sum_ite, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    show (Finset.Icc 1 D).filter (fun d ↦ ¬d ≤ d₁) = Finset.Ioc d₁ D by
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega] at htot
  have hle1 : ∑ d ∈ (Finset.Icc 1 D).filter (· ≤ d₁), Real.sqrt q ^ d / (d : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 d₁, Real.sqrt q ^ d / (d : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
    (fun d hd ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢; omega)
    (fun _ _ _ ↦ by positivity)
  linarith

/-- **Sharp uniform global upper bound on generalized squarefree Gál sums $S_\sigma$**:
for every finite field `F`, compact upper bound `K ≥ 0`, and `ε > 0`, for all sufficiently large
`N`, every `κ ∈ [0, K]`, and every family `M ⊆ F[X]` of `N` monic squarefree polynomials,
with `σ = 1 / 2 + κ / ln_2 N`:
$$S_\sigma(M) / N \le \exp\!\left((2 e^{-\kappa} + \varepsilon)
  \sqrt{\frac{\ln N \ln_3 N}{\ln_2 N}}\right).$$ -/
theorem galSumSigma_sqf_upper_bound {F : Type*} [Field F] [Finite F]
    {K ε : ℝ} (_hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ κ : ℝ, 0 ≤ κ → κ ≤ K →
      ∀ M : Finset F[X], (∀ A ∈ M, A.Monic ∧ Squarefree A) → M.card = N →
      let σ : ℝ := 1 / 2 + κ / Real.log (Real.log N)
      galSumSigma σ M / (N : ℝ) ≤
        Real.exp ((2 * Real.exp (-κ) + ε) *
          Real.sqrt (Real.log N * Real.log (Real.log (Real.log N)) /
            Real.log (Real.log N))) := by
  classical
  set q : ℝ := (Nat.card F : ℝ)
  have hq_ge2 : (2 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast (Finite.one_lt_card (α := F))
  have hq_pos : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos (by linarith)
  set ε' : ℝ := min (ε / 8) (1 / 20)
  have hε'₀ : 0 < ε' := lt_min (by positivity) (by norm_num)
  have h8ε' : 8 * ε' ≤ ε := by linarith [min_le_left (ε / 8) (1 / 20)]
  set ε'' : ℝ := Real.exp (-K) * ε'
  have hε''₀ : 0 < ε'' := by positivity
  obtain ⟨c, hc₀, C, hC₀, δ₀, ⟨hδ₀_pos, hδ₀_le⟩, hsharp⟩ :=
    twoByTwo_lp_lqp_sharp hε'₀ ((min_le_right _ _).trans_lt (by norm_num))
  set K₀ : ℝ := max 2 (2 * Real.log (1 / c) / Real.log q + 2)
  have hK₀_ge2 : 2 ≤ K₀ := le_max_left _ _
  set Aq : ℝ := q ^ ((K₀ + 2) / 2) / (Real.sqrt q - 1)
  set T₁ : ℝ := max (625 ^ 5) (1 / δ₀ ^ 2)
  set T₂ : ℝ := max ((K₀ + 1) * Real.log q) (2 * K)
  set T₃ : ℝ := max 1 (max (Aq * (1 + 2 * Real.log q) / ε'')
    (max (Real.log (4 / Real.log q) / ε') (C * (1 + Real.log q) / ε'')))
  set Rthr : ℝ := max 1 (max T₁ (max T₂ T₃))
  refine ⟨⌈Real.exp (Real.exp (Real.exp Rthr))⌉₊ + 1, fun N hN κ hκ0 hκK M hM hMcard ↦ ?_⟩
  intro σ
  have hN_gt : Real.exp (Real.exp (Real.exp Rthr)) < (N : ℝ) :=
    (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (by omega))
  set L₁ : ℝ := Real.log (N : ℝ); set L₂ : ℝ := Real.log L₁; set L₃ : ℝ := Real.log L₂
  have hL₁_gt : Real.exp (Real.exp Rthr) < L₁ := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hN_gt
  have hL₂_gt : Real.exp Rthr < L₂ := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hL₁_gt
  have hL₃_gt : Rthr < L₃ := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hL₂_gt
  have hL₂_pos : 0 < L₂ := (Real.exp_pos _).trans hL₂_gt
  have hL₁_pos : 0 < L₁ := (Real.exp_pos _).trans hL₁_gt
  have hN_pos : (0 : ℝ) < (N : ℝ) := (Real.exp_pos _).trans hN_gt
  have hL₃_lt_L₂ : L₃ < L₂ := by linarith [Real.log_le_sub_one_of_pos hL₂_pos]
  have hL₂_lt_L₁ : L₂ < L₁ := by linarith [Real.log_le_sub_one_of_pos hL₁_pos]
  have hL₃_ge_T₃ : T₃ ≤ L₃ :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL₃_gt.le
  have hL₂_ge_T₂ : T₂ ≤ L₂ :=
    (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL₃_gt.le).trans
      hL₃_lt_L₂.le
  have hL₁_ge_T₁ : T₁ ≤ L₁ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans hL₃_gt.le).trans
      (hL₃_lt_L₂.le.trans hL₂_lt_L₁.le)
  have hL₃_ge1 : 1 ≤ L₃ := (le_max_left _ _).trans hL₃_ge_T₃
  have hσ_ge : 1 / 2 ≤ σ := by dsimp [σ]; linarith [div_nonneg hκ0 hL₂_pos.le]
  have hσ_pos : 0 < σ := by linarith
  set Q : ℝ := Real.sqrt (L₁ * L₃ / L₂)
  set δ : ℝ := Real.exp (-κ) * Real.sqrt (L₃ / (L₁ * L₂))
  have hQ_pos : 0 < Q := Real.sqrt_pos.mpr (by positivity)
  have hδ_pos : 0 < δ := mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))
  have hexpκ_le1 : Real.exp (-κ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hδ_le_sqrt : δ ≤ Real.sqrt (L₃ / (L₁ * L₂)) :=
    mul_le_of_le_one_left (Real.sqrt_nonneg _) hexpκ_le1
  have hδ_le_δ₀ : δ ≤ δ₀ := by
    have hT := (le_max_right (625 ^ 5 : ℝ) (1 / δ₀ ^ 2)).trans hL₁_ge_T₁
    rw [div_le_iff₀ (by positivity)] at hT
    have h1 : L₃ / (L₁ * L₂) ≤ 1 / L₁ := by
      rw [div_le_div_iff₀ (by positivity) hL₁_pos]; nlinarith only [hL₃_lt_L₂, hL₁_pos]
    have h2 : 1 / L₁ ≤ δ₀ ^ 2 := by rw [div_le_iff₀ hL₁_pos]; linarith
    exact hδ_le_sqrt.trans ((Real.sqrt_le_sqrt (h1.trans h2)).trans_eq (Real.sqrt_sq hδ₀_pos.le))
  have hδ_lt1 : δ < 1 := hδ_le_δ₀.trans_lt (by linarith)
  have hδL₁ : δ * L₁ = Real.exp (-κ) * Q := by
    have hsqrt_L₁ : Real.sqrt (L₃ / (L₁ * L₂)) * L₁ = Q := by
      calc Real.sqrt (L₃ / (L₁ * L₂)) * L₁
          = Real.sqrt (L₃ / (L₁ * L₂)) * Real.sqrt (L₁ ^ 2) := by rw [Real.sqrt_sq hL₁_pos.le]
        _ = Real.sqrt (L₃ / (L₁ * L₂) * L₁ ^ 2) := (Real.sqrt_mul (by positivity) _).symm
        _ = Q := by dsimp [Q]; congr 1; field_simp
    dsimp [δ]; rw [mul_assoc, hsqrt_L₁]
  set Q' : ℝ := Real.exp κ * Q
  have hQ'_eq : L₃ / (δ * L₂) = Q' := by
    dsimp [δ, Q', Q]
    rw [div_eq_iff (by positivity)]
    have h1 : Real.sqrt (L₁ * L₃ / L₂) * Real.sqrt (L₃ / (L₁ * L₂)) = L₃ / L₂ := by
      rw [← Real.sqrt_mul (by positivity),
        show L₁ * L₃ / L₂ * (L₃ / (L₁ * L₂)) = (L₃ / L₂) ^ 2 by field_simp,
        Real.sqrt_sq (by positivity)]
    have h2 : Real.exp κ * Real.exp (-κ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc L₃ = (L₃ / L₂) * L₂ := by field_simp
      _ = (Real.exp κ * Real.exp (-κ)) *
            (Real.sqrt (L₁ * L₃ / L₂) * Real.sqrt (L₃ / (L₁ * L₂))) * L₂ := by
          rw [h1, h2, one_mul]
      _ = Real.exp κ * Real.sqrt (L₁ * L₃ / L₂) *
            (Real.exp (-κ) * Real.sqrt (L₃ / (L₁ * L₂)) * L₂) := by ring
  have hε''Q'_le : ε'' * Q' ≤ ε' * Q := by
    dsimp [ε'', Q']
    rw [show Real.exp (-K) * ε' * (Real.exp κ * Q) =
        (Real.exp (-K) * Real.exp κ) * (ε' * Q) by ring, ← Real.exp_add]
    exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by linarith))
  set D : ℕ := M.sup Polynomial.natDegree
  set S : Finset F[X] := (Finset.Icc 1 D).biUnion (Polynomial.monicIrreduciblesFinset F)
  have hS : ∀ P ∈ S, P.Monic ∧ Irreducible P := fun P hP ↦ by
    obtain ⟨_, _, hPd⟩ := Finset.mem_biUnion.mp hP
    exact ⟨(Polynomial.mem_monicIrreduciblesFinset.mp hPd).1,
      (Polynomial.mem_monicIrreduciblesFinset.mp hPd).2.1⟩
  have hMfac : ∀ A ∈ M, ∀ P : F[X], P.Monic → Irreducible P → P ∣ A → P ∈ S :=
    fun A hA P hPm hPi hPd ↦ Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr
      ⟨hPi.natDegree_pos, (Polynomial.natDegree_le_of_dvd hPd (hM A hA).1.ne_zero).trans
        (Finset.le_sup (f := Polynomial.natDegree) hA)⟩,
      Polynomial.mem_monicIrreduciblesFinset.mpr ⟨hPm, hPi, rfl⟩⟩
  set p : ℝ := 2 / (1 + δ); set p' : ℝ := 2 / (1 - δ)
  have hpq : p.HolderConjugate p' := Real.holderConjugate_iff.mpr
    ⟨by dsimp [p]; rw [one_lt_div (by linarith)]; linarith, by dsimp [p, p']; field_simp; ring⟩
  set d₀ : ℝ := Real.log (1 / δ) / (σ * Real.log q)
  have hlog_inv_δ : Real.log (1 / δ) = κ + (L₂ + L₃ - Real.log L₃) / 2 := by
    have h1 : 1 / δ = Real.exp κ * Real.sqrt (L₁ * L₂ / L₃) := by
      dsimp [δ]
      rw [one_div, mul_inv, ← Real.exp_neg, neg_neg, Real.sqrt_div (by positivity), inv_div,
        Real.sqrt_div (by positivity)]
    rw [h1, Real.log_mul (Real.exp_pos _).ne' (Real.sqrt_pos.mpr (by positivity)).ne',
      Real.log_exp, Real.sqrt_eq_rpow, Real.log_rpow (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_mul hL₁_pos.ne' hL₂_pos.ne']
    ring
  have hd₀_ge : L₂ / Real.log q ≤ d₀ := by
    dsimp [d₀]
    rw [div_le_div_iff₀ hlogq (mul_pos hσ_pos hlogq), hlog_inv_δ]
    have hσ_eq : σ = 1 / 2 + κ / L₂ := rfl
    have hσL₂ : σ * L₂ = L₂ / 2 + κ := by rw [hσ_eq]; field_simp [hL₂_pos.ne']
    have hL₃_sub : 0 ≤ L₃ - Real.log L₃ := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < L₃ by linarith)]
    rw [show L₂ * (σ * Real.log q) = (σ * L₂) * Real.log q by ring, hσL₂]
    exact mul_le_mul_of_nonneg_right (by linarith) hlogq.le
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ_pos).mpr hδ_lt1.le)
  have hd₀_2 : d₀ ≤ 2 * Real.log (1 / δ) / Real.log q := by
    dsimp [d₀]
    rw [div_le_div_iff₀ (mul_pos hσ_pos hlogq) hlogq,
      show 2 * Real.log (1 / δ) * (σ * Real.log q) = (2 * σ) * (Real.log (1 / δ) * Real.log q)
        by ring]
    exact le_mul_of_one_le_left (mul_nonneg hlog_nn hlogq.le) (by linarith)
  have hd₀_le : d₀ ≤ 3 * L₂ / Real.log q := by
    have hlog_le : Real.log (1 / δ) ≤ (3 / 2) * L₂ := by
      rw [hlog_inv_δ]
      have h2K : 2 * K ≤ L₂ := (le_max_right _ _).trans hL₂_ge_T₂
      have hlogL₃_nn : 0 ≤ Real.log L₃ := Real.log_nonneg hL₃_ge1
      linarith
    exact hd₀_2.trans (div_le_div_of_nonneg_right (by linarith) hlogq.le)
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (by positivity) hd₀_ge
  set d₁ : ℕ := ⌈d₀ + K₀⌉₊
  have hd₁_ge : d₀ + K₀ ≤ (d₁ : ℝ) := Nat.le_ceil _
  have hd₁_lt : (d₁ : ℝ) < d₀ + K₀ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hd₁_hi : (d₁ : ℝ) < 2 * Real.log (1 / δ) / Real.log q + K₀ + 1 := by linarith
  have hd₁_ge2 : 2 ≤ d₁ := by exact_mod_cast (show (2 : ℝ) ≤ (d₁ : ℝ) by linarith)
  have hd₁_le4 : (d₁ : ℝ) ≤ 4 * L₂ / Real.log q := by
    have hK₁ : K₀ + 1 ≤ L₂ / Real.log q :=
      (le_div_iff₀ hlogq).mpr ((le_max_left _ _).trans hL₂_ge_T₂)
    linarith [show 3 * L₂ / Real.log q + L₂ / Real.log q = 4 * L₂ / Real.log q by ring]
  let tFun : F[X] → ℝ := fun P ↦ (Polynomial.polyNorm P : ℝ) ^ (-σ)
  let wFun : F[X] → ℝ := fun P ↦ if P.natDegree ≤ d₁ then tFun P
    else (1 + ε') * tFun P ^ 2 / (2 * δ * Real.log (δ / tFun P)) + C * tFun P ^ p'
  have htFun_eq : ∀ P ∈ S, tFun P = q ^ (-(P.natDegree : ℝ) * σ) := fun P hP ↦ by
    dsimp [tFun]; rw [(hS P hP).1.polyNorm, Nat.cast_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hq_pos.le]; congr 1; ring
  have htFun_le_cδ : ∀ P ∈ S, d₁ < P.natDegree → tFun P ≤ c * δ := fun P hP hgt ↦ by
    rw [htFun_eq P hP, Real.rpow_def_of_pos hq_pos]
    have h1 : (d₁ : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hgt.le
    have h2 : 2 * Real.log (1 / c) / Real.log q ≤ K₀ := by
      linarith [le_max_right (2 : ℝ) (2 * Real.log (1 / c) / Real.log q + 2)]
    have hσK₀ : Real.log (1 / c) ≤ σ * K₀ * Real.log q := by
      have h2' : 2 * Real.log (1 / c) ≤ K₀ * Real.log q := (div_le_iff₀ hlogq).mp h2
      have hK₀q : 0 ≤ K₀ * Real.log q := mul_nonneg (by linarith) hlogq.le
      have h3' : (1 / 2 : ℝ) * (K₀ * Real.log q) ≤ σ * (K₀ * Real.log q) :=
        mul_le_mul_of_nonneg_right hσ_ge hK₀q
      linarith
    have hσd₀ : Real.log (1 / δ) = σ * d₀ * Real.log q := by
      dsimp [d₀]; field_simp [hσ_pos.ne', hlogq.ne']
    have h3 : Real.log (1 / δ) + Real.log (1 / c) ≤ (P.natDegree : ℝ) * σ * Real.log q := by
      have h4 : (d₀ + K₀) * (σ * Real.log q) ≤ (P.natDegree : ℝ) * (σ * Real.log q) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_pos hσ_pos hlogq).le
      linarith
    rw [one_div, Real.log_inv, one_div, Real.log_inv] at h3
    exact (Real.exp_le_exp.mpr (by rw [Real.log_mul hc₀.ne' hδ_pos.ne']; linarith)).trans
      (le_of_eq (Real.exp_log (mul_pos hc₀ hδ_pos)))
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let φ : F[X] → (Fin S.card → Bool) := fun A j ↦ decide ((e j).1 ∣ A)
  have hφ_inj : Set.InjOn φ M := fun A hA B hB hEq ↦
    sqf_dvd_indicator_injective hS ⟨(hM A hA).1, (hM A hA).2, hMfac A hA⟩
      ⟨(hM B hB).1, (hM B hB).2, hMfac B hB⟩
      (funext fun P ↦ by simpa [φ] using congrFun hEq (e.symm P))
  have htensor : galSumSigma σ M ≤ (∏ P ∈ S, Real.exp (wFun P)) * (N : ℝ) ^ (2 / p) := by
    have hgal_eq : galSumSigma σ M = ∑ x ∈ M.image φ, ∑ y ∈ M.image φ,
        (∏ j : Fin S.card, if x j = y j then (1 : ℝ) else tFun (e j).1) := by
      rw [galSumSigma_def, Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      rw [Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      rw [rpow_polyNorm_gcd_div_lcm_eq_prod hS (hM A hA).1 (hM A hA).2 (hMfac A hA)
        (hM B hB).1 (hM B hB).2 (hMfac B hB) σ, ← Finset.prod_coe_sort S, ← Equiv.prod_comp e]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [φ, tFun, decide_eq_decide]
    rw [hgal_eq, ← hMcard, ← Finset.card_image_of_injOn hφ_inj]
    have hb := tensor_indicator_sum_le hpq (fun j ↦ tFun (e j).1)
      (fun j ↦ Real.exp (wFun (e j).1))
      (fun j ↦ by rw [htFun_eq _ (e j).2]; positivity) (fun j ↦ (Real.exp_pos _).le)
      (fun j u₀ u₁ hu₀ hu₁ ↦ by
        dsimp only [wFun]; split_ifs with hdeg
        · exact twoByTwo_lp_lqp_le_exp hδ_pos hδ_lt1
            (by rw [htFun_eq _ (e j).2]; positivity) hu₀ hu₁
        · exact hsharp δ ⟨hδ_pos, hδ_le_δ₀⟩ (tFun (e j).1)
            ⟨by rw [htFun_eq _ (e j).2]; positivity, htFun_le_cδ _ (e j).2 (not_le.mp hdeg)⟩
            u₀ u₁ hu₀ hu₁) (M.image φ)
    rwa [show ∏ j : Fin S.card, Real.exp (wFun (e j).1) = ∏ P ∈ S, Real.exp (wFun P) by
      rw [← Finset.prod_coe_sort S, ← Equiv.prod_comp e]] at hb
  have hdiv_le : galSumSigma σ M / (N : ℝ) ≤ Real.exp (δ * L₁ + ∑ P ∈ S, wFun P) := by
    have hNpow : (N : ℝ) ^ (2 / p) / (N : ℝ) = Real.exp (δ * L₁) := by
      rw [show (N : ℝ) ^ (2 / p) / (N : ℝ) = (N : ℝ) ^ ((2 / p) - 1) by
          rw [Real.rpow_sub hN_pos, Real.rpow_one],
        show (2 / p) - 1 = δ by dsimp [p]; field_simp; ring, Real.rpow_def_of_pos hN_pos]
      congr 1; dsimp [L₁]; ring
    exact (div_le_div_of_nonneg_right htensor hN_pos.le).trans (by
      rw [mul_div_assoc, hNpow, ← Real.exp_sum, ← Real.exp_add, add_comm])
  refine hdiv_le.trans (Real.exp_le_exp.mpr ?_)
  have hsum_deg := gal_deg_sum_sigma_le (F := F) (D := D) (d₁ := d₁) hδ_pos hδ_lt1 hκ0 hL₂_pos rfl
    hd₀_ge (by linarith) hε'₀ hC₀ rfl
  have hS₁ : ∑ d ∈ Finset.Icc 1 d₁, Real.sqrt q ^ d / (d : ℝ) ≤ ε' * Q :=
    (gal_small_deg_bound hq_ge2 hK₀_ge2 ((le_max_left _ _).trans hL₁_ge_T₁) hL₂_pos hL₃_ge1
      hL₃_lt_L₂ rfl hδ_pos hδ_le_sqrt hQ'_eq hε''₀ hd₁_ge2 (hd₀_ge.trans (by linarith)) hd₁_hi
      (((le_max_left _ _).trans (le_max_right _ _)).trans hL₃_ge_T₃)).trans hε''Q'_le
  have hS₂ : ((1 + ε') * Real.exp (-2 * κ) / (δ * Real.log q)) *
      (∑ d ∈ Finset.Ioc d₁ D, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - d₀))) ≤
      (Real.exp (-κ) + 3 * ε') * Q := by
    have hlogd₁ : Real.log (d₁ : ℝ) ≤ (1 + ε') * L₃ := by
      have hL₃_S2 : Real.log (4 / Real.log q) / ε' ≤ L₃ :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL₃_ge_T₃
      rw [div_le_iff₀ hε'₀] at hL₃_S2
      have hd₁_mul : (d₁ : ℝ) ≤ L₂ * (4 / Real.log q) := by
        linarith [hd₁_le4, show 4 * L₂ / Real.log q = L₂ * (4 / Real.log q) by ring]
      exact (Real.log_le_log (by positivity) hd₁_mul).trans
        (by rw [Real.log_mul hL₂_pos.ne' (by positivity)]; linarith)
    have hd₀q : L₂ ≤ d₀ * Real.log q := (div_le_iff₀ hlogq).mp hd₀_ge
    have hexp_mul : Real.exp (-2 * κ) * Q' = Real.exp (-κ) * Q := by
      dsimp [Q']; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    calc ((1 + ε') * Real.exp (-2 * κ) / (δ * Real.log q)) *
          (∑ d ∈ Finset.Ioc d₁ D, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - d₀)))
        ≤ ((1 + ε') * Real.exp (-2 * κ) / (δ * Real.log q)) * (Real.log (d₁ : ℝ) / d₀) := by
          gcongr; exact sum_Ioc_inv_mul_sub_le hd₀_pos (by linarith [Nat.floor_le hd₀_pos.le])
      _ = (1 + ε') * Real.exp (-2 * κ) * Real.log (d₁ : ℝ) / (δ * (d₀ * Real.log q)) := by ring
      _ ≤ (1 + ε') * Real.exp (-2 * κ) * ((1 + ε') * L₃) / (δ * L₂) := by gcongr
      _ = (1 + ε') ^ 2 * (Real.exp (-2 * κ) * (L₃ / (δ * L₂))) := by ring
      _ = (1 + ε') ^ 2 * (Real.exp (-κ) * Q) := by rw [hQ'_eq, hexp_mul]
      _ ≤ (Real.exp (-κ) + 3 * ε') * Q := by
          have hsq : (1 + ε') ^ 2 ≤ 1 + 3 * ε' := by
            nlinarith only [hε'₀, min_le_right (ε / 8) (1 / 20)]
          have h1 : (1 + ε') ^ 2 * Real.exp (-κ) ≤ Real.exp (-κ) + 3 * ε' := by
            nlinarith only [hsq, hexpκ_le1, Real.exp_pos (-κ), hε'₀]
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h1 hQ_pos.le
  have hS₃ : C * (∑ d ∈ Finset.Ioc d₁ D, (q ^ (-δ)) ^ d / (d : ℝ)) ≤ ε' * Q :=
    (gal_large_deg_err_bound hq_ge2 hδ_pos hδ_lt1 hL₂_pos (by linarith) hQ'_eq hε''₀ hC₀
      (hd₀_ge.trans (by linarith))
      (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
        hL₃_ge_T₃)).trans hε''Q'_le
  have h5ε' : (2 * Real.exp (-κ) + 5 * ε') * Q ≤ (2 * Real.exp (-κ) + ε) * Q := by
    gcongr; linarith
  linarith

/-- Uniform corollary for the generalized squarefree extremal function `gammaSupSqfSigma`. -/
theorem gammaSupSqfSigma_le_exp {F : Type*} [Field F] [Finite F]
    {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ κ : ℝ, 0 ≤ κ → κ ≤ K →
      gammaSupSqfSigma F (1 / 2 + κ / Real.log (Real.log N)) N ≤
        Real.exp ((2 * Real.exp (-κ) + ε) *
          Real.sqrt (Real.log N * Real.log (Real.log (Real.log N)) /
            Real.log (Real.log N))) := by
  obtain ⟨N₀, hN₀⟩ := galSumSigma_sqf_upper_bound (F := F) hK hε
  exact ⟨N₀, fun N hN κ hκ0 hκK ↦
    Real.sSup_le (by rintro x ⟨M, hM, hcard, rfl⟩; exact hN₀ N hN κ hκ0 hκK M hM hcard)
      (Real.exp_pos _).le⟩

/-- **Refutation of Proposition 3.1 (`arXiv:2609.18452v3`, `New_version.tex`) for EVERY `κ ≥ 0`
and EVERY finite field `F`**: for every `κ ≥ 0`, there is a positive gap `c > 0` such that for all
sufficiently large `N`, every family `M ⊆ F[X]` of `N` monic squarefree polynomials satisfies
`S_σ(M) / N < exp((e^{-κ} C_prop - c) √(ln N ln_3 N / ln_2 N))` with `σ = 1/2 + κ / ln_2 N`. -/
theorem prop31_refutation_sigma {F : Type*} [Field F] [Finite F] {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ M : Finset F[X],
      (∀ A ∈ M, A.Monic ∧ Squarefree A) → M.card = N →
      galSumSigma (1 / 2 + κ / Real.log (Real.log N)) M / (N : ℝ) <
        Real.exp ((Real.exp (-κ) *
          Real.sqrt ((Real.sqrt (Nat.card F) + 1) / (Real.sqrt (Nat.card F) - 1) *
            Real.log (Nat.card F)) - c) *
          Real.sqrt (Real.log N * Real.log (Real.log (Real.log N)) / Real.log (Real.log N))) := by
  set Cprop := Real.sqrt ((Real.sqrt (Nat.card F) + 1) / (Real.sqrt (Nat.card F) - 1) *
    Real.log (Nat.card F))
  have hc : 0 < Real.exp (-κ) * (Cprop - 2) / 3 := by
    have hgt := prop31_const_gt_two F
    have hexp := Real.exp_pos (-κ)
    nlinarith
  obtain ⟨N₁, hN₁⟩ := galSumSigma_sqf_upper_bound (F := F) hκ hc
  exact ⟨Real.exp (-κ) * (Cprop - 2) / 3, hc,
    max N₁ (⌈Real.exp (Real.exp (Real.exp 1))⌉₊ + 1),
    fun N hN M hM hcard ↦ (hN₁ N ((le_max_left _ _).trans hN) κ hκ le_rfl M hM hcard).trans_lt
      (Real.exp_strictMono (mul_lt_mul_of_pos_right (by linarith)
        (gal_scale_pos ((le_max_right N₁ _).trans hN))))⟩

/-- Supremum version of `prop31_refutation_sigma` for `gammaSupSqfSigma`. -/
theorem gammaSupSqfSigma_lt_prop31_exp {F : Type*} [Field F] [Finite F] {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀,
      gammaSupSqfSigma F (1 / 2 + κ / Real.log (Real.log N)) N <
        Real.exp ((Real.exp (-κ) *
          Real.sqrt ((Real.sqrt (Nat.card F) + 1) / (Real.sqrt (Nat.card F) - 1) *
            Real.log (Nat.card F)) - c) *
          Real.sqrt (Real.log N * Real.log (Real.log (Real.log N)) / Real.log (Real.log N))) := by
  set Cprop := Real.sqrt ((Real.sqrt (Nat.card F) + 1) / (Real.sqrt (Nat.card F) - 1) *
    Real.log (Nat.card F))
  have hc : 0 < Real.exp (-κ) * (Cprop - 2) / 3 := by
    have hgt := prop31_const_gt_two F
    have hexp := Real.exp_pos (-κ)
    nlinarith
  obtain ⟨N₁, hN₁⟩ := gammaSupSqfSigma_le_exp (F := F) hκ hc
  exact ⟨Real.exp (-κ) * (Cprop - 2) / 3, hc,
    max N₁ (⌈Real.exp (Real.exp (Real.exp 1))⌉₊ + 1), fun N hN ↦
    (hN₁ N ((le_max_left _ _).trans hN) κ hκ le_rfl).trans_lt
      (Real.exp_strictMono (mul_lt_mul_of_pos_right (by linarith)
        (gal_scale_pos ((le_max_right N₁ _).trans hN))))⟩

end Papers.arxiv_2609_18452
