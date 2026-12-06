module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Gu, Minh Quang Nguyên, "An explicit
   power-saving bound for Sárközy's Theorem on shifted primes, assuming GRH",
   arXiv:2609.14471v4, https://arxiv.org/abs/2609.14471. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Papers.arxiv_2609_14471.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fejér Kernel, Triple Geometric Tails, and Divisor Moments for `arXiv:2609.14471v4`

This module formalizes Appendix A `Lemmas A.3, A.4, and A.5` together with the explicit lower-cutoff
counterexample for the proof of Lemma 5.1 (line 718 of `conditional_paper_v4.tex`).

## Main declarations

- `Papers.arxiv_2609_14471.fejer_cos_sum_eq_of_sin_ne_zero`,
  `Papers.arxiv_2609_14471.fejer_cos_sum_ge_neg_half`,
  `Papers.arxiv_2609_14471.norm_sum_fejer_stdExp_le_expSumCap`,
  `Papers.arxiv_2609_14471.norm_sum_fejerWeight_stdExp_le_expSumCap`:
  Fejér kernel cosine identity, unconditional lower bound $\ge -1/2$, and exponential cap.
- `Papers.arxiv_2609_14471.fejer_avg_cutoff_counterexample`:
  Counterexample showing that the lower-cutoff assertion $\Phi_{\mathrm{avg}}(n) =
  \widetilde{\Phi}_{\mathrm{avg}}(n)$ for $n \le N - L$ fails at $n = 1$.
- `Papers.arxiv_2609_14471.summable_rpow_cube`,
  `Papers.arxiv_2609_14471.tsum_inv_rpow_cube_tail`:
  Exact tail formula for triple geometric sums.
- `Papers.arxiv_2609_14471.sum_mu_sq_tau_rpow_div_le`:
  Logarithmic bound for squarefree divisor-moment sums.

## Source correspondence

- `conditional_paper_v4.tex`, Appendix A (lines 1521–1568)
  and Lemma 5.1 proof line 718.

## Formalization Notes

- Proof of Lemma 5.1 (line 718) overlooks the lower cutoff $t \le 0$ of $w(t)$
  (`fejer_avg_cutoff_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2609_14471

open scoped BigOperators

/-! ### Fejér kernel identities and exponential-sum bounds -/

private lemma sum_range_normSq_stdExp_eq (N : ℕ) (hN : 1 ≤ N) (β : ℝ) :
    ((1 / (N : ℝ)) * ‖∑ m ∈ Finset.range N, CircleMethod.stdExp ((m : ℝ) * β)‖ ^ 2) =
      1 + 2 * ∑ k ∈ Finset.Icc 1 N, (1 - (k : ℝ) / N) * Real.cos (2 * Real.pi * β * k) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let S : ℂ := ∑ m ∈ Finset.range N, CircleMethod.stdExp ((m : ℝ) * β)
  have hnorm_c : ((‖S‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N,
        CircleMethod.stdExp ((((p.1 : ℤ) - p.2 : ℤ) : ℝ) * β) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
    simp only [S, map_sum, ← Complex.star_def, CircleMethod.star_stdExp]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← CircleMethod.stdExp_add]
    congr 1
    push_cast; ring
  have hre : ‖S‖ ^ 2 = ∑ p ∈ Finset.range N ×ˢ Finset.range N,
      Real.cos (2 * Real.pi * β * ((p.1 : ℤ) - p.2 : ℤ)) := by
    have hc := congrArg Complex.re hnorm_c
    rw [Complex.ofReal_re] at hc
    rw [hc, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [CircleMethod.stdExp_def]
    have harg : (2 : ℂ) * Real.pi * Complex.I *
        (((((p.1 : ℤ) - p.2 : ℤ) : ℝ) * β : ℝ) : ℂ) =
        (((2 * Real.pi * β * ((p.1 : ℤ) - p.2 : ℤ) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have hpair : ∀ k ∈ Finset.Icc 1 N,
      (∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter
          (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = (k : ℤ)), (1 : ℝ)) = (N : ℝ) - k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have heq : (Finset.range N ×ˢ Finset.range N).filter
        (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = (k : ℤ)) =
        (Finset.range (N - k)).image (fun j ↦ (j + k, j)) := by
      ext ⟨m, n⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm, _⟩, hdiff⟩
        have hm' : (m : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr hm
        have hmn : (m : ℤ) - (n : ℤ) = (k : ℤ) := hdiff
        exact ⟨n, by omega, Prod.ext (by omega) rfl⟩
      · rintro ⟨j, hj, hmn⟩
        rcases Prod.ext_iff.mp hmn with ⟨rfl, rfl⟩
        exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, heq, Finset.card_image_of_injective _
      (fun j₁ j₂ h ↦ (Prod.ext_iff.mp h).2), Finset.card_range, Nat.cast_sub hk.2]
  have hdiag : (∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter
      (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = 0), (1 : ℝ)) = N := by
    have heq : (Finset.range N ×ˢ Finset.range N).filter
        (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = 0) =
        (Finset.range N).image (fun j ↦ (j, j)) := by
      ext ⟨m, n⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm, _⟩, hdiff⟩
        exact ⟨m, hm, Prod.ext rfl (by omega)⟩
      · rintro ⟨j, hj, hmn⟩
        rcases Prod.ext_iff.mp hmn with ⟨rfl, rfl⟩
        exact ⟨⟨hj, hj⟩, sub_self _⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, heq, Finset.card_image_of_injective _
      (fun j₁ j₂ h ↦ (Prod.ext_iff.mp h).1), Finset.card_range]
  have hneg : ∀ k ∈ Finset.Icc 1 N,
      (∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter
          (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = -(k : ℤ)), (1 : ℝ)) = (N : ℝ) - k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have heq : (Finset.range N ×ˢ Finset.range N).filter
        (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = -(k : ℤ)) =
        (Finset.range (N - k)).image (fun j ↦ (j, j + k)) := by
      ext ⟨m, n⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨_, hn⟩, hdiff⟩
        have hn' : (n : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr hn
        have hmn : (m : ℤ) - (n : ℤ) = -(k : ℤ) := hdiff
        exact ⟨m, by omega, Prod.ext rfl (by omega)⟩
      · rintro ⟨j, hj, hmn⟩
        rcases Prod.ext_iff.mp hmn with ⟨rfl, rfl⟩
        exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, heq, Finset.card_image_of_injective _
      (fun j₁ j₂ h ↦ (Prod.ext_iff.mp h).1), Finset.card_range, Nat.cast_sub hk.2]
  have hfib : (∑ p ∈ Finset.range N ×ˢ Finset.range N,
        Real.cos (2 * Real.pi * β * ((p.1 : ℤ) - p.2 : ℤ))) =
      (N : ℝ) + 2 * ∑ k ∈ Finset.Icc 1 N, ((N : ℝ) - k) * Real.cos (2 * Real.pi * β * k) := by
    let g : ℤ → ℝ := fun d ↦ Real.cos (2 * Real.pi * β * d)
    have hcov : Finset.range N ×ˢ Finset.range N =
        (Finset.Icc (-(N : ℤ)) (N : ℤ)).biUnion
          (fun d ↦ (Finset.range N ×ˢ Finset.range N).filter
            (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = d)) := by
      ext ⟨m, n⟩
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_Icc]
      constructor
      · intro ⟨hm, hn⟩
        exact ⟨(m : ℤ) - n, ⟨by omega, by omega⟩, ⟨hm, hn⟩, rfl⟩
      · rintro ⟨_, _, hmn, _⟩
        exact hmn
    have hdisj : (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ).PairwiseDisjoint
        (fun d ↦ (Finset.range N ×ˢ Finset.range N).filter
          (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = d)) := by
      intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rw [Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.2.symm.trans hp₂.2)
    calc ∑ p ∈ Finset.range N ×ˢ Finset.range N, g ((p.1 : ℤ) - p.2)
        = ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter
              (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = d), g d := by
          conv_lhs => rw [hcov]
          rw [Finset.sum_biUnion hdisj]
          refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
          rw [(Finset.mem_filter.mp hp).2]
      _ = ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter
              (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = d), (1 : ℝ)) * g d := by
          refine Finset.sum_congr rfl fun d _ ↦ by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (N : ℝ) + ∑ k ∈ Finset.Icc 1 N, ((N : ℝ) - k) * g k +
            ∑ k ∈ Finset.Icc 1 N, ((N : ℝ) - k) * g (-k) := by
          have hIcc_split : Finset.Icc (-(N : ℤ)) (N : ℤ) =
              insert 0 ((Finset.Icc 1 N).image Nat.cast ∪
                (Finset.Icc 1 N).image (fun k : ℕ ↦ -(k : ℤ))) := by
            ext d
            simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
            constructor
            · intro ⟨hd1, hd2⟩
              rcases lt_trichotomy d 0 with hlt | rfl | hgt
              · right; right; exact ⟨(-d).toNat, ⟨by omega, by omega⟩, by omega⟩
              · left; rfl
              · right; left; exact ⟨d.toNat, ⟨by omega, by omega⟩, by omega⟩
            · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
          have hdisj_pos_neg : Disjoint ((Finset.Icc 1 N).image Nat.cast)
              ((Finset.Icc 1 N).image (fun k : ℕ ↦ -(k : ℤ))) := by
            rw [Finset.disjoint_left]
            intro d hd₁ hd₂
            rcases Finset.mem_image.mp hd₁ with ⟨k₁, hk₁, rfl⟩
            rcases Finset.mem_image.mp hd₂ with ⟨k₂, hk₂, h⟩
            rw [Finset.mem_Icc] at hk₁ hk₂
            omega
          have hnot0 : (0 : ℤ) ∉ ((Finset.Icc 1 N).image Nat.cast ∪
              (Finset.Icc 1 N).image (fun k : ℕ ↦ -(k : ℤ))) := by
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists,
              not_and]
            constructor <;> intro k hk <;> omega
          rw [hIcc_split, Finset.sum_insert hnot0, Finset.sum_union hdisj_pos_neg]
          have hg0 : g 0 = 1 := by simp [g]
          rw [hdiag, hg0, mul_one]
          rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ Int.natCast_inj.mp h),
            Finset.sum_image (fun k₁ _ k₂ _ h ↦ by omega)]
          have hp1 : ∑ k ∈ Finset.Icc 1 N,
              (∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter
                (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = k), (1 : ℝ)) * g k =
              ∑ k ∈ Finset.Icc 1 N, ((N : ℝ) - k) * g k :=
            Finset.sum_congr rfl fun k hk ↦ by rw [hpair k hk]
          have hp2 : ∑ k ∈ Finset.Icc 1 N,
              (∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter
                (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = -(k : ℤ)), (1 : ℝ)) * g (-k) =
              ∑ k ∈ Finset.Icc 1 N, ((N : ℝ) - k) * g (-k) :=
            Finset.sum_congr rfl fun k hk ↦ by rw [hneg k hk]
          rw [hp1, hp2, add_assoc]
      _ = (N : ℝ) + 2 * ∑ k ∈ Finset.Icc 1 N, ((N : ℝ) - k) * Real.cos (2 * Real.pi * β * k) := by
          have heven : ∑ k ∈ Finset.Icc 1 N, ((N : ℝ) - k) * g (-k) =
              ∑ k ∈ Finset.Icc 1 N, ((N : ℝ) - k) * g k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [g, Int.cast_neg, mul_neg, Real.cos_neg]
          rw [heven]
          dsimp only [g]
          push_cast
          ring
  rw [hre, hfib, mul_add, one_div, inv_mul_cancel₀ hN_ne]
  congr 1
  rw [show (N : ℝ)⁻¹ * (2 * ∑ k ∈ Finset.Icc 1 N, ((N : ℝ) - k) * Real.cos (2 * Real.pi * β * k)) =
      2 * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, ((N : ℝ) - k) * Real.cos (2 * Real.pi * β * k)) by
    ring]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  field_simp [hN_ne]

/-- Fejér cosine kernel identity: for $\sin(\pi \beta) \ne 0$ and $N \ge 1$,
$\sum_{n=1}^N (1 - n/N)\cos(2\pi \beta n) =
\frac{1}{2N} \left(\frac{\sin(\pi \beta N)}{\sin(\pi \beta)}\right)^2 - \frac{1}{2}$. -/
theorem fejer_cos_sum_eq_of_sin_ne_zero {N : ℕ} (hN : 1 ≤ N) {β : ℝ}
    (hsin : Real.sin (Real.pi * β) ≠ 0) :
    ∑ n ∈ Finset.Icc 1 N, (1 - (n : ℝ) / N) * Real.cos (2 * Real.pi * β * n) =
      (Real.sin (Real.pi * β * N) / Real.sin (Real.pi * β)) ^ 2 / (2 * N) - 1 / 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hnorm_sub : ∀ θ : ℝ, ‖CircleMethod.stdExp θ - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
    intro θ
    have hsplit : CircleMethod.stdExp θ - 1 =
        Complex.exp (↑(Real.pi * θ) * Complex.I) *
          (Complex.exp (↑(Real.pi * θ) * Complex.I) -
            Complex.exp (↑(-(Real.pi * θ)) * Complex.I)) := by
      rw [CircleMethod.stdExp_def, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      · congr 1; push_cast; ring
      · simp
    have hsin_eq : Complex.exp (↑(Real.pi * θ) * Complex.I) -
          Complex.exp (↑(-(Real.pi * θ)) * Complex.I) =
        ↑(2 * Real.sin (Real.pi * θ)) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hsplit, hsin_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos two_pos]
  have hne1 : CircleMethod.stdExp β ≠ 1 := by
    intro h1
    have h0 : ‖CircleMethod.stdExp β - 1‖ = 0 := by simp [h1]
    rw [hnorm_sub β] at h0
    exact hsin (abs_eq_zero.mp (by linarith))
  have hgeom : ∑ m ∈ Finset.range N, CircleMethod.stdExp ((m : ℝ) * β) =
      (CircleMethod.stdExp ((N : ℝ) * β) - 1) / (CircleMethod.stdExp β - 1) := by
    have hpow : ∑ m ∈ Finset.range N, CircleMethod.stdExp ((m : ℝ) * β) =
        ∑ m ∈ Finset.range N, CircleMethod.stdExp β ^ m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [CircleMethod.stdExp_nat_mul]
    rw [hpow, geom_sum_eq hne1, ← CircleMethod.stdExp_nat_mul]
  have hnorm_eq : ‖∑ m ∈ Finset.range N, CircleMethod.stdExp ((m : ℝ) * β)‖ ^ 2 =
      (Real.sin (Real.pi * β * N) / Real.sin (Real.pi * β)) ^ 2 := by
    rw [hgeom, norm_div, hnorm_sub ((N : ℝ) * β), hnorm_sub β]
    have h2 : (2 * |Real.sin (Real.pi * ((N : ℝ) * β))|) / (2 * |Real.sin (Real.pi * β)|) =
        |Real.sin (Real.pi * β * N)| / |Real.sin (Real.pi * β)| := by
      rw [show Real.pi * ((N : ℝ) * β) = Real.pi * β * N by ring]
      field_simp
    rw [h2, ← abs_div, sq_abs]
  have hsq := sum_range_normSq_stdExp_eq N hN β
  rw [hnorm_eq] at hsq
  have hmul_div : (1 / (N : ℝ)) * (Real.sin (Real.pi * β * N) / Real.sin (Real.pi * β)) ^ 2 =
      2 * ((Real.sin (Real.pi * β * N) / Real.sin (Real.pi * β)) ^ 2 / (2 * N)) := by
    ring
  linarith

/-- Unconditional Fejér cosine kernel lower bound: for every $N \in \mathbb{N}$ and
$\beta \in \mathbb{R}$,
$-\frac{1}{2} \le \sum_{n=1}^N (1 - n/N)\cos(2\pi \beta n)$. -/
theorem fejer_cos_sum_ge_neg_half (N : ℕ) (β : ℝ) :
    -(1 / 2 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (1 - (n : ℝ) / N) * Real.cos (2 * Real.pi * β * n) := by
  by_cases hN : 1 ≤ N
  · have hsq := sum_range_normSq_stdExp_eq N hN β
    have hnn : 0 ≤ (1 / (N : ℝ)) *
        ‖∑ m ∈ Finset.range N, CircleMethod.stdExp ((m : ℝ) * β)‖ ^ 2 := by positivity
    linarith
  · have : N = 0 := by omega
    subst this
    norm_num

/-- Fejér exponential sum bound: for $N \ge 1$ and $\beta \in \mathbb{R}$,
$\left\|\sum_{n=1}^N \left(1 - \frac{n}{N}\right) e(n\beta)\right\| \le \kappa(N, \beta)$. -/
theorem norm_sum_fejer_stdExp_le_expSumCap {N : ℕ} (hN : 1 ≤ N) (β : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 N, ((1 - (n : ℝ) / N : ℝ) : ℂ) * CircleMethod.stdExp (n * β)‖ ≤
      Real.expSumCap (N : ℝ) β := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have habel : (∑ n ∈ Finset.Icc 1 N,
        ((1 - (n : ℝ) / N : ℝ) : ℂ) * CircleMethod.stdExp (n * β)) =
      (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N,
        ∑ n ∈ Finset.Ioc (0 : ℤ) (k : ℤ), CircleMethod.stdExp (n * β) := by
    have hsum_eq : (∑ k ∈ Finset.range N,
          ∑ n ∈ Finset.Ioc (0 : ℤ) (k : ℤ), CircleMethod.stdExp (n * β)) =
        ∑ n ∈ Finset.Icc 1 N, ((N - n : ℕ) : ℂ) * CircleMethod.stdExp (n * β) := by
      have hsub : ∀ k ∈ Finset.range N,
          ∑ n ∈ Finset.Ioc (0 : ℤ) (k : ℤ), CircleMethod.stdExp (n * β) =
            ∑ n ∈ Finset.Icc 1 N, if n ≤ k then CircleMethod.stdExp ((n : ℝ) * β) else 0 := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij Int.toNat ?_ ?_ ?_ ?_
        · intro n hn
          rw [Finset.mem_Ioc] at hn
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n₁ hn₁ n₂ hn₂ h
          rw [Finset.mem_coe, Finset.mem_Ioc] at hn₁ hn₂
          omega
        · intro m hm
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
          exact ⟨(m : ℤ), Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩), rfl⟩
        · intro n hn
          rw [Finset.mem_Ioc] at hn
          have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hn.1.le
          rw [hcast]
      calc ∑ k ∈ Finset.range N, ∑ n ∈ Finset.Ioc (0 : ℤ) (k : ℤ), CircleMethod.stdExp (n * β)
          = ∑ k ∈ Finset.range N, ∑ n ∈ Finset.Icc 1 N,
              if n ≤ k then CircleMethod.stdExp ((n : ℝ) * β) else 0 :=
            Finset.sum_congr rfl hsub
        _ = ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range N,
              if n ≤ k then CircleMethod.stdExp ((n : ℝ) * β) else 0 := Finset.sum_comm
        _ = ∑ n ∈ Finset.Icc 1 N, ((N - n : ℕ) : ℂ) * CircleMethod.stdExp (n * β) := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [Finset.mem_Icc] at hn
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hfilt : (Finset.range N).filter (n ≤ ·) = Finset.Ico n N := by
              ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
            rw [hfilt, Nat.card_Ico]
    rw [hsum_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [← mul_assoc]
    congr 1
    rw [Nat.cast_sub hn.2]
    push_cast
    field_simp [hN_ne]
  rw [habel, norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N,
          ∑ n ∈ Finset.Ioc (0 : ℤ) (k : ℤ), CircleMethod.stdExp (n * β)‖
      ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          ‖∑ n ∈ Finset.Ioc (0 : ℤ) (k : ℤ), CircleMethod.stdExp (n * β)‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, Real.expSumCap (N : ℝ) β := by
        gcongr with k hk
        have hk_le : (k : ℝ) ≤ N := by
          have := Finset.mem_range.mp hk
          exact_mod_cast (by omega : k ≤ N)
        refine (CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (Nat.cast_nonneg k) β).trans ?_
        simpa using Real.expSumCap_mono_left hk_le β
    _ = (N : ℝ)⁻¹ * ((N : ℝ) * Real.expSumCap (N : ℝ) β) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = Real.expSumCap (N : ℝ) β := inv_mul_cancel_left₀ hN_pos.ne' _

/-- `fejerWeight` variant of `norm_sum_fejer_stdExp_le_expSumCap`. -/
theorem norm_sum_fejerWeight_stdExp_le_expSumCap {N : ℕ} (hN : 1 ≤ N) (β : ℝ) :
    ‖CircleMethod.trigPoly (fun n ↦ (fejerWeight N n : ℂ)) 0 N β‖ ≤
      Real.expSumCap (N : ℝ) β := by
  have heq : CircleMethod.trigPoly (fun n ↦ (fejerWeight N n : ℂ)) 0 N β =
      ∑ n ∈ Finset.Icc 1 N, ((1 - (n : ℝ) / N : ℝ) : ℂ) * CircleMethod.stdExp (n * β) := by
    rw [CircleMethod.trigPoly_def, Ioc_zero_eq_Icc_one]
    refine Finset.sum_nbij Int.toNat ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn ⊢
      omega
    · intro n₁ hn₁ n₂ hn₂ h
      rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
      omega
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_Icc] at hm
      exact ⟨(m : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), rfl⟩
    · intro n hn
      rw [Finset.mem_Icc] at hn
      rw [fejerWeight_of_mem hn.1 hn.2]
      have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [hcast]
  rw [heq]
  exact norm_sum_fejer_stdExp_le_expSumCap hN β

/-! ### Erratum 2: Lower-cutoff counterexample for Lemma 5.1 proof (line 718) -/

/-- Counterexample demonstrating that the cutoff equality $\Phi(t) = \widetilde{\Phi}(t)$ fails
at $t = 0$, causing the short-interval averages $\Phi_{\mathrm{avg}}(n)$ and
$\widetilde{\Phi}_{\mathrm{avg}}(n)$ to differ at $n = 1 \le N - L$: for $N = 4$, $Q = 2$,
$L = N/Q^2 = 1$, and $\beta = 0$, one has $\Phi(0) = 0 \ne 1 = \widetilde{\Phi}(0)$ and
$\Phi_{\mathrm{avg}}(1) = 5/12 \ne 3/4 = \widetilde{\Phi}_{\mathrm{avg}}(1)$. -/
theorem fejer_avg_cutoff_counterexample :
    let N : ℕ := 4
    let Q : ℕ := 2
    let L : ℤ := (N : ℤ) / (Q : ℤ) ^ 2
    let β : ℝ := 0
    let Phi : ℤ → ℂ := fun t ↦ (fejerWeight N t : ℂ) * CircleMethod.stdExp (t * β)
    let PhiTilde : ℤ → ℂ := fun t ↦ ((1 - (t : ℝ) / N : ℝ) : ℂ) * CircleMethod.stdExp (t * β)
    let PhiAvg : ℤ → ℂ := fun n ↦
      (1 / ((2 * L + 1 : ℤ) : ℂ)) * ∑ h ∈ Finset.Icc (-L) L, Phi (n + h)
    let PhiTildeAvg : ℤ → ℂ := fun n ↦
      (1 / ((2 * L + 1 : ℤ) : ℂ)) * ∑ h ∈ Finset.Icc (-L) L, PhiTilde (n + h)
    L = 1 ∧ (1 : ℤ) ≤ (N : ℤ) - L ∧ Phi 0 ≠ PhiTilde 0 ∧ PhiAvg 1 ≠ PhiTildeAvg 1 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · simp
  · have hIcc : Finset.Icc (-1 : ℤ) 1 = ({-1, 0, 1} : Finset ℤ) := by decide
    simp only [mul_zero, CircleMethod.stdExp_zero, mul_one]
    norm_num [hIcc, fejerWeight_def]

/-! ### Triple geometric tail identity -/

private lemma two_mul_sum_range_succ_eq (s : ℕ) :
    2 * ∑ k ∈ Finset.range (s + 1), (k + 1) = (s + 1) * (s + 2) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma card_triple_sum_eq_choose (s : ℕ) :
    ((Finset.range (s + 1) ×ˢ (Finset.range (s + 1) ×ˢ Finset.range (s + 1))).filter
      fun e : ℕ × ℕ × ℕ ↦ e.1 + e.2.1 + e.2.2 = s).card = (s + 2).choose 2 := by
  have hpart :
      (Finset.range (s + 1) ×ˢ (Finset.range (s + 1) ×ˢ Finset.range (s + 1))).filter
          (fun e : ℕ × ℕ × ℕ ↦ e.1 + e.2.1 + e.2.2 = s) =
        (Finset.range (s + 1)).biUnion fun a ↦
          (Finset.range (s + 1 - a)).image fun b ↦ (a, b, s - a - b) := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨ha, _, _⟩, hsum⟩
      exact ⟨a, ha, b, by omega, Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))⟩
    · rintro ⟨a', ha', b', hb', h⟩
      rcases Prod.ext_iff.mp h with ⟨rfl, h2⟩
      rcases Prod.ext_iff.mp h2 with ⟨rfl, rfl⟩
      dsimp only
      refine ⟨⟨ha', by omega, by omega⟩, by omega⟩
  have hdisj : (Finset.range (s + 1) : Set ℕ).PairwiseDisjoint (fun a ↦
      (Finset.range (s + 1 - a)).image fun b ↦ (a, b, s - a - b)) := by
    intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨b₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨b₂, _, h⟩
    exact hne ((Prod.ext_iff.mp h).1.symm)
  rw [hpart, Finset.card_biUnion hdisj]
  have hcard : ∀ a ∈ Finset.range (s + 1),
      ((Finset.range (s + 1 - a)).image fun b : ℕ ↦ (a, b, s - a - b)).card = s + 1 - a := by
    intro a _
    rw [Finset.card_image_of_injective _ (fun b₁ b₂ h ↦ (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1),
      Finset.card_range]
  rw [Finset.sum_congr rfl hcard]
  have hflip : ∑ a ∈ Finset.range (s + 1), (s + 1 - a) = ∑ k ∈ Finset.range (s + 1), (k + 1) := by
    refine Finset.sum_nbij (fun a ↦ s - a) ?_ ?_ ?_ ?_
    · intro a ha; rw [Finset.mem_range] at ha ⊢; omega
    · intro a₁ ha₁ a₂ ha₂ h
      rw [Finset.mem_coe, Finset.mem_range] at ha₁ ha₂
      dsimp only at h; omega
    · intro k hk
      rw [Set.mem_image]
      rw [Finset.mem_coe, Finset.mem_range] at hk
      exact ⟨s - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by omega⟩
    · intro a ha
      rw [Finset.mem_range] at ha
      omega
  rw [hflip]
  have htri : ∑ k ∈ Finset.range (s + 1), (k + 1) = (s + 1) * (s + 2) / 2 := by
    rw [← two_mul_sum_range_succ_eq s, Nat.mul_div_cancel_left _ (by decide)]
  rw [htri, Nat.choose_two_right, show s + 2 - 1 = s + 1 by omega, mul_comm]

private lemma poly_tail_id_aux (r : ℝ) (ℓ : ℕ) :
    1 - (1 - r) ^ 3 * ∑ s ∈ Finset.range ℓ, (((s + 2).choose 2 : ℕ) : ℝ) * r ^ s =
      r ^ ℓ * ((((ℓ + 2).choose 2 : ℕ) : ℝ) * (1 - r) ^ 2 +
        ((ℓ + 2 : ℕ) : ℝ) * r * (1 - r) + r ^ 2) := by
  induction ℓ with
  | zero => simp; ring
  | succ ℓ ih =>
    rw [Finset.sum_range_succ, mul_add, ← sub_sub, ih]
    have hch : (ℓ + 3).choose 2 = (ℓ + 2).choose 2 + (ℓ + 2) := by
      rw [show ℓ + 3 = (ℓ + 2) + 1 by ring, show (2 : ℕ) = 1 + 1 by rfl, Nat.choose_succ_succ]
      simp [Nat.add_comm]
    have hch_r : (((ℓ + 3).choose 2 : ℕ) : ℝ) = (((ℓ + 2).choose 2 : ℕ) : ℝ) + (ℓ + 2 : ℝ) := by
      exact_mod_cast hch
    push_cast
    rw [hch_r]
    ring

/-- Summability of triple geometric powers `r ^ (e₁ + e₂ + e₃)` on `ℕ × ℕ × ℕ` for `0 ≤ r < 1`. -/
theorem summable_rpow_cube {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun e : ℕ × ℕ × ℕ ↦ r ^ (e.1 + e.2.1 + e.2.2)) := by
  have hg : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have h2 : Summable (fun p : ℕ × ℕ ↦ r ^ p.1 * r ^ p.2) :=
    hg.mul_of_nonneg hg (fun _ ↦ pow_nonneg hr0 _) (fun _ ↦ pow_nonneg hr0 _)
  have h3 : Summable (fun e : ℕ × (ℕ × ℕ) ↦ r ^ e.1 * (r ^ e.2.1 * r ^ e.2.2)) :=
    hg.mul_of_nonneg h2 (fun _ ↦ pow_nonneg hr0 _) (fun _ ↦ by positivity)
  refine h3.congr fun e ↦ ?_
  rw [pow_add, pow_add, mul_assoc]

/-- Exact tail formula for triple geometric sums: for $\xi > 1$ and $\ell \in \mathbb{N}$,
$\sum_{e_1 + e_2 + e_3 \ge \ell} \xi^{-(e_1 + e_2 + e_3)} =
(1 - \xi^{-1})^{-3} \xi^{-(\ell+2)}
\left[\binom{\ell+2}{2}(\xi - 1)^2 + (\ell+2)(\xi - 1) + 1\right]$. -/
theorem tsum_inv_rpow_cube_tail {ξ : ℝ} (hξ : 1 < ξ) (ℓ : ℕ) :
    (∑' e : ℕ × ℕ × ℕ,
        if ℓ ≤ e.1 + e.2.1 + e.2.2 then ξ⁻¹ ^ (e.1 + e.2.1 + e.2.2) else 0) =
      (1 - ξ⁻¹)⁻¹ ^ 3 * ξ⁻¹ ^ (ℓ + 2) *
        (((ℓ + 2).choose 2 : ℝ) * (ξ - 1) ^ 2 + (ℓ + 2 : ℝ) * (ξ - 1) + 1) := by
  set r : ℝ := ξ⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hξ
  have hsum : Summable (fun e : ℕ × ℕ × ℕ ↦ r ^ (e.1 + e.2.1 + e.2.2)) :=
    summable_rpow_cube hr0 hr1
  have htot : (∑' e : ℕ × ℕ × ℕ, r ^ (e.1 + e.2.1 + e.2.2)) = (1 - r)⁻¹ ^ 3 := by
    have hg : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0 hr1
    have hgn : Summable (fun n : ℕ ↦ ‖r ^ n‖) := by
      refine hg.congr fun n ↦ (Real.norm_of_nonneg (pow_nonneg hr0 n)).symm
    have hg2n : Summable (fun p : ℕ × ℕ ↦ ‖r ^ p.1 * r ^ p.2‖) := by
      refine (hgn.mul_of_nonneg hgn (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _)).congr fun p ↦ ?_
      rw [norm_mul]
    have h2 : (∑' n : ℕ, r ^ n) * (∑' n : ℕ, r ^ n) = ∑' p : ℕ × ℕ, r ^ p.1 * r ^ p.2 :=
      tsum_mul_tsum_of_summable_norm hgn hgn
    have h3 : (∑' n : ℕ, r ^ n) * (∑' p : ℕ × ℕ, r ^ p.1 * r ^ p.2) =
        ∑' e : ℕ × (ℕ × ℕ), r ^ e.1 * (r ^ e.2.1 * r ^ e.2.2) :=
      tsum_mul_tsum_of_summable_norm hgn hg2n
    have heq : (∑' e : ℕ × (ℕ × ℕ), r ^ e.1 * (r ^ e.2.1 * r ^ e.2.2)) =
        ∑' e : ℕ × ℕ × ℕ, r ^ (e.1 + e.2.1 + e.2.2) := by
      refine tsum_congr fun e ↦ ?_
      rw [pow_add, pow_add, mul_assoc]
    rw [← heq, ← h3, ← h2, tsum_geometric_of_lt_one hr0 hr1]
    ring
  let headFn : ℕ × ℕ × ℕ → ℝ := fun e ↦
    if e.1 + e.2.1 + e.2.2 < ℓ then r ^ (e.1 + e.2.1 + e.2.2) else 0
  let tailFn : ℕ × ℕ × ℕ → ℝ := fun e ↦
    if ℓ ≤ e.1 + e.2.1 + e.2.2 then r ^ (e.1 + e.2.1 + e.2.2) else 0
  have hhead_fin : ∀ e : ℕ × ℕ × ℕ,
      e ∉ (Finset.range ℓ ×ˢ (Finset.range ℓ ×ˢ Finset.range ℓ)) → headFn e = 0 := by
    intro e he
    simp only [Finset.mem_product, Finset.mem_range, not_and, not_lt] at he
    dsimp only [headFn]
    split_ifs with hlt
    · exfalso; exact absurd hlt (by omega)
    · rfl
  have hhead_sum : Summable headFn := summable_of_ne_finset_zero hhead_fin
  have htail_sum : Summable tailFn := by
    refine hsum.of_nonneg_of_le (fun e ↦ by dsimp [tailFn]; split_ifs <;> positivity)
      (fun e ↦ by
        dsimp [tailFn]
        split_ifs
        · exact le_rfl
        · exact pow_nonneg hr0 _)
  have hadd_eq : (fun e : ℕ × ℕ × ℕ ↦ headFn e + tailFn e) =
      fun e ↦ r ^ (e.1 + e.2.1 + e.2.2) := by
    ext e
    dsimp only [headFn, tailFn]
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · omega
  have hsplit : (∑' e : ℕ × ℕ × ℕ, headFn e) + (∑' e : ℕ × ℕ × ℕ, tailFn e) =
      (∑' e : ℕ × ℕ × ℕ, r ^ (e.1 + e.2.1 + e.2.2)) := by
    rw [← hhead_sum.tsum_add htail_sum, hadd_eq]
  have hhead_val : ∑' e : ℕ × ℕ × ℕ, headFn e =
      ∑ s ∈ Finset.range ℓ, (((s + 2).choose 2 : ℕ) : ℝ) * r ^ s := by
    rw [tsum_eq_sum hhead_fin]
    let B := Finset.range ℓ ×ˢ (Finset.range ℓ ×ˢ Finset.range ℓ)
    have hfilt : ∑ e ∈ B, headFn e =
        ∑ e ∈ B.filter (fun e : ℕ × ℕ × ℕ ↦ e.1 + e.2.1 + e.2.2 < ℓ),
          r ^ (e.1 + e.2.1 + e.2.2) := by
      rw [Finset.sum_filter]
    rw [hfilt]
    have hcov : B.filter (fun e : ℕ × ℕ × ℕ ↦ e.1 + e.2.1 + e.2.2 < ℓ) =
        (Finset.range ℓ).biUnion fun s ↦
          (Finset.range (s + 1) ×ˢ (Finset.range (s + 1) ×ˢ Finset.range (s + 1))).filter
            fun e : ℕ × ℕ × ℕ ↦ e.1 + e.2.1 + e.2.2 = s := by
      ext ⟨a, b, c⟩
      simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨ha, hb, hc⟩, hsum⟩
        exact ⟨a + b + c, hsum, ⟨⟨by omega, by omega, by omega⟩, rfl⟩⟩
      · rintro ⟨s, hs, ⟨_, _, _⟩, hsum⟩
        exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
    have hdisj : (Finset.range ℓ : Set ℕ).PairwiseDisjoint (fun s ↦
        (Finset.range (s + 1) ×ˢ (Finset.range (s + 1) ×ˢ Finset.range (s + 1))).filter
          fun e : ℕ × ℕ × ℕ ↦ e.1 + e.2.1 + e.2.2 = s) := by
      intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      rw [Finset.mem_filter] at he₁ he₂
      exact hne (he₁.2.symm.trans he₂.2)
    rw [hcov, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hconst : ∑ e ∈ (Finset.range (s + 1) ×ˢ
          (Finset.range (s + 1) ×ˢ Finset.range (s + 1))).filter
          (fun e : ℕ × ℕ × ℕ ↦ e.1 + e.2.1 + e.2.2 = s), r ^ (e.1 + e.2.1 + e.2.2) =
        ∑ _e ∈ (Finset.range (s + 1) ×ˢ
          (Finset.range (s + 1) ×ˢ Finset.range (s + 1))).filter
          (fun e : ℕ × ℕ × ℕ ↦ e.1 + e.2.1 + e.2.2 = s), r ^ s := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [(Finset.mem_filter.mp he).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, card_triple_sum_eq_choose]
  have htail_eq : ∑' e : ℕ × ℕ × ℕ, tailFn e =
      (1 - r)⁻¹ ^ 3 * (1 - (1 - r) ^ 3 *
        ∑ s ∈ Finset.range ℓ, (((s + 2).choose 2 : ℕ) : ℝ) * r ^ s) := by
    have h1mr : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
    calc ∑' e : ℕ × ℕ × ℕ, tailFn e
        = (1 - r)⁻¹ ^ 3 - ∑ s ∈ Finset.range ℓ, (((s + 2).choose 2 : ℕ) : ℝ) * r ^ s := by
          linarith [hsplit, htot, hhead_val]
      _ = (1 - r)⁻¹ ^ 3 * (1 - (1 - r) ^ 3 *
            ∑ s ∈ Finset.range ℓ, (((s + 2).choose 2 : ℕ) : ℝ) * r ^ s) := by
          field_simp [h1mr]
  dsimp only [tailFn] at htail_eq
  rw [htail_eq, poly_tail_id_aux r ℓ]
  have hξ0 : ξ ≠ 0 := by linarith
  have h1r : 1 - r = (ξ - 1) * r := by dsimp [r]; field_simp [hξ0]
  rw [show r ^ ℓ * ((((ℓ + 2).choose 2 : ℕ) : ℝ) * (1 - r) ^ 2 +
        ((ℓ + 2 : ℕ) : ℝ) * r * (1 - r) + r ^ 2) =
      r ^ (ℓ + 2) * (((ℓ + 2).choose 2 : ℝ) * (ξ - 1) ^ 2 + (ℓ + 2 : ℝ) * (ξ - 1) + 1) by
    rw [h1r]
    push_cast
    ring]
  ring

/-! ### Squarefree divisor-moment harmonic bound -/

/-- Logarithmic bound for squarefree divisor-moment sums: for any $B \in \mathbb{R}$ and
$X \ge 1$, $\sum_{1 \le n \le X} \mu(n)^2 \frac{\tau(n)^B}{n} \le
(1 + \log X)^{2^{\lceil B \rceil_+}}$ . -/
theorem sum_mu_sq_tau_rpow_div_le {B X : ℝ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        (ArithmeticFunction.moebius n : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ B / (n : ℝ) ≤
      (1 + Real.log X) ^ (2 ^ ⌈B⌉₊) := by
  set M : ℕ := ⌊X⌋₊
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr hX
  have hterm : ∀ n ∈ Finset.Icc 1 M,
      (ArithmeticFunction.moebius n : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ B / (n : ℝ) ≤
      (n.divisors.card : ℝ) ^ ⌈B⌉₊ / (n : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hdiv_pos : 0 < n.divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    have hdiv1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast hdiv_pos
    have hmu : (ArithmeticFunction.moebius n : ℝ) ^ 2 ≤ 1 := by
      rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]
    have hrpow : (n.divisors.card : ℝ) ^ B ≤ (n.divisors.card : ℝ) ^ ⌈B⌉₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hdiv1 (Nat.le_ceil B)
    have h1 : (ArithmeticFunction.moebius n : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ B ≤
        (n.divisors.card : ℝ) ^ ⌈B⌉₊ :=
      (mul_le_mul_of_nonneg_right hmu (by positivity)).trans (by linarith)
    exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg n)
  calc ∑ n ∈ Finset.Icc 1 M,
          (ArithmeticFunction.moebius n : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ B / (n : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ ⌈B⌉₊ / (n : ℝ) :=
        Finset.sum_le_sum hterm
    _ ≤ (Real.log (M : ℝ) + 1) ^ (2 ^ ⌈B⌉₊) := Nat.sum_Icc_card_divisors_pow_div_le hM1 ⌈B⌉₊
    _ ≤ (1 + Real.log X) ^ (2 ^ ⌈B⌉₊) := by
        have hMX : (M : ℝ) ≤ X := Nat.floor_le (by linarith)
        have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
        have hlog_le : Real.log (M : ℝ) + 1 ≤ 1 + Real.log X := by
          linarith [Real.log_le_log hMpos hMX]
        have hlog_nn : 0 ≤ Real.log (M : ℝ) + 1 := by
          linarith [Real.log_natCast_nonneg M]
        exact pow_le_pow_left₀ hlog_nn hlog_le _

end Papers.arxiv_2609_14471

end
