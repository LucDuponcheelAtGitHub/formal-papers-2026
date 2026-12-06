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

public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Papers.arxiv_2609_14471.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Papers.arxiv_2609_14471.CharacterSum

/-!
# Physical-Space Major-Arc Kernel and Major-Arc Extraction for `arXiv:2609.14471v4`

This module formalizes Section 3 (`\label{lem 2}` and `\label{extract major arc}`) of
`conditional_paper_v4.tex`, comparing $\Lambda \ast b_R$ against $\Lambda_R$ under
`GeneralizedRiemannHypothesis` (with an unconditionalized companion via Dirichlet GRH) and
proving major-arc extraction by $b_R$ on the Fourier side.

## Main declarations

- `Papers.arxiv_2609_14471.abs_heathBrownLambda_le`: $|\Lambda_X(n)| \le X$ for $X \ge 0$.
- `Papers.arxiv_2609_14471.norm_fourier_addConvFn_vonMangoldt_majorArcKernel_sub_le_of_grh`,
  `Papers.arxiv_2609_14471.norm_fourier_addConvFn_vonMangoldt_majorArcKernel_sub_le`:
  Conditional (standard Lean axioms) and Dirichlet-GRH bounds on
  $\|\widehat{\Lambda \ast b_R} - \widehat{\Lambda_R}\|_\infty$.
- `Papers.arxiv_2609_14471.norm_fourierSum_majorArcKernel_sub_one_le_of_mem_majorArc`,
  `Papers.arxiv_2609_14471.norm_fourierSum_majorArcKernel_le_of_mem_minorArcs`:
  Fourier bounds for $\widehat{b_R}$ on $\mathfrak{M}(R)$ and $\mathfrak{m}(R)$
  (`\eqref{estimate b_R}`).
- `Papers.arxiv_2609_14471.norm_trigPoly_sub_addConvFn_majorArcKernel_le_of_minorArc_bound`,
  `Papers.arxiv_2609_14471.norm_trigPoly_sub_addConvFn_majorArcKernel_le`:
  Fourier-side major-arc extraction by $b_R$.

## Source correspondence

- `conditional_paper_v4.tex`, Section 3 (lines 334–442).

## Formalization Notes

None in the results formalized in this module.
-/

public section

namespace Papers.arxiv_2609_14471

open scoped BigOperators Pointwise

/-! ### Elementary bounds for `heathBrownLambda` and `majorArcKernel` -/

private lemma abs_moebius_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]

private lemma abs_intRamanujanSum_le_totient (r : ℕ) [NeZero r] (n : ℤ) :
    |(ZMod.intRamanujanSum r n : ℝ)| ≤ (r.totient : ℝ) := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_intCast,
    ← ZMod.ramanujanSum_intCast_eq_intRamanujanSum, ZMod.ramanujanSum_eq_sum_units]
  refine (norm_sum_le _ _).trans_eq ?_
  have hu : ∀ u : (ZMod r)ˣ, ‖ZMod.stdAddChar ((n : ZMod r) * (u : ZMod r))‖ = 1 := by
    intro u
    have heq : CircleMethod.stdExp (((((n : ZMod r) * (u : ZMod r)).val : ℤ) : ℝ) / r) =
        ZMod.stdAddChar ((n : ZMod r) * (u : ZMod r)) := by
      rw [CircleMethod.stdExp_div_eq_stdAddChar]; simp
    rw [← heq, CircleMethod.norm_stdExp]
  simp_rw [hu]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]

/-- Pointwise bound $|\Lambda_X(n)| \le X$ for Heath-Brown's approximant when $X \ge 0$. -/
theorem abs_heathBrownLambda_le {X : ℝ} (hX : 0 ≤ X) (n : ℤ) :
    |heathBrownLambda X n| ≤ X := by
  rw [heathBrownLambda_def]
  have hterm : ∀ ℓ ∈ Finset.Icc 1 ⌊X⌋₊,
      |(ArithmeticFunction.moebius ℓ : ℝ) / (ℓ.totient : ℝ) *
        (ZMod.intRamanujanSum ℓ n : ℝ)| ≤ 1 := by
    intro ℓ hℓ
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have : NeZero ℓ := ⟨by omega⟩
    have htot_pos : (0 : ℝ) < ℓ.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hℓ1)
    rw [abs_mul, abs_div, abs_of_pos htot_pos]
    calc |(ArithmeticFunction.moebius ℓ : ℝ)| / (ℓ.totient : ℝ) *
          |(ZMod.intRamanujanSum ℓ n : ℝ)|
        ≤ (1 / (ℓ.totient : ℝ)) * (ℓ.totient : ℝ) :=
          mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_le_one ℓ) htot_pos.le)
            (abs_intRamanujanSum_le_totient ℓ n) (abs_nonneg _) (by positivity)
      _ = 1 := div_mul_cancel₀ 1 htot_pos.ne'
  calc |∑ ℓ ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.moebius ℓ : ℝ) / (ℓ.totient : ℝ) *
          (ZMod.intRamanujanSum ℓ n : ℝ)|
      ≤ ∑ ℓ ∈ Finset.Icc 1 ⌊X⌋₊, |(ArithmeticFunction.moebius ℓ : ℝ) / (ℓ.totient : ℝ) *
          (ZMod.intRamanujanSum ℓ n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ℓ ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) := Finset.sum_le_sum hterm
    _ = (⌊X⌋₊ : ℝ) := by simp
    _ ≤ X := Nat.floor_le hX

private lemma abs_intRamanujanSum_le_sum_divisors (r m : ℕ) :
    |(ZMod.intRamanujanSum r (m : ℤ) : ℝ)| ≤ ∑ d ∈ r.divisors, if d ∣ m then (d : ℝ) else 0 := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  · rw [ZMod.intRamanujanSum_def, Int.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsub : (Int.gcd (m : ℤ) r).divisors ⊆ r.divisors := by
      intro d hd; rw [Nat.mem_divisors] at hd ⊢; exact ⟨hd.1.trans (Nat.gcd_dvd_right m r), hr0⟩
    refine (Finset.sum_le_sum fun d hd ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by split_ifs <;> positivity))
    have hdm : d ∣ m :=
      (Nat.dvd_of_mem_divisors hd).trans
        (by simpa [Int.gcd_natCast_natCast] using Nat.gcd_dvd_left m r)
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hdm))]
    push_cast
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg d) (abs_moebius_le_one (r / d))

private lemma sum_Icc_card_divisors_le (M : ℕ) :
    ∑ r ∈ Finset.Icc 1 M, (r.divisors.card : ℝ) ≤ (M : ℝ) * (1 + Real.log (max (M : ℝ) 1)) := by
  by_cases hM : M = 0
  · subst hM; simp
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
    rw [max_eq_left (by exact_mod_cast hM1 : (1 : ℝ) ≤ M)]
    have h1 : ∑ r ∈ Finset.Icc 1 M, (r.divisors.card : ℝ) =
        ∑ r ∈ Finset.Icc 1 M, ∑ _d ∈ r.divisors, (1 : ℝ) := by simp
    rw [h1, Nat.sum_Icc_sum_divisors M (fun _ _ ↦ (1 : ℝ))]
    calc ∑ a ∈ Finset.Icc 1 M, ∑ _q ∈ Finset.Icc 1 (M / a), (1 : ℝ)
        = ∑ a ∈ Finset.Icc 1 M, ((M / a : ℕ) : ℝ) := by simp
      _ ≤ ∑ a ∈ Finset.Icc 1 M, (M : ℝ) * (a : ℝ)⁻¹ := Finset.sum_le_sum fun a ha ↦ by
          have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
          rw [← div_eq_mul_inv, le_div_iff₀ ha_pos]; exact_mod_cast Nat.div_mul_le_self M a
      _ = (M : ℝ) * ∑ a ∈ Finset.Icc 1 M, (a : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (Nat.sum_Icc_inv_le_log_add_one hM1) (Nat.cast_nonneg M)
      _ = (M : ℝ) * (1 + Real.log (M : ℝ)) := by ring

private lemma sum_Icc_symm_eq {α : Type*} [AddCommMonoid α] (L : ℕ) (f : ℤ → α) :
    ∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), f m =
      f 0 + ∑ k ∈ Finset.Icc 1 L, f (k : ℤ) + ∑ k ∈ Finset.Icc 1 L, f (-(k : ℤ)) := by
  have hsplit : Finset.Icc (-(L : ℤ)) (L : ℤ) =
      insert 0 ((Finset.Icc 1 L).image Nat.cast ∪
        (Finset.Icc 1 L).image (fun k : ℕ ↦ -(k : ℤ))) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · intro ⟨_, _⟩
      rcases lt_trichotomy m 0 with _ | rfl | _
      · right; right; exact ⟨(-m).toNat, ⟨by omega, by omega⟩, by omega⟩
      · left; rfl
      · right; left; exact ⟨m.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩) <;> omega
  have hdisj : Disjoint ((Finset.Icc 1 L).image Nat.cast)
      ((Finset.Icc 1 L).image (fun k : ℕ ↦ -(k : ℤ))) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rcases Finset.mem_image.mp hm1 with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hm2 with ⟨k₂, hk₂, h⟩
    rw [Finset.mem_Icc] at hk₁ hk₂; omega
  have hnot0 : (0 : ℤ) ∉ ((Finset.Icc 1 L).image Nat.cast ∪
      (Finset.Icc 1 L).image (fun k : ℕ ↦ -(k : ℤ))) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
    constructor <;> intro k _ <;> omega
  rw [hsplit, Finset.sum_insert hnot0, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ Int.natCast_inj.mp h),
    Finset.sum_image (fun _ _ _ _ h ↦ by omega), add_assoc]

private lemma sum_abs_majorArcKernel_le {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 1 ≤ R) :
    let L_R := ⌊(N : ℝ) / R ^ 2⌋₊
    ∑ m ∈ Finset.Icc (-(L_R : ℤ)) (L_R : ℤ), |majorArcKernel N R m| ≤
      R * (1 + Real.log R) + R ^ 4 / (2 * N) := by
  intro L_R
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  rw [sum_Icc_symm_eq L_R (fun m ↦ |majorArcKernel N R m|)]
  have heven : ∑ k ∈ Finset.Icc 1 L_R, |majorArcKernel N R (-(k : ℤ))| =
      ∑ k ∈ Finset.Icc 1 L_R, |majorArcKernel N R (k : ℤ)| :=
    Finset.sum_congr rfl fun k _ ↦ by rw [majorArcKernel_neg]
  have hm0 : |majorArcKernel N R 0| ≤ R ^ 4 / (2 * N) := by
    rw [majorArcKernel_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by simp))), abs_mul,
      abs_of_nonneg (by positivity)]
    have hsum : |∑ r ∈ Finset.Icc 1 ⌊R⌋₊, (ZMod.intRamanujanSum r 0 : ℝ)| ≤ R ^ 2 := by
      simp_rw [ZMod.intRamanujanSum_zero_right]
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      calc ∑ r ∈ Finset.Icc 1 ⌊R⌋₊, (r.totient : ℝ)
          ≤ ∑ _r ∈ Finset.Icc 1 ⌊R⌋₊, R := Finset.sum_le_sum fun r hr ↦
            (Nat.cast_le.mpr (Nat.totient_le r)).trans
              ((Nat.cast_le.mpr (Finset.mem_Icc.mp hr).2).trans (Nat.floor_le hR_pos.le))
        _ = (⌊R⌋₊ : ℝ) * R := by simp
        _ ≤ R * R := mul_le_mul_of_nonneg_right (Nat.floor_le hR_pos.le) hR_pos.le
        _ = R ^ 2 := (sq R).symm
    calc R ^ 2 / (2 * N) * |∑ r ∈ Finset.Icc 1 ⌊R⌋₊, (ZMod.intRamanujanSum r 0 : ℝ)|
        ≤ R ^ 2 / (2 * N) * R ^ 2 := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = R ^ 4 / (2 * N) := by ring
  have hm_pos : ∑ m ∈ Finset.Icc 1 L_R, |majorArcKernel N R (m : ℤ)| ≤
      (1 / 2 : ℝ) * R * (1 + Real.log R) := by
    have hterm : ∀ m ∈ Finset.Icc 1 L_R, |majorArcKernel N R (m : ℤ)| ≤
        (R ^ 2 / (2 * N)) * ∑ r ∈ Finset.Icc 1 ⌊R⌋₊,
          ∑ d ∈ r.divisors, if d ∣ m then (d : ℝ) else 0 := by
      intro m hm
      have hm_mem : (m : ℤ).natAbs ≤ L_R := by simpa using (Finset.mem_Icc.mp hm).2
      rw [majorArcKernel_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hm_mem)), abs_mul,
        abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun r _ ↦ abs_intRamanujanSum_le_sum_divisors r m)) (by positivity)
    have hdvd_card : ∀ d : ℕ, 1 ≤ d →
        ((Finset.Icc 1 L_R).filter (d ∣ ·)).card ≤ L_R / d := by
      intro d hd1
      rw [← show (Finset.Icc 1 (L_R / d)).card = L_R / d by simp]
      refine Finset.card_le_card_of_injOn (· / d) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd hk.1.1 hk.2) hd1, Nat.div_le_div_right hk.1.2⟩)
      · rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
        dsimp only at heq
        rw [← Nat.mul_div_cancel' hk₁.2, ← Nat.mul_div_cancel' hk₂.2, heq]
    calc ∑ m ∈ Finset.Icc 1 L_R, |majorArcKernel N R (m : ℤ)|
        ≤ ∑ m ∈ Finset.Icc 1 L_R, (R ^ 2 / (2 * N)) * ∑ r ∈ Finset.Icc 1 ⌊R⌋₊,
            ∑ d ∈ r.divisors, if d ∣ m then (d : ℝ) else 0 := Finset.sum_le_sum hterm
      _ = (R ^ 2 / (2 * N)) * ∑ r ∈ Finset.Icc 1 ⌊R⌋₊, ∑ d ∈ r.divisors,
            (d : ℝ) * (((Finset.Icc 1 L_R).filter (d ∣ ·)).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (R ^ 2 / (2 * N)) * ∑ r ∈ Finset.Icc 1 ⌊R⌋₊, ∑ _d ∈ r.divisors, (L_R : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦
            Finset.sum_le_sum fun d hd ↦ ?_) (by positivity)
          have hmul : (d : ℝ) * (((Finset.Icc 1 L_R).filter (d ∣ ·)).card : ℝ) ≤
              (d : ℝ) * ((L_R / d : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left
              (by exact_mod_cast hdvd_card d (Nat.pos_of_mem_divisors hd)) (Nat.cast_nonneg d)
          exact hmul.trans (by exact_mod_cast Nat.mul_div_le L_R d)
      _ = (R ^ 2 / (2 * N) * (L_R : ℝ)) * ∑ r ∈ Finset.Icc 1 ⌊R⌋₊, (r.divisors.card : ℝ) := by
          simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]; ring
      _ ≤ (1 / 2 : ℝ) * (R * (1 + Real.log R)) := by
          have hLR : R ^ 2 / (2 * N) * (L_R : ℝ) ≤ 1 / 2 := by
            have h1 := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity) :
              (L_R : ℝ) ≤ (N : ℝ) / R ^ 2) (by positivity : 0 ≤ R ^ 2 / (2 * N))
            exact h1.trans_eq (by field_simp [hN_pos.ne', hR_pos.ne'])
          have hfl_R : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR_pos.le
          have hdiv_le : ∑ r ∈ Finset.Icc 1 ⌊R⌋₊, (r.divisors.card : ℝ) ≤ R * (1 + Real.log R) := by
            refine (sum_Icc_card_divisors_le ⌊R⌋₊).trans ?_
            have hlog : 1 + Real.log (max (⌊R⌋₊ : ℝ) 1) ≤ 1 + Real.log R := by
              linarith [Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
                (max_le hfl_R hR)]
            exact mul_le_mul hfl_R hlog
              (add_nonneg zero_le_one (Real.log_nonneg (le_max_right _ _))) hR_pos.le
          exact mul_le_mul hLR hdiv_le (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
            (by positivity)
      _ = (1 / 2 : ℝ) * R * (1 + Real.log R) := by ring
  linarith

/-! ### Conditional GRH bound for $\Lambda \ast b_R - \Lambda_R$ -/

private noncomputable def psiDiff (hi lo r n₀ : ℕ) : ℂ :=
  if hr : r = 0 then 0
  else @psiCharTwist (hi : ℝ) r ⟨hr⟩ n₀ - @psiCharTwist (lo : ℝ) r ⟨hr⟩ n₀

private lemma psiDiff_of_pos (hi lo r n₀ : ℕ) [NeZero r] :
    psiDiff hi lo r n₀ = psiCharTwist (hi : ℝ) r n₀ - psiCharTwist (lo : ℝ) r n₀ := by
  simp [psiDiff, NeZero.ne r]

private lemma sum_Icc_vonMangoldt_ramanujanSum_eq_psiCharTwist {N : ℕ} (n₀ : ℕ)
    (hn₀1 : 1 ≤ n₀) (hn₀N : n₀ ≤ N) (r : ℕ) [NeZero r] (L_R : ℕ) :
    ∑ k ∈ Finset.Icc (1 : ℤ) N,
        (if (n₀ : ℤ) - k ∈ Finset.Icc (-(L_R : ℤ)) (L_R : ℤ) then
          (vonMangoldtInt k : ℂ) * (ZMod.intRamanujanSum r ((n₀ : ℤ) - k) : ℂ)
        else 0) =
      psiCharTwist ((min N (n₀ + L_R) : ℕ) : ℝ) r n₀ -
        psiCharTwist ((n₀ - (L_R + 1) : ℕ) : ℝ) r n₀ := by
  let lo : ℕ := n₀ - (L_R + 1)
  let hi : ℕ := min N (n₀ + L_R)
  have hlohi : lo ≤ hi := by omega
  rw [← Finset.sum_filter]
  have hfilt : (Finset.Icc (1 : ℤ) N).filter
      (fun k ↦ (n₀ : ℤ) - k ∈ Finset.Icc (-(L_R : ℤ)) (L_R : ℤ)) =
      (Finset.Ioc lo hi).image Nat.cast := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_Ioc]
    constructor
    · rintro ⟨_, _⟩; exact ⟨k.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨m, _, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ Int.natCast_inj.mp h)]
  have hterm : ∀ m ∈ Finset.Ioc lo hi,
      (vonMangoldtInt (m : ℤ) : ℂ) * (ZMod.intRamanujanSum r ((n₀ : ℤ) - m) : ℂ) =
        ∑ u : (ZMod r)ˣ, ZMod.stdAddChar ((u : ZMod r) * (n₀ : ZMod r)) *
          ((ArithmeticFunction.vonMangoldt m : ℂ) *
            ZMod.stdAddChar (-((u : ZMod r) * (m : ZMod r)))) := by
    intro m _
    rw [vonMangoldtInt_of_nonneg (Int.natCast_nonneg m), Int.natAbs_natCast,
      ← ZMod.ramanujanSum_intCast_eq_intRamanujanSum, ZMod.ramanujanSum_eq_sum_units,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hadd : (((n₀ : ℤ) - m : ℤ) : ZMod r) * (u : ZMod r) =
        (u : ZMod r) * (n₀ : ZMod r) + -((u : ZMod r) * (m : ZMod r)) := by push_cast; ring
    rw [hadd, AddChar.map_add_eq_mul]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ u : (ZMod r)ˣ,
      (∑ m ∈ Finset.Ioc lo hi, ZMod.stdAddChar ((u : ZMod r) * (n₀ : ZMod r)) *
        ((ArithmeticFunction.vonMangoldt m : ℂ) *
          ZMod.stdAddChar (-((u : ZMod r) * (m : ZMod r))))) =
      ZMod.stdAddChar ((u : ZMod r) * (n₀ : ZMod r)) *
        (∑ m ∈ Finset.Icc 1 hi, (ArithmeticFunction.vonMangoldt m : ℂ) *
            ZMod.stdAddChar (-((u : ZMod r) * (m : ZMod r))) -
          ∑ m ∈ Finset.Icc 1 lo, (ArithmeticFunction.vonMangoldt m : ℂ) *
            ZMod.stdAddChar (-((u : ZMod r) * (m : ZMod r)))) := by
    intro u
    rw [← Finset.mul_sum]
    congr 1
    have hIoc_hi : Finset.Icc 1 hi = Finset.Ioc 0 hi := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hIoc_lo : Finset.Icc 1 lo = Finset.Ioc 0 lo := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hIoc_hi, hIoc_lo, ← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le lo) hlohi,
      Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
    ring
  simp_rw [hinner, mul_sub, Finset.sum_sub_distrib, psiCharTwist_def, Nat.floor_natCast,
    Int.cast_natCast]
  rfl

private lemma norm_psiCharTwist_diff_le {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hgrh : ∀ (r : ℕ) [NeZero r] (X : ℝ) (n : ℤ), 0 ≤ X →
      ‖psiCharTwist X r n - ((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) *
        (ZMod.intRamanujanSum r n : ℝ) * X : ℂ)‖ ≤
      C₀ * (r : ℝ) * Real.sqrt X * (Real.log (2 * (r : ℝ) * max X 1)) ^ 2)
    {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (n₀ lo hi r : ℕ) [NeZero r]
    (hrR : (r : ℝ) ≤ R) (hhiN : hi ≤ N) (hloN : lo ≤ N) :
    ‖(psiCharTwist (hi : ℝ) r n₀ - psiCharTwist (lo : ℝ) r n₀) -
        ((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) *
          (ZMod.intRamanujanSum r (n₀ : ℤ) : ℝ) * ((hi : ℝ) - lo) : ℂ)‖ ≤
      2 * C₀ * (r : ℝ) * Real.sqrt N * (1 + Real.log (2 * R * N)) ^ 2 := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast NeZero.pos r
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hbound : ∀ X : ℕ, X ≤ N →
      ‖psiCharTwist (X : ℝ) r n₀ - ((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) *
        (ZMod.intRamanujanSum r (n₀ : ℤ) : ℝ) * (X : ℝ) : ℂ)‖ ≤
        C₀ * (r : ℝ) * Real.sqrt N * (1 + Real.log (2 * R * N)) ^ 2 := by
    intro X hXN
    have hX_le : (X : ℝ) ≤ N := by exact_mod_cast hXN
    have hmax_le : 2 * (r : ℝ) * max (X : ℝ) 1 ≤ 2 * R * N := by
      have : max (X : ℝ) 1 ≤ N := max_le hX_le hN1; nlinarith
    have hpos : 1 ≤ 2 * (r : ℝ) * max (X : ℝ) 1 := by
      have : (1 : ℝ) ≤ max (X : ℝ) 1 := le_max_right _ _; nlinarith
    have hlog_le : (Real.log (2 * (r : ℝ) * max (X : ℝ) 1)) ^ 2 ≤
        (1 + Real.log (2 * R * N)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg hpos)
        ((Real.log_le_log (by positivity) hmax_le).trans (by linarith)) 2
    refine (hgrh r (X : ℝ) (n₀ : ℤ) (Nat.cast_nonneg X)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hX_le)
      (mul_nonneg hC₀ (Nat.cast_nonneg r))) hlog_le (by positivity) (by positivity)
  have hsub :
      (psiCharTwist (hi : ℝ) r n₀ - psiCharTwist (lo : ℝ) r n₀) -
        ((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) *
          (ZMod.intRamanujanSum r (n₀ : ℤ) : ℝ) * ((hi : ℝ) - lo) : ℂ) =
      (psiCharTwist (hi : ℝ) r n₀ - ((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) *
        (ZMod.intRamanujanSum r (n₀ : ℤ) : ℝ) * (hi : ℝ) : ℂ)) -
      (psiCharTwist (lo : ℝ) r n₀ - ((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) *
        (ZMod.intRamanujanSum r (n₀ : ℤ) : ℝ) * (lo : ℝ) : ℂ)) := by push_cast; ring
  rw [hsub]
  linarith [norm_sub_le (psiCharTwist (hi : ℝ) r n₀ - ((ArithmeticFunction.moebius r : ℝ) /
      (r.totient : ℝ) * (ZMod.intRamanujanSum r (n₀ : ℤ) : ℝ) * (hi : ℝ) : ℂ))
    (psiCharTwist (lo : ℝ) r n₀ - ((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) *
      (ZMod.intRamanujanSum r (n₀ : ℤ) : ℝ) * (lo : ℝ) : ℂ)), hbound hi hhiN, hbound lo hloN]

private noncomputable abbrev kerSupport (N : ℕ) (R : ℝ) : Finset ℤ :=
  Finset.Icc (-(⌊(N : ℝ) / R ^ 2⌋₊ : ℤ)) ⌊(N : ℝ) / R ^ 2⌋₊

private lemma norm_addConvFn_sub_heathBrownLambda_pt {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hgrh : ∀ (r : ℕ) [NeZero r] (X : ℝ) (n : ℤ), 0 ≤ X →
      ‖psiCharTwist X r n - ((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) *
        (ZMod.intRamanujanSum r n : ℝ) * X : ℂ)‖ ≤
      C₀ * (r : ℝ) * Real.sqrt X * (Real.log (2 * (r : ℝ) * max X 1)) ^ 2)
    {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 1 ≤ R) (n₀ : ℕ) (hn₀1 : 1 ≤ n₀) (hn₀N : n₀ ≤ N) :
    ‖Finset.addConvFn (fun n ↦ (vonMangoldtInt n : ℂ))
        (fun n ↦ (majorArcKernel N R n : ℂ))
        (Finset.Icc (1 : ℤ) N) (kerSupport N R) (n₀ : ℤ) - (heathBrownLambda R n₀ : ℂ)‖ ≤
      C₀ * (R ^ 4 / Real.sqrt N) * (1 + Real.log (2 * R * N)) ^ 2 +
        |(R ^ 2 / (2 * N)) *
          (((min N (n₀ + ⌊(N : ℝ) / R ^ 2⌋₊) : ℕ) : ℝ) -
            ((n₀ - (⌊(N : ℝ) / R ^ 2⌋₊ + 1) : ℕ) : ℝ)) - 1| * R := by
  let L_R := ⌊(N : ℝ) / R ^ 2⌋₊
  let S₁ : Finset ℤ := Finset.Icc (1 : ℤ) N
  let S₂ : Finset ℤ := kerSupport N R
  let Λ_c : ℤ → ℂ := fun n ↦ (vonMangoldtInt n : ℂ)
  let bR_c : ℤ → ℂ := fun n ↦ (majorArcKernel N R n : ℂ)
  let ΛR_c : ℤ → ℂ := fun n ↦ (heathBrownLambda R n : ℂ)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  set lo : ℕ := n₀ - (L_R + 1)
  set hi : ℕ := min N (n₀ + L_R)
  have hconv_eq : Finset.addConvFn Λ_c bR_c S₁ S₂ (n₀ : ℤ) =
      ((R ^ 2 / (2 * N) : ℝ) : ℂ) * ∑ r ∈ Finset.Icc 1 ⌊R⌋₊, psiDiff hi lo r n₀ := by
    rw [Finset.addConvFn_def]
    have hker : ∀ k ∈ S₁, (if (n₀ : ℤ) - k ∈ S₂ then Λ_c k * bR_c ((n₀ : ℤ) - k) else 0) =
        ((R ^ 2 / (2 * N) : ℝ) : ℂ) * ∑ r ∈ Finset.Icc 1 ⌊R⌋₊,
          if (n₀ : ℤ) - k ∈ S₂ then Λ_c k * (ZMod.intRamanujanSum r ((n₀ : ℤ) - k) : ℂ)
          else 0 := by
      intro k _
      split_ifs with hmem
      · have hnat : ((n₀ : ℤ) - k).natAbs ≤ L_R := by rw [Finset.mem_Icc] at hmem; omega
        dsimp only [Λ_c, bR_c]
        rw [majorArcKernel_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hnat))]
        push_cast; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      · simp
    rw [Finset.sum_congr rfl hker, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have : NeZero r := ⟨by have := (Finset.mem_Icc.mp hr).1; omega⟩
    rw [psiDiff_of_pos]
    exact sum_Icc_vonMangoldt_ramanujanSum_eq_psiCharTwist n₀ hn₀1 hn₀N r L_R
  let main_r : ℕ → ℂ := fun r ↦ ((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) *
    (ZMod.intRamanujanSum r (n₀ : ℤ) : ℝ) * ((hi : ℝ) - lo) : ℂ)
  have hmain_sum : ((R ^ 2 / (2 * N) : ℝ) : ℂ) * ∑ r ∈ Finset.Icc 1 ⌊R⌋₊, main_r r =
      ((R ^ 2 / (2 * N) * ((hi : ℝ) - lo) : ℝ) : ℂ) * ΛR_c (n₀ : ℤ) := by
    simp only [main_r, ΛR_c, heathBrownLambda_def]; push_cast
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hsum_r : ∑ r ∈ Finset.Icc 1 ⌊R⌋₊, (r : ℝ) ≤ R ^ 2 := by
    have hfl : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR_pos.le
    calc ∑ r ∈ Finset.Icc 1 ⌊R⌋₊, (r : ℝ)
        ≤ ∑ _r ∈ Finset.Icc 1 ⌊R⌋₊, R :=
          Finset.sum_le_sum fun r hr ↦ (Nat.cast_le.mpr (Finset.mem_Icc.mp hr).2).trans hfl
      _ = (⌊R⌋₊ : ℝ) * R := by simp
      _ ≤ R * R := mul_le_mul_of_nonneg_right hfl hR_pos.le
      _ = R ^ 2 := (sq R).symm
  have herr_tot : ‖Finset.addConvFn Λ_c bR_c S₁ S₂ (n₀ : ℤ) -
        ((R ^ 2 / (2 * N) * ((hi : ℝ) - lo) : ℝ) : ℂ) * ΛR_c (n₀ : ℤ)‖ ≤
      C₀ * (R ^ 4 / Real.sqrt N) * (1 + Real.log (2 * R * N)) ^ 2 := by
    rw [hconv_eq, ← hmain_sum, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have herr_r : ∀ r ∈ Finset.Icc 1 ⌊R⌋₊,
        ‖psiDiff hi lo r n₀ - main_r r‖ ≤
          2 * C₀ * (r : ℝ) * Real.sqrt N * (1 + Real.log (2 * R * N)) ^ 2 := by
      intro r hr
      have : NeZero r := ⟨by have := (Finset.mem_Icc.mp hr).1; omega⟩
      rw [psiDiff_of_pos]
      have hrR : (r : ℝ) ≤ R :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hr).2).trans (Nat.floor_le hR_pos.le)
      exact norm_psiCharTwist_diff_le hC₀.le hgrh hN n₀ lo hi r hrR (min_le_left _ _) (by omega)
    calc (R ^ 2 / (2 * N)) * ‖∑ r ∈ Finset.Icc 1 ⌊R⌋₊, (psiDiff hi lo r n₀ - main_r r)‖
        ≤ (R ^ 2 / (2 * N)) * ∑ r ∈ Finset.Icc 1 ⌊R⌋₊,
            (2 * C₀ * (r : ℝ) * Real.sqrt N * (1 + Real.log (2 * R * N)) ^ 2) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum herr_r))
            (by positivity)
      _ = (R ^ 2 / (2 * N)) * (2 * C₀ * Real.sqrt N * (1 + Real.log (2 * R * N)) ^ 2) *
            ∑ r ∈ Finset.Icc 1 ⌊R⌋₊, (r : ℝ) := by
          have hpull : ∑ r ∈ Finset.Icc 1 ⌊R⌋₊,
              2 * C₀ * (r : ℝ) * Real.sqrt N * (1 + Real.log (2 * R * N)) ^ 2 =
              (2 * C₀ * Real.sqrt N * (1 + Real.log (2 * R * N)) ^ 2) *
                ∑ r ∈ Finset.Icc 1 ⌊R⌋₊, (r : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hpull, ← mul_assoc]
      _ ≤ (R ^ 2 / (2 * N)) * (2 * C₀ * Real.sqrt N * (1 + Real.log (2 * R * N)) ^ 2) *
            R ^ 2 := mul_le_mul_of_nonneg_left hsum_r (by positivity)
      _ = C₀ * (R ^ 4 / Real.sqrt N) * (1 + Real.log (2 * R * N)) ^ 2 := by
          have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
          have hs_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
          field_simp [hN_pos.ne', hs_ne]; nlinarith [hsq]
  have htail : ‖((R ^ 2 / (2 * N) * ((hi : ℝ) - lo) : ℝ) : ℂ) * ΛR_c (n₀ : ℤ) -
        ΛR_c (n₀ : ℤ)‖ ≤ |(R ^ 2 / (2 * N)) * ((hi : ℝ) - lo) - 1| * R := by
    rw [show ((R ^ 2 / (2 * N) * ((hi : ℝ) - lo) : ℝ) : ℂ) * ΛR_c (n₀ : ℤ) - ΛR_c (n₀ : ℤ) =
        (((R ^ 2 / (2 * N) * ((hi : ℝ) - lo) - 1 : ℝ) : ℂ)) * ΛR_c (n₀ : ℤ) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (by simpa [ΛR_c, Complex.norm_real, Real.norm_eq_abs] using
        abs_heathBrownLambda_le hR_pos.le (n₀ : ℤ)) (abs_nonneg _)
  have htri := norm_add_le
    (Finset.addConvFn Λ_c bR_c S₁ S₂ (n₀ : ℤ) -
      ((R ^ 2 / (2 * N) * ((hi : ℝ) - lo) : ℝ) : ℂ) * ΛR_c (n₀ : ℤ))
    (((R ^ 2 / (2 * N) * ((hi : ℝ) - lo) : ℝ) : ℂ) * ΛR_c (n₀ : ℤ) - ΛR_c (n₀ : ℤ))
  rw [sub_add_sub_cancel] at htri
  exact htri.trans (add_le_add herr_tot htail)

private lemma sum_errDiff_le {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 1 ≤ R) :
    let L_R := ⌊(N : ℝ) / R ^ 2⌋₊
    ∑ n₀ ∈ Finset.Icc 1 N,
        |(R ^ 2 / (2 * N)) * (((min N (n₀ + L_R) : ℕ) : ℝ) - ((n₀ - (L_R + 1) : ℕ) : ℝ)) - 1| *
          R ≤
      4 * (N : ℝ) * (1 / R + R ^ 4 / Real.sqrt N) := by
  intro L_R
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hLR_le : (L_R : ℝ) ≤ (N : ℝ) / R ^ 2 := Nat.floor_le (by positivity)
  have hLR_gt : (N : ℝ) / R ^ 2 - 1 < (L_R : ℝ) := by
    linarith [Nat.lt_floor_add_one ((N : ℝ) / R ^ 2)]
  let errDiff : ℕ → ℝ := fun n₀ ↦
    |(R ^ 2 / (2 * N)) * (((min N (n₀ + L_R) : ℕ) : ℝ) - ((n₀ - (L_R + 1) : ℕ) : ℝ)) - 1|
  let edge : Finset ℕ := (Finset.Icc 1 N).filter (fun n₀ ↦ n₀ ≤ L_R ∨ N < n₀ + L_R)
  let mid : Finset ℕ := (Finset.Icc 1 N).filter (fun n₀ ↦ ¬(n₀ ≤ L_R ∨ N < n₀ + L_R))
  have hedge_card : edge.card ≤ 2 * L_R := by
    have hsub : edge ⊆ Finset.Icc 1 L_R ∪ Finset.Icc (N + 1 - L_R) N := by
      intro n₀ hn₀; rw [Finset.mem_filter, Finset.mem_Icc] at hn₀
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]; omega
    have h1 : (Finset.Icc 1 L_R).card = L_R := by simp
    have h2 : (Finset.Icc (N + 1 - L_R) N).card ≤ L_R := by simp; omega
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  have hedge_bd : ∀ n₀ ∈ edge, errDiff n₀ * R ≤ R := by
    intro n₀ hn₀
    rw [Finset.mem_filter, Finset.mem_Icc] at hn₀
    have hLR_pos : 1 ≤ L_R := by omega
    have hR2N : R ^ 2 ≤ N := by
      by_contra! hlt
      have hfl0 : L_R = 0 := Nat.floor_eq_zero.mpr ((div_lt_one (by positivity)).mpr hlt)
      omega
    have hhi_lo : ((min N (n₀ + L_R) : ℕ) : ℝ) - ((n₀ - (L_R + 1) : ℕ) : ℝ) ≤
        2 * (L_R : ℝ) + 1 := by
      have : ((min N (n₀ + L_R) : ℕ) : ℝ) ≤
          ((n₀ - (L_R + 1) : ℕ) : ℝ) + (2 * (L_R : ℝ) + 1) := by
        exact_mod_cast (by omega : min N (n₀ + L_R) ≤ (n₀ - (L_R + 1)) + (2 * L_R + 1))
      linarith
    have hnn : 0 ≤ ((min N (n₀ + L_R) : ℕ) : ℝ) - ((n₀ - (L_R + 1) : ℕ) : ℝ) := by
      have : ((n₀ - (L_R + 1) : ℕ) : ℝ) ≤ ((min N (n₀ + L_R) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n₀ - (L_R + 1) ≤ min N (n₀ + L_R))
      linarith
    have hprod_le : (R ^ 2 / (2 * N)) *
        (((min N (n₀ + L_R) : ℕ) : ℝ) - ((n₀ - (L_R + 1) : ℕ) : ℝ)) ≤ 3 / 2 := by
      have h1 : (R ^ 2 / (2 * N)) * (2 * (L_R : ℝ) + 1) ≤
          (R ^ 2 / (2 * N)) * (2 * ((N : ℝ) / R ^ 2) + 1) := by gcongr
      have h2 : (R ^ 2 / (2 * N)) * (2 * ((N : ℝ) / R ^ 2) + 1) = 1 + R ^ 2 / (2 * N) := by
        field_simp [hN_pos.ne', hR_pos.ne']
      have h3 : R ^ 2 / (2 * N) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      have h4 := mul_le_mul_of_nonneg_left hhi_lo (by positivity : 0 ≤ R ^ 2 / (2 * N))
      linarith
    have herr1 : errDiff n₀ ≤ 1 := by
      have hprod_nn : 0 ≤ (R ^ 2 / (2 * N)) *
          (((min N (n₀ + L_R) : ℕ) : ℝ) - ((n₀ - (L_R + 1) : ℕ) : ℝ)) :=
        mul_nonneg (by positivity) hnn
      dsimp [errDiff]; rw [abs_le]; constructor <;> linarith
    exact mul_le_of_le_one_left hR_pos.le herr1
  have hmid_bd : ∀ n₀ ∈ mid, errDiff n₀ * R ≤ R ^ 3 / (2 * N) := by
    intro n₀ hn₀
    rw [Finset.mem_filter, Finset.mem_Icc] at hn₀
    have heq : min N (n₀ + L_R) = n₀ + L_R := min_eq_right (by omega)
    have hsub : ((n₀ + L_R : ℕ) : ℝ) - ((n₀ - (L_R + 1) : ℕ) : ℝ) = 2 * (L_R : ℝ) + 1 := by
      have hR' : ((n₀ + L_R : ℕ) : ℝ) = ((n₀ - (L_R + 1) : ℕ) : ℝ) + (2 * (L_R : ℝ) + 1) := by
        exact_mod_cast (by omega : n₀ + L_R = (n₀ - (L_R + 1)) + (2 * L_R + 1))
      linarith
    have h2lo := mul_le_mul_of_nonneg_left (by linarith : 2 * ((N : ℝ) / R ^ 2) - 1 ≤
      2 * (L_R : ℝ) + 1) (by positivity : 0 ≤ R ^ 2 / (2 * N))
    have h2hi := mul_le_mul_of_nonneg_left (by linarith : 2 * (L_R : ℝ) + 1 ≤
      2 * ((N : ℝ) / R ^ 2) + 1) (by positivity : 0 ≤ R ^ 2 / (2 * N))
    have h3 : (R ^ 2 / (2 * N)) * (2 * ((N : ℝ) / R ^ 2) - 1) = 1 - R ^ 2 / (2 * N) := by
      field_simp [hN_pos.ne', hR_pos.ne']
    have h4 : (R ^ 2 / (2 * N)) * (2 * ((N : ℝ) / R ^ 2) + 1) = 1 + R ^ 2 / (2 * N) := by
      field_simp [hN_pos.ne', hR_pos.ne']
    have herr : errDiff n₀ ≤ R ^ 2 / (2 * N) := by
      dsimp [errDiff]; rw [heq, hsub, abs_le]; constructor <;> linarith
    calc errDiff n₀ * R ≤ (R ^ 2 / (2 * N)) * R := mul_le_mul_of_nonneg_right herr hR_pos.le
      _ = R ^ 3 / (2 * N) := by ring
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N)
    (fun n₀ ↦ n₀ ≤ L_R ∨ N < n₀ + L_R)]
  change ∑ n₀ ∈ edge, errDiff n₀ * R + ∑ n₀ ∈ mid, errDiff n₀ * R ≤ _
  have hs1 : ∑ n₀ ∈ edge, errDiff n₀ * R ≤ 2 * (N : ℝ) / R := by
    calc ∑ n₀ ∈ edge, errDiff n₀ * R
        ≤ ∑ _n₀ ∈ edge, R := Finset.sum_le_sum hedge_bd
      _ = (edge.card : ℝ) * R := by simp
      _ ≤ (2 * (L_R : ℝ)) * R :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hedge_card) hR_pos.le
      _ ≤ (2 * ((N : ℝ) / R ^ 2)) * R := by gcongr
      _ = 2 * (N : ℝ) / R := by field_simp [hR_pos.ne']
  have hs2 : ∑ n₀ ∈ mid, errDiff n₀ * R ≤ R ^ 3 / 2 := by
    have hmid_card : (mid.card : ℝ) ≤ N := by
      have : mid.card ≤ N := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
      exact_mod_cast this
    calc ∑ n₀ ∈ mid, errDiff n₀ * R
        ≤ ∑ _n₀ ∈ mid, (R ^ 3 / (2 * N)) := Finset.sum_le_sum hmid_bd
      _ = (mid.card : ℝ) * (R ^ 3 / (2 * N)) := by simp
      _ ≤ (N : ℝ) * (R ^ 3 / (2 * N)) := mul_le_mul_of_nonneg_right hmid_card (by positivity)
      _ = R ^ 3 / 2 := by field_simp [hN_pos.ne']
  have hsqrtN_ge1 : 1 ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have hR3 : R ^ 3 / 2 ≤ (N : ℝ) * (R ^ 4 / Real.sqrt N) := by
    have hsqrt : (N : ℝ) * (R ^ 4 / Real.sqrt N) = R ^ 4 * Real.sqrt N := by
      have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
      have hs_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
      field_simp [hs_ne]; nlinarith [hsq]
    rw [hsqrt]
    have hR34 : R ^ 3 ≤ R ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have hR4_nn : 0 ≤ R ^ 4 := by positivity
    calc R ^ 3 / 2 ≤ R ^ 4 := by linarith
      _ ≤ R ^ 4 * Real.sqrt N := le_mul_of_one_le_right hR4_nn hsqrtN_ge1
  have hdiv_eq : 2 * (N : ℝ) / R = 2 * (N : ℝ) * (1 / R) := by ring
  have : 0 ≤ (N : ℝ) * (1 / R) := by positivity
  have : 0 ≤ (N : ℝ) * (R ^ 4 / Real.sqrt N) := by positivity
  linarith

private lemma norm_addConvFn_tail_le {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 1 ≤ R) (α : ℝ) :
    ‖∑ n ∈ (Finset.Icc (1 : ℤ) N + kerSupport N R) \ Finset.Icc (1 : ℤ) N,
        Finset.addConvFn (fun k ↦ (vonMangoldtInt k : ℂ))
          (fun k ↦ (majorArcKernel N R k : ℂ))
          (Finset.Icc (1 : ℤ) N) (kerSupport N R) n * CircleMethod.stdExp (n * α)‖ ≤
      4 * (N : ℝ) * (1 / R + R ^ 4 / Real.sqrt N) * (1 + Real.log (2 * R * N)) ^ 2 := by
  let L_R := ⌊(N : ℝ) / R ^ 2⌋₊
  let S₁ : Finset ℤ := Finset.Icc (1 : ℤ) N
  let S₂ : Finset ℤ := kerSupport N R
  let Λ_c : ℤ → ℂ := fun n ↦ (vonMangoldtInt n : ℂ)
  let bR_c : ℤ → ℂ := fun n ↦ (majorArcKernel N R n : ℂ)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hlog2RN_ge : 0 ≤ Real.log (2 * R * N) := Real.log_nonneg (by nlinarith)
  have hL1 : 1 ≤ 1 + Real.log (2 * R * N) := by linarith
  have hlogR_le : 1 + Real.log R ≤ 1 + Real.log (2 * R * N) := by gcongr; nlinarith
  have hlogN_le : Real.log N ≤ 1 + Real.log (2 * R * N) := by
    linarith [Real.log_le_log hN_pos (by nlinarith : (N : ℝ) ≤ 2 * R * N)]
  let K_out : Finset ℤ := S₁.filter (fun k ↦ k ≤ (L_R : ℤ) ∨ (N : ℤ) + 1 - L_R ≤ k)
  have hout_eq : ∀ n ∈ (S₁ + S₂) \ S₁,
      Finset.addConvFn Λ_c bR_c S₁ S₂ n =
        ∑ k ∈ K_out, if n - k ∈ S₂ then Λ_c k * bR_c (n - k) else 0 := by
    intro n hn
    rw [Finset.mem_sdiff] at hn
    rw [Finset.addConvFn_def, ← Finset.sum_filter]; symm; rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext k; simp only [K_out, Finset.mem_filter, Finset.mem_Icc, S₁, S₂, kerSupport]
    constructor
    · rintro ⟨⟨hk, _⟩, hmem⟩; exact ⟨hk, hmem⟩
    · rintro ⟨hk, hmem⟩; refine ⟨⟨hk, ?_⟩, hmem⟩
      by_contra! hnot; apply hn.2; rw [Finset.mem_Icc]; omega
  have hK_bd : ∑ k ∈ K_out, ‖Λ_c k‖ ≤ 2 * (L_R : ℝ) * Real.log N := by
    have hsub : K_out ⊆ (Finset.Icc 1 L_R).image Nat.cast ∪
        (Finset.Icc (N + 1 - L_R) N).image Nat.cast := by
      intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases hk.2 with _ | _
      · left; exact ⟨k.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · right; exact ⟨k.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hcard_le : (K_out.card : ℝ) ≤ 2 * (L_R : ℝ) := by
      have h1 : ((Finset.Icc 1 L_R).image (Nat.cast : ℕ → ℤ)).card ≤ L_R :=
        Finset.card_image_le.trans (by simp)
      have h2 : ((Finset.Icc (N + 1 - L_R) N).image (Nat.cast : ℕ → ℤ)).card ≤ L_R :=
        Finset.card_image_le.trans (by simp; omega)
      have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      exact_mod_cast (by omega : K_out.card ≤ 2 * L_R)
    have hterm : ∀ k ∈ K_out, ‖Λ_c k‖ ≤ Real.log N := by
      intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk
      dsimp [Λ_c]
      rw [Complex.norm_real, Real.norm_eq_abs, vonMangoldtInt_of_nonneg (by omega),
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
        (by exact_mod_cast (by omega : 0 < k.natAbs))
        (by exact_mod_cast (by omega : k.natAbs ≤ N)))
    calc ∑ k ∈ K_out, ‖Λ_c k‖ ≤ ∑ _k ∈ K_out, Real.log N := Finset.sum_le_sum hterm
      _ = (K_out.card : ℝ) * Real.log N := by simp
      _ ≤ 2 * (L_R : ℝ) * Real.log N := mul_le_mul_of_nonneg_right hcard_le (Real.log_nonneg hN1)
  have hswap_bd : ∑ n ∈ (S₁ + S₂) \ S₁, ‖Finset.addConvFn Λ_c bR_c S₁ S₂ n‖ ≤
      (∑ k ∈ K_out, ‖Λ_c k‖) * ∑ m ∈ S₂, |majorArcKernel N R m| := by
    calc ∑ n ∈ (S₁ + S₂) \ S₁, ‖Finset.addConvFn Λ_c bR_c S₁ S₂ n‖
        ≤ ∑ n ∈ (S₁ + S₂) \ S₁, ∑ k ∈ K_out,
            if n - k ∈ S₂ then ‖Λ_c k‖ * ‖bR_c (n - k)‖ else 0 := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [hout_eq n hn]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
            split_ifs
            · exact le_of_eq (norm_mul _ _)
            · simp)
      _ = ∑ k ∈ K_out, ‖Λ_c k‖ *
            ∑ n ∈ ((S₁ + S₂) \ S₁).filter (fun n ↦ n - k ∈ S₂), ‖bR_c (n - k)‖ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_filter, Finset.mul_sum]
      _ ≤ ∑ k ∈ K_out, ‖Λ_c k‖ * ∑ m ∈ S₂, |majorArcKernel N R m| := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m ↦ ‖bR_c m‖)
            (s := (((S₁ + S₂) \ S₁).filter (fun n ↦ n - k ∈ S₂)).image (· - k)) (t := S₂)
            (fun m hm ↦ by rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
                           exact (Finset.mem_filter.mp hn).2)
            (fun _ _ _ ↦ norm_nonneg _)
          rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)] at hle
          exact hle.trans_eq (Finset.sum_congr rfl fun m _ ↦ by
            simp [bR_c, Complex.norm_real, Real.norm_eq_abs])
      _ = (∑ k ∈ K_out, ‖Λ_c k‖) * ∑ m ∈ S₂, |majorArcKernel N R m| := (Finset.sum_mul _ _ _).symm
  have h1 : ∑ k ∈ K_out, ‖Λ_c k‖ ≤ 2 * ((N : ℝ) / R ^ 2) * Real.log N :=
    hK_bd.trans (by gcongr; exact Nat.floor_le (by positivity))
  have hmul := mul_le_mul h1 (sum_abs_majorArcKernel_le hN hR)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
  have hexp : 2 * ((N : ℝ) / R ^ 2) * Real.log N * (R * (1 + Real.log R) + R ^ 4 / (2 * N)) =
      2 * (N : ℝ) * (1 / R) * Real.log N * (1 + Real.log R) + R ^ 2 * Real.log N := by
    field_simp [hN_pos.ne', hR_pos.ne']
  have ht1 : 2 * (N : ℝ) * (1 / R) * Real.log N * (1 + Real.log R) ≤
      2 * (N : ℝ) * (1 / R) * (1 + Real.log (2 * R * N)) ^ 2 := by
    have hlr : Real.log N * (1 + Real.log R) ≤ (1 + Real.log (2 * R * N)) ^ 2 := by
      have : 0 ≤ 1 + Real.log R := add_nonneg zero_le_one (Real.log_nonneg hR)
      calc Real.log N * (1 + Real.log R)
          ≤ (1 + Real.log (2 * R * N)) * (1 + Real.log (2 * R * N)) :=
            mul_le_mul hlogN_le hlogR_le (by positivity) (by linarith)
        _ = (1 + Real.log (2 * R * N)) ^ 2 := (sq _).symm
    nlinarith [show 0 ≤ 2 * (N : ℝ) * (1 / R) by positivity]
  have ht2 : R ^ 2 * Real.log N ≤
      (N : ℝ) * (R ^ 4 / Real.sqrt N) * (1 + Real.log (2 * R * N)) ^ 2 := by
    have hsqrt : (N : ℝ) * (R ^ 4 / Real.sqrt N) = R ^ 4 * Real.sqrt N := by
      have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
      have hs_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
      field_simp [hs_ne]; nlinarith [hsq]
    rw [hsqrt]
    have hR24 : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have hsq1 : Real.log N ≤ (1 + Real.log (2 * R * N)) ^ 2 :=
      hlogN_le.trans (le_self_pow₀ hL1 (by norm_num : 2 ≠ 0))
    have hsqrt1 : 1 ≤ Real.sqrt N := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN1
    calc R ^ 2 * Real.log N
        ≤ R ^ 4 * (1 + Real.log (2 * R * N)) ^ 2 :=
          mul_le_mul hR24 hsq1 (Real.log_nonneg hN1) (by positivity)
      _ ≤ R ^ 4 * (1 + Real.log (2 * R * N)) ^ 2 * Real.sqrt N :=
          le_mul_of_one_le_right (by positivity) hsqrt1
      _ = R ^ 4 * Real.sqrt N * (1 + Real.log (2 * R * N)) ^ 2 := by ring
  calc ‖∑ n ∈ (S₁ + S₂) \ S₁,
          Finset.addConvFn Λ_c bR_c S₁ S₂ n * CircleMethod.stdExp (n * α)‖
      ≤ ∑ n ∈ (S₁ + S₂) \ S₁, ‖Finset.addConvFn Λ_c bR_c S₁ S₂ n * CircleMethod.stdExp (n * α)‖ :=
        norm_sum_le _ _
    _ = ∑ n ∈ (S₁ + S₂) \ S₁, ‖Finset.addConvFn Λ_c bR_c S₁ S₂ n‖ :=
        Finset.sum_congr rfl fun n _ ↦ by rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
    _ ≤ (∑ k ∈ K_out, ‖Λ_c k‖) * ∑ m ∈ S₂, |majorArcKernel N R m| := hswap_bd
    _ ≤ 4 * (N : ℝ) * (1 / R + R ^ 4 / Real.sqrt N) * (1 + Real.log (2 * R * N)) ^ 2 := by
        have : 0 ≤ (N : ℝ) * (1 / R) * (1 + Real.log (2 * R * N)) ^ 2 := by positivity
        have : 0 ≤ (N : ℝ) * (R ^ 4 / Real.sqrt N) * (1 + Real.log (2 * R * N)) ^ 2 := by positivity
        linarith

/-- Conditional GRH convolution estimate (standard Lean axioms): assuming
`GeneralizedRiemannHypothesis`, $\|\widehat{\Lambda \ast b_R} - \widehat{\Lambda_R}\|_\infty \ll
N\,(R^{-1} + R^4 N^{-1/2})\,(1 + \log(2RN))^2$ for all $N \ge 1$ and $R \ge 1$. -/
theorem norm_fourier_addConvFn_vonMangoldt_majorArcKernel_sub_le_of_grh :
    ∃ C : ℝ, 0 < C ∧ ∀ (_ : GeneralizedRiemannHypothesis) (N : ℕ) (_ : 1 ≤ N)
      (R : ℝ) (_ : 1 ≤ R) (α : ℝ),
      let L_R := ⌊(N : ℝ) / R ^ 2⌋₊
      let S₁ : Finset ℤ := Finset.Icc (1 : ℤ) N
      let S₂ : Finset ℤ := Finset.Icc (-(L_R : ℤ)) (L_R : ℤ)
      let Λ_c : ℤ → ℂ := fun n ↦ (vonMangoldtInt n : ℂ)
      let bR_c : ℤ → ℂ := fun n ↦ (majorArcKernel N R n : ℂ)
      let ΛR_c : ℤ → ℂ := fun n ↦ (heathBrownLambda R n : ℂ)
      ‖CircleMethod.fourierSum (Finset.addConvFn Λ_c bR_c S₁ S₂) (S₁ + S₂) α -
          CircleMethod.trigPoly ΛR_c 0 N α‖ ≤
        C * (N : ℝ) * (1 / R + R ^ 4 / Real.sqrt N) * (1 + Real.log (2 * R * N)) ^ 2 := by
  obtain ⟨C₀, hC₀, hgrh⟩ := exists_psiCharTwist_bound_nonneg_of_grh
  refine ⟨C₀ + 8, by positivity, fun hGRH N hN R hR α ↦ ?_⟩
  intro L_R S₁ S₂ Λ_c bR_c ΛR_c
  have hlog2RN_ge : 0 ≤ Real.log (2 * R * N) := by
    refine Real.log_nonneg ?_
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hsq1 : 1 ≤ (1 + Real.log (2 * R * N)) ^ 2 := one_le_pow₀ (by linarith)
  have hsplit_sum :
      CircleMethod.fourierSum (Finset.addConvFn Λ_c bR_c S₁ S₂) (S₁ + S₂) α -
          CircleMethod.trigPoly ΛR_c 0 N α =
        ∑ n ∈ S₁, (Finset.addConvFn Λ_c bR_c S₁ S₂ n - ΛR_c n) * CircleMethod.stdExp (n * α) +
        ∑ n ∈ (S₁ + S₂) \ S₁,
          Finset.addConvFn Λ_c bR_c S₁ S₂ n * CircleMethod.stdExp (n * α) := by
    rw [CircleMethod.fourierSum_def, CircleMethod.trigPoly_def, Ioc_zero_eq_Icc_one]
    have hsub_in : S₁ ⊆ S₁ + S₂ := fun n hn ↦
      Finset.mem_add.mpr ⟨n, hn, 0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, add_zero n⟩
    rw [← Finset.sum_sdiff hsub_in, add_comm (∑ n ∈ (S₁ + S₂) \ S₁, _), add_sub_right_comm]
    congr 1; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hbij : ∑ n ∈ S₁, ‖Finset.addConvFn Λ_c bR_c S₁ S₂ n - ΛR_c n‖ =
      ∑ n₀ ∈ Finset.Icc 1 N, ‖Finset.addConvFn Λ_c bR_c S₁ S₂ (n₀ : ℤ) - ΛR_c (n₀ : ℤ)‖ := by
    symm
    refine Finset.sum_nbij (Nat.cast : ℕ → ℤ)
      (fun n₀ hn₀ ↦ by rw [Finset.mem_Icc] at hn₀ ⊢; omega)
      (fun _ _ _ _ h ↦ Int.natCast_inj.mp h) (fun n hn ↦ ?_) (fun _ _ ↦ rfl)
    rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_Icc] at hn
    exact ⟨n.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      Int.toNat_of_nonneg (by omega)⟩
  have hbd_in :
      ‖∑ n ∈ S₁, (Finset.addConvFn Λ_c bR_c S₁ S₂ n - ΛR_c n) * CircleMethod.stdExp (n * α)‖ ≤
        (C₀ + 4) * (N : ℝ) * (1 / R + R ^ 4 / Real.sqrt N) *
          (1 + Real.log (2 * R * N)) ^ 2 := by
    calc ‖∑ n ∈ S₁, (Finset.addConvFn Λ_c bR_c S₁ S₂ n - ΛR_c n) * CircleMethod.stdExp (n * α)‖
        ≤ ∑ n ∈ S₁, ‖Finset.addConvFn Λ_c bR_c S₁ S₂ n - ΛR_c n‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
            rw [norm_mul, CircleMethod.norm_stdExp, mul_one])
      _ = ∑ n₀ ∈ Finset.Icc 1 N,
            ‖Finset.addConvFn Λ_c bR_c S₁ S₂ (n₀ : ℤ) - ΛR_c (n₀ : ℤ)‖ := hbij
      _ ≤ ∑ n₀ ∈ Finset.Icc 1 N, (C₀ * (R ^ 4 / Real.sqrt N) * (1 + Real.log (2 * R * N)) ^ 2 +
            |(R ^ 2 / (2 * N)) *
              (((min N (n₀ + L_R) : ℕ) : ℝ) - ((n₀ - (L_R + 1) : ℕ) : ℝ)) - 1| * R) :=
          Finset.sum_le_sum fun n₀ hn₀ ↦
            norm_addConvFn_sub_heathBrownLambda_pt hC₀ (hgrh hGRH) hN hR n₀
              (Finset.mem_Icc.mp hn₀).1 (Finset.mem_Icc.mp hn₀).2
      _ = (N : ℝ) * (C₀ * (R ^ 4 / Real.sqrt N) * (1 + Real.log (2 * R * N)) ^ 2) +
            ∑ n₀ ∈ Finset.Icc 1 N, |(R ^ 2 / (2 * N)) *
              (((min N (n₀ + L_R) : ℕ) : ℝ) - ((n₀ - (L_R + 1) : ℕ) : ℝ)) - 1| * R := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul]
      _ ≤ (N : ℝ) * (C₀ * (R ^ 4 / Real.sqrt N) * (1 + Real.log (2 * R * N)) ^ 2) +
            4 * (N : ℝ) * (1 / R + R ^ 4 / Real.sqrt N) * (1 + Real.log (2 * R * N)) ^ 2 := by
          have := le_mul_of_one_le_right
            (by positivity : 0 ≤ 4 * (N : ℝ) * (1 / R + R ^ 4 / Real.sqrt N)) hsq1
          linarith [sum_errDiff_le hN hR]
      _ ≤ (C₀ + 4) * (N : ℝ) * (1 / R + R ^ 4 / Real.sqrt N) *
            (1 + Real.log (2 * R * N)) ^ 2 := by
          have : 0 ≤ C₀ * (N : ℝ) * (1 / R) * (1 + Real.log (2 * R * N)) ^ 2 := by positivity
          linarith
  have hbd_out := norm_addConvFn_tail_le hN hR α
  rw [hsplit_sum]
  have htri := norm_add_le
    (∑ n ∈ S₁, (Finset.addConvFn Λ_c bR_c S₁ S₂ n - ΛR_c n) * CircleMethod.stdExp (n * α))
    (∑ n ∈ (S₁ + S₂) \ S₁, Finset.addConvFn Λ_c bR_c S₁ S₂ n * CircleMethod.stdExp (n * α))
  have hcomb :
      (C₀ + 4) * (N : ℝ) * (1 / R + R ^ 4 / Real.sqrt N) * (1 + Real.log (2 * R * N)) ^ 2 +
        4 * (N : ℝ) * (1 / R + R ^ 4 / Real.sqrt N) * (1 + Real.log (2 * R * N)) ^ 2 =
      (C₀ + 8) * (N : ℝ) * (1 / R + R ^ 4 / Real.sqrt N) * (1 + Real.log (2 * R * N)) ^ 2 := by
    ring
  linarith

/-! ### Major-arc extraction by $b_R$ -/

private lemma inv_mul_le_distInt_div_sub_div_of_lt {r₁ r₂ b₁ b₂ : ℕ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hb₁ : b₁ < r₁) (hb₂ : b₂ < r₂)
    (hcop₁ : Nat.Coprime b₁ r₁) (hcop₂ : Nat.Coprime b₂ r₂) (hne : (r₁, b₁) ≠ (r₂, b₂)) :
    1 / ((r₁ : ℝ) * r₂) ≤ Real.distInt ((b₁ : ℝ) / r₁ - (b₂ : ℝ) / r₂) := by
  have hrr_pos : (0 : ℝ) < (r₁ : ℝ) * r₂ := mul_pos (Nat.cast_pos.mpr hr₁) (Nat.cast_pos.mpr hr₂)
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((b₁ : ℝ) / r₁ - (b₂ : ℝ) / r₂)
  rw [hm]
  set K : ℤ := (b₁ : ℤ) * r₂ - (b₂ : ℤ) * r₁ - m * r₁ * r₂
  have hfrac : (b₁ : ℝ) / r₁ - (b₂ : ℝ) / r₂ - m = (K : ℝ) / ((r₁ : ℝ) * r₂) := by
    have hr₁_ne : (r₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr₁).ne'
    have hr₂_ne : (r₂ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr₂).ne'
    dsimp [K]; field_simp; push_cast; ring
  rw [hfrac, abs_div, abs_of_pos hrr_pos]
  refine div_le_div_of_nonneg_right ?_ hrr_pos.le
  have hK_ne : K ≠ 0 := by
    intro hK0
    have heq : (b₁ : ℤ) * r₂ - (b₂ : ℤ) * r₁ = m * r₁ * r₂ := by dsimp [K] at hK0; linarith
    have hd1 : r₁ ∣ r₂ := hcop₁.symm.dvd_of_dvd_mul_left (Int.ofNat_dvd.mp
      ⟨(b₂ : ℤ) + m * r₂, by push_cast; linarith⟩)
    have hd2 : r₂ ∣ r₁ := hcop₂.symm.dvd_of_dvd_mul_left (Int.ofNat_dvd.mp
      ⟨(b₁ : ℤ) - m * r₁, by push_cast; linarith⟩)
    obtain rfl : r₁ = r₂ := Nat.dvd_antisymm hd1 hd2
    have hdiff : (b₁ : ℤ) - b₂ = m * r₁ :=
      mul_right_cancel₀ (by exact_mod_cast (by omega : r₁ ≠ 0) : (r₁ : ℤ) ≠ 0) (by linarith)
    have hm0 : m = 0 := by
      by_contra hm_ne
      have hge : (r₁ : ℤ) ≤ |m * (r₁ : ℤ)| := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg r₁)]
        exact le_mul_of_one_le_left (Int.natCast_nonneg r₁) (Int.one_le_abs hm_ne)
      have hlt : |(b₁ : ℤ) - b₂| < (r₁ : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
      rw [← hdiff] at hge; linarith
    rw [hm0, zero_mul] at hdiff
    exact hne (Prod.ext rfl (by omega))
  exact_mod_cast Int.one_le_abs hK_ne

private lemma distInt_div_sub_div_ge_of_ne {r b₁ b₂ : ℕ}
    (hb₁ : b₁ < r) (hb₂ : b₂ < r) (hne : b₁ ≠ b₂) :
    let s := min ((b₁ : ℤ) - b₂).natAbs (r - ((b₁ : ℤ) - b₂).natAbs)
    1 ≤ s ∧ s ≤ r / 2 ∧ (s : ℝ) / r ≤ Real.distInt ((b₁ : ℝ) / r - (b₂ : ℝ) / r) := by
  intro s
  set d : ℕ := ((b₁ : ℤ) - b₂).natAbs
  have hd : (b₁ : ℤ) - b₂ = d ∨ (b₁ : ℤ) - b₂ = -(d : ℤ) := Int.natAbs_eq _
  have hd_pos : 1 ≤ d := by rcases hd with h | h <;> omega
  have hd_lt : d < r := by rcases hd with h | h <;> omega
  have hs_def : s = min d (r - d) := rfl
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  refine ⟨by omega, by omega, ?_⟩
  obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq ((b₁ : ℝ) / r - (b₂ : ℝ) / r)
  rw [hk, show (b₁ : ℝ) / r - (b₂ : ℝ) / r - k = (((b₁ : ℤ) - b₂ - k * r : ℤ) : ℝ) / r by
    field_simp [hr_pos.ne']; push_cast; ring, abs_div, abs_of_pos hr_pos]
  refine div_le_div_of_nonneg_right ?_ hr_pos.le
  have hk_abs : (s : ℤ) ≤ |(b₁ : ℤ) - b₂ - k * r| := by
    have h1 : s ≤ d := min_le_left _ _
    have h2 : s ≤ r - d := min_le_right _ _
    rw [le_abs]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = -1 ∨ 2 ≤ k ∨ k ≤ -2) with
      rfl | rfl | rfl | hk2 | hk2
    · rcases hd with h | h <;> omega
    · rcases hd with h | h <;> omega
    · rcases hd with h | h <;> omega
    · have : 2 * (r : ℤ) ≤ k * r := by nlinarith
      rcases hd with h | h <;> omega
    · have : k * r ≤ -(2 * (r : ℤ)) := by nlinarith
      rcases hd with h | h <;> omega
  exact_mod_cast hk_abs

private lemma fourierSum_majorArcKernel_eq_sum_pairs (N : ℕ) (R : ℝ) (α : ℝ) :
    let L_R := ⌊(N : ℝ) / R ^ 2⌋₊
    let S₂ : Finset ℤ := Finset.Icc (-(L_R : ℤ)) (L_R : ℤ)
    let B : ℕ → Finset ℕ := fun r ↦ (Finset.range r).filter (Nat.Coprime · r)
    let P : Finset (ℕ × ℕ) := (Finset.Icc 1 ⌊R⌋₊).biUnion fun r ↦ (B r).image (r, ·)
    CircleMethod.fourierSum (fun n ↦ (majorArcKernel N R n : ℂ)) S₂ α =
      ((R ^ 2 / (2 * N) : ℝ) : ℂ) *
        ∑ p ∈ P, ∑ n ∈ S₂, CircleMethod.stdExp ((n : ℝ) * (α - (p.2 : ℝ) / p.1)) := by
  intro L_R S₂ B P
  rw [CircleMethod.fourierSum_def]
  have hker : ∀ n ∈ S₂, (majorArcKernel N R n : ℂ) * CircleMethod.stdExp (n * α) =
      ((R ^ 2 / (2 * N) : ℝ) : ℂ) * ∑ p ∈ P,
        CircleMethod.stdExp ((n : ℝ) * (α - (p.2 : ℝ) / p.1)) := by
    intro n hn
    have hnat : n.natAbs ≤ L_R := by rw [Finset.mem_Icc] at hn; omega
    rw [majorArcKernel_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hnat))]
    push_cast; rw [mul_assoc]; congr 1; rw [Finset.sum_mul]
    have hdisj : (Finset.Icc 1 ⌊R⌋₊ : Set ℕ).PairwiseDisjoint (fun r ↦ (B r).image (r, ·)) := by
      intro r₁ _ r₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨_, _, h⟩
      exact hne ((Prod.ext_iff.mp h).1.symm)
    dsimp only [P]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have : NeZero r := ⟨by have := (Finset.mem_Icc.mp hr).1; omega⟩
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2),
      ← ZMod.intRamanujanSum_neg_right r n, ← ZMod.ramanujanSum_intCast_eq_intRamanujanSum,
      ZMod.ramanujanSum_eq_sum_coprime, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hstd : ZMod.stdAddChar (((-n : ℤ) : ZMod r) * (b : ZMod r)) =
        CircleMethod.stdExp (-((n : ℝ) * (b : ℝ) / r)) := by
      rw [← show ((((-n : ℤ) * (b : ℤ) : ℤ) : ℝ) / r) = -((n : ℝ) * (b : ℝ) / r) by
        push_cast; ring, CircleMethod.stdExp_div_eq_stdAddChar]
      simp
    rw [hstd, ← CircleMethod.stdExp_add]; congr 1; ring
  rw [Finset.sum_congr rfl hker, ← Finset.mul_sum, Finset.sum_comm]

private lemma sum_row_erase_inv_distInt_le (R : ℝ) (hR : 1 ≤ R) (α : ℝ) (r₀ b₀ r : ℕ)
    (hr : r ∈ Finset.Icc 1 ⌊R⌋₊)
    (hmin_lb : ∀ b ∈ (if r = r₀ then ((Finset.range r).filter (Nat.Coprime · r)).erase b₀
        else (Finset.range r).filter (Nat.Coprime · r)),
      1 / (2 * R ^ 2) ≤ Real.distInt (α - (b : ℝ) / r)) :
    ∑ b ∈ (if r = r₀ then ((Finset.range r).filter (Nat.Coprime · r)).erase b₀
        else (Finset.range r).filter (Nat.Coprime · r)),
      (Real.distInt (α - (b : ℝ) / r))⁻¹ ≤ 10 * R ^ 2 := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hrR : (r : ℝ) ≤ R :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hr).2).trans (Nat.floor_le hR_pos.le)
  let B := (Finset.range r).filter (Nat.Coprime · r)
  let Br' : Finset ℕ := if r = r₀ then B.erase b₀ else B
  have hlt_Br' : ∀ b ∈ Br', b < r := by
    intro b hb; dsimp [Br', B] at hb; split_ifs at hb
    · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).1
    · exact Finset.mem_range.mp (Finset.mem_filter.mp hb).1
  by_cases hne : Br'.Nonempty
  · obtain ⟨br, hbr, hbr_min⟩ :=
      Finset.exists_min_image Br' (fun b ↦ Real.distInt (α - (b : ℝ) / r)) hne
    have hbr_inv : (Real.distInt (α - (br : ℝ) / r))⁻¹ ≤ 2 * R ^ 2 := by
      simpa [one_div_div] using one_div_le_one_div_of_le (by positivity) (hmin_lb br hbr)
    let phi : ℕ → ℕ := fun b ↦ min ((b : ℤ) - br).natAbs (r - ((b : ℤ) - br).natAbs)
    have hterm : ∀ b ∈ Br'.erase br,
        (Real.distInt (α - (b : ℝ) / r))⁻¹ ≤ 2 * (r : ℝ) / (phi b : ℝ) := by
      intro b hb
      have hinfo := distInt_div_sub_div_ge_of_ne (hlt_Br' b (Finset.mem_erase.mp hb).2)
        (hlt_Br' br hbr) (Finset.mem_erase.mp hb).1
      dsimp only at hinfo
      have hs_pos : (0 : ℝ) < (phi b : ℝ) := Nat.cast_pos.mpr hinfo.1
      have h1 : Real.distInt ((b : ℝ) / r - (br : ℝ) / r) ≤
          Real.distInt ((b : ℝ) / r - α) + Real.distInt (α - (br : ℝ) / r) :=
        Real.distInt_sub_le _ α _
      rw [Real.distInt_sub_comm ((b : ℝ) / r) α] at h1
      have hlb : (phi b : ℝ) / (2 * r) ≤ Real.distInt (α - (b : ℝ) / r) := by
        have hdiv2 : (phi b : ℝ) / (2 * r) = ((phi b : ℝ) / r) / 2 := by ring
        linarith [hinfo.2.2, hbr_min b (Finset.mem_erase.mp hb).2]
      rw [← one_div]
      simpa [one_div_div, mul_comm (2 : ℝ) (r : ℝ)] using
        one_div_le_one_div_of_le (by positivity) hlb
    have hfiber : ∀ s ∈ Finset.Icc 1 (r / 2),
        ((Br'.erase br).filter (fun b ↦ phi b = s)).card ≤ 4 := by
      intro s _
      have hsub : (Br'.erase br).filter (fun b ↦ phi b = s) ⊆
          ({br + s, br - s, br + (r - s), br - (r - s)} : Finset ℕ) := by
        intro b hb; rw [Finset.mem_filter, Finset.mem_erase] at hb
        have hb_lt := hlt_Br' b hb.1.2
        have hbr_lt := hlt_Br' br hbr
        have hphi : phi b = s := hb.2; dsimp [phi] at hphi
        set d : ℕ := ((b : ℤ) - br).natAbs
        have hd : (b : ℤ) - br = d ∨ (b : ℤ) - br = -(d : ℤ) := Int.natAbs_eq _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hd with h | h <;> omega
      have h1 := Finset.card_insert_le (br + s) {br - s, br + (r - s), br - (r - s)}
      have h2 := Finset.card_insert_le (br - s) {br + (r - s), br - (r - s)}
      have h3 := Finset.card_insert_le (br + (r - s)) {br - (r - s)}
      simp at h3; have := Finset.card_le_card hsub; omega
    have himg_sub : (Br'.erase br).image phi ⊆ Finset.Icc 1 (r / 2) := by
      intro s hs; rcases Finset.mem_image.mp hs with ⟨b, hb, rfl⟩
      have hinfo := distInt_div_sub_div_ge_of_ne (hlt_Br' b (Finset.mem_erase.mp hb).2)
        (hlt_Br' br hbr) (Finset.mem_erase.mp hb).1
      exact Finset.mem_Icc.mpr ⟨hinfo.1, hinfo.2.1⟩
    have hrest : ∑ b ∈ Br'.erase br, (Real.distInt (α - (b : ℝ) / r))⁻¹ ≤ 8 * R ^ 2 := by
      calc ∑ b ∈ Br'.erase br, (Real.distInt (α - (b : ℝ) / r))⁻¹
          ≤ ∑ b ∈ Br'.erase br, 2 * (r : ℝ) / (phi b : ℝ) := Finset.sum_le_sum hterm
        _ = ∑ s ∈ (Br'.erase br).image phi,
              ∑ _b ∈ (Br'.erase br).filter (fun b ↦ phi b = s), 2 * (r : ℝ) / (s : ℝ) := by
            rw [← Finset.sum_fiberwise_of_maps_to (fun b hb ↦ Finset.mem_image_of_mem phi hb)]
            exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun b hb ↦ by
              rw [(Finset.mem_filter.mp hb).2]
        _ ≤ ∑ s ∈ (Br'.erase br).image phi, 4 * (2 * (r : ℝ) / (s : ℝ)) := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber s (himg_sub hs))
              (by positivity)
        _ ≤ ∑ s ∈ Finset.Icc 1 (r / 2), 8 * (r : ℝ) / (s : ℝ) :=
            (Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ ↦ by positivity)).trans
              (Finset.sum_le_sum fun _ _ ↦ le_of_eq (by ring))
        _ = 8 * (r : ℝ) * ∑ s ∈ Finset.Icc 1 (r / 2), (s : ℝ)⁻¹ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 8 * (r : ℝ) * (1 + Real.log (r : ℝ)) := by
            gcongr
            by_cases hrh : 1 ≤ r / 2
            · refine (Nat.sum_Icc_inv_le_log_add_one hrh).trans ?_
              linarith [Real.log_le_log (by exact_mod_cast hrh : (0 : ℝ) < (r / 2 : ℕ))
                (by exact_mod_cast Nat.div_le_self r 2 : ((r / 2 : ℕ) : ℝ) ≤ r)]
            · have hr0 : r / 2 = 0 := by omega
              rw [hr0, Finset.Icc_eq_empty_of_lt (by decide), Finset.sum_empty]
              exact add_nonneg zero_le_one (Real.log_natCast_nonneg r)
        _ ≤ 8 * (r : ℝ) * (r : ℝ) := by
            gcongr; linarith [Real.log_le_sub_one_of_pos hr_pos]
        _ ≤ 8 * R ^ 2 := by
            have : (r : ℝ) * (r : ℝ) ≤ R ^ 2 := by
              rw [sq]; exact mul_le_mul hrR hrR hr_pos.le hR_pos.le
            linarith
    rw [← Finset.add_sum_erase Br' (fun b ↦ (Real.distInt (α - (b : ℝ) / r))⁻¹) hbr]
    change (Real.distInt (α - (br : ℝ) / r))⁻¹ + ∑ b ∈ Br'.erase br, _ ≤ _
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    change ∑ b ∈ Br', _ ≤ _
    rw [hne, Finset.sum_empty]; positivity

private lemma sum_erase_fourierSum_majorArcKernel_le (N : ℕ) (hN : 1 ≤ N) (R : ℝ) (hR : 1 ≤ R)
    (α : ℝ) (p₀ : ℕ × ℕ) (hp₀ : p₀ ∈ (Finset.Icc 1 ⌊R⌋₊).biUnion
      fun r ↦ ((Finset.range r).filter (Nat.Coprime · r)).image (r, ·))
    (hmin : ∀ p ∈ (Finset.Icc 1 ⌊R⌋₊).biUnion
      fun r ↦ ((Finset.range r).filter (Nat.Coprime · r)).image (r, ·),
      Real.distInt (α - (p₀.2 : ℝ) / p₀.1) ≤ Real.distInt (α - (p.2 : ℝ) / p.1)) :
    let L_R := ⌊(N : ℝ) / R ^ 2⌋₊
    let S₂ : Finset ℤ := Finset.Icc (-(L_R : ℤ)) (L_R : ℤ)
    let B : ℕ → Finset ℕ := fun r ↦ (Finset.range r).filter (Nat.Coprime · r)
    let P : Finset (ℕ × ℕ) := (Finset.Icc 1 ⌊R⌋₊).biUnion fun r ↦ (B r).image (r, ·)
    ((R ^ 2 / (2 * N) : ℝ)) *
        ‖∑ p ∈ P.erase p₀, ∑ n ∈ S₂, CircleMethod.stdExp ((n : ℝ) * (α - (p.2 : ℝ) / p.1))‖ ≤
      5 * R ^ 5 / N := by
  intro L_R S₂ B P
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  rcases Finset.mem_biUnion.mp hp₀ with ⟨r₀, hr₀, hp₀_img⟩
  rcases Finset.mem_image.mp hp₀_img with ⟨b₀, hb₀, rfl⟩
  have hr₀1 : 1 ≤ r₀ := (Finset.mem_Icc.mp hr₀).1
  have hb₀_lt : b₀ < r₀ := Finset.mem_range.mp (Finset.mem_filter.mp hb₀).1
  have hb₀_cop : Nat.Coprime b₀ r₀ := (Finset.mem_filter.mp hb₀).2
  have hpair_bd : ∀ p ∈ P.erase (r₀, b₀),
      ‖∑ n ∈ S₂, CircleMethod.stdExp ((n : ℝ) * (α - (p.2 : ℝ) / p.1))‖ ≤
        (Real.distInt (α - (p.2 : ℝ) / p.1))⁻¹ ∧
      1 / (2 * R ^ 2) ≤ Real.distInt (α - (p.2 : ℝ) / p.1) := by
    intro p hp
    have hne : p ≠ (r₀, b₀) := (Finset.mem_erase.mp hp).1
    rcases Finset.mem_biUnion.mp (Finset.mem_erase.mp hp).2 with ⟨r, hr, hp_img⟩
    rcases Finset.mem_image.mp hp_img with ⟨b, hb, rfl⟩
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrR : (r : ℝ) ≤ R :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hr).2).trans (Nat.floor_le hR_pos.le)
    have hr₀R : (r₀ : ℝ) ≤ R :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hr₀).2).trans (Nat.floor_le hR_pos.le)
    have hspac := inv_mul_le_distInt_div_sub_div_of_lt hr1 hr₀1
      (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) hb₀_lt
      (Finset.mem_filter.mp hb).2 hb₀_cop hne
    have h1R2 : 1 / R ^ 2 ≤ 1 / ((r : ℝ) * r₀) :=
      one_div_le_one_div_of_le (by positivity)
        (by rw [sq]; exact mul_le_mul hrR hr₀R (by positivity) hR_pos.le)
    have htri : Real.distInt ((b : ℝ) / r - (b₀ : ℝ) / r₀) ≤
        2 * Real.distInt (α - (b : ℝ) / r) := by
      have h1 : Real.distInt ((b : ℝ) / r - (b₀ : ℝ) / r₀) ≤
          Real.distInt ((b : ℝ) / r - α) + Real.distInt (α - (b₀ : ℝ) / r₀) :=
        Real.distInt_sub_le _ α _
      rw [Real.distInt_sub_comm ((b : ℝ) / r) α] at h1
      linarith [hmin (r, b) (Finset.mem_erase.mp hp).2]
    have hdist_lb : 1 / (2 * R ^ 2) ≤ Real.distInt (α - (b : ℝ) / r) := by
      have : 1 / (2 * R ^ 2) = (1 / R ^ 2) / 2 := by ring
      linarith
    have hIoc : S₂ = Finset.Ioc (-(L_R : ℤ) - 1) (L_R : ℤ) := by
      ext n; simp only [S₂, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hIoc]
    exact ⟨(CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (by omega) _).trans
      (Real.expSumCap_le_inv_distInt (lt_of_lt_of_le (by positivity) hdist_lb)), hdist_lb⟩
  have hpart_erase : P.erase (r₀, b₀) = (Finset.Icc 1 ⌊R⌋₊).biUnion
      fun r ↦ (if r = r₀ then (B r).erase b₀ else B r).image (r, ·) := by
    ext ⟨r, b⟩
    simp only [P, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨hne, r', hr', b', hb', heq⟩
      rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
      refine ⟨r', hr', b', ?_, rfl⟩
      split_ifs with hrr0
      · subst hrr0; exact Finset.mem_erase.mpr ⟨fun hb ↦ hne (Prod.ext rfl hb), hb'⟩
      · exact hb'
    · rintro ⟨r', hr', b', hb', heq⟩
      rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
      split_ifs at hb' with hrr0
      · subst hrr0; rw [Finset.mem_erase] at hb'
        exact ⟨fun h ↦ hb'.1 (Prod.ext_iff.mp h).2, r', hr', b', hb'.2, rfl⟩
      · exact ⟨fun h ↦ hrr0 (Prod.ext_iff.mp h).1, r', hr', b', hb', rfl⟩
  have hdisj_e : (Finset.Icc 1 ⌊R⌋₊ : Set ℕ).PairwiseDisjoint
      (fun r ↦ (if r = r₀ then (B r).erase b₀ else B r).image (r, ·)) := by
    intro r₁ _ r₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨_, _, h⟩
    exact hne ((Prod.ext_iff.mp h).1.symm)
  have hrow : ∀ r ∈ Finset.Icc 1 ⌊R⌋₊,
      ∑ b ∈ (if r = r₀ then (B r).erase b₀ else B r),
        (Real.distInt (α - (b : ℝ) / r))⁻¹ ≤ 10 * R ^ 2 := by
    intro r hr
    refine sum_row_erase_inv_distInt_le R hR α r₀ b₀ r hr fun b hb ↦ (hpair_bd (r, b) ?_).2
    rw [hpart_erase]; exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
  calc (R ^ 2 / (2 * N)) *
        ‖∑ p ∈ P.erase (r₀, b₀), ∑ n ∈ S₂, CircleMethod.stdExp ((n : ℝ) * (α - (p.2 : ℝ) / p.1))‖
      ≤ (R ^ 2 / (2 * N)) * ∑ p ∈ P.erase (r₀, b₀), (Real.distInt (α - (p.2 : ℝ) / p.1))⁻¹ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun p hp ↦ (hpair_bd p hp).1)) (by positivity)
    _ = (R ^ 2 / (2 * N)) * ∑ r ∈ Finset.Icc 1 ⌊R⌋₊,
          ∑ b ∈ (if r = r₀ then (B r).erase b₀ else B r), (Real.distInt (α - (b : ℝ) / r))⁻¹ := by
        congr 1; rw [hpart_erase, Finset.sum_biUnion hdisj_e]
        exact Finset.sum_congr rfl fun r _ ↦
          Finset.sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2)
    _ ≤ (R ^ 2 / (2 * N)) * ∑ _r ∈ Finset.Icc 1 ⌊R⌋₊, (10 * R ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrow) (by positivity)
    _ = (R ^ 2 / (2 * N)) * ((⌊R⌋₊ : ℝ) * (10 * R ^ 2)) := by simp
    _ ≤ (R ^ 2 / (2 * N)) * (R * (10 * R ^ 2)) := by gcongr; exact Nat.floor_le hR_pos.le
    _ = 5 * R ^ 5 / N := by ring

private lemma exists_closest_coprime_pair {R : ℝ} (hR : 1 ≤ R) (α : ℝ) :
    let B : ℕ → Finset ℕ := fun r ↦ (Finset.range r).filter (Nat.Coprime · r)
    let P : Finset (ℕ × ℕ) := (Finset.Icc 1 ⌊R⌋₊).biUnion fun r ↦ (B r).image (r, ·)
    ∃ p₀ ∈ P, ∀ p ∈ P,
      Real.distInt (α - (p₀.2 : ℝ) / p₀.1) ≤ Real.distInt (α - (p.2 : ℝ) / p.1) := by
  intro B P
  have hPne : P.Nonempty := ⟨(1, 0), Finset.mem_biUnion.mpr ⟨1, Finset.mem_Icc.mpr
    ⟨le_rfl, Nat.floor_pos.mpr hR⟩, Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr one_pos, by simp⟩, rfl⟩⟩⟩
  exact Finset.exists_min_image P (fun p ↦ Real.distInt (α - (p.2 : ℝ) / p.1)) hPne

private lemma exists_coprime_pair_distInt_le_of_mem_majorArc {N : ℕ} {R α : ℝ}
    (hα : α ∈ majorArc (N : ℝ) R) :
    let B : ℕ → Finset ℕ := fun r ↦ (Finset.range r).filter (Nat.Coprime · r)
    let P : Finset (ℕ × ℕ) := (Finset.Icc 1 ⌊R⌋₊).biUnion fun r ↦ (B r).image (r, ·)
    ∃ p' ∈ P, Real.distInt (α - (p'.2 : ℝ) / p'.1) ≤ R / N := by
  intro B P
  rw [mem_majorArc_iff] at hα
  rcases hα.2 with ⟨q₁, hq₁1, hq₁R, a₁, hdist₁⟩
  let g : ℕ := Int.gcd a₁ q₁
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_right a₁.natAbs hq₁1
  have hgq : g ∣ q₁ := Nat.gcd_dvd_right a₁.natAbs q₁
  have hga : (g : ℤ) ∣ a₁ := Int.gcd_dvd_left a₁ q₁
  let q' : ℕ := q₁ / g
  let a' : ℤ := a₁ / (g : ℤ)
  have hq'1 : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd hq₁1 hgq) hg1
  have hq'R : q' ≤ ⌊R⌋₊ := Nat.le_floor ((Nat.cast_le.mpr (Nat.div_le_self q₁ g)).trans hq₁R)
  have hcop' : IsCoprime a' (q' : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    have hgcd := Int.gcd_div hga (by exact_mod_cast hgq : (g : ℤ) ∣ q₁)
    rw [show Int.gcd a₁ (q₁ : ℤ) = g from rfl, Int.natAbs_natCast, Nat.div_self hg1] at hgcd
    exact hgcd
  let b' : ℕ := (a' % (q' : ℤ)).toNat
  have hq'Z : (0 : ℤ) < q' := by exact_mod_cast hq'1
  have hb'_eq : (b' : ℤ) = a' % (q' : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a' hq'Z.ne')
  have hb'_lt : b' < q' := by have := Int.emod_lt_of_pos a' hq'Z; omega
  have hb'_cop : Nat.Coprime b' q' := by
    rw [Nat.coprime_iff_gcd_eq_one, show b'.gcd q' = Int.gcd (b' : ℤ) (q' : ℤ) from rfl,
      hb'_eq, Int.gcd_emod]
    exact Int.isCoprime_iff_nat_coprime.mp hcop'
  have hmem' : (q', b') ∈ P := Finset.mem_biUnion.mpr ⟨q', Finset.mem_Icc.mpr ⟨hq'1, hq'R⟩,
    Finset.mem_image.mpr ⟨b', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb'_lt, hb'_cop⟩, rfl⟩⟩
  have hfrac_eq : (a₁ : ℝ) / q₁ = (a' : ℝ) / q' := by
    have hg_ne : (g : ℝ) ≠ 0 := (Nat.cast_pos.mpr hg1).ne'
    have hq'ne : (q' : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq'1).ne'
    have hq₁_eq : (q₁ : ℝ) = (q' : ℝ) * g := by exact_mod_cast (Nat.div_mul_cancel hgq).symm
    have ha₁_eq : (a₁ : ℝ) = (a' : ℝ) * g := by exact_mod_cast (Int.ediv_mul_cancel hga).symm
    rw [ha₁_eq, hq₁_eq]; field_simp
  have hdist_eq : Real.distInt (α - (b' : ℝ) / q') = Real.distInt (α - (a₁ : ℝ) / q₁) := by
    have hmod : (b' : ℤ) = a' - (a' / (q' : ℤ)) * q' := by
      have := Int.ediv_mul_add_emod a' q'; linarith
    have hsub : α - (b' : ℝ) / q' = (α - (a₁ : ℝ) / q₁) + ((a' / (q' : ℤ) : ℤ) : ℝ) := by
      rw [hfrac_eq]
      have hq'ne : (q' : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq'1).ne'
      have hb'R : (b' : ℝ) = (a' : ℝ) - ((a' / (q' : ℤ) : ℤ) : ℝ) * q' := by exact_mod_cast hmod
      rw [hb'R]; field_simp; ring
    rw [hsub, Real.distInt_add_intCast]
  exact ⟨(q', b'), hmem', hdist_eq ▸ hdist₁⟩

/-- Major-arc approximation $\widehat{b_R}(\alpha) = 1 + O(R^{-1} + R^5 / N)$ on
$\mathfrak{M}(R)$. -/
theorem norm_fourierSum_majorArcKernel_sub_one_le_of_mem_majorArc :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (_ : 1 ≤ N) (R : ℝ) (_ : 2 ≤ R) (_ : R ^ 5 ≤ N)
      {α : ℝ} (_ : α ∈ majorArc (N : ℝ) R),
      let L_R := ⌊(N : ℝ) / R ^ 2⌋₊
      let S₂ : Finset ℤ := Finset.Icc (-(L_R : ℤ)) (L_R : ℤ)
      ‖CircleMethod.fourierSum (fun n ↦ (majorArcKernel N R n : ℂ)) S₂ α - 1‖ ≤
        C * (1 / R + R ^ 5 / N) := by
  refine ⟨14, by norm_num, fun N hN R hR hR5N α hα ↦ ?_⟩
  intro L_R S₂
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hR_pos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hR2N : R ^ 2 ≤ N := (pow_le_pow_right₀ hR1 (by norm_num : 2 ≤ 5)).trans hR5N
  let B : ℕ → Finset ℕ := fun r ↦ (Finset.range r).filter (Nat.Coprime · r)
  let P : Finset (ℕ × ℕ) := (Finset.Icc 1 ⌊R⌋₊).biUnion fun r ↦ (B r).image (r, ·)
  obtain ⟨⟨q, a⟩, hqa, hmin⟩ := exists_closest_coprime_pair hR1 α
  obtain ⟨p', hp', hp'_dist⟩ := exists_coprime_pair_distInt_le_of_mem_majorArc hα
  have hdist_qa : Real.distInt (α - (a : ℝ) / q) ≤ R / N := (hmin p' hp').trans hp'_dist
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (α - (a : ℝ) / q)
  set δ : ℝ := (α - (a : ℝ) / q) - m
  have hδ_le : |δ| ≤ R / N := hm ▸ hdist_qa
  have hS₂_card : (S₂.card : ℝ) = 2 * (L_R : ℝ) + 1 := by
    have hc : S₂.card = 2 * L_R + 1 := by dsimp [S₂]; rw [Int.card_Icc]; omega
    rw [hc]; push_cast; ring
  have hLR_le : (L_R : ℝ) ≤ (N : ℝ) / R ^ 2 := Nat.floor_le (by positivity)
  have hLR_gt : (N : ℝ) / R ^ 2 - 1 < (L_R : ℝ) := by
    linarith [Nat.lt_floor_add_one ((N : ℝ) / R ^ 2)]
  have hcard_diff : |(R ^ 2 / (2 * N)) * (S₂.card : ℝ) - 1| ≤ R ^ 2 / (2 * N) := by
    rw [hS₂_card]
    have h1 := mul_le_mul_of_nonneg_left
      (by linarith : 2 * ((N : ℝ) / R ^ 2) - 1 ≤ 2 * (L_R : ℝ) + 1)
      (by positivity : 0 ≤ R ^ 2 / (2 * N))
    have h2 := mul_le_mul_of_nonneg_left
      (by linarith : 2 * (L_R : ℝ) + 1 ≤ 2 * ((N : ℝ) / R ^ 2) + 1)
      (by positivity : 0 ≤ R ^ 2 / (2 * N))
    have h3 : (R ^ 2 / (2 * N)) * (2 * ((N : ℝ) / R ^ 2) - 1) = 1 - R ^ 2 / (2 * N) := by
      field_simp [hN_pos.ne', hR_pos.ne']
    have h4 : (R ^ 2 / (2 * N)) * (2 * ((N : ℝ) / R ^ 2) + 1) = 1 + R ^ 2 / (2 * N) := by
      field_simp [hN_pos.ne', hR_pos.ne']
    rw [abs_le]; constructor <;> linarith
  have hcard_le : (R ^ 2 / (2 * N)) * (S₂.card : ℝ) ≤ 3 / 2 := by
    have : R ^ 2 / (2 * N) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith [(abs_le.mp hcard_diff).2]
  have hmain_term :
      ‖((R ^ 2 / (2 * N) : ℝ) : ℂ) *
          (∑ n ∈ S₂, CircleMethod.stdExp ((n : ℝ) * (α - (a : ℝ) / q))) - 1‖ ≤
        12 * (1 / R) + R ^ 5 / N := by
    have hsum_eq : ∑ n ∈ S₂, CircleMethod.stdExp ((n : ℝ) * (α - (a : ℝ) / q)) =
        (S₂.card : ℂ) + ∑ n ∈ S₂, (CircleMethod.stdExp ((n : ℝ) * δ) - 1) := by
      have hstd : ∀ n ∈ S₂, CircleMethod.stdExp ((n : ℝ) * (α - (a : ℝ) / q)) =
          1 + (CircleMethod.stdExp ((n : ℝ) * δ) - 1) := by
        intro n _
        rw [show (n : ℝ) * (α - (a : ℝ) / q) = (n : ℝ) * δ + ((n * m : ℤ) : ℝ) by
          dsimp [δ]; push_cast; ring, CircleMethod.stdExp_add_intCast]
        ring
      rw [Finset.sum_congr rfl hstd, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    have hterm_bd : ∀ n ∈ S₂, ‖CircleMethod.stdExp ((n : ℝ) * δ) - 1‖ ≤ 8 / R := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hn_abs : |(n : ℝ)| ≤ (N : ℝ) / R ^ 2 := by
        have h1 : |(n : ℝ)| ≤ (L_R : ℝ) := by
          rw [abs_le]; exact ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩
        exact h1.trans hLR_le
      calc ‖CircleMethod.stdExp ((n : ℝ) * δ) - 1‖
          = ‖CircleMethod.stdExp ((n : ℝ) * δ) - CircleMethod.stdExp 0‖ := by
            rw [CircleMethod.stdExp_zero]
        _ ≤ 2 * Real.pi * |(n : ℝ) * δ - 0| := CircleMethod.norm_stdExp_sub_stdExp_le _ 0
        _ = 2 * Real.pi * (|(n : ℝ)| * |δ|) := by rw [sub_zero, abs_mul]
        _ ≤ 8 * (((N : ℝ) / R ^ 2) * (R / N)) :=
            mul_le_mul (by linarith [Real.pi_le_four])
              (mul_le_mul hn_abs hδ_le (abs_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = 8 / R := by field_simp [hN_pos.ne', hR_pos.ne']
    rw [hsum_eq, mul_add, add_sub_right_comm]
    have htri := norm_add_le
      (((R ^ 2 / (2 * N) : ℝ) : ℂ) * (S₂.card : ℂ) - 1)
      (((R ^ 2 / (2 * N) : ℝ) : ℂ) * ∑ n ∈ S₂, (CircleMethod.stdExp ((n : ℝ) * δ) - 1))
    have h1 : ‖((R ^ 2 / (2 * N) : ℝ) : ℂ) * (S₂.card : ℂ) - 1‖ ≤ R ^ 2 / (2 * N) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hcard_diff
    have h2 : ‖((R ^ 2 / (2 * N) : ℝ) : ℂ) * ∑ n ∈ S₂, (CircleMethod.stdExp ((n : ℝ) * δ) - 1)‖ ≤
        12 * (1 / R) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc (R ^ 2 / (2 * N)) * ‖∑ n ∈ S₂, (CircleMethod.stdExp ((n : ℝ) * δ) - 1)‖
          ≤ (R ^ 2 / (2 * N)) * ∑ n ∈ S₂, ‖CircleMethod.stdExp ((n : ℝ) * δ) - 1‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (R ^ 2 / (2 * N)) * ∑ _n ∈ S₂, (8 / R) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_bd) (by positivity)
        _ = ((R ^ 2 / (2 * N)) * (S₂.card : ℝ)) * (8 / R) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (3 / 2) * (8 / R) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 12 * (1 / R) := by ring
    have hR25 : R ^ 2 / (2 * N) ≤ R ^ 5 / N := by
      have : R ^ 2 ≤ R ^ 5 := pow_le_pow_right₀ hR1 (by norm_num)
      linarith [div_le_div_of_nonneg_right this hN_pos.le,
        show R ^ 2 / (2 * N) ≤ R ^ 2 / N from
          div_le_div_of_nonneg_left (by positivity) hN_pos (by linarith)]
    linarith
  have herase := sum_erase_fourierSum_majorArcKernel_le N hN R hR1 α (q, a) hqa hmin
  rw [fourierSum_majorArcKernel_eq_sum_pairs N R α,
    ← Finset.add_sum_erase P
      (fun p ↦ ∑ n ∈ S₂, CircleMethod.stdExp ((n : ℝ) * (α - (p.2 : ℝ) / p.1))) hqa, mul_add]
  have hsplit : ((R ^ 2 / (2 * N) : ℝ) : ℂ) * ∑ n ∈ S₂,
        CircleMethod.stdExp ((n : ℝ) * (α - (a : ℝ) / q)) +
      ((R ^ 2 / (2 * N) : ℝ) : ℂ) * ∑ p ∈ P.erase (q, a),
        ∑ n ∈ S₂, CircleMethod.stdExp ((n : ℝ) * (α - (p.2 : ℝ) / p.1)) - 1 =
      (((R ^ 2 / (2 * N) : ℝ) : ℂ) * ∑ n ∈ S₂,
        CircleMethod.stdExp ((n : ℝ) * (α - (a : ℝ) / q)) - 1) +
      ((R ^ 2 / (2 * N) : ℝ) : ℂ) * ∑ p ∈ P.erase (q, a),
        ∑ n ∈ S₂, CircleMethod.stdExp ((n : ℝ) * (α - (p.2 : ℝ) / p.1)) := by ring
  rw [hsplit]
  have h2_norm : ‖((R ^ 2 / (2 * N) : ℝ) : ℂ) * ∑ p ∈ P.erase (q, a),
        ∑ n ∈ S₂, CircleMethod.stdExp ((n : ℝ) * (α - (p.2 : ℝ) / p.1))‖ ≤ 5 * R ^ 5 / N := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact herase
  have htri := norm_add_le
    (((R ^ 2 / (2 * N) : ℝ) : ℂ) * ∑ n ∈ S₂,
      CircleMethod.stdExp ((n : ℝ) * (α - (a : ℝ) / q)) - 1)
    (((R ^ 2 / (2 * N) : ℝ) : ℂ) * ∑ p ∈ P.erase (q, a),
      ∑ n ∈ S₂, CircleMethod.stdExp ((n : ℝ) * (α - (p.2 : ℝ) / p.1)))
  have h5_eq : 5 * R ^ 5 / (N : ℝ) = 5 * (R ^ 5 / N) := by ring
  have : 0 ≤ 1 / R := by positivity
  have : 0 ≤ R ^ 5 / N := by positivity
  linarith

private lemma norm_fourierSum_majorArcKernel_le_all {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 2 ≤ R)
    (hR5N : R ^ 5 ≤ N) (α : ℝ) :
    let L_R := ⌊(N : ℝ) / R ^ 2⌋₊
    let S₂ : Finset ℤ := Finset.Icc (-(L_R : ℤ)) (L_R : ℤ)
    ‖CircleMethod.fourierSum (fun n ↦ (majorArcKernel N R n : ℂ)) S₂ α‖ ≤ 7 := by
  intro L_R S₂
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hR_pos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hR2N : R ^ 2 ≤ N := (pow_le_pow_right₀ hR1 (by norm_num : 2 ≤ 5)).trans hR5N
  let B : ℕ → Finset ℕ := fun r ↦ (Finset.range r).filter (Nat.Coprime · r)
  let P : Finset (ℕ × ℕ) := (Finset.Icc 1 ⌊R⌋₊).biUnion fun r ↦ (B r).image (r, ·)
  obtain ⟨⟨q, a⟩, hqa, hmin⟩ := exists_closest_coprime_pair hR1 α
  have hS₂_card : (S₂.card : ℝ) = 2 * (L_R : ℝ) + 1 := by
    have hc : S₂.card = 2 * L_R + 1 := by dsimp [S₂]; rw [Int.card_Icc]; omega
    rw [hc]; push_cast; ring
  have hcard_le : (R ^ 2 / (2 * N)) * (S₂.card : ℝ) ≤ 3 / 2 := by
    rw [hS₂_card]
    have hLR : (L_R : ℝ) ≤ (N : ℝ) / R ^ 2 := Nat.floor_le (by positivity)
    have h1 := mul_le_mul_of_nonneg_left (by linarith : 2 * (L_R : ℝ) + 1 ≤
      2 * ((N : ℝ) / R ^ 2) + 1) (by positivity : 0 ≤ R ^ 2 / (2 * N))
    have h2 : (R ^ 2 / (2 * N)) * (2 * ((N : ℝ) / R ^ 2) + 1) = 1 + R ^ 2 / (2 * N) := by
      field_simp [hN_pos.ne', hR_pos.ne']
    have h3 : R ^ 2 / (2 * N) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have h1 : ‖((R ^ 2 / (2 * N) : ℝ) : ℂ) *
        ∑ n ∈ S₂, CircleMethod.stdExp ((n : ℝ) * (α - (a : ℝ) / q))‖ ≤ 3 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (R ^ 2 / (2 * N)) * ‖∑ n ∈ S₂, CircleMethod.stdExp ((n : ℝ) * (α - (a : ℝ) / q))‖
        ≤ (R ^ 2 / (2 * N)) * ∑ _n ∈ S₂, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦
            by rw [CircleMethod.norm_stdExp])) (by positivity)
      _ = (R ^ 2 / (2 * N)) * (S₂.card : ℝ) := by simp
      _ ≤ 3 / 2 := hcard_le
  have herase := sum_erase_fourierSum_majorArcKernel_le N hN R hR1 α (q, a) hqa hmin
  have h2 : ‖((R ^ 2 / (2 * N) : ℝ) : ℂ) * ∑ p ∈ P.erase (q, a),
        ∑ n ∈ S₂, CircleMethod.stdExp ((n : ℝ) * (α - (p.2 : ℝ) / p.1))‖ ≤ 5 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact herase.trans (by rw [div_le_iff₀ hN_pos]; linarith)
  rw [fourierSum_majorArcKernel_eq_sum_pairs N R α,
    ← Finset.add_sum_erase P
      (fun p ↦ ∑ n ∈ S₂, CircleMethod.stdExp ((n : ℝ) * (α - (p.2 : ℝ) / p.1))) hqa, mul_add]
  linarith [norm_add_le
    (((R ^ 2 / (2 * N) : ℝ) : ℂ) * ∑ n ∈ S₂, CircleMethod.stdExp ((n : ℝ) * (α - (a : ℝ) / q)))
    (((R ^ 2 / (2 * N) : ℝ) : ℂ) * ∑ p ∈ P.erase (q, a),
      ∑ n ∈ S₂, CircleMethod.stdExp ((n : ℝ) * (α - (p.2 : ℝ) / p.1)))]

/-- Minor-arc bound $\widehat{b_R}(\alpha) = O(1)$ on $\mathfrak{m}(R)$. -/
theorem norm_fourierSum_majorArcKernel_le_of_mem_minorArcs :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (_ : 1 ≤ N) (R : ℝ) (_ : 2 ≤ R) (_ : R ^ 5 ≤ N)
      {α : ℝ} (_ : α ∈ minorArcs (N : ℝ) R),
      let L_R := ⌊(N : ℝ) / R ^ 2⌋₊
      let S₂ : Finset ℤ := Finset.Icc (-(L_R : ℤ)) (L_R : ℤ)
      ‖CircleMethod.fourierSum (fun n ↦ (majorArcKernel N R n : ℂ)) S₂ α‖ ≤ C :=
  ⟨7, by norm_num, fun N hN R hR hR5N α _ ↦ norm_fourierSum_majorArcKernel_le_all hN hR hR5N α⟩

/-- Major-arc extraction bound (explicit minor-arc cap version):
for any $F : \mathbb{Z} \to \mathbb{C}$, $N \ge 1$, $R \ge 2$ with $R^5 \le N$, and minor-arc cap
$M_{\mathfrak{m}} \ge 0$,
$\|\widehat{F} - \widehat{F \ast b_R}\|_\infty \ll M_{\mathfrak{m}} +
\|F\|_1\,(R^{-1} + R^5/N)$. -/
theorem norm_trigPoly_sub_addConvFn_majorArcKernel_le_of_minorArc_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (_ : 1 ≤ N) (R : ℝ) (_ : 2 ≤ R) (_ : R ^ 5 ≤ N)
      (F : ℤ → ℂ) {M_m : ℝ} (_ : 0 ≤ M_m)
      (_ : ∀ β ∈ minorArcs (N : ℝ) R, ‖CircleMethod.trigPoly F 0 N β‖ ≤ M_m) (α : ℝ),
      let L_R := ⌊(N : ℝ) / R ^ 2⌋₊
      let S₁ : Finset ℤ := Finset.Icc (1 : ℤ) N
      let S₂ : Finset ℤ := Finset.Icc (-(L_R : ℤ)) (L_R : ℤ)
      let bR_c : ℤ → ℂ := fun n ↦ (majorArcKernel N R n : ℂ)
      ‖CircleMethod.trigPoly F 0 N α -
          CircleMethod.fourierSum (Finset.addConvFn F bR_c S₁ S₂) (S₁ + S₂) α‖ ≤
        C * (M_m + (∑ n ∈ S₁, ‖F n‖) * (1 / R + R ^ 5 / N)) := by
  obtain ⟨C₁, hC₁, hmaj⟩ := norm_fourierSum_majorArcKernel_sub_one_le_of_mem_majorArc
  refine ⟨max 8 C₁, by positivity, fun N hN R hR hR5N F M_m hMm_nn hMm α ↦ ?_⟩
  intro L_R S₁ S₂ bR_c
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hR_pos : 0 < R := by linarith
  have hF_nn : 0 ≤ ∑ n ∈ S₁, ‖F n‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hR_nn : 0 ≤ 1 / R + R ^ 5 / N := by positivity
  let α₀ : ℝ := Int.fract α
  have hα₀_mem : α₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg α, (Int.fract_lt_one α).le⟩
  have hper_eq :
      CircleMethod.trigPoly F 0 N α -
          CircleMethod.fourierSum (Finset.addConvFn F bR_c S₁ S₂) (S₁ + S₂) α =
        CircleMethod.trigPoly F 0 N α₀ -
          CircleMethod.fourierSum (Finset.addConvFn F bR_c S₁ S₂) (S₁ + S₂) α₀ := by
    have hα_eq : α = α₀ + (⌊α⌋ : ℤ) := by linarith [Int.fract_add_floor α]
    rw [hα_eq]
    have h1 : CircleMethod.trigPoly F 0 N (α₀ + (⌊α⌋ : ℤ)) = CircleMethod.trigPoly F 0 N α₀ := by
      simpa only [mul_one] using (CircleMethod.trigPoly_periodic F 0 N).int_mul ⌊α⌋ α₀
    have h2 : CircleMethod.fourierSum (Finset.addConvFn F bR_c S₁ S₂) (S₁ + S₂)
        (α₀ + (⌊α⌋ : ℤ)) =
        CircleMethod.fourierSum (Finset.addConvFn F bR_c S₁ S₂) (S₁ + S₂) α₀ := by
      simpa only [mul_one] using
        (CircleMethod.fourierSum_periodic (Finset.addConvFn F bR_c S₁ S₂) (S₁ + S₂)).int_mul
          ⌊α⌋ α₀
    rw [h1, h2]
  have htrig_eq : CircleMethod.trigPoly F 0 N α₀ = CircleMethod.fourierSum F S₁ α₀ := by
    dsimp only [S₁]
    rw [← CircleMethod.fourierSum_Ioc_eq_trigPoly, Ioc_zero_eq_Icc_one]
  have hnorm_trig : ‖CircleMethod.trigPoly F 0 N α₀‖ ≤ ∑ n ∈ S₁, ‖F n‖ := by
    rw [htrig_eq]
    exact CircleMethod.norm_fourierSum_le F S₁ α₀
  rw [hper_eq, CircleMethod.fourierSum_addConvFn, ← htrig_eq,
    show CircleMethod.trigPoly F 0 N α₀ -
        CircleMethod.trigPoly F 0 N α₀ * CircleMethod.fourierSum bR_c S₂ α₀ =
      CircleMethod.trigPoly F 0 N α₀ * (1 - CircleMethod.fourierSum bR_c S₂ α₀) by ring,
    norm_mul]
  rw [← majorArc_union_minorArcs (N : ℝ) R] at hα₀_mem
  rcases hα₀_mem with hM | hm
  · have h1 := hnorm_trig
    have h2 : ‖1 - CircleMethod.fourierSum bR_c S₂ α₀‖ ≤ C₁ * (1 / R + R ^ 5 / N) := by
      rw [norm_sub_rev]; exact hmaj N hN R hR hR5N hM
    calc ‖CircleMethod.trigPoly F 0 N α₀‖ * ‖1 - CircleMethod.fourierSum bR_c S₂ α₀‖
        ≤ (∑ n ∈ S₁, ‖F n‖) * (C₁ * (1 / R + R ^ 5 / N)) :=
          mul_le_mul h1 h2 (norm_nonneg _) hF_nn
      _ = C₁ * ((∑ n ∈ S₁, ‖F n‖) * (1 / R + R ^ 5 / N)) := by ring
      _ ≤ max 8 C₁ * ((∑ n ∈ S₁, ‖F n‖) * (1 / R + R ^ 5 / N)) :=
          mul_le_mul_of_nonneg_right (le_max_right 8 C₁) (mul_nonneg hF_nn hR_nn)
      _ ≤ max 8 C₁ * (M_m + (∑ n ∈ S₁, ‖F n‖) * (1 / R + R ^ 5 / N)) := by
          gcongr; linarith
  · have h1 : ‖CircleMethod.trigPoly F 0 N α₀‖ ≤ M_m := hMm α₀ hm
    have h2 : ‖1 - CircleMethod.fourierSum bR_c S₂ α₀‖ ≤ 8 := by
      have := norm_fourierSum_majorArcKernel_le_all hN hR hR5N α₀
      linarith [norm_sub_le (1 : ℂ) (CircleMethod.fourierSum bR_c S₂ α₀), norm_one (α := ℂ)]
    calc ‖CircleMethod.trigPoly F 0 N α₀‖ * ‖1 - CircleMethod.fourierSum bR_c S₂ α₀‖
        ≤ M_m * 8 := mul_le_mul h1 h2 (norm_nonneg _) hMm_nn
      _ = 8 * M_m := mul_comm _ _
      _ ≤ max 8 C₁ * M_m := mul_le_mul_of_nonneg_right (le_max_left 8 C₁) hMm_nn
      _ ≤ max 8 C₁ * (M_m + (∑ n ∈ S₁, ‖F n‖) * (1 / R + R ^ 5 / N)) := by
          gcongr; linarith [mul_nonneg hF_nn hR_nn]

/-- Major-arc extraction bound (supremum formulation):
for any $F : \mathbb{Z} \to \mathbb{C}$, $N \ge 1$, and $R \ge 2$ with $R^5 \le N$,
$\|\widehat{F} - \widehat{F \ast b_R}\|_\infty \ll
\sup_{\beta \in \mathfrak{m}(R)} |\widehat{F}(\beta)| + \|F\|_1\,(R^{-1} + R^5/N)$. -/
theorem norm_trigPoly_sub_addConvFn_majorArcKernel_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (_ : 1 ≤ N) (R : ℝ) (_ : 2 ≤ R) (_ : R ^ 5 ≤ N)
      (F : ℤ → ℂ) (α : ℝ),
      let L_R := ⌊(N : ℝ) / R ^ 2⌋₊
      let S₁ : Finset ℤ := Finset.Icc (1 : ℤ) N
      let S₂ : Finset ℤ := Finset.Icc (-(L_R : ℤ)) (L_R : ℤ)
      let bR_c : ℤ → ℂ := fun n ↦ (majorArcKernel N R n : ℂ)
      let M_m := sSup ((fun β ↦ ‖CircleMethod.trigPoly F 0 N β‖) '' minorArcs (N : ℝ) R)
      ‖CircleMethod.trigPoly F 0 N α -
          CircleMethod.fourierSum (Finset.addConvFn F bR_c S₁ S₂) (S₁ + S₂) α‖ ≤
        C * (M_m + (∑ n ∈ S₁, ‖F n‖) * (1 / R + R ^ 5 / N)) := by
  obtain ⟨C, hC, hbound⟩ := norm_trigPoly_sub_addConvFn_majorArcKernel_le_of_minorArc_bound
  refine ⟨C, hC, fun N hN R hR hR5N F α ↦ ?_⟩
  intro L_R S₁ S₂ bR_c M_m
  have hnorm_le : ∀ β : ℝ, ‖CircleMethod.trigPoly F 0 N β‖ ≤ ∑ n ∈ S₁, ‖F n‖ := by
    intro β
    have htrig : CircleMethod.trigPoly F 0 N β = CircleMethod.fourierSum F S₁ β := by
      dsimp only [S₁]
      rw [← CircleMethod.fourierSum_Ioc_eq_trigPoly, Ioc_zero_eq_Icc_one]
    rw [htrig]
    exact CircleMethod.norm_fourierSum_le F S₁ β
  have hbdd : BddAbove ((fun β ↦ ‖CircleMethod.trigPoly F 0 N β‖) '' minorArcs (N : ℝ) R) :=
    ⟨∑ n ∈ S₁, ‖F n‖, by rintro _ ⟨β, _, rfl⟩; exact hnorm_le β⟩
  have hMm_nn : 0 ≤ M_m := by
    by_cases hne : ((fun β ↦ ‖CircleMethod.trigPoly F 0 N β‖) '' minorArcs (N : ℝ) R).Nonempty
    · obtain ⟨_, ⟨β, _, rfl⟩⟩ := hne
      exact (norm_nonneg _).trans (le_csSup hbdd ⟨β, ‹_›, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty] at hne; dsimp [M_m]; rw [hne, Real.sSup_empty]
  exact hbound N hN R hR hR5N F hMm_nn (fun β hβ ↦ le_csSup hbdd ⟨β, hβ, rfl⟩) α

end Papers.arxiv_2609_14471

end
