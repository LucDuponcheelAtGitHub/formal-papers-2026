module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Fontinha, Jorge Buescu, Jaouen
   Ramalho, "Laplace measure transitions and ghosts for meromorphic functions",
   arXiv:2604.04162, https://arxiv.org/abs/2604.04162. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04162.ExamplesGammaBase
public import Papers.arxiv_2604_04162.Polarity

import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.Basic
import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.BilateralInversion
import Papers.arxiv_2604_04162.ExamplesGammaShifted
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gamma Quotient Example (`ex:gamma`, Part 6): Integer Difference & Alternating Polarity

Formalization of Part 6 of Example 5.4 (Eq. (25), L872–931 and Figure 3) of
Fontinha–Buescu–Ramalho (`arXiv:2604.04162`):
- quotient identity `gammaQuotient_sub_eq_prod` and removable singularities at $a + m + \mathbb{N}$,
- restriction, congruence, real-translation, and product laws for `IsCoPositiveDefinite`,
  `IsCoNegativeDefinite`, and `IsPolar`,
- single-factor polarity on $\Omega_{-\infty, c}$ and $\Omega_{c, +\infty}$ (L878),
- non-polarity witness `not_isPolar_gammaQuotient_one_three_halves` when $a - b \notin \mathbb{Z}$
  (L868–870),
- alternating polarity of $\Gamma(a - s) / \Gamma(a + m - s)$ (Figure 3), $\Gamma(s)$, and
  `gammaQuotient (a : ℂ) ((a + m : ℝ) : ℂ)` across all vertical strips (L929).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `Revised_Laplace_ghosts.tex`:
  - L868–870: `not_isPolar_gammaQuotient_one_three_halves`.
  - Eq. (25) (L873–877): `gammaQuotient_sub_eq_prod`,
    `gammaQuotient_sub_eq_prod_of_ne`, `gammaQuotient_int_eq_Gamma_mul_prod`.
  - L878 and Figure 3 (L880–925): `isCoPositiveDefinite_inv_sub_left`,
    `isCoNegativeDefinite_inv_sub_right`, `isCoPositiveDefinite_gammaSubQuotient_left`,
    `polarity_gammaSubQuotient_strip`, `polarity_gammaSubQuotient_right`,
    `polarity_gammaSubQuotient_right_substrip`, `isPolar_gammaSubQuotient_prod_of_strip`,
    `isPolar_gammaSubQuotient_of_strip`.
  - L929: `isCoPositiveDefinite_Gamma_pos`, `polarity_Gamma_left_strip`,
    `isCoPositiveDefinite_gammaQuotient_central`, `polarity_gammaQuotient_left_strip`,
    `polarity_gammaQuotient_mid_strip`, `polarity_gammaQuotient_right_strip`,
    `polarity_gammaQuotient_right_substrip`, `ex_gamma_integer_alternating_polarity`.

## Source notes

On $\Omega_{a + m - 1, +\infty}$, raw division
`Complex.Gamma (a - s) / Complex.Gamma (a + m - s)` evaluates to `0 / 0 = 0` at $s = a + m + n$
($n \in \mathbb{N}$), where both factors have simple poles; those points are removable singularities
(`Complex.IsRemovableSingularityAt`), the holomorphic continuation
`∏ k ∈ Finset.range m, ((a + k : ℂ) - s)⁻¹` (resp. times `Complex.Gamma s`) carries the polarity
on $\Omega_{a + m - 1, +\infty}$, and the raw quotient matches it on every bounded substrip
$\Omega_{a + m + n - 1, a + m + n}$.
-/

public section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

private lemma real_ne_add_nat_of_Ioo (a : ℝ) (m n k : ℕ) (x : ℝ)
    (h1 : a + m + n - 1 < x) (h2 : x < a + m + n) : x ≠ a + k := fun hx ↦ by
  have hlt1 : (m : ℤ) + n - 1 < (k : ℤ) := by
    exact_mod_cast (by linarith : (m : ℝ) + n - 1 < k)
  have hlt2 : (k : ℤ) < (m : ℤ) + n := by
    exact_mod_cast (by linarith : (k : ℝ) < m + n)
  omega

/-! ### 1. Quotient Identity (`eq:quot`, L873–877) -/

/-- The Gamma quotient identity (`eq:quot`, L873–877)
$\Gamma(a - s) / \Gamma(a + m - s) = \prod_{k=0}^{m-1} (a + k - s)^{-1}$
valid whenever $a + k - s \ne 0$ for $k < m$ and $\Gamma(a + m - s) \ne 0$. -/
theorem gammaQuotient_sub_eq_prod (a s : ℂ) :
    ∀ m : ℕ, (∀ k : ℕ, k < m → a + (k : ℂ) - s ≠ 0) → Complex.Gamma (a + (m : ℂ) - s) ≠ 0 →
      Complex.Gamma (a - s) / Complex.Gamma (a + (m : ℂ) - s) =
        ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹
  | 0, _, hG => by
    simp only [Nat.cast_zero, add_zero, Finset.range_zero, Finset.prod_empty] at hG ⊢
    exact div_self hG
  | m + 1, h0, hG => by
    rw [Finset.prod_range_succ]
    have hshift : a + ((m + 1 : ℕ) : ℂ) - s = (a + (m : ℂ) - s) + 1 := by push_cast; ring
    have hm : a + (m : ℂ) - s ≠ 0 := h0 m (Nat.lt_succ_self m)
    have hrec : Complex.Gamma (a + ((m + 1 : ℕ) : ℂ) - s) =
        (a + (m : ℂ) - s) * Complex.Gamma (a + (m : ℂ) - s) := by
      rw [hshift, Complex.Gamma_add_one _ hm]
    have hGm : Complex.Gamma (a + (m : ℂ) - s) ≠ 0 := fun h ↦ hG (by rw [hrec, h, mul_zero])
    calc Complex.Gamma (a - s) / Complex.Gamma (a + ((m + 1 : ℕ) : ℂ) - s)
        = Complex.Gamma (a - s) / Complex.Gamma (a + (m : ℂ) - s) * (a + (m : ℂ) - s)⁻¹ := by
          rw [hrec, div_eq_mul_inv, mul_inv]; ring
      _ = (∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹) * (a + (m : ℂ) - s)⁻¹ := by
          rw [gammaQuotient_sub_eq_prod a s m (fun k hk ↦ h0 k (Nat.lt_succ_of_lt hk)) hGm]

/-- Variant of `gammaQuotient_sub_eq_prod` assuming $s \ne a + n$ for all $n \in \mathbb{N}$. -/
theorem gammaQuotient_sub_eq_prod_of_ne {a s : ℂ} {m : ℕ} (hs : ∀ n : ℕ, s ≠ a + n) :
    Complex.Gamma (a - s) / Complex.Gamma (a + (m : ℂ) - s) =
      ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹ := by
  induction m with
  | zero =>
    have hG0 : Complex.Gamma (a - s) ≠ 0 :=
      Complex.Gamma_ne_zero fun n h ↦ hs n (by linear_combination -h)
    simp only [Nat.cast_zero, add_zero, Finset.range_zero, Finset.prod_empty]
    exact div_self hG0
  | succ m ih =>
    have hm : a + (m : ℂ) - s ≠ 0 := fun h ↦ hs m (by linear_combination -h)
    have hshift : a + ((m + 1 : ℕ) : ℂ) - s = (a + (m : ℂ) - s) + 1 := by push_cast; ring
    have hrec : Complex.Gamma (a + ((m + 1 : ℕ) : ℂ) - s) =
        (a + (m : ℂ) - s) * Complex.Gamma (a + (m : ℂ) - s) := by
      rw [hshift, Complex.Gamma_add_one _ hm]
    rw [Finset.prod_range_succ, ← ih, hrec, div_eq_mul_inv, mul_inv]
    ring

/-- Factorization of `gammaQuotient a (a + m) s` away from $s = -n$ and $s = a + n$
($n \in \mathbb{N}$). -/
theorem gammaQuotient_int_eq_Gamma_mul_prod {a s : ℂ} {m : ℕ}
    (hs0 : ∀ n : ℕ, s ≠ -(n : ℂ)) (hsa : ∀ n : ℕ, s ≠ a + n) :
    gammaQuotient a (a + m) s =
      Complex.Gamma s * ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹ := by
  have hGs : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hs0
  calc gammaQuotient a (a + m) s
      = Complex.Gamma s * (gammaQuotient a (a + m) s / Complex.Gamma s) :=
        (mul_div_cancel₀ _ hGs).symm
    _ = Complex.Gamma s * (Complex.Gamma (a - s) / Complex.Gamma (a + (m : ℂ) - s)) := by
        congr 1; rw [gammaQuotient_apply, mul_div_assoc, mul_div_cancel_left₀ _ hGs]
    _ = Complex.Gamma s * ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹ := by
        rw [gammaQuotient_sub_eq_prod_of_ne hsa]

private lemma eventuallyEq_prod_nhdsNE (a : ℂ) (m n : ℕ) :
    (fun s : ℂ ↦ Complex.Gamma (a - s) / Complex.Gamma (a + (m : ℂ) - s)) =ᶠ[𝓝[≠] (a + m + n)]
      fun s : ℂ ↦ ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹ := by
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [Metric.ball_mem_nhds (a + (m : ℂ) + n) (by norm_num : (0 : ℝ) < 1 / 2)] with
    s hs hne
  refine gammaQuotient_sub_eq_prod_of_ne fun k hk ↦ ?_
  by_cases hkmn : k = m + n
  · exact hne (by simp [hk, hkmn, add_assoc])
  · have hdist : (1 : ℝ) ≤ ‖(a + (k : ℂ)) - (a + (m : ℂ) + n)‖ := by
      rw [show (a + (k : ℂ)) - (a + (m : ℂ) + n) =
          (((k : ℤ) - ((m + n : ℕ) : ℤ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
      exact_mod_cast Int.one_le_abs
        (sub_ne_zero.mpr (by exact_mod_cast hkmn : (k : ℤ) ≠ ((m + n : ℕ) : ℤ)))
    rw [Metric.mem_ball, dist_eq_norm, hk] at hs; linarith

private lemma analyticAt_inv_sub_prod (a : ℂ) (m n : ℕ) :
    AnalyticAt ℂ (fun s : ℂ ↦ ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹) (a + m + n) := by
  refine Finset.analyticAt_fun_prod (Finset.range m) fun k hk ↦ ?_
  have hkm : k < m := Finset.mem_range.1 hk
  refine (analyticAt_const.sub analyticAt_id).inv fun h ↦ ?_
  dsimp only [Pi.sub_apply, id_eq] at h
  have h2 : k = m + n := by
    exact_mod_cast (show ((k : ℤ) : ℂ) = ((m + n : ℕ) : ℂ) by push_cast; linear_combination h)
  omega

/-- At each $s = a + m + n$ ($n \in \mathbb{N}$), $\Gamma(a - s) / \Gamma(a + m - s)$ has a
removable singularity (`Complex.IsRemovableSingularityAt`). -/
theorem isRemovableSingularityAt_gammaSubQuotient (a : ℂ) (m n : ℕ) :
    Complex.IsRemovableSingularityAt
      (fun s : ℂ ↦ Complex.Gamma (a - s) / Complex.Gamma (a + (m : ℂ) - s)) (a + m + n) :=
  ⟨_, analyticAt_inv_sub_prod a m n, eventuallyEq_prod_nhdsNE a m n⟩

/-- At each $s = a + m + n$ ($n \in \mathbb{N}$) when $0 < \mathrm{Re}\,a$,
`gammaQuotient a (a + m)` has a removable singularity (`Complex.IsRemovableSingularityAt`). -/
theorem isRemovableSingularityAt_gammaQuotient_add_nat {a : ℂ} (ha : 0 < a.re) (m n : ℕ) :
    Complex.IsRemovableSingularityAt (gammaQuotient a (a + m)) (a + m + n) := by
  have hdiff : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := fun z hz ↦
    (Complex.differentiableAt_Gamma z fun k hk ↦ by
      have hz0 : 0 < z.re := hz
      have hre := congrArg Complex.re hk
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]).differentiableWithinAt
  have hG_an : AnalyticAt ℂ Complex.Gamma (a + m + n) :=
    (hdiff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) _ (by
      change 0 < (a + (m : ℂ) + n).re
      simp only [Complex.add_re, Complex.natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n])
  refine ⟨fun s ↦ Complex.Gamma s * ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹,
    hG_an.fun_mul (analyticAt_inv_sub_prod a m n), ?_⟩
  filter_upwards [eventuallyEq_prod_nhdsNE a m n] with s hs
  rw [gammaQuotient_apply, mul_div_assoc, hs]

/-! ### 2. Restriction, Congruence, Shift, and Product Polarity Rules -/

/-- Co-positive definiteness is preserved under pointwise agreement on $\Omega_{a, b}$. -/
theorem IsCoPositiveDefinite.congr {F G : ℂ → ℂ} {a b : EReal}
    (hF : IsCoPositiveDefinite F a b) (heq : EqOn F G (verticalStrip a b)) :
    IsCoPositiveDefinite G a b := by
  rw [isCoPositiveDefinite_iff] at hF ⊢
  obtain ⟨hdiff, M, hM_fin, hM⟩ := hF
  exact ⟨hdiff.congr fun s hs ↦ (heq hs).symm, M, hM_fin,
    fun s hs ↦ ⟨(hM s hs).1, (heq hs).symm.trans (hM s hs).2⟩⟩

/-- Co-negative definiteness is preserved under pointwise agreement on $\Omega_{a, b}$. -/
theorem IsCoNegativeDefinite.congr {F G : ℂ → ℂ} {a b : EReal}
    (hF : IsCoNegativeDefinite F a b) (heq : EqOn F G (verticalStrip a b)) :
    IsCoNegativeDefinite G a b := by
  rw [isCoNegativeDefinite_iff] at hF ⊢; exact hF.congr fun s hs ↦ congrArg Neg.neg (heq hs)

/-- Polarity is preserved under pointwise agreement on $\Omega_{a, b}$. -/
theorem IsPolar.congr {F G : ℂ → ℂ} {a b : EReal}
    (hF : IsPolar F a b) (heq : EqOn F G (verticalStrip a b)) : IsPolar G a b := by
  rw [isPolar_iff] at hF ⊢
  exact hF.elim (fun h ↦ Or.inl (h.congr heq)) (fun h ↦ Or.inr (h.congr heq))

/-- Co-positive definiteness restricts to $\Omega_{a', b'} \subseteq \Omega_{a, b}$. -/
theorem IsCoPositiveDefinite.mono {F : ℂ → ℂ} {a a' b' b : EReal}
    (hF : IsCoPositiveDefinite F a b) (ha : a ≤ a') (hb : b' ≤ b) :
    IsCoPositiveDefinite F a' b' := by
  have hsub : verticalStrip a' b' ⊆ verticalStrip a b := fun s hs ↦ by
    rw [mem_verticalStrip_iff] at hs ⊢
    exact ⟨lt_of_le_of_lt ha hs.1, lt_of_lt_of_le hs.2 hb⟩
  rw [isCoPositiveDefinite_iff] at hF ⊢
  obtain ⟨hdiff, M, hM_fin, hM⟩ := hF
  exact ⟨hdiff.mono hsub, M, hM_fin, fun s hs ↦ hM s (hsub hs)⟩

/-- Co-negative definiteness restricts to $\Omega_{a', b'} \subseteq \Omega_{a, b}$. -/
theorem IsCoNegativeDefinite.mono {F : ℂ → ℂ} {a a' b' b : EReal}
    (hF : IsCoNegativeDefinite F a b) (ha : a ≤ a') (hb : b' ≤ b) :
    IsCoNegativeDefinite F a' b' := by
  rw [isCoNegativeDefinite_iff] at hF ⊢; exact hF.mono ha hb

/-- Polarity restricts to $\Omega_{a', b'} \subseteq \Omega_{a, b}$. -/
theorem IsPolar.mono {F : ℂ → ℂ} {a a' b' b : EReal}
    (hF : IsPolar F a b) (ha : a ≤ a') (hb : b' ≤ b) : IsPolar F a' b' := by
  rw [isPolar_iff] at hF ⊢
  exact hF.elim (fun h ↦ Or.inl (h.mono ha hb)) (fun h ↦ Or.inr (h.mono ha hb))

/-- The constant $1$ is co-positive definite on every $\Omega_{a, b}$ via $\delta_0$. -/
theorem isCoPositiveDefinite_const_one (a b : EReal) :
    IsCoPositiveDefinite (fun _ : ℂ ↦ (1 : ℂ)) a b := by
  rw [isCoPositiveDefinite_iff]
  exact ⟨differentiableOn_const 1, Measure.dirac 0, inferInstance,
    fun s _ ↦ ⟨integrable_dirac (by simp), by simp [complexTwoSidedLaplace_apply]⟩⟩

/-- Negating a co-positive definite function yields a co-negative definite function. -/
theorem IsCoPositiveDefinite.isCoNegativeDefinite_neg {F : ℂ → ℂ} {a b : EReal}
    (hF : IsCoPositiveDefinite F a b) : IsCoNegativeDefinite (fun s ↦ -F s) a b := by
  rw [isCoNegativeDefinite_iff]; exact hF.congr fun _ _ ↦ (neg_neg _).symm

/-- Negating a co-negative definite function yields a co-positive definite function. -/
theorem IsCoNegativeDefinite.isCoPositiveDefinite_neg {F : ℂ → ℂ} {a b : EReal}
    (hF : IsCoNegativeDefinite F a b) : IsCoPositiveDefinite (fun s ↦ -F s) a b := by
  rw [isCoNegativeDefinite_iff] at hF; exact hF

/-- Pointwise products of co-positive definite functions on $\Omega_{a, b}$ are co-positive
definite on $\Omega_{a, b}$ (via convolution `(M₁.prod M₂).map (fun p ↦ p.1 + p.2)`). -/
theorem IsCoPositiveDefinite.mul {F G : ℂ → ℂ} {a b : EReal}
    (hF : IsCoPositiveDefinite F a b) (hG : IsCoPositiveDefinite G a b) :
    IsCoPositiveDefinite (fun s ↦ F s * G s) a b := by
  rw [isCoPositiveDefinite_iff] at hF hG ⊢
  obtain ⟨hF_diff, M₁, hM₁_fin, hM₁⟩ := hF
  obtain ⟨hG_diff, M₂, hM₂_fin, hM₂⟩ := hG
  refine ⟨hF_diff.mul hG_diff, ?_⟩
  by_cases hne : (verticalStrip a b).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    have : IsLocallyFiniteMeasure M₁ := hM₁_fin
    have : IsLocallyFiniteMeasure M₂ := hM₂_fin
    let add : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
    let M : Measure ℝ := (M₁.prod M₂).map add
    have hadd_meas : Measurable add := continuous_add.measurable
    have hint : ∀ s ∈ verticalStrip a b, Integrable (fun t : ℝ ↦ Real.exp (-s.re * t)) M :=
      fun s hs ↦ (integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
        hadd_meas.aemeasurable).2 <| by
          change Integrable (fun p : ℝ × ℝ ↦ Real.exp (-s.re * add p)) (M₁.prod M₂)
          rw [show (fun p : ℝ × ℝ ↦ Real.exp (-s.re * add p)) =
              fun p ↦ Real.exp (-s.re * p.1) * Real.exp (-s.re * p.2) by
            ext p; dsimp only [add]; rw [mul_add, Real.exp_add]]
          exact (hM₁ s hs).1.mul_prod (hM₂ s hs).1
    refine ⟨M, isLocallyFiniteMeasure_of_integrable_exp_neg (hint s₀ hs₀), fun s hs ↦
      ⟨hint s hs, ?_⟩⟩
    rw [complexTwoSidedLaplace_apply,
      integral_map hadd_meas.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
      show (fun p : ℝ × ℝ ↦ Complex.exp (-s * (add p : ℂ))) =
        fun p ↦ Complex.exp (-s * p.1) * Complex.exp (-s * p.2) by
          ext p; dsimp only [add]; push_cast; rw [mul_add, Complex.exp_add],
      integral_prod_mul (μ := M₁) (ν := M₂) (L := ℂ)
        (fun t : ℝ ↦ Complex.exp (-s * ↑t)) (fun t : ℝ ↦ Complex.exp (-s * ↑t)),
      ← complexTwoSidedLaplace_apply, ← complexTwoSidedLaplace_apply, ← (hM₁ s hs).2,
      ← (hM₂ s hs).2]
  · exact ⟨0, inferInstance, fun s hs ↦ False.elim (hne ⟨s, hs⟩)⟩

/-- Product of co-positive and co-negative definite functions is co-negative definite. -/
theorem IsCoPositiveDefinite.mul_neg {F G : ℂ → ℂ} {a b : EReal}
    (hF : IsCoPositiveDefinite F a b) (hG : IsCoNegativeDefinite G a b) :
    IsCoNegativeDefinite (fun s ↦ F s * G s) a b := by
  rw [isCoNegativeDefinite_iff] at hG ⊢; exact (hF.mul hG).congr fun s _ ↦ by ring

/-- Product of co-negative and co-positive definite functions is co-negative definite. -/
theorem IsCoNegativeDefinite.mul_pos {F G : ℂ → ℂ} {a b : EReal}
    (hF : IsCoNegativeDefinite F a b) (hG : IsCoPositiveDefinite G a b) :
    IsCoNegativeDefinite (fun s ↦ F s * G s) a b := by
  rw [isCoNegativeDefinite_iff] at hF ⊢; exact (hF.mul hG).congr fun s _ ↦ by ring

/-- Product of two co-negative definite functions is co-positive definite. -/
theorem IsCoNegativeDefinite.mul_neg {F G : ℂ → ℂ} {a b : EReal}
    (hF : IsCoNegativeDefinite F a b) (hG : IsCoNegativeDefinite G a b) :
    IsCoPositiveDefinite (fun s ↦ F s * G s) a b := by
  rw [isCoNegativeDefinite_iff] at hF hG; exact (hF.mul hG).congr fun s _ ↦ by ring

/-- The product of two polar functions on $\Omega_{a, b}$ is polar on $\Omega_{a, b}$. -/
theorem IsPolar.mul {F G : ℂ → ℂ} {a b : EReal}
    (hF : IsPolar F a b) (hG : IsPolar G a b) : IsPolar (fun s ↦ F s * G s) a b := by
  rw [isPolar_iff] at hF hG ⊢
  rcases hF with hF | hF <;> rcases hG with hG | hG
  · exact Or.inl (hF.mul hG)
  · exact Or.inr (hF.mul_neg hG)
  · exact Or.inr (hF.mul_pos hG)
  · exact Or.inl (hF.mul_neg hG)

/-- Finite products of co-positive definite functions on $\Omega_{a, b}$ are co-positive
definite. -/
theorem isCoPositiveDefinite_finset_prod {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    {a b : EReal} (hF : ∀ i ∈ s, IsCoPositiveDefinite (F i) a b) :
    IsCoPositiveDefinite (fun z ↦ ∏ i ∈ s, F i z) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCoPositiveDefinite_const_one a b
  | insert i s hi ih =>
    have hmul := (hF i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))
    exact hmul.congr fun z _ ↦ by simp [Finset.prod_insert hi]

/-- Product of $k$ co-negative definite functions on $\Omega_{a, b}$ has polarity $(-1)^k$. -/
theorem polarity_finset_range_prod_of_neg :
    ∀ (k : ℕ) (F : ℕ → ℂ → ℂ) {a b : EReal},
      (∀ i ∈ Finset.range k, IsCoNegativeDefinite (F i) a b) →
      (Even k → IsCoPositiveDefinite (fun z ↦ ∏ i ∈ Finset.range k, F i z) a b) ∧
        (Odd k → IsCoNegativeDefinite (fun z ↦ ∏ i ∈ Finset.range k, F i z) a b)
  | 0, _, _, _, _ =>
    ⟨fun _ ↦ by simpa using isCoPositiveDefinite_const_one _ _, fun h ↦ absurd h (by decide)⟩
  | k + 1, F, a, b, hF => by
    obtain ⟨ih_even, ih_odd⟩ := polarity_finset_range_prod_of_neg k F fun i hi ↦
      hF i (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hi)))
    have hk : IsCoNegativeDefinite (F k) a b := hF k (Finset.mem_range.2 (Nat.lt_succ_self k))
    have hprod : (fun z ↦ ∏ i ∈ Finset.range (k + 1), F i z) =
        fun z ↦ (∏ i ∈ Finset.range k, F i z) * F k z := by
      ext z; exact Finset.prod_range_succ (fun i ↦ F i z) k
    rw [hprod]
    exact ⟨fun hev ↦ (ih_odd (Nat.not_even_iff_odd.1 (Nat.even_add_one.1 hev))).mul_neg hk,
      fun hod ↦ (ih_even (Nat.not_odd_iff_even.1 (Nat.odd_add_one.1 hod))).mul_neg hk⟩

private lemma isCoPositiveDefinite_of_withDensity {F : ℂ → ℂ} {a b : EReal}
    (hdiff : DifferentiableOn ℂ F (verticalStrip a b))
    (M : Measure ℝ) {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_nonneg : ∀ t, 0 ≤ w t)
    (hint : ∀ s ∈ verticalStrip a b, Integrable (fun t : ℝ ↦ Real.exp (-s.re * t) * w t) M)
    (hrep : ∀ s ∈ verticalStrip a b,
      F s = ∫ t : ℝ, Complex.exp (-s * t) * (w t : ℂ) ∂M) :
    IsCoPositiveDefinite F a b := by
  rw [isCoPositiveDefinite_iff]; refine ⟨hdiff, ?_⟩
  by_cases hne : (verticalStrip a b).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    let w₀ : ℝ → ℝ≥0 := fun t ↦ ⟨w t, hw_nonneg t⟩
    let M' : Measure ℝ := M.withDensity (fun t ↦ (w₀ t : ℝ≥0∞))
    have hw₀_meas : Measurable w₀ := (hw_cont.subtype_mk hw_nonneg).measurable
    have hint' : ∀ s ∈ verticalStrip a b, Integrable (fun t : ℝ ↦ Real.exp (-s.re * t)) M' :=
      fun s hs ↦ (integrable_withDensity_iff_integrable_smul hw₀_meas).2 <|
        (hint s hs).congr (ae_of_all _ fun t ↦ by
          dsimp only; rw [NNReal.smul_def, smul_eq_mul, mul_comm]; rfl)
    refine ⟨M', isLocallyFiniteMeasure_of_integrable_exp_neg (hint' s₀ hs₀), fun s hs ↦
      ⟨hint' s hs, ?_⟩⟩
    rw [complexTwoSidedLaplace_apply]
    dsimp only [M']
    rw [integral_withDensity_eq_integral_smul hw₀_meas, hrep s hs]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only; rw [NNReal.smul_def, Complex.real_smul, mul_comm]; rfl
  · exact ⟨0, inferInstance, fun s hs ↦ False.elim (hne ⟨s, hs⟩)⟩

/-- Shifting a co-positive definite function on $\Omega_{0, \infty}$ by a real constant
$c \in \mathbb{R}$ gives a co-positive definite function on $\Omega_{-c, \infty}$. -/
theorem IsCoPositiveDefinite.comp_add_real_of_pos {F : ℂ → ℂ}
    (hF : IsCoPositiveDefinite F 0 ⊤) (c : ℝ) :
    IsCoPositiveDefinite (fun s : ℂ ↦ F (s + (c : ℂ))) ((-c : ℝ) : EReal) ⊤ := by
  rw [isCoPositiveDefinite_iff] at hF
  obtain ⟨hF_diff, M, _, hM⟩ := hF
  have hmem : ∀ s ∈ verticalStrip ((-c : ℝ) : EReal) ⊤, s + (c : ℂ) ∈ verticalStrip 0 ⊤ :=
    fun s hs ↦ by
      rw [mem_verticalStrip_iff] at hs ⊢
      have hs1 := EReal.coe_lt_coe_iff.1 hs.1
      rw [Complex.add_re, Complex.ofReal_re]
      exact ⟨EReal.coe_pos.2 (by linarith), EReal.coe_lt_top _⟩
  have hdiff : DifferentiableOn ℂ (fun s : ℂ ↦ F (s + (c : ℂ)))
      (verticalStrip ((-c : ℝ) : EReal) ⊤) := fun s hs ↦
    ((hF_diff (s + (c : ℂ)) (hmem s hs)).differentiableAt
      ((isOpen_verticalStrip 0 ⊤).mem_nhds (hmem s hs))).comp s
      (differentiableAt_id.add_const (c : ℂ)) |>.differentiableWithinAt
  refine isCoPositiveDefinite_of_withDensity hdiff M (w := fun t ↦ Real.exp (-c * t))
    (by fun_prop) (fun t ↦ (Real.exp_pos _).le) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · refine (hM (s + (c : ℂ)) (hmem s hs)).1.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only; rw [← Real.exp_add, Complex.add_re, Complex.ofReal_re]; congr 1; ring
  · rw [(hM (s + (c : ℂ)) (hmem s hs)).2, complexTwoSidedLaplace_apply]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring

/-! ### 3. Single-Factor Polarity (L878) -/

/-- Each factor $s \mapsto (c - s)^{-1}$ ($c \in \mathbb{R}$) is co-positive definite on
$\Omega_{-\infty, c}$ (L878). -/
theorem isCoPositiveDefinite_inv_sub_left (c : ℝ) :
    IsCoPositiveDefinite (fun s : ℂ ↦ ((c : ℂ) - s)⁻¹) ⊥ (c : EReal) := by
  have hdiff : DifferentiableOn ℂ (fun s : ℂ ↦ ((c : ℂ) - s)⁻¹)
      (verticalStrip ⊥ (c : EReal)) := fun s hs ↦ by
    rw [mem_verticalStrip_iff] at hs
    have hsc : s.re < c := EReal.coe_lt_coe_iff.1 hs.2
    have hne : (c : ℂ) - s ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    exact (((differentiableAt_const (c : ℂ)).sub differentiableAt_id).inv
      hne).differentiableWithinAt
  refine isCoPositiveDefinite_of_withDensity hdiff (volume.restrict (Iic (0 : ℝ)))
    (w := fun t ↦ Real.exp (c * t)) (by fun_prop) (fun t ↦ (Real.exp_pos _).le)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · rw [mem_verticalStrip_iff] at hs
    exact (integrableOn_exp_mul_Iic (sub_pos.mpr (EReal.coe_lt_coe_iff.1 hs.2)) 0).congr_fun
      (fun t _ ↦ by rw [← Real.exp_add, Real.exp_eq_exp]; ring) measurableSet_Iic
  · rw [mem_verticalStrip_iff] at hs
    have hpos : 0 < ((c : ℂ) - s).re := by simp [sub_pos.mpr (EReal.coe_lt_coe_iff.1 hs.2)]
    have heq : EqOn (fun t : ℝ ↦ Complex.exp (-s * ↑t) * ↑(Real.exp (c * t)))
        (fun t : ℝ ↦ Complex.exp (((c : ℂ) - s) * ↑t)) (Iic (0 : ℝ)) := fun t _ ↦ by
      dsimp only; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Iic heq, integral_exp_mul_complex_Iic hpos 0]
    simp [div_eq_mul_inv]

/-- Each factor $s \mapsto (c - s)^{-1}$ ($c \in \mathbb{R}$) is co-negative definite on
$\Omega_{c, +\infty}$ (L878). -/
theorem isCoNegativeDefinite_inv_sub_right (c : ℝ) :
    IsCoNegativeDefinite (fun s : ℂ ↦ ((c : ℂ) - s)⁻¹) (c : EReal) ⊤ := by
  rw [isCoNegativeDefinite_iff]
  have hdiff : DifferentiableOn ℂ (fun s : ℂ ↦ -((c : ℂ) - s)⁻¹)
      (verticalStrip (c : EReal) ⊤) := fun s hs ↦ by
    rw [mem_verticalStrip_iff] at hs
    have hcs : c < s.re := EReal.coe_lt_coe_iff.1 hs.1
    have hne : (c : ℂ) - s ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    exact (((differentiableAt_const (c : ℂ)).sub differentiableAt_id).inv
      hne).neg.differentiableWithinAt
  refine isCoPositiveDefinite_of_withDensity hdiff (volume.restrict (Ioi (0 : ℝ)))
    (w := fun t ↦ Real.exp (c * t)) (by fun_prop) (fun t ↦ (Real.exp_pos _).le)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · rw [mem_verticalStrip_iff] at hs
    exact (integrableOn_exp_mul_Ioi (sub_neg.mpr (EReal.coe_lt_coe_iff.1 hs.1)) 0).congr_fun
      (fun t _ ↦ by rw [← Real.exp_add, Real.exp_eq_exp]; ring) measurableSet_Ioi
  · rw [mem_verticalStrip_iff] at hs
    have hpos : 0 < (s - (c : ℂ)).re := by simp [sub_pos.mpr (EReal.coe_lt_coe_iff.1 hs.1)]
    have heq : EqOn (fun t : ℝ ↦ Complex.exp (-s * ↑t) * ↑(Real.exp (c * t)))
        (fun t : ℝ ↦ Complex.exp (-(s - (c : ℂ)) * ↑t)) (Ioi (0 : ℝ)) := fun t _ ↦ by
      dsimp only; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_Ioi_cexp_neg_mul hpos, ← inv_neg,
      neg_sub]

/-! ### 4. Quotient Polarity (Figure 3, L878–925) -/

private lemma isCoPositiveDefinite_inv_sub_prod_left (a : ℝ) (m : ℕ) :
    IsCoPositiveDefinite (fun s : ℂ ↦ ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹)
      ⊥ (a : EReal) := by
  refine isCoPositiveDefinite_finset_prod (Finset.range m)
    (fun k s ↦ ((a + (k : ℂ)) - s)⁻¹) fun k _ ↦ ?_
  have hle : (a : EReal) ≤ ((a + (k : ℝ) : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
  simpa only [Complex.ofReal_add, Complex.ofReal_natCast] using
    (isCoPositiveDefinite_inv_sub_left (a + k)).mono le_rfl hle

/-- On $\Omega_{-\infty, a}$, $\Gamma(a - s) / \Gamma(a + m - s)$ is co-positive definite
(Figure 3, L878). -/
theorem isCoPositiveDefinite_gammaSubQuotient_left (a : ℝ) (m : ℕ) :
    IsCoPositiveDefinite
      (fun s : ℂ ↦ Complex.Gamma ((a : ℂ) - s) / Complex.Gamma ((a : ℂ) + (m : ℂ) - s))
      ⊥ (a : EReal) := by
  refine (isCoPositiveDefinite_inv_sub_prod_left a m).congr fun s hs ↦ ?_
  rw [mem_verticalStrip_iff] at hs
  have hsa : s.re < a := EReal.coe_lt_coe_iff.1 hs.2
  refine (gammaQuotient_sub_eq_prod_of_ne fun n h ↦ ?_).symm
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma polarity_inv_sub_prod_strip (a : ℝ) {m j : ℕ} (hjm : j + 1 < m) :
    (Even (j + 1) →
      IsCoPositiveDefinite (fun s : ℂ ↦ ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹)
        ((a + j : ℝ) : EReal) ((a + j + 1 : ℝ) : EReal)) ∧
    (Odd (j + 1) →
      IsCoNegativeDefinite (fun s : ℂ ↦ ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹)
        ((a + j : ℝ) : EReal) ((a + j + 1 : ℝ) : EReal)) := by
  let L : EReal := ((a + j : ℝ) : EReal)
  let R : EReal := ((a + j + 1 : ℝ) : EReal)
  have hneg : ∀ k ∈ Finset.range (j + 1),
      IsCoNegativeDefinite (fun s : ℂ ↦ ((a + (k : ℂ)) - s)⁻¹) L R := fun k hk ↦ by
    have hkj : (k : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    simpa only [Complex.ofReal_add, Complex.ofReal_natCast] using
      (isCoNegativeDefinite_inv_sub_right (a + k)).mono
        (EReal.coe_le_coe_iff.2 (by linarith)) le_top
  obtain ⟨hP_ev, hP_odd⟩ := polarity_finset_range_prod_of_neg (j + 1)
    (fun k s ↦ ((a + (k : ℂ)) - s)⁻¹) hneg
  have hpos : IsCoPositiveDefinite
      (fun s : ℂ ↦ ∏ k ∈ Finset.range (m - (j + 1)), ((a + ((j + 1 + k : ℕ) : ℂ)) - s)⁻¹)
      L R := by
    refine isCoPositiveDefinite_finset_prod (Finset.range (m - (j + 1)))
      (fun k s ↦ ((a + ((j + 1 + k : ℕ) : ℂ)) - s)⁻¹) fun k _ ↦ ?_
    have hle : R ≤ ((a + (j + 1 + k : ℕ) : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.2 (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
    simpa only [Complex.ofReal_add, Complex.ofReal_natCast] using
      (isCoPositiveDefinite_inv_sub_left (a + (j + 1 + k : ℕ))).mono bot_le hle
  have hsplit : ∀ s : ℂ, ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹ =
      (∏ k ∈ Finset.range (j + 1), ((a + (k : ℂ)) - s)⁻¹) *
        ∏ k ∈ Finset.range (m - (j + 1)), ((a + ((j + 1 + k : ℕ) : ℂ)) - s)⁻¹ := fun s ↦ by
    conv_lhs => rw [show m = (j + 1) + (m - (j + 1)) by omega, Finset.prod_range_add]
  exact ⟨fun hev ↦ ((hP_ev hev).mul hpos).congr (fun s _ ↦ (hsplit s).symm),
    fun hod ↦ ((hP_odd hod).mul_pos hpos).congr (fun s _ ↦ (hsplit s).symm)⟩

/-- On $\Omega_{a + j, a + j + 1}$ ($j + 1 < m$), $\Gamma(a - s) / \Gamma(a + m - s)$ has
polarity $(-1)^{j + 1}$ (Figure 3, L878–925). -/
theorem polarity_gammaSubQuotient_strip (a : ℝ) {m j : ℕ} (hjm : j + 1 < m) :
    (Even (j + 1) →
      IsCoPositiveDefinite
        (fun s : ℂ ↦ Complex.Gamma ((a : ℂ) - s) / Complex.Gamma ((a : ℂ) + (m : ℂ) - s))
        ((a + j : ℝ) : EReal) ((a + j + 1 : ℝ) : EReal)) ∧
    (Odd (j + 1) →
      IsCoNegativeDefinite
        (fun s : ℂ ↦ Complex.Gamma ((a : ℂ) - s) / Complex.Gamma ((a : ℂ) + (m : ℂ) - s))
        ((a + j : ℝ) : EReal) ((a + j + 1 : ℝ) : EReal)) := by
  have heq : EqOn (fun s : ℂ ↦ ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹)
      (fun s : ℂ ↦ Complex.Gamma ((a : ℂ) - s) / Complex.Gamma ((a : ℂ) + (m : ℂ) - s))
      (verticalStrip ((a + j : ℝ) : EReal) ((a + j + 1 : ℝ) : EReal)) := fun s hs ↦ by
    rw [mem_verticalStrip_iff] at hs
    have hsL := EReal.coe_lt_coe_iff.1 hs.1
    have hsR := EReal.coe_lt_coe_iff.1 hs.2
    refine (gammaQuotient_sub_eq_prod_of_ne fun n h ↦ ?_).symm
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re] at hre
    have hlt1 : (j : ℤ) < (n : ℤ) := by exact_mod_cast (by linarith : (j : ℝ) < n)
    have hlt2 : (n : ℤ) < (j : ℤ) + 1 := by exact_mod_cast (by linarith : (n : ℝ) < j + 1)
    omega
  obtain ⟨h1, h2⟩ := polarity_inv_sub_prod_strip a hjm
  exact ⟨fun hev ↦ (h1 hev).congr heq, fun hod ↦ (h2 hod).congr heq⟩

/-- On $\Omega_{a + m - 1, +\infty}$, the holomorphic continuation
$\prod_{k=0}^{m-1} (a + k - s)^{-1}$ has polarity $(-1)^m$ (Figure 3, L878–925). -/
theorem polarity_gammaSubQuotient_right (a : ℝ) (m : ℕ) :
    (Even m →
      IsCoPositiveDefinite (fun s : ℂ ↦ ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹)
        ((a + m - 1 : ℝ) : EReal) ⊤) ∧
    (Odd m →
      IsCoNegativeDefinite (fun s : ℂ ↦ ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹)
        ((a + m - 1 : ℝ) : EReal) ⊤) := by
  refine polarity_finset_range_prod_of_neg m (fun k s ↦ ((a + (k : ℂ)) - s)⁻¹) fun k hk ↦ ?_
  have hkm : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Finset.mem_range.1 hk
  simpa only [Complex.ofReal_add, Complex.ofReal_natCast] using
    (isCoNegativeDefinite_inv_sub_right (a + k)).mono
      (EReal.coe_le_coe_iff.2 (by linarith)) le_top

/-- On $\Omega_{a + m + n - 1, a + m + n}$ ($n \in \mathbb{N}$), the raw quotient
$\Gamma(a - s) / \Gamma(a + m - s)$ has polarity $(-1)^m$. -/
theorem polarity_gammaSubQuotient_right_substrip (a : ℝ) (m n : ℕ) :
    (Even m →
      IsCoPositiveDefinite
        (fun s : ℂ ↦ Complex.Gamma ((a : ℂ) - s) / Complex.Gamma ((a : ℂ) + (m : ℂ) - s))
        ((a + m + n - 1 : ℝ) : EReal) ((a + m + n : ℝ) : EReal)) ∧
    (Odd m →
      IsCoNegativeDefinite
        (fun s : ℂ ↦ Complex.Gamma ((a : ℂ) - s) / Complex.Gamma ((a : ℂ) + (m : ℂ) - s))
        ((a + m + n - 1 : ℝ) : EReal) ((a + m + n : ℝ) : EReal)) := by
  have heq : EqOn (fun s : ℂ ↦ ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹)
      (fun s : ℂ ↦ Complex.Gamma ((a : ℂ) - s) / Complex.Gamma ((a : ℂ) + (m : ℂ) - s))
      (verticalStrip ((a + m + n - 1 : ℝ) : EReal) ((a + m + n : ℝ) : EReal)) := fun s hs ↦ by
    rw [mem_verticalStrip_iff] at hs
    refine (gammaQuotient_sub_eq_prod_of_ne fun k h ↦ ?_).symm
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re] at hre
    exact real_ne_add_nat_of_Ioo a m n k s.re (EReal.coe_lt_coe_iff.1 hs.1)
      (EReal.coe_lt_coe_iff.1 hs.2) hre
  have hle : ((a + m - 1 : ℝ) : EReal) ≤ ((a + m + n - 1 : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨h1, h2⟩ := polarity_gammaSubQuotient_right a m
  exact ⟨fun hev ↦ ((h1 hev).mono hle le_top).congr heq,
    fun hod ↦ ((h2 hod).mono hle le_top).congr heq⟩

/-- Combined polarity of $\prod_{k=0}^{m-1} (a + k - s)^{-1}$ across all strips of Figure 3. -/
theorem isPolar_gammaSubQuotient_prod_of_strip (a : ℝ) (m : ℕ) :
    IsPolar (fun s : ℂ ↦ ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹) ⊥ (a : EReal) ∧
      (∀ j : ℕ, j + 1 < m →
        IsPolar (fun s : ℂ ↦ ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹)
          ((a + j : ℝ) : EReal) ((a + j + 1 : ℝ) : EReal)) ∧
      IsPolar (fun s : ℂ ↦ ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹)
        ((a + m - 1 : ℝ) : EReal) ⊤ := by
  simp_rw [isPolar_iff]
  refine ⟨Or.inl (isCoPositiveDefinite_inv_sub_prod_left a m), fun j hjm ↦ ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := polarity_inv_sub_prod_strip a hjm
    exact (Nat.even_or_odd (j + 1)).elim (fun h ↦ Or.inl (h1 h)) (fun h ↦ Or.inr (h2 h))
  · obtain ⟨h1, h2⟩ := polarity_gammaSubQuotient_right a m
    exact (Nat.even_or_odd m).elim (fun h ↦ Or.inl (h1 h)) (fun h ↦ Or.inr (h2 h))

/-- Combined polarity of $\Gamma(a - s) / \Gamma(a + m - s)$ across all strips avoiding
$a + m + \mathbb{N}$ (Figure 3, L878–925). -/
theorem isPolar_gammaSubQuotient_of_strip (a : ℝ) (m : ℕ) :
    IsPolar (fun s : ℂ ↦ Complex.Gamma ((a : ℂ) - s) / Complex.Gamma ((a : ℂ) + (m : ℂ) - s))
        ⊥ (a : EReal) ∧
      (∀ j : ℕ, j + 1 < m →
        IsPolar
          (fun s : ℂ ↦ Complex.Gamma ((a : ℂ) - s) / Complex.Gamma ((a : ℂ) + (m : ℂ) - s))
          ((a + j : ℝ) : EReal) ((a + j + 1 : ℝ) : EReal)) ∧
      (∀ n : ℕ,
        IsPolar
          (fun s : ℂ ↦ Complex.Gamma ((a : ℂ) - s) / Complex.Gamma ((a : ℂ) + (m : ℂ) - s))
          ((a + m + n - 1 : ℝ) : EReal) ((a + m + n : ℝ) : EReal)) := by
  simp_rw [isPolar_iff]
  refine ⟨Or.inl (isCoPositiveDefinite_gammaSubQuotient_left a m), fun j hjm ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := polarity_gammaSubQuotient_strip a hjm
    exact (Nat.even_or_odd (j + 1)).elim (fun h ↦ Or.inl (h1 h)) (fun h ↦ Or.inr (h2 h))
  · obtain ⟨h1, h2⟩ := polarity_gammaSubQuotient_right_substrip a m n
    exact (Nat.even_or_odd m).elim (fun h ↦ Or.inl (h1 h)) (fun h ↦ Or.inr (h2 h))

/-! ### 5. Alternating Polarity of `Complex.Gamma` and `gammaQuotient a (a + m)` (L929) -/

/-- The Gamma function $\Gamma(s)$ is co-positive definite on $\Omega_{0, +\infty}$ via the
measure $e^{-e^{-t}}\,dt$. -/
theorem isCoPositiveDefinite_Gamma_pos : IsCoPositiveDefinite Complex.Gamma 0 ⊤ := by
  have hdiff : DifferentiableOn ℂ Complex.Gamma (verticalStrip 0 ⊤) := fun s hs ↦ by
    rw [mem_verticalStrip_iff] at hs
    have hs0 : 0 < s.re := EReal.coe_lt_coe_iff.1 hs.1
    refine (Complex.differentiableAt_Gamma s fun k hk ↦ ?_).differentiableWithinAt
    have hre := congrArg Complex.re hk
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  refine isCoPositiveDefinite_of_withDensity hdiff volume
    (w := fun t ↦ Real.exp (-Real.exp (-t))) (by fun_prop) (fun t ↦ (Real.exp_pos _).le)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · rw [mem_verticalStrip_iff] at hs
    have hs0 : 0 < s.re := EReal.coe_lt_coe_iff.1 hs.1
    refine (integrable_cexp_neg_mul_cexp_neg_exp (s := (s.re : ℂ)) (by simpa using hs0)).re.congr
      (ae_of_all _ fun t ↦ ?_)
    dsimp only [Function.comp_def]
    simp only [RCLike.re_to_complex, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  · rw [mem_verticalStrip_iff] at hs
    rw [← integral_cexp_neg_mul_cexp_neg_exp (EReal.coe_lt_coe_iff.1 hs.1)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only; simp only [← Complex.ofReal_neg, ← Complex.ofReal_exp]

/-- On each left strip $\Omega_{-n - 1, -n}$ ($n \in \mathbb{N}$), $\Gamma(s)$ has polarity
$(-1)^{n + 1}$. -/
theorem polarity_Gamma_left_strip (n : ℕ) :
    (Even (n + 1) → IsCoPositiveDefinite Complex.Gamma
      ((-(n : ℝ) - 1 : ℝ) : EReal) ((-(n : ℝ) : ℝ) : EReal)) ∧
    (Odd (n + 1) → IsCoNegativeDefinite Complex.Gamma
      ((-(n : ℝ) - 1 : ℝ) : EReal) ((-(n : ℝ) : ℝ) : EReal)) := by
  let L : EReal := ((-(n : ℝ) - 1 : ℝ) : EReal)
  let R : EReal := ((-(n : ℝ) : ℝ) : EReal)
  have hshift : IsCoPositiveDefinite (fun s : ℂ ↦ Complex.Gamma (s + ((n + 1 : ℕ) : ℂ))) L R :=
    ((isCoPositiveDefinite_Gamma_pos.comp_add_real_of_pos ((n + 1 : ℕ) : ℝ)).mono (a' := L)
      (b' := R) (EReal.coe_le_coe_iff.2 (by push_cast; linarith)) le_top).congr
      fun s _ ↦ by push_cast; rfl
  have hfac : ∀ k ∈ Finset.range (n + 1),
      IsCoNegativeDefinite (fun s : ℂ ↦ (s + (k : ℂ))⁻¹) L R := fun k hk ↦ by
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hR : R ≤ ((- (k : ℝ) : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (by linarith)
    exact (((isCoPositiveDefinite_inv_sub_left (-(k : ℝ))).mono
      (a' := L) bot_le hR).isCoNegativeDefinite_neg).congr fun s _ ↦ by
        dsimp only; rw [← inv_neg]; congr 1; push_cast; ring
  obtain ⟨hP_ev, hP_odd⟩ := polarity_finset_range_prod_of_neg (n + 1)
    (fun k s ↦ (s + (k : ℂ))⁻¹) hfac
  have heq : EqOn (fun s : ℂ ↦ Complex.Gamma (s + ((n + 1 : ℕ) : ℂ)) *
      ∏ k ∈ Finset.range (n + 1), (s + (k : ℂ))⁻¹) Complex.Gamma (verticalStrip L R) :=
    fun s hs ↦ by
      rw [mem_verticalStrip_iff] at hs
      have hsL := EReal.coe_lt_coe_iff.1 hs.1
      have hsR := EReal.coe_lt_coe_iff.1 hs.2
      have hG_ne : Complex.Gamma (s + ((n + 1 : ℕ) : ℂ)) ≠ 0 :=
        Complex.Gamma_ne_zero fun k hk ↦ by
          have hre := congrArg Complex.re hk
          simp only [Complex.add_re, Complex.natCast_re, Complex.neg_re] at hre
          push_cast at hre; linarith [Nat.cast_nonneg (α := ℝ) k]
      have h0_ne : ∀ k : ℕ, k < n + 1 → s + (k : ℂ) - 0 ≠ 0 := fun k hk h ↦ by
        have hre := congrArg Complex.re h
        simp only [sub_zero, Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
        have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 hk
        linarith
      have hq := gammaQuotient_sub_eq_prod s 0 (n + 1) h0_ne (by simpa using hG_ne)
      simp only [sub_zero] at hq
      dsimp only; rw [← hq, mul_div_cancel₀ _ hG_ne]
  exact ⟨fun hev ↦ (hshift.mul (hP_ev hev)).congr heq,
    fun hod ↦ (hshift.mul_neg (hP_odd hod)).congr heq⟩

/-- On the central strip $\Omega_{0, a}$, `gammaQuotient a (a + m)` is co-positive definite. -/
theorem isCoPositiveDefinite_gammaQuotient_central (a : ℝ) (m : ℕ) :
    IsCoPositiveDefinite (gammaQuotient (a : ℂ) ((a + m : ℝ) : ℂ)) 0 (a : EReal) := by
  have h1 := isCoPositiveDefinite_Gamma_pos.mono le_rfl le_top (b' := (a : EReal))
  have h2 := (isCoPositiveDefinite_gammaSubQuotient_left a m).mono bot_le le_rfl (a' := (0 : EReal))
  exact (h1.mul h2).congr fun s _ ↦ by rw [gammaQuotient_apply, mul_div_assoc]; push_cast; rfl

/-- On $\Omega_{-n - 1, -n}$ ($n \in \mathbb{N}$), `gammaQuotient a (a + m)` ($0 < a$) has
polarity $(-1)^{n + 1}$. -/
theorem polarity_gammaQuotient_left_strip {a : ℝ} (ha : 0 < a) (m n : ℕ) :
    (Even (n + 1) →
      IsCoPositiveDefinite (gammaQuotient (a : ℂ) ((a + m : ℝ) : ℂ))
        ((-(n : ℝ) - 1 : ℝ) : EReal) ((-(n : ℝ) : ℝ) : EReal)) ∧
    (Odd (n + 1) →
      IsCoNegativeDefinite (gammaQuotient (a : ℂ) ((a + m : ℝ) : ℂ))
        ((-(n : ℝ) - 1 : ℝ) : EReal) ((-(n : ℝ) : ℝ) : EReal)) := by
  let L : EReal := ((-(n : ℝ) - 1 : ℝ) : EReal)
  let R : EReal := ((-(n : ℝ) : ℝ) : EReal)
  have hRa : R ≤ (a : EReal) := EReal.coe_le_coe_iff.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hQ := (isCoPositiveDefinite_gammaSubQuotient_left a m).mono bot_le hRa (a' := L)
  have heq : EqOn (fun s : ℂ ↦ Complex.Gamma s *
        (Complex.Gamma ((a : ℂ) - s) / Complex.Gamma ((a : ℂ) + (m : ℂ) - s)))
      (gammaQuotient (a : ℂ) ((a + m : ℝ) : ℂ)) (verticalStrip L R) := fun s _ ↦ by
    rw [gammaQuotient_apply, mul_div_assoc]; push_cast; rfl
  obtain ⟨h1, h2⟩ := polarity_Gamma_left_strip n
  exact ⟨fun hev ↦ ((h1 hev).mul hQ).congr heq, fun hod ↦ ((h2 hod).mul_pos hQ).congr heq⟩

/-- On $\Omega_{a + j, a + j + 1}$ ($0 < a$, $j + 1 < m$), `gammaQuotient a (a + m)` has
polarity $(-1)^{j + 1}$. -/
theorem polarity_gammaQuotient_mid_strip {a : ℝ} (ha : 0 < a) {m j : ℕ} (hjm : j + 1 < m) :
    (Even (j + 1) →
      IsCoPositiveDefinite (gammaQuotient (a : ℂ) ((a + m : ℝ) : ℂ))
        ((a + j : ℝ) : EReal) ((a + j + 1 : ℝ) : EReal)) ∧
    (Odd (j + 1) →
      IsCoNegativeDefinite (gammaQuotient (a : ℂ) ((a + m : ℝ) : ℂ))
        ((a + j : ℝ) : EReal) ((a + j + 1 : ℝ) : EReal)) := by
  have h0L : (0 : EReal) ≤ ((a + j : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.2 (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hG := isCoPositiveDefinite_Gamma_pos.mono h0L le_top (b' := ((a + j + 1 : ℝ) : EReal))
  have heq : EqOn (fun s : ℂ ↦ Complex.Gamma s *
        (Complex.Gamma ((a : ℂ) - s) / Complex.Gamma ((a : ℂ) + (m : ℂ) - s)))
      (gammaQuotient (a : ℂ) ((a + m : ℝ) : ℂ))
      (verticalStrip ((a + j : ℝ) : EReal) ((a + j + 1 : ℝ) : EReal)) := fun s _ ↦ by
    rw [gammaQuotient_apply, mul_div_assoc]; push_cast; rfl
  obtain ⟨h1, h2⟩ := polarity_gammaSubQuotient_strip a hjm
  exact ⟨fun hev ↦ (hG.mul (h1 hev)).congr heq, fun hod ↦ (hG.mul_neg (h2 hod)).congr heq⟩

/-- On $\Omega_{a + m - 1, +\infty}$ ($0 < a$, $0 < m$), the holomorphic continuation
$s \mapsto \Gamma(s)\prod_{k=0}^{m-1} (a + k - s)^{-1}$ has polarity $(-1)^m$. -/
theorem polarity_gammaQuotient_right_strip {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 0 < m) :
    (Even m →
      IsCoPositiveDefinite
        (fun s : ℂ ↦ Complex.Gamma s * ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹)
        ((a + m - 1 : ℝ) : EReal) ⊤) ∧
    (Odd m →
      IsCoNegativeDefinite
        (fun s : ℂ ↦ Complex.Gamma s * ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹)
        ((a + m - 1 : ℝ) : EReal) ⊤) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hG := isCoPositiveDefinite_Gamma_pos.mono (a' := ((a + m - 1 : ℝ) : EReal)) (b' := ⊤)
    (EReal.coe_le_coe_iff.2 (by linarith)) le_rfl
  obtain ⟨h1, h2⟩ := polarity_gammaSubQuotient_right a m
  exact ⟨fun hev ↦ hG.mul (h1 hev), fun hod ↦ hG.mul_neg (h2 hod)⟩

/-- On $\Omega_{a + m + n - 1, a + m + n}$ ($0 < a$, $0 < m$, $n \in \mathbb{N}$), raw
`gammaQuotient a (a + m)` has polarity $(-1)^m$. -/
theorem polarity_gammaQuotient_right_substrip {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (Even m →
      IsCoPositiveDefinite (gammaQuotient (a : ℂ) ((a + m : ℝ) : ℂ))
        ((a + m + n - 1 : ℝ) : EReal) ((a + m + n : ℝ) : EReal)) ∧
    (Odd m →
      IsCoNegativeDefinite (gammaQuotient (a : ℂ) ((a + m : ℝ) : ℂ))
        ((a + m + n - 1 : ℝ) : EReal) ((a + m + n : ℝ) : EReal)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h0L : (0 : EReal) ≤ ((a + m + n - 1 : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hG := isCoPositiveDefinite_Gamma_pos.mono h0L le_top (b' := ((a + m + n : ℝ) : EReal))
  have heq : EqOn (fun s : ℂ ↦ Complex.Gamma s *
        (Complex.Gamma ((a : ℂ) - s) / Complex.Gamma ((a : ℂ) + (m : ℂ) - s)))
      (gammaQuotient (a : ℂ) ((a + m : ℝ) : ℂ))
      (verticalStrip ((a + m + n - 1 : ℝ) : EReal) ((a + m + n : ℝ) : EReal)) := fun s _ ↦ by
    rw [gammaQuotient_apply, mul_div_assoc]; push_cast; rfl
  obtain ⟨h1, h2⟩ := polarity_gammaSubQuotient_right_substrip a m n
  exact ⟨fun hev ↦ (hG.mul (h1 hev)).congr heq, fun hod ↦ (hG.mul_neg (h2 hod)).congr heq⟩

/-- **Alternating polarity of `gammaQuotient a (a + m)`** (`ex:gamma`, Part 6, L872–931):
for real $a > 0$ and integer $m \ge 1$, $\Gamma(a : a + m; s)$ is co-positive definite on the
central strip $\Omega_{0, a}$ and alternates polarity across every adjacent strip delimited by the
poles at $s = -n$ ($n \in \mathbb{N}$) and $s = a + j$ ($0 \le j \le m - 1$), with removable
singularities at $s = a + m + n$ ($n \in \mathbb{N}$). -/
theorem ex_gamma_integer_alternating_polarity {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 0 < m) :
    (∀ n : ℕ,
      (Even (n + 1) → IsCoPositiveDefinite (gammaQuotient (a : ℂ) ((a + m : ℝ) : ℂ))
        ((-(n : ℝ) - 1 : ℝ) : EReal) ((-(n : ℝ) : ℝ) : EReal)) ∧
      (Odd (n + 1) → IsCoNegativeDefinite (gammaQuotient (a : ℂ) ((a + m : ℝ) : ℂ))
        ((-(n : ℝ) - 1 : ℝ) : EReal) ((-(n : ℝ) : ℝ) : EReal))) ∧
    IsCoPositiveDefinite (gammaQuotient (a : ℂ) ((a + m : ℝ) : ℂ)) 0 (a : EReal) ∧
    (∀ j : ℕ, j + 1 < m →
      (Even (j + 1) → IsCoPositiveDefinite (gammaQuotient (a : ℂ) ((a + m : ℝ) : ℂ))
        ((a + j : ℝ) : EReal) ((a + j + 1 : ℝ) : EReal)) ∧
      (Odd (j + 1) → IsCoNegativeDefinite (gammaQuotient (a : ℂ) ((a + m : ℝ) : ℂ))
        ((a + j : ℝ) : EReal) ((a + j + 1 : ℝ) : EReal))) ∧
    ((Even m → IsCoPositiveDefinite
        (fun s : ℂ ↦ Complex.Gamma s * ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹)
        ((a + m - 1 : ℝ) : EReal) ⊤) ∧
      (Odd m → IsCoNegativeDefinite
        (fun s : ℂ ↦ Complex.Gamma s * ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹)
        ((a + m - 1 : ℝ) : EReal) ⊤)) ∧
    (∀ n : ℕ,
      (Even m → IsCoPositiveDefinite (gammaQuotient (a : ℂ) ((a + m : ℝ) : ℂ))
        ((a + m + n - 1 : ℝ) : EReal) ((a + m + n : ℝ) : EReal)) ∧
      (Odd m → IsCoNegativeDefinite (gammaQuotient (a : ℂ) ((a + m : ℝ) : ℂ))
        ((a + m + n - 1 : ℝ) : EReal) ((a + m + n : ℝ) : EReal))) ∧
    (∀ s : ℂ, (∀ n : ℕ, s ≠ -(n : ℂ)) → (∀ n : ℕ, s ≠ (a : ℂ) + n) →
      gammaQuotient (a : ℂ) ((a + m : ℝ) : ℂ) s =
        Complex.Gamma s * ∏ k ∈ Finset.range m, ((a + (k : ℂ)) - s)⁻¹) ∧
    (∀ n : ℕ,
      Complex.IsRemovableSingularityAt (gammaQuotient (a : ℂ) ((a + m : ℝ) : ℂ))
        ((a : ℂ) + m + n)) :=
  ⟨fun n ↦ polarity_gammaQuotient_left_strip ha m n,
   isCoPositiveDefinite_gammaQuotient_central a m,
   fun _ hjm ↦ polarity_gammaQuotient_mid_strip ha hjm,
   polarity_gammaQuotient_right_strip ha hm,
   fun n ↦ polarity_gammaQuotient_right_substrip ha hm n,
   fun _ hs0 hsa ↦ by
     simpa [Complex.ofReal_add, Complex.ofReal_natCast] using
       gammaQuotient_int_eq_Gamma_mul_prod (a := (a : ℂ)) (m := m) hs0 hsa,
   fun n ↦ by
     simpa [Complex.ofReal_add, Complex.ofReal_natCast] using
       isRemovableSingularityAt_gammaQuotient_add_nat (by simpa using ha) m n⟩

/-! ### 6. Non-Polarity Witness When `a - b ∉ ℤ` (`ex:gamma`, L868–870) -/

private lemma intervalIntegrable_one_sub_rpow_neg_half :
    IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (-1 / 2 : ℝ)) volume 0 1 := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
    (r := -1 / 2) (by norm_num)).comp_sub_left 1
  simpa using h.symm

private lemma integral_one_sub_rpow_neg_half :
    ∫ u in (0 : ℝ)..1, (1 - u) ^ (-1 / 2 : ℝ) = 2 := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) 1,
    sub_zero, sub_self,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2)),
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), Real.one_rpow,
    sub_zero]
  norm_num

private lemma gammaRightFn_one_three_halves_re (t : ℝ) :
    (gammaRightFn 1 (3 / 2) 1 t).re = (Real.Gamma (1 / 2))⁻¹ *
      ((∫ u in (0 : ℝ)..1, Real.exp (-Real.exp (-t) * u) * (1 - u) ^ (-1 / 2 : ℝ)) -
        Real.exp t) := by
  have hk := kummerM_eq_euler_integral_complex (a := 1) (b := 3 / 2)
    (by simp) (by norm_num) (-(Real.exp (-t) : ℂ))
  have hG32_ne : Complex.Gamma (3 / 2 : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hG12_eq : Complex.Gamma (3 / 2 - 1 : ℂ) = ((Real.Gamma (1 / 2) : ℝ) : ℂ) := by
    rw [show (3 / 2 : ℂ) - 1 = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal]
  have hint_cexp :
      (∫ u in (0 : ℝ)..1, Complex.exp (-(Real.exp (-t) : ℂ) * (u : ℂ)) *
        (u : ℂ) ^ ((1 : ℂ) - 1) * (1 - (u : ℂ)) ^ ((3 / 2 : ℂ) - 1 - 1)) =
      (((∫ u in (0 : ℝ)..1,
        Real.exp (-Real.exp (-t) * u) * (1 - u) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) := by
    have hcongr :
        (∫ u in (0 : ℝ)..1, Complex.exp (-(Real.exp (-t) : ℂ) * (u : ℂ)) *
          (u : ℂ) ^ ((1 : ℂ) - 1) * (1 - (u : ℂ)) ^ ((3 / 2 : ℂ) - 1 - 1)) =
        ∫ u in (0 : ℝ)..1,
          ((Real.exp (-Real.exp (-t) * u) * (1 - u) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne1 : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := MeasureTheory.ae_iff.2 (by simp)
      filter_upwards [hne1] with u hu hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      have hu1 : u < 1 := lt_of_le_of_ne hmem.2 hu
      rw [sub_self, Complex.cpow_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_cpow (by linarith)]
      congr 2
      · push_cast; ring
      · push_cast; ring
      · norm_num
    rw [hcongr, intervalIntegral.integral_ofReal]
  have hbase : gammaBaseFn 1 (3 / 2) t = ((Real.Gamma (1 / 2))⁻¹ : ℂ) *
      (((∫ u in (0 : ℝ)..1,
        Real.exp (-Real.exp (-t) * u) * (1 - u) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [gammaBaseFn_apply, hk, Complex.Gamma_one, one_mul, hG12_eq, hint_cexp]
    have hdiv : (1 : ℂ) / Complex.Gamma (3 / 2) *
        (Complex.Gamma (3 / 2) / ((Real.Gamma (1 / 2) : ℝ) : ℂ)) =
        ((Real.Gamma (1 / 2))⁻¹ : ℂ) := by
      field_simp [hG32_ne]
    rw [← mul_assoc, hdiv]
  have hright : gammaRightCoeff 1 (3 / 2) 0 * Complex.exp ((1 + (0 : ℕ)) * t) =
      -((Real.Gamma (1 / 2))⁻¹ : ℂ) * (Real.exp t : ℂ) := by
    rw [gammaRightCoeff_apply]
    simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, div_one, sub_zero,
      Complex.Gamma_one, hG12_eq, Nat.cast_zero, add_zero, one_mul, Complex.ofReal_exp, one_div]
    ring
  rw [gammaRightFn_apply, Finset.range_one, Finset.sum_singleton, hbase, hright]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
  ring

private lemma gammaRightFn_one_three_halves_neg_at_log_three :
    (gammaRightFn 1 (3 / 2) 1 (Real.log 3)).re < 0 := by
  rw [gammaRightFn_one_three_halves_re, Real.exp_neg, Real.exp_log (by norm_num)]
  have hGpos : 0 < (Real.Gamma (1 / 2))⁻¹ :=
    inv_pos.2 (Real.Gamma_pos_of_pos (by norm_num))
  have hint_le :
      ∫ u in (0 : ℝ)..1, Real.exp (-(3 : ℝ)⁻¹ * u) * (1 - u) ^ (-1 / 2 : ℝ) ≤ 2 := by
    refine le_trans ?_ integral_one_sub_rpow_neg_half.le
    have hint1 : IntervalIntegrable
        (fun u : ℝ ↦ Real.exp (-(3 : ℝ)⁻¹ * u) * (1 - u) ^ (-1 / 2 : ℝ)) volume 0 1 :=
      intervalIntegrable_one_sub_rpow_neg_half.continuousOn_mul
        ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(3 : ℝ)⁻¹ * u)).continuousOn)
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one hint1
      intervalIntegrable_one_sub_rpow_neg_half ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hu_nn : 0 ≤ (1 - u) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (by linarith [hu.2]) _
    have hexp_le : Real.exp (-(3 : ℝ)⁻¹ * u) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [hu.1])
    exact mul_le_of_le_one_left hu_nn hexp_le
  exact mul_neg_of_pos_of_neg hGpos (by linarith)

private lemma one_add_half_le_one_sub_rpow_neg_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    1 + u / 2 ≤ (1 - u) ^ (-1 / 2 : ℝ) := by
  have h1u : 0 < 1 - u := by linarith
  have hsq : ((1 + u / 2) * Real.sqrt (1 - u)) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt h1u.le]
    nlinarith [sq_nonneg u]
  have hprod : (1 + u / 2) * Real.sqrt (1 - u) ≤ 1 := by nlinarith
  have hle_inv : 1 + u / 2 ≤ (Real.sqrt (1 - u))⁻¹ := by
    rw [inv_eq_one_div]
    exact (le_div_iff₀ (Real.sqrt_pos.2 h1u)).2 (by linarith)
  refine hle_inv.trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1u.le]
  norm_num

private lemma gammaRightFn_one_three_halves_pos_at_neg_log_ten :
    0 < (gammaRightFn 1 (3 / 2) 1 (-Real.log 10)).re := by
  rw [gammaRightFn_one_three_halves_re, neg_neg, Real.exp_log (by norm_num),
    Real.exp_neg, Real.exp_log (by norm_num)]
  have hGpos : 0 < (Real.Gamma (1 / 2))⁻¹ :=
    inv_pos.2 (Real.Gamma_pos_of_pos (by norm_num))
  have hint_full : IntervalIntegrable
      (fun u : ℝ ↦ Real.exp (-10 * u) * (1 - u) ^ (-1 / 2 : ℝ)) volume 0 1 :=
    intervalIntegrable_one_sub_rpow_neg_half.continuousOn_mul
      ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-10 * u)).continuousOn)
  have hint_half : IntervalIntegrable
      (fun u : ℝ ↦ Real.exp (-10 * u) * (1 - u) ^ (-1 / 2 : ℝ)) volume 0 (1 / 2) :=
    hint_full.mono_set (Set.uIcc_subset_uIcc_left (by norm_num : (1 / 2 : ℝ) ∈ Set.uIcc 0 1))
  have h1 :
      ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-10 * u) * (1 - u) ^ (-1 / 2 : ℝ) ≤
        ∫ u in (0 : ℝ)..1, Real.exp (-10 * u) * (1 - u) ^ (-1 / 2 : ℝ) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_half
      (hint_full.mono_set (Set.uIcc_subset_uIcc_right (by norm_num : (1 / 2 : ℝ) ∈ Set.uIcc 0 1)))
    have htail : 0 ≤ ∫ u in (1 / 2 : ℝ)..1, Real.exp (-10 * u) * (1 - u) ^ (-1 / 2 : ℝ) := by
      refine intervalIntegral.integral_nonneg (by norm_num) fun u hu ↦ ?_
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith [hu.2]) _)
    linarith
  have h2 :
      ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-10 * u) * (1 + u / 2) ≤
        ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-10 * u) * (1 - u) ^ (-1 / 2 : ℝ) := by
    have hint_lin : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-10 * u) * (1 + u / 2))
        volume 0 (1 / 2) := (by fun_prop : Continuous _).intervalIntegrable 0 (1 / 2)
    refine intervalIntegral.integral_mono_ae_restrict (by norm_num) hint_lin hint_half ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact mul_le_mul_of_nonneg_left
      (one_add_half_le_one_sub_rpow_neg_half hu.1 (by linarith [hu.2])) (Real.exp_pos _).le
  let F : ℝ → ℝ := fun u ↦ -Real.exp (-10 * u) * (21 + 10 * u) / 200
  have hF_deriv (u : ℝ) : HasDerivAt F (Real.exp (-10 * u) * (1 + u / 2)) u := by
    have h1' := (((hasDerivAt_id' u).const_mul (-10)).exp).fun_neg
    have h2' := (hasDerivAt_const u (21 : ℝ)).fun_add ((hasDerivAt_id' u).const_mul 10)
    exact ((h1'.fun_mul h2').div_const 200).congr_deriv (by ring)
  have h3 : ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-10 * u) * (1 + u / 2) =
      21 / 200 - Real.exp (-5) * (26 / 200) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF_deriv u)
      ((by fun_prop : Continuous _).intervalIntegrable 0 (1 / 2))]
    dsimp [F]; norm_num; ring
  have hexp5 : 32 < Real.exp 5 := by
    have h2lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hp : (2 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ h2lt (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp
    exact hp
  have hexp_neg5 : Real.exp (-5) < 1 / 32 := by
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (Real.exp_pos 5) (by norm_num)).2 hexp5
  refine mul_pos hGpos ?_
  linarith

private lemma integral_re_nonneg_of_isCoPositiveDefinite {F : ℂ → ℂ} {g : ℝ → ℂ}
    (hF : IsCoPositiveDefinite F 1 2) (hg_cont : Continuous g)
    (hg_rep : BilateralLaplace.HasBilateralLaplaceOnStrip (absContPrimitive g) 1 2 F)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    0 ≤ ∫ t in t₁..t₂, (g t).re := by
  obtain ⟨μ, hmono, hnorm, hrep⟩ := hF.exists_monotone_normalized_rep
  have hL_μ : LocallyBoundedVariationOn (fun t : ℝ ↦ (μ t : ℂ)) univ :=
    Complex.isometry_ofReal.lipschitzWith.comp_locallyBoundedVariationOn
      (hmono.monotoneOn univ).locallyBoundedVariationOn
  have hN_μ : Function.IsMidpointNormalized (fun t : ℝ ↦ (μ t : ℂ)) := by
    rw [Function.isMidpointNormalized_iff]
    have hRL (t : ℝ) :
        Function.rightLim (fun u ↦ (μ u : ℂ)) t = ↑(Function.rightLim μ t : ℝ) :=
      _root_.rightLim_eq_of_tendsto ((Complex.continuous_ofReal.tendsto _).comp
        (hmono.tendsto_rightLim t))
    have hLR (t : ℝ) :
        Function.leftLim (fun u ↦ (μ u : ℂ)) t = ↑(Function.leftLim μ t : ℝ) :=
      _root_.leftLim_eq_of_tendsto ((Complex.continuous_ofReal.tendsto _).comp
        (hmono.tendsto_leftLim t))
    refine ⟨by simp [hnorm.zero], fun t ↦ ?_⟩
    rw [hRL, hLR]
    have ht_eq := congrArg (fun r : ℝ ↦ (r : ℂ)) (hnorm.apply_eq t)
    simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_add] at ht_eq
    simpa only [smul_eq_mul, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_ofNat] using ht_eq
  have hinv (u : ℝ) :
      (μ u : ℂ) - limUnder atBot (fun v : ℝ ↦ (μ v : ℂ)) =
        absContPrimitive g u - limUnder atBot (absContPrimitive g) := by
    have h1 := BilateralLaplace.tendsto_inversion_of_pos_of_isMidpointNormalized
      hL_μ hN_μ hrep (c := 3 / 2) (by norm_num) (EReal.coe_lt_coe_iff.2 (by norm_num))
      (EReal.coe_lt_coe_iff.2 (by norm_num)) u
    have h2 := BilateralLaplace.tendsto_inversion_of_pos_of_isMidpointNormalized
      (locallyBoundedVariationOn_absContPrimitive hg_cont.locallyIntegrable)
      (isMidpointNormalized_absContPrimitive hg_cont.locallyIntegrable) hg_rep
      (c := 3 / 2) (by norm_num) (EReal.coe_lt_coe_iff.2 (by norm_num))
      (EReal.coe_lt_coe_iff.2 (by norm_num)) u
    exact tendsto_nhds_unique h1 h2
  have heq_diff :
      ((μ t₂ - μ t₁ : ℝ) : ℂ) = ∫ t in t₁..t₂, g t := by
    have hsub := congrArg₂ (· - ·) (hinv t₂) (hinv t₁)
    have hdiff : ((μ t₂ - μ t₁ : ℝ) : ℂ) = absContPrimitive g t₂ - absContPrimitive g t₁ := by
      push_cast; linear_combination hsub
    rw [hdiff, absContPrimitive_apply, absContPrimitive_apply,
      intervalIntegral.integral_interval_sub_left
        (hg_cont.intervalIntegrable 0 t₂) (hg_cont.intervalIntegrable 0 t₁)]
  have hre : μ t₂ - μ t₁ = ∫ t in t₁..t₂, (g t).re := by
    have h := congrArg Complex.re heq_diff
    rw [Complex.ofReal_re, ← Complex.reCLM_apply] at h
    rw [h, ← Complex.reCLM.intervalIntegral_comp_comm (hg_cont.intervalIntegrable t₁ t₂)]
    rfl
  rw [← hre]
  exact sub_nonneg.2 (hmono ht)

private lemma false_of_isCoPositiveDefinite_of_re_neg {F : ℂ → ℂ} {g : ℝ → ℂ}
    (hF : IsCoPositiveDefinite F 1 2) (hg_cont : Continuous g)
    (hg_rep : BilateralLaplace.HasBilateralLaplaceOnStrip (absContPrimitive g) 1 2 F)
    {t₀ : ℝ} (ht₀ : (g t₀).re < 0) : False := by
  have hcont_re : Continuous fun t : ℝ ↦ (g t).re := Complex.continuous_re.comp hg_cont
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont_re.continuousAt _
    (half_pos (neg_pos.2 ht₀))
  have hle : ∀ t ∈ Set.Icc t₀ (t₀ + δ / 2), (g t).re ≤ (g t₀).re / 2 := fun t ht ↦ by
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]; linarith [ht.2]
    have hgdist := hball hdist
    rw [Real.dist_eq] at hgdist
    linarith [(abs_lt.1 hgdist).2]
  have hint_neg : ∫ t in t₀..(t₀ + δ / 2), (g t).re ≤ (δ / 2) * ((g t₀).re / 2) := by
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ (g t).re) volume t₀ (t₀ + δ / 2) :=
      hcont_re.intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun _ : ℝ ↦ (g t₀).re / 2) volume t₀ (t₀ + δ / 2) :=
      intervalIntegrable_const
    refine (intervalIntegral.integral_mono_on (by linarith) hint1 hint2 hle).trans_eq ?_
    simp [smul_eq_mul]; ring
  have hnonneg := integral_re_nonneg_of_isCoPositiveDefinite hF hg_cont hg_rep
    (by linarith : t₀ ≤ t₀ + δ / 2)
  nlinarith

/-- **Non-polarity witness when $a - b \notin \mathbb{Z}$** (`ex:gamma`, L868–870): for $a = 1$,
$b = 3 / 2$, `gammaQuotient 1 (3 / 2)` is not polar on $\Omega_{1, 2}$ because its determining
function $f_1(t)$ changes sign (positive at $t = -\log 10$, negative at $t = \log 3$). -/
theorem not_isPolar_gammaQuotient_one_three_halves :
    ¬ IsPolar (gammaQuotient 1 (3 / 2)) 1 2 := by
  let g : ℝ → ℂ := gammaRightFn 1 (3 / 2) 1
  have hg_cont : Continuous g := continuous_gammaRightFn 1 (3 / 2) 1
  have hg_rep : BilateralLaplace.HasBilateralLaplaceOnStrip (absContPrimitive g) 1 2
      (gammaQuotient 1 (3 / 2)) := by
    have h := gammaRightFn_hasBilateralLaplace (a := 1) (b := 3 / 2) (by simp) (by norm_num)
      (n := 1) le_rfl
    rw [show ((1 : ℂ).re + (1 : ℕ) - 1 : ℝ) = 1 by norm_num,
      show ((1 : ℂ).re + (1 : ℕ) : ℝ) = 2 by norm_num] at h
    exact (BilateralLaplace.hasBilateralLaplaceOnStrip_iff _ _ _ _).2 fun s hs1 hs2 ↦
      (BilateralLaplace.hasBilateralLaplaceOnStrip_iff _ _ _ _).1 h s hs1 <| by
        rw [← one_add_one_eq_two, ← EReal.coe_one, ← EReal.coe_add, one_add_one_eq_two] at hs2
        exact hs2
  rw [isPolar_iff]
  rintro (hpos | hneg)
  · exact false_of_isCoPositiveDefinite_of_re_neg hpos hg_cont hg_rep
      gammaRightFn_one_three_halves_neg_at_log_three
  · rw [isCoNegativeDefinite_iff] at hneg
    have hrep_neg : BilateralLaplace.HasBilateralLaplaceOnStrip (absContPrimitive (-g)) 1 2
        (fun s ↦ -gammaQuotient 1 (3 / 2) s) := by
      have heq : absContPrimitive (-g) = -absContPrimitive g := by
        ext t; simp [absContPrimitive_apply, intervalIntegral.integral_neg]
      rw [heq]
      exact (BilateralLaplace.hasBilateralLaplaceOnStrip_iff _ _ _ _).2 fun s hs1 hs2 ↦
        (BilateralLaplace.hasBilateralLaplace_iff _ _ _).2 <|
          (((BilateralLaplace.hasBilateralLaplace_iff _ _ _).1
            ((BilateralLaplace.hasBilateralLaplaceOnStrip_iff _ _ _ _).1 hg_rep s
              hs1 hs2)).neg).congr fun _ ↦
            (BilateralLaplace.riemannStieltjesCExp_neg _ _ _ _).symm
    have hneg_lt : ((-g) (-Real.log 10)).re < 0 := by
      change (-(gammaRightFn 1 (3 / 2) 1 (-Real.log 10))).re < 0
      rw [Complex.neg_re, neg_lt_zero]
      exact gammaRightFn_one_three_halves_pos_at_neg_log_ten
    exact false_of_isCoPositiveDefinite_of_re_neg hneg hg_cont.neg hrep_neg hneg_lt

end Papers.arxiv_2604_04162
