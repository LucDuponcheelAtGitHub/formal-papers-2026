module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nimai Sarkar, Gobinda Ghosh, "Kernel-Type
   Fractional Extensions of Reverse Callebaut, Rogers Hölder and Cauchy Schwarz Inequalities on
   Time Scales", arXiv:2607.22670v1, https://arxiv.org/abs/2607.22670v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22670.Callebaut
public import Papers.arxiv_2607_22670.RogersHolder

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Validation Examples and Joint-Satisfiability Witnesses

Formalization of Section 4 (*Validation through Examples*,
`main.tex`, lines 1101–1354) and non-vacuity /
joint-satisfiability theorems for the main inequalities of Nimai Sarkar and Gobinda Ghosh,
*Kernel-Type Fractional Extensions of Reverse Callebaut, Rogers Hölder and Cauchy Schwarz
Inequalities on Time Scales* (`arXiv:2607.22670v1`):
1. **Example 1 (`section_4_example_1_continuous`)**: Continuous time scale
   $\mathbb{T} = \mathbb{R}$, $a = 0$, $t = 1$, $\alpha = 1$, $w = 1$, $f(s) = 1 + s$, $g = 1$,
   $K(1, s) = 1 + s$, $\delta = 1 / 4$, proving exact closed forms $D = 13 / 72$,
   $E = (384\sqrt{2} - 505) / 280$, and the strict sandwich $2\beta D < E < 2\gamma D$.
2. **Example 2 (`section_4_example_2_discrete`)**: Discrete time scale $\mathbb{T} = \mathbb{Z}$,
   $a = 0$, $t = 3$, $\alpha = 1$, $w = 1$, $f(s) = 1 + s$, $g = 1$, $K(3, s) = 1 + s$,
   $\delta = 1 / 4$, proving exact closed forms $D = 20$,
   $E = 118 - 6\sqrt{2} - 12\sqrt{3} - 30\sqrt{6}$, and the strict sandwich
   $2\beta D < E < 2\gamma D$.
3. **Joint-satisfiability witnesses**: Concrete instantiations verifying that all hypotheses of
   `theorem_3_4_bounded_kernel_reverse_callebaut`, `corollary_3_6_kernel_reverse_cauchy_schwarz`,
   `theorem_3_7_kernel_reverse_rogers_holder`, `theorem_3_10_bounded_reverse_rogers_holder`, and
   `theorem_3_13_kantorovich_reverse_rogers_holder` hold jointly on genuine non-degenerate inputs.

## Main declarations

`Papers.arxiv_2607_22670.section_4_example_1_continuous`,
`Papers.arxiv_2607_22670.section_4_example_2_discrete`,
`Papers.arxiv_2607_22670.witness_bounded_callebaut_continuous`,
`Papers.arxiv_2607_22670.witness_rogers_holder_continuous`,
`Papers.arxiv_2607_22670.witness_bounded_and_kantorovich_holder_continuous`.

## Source correspondence

* `main.tex` (Section 4, lines 1101–1354):
  * Example 1 (`main.tex:1107-1228`): `section_4_example_1_continuous`
  * Example 2 (`main.tex:1229-1350`): `section_4_example_2_discrete`
-/

public section

open Filter MeasureTheory Set Real
open scoped BigOperators

namespace Papers.arxiv_2607_22670

/-! ### 1. Exact Integral and Radical Helpers for Section 4 -/

section ExampleHelpers

private lemma integral_one_add_rpow {r : ℝ} (hr : r ≠ -1) :
    ∫ s in (0 : ℝ)..1, (1 + s) ^ r = (2 ^ (r + 1) - 1) / (r + 1) := by
  have hr1 : r + 1 ≠ 0 := by intro h; exact hr (by linarith)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (r + 1) / (r + 1)) ((1 + s) ^ r) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hpos : 0 < 1 + s := by linarith [hs.1]
    have hbase : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := by
      simpa using (hasDerivAt_id s).const_add (1 : ℝ)
    have hrpow := hbase.rpow (hasDerivAt_const s (r + 1)) hpos
    have hdiv := hrpow.div_const (r + 1)
    convert hdiv using 1
    simp [hr1]
  have hint : IntervalIntegrable (fun s : ℝ ↦ (1 + s) ^ r) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine (continuous_const.add continuous_id).continuousOn.rpow_const fun s hs ↦ Or.inl ?_
    dsimp only [Pi.add_apply, id_eq]
    linarith [hs.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num
  ring

private lemma rpow_half_add_nat {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ ((n : ℝ) + 1 / 2) = x ^ n * √x := by
  rw [rpow_add_of_nonneg hx (Nat.cast_nonneg n) (by norm_num), rpow_natCast, sqrt_eq_rpow]

private lemma sqrt_two_bounds : (141 / 100 : ℝ) < √2 ∧ √2 < 142 / 100 := by
  constructor
  · rw [lt_sqrt (by norm_num)]
    norm_num
  · rw [sqrt_lt' (by norm_num)]
    norm_num

private lemma sqrt_three_bounds : (173 / 100 : ℝ) < √3 ∧ √3 < 174 / 100 := by
  constructor
  · rw [lt_sqrt (by norm_num)]
    norm_num
  · rw [sqrt_lt' (by norm_num)]
    norm_num

private lemma sqrt_six_bounds : (244 / 100 : ℝ) < √6 ∧ √6 < 245 / 100 := by
  constructor
  · rw [lt_sqrt (by norm_num)]
    norm_num
  · rw [sqrt_lt' (by norm_num)]
    norm_num

end ExampleHelpers

/-! ### 2. Section 4, Example 1 ($\mathbb{T} = \mathbb{R}$) -/

/-- **Section 4, Example 1** (`main.tex:1107-1228`): on the continuous time scale
$\mathbb{T} = \mathbb{R}$ with $a = 0$, $t = 1$, $\alpha = 1$, $w(s) = 1$, $f(s) = 1 + s$,
$g(s) = 1$, $K(1, s) = 1 + s$, and $\delta = 1 / 4$, the kernel diamond-$\alpha$ integrals evaluate
to $15 / 4$, $3 / 2$, $7 / 3$, $(16\sqrt{2} - 2) / 7$, and $(8\sqrt{2} - 2) / 5$, giving
$D = 13 / 72$, $E = (384\sqrt{2} - 505) / 280$, and $2\beta D < E < 2\gamma D$. -/
theorem section_4_example_1_continuous :
    let 𝕋 := TimeScale.real
    let a : ℝ := 0
    let t : ℝ := 1
    let α : ℝ := 1
    let δ : ℝ := 1 / 4
    let K : ℝ → ℝ → ℝ := fun _ s ↦ 1 + s
    let w : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun s ↦ 1 + s
    let g : ℝ → ℝ := fun _ ↦ 1
    let I_wf2 := kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ 2) t
    let I_wg2 := kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ 2) t
    let I_wfg := kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t
    let I_frac1 := kernelDiamondAlphaIntegral 𝕋 α a K
      (fun s ↦ |w s| * |f s| ^ (2 * (1 - δ)) * |g s| ^ (2 * δ)) t
    let I_frac2 := kernelDiamondAlphaIntegral 𝕋 α a K
      (fun s ↦ |w s| * |f s| ^ (2 * δ) * |g s| ^ (2 * (1 - δ))) t
    let D := I_wf2 * I_wg2 - I_wfg ^ 2
    let E := I_wf2 * I_wg2 - I_frac1 * I_frac2
    reverseYoungLowerWeight δ = 1 / 4 ∧
    reverseYoungUpperWeight δ = 3 / 4 ∧
    I_wf2 = 15 / 4 ∧
    I_wg2 = 3 / 2 ∧
    I_wfg = 7 / 3 ∧
    D = 13 / 72 ∧
    I_frac1 = (16 * √2 - 2) / 7 ∧
    I_frac2 = (8 * √2 - 2) / 5 ∧
    E = (384 * √2 - 505) / 280 ∧
    2 * reverseYoungLowerWeight δ * D = 13 / 144 ∧
    2 * reverseYoungUpperWeight δ * D = 13 / 48 ∧
    2 * reverseYoungLowerWeight δ * D < E ∧
    E < 2 * reverseYoungUpperWeight δ * D := by
  intro 𝕋 a t α δ K w f g I_wf2 I_wg2 I_wfg I_frac1 I_frac2 D E
  have hβ : reverseYoungLowerWeight δ = 1 / 4 := by
    rw [reverseYoungLowerWeight_def]; dsimp only [δ]; norm_num
  have hγ : reverseYoungUpperWeight δ = 3 / 4 := by
    rw [reverseYoungUpperWeight_def]; dsimp only [δ]; norm_num
  have hI_wf2 : I_wf2 = 15 / 4 := by
    have hcongr : I_wf2 = ∫ s in (0 : ℝ)..1, (1 + s) ^ (3 : ℝ) := by
      dsimp only [I_wf2]
      rw [kernelDiamondAlphaIntegral_def]
      dsimp only [𝕋, a, t, α, K, w, f]
      rw [TimeScale.diamondAlphaIntegral_real_eq zero_le_one]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs
      have hpos : 0 ≤ 1 + s := by linarith [hs.1]
      have h3 : (1 + s) ^ (3 : ℝ) = (1 + s) ^ 3 := by exact_mod_cast rpow_natCast (1 + s) 3
      rw [abs_of_nonneg zero_le_one, abs_of_nonneg hpos, h3]
      ring
    rw [hcongr, integral_one_add_rpow (by norm_num)]
    norm_num
  have hI_wg2 : I_wg2 = 3 / 2 := by
    have hcongr : I_wg2 = ∫ s in (0 : ℝ)..1, (1 + s) ^ (1 : ℝ) := by
      dsimp only [I_wg2]
      rw [kernelDiamondAlphaIntegral_def]
      dsimp only [𝕋, a, t, α, K, w, g]
      rw [TimeScale.diamondAlphaIntegral_real_eq zero_le_one]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [abs_of_nonneg zero_le_one, rpow_one]
      ring
    rw [hcongr, integral_one_add_rpow (by norm_num)]
    norm_num
  have hI_wfg : I_wfg = 7 / 3 := by
    have hcongr : I_wfg = ∫ s in (0 : ℝ)..1, (1 + s) ^ (2 : ℝ) := by
      dsimp only [I_wfg]
      rw [kernelDiamondAlphaIntegral_def]
      dsimp only [𝕋, a, t, α, K, w, f, g]
      rw [TimeScale.diamondAlphaIntegral_real_eq zero_le_one]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs
      have hpos : 0 ≤ 1 + s := by linarith [hs.1]
      have h2 : (1 + s) ^ (2 : ℝ) = (1 + s) ^ 2 := by exact_mod_cast rpow_natCast (1 + s) 2
      rw [abs_of_nonneg zero_le_one, abs_of_nonneg hpos, h2]
      ring
    rw [hcongr, integral_one_add_rpow (by norm_num)]
    norm_num
  have hD : D = 13 / 72 := by
    dsimp only [D]; rw [hI_wf2, hI_wg2, hI_wfg]; norm_num
  have hI_frac1 : I_frac1 = (16 * √2 - 2) / 7 := by
    have hcongr : I_frac1 = ∫ s in (0 : ℝ)..1, (1 + s) ^ (5 / 2 : ℝ) := by
      dsimp only [I_frac1]
      rw [kernelDiamondAlphaIntegral_def]
      dsimp only [𝕋, a, t, α, δ, K, w, f, g]
      rw [TimeScale.diamondAlphaIntegral_real_eq zero_le_one]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs
      have hpos : 0 ≤ 1 + s := by linarith [hs.1]
      rw [abs_of_nonneg zero_le_one, abs_of_nonneg hpos, one_rpow, mul_one, one_mul,
        ← rpow_one_add' hpos (by norm_num)]
      congr 1; norm_num
    rw [hcongr, integral_one_add_rpow (by norm_num)]
    have hpow : (2 : ℝ) ^ ((5 / 2 : ℝ) + 1) = 8 * √2 := by
      have hexp : (5 / 2 : ℝ) + 1 = (3 : ℕ) + 1 / 2 := by norm_num
      rw [hexp, rpow_half_add_nat zero_le_two 3]
      norm_num
    rw [hpow]
    ring
  have hI_frac2 : I_frac2 = (8 * √2 - 2) / 5 := by
    have hcongr : I_frac2 = ∫ s in (0 : ℝ)..1, (1 + s) ^ (3 / 2 : ℝ) := by
      dsimp only [I_frac2]
      rw [kernelDiamondAlphaIntegral_def]
      dsimp only [𝕋, a, t, α, δ, K, w, f, g]
      rw [TimeScale.diamondAlphaIntegral_real_eq zero_le_one]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs
      have hpos : 0 ≤ 1 + s := by linarith [hs.1]
      rw [abs_of_nonneg zero_le_one, abs_of_nonneg hpos, one_rpow, mul_one, one_mul,
        ← rpow_one_add' hpos (by norm_num)]
      congr 1; norm_num
    rw [hcongr, integral_one_add_rpow (by norm_num)]
    have hpow : (2 : ℝ) ^ ((3 / 2 : ℝ) + 1) = 4 * √2 := by
      have hexp : (3 / 2 : ℝ) + 1 = (2 : ℕ) + 1 / 2 := by norm_num
      rw [hexp, rpow_half_add_nat zero_le_two 2]
      norm_num
    rw [hpow]
    ring
  have hE : E = (384 * √2 - 505) / 280 := by
    dsimp only [E]
    rw [hI_wf2, hI_wg2, hI_frac1, hI_frac2]
    have hsq : √2 * √2 = 2 := mul_self_sqrt zero_le_two
    calc (15 / 4 : ℝ) * (3 / 2) - (16 * √2 - 2) / 7 * ((8 * √2 - 2) / 5)
      _ = 45 / 8 - (128 * (√2 * √2) - 48 * √2 + 4) / 35 := by ring
      _ = (384 * √2 - 505) / 280 := by rw [hsq]; ring
  have h2βD : 2 * reverseYoungLowerWeight δ * D = 13 / 144 := by rw [hβ, hD]; norm_num
  have h2γD : 2 * reverseYoungUpperWeight δ * D = 13 / 48 := by rw [hγ, hD]; norm_num
  obtain ⟨hsqrt2_lo, hsqrt2_hi⟩ := sqrt_two_bounds
  refine ⟨hβ, hγ, hI_wf2, hI_wg2, hI_wfg, hD, hI_frac1, hI_frac2, hE, h2βD, h2γD, ?_, ?_⟩
  · rw [h2βD, hE]; linarith
  · rw [h2γD, hE]; linarith

/-! ### 3. Section 4, Example 2 ($\mathbb{T} = \mathbb{Z}$) -/

/-- **Section 4, Example 2** (`main.tex:1229-1350`): on the discrete time scale
$\mathbb{T} = \mathbb{Z}$ with $a = 0$, $t = 3$, $\alpha = 1$, $w(s) = 1$, $f(s) = 1 + s$,
$g(s) = 1$, $K(3, s) = 1 + s$, and $\delta = 1 / 4$, the kernel diamond-$\alpha$ integrals reduce
to three-term sums evaluating to $36$, $6$, $14$, $1 + 4\sqrt{2} + 9\sqrt{3}$, and
$1 + 2\sqrt{2} + 3\sqrt{3}$, giving $D = 20$, $E = 118 - 6\sqrt{2} - 12\sqrt{3} - 30\sqrt{6}$,
and $2\beta D = 10 < E < 30 = 2\gamma D$. -/
theorem section_4_example_2_discrete :
    let 𝕋 := TimeScale.int
    let a : ℝ := 0
    let t : ℝ := 3
    let α : ℝ := 1
    let δ : ℝ := 1 / 4
    let K : ℝ → ℝ → ℝ := fun _ s ↦ 1 + s
    let w : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun s ↦ 1 + s
    let g : ℝ → ℝ := fun _ ↦ 1
    let I_wf2 := kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ 2) t
    let I_wg2 := kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ 2) t
    let I_wfg := kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t
    let I_frac1 := kernelDiamondAlphaIntegral 𝕋 α a K
      (fun s ↦ |w s| * |f s| ^ (2 * (1 - δ)) * |g s| ^ (2 * δ)) t
    let I_frac2 := kernelDiamondAlphaIntegral 𝕋 α a K
      (fun s ↦ |w s| * |f s| ^ (2 * δ) * |g s| ^ (2 * (1 - δ))) t
    let D := I_wf2 * I_wg2 - I_wfg ^ 2
    let E := I_wf2 * I_wg2 - I_frac1 * I_frac2
    reverseYoungLowerWeight δ = 1 / 4 ∧
    reverseYoungUpperWeight δ = 3 / 4 ∧
    I_wf2 = 36 ∧
    I_wg2 = 6 ∧
    I_wfg = 14 ∧
    D = 20 ∧
    I_frac1 = 1 + 4 * √2 + 9 * √3 ∧
    I_frac2 = 1 + 2 * √2 + 3 * √3 ∧
    E = 118 - 6 * √2 - 12 * √3 - 30 * √6 ∧
    2 * reverseYoungLowerWeight δ * D = 10 ∧
    2 * reverseYoungUpperWeight δ * D = 30 ∧
    2 * reverseYoungLowerWeight δ * D < E ∧
    E < 2 * reverseYoungUpperWeight δ * D := by
  intro 𝕋 a t α δ K w f g I_wf2 I_wg2 I_wfg I_frac1 I_frac2 D E
  have hβ : reverseYoungLowerWeight δ = 1 / 4 := by
    rw [reverseYoungLowerWeight_def]; dsimp only [δ]; norm_num
  have hγ : reverseYoungUpperWeight δ = 3 / 4 := by
    rw [reverseYoungUpperWeight_def]; dsimp only [δ]; norm_num
  have hico : Finset.Ico (0 : ℤ) 3 = {0, 1, 2} := by decide
  have hsum_int : ∀ h : ℝ → ℝ,
      TimeScale.int.diamondAlphaIntegral 1 0 3 h = h 0 + h 1 + h 2 := by
    intro h
    have h0 : (0 : ℝ) = ((0 : ℤ) : ℝ) := by norm_num
    have h3 : (3 : ℝ) = ((3 : ℤ) : ℝ) := by norm_num
    rw [h0, h3, TimeScale.diamondAlphaIntegral_int_eq, hico]
    simp [add_assoc]
  have hI_wf2 : I_wf2 = 36 := by
    dsimp only [I_wf2]
    rw [kernelDiamondAlphaIntegral_def]
    dsimp only [𝕋, a, t, α, K, w, f]
    rw [hsum_int]
    norm_num
  have hI_wg2 : I_wg2 = 6 := by
    dsimp only [I_wg2]
    rw [kernelDiamondAlphaIntegral_def]
    dsimp only [𝕋, a, t, α, K, w, g]
    rw [hsum_int]
    norm_num
  have hI_wfg : I_wfg = 14 := by
    dsimp only [I_wfg]
    rw [kernelDiamondAlphaIntegral_def]
    dsimp only [𝕋, a, t, α, K, w, f, g]
    rw [hsum_int]
    norm_num
  have hD : D = 20 := by
    dsimp only [D]; rw [hI_wf2, hI_wg2, hI_wfg]; norm_num
  have h2_32 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * √2 := by
    have hexp : (3 / 2 : ℝ) = (1 : ℕ) + 1 / 2 := by norm_num
    rw [hexp, rpow_half_add_nat zero_le_two 1]; norm_num
  have h3_32 : (3 : ℝ) ^ (3 / 2 : ℝ) = 3 * √3 := by
    have hexp : (3 / 2 : ℝ) = (1 : ℕ) + 1 / 2 := by norm_num
    rw [hexp, rpow_half_add_nat (by norm_num) 1]; norm_num
  have hI_frac1 : I_frac1 = 1 + 4 * √2 + 9 * √3 := by
    dsimp only [I_frac1]
    rw [kernelDiamondAlphaIntegral_def]
    dsimp only [𝕋, a, t, α, δ, K, w, f, g]
    rw [hsum_int]
    norm_num
    rw [h2_32, h3_32]
    ring
  have hI_frac2 : I_frac2 = 1 + 2 * √2 + 3 * √3 := by
    dsimp only [I_frac2]
    rw [kernelDiamondAlphaIntegral_def]
    dsimp only [𝕋, a, t, α, δ, K, w, f, g]
    rw [hsum_int]
    norm_num [← sqrt_eq_rpow]
  have hE : E = 118 - 6 * √2 - 12 * √3 - 30 * √6 := by
    dsimp only [E]
    rw [hI_wf2, hI_wg2, hI_frac1, hI_frac2]
    have hsq2 : √2 * √2 = 2 := mul_self_sqrt zero_le_two
    have hsq3 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
    have hsq23 : √2 * √3 = √6 := by
      rw [← sqrt_mul zero_le_two 3]
      norm_num
    calc (36 : ℝ) * 6 - (1 + 4 * √2 + 9 * √3) * (1 + 2 * √2 + 3 * √3)
      _ = 216 - (1 + 6 * √2 + 12 * √3 + 8 * (√2 * √2) + 27 * (√3 * √3) +
            30 * (√2 * √3)) := by ring
      _ = 118 - 6 * √2 - 12 * √3 - 30 * √6 := by rw [hsq2, hsq3, hsq23]; ring
  have h2βD : 2 * reverseYoungLowerWeight δ * D = 10 := by rw [hβ, hD]; norm_num
  have h2γD : 2 * reverseYoungUpperWeight δ * D = 30 := by rw [hγ, hD]; norm_num
  obtain ⟨h2_lo, h2_hi⟩ := sqrt_two_bounds
  obtain ⟨h3_lo, h3_hi⟩ := sqrt_three_bounds
  obtain ⟨h6_lo, h6_hi⟩ := sqrt_six_bounds
  refine ⟨hβ, hγ, hI_wf2, hI_wg2, hI_wfg, hD, hI_frac1, hI_frac2, hE, h2βD, h2γD, ?_, ?_⟩
  · rw [h2βD, hE]; linarith
  · rw [h2γD, hE]; linarith

/-! ### 4. Joint-Satisfiability Witnesses for Main Theorems -/

/-- Joint-satisfiability witness for `theorem_3_4_bounded_kernel_reverse_callebaut` and
`corollary_3_6_kernel_reverse_cauchy_schwarz` on $\mathbb{T} = \mathbb{R}$ with
$w(s) = 1$, $f(s) = 1 + s$, $g(s) = 1$, $K(1, s) = 1 + s$, $m = 1$, $M = 2$, and $\delta = 1/4$. -/
theorem witness_bounded_callebaut_continuous :
    let 𝕋 := TimeScale.real
    let K : ℝ → ℝ → ℝ := fun _ s ↦ 1 + s
    let w : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun s ↦ 1 + s
    let g : ℝ → ℝ := fun _ ↦ 1
    let δ : ℝ := 1 / 4
    kernelDiamondAlphaIntegral 𝕋 1 0 K (fun s ↦ |w s| * |f s| ^ 2) 1 *
      kernelDiamondAlphaIntegral 𝕋 1 0 K (fun s ↦ |w s| * |g s| ^ 2) 1 -
      kernelDiamondAlphaIntegral 𝕋 1 0 K
          (fun s ↦ |w s| * |f s| ^ (2 * (1 - δ)) * |g s| ^ (2 * δ)) 1 *
        kernelDiamondAlphaIntegral 𝕋 1 0 K
          (fun s ↦ |w s| * |f s| ^ (2 * δ) * |g s| ^ (2 * (1 - δ))) 1 ≤
      reverseYoungUpperWeight δ * (2 - 1) ^ 2 *
        (kernelDiamondAlphaIntegral 𝕋 1 0 K (fun s ↦ |w s| * |g s| ^ 2) 1) ^ 2 ∧
    kernelDiamondAlphaIntegral 𝕋 1 0 K (fun s ↦ |w s| * |f s| ^ 2) 1 *
      kernelDiamondAlphaIntegral 𝕋 1 0 K (fun s ↦ |w s| * |g s| ^ 2) 1 -
      (kernelDiamondAlphaIntegral 𝕋 1 0 K (fun s ↦ |w s| * |f s| * |g s|) 1) ^ 2 ≤
      (1 / 2 : ℝ) * (2 - 1) ^ 2 *
        (kernelDiamondAlphaIntegral 𝕋 1 0 K (fun s ↦ |w s| * |g s| ^ 2) 1) ^ 2 := by
  intro 𝕋 K w f g δ
  have ht : (1 : ℝ) ∈ 𝕋.Ioc 0 1 := TimeScale.mem_Ioc.mpr ⟨zero_lt_one, le_rfl, trivial⟩
  have hK_int : 𝕋.DiamondAlphaIntegrableOn 0 1 (fun s ↦ K 1 s) :=
    𝕋.continuousOn_diamondAlphaIntegrableOn trivial trivial
      (continuous_const.add continuous_id).continuousOn
  have hK_nonneg : ∀ s ∈ 𝕋.Icc 0 1, 0 ≤ K 1 s := fun s hs ↦ by
    have h0 : 0 ≤ s := (TimeScale.mem_Icc.mp hs).1
    dsimp only [K]; linarith
  have hquot : ∀ s ∈ 𝕋.Icc 0 1, (1 : ℝ) ≤ |f s| / |g s| ∧ |f s| / |g s| ≤ 2 := fun s hs ↦ by
    obtain ⟨h0, h1, _⟩ := TimeScale.mem_Icc.mp hs
    have hpos : 0 ≤ 1 + s := by linarith
    dsimp only [f, g]
    rw [abs_of_nonneg hpos, abs_of_nonneg zero_le_one, div_one]
    exact ⟨by linarith, by linarith⟩
  exact ⟨theorem_3_4_bounded_kernel_reverse_callebaut (b := 1) (δ := δ) (M := 2)
      (w := w) (f := f) (g := g) ht
      ⟨zero_le_one, le_rfl⟩ ⟨by norm_num, by norm_num⟩ hK_nonneg hK_int continuousOn_const
      (continuous_const.add continuous_id).continuousOn continuousOn_const zero_lt_one hquot,
    corollary_3_6_kernel_reverse_cauchy_schwarz (b := 1) (M := 2)
      (w := w) (f := f) (g := g) ht
      ⟨zero_le_one, le_rfl⟩ hK_nonneg hK_int continuousOn_const
      (continuous_const.add continuous_id).continuousOn continuousOn_const zero_lt_one hquot⟩

/-- Joint-satisfiability witness for `theorem_3_7_kernel_reverse_rogers_holder` on
$\mathbb{T} = \mathbb{R}$ with $p = q = 2$, $w(s) = 1$, $f(s) = 1 + s$, $g(s) = 1$,
and $K(1, s) = 1 + s$. -/
theorem witness_rogers_holder_continuous :
    let 𝕋 := TimeScale.real
    let K : ℝ → ℝ → ℝ := fun _ s ↦ 1 + s
    let w : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun s ↦ 1 + s
    let g : ℝ → ℝ := fun _ ↦ 1
    let A := kernelDiamondAlphaIntegral 𝕋 1 0 K (fun s ↦ |w s| * |f s| ^ (2 : ℝ)) 1
    let B := kernelDiamondAlphaIntegral 𝕋 1 0 K (fun s ↦ |w s| * |g s| ^ (2 : ℝ)) 1
    0 < A ∧ 0 < B ∧
    2 * reverseYoungLowerWeight (1 / 2) *
        (√(A * B) - kernelDiamondAlphaIntegral 𝕋 1 0 K
          (fun s ↦ |w s| * |f s| ^ ((2 : ℝ) / 2) * |g s| ^ ((2 : ℝ) / 2)) 1) *
        A ^ (1 / (2 : ℝ) - 1 / 2) * B ^ (1 / (2 : ℝ) - 1 / 2) ≤
      A ^ (1 / (2 : ℝ)) * B ^ (1 / (2 : ℝ)) -
        kernelDiamondAlphaIntegral 𝕋 1 0 K (fun s ↦ |w s| * |f s| * |g s|) 1 := by
  intro 𝕋 K w f g A B
  obtain ⟨_, _, hIf2, hIg2, _, _, _, _, _, _, _, _, _⟩ := section_4_example_1_continuous
  have hA_eq : A = 15 / 4 := by
    convert hIf2 using 2 with s
    norm_cast
  have hB_eq : B = 3 / 2 := by
    convert hIg2 using 2 with s
    norm_cast
  have hA : 0 < A := by rw [hA_eq]; norm_num
  have hB : 0 < B := by rw [hB_eq]; norm_num
  have ht : (1 : ℝ) ∈ 𝕋.Ioc 0 1 := TimeScale.mem_Ioc.mpr ⟨zero_lt_one, le_rfl, trivial⟩
  have hK_int : 𝕋.DiamondAlphaIntegrableOn 0 1 (fun s ↦ K 1 s) :=
    𝕋.continuousOn_diamondAlphaIntegrableOn trivial trivial
      (continuous_const.add continuous_id).continuousOn
  have hthm := theorem_3_7_kernel_reverse_rogers_holder ht ⟨zero_le_one, le_rfl⟩
    Real.HolderConjugate.two_two (fun s hs ↦ by
      have h0 : 0 ≤ s := (TimeScale.mem_Icc.mp hs).1
      dsimp only [K]; linarith)
    hK_int continuousOn_const (continuous_const.add continuous_id).continuousOn
    continuousOn_const hA hB
  exact ⟨hA, hB, hthm.1⟩

/-- Joint-satisfiability witness for `theorem_3_10_bounded_reverse_rogers_holder` and
`theorem_3_13_kantorovich_reverse_rogers_holder` on $\mathbb{T} = \mathbb{R}$ with
normalized weight $w(s) = 2 / 3$, $f(s) = 1 + s$, $g(s) = 1$, $K(1, s) = 1 + s$,
$p = q = 2$, $m = 1$, $M = 2$, and $n = N = 1$. -/
theorem witness_bounded_and_kantorovich_holder_continuous :
    let 𝕋 := TimeScale.real
    let K : ℝ → ℝ → ℝ := fun _ s ↦ 1 + s
    let w : ℝ → ℝ := fun _ ↦ 2 / 3
    let f : ℝ → ℝ := fun s ↦ 1 + s
    let g : ℝ → ℝ := fun _ ↦ 1
    kernelDiamondAlphaIntegral 𝕋 1 0 K (fun s ↦ |w s|) 1 = 1 ∧
    (0 ≤ (kernelDiamondAlphaIntegral 𝕋 1 0 K (fun s ↦ |w s| * |f s| ^ (2 : ℝ)) 1) ^ (1 / (2 : ℝ)) *
        (kernelDiamondAlphaIntegral 𝕋 1 0 K (fun s ↦ |w s| * |g s| ^ (2 : ℝ)) 1) ^ (1 / (2 : ℝ)) -
        kernelDiamondAlphaIntegral 𝕋 1 0 K (fun s ↦ |w s| * |f s| * |g s|) 1 ∧
      (kernelDiamondAlphaIntegral 𝕋 1 0 K (fun s ↦ |w s| * |f s| ^ (2 : ℝ)) 1) ^ (1 / (2 : ℝ)) *
        (kernelDiamondAlphaIntegral 𝕋 1 0 K (fun s ↦ |w s| * |g s| ^ (2 : ℝ)) 1) ^ (1 / (2 : ℝ)) -
        kernelDiamondAlphaIntegral 𝕋 1 0 K (fun s ↦ |w s| * |f s| * |g s|) 1 ≤
        reverseYoungUpperWeight (1 / (2 : ℝ)) * (boundedHolderGapFactor 2 2 1 2 1 1) ^ 2 *
          ((kernelDiamondAlphaIntegral 𝕋 1 0 K
              (fun s ↦ |w s| * |f s| ^ (2 : ℝ)) 1) ^ (1 / (2 : ℝ)) *
            (kernelDiamondAlphaIntegral 𝕋 1 0 K
              (fun s ↦ |w s| * |g s| ^ (2 : ℝ)) 1) ^ (1 / (2 : ℝ)))) ∧
    (kernelDiamondAlphaIntegral 𝕋 1 0 K (fun s ↦ |w s| * |f s| ^ (2 : ℝ)) 1) ^ (1 / (2 : ℝ)) *
      (kernelDiamondAlphaIntegral 𝕋 1 0 K (fun s ↦ |w s| * |g s| ^ (2 : ℝ)) 1) ^ (1 / (2 : ℝ)) ≤
      kantorovichRatio 4 ^ reverseYoungUpperWeight (1 / (2 : ℝ)) *
        kernelDiamondAlphaIntegral 𝕋 1 0 K (fun s ↦ |w s| * |f s| * |g s|) 1 := by
  intro 𝕋 K w f g
  have hw_norm : kernelDiamondAlphaIntegral 𝕋 1 0 K (fun s ↦ |w s|) 1 = 1 := by
    have hcongr : kernelDiamondAlphaIntegral 𝕋 1 0 K (fun s ↦ |w s|) 1 =
        (2 / 3 : ℝ) * ∫ s in (0 : ℝ)..1, (1 + s) ^ (1 : ℝ) := by
      rw [kernelDiamondAlphaIntegral_def]
      dsimp only [𝕋, K, w]
      rw [TimeScale.diamondAlphaIntegral_real_eq zero_le_one,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have habs : |(2 / 3 : ℝ)| = 2 / 3 := abs_of_nonneg (by norm_num)
      rw [habs, rpow_one]
      ring
    rw [hcongr, integral_one_add_rpow (by norm_num)]
    norm_num
  have ht : (1 : ℝ) ∈ 𝕋.Ioc 0 1 := TimeScale.mem_Ioc.mpr ⟨zero_lt_one, le_rfl, trivial⟩
  have hK_int : 𝕋.DiamondAlphaIntegrableOn 0 1 (fun s ↦ K 1 s) :=
    𝕋.continuousOn_diamondAlphaIntegrableOn trivial trivial
      (continuous_const.add continuous_id).continuousOn
  have hK_nonneg : ∀ s ∈ 𝕋.Icc 0 1, 0 ≤ K 1 s := fun s hs ↦ by
    have h0 : 0 ≤ s := (TimeScale.mem_Icc.mp hs).1
    dsimp only [K]; linarith
  have hf_bnd : ∀ s ∈ 𝕋.Icc 0 1, (1 : ℝ) ≤ |f s| ∧ |f s| ≤ 2 := fun s hs ↦ by
    obtain ⟨h0, h1, _⟩ := TimeScale.mem_Icc.mp hs
    have hpos : 0 ≤ 1 + s := by linarith
    dsimp only [f]; rw [abs_of_nonneg hpos]
    exact ⟨by linarith, by linarith⟩
  have hg_bnd : ∀ s ∈ 𝕋.Icc 0 1, (1 : ℝ) ≤ |g s| ∧ |g s| ≤ 1 := fun _ _ ↦ by
    dsimp only [g]; rw [abs_of_nonneg zero_le_one]; exact ⟨le_rfl, le_rfl⟩
  have hthm_bnd := theorem_3_10_bounded_reverse_rogers_holder (w := w) (f := f) (g := g)
    ht ⟨zero_le_one, le_rfl⟩ Real.HolderConjugate.two_two hK_nonneg hK_int
    continuousOn_const (continuous_const.add continuous_id).continuousOn continuousOn_const
    hw_norm zero_lt_one zero_lt_one hf_bnd hg_bnd
  have hthm_kant := theorem_3_13_kantorovich_reverse_rogers_holder (w := w) (f := f) (g := g)
    ht ⟨zero_le_one, le_rfl⟩ Real.HolderConjugate.two_two hK_nonneg hK_int
    continuousOn_const (continuous_const.add continuous_id).continuousOn continuousOn_const
    hw_norm zero_lt_one zero_lt_one hf_bnd hg_bnd
  have hL : ((2 / 1 : ℝ) ^ (2 : ℝ)) * ((1 / 1 : ℝ) ^ (2 : ℝ)) = 4 := by norm_num
  rw [hL] at hthm_kant
  exact ⟨hw_norm, hthm_bnd, hthm_kant⟩

end Papers.arxiv_2607_22670
