module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Lopez, Hector Carmenate, Jyrko
   Correa-Morris, "A Generalized Transform Framework for a Nonlinear Model of Cancer Dynamics",
   arXiv:2606.18291, https://arxiv.org/abs/2606.18291. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18291.GeneralizedLaplace
public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Logistic-Allee Fractional Cancer Model and the GLAP Method

Formalizes the Generalized Laplace Adomian Decomposition (GLAP) method applied to the fractional
logistic-Allee tumor growth model with generalized local derivative $G_T^\alpha$ of order
$\alpha \in (0, 1]$.

## Source correspondence

Corresponds to Section 3 of Lopez, Carmenate, and Correa-Morris,
*A Generalized Transform Framework for a Nonlinear Model of Cancer Dynamics*, `arXiv:2606.18291`:
* Model & reformulation (`\eqref{fequat}`–`\eqref{eq2}`, `main.tex` lines 283–350): `alleeK1`–
  `alleeK4`, `alleeRhs`, `alleePolyRhs`, `div_add_eq_one_sub_div`, `sq_div_add_eq`,
  `alleeRhs_eq_alleePolyRhs`, `hasGenDerivWithinAt_alleeRhs_iff`.
* Transformed ODE (`\eqref{l1}`, `main.tex` lines 355–408): `genLaplace_allee_linear_eq`,
  `genLaplace_allee_eq`, `genLaplace_allee_eq_of_alleeRhs`.
* Adomian polynomials & matching (`\eqref{r1}`–`\eqref{l2}`, `main.tex` lines 409–506):
  `adomianQuad`, `adomianInv`, `hasSum_adomianQuad`, `cauchyProd_adomianInv`,
  `eq_adomianInv_of_cauchyProd`, `hasSum_genLaplace_adomian_eq`.
* Inverse (`\label{invL}`, `main.tex` lines 536–576): `genBromwichInv`, `genBromwichInvℂ`,
  `genBromwichInv_eq`, `eqOn_comp_genTimeScale_of_genLaplace_eq_laplaceTransform`.
* Explicit components `N₀`, `A₀`, `B₀`, `N₁`, `S₁` (`\eqref{N1}`, `main.tex` lines 507–687):
  `glapH1`–`glapH3`, `alleeN0Var`–`alleeS1Var`, `glapN0`–`glapS1`, `genLaplace_glapN0`,
  `integral_conv_glapB0`, `integral_conv_glapA0`, `glapN1_eq_conv`,
  `hasGenDerivWithinAt_glapN1`, `genLaplace_glapN1_of_hasGenLaplace`, `genLaplace_glapN1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18291

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### 1. Model Coefficients and Algebraic Reformulation -/

section ModelReformulation

/-- Coefficient `k₁ = a * (1 + (c + d) / b)` in the reformulated logistic-Allee ODE. -/
noncomputable def alleeK1 (a b c d : ℝ) : ℝ := a * (1 + (c + d) / b)
/-- Equational rewrite lemma for `alleeK1`. -/
@[grind =] theorem alleeK1_apply (a b c d : ℝ) : alleeK1 a b c d = a * (1 + (c + d) / b) := by rfl
/-- Positivity of `alleeK1` under positive model parameters. -/
theorem alleeK1_pos {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < alleeK1 a b c d := by rw [alleeK1_apply]; positivity

/-- Coefficient `k₂ = a * d * (c + d) * (1 + d / b)` in the reformulated logistic-Allee ODE. -/
noncomputable def alleeK2 (a b c d : ℝ) : ℝ := a * d * (c + d) * (1 + d / b)
/-- Equational rewrite lemma for `alleeK2`. -/
@[grind =] theorem alleeK2_apply (a b c d : ℝ) :
    alleeK2 a b c d = a * d * (c + d) * (1 + d / b) := by rfl
/-- Positivity of `alleeK2` under positive model parameters. -/
theorem alleeK2_pos {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < alleeK2 a b c d := by rw [alleeK2_apply]; positivity

/-- Coefficient `k₃ = a / b` in the reformulated logistic-Allee ODE. -/
noncomputable def alleeK3 (a b : ℝ) : ℝ := a / b
/-- Equational rewrite lemma for `alleeK3`. -/
@[grind =] theorem alleeK3_apply (a b : ℝ) : alleeK3 a b = a / b := by rfl
/-- Positivity of `alleeK3` under positive `a` and `b`. -/
theorem alleeK3_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < alleeK3 a b := by
  rw [alleeK3_apply]; positivity

/-- Coefficient `k₄ = a * (c + d) * (1 + d / b)` in the reformulated logistic-Allee ODE. -/
noncomputable def alleeK4 (a b c d : ℝ) : ℝ := a * (c + d) * (1 + d / b)
/-- Equational rewrite lemma for `alleeK4`. -/
@[grind =] theorem alleeK4_apply (a b c d : ℝ) :
    alleeK4 a b c d = a * (c + d) * (1 + d / b) := by rfl
/-- Positivity of `alleeK4` under positive model parameters. -/
theorem alleeK4_pos {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < alleeK4 a b c d := by rw [alleeK4_apply]; positivity

/-- Algebraic relation `k₂ = d * k₄`. -/
theorem alleeK2_eq_mul_alleeK4 (a b c d : ℝ) : alleeK2 a b c d = d * alleeK4 a b c d := by
  rw [alleeK2_apply, alleeK4_apply]; ring

/-- Factored right-hand side `a * N * (1 - N / b) * (1 - (c + d) / (N + d))`. -/
noncomputable def alleeRhs (a b c d N : ℝ) : ℝ := a * N * (1 - N / b) * (1 - (c + d) / (N + d))
/-- Equational rewrite lemma for `alleeRhs`. -/
@[grind =] theorem alleeRhs_apply (a b c d N : ℝ) :
    alleeRhs a b c d N = a * N * (1 - N / b) * (1 - (c + d) / (N + d)) := by rfl

/-- Expanded right-hand side `k₁ * N + k₂ * (N + d)⁻¹ - k₃ * N ^ 2 - k₄`. -/
noncomputable def alleePolyRhs (a b c d N : ℝ) : ℝ :=
  alleeK1 a b c d * N + alleeK2 a b c d * (N + d)⁻¹ - alleeK3 a b * N ^ 2 - alleeK4 a b c d
/-- Equational rewrite lemma for `alleePolyRhs`. -/
@[grind =] theorem alleePolyRhs_apply (a b c d N : ℝ) :
    alleePolyRhs a b c d N = alleeK1 a b c d * N + alleeK2 a b c d * (N + d)⁻¹ -
      alleeK3 a b * N ^ 2 - alleeK4 a b c d := by rfl

/-- Rational splitting identity `N / (N + d) = 1 - d / (N + d)` for `N + d ≠ 0`. -/
theorem div_add_eq_one_sub_div {N d : ℝ} (hNd : N + d ≠ 0) :
    N / (N + d) = 1 - d / (N + d) := by field_simp [hNd]; ring

/-- Rational splitting identity `N ^ 2 / (N + d) = N - d + d ^ 2 / (N + d)` for `N + d ≠ 0`. -/
theorem sq_div_add_eq {N d : ℝ} (hNd : N + d ≠ 0) :
    N ^ 2 / (N + d) = N - d + d ^ 2 / (N + d) := by field_simp [hNd]; ring

/-- Equivalence of factored and reformulated logistic-Allee RHS for `b ≠ 0`, `N + d ≠ 0`. -/
theorem alleeRhs_eq_alleePolyRhs {a b c d N : ℝ} (hb : b ≠ 0) (hNd : N + d ≠ 0) :
    alleeRhs a b c d N = alleePolyRhs a b c d N := by
  rw [alleeRhs_apply, alleePolyRhs_apply, alleeK1_apply, alleeK2_apply, alleeK3_apply,
    alleeK4_apply, show a * N * (1 - N / b) * (1 - (c + d) / (N + d)) = a * N - (a / b) * N ^ 2 -
      a * (c + d) * (N / (N + d)) + (a / b) * (c + d) * (N ^ 2 / (N + d)) by
        (field_simp [hb, hNd]; ring), div_add_eq_one_sub_div hNd, sq_div_add_eq hNd]
  field_simp [hb, hNd]; ring

/-- Pointwise equivalence between the factored and reformulated logistic-Allee ODEs. -/
theorem hasGenDerivWithinAt_alleeRhs_iff {T : ℝ → ℝ → ℝ} {α a b c d : ℝ} {N : ℝ → ℝ}
    {I : Set ℝ} {t : ℝ} (hb : b ≠ 0) (hNd : N t + d ≠ 0) :
    HasGenDerivWithinAt T α N (alleeRhs a b c d (N t)) I t ↔
      HasGenDerivWithinAt T α N (alleePolyRhs a b c d (N t)) I t := by
  rw [alleeRhs_eq_alleePolyRhs hb hNd]

/-- On `t > 0`, generalized derivatives within `[0, ∞)` and `(0, ∞)` agree. -/
theorem hasGenDerivWithinAt_Ici_iff_Ioi {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → ℝ} {v t : ℝ}
    (ht : 0 < t) :
    HasGenDerivWithinAt T α f v (Ici 0) t ↔ HasGenDerivWithinAt T α f v (Ioi 0) t := by
  rw [hasGenDerivWithinAt_iff, hasGenDerivWithinAt_iff,
    genDerivFilter_of_not_boundary (fun h ↦ by linarith [h.2 (mem_Ici.mpr le_rfl)])
      (fun h ↦ by linarith [h.2 (mem_Ici.mpr (by linarith : (0 : ℝ) ≤ t + 1))]),
    genDerivFilter_of_not_boundary (fun h ↦ by linarith [h.2 (mem_Ioi.mpr (half_pos ht))])
      (fun h ↦ by linarith [h.2 (mem_Ioi.mpr (by linarith : (0 : ℝ) < t + 1))])]

end ModelReformulation

/-! ### 2. Transformed ODE in the Generalized Laplace Domain -/

section LaplaceODE

/-- Generalized Laplace integrability of `G_T^α N` for solutions of the reformulated ODE. -/
theorem IsGenLaplaceKernel.hasGenLaplace_genDerivWithin_of_alleePolyODE
    {T : ℝ → ℝ → ℝ} {α a b c d : ℝ} {N : ℝ → ℝ} {s : ℂ} (hK : IsGenLaplaceKernel T α)
    (hode : ∀ t ∈ Ioi (0 : ℝ), HasGenDerivWithinAt T α N (alleePolyRhs a b c d (N t)) (Ici 0) t)
    (hN_lap : HasGenLaplace T α N s) (hInv_lap : HasGenLaplace T α (fun t ↦ (N t + d)⁻¹) s)
    (hSq_lap : HasGenLaplace T α (fun t ↦ N t ^ 2) s) (hs : 0 < s.re) :
    HasGenLaplace T α (genDerivWithin T α N (Ici 0)) s := by
  have hcomb := hasGenLaplace_linear_comb (c := 1) (k := 1)
    (hasGenLaplace_linear_comb (c := alleeK1 a b c d) (k := alleeK2 a b c d) hN_lap hInv_lap)
    (hasGenLaplace_linear_comb (c := -alleeK3 a b) (k := -alleeK4 a b c d)
      hSq_lap (hK.hasGenLaplace_const_one hs))
  rw [hasGenLaplace_iff] at hcomb ⊢; exact hcomb.congr_fun (fun t ht ↦ by
    rw [(hode t ht).genDerivWithin, alleePolyRhs_apply]; push_cast; ring) measurableSet_Ioi

/-- Linear generalized-Laplace identity `(s - k₁) * L_T^α[N](s) - η = k₂ * L_T^α[(N+d)⁻¹](s) -
k₃ * L_T^α[N²](s) - k₄ / s` for a locally absolutely continuous solution `N` with `N(0) = η`. -/
theorem IsGenLaplaceKernel.genLaplace_allee_linear_eq
    {T : ℝ → ℝ → ℝ} {α a b c d η : ℝ} {N : ℝ → ℝ} {s : ℂ}
    (hK : IsGenLaplaceKernel T α) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hN_ac : LocallyAbsolutelyContinuousOn N (Ici 0)) (hN0 : N 0 = η)
    (hode : ∀ t ∈ Ioi (0 : ℝ), HasGenDerivWithinAt T α N (alleePolyRhs a b c d (N t)) (Ici 0) t)
    (hN_lap : HasGenLaplace T α N s) (hInv_lap : HasGenLaplace T α (fun t ↦ (N t + d)⁻¹) s)
    (hSq_lap : HasGenLaplace T α (fun t ↦ N t ^ 2) s) (hs : 0 < s.re) :
    (s - (alleeK1 a b c d : ℂ)) * genLaplace T α N s - (η : ℂ) =
      (alleeK2 a b c d : ℂ) * genLaplace T α (fun t ↦ (N t + d)⁻¹) s -
        (alleeK3 a b : ℂ) * genLaplace T α (fun t ↦ N t ^ 2) s - (alleeK4 a b c d : ℂ) / s := by
  have hderiv := hK.genLaplace_genDerivWithin hα0 hα1 hN_ac hN_lap
    (hK.hasGenLaplace_genDerivWithin_of_alleePolyODE hode hN_lap hInv_lap hSq_lap hs)
  have h1 := hK.hasGenLaplace_const_one hs
  have h12 := hasGenLaplace_linear_comb (c := alleeK1 a b c d) (k := alleeK2 a b c d)
    hN_lap hInv_lap
  have h34 := hasGenLaplace_linear_comb (c := alleeK3 a b) (k := alleeK4 a b c d) hSq_lap h1
  rw [hN0, show genLaplace T α (genDerivWithin T α N (Ici 0)) s = genLaplace T α (fun t ↦
      1 * (alleeK1 a b c d * N t + alleeK2 a b c d * (N t + d)⁻¹) +
      (-1) * (alleeK3 a b * N t ^ 2 + alleeK4 a b c d * (1 : ℝ))) s by
    simp only [genLaplace_apply]; exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [(hode t ht).genDerivWithin, alleePolyRhs_apply]; push_cast; ring,
    genLaplace_linear_comb h12 h34, genLaplace_linear_comb hN_lap hInv_lap,
    genLaplace_linear_comb hSq_lap h1, hK.genLaplace_const_one hs] at hderiv
  push_cast at hderiv; linear_combination -hderiv

/-- Transformed generalized-Laplace algebraic equation for `Re(s) > 0` and `s ≠ k₁`. -/
theorem IsGenLaplaceKernel.genLaplace_allee_eq
    {T : ℝ → ℝ → ℝ} {α a b c d η : ℝ} {N : ℝ → ℝ} {s : ℂ}
    (hK : IsGenLaplaceKernel T α) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hN_ac : LocallyAbsolutelyContinuousOn N (Ici 0)) (hN0 : N 0 = η)
    (hode : ∀ t ∈ Ioi (0 : ℝ), HasGenDerivWithinAt T α N (alleePolyRhs a b c d (N t)) (Ici 0) t)
    (hN_lap : HasGenLaplace T α N s) (hInv_lap : HasGenLaplace T α (fun t ↦ (N t + d)⁻¹) s)
    (hSq_lap : HasGenLaplace T α (fun t ↦ N t ^ 2) s)
    (hs : 0 < s.re) (hs_ne : s ≠ (alleeK1 a b c d : ℂ)) :
    genLaplace T α N s = (η : ℂ) / (s - (alleeK1 a b c d : ℂ)) -
        (alleeK4 a b c d : ℂ) / (s * (s - (alleeK1 a b c d : ℂ))) +
        ((alleeK2 a b c d : ℂ) / (s - (alleeK1 a b c d : ℂ))) *
          genLaplace T α (fun t ↦ (N t + d)⁻¹) s -
        ((alleeK3 a b : ℂ) / (s - (alleeK1 a b c d : ℂ))) *
          genLaplace T α (fun t ↦ N t ^ 2) s := by
  have hlin := hK.genLaplace_allee_linear_eq hα0 hα1 hN_ac hN0 hode hN_lap hInv_lap hSq_lap hs
  have hsk1 := sub_ne_zero.mpr hs_ne; apply mul_left_cancel₀ hsk1
  field_simp [show s ≠ 0 from fun h ↦ by simp [h] at hs, hsk1] at hlin ⊢
  linear_combination hlin

/-- Transformed generalized-Laplace equation directly from the factored fractional ODE. -/
theorem IsGenLaplaceKernel.genLaplace_allee_eq_of_alleeRhs
    {T : ℝ → ℝ → ℝ} {α a b c d η : ℝ} {N : ℝ → ℝ} {s : ℂ}
    (hK : IsGenLaplaceKernel T α) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hb : b ≠ 0) (hNd : ∀ t ∈ Ioi (0 : ℝ), N t + d ≠ 0)
    (hN_ac : LocallyAbsolutelyContinuousOn N (Ici 0)) (hN0 : N 0 = η)
    (hode : ∀ t ∈ Ioi (0 : ℝ), HasGenDerivWithinAt T α N (alleeRhs a b c d (N t)) (Ici 0) t)
    (hN_lap : HasGenLaplace T α N s) (hInv_lap : HasGenLaplace T α (fun t ↦ (N t + d)⁻¹) s)
    (hSq_lap : HasGenLaplace T α (fun t ↦ N t ^ 2) s)
    (hs : 0 < s.re) (hs_ne : s ≠ (alleeK1 a b c d : ℂ)) :
    genLaplace T α N s = (η : ℂ) / (s - (alleeK1 a b c d : ℂ)) -
        (alleeK4 a b c d : ℂ) / (s * (s - (alleeK1 a b c d : ℂ))) +
        ((alleeK2 a b c d : ℂ) / (s - (alleeK1 a b c d : ℂ))) *
          genLaplace T α (fun t ↦ (N t + d)⁻¹) s -
        ((alleeK3 a b : ℂ) / (s - (alleeK1 a b c d : ℂ))) * genLaplace T α (fun t ↦ N t ^ 2) s :=
  hK.genLaplace_allee_eq hα0 hα1 hN_ac hN0 (fun t ht ↦ (hasGenDerivWithinAt_alleeRhs_iff
    hb (hNd t ht)).mp (hode t ht)) hN_lap hInv_lap hSq_lap hs hs_ne

end LaplaceODE

/-! ### 3. Adomian Polynomials and Cauchy-Product Identities -/

section AdomianPolynomials

/-- `n`-th Adomian polynomial `B_n = ∑_{k=0}^n N_k * N_{n-k}` for `N ^ 2`. -/
def adomianQuad (N : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n + 1), N k * N (n - k)
/-- Definitional unfolding lemma for `adomianQuad`. -/
theorem adomianQuad_def (N : ℕ → ℝ) :
    adomianQuad N = fun n ↦ ∑ k ∈ Finset.range (n + 1), N k * N (n - k) := by rfl
/-- Equational rewrite lemma for `adomianQuad`. -/
@[grind =] theorem adomianQuad_apply (N : ℕ → ℝ) (n : ℕ) :
    adomianQuad N n = ∑ k ∈ Finset.range (n + 1), N k * N (n - k) := by rfl
/-- Zeroth quadratic Adomian polynomial `B_0 = N_0 * N_0`. -/
@[simp] theorem adomianQuad_zero (N : ℕ → ℝ) :
    adomianQuad N 0 = N 0 * N 0 := by simp [adomianQuad_apply]
/-- Antidiagonal-sum representation of `adomianQuad`. -/
theorem adomianQuad_eq_sum_antidiagonal (N : ℕ → ℝ) (n : ℕ) :
    adomianQuad N n = ∑ p ∈ Finset.antidiagonal n, N p.1 * N p.2 := by
  rw [adomianQuad_apply, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ N i * N j)]

/-- Cauchy-product series theorem for `adomianQuad`. -/
theorem hasSum_adomianQuad {N : ℕ → ℝ} {u : ℝ} (hNu : HasSum N u)
    (hNabs : Summable (fun n ↦ |N n|)) : HasSum (adomianQuad N) (u ^ 2) := by
  have hnorm : Summable (fun n ↦ ‖N n‖) := by simpa [Real.norm_eq_abs] using hNabs
  have hcp := hasSum_sum_range_mul_of_summable_norm hnorm hnorm
  rw [hNu.tsum_eq, ← sq] at hcp; rw [adomianQuad_def]; convert hcp

/-- Recursive Adomian polynomials `A_n` for `(N + d)⁻¹`. -/
noncomputable def adomianInv (d : ℝ) (N : ℕ → ℝ) : ℕ → ℝ
  | 0 => (N 0 + d)⁻¹
  | n + 1 => -(N 0 + d)⁻¹ * ∑ k : Fin (n + 1), N (k.1 + 1) * adomianInv d N (n - k.1)
decreasing_by exact Nat.lt_succ_of_le (Nat.sub_le n k.1)

/-- Zeroth rational Adomian polynomial `A_0 = (N_0 + d)⁻¹`. -/
@[simp] theorem adomianInv_zero (d : ℝ) (N : ℕ → ℝ) :
    adomianInv d N 0 = (N 0 + d)⁻¹ := by simp [adomianInv]

/-- Range-sum recurrence for `adomianInv` at `n + 1`. -/
theorem adomianInv_succ_range (d : ℝ) (N : ℕ → ℝ) (n : ℕ) : adomianInv d N (n + 1) =
    -(N 0 + d)⁻¹ * ∑ k ∈ Finset.range (n + 1), N (k + 1) * adomianInv d N (n - k) := by
  rw [adomianInv, Fin.sum_univ_eq_sum_range (fun k ↦ N (k + 1) * adomianInv d N (n - k)) (n + 1)]

/-- Recurrence formula `A_{n+1} = -(N_0 + d)⁻¹ * ∑ k ∈ Icc 1 (n+1), N_k * A_{n+1-k}`. -/
theorem adomianInv_succ (d : ℝ) (N : ℕ → ℝ) (n : ℕ) : adomianInv d N (n + 1) =
    -(N 0 + d)⁻¹ * ∑ k ∈ Finset.Icc 1 (n + 1), N k * adomianInv d N (n + 1 - k) := by
  rw [adomianInv_succ_range, ← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
    Finset.sum_Ico_eq_sum_range, show n + 1 + 1 - 1 = n + 1 by omega]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k, Nat.add_sub_add_right]

/-- Coefficientwise Cauchy-product identity at index `0`. -/
theorem cauchyProd_adomianInv_zero {d : ℝ} {N : ℕ → ℝ} (h0 : N 0 + d ≠ 0) :
    (d + N 0) * adomianInv d N 0 = 1 := by
  rw [adomianInv_zero, add_comm d (N 0), mul_inv_cancel₀ h0]

/-- Coefficientwise Cauchy-product identity at index `n + 1`. -/
theorem cauchyProd_adomianInv_succ {d : ℝ} {N : ℕ → ℝ} (h0 : N 0 + d ≠ 0) (n : ℕ) :
    d * adomianInv d N (n + 1) +
      ∑ k ∈ Finset.range (n + 2), N k * adomianInv d N (n + 1 - k) = 0 := by
  rw [Finset.sum_range_succ']; simp only [Nat.sub_zero, Nat.add_sub_add_right]
  rw [adomianInv_succ_range d N n]; field_simp [h0]; ring

/-- Coefficientwise Cauchy-product identity for all `n ≥ 1`. -/
theorem cauchyProd_adomianInv_of_pos {d : ℝ} {N : ℕ → ℝ} (h0 : N 0 + d ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) :
    d * adomianInv d N n + ∑ k ∈ Finset.range (n + 1), N k * adomianInv d N (n - k) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact cauchyProd_adomianInv_succ h0 m

/-- Series Cauchy-product identity `(d + u) * (∑' n, adomianInv d N n) = 1`. -/
theorem cauchyProd_adomianInv {d u : ℝ} {N : ℕ → ℝ} (h0 : N 0 + d ≠ 0)
    (hNu : HasSum N u) (hNabs : Summable (fun n ↦ |N n|))
    (hAabs : Summable (fun n ↦ |adomianInv d N n|)) :
    (d + u) * (∑' n : ℕ, adomianInv d N n) = 1 := by
  have hAnorm : Summable (fun n ↦ ‖adomianInv d N n‖) := by simpa [Real.norm_eq_abs] using hAabs
  have hcp : HasSum (fun n ↦ ∑ k ∈ Finset.range (n + 1), N k * adomianInv d N (n - k))
      (u * ∑' n : ℕ, adomianInv d N n) := hNu.tsum_eq ▸
    hasSum_sum_range_mul_of_summable_norm (by simpa [Real.norm_eq_abs] using hNabs) hAnorm
  have htsum : (∑' n : ℕ, (d * adomianInv d N n + ∑ k ∈ Finset.range (n + 1),
      N k * adomianInv d N (n - k))) = (d + N 0) * adomianInv d N 0 := by
    rw [tsum_eq_single 0 fun n hn ↦ cauchyProd_adomianInv_of_pos h0 (Nat.pos_of_ne_zero hn)]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]; ring
  have heq := ((hAnorm.of_norm.hasSum.mul_left d).add hcp).tsum_eq
  rw [htsum, cauchyProd_adomianInv_zero h0] at heq; linarith

/-- Uniqueness of the recursive rational Adomian polynomials from the Cauchy-product equations. -/
theorem eq_adomianInv_of_cauchyProd {d : ℝ} {N A : ℕ → ℝ} (h0 : (d + N 0) * A 0 = 1)
    (hsucc : ∀ n : ℕ, 1 ≤ n → d * A n + ∑ k ∈ Finset.range (n + 1), N k * A (n - k) = 0) :
    ∀ n : ℕ, A n = adomianInv d N n := by
  have hNd : N 0 + d ≠ 0 := fun hz ↦ by rw [add_comm, hz, zero_mul] at h0; norm_num at h0
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [adomianInv_zero]; exact eq_inv_of_mul_eq_one_right (by rwa [add_comm])
    · have hm := hsucc (m + 1) (Nat.succ_pos m)
      rw [Finset.sum_range_succ'] at hm; simp only [Nat.sub_zero, Nat.add_sub_add_right] at hm
      rw [Finset.sum_congr rfl fun k _ ↦
        congrArg (N (k + 1) * ·) (ih (m - k) (Nat.lt_succ_of_le (Nat.sub_le m k)))] at hm
      rw [adomianInv_succ_range]; field_simp [hNd]; linarith

/-- Series term-matching identity for the GLAP Adomian recursion. -/
theorem hasSum_genLaplace_adomian_eq {T : ℝ → ℝ → ℝ} {α a b c d η : ℝ}
    {N : ℝ → ℝ} {Nseq Aseq Bseq : ℕ → ℝ → ℝ} {s : ℂ}
    (hN_sum : HasSum (fun n ↦ genLaplace T α (Nseq n) s) (genLaplace T α N s))
    (hA_sum : HasSum (fun n ↦ genLaplace T α (Aseq n) s)
      (genLaplace T α (fun t ↦ (N t + d)⁻¹) s))
    (hB_sum : HasSum (fun n ↦ genLaplace T α (Bseq n) s) (genLaplace T α (fun t ↦ N t ^ 2) s))
    (h0 : genLaplace T α (Nseq 0) s = (η : ℂ) / (s - (alleeK1 a b c d : ℂ)) -
      (alleeK4 a b c d : ℂ) / (s * (s - (alleeK1 a b c d : ℂ))))
    (hstep : ∀ n : ℕ, genLaplace T α (Nseq (n + 1)) s =
      ((alleeK2 a b c d : ℂ) / (s - (alleeK1 a b c d : ℂ))) * genLaplace T α (Aseq n) s -
        ((alleeK3 a b : ℂ) / (s - (alleeK1 a b c d : ℂ))) * genLaplace T α (Bseq n) s) :
    genLaplace T α N s = (η : ℂ) / (s - (alleeK1 a b c d : ℂ)) -
        (alleeK4 a b c d : ℂ) / (s * (s - (alleeK1 a b c d : ℂ))) +
        ((alleeK2 a b c d : ℂ) / (s - (alleeK1 a b c d : ℂ))) *
          genLaplace T α (fun t ↦ (N t + d)⁻¹) s -
        ((alleeK3 a b : ℂ) / (s - (alleeK1 a b c d : ℂ))) *
          genLaplace T α (fun t ↦ N t ^ 2) s := by
  have hshift := (hasSum_nat_add_iff' (f := fun n ↦ genLaplace T α (Nseq n) s) 1).mpr hN_sum
  simp only [Finset.sum_range_one] at hshift
  have hcomb := HasSum.sub (hA_sum.mul_left ((alleeK2 a b c d : ℂ) / (s - (alleeK1 a b c d : ℂ))))
    (hB_sum.mul_left ((alleeK3 a b : ℂ) / (s - (alleeK1 a b c d : ℂ))))
  simp_rw [← hstep] at hcomb
  have heq := hshift.unique hcomb; rw [h0] at heq; linear_combination heq

end AdomianPolynomials

/-! ### 4. Generalized Bromwich Inversion and Corollary `invL` -/

section InverseTransform

private lemma integrableOn_cexp_of_exp_neg_mul {σ : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn (fun r : ℝ ↦ Real.exp (-σ * r) * f r) (Ioi 0)) :
    IntegrableOn (fun r : ℝ ↦ Complex.exp (-(σ : ℂ) * (r : ℂ)) * (f r : ℂ)) (Ioi 0) :=
  (Complex.ofRealCLM.integrableOn_comp hf).congr_fun
    (fun r _ ↦ by simp [Complex.ofReal_exp]) measurableSet_Ioi

/-- Real-valued generalized Bromwich inverse transform along `Re(z) = σ`. -/
noncomputable def genBromwichInv (T : ℝ → ℝ → ℝ) (α σ : ℝ) (F : ℂ → ℂ) (t : ℝ) : ℝ :=
  bromwichHalfPlaneReal σ F (genTimeScale T α t)
/-- Definitional unfolding lemma for `genBromwichInv`. -/
theorem genBromwichInv_def (T : ℝ → ℝ → ℝ) (α σ : ℝ) (F : ℂ → ℂ) :
    genBromwichInv T α σ F = fun t ↦ bromwichHalfPlaneReal σ F (genTimeScale T α t) := by rfl
/-- Equational rewrite lemma for `genBromwichInv`. -/
@[grind =] theorem genBromwichInv_apply (T : ℝ → ℝ → ℝ) (α σ : ℝ) (F : ℂ → ℂ) (t : ℝ) :
    genBromwichInv T α σ F t = bromwichHalfPlaneReal σ F (genTimeScale T α t) := by rfl
/-- At `t = 0`, `genBromwichInv` vanishes under half-plane decay. -/
theorem genBromwichInv_zero {T : ℝ → ℝ → ℝ} {α σ₀ σ : ℝ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ 0 F) (hσ : σ₀ < σ) : genBromwichInv T α σ F 0 = 0 := by
  rw [genBromwichInv_apply, genTimeScale_zero]
  exact bromwichHalfPlaneReal_eq_zero_of_nonpos hF hσ le_rfl

/-- Complex-valued generalized Bromwich inverse transform along `Re(z) = σ`. -/
noncomputable def genBromwichInvℂ (T : ℝ → ℝ → ℝ) (α σ : ℝ) (F : ℂ → ℂ) (t : ℝ) : ℂ :=
  bromwichHalfPlane σ F (genTimeScale T α t)
/-- Definitional unfolding lemma for `genBromwichInvℂ`. -/
theorem genBromwichInvℂ_def (T : ℝ → ℝ → ℝ) (α σ : ℝ) (F : ℂ → ℂ) :
    genBromwichInvℂ T α σ F = fun t ↦ bromwichHalfPlane σ F (genTimeScale T α t) := by rfl
/-- Equational rewrite lemma for `genBromwichInvℂ`. -/
@[grind =] theorem genBromwichInvℂ_apply (T : ℝ → ℝ → ℝ) (α σ : ℝ) (F : ℂ → ℂ) (t : ℝ) :
    genBromwichInvℂ T α σ F t = bromwichHalfPlane σ F (genTimeScale T α t) := by rfl
/-- At `t = 0`, `genBromwichInvℂ` vanishes under half-plane decay. -/
theorem genBromwichInvℂ_zero {T : ℝ → ℝ → ℝ} {α σ₀ σ : ℝ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ 0 F) (hσ : σ₀ < σ) : genBromwichInvℂ T α σ F 0 = 0 := by
  rw [genBromwichInvℂ_apply, genTimeScale_zero, bromwichHalfPlane_eq_zero_of_nonpos hF hσ le_rfl]

/-- `genBromwichInv` is the real part of `genBromwichInvℂ`. -/
theorem genBromwichInv_eq_re (T : ℝ → ℝ → ℝ) (α σ : ℝ) (F : ℂ → ℂ) (t : ℝ) :
    genBromwichInv T α σ F t = (genBromwichInvℂ T α σ F t).re := by
  rw [genBromwichInv_apply, genBromwichInvℂ_apply, bromwichHalfPlaneReal_def]

/-- Under Schwarz conjugate symmetry, `genBromwichInvℂ` coincides with `genBromwichInv`. -/
theorem ofReal_genBromwichInv_eq {T : ℝ → ℝ → ℝ} {α σ₀ σ : ℝ} {F : ℂ → ℂ}
    (hσ : σ₀ < σ) (hconj : ∀ z : ℂ, σ₀ < z.re → F (star z) = star (F z)) (t : ℝ) :
    ((genBromwichInv T α σ F t : ℝ) : ℂ) = genBromwichInvℂ T α σ F t := by
  rw [genBromwichInv_apply, genBromwichInvℂ_apply, ofReal_bromwichHalfPlaneReal_eq hσ hconj]

/-- Continuity of `genBromwichInv` on `[0, ∞)` under half-plane decay. -/
theorem IsGenLaplaceKernel.continuousOn_genBromwichInv {T : ℝ → ℝ → ℝ} {α σ₀ σ : ℝ}
    {F : ℂ → ℂ} (hK : IsGenLaplaceKernel T α) (hF : HasHalfPlaneDecay σ₀ 0 F) (hσ : σ₀ < σ) :
    ContinuousOn (genBromwichInv T α σ F) (Ici 0) := by
  rw [genBromwichInv_def]
  exact (continuous_bromwichHalfPlaneReal hF hσ).comp_continuousOn hK.continuousOn_genTimeScale

/-- Real forward generalized Laplace transform of `genBromwichInv`. -/
theorem IsGenLaplaceKernel.genLaplaceReal_genBromwichInv {T : ℝ → ℝ → ℝ} {α σ₀ σ r : ℝ}
    {F : ℂ → ℂ} (hK : IsGenLaplaceKernel T α) (hF : HasHalfPlaneDecay σ₀ 0 F)
    (hσ : σ₀ < σ) (hr : σ₀ < r) : HasGenLaplaceReal T α (genBromwichInv T α σ F) r ∧
      genLaplaceReal T α (genBromwichInv T α σ F) r = (F r).re := by
  have hcomp := hK.genLaplace_comp_genTimeScale
    (integrableOn_cexp_of_exp_neg_mul (integrableOn_exp_neg_mul_bromwichHalfPlaneReal hF hσ hr))
  rw [← genBromwichInv_def] at hcomp; refine ⟨hasGenLaplace_ofReal_iff.mp hcomp.1, ?_⟩
  have hlap := hcomp.2; rw [genLaplace_ofReal, LaplaceTransform.laplaceTransform_ofReal] at hlap
  rw [Complex.ofReal_injective hlap, LaplaceTransform.realLaplaceTransform_def]
  exact integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hF hσ hr

/-- Complex forward generalized Laplace transform of `genBromwichInv` under Schwarz symmetry. -/
theorem IsGenLaplaceKernel.genLaplace_genBromwichInv {T : ℝ → ℝ → ℝ} {α σ₀ σ : ℝ}
    {F : ℂ → ℂ} (hK : IsGenLaplaceKernel T α) (hF : HasHalfPlaneDecay σ₀ 0 F)
    (hσ : σ₀ < σ) (hconj : ∀ z : ℂ, σ₀ < z.re → F (star z) = star (F z))
    {z : ℂ} (hz : σ₀ < z.re) : HasGenLaplace T α (genBromwichInv T α σ F) z ∧
      genLaplace T α (genBromwichInv T α σ F) z = F z := by
  have hcomp := hK.genLaplace_comp_genTimeScale (((integrableOn_cexp_neg_mul_bromwichHalfPlane
    hF hσ hz).mono_set Ioi_subset_Ici_self).congr_fun
    (fun x _ ↦ by rw [ofReal_bromwichHalfPlaneReal_eq hσ hconj x]) measurableSet_Ioi)
  rw [← genBromwichInv_def] at hcomp; refine ⟨hcomp.1, ?_⟩
  rw [hcomp.2, LaplaceTransform.laplaceTransform_def, setIntegral_congr_fun measurableSet_Ioi
    (fun t _ ↦ by rw [ofReal_bromwichHalfPlaneReal_eq hσ hconj t])]
  exact integral_Ioi_cexp_neg_mul_bromwichHalfPlane_eq hF hσ hz

/-- Generalized Bromwich uniqueness theorem on `[0, ∞)`. -/
theorem IsGenLaplaceKernel.genBromwichInv_eq {T : ℝ → ℝ → ℝ} {α σ₀ σ σ₁ : ℝ}
    {F : ℂ → ℂ} {N : ℝ → ℝ} (hK : IsGenLaplaceKernel T α) (hF : HasHalfPlaneDecay σ₀ 0 F)
    (hσ : σ₀ < σ) (hσ₁ : σ₀ < σ₁) (hN_cont : ContinuousOn N (Ici 0))
    (hN_int : HasGenLaplace T α N (σ₁ : ℂ))
    (hN_lap : ∀ s : ℂ, σ₁ ≤ s.re → genLaplace T α N s = F s) :
    Set.EqOn N (genBromwichInv T α σ F) (Ici 0) := by
  refine hK.eqOn_of_genLaplaceReal_eq hN_cont (hK.continuousOn_genBromwichInv hF hσ)
    (hasGenLaplace_ofReal_iff.mp hN_int) (hK.genLaplaceReal_genBromwichInv hF hσ hσ₁).1
    fun r hr ↦ ?_
  have hNr := congrArg Complex.re (hN_lap (r : ℂ) (by simpa using hr))
  rw [genLaplace_ofReal, Complex.ofReal_re] at hNr
  rw [hNr, (hK.genLaplaceReal_genBromwichInv hF hσ (hσ₁.trans_le hr)).2]

/-- Inverse generalized Laplace uniqueness: `L_T^α[N] = L[f]` implies `N(t) = f(x(t))`. -/
theorem IsGenLaplaceKernel.eqOn_comp_genTimeScale_of_genLaplace_eq_laplaceTransform
    {T : ℝ → ℝ → ℝ} {α σ₀ : ℝ} {N f : ℝ → ℝ} (hK : IsGenLaplaceKernel T α)
    (hN_cont : ContinuousOn N (Ici 0)) (hf_cont : ContinuousOn f (Ici 0))
    (hN_int : HasGenLaplace T α N (σ₀ : ℂ))
    (hf_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-(σ₀ * r)) * f r) (Ioi 0))
    (hlap : ∀ s : ℂ, σ₀ ≤ s.re → genLaplace T α N s = LaplaceTransform.laplaceTransform f s) :
    Set.EqOn N (fun t ↦ f (genTimeScale T α t)) (Ici 0) := by
  let Nhat : ℝ → ℝ := fun r ↦ N (genTimeScaleInv T α r)
  have hNhat_cont : ContinuousOn Nhat (Ioi 0) :=
    hN_cont.comp (hK.continuousOn_genTimeScaleInv.mono Ioi_subset_Ici_self)
      fun r hr ↦ mem_Ici.mpr (hK.genTimeScaleInv_mem_Ici (mem_Ioi.mp hr).le)
  have hNhat_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-(σ₀ * r)) * Nhat r) (Ioi 0) :=
    (Complex.reCLM.integrableOn_comp ((hK.hasGenLaplace_iff_integrableOn_laplace N
      (σ₀ : ℂ)).mp hN_int)).congr_fun (fun r _ ↦ by dsimp [Nhat]; rw [show -(σ₀ : ℂ) * r =
        ((-(σ₀ * r) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
        Complex.ofReal_re]) measurableSet_Ioi
  have hlap_eq : ∀ σ : ℝ, σ₀ ≤ σ → ∫ r in Ioi (0 : ℝ), Real.exp (-(σ * r)) * Nhat r =
      ∫ r in Ioi (0 : ℝ), Real.exp (-(σ * r)) * f r := fun σ hσ ↦ by
    have heq := hlap (σ : ℂ) (by simpa using hσ)
    rw [hK.genLaplace_eq_laplaceTransform,
      LaplaceTransform.laplaceTransform_ofReal, LaplaceTransform.laplaceTransform_ofReal] at heq
    simpa only [LaplaceTransform.realLaplaceTransform_def, neg_mul] using
      Complex.ofReal_injective heq
  have hpos_eq : Set.EqOn N (fun t ↦ f (genTimeScale T α t)) (Ioi 0) := fun t ht ↦ by
    have he := eq_of_laplace_eq_of_continuousOn hNhat_cont (hf_cont.mono Ioi_subset_Ici_self)
      hNhat_int hf_int hlap_eq (hK.genTimeScale_pos (mem_Ioi.mp ht))
    dsimp [Nhat] at he; rwa [hK.genTimeScaleInv_genTimeScale (mem_Ioi.mp ht).le] at he
  intro t ht; rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | htpos
  · exact tendsto_nhds_unique ((hN_cont 0 le_rfl).mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)) ((((hf_cont.comp hK.continuousOn_genTimeScale
      fun _ hs ↦ mem_Ici.mpr (hK.genTimeScale_nonneg (mem_Ici.mp hs))) 0 le_rfl).mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ (hpos_eq hx).symm))
  · exact hpos_eq htpos

end InverseTransform

/-! ### 5. Explicit Components `N₀`, `A₀`, `B₀`, `N₁`, and `S₁` -/

section ExplicitComponents

private lemma hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (c * r)) (c * Real.exp (c * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id x).const_mul c).exp

private lemma integrableOn_cexp_mul_exp_real (s : ℂ) {c : ℝ} (hc : c < s.re) :
    IntegrableOn (fun r : ℝ ↦ Complex.exp (-s * (r : ℂ)) * (Real.exp (c * r) : ℂ)) (Ioi 0) :=
  (integrableOn_exp_mul_complex_Ioi (a := (c : ℂ) - s) (by simp; linarith) 0).congr_fun
    (fun r _ ↦ by rw [Complex.ofReal_exp, Complex.ofReal_mul, ← Complex.exp_add]; ring_nf)
    measurableSet_Ioi

private lemma integrableOn_cexp_mul_of_norm_le {s : ℂ} {g : ℝ → ℝ} {C c : ℝ}
    (hc : c < s.re) (hg : ContinuousOn g (Ioi 0))
    (hbound : ∀ r ∈ Ioi (0 : ℝ), |g r| ≤ C * Real.exp (c * r)) :
    IntegrableOn (fun r : ℝ ↦ Complex.exp (-s * (r : ℂ)) * (g r : ℂ)) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (by linarith : -(s.re - c) < 0) 0).const_mul C).mono'
    (((by fun_prop : Continuous fun r : ℝ ↦ Complex.exp (-s * (r : ℂ))).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn hg)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  simp only [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, Complex.neg_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact (mul_le_mul_of_nonneg_left (hbound r hr) (by positivity)).trans_eq
    (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)

private lemma integrableOn_cexp_mul_id_exp_real (s : ℂ) {c : ℝ} (hc : c < s.re) :
    IntegrableOn (fun r : ℝ ↦ Complex.exp (-s * (r : ℂ)) * ((r * Real.exp (c * r) : ℝ) : ℂ))
      (Ioi 0) := by
  set δ : ℝ := (s.re - c) / 2; have hδ : 0 < δ := by dsimp [δ]; linarith
  refine integrableOn_cexp_mul_of_norm_le (c := c + δ) (C := δ⁻¹) (by dsimp [δ]; linarith)
    (by fun_prop) fun r (_ : 0 < r) ↦ ?_
  have hr_le : r ≤ δ⁻¹ * Real.exp (δ * r) := (inv_mul_cancel_left₀ hδ.ne' r).symm.trans_le
    (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (δ * r)]) (by positivity))
  rw [abs_of_nonneg (by positivity), add_mul, Real.exp_add, mul_comm (Real.exp (c * r)),
    ← mul_assoc]; gcongr

private lemma integrableOn_cexp_mul_exp_log (s : ℂ) {k1 h1 h3 : ℝ}
    (hh1 : 0 ≤ h1) (hh3 : 0 < h3) (hk1 : 0 < k1) (hs : k1 < s.re) :
    IntegrableOn (fun r : ℝ ↦ Complex.exp (-s * (r : ℂ)) *
      (((h1 * Real.exp (k1 * r)) / (k1 * h3 ^ 2) *
        Real.log ((h1 + h3 * Real.exp (-k1 * r)) / (h1 + h3)) : ℝ) : ℂ)) (Ioi 0) := by
  rcases eq_or_lt_of_le hh1 with rfl | hh1_pos
  · simp
  have h0_pos : 0 < h1 + h3 := by linarith
  let L : ℝ := -Real.log (h1 / (h1 + h3))
  have hL : 0 ≤ L := neg_nonneg.mpr
    (Real.log_nonpos (div_pos hh1_pos h0_pos).le ((div_le_one h0_pos).mpr (by linarith)))
  refine integrableOn_cexp_mul_of_norm_le (C := h1 / (k1 * h3 ^ 2) * L) hs
    (ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop)
      fun r _ ↦ (div_pos (by positivity) h0_pos).ne')) fun r (_ : 0 < r) ↦ ?_
  have hlog_abs : |Real.log ((h1 + h3 * Real.exp (-k1 * r)) / (h1 + h3))| ≤ L := abs_le.mpr
    ⟨by
        dsimp [L]; rw [neg_neg]
        exact Real.log_le_log (div_pos hh1_pos h0_pos) (div_le_div_of_nonneg_right
          (by linarith [mul_pos hh3 (Real.exp_pos (-k1 * r))]) h0_pos.le),
      (Real.log_nonpos (div_pos (by positivity) h0_pos).le ((div_le_one h0_pos).mpr
        (by nlinarith [Real.exp_le_one_iff.mpr (by nlinarith : -k1 * r ≤ 0)]))).trans hL⟩
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hlog_abs (by positivity)).trans_eq (by ring)

/-- Coefficient `h₁ = η - k₄ / k₁`. -/
noncomputable def glapH1 (a b c d η : ℝ) : ℝ := η - alleeK4 a b c d / alleeK1 a b c d
/-- Equational rewrite lemma for `glapH1`. -/
@[grind =] theorem glapH1_apply (a b c d η : ℝ) :
    glapH1 a b c d η = η - alleeK4 a b c d / alleeK1 a b c d := by rfl
/-- Coefficient `h₂ = k₄ / k₁`. -/
noncomputable def glapH2 (a b c d : ℝ) : ℝ := alleeK4 a b c d / alleeK1 a b c d
/-- Equational rewrite lemma for `glapH2`. -/
@[grind =] theorem glapH2_apply (a b c d : ℝ) :
    glapH2 a b c d = alleeK4 a b c d / alleeK1 a b c d := by rfl
/-- Coefficient `h₃ = k₄ / k₁ + d`. -/
noncomputable def glapH3 (a b c d : ℝ) : ℝ := alleeK4 a b c d / alleeK1 a b c d + d
/-- Equational rewrite lemma for `glapH3`. -/
@[grind =] theorem glapH3_apply (a b c d : ℝ) :
    glapH3 a b c d = alleeK4 a b c d / alleeK1 a b c d + d := by rfl
/-- Sum identity `h₁ + h₂ = η`. -/
theorem glapH1_add_glapH2 (a b c d η : ℝ) : glapH1 a b c d η + glapH2 a b c d = η := by
  rw [glapH1_apply, glapH2_apply]; ring
/-- Sum identity `h₁ + h₃ = η + d`. -/
theorem glapH1_add_glapH3 (a b c d η : ℝ) : glapH1 a b c d η + glapH3 a b c d = η + d := by
  rw [glapH1_apply, glapH3_apply]; ring
/-- Identity `h₃ = h₂ + d`. -/
theorem glapH3_eq_glapH2_add (a b c d : ℝ) : glapH3 a b c d = glapH2 a b c d + d := by
  rw [glapH3_apply, glapH2_apply]
/-- Positivity of `glapH2` under positive model parameters. -/
theorem glapH2_pos {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < glapH2 a b c d := by
  rw [glapH2_apply]; exact div_pos (alleeK4_pos ha hb hc hd) (alleeK1_pos ha hb hc hd)
/-- Positivity of `glapH3` under positive model parameters. -/
theorem glapH3_pos {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < glapH3 a b c d := by rw [glapH3_eq_glapH2_add]; linarith [glapH2_pos ha hb hc hd]

/-- Transformed-variable zeroth-order GLAP component `N₀` in `ρ = x(t)`. -/
noncomputable def alleeN0Var (a b c d η ρ : ℝ) : ℝ :=
  glapH1 a b c d η * Real.exp (alleeK1 a b c d * ρ) + glapH2 a b c d
/-- Definitional unfolding lemma for `alleeN0Var`. -/
theorem alleeN0Var_def (a b c d η : ℝ) : alleeN0Var a b c d η =
    fun ρ ↦ glapH1 a b c d η * Real.exp (alleeK1 a b c d * ρ) + glapH2 a b c d := by rfl
/-- Equational rewrite lemma for `alleeN0Var`. -/
@[grind =] theorem alleeN0Var_apply (a b c d η ρ : ℝ) : alleeN0Var a b c d η ρ =
    glapH1 a b c d η * Real.exp (alleeK1 a b c d * ρ) + glapH2 a b c d := by rfl
/-- Value of `alleeN0Var` at `ρ = 0`. -/
@[simp] theorem alleeN0Var_zero (a b c d η : ℝ) : alleeN0Var a b c d η 0 = η := by
  rw [alleeN0Var_apply, mul_zero, Real.exp_zero, mul_one, glapH1_add_glapH2]

/-- Transformed-variable first-order GLAP correction `N₁` in `ρ = x(t)`. -/
noncomputable def alleeN1Var (a b c d η ρ : ℝ) : ℝ :=
  let k1 := alleeK1 a b c d; let h1 := glapH1 a b c d η
  let h2 := glapH2 a b c d; let h3 := glapH3 a b c d
  alleeK2 a b c d * ((Real.exp (k1 * ρ) - 1) / (k1 * h3) + (h1 * Real.exp (k1 * ρ)) /
    (k1 * h3 ^ 2) * Real.log ((h1 + h3 * Real.exp (-k1 * ρ)) / (h1 + h3))) -
  alleeK3 a b * ((h1 ^ 2 / k1) * (Real.exp (2 * k1 * ρ) - Real.exp (k1 * ρ)) +
    2 * h1 * h2 * ρ * Real.exp (k1 * ρ) + (h2 ^ 2 / k1) * (Real.exp (k1 * ρ) - 1))
/-- Definitional unfolding lemma for `alleeN1Var`. -/
theorem alleeN1Var_def (a b c d η : ℝ) : alleeN1Var a b c d η = fun ρ ↦
    alleeK2 a b c d * ((Real.exp (alleeK1 a b c d * ρ) - 1) / (alleeK1 a b c d * glapH3 a b c d) +
      (glapH1 a b c d η * Real.exp (alleeK1 a b c d * ρ)) / (alleeK1 a b c d *
        glapH3 a b c d ^ 2) * Real.log ((glapH1 a b c d η + glapH3 a b c d *
          Real.exp (-alleeK1 a b c d * ρ)) / (glapH1 a b c d η + glapH3 a b c d))) -
    alleeK3 a b * ((glapH1 a b c d η ^ 2 / alleeK1 a b c d) * (Real.exp (2 * alleeK1 a b c d * ρ)
      - Real.exp (alleeK1 a b c d * ρ)) + 2 * glapH1 a b c d η * glapH2 a b c d * ρ *
      Real.exp (alleeK1 a b c d * ρ) + (glapH2 a b c d ^ 2 / alleeK1 a b c d) *
      (Real.exp (alleeK1 a b c d * ρ) - 1)) := by rfl
/-- Equational rewrite lemma for `alleeN1Var`. -/
@[grind =] theorem alleeN1Var_apply (a b c d η ρ : ℝ) : alleeN1Var a b c d η ρ =
    alleeK2 a b c d * ((Real.exp (alleeK1 a b c d * ρ) - 1) / (alleeK1 a b c d * glapH3 a b c d) +
      (glapH1 a b c d η * Real.exp (alleeK1 a b c d * ρ)) / (alleeK1 a b c d *
        glapH3 a b c d ^ 2) * Real.log ((glapH1 a b c d η + glapH3 a b c d *
          Real.exp (-alleeK1 a b c d * ρ)) / (glapH1 a b c d η + glapH3 a b c d))) -
    alleeK3 a b * ((glapH1 a b c d η ^ 2 / alleeK1 a b c d) * (Real.exp (2 * alleeK1 a b c d * ρ)
      - Real.exp (alleeK1 a b c d * ρ)) + 2 * glapH1 a b c d η * glapH2 a b c d * ρ *
      Real.exp (alleeK1 a b c d * ρ) + (glapH2 a b c d ^ 2 / alleeK1 a b c d) *
      (Real.exp (alleeK1 a b c d * ρ) - 1)) := by rfl
/-- Value of `alleeN1Var` at `ρ = 0`. -/
@[simp] theorem alleeN1Var_zero (a b c d η : ℝ) : alleeN1Var a b c d η 0 = 0 := by
  rw [alleeN1Var_apply]; by_cases h : glapH1 a b c d η + glapH3 a b c d = 0 <;> simp [h]

/-- Transformed-variable first-order GLAP approximation `S₁ = N₀ + N₁` in `ρ = x(t)`. -/
noncomputable def alleeS1Var (a b c d η ρ : ℝ) : ℝ :=
  alleeN0Var a b c d η ρ + alleeN1Var a b c d η ρ
/-- Definitional unfolding lemma for `alleeS1Var`. -/
theorem alleeS1Var_def (a b c d η : ℝ) :
    alleeS1Var a b c d η = fun ρ ↦ alleeN0Var a b c d η ρ + alleeN1Var a b c d η ρ := by rfl
/-- Equational rewrite lemma for `alleeS1Var`. -/
@[grind =] theorem alleeS1Var_apply (a b c d η ρ : ℝ) :
    alleeS1Var a b c d η ρ = alleeN0Var a b c d η ρ + alleeN1Var a b c d η ρ := by rfl
/-- Value of `alleeS1Var` at `ρ = 0`. -/
@[simp] theorem alleeS1Var_zero (a b c d η : ℝ) : alleeS1Var a b c d η 0 = η := by
  rw [alleeS1Var_apply, alleeN0Var_zero, alleeN1Var_zero, add_zero]

/-- Zeroth-order GLAP solution component `N₀(t) = h₁ E_α(k₁, t) + h₂`. -/
noncomputable def glapN0 (T : ℝ → ℝ → ℝ) (α a b c d η t : ℝ) : ℝ :=
  alleeN0Var a b c d η (genTimeScale T α t)
/-- Definitional unfolding lemma for `glapN0`. -/
theorem glapN0_def (T : ℝ → ℝ → ℝ) (α a b c d η : ℝ) :
    glapN0 T α a b c d η = fun t ↦ alleeN0Var a b c d η (genTimeScale T α t) := by rfl
/-- Equational rewrite lemma for `glapN0`. -/
@[grind =] theorem glapN0_apply (T : ℝ → ℝ → ℝ) (α a b c d η t : ℝ) :
    glapN0 T α a b c d η t = alleeN0Var a b c d η (genTimeScale T α t) := by rfl
/-- Initial value `N₀(0) = η`. -/
@[simp] theorem glapN0_zero (T : ℝ → ℝ → ℝ) (α a b c d η : ℝ) : glapN0 T α a b c d η 0 = η := by
  rw [glapN0_apply, genTimeScale_zero, alleeN0Var_zero]
/-- Eigenfunction formula `N₀(t) = h₁ E_α(k₁, t) + h₂`. -/
theorem glapN0_eq_genEigenfunc (T : ℝ → ℝ → ℝ) (α a b c d η t : ℝ) : glapN0 T α a b c d η t =
    glapH1 a b c d η * genEigenfunc T α (alleeK1 a b c d) t + glapH2 a b c d := by
  rw [glapN0_apply, alleeN0Var_apply, genEigenfunc_apply]

/-- Zeroth-order quadratic Adomian polynomial `B₀(t) = N₀(t)^2`. -/
noncomputable def glapB0 (T : ℝ → ℝ → ℝ) (α a b c d η t : ℝ) : ℝ := (glapN0 T α a b c d η t) ^ 2
/-- Definitional unfolding lemma for `glapB0`. -/
theorem glapB0_def (T : ℝ → ℝ → ℝ) (α a b c d η : ℝ) :
    glapB0 T α a b c d η = fun t ↦ (glapN0 T α a b c d η t) ^ 2 := by rfl
/-- Equational rewrite lemma for `glapB0`. -/
@[grind =] theorem glapB0_apply (T : ℝ → ℝ → ℝ) (α a b c d η t : ℝ) :
    glapB0 T α a b c d η t = (glapN0 T α a b c d η t) ^ 2 := by rfl
/-- Initial value `B₀(0) = η ^ 2`. -/
@[simp] theorem glapB0_zero (T : ℝ → ℝ → ℝ) (α a b c d η : ℝ) :
    glapB0 T α a b c d η 0 = η ^ 2 := by rw [glapB0_apply, glapN0_zero]
/-- Eigenfunction formula `B₀(t) = (h₁ E_α(k₁, t) + h₂)^2`. -/
theorem glapB0_eq (T : ℝ → ℝ → ℝ) (α a b c d η t : ℝ) : glapB0 T α a b c d η t =
    (glapH1 a b c d η * genEigenfunc T α (alleeK1 a b c d) t + glapH2 a b c d) ^ 2 := by
  rw [glapB0_apply, glapN0_eq_genEigenfunc]

/-- Zeroth-order rational Adomian polynomial `A₀(t) = (N₀(t) + d)⁻¹`. -/
noncomputable def glapA0 (T : ℝ → ℝ → ℝ) (α a b c d η t : ℝ) : ℝ :=
  (glapN0 T α a b c d η t + d)⁻¹
/-- Definitional unfolding lemma for `glapA0`. -/
theorem glapA0_def (T : ℝ → ℝ → ℝ) (α a b c d η : ℝ) :
    glapA0 T α a b c d η = fun t ↦ (glapN0 T α a b c d η t + d)⁻¹ := by rfl
/-- Equational rewrite lemma for `glapA0`. -/
@[grind =] theorem glapA0_apply (T : ℝ → ℝ → ℝ) (α a b c d η t : ℝ) :
    glapA0 T α a b c d η t = (glapN0 T α a b c d η t + d)⁻¹ := by rfl
/-- Initial value `A₀(0) = (η + d)⁻¹`. -/
@[simp] theorem glapA0_zero (T : ℝ → ℝ → ℝ) (α a b c d η : ℝ) :
    glapA0 T α a b c d η 0 = (η + d)⁻¹ := by rw [glapA0_apply, glapN0_zero]
/-- Eigenfunction formula `A₀(t) = (h₁ E_α(k₁, t) + h₃)⁻¹`. -/
theorem glapA0_eq (T : ℝ → ℝ → ℝ) (α a b c d η t : ℝ) : glapA0 T α a b c d η t =
    (glapH1 a b c d η * genEigenfunc T α (alleeK1 a b c d) t + glapH3 a b c d)⁻¹ := by
  rw [glapA0_apply, glapN0_eq_genEigenfunc, glapH3_eq_glapH2_add]; ring_nf

/-- First-order GLAP correction `N₁(t)`. -/
noncomputable def glapN1 (T : ℝ → ℝ → ℝ) (α a b c d η t : ℝ) : ℝ :=
  alleeN1Var a b c d η (genTimeScale T α t)
/-- Definitional unfolding lemma for `glapN1`. -/
theorem glapN1_def (T : ℝ → ℝ → ℝ) (α a b c d η : ℝ) :
    glapN1 T α a b c d η = fun t ↦ alleeN1Var a b c d η (genTimeScale T α t) := by rfl
/-- Equational rewrite lemma for `glapN1`. -/
@[grind =] theorem glapN1_apply (T : ℝ → ℝ → ℝ) (α a b c d η t : ℝ) :
    glapN1 T α a b c d η t = alleeN1Var a b c d η (genTimeScale T α t) := by rfl
/-- Initial value `N₁(0) = 0`. -/
@[simp] theorem glapN1_zero (T : ℝ → ℝ → ℝ) (α a b c d η : ℝ) : glapN1 T α a b c d η 0 = 0 := by
  rw [glapN1_apply, genTimeScale_zero, alleeN1Var_zero]

/-- First-order GLAP approximation `S₁(t) = N₀(t) + N₁(t)`. -/
noncomputable def glapS1 (T : ℝ → ℝ → ℝ) (α a b c d η t : ℝ) : ℝ :=
  alleeS1Var a b c d η (genTimeScale T α t)
/-- Definitional unfolding lemma for `glapS1`. -/
theorem glapS1_def (T : ℝ → ℝ → ℝ) (α a b c d η : ℝ) :
    glapS1 T α a b c d η = fun t ↦ alleeS1Var a b c d η (genTimeScale T α t) := by rfl
/-- Equational rewrite lemma for `glapS1`. -/
@[grind =] theorem glapS1_apply (T : ℝ → ℝ → ℝ) (α a b c d η t : ℝ) :
    glapS1 T α a b c d η t = alleeS1Var a b c d η (genTimeScale T α t) := by rfl
/-- Initial value `S₁(0) = η`. -/
@[simp] theorem glapS1_zero (T : ℝ → ℝ → ℝ) (α a b c d η : ℝ) : glapS1 T α a b c d η 0 = η := by
  rw [glapS1_apply, genTimeScale_zero, alleeS1Var_zero]
/-- Decomposition `S₁(t) = N₀(t) + N₁(t)`. -/
theorem glapS1_eq_add (T : ℝ → ℝ → ℝ) (α a b c d η t : ℝ) :
    glapS1 T α a b c d η t = glapN0 T α a b c d η t + glapN1 T α a b c d η t := by
  rw [glapS1_apply, alleeS1Var_apply, glapN0_apply, glapN1_apply]

/-- Generalized Laplace transform of `N₀`: `L_T^α[N₀](s) = η / (s - k₁) - k₄ / (s * (s - k₁))`. -/
theorem IsGenLaplaceKernel.genLaplace_glapN0 {T : ℝ → ℝ → ℝ} {α a b c d η : ℝ} {s : ℂ}
    (hK : IsGenLaplaceKernel T α) (hk1 : alleeK1 a b c d ≠ 0)
    (hs : max 0 (alleeK1 a b c d) < s.re) :
    HasGenLaplace T α (glapN0 T α a b c d η) s ∧
      genLaplace T α (glapN0 T α a b c d η) s = (η : ℂ) / (s - (alleeK1 a b c d : ℂ)) -
        (alleeK4 a b c d : ℂ) / (s * (s - (alleeK1 a b c d : ℂ))) := by
  rcases max_lt_iff.mp hs with ⟨hs0, hsk1⟩
  have hE := hK.hasGenLaplace_genEigenfunc (c := alleeK1 a b c d) hsk1
  have h1 := hK.hasGenLaplace_const_one hs0
  have hfn : (fun t ↦ glapH1 a b c d η * genEigenfunc T α (alleeK1 a b c d) t +
      glapH2 a b c d * (1 : ℝ)) = glapN0 T α a b c d η := by ext t; simp [glapN0_eq_genEigenfunc]
  refine ⟨hfn ▸ hasGenLaplace_linear_comb hE h1, ?_⟩
  rw [← hfn, genLaplace_linear_comb hE h1, hK.genLaplace_genEigenfunc hsk1,
    hK.genLaplace_const_one hs0, glapH1_apply, glapH2_apply]
  push_cast; field_simp [show s ≠ 0 from fun h ↦ by simp [h] at hs0,
    sub_ne_zero.mpr (show s ≠ (alleeK1 a b c d : ℂ) from fun h ↦ by simp [h] at hsk1),
    Complex.ofReal_ne_zero.mpr hk1]; ring

/-- Closed-form convolution integral `∫_0^x exp(k₁(x - ξ)) (h₁ exp(k₁ ξ) + h₂)^2 dξ`. -/
theorem integral_conv_glapB0 {k₁ h₁ h₂ x : ℝ} (hk1 : k₁ ≠ 0) :
    ∫ ξ in (0 : ℝ)..x, Real.exp (k₁ * (x - ξ)) * (h₁ * Real.exp (k₁ * ξ) + h₂) ^ 2 =
      (h₁ ^ 2 / k₁) * (Real.exp (2 * k₁ * x) - Real.exp (k₁ * x)) +
        2 * h₁ * h₂ * x * Real.exp (k₁ * x) + (h₂ ^ 2 / k₁) * (Real.exp (k₁ * x) - 1) := by
  let F : ℝ → ℝ := fun ξ ↦
    (h₁ ^ 2 / k₁) * Real.exp (k₁ * ξ) + 2 * h₁ * h₂ * ξ - (h₂ ^ 2 / k₁) * Real.exp (-k₁ * ξ)
  let f : ℝ → ℝ := fun ξ ↦ h₁ ^ 2 * Real.exp (k₁ * ξ) + 2 * h₁ * h₂ + h₂ ^ 2 * Real.exp (-k₁ * ξ)
  have hF : ∀ ξ ∈ uIcc (0 : ℝ) x, HasDerivAt F (f ξ) ξ := fun ξ _ ↦
    ((((hasDerivAt_exp_mul k₁ ξ).const_mul (h₁ ^ 2 / k₁)).fun_add
      ((hasDerivAt_id ξ).const_mul (2 * h₁ * h₂))).fun_sub
      ((hasDerivAt_exp_mul (-k₁) ξ).const_mul (h₂ ^ 2 / k₁))).congr_deriv
        (by dsimp [f]; simp only [mul_one]; field_simp [hk1]; ring)
  have hint : (∫ ξ in (0 : ℝ)..x, Real.exp (k₁ * (x - ξ)) * (h₁ * Real.exp (k₁ * ξ) + h₂) ^ 2) =
      Real.exp (k₁ * x) * ∫ ξ in (0 : ℝ)..x, f ξ := by
    rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun ξ _ ↦ by
      rw [show k₁ * (x - ξ) = k₁ * x + (-k₁ * ξ) by ring, Real.exp_add]
      dsimp [f]; simp only [neg_mul, Real.exp_neg]; field_simp [Real.exp_ne_zero (k₁ * ξ)]; ring
  rw [hint, intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 x),
    show Real.exp (2 * k₁ * x) = Real.exp (k₁ * x) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring]
  dsimp [F]; simp only [mul_zero, Real.exp_zero, neg_mul, Real.exp_neg]
  field_simp [hk1, Real.exp_ne_zero (k₁ * x)]; ring

/-- Positivity of `h₁ * exp(k₁ * ξ) + h₃` on `[0, x]` from endpoint positivity. -/
theorem pos_exp_Icc_of_endpoints {k₁ h₁ h₃ x : ℝ} (h0 : 0 < h₁ + h₃)
    (hxpos : 0 < h₁ + h₃ * Real.exp (-k₁ * x)) :
    ∀ ξ ∈ Icc (0 : ℝ) x, 0 < h₁ * Real.exp (k₁ * ξ) + h₃ := fun ξ hξ ↦ by
  have hfac : h₁ * Real.exp (k₁ * ξ) + h₃ =
      Real.exp (k₁ * ξ) * (h₁ + h₃ * Real.exp (-k₁ * ξ)) := by
    rw [neg_mul, Real.exp_neg]; field_simp [Real.exp_ne_zero (k₁ * ξ)]
  rw [hfac]; refine mul_pos (Real.exp_pos _) ?_
  rcases le_total 0 k₁ with hk1 | hk1
  · have := Real.exp_le_exp.mpr (by nlinarith [hξ.2] : -k₁ * x ≤ -k₁ * ξ)
    have := Real.exp_zero ▸ Real.exp_le_exp.mpr (by nlinarith [hξ.1] : -k₁ * ξ ≤ 0)
    rcases le_total 0 h₃ with hh3 | hh3 <;> nlinarith
  · have := Real.exp_zero ▸ Real.exp_le_exp.mpr (by nlinarith [hξ.1] : 0 ≤ -k₁ * ξ)
    have := Real.exp_le_exp.mpr (by nlinarith [hξ.2] : -k₁ * ξ ≤ -k₁ * x)
    rcases le_total 0 h₃ with hh3 | hh3 <;> nlinarith

/-- Nonvanishing of `h₁ * exp(k₁ * ξ) + h₃` on `[0, x]` ensures positive log argument. -/
theorem glap_log_arg_pos_of_ne_zero {k₁ h₁ h₃ x : ℝ} (hx : 0 ≤ x)
    (hdenom : ∀ ξ ∈ Icc (0 : ℝ) x, h₁ * Real.exp (k₁ * ξ) + h₃ ≠ 0) :
    0 < (h₁ + h₃ * Real.exp (-k₁ * x)) / (h₁ + h₃) := by
  let g : ℝ → ℝ := fun ξ ↦ h₁ * Real.exp (k₁ * ξ) + h₃
  have hsame : 0 < g x / g 0 := by
    rcases lt_or_gt_of_ne (hdenom 0 ⟨le_rfl, hx⟩) with h0l | h0g <;>
      rcases lt_or_gt_of_ne (hdenom x ⟨hx, le_rfl⟩) with hxl | hxg
    · exact div_pos_of_neg_of_neg hxl h0l
    · obtain ⟨ξ, hξ, hz⟩ := intermediate_value_Icc hx
        (by fun_prop : ContinuousOn g (Icc 0 x)) ⟨h0l.le, hxg.le⟩
      exact absurd hz (hdenom ξ hξ)
    · obtain ⟨ξ, hξ, hz⟩ := intermediate_value_Icc' hx
        (by fun_prop : ContinuousOn g (Icc 0 x)) ⟨hxl.le, h0g.le⟩
      exact absurd hz (hdenom ξ hξ)
    · exact div_pos hxg h0g
  rw [show h₁ + h₃ * Real.exp (-k₁ * x) = Real.exp (-k₁ * x) * g x by
      dsimp [g]; rw [neg_mul, Real.exp_neg]; field_simp [Real.exp_ne_zero (k₁ * x)],
    show h₁ + h₃ = g 0 by simp [g], mul_div_assoc]
  exact mul_pos (Real.exp_pos _) hsame

/-- Closed-form convolution integral `∫_0^x exp(k₁(x - ξ)) (h₁ exp(k₁ ξ) + h₃)⁻¹ dξ`. -/
theorem integral_conv_glapA0 {k₁ h₁ h₃ x : ℝ} (hx : 0 ≤ x) (hk1 : k₁ ≠ 0) (hh3 : h₃ ≠ 0)
    (hdenom : ∀ ξ ∈ Icc (0 : ℝ) x, h₁ * Real.exp (k₁ * ξ) + h₃ ≠ 0) :
    ∫ ξ in (0 : ℝ)..x, Real.exp (k₁ * (x - ξ)) * (h₁ * Real.exp (k₁ * ξ) + h₃)⁻¹ =
      (Real.exp (k₁ * x) - 1) / (k₁ * h₃) + (h₁ * Real.exp (k₁ * x)) / (k₁ * h₃ ^ 2) *
        Real.log ((h₁ + h₃ * Real.exp (-k₁ * x)) / (h₁ + h₃)) := by
  let g : ℝ → ℝ := fun ξ ↦ h₁ + h₃ * Real.exp (-k₁ * ξ)
  have hg_ne : ∀ ξ ∈ Icc (0 : ℝ) x, g ξ ≠ 0 := fun ξ hξ h0 ↦ hdenom ξ hξ <| by
    rw [← mul_zero (Real.exp (k₁ * ξ)), ← h0]; dsimp [g]; rw [neg_mul, Real.exp_neg]
    field_simp [Real.exp_ne_zero (k₁ * ξ)]
  let F : ℝ → ℝ := fun ξ ↦ -(Real.exp (-k₁ * ξ)) / (k₁ * h₃) + h₁ / (k₁ * h₃ ^ 2) * Real.log (g ξ)
  let f : ℝ → ℝ := fun ξ ↦ Real.exp (-k₁ * ξ) * (h₁ * Real.exp (k₁ * ξ) + h₃)⁻¹
  have hF : ∀ ξ ∈ uIcc (0 : ℝ) x, HasDerivAt F (f ξ) ξ := fun ξ hξ ↦ by
    rw [uIcc_of_le hx] at hξ
    refine ((((hasDerivAt_exp_mul (-k₁) ξ).fun_neg).div_const (k₁ * h₃)).fun_add
      (((((hasDerivAt_exp_mul (-k₁) ξ).const_mul h₃).const_add h₁).log
        (hg_ne ξ hξ)).const_mul (h₁ / (k₁ * h₃ ^ 2)))).congr_deriv ?_
    dsimp [f, g]; simp only [neg_mul, Real.exp_neg]
    have hgn := hg_ne ξ hξ; dsimp [g] at hgn; rw [neg_mul, Real.exp_neg] at hgn
    field_simp [hk1, hh3, hgn, mul_comm h₁ _ ▸ hdenom ξ hξ, Real.exp_ne_zero (k₁ * ξ)]; ring
  rw [show (∫ ξ in (0 : ℝ)..x, Real.exp (k₁ * (x - ξ)) * (h₁ * Real.exp (k₁ * ξ) + h₃)⁻¹) =
      Real.exp (k₁ * x) * ∫ ξ in (0 : ℝ)..x, f ξ by
    rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun ξ _ ↦ by
      dsimp [f]; rw [show k₁ * (x - ξ) = k₁ * x + (-k₁ * ξ) by ring, Real.exp_add]; ring,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF (uIcc_of_le hx ▸ ContinuousOn.mul
      (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) hdenom)).intervalIntegrable]
  dsimp only [F]
  rw [show h₁ + h₃ * Real.exp (-k₁ * x) = g x by rfl, show h₁ + h₃ = g 0 by simp [g],
    Real.log_div (hg_ne x ⟨hx, le_rfl⟩) (hg_ne 0 ⟨le_rfl, hx⟩)]
  simp only [mul_zero, Real.exp_zero, neg_mul, Real.exp_neg]
  field_simp [hk1, hh3, Real.exp_ne_zero (k₁ * x)]; ring

/-- Transformed-variable convolution representation of `alleeN1Var` on `[0, ∞)`. -/
theorem alleeN1Var_eq_conv {a b c d η ρ : ℝ} (hρ : 0 ≤ ρ) (hk1 : alleeK1 a b c d ≠ 0)
    (hh3 : glapH3 a b c d ≠ 0) (hdenom : ∀ ξ ∈ Icc (0 : ℝ) ρ,
      glapH1 a b c d η * Real.exp (alleeK1 a b c d * ξ) + glapH3 a b c d ≠ 0) :
    alleeN1Var a b c d η ρ = alleeK2 a b c d * (∫ ξ in (0 : ℝ)..ρ,
        Real.exp (alleeK1 a b c d * (ρ - ξ)) *
          (glapH1 a b c d η * Real.exp (alleeK1 a b c d * ξ) + glapH3 a b c d)⁻¹) -
      alleeK3 a b * (∫ ξ in (0 : ℝ)..ρ, Real.exp (alleeK1 a b c d * (ρ - ξ)) *
        (glapH1 a b c d η * Real.exp (alleeK1 a b c d * ξ) + glapH2 a b c d) ^ 2) := by
  rw [alleeN1Var_apply, ← integral_conv_glapA0 hρ hk1 hh3 hdenom, ← integral_conv_glapB0 hk1]

/-- Convolution integral representation of `glapN1` under endpoint admissibility. -/
theorem IsGenLaplaceKernel.glapN1_eq_conv {T : ℝ → ℝ → ℝ} {α a b c d η t : ℝ}
    (hK : IsGenLaplaceKernel T α) (ht : 0 ≤ t) (hk1 : alleeK1 a b c d ≠ 0)
    (hh3 : glapH3 a b c d ≠ 0) (h0 : 0 < glapH1 a b c d η + glapH3 a b c d)
    (hpos : 0 < glapH1 a b c d η + glapH3 a b c d * genEigenfunc T α (-alleeK1 a b c d) t) :
    glapN1 T α a b c d η t = alleeK2 a b c d * (∫ ξ in (0 : ℝ)..(genTimeScale T α t),
        Real.exp (alleeK1 a b c d * (genTimeScale T α t - ξ)) *
          (glapH1 a b c d η * Real.exp (alleeK1 a b c d * ξ) + glapH3 a b c d)⁻¹) -
      alleeK3 a b * (∫ ξ in (0 : ℝ)..(genTimeScale T α t),
        Real.exp (alleeK1 a b c d * (genTimeScale T α t - ξ)) *
          (glapH1 a b c d η * Real.exp (alleeK1 a b c d * ξ) + glapH2 a b c d) ^ 2) := by
  rw [glapN1_apply]; exact alleeN1Var_eq_conv (hK.genTimeScale_nonneg ht) hk1 hh3 fun ξ hξ ↦
    (pos_exp_Icc_of_endpoints h0 (by simpa [genEigenfunc_apply] using hpos) ξ hξ).ne'

/-- Derivative of `alleeN1Var` with respect to `ρ`. -/
theorem hasDerivAt_alleeN1Var {a b c d η ρ : ℝ}
    (hk1 : alleeK1 a b c d ≠ 0) (hh3 : glapH3 a b c d ≠ 0)
    (h0 : glapH1 a b c d η + glapH3 a b c d ≠ 0)
    (hdenom : glapH1 a b c d η + glapH3 a b c d * Real.exp (-alleeK1 a b c d * ρ) ≠ 0) :
    HasDerivAt (alleeN1Var a b c d η) (alleeK1 a b c d * alleeN1Var a b c d η ρ +
      alleeK2 a b c d * (alleeN0Var a b c d η ρ + d)⁻¹ -
      alleeK3 a b * (alleeN0Var a b c d η ρ) ^ 2) ρ := by
  set k1 := alleeK1 a b c d; set h1 := glapH1 a b c d η
  set h2 := glapH2 a b c d; set h3 := glapH3 a b c d
  let φA : ℝ → ℝ := fun r ↦ (Real.exp (k1 * r) - 1) / (k1 * h3) + (h1 * Real.exp (k1 * r)) /
    (k1 * h3 ^ 2) * Real.log ((h1 + h3 * Real.exp (-k1 * r)) / (h1 + h3))
  let φB : ℝ → ℝ := fun r ↦ (h1 ^ 2 / k1) * (Real.exp (2 * k1 * r) - Real.exp (k1 * r)) +
    2 * h1 * h2 * r * Real.exp (k1 * r) + (h2 ^ 2 / k1) * (Real.exp (k1 * r) - 1)
  have hφA : HasDerivAt φA (k1 * φA ρ + (h1 * Real.exp (k1 * ρ) + h3)⁻¹) ρ := by
    refine ((((hasDerivAt_exp_mul k1 ρ).sub_const 1).div_const (k1 * h3)).fun_add
      ((((hasDerivAt_exp_mul k1 ρ).const_mul h1).div_const (k1 * h3 ^ 2)).fun_mul
        (((((hasDerivAt_exp_mul (-k1) ρ).const_mul h3).const_add h1).div_const
          (h1 + h3)).log (div_ne_zero hdenom h0)))).congr_deriv ?_
    dsimp [φA]; simp only [neg_mul, Real.exp_neg]
    have hden' : h1 + h3 * (Real.exp (k1 * ρ))⁻¹ ≠ 0 := by rwa [← Real.exp_neg, ← neg_mul]
    have hden2 : Real.exp (k1 * ρ) * h1 + h3 ≠ 0 := fun hz ↦ hden' <| by
      rw [← mul_zero (Real.exp (k1 * ρ))⁻¹, ← hz]; field_simp [Real.exp_ne_zero _]
    field_simp [hk1, hh3, h0, hden', hden2, Real.exp_ne_zero (k1 * ρ)]; ring
  have hφB : HasDerivAt φB (k1 * φB ρ + (h1 * Real.exp (k1 * ρ) + h2) ^ 2) ρ := by
    refine (((((hasDerivAt_exp_mul (2 * k1) ρ).fun_sub (hasDerivAt_exp_mul k1 ρ)).const_mul
      (h1 ^ 2 / k1)).fun_add (((hasDerivAt_id ρ).const_mul (2 * h1 * h2)).fun_mul
        (hasDerivAt_exp_mul k1 ρ))).fun_add
      (((hasDerivAt_exp_mul k1 ρ).sub_const 1).const_mul (h2 ^ 2 / k1))).congr_deriv ?_
    dsimp [φB]; simp only [mul_one, show 2 * k1 * ρ = k1 * ρ + k1 * ρ by ring, Real.exp_add]
    field_simp [hk1]; ring
  refine (show (fun r ↦ alleeK2 a b c d * φA r - alleeK3 a b * φB r) = alleeN1Var a b c d η by
    ext r; rw [alleeN1Var_apply]) ▸ ((hφA.const_mul _).fun_sub (hφB.const_mul _)).congr_deriv ?_
  dsimp [φA, φB]; rw [alleeN0Var_apply, add_assoc _ _ d, ← glapH3_eq_glapH2_add]; ring

/-- Linear correction ODE satisfied by `N₁` on `(0, ∞)`. -/
theorem IsGenLaplaceKernel.hasGenDerivWithinAt_glapN1
    {T : ℝ → ℝ → ℝ} {α a b c d η t : ℝ} (hK : IsGenLaplaceKernel T α) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (ht : 0 < t) (hk1 : alleeK1 a b c d ≠ 0) (hh3 : glapH3 a b c d ≠ 0)
    (h0 : glapH1 a b c d η + glapH3 a b c d ≠ 0)
    (hdenom : glapH1 a b c d η + glapH3 a b c d * genEigenfunc T α (-alleeK1 a b c d) t ≠ 0) :
    HasGenDerivWithinAt T α (glapN1 T α a b c d η)
      (alleeK1 a b c d * glapN1 T α a b c d η t + alleeK2 a b c d * glapA0 T α a b c d η t -
        alleeK3 a b * glapB0 T α a b c d η t) (Ioi 0) t := by
  have hcomp : HasDerivAt (glapN1 T α a b c d η) _ t := (hasDerivAt_alleeN1Var hk1 hh3 h0
    (by simpa [genEigenfunc_apply] using hdenom)).comp t (hK.hasDerivAt_genTimeScale ht)
  have hT := hK.pos_on_Ioi t ht
  rw [hasGenDerivWithinAt_iff_hasDerivWithinAt hα0 hα1 (convex_Ioi 0)
    ⟨1, by simp, 2, by simp, by norm_num⟩ ht hT]
  convert hcomp.hasDerivWithinAt (s := Ioi 0) using 1
  rw [glapN1_apply, glapA0_apply, glapB0_apply, glapN0_apply]; field_simp [hT.ne']

/-- Linear ODE satisfied by `N₀` on `(0, ∞)`. -/
theorem IsGenLaplaceKernel.hasGenDerivWithinAt_glapN0
    {T : ℝ → ℝ → ℝ} {α a b c d η t : ℝ} (hK : IsGenLaplaceKernel T α) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (ht : 0 < t) (hk1 : alleeK1 a b c d ≠ 0) :
    HasGenDerivWithinAt T α (glapN0 T α a b c d η)
      (alleeK1 a b c d * glapN0 T α a b c d η t - alleeK4 a b c d) (Ioi 0) t := by
  have hcomb := hasGenDerivWithinAt_linear_comb (a := glapH1 a b c d η) (b := 1)
    (hK.hasGenDerivWithinAt_genEigenfunc (c := alleeK1 a b c d) hα0 hα1 ht)
    (hasGenDerivWithinAt_const (T := T) hα0 (glapH2 a b c d) (Ioi 0) t)
  have hfn : (fun r ↦ glapH1 a b c d η * genEigenfunc T α (alleeK1 a b c d) r +
      1 * glapH2 a b c d) = glapN0 T α a b c d η := by ext r; simp [glapN0_eq_genEigenfunc]
  rw [hfn] at hcomb
  convert hcomb using 1; rw [glapN0_eq_genEigenfunc, glapH2_apply]; field_simp [hk1]; ring

/-- Linearized residual ODE satisfied by `S₁ = N₀ + N₁` on `(0, ∞)`. -/
theorem IsGenLaplaceKernel.hasGenDerivWithinAt_glapS1
    {T : ℝ → ℝ → ℝ} {α a b c d η t : ℝ} (hK : IsGenLaplaceKernel T α) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (ht : 0 < t) (hk1 : alleeK1 a b c d ≠ 0) (hh3 : glapH3 a b c d ≠ 0)
    (h0 : glapH1 a b c d η + glapH3 a b c d ≠ 0)
    (hdenom : glapH1 a b c d η + glapH3 a b c d * genEigenfunc T α (-alleeK1 a b c d) t ≠ 0) :
    HasGenDerivWithinAt T α (glapS1 T α a b c d η)
      (alleeK1 a b c d * glapS1 T α a b c d η t + alleeK2 a b c d * glapA0 T α a b c d η t -
        alleeK3 a b * glapB0 T α a b c d η t - alleeK4 a b c d) (Ioi 0) t := by
  have hcomb := hasGenDerivWithinAt_linear_comb (a := 1) (b := 1)
    (hK.hasGenDerivWithinAt_glapN0 (a := a) (b := b) (c := c) (d := d) (η := η) hα0 hα1 ht hk1)
    (hK.hasGenDerivWithinAt_glapN1 hα0 hα1 ht hk1 hh3 h0 hdenom)
  have hfn : (fun r ↦ 1 * glapN0 T α a b c d η r + 1 * glapN1 T α a b c d η r) =
      glapS1 T α a b c d η := by ext r; simp [glapS1_eq_add]
  rw [hfn] at hcomb
  convert hcomb using 1; rw [glapS1_eq_add]; ring

/-- `alleeN1Var` is `C¹` at every `ρ` where `h₁ + h₃ * exp(-k₁ * ρ) ≠ 0`. -/
theorem contDiffAt_alleeN1Var {a b c d η ρ : ℝ} (h0 : glapH1 a b c d η + glapH3 a b c d ≠ 0)
    (hdenom : glapH1 a b c d η + glapH3 a b c d * Real.exp (-alleeK1 a b c d * ρ) ≠ 0) :
    ContDiffAt ℝ 1 (alleeN1Var a b c d η) ρ := by
  rw [alleeN1Var_def]
  have he (k : ℝ) : ContDiff ℝ 1 fun r ↦ Real.exp (k * r) := by fun_prop
  exact (contDiffAt_const.mul ((((he _).sub contDiff_const).div_const _).contDiffAt.add
    (((contDiff_const.mul (he _)).div_const _).contDiffAt.mul
      (((contDiff_const.add (contDiff_const.mul (he _))).div_const _).contDiffAt.log
        (div_ne_zero hdenom h0))))).sub (contDiffAt_const.mul (((contDiff_const.mul
    ((he _).sub (he _))).add ((contDiff_const.mul contDiff_id).mul (he _))).add
    (contDiff_const.mul ((he _).sub contDiff_const))).contDiffAt)

/-- Local absolute continuity of `glapN1` on `[0, ∞)` when `h₁ + h₃ * E_α(-k₁, t) ≠ 0`. -/
theorem IsGenLaplaceKernel.locallyAbsolutelyContinuousOn_glapN1
    {T : ℝ → ℝ → ℝ} {α a b c d η : ℝ} (hK : IsGenLaplaceKernel T α)
    (h0 : glapH1 a b c d η + glapH3 a b c d ≠ 0) (hdenom : ∀ t ∈ Ici (0 : ℝ),
      glapH1 a b c d η + glapH3 a b c d * genEigenfunc T α (-alleeK1 a b c d) t ≠ 0) :
    LocallyAbsolutelyContinuousOn (glapN1 T α a b c d η) (Ici 0) := by
  rw [locallyAbsolutelyContinuousOn_iff]; intro u v huv hsub
  have hu0 : 0 ≤ u := mem_Ici.mp (hsub ⟨le_rfl, huv⟩)
  have hx_0v : AbsolutelyContinuousOnInterval (genTimeScale T α) 0 v := by
    simpa only [genTimeScale_def] using
      IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral'
        (hK.intervalIntegrable_inv (hu0.trans huv)) left_mem_uIcc
  rw [glapN1_def]; refine (hx_0v.mono (uIcc_subset_uIcc ((uIcc_of_le (hu0.trans huv)).symm ▸
    ⟨hu0, huv⟩) right_mem_uIcc)).comp_of_contDiffAt (φ := alleeN1Var a b c d η) ?_
  rintro y ⟨t, ht, rfl⟩; rw [uIcc_of_le huv] at ht
  exact contDiffAt_alleeN1Var h0 (by simpa [genEigenfunc_apply] using hdenom t (hsub ht))

/-- Generalized Laplace transform identity for `glapN1` under `HasGenLaplace` assumptions. -/
theorem IsGenLaplaceKernel.genLaplace_glapN1_of_hasGenLaplace
    {T : ℝ → ℝ → ℝ} {α a b c d η : ℝ} {s : ℂ} (hK : IsGenLaplaceKernel T α) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hk1 : alleeK1 a b c d ≠ 0) (hh3 : glapH3 a b c d ≠ 0)
    (h0 : glapH1 a b c d η + glapH3 a b c d ≠ 0) (hdenom : ∀ t ∈ Ici (0 : ℝ),
      glapH1 a b c d η + glapH3 a b c d * genEigenfunc T α (-alleeK1 a b c d) t ≠ 0)
    (hN1_lap : HasGenLaplace T α (glapN1 T α a b c d η) s)
    (hA0_lap : HasGenLaplace T α (glapA0 T α a b c d η) s)
    (hB0_lap : HasGenLaplace T α (glapB0 T α a b c d η) s) (hs_ne : s ≠ (alleeK1 a b c d : ℂ)) :
    genLaplace T α (glapN1 T α a b c d η) s =
      ((alleeK2 a b c d : ℂ) / (s - (alleeK1 a b c d : ℂ))) *
          genLaplace T α (glapA0 T α a b c d η) s -
        ((alleeK3 a b : ℂ) / (s - (alleeK1 a b c d : ℂ))) *
          genLaplace T α (glapB0 T α a b c d η) s := by
  have hode : ∀ t ∈ Ioi (0 : ℝ), HasGenDerivWithinAt T α (glapN1 T α a b c d η)
      (alleeK1 a b c d * glapN1 T α a b c d η t + alleeK2 a b c d * glapA0 T α a b c d η t -
        alleeK3 a b * glapB0 T α a b c d η t) (Ici 0) t := fun t ht ↦
    (hasGenDerivWithinAt_Ici_iff_Ioi ht).mpr
      (hK.hasGenDerivWithinAt_glapN1 hα0 hα1 ht hk1 hh3 h0 (hdenom t ht.le))
  have h12 := hasGenLaplace_linear_comb (c := alleeK1 a b c d) (k := alleeK2 a b c d)
    hN1_lap hA0_lap
  have h123 := hasGenLaplace_linear_comb (c := 1) (k := -alleeK3 a b) h12 hB0_lap
  have hlg := hK.genLaplace_genDerivWithin hα0 hα1
    (hK.locallyAbsolutelyContinuousOn_glapN1 h0 hdenom) hN1_lap
    (hasGenLaplace_iff.mpr <| (hasGenLaplace_iff.mp h123).congr_fun
      (fun t ht ↦ by rw [(hode t ht).genDerivWithin]; push_cast; ring) measurableSet_Ioi)
  have hder : genLaplace T α (genDerivWithin T α (glapN1 T α a b c d η) (Ici 0)) s =
      genLaplace T α (fun t ↦ 1 * (alleeK1 a b c d * glapN1 T α a b c d η t + alleeK2 a b c d *
        glapA0 T α a b c d η t) + (-alleeK3 a b) * glapB0 T α a b c d η t) s := by
    simp only [genLaplace_apply]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [(hode t ht).genDerivWithin]; push_cast; ring
  rw [glapN1_zero, hder, genLaplace_linear_comb h12 hB0_lap,
    genLaplace_linear_comb hN1_lap hA0_lap] at hlg
  push_cast at hlg; have hsk1 := sub_ne_zero.mpr hs_ne
  apply mul_left_cancel₀ hsk1; field_simp [hsk1]; linear_combination -hlg

/-- `HasGenLaplace` for `glapA0` when `0 ≤ h₁`, `0 < h₃`, and `0 < Re(s)`. -/
theorem IsGenLaplaceKernel.hasGenLaplace_glapA0_of_nonneg
    {T : ℝ → ℝ → ℝ} {α a b c d η : ℝ} {s : ℂ} (hK : IsGenLaplaceKernel T α)
    (hh1 : 0 ≤ glapH1 a b c d η) (hh3 : 0 < glapH3 a b c d) (hs : 0 < s.re) :
    HasGenLaplace T α (glapA0 T α a b c d η) s := by
  let φ : ℝ → ℝ := fun r ↦
    (glapH1 a b c d η * Real.exp (alleeK1 a b c d * r) + glapH3 a b c d)⁻¹
  have hfn : glapA0 T α a b c d η = fun t ↦ φ (genTimeScale T α t) := by
    ext t; dsimp [φ]; rw [glapA0_apply, glapN0_apply, alleeN0Var_apply, glapH3_eq_glapH2_add]
    ring_nf
  rw [hfn, hK.hasGenLaplace_comp_genTimeScale_iff φ s]; dsimp only [φ]
  refine integrableOn_cexp_mul_of_norm_le (c := 0) (C := (glapH3 a b c d)⁻¹) hs
    (ContinuousOn.inv₀ (by fun_prop) fun r _ ↦ by positivity) fun r (_ : 0 < r) ↦ ?_
  rw [abs_of_nonneg (by positivity), zero_mul, Real.exp_zero, mul_one]
  exact inv_anti₀ hh3 (le_add_of_nonneg_left (by positivity))

/-- `HasGenLaplace` for `glapB0` when `max 0 (max k₁ (2 * k₁)) < Re(s)`. -/
theorem IsGenLaplaceKernel.hasGenLaplace_glapB0
    {T : ℝ → ℝ → ℝ} {α a b c d η : ℝ} {s : ℂ} (hK : IsGenLaplaceKernel T α)
    (hs : max 0 (max (alleeK1 a b c d) (2 * alleeK1 a b c d)) < s.re) :
    HasGenLaplace T α (glapB0 T α a b c d η) s := by
  rcases max_lt_iff.mp hs with ⟨hs0, hs12⟩; rcases max_lt_iff.mp hs12 with ⟨hs1, hs2⟩
  have h123 := hasGenLaplace_linear_comb (c := 1) (k := glapH2 a b c d ^ 2)
    (hasGenLaplace_linear_comb (c := glapH1 a b c d η ^ 2) (k := 2 * glapH1 a b c d η *
      glapH2 a b c d) (hK.hasGenLaplace_genEigenfunc hs2) (hK.hasGenLaplace_genEigenfunc hs1))
    (hK.hasGenLaplace_const_one hs0)
  rw [hasGenLaplace_iff] at h123 ⊢; refine h123.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [glapB0_eq, genEigenfunc_apply, genEigenfunc_apply, two_mul, add_mul,
    Real.exp_add, sq]; push_cast; ring

/-- `HasGenLaplace` for `glapN1` when `0 ≤ h₁`, `0 < h₃`, `0 < k₁`, and `2 * k₁ < Re(s)`. -/
theorem IsGenLaplaceKernel.hasGenLaplace_glapN1_of_nonneg
    {T : ℝ → ℝ → ℝ} {α a b c d η : ℝ} {s : ℂ} (hK : IsGenLaplaceKernel T α)
    (hh1 : 0 ≤ glapH1 a b c d η) (hh3 : 0 < glapH3 a b c d) (hk1 : 0 < alleeK1 a b c d)
    (hs : 2 * alleeK1 a b c d < s.re) : HasGenLaplace T α (glapN1 T α a b c d η) s := by
  rw [glapN1_def, hK.hasGenLaplace_comp_genTimeScale_iff]
  set k1 := alleeK1 a b c d; set k2 := alleeK2 a b c d; set k3 := alleeK3 a b
  set h1 := glapH1 a b c d η; set h2 := glapH2 a b c d; set h3 := glapH3 a b c d
  have he0 := integrableOn_cexp_mul_exp_real s (c := 0) (by linarith : (0 : ℝ) < s.re)
  have he1 := integrableOn_cexp_mul_exp_real s (c := k1) (by linarith)
  have he2 := integrableOn_cexp_mul_exp_real s (c := 2 * k1) hs
  have heid := integrableOn_cexp_mul_id_exp_real s (c := k1) (by linarith)
  have hlog := integrableOn_cexp_mul_exp_log s hh1 hh3 hk1 (by linarith)
  have htot := ((((he1.sub he0).const_mul ((k2 / (k1 * h3) : ℝ) : ℂ)).add
    (hlog.const_mul (k2 : ℂ))).sub ((((he2.sub he1).const_mul ((k3 * (h1 ^ 2 / k1) : ℝ) : ℂ)).add
      (heid.const_mul ((k3 * (2 * h1 * h2) : ℝ) : ℂ))).add
      ((he1.sub he0).const_mul ((k3 * (h2 ^ 2 / k1) : ℝ) : ℂ))))
  refine IntegrableOn.congr_fun htot (fun r _ ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.sub_apply, Pi.add_apply]; rw [alleeN1Var_apply]
  simp only [zero_mul, Real.exp_zero, mul_left_comm (_ : ℂ) (Complex.exp (-s * (r : ℂ))),
    ← Complex.ofReal_mul, ← mul_add, ← mul_sub, ← Complex.ofReal_add, ← Complex.ofReal_sub]
  congr 2; ring

/-- Laplace transform identity for `glapN1` when parameters are positive and `0 ≤ h₁`. -/
theorem IsGenLaplaceKernel.genLaplace_glapN1
    {T : ℝ → ℝ → ℝ} {α a b c d η : ℝ} {s : ℂ} (hK : IsGenLaplaceKernel T α) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hh1 : 0 ≤ glapH1 a b c d η) (hs : 2 * alleeK1 a b c d < s.re) :
    HasGenLaplace T α (glapN1 T α a b c d η) s ∧ HasGenLaplace T α (glapA0 T α a b c d η) s ∧
      HasGenLaplace T α (glapB0 T α a b c d η) s ∧ genLaplace T α (glapN1 T α a b c d η) s =
        ((alleeK2 a b c d : ℂ) / (s - (alleeK1 a b c d : ℂ))) *
          genLaplace T α (glapA0 T α a b c d η) s -
        ((alleeK3 a b : ℂ) / (s - (alleeK1 a b c d : ℂ))) *
          genLaplace T α (glapB0 T α a b c d η) s := by
  have hk1 := alleeK1_pos ha hb hc hd; have hh3 := glapH3_pos ha hb hc hd
  have hN1 := hK.hasGenLaplace_glapN1_of_nonneg hh1 hh3 hk1 hs
  have hA0 := hK.hasGenLaplace_glapA0_of_nonneg hh1 hh3 (by linarith)
  have hB0 := hK.hasGenLaplace_glapB0 (η := η) (max_lt (by linarith) (max_lt (by linarith) hs))
  refine ⟨hN1, hA0, hB0, hK.genLaplace_glapN1_of_hasGenLaplace hα0 hα1 hk1.ne' hh3.ne'
    (by linarith) (fun t _ ↦ by positivity [genEigenfunc_pos T α (-alleeK1 a b c d) t])
    hN1 hA0 hB0 (fun h ↦ by rw [h, Complex.ofReal_re] at hs; linarith)⟩

end ExplicitComponents

end Papers.arxiv_2606_18291
