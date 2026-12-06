module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariadna Ribes Metidieri, Béatrice Bonga,
   Badri Krishnan, José Luis Jaramillo, "Universality in the Transition from Inspiral to Plunge
   for Extreme-Mass-Ratio-Inspirals: High-Accuracy Analytic Solutions and Catastrophe Theory",
   arXiv:2606.13786 (v2), https://arxiv.org/abs/2606.13786. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PainleveI.Defs
public import PaperLib.Analysis.PainleveI.Tritronquee

import PaperLib.Analysis.ODE.PainleveI.ComplexTritronquee
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Algebra.Polynomial

/-!
# Painlevé I Tritronquée Solution, Residuals, and Adali–Tanveer Approximation

Formalization of Sec. III.A, Sec. III.B, and Appendix A of
`arXiv:2606.13786v2` (Ribes Metidieri, Bonga, Krishnan, Jaramillo).

## Main declarations

- **Normalizations & 5-fold symmetry**: `IsTransitionPIOn`, `IsStandardPIOn`,
  `isStandardPIOn_iff_isPainleveIOn`, `isTransitionPIOn_iff_isPainleveIOn`,
  `isTransitionPIOn_iff_isPainleveIOn_of_solution`, `isTransitionPIOn_iff_isStandardPIOn`,
  `IsComplexStandardPIOn`, `isComplexStandardPIOn_rot`, `exists_isComplexStandardPIOn_nonempty`.
- **Real tritronquée**: `transitionTerm`, `HasTransitionAsympExpansion`,
  `exists_transition_tritronquee`, `not_exists_global_transitionPI`.
- **Residuals**: `piResidual`, `piFirstIntegralResidual`,
  `piResidual_eq_zero_of_isTransitionPIOn`,
  `hasDerivAt_piFirstIntegralResidual_of_isTransitionPIOn`,
  `piFirstIntegralResidual_const_on_open`, `piFirstIntegralResidual_eq_zero_of_basepoint`.
- **Adali–Tanveer approximation & App. A**: `approxPoleT0`, `regionR1`, `regionR2`,
  `regionR3Complex`, `regionR4`, `xAsymp`, `xAsymp_eq_sum_transitionTerm`,
  `piResidual_xAsymp_eq`, `piResidual_xAsymp_isBigO`, `w0Kernel`, `wTilde0`,
  `integrableOn_wTilde0_integrand`, `chebyshevCoordR2`, `polyP2`,
  `image_chebyshevCoordR2_regionR2`, `laurentPoleCoeff`, `c2AdaliTanveer`, `polyP3`,
  `polyP3Complex`, `approxTritronquee`, `approxTritronqueeComplex`,
  `tendsto_approxTritronquee_add_pole`, `piResidual_approxTritronquee_isBigO`.
- **Eq. (A2) counterexample & repair**: `printedPolePartialSum`, `repairedPolePartialSum`,
  `erratum_eqA2_counterexample`, `repairedPolePartialSum_ode_isBigO`.

## Source correspondence

- `main.tex:415-417, 457-478`, Eqs. (25), (29)–(30): Painlevé I normalizations and 5-fold symmetry.
- `main.tex:427-432, 488-490, 1175-1179`, Eqs. (26), (31), (A1): real tritronquée existence
  and early-time asymptotics via `ODE.exists_painleveI_negExpansion`.
- `main.tex:623-634`, Eqs. (42a)–(42b): ODE and first-integral residuals.
- `main.tex:501-555, 1195-1235`, Eqs. (34)–(41), (A3)–(A6): Adali–Tanveer analytic
  approximation `approxTritronquee`, `xAsymp`, `w0Kernel`, `wTilde0`, `polyP2`, `polyP3`.
- `main.tex:1184-1211`, Eqs. (A2), (A4): `printedPolePartialSum`, `repairedPolePartialSum`.

## Formalization notes

- **Eq. (A2) (`main.tex:1188`)**: Printed `- 6^{2/5}` leaves nonzero ODE residual limit
  `(1 + 6^{1/5}) T_{\mathrm{pole}}` (`erratum_eqA2_counterexample`); `+ 6^{1/5}` yields
  `O((T - T_{\mathrm{pole}})^{N+1})` (`repairedPolePartialSum_ode_isBigO`).
- **Region `R₄` (Eq. (40), `main.tex:551`)**: Printed `-6^{1/5} \cdot 7/10` omits `T_0` matching
  `R₂` (`main.tex:515`, Figs. 3 and 5); `regionR4` uses `approxPoleT0 - 6^{1/5} * 7/10`.
-/

public section

namespace Papers.arxiv_2606_13786

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Painlevé I Normalizations, Equivalence, and 5-Fold Symmetry -/

section Normalizations

/-- Classical $C^2$ solution of $X''(T) = -X(T)^2 - T$ on an open set `s ⊆ ℝ`. -/
def IsTransitionPIOn (X : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 2 X s ∧ ∀ T ∈ s, deriv (deriv X) T = -(X T) ^ 2 - T

lemma isTransitionPIOn_def (X : ℝ → ℝ) (s : Set ℝ) : IsTransitionPIOn X s =
    (IsOpen s ∧ ContDiffOn ℝ 2 X s ∧ ∀ T ∈ s, deriv (deriv X) T = -(X T) ^ 2 - T) := by rfl

@[simp, grind =] lemma isTransitionPIOn_iff {X : ℝ → ℝ} {s : Set ℝ} : IsTransitionPIOn X s ↔
    IsOpen s ∧ ContDiffOn ℝ 2 X s ∧ ∀ T ∈ s, deriv (deriv X) T = -(X T) ^ 2 - T := by rfl

theorem IsTransitionPIOn.isOpen {X : ℝ → ℝ} {s : Set ℝ} (hX : IsTransitionPIOn X s) :
    IsOpen s := hX.1

theorem IsTransitionPIOn.contDiffOn {X : ℝ → ℝ} {s : Set ℝ} (hX : IsTransitionPIOn X s) :
    ContDiffOn ℝ 2 X s := hX.2.1

theorem IsTransitionPIOn.deriv_deriv_eq {X : ℝ → ℝ} {s : Set ℝ} (hX : IsTransitionPIOn X s)
    {T : ℝ} (hT : T ∈ s) : deriv (deriv X) T = -(X T) ^ 2 - T := hX.2.2 T hT

theorem IsTransitionPIOn.differentiableAt {X : ℝ → ℝ} {s : Set ℝ} (hX : IsTransitionPIOn X s)
    {T : ℝ} (hT : T ∈ s) : DifferentiableAt ℝ X T :=
  (hX.contDiffOn.contDiffAt (hX.isOpen.mem_nhds hT)).differentiableAt (by norm_num)

theorem IsTransitionPIOn.differentiableAt_deriv {X : ℝ → ℝ} {s : Set ℝ}
    (hX : IsTransitionPIOn X s) {T : ℝ} (hT : T ∈ s) : DifferentiableAt ℝ (deriv X) T :=
  ((hX.contDiffOn.deriv_of_isOpen hX.isOpen (m := 1) (by norm_num)).contDiffAt
    (hX.isOpen.mem_nhds hT)).differentiableAt one_ne_zero

theorem IsTransitionPIOn.mono {X : ℝ → ℝ} {s t : Set ℝ} (hX : IsTransitionPIOn X t)
    (hst : s ⊆ t) (hs : IsOpen s) : IsTransitionPIOn X s :=
  ⟨hs, hX.contDiffOn.mono hst, fun _ hT ↦ hX.deriv_deriv_eq (hst hT)⟩

/-- Classical $C^2$ solution of $y''(x) = 6 y(x)^2 + x$ on an open set `s ⊆ ℝ`. -/
def IsStandardPIOn (y : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 2 y s ∧ ∀ x ∈ s, deriv (deriv y) x = 6 * (y x) ^ 2 + x

lemma isStandardPIOn_def (y : ℝ → ℝ) (s : Set ℝ) : IsStandardPIOn y s =
    (IsOpen s ∧ ContDiffOn ℝ 2 y s ∧ ∀ x ∈ s, deriv (deriv y) x = 6 * (y x) ^ 2 + x) := by rfl

@[simp, grind =] lemma isStandardPIOn_iff {y : ℝ → ℝ} {s : Set ℝ} : IsStandardPIOn y s ↔
    IsOpen s ∧ ContDiffOn ℝ 2 y s ∧ ∀ x ∈ s, deriv (deriv y) x = 6 * (y x) ^ 2 + x := by rfl

private lemma deriv_deriv_scale_mul {f : ℝ → ℝ} {t : Set ℝ} (ht : IsOpen t)
    (hf : ContDiffOn ℝ 2 f t) (α γ : ℝ) {x : ℝ} (hx : γ * x ∈ t) :
    deriv (deriv (fun z : ℝ ↦ α * f (γ * z))) x = α * γ ^ 2 * deriv (deriv f) (γ * x) := by
  have ht_pre : IsOpen ((fun z : ℝ ↦ γ * z) ⁻¹' t) :=
    ht.preimage (continuous_const.mul continuous_id)
  have h1 : ∀ z ∈ (fun z : ℝ ↦ γ * z) ⁻¹' t,
      deriv (fun w : ℝ ↦ α * f (γ * w)) z = α * γ * deriv f (γ * z) := fun z hz ↦ by
    have hfd : DifferentiableAt ℝ f (γ * z) :=
      (hf.contDiffAt (ht.mem_nhds hz)).differentiableAt (by norm_num)
    have hd := (hfd.hasDerivAt.comp z
      ((hasDerivAt_id z).const_mul γ |>.congr_deriv (mul_one γ))).const_mul α
    dsimp only [Function.comp_def] at hd
    rw [hd.deriv]; ring
  have heq : deriv (fun w : ℝ ↦ α * f (γ * w)) =ᶠ[𝓝 x] fun z ↦ α * γ * deriv f (γ * z) :=
    eventuallyEq_iff_exists_mem.mpr ⟨_, ht_pre.mem_nhds hx, h1⟩
  have hf' : DifferentiableAt ℝ (deriv f) (γ * x) :=
    ((hf.deriv_of_isOpen ht (m := 1) (by norm_num)).contDiffAt
      (ht.mem_nhds hx)).differentiableAt one_ne_zero
  have hd2 := ((hf'.hasDerivAt.comp x
    ((hasDerivAt_id x).const_mul γ |>.congr_deriv (mul_one γ))).const_mul (α * γ))
  dsimp only [Function.comp_def] at hd2
  rw [(hd2.congr_of_eventuallyEq heq).deriv]; ring

private lemma isQuadODE_scale_iff (y : ℝ → ℝ) (t : Set ℝ) {α γ c₁ c₂ d₁ d₂ : ℝ}
    (hα : α ≠ 0) (hγ : γ ≠ 0) (hc1 : α * γ ^ 2 * c₁ = d₁ * α ^ 2) (hc2 : α * γ ^ 3 * c₂ = d₂) :
    (IsOpen ((fun T : ℝ ↦ γ * T) ⁻¹' t) ∧
      ContDiffOn ℝ 2 (fun T : ℝ ↦ α * y (γ * T)) ((fun T : ℝ ↦ γ * T) ⁻¹' t) ∧
      ∀ T ∈ (fun T : ℝ ↦ γ * T) ⁻¹' t,
        deriv (deriv (fun z ↦ α * y (γ * z))) T = d₁ * (α * y (γ * T)) ^ 2 + d₂ * T) ↔
      (IsOpen t ∧ ContDiffOn ℝ 2 y t ∧ ∀ x ∈ t, deriv (deriv y) x = c₁ * (y x) ^ 2 + c₂ * x) := by
  have hpre : (fun x : ℝ ↦ γ⁻¹ * x) ⁻¹' ((fun T : ℝ ↦ γ * T) ⁻¹' t) = t := by ext x; simp [hγ]
  have hinv : (fun x : ℝ ↦ α⁻¹ * (α * y (γ * (γ⁻¹ * x)))) = y := by ext x; simp [hα, hγ]
  constructor
  · rintro ⟨ht_pre, hv, hode⟩
    have ht : IsOpen t := by
      rw [← hpre]; exact ht_pre.preimage (continuous_const.mul continuous_id)
    have hy : ContDiffOn ℝ 2 y t := by
      have hc : ContDiffOn ℝ 2 (fun x : ℝ ↦ α⁻¹ * (α * y (γ * (γ⁻¹ * x))))
          ((fun x : ℝ ↦ γ⁻¹ * x) ⁻¹' ((fun T : ℝ ↦ γ * T) ⁻¹' t)) :=
        (contDiff_const (c := α⁻¹)).contDiffOn.mul
          (hv.comp (contDiff_const.mul contDiff_id).contDiffOn fun _ hx ↦ hx)
      rwa [hinv, hpre] at hc
    refine ⟨ht, hy, fun x hx ↦ ?_⟩
    have hx' : γ * (γ⁻¹ * x) ∈ t := by rwa [mul_inv_cancel_left₀ hγ]
    have h1 := hode (γ⁻¹ * x) hx'
    have h2 := deriv_deriv_scale_mul ht hy α γ hx'
    rw [mul_inv_cancel_left₀ hγ] at h1 h2
    apply mul_left_cancel₀ (mul_ne_zero hα (pow_ne_zero 2 hγ))
    calc α * γ ^ 2 * deriv (deriv y) x
      _ = d₁ * α ^ 2 * (y x) ^ 2 + d₂ * γ⁻¹ * x := by linear_combination h2.symm.trans h1
      _ = α * γ ^ 2 * (c₁ * (y x) ^ 2 + c₂ * x) := by rw [← hc1, ← hc2]; field_simp
  · rintro ⟨ht, hy, hode⟩
    refine ⟨ht.preimage (continuous_const.mul continuous_id),
      contDiff_const.contDiffOn.mul
        (hy.comp (contDiff_const.mul contDiff_id).contDiffOn fun _ hx ↦ hx),
      fun T hT ↦ ?_⟩
    rw [deriv_deriv_scale_mul ht hy α γ hT, hode (γ * T) hT]
    calc α * γ ^ 2 * (c₁ * y (γ * T) ^ 2 + c₂ * (γ * T))
      _ = (α * γ ^ 2 * c₁) * y (γ * T) ^ 2 + (α * γ ^ 3 * c₂) * T := by ring
      _ = d₁ * (α * y (γ * T)) ^ 2 + d₂ * T := by rw [hc1, hc2]; ring

/-- Equivalence between `IsStandardPIOn y s` and `ODE.IsPainleveIOn` under `x ↦ -x`. -/
theorem isStandardPIOn_iff_isPainleveIOn (y : ℝ → ℝ) (s : Set ℝ) :
    IsStandardPIOn y s ↔ ODE.IsPainleveIOn (fun x ↦ y (-x)) (Neg.neg ⁻¹' s) := by
  have heq := (isQuadODE_scale_iff y s (α := 1) (γ := -1) (c₁ := 6) (c₂ := 1) (d₁ := 6) (d₂ := -1)
    one_ne_zero (by norm_num) (by norm_num) (by norm_num)).symm
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at heq
  rw [isStandardPIOn_iff, ODE.isPainleveIOn_iff]; exact heq

/-- Equivalence between `IsTransitionPIOn` and `ODE.IsPainleveIOn` under
$X(T) = -6^{3/5} y(-6^{-1/5} T)$. -/
theorem isTransitionPIOn_iff_isPainleveIOn (y : ℝ → ℝ) (t : Set ℝ) :
    IsTransitionPIOn
        (fun T ↦ -((6 : ℝ) ^ (3 / 5 : ℝ)) * y (-((6 : ℝ) ^ (-(1 / 5 : ℝ))) * T))
        ((fun T ↦ -((6 : ℝ) ^ (-(1 / 5 : ℝ))) * T) ⁻¹' t) ↔
      ODE.IsPainleveIOn y t := by
  have h6_1 : (6 : ℝ) ^ (3 / 5 : ℝ) * ((6 : ℝ) ^ (-(1 / 5 : ℝ))) ^ 2 * 6 =
      ((6 : ℝ) ^ (3 / 5 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
    nth_rw 2 [← Real.rpow_one (6 : ℝ)]
    rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
  have h6_2 : (6 : ℝ) ^ (3 / 5 : ℝ) * ((6 : ℝ) ^ (-(1 / 5 : ℝ))) ^ 3 = 1 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
    norm_num
  have heq := isQuadODE_scale_iff y t (α := -((6 : ℝ) ^ (3 / 5 : ℝ)))
    (γ := -((6 : ℝ) ^ (-(1 / 5 : ℝ)))) (c₁ := 6) (c₂ := -1) (d₁ := -1) (d₂ := -1)
    (neg_ne_zero.mpr (by positivity)) (neg_ne_zero.mpr (by positivity))
    (by linear_combination -h6_1) (by linear_combination -h6_2)
  simp only [neg_one_mul, ← sub_eq_add_neg] at heq
  rw [isTransitionPIOn_iff, ODE.isPainleveIOn_iff]; exact heq

/-- Inverse-direction equivalence expressing `IsTransitionPIOn X s` via `ODE.IsPainleveIOn`. -/
theorem isTransitionPIOn_iff_isPainleveIOn_of_solution (X : ℝ → ℝ) (s : Set ℝ) :
    IsTransitionPIOn X s ↔
      ODE.IsPainleveIOn
        (fun x ↦ -((6 : ℝ) ^ (-(3 / 5 : ℝ))) * X (-((6 : ℝ) ^ (1 / 5 : ℝ)) * x))
        ((fun x ↦ -((6 : ℝ) ^ (1 / 5 : ℝ)) * x) ⁻¹' s) := by
  let y : ℝ → ℝ := fun x ↦ -((6 : ℝ) ^ (-(3 / 5 : ℝ))) * X (-((6 : ℝ) ^ (1 / 5 : ℝ)) * x)
  let t : Set ℝ := (fun x ↦ -((6 : ℝ) ^ (1 / 5 : ℝ)) * x) ⁻¹' s
  have h6a : (6 : ℝ) ^ (3 / 5 : ℝ) * (6 : ℝ) ^ (-(3 / 5 : ℝ)) = 1 := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have h6b : (6 : ℝ) ^ (1 / 5 : ℝ) * (6 : ℝ) ^ (-(1 / 5 : ℝ)) = 1 := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have hX : (fun T ↦ -((6 : ℝ) ^ (3 / 5 : ℝ)) * y (-((6 : ℝ) ^ (-(1 / 5 : ℝ))) * T)) = X := by
    ext T; dsimp [y]
    rw [show -((6 : ℝ) ^ (1 / 5 : ℝ)) * (-((6 : ℝ) ^ (-(1 / 5 : ℝ))) * T) =
        ((6 : ℝ) ^ (1 / 5 : ℝ) * (6 : ℝ) ^ (-(1 / 5 : ℝ))) * T by ring, h6b, one_mul,
      show -((6 : ℝ) ^ (3 / 5 : ℝ)) * (-((6 : ℝ) ^ (-(3 / 5 : ℝ))) * X T) =
        ((6 : ℝ) ^ (3 / 5 : ℝ) * (6 : ℝ) ^ (-(3 / 5 : ℝ))) * X T by ring, h6a, one_mul]
  have hs : ((fun T ↦ -((6 : ℝ) ^ (-(1 / 5 : ℝ))) * T) ⁻¹' t) = s := by
    ext T; change -((6 : ℝ) ^ (1 / 5 : ℝ)) * (-((6 : ℝ) ^ (-(1 / 5 : ℝ))) * T) ∈ s ↔ T ∈ s
    rw [show -((6 : ℝ) ^ (1 / 5 : ℝ)) * (-((6 : ℝ) ^ (-(1 / 5 : ℝ))) * T) =
      ((6 : ℝ) ^ (1 / 5 : ℝ) * (6 : ℝ) ^ (-(1 / 5 : ℝ))) * T by ring, h6b, one_mul]
  have heq := isTransitionPIOn_iff_isPainleveIOn y t
  rwa [hX, hs] at heq

/-- Direct equivalence between `IsTransitionPIOn` and `IsStandardPIOn`. -/
theorem isTransitionPIOn_iff_isStandardPIOn (y : ℝ → ℝ) (s : Set ℝ) :
    IsTransitionPIOn
        (fun T ↦ -((6 : ℝ) ^ (3 / 5 : ℝ)) * y ((6 : ℝ) ^ (-(1 / 5 : ℝ)) * T))
        ((fun T ↦ (6 : ℝ) ^ (-(1 / 5 : ℝ)) * T) ⁻¹' s) ↔
      IsStandardPIOn y s := by
  rw [isStandardPIOn_iff_isPainleveIOn]
  have hpre : (fun T ↦ -((6 : ℝ) ^ (-(1 / 5 : ℝ))) * T) ⁻¹' (Neg.neg ⁻¹' s) =
      ((fun T ↦ (6 : ℝ) ^ (-(1 / 5 : ℝ)) * T) ⁻¹' s) := by ext T; simp [neg_mul]
  have hfun : (fun T ↦ -((6 : ℝ) ^ (3 / 5 : ℝ)) *
      (fun x ↦ y (-x)) (-((6 : ℝ) ^ (-(1 / 5 : ℝ))) * T)) =
      (fun T ↦ -((6 : ℝ) ^ (3 / 5 : ℝ)) * y ((6 : ℝ) ^ (-(1 / 5 : ℝ)) * T)) := by
    ext T; simp [neg_mul]
  rw [← hpre, ← hfun]
  exact isTransitionPIOn_iff_isPainleveIOn (fun x ↦ y (-x)) (Neg.neg ⁻¹' s)

/-- Holomorphic solution of $y''(z) = 6 y(z)^2 + z$ on an open set `s ⊆ ℂ`. -/
def IsComplexStandardPIOn (y : ℂ → ℂ) (s : Set ℂ) : Prop :=
  IsOpen s ∧ DifferentiableOn ℂ y s ∧ DifferentiableOn ℂ (deriv y) s ∧
    ∀ z ∈ s, deriv (deriv y) z = 6 * (y z) ^ 2 + z

lemma isComplexStandardPIOn_def (y : ℂ → ℂ) (s : Set ℂ) : IsComplexStandardPIOn y s =
    (IsOpen s ∧ DifferentiableOn ℂ y s ∧ DifferentiableOn ℂ (deriv y) s ∧
      ∀ z ∈ s, deriv (deriv y) z = 6 * (y z) ^ 2 + z) := by rfl

@[simp, grind =] lemma isComplexStandardPIOn_iff {y : ℂ → ℂ} {s : Set ℂ} :
    IsComplexStandardPIOn y s ↔ IsOpen s ∧ DifferentiableOn ℂ y s ∧
      DifferentiableOn ℂ (deriv y) s ∧ ∀ z ∈ s, deriv (deriv y) z = 6 * (y z) ^ 2 + z := by rfl

/-- Five-fold complex rotational symmetry of $y''(z) = 6 y(z)^2 + z$ for any `k : ℤ`. -/
theorem isComplexStandardPIOn_rot (y : ℂ → ℂ) (s : Set ℂ) (k : ℤ)
    (hy : IsComplexStandardPIOn y s) :
    IsComplexStandardPIOn
      (fun z ↦ Complex.exp (4 * Real.pi * Complex.I * k / 5) *
        y (Complex.exp (2 * Real.pi * Complex.I * k / 5) * z))
      ((fun z ↦ Complex.exp (2 * Real.pi * Complex.I * k / 5) * z) ⁻¹' s) := by
  rcases hy with ⟨hs, hy_diff, hy'_diff, hode⟩
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * k / 5)
  have hω2 : Complex.exp (4 * Real.pi * Complex.I * k / 5) = ω ^ 2 := by
    dsimp [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hω5 : ω ^ 5 = 1 := by
    dsimp [ω]; rw [← Complex.exp_nat_mul,
      show (5 : ℕ) * (2 * Real.pi * Complex.I * k / 5) = (k : ℂ) * (2 * Real.pi * Complex.I)
        by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  have hs_pre : IsOpen ((fun z : ℂ ↦ ω * z) ⁻¹' s) :=
    hs.preimage (continuous_const.mul continuous_id)
  have h1 : ∀ z ∈ (fun z : ℂ ↦ ω * z) ⁻¹' s,
      deriv (fun w : ℂ ↦ ω ^ 2 * y (ω * w)) z = ω ^ 3 * deriv y (ω * z) := fun z hz ↦ by
    have hd := ((hy_diff.differentiableAt (hs.mem_nhds hz)).hasDerivAt.comp z
      ((hasDerivAt_id z).const_mul ω |>.congr_deriv (mul_one ω))).const_mul (ω ^ 2)
    dsimp only [Function.comp_def] at hd
    rw [hd.deriv]; ring
  rw [hω2]
  refine ⟨hs_pre,
    (differentiable_const _).differentiableOn.mul
      (hy_diff.comp (differentiable_const _ |>.mul differentiable_id).differentiableOn
        fun _ hz ↦ hz),
    DifferentiableOn.congr
      ((differentiable_const _).differentiableOn.mul
        (hy'_diff.comp (differentiable_const _ |>.mul differentiable_id).differentiableOn
          fun _ hz ↦ hz)) h1,
    fun z hz ↦ ?_⟩
  have hev : deriv (fun w : ℂ ↦ ω ^ 2 * y (ω * w)) =ᶠ[𝓝 z] fun w ↦ ω ^ 3 * deriv y (ω * w) :=
    eventuallyEq_iff_exists_mem.mpr ⟨_, hs_pre.mem_nhds hz, h1⟩
  have hd2 := ((hy'_diff.differentiableAt (hs.mem_nhds hz)).hasDerivAt.comp z
    ((hasDerivAt_id z).const_mul ω |>.congr_deriv (mul_one ω))).const_mul (ω ^ 3)
  dsimp only [Function.comp_def] at hd2
  rw [(hd2.congr_of_eventuallyEq hev).deriv,
    show ω ^ 3 * (deriv (deriv y) (ω * z) * ω) = ω ^ 4 * deriv (deriv y) (ω * z) by ring,
    hode (ω * z) hz,
    show ω ^ 4 * (6 * y (ω * z) ^ 2 + ω * z) = 6 * (ω ^ 2 * y (ω * z)) ^ 2 + ω ^ 5 * z by ring,
    hω5, one_mul]

/-- Non-vacuity witness for `IsComplexStandardPIOn`: the reflected holomorphic Boutroux
tritronquée solution solves $y''(z) = 6 y(z)^2 + z$ on a nonempty open sector in `ℂ`. -/
theorem exists_isComplexStandardPIOn_nonempty :
    ∃ (y : ℂ → ℂ) (s : Set ℂ), s.Nonempty ∧ IsComplexStandardPIOn y s := by
  obtain ⟨R₀, y₀, hR₀, hy₀, -, -⟩ :=
    PaperLib.Analysis.ODE.PainleveI.exists_complexTritronquee
  have hy₀_diff := hy₀.differentiableOn
  have hopen := PaperLib.Analysis.ODE.PainleveI.isOpen_tritronqueeSector R₀
  obtain ⟨r₀, hr₀, hmem⟩ :=
    PaperLib.Analysis.ODE.PainleveI.mem_tritronqueeSector_of_abs_arg_le (by linarith)
  have hr₀_mem : (r₀ : ℂ) ∈ PaperLib.Analysis.ODE.PainleveI.tritronqueeSector R₀ := by
    refine hmem (r₀ : ℂ) ?_ ?_
    · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    · rw [Complex.arg_ofReal_of_nonneg (by linarith), abs_zero]; positivity
  have hy₀'_diff : DifferentiableOn ℂ (deriv y₀)
      (PaperLib.Analysis.ODE.PainleveI.tritronqueeSector R₀) := hy₀_diff.deriv hopen
  have hneg_open : IsOpen (Neg.neg ⁻¹' PaperLib.Analysis.ODE.PainleveI.tritronqueeSector R₀) :=
    hopen.preimage continuous_neg
  have h1 : ∀ z ∈ Neg.neg ⁻¹' PaperLib.Analysis.ODE.PainleveI.tritronqueeSector R₀,
      deriv (fun w : ℂ ↦ y₀ (-w)) z = -deriv y₀ (-z) := fun z hz ↦ by
    have hd := (hy₀_diff.differentiableAt (hopen.mem_nhds hz)).hasDerivAt.comp z (hasDerivAt_neg z)
    dsimp only [Function.comp_def] at hd; rw [hd.deriv]; ring
  refine ⟨fun z ↦ y₀ (-z), Neg.neg ⁻¹' PaperLib.Analysis.ODE.PainleveI.tritronqueeSector R₀,
    ⟨-(r₀ : ℂ), by simpa using hr₀_mem⟩, hneg_open,
    hy₀_diff.comp differentiable_neg.differentiableOn fun _ hz ↦ hz,
    DifferentiableOn.congr
      (hy₀'_diff.comp differentiable_neg.differentiableOn fun _ hz ↦ hz).neg h1,
    fun z hz ↦ ?_⟩
  have hev : deriv (fun w : ℂ ↦ y₀ (-w)) =ᶠ[𝓝 z] fun w ↦ -deriv y₀ (-w) :=
    eventuallyEq_iff_exists_mem.mpr ⟨_, hneg_open.mem_nhds hz, h1⟩
  have hd2 := ((hy₀'_diff.differentiableAt (hopen.mem_nhds hz)).hasDerivAt.comp z
    (hasDerivAt_neg z)).neg
  dsimp only [Function.comp_def] at hd2
  rw [(hd2.congr_of_eventuallyEq hev).deriv,
    show -(deriv (deriv y₀) (-z) * -1) = deriv (deriv y₀) (-z) by ring,
    hy₀.deriv_deriv_eq hz]; ring

end Normalizations

/-! ### 2. Real Tritronquée Existence and Adiabatic Early-Time Asymptotics -/

section RealTritronquee

/-- $k$-th term of the early-time ($T \to -\infty$) asymptotic series for $X'' = -X^2 - T$. -/
noncomputable def transitionTerm (k : ℕ) (T : ℝ) : ℝ :=
  -2 * (-1 : ℝ) ^ k * (ODE.painleveIAlpha k : ℝ) * (25 / 8 : ℝ) ^ k *
    (-T) ^ (-((5 * (k : ℝ) - 1) / 2))

lemma transitionTerm_def (k : ℕ) (T : ℝ) : transitionTerm k T = -2 * (-1 : ℝ) ^ k *
    (ODE.painleveIAlpha k : ℝ) * (25 / 8 : ℝ) ^ k * (-T) ^ (-((5 * (k : ℝ) - 1) / 2)) := by rfl

@[simp, grind =] lemma transitionTerm_apply (k : ℕ) (T : ℝ) : transitionTerm k T =
    -2 * (-1 : ℝ) ^ k * (ODE.painleveIAlpha k : ℝ) * (25 / 8 : ℝ) ^ k *
      (-T) ^ (-((5 * (k : ℝ) - 1) / 2)) := by rfl

theorem transitionTerm_zero {T : ℝ} (_hT : T ≤ 0) : transitionTerm 0 T = Real.sqrt (-T) := by
  rw [transitionTerm_apply, ODE.painleveIAlpha_zero, Real.sqrt_eq_rpow]; norm_num

theorem transitionTerm_one (T : ℝ) : transitionTerm 1 T = (1 / 8 : ℝ) * (-T) ^ (-2 : ℝ) := by
  simp only [transitionTerm_apply, pow_one, ODE.painleveIAlpha_one, Nat.cast_one]; norm_num

private lemma transitionTerm_eq_rescaled_painleveINegTerm (k : ℕ) {T : ℝ} (hT : T < 0) :
    transitionTerm k T =
      -((6 : ℝ) ^ (3 / 5 : ℝ)) *
        ODE.painleveINegTerm k (-((6 : ℝ) ^ (-(1 / 5 : ℝ))) * T) := by
  have hTpos : 0 < -T := neg_pos.mpr hT
  have h6 : (0 : ℝ) < 6 := by norm_num
  have hrpow_x : (-((6 : ℝ) ^ (-(1 / 5 : ℝ))) * T) ^ (-((5 * (k : ℝ) - 1) / 2)) =
      (6 : ℝ) ^ ((k : ℝ) / 2 - 1 / 10) * (-T) ^ (-((5 * (k : ℝ) - 1) / 2)) := by
    rw [show -((6 : ℝ) ^ (-(1 / 5 : ℝ))) * T = (6 : ℝ) ^ (-(1 / 5 : ℝ)) * (-T) by ring,
      Real.mul_rpow (by positivity) hTpos.le, ← Real.rpow_mul h6.le]
    congr 2; ring
  have hpow6 : (6 : ℝ) ^ (3 / 5 : ℝ) * (2 / Real.sqrt 6) * (Real.sqrt 6)⁻¹ ^ k *
      (6 : ℝ) ^ ((k : ℝ) / 2 - 1 / 10) = 2 := by
    rw [Real.sqrt_eq_rpow 6,
      show (2 : ℝ) / (6 : ℝ) ^ (1 / 2 : ℝ) = 2 * (6 : ℝ) ^ (-(1 / 2 : ℝ)) by
        rw [div_eq_mul_inv, ← Real.rpow_neg h6.le],
      ← Real.rpow_neg h6.le, ← Real.rpow_natCast ((6 : ℝ) ^ (-(1 / 2 : ℝ))) k,
      ← Real.rpow_mul h6.le]
    calc (6 : ℝ) ^ (3 / 5 : ℝ) * (2 * (6 : ℝ) ^ (-(1 / 2 : ℝ))) *
          (6 : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ)) * (6 : ℝ) ^ ((k : ℝ) / 2 - 1 / 10)
      _ = 2 * ((6 : ℝ) ^ (3 / 5 : ℝ) * (6 : ℝ) ^ (-(1 / 2 : ℝ)) *
          (6 : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ)) * (6 : ℝ) ^ ((k : ℝ) / 2 - 1 / 10)) := by ring
      _ = 2 * (6 : ℝ) ^ (3 / 5 + -(1 / 2) + -(1 / 2 : ℝ) * (k : ℝ) + ((k : ℝ) / 2 - 1 / 10)) := by
          rw [← Real.rpow_add h6, ← Real.rpow_add h6, ← Real.rpow_add h6]
      _ = 2 := by
          rw [show 3 / 5 + -(1 / 2) + -(1 / 2 : ℝ) * (k : ℝ) + ((k : ℝ) / 2 - 1 / 10) = 0 by ring,
            Real.rpow_zero, mul_one]
  calc transitionTerm k T
    _ = -((6 : ℝ) ^ (3 / 5 : ℝ) * (2 / Real.sqrt 6) * (Real.sqrt 6)⁻¹ ^ k *
          (6 : ℝ) ^ ((k : ℝ) / 2 - 1 / 10)) * (-1 : ℝ) ^ k * (ODE.painleveIAlpha k : ℝ) *
          (25 / 8 : ℝ) ^ k * (-T) ^ (-((5 * (k : ℝ) - 1) / 2)) := by
        rw [hpow6, transitionTerm_apply]
    _ = _ := by
        rw [ODE.painleveINegTerm_def, hrpow_x,
          show (25 / (8 * Real.sqrt 6)) ^ k = (25 / 8 : ℝ) ^ k * (Real.sqrt 6)⁻¹ ^ k by
            rw [← mul_pow]; congr 1; ring]; ring

/-- Poincaré asymptotic expansion along `atBot` ($T \to -\infty$) on $(-T)^{-(5k - 1)/2}$. -/
def HasTransitionAsympExpansion (X : ℝ → ℝ) : Prop :=
  ∀ N : ℕ, IsBigO atBot
    (fun T : ℝ ↦ X T - ∑ k ∈ Finset.range (N + 1), transitionTerm k T)
    (fun T : ℝ ↦ (-T) ^ (-((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2)))

lemma hasTransitionAsympExpansion_def (X : ℝ → ℝ) : HasTransitionAsympExpansion X =
    ∀ N : ℕ, IsBigO atBot (fun T : ℝ ↦ X T - ∑ k ∈ Finset.range (N + 1), transitionTerm k T)
      (fun T : ℝ ↦ (-T) ^ (-((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2))) := by rfl

@[simp, grind =] lemma hasTransitionAsympExpansion_iff {X : ℝ → ℝ} :
    HasTransitionAsympExpansion X ↔
      ∀ N : ℕ, IsBigO atBot (fun T : ℝ ↦ X T - ∑ k ∈ Finset.range (N + 1), transitionTerm k T)
        (fun T : ℝ ↦ (-T) ^ (-((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2))) := by rfl

private lemma second_order_rolle_of_isOpen {f : ℝ → ℝ} {s : Set ℝ} {T : ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) (hsub : Set.Icc (T - 1) T ⊆ s) :
    ∃ ξ ∈ Set.Ioo (T - 1) T,
      deriv f T = f T - f (T - 1) + (1 / 2 : ℝ) * deriv (deriv f) ξ := by
  have hf1 : ContDiffOn ℝ 1 (deriv f) s := hf.deriv_of_isOpen hs (m := 1) (by norm_num)
  let K : ℝ := f (T - 1) - f T + deriv f T
  let g : ℝ → ℝ := fun t ↦ f t - f T - deriv f T * (t - T) - K * (t - T) ^ 2
  have hg_cont : ContinuousOn g (Set.Icc (T - 1) T) :=
    (((hf.continuousOn.mono hsub).sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).sub
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))
  have hg_diff : ∀ t ∈ Set.Ioo (T - 1) T,
      HasDerivAt g (deriv f t - deriv f T - 2 * K * (t - T)) t := fun t ht ↦
    (((((hf.contDiffAt (hs.mem_nhds (hsub (Set.Ioo_subset_Icc_self ht)))).differentiableAt
      (by norm_num)).hasDerivAt.sub_const (f T)).sub
      (((hasDerivAt_id t).sub_const T).const_mul (deriv f T))).sub
      ((((hasDerivAt_id t).sub_const T).pow 2).const_mul K)).congr_deriv
        (by dsimp only [id_eq]; ring)
  obtain ⟨η, hη, hgη⟩ := exists_deriv_eq_zero (by linarith : T - 1 < T) hg_cont
    (by dsimp [g, K]; ring : g (T - 1) = g T)
  let g' : ℝ → ℝ := fun t ↦ deriv f t - deriv f T - 2 * K * (t - T)
  have hg'_cont : ContinuousOn g' (Set.Icc η T) :=
    ((hf1.continuousOn.mono ((Set.Icc_subset_Icc_left hη.1.le).trans hsub)).sub
      continuousOn_const).sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  obtain ⟨ξ, hξ, hg'ξ⟩ := exists_deriv_eq_zero hη.2 hg'_cont
    (by dsimp [g']; rw [← (hg_diff η hη).deriv, hgη]; ring)
  have hξ_Ioo : ξ ∈ Set.Ioo (T - 1) T := ⟨hη.1.trans hξ.1, hξ.2⟩
  have hd2 : HasDerivAt g' (deriv (deriv f) ξ - 2 * K) ξ :=
    ((((hf1.contDiffAt (hs.mem_nhds (hsub (Set.Ioo_subset_Icc_self hξ_Ioo)))).differentiableAt
      one_ne_zero).hasDerivAt.sub_const (deriv f T)).sub
      (((hasDerivAt_id ξ).sub_const T).const_mul (2 * K))).congr_deriv (by ring)
  rw [hd2.deriv] at hg'ξ
  refine ⟨ξ, hξ_Ioo, ?_⟩
  dsimp [K] at hg'ξ; linarith

private lemma deriv_tritronquee_tendsto {X : ℝ → ℝ} {T₀ : ℝ}
    (hX : IsTransitionPIOn X (Set.Iio T₀)) (hexp : HasTransitionAsympExpansion X) :
    Tendsto (fun T ↦ deriv X T / (-(1 / 2 : ℝ) * (-T) ^ (-(1 / 2 : ℝ)))) atBot (𝓝 1) := by
  obtain ⟨C, hC0, hC⟩ := (hexp 0).exists_nonneg
  obtain ⟨M₀, hM₀⟩ := eventually_atBot.mp (isBigOWith_iff.mp hC)
  let M : ℝ := min M₀ (min (T₀ - 1) (-2))
  have h_err : ∀ t ≤ M, |X t - Real.sqrt (-t)| ≤ C * (-t) ^ (-2 : ℝ) := fun t ht ↦ by
    have ht0 : t ≤ 0 :=
      ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num)))
    have h := hM₀ t (ht.trans (min_le_left _ _))
    simp only [Finset.range_one, Finset.sum_singleton, transitionTerm_zero ht0, Real.norm_eq_abs,
      zero_add, Nat.cast_one] at h
    rwa [show -((5 * (1 : ℝ) - 1) / 2) = (-2 : ℝ) by norm_num,
      abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr ht0) _)] at h
  have h_main : Tendsto (fun T : ℝ ↦ 2 * Real.sqrt (-T) / (Real.sqrt (-T) + Real.sqrt (-T + 1)))
      atBot (𝓝 1) := by
    have h1 : Tendsto (fun T : ℝ ↦ 1 + Real.sqrt (1 + 1 / (-T))) atBot
        (𝓝 (1 + Real.sqrt (1 + 0))) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_neg_atBot_atTop)).sqrt
    have h2 : Tendsto (fun T : ℝ ↦ 2 / (1 + Real.sqrt (1 + 1 / (-T)))) atBot (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).div h1 (by norm_num)
      rwa [add_zero, Real.sqrt_one, show (2 : ℝ) / (1 + 1) = 1 by norm_num] at h
    refine h2.congr' ?_
    filter_upwards [eventually_lt_atBot 0] with T hT
    have hTpos : 0 < -T := neg_pos.mpr hT
    have hsq_eq : Real.sqrt (-T + 1) = Real.sqrt (-T) * Real.sqrt (1 + 1 / (-T)) := by
      rw [← Real.sqrt_mul hTpos.le, mul_add, mul_one, mul_one_div_cancel hTpos.ne']
    rw [hsq_eq, show Real.sqrt (-T) + Real.sqrt (-T) * Real.sqrt (1 + 1 / (-T)) =
      Real.sqrt (-T) * (1 + Real.sqrt (1 + 1 / (-T))) by ring]
    have hsq_ne : Real.sqrt (-T) ≠ 0 := (Real.sqrt_pos.mpr hTpos).ne'
    field_simp
  have h_rem_zero : Tendsto
      (fun T : ℝ ↦ deriv X T / (-(1 / 2 : ℝ) * (-T) ^ (-(1 / 2 : ℝ))) -
        2 * Real.sqrt (-T) / (Real.sqrt (-T) + Real.sqrt (-T + 1))) atBot (𝓝 0) := by
    have h_bound_lim : Tendsto
        (fun T : ℝ ↦ (4 * C + C * (2 + C)) * (-T) ^ (-1 : ℝ)) atBot (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 4 * C + C * (2 + C))).mul
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp tendsto_neg_atBot_atTop)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_bound_lim)
    filter_upwards [eventually_le_atBot M] with T hTM
    have hT2 : 2 ≤ -T := by
      have : T ≤ -2 := hTM.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
    have hTpos : 0 < -T := by linarith
    have hT_sub : Set.Icc (T - 1) T ⊆ Set.Iio T₀ := fun t ht ↦ by
      have : T ≤ T₀ - 1 := hTM.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [Set.mem_Iio]; linarith [ht.2]
    obtain ⟨ξ, hξ, hX'⟩ := second_order_rolle_of_isOpen hX.isOpen hX.contDiffOn hT_sub
    have hξ2 : 2 ≤ -ξ := by linarith [hξ.2]
    have herr_T1 : |X (T - 1) - Real.sqrt (-(T - 1))| ≤ C * (-T) ^ (-2 : ℝ) :=
      (h_err (T - 1) ((by linarith : T - 1 ≤ T).trans hTM)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hTpos (by linarith) (by norm_num)) hC0)
    have h_sqrt_diff : Real.sqrt (-T) - Real.sqrt (-(T - 1)) =
        -1 / (Real.sqrt (-T) + Real.sqrt (-T + 1)) := by
      have hpos_sum : 0 < Real.sqrt (-T) + Real.sqrt (-T + 1) := by positivity
      rw [eq_div_iff hpos_sum.ne',
        show (Real.sqrt (-T) - Real.sqrt (-(T - 1))) * (Real.sqrt (-T) + Real.sqrt (-T + 1)) =
          Real.sqrt (-T) ^ 2 - Real.sqrt (-T + 1) ^ 2 by
          rw [show -(T - 1) = -T + 1 by ring]; ring,
        Real.sq_sqrt hTpos.le, Real.sq_sqrt (by linarith)]
      ring
    have hξ_sum : |X ξ + Real.sqrt (-ξ)| ≤ (2 + C) * Real.sqrt (-ξ) := by
      have hsq1 : 1 ≤ Real.sqrt (-ξ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      have hr2_le : (-ξ) ^ (-2 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      calc |X ξ + Real.sqrt (-ξ)| = |(X ξ - Real.sqrt (-ξ)) + 2 * Real.sqrt (-ξ)| := by ring_nf
        _ ≤ |X ξ - Real.sqrt (-ξ)| + 2 * Real.sqrt (-ξ) := by
            simpa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg (-ξ))] using
              abs_add_le (X ξ - Real.sqrt (-ξ)) (2 * Real.sqrt (-ξ))
        _ ≤ C * (-ξ) ^ (-2 : ℝ) + 2 * Real.sqrt (-ξ) := by
            gcongr; exact h_err ξ (hξ.2.le.trans hTM)
        _ ≤ C * 1 + 2 * Real.sqrt (-ξ) := by gcongr
        _ ≤ C * Real.sqrt (-ξ) + 2 * Real.sqrt (-ξ) := by gcongr
        _ = (2 + C) * Real.sqrt (-ξ) := by ring
    have hX''_bound : |deriv (deriv X) ξ| ≤ C * (2 + C) * (-T) ^ (-(3 / 2 : ℝ)) := by
      have hX''_eq : deriv (deriv X) ξ = -(X ξ - Real.sqrt (-ξ)) * (X ξ + Real.sqrt (-ξ)) := by
        rw [hX.deriv_deriv_eq (hT_sub (Set.Ioo_subset_Icc_self hξ))]
        linear_combination -(Real.sq_sqrt (by linarith : 0 ≤ -ξ))
      have hξ_pow : (-ξ) ^ (-2 : ℝ) * Real.sqrt (-ξ) = (-ξ) ^ (-(3 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]; congr 1; norm_num
      rw [hX''_eq, abs_mul, abs_neg]
      calc |X ξ - Real.sqrt (-ξ)| * |X ξ + Real.sqrt (-ξ)|
        _ ≤ (C * (-ξ) ^ (-2 : ℝ)) * ((2 + C) * Real.sqrt (-ξ)) :=
            mul_le_mul (h_err ξ (hξ.2.le.trans hTM)) hξ_sum (abs_nonneg _) (by positivity)
        _ = C * (2 + C) * (-ξ) ^ (-(3 / 2 : ℝ)) := by rw [← hξ_pow]; ring
        _ ≤ C * (2 + C) * (-T) ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hTpos (by linarith [hξ.2]) (by norm_num)) (by positivity)
    have h_diff_eq :
        deriv X T / (-(1 / 2 : ℝ) * (-T) ^ (-(1 / 2 : ℝ))) -
          2 * Real.sqrt (-T) / (Real.sqrt (-T) + Real.sqrt (-T + 1)) =
          -2 * Real.sqrt (-T) * ((X T - Real.sqrt (-T)) - (X (T - 1) - Real.sqrt (-(T - 1))) +
            (1 / 2 : ℝ) * deriv (deriv X) ξ) := by
      rw [show -(1 / 2 : ℝ) * (-T) ^ (-(1 / 2 : ℝ)) = -1 / (2 * Real.sqrt (-T)) by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hTpos.le]; ring, hX',
        show X T - X (T - 1) = (Real.sqrt (-T) - Real.sqrt (-(T - 1))) +
          ((X T - Real.sqrt (-T)) - (X (T - 1) - Real.sqrt (-(T - 1)))) by ring, h_sqrt_diff]
      have hsqT : Real.sqrt (-T) ≠ 0 := (Real.sqrt_pos.mpr hTpos).ne'
      have hsum_ne : Real.sqrt (-T) + Real.sqrt (-T + 1) ≠ 0 := by positivity
      field_simp; ring
    have h_inner : |(X T - Real.sqrt (-T)) - (X (T - 1) - Real.sqrt (-(T - 1))) +
        (1 / 2 : ℝ) * deriv (deriv X) ξ| ≤
        2 * C * (-T) ^ (-2 : ℝ) + (1 / 2 : ℝ) * (C * (2 + C) * (-T) ^ (-(3 / 2 : ℝ))) := by
      have h1 := abs_add_le ((X T - Real.sqrt (-T)) - (X (T - 1) - Real.sqrt (-(T - 1))))
        ((1 / 2 : ℝ) * deriv (deriv X) ξ)
      have h2 := abs_sub (X T - Real.sqrt (-T)) (X (T - 1) - Real.sqrt (-(T - 1)))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
      linarith [h_err T hTM, herr_T1, hX''_bound]
    have h_sq_m2 : Real.sqrt (-T) * (-T) ^ (-2 : ℝ) ≤ (-T) ^ (-1 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hTpos,
        show (1 / 2 : ℝ) + (-2 : ℝ) = -(3 / 2 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h_sq_m32 : Real.sqrt (-T) * (-T) ^ (-(3 / 2 : ℝ)) = (-T) ^ (-1 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hTpos]; congr 1; norm_num
    rw [Real.norm_eq_abs, h_diff_eq, abs_mul,
      show |-2 * Real.sqrt (-T)| = 2 * Real.sqrt (-T) by
        rw [abs_mul, abs_neg, abs_two, abs_of_nonneg (Real.sqrt_nonneg _)]]
    calc 2 * Real.sqrt (-T) * |(X T - Real.sqrt (-T)) - (X (T - 1) - Real.sqrt (-(T - 1))) +
          (1 / 2 : ℝ) * deriv (deriv X) ξ|
      _ ≤ 2 * Real.sqrt (-T) *
            (2 * C * (-T) ^ (-2 : ℝ) + (1 / 2 : ℝ) * (C * (2 + C) * (-T) ^ (-(3 / 2 : ℝ)))) := by
          gcongr
      _ = 4 * C * (Real.sqrt (-T) * (-T) ^ (-2 : ℝ)) +
            C * (2 + C) * (Real.sqrt (-T) * (-T) ^ (-(3 / 2 : ℝ))) := by ring
      _ ≤ 4 * C * (-T) ^ (-1 : ℝ) + C * (2 + C) * (-T) ^ (-1 : ℝ) := by rw [h_sq_m32]; gcongr
      _ = (4 * C + C * (2 + C)) * (-T) ^ (-1 : ℝ) := by ring
  simpa using h_rem_zero.add h_main

/-- **Existence of the real Painlevé I tritronquée solution for the transition-to-plunge ODE**. -/
theorem exists_transition_tritronquee :
    ∃ T₀ : ℝ, ∃ X : ℝ → ℝ,
      IsTransitionPIOn X (Set.Iio T₀) ∧ ContDiffOn ℝ ⊤ X (Set.Iio T₀) ∧
      HasTransitionAsympExpansion X ∧
      Tendsto (fun T ↦ X T / Real.sqrt (-T)) atBot (𝓝 1) ∧
      Tendsto (fun T ↦ deriv X T / (-(1 / 2 : ℝ) * (-T) ^ (-(1 / 2 : ℝ)))) atBot (𝓝 1) ∧
      Tendsto (fun T ↦ (X T - Real.sqrt (-T)) * (-T) ^ 2) atBot (𝓝 (1 / 8)) := by
  obtain ⟨x₀, y, hy_ode, hy_smooth, hy_exp⟩ := ODE.exists_painleveI_negExpansion
  let T₀ : ℝ := -((6 : ℝ) ^ (1 / 5 : ℝ)) * x₀
  let X : ℝ → ℝ := fun T ↦ -((6 : ℝ) ^ (3 / 5 : ℝ)) * y (-((6 : ℝ) ^ (-(1 / 5 : ℝ))) * T)
  have h6_pos : (0 : ℝ) < (6 : ℝ) ^ (1 / 5 : ℝ) := by positivity
  have h6_mpos : (0 : ℝ) < (6 : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
  have h6_inv : (6 : ℝ) ^ (1 / 5 : ℝ) * (6 : ℝ) ^ (-(1 / 5 : ℝ)) = 1 := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have hpre : (fun T ↦ -((6 : ℝ) ^ (-(1 / 5 : ℝ))) * T) ⁻¹' Set.Ioi x₀ = Set.Iio T₀ := by
    ext T; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio, T₀]
    constructor
    · intro h; have h1 := mul_lt_mul_of_pos_left h h6_pos
      have hl : (6 : ℝ) ^ (1 / 5 : ℝ) * (-((6 : ℝ) ^ (-(1 / 5 : ℝ))) * T) = -T := by
        linear_combination -T * h6_inv
      linarith
    · intro h; have h2 := mul_lt_mul_of_pos_left h h6_mpos
      have hr : (6 : ℝ) ^ (-(1 / 5 : ℝ)) * (-((6 : ℝ) ^ (1 / 5 : ℝ)) * x₀) = -x₀ := by
        linear_combination -x₀ * h6_inv
      linarith
  have hX_ode : IsTransitionPIOn X (Set.Iio T₀) := by
    rw [← hpre]; exact (isTransitionPIOn_iff_isPainleveIOn y (Set.Ioi x₀)).mpr hy_ode
  have hX_smooth : ContDiffOn ℝ ⊤ X (Set.Iio T₀) := by
    rw [← hpre]
    exact contDiff_const.contDiffOn.mul
      (hy_smooth.comp (contDiff_const.mul contDiff_id).contDiffOn fun _ hx ↦ hx)
  have h_tend : Tendsto (fun T : ℝ ↦ -((6 : ℝ) ^ (-(1 / 5 : ℝ))) * T) atBot atTop := by
    simpa only [neg_mul] using
      ((tendsto_neg_atBot_atTop.const_mul_atTop h6_mpos).congr (fun T ↦ by ring))
  have hX_exp : HasTransitionAsympExpansion X := by
    intro N
    have h_comp := (((ODE.hasPainleveINegExpansion_iff.mp hy_exp) N).comp_tendsto
      h_tend).const_mul_left (-((6 : ℝ) ^ (3 / 5 : ℝ)))
    have h_lhs : (fun T : ℝ ↦ -((6 : ℝ) ^ (3 / 5 : ℝ)) *
          (y (-((6 : ℝ) ^ (-(1 / 5 : ℝ))) * T) - ∑ k ∈ Finset.range (N + 1),
            ODE.painleveINegTerm k (-((6 : ℝ) ^ (-(1 / 5 : ℝ))) * T))) =ᶠ[atBot]
        (fun T : ℝ ↦ X T - ∑ k ∈ Finset.range (N + 1), transitionTerm k T) := by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with T hT
      simp only [X, mul_sub, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun k _ ↦
        (transitionTerm_eq_rescaled_painleveINegTerm k hT).symm)
    let r : ℝ := -((5 * ((N + 1 : ℕ) : ℝ) - 1) / 2)
    have h_rhs : (fun T : ℝ ↦ (-((6 : ℝ) ^ (-(1 / 5 : ℝ))) * T) ^ r) =ᶠ[atBot]
        (fun T : ℝ ↦ (6 : ℝ) ^ (-(r / 5)) * (-T) ^ r) := by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with T hT
      rw [show -((6 : ℝ) ^ (-(1 / 5 : ℝ))) * T = (6 : ℝ) ^ (-(1 / 5 : ℝ)) * (-T) by ring,
        Real.mul_rpow (by positivity) (neg_pos.mpr hT).le, ← Real.rpow_mul (by norm_num)]
      congr 2; ring
    exact (h_comp.congr' h_lhs h_rhs).trans ((isBigO_refl _ _).const_mul_left _)
  refine ⟨T₀, X, hX_ode, hX_smooth, hX_exp, ?_, deriv_tritronquee_tendsto hX_ode hX_exp, ?_⟩
  · have h_neg := (hy_exp.tendsto_div_sqrt.comp h_tend).neg
    rw [neg_neg] at h_neg
    refine h_neg.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with T hT
    have hTpos : 0 < -T := neg_pos.mpr hT
    have hexp : -((6 : ℝ) ^ (-(1 / 5 : ℝ))) * T / 6 = (6 : ℝ) ^ (-(6 / 5 : ℝ)) * (-T) := by
      rw [show -(6 / 5 : ℝ) = -(1 / 5 : ℝ) + (-1 : ℝ) by norm_num, Real.rpow_add (by positivity),
        Real.rpow_neg_one]; ring
    have h_sq_eq : Real.sqrt (-((6 : ℝ) ^ (-(1 / 5 : ℝ))) * T / 6) =
        (6 : ℝ) ^ (-(3 / 5 : ℝ)) * Real.sqrt (-T) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, hexp, Real.mul_rpow (by positivity) hTpos.le,
        ← Real.rpow_mul (by positivity)]
      congr 2; norm_num
    have h6a : (6 : ℝ) ^ (3 / 5 : ℝ) * (6 : ℝ) ^ (-(3 / 5 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    have hsq_ne : Real.sqrt (-T) ≠ 0 := (Real.sqrt_pos.mpr hTpos).ne'
    have h6_ne : (6 : ℝ) ^ (-(3 / 5 : ℝ)) ≠ 0 := by positivity
    dsimp [X, Function.comp_def]
    rw [h_sq_eq]; field_simp
    rw [mul_assoc, mul_comm ((6 : ℝ) ^ (-(3 / 5 : ℝ))) _, h6a, mul_one]
  · have h_sub : IsBigO atBot (fun T ↦ X T - (transitionTerm 0 T + transitionTerm 1 T))
        (fun T ↦ (-T) ^ (-(9 / 2 : ℝ))) := by
      have h1 := (hX_exp 1).congr_left
        (fun T ↦ by rw [Finset.sum_range_succ, Finset.sum_range_one])
      rwa [show -((5 * ((1 + 1 : ℕ) : ℝ) - 1) / 2) = -(9 / 2 : ℝ) by norm_num] at h1
    have h_zero : Tendsto (fun T : ℝ ↦ (-T) ^ (-(9 / 2 : ℝ)) * (-T) ^ 2) atBot (𝓝 0) := by
      refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 2)).comp
        tendsto_neg_atBot_atTop).congr' ?_
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with T hT
      dsimp only [Function.comp_def]
      rw [← Real.rpow_natCast (-T) 2, ← Real.rpow_add (neg_pos.mpr hT),
        show -(9 / 2 : ℝ) + ((2 : ℕ) : ℝ) = -(5 / 2 : ℝ) by norm_num]
    have h_add := ((h_sub.mul (isBigO_refl _ _)).trans_tendsto h_zero).add_const (1 / 8 : ℝ)
    rw [zero_add] at h_add
    refine h_add.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with T hT
    rw [transitionTerm_zero hT.le, transitionTerm_one]
    have hsq : (-T) ^ (-2 : ℝ) * (-T) ^ 2 = 1 := by
      rw [← Real.rpow_natCast (-T) 2, ← Real.rpow_add (neg_pos.mpr hT)]; simp
    linear_combination -(1 / 8 : ℝ) * hsq

/-- **Global nonexistence on `ℝ`**: no global $C^2$ function solves $X'' = -X^2 - T$ on `ℝ`. -/
theorem not_exists_global_transitionPI :
    ¬ ∃ X_glob : ℝ → ℝ,
      ContDiff ℝ 2 X_glob ∧ ∀ T : ℝ, deriv (deriv X_glob) T = -(X_glob T) ^ 2 - T := by
  rintro ⟨X_glob, hC2, hode⟩
  have hpi := (isTransitionPIOn_iff_isPainleveIOn_of_solution X_glob Set.univ).mp
    ⟨isOpen_univ, hC2.contDiffOn, fun T _ ↦ hode T⟩
  rw [Set.preimage_univ, ← ODE.isPainleveI_iff_isPainleveIOn_univ] at hpi
  exact ODE.not_exists_isPainleveI ⟨_, hpi⟩

end RealTritronquee

/-! ### 3. Transition ODE Residual and First Integral Residual -/

section Residuals

/-- Transition Painlevé I ODE residual $\Delta(T) = X''(T) + X(T)^2 + T$. -/
noncomputable def piResidual (X : ℝ → ℝ) (T : ℝ) : ℝ := deriv (deriv X) T + (X T) ^ 2 + T

lemma piResidual_def (X : ℝ → ℝ) (T : ℝ) :
    piResidual X T = deriv (deriv X) T + (X T) ^ 2 + T := by rfl

@[simp, grind =] lemma piResidual_apply (X : ℝ → ℝ) (T : ℝ) :
    piResidual X T = deriv (deriv X) T + (X T) ^ 2 + T := by rfl

/-- First-integral residual $\widetilde{\Delta}(T) = -(X')^2 - \frac{2}{3} X^3 - 2TX + Y$. -/
noncomputable def piFirstIntegralResidual (X Y : ℝ → ℝ) (T : ℝ) : ℝ :=
  -(deriv X T) ^ 2 - (2 / 3 : ℝ) * (X T) ^ 3 - 2 * T * (X T) + Y T

lemma piFirstIntegralResidual_def (X Y : ℝ → ℝ) (T : ℝ) : piFirstIntegralResidual X Y T =
    -(deriv X T) ^ 2 - (2 / 3 : ℝ) * (X T) ^ 3 - 2 * T * (X T) + Y T := by rfl

@[simp, grind =] lemma piFirstIntegralResidual_apply (X Y : ℝ → ℝ) (T : ℝ) :
    piFirstIntegralResidual X Y T =
      -(deriv X T) ^ 2 - (2 / 3 : ℝ) * (X T) ^ 3 - 2 * T * (X T) + Y T := by rfl

/-- On any domain `s` where `IsTransitionPIOn X s`, `piResidual X` vanishes pointwise. -/
theorem piResidual_eq_zero_of_isTransitionPIOn {X : ℝ → ℝ} {s : Set ℝ}
    (hX : IsTransitionPIOn X s) {T : ℝ} (hT : T ∈ s) : piResidual X T = 0 := by
  rw [piResidual_apply, hX.deriv_deriv_eq hT]; ring

/-- If `IsTransitionPIOn X s` and `HasDerivAt Y (2 * X T) T`, then `piFirstIntegralResidual X Y`
has derivative `0` at `T`. -/
theorem hasDerivAt_piFirstIntegralResidual_of_isTransitionPIOn {X Y : ℝ → ℝ} {s : Set ℝ}
    (hX : IsTransitionPIOn X s) {T : ℝ} (hT : T ∈ s) (hY : HasDerivAt Y (2 * X T) T) :
    HasDerivAt (piFirstIntegralResidual X Y) 0 T := by
  have hdX := (hX.differentiableAt hT).hasDerivAt
  have hdX' := (hX.differentiableAt_deriv hT).hasDerivAt
  have h_raw := ((((hdX'.pow 2).neg).sub ((hdX.pow 3).const_mul (2 / 3 : ℝ))).sub
    (((hasDerivAt_id T).mul hdX).const_mul (2 : ℝ))).add hY
  refine (h_raw.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · dsimp [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.pow_apply, Pi.mul_apply, id_eq]
    rw [piFirstIntegralResidual_apply]; ring
  · rw [hX.deriv_deriv_eq hT]; simp; ring

/-- On any open preconnected `u ⊆ s` where `IsTransitionPIOn X s` and `∀ T ∈ u, HasDerivAt Y
(2 * X T) T`, `piFirstIntegralResidual X Y` is constant on `u`. -/
theorem piFirstIntegralResidual_const_on_open {X Y : ℝ → ℝ} {s u : Set ℝ}
    (hX : IsTransitionPIOn X s) (hus : u ⊆ s) (hu_open : IsOpen u) (hu_conn : IsPreconnected u)
    (hY : ∀ T ∈ u, HasDerivAt Y (2 * X T) T) {T₁ T₂ : ℝ} (h₁ : T₁ ∈ u) (h₂ : T₂ ∈ u) :
    piFirstIntegralResidual X Y T₁ = piFirstIntegralResidual X Y T₂ :=
  hu_open.is_const_of_deriv_eq_zero hu_conn
    (fun T hT ↦ (hasDerivAt_piFirstIntegralResidual_of_isTransitionPIOn hX (hus hT)
      (hY T hT)).differentiableAt.differentiableWithinAt)
    (fun T hT ↦ (hasDerivAt_piFirstIntegralResidual_of_isTransitionPIOn hX (hus hT)
      (hY T hT)).deriv) h₁ h₂

/-- If `piFirstIntegralResidual X Y` vanishes at `T₁ ∈ u`, it vanishes identically on `u`. -/
theorem piFirstIntegralResidual_eq_zero_of_basepoint {X Y : ℝ → ℝ} {s u : Set ℝ}
    (hX : IsTransitionPIOn X s) (hus : u ⊆ s) (hu_open : IsOpen u) (hu_conn : IsPreconnected u)
    (hY : ∀ T ∈ u, HasDerivAt Y (2 * X T) T) {T₁ : ℝ} (h₁ : T₁ ∈ u)
    (hzero : piFirstIntegralResidual X Y T₁ = 0) {T : ℝ} (hT : T ∈ u) :
    piFirstIntegralResidual X Y T = 0 :=
  (piFirstIntegralResidual_const_on_open hX hus hu_open hu_conn hY hT h₁).trans hzero

end Residuals

/-! ### 4. Adali–Tanveer Analytic Approximation, Appendix A Recurrence, and Eq. (A2) Erratum -/

section AdaliTanveer

/-- Approximate first real pole location $T_0 = \frac{770766}{323285} 6^{1/5}$. -/
noncomputable def approxPoleT0 : ℝ := (770766 / 323285 : ℝ) * (6 : ℝ) ^ (1 / 5 : ℝ)

lemma approxPoleT0_def : approxPoleT0 = (770766 / 323285 : ℝ) * (6 : ℝ) ^ (1 / 5 : ℝ) := by rfl

theorem approxPoleT0_pos : 0 < approxPoleT0 := by rw [approxPoleT0_def]; positivity

/-- Early-time Adali–Tanveer region $R_1 = (-\infty, -6^{1/5} \cdot 11/2]$. -/
noncomputable def regionR1 : Set ℝ := Set.Iic (-((6 : ℝ) ^ (1 / 5 : ℝ) * (11 / 2)))

lemma regionR1_def : regionR1 = Set.Iic (-((6 : ℝ) ^ (1 / 5 : ℝ) * (11 / 2))) := by rfl

@[simp, grind =] lemma mem_regionR1_iff {T : ℝ} :
    T ∈ regionR1 ↔ T ≤ -((6 : ℝ) ^ (1 / 5 : ℝ) * (11 / 2)) := by rfl

/-- Intermediate region $R_2 = (-6^{1/5} \cdot 11/2, T_0 - 6^{1/5} \cdot 7/10]$. -/
noncomputable def regionR2 : Set ℝ :=
  Set.Ioc (-((6 : ℝ) ^ (1 / 5 : ℝ) * (11 / 2))) (approxPoleT0 - (6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10))

lemma regionR2_def : regionR2 = Set.Ioc (-((6 : ℝ) ^ (1 / 5 : ℝ) * (11 / 2)))
    (approxPoleT0 - (6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10)) := by rfl

@[simp, grind =] lemma mem_regionR2_iff {T : ℝ} : T ∈ regionR2 ↔
    -((6 : ℝ) ^ (1 / 5 : ℝ) * (11 / 2)) < T ∧
      T ≤ approxPoleT0 - (6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10) := by rfl

/-- Complex matching circle $R_3 = \{T \in \mathbb{C} : |T - T_0| = 6^{1/5} \cdot 7/10,\
T \neq T_0 - 6^{1/5} \cdot 7/10\}$. -/
noncomputable def regionR3Complex : Set ℂ :=
  {T : ℂ | ‖T - (approxPoleT0 : ℂ)‖ = (6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10) ∧
    T ≠ (approxPoleT0 : ℂ) - (((6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10) : ℝ) : ℂ)}

lemma regionR3Complex_def : regionR3Complex =
    {T : ℂ | ‖T - (approxPoleT0 : ℂ)‖ = (6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10) ∧
      T ≠ (approxPoleT0 : ℂ) - (((6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10) : ℝ) : ℂ)} := by rfl

@[simp, grind =] lemma mem_regionR3Complex_iff {T : ℂ} : T ∈ regionR3Complex ↔
    ‖T - (approxPoleT0 : ℂ)‖ = (6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10) ∧
      T ≠ (approxPoleT0 : ℂ) - (((6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10) : ℝ) : ℂ) := by rfl

/-- Near-pole real extension interval $R_4(\varepsilon) = (T_0 - 6^{1/5} \cdot 7/10,
T_0 - \varepsilon)$. -/
noncomputable def regionR4 (ε : ℝ) : Set ℝ :=
  Set.Ioo (approxPoleT0 - (6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10)) (approxPoleT0 - ε)

lemma regionR4_def (ε : ℝ) : regionR4 ε =
    Set.Ioo (approxPoleT0 - (6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10)) (approxPoleT0 - ε) := by rfl

@[simp, grind =] lemma mem_regionR4_iff {ε T : ℝ} : T ∈ regionR4 ε ↔
    approxPoleT0 - (6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10) < T ∧ T < approxPoleT0 - ε := by rfl

/-- Four-term early-time asymptotic approximation $X_{\mathrm{Asymp}}(T)$. -/
noncomputable def xAsymp (T : ℝ) : ℝ :=
  Real.sqrt (-T) * (1 + (1 / 8 : ℝ) * (-T) ^ (-(5 / 2 : ℝ)) -
    (49 / 128 : ℝ) * (-T) ^ (-5 : ℝ) + (1225 / 256 : ℝ) * (-T) ^ (-(15 / 2 : ℝ)))

lemma xAsymp_def (T : ℝ) : xAsymp T = Real.sqrt (-T) * (1 + (1 / 8 : ℝ) * (-T) ^ (-(5 / 2 : ℝ)) -
    (49 / 128 : ℝ) * (-T) ^ (-5 : ℝ) + (1225 / 256 : ℝ) * (-T) ^ (-(15 / 2 : ℝ))) := by rfl

@[simp, grind =] lemma xAsymp_apply (T : ℝ) : xAsymp T = Real.sqrt (-T) *
    (1 + (1 / 8 : ℝ) * (-T) ^ (-(5 / 2 : ℝ)) - (49 / 128 : ℝ) * (-T) ^ (-5 : ℝ) +
      (1225 / 256 : ℝ) * (-T) ^ (-(15 / 2 : ℝ))) := by rfl

private lemma xAsymp_eq_rpow {T : ℝ} (hT : T < 0) : xAsymp T = (-T) ^ (1 / 2 : ℝ) +
    (1 / 8 : ℝ) * (-T) ^ (-2 : ℝ) - (49 / 128 : ℝ) * (-T) ^ (-(9 / 2 : ℝ)) +
      (1225 / 256 : ℝ) * (-T) ^ (-7 : ℝ) := by
  have hpos : 0 < -T := neg_pos.mpr hT
  have hp : ∀ a b : ℝ, (-T) ^ a * (-T) ^ b = (-T) ^ (a + b) :=
    fun a b ↦ (Real.rpow_add hpos a b).symm
  rw [xAsymp_apply, Real.sqrt_eq_rpow, mul_add, mul_sub, mul_add, mul_one]
  simp only [mul_comm ((-T) ^ (1 / 2 : ℝ)) _, mul_assoc, hp]
  norm_num

/-- For $T < 0$, `xAsymp T` equals `∑ k ∈ Finset.range 4, transitionTerm k T`. -/
theorem xAsymp_eq_sum_transitionTerm {T : ℝ} (hT : T < 0) :
    xAsymp T = ∑ k ∈ Finset.range 4, transitionTerm k T := by
  rw [xAsymp_eq_rpow hT, show (4 : ℕ) = 0 + 1 + 1 + 1 + 1 by rfl, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  simp only [transitionTerm_apply, ODE.painleveIAlpha_zero, ODE.painleveIAlpha_one,
    ODE.painleveIAlpha_two, ODE.painleveIAlpha_three, pow_zero, pow_one]
  norm_num; ring

private lemma hasDerivAt_neg_rpow {T α : ℝ} (hT : T < 0) :
    HasDerivAt (fun t : ℝ ↦ (-t) ^ α) (-α * (-T) ^ (α - 1)) T :=
  ((Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hT).ne')).comp T
    (hasDerivAt_id T).neg).congr_deriv (by ring)

/-- Exact ODE residual identity for `xAsymp` on $T < 0$. -/
theorem piResidual_xAsymp_eq {T : ℝ} (hT : T < 0) : piResidual xAsymp T =
    (4412401 / 16384 : ℝ) * (-T) ^ (-9 : ℝ) - (60025 / 16384 : ℝ) * (-T) ^ (-(23 / 2 : ℝ)) +
      (1500625 / 65536 : ℝ) * (-T) ^ (-14 : ℝ) := by
  have hpos : 0 < -T := neg_pos.mpr hT
  let F₁ : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * (-t) ^ (-(1 / 2 : ℝ)) + (1 / 4 : ℝ) * (-t) ^ (-3 : ℝ) -
    (441 / 256 : ℝ) * (-t) ^ (-(11 / 2 : ℝ)) + (8575 / 256 : ℝ) * (-t) ^ (-8 : ℝ)
  have hev1 : deriv xAsymp =ᶠ[𝓝 T] F₁ :=
    eventuallyEq_iff_exists_mem.mpr ⟨Set.Iio 0, isOpen_Iio.mem_nhds hT, fun t ht ↦ by
      have hev : xAsymp =ᶠ[𝓝 t] fun u ↦ (-u) ^ (1 / 2 : ℝ) + (1 / 8 : ℝ) * (-u) ^ (-2 : ℝ) -
          (49 / 128 : ℝ) * (-u) ^ (-(9 / 2 : ℝ)) + (1225 / 256 : ℝ) * (-u) ^ (-7 : ℝ) :=
        eventuallyEq_iff_exists_mem.mpr
          ⟨Set.Iio 0, isOpen_Iio.mem_nhds ht, fun u hu ↦ xAsymp_eq_rpow hu⟩
      have hd : HasDerivAt (fun u ↦ (-u) ^ (1 / 2 : ℝ) + (1 / 8 : ℝ) * (-u) ^ (-2 : ℝ) -
            (49 / 128 : ℝ) * (-u) ^ (-(9 / 2 : ℝ)) +
            (1225 / 256 : ℝ) * (-u) ^ (-7 : ℝ)) (F₁ t) t := by
        convert ((((hasDerivAt_neg_rpow (α := 1 / 2) ht).add
          ((hasDerivAt_neg_rpow (α := -2) ht).const_mul (1 / 8 : ℝ))).sub
          ((hasDerivAt_neg_rpow (α := -(9 / 2)) ht).const_mul (49 / 128 : ℝ))).add
          ((hasDerivAt_neg_rpow (α := -7) ht).const_mul (1225 / 256 : ℝ))) using 1
        dsimp [F₁]; norm_num; ring
      exact (hd.congr_of_eventuallyEq hev).deriv⟩
  have hd2 : HasDerivAt F₁ (-(1 / 4 : ℝ) * (-T) ^ (-(3 / 2 : ℝ)) + (3 / 4 : ℝ) * (-T) ^ (-4 : ℝ) -
      (4851 / 512 : ℝ) * (-T) ^ (-(13 / 2 : ℝ)) + (8575 / 32 : ℝ) * (-T) ^ (-9 : ℝ)) T := by
    convert ((((hasDerivAt_neg_rpow (α := -(1 / 2)) hT).const_mul (-(1 / 2 : ℝ))).add
      ((hasDerivAt_neg_rpow (α := -3) hT).const_mul (1 / 4 : ℝ))).sub
      ((hasDerivAt_neg_rpow (α := -(11 / 2)) hT).const_mul (441 / 256 : ℝ))).add
      ((hasDerivAt_neg_rpow (α := -8) hT).const_mul (8575 / 256 : ℝ)) using 1
    norm_num; ring
  rw [piResidual_apply, (hd2.congr_of_eventuallyEq hev1).deriv, xAsymp_eq_rpow hT]
  have hp : ∀ a b : ℝ, (-T) ^ a * (-T) ^ b = (-T) ^ (a + b) :=
    fun a b ↦ (Real.rpow_add hpos a b).symm
  have p1 : (-T) ^ (1 / 2 : ℝ) * (-T) ^ (1 / 2 : ℝ) = -T := by rw [hp]; norm_num
  have p2 : (-T) ^ (1 / 2 : ℝ) * (-T) ^ (-2 : ℝ) = (-T) ^ (-(3 / 2 : ℝ)) := by rw [hp]; norm_num
  have p3 : (-T) ^ (1 / 2 : ℝ) * (-T) ^ (-(9 / 2 : ℝ)) = (-T) ^ (-4 : ℝ) := by rw [hp]; norm_num
  have p4 : (-T) ^ (-2 : ℝ) * (-T) ^ (-2 : ℝ) = (-T) ^ (-4 : ℝ) := by rw [hp]; norm_num
  have p5 : (-T) ^ (1 / 2 : ℝ) * (-T) ^ (-7 : ℝ) = (-T) ^ (-(13 / 2 : ℝ)) := by rw [hp]; norm_num
  have p6 : (-T) ^ (-2 : ℝ) * (-T) ^ (-(9 / 2 : ℝ)) = (-T) ^ (-(13 / 2 : ℝ)) := by
    rw [hp]; norm_num
  have p7 : (-T) ^ (-2 : ℝ) * (-T) ^ (-7 : ℝ) = (-T) ^ (-9 : ℝ) := by rw [hp]; norm_num
  have p8 : (-T) ^ (-(9 / 2 : ℝ)) * (-T) ^ (-(9 / 2 : ℝ)) = (-T) ^ (-9 : ℝ) := by
    rw [hp]; norm_num
  have p9 : (-T) ^ (-(9 / 2 : ℝ)) * (-T) ^ (-7 : ℝ) = (-T) ^ (-(23 / 2 : ℝ)) := by
    rw [hp]; norm_num
  have p10 : (-T) ^ (-7 : ℝ) * (-T) ^ (-7 : ℝ) = (-T) ^ (-14 : ℝ) := by rw [hp]; norm_num
  linear_combination p1 + (1 / 4 : ℝ) * p2 - (49 / 64 : ℝ) * p3 + (1 / 64 : ℝ) * p4 +
    (1225 / 128 : ℝ) * p5 - (49 / 512 : ℝ) * p6 + (1225 / 1024 : ℝ) * p7 +
    (2401 / 16384 : ℝ) * p8 - (60025 / 16384 : ℝ) * p9 + (1500625 / 65536 : ℝ) * p10

/-- Early-time ODE residual decay $\Delta_{\mathrm{Asymp}}(T) = O((-T)^{-9})$ as
$T \to -\infty$. -/
theorem piResidual_xAsymp_isBigO :
    IsBigO atBot (piResidual xAsymp) (fun T : ℝ ↦ (-T) ^ (-9 : ℝ)) := by
  have hle : ∀ c p : ℝ, 0 ≤ c → p ≤ -9 →
      IsBigO atBot (fun T : ℝ ↦ c * (-T) ^ p) (fun T : ℝ ↦ (-T) ^ (-9 : ℝ)) := fun c p hc hp ↦
    IsBigO.of_bound c <| by
      filter_upwards [eventually_le_atBot (-1 : ℝ)] with T hT
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc,
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hp) hc
  refine (((hle (4412401 / 16384) (-9) (by norm_num) le_rfl).sub
      (hle (60025 / 16384) (-(23 / 2)) (by norm_num) (by norm_num))).add
      (hle (1500625 / 65536) (-14) (by norm_num) (by norm_num))).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with T hT
  exact (piResidual_xAsymp_eq hT).symm

/-- Adali–Tanveer complex Borel kernel $\mathcal{W}_0(z, s)$. -/
noncomputable def w0Kernel (z s : ℂ) : ℂ :=
  -(4412401 : ℂ) / (245760 * z ^ 7 * (((54 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) *
    ((1 + Complex.I * s) ^ (-(15 / 2 : ℂ)) -
      (1225 * (Real.sqrt 6 : ℂ) / (540294 * z ^ 2)) * (1 + Complex.I * s) ^ (-(19 / 2 : ℂ)) +
      (30625 / (2161176 * z ^ 4)) * (1 + Complex.I * s) ^ (-(23 / 2 : ℂ)))

lemma w0Kernel_def (z s : ℂ) : w0Kernel z s =
    -(4412401 : ℂ) / (245760 * z ^ 7 * (((54 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) *
      ((1 + Complex.I * s) ^ (-(15 / 2 : ℂ)) -
        (1225 * (Real.sqrt 6 : ℂ) / (540294 * z ^ 2)) * (1 + Complex.I * s) ^ (-(19 / 2 : ℂ)) +
        (30625 / (2161176 * z ^ 4)) * (1 + Complex.I * s) ^ (-(23 / 2 : ℂ))) := by rfl

@[simp, grind =] lemma w0Kernel_apply (z s : ℂ) : w0Kernel z s =
    -(4412401 : ℂ) / (245760 * z ^ 7 * (((54 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) *
      ((1 + Complex.I * s) ^ (-(15 / 2 : ℂ)) -
        (1225 * (Real.sqrt 6 : ℂ) / (540294 * z ^ 2)) * (1 + Complex.I * s) ^ (-(19 / 2 : ℂ)) +
        (30625 / (2161176 * z ^ 4)) * (1 + Complex.I * s) ^ (-(23 / 2 : ℂ))) := by rfl

/-- Adali–Tanveer Laplace–Borel correction $\widetilde{w}_0(T)$ on $R_1$. -/
noncomputable def wTilde0 (T : ℝ) : ℝ := Complex.re <| ∫ s in Set.Ioi (0 : ℝ),
  Complex.exp (-((s : ℂ) * ((4 * Real.sqrt 2 / 5 * (-T) ^ (5 / 4 : ℝ) : ℝ) : ℂ))) *
    w0Kernel (((-T) ^ (5 / 4 : ℝ) / (6 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) (s : ℂ)

lemma wTilde0_def (T : ℝ) : wTilde0 T = Complex.re (∫ s in Set.Ioi (0 : ℝ),
    Complex.exp (-((s : ℂ) * ((4 * Real.sqrt 2 / 5 * (-T) ^ (5 / 4 : ℝ) : ℝ) : ℂ))) *
      w0Kernel (((-T) ^ (5 / 4 : ℝ) / (6 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) (s : ℂ)) := by rfl

@[simp, grind =] lemma wTilde0_apply (T : ℝ) : wTilde0 T = Complex.re (∫ s in Set.Ioi (0 : ℝ),
    Complex.exp (-((s : ℂ) * ((4 * Real.sqrt 2 / 5 * (-T) ^ (5 / 4 : ℝ) : ℝ) : ℂ))) *
      w0Kernel (((-T) ^ (5 / 4 : ℝ) / (6 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) (s : ℂ)) := by rfl

private lemma norm_one_add_I_mul_cpow_le_one (s p : ℝ) (hp : p ≤ 0) :
    ‖(1 + Complex.I * (s : ℂ)) ^ (p : ℂ)‖ ≤ 1 := by
  have hw_ne : 1 + Complex.I * (s : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hnorm_ge : 1 ≤ ‖1 + Complex.I * (s : ℂ)‖ :=
    (by simp : (1 : ℝ) = |(1 + Complex.I * (s : ℂ)).re|).trans_le (Complex.abs_re_le_norm _)
  rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.norm_exp,
    show ((Complex.log (1 + Complex.I * (s : ℂ))) * (p : ℂ)).re =
      Real.log ‖1 + Complex.I * (s : ℂ)‖ * p by simp [Complex.log_re],
    ← Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hnorm_ge)]
  exact Real.rpow_le_one_of_one_le_of_nonpos hnorm_ge hp

/-- For every $T < 0$, the integrand defining `wTilde0 T` is Bochner integrable on `(0, ∞)`. -/
theorem integrableOn_wTilde0_integrand {T : ℝ} (hT : T < 0) :
    IntegrableOn (fun s : ℝ ↦
      Complex.exp (-((s : ℂ) * ((4 * Real.sqrt 2 / 5 * (-T) ^ (5 / 4 : ℝ) : ℝ) : ℂ))) *
        w0Kernel (((-T) ^ (5 / 4 : ℝ) / (6 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) (s : ℂ)) (Set.Ioi 0) := by
  set a : ℝ := 4 * Real.sqrt 2 / 5 * (-T) ^ (5 / 4 : ℝ)
  set z : ℂ := (((-T) ^ (5 / 4 : ℝ) / (6 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)
  have ha : 0 < a := mul_pos (by positivity) (Real.rpow_pos_of_pos (neg_pos.mpr hT) _)
  set C₀ : ℝ := ‖-(4412401 : ℂ) / (245760 * z ^ 7 * (((54 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ))‖
  set C₁ : ℝ := ‖1225 * (Real.sqrt 6 : ℂ) / (540294 * z ^ 2)‖
  set C₂ : ℝ := ‖(30625 : ℂ) / (2161176 * z ^ 4)‖
  have hslit : ∀ s : ℝ, 1 + Complex.I * (s : ℂ) ∈ Complex.slitPlane := fun s ↦
    Or.inl (by simp : 0 < (1 + Complex.I * (s : ℂ)).re)
  have hbase : Continuous fun s : ℝ ↦ 1 + Complex.I * (s : ℂ) :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have hcont : Continuous fun s : ℝ ↦ Complex.exp (-((s : ℂ) * (a : ℂ))) * w0Kernel z (s : ℂ) :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).neg)).mul
      (continuous_const.mul (((hbase.cpow continuous_const hslit).sub
        (continuous_const.mul (hbase.cpow continuous_const hslit))).add
        (continuous_const.mul (hbase.cpow continuous_const hslit))))
  refine ((integrableOn_exp_mul_complex_Ioi (a := -(a : ℂ)) (by simpa using ha) 0).norm.const_mul
    (C₀ * (1 + C₁ + C₂))).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  have hw0 : ‖w0Kernel z (s : ℂ)‖ ≤ C₀ * (1 + C₁ + C₂) := by
    rw [w0Kernel_apply, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    set u₁ := (1 + Complex.I * (s : ℂ)) ^ (-(15 / 2 : ℂ))
    set u₂ := (1225 * (Real.sqrt 6 : ℂ) / (540294 * z ^ 2)) *
      (1 + Complex.I * (s : ℂ)) ^ (-(19 / 2 : ℂ))
    set u₃ := ((30625 : ℂ) / (2161176 * z ^ 4)) * (1 + Complex.I * (s : ℂ)) ^ (-(23 / 2 : ℂ))
    have h15 : ‖u₁‖ ≤ 1 := by
      simpa [u₁] using norm_one_add_I_mul_cpow_le_one s (-(15 / 2 : ℝ)) (by norm_num)
    have h19 : ‖(1 + Complex.I * (s : ℂ)) ^ (-(19 / 2 : ℂ))‖ ≤ 1 := by
      simpa using norm_one_add_I_mul_cpow_le_one s (-(19 / 2 : ℝ)) (by norm_num)
    have h23 : ‖(1 + Complex.I * (s : ℂ)) ^ (-(23 / 2 : ℂ))‖ ≤ 1 := by
      simpa using norm_one_add_I_mul_cpow_le_one s (-(23 / 2 : ℝ)) (by norm_num)
    calc ‖u₁ - u₂ + u₃‖ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ :=
          (norm_add_le (u₁ - u₂) u₃).trans (add_le_add (norm_sub_le u₁ u₂) le_rfl)
      _ ≤ 1 + C₁ * 1 + C₂ * 1 := by
          rw [norm_mul, norm_mul]
          exact add_le_add (add_le_add h15 (mul_le_mul_of_nonneg_left h19 (norm_nonneg _)))
            (mul_le_mul_of_nonneg_left h23 (norm_nonneg _))
      _ = 1 + C₁ + C₂ := by ring
  rw [norm_mul, show -((s : ℂ) * (a : ℂ)) = -(a : ℂ) * (s : ℂ) by ring]
  exact (mul_le_mul_of_nonneg_left hw0 (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- Affine Chebyshev rescaling on `regionR2` appearing in `P₂(T)`. -/
noncomputable def chebyshevCoordR2 (T : ℝ) : ℝ :=
  -(T - approxPoleT0 / 2 + (31 / 10 : ℝ) * (6 : ℝ) ^ (1 / 5 : ℝ)) /
    (approxPoleT0 / 2 + (12 / 5 : ℝ) * (6 : ℝ) ^ (1 / 5 : ℝ))

lemma chebyshevCoordR2_def (T : ℝ) : chebyshevCoordR2 T =
    -(T - approxPoleT0 / 2 + (31 / 10 : ℝ) * (6 : ℝ) ^ (1 / 5 : ℝ)) /
      (approxPoleT0 / 2 + (12 / 5 : ℝ) * (6 : ℝ) ^ (1 / 5 : ℝ)) := by rfl

@[simp, grind =] lemma chebyshevCoordR2_apply (T : ℝ) : chebyshevCoordR2 T =
    -(T - approxPoleT0 / 2 + (31 / 10 : ℝ) * (6 : ℝ) ^ (1 / 5 : ℝ)) /
      (approxPoleT0 / 2 + (12 / 5 : ℝ) * (6 : ℝ) ^ (1 / 5 : ℝ)) := by rfl

/-- Degree-22 Chebyshev polynomial $P_2(T)$ on `regionR2` parameterized by `b : Fin 23 → ℝ`. -/
noncomputable def polyP2 (b : Fin 23 → ℝ) (T : ℝ) : ℝ :=
  ∑ k : Fin 23, b k * chebyshevCoordR2 T ^ (k : ℕ)

lemma polyP2_def (b : Fin 23 → ℝ) (T : ℝ) :
    polyP2 b T = ∑ k : Fin 23, b k * chebyshevCoordR2 T ^ (k : ℕ) := by rfl

@[simp, grind =] lemma polyP2_apply (b : Fin 23 → ℝ) (T : ℝ) :
    polyP2 b T = ∑ k : Fin 23, b k * chebyshevCoordR2 T ^ (k : ℕ) := by rfl

/-- The Chebyshev coordinate map `chebyshevCoordR2` maps `regionR2` onto `Set.Ico (-1 : ℝ) 1`. -/
theorem image_chebyshevCoordR2_regionR2 : chebyshevCoordR2 '' regionR2 = Set.Ico (-1 : ℝ) 1 := by
  set D : ℝ := approxPoleT0 / 2 + (12 / 5 : ℝ) * (6 : ℝ) ^ (1 / 5 : ℝ)
  have hD : 0 < D := by
    dsimp [D]; linarith [approxPoleT0_pos, show (0 : ℝ) < (6 : ℝ) ^ (1 / 5 : ℝ) by positivity]
  ext u; simp only [Set.mem_image, mem_regionR2_iff, Set.mem_Ico]; constructor
  · rintro ⟨T, ⟨hL, hR⟩, rfl⟩
    rw [chebyshevCoordR2_apply, le_div_iff₀ hD, div_lt_iff₀ hD]
    dsimp [D]; constructor <;> linarith
  · rintro ⟨hu_lo, hu_hi⟩
    refine ⟨approxPoleT0 / 2 - (31 / 10 : ℝ) * (6 : ℝ) ^ (1 / 5 : ℝ) - u * D,
      ⟨by dsimp [D] at *; nlinarith, by dsimp [D] at *; nlinarith⟩, ?_⟩
    rw [chebyshevCoordR2_apply, show -(approxPoleT0 / 2 - (31 / 10 : ℝ) * (6 : ℝ) ^ (1 / 5 : ℝ) -
        u * D - approxPoleT0 / 2 + (31 / 10 : ℝ) * (6 : ℝ) ^ (1 / 5 : ℝ)) = u * D by ring,
      mul_div_cancel_right₀ u hD.ne']

/-- Recursive Laurent pole coefficients $\widehat{a}_n$. -/
noncomputable def laurentPoleCoeff (Tpole a2 : ℝ) : ℕ → ℝ
  | 0 => Tpole / ((6 : ℝ) ^ (1 / 5 : ℝ) * 10)
  | 1 => -(1 / 6 : ℝ)
  | 2 => a2
  | 3 => 0
  | n + 4 => -(6 : ℝ) / (((n : ℝ) + 9) * ((n : ℝ) + 2)) *
      ∑ k ∈ (Finset.range (n + 1)).attach,
        have : k.1 < n + 4 := by have := Finset.mem_range.mp k.2; omega
        have : n - k.1 < n + 4 := by omega
        laurentPoleCoeff Tpole a2 k.1 * laurentPoleCoeff Tpole a2 (n - k.1)

@[simp, grind =] lemma laurentPoleCoeff_zero (Tpole a2 : ℝ) :
    laurentPoleCoeff Tpole a2 0 = Tpole / ((6 : ℝ) ^ (1 / 5 : ℝ) * 10) := by
  rw [laurentPoleCoeff]

@[simp, grind =] lemma laurentPoleCoeff_one (Tpole a2 : ℝ) :
    laurentPoleCoeff Tpole a2 1 = -(1 / 6 : ℝ) := by rw [laurentPoleCoeff]

@[simp, grind =] lemma laurentPoleCoeff_two (Tpole a2 : ℝ) :
    laurentPoleCoeff Tpole a2 2 = a2 := by rw [laurentPoleCoeff]

@[simp, grind =] lemma laurentPoleCoeff_three (Tpole a2 : ℝ) :
    laurentPoleCoeff Tpole a2 3 = 0 := by rw [laurentPoleCoeff]

theorem laurentPoleCoeff_add_four (Tpole a2 : ℝ) (n : ℕ) :
    laurentPoleCoeff Tpole a2 (n + 4) = -(6 : ℝ) / (((n : ℝ) + 9) * ((n : ℝ) + 2)) *
      ∑ k ∈ Finset.range (n + 1),
        laurentPoleCoeff Tpole a2 k * laurentPoleCoeff Tpole a2 (n - k) := by
  rw [laurentPoleCoeff]
  exact congrArg _ (Finset.sum_attach (Finset.range (n + 1))
    (fun k ↦ laurentPoleCoeff Tpole a2 k * laurentPoleCoeff Tpole a2 (n - k)))

/-- Adali–Tanveer numerical coefficient $c_2 = 19949 / 321055$. -/
noncomputable def c2AdaliTanveer : ℝ := (19949 / 321055 : ℝ)

lemma c2AdaliTanveer_def : c2AdaliTanveer = (19949 / 321055 : ℝ) := by rfl

/-- Degree-17 local pole polynomial $P_3(u) = \sum_{k=0}^{17} c_k u^k$. -/
noncomputable def polyP3 (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 18, laurentPoleCoeff approxPoleT0 c2AdaliTanveer k * u ^ k

lemma polyP3_def (u : ℝ) :
    polyP3 u = ∑ k ∈ Finset.range 18, laurentPoleCoeff approxPoleT0 c2AdaliTanveer k * u ^ k := by
  rfl

@[simp, grind =] lemma polyP3_apply (u : ℝ) :
    polyP3 u = ∑ k ∈ Finset.range 18, laurentPoleCoeff approxPoleT0 c2AdaliTanveer k * u ^ k := by
  rfl

/-- Complex degree-17 local pole polynomial $P_3(u)$ on $R_3$. -/
noncomputable def polyP3Complex (u : ℂ) : ℂ :=
  ∑ k ∈ Finset.range 18, (laurentPoleCoeff approxPoleT0 c2AdaliTanveer k : ℂ) * u ^ k

lemma polyP3Complex_def (u : ℂ) : polyP3Complex u =
    ∑ k ∈ Finset.range 18, (laurentPoleCoeff approxPoleT0 c2AdaliTanveer k : ℂ) * u ^ k := by
  rfl

@[simp, grind =] lemma polyP3Complex_apply (u : ℂ) : polyP3Complex u =
    ∑ k ∈ Finset.range 18, (laurentPoleCoeff approxPoleT0 c2AdaliTanveer k : ℂ) * u ^ k := by
  rfl

/-- Piecewise real Adali–Tanveer analytic approximation $X_0(T)$. -/
noncomputable def approxTritronquee (b : Fin 23 → ℝ) (T : ℝ) : ℝ :=
  if T ≤ -((6 : ℝ) ^ (1 / 5 : ℝ) * (11 / 2)) then xAsymp T + Real.sqrt (-T) * wTilde0 T
  else if T ≤ approxPoleT0 - (6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10) then
    -(6 : ℝ) / (T - approxPoleT0) ^ 2 + (6 : ℝ) ^ (3 / 5 : ℝ) * polyP2 b T
  else -(6 : ℝ) / (T - approxPoleT0) ^ 2 + (6 : ℝ) ^ (1 / 5 : ℝ) * (T - approxPoleT0) ^ 2 *
    polyP3 ((approxPoleT0 - T) / (6 : ℝ) ^ (1 / 5 : ℝ))

lemma approxTritronquee_def (b : Fin 23 → ℝ) (T : ℝ) : approxTritronquee b T =
    if T ≤ -((6 : ℝ) ^ (1 / 5 : ℝ) * (11 / 2)) then xAsymp T + Real.sqrt (-T) * wTilde0 T
    else if T ≤ approxPoleT0 - (6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10) then
      -(6 : ℝ) / (T - approxPoleT0) ^ 2 + (6 : ℝ) ^ (3 / 5 : ℝ) * polyP2 b T
    else -(6 : ℝ) / (T - approxPoleT0) ^ 2 + (6 : ℝ) ^ (1 / 5 : ℝ) * (T - approxPoleT0) ^ 2 *
      polyP3 ((approxPoleT0 - T) / (6 : ℝ) ^ (1 / 5 : ℝ)) := by rfl

@[simp, grind =] lemma approxTritronquee_apply (b : Fin 23 → ℝ) (T : ℝ) :
    approxTritronquee b T =
      if T ≤ -((6 : ℝ) ^ (1 / 5 : ℝ) * (11 / 2)) then xAsymp T + Real.sqrt (-T) * wTilde0 T
      else if T ≤ approxPoleT0 - (6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10) then
        -(6 : ℝ) / (T - approxPoleT0) ^ 2 + (6 : ℝ) ^ (3 / 5 : ℝ) * polyP2 b T
      else -(6 : ℝ) / (T - approxPoleT0) ^ 2 + (6 : ℝ) ^ (1 / 5 : ℝ) * (T - approxPoleT0) ^ 2 *
        polyP3 ((approxPoleT0 - T) / (6 : ℝ) ^ (1 / 5 : ℝ)) := by rfl

/-- On `regionR1`, `approxTritronquee b T` reduces to the Borel-resummed early-time branch. -/
theorem approxTritronquee_of_mem_regionR1 (b : Fin 23 → ℝ) {T : ℝ} (hT : T ∈ regionR1) :
    approxTritronquee b T = xAsymp T + Real.sqrt (-T) * wTilde0 T := by
  rw [approxTritronquee_apply, ite_eq_left_iff.mpr fun h ↦ absurd (mem_regionR1_iff.mp hT) h]

/-- On `regionR2`, `approxTritronquee b T` reduces to the pole plus `polyP2`. -/
theorem approxTritronquee_of_mem_regionR2 (b : Fin 23 → ℝ) {T : ℝ} (hT : T ∈ regionR2) :
    approxTritronquee b T =
      -(6 : ℝ) / (T - approxPoleT0) ^ 2 + (6 : ℝ) ^ (3 / 5 : ℝ) * polyP2 b T := by
  rcases mem_regionR2_iff.mp hT with ⟨hgt, hle⟩
  rw [approxTritronquee_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt),
    ite_eq_left_iff.mpr fun h ↦ absurd hle h]

/-- On `regionR4 ε`, `approxTritronquee b T` reduces to the local Taylor-Laurent branch. -/
theorem approxTritronquee_of_mem_regionR4 (b : Fin 23 → ℝ) {ε T : ℝ} (hT : T ∈ regionR4 ε) :
    approxTritronquee b T = -(6 : ℝ) / (T - approxPoleT0) ^ 2 +
      (6 : ℝ) ^ (1 / 5 : ℝ) * (T - approxPoleT0) ^ 2 *
        polyP3 ((approxPoleT0 - T) / (6 : ℝ) ^ (1 / 5 : ℝ)) := by
  have hgt : approxPoleT0 - (6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10) < T := (mem_regionR4_iff.mp hT).1
  have h6pos : (0 : ℝ) < (6 : ℝ) ^ (1 / 5 : ℝ) := by positivity
  have hR1 : ¬ (T ≤ -((6 : ℝ) ^ (1 / 5 : ℝ) * (11 / 2))) := by linarith [approxPoleT0_pos]
  rw [approxTritronquee_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hR1,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]

/-- Complex Adali–Tanveer formula on $R_3 \subset \mathbb{C}$. -/
noncomputable def approxTritronqueeComplex (T : ℂ) : ℂ :=
  -(6 : ℂ) / (T - (approxPoleT0 : ℂ)) ^ 2 + (((6 : ℝ) ^ (1 / 5 : ℝ) : ℝ) : ℂ) *
    (T - (approxPoleT0 : ℂ)) ^ 2 *
    polyP3Complex (((approxPoleT0 : ℂ) - T) / (((6 : ℝ) ^ (1 / 5 : ℝ) : ℝ) : ℂ))

lemma approxTritronqueeComplex_def (T : ℂ) : approxTritronqueeComplex T =
    -(6 : ℂ) / (T - (approxPoleT0 : ℂ)) ^ 2 + (((6 : ℝ) ^ (1 / 5 : ℝ) : ℝ) : ℂ) *
      (T - (approxPoleT0 : ℂ)) ^ 2 *
      polyP3Complex (((approxPoleT0 : ℂ) - T) / (((6 : ℝ) ^ (1 / 5 : ℝ) : ℝ) : ℂ)) := by rfl

@[simp, grind =] lemma approxTritronqueeComplex_apply (T : ℂ) : approxTritronqueeComplex T =
    -(6 : ℂ) / (T - (approxPoleT0 : ℂ)) ^ 2 + (((6 : ℝ) ^ (1 / 5 : ℝ) : ℝ) : ℂ) *
      (T - (approxPoleT0 : ℂ)) ^ 2 *
      polyP3Complex (((approxPoleT0 : ℂ) - T) / (((6 : ℝ) ^ (1 / 5 : ℝ) : ℝ) : ℂ)) := by rfl

/-- Printed Appendix A partial sum (with `- 6^{2/5}` instead of `+ 6^{1/5}`). -/
noncomputable def printedPolePartialSum (Tpole a2 : ℝ) (N : ℕ) (T : ℝ) : ℝ :=
  -(6 : ℝ) / (T - Tpole) ^ 2 - (6 : ℝ) ^ (2 / 5 : ℝ) * (T - Tpole) ^ 2 *
    ∑ j ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ j * (laurentPoleCoeff Tpole a2 j / (6 : ℝ) ^ ((j : ℝ) / 5)) * (T - Tpole) ^ j

lemma printedPolePartialSum_def (Tpole a2 : ℝ) (N : ℕ) (T : ℝ) :
    printedPolePartialSum Tpole a2 N T = -(6 : ℝ) / (T - Tpole) ^ 2 - (6 : ℝ) ^ (2 / 5 : ℝ) *
      (T - Tpole) ^ 2 * ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j *
        (laurentPoleCoeff Tpole a2 j / (6 : ℝ) ^ ((j : ℝ) / 5)) * (T - Tpole) ^ j := by rfl

@[simp, grind =] lemma printedPolePartialSum_apply (Tpole a2 : ℝ) (N : ℕ) (T : ℝ) :
    printedPolePartialSum Tpole a2 N T = -(6 : ℝ) / (T - Tpole) ^ 2 - (6 : ℝ) ^ (2 / 5 : ℝ) *
      (T - Tpole) ^ 2 * ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j *
        (laurentPoleCoeff Tpole a2 j / (6 : ℝ) ^ ((j : ℝ) / 5)) * (T - Tpole) ^ j := by rfl

/-- Repaired Appendix A partial sum (replacing `- 6^{2/5}` by `+ 6^{1/5}`). -/
noncomputable def repairedPolePartialSum (Tpole a2 : ℝ) (N : ℕ) (T : ℝ) : ℝ :=
  -(6 : ℝ) / (T - Tpole) ^ 2 + (6 : ℝ) ^ (1 / 5 : ℝ) * (T - Tpole) ^ 2 *
    ∑ j ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ j * (laurentPoleCoeff Tpole a2 j / (6 : ℝ) ^ ((j : ℝ) / 5)) * (T - Tpole) ^ j

lemma repairedPolePartialSum_def (Tpole a2 : ℝ) (N : ℕ) (T : ℝ) :
    repairedPolePartialSum Tpole a2 N T = -(6 : ℝ) / (T - Tpole) ^ 2 + (6 : ℝ) ^ (1 / 5 : ℝ) *
      (T - Tpole) ^ 2 * ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j *
        (laurentPoleCoeff Tpole a2 j / (6 : ℝ) ^ ((j : ℝ) / 5)) * (T - Tpole) ^ j := by rfl

@[simp, grind =] lemma repairedPolePartialSum_apply (Tpole a2 : ℝ) (N : ℕ) (T : ℝ) :
    repairedPolePartialSum Tpole a2 N T = -(6 : ℝ) / (T - Tpole) ^ 2 + (6 : ℝ) ^ (1 / 5 : ℝ) *
      (T - Tpole) ^ 2 * ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j *
        (laurentPoleCoeff Tpole a2 j / (6 : ℝ) ^ ((j : ℝ) / 5)) * (T - Tpole) ^ j := by rfl

private noncomputable def polyQ (β : ℕ → ℝ) (N : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (N + 1), Polynomial.C (β j) * Polynomial.X ^ j

private noncomputable def poleResPoly (Tpole : ℝ) (β : ℕ → ℝ) (N : ℕ) : Polynomial ℝ :=
  let p := Polynomial.X ^ 2 * polyQ β N
  Polynomial.derivative (Polynomial.derivative p) - Polynomial.C 12 * polyQ β N + p ^ 2 +
    Polynomial.C Tpole + Polynomial.X

private lemma polyQ_coeff (β : ℕ → ℝ) (N m : ℕ) :
    (polyQ β N).coeff m = if m ≤ N then β m else 0 := by
  rw [polyQ, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m ≤ N
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h,
      Finset.sum_eq_single m (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj)
        (fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hmem)]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hj_le) hm

private lemma polyQ_eval (β : ℕ → ℝ) (N : ℕ) (u : ℝ) :
    (polyQ β N).eval u = ∑ j ∈ Finset.range (N + 1), β j * u ^ j := by
  rw [polyQ, ← Polynomial.coe_evalRingHom, map_sum]; simp

private lemma poly_eval_sub_tendsto (P : Polynomial ℝ) (c : ℝ) :
    Tendsto (fun T : ℝ ↦ P.eval (T - c)) (𝓝[≠] c) (𝓝 (P.eval 0)) := by
  have hc : Continuous (fun T : ℝ ↦ P.eval (T - c)) :=
    P.continuous.comp (continuous_id.sub continuous_const)
  simpa [sub_self] using (hc.continuousAt (x := c)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {c}ᶜ))

private lemma piResidual_doublePole_add_poly {Tpole : ℝ} (β : ℕ → ℝ) (N : ℕ) {T : ℝ}
    (hT : T ≠ Tpole) : piResidual (fun t ↦ -(6 : ℝ) / (t - Tpole) ^ 2 +
      (t - Tpole) ^ 2 * ∑ j ∈ Finset.range (N + 1), β j * (t - Tpole) ^ j) T =
    (poleResPoly Tpole β N).eval (T - Tpole) := by
  let p := Polynomial.X ^ 2 * polyQ β N
  let F : ℝ → ℝ := fun t ↦ -(6 : ℝ) / (t - Tpole) ^ 2 +
    (t - Tpole) ^ 2 * ∑ j ∈ Finset.range (N + 1), β j * (t - Tpole) ^ j
  change piResidual F T = _
  have hF_eq : ∀ t : ℝ, F t = -6 * (t - Tpole) ^ (-2 : ℤ) + p.eval (t - Tpole) := fun t ↦ by
    simp only [F, p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, polyQ_eval,
      zpow_neg, zpow_ofNat]; ring
  have hsub : T - Tpole ≠ 0 := sub_ne_zero.mpr hT
  have hderiv1 : ∀ t ≠ Tpole, deriv F t =
      12 * (t - Tpole) ^ (-3 : ℤ) + (Polynomial.derivative p).eval (t - Tpole) := fun t ht ↦ by
    have h1 := ((hasDerivAt_zpow (-2 : ℤ) (t - Tpole) (Or.inl (sub_ne_zero.mpr ht))).comp t
      ((hasDerivAt_id t).sub_const Tpole)).const_mul (-6 : ℝ)
    have h2 := (p.hasDerivAt (t - Tpole)).comp t ((hasDerivAt_id t).sub_const Tpole)
    exact (((h1.add h2).congr_of_eventuallyEq
      (Eventually.of_forall hF_eq)).congr_deriv (by push_cast; ring)).deriv
  have hev1 : deriv F =ᶠ[𝓝 T] fun t ↦
      12 * (t - Tpole) ^ (-3 : ℤ) + (Polynomial.derivative p).eval (t - Tpole) :=
    eventuallyEq_iff_exists_mem.mpr ⟨{t | t ≠ Tpole}, isOpen_ne.mem_nhds hT, hderiv1⟩
  have hd2 := ((((hasDerivAt_zpow (-3 : ℤ) (T - Tpole) (Or.inl hsub)).comp T
    ((hasDerivAt_id T).sub_const Tpole)).const_mul (12 : ℝ)).add
    (((Polynomial.derivative p).hasDerivAt (T - Tpole)).comp T
      ((hasDerivAt_id T).sub_const Tpole))).congr_of_eventuallyEq hev1 |>.deriv
  have h_zpow2_sq : ((T - Tpole) ^ (-2 : ℤ)) ^ 2 = (T - Tpole) ^ (-4 : ℤ) := by
    rw [sq, ← zpow_add₀ hsub]; norm_num
  have h_zpow2_mul : (T - Tpole) ^ (-2 : ℤ) * (T - Tpole) ^ 2 = 1 := by
    rw [show (T - Tpole) ^ 2 = (T - Tpole) ^ (2 : ℤ) by rfl, ← zpow_add₀ hsub]; norm_num
  rw [piResidual_apply, hd2, hF_eq T, show (-3 - 1 : ℤ) = -4 by norm_num]
  simp only [poleResPoly, p, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, polyQ_eval]
  push_cast
  linear_combination 36 * h_zpow2_sq -
    12 * (∑ j ∈ Finset.range (N + 1), β j * (T - Tpole) ^ j) * h_zpow2_mul

private lemma poleResPoly_coeff_zero (Tpole : ℝ) (β : ℕ → ℝ) (N : ℕ) :
    (poleResPoly Tpole β N).coeff 0 = -10 * β 0 + Tpole := by
  have hp2 : (Polynomial.X ^ 2 * polyQ β N).coeff 2 = β 0 := by
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, Nat.sub_self,
      polyQ_coeff]; simp
  have hp2_0 : ((Polynomial.X ^ 2 * polyQ β N) ^ 2).coeff 0 = 0 := by
    rw [mul_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, Polynomial.coeff_X_pow_mul']; simp
  simp only [poleResPoly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_derivative,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_zero, Polynomial.coeff_X_zero]
  rw [hp2, polyQ_coeff, hp2_0]; simp; ring

private lemma poleResPoly_coeff_eq_zero (Tpole : ℝ) (β : ℕ → ℝ) (N : ℕ)
    (h0 : β 0 = Tpole / 10) (h1 : β 1 = 1 / 6) (h3 : β 3 = 0)
    (hrec : ∀ n : ℕ, β (n + 4) = -(1 / (((n : ℝ) + 9) * ((n : ℝ) + 2))) *
      ∑ k ∈ Finset.range (n + 1), β k * β (n - k)) :
    ∀ d < N + 1, (poleResPoly Tpole β N).coeff d = 0 := by
  intro d hd
  have hp_coeff : ∀ m : ℕ, (Polynomial.X ^ 2 * polyQ β N).coeff m =
      if 2 ≤ m then (polyQ β N).coeff (m - 2) else 0 := fun m ↦ Polynomial.coeff_X_pow_mul' _ 2 m
  have hp2_coeff : ∀ m : ℕ, ((Polynomial.X ^ 2 * polyQ β N) ^ 2).coeff m = if 4 ≤ m then
      ∑ k ∈ Finset.range (m - 3), (polyQ β N).coeff k * (polyQ β N).coeff (m - 4 - k) else 0 := by
    intro m; rw [mul_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, Polynomial.coeff_X_pow_mul']
    split_ifs with hm
    · rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ (polyQ β N).coeff i * (polyQ β N).coeff j) (m - 4),
        show (m - 4).succ = m - 3 by omega]
    · rfl
  have hdN : d ≤ N := Nat.lt_succ_iff.mp hd
  simp only [poleResPoly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_derivative,
    Polynomial.coeff_C_mul, Polynomial.coeff_C, Polynomial.coeff_X]
  rw [hp_coeff (d + 2), ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 2 ≤ d + 2) h,
    Nat.add_sub_cancel, polyQ_coeff, ite_eq_left_iff.mpr fun h ↦ absurd hdN h, hp2_coeff]
  rcases Nat.lt_or_ge d 4 with hd4 | hd4
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    interval_cases d <;> simp [h0, h1, h3] <;> ring
  · obtain ⟨n, rfl⟩ : ∃ n, d = n + 4 := ⟨d - 4, by omega⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 4 ≤ n + 4) h,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      show n + 4 - 3 = n + 1 by omega, Nat.add_sub_cancel]
    have hsum_eq : ∑ k ∈ Finset.range (n + 1), (polyQ β N).coeff k * (polyQ β N).coeff (n - k) =
        ∑ k ∈ Finset.range (n + 1), β k * β (n - k) := Finset.sum_congr rfl fun k hk ↦ by
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [polyQ_coeff, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k ≤ N) h,
        polyQ_coeff, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : n - k ≤ N) h]
    rw [hsum_eq, hrec n]
    have hn9 : (n : ℝ) + 9 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast; field_simp; ring

/-- **Counterexample for Eq. (A2) (`main.tex:1188`)**: for any `Tpole ≠ 0`, `a2 : ℝ`,
and `N : ℕ`, the ODE residual of `printedPolePartialSum Tpole a2 N` converges along `𝓝[≠] Tpole`
to `(1 + 6^(1/5)) * Tpole ≠ 0`. -/
theorem erratum_eqA2_counterexample (Tpole : ℝ) (hTpole : Tpole ≠ 0) (a2 : ℝ) (N : ℕ) :
    Tendsto (piResidual (printedPolePartialSum Tpole a2 N)) (𝓝[≠] Tpole)
        (𝓝 ((1 + (6 : ℝ) ^ (1 / 5 : ℝ)) * Tpole)) ∧
      (1 + (6 : ℝ) ^ (1 / 5 : ℝ)) * Tpole ≠ 0 := by
  let β : ℕ → ℝ := fun j ↦ -((6 : ℝ) ^ (2 / 5 : ℝ)) *
    ((-1 : ℝ) ^ j * (laurentPoleCoeff Tpole a2 j / (6 : ℝ) ^ ((j : ℝ) / 5)))
  have hβ0 : -10 * β 0 + Tpole = (1 + (6 : ℝ) ^ (1 / 5 : ℝ)) * Tpole := by
    dsimp [β]; rw [pow_zero, Nat.cast_zero, zero_div, Real.rpow_zero, div_one, one_mul,
      laurentPoleCoeff_zero]
    have h6 : (6 : ℝ) ^ (2 / 5 : ℝ) / (6 : ℝ) ^ (1 / 5 : ℝ) = (6 : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_sub (by positivity)]; norm_num
    linear_combination Tpole * h6
  have hcongr : piResidual (printedPolePartialSum Tpole a2 N) =ᶠ[𝓝[≠] Tpole]
      fun T ↦ (poleResPoly Tpole β N).eval (T - Tpole) := by
    filter_upwards [self_mem_nhdsWithin] with T hT
    have hfun : printedPolePartialSum Tpole a2 N = fun t ↦ -(6 : ℝ) / (t - Tpole) ^ 2 +
        (t - Tpole) ^ 2 * ∑ j ∈ Finset.range (N + 1), β j * (t - Tpole) ^ j := by
      ext t; rw [printedPolePartialSum_apply, sub_eq_add_neg, ← neg_mul]; congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [β]; ring
    rw [hfun]; exact piResidual_doublePole_add_poly β N hT
  have htend := poly_eval_sub_tendsto (poleResPoly Tpole β N) Tpole
  rw [← Polynomial.coeff_zero_eq_eval_zero, poleResPoly_coeff_zero, hβ0] at htend
  exact ⟨htend.congr' hcongr.symm, mul_ne_zero (by positivity) hTpole⟩

/-- **Sharp repair for Eq. (A2)**: for ALL `Tpole, a2 : ℝ` and ALL `N : ℕ`, replacing `- 6^{2/5}`
by `+ 6^{1/5}` yields `O((T - Tpole)^(N + 1))` ODE residual along `𝓝[≠] Tpole`. -/
theorem repairedPolePartialSum_ode_isBigO (Tpole a2 : ℝ) (N : ℕ) :
    IsBigO (𝓝[≠] Tpole) (piResidual (repairedPolePartialSum Tpole a2 N))
      (fun T : ℝ ↦ (T - Tpole) ^ (N + 1)) := by
  let β : ℕ → ℝ := fun j ↦ (6 : ℝ) ^ (1 / 5 : ℝ) *
    ((-1 : ℝ) ^ j * (laurentPoleCoeff Tpole a2 j / (6 : ℝ) ^ ((j : ℝ) / 5)))
  have hne : (6 : ℝ) ^ (1 / 5 : ℝ) ≠ 0 := by positivity
  have h0 : β 0 = Tpole / 10 := by dsimp [β]; simp [laurentPoleCoeff_zero]; field_simp
  have h1 : β 1 = 1 / 6 := by dsimp [β]; simp [laurentPoleCoeff_one]; field_simp
  have h3 : β 3 = 0 := by dsimp [β]; simp [laurentPoleCoeff_three]
  have hrec : ∀ n : ℕ, β (n + 4) = -(1 / (((n : ℝ) + 9) * ((n : ℝ) + 2))) *
      ∑ k ∈ Finset.range (n + 1), β k * β (n - k) := by
    intro n; dsimp [β]; rw [laurentPoleCoeff_add_four]
    have hsum : ∑ k ∈ Finset.range (n + 1),
        ((6 : ℝ) ^ (1 / 5 : ℝ) *
          ((-1 : ℝ) ^ k * (laurentPoleCoeff Tpole a2 k / (6 : ℝ) ^ ((k : ℝ) / 5)))) *
          ((6 : ℝ) ^ (1 / 5 : ℝ) * ((-1 : ℝ) ^ (n - k) *
            (laurentPoleCoeff Tpole a2 (n - k) / (6 : ℝ) ^ (((n - k : ℕ) : ℝ) / 5)))) =
        (6 : ℝ) ^ ((2 - (n : ℝ)) / 5) * (-1 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1),
          laurentPoleCoeff Tpole a2 k * laurentPoleCoeff Tpole a2 (n - k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h6_k : (6 : ℝ) ^ (1 / 5 : ℝ) / (6 : ℝ) ^ ((k : ℝ) / 5) *
          ((6 : ℝ) ^ (1 / 5 : ℝ) / (6 : ℝ) ^ (((n - k : ℕ) : ℝ) / 5)) =
          (6 : ℝ) ^ ((2 - (n : ℝ)) / 5) := by
        rw [← Real.rpow_sub (by norm_num), ← Real.rpow_sub (by norm_num),
          ← Real.rpow_add (by norm_num)]; congr 1; rw [Nat.cast_sub hk_le]; ring
      have h_neg : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hk_le]
      calc _ = ((6 : ℝ) ^ (1 / 5 : ℝ) / (6 : ℝ) ^ ((k : ℝ) / 5) *
            ((6 : ℝ) ^ (1 / 5 : ℝ) / (6 : ℝ) ^ (((n - k : ℕ) : ℝ) / 5))) *
            ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (n - k)) *
            (laurentPoleCoeff Tpole a2 k * laurentPoleCoeff Tpole a2 (n - k)) := by ring
        _ = _ := by rw [h6_k, h_neg]
    rw [hsum]
    have h6_lhs : (6 : ℝ) ^ (1 / 5 : ℝ) / (6 : ℝ) ^ (((n + 4 : ℕ) : ℝ) / 5) * 6 =
        (6 : ℝ) ^ ((2 - (n : ℝ)) / 5) := by
      nth_rw 3 [← Real.rpow_one (6 : ℝ)]
      rw [← Real.rpow_sub (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    have h_neg4 : (-1 : ℝ) ^ (n + 4) = (-1 : ℝ) ^ n := by
      rw [pow_add, show (-1 : ℝ) ^ 4 = 1 by norm_num, mul_one]
    rw [h_neg4]
    linear_combination -((1 / (((n : ℝ) + 9) * ((n : ℝ) + 2))) * (-1 : ℝ) ^ n *
      (∑ k ∈ Finset.range (n + 1), laurentPoleCoeff Tpole a2 k *
        laurentPoleCoeff Tpole a2 (n - k)) * h6_lhs)
  obtain ⟨Q, hQ⟩ :=
    Polynomial.X_pow_dvd_iff.mpr (poleResPoly_coeff_eq_zero Tpole β N h0 h1 h3 hrec)
  have hQ_lim := poly_eval_sub_tendsto Q Tpole
  have h_prod := (isBigO_refl (fun T : ℝ ↦ (T - Tpole) ^ (N + 1)) (𝓝[≠] Tpole)).mul
    (hQ_lim.isBigO_one ℝ)
  simp only [mul_one] at h_prod
  refine h_prod.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hfun : repairedPolePartialSum Tpole a2 N = fun t ↦ -(6 : ℝ) / (t - Tpole) ^ 2 +
      (t - Tpole) ^ 2 * ∑ j ∈ Finset.range (N + 1), β j * (t - Tpole) ^ j := by
    ext t; rw [repairedPolePartialSum_apply]; congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [β]; ring
  rw [hfun, piResidual_doublePole_add_poly β N hT, hQ, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X]

private lemma approxTritronquee_eventuallyEq_repaired (b : Fin 23 → ℝ) :
    approxTritronquee b =ᶠ[𝓝 approxPoleT0]
      repairedPolePartialSum approxPoleT0 c2AdaliTanveer 17 := by
  have h_lt : approxPoleT0 - (6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10) < approxPoleT0 := by
    linarith [show (0 : ℝ) < (6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10) by positivity]
  filter_upwards [isOpen_Ioi.mem_nhds h_lt] with T hT
  rw [Set.mem_Ioi] at hT
  have hR1 : ¬ (T ≤ -((6 : ℝ) ^ (1 / 5 : ℝ) * (11 / 2))) := by
    have h6pos : (0 : ℝ) < (6 : ℝ) ^ (1 / 5 : ℝ) := by positivity
    linarith [approxPoleT0_pos]
  have hR2 : ¬ (T ≤ approxPoleT0 - (6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10)) := not_le.mpr hT
  rw [approxTritronquee_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hR1,
    ite_eq_right_iff.mpr fun h ↦ absurd h hR2, repairedPolePartialSum_apply, polyP3_apply]
  congr 1; rw [show (17 + 1 : ℕ) = 18 by rfl, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show approxPoleT0 - T = -(T - approxPoleT0) by ring, neg_div, neg_pow, div_pow,
    ← Real.rpow_natCast ((6 : ℝ) ^ (1 / 5 : ℝ)) k, ← Real.rpow_mul (by norm_num)]
  have hexp : (1 / 5 : ℝ) * (k : ℝ) = (k : ℝ) / 5 := by ring
  rw [hexp]; ring

/-- Near the pole `approxPoleT0`, `approxTritronquee b T + 6 / (T - approxPoleT0)^2 → 0`. -/
theorem tendsto_approxTritronquee_add_pole (b : Fin 23 → ℝ) :
    Tendsto (fun T ↦ approxTritronquee b T + 6 / (T - approxPoleT0) ^ 2)
      (𝓝[≠] approxPoleT0) (𝓝 0) := by
  let β : ℕ → ℝ := fun j ↦ (6 : ℝ) ^ (1 / 5 : ℝ) * ((-1 : ℝ) ^ j *
    (laurentPoleCoeff approxPoleT0 c2AdaliTanveer j / (6 : ℝ) ^ ((j : ℝ) / 5)))
  have h_ev : (fun T ↦ approxTritronquee b T + 6 / (T - approxPoleT0) ^ 2) =ᶠ[𝓝[≠] approxPoleT0]
      fun T ↦ (T - approxPoleT0) ^ 2 * (polyQ β 17).eval (T - approxPoleT0) := by
    filter_upwards [(approxTritronquee_eventuallyEq_repaired b).filter_mono
      (nhdsWithin_le_nhds (s := {approxPoleT0}ᶜ))] with T hT
    rw [hT, repairedPolePartialSum_apply, polyQ_eval]
    have hsum : (6 : ℝ) ^ (1 / 5 : ℝ) * (T - approxPoleT0) ^ 2 * ∑ j ∈ Finset.range (17 + 1),
          (-1 : ℝ) ^ j * (laurentPoleCoeff approxPoleT0 c2AdaliTanveer j /
            (6 : ℝ) ^ ((j : ℝ) / 5)) * (T - approxPoleT0) ^ j =
        (T - approxPoleT0) ^ 2 * ∑ j ∈ Finset.range (17 + 1), β j * (T - approxPoleT0) ^ j := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [β]; ring
    rw [neg_div, hsum]; ring
  have hq_tend := poly_eval_sub_tendsto (polyQ β 17) approxPoleT0
  have h_sq_tend : Tendsto (fun T : ℝ ↦ (T - approxPoleT0) ^ 2) (𝓝[≠] approxPoleT0) (𝓝 0) := by
    have h := poly_eval_sub_tendsto (Polynomial.X ^ 2) approxPoleT0
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at h
    norm_num at h
    exact h
  have htend := h_sq_tend.mul hq_tend
  rw [zero_mul] at htend
  exact htend.congr' h_ev.symm

/-- Near `approxPoleT0`, the ODE residual of `approxTritronquee b` is
`O((T - approxPoleT0)^18)`. -/
theorem piResidual_approxTritronquee_isBigO (b : Fin 23 → ℝ) :
    IsBigO (𝓝[≠] approxPoleT0) (piResidual (approxTritronquee b))
      (fun T : ℝ ↦ (T - approxPoleT0) ^ 18) := by
  obtain ⟨s, hs_eq, hs_open, hmem⟩ :=
    eventually_nhds_iff.mp (approxTritronquee_eventuallyEq_repaired b)
  have hres : piResidual (approxTritronquee b) =ᶠ[𝓝[≠] approxPoleT0]
      piResidual (repairedPolePartialSum approxPoleT0 c2AdaliTanveer 17) := by
    filter_upwards [nhdsWithin_le_nhds (s := {approxPoleT0}ᶜ) (hs_open.mem_nhds hmem)] with T hT
    have hev : approxTritronquee b =ᶠ[𝓝 T]
        repairedPolePartialSum approxPoleT0 c2AdaliTanveer 17 :=
      eventuallyEq_iff_exists_mem.mpr ⟨s, hs_open.mem_nhds hT, hs_eq⟩
    simp only [piResidual_apply, hs_eq T hT, hev.deriv.deriv_eq]
  exact (repairedPolePartialSum_ode_isBigO approxPoleT0 c2AdaliTanveer 17).congr'
    hres.symm EventuallyEq.rfl

end AdaliTanveer

end Papers.arxiv_2606_13786

end
