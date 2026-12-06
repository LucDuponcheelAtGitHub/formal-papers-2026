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

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The $\mu$-Scaled Generalized Transform and Operational Calculus

Formalizes the $\mu$-scaled generalized derivative $G_{T,\mu}^\alpha$, rescaled kernel
$T(\cdot/\mu, \alpha)$, $\mu$-deformed time scale $y_\mu(t) = \mu\,x(t/\mu)$ and inverse
$u_\mu = y_\mu^{-1}$, scaled eigenfunction $E_\alpha(\mu c, t/\mu)$, transform
$CC_{T,\mu}^\alpha[f](s, \mu)$, exponential-order theorem, derivative transform law, elementary
evaluations, classical Laplace / Bromwich / Lerch bridges, and both $\mu$-convolution theorems
(under standard Lean axioms).

## Source correspondence

Section 5 and Appendix A
of Lopez, Carmenate, and Correa-Morris, `arXiv:2606.18291`:
* `\label{NGD}`, `\label{t:comp2}`: `muGenDiffQuot`, `HasMuGenDerivWithinAt`,
  `MuGenDifferentiableWithinAt`, `muGenDerivWithin`,
  `hasMuGenDerivWithinAt_of_hasHigherDerivWithinAt`,
  `muGenDerivWithin_eq_mul_iteratedDerivWithin`, `hasMuGenDerivWithinAt_iff_hasDerivWithinAt`,
  `muGenDifferentiableWithinAt_iff_differentiableWithinAt`, `muGenDerivWithin_eq_mul_derivWithin`.
* `\label{t:mu_exponential_order}`: `hasMuGenLaplace_of_exponentialOrder`,
  `hasMuGenLaplace_of_exponentialOrder_of_continuousOn`,
  `tendsto_cexp_neg_muTimeScale_mul_zero_of_exponentialOrder`,
  `hasMuGenLaplace_of_exponentialOrder_zero`, `norm_muGenLaplace_le_of_exponentialOrder_zero`,
  `hasMuGenLaplace_and_norm_le_of_exponentialOrder_zero`.
* `\label{t:mu_derivative_transform}`: `muGenLaplace_muGenDerivWithin`,
  `muGenLaplaceReal_muGenDerivWithin`.
* `\label{constant}`: `hasMuGenLaplace_const_one`, `muGenLaplace_const_one`,
  `hasMuGenLaplaceReal_const_one`, `muGenLaplaceReal_const_one`.
* `\label{exp}`: `hasMuGenLaplaceℂ_muEigenfuncℂ_iff`,
  `muGenLaplaceℂ_muEigenfuncℂ_of_hasMuGenLaplaceℂ`, `muGenLaplaceℂ_muEigenfuncℂ`,
  `muGenLaplace_muEigenfunc`, `muGenLaplaceReal_muEigenfunc`.
* `\label{t:mu_laplace_relation}`: `hasMuGenLaplace_iff_integrableOn_laplace`,
  `muGenLaplace_eq_mul_laplaceTransform`, `muGenLaplaceReal_eq_mul_realLaplaceTransform`.
* `\label{invrelat}`: `eqOn_bromwichHalfPlaneReal_comp_muTimeScale`,
  `eqOn_comp_muTimeScale_of_muGenLaplace_eq_laplaceTransform`.
* `\label{t:mu_convolution}`, `\label{t:mu_convolution_alt}`: `muConv`, `muConvAlt`,
  `muConv_eq_classical_conv`, `muConvAlt_eq_classical_conv`, `muConv_eq_muConvAlt`,
  `hasMuGenLaplace_muConv`, `muGenLaplace_muConv`, `hasMuGenLaplace_muConvAlt`,
  `muGenLaplace_muConvAlt`.

## Formalization Notes

In `\label{t:mu_exponential_order}`, the source assumes $f$ is merely locally integrable on
$[0, \infty)$ with respect to $dt$ when $t_0 > 0$, yet asserts integrability of
$f(t)/T(t/\mu, \alpha)$ on $(0, t_0]$. Because $1/T(\cdot, \alpha)$ may be unbounded at $0^+$,
Part 1 is proved under `IntegrableOn (fun t ↦ f t * (T (t / μ) α)⁻¹) (Ioc 0 t₀)` (with
bounded/continuous corollaries on `[0, t₀]`), while Parts 2 and 3 ($t_0 = 0$) hold as stated.
-/

public section

namespace Papers.arxiv_2606_18291

open Filter MeasureTheory Set
open scoped Topology Interval

variable {T : ℝ → ℝ → ℝ} {α μ : ℝ}

/-! ### 1. $\mu$-Scaled Generalized Derivative -/

/-- $\mu$-scaled finite-difference quotient of order `α` at `t`, scale `μ`, step `h`. -/
noncomputable def muGenDiffQuot (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f : ℝ → ℝ) (t h : ℝ) : ℝ :=
  genDiffQuot (fun s a ↦ T (s / μ) a) α f t h

/-- Definitional unfolding lemma for `muGenDiffQuot`. -/
theorem muGenDiffQuot_def (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f : ℝ → ℝ) (t h : ℝ) :
    muGenDiffQuot T α μ f t h = genDiffQuot (fun s a ↦ T (s / μ) a) α f t h := by rfl

/-- Pointwise evaluation formula for `muGenDiffQuot` expanding to `T (t / μ) α`. -/
@[grind =] theorem muGenDiffQuot_apply (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f : ℝ → ℝ) (t h : ℝ) :
    muGenDiffQuot T α μ f t h = (∑ k ∈ Finset.range (⌈α⌉₊ + 1), (-1 : ℝ) ^ k *
      ((Nat.choose ⌈α⌉₊ k : ℕ) : ℝ) * f (t - (k : ℝ) * h * T (t / μ) α)) / h ^ ⌈α⌉₊ := by
  rw [muGenDiffQuot_def, genDiffQuot_apply]

/-- `f : ℝ → ℝ` has $\mu$-scaled generalized derivative `d` of order `α` at `t` within `I`. -/
def HasMuGenDerivWithinAt (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f : ℝ → ℝ) (d : ℝ)
    (I : Set ℝ) (t : ℝ) : Prop := HasGenDerivWithinAt (fun s a ↦ T (s / μ) a) α f d I t

/-- Definitional characterization of `HasMuGenDerivWithinAt`. -/
theorem hasMuGenDerivWithinAt_def {f : ℝ → ℝ} {d : ℝ} {I : Set ℝ} {t : ℝ} :
    HasMuGenDerivWithinAt T α μ f d I t ↔
      HasGenDerivWithinAt (fun s a ↦ T (s / μ) a) α f d I t := by rfl

/-- Simp characterization of `HasMuGenDerivWithinAt`. -/
@[simp, grind =] theorem hasMuGenDerivWithinAt_iff {f : ℝ → ℝ} {d : ℝ} {I : Set ℝ} {t : ℝ} :
    HasMuGenDerivWithinAt T α μ f d I t ↔
      Filter.Tendsto (muGenDiffQuot T α μ f t) (genDerivFilter I t) (𝓝 d) := by
  rw [hasMuGenDerivWithinAt_def, hasGenDerivWithinAt_iff, show muGenDiffQuot T α μ f t =
    genDiffQuot (fun s a ↦ T (s / μ) a) α f t from funext (muGenDiffQuot_def T α μ f t)]

/-- Uniqueness of the $\mu$-scaled generalized derivative at `t` within `I`. -/
theorem HasMuGenDerivWithinAt.unique {f : ℝ → ℝ} {d₁ d₂ : ℝ} {I : Set ℝ} {t : ℝ}
    (h₁ : HasMuGenDerivWithinAt T α μ f d₁ I t) (h₂ : HasMuGenDerivWithinAt T α μ f d₂ I t) :
    d₁ = d₂ := (hasMuGenDerivWithinAt_def.mp h₁).unique (hasMuGenDerivWithinAt_def.mp h₂)

/-- `f : ℝ → ℝ` is $G_{T,\mu}^\alpha$-differentiable at `t` within `I`. -/
def MuGenDifferentiableWithinAt (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f : ℝ → ℝ)
    (I : Set ℝ) (t : ℝ) : Prop := GenDifferentiableWithinAt (fun s a ↦ T (s / μ) a) α f I t

/-- Definitional characterization of `MuGenDifferentiableWithinAt`. -/
theorem muGenDifferentiableWithinAt_def {f : ℝ → ℝ} {I : Set ℝ} {t : ℝ} :
    MuGenDifferentiableWithinAt T α μ f I t ↔
      GenDifferentiableWithinAt (fun s a ↦ T (s / μ) a) α f I t := by rfl

/-- Equational characterization of `MuGenDifferentiableWithinAt`. -/
@[grind =] theorem muGenDifferentiableWithinAt_iff {f : ℝ → ℝ} {I : Set ℝ} {t : ℝ} :
    MuGenDifferentiableWithinAt T α μ f I t ↔ ∃ d : ℝ, HasMuGenDerivWithinAt T α μ f d I t := by
  rw [muGenDifferentiableWithinAt_def, genDifferentiableWithinAt_iff]; rfl

/-- Extract `MuGenDifferentiableWithinAt` from `HasMuGenDerivWithinAt`. -/
theorem HasMuGenDerivWithinAt.muGenDifferentiableWithinAt {f : ℝ → ℝ} {d : ℝ} {I : Set ℝ} {t : ℝ}
    (h : HasMuGenDerivWithinAt T α μ f d I t) : MuGenDifferentiableWithinAt T α μ f I t :=
  muGenDifferentiableWithinAt_iff.mpr ⟨d, h⟩

/-- Totalized $\mu$-scaled generalized derivative operator $G_{T,\mu}^\alpha f(t)$ within `I`. -/
noncomputable def muGenDerivWithin (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f : ℝ → ℝ)
    (I : Set ℝ) (t : ℝ) : ℝ := genDerivWithin (fun s a ↦ T (s / μ) a) α f I t

/-- Definitional unfolding lemma for `muGenDerivWithin`. -/
theorem muGenDerivWithin_def (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f : ℝ → ℝ) (I : Set ℝ) (t : ℝ) :
    muGenDerivWithin T α μ f I t = genDerivWithin (fun s a ↦ T (s / μ) a) α f I t := by rfl

/-- A $G_{T,\mu}^\alpha$-differentiable function has `muGenDerivWithin` as its derivative. -/
theorem MuGenDifferentiableWithinAt.hasMuGenDerivWithinAt {f : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (h : MuGenDifferentiableWithinAt T α μ f I t) :
    HasMuGenDerivWithinAt T α μ f (muGenDerivWithin T α μ f I t) I t :=
  (muGenDifferentiableWithinAt_def.mp h).hasGenDerivWithinAt

/-- Any $\mu$-scaled generalized derivative `d` equals `muGenDerivWithin T α μ f I t`. -/
theorem HasMuGenDerivWithinAt.muGenDerivWithin {f : ℝ → ℝ} {d : ℝ} {I : Set ℝ} {t : ℝ}
    (h : HasMuGenDerivWithinAt T α μ f d I t) : muGenDerivWithin T α μ f I t = d :=
  (hasMuGenDerivWithinAt_def.mp h).genDerivWithin

/-- Totalized fallback: `muGenDerivWithin T α μ f I t = 0` when not differentiable. -/
theorem muGenDerivWithin_zero_of_not_muGenDifferentiableWithinAt {f : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (h : ¬ MuGenDifferentiableWithinAt T α μ f I t) : muGenDerivWithin T α μ f I t = 0 :=
  genDerivWithin_zero_of_not_genDifferentiableWithinAt h

/-- Higher-order differentiability gives `HasMuGenDerivWithinAt`: `T(t/μ, α)^⌈α⌉₊ * d`. -/
theorem hasMuGenDerivWithinAt_of_hasHigherDerivWithinAt {f : ℝ → ℝ} {d : ℝ} {I : Set ℝ} {t : ℝ}
    (hα : 0 < α) (hI : Convex ℝ I) (hInt : I.Nontrivial) (ht : t ∈ I) (hT : 0 < T (t / μ) α)
    (hf : HasHigherDerivWithinAt ⌈α⌉₊ f d I t) :
    HasMuGenDerivWithinAt T α μ f (T (t / μ) α ^ ⌈α⌉₊ * d) I t :=
  hasGenDerivWithinAt_of_hasHigherDerivWithinAt hα hI hInt ht hT hf

/-- Value formula for `muGenDerivWithin` when `HigherDifferentiableWithinAt ⌈α⌉₊ f I t`. -/
theorem muGenDerivWithin_eq_mul_iteratedDerivWithin {f : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hα : 0 < α) (hI : Convex ℝ I) (hInt : I.Nontrivial) (ht : t ∈ I) (hT : 0 < T (t / μ) α)
    (hf : HigherDifferentiableWithinAt ⌈α⌉₊ f I t) :
    muGenDerivWithin T α μ f I t = T (t / μ) α ^ ⌈α⌉₊ * iteratedDerivWithin ⌈α⌉₊ f I t :=
  genDerivWithin_eq_mul_iteratedDerivWithin hα hI hInt ht hT hf

/-- Equivalence of `HasMuGenDerivWithinAt` and `HasDerivWithinAt` for `α ∈ (0, 1]`. -/
theorem hasMuGenDerivWithinAt_iff_hasDerivWithinAt {f : ℝ → ℝ} {d : ℝ} {I : Set ℝ} {t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hI : Convex ℝ I) (hInt : I.Nontrivial) (ht : t ∈ I)
    (hT : 0 < T (t / μ) α) :
    HasMuGenDerivWithinAt T α μ f d I t ↔ HasDerivWithinAt f (d / T (t / μ) α) I t :=
  hasGenDerivWithinAt_iff_hasDerivWithinAt hα0 hα1 hI hInt ht hT

/-- Equivalence of `MuGenDifferentiableWithinAt` and `DifferentiableWithinAt` for `α ∈ (0, 1]`. -/
theorem muGenDifferentiableWithinAt_iff_differentiableWithinAt {f : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hI : Convex ℝ I) (hInt : I.Nontrivial) (ht : t ∈ I)
    (hT : 0 < T (t / μ) α) :
    MuGenDifferentiableWithinAt T α μ f I t ↔ DifferentiableWithinAt ℝ f I t :=
  genDifferentiableWithinAt_iff_differentiableWithinAt hα0 hα1 hI hInt ht hT

/-- Value formula `G_{T,μ}^α f(t) = T(t/μ, α) * derivWithin f I t` for `α ∈ (0, 1]`. -/
theorem muGenDerivWithin_eq_mul_derivWithin {f : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hI : Convex ℝ I) (hInt : I.Nontrivial) (ht : t ∈ I)
    (hT : 0 < T (t / μ) α) : muGenDerivWithin T α μ f I t = T (t / μ) α * derivWithin f I t :=
  genDerivWithin_eq_mul_derivWithin hα0 hα1 hI hInt ht hT

/-! ### 2. Rescaled Kernel, $\mu$-Time Scale $y_\mu$, Inverse $u_\mu$, and Eigenfunctions -/

/-- Scaling identity `genTimeScale (fun ω a ↦ T (ω / μ) a) α t = μ * genTimeScale T α (t / μ)`. -/
theorem genTimeScale_comp_div {t : ℝ} (hμ : μ ≠ 0) :
    genTimeScale (fun ω a ↦ T (ω / μ) a) α t = μ * genTimeScale T α (t / μ) := by
  rw [genTimeScale_apply, genTimeScale_apply]
  simpa only [zero_div, smul_eq_mul] using
    intervalIntegral.integral_comp_div (fun ω ↦ (T ω α)⁻¹) (a := (0 : ℝ)) (b := t) hμ

/-- Rescaling a valid generalized Laplace kernel by `0 < μ` gives a valid kernel. -/
theorem IsGenLaplaceKernel.comp_div (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) :
    IsGenLaplaceKernel (fun ω a ↦ T (ω / μ) a) α where
  continuousOn_pos := hK.continuousOn_pos.comp (continuousOn_id.div_const μ)
    fun _ hω ↦ div_pos (mem_Ioi.mp hω) hμ
  pos_on_Ioi _ hω := hK.pos_on_Ioi _ (div_pos (mem_Ioi.mp hω) hμ)
  integrableOn_zero_nhds := by
    obtain ⟨ε, hε, hintε⟩ := hK.integrableOn_zero_nhds
    refine ⟨μ * ε, mul_pos hμ hε, ?_⟩
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (mul_pos hμ hε).le]
    simpa only [div_inv_eq_mul, zero_mul, inv_mul_eq_div, mul_comm ε μ] using
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le).mpr hintε).comp_mul_left (c := μ⁻¹)
  tendsto_integral_atTop := by
    simp_rw [← genTimeScale_apply (fun ω a ↦ T (ω / μ) a) α, genTimeScale_comp_div hμ.ne']
    exact (hK.tendsto_genTimeScale_atTop.comp (tendsto_id.atTop_div_const hμ)).const_mul_atTop hμ

/-- The $\mu$-scaled deformed time variable `y_μ(t) = μ * genTimeScale T α (t / μ)`. -/
noncomputable def muTimeScale (T : ℝ → ℝ → ℝ) (α μ t : ℝ) : ℝ := μ * genTimeScale T α (t / μ)

/-- Definitional unfolding lemma for `muTimeScale`. -/
theorem muTimeScale_def (T : ℝ → ℝ → ℝ) (α μ : ℝ) :
    muTimeScale T α μ = fun t ↦ μ * genTimeScale T α (t / μ) := by rfl

/-- Pointwise evaluation formula for `muTimeScale`. -/
@[grind =] theorem muTimeScale_apply (T : ℝ → ℝ → ℝ) (α μ t : ℝ) :
    muTimeScale T α μ t = μ * genTimeScale T α (t / μ) := by rfl

/-- At `t = 0`, `y_μ(0) = 0`. -/
@[simp] theorem muTimeScale_zero (T : ℝ → ℝ → ℝ) (α μ : ℝ) : muTimeScale T α μ 0 = 0 := by
  simp [muTimeScale_apply]

/-- At `μ = 1`, `muTimeScale` reduces to `genTimeScale`. -/
theorem muTimeScale_one (T : ℝ → ℝ → ℝ) (α t : ℝ) :
    muTimeScale T α 1 t = genTimeScale T α t := by simp [muTimeScale_apply]

/-- For nonzero `μ`, `muTimeScale T α μ t = genTimeScale (fun ω a ↦ T (ω / μ) a) α t`. -/
theorem muTimeScale_eq_genTimeScale_comp_div (hμ : μ ≠ 0) (t : ℝ) :
    muTimeScale T α μ t = genTimeScale (fun ω a ↦ T (ω / μ) a) α t := by
  rw [muTimeScale_apply, genTimeScale_comp_div hμ]

private lemma muTimeScale_fun_eq (hμ : μ ≠ 0) :
    muTimeScale T α μ = genTimeScale (fun ω a ↦ T (ω / μ) a) α :=
  funext (muTimeScale_eq_genTimeScale_comp_div hμ)

/-- `(T (· / μ) α)⁻¹` is interval-integrable on `[0, t]` for `t ≥ 0` and `0 < μ`. -/
theorem IsGenLaplaceKernel.intervalIntegrable_inv_comp_div {t : ℝ} (hK : IsGenLaplaceKernel T α)
    (hμ : 0 < μ) (ht : 0 ≤ t) : IntervalIntegrable (fun ω ↦ (T (ω / μ) α)⁻¹) volume 0 t :=
  (hK.comp_div hμ).intervalIntegrable_inv ht

/-- On `[0, ∞)`, `muTimeScale T α μ` is nonnegative. -/
theorem IsGenLaplaceKernel.muTimeScale_nonneg {t : ℝ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (ht : 0 ≤ t) : 0 ≤ muTimeScale T α μ t :=
  (muTimeScale_eq_genTimeScale_comp_div hμ.ne' t).symm ▸ (hK.comp_div hμ).genTimeScale_nonneg ht

/-- `muTimeScale T α μ` is continuous on `[0, ∞)`. -/
theorem IsGenLaplaceKernel.continuousOn_muTimeScale (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) :
    ContinuousOn (muTimeScale T α μ) (Ici 0) :=
  muTimeScale_fun_eq hμ.ne' ▸ (hK.comp_div hμ).continuousOn_genTimeScale

/-- At every `t > 0`, `muTimeScale T α μ` has derivative `(T (t / μ) α)⁻¹`. -/
theorem IsGenLaplaceKernel.hasDerivAt_muTimeScale {t : ℝ} (hK : IsGenLaplaceKernel T α)
    (hμ : 0 < μ) (ht : 0 < t) : HasDerivAt (muTimeScale T α μ) (T (t / μ) α)⁻¹ t :=
  muTimeScale_fun_eq hμ.ne' ▸ (hK.comp_div hμ).hasDerivAt_genTimeScale ht

/-- `muTimeScale T α μ` is strictly increasing on `[0, ∞)`. -/
theorem IsGenLaplaceKernel.strictMonoOn_muTimeScale (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) :
    StrictMonoOn (muTimeScale T α μ) (Ici 0) :=
  muTimeScale_fun_eq hμ.ne' ▸ (hK.comp_div hμ).strictMonoOn_genTimeScale

/-- For `t > 0`, `muTimeScale T α μ t > 0`. -/
theorem IsGenLaplaceKernel.muTimeScale_pos {t : ℝ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (ht : 0 < t) : 0 < muTimeScale T α μ t :=
  (muTimeScale_eq_genTimeScale_comp_div hμ.ne' t).symm ▸ (hK.comp_div hμ).genTimeScale_pos ht

/-- `muTimeScale T α μ` tends to `+∞` at `+∞`. -/
theorem IsGenLaplaceKernel.tendsto_muTimeScale_atTop (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) :
    Tendsto (muTimeScale T α μ) atTop atTop :=
  muTimeScale_fun_eq hμ.ne' ▸ (hK.comp_div hμ).tendsto_genTimeScale_atTop

/-- `muTimeScale T α μ` is a bijection from `[0, ∞)` onto `[0, ∞)`. -/
theorem IsGenLaplaceKernel.bijOn_muTimeScale_Ici (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) :
    BijOn (muTimeScale T α μ) (Ici 0) (Ici 0) :=
  muTimeScale_fun_eq hμ.ne' ▸ (hK.comp_div hμ).bijOn_genTimeScale_Ici

/-- `muTimeScale T α μ` is a bijection from `(0, ∞)` onto `(0, ∞)`. -/
theorem IsGenLaplaceKernel.bijOn_muTimeScale_Ioi (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) :
    BijOn (muTimeScale T α μ) (Ioi 0) (Ioi 0) :=
  muTimeScale_fun_eq hμ.ne' ▸ (hK.comp_div hμ).bijOn_genTimeScale_Ioi

/-- The inverse $\mu$-scaled time variable `u_μ(r) = μ * genTimeScaleInv T α (r / μ)`. -/
noncomputable def muTimeScaleInv (T : ℝ → ℝ → ℝ) (α μ r : ℝ) : ℝ :=
  μ * genTimeScaleInv T α (r / μ)

/-- Definitional unfolding lemma for `muTimeScaleInv`. -/
theorem muTimeScaleInv_def (T : ℝ → ℝ → ℝ) (α μ : ℝ) :
    muTimeScaleInv T α μ = fun r ↦ μ * genTimeScaleInv T α (r / μ) := by rfl

/-- Pointwise evaluation formula for `muTimeScaleInv`. -/
@[grind =] theorem muTimeScaleInv_apply (T : ℝ → ℝ → ℝ) (α μ r : ℝ) :
    muTimeScaleInv T α μ r = μ * genTimeScaleInv T α (r / μ) := by rfl

/-- At `μ = 1`, `muTimeScaleInv` reduces to `genTimeScaleInv`. -/
theorem muTimeScaleInv_one (T : ℝ → ℝ → ℝ) (α r : ℝ) :
    muTimeScaleInv T α 1 r = genTimeScaleInv T α r := by simp [muTimeScaleInv_apply]

/-- `muTimeScaleInv T α μ` equals `genTimeScaleInv` of the rescaled kernel. -/
theorem IsGenLaplaceKernel.muTimeScaleInv_eq_genTimeScaleInv_comp_div
    (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) (r : ℝ) :
    muTimeScaleInv T α μ r = genTimeScaleInv (fun ω a ↦ T (ω / μ) a) α r := by
  by_cases hr : 0 ≤ r
  · have hrμ : 0 ≤ r / μ := div_nonneg hr hμ.le
    have hval : genTimeScale (fun ω a ↦ T (ω / μ) a) α (μ * genTimeScaleInv T α (r / μ)) = r := by
      rw [← muTimeScale_eq_genTimeScale_comp_div hμ.ne', muTimeScale_apply,
        mul_div_cancel_left₀ _ hμ.ne', hK.genTimeScale_genTimeScaleInv hrμ,
        mul_div_cancel₀ _ hμ.ne']
    have hinv := (hK.comp_div hμ).genTimeScaleInv_genTimeScale
      (mul_nonneg hμ.le (hK.genTimeScaleInv_mem_Ici hrμ))
    rwa [hval, ← muTimeScaleInv_apply, eq_comm] at hinv
  · have hrμ : r / μ < 0 := div_neg_of_neg_of_pos (lt_of_not_ge hr) hμ
    rw [muTimeScaleInv_apply, genTimeScaleInv_def, genTimeScaleInv_def]; split_ifs <;> linarith

private lemma IsGenLaplaceKernel.muTimeScaleInv_fun_eq (hK : IsGenLaplaceKernel T α)
    (hμ : 0 < μ) : muTimeScaleInv T α μ = genTimeScaleInv (fun ω a ↦ T (ω / μ) a) α :=
  funext (hK.muTimeScaleInv_eq_genTimeScaleInv_comp_div hμ)

/-- `muTimeScaleInv` on `[0, ∞)` lands in `[0, ∞)`. -/
theorem IsGenLaplaceKernel.muTimeScaleInv_mem_Ici {r : ℝ} (hK : IsGenLaplaceKernel T α)
    (hμ : 0 < μ) (hr : 0 ≤ r) : 0 ≤ muTimeScaleInv T α μ r :=
  (hK.muTimeScaleInv_eq_genTimeScaleInv_comp_div hμ r).symm ▸
    (hK.comp_div hμ).genTimeScaleInv_mem_Ici hr

/-- Right inverse property `muTimeScale T α μ (muTimeScaleInv T α μ r) = r` for `r ≥ 0`. -/
@[simp] theorem IsGenLaplaceKernel.muTimeScale_muTimeScaleInv {r : ℝ}
    (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) (hr : 0 ≤ r) :
    muTimeScale T α μ (muTimeScaleInv T α μ r) = r := by
  rw [muTimeScale_fun_eq hμ.ne', hK.muTimeScaleInv_fun_eq hμ]
  exact (hK.comp_div hμ).genTimeScale_genTimeScaleInv hr

/-- Left inverse property `muTimeScaleInv T α μ (muTimeScale T α μ t) = t` for `t ≥ 0`. -/
@[simp] theorem IsGenLaplaceKernel.muTimeScaleInv_muTimeScale {t : ℝ}
    (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) (ht : 0 ≤ t) :
    muTimeScaleInv T α μ (muTimeScale T α μ t) = t := by
  rw [muTimeScale_fun_eq hμ.ne', hK.muTimeScaleInv_fun_eq hμ]
  exact (hK.comp_div hμ).genTimeScaleInv_genTimeScale ht

/-- At `r = 0`, `muTimeScaleInv T α μ 0 = 0`. -/
@[simp] theorem IsGenLaplaceKernel.muTimeScaleInv_zero (hK : IsGenLaplaceKernel T α)
    (hμ : 0 < μ) : muTimeScaleInv T α μ 0 = 0 :=
  (hK.muTimeScaleInv_eq_genTimeScaleInv_comp_div hμ 0).symm ▸
    (hK.comp_div hμ).genTimeScaleInv_zero

/-- For `r > 0`, `muTimeScaleInv T α μ r > 0`. -/
theorem IsGenLaplaceKernel.muTimeScaleInv_pos {r : ℝ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (hr : 0 < r) : 0 < muTimeScaleInv T α μ r :=
  (hK.muTimeScaleInv_eq_genTimeScaleInv_comp_div hμ r).symm ▸
    (hK.comp_div hμ).genTimeScaleInv_pos hr

/-- `muTimeScaleInv T α μ` is strictly increasing on `[0, ∞)`. -/
theorem IsGenLaplaceKernel.strictMonoOn_muTimeScaleInv (hK : IsGenLaplaceKernel T α)
    (hμ : 0 < μ) : StrictMonoOn (muTimeScaleInv T α μ) (Ici 0) :=
  hK.muTimeScaleInv_fun_eq hμ ▸ (hK.comp_div hμ).strictMonoOn_genTimeScaleInv

/-- `muTimeScaleInv T α μ` is continuous on `[0, ∞)`. -/
theorem IsGenLaplaceKernel.continuousOn_muTimeScaleInv (hK : IsGenLaplaceKernel T α)
    (hμ : 0 < μ) : ContinuousOn (muTimeScaleInv T α μ) (Ici 0) :=
  hK.muTimeScaleInv_fun_eq hμ ▸ (hK.comp_div hμ).continuousOn_genTimeScaleInv

/-- At every `r > 0`, `muTimeScaleInv T α μ` has derivative `T (muTimeScaleInv T α μ r / μ) α`. -/
theorem IsGenLaplaceKernel.hasDerivAt_muTimeScaleInv {r : ℝ} (hK : IsGenLaplaceKernel T α)
    (hμ : 0 < μ) (hr : 0 < r) :
    HasDerivAt (muTimeScaleInv T α μ) (T (muTimeScaleInv T α μ r / μ) α) r :=
  hK.muTimeScaleInv_fun_eq hμ ▸ (hK.comp_div hμ).hasDerivAt_genTimeScaleInv hr

/-- Real $\mu$-scaled eigenfunction `E_α(μ c, t / μ) = exp (c * muTimeScale T α μ t)`. -/
noncomputable def muEigenfunc (T : ℝ → ℝ → ℝ) (α μ c t : ℝ) : ℝ :=
  Real.exp (c * muTimeScale T α μ t)

/-- Definitional unfolding lemma for `muEigenfunc`. -/
theorem muEigenfunc_def (T : ℝ → ℝ → ℝ) (α μ c : ℝ) :
    muEigenfunc T α μ c = fun t ↦ Real.exp (c * muTimeScale T α μ t) := by rfl

/-- Pointwise evaluation formula for `muEigenfunc`. -/
@[grind =] theorem muEigenfunc_apply (T : ℝ → ℝ → ℝ) (α μ c t : ℝ) :
    muEigenfunc T α μ c t = Real.exp (c * muTimeScale T α μ t) := by rfl

/-- At `t = 0`, `muEigenfunc T α μ c 0 = 1`. -/
@[simp] theorem muEigenfunc_zero (T : ℝ → ℝ → ℝ) (α μ c : ℝ) : muEigenfunc T α μ c 0 = 1 := by
  simp [muEigenfunc_apply]

/-- Equivalence `muEigenfunc T α μ c t = genEigenfunc T α (μ * c) (t / μ)`. -/
theorem muEigenfunc_eq_genEigenfunc (T : ℝ → ℝ → ℝ) (α μ c t : ℝ) :
    muEigenfunc T α μ c t = genEigenfunc T α (μ * c) (t / μ) := by
  rw [muEigenfunc_apply, muTimeScale_apply, genEigenfunc_apply]; congr 1; ring

/-- Equivalence `muEigenfunc T α μ c t = genEigenfunc (fun ω a ↦ T (ω / μ) a) α c t`. -/
theorem muEigenfunc_eq_genEigenfunc_comp_div (hμ : μ ≠ 0) (c t : ℝ) :
    muEigenfunc T α μ c t = genEigenfunc (fun ω a ↦ T (ω / μ) a) α c t := by
  rw [muEigenfunc_apply, muTimeScale_eq_genTimeScale_comp_div hμ, genEigenfunc_apply]

/-- Complex $\mu$-scaled eigenfunction `exp (c * (muTimeScale T α μ t : ℂ))`. -/
noncomputable def muEigenfuncℂ (T : ℝ → ℝ → ℝ) (α μ : ℝ) (c : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (c * (muTimeScale T α μ t : ℂ))

/-- Definitional unfolding lemma for `muEigenfuncℂ`. -/
theorem muEigenfuncℂ_def (T : ℝ → ℝ → ℝ) (α μ : ℝ) (c : ℂ) :
    muEigenfuncℂ T α μ c = fun t ↦ Complex.exp (c * (muTimeScale T α μ t : ℂ)) := by rfl

/-- Pointwise evaluation formula for `muEigenfuncℂ`. -/
@[grind =] theorem muEigenfuncℂ_apply (T : ℝ → ℝ → ℝ) (α μ : ℝ) (c : ℂ) (t : ℝ) :
    muEigenfuncℂ T α μ c t = Complex.exp (c * (muTimeScale T α μ t : ℂ)) := by rfl

/-- At `t = 0`, `muEigenfuncℂ T α μ c 0 = 1`. -/
@[simp] theorem muEigenfuncℂ_zero (T : ℝ → ℝ → ℝ) (α μ : ℝ) (c : ℂ) :
    muEigenfuncℂ T α μ c 0 = 1 := by simp [muEigenfuncℂ_apply]

/-- For real `c : ℝ`, `muEigenfuncℂ T α μ (c : ℂ) t = (muEigenfunc T α μ c t : ℂ)`. -/
@[simp] theorem muEigenfuncℂ_ofReal (T : ℝ → ℝ → ℝ) (α μ c t : ℝ) :
    muEigenfuncℂ T α μ (c : ℂ) t = (muEigenfunc T α μ c t : ℂ) := by
  simp [muEigenfuncℂ_apply, muEigenfunc_apply, Complex.ofReal_exp]

/-- Multiplicative law for `muEigenfuncℂ`. -/
theorem muEigenfuncℂ_add (T : ℝ → ℝ → ℝ) (α μ : ℝ) (c₁ c₂ : ℂ) (t : ℝ) :
    muEigenfuncℂ T α μ (c₁ + c₂) t = muEigenfuncℂ T α μ c₁ t * muEigenfuncℂ T α μ c₂ t := by
  simp [muEigenfuncℂ_apply, add_mul, Complex.exp_add]

/-- Equivalence `muEigenfuncℂ T α μ c t = genEigenfuncℂ (fun ω a ↦ T (ω / μ) a) α c t`. -/
theorem muEigenfuncℂ_eq_genEigenfuncℂ_comp_div (hμ : μ ≠ 0) (c : ℂ) (t : ℝ) :
    muEigenfuncℂ T α μ c t = genEigenfuncℂ (fun ω a ↦ T (ω / μ) a) α c t := by
  rw [muEigenfuncℂ_apply, muTimeScale_eq_genTimeScale_comp_div hμ, genEigenfuncℂ_apply]

/-- Ordinary derivative of `muEigenfunc T α μ c` at `t > 0`. -/
theorem IsGenLaplaceKernel.hasDerivAt_muEigenfunc {c t : ℝ} (hK : IsGenLaplaceKernel T α)
    (hμ : 0 < μ) (ht : 0 < t) :
    HasDerivAt (muEigenfunc T α μ c) (c * muEigenfunc T α μ c t / T (t / μ) α) t :=
  funext (muEigenfunc_eq_genEigenfunc_comp_div hμ.ne' c) ▸
    (hK.comp_div hμ).hasDerivAt_genEigenfunc ht

/-- Eigenfunction property: `G_{T,μ}^α [E_α(μ c, · / μ)](t) = c * E_α(μ c, t / μ)`. -/
theorem IsGenLaplaceKernel.hasMuGenDerivWithinAt_muEigenfunc {c t : ℝ}
    (hK : IsGenLaplaceKernel T α) (hα0 : 0 < α) (hα1 : α ≤ 1) (hμ : 0 < μ) (ht : 0 < t) :
    HasMuGenDerivWithinAt T α μ (muEigenfunc T α μ c) (c * muEigenfunc T α μ c t) (Ioi 0) t := by
  rw [hasMuGenDerivWithinAt_def, show muEigenfunc T α μ c =
    genEigenfunc (fun ω a ↦ T (ω / μ) a) α c from
      funext (muEigenfunc_eq_genEigenfunc_comp_div hμ.ne' c)]
  exact (hK.comp_div hμ).hasGenDerivWithinAt_genEigenfunc hα0 hα1 ht

/-! ### 3. The $\mu$-Scaled Generalized Transform $CC_{T,\mu}^\alpha$ -/

/-- Existence predicate for $CC_{T,\mu}^\alpha[f](s, \mu)$ of a real function `f`. -/
def HasMuGenLaplace (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f : ℝ → ℝ) (s : ℂ) : Prop :=
  IntegrableOn
    (fun t ↦ muEigenfuncℂ T α μ (-s) t * (f t : ℂ) * ((T (t / μ) α)⁻¹ : ℂ)) (Ioi 0)

/-- Simp characterization of `HasMuGenLaplace`. -/
@[simp, grind =] theorem hasMuGenLaplace_iff {f : ℝ → ℝ} {s : ℂ} :
    HasMuGenLaplace T α μ f s ↔ IntegrableOn
      (fun t ↦ muEigenfuncℂ T α μ (-s) t * (f t : ℂ) * ((T (t / μ) α)⁻¹ : ℂ)) (Ioi 0) := by rfl

/-- The $\mu$-scaled generalized transform
$CC_{T,\mu}^\alpha[f](s,\mu) = \mu \int_0^\infty e^{-s\mu x(t/\mu)} f(t)/T(t/\mu,\alpha)\,dt$. -/
noncomputable def muGenLaplace (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f : ℝ → ℝ) (s : ℂ) : ℂ :=
  (μ : ℂ) * ∫ t in Ioi (0 : ℝ), muEigenfuncℂ T α μ (-s) t * (f t : ℂ) * ((T (t / μ) α)⁻¹ : ℂ)

/-- Definitional unfolding lemma for `muGenLaplace`. -/
theorem muGenLaplace_def (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f : ℝ → ℝ) (s : ℂ) :
    muGenLaplace T α μ f s = (μ : ℂ) * ∫ t in Ioi (0 : ℝ),
      muEigenfuncℂ T α μ (-s) t * (f t : ℂ) * ((T (t / μ) α)⁻¹ : ℂ) := by rfl

/-- Pointwise evaluation formula for `muGenLaplace`. -/
@[grind =] theorem muGenLaplace_apply (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f : ℝ → ℝ) (s : ℂ) :
    muGenLaplace T α μ f s = (μ : ℂ) * ∫ t in Ioi (0 : ℝ),
      muEigenfuncℂ T α μ (-s) t * (f t : ℂ) * ((T (t / μ) α)⁻¹ : ℂ) := by rfl

/-- Real existence predicate for $CC_{T,\mu}^\alpha[f](\sigma, \mu)$ at real `σ : ℝ`. -/
def HasMuGenLaplaceReal (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f : ℝ → ℝ) (σ : ℝ) : Prop :=
  IntegrableOn (fun t ↦ muEigenfunc T α μ (-σ) t * f t * (T (t / μ) α)⁻¹) (Ioi 0)

/-- Real $\mu$-scaled generalized transform $CC_{T,\mu}^\alpha[f](\sigma, \mu)$ for `σ : ℝ`. -/
noncomputable def muGenLaplaceReal (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f : ℝ → ℝ) (σ : ℝ) : ℝ :=
  μ * ∫ t in Ioi (0 : ℝ), muEigenfunc T α μ (-σ) t * f t * (T (t / μ) α)⁻¹

/-- Definitional unfolding lemma for `HasMuGenLaplaceReal`. -/
theorem hasMuGenLaplaceReal_def {f : ℝ → ℝ} {σ : ℝ} : HasMuGenLaplaceReal T α μ f σ ↔
    IntegrableOn (fun t ↦ muEigenfunc T α μ (-σ) t * f t * (T (t / μ) α)⁻¹) (Ioi 0) := by rfl

/-- Definitional unfolding lemma for `muGenLaplaceReal`. -/
theorem muGenLaplaceReal_def (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f : ℝ → ℝ) (σ : ℝ) :
    muGenLaplaceReal T α μ f σ =
      μ * ∫ t in Ioi (0 : ℝ), muEigenfunc T α μ (-σ) t * f t * (T (t / μ) α)⁻¹ := by rfl

/-- Existence predicate for $CC_{T,\mu}^\alpha[f](s, \mu)$ of a complex function `f : ℝ → ℂ`. -/
def HasMuGenLaplaceℂ (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f : ℝ → ℂ) (s : ℂ) : Prop :=
  IntegrableOn (fun t ↦ muEigenfuncℂ T α μ (-s) t * f t * ((T (t / μ) α)⁻¹ : ℂ)) (Ioi 0)

/-- Simp characterization of `HasMuGenLaplaceℂ`. -/
@[simp, grind =] theorem hasMuGenLaplaceℂ_iff {f : ℝ → ℂ} {s : ℂ} :
    HasMuGenLaplaceℂ T α μ f s ↔ IntegrableOn
      (fun t ↦ muEigenfuncℂ T α μ (-s) t * f t * ((T (t / μ) α)⁻¹ : ℂ)) (Ioi 0) := by rfl

/-- Complex-valued $\mu$-scaled generalized transform $CC_{T,\mu}^\alpha[f](s, \mu)$. -/
noncomputable def muGenLaplaceℂ (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  (μ : ℂ) * ∫ t in Ioi (0 : ℝ), muEigenfuncℂ T α μ (-s) t * f t * ((T (t / μ) α)⁻¹ : ℂ)

/-- Definitional unfolding lemma for `muGenLaplaceℂ`. -/
theorem muGenLaplaceℂ_def (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f : ℝ → ℂ) (s : ℂ) :
    muGenLaplaceℂ T α μ f s = (μ : ℂ) * ∫ t in Ioi (0 : ℝ),
      muEigenfuncℂ T α μ (-s) t * f t * ((T (t / μ) α)⁻¹ : ℂ) := by rfl

/-- Pointwise evaluation formula for `muGenLaplaceℂ`. -/
@[grind =] theorem muGenLaplaceℂ_apply (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f : ℝ → ℂ) (s : ℂ) :
    muGenLaplaceℂ T α μ f s = (μ : ℂ) * ∫ t in Ioi (0 : ℝ),
      muEigenfuncℂ T α μ (-s) t * f t * ((T (t / μ) α)⁻¹ : ℂ) := by rfl

/-- Embedding of `HasMuGenLaplace` into `HasMuGenLaplaceℂ`. -/
theorem hasMuGenLaplace_iff_hasMuGenLaplaceℂ {f : ℝ → ℝ} {s : ℂ} :
    HasMuGenLaplace T α μ f s ↔ HasMuGenLaplaceℂ T α μ (fun t ↦ (f t : ℂ)) s := by rfl

/-- Embedding of `muGenLaplace` into `muGenLaplaceℂ`. -/
theorem muGenLaplace_eq_muGenLaplaceℂ (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f : ℝ → ℝ) (s : ℂ) :
    muGenLaplace T α μ f s = muGenLaplaceℂ T α μ (fun t ↦ (f t : ℂ)) s := by rfl

/-- Real-parameter equivalence between `HasMuGenLaplace` and `HasMuGenLaplaceReal`. -/
theorem hasMuGenLaplace_ofReal_iff {f : ℝ → ℝ} {σ : ℝ} :
    HasMuGenLaplace T α μ f (σ : ℂ) ↔ HasMuGenLaplaceReal T α μ f σ := by
  simp only [hasMuGenLaplace_iff, hasMuGenLaplaceReal_def]
  have hfun : (fun t ↦ muEigenfuncℂ T α μ (-(σ : ℂ)) t * (f t : ℂ) * ((T (t / μ) α)⁻¹ : ℂ)) =
      fun t ↦ ((muEigenfunc T α μ (-σ) t * f t * (T (t / μ) α)⁻¹ : ℝ) : ℂ) := by
    ext t; rw [← Complex.ofReal_neg, muEigenfuncℂ_ofReal]; push_cast; rfl
  exact hfun ▸ ⟨fun h ↦ (Complex.reCLM.integrableOn_comp h).congr_fun
    (fun _ _ ↦ (Complex.ofReal_re _).symm) measurableSet_Ioi,
    fun h ↦ Complex.ofRealCLM.integrableOn_comp h⟩

/-- At real `σ : ℝ`, `muGenLaplace` equals the coercion of `muGenLaplaceReal`. -/
theorem muGenLaplace_ofReal (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f : ℝ → ℝ) (σ : ℝ) :
    muGenLaplace T α μ f (σ : ℂ) = (muGenLaplaceReal T α μ f σ : ℂ) := by
  rw [muGenLaplace_apply, muGenLaplaceReal_def, Complex.ofReal_mul, ← integral_complex_ofReal]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [← Complex.ofReal_neg, muEigenfuncℂ_ofReal]; push_cast; rfl

/-- For `μ ≠ 0`, `HasMuGenLaplace` matches `HasGenLaplace` of the rescaled kernel. -/
theorem hasMuGenLaplace_iff_hasGenLaplace_scaled (hμ : μ ≠ 0) (f : ℝ → ℝ) (s : ℂ) :
    HasMuGenLaplace T α μ f s ↔ HasGenLaplace (fun ω a ↦ T (ω / μ) a) α f s := by
  rw [hasMuGenLaplace_iff, hasGenLaplace_iff]
  exact integrableOn_congr_fun (fun t _ ↦ by rw [muEigenfuncℂ_eq_genEigenfuncℂ_comp_div hμ])
    measurableSet_Ioi

/-- For `μ ≠ 0`, `CC_{T,μ}^α[f](s, μ) = μ * L_{T(·/μ)}^α[f](s)`. -/
theorem muGenLaplace_eq_mul_genLaplace_scaled (hμ : μ ≠ 0) (f : ℝ → ℝ) (s : ℂ) :
    muGenLaplace T α μ f s = (μ : ℂ) * genLaplace (fun ω a ↦ T (ω / μ) a) α f s := by
  rw [muGenLaplace_apply, genLaplace_apply]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [muEigenfuncℂ_eq_genEigenfuncℂ_comp_div hμ]

/-- For `μ ≠ 0`, `HasMuGenLaplaceReal` matches `HasGenLaplaceReal` of the rescaled kernel. -/
theorem hasMuGenLaplaceReal_iff_hasGenLaplaceReal_scaled (hμ : μ ≠ 0) (f : ℝ → ℝ) (σ : ℝ) :
    HasMuGenLaplaceReal T α μ f σ ↔ HasGenLaplaceReal (fun ω a ↦ T (ω / μ) a) α f σ := by
  rw [← hasMuGenLaplace_ofReal_iff, ← hasGenLaplace_ofReal_iff]
  exact hasMuGenLaplace_iff_hasGenLaplace_scaled hμ f (σ : ℂ)

/-- For `μ ≠ 0`, `muGenLaplaceReal` equals `μ * genLaplaceReal` of the rescaled kernel. -/
theorem muGenLaplaceReal_eq_mul_genLaplaceReal_scaled (hμ : μ ≠ 0) (f : ℝ → ℝ) (σ : ℝ) :
    muGenLaplaceReal T α μ f σ = μ * genLaplaceReal (fun ω a ↦ T (ω / μ) a) α f σ := by
  have h := muGenLaplace_eq_mul_genLaplace_scaled (T := T) (α := α) hμ f (σ : ℂ)
  rw [muGenLaplace_ofReal, genLaplace_ofReal, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

/-- At `μ = 1`, `HasMuGenLaplace T α 1 f s` reduces to `HasGenLaplace T α f s`. -/
theorem hasMuGenLaplace_one_iff (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (s : ℂ) :
    HasMuGenLaplace T α 1 f s ↔ HasGenLaplace T α f s := by
  simpa using hasMuGenLaplace_iff_hasGenLaplace_scaled (T := T) (α := α) one_ne_zero f s

/-- At `μ = 1`, `CC_{T,1}^α[f](s, 1) = L_T^α[f](s)`. -/
theorem muGenLaplace_one (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (s : ℂ) :
    muGenLaplace T α 1 f s = genLaplace T α f s := by
  simpa using muGenLaplace_eq_mul_genLaplace_scaled (T := T) (α := α) one_ne_zero f s

/-- Real-parameter identity at `μ = 1`. -/
theorem muGenLaplaceReal_one (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (σ : ℝ) :
    muGenLaplaceReal T α 1 f σ = genLaplaceReal T α f σ := by
  have h := muGenLaplace_one T α f (σ : ℂ)
  rw [muGenLaplace_ofReal, genLaplace_ofReal] at h; exact Complex.ofReal_injective h

/-- Linearity of `HasMuGenLaplace`. -/
theorem hasMuGenLaplace_linear_comb {c k : ℝ} (hμ : μ ≠ 0) {f g : ℝ → ℝ} {s : ℂ}
    (hf : HasMuGenLaplace T α μ f s) (hg : HasMuGenLaplace T α μ g s) :
    HasMuGenLaplace T α μ (fun t ↦ c * f t + k * g t) s := by
  rw [hasMuGenLaplace_iff_hasGenLaplace_scaled hμ] at hf hg ⊢
  exact hasGenLaplace_linear_comb hf hg

/-- Linearity of `muGenLaplace`. -/
theorem muGenLaplace_linear_comb {c k : ℝ} (hμ : μ ≠ 0) {f g : ℝ → ℝ} {s : ℂ}
    (hf : HasMuGenLaplace T α μ f s) (hg : HasMuGenLaplace T α μ g s) :
    muGenLaplace T α μ (fun t ↦ c * f t + k * g t) s =
      (c : ℂ) * muGenLaplace T α μ f s + (k : ℂ) * muGenLaplace T α μ g s := by
  rw [hasMuGenLaplace_iff_hasGenLaplace_scaled hμ] at hf hg
  simp only [muGenLaplace_eq_mul_genLaplace_scaled hμ]; rw [genLaplace_linear_comb hf hg]; ring

/-- Exponential shift integrability equivalence for `HasMuGenLaplace`. -/
theorem hasMuGenLaplace_muEigenfunc_mul_iff {c : ℝ} (hμ : μ ≠ 0) {f : ℝ → ℝ} {s : ℂ} :
    HasMuGenLaplace T α μ (fun t ↦ muEigenfunc T α μ c t * f t) s ↔
      HasMuGenLaplace T α μ f (s - (c : ℂ)) := by
  rw [show (fun t ↦ muEigenfunc T α μ c t * f t) =
      fun t ↦ genEigenfunc (fun ω a ↦ T (ω / μ) a) α c t * f t from
        funext fun t ↦ congrArg (· * f t) (muEigenfunc_eq_genEigenfunc_comp_div hμ c t),
    hasMuGenLaplace_iff_hasGenLaplace_scaled hμ,
    hasMuGenLaplace_iff_hasGenLaplace_scaled hμ, hasGenLaplace_eigenfunc_mul_iff]

/-- Exponential shift formula `CC_{T,μ}^α[E_α(μ c, ·/μ) f](s, μ) = CC_{T,μ}^α[f](s - c, μ)`. -/
theorem muGenLaplace_muEigenfunc_mul (T : ℝ → ℝ → ℝ) (α μ c : ℝ) (f : ℝ → ℝ) (s : ℂ) :
    muGenLaplace T α μ (fun t ↦ muEigenfunc T α μ c t * f t) s =
      muGenLaplace T α μ f (s - (c : ℂ)) := by
  rw [muGenLaplace_apply, muGenLaplace_apply]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [Complex.ofReal_mul, ← muEigenfuncℂ_ofReal T α μ c t, ← mul_assoc, ← muEigenfuncℂ_add,
      show (-s + (c : ℂ)) = -(s - (c : ℂ)) by ring]

/-! ### 4. Exponential Order Theorem -/

/-- A measurable function bounded on `(0, t₀]` is integrable against `(T (t / μ) α)⁻¹` there. -/
theorem IsGenLaplaceKernel.integrableOn_mul_inv_of_bddOn_Ioc {t₀ B : ℝ} {f : ℝ → ℝ}
    (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) (ht₀ : 0 ≤ t₀)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioc 0 t₀)))
    (hf_bdd : ∀ t ∈ Ioc (0 : ℝ) t₀, |f t| ≤ B) :
    IntegrableOn (fun t ↦ f t * (T (t / μ) α)⁻¹) (Ioc 0 t₀) := by
  have hintT := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀).mp
    (hK.intervalIntegrable_inv_comp_div hμ ht₀)
  refine (hintT.const_mul (max B 0)).mono' (hf_meas.mul hintT.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hT := hK.pos_on_Ioi (t / μ) (div_pos ht.1 hμ)
  rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hT]
  exact mul_le_mul_of_nonneg_right ((hf_bdd t ht).trans (le_max_left B 0)) (inv_pos.mpr hT).le

/-- A function continuous on `[0, t₀]` is integrable against `(T (t / μ) α)⁻¹` on `(0, t₀]`. -/
theorem IsGenLaplaceKernel.integrableOn_mul_inv_of_continuousOn_Ioc {t₀ : ℝ} {f : ℝ → ℝ}
    (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) (ht₀ : 0 ≤ t₀)
    (hf_cont : ContinuousOn f (Icc 0 t₀)) :
    IntegrableOn (fun t ↦ f t * (T (t / μ) α)⁻¹) (Ioc 0 t₀) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 t₀) hf_cont
  exact hK.integrableOn_mul_inv_of_bddOn_Ioc hμ ht₀
    ((hf_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    fun t ht ↦ hB t (Ioc_subset_Icc_self ht)

private lemma integrableOn_exp_neg_muTimeScale_Ioi {a : ℝ} (hK : IsGenLaplaceKernel T α)
    (hμ : 0 < μ) (ha : 0 < a) :
    IntegrableOn (fun t ↦ Real.exp (-a * muTimeScale T α μ t) * (T (t / μ) α)⁻¹) (Ioi 0) :=
  (hasMuGenLaplace_ofReal_iff.mp ((hasMuGenLaplace_iff_hasGenLaplace_scaled hμ.ne'
    (fun _ ↦ 1) (a : ℂ)).mpr ((hK.comp_div hμ).hasGenLaplace_const_one
      (by simpa using ha)))).congr_fun (fun t _ ↦ by simp [muEigenfunc_apply]) measurableSet_Ioi

private lemma norm_muEigenfuncℂ_neg_mul_inv (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (f : ℝ → ℝ) (s : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖muEigenfuncℂ T α μ (-s) t * (f t : ℂ) * ((T (t / μ) α)⁻¹ : ℂ)‖ =
      Real.exp (-s.re * muTimeScale T α μ t) * |f t| * (T (t / μ) α)⁻¹ := by
  rw [norm_mul, norm_mul, muEigenfuncℂ_apply, Complex.norm_exp, Complex.re_mul_ofReal,
    Complex.neg_re, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (hK.pos_on_Ioi (t / μ) (div_pos ht hμ))]

private lemma exp_muTimeScale_mul_le {M c : ℝ} {f : ℝ → ℝ} {s : ℂ} {t : ℝ}
    (hbound : |f t| ≤ M * genEigenfunc T α (μ * c) (t / μ)) :
    Real.exp (-s.re * muTimeScale T α μ t) * |f t| ≤
      M * Real.exp (-(s.re - c) * muTimeScale T α μ t) := by
  have hbd : |f t| ≤ M * Real.exp (c * muTimeScale T α μ t) := by
    simpa only [← muEigenfunc_eq_genEigenfunc, muEigenfunc_apply] using hbound
  exact (mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le).trans_eq (by
    rw [← mul_assoc, mul_comm (Real.exp _) M, mul_assoc, ← Real.exp_add]; congr 2; ring)

private lemma norm_integrand_le_of_bound {M c : ℝ} {f : ℝ → ℝ} {s : ℂ} {t : ℝ}
    (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) (ht : 0 < t)
    (hbound : |f t| ≤ M * genEigenfunc T α (μ * c) (t / μ)) :
    ‖muEigenfuncℂ T α μ (-s) t * (f t : ℂ) * ((T (t / μ) α)⁻¹ : ℂ)‖ ≤
      M * (Real.exp (-(s.re - c) * muTimeScale T α μ t) * (T (t / μ) α)⁻¹) := by
  rw [norm_muEigenfuncℂ_neg_mul_inv hK hμ f s ht]
  exact (mul_le_mul_of_nonneg_right (exp_muTimeScale_mul_le hbound)
    (inv_pos.mpr (hK.pos_on_Ioi _ (div_pos ht hμ))).le).trans_eq (by ring)

/-- **Exponential Order Theorem, Part 1 (repaired)**: if `f` is measurable on `(0, ∞)`,
integrable against `(T (· / μ) α)⁻¹` on `(0, t₀]`, and `|f t| ≤ M * E_α(μ c, t / μ)` for
`t ≥ t₀`, then `HasMuGenLaplace T α μ f s` for `c < s.re`. -/
theorem IsGenLaplaceKernel.hasMuGenLaplace_of_exponentialOrder {M c t₀ : ℝ} {f : ℝ → ℝ} {s : ℂ}
    (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0))) (ht₀ : 0 ≤ t₀)
    (hf_loc : IntegrableOn (fun t ↦ f t * (T (t / μ) α)⁻¹) (Ioc 0 t₀)) (hM : 0 < M)
    (hbound : ∀ t ≥ t₀, |f t| ≤ M * genEigenfunc T α (μ * c) (t / μ)) (hs : c < s.re) :
    HasMuGenLaplace T α μ f s := by
  rw [hasMuGenLaplace_iff, ← Ioc_union_Ioi_eq_Ioi ht₀]
  have hmeas_int : AEStronglyMeasurable
      (fun t ↦ muEigenfuncℂ T α μ (-s) t * (f t : ℂ) * ((T (t / μ) α)⁻¹ : ℂ))
      (volume.restrict (Ioi 0)) :=
    ((((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      ((hK.continuousOn_muTimeScale hμ).mono Ioi_subset_Ici_self))).cexp.aestronglyMeasurable
      measurableSet_Ioi).mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas)).mul
      (((Complex.continuous_ofReal.comp_continuousOn (hK.comp_div hμ).continuousOn_pos).inv₀
        fun t ht ↦ Complex.ofReal_ne_zero.mpr
          ((hK.comp_div hμ).pos_on_Ioi t ht).ne').aestronglyMeasurable measurableSet_Ioi))
  refine IntegrableOn.union ?_ ?_
  · refine (hf_loc.const_mul (Real.exp (|s.re| * muTimeScale T α μ t₀))).norm.mono'
      (hmeas_int.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hT := hK.pos_on_Ioi (t / μ) (div_pos ht.1 hμ)
    have hmono := (hK.strictMonoOn_muTimeScale hμ).monotoneOn
      (mem_Ici.mpr ht.1.le) (mem_Ici.mpr ht₀) ht.2
    rw [norm_muEigenfuncℂ_neg_mul_inv hK hμ f s ht.1, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (inv_pos.mpr hT), mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right
      (neg_le_abs s.re) (hK.muTimeScale_nonneg hμ ht.1.le)).trans
        (mul_le_mul_of_nonneg_left hmono (abs_nonneg s.re))))
      (mul_nonneg (abs_nonneg _) (inv_pos.mpr hT).le)
  · refine (((integrableOn_exp_neg_muTimeScale_Ioi hK hμ (sub_pos.mpr hs)).mono_set
      (Ioi_subset_Ioi ht₀)).const_mul M).mono (hmeas_int.mono_set (Ioi_subset_Ioi ht₀)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos := ht₀.trans_lt (mem_Ioi.mp ht)
    have hT_pos := hK.pos_on_Ioi _ (div_pos ht_pos hμ)
    rw [Real.norm_of_nonneg (by positivity)]
    exact norm_integrand_le_of_bound hK hμ ht_pos (hbound t (mem_Ioi.mp ht).le)

/-- Corollary of Exponential Order Part 1 for `ContinuousOn f (Icc 0 t₀)`. -/
theorem IsGenLaplaceKernel.hasMuGenLaplace_of_exponentialOrder_of_continuousOn {M c t₀ : ℝ}
    {f : ℝ → ℝ} {s : ℂ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0))) (ht₀ : 0 ≤ t₀)
    (hf_cont : ContinuousOn f (Icc 0 t₀)) (hM : 0 < M)
    (hbound : ∀ t ≥ t₀, |f t| ≤ M * genEigenfunc T α (μ * c) (t / μ)) (hs : c < s.re) :
    HasMuGenLaplace T α μ f s :=
  hK.hasMuGenLaplace_of_exponentialOrder hμ hf_meas ht₀
    (hK.integrableOn_mul_inv_of_continuousOn_Ioc hμ ht₀ hf_cont) hM hbound hs

/-- **Exponential Order Theorem, Part 2**: `exp (-s * y_μ t) * f t → 0` as `t → ∞` when
`|f t| ≤ M * E_α(μ c, t / μ)` for `t ≥ t₀` and `c < s.re`. -/
theorem IsGenLaplaceKernel.tendsto_cexp_neg_muTimeScale_mul_zero_of_exponentialOrder {M c t₀ : ℝ}
    {f : ℝ → ℝ} {s : ℂ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (hbound : ∀ t ≥ t₀, |f t| ≤ M * genEigenfunc T α (μ * c) (t / μ)) (hs : c < s.re) :
    Tendsto (fun t ↦ Complex.exp (-s * (muTimeScale T α μ t : ℂ)) * (f t : ℂ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t ↦ M * Real.exp (-(s.re - c) * muTimeScale T α μ t)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (Real.tendsto_exp_atBot.comp
      ((hK.tendsto_muTimeScale_atTop hμ).const_mul_atTop_of_neg
        (neg_lt_zero.mpr (sub_pos.mpr hs)))).const_mul M
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop t₀] with t ht
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.norm_real,
    Real.norm_eq_abs]
  exact exp_muTimeScale_mul_le (hbound t ht)

/-- **Exponential Order Theorem, Part 3 (`t₀ = 0`)**: if `|f t| ≤ M * E_α(μ c, t / μ)` for
`t ≥ 0` (`M > 0`), then `HasMuGenLaplace T α μ f s`. -/
theorem IsGenLaplaceKernel.hasMuGenLaplace_of_exponentialOrder_zero {M c : ℝ} {f : ℝ → ℝ} {s : ℂ}
    (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0))) (hM : 0 < M)
    (hbound : ∀ t ≥ (0 : ℝ), |f t| ≤ M * genEigenfunc T α (μ * c) (t / μ)) (hs : c < s.re) :
    HasMuGenLaplace T α μ f s :=
  hK.hasMuGenLaplace_of_exponentialOrder hμ hf_meas le_rfl
    (by simp only [Ioc_self, integrableOn_empty]) hM hbound hs

/-- **Exponential Order Theorem, Part 3 norm bound (`t₀ = 0`)**:
`‖CC_{T,μ}^α[f](s, μ)‖ ≤ μ * M / (s.re - c)` when `|f t| ≤ M * E_α(μ c, t / μ)` on `[0, ∞)`. -/
theorem IsGenLaplaceKernel.norm_muGenLaplace_le_of_exponentialOrder_zero {M c : ℝ} {f : ℝ → ℝ}
    {s : ℂ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0))) (hM : 0 < M)
    (hbound : ∀ t ≥ (0 : ℝ), |f t| ≤ M * genEigenfunc T α (μ * c) (t / μ)) (hs : c < s.re) :
    ‖muGenLaplace T α μ f s‖ ≤ μ * M / (s.re - c) := by
  have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-(s.re - c) * muTimeScale T α μ t) * (T (t / μ) α)⁻¹ =
      (s.re - c)⁻¹ := by
    have hc := (hK.comp_div hμ).genLaplace_const_one (s := ((s.re - c : ℝ) : ℂ))
      (by simpa using sub_pos.mpr hs)
    rw [genLaplace_ofReal, genLaplaceReal_def, ← Complex.ofReal_one, ← Complex.ofReal_div,
      one_div] at hc
    exact (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      simp [genEigenfunc_apply, muTimeScale_eq_genTimeScale_comp_div hμ.ne']).trans
      (Complex.ofReal_injective hc)
  rw [muGenLaplace_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hμ.le]
  refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (integral_mono_ae
    (hK.hasMuGenLaplace_of_exponentialOrder_zero hμ hf_meas hM hbound hs).norm
    ((integrableOn_exp_neg_muTimeScale_Ioi hK hμ (sub_pos.mpr hs)).const_mul M) ?_))
    hμ.le).trans_eq (by rw [integral_const_mul, h1]; ring)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_integrand_le_of_bound hK hμ (mem_Ioi.mp ht) (hbound t (mem_Ioi.mp ht).le)

/-- Combined Part 3 exponential-order existence and norm bound (`t₀ = 0`). -/
theorem IsGenLaplaceKernel.hasMuGenLaplace_and_norm_le_of_exponentialOrder_zero {M c : ℝ}
    {f : ℝ → ℝ} {s : ℂ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0))) (hM : 0 < M)
    (hbound : ∀ t ≥ (0 : ℝ), |f t| ≤ M * genEigenfunc T α (μ * c) (t / μ)) (hs : c < s.re) :
    HasMuGenLaplace T α μ f s ∧ ‖muGenLaplace T α μ f s‖ ≤ μ * M / (s.re - c) :=
  ⟨hK.hasMuGenLaplace_of_exponentialOrder_zero hμ hf_meas hM hbound hs,
    hK.norm_muGenLaplace_le_of_exponentialOrder_zero hμ hf_meas hM hbound hs⟩

/-! ### 5. Operational Laws and Classical Laplace Bridges -/

/-- Derivative transform law:
`CC_{T,μ}^α[G_{T,μ}^α f](s, μ) = s * CC_{T,μ}^α[f](s, μ) - μ * f(0)`. -/
theorem IsGenLaplaceKernel.muGenLaplace_muGenDerivWithin {f : ℝ → ℝ} {s : ℂ}
    (hK : IsGenLaplaceKernel T α) (hα0 : 0 < α) (hα1 : α ≤ 1) (hμ : 0 < μ)
    (hf_ac : LocallyAbsolutelyContinuousOn f (Ici 0)) (hf_lap : HasMuGenLaplace T α μ f s)
    (hf_dlap : HasMuGenLaplace T α μ (muGenDerivWithin T α μ f (Ici 0)) s) :
    muGenLaplace T α μ (muGenDerivWithin T α μ f (Ici 0)) s =
      s * muGenLaplace T α μ f s - (μ : ℂ) * (f 0 : ℂ) := by
  have hdf : muGenDerivWithin T α μ f (Ici 0) =
      genDerivWithin (fun ω a ↦ T (ω / μ) a) α f (Ici 0) :=
    funext (muGenDerivWithin_def T α μ f (Ici 0))
  rw [muGenLaplace_eq_mul_genLaplace_scaled hμ.ne', muGenLaplace_eq_mul_genLaplace_scaled hμ.ne',
    hdf, (hK.comp_div hμ).genLaplace_genDerivWithin hα0 hα1 hf_ac
      ((hasMuGenLaplace_iff_hasGenLaplace_scaled hμ.ne' f s).mp hf_lap)
      ((hasMuGenLaplace_iff_hasGenLaplace_scaled hμ.ne' _ s).mp (hdf ▸ hf_dlap))]; ring

/-- Real-parameter derivative transform law. -/
theorem IsGenLaplaceKernel.muGenLaplaceReal_muGenDerivWithin {σ : ℝ} {f : ℝ → ℝ}
    (hK : IsGenLaplaceKernel T α) (hα0 : 0 < α) (hα1 : α ≤ 1) (hμ : 0 < μ)
    (hf_ac : LocallyAbsolutelyContinuousOn f (Ici 0)) (hf_lap : HasMuGenLaplaceReal T α μ f σ)
    (hf_dlap : HasMuGenLaplaceReal T α μ (muGenDerivWithin T α μ f (Ici 0)) σ) :
    muGenLaplaceReal T α μ (muGenDerivWithin T α μ f (Ici 0)) σ =
      σ * muGenLaplaceReal T α μ f σ - μ * f 0 := by
  have hc := hK.muGenLaplace_muGenDerivWithin hα0 hα1 hμ hf_ac
    (hasMuGenLaplace_ofReal_iff.mpr hf_lap) (hasMuGenLaplace_ofReal_iff.mpr hf_dlap)
  simp only [muGenLaplace_ofReal] at hc; exact Complex.ofReal_injective (by simpa using hc)

/-- Existence of `CC_{T,μ}^α[1](s, μ)` for `Re(s) > 0`. -/
theorem IsGenLaplaceKernel.hasMuGenLaplace_const_one (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    {s : ℂ} (hs : 0 < s.re) : HasMuGenLaplace T α μ (fun _ ↦ 1) s :=
  (hasMuGenLaplace_iff_hasGenLaplace_scaled hμ.ne' _ _).mpr
    ((hK.comp_div hμ).hasGenLaplace_const_one hs)

/-- Evaluation `CC_{T,μ}^α[1](s, μ) = μ / s` for `Re(s) > 0`. -/
theorem IsGenLaplaceKernel.muGenLaplace_const_one (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    {s : ℂ} (hs : 0 < s.re) : muGenLaplace T α μ (fun _ ↦ 1) s = (μ : ℂ) / s := by
  rw [muGenLaplace_eq_mul_genLaplace_scaled hμ.ne', (hK.comp_div hμ).genLaplace_const_one hs]
  ring

/-- Real existence of `CC_{T,μ}^α[1](σ, μ)` for `σ > 0`. -/
theorem IsGenLaplaceKernel.hasMuGenLaplaceReal_const_one (hK : IsGenLaplaceKernel T α)
    (hμ : 0 < μ) {σ : ℝ} (hσ : 0 < σ) : HasMuGenLaplaceReal T α μ (fun _ ↦ 1) σ :=
  hasMuGenLaplace_ofReal_iff.mp (hK.hasMuGenLaplace_const_one hμ (by simpa using hσ))

/-- Real evaluation `CC_{T,μ}^α[1](σ, μ) = μ / σ` for `σ > 0`. -/
theorem IsGenLaplaceKernel.muGenLaplaceReal_const_one (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    {σ : ℝ} (hσ : 0 < σ) : muGenLaplaceReal T α μ (fun _ ↦ 1) σ = μ / σ := by
  have hc := hK.muGenLaplace_const_one hμ (s := (σ : ℂ)) (by simpa using hσ)
  rw [muGenLaplace_ofReal, ← Complex.ofReal_div] at hc; exact Complex.ofReal_injective hc

private lemma muTimeScale_integrableOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) (g : ℝ → E) :
    IntegrableOn g (Ioi 0) ↔
      IntegrableOn (fun t : ℝ ↦ (T (t / μ) α)⁻¹ • g (muTimeScale T α μ t)) (Ioi 0) := by
  simpa only [(hK.bijOn_muTimeScale_Ioi hμ).image_eq] using
    integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      (f := muTimeScale T α μ) (f' := fun t ↦ (T (t / μ) α)⁻¹) (s := Ioi 0) (g := g)
      measurableSet_Ioi (fun t ht ↦ (hK.hasDerivAt_muTimeScale hμ ht).hasDerivWithinAt)
      ((hK.strictMonoOn_muTimeScale hμ).monotoneOn.mono Ioi_subset_Ici_self)

private lemma muTimeScale_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) (g : ℝ → E) :
    ∫ r in Ioi (0 : ℝ), g r = ∫ t in Ioi (0 : ℝ), (T (t / μ) α)⁻¹ • g (muTimeScale T α μ t) := by
  simpa only [(hK.bijOn_muTimeScale_Ioi hμ).image_eq] using
    integral_image_eq_integral_deriv_smul_of_monotoneOn
      (f := muTimeScale T α μ) (f' := fun t ↦ (T (t / μ) α)⁻¹) (s := Ioi 0) (g := g)
      measurableSet_Ioi (fun t ht ↦ (hK.hasDerivAt_muTimeScale hμ ht).hasDerivWithinAt)
      ((hK.strictMonoOn_muTimeScale hμ).monotoneOn.mono Ioi_subset_Ici_self)

private lemma muEigenfuncℂ_mul_integrand_eq (c s : ℂ) (t : ℝ) :
    muEigenfuncℂ T α μ (-s) t * muEigenfuncℂ T α μ c t * ((T (t / μ) α)⁻¹ : ℂ) =
      (T (t / μ) α)⁻¹ • Complex.exp (-(s - c) * (muTimeScale T α μ t : ℂ)) := by
  rw [Complex.real_smul, muEigenfuncℂ_apply, muEigenfuncℂ_apply, ← Complex.exp_add,
    show -s * (muTimeScale T α μ t : ℂ) + c * (muTimeScale T α μ t : ℂ) =
      -(s - c) * (muTimeScale T α μ t : ℂ) by ring]; push_cast; ring

/-- Equivalence `HasMuGenLaplaceℂ T α μ (muEigenfuncℂ T α μ c) s ↔ c.re < s.re`. -/
theorem IsGenLaplaceKernel.hasMuGenLaplaceℂ_muEigenfuncℂ_iff (hK : IsGenLaplaceKernel T α)
    (hμ : 0 < μ) (c s : ℂ) : HasMuGenLaplaceℂ T α μ (muEigenfuncℂ T α μ c) s ↔ c.re < s.re := by
  rw [hasMuGenLaplaceℂ_iff, integrableOn_congr_fun
      (fun t _ ↦ muEigenfuncℂ_mul_integrand_eq c s t) measurableSet_Ioi,
    ← muTimeScale_integrableOn_iff hK hμ (fun r : ℝ ↦ Complex.exp (-(s - c) * (r : ℂ)))]
  refine ⟨fun hint ↦ by_contra fun hle ↦ ?_,
    fun hs ↦ integrableOn_exp_mul_complex_Ioi (by simpa using sub_pos.mpr hs) 0⟩
  have hre : 0 ≤ (-(s - c)).re := by simpa using sub_nonneg.mpr (not_lt.mp hle)
  obtain ⟨N, hN⟩ := exists_nat_gt (∫ r in Ioi (0 : ℝ), ‖Complex.exp (-(s - c) * (r : ℂ))‖)
  have h1 : (N : ℝ) = ∫ _ in Ioc (0 : ℝ) (N : ℝ), (1 : ℝ) := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (Nat.cast_nonneg N), smul_eq_mul, mul_one]
  have h2 : ∫ _ in Ioc (0 : ℝ) (N : ℝ), (1 : ℝ) ≤
      ∫ r in Ioc (0 : ℝ) (N : ℝ), ‖Complex.exp (-(s - c) * (r : ℂ))‖ :=
    setIntegral_mono_on (integrableOn_const (hs := by simp))
      (IntegrableOn.mono_set hint.norm Ioc_subset_Ioi_self) measurableSet_Ioc fun r hr ↦ by
      rw [Complex.norm_exp, Complex.re_mul_ofReal, Real.one_le_exp_iff]
      exact mul_nonneg hre hr.1.le
  linarith [h1.trans_le (h2.trans (setIntegral_mono_set hint.norm
    (ae_of_all _ fun _ ↦ norm_nonneg _) (Eventually.of_forall Ioc_subset_Ioi_self)))]

/-- Evaluation `CC_{T,μ}^α[E_α(μ c, · / μ)](s, μ) = μ / (s - c)` when integrable. -/
theorem IsGenLaplaceKernel.muGenLaplaceℂ_muEigenfuncℂ_of_hasMuGenLaplaceℂ
    (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) {c s : ℂ}
    (h : HasMuGenLaplaceℂ T α μ (muEigenfuncℂ T α μ c) s) :
    muGenLaplaceℂ T α μ (muEigenfuncℂ T α μ c) s = (μ : ℂ) / (s - c) := by
  have hs := (hK.hasMuGenLaplaceℂ_muEigenfuncℂ_iff hμ c s).mp h
  rw [muGenLaplaceℂ_apply, setIntegral_congr_fun measurableSet_Ioi
      (fun t _ ↦ muEigenfuncℂ_mul_integrand_eq c s t),
    ← muTimeScale_integral_eq hK hμ (fun r : ℝ ↦ Complex.exp (-(s - c) * (r : ℂ))),
    integral_exp_mul_complex_Ioi (a := -(s - c)) (by simpa using sub_pos.mpr hs) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]; ring

/-- Existence and evaluation of `CC_{T,μ}^α[E_α(μ c, · / μ)](s, μ) = μ / (s - c)`. -/
theorem IsGenLaplaceKernel.muGenLaplaceℂ_muEigenfuncℂ (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    {c s : ℂ} (hs : c.re < s.re) : HasMuGenLaplaceℂ T α μ (muEigenfuncℂ T α μ c) s ∧
      muGenLaplaceℂ T α μ (muEigenfuncℂ T α μ c) s = (μ : ℂ) / (s - c) :=
  let h := (hK.hasMuGenLaplaceℂ_muEigenfuncℂ_iff hμ c s).mpr hs
  ⟨h, hK.muGenLaplaceℂ_muEigenfuncℂ_of_hasMuGenLaplaceℂ hμ h⟩

/-- Real-parameter existence equivalence for `muEigenfunc`. -/
theorem IsGenLaplaceKernel.hasMuGenLaplace_muEigenfunc_iff {c : ℝ} (hK : IsGenLaplaceKernel T α)
    (hμ : 0 < μ) (s : ℂ) : HasMuGenLaplace T α μ (muEigenfunc T α μ c) s ↔ c < s.re := by
  have h1 := hK.hasMuGenLaplaceℂ_muEigenfuncℂ_iff hμ (c : ℂ) s
  simp only [hasMuGenLaplaceℂ_iff, muEigenfuncℂ_ofReal, Complex.ofReal_re] at h1
  simpa only [hasMuGenLaplace_iff] using h1

/-- Existence of `CC_{T,μ}^α[E_α(μ c, · / μ)](s, μ)` for real `c < s.re`. -/
theorem IsGenLaplaceKernel.hasMuGenLaplace_muEigenfunc {c : ℝ} (hK : IsGenLaplaceKernel T α)
    (hμ : 0 < μ) {s : ℂ} (hs : c < s.re) : HasMuGenLaplace T α μ (muEigenfunc T α μ c) s :=
  (hK.hasMuGenLaplace_muEigenfunc_iff hμ s).mpr hs

/-- Real-eigenfunction evaluation `CC_{T,μ}^α[E_α(μ c, · / μ)](s, μ) = μ / (s - c)`. -/
theorem IsGenLaplaceKernel.muGenLaplace_muEigenfunc {c : ℝ} (hK : IsGenLaplaceKernel T α)
    (hμ : 0 < μ) {s : ℂ} (hs : c < s.re) :
    muGenLaplace T α μ (muEigenfunc T α μ c) s = (μ : ℂ) / (s - (c : ℂ)) := by
  have hc := (hK.muGenLaplaceℂ_muEigenfuncℂ hμ (by simpa using hs : (c : ℂ).re < s.re)).2
  simpa only [muGenLaplace_apply, muGenLaplaceℂ_apply, muEigenfuncℂ_ofReal] using hc

/-- Real-parameter evaluation `muGenLaplaceReal T α μ (muEigenfunc T α μ c) σ = μ / (σ - c)`. -/
theorem IsGenLaplaceKernel.muGenLaplaceReal_muEigenfunc {c σ : ℝ} (hK : IsGenLaplaceKernel T α)
    (hμ : 0 < μ) (hσ : c < σ) :
    muGenLaplaceReal T α μ (muEigenfunc T α μ c) σ = μ / (σ - c) := by
  have hc := hK.muGenLaplace_muEigenfunc hμ (s := (σ : ℂ)) (by simpa using hσ)
  rw [muGenLaplace_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_div] at hc
  exact Complex.ofReal_injective hc

/-- Change-of-variables integrability equivalence between `CC_{T,μ}^α` and Laplace transform. -/
theorem IsGenLaplaceKernel.hasMuGenLaplace_iff_integrableOn_laplace (hK : IsGenLaplaceKernel T α)
    (hμ : 0 < μ) (f : ℝ → ℝ) (s : ℂ) : HasMuGenLaplace T α μ f s ↔
      IntegrableOn (fun r : ℝ ↦ Complex.exp (-s * (r : ℂ)) * (f (muTimeScaleInv T α μ r) : ℂ))
        (Ioi 0) := by
  rw [hasMuGenLaplace_iff_hasGenLaplace_scaled hμ.ne',
    (hK.comp_div hμ).hasGenLaplace_iff_integrableOn_laplace]
  exact integrableOn_congr_fun
    (fun r _ ↦ by rw [hK.muTimeScaleInv_eq_genTimeScaleInv_comp_div hμ]) measurableSet_Ioi

/-- Change-of-variables theorem `CC_{T,μ}^α[f](s, μ) = μ * L[f ∘ u_μ](s)`. -/
theorem IsGenLaplaceKernel.muGenLaplace_eq_mul_laplaceTransform (hK : IsGenLaplaceKernel T α)
    (hμ : 0 < μ) (f : ℝ → ℝ) (s : ℂ) : muGenLaplace T α μ f s =
      (μ : ℂ) * LaplaceTransform.laplaceTransform (fun r ↦ f (muTimeScaleInv T α μ r)) s := by
  rw [muGenLaplace_apply]
  conv_rhs => rw [LaplaceTransform.laplaceTransform_def, muTimeScale_integral_eq hK hμ]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [Complex.real_smul, hK.muTimeScaleInv_muTimeScale hμ (mem_Ioi.mp ht).le,
      muEigenfuncℂ_apply]; push_cast; ring

/-- Real-parameter change-of-variables theorem. -/
theorem IsGenLaplaceKernel.muGenLaplaceReal_eq_mul_realLaplaceTransform
    (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) (f : ℝ → ℝ) (σ : ℝ) :
    muGenLaplaceReal T α μ f σ =
      μ * LaplaceTransform.realLaplaceTransform (fun r ↦ f (muTimeScaleInv T α μ r)) σ := by
  have hc := hK.muGenLaplace_eq_mul_laplaceTransform hμ f (σ : ℂ)
  rw [muGenLaplace_ofReal, LaplaceTransform.laplaceTransform_ofReal, ← Complex.ofReal_mul] at hc
  exact Complex.ofReal_injective hc

/-- Equivalence of `HasMuGenLaplace` for `f ∘ muTimeScale T α μ`. -/
theorem IsGenLaplaceKernel.hasMuGenLaplace_comp_muTimeScale_iff (hK : IsGenLaplaceKernel T α)
    (hμ : 0 < μ) (f : ℝ → ℝ) (s : ℂ) :
    HasMuGenLaplace T α μ (fun t ↦ f (muTimeScale T α μ t)) s ↔
      IntegrableOn (fun r : ℝ ↦ Complex.exp (-s * (r : ℂ)) * (f r : ℂ)) (Ioi 0) := by
  rw [hK.hasMuGenLaplace_iff_integrableOn_laplace hμ]
  exact integrableOn_congr_fun
    (fun r hr ↦ by rw [hK.muTimeScale_muTimeScaleInv hμ (mem_Ioi.mp hr).le]) measurableSet_Ioi

/-- Evaluation `CC_{T,μ}^α[f ∘ y_μ](s, μ) = μ * L[f](s)`. -/
theorem IsGenLaplaceKernel.muGenLaplace_comp_muTimeScale (hK : IsGenLaplaceKernel T α)
    (hμ : 0 < μ) (f : ℝ → ℝ) (s : ℂ) :
    muGenLaplace T α μ (fun t ↦ f (muTimeScale T α μ t)) s =
      (μ : ℂ) * LaplaceTransform.laplaceTransform f s := by
  rw [hK.muGenLaplace_eq_mul_laplaceTransform hμ, LaplaceTransform.laplaceTransform_def,
    LaplaceTransform.laplaceTransform_def]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
    rw [hK.muTimeScale_muTimeScaleInv hμ (mem_Ioi.mp hr).le]

/-- Real Lerch uniqueness for `muGenLaplaceReal`. -/
theorem IsGenLaplaceKernel.eqOn_of_muGenLaplaceReal_eq {σ₀ : ℝ} {f g : ℝ → ℝ}
    (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) (hf_cont : ContinuousOn f (Ici 0))
    (hg_cont : ContinuousOn g (Ici 0)) (hf_int : HasMuGenLaplaceReal T α μ f σ₀)
    (hg_int : HasMuGenLaplaceReal T α μ g σ₀)
    (heq : ∀ σ ≥ σ₀, muGenLaplaceReal T α μ f σ = muGenLaplaceReal T α μ g σ) :
    Set.EqOn f g (Ici 0) := by
  refine (hK.comp_div hμ).eqOn_of_genLaplaceReal_eq hf_cont hg_cont
    ((hasMuGenLaplaceReal_iff_hasGenLaplaceReal_scaled hμ.ne' f σ₀).mp hf_int)
    ((hasMuGenLaplaceReal_iff_hasGenLaplaceReal_scaled hμ.ne' g σ₀).mp hg_int)
    fun σ hσ ↦ mul_left_cancel₀ hμ.ne' ?_
  simpa only [← muGenLaplaceReal_eq_mul_genLaplaceReal_scaled hμ.ne'] using heq σ hσ

/-- Complex Lerch uniqueness for `muGenLaplace`. -/
theorem IsGenLaplaceKernel.eqOn_of_muGenLaplace_eq {σ₀ : ℝ} {f g : ℝ → ℝ}
    (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) (hf_cont : ContinuousOn f (Ici 0))
    (hg_cont : ContinuousOn g (Ici 0)) (hf_int : HasMuGenLaplace T α μ f (σ₀ : ℂ))
    (hg_int : HasMuGenLaplace T α μ g (σ₀ : ℂ))
    (heq : ∀ s : ℂ, σ₀ ≤ s.re → muGenLaplace T α μ f s = muGenLaplace T α μ g s) :
    Set.EqOn f g (Ici 0) := by
  refine hK.eqOn_of_muGenLaplaceReal_eq hμ hf_cont hg_cont
    (hasMuGenLaplace_ofReal_iff.mp hf_int) (hasMuGenLaplace_ofReal_iff.mp hg_int) fun σ hσ ↦ ?_
  exact Complex.ofReal_injective
    (by simpa [muGenLaplace_ofReal] using heq (σ : ℂ) (by simpa using hσ))

/-- Classical Laplace / Lerch inversion relation: if `g : ℝ → ℝ` has real Laplace transform
`μ⁻¹ * CC_{T,μ}^α[f](σ, μ)` for `σ ≥ σ₀`, then `f(t) = g(y_μ(t))` on `[0, ∞)`. -/
theorem IsGenLaplaceKernel.eqOn_comp_muTimeScale_of_muGenLaplace_eq_laplaceTransform {σ₀ : ℝ}
    {f g : ℝ → ℝ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) (hf_cont : ContinuousOn f (Ici 0))
    (hg_cont : ContinuousOn g (Ici 0)) (hf_int : HasMuGenLaplace T α μ f (σ₀ : ℂ))
    (hg_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-(σ₀ * r)) * g r) (Ioi 0))
    (heq : ∀ σ ≥ σ₀,
      μ⁻¹ * muGenLaplaceReal T α μ f σ = LaplaceTransform.realLaplaceTransform g σ) :
    Set.EqOn f (fun t ↦ g (muTimeScale T α μ t)) (Ici 0) := by
  have hg_comp_int : HasMuGenLaplaceReal T α μ (fun t ↦ g (muTimeScale T α μ t)) σ₀ := by
    rw [← hasMuGenLaplace_ofReal_iff, hK.hasMuGenLaplace_comp_muTimeScale_iff hμ]
    refine (Complex.ofRealCLM.integrableOn_comp hg_int).congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_mul,
      Complex.ofReal_exp, Complex.ofReal_neg, neg_mul]
  refine hK.eqOn_of_muGenLaplaceReal_eq hμ hf_cont (hg_cont.comp (hK.continuousOn_muTimeScale hμ)
      fun t ht ↦ mem_Ici.mpr (hK.muTimeScale_nonneg hμ (mem_Ici.mp ht)))
    (hasMuGenLaplace_ofReal_iff.mp hf_int) hg_comp_int fun σ hσ ↦ ?_
  have hc := hK.muGenLaplace_comp_muTimeScale hμ g (σ : ℂ)
  rw [muGenLaplace_ofReal, LaplaceTransform.laplaceTransform_ofReal, ← Complex.ofReal_mul] at hc
  rw [Complex.ofReal_injective hc, ← heq σ hσ]; field_simp [hμ.ne']

/-- **Bromwich half-plane inversion for the $\mu$-scaled transform**: when `F` has right
half-plane decay `HasHalfPlaneDecay σ₀ 0 F`, `σ, σ₁ > σ₀`, and
`CC_{T,μ}^α[f](r, μ) = F(r)` for `r ≥ σ₁`, `f(t) = bromwichHalfPlaneReal σ (μ⁻¹ * F) (y_μ(t))`. -/
theorem IsGenLaplaceKernel.eqOn_bromwichHalfPlaneReal_comp_muTimeScale {σ₀ σ₁ σ : ℝ} {f : ℝ → ℝ}
    {F : ℂ → ℂ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) (hf_cont : ContinuousOn f (Ici 0))
    (hF : HasHalfPlaneDecay σ₀ 0 F) (hσ : σ₀ < σ) (hσ₁ : σ₀ < σ₁)
    (hf_int : HasMuGenLaplace T α μ f (σ₁ : ℂ))
    (heq : ∀ r : ℝ, σ₁ ≤ r → muGenLaplace T α μ f (r : ℂ) = F (r : ℂ)) :
    Set.EqOn f (fun t ↦ bromwichHalfPlaneReal σ (fun z ↦ (μ : ℂ)⁻¹ * F z) (muTimeScale T α μ t))
      (Ici 0) := by
  let G : ℂ → ℂ := fun z ↦ (μ : ℂ)⁻¹ * F z
  have hG : HasHalfPlaneDecay σ₀ 0 G := hF.const_mul (μ : ℂ)⁻¹
  refine hK.eqOn_comp_muTimeScale_of_muGenLaplace_eq_laplaceTransform hμ hf_cont
    (continuous_bromwichHalfPlaneReal hG hσ).continuousOn hf_int
    ((integrableOn_exp_neg_mul_bromwichHalfPlaneReal hG hσ hσ₁).congr_fun
      (fun r _ ↦ by dsimp only [G]; ring_nf) measurableSet_Ioi) fun r hr ↦ ?_
  rw [LaplaceTransform.realLaplaceTransform_def,
    integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hG hσ (hσ₁.trans_le hr)]
  simp only [G, ← heq r hr, muGenLaplace_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-! ### 6. $\mu$-Convolution Theorems -/

/-- The $\mu$-convolution `(f *_μ g)(t)`. -/
noncomputable def muConv (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ ω in (0 : ℝ)..t,
    f (muTimeScaleInv T α μ (muTimeScale T α μ t - muTimeScale T α μ ω)) * g ω * (T (ω / μ) α)⁻¹

/-- Definitional unfolding lemma for `muConv`. -/
theorem muConv_def (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f g : ℝ → ℝ) :
    muConv T α μ f g = fun t ↦ ∫ ω in (0 : ℝ)..t,
      f (muTimeScaleInv T α μ (muTimeScale T α μ t - muTimeScale T α μ ω)) *
        g ω * (T (ω / μ) α)⁻¹ := by rfl

/-- Pointwise evaluation formula for `muConv`. -/
@[grind =] theorem muConv_apply (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f g : ℝ → ℝ) (t : ℝ) :
    muConv T α μ f g t = ∫ ω in (0 : ℝ)..t,
      f (muTimeScaleInv T α μ (muTimeScale T α μ t - muTimeScale T α μ ω)) *
        g ω * (T (ω / μ) α)⁻¹ := by rfl

/-- At `t = 0`, `(f *_μ g)(0) = 0`. -/
@[simp] theorem muConv_zero (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f g : ℝ → ℝ) :
    muConv T α μ f g 0 = 0 := by simp [muConv_apply]

/-- The alternative $\mu$-convolution. -/
noncomputable def muConvAlt (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t,
    f τ * g (muTimeScaleInv T α μ (muTimeScale T α μ t - muTimeScale T α μ τ)) * (T (τ / μ) α)⁻¹

/-- Definitional unfolding lemma for `muConvAlt`. -/
theorem muConvAlt_def (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f g : ℝ → ℝ) :
    muConvAlt T α μ f g = fun t ↦ ∫ τ in (0 : ℝ)..t,
      f τ * g (muTimeScaleInv T α μ (muTimeScale T α μ t - muTimeScale T α μ τ)) *
        (T (τ / μ) α)⁻¹ := by rfl

/-- Pointwise evaluation formula for `muConvAlt`. -/
@[grind =] theorem muConvAlt_apply (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f g : ℝ → ℝ) (t : ℝ) :
    muConvAlt T α μ f g t = ∫ τ in (0 : ℝ)..t,
      f τ * g (muTimeScaleInv T α μ (muTimeScale T α μ t - muTimeScale T α μ τ)) *
        (T (τ / μ) α)⁻¹ := by rfl

/-- At `t = 0`, `muConvAlt T α μ f g 0 = 0`. -/
@[simp] theorem muConvAlt_zero (T : ℝ → ℝ → ℝ) (α μ : ℝ) (f g : ℝ → ℝ) :
    muConvAlt T α μ f g 0 = 0 := by simp [muConvAlt_apply]

private lemma image_muTimeScale_Ioc {t : ℝ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (ht : 0 ≤ t) : muTimeScale T α μ '' Ioc 0 t = Ioc 0 (muTimeScale T α μ t) := by
  ext ξ; refine ⟨?_, fun ⟨hξ0, hξt⟩ ↦ ⟨muTimeScaleInv T α μ ξ, ⟨hK.muTimeScaleInv_pos hμ hξ0,
    ?_⟩, hK.muTimeScale_muTimeScaleInv hμ hξ0.le⟩⟩
  · rintro ⟨ω, ⟨hω0, hωt⟩, rfl⟩
    exact ⟨hK.muTimeScale_pos hμ hω0, (hK.strictMonoOn_muTimeScale hμ).monotoneOn
      (mem_Ici.mpr hω0.le) (mem_Ici.mpr ht) hωt⟩
  · simpa only [hK.muTimeScaleInv_muTimeScale hμ ht] using
      (hK.strictMonoOn_muTimeScaleInv hμ).monotoneOn
        (mem_Ici.mpr hξ0.le) (mem_Ici.mpr (hK.muTimeScale_nonneg hμ ht)) hξt

private lemma muTimeScale_intervalIntegral_eq {t : ℝ} (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (ht : 0 ≤ t) (φ : ℝ → ℝ) : ∫ ξ in (0 : ℝ)..(muTimeScale T α μ t), φ ξ =
      ∫ ω in (0 : ℝ)..t, (T (ω / μ) α)⁻¹ * φ (muTimeScale T α μ ω) := by
  rw [intervalIntegral.integral_of_le (hK.muTimeScale_nonneg hμ ht),
    intervalIntegral.integral_of_le ht, ← image_muTimeScale_Ioc hK hμ ht]
  exact integral_image_eq_integral_deriv_smul_of_monotoneOn
    (f := muTimeScale T α μ) (f' := fun ω ↦ (T (ω / μ) α)⁻¹) (s := Ioc 0 t) (g := φ)
    measurableSet_Ioc (fun ω hω ↦ (hK.hasDerivAt_muTimeScale hμ hω.1).hasDerivWithinAt)
    ((hK.strictMonoOn_muTimeScale hμ).monotoneOn.mono fun _ h ↦ mem_Ici.mpr h.1.le)

/-- Reduction of `muConv` to classical causal convolution along `y_μ` for `t ≥ 0`. -/
theorem IsGenLaplaceKernel.muConv_eq_classical_conv (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (f g : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    muConv T α μ f g t = ∫ ξ in (0 : ℝ)..(muTimeScale T α μ t),
      f (muTimeScaleInv T α μ (muTimeScale T α μ t - ξ)) * g (muTimeScaleInv T α μ ξ) := by
  rw [muConv_apply, muTimeScale_intervalIntegral_eq hK hμ ht,
    intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  exact setIntegral_congr_fun measurableSet_Ioc fun ω hω ↦ by
    rw [hK.muTimeScaleInv_muTimeScale hμ hω.1.le]; ring

/-- Reduction of `muConvAlt` to classical causal convolution along `y_μ` for `t ≥ 0`. -/
theorem IsGenLaplaceKernel.muConvAlt_eq_classical_conv (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (f g : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    muConvAlt T α μ f g t = ∫ ξ in (0 : ℝ)..(muTimeScale T α μ t),
      f (muTimeScaleInv T α μ ξ) * g (muTimeScaleInv T α μ (muTimeScale T α μ t - ξ)) := by
  rw [muConvAlt_apply, muTimeScale_intervalIntegral_eq hK hμ ht,
    intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by
    rw [hK.muTimeScaleInv_muTimeScale hμ hτ.1.le]; ring

/-- Equivalence `muConv T α μ f g t = muConvAlt T α μ f g t` for all `t ≥ 0`. -/
theorem IsGenLaplaceKernel.muConv_eq_muConvAlt (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    (f g : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) : muConv T α μ f g t = muConvAlt T α μ f g t := by
  rw [hK.muConv_eq_classical_conv hμ f g ht, hK.muConvAlt_eq_classical_conv hμ f g ht]
  simpa only [sub_self, sub_zero, sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
    (fun ξ ↦ f (muTimeScaleInv T α μ ξ) * g (muTimeScaleInv T α μ (muTimeScale T α μ t - ξ)))
    (a := (0 : ℝ)) (b := muTimeScale T α μ t) (muTimeScale T α μ t)

/-- Commutativity of `muConv` for `t ≥ 0`. -/
theorem IsGenLaplaceKernel.muConv_comm (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ) (f g : ℝ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) : muConv T α μ f g t = muConv T α μ g f t := by
  rw [hK.muConv_eq_muConvAlt hμ f g ht, muConvAlt_apply, muConv_apply]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma ae_classical_posConv_eq {fhat ghat : ℝ → ℝ} {s : ℂ}
    (hfhat : IntegrableOn (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) * (fhat u : ℂ)) (Ioi 0))
    (hghat : IntegrableOn (fun v : ℝ ↦ Complex.exp (-s * (v : ℂ)) * (ghat v : ℂ)) (Ioi 0)) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      posConvolution (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) * (fhat u : ℂ))
        (fun v : ℝ ↦ Complex.exp (-s * (v : ℂ)) * (ghat v : ℂ))
        (ContinuousLinearMap.mul ℝ ℂ) volume r =
      Complex.exp (-s * (r : ℂ)) * ((∫ ξ in (0 : ℝ)..r, fhat ξ * ghat (r - ξ) : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun u ↦ Complex.exp (-s * (u : ℂ)) * (fhat u : ℂ)
  let G : ℝ → ℂ := fun v ↦ Complex.exp (-s * (v : ℂ)) * (ghat v : ℂ)
  filter_upwards [ae_restrict_of_ae (((integrable_indicator_iff measurableSet_Ioi).mpr
    hfhat).ae_convolution_exists (ContinuousLinearMap.mul ℝ ℂ)
    ((integrable_indicator_iff measurableSet_Ioi).mpr hghat)),
    ae_restrict_mem measurableSet_Ioi] with r hr_ex hr_pos
  have hr : 0 < r := mem_Ioi.mp hr_pos
  have hint_prod : IntegrableOn (fun ξ : ℝ ↦ F ξ * G (r - ξ)) (Ioo 0 r) :=
    hr_ex.integrableOn.congr_fun (fun ξ hξ ↦ by
      simp only [F, G, ContinuousLinearMap.mul_apply', indicator_of_mem (mem_Ioi.mpr hξ.1),
        indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr hξ.2))]) measurableSet_Ioo
  have hfac (ξ : ℝ) : F ξ * G (r - ξ) =
      Complex.exp (-s * (r : ℂ)) * ((fhat ξ * ghat (r - ξ) : ℝ) : ℂ) := by
    dsimp [F, G]; rw [mul_mul_mul_comm, ← Complex.exp_add, show -s * (ξ : ℂ) +
      -s * ((r - ξ : ℝ) : ℂ) = -s * (r : ℂ) by push_cast; ring]; push_cast; rfl
  have hint_real : IntervalIntegrable (fun ξ : ℝ ↦ fhat ξ * ghat (r - ξ)) volume 0 r := by
    have hC : IntegrableOn (fun ξ : ℝ ↦ ((fhat ξ * ghat (r - ξ) : ℝ) : ℂ)) (Ioo 0 r) :=
      IntegrableOn.congr_fun (hint_prod.const_mul (Complex.exp (s * (r : ℂ))))
        (fun ξ _ ↦ by rw [hfac, ← mul_assoc, ← Complex.exp_add]; simp) measurableSet_Ioo
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr ((Complex.reCLM.integrableOn_comp
        hC).congr_fun (fun _ _ ↦ (Complex.ofReal_re _).symm) measurableSet_Ioo))
  rw [posConvolution, indicator_of_mem hr, intervalIntegral.integral_congr (fun ξ _ ↦ by
    rw [ContinuousLinearMap.mul_apply', hfac]), intervalIntegral.integral_const_mul]
  simpa using Complex.ofRealCLM.intervalIntegral_comp_comm hint_real

/-- Existence of the $\mu$-scaled transform of `muConvAlt`. -/
theorem IsGenLaplaceKernel.hasMuGenLaplace_muConvAlt (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    {f g : ℝ → ℝ} {s : ℂ} (hf : HasMuGenLaplace T α μ f s) (hg : HasMuGenLaplace T α μ g s) :
    HasMuGenLaplace T α μ (muConvAlt T α μ f g) s := by
  have hfhat := (hK.hasMuGenLaplace_iff_integrableOn_laplace hμ f s).mp hf
  have hghat := (hK.hasMuGenLaplace_iff_integrableOn_laplace hμ g s).mp hg
  rw [hK.hasMuGenLaplace_iff_integrableOn_laplace hμ]
  refine ((integrable_posConvolution hfhat hghat
    (ContinuousLinearMap.mul ℝ ℂ)).integrableOn (s := Ioi 0)).congr ?_
  filter_upwards [ae_classical_posConv_eq hfhat hghat, ae_restrict_mem measurableSet_Ioi]
    with r hr_eq hr_pos
  have hr : 0 < r := mem_Ioi.mp hr_pos
  rw [hr_eq, hK.muConvAlt_eq_classical_conv hμ f g (hK.muTimeScaleInv_mem_Ici hμ hr.le),
    hK.muTimeScale_muTimeScaleInv hμ hr.le]

/-- Alternative $\mu$-convolution transform law:
`CC_{T,μ}^α[f *_μ^{alt} g](s, μ) = μ⁻¹ * CC_{T,μ}^α[f](s, μ) * CC_{T,μ}^α[g](s, μ)`. -/
theorem IsGenLaplaceKernel.muGenLaplace_muConvAlt (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    {f g : ℝ → ℝ} {s : ℂ} (hf : HasMuGenLaplace T α μ f s) (hg : HasMuGenLaplace T α μ g s) :
    muGenLaplace T α μ (muConvAlt T α μ f g) s =
      (μ : ℂ)⁻¹ * muGenLaplace T α μ f s * muGenLaplace T α μ g s := by
  have hfhat := (hK.hasMuGenLaplace_iff_integrableOn_laplace hμ f s).mp hf
  have hghat := (hK.hasMuGenLaplace_iff_integrableOn_laplace hμ g s).mp hg
  rw [hK.muGenLaplace_eq_mul_laplaceTransform hμ, LaplaceTransform.laplaceTransform_def]
  have hint_eq : (∫ r in Ioi (0 : ℝ),
        Complex.exp (-s * (r : ℂ)) * (muConvAlt T α μ f g (muTimeScaleInv T α μ r) : ℂ)) =
      ∫ r in Ioi (0 : ℝ), ∫ ξ in (0 : ℝ)..r, (ContinuousLinearMap.mul ℝ ℂ)
        (Complex.exp (-s * (ξ : ℂ)) * (f (muTimeScaleInv T α μ ξ) : ℂ))
        (Complex.exp (-s * ((r - ξ : ℝ) : ℂ)) * (g (muTimeScaleInv T α μ (r - ξ)) : ℂ)) := by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [ae_imp_of_ae_restrict (ae_classical_posConv_eq hfhat hghat)]
      with r hr_eq hr_pos
    have hr : 0 < r := mem_Ioi.mp hr_pos
    rw [hK.muConvAlt_eq_classical_conv hμ f g (hK.muTimeScaleInv_mem_Ici hμ hr.le),
      hK.muTimeScale_muTimeScaleInv hμ hr.le, ← hr_eq hr_pos, posConvolution, indicator_of_mem hr]
  rw [hint_eq, integral_posConvolution hfhat hghat (ContinuousLinearMap.mul ℝ ℂ)]
  simp only [ContinuousLinearMap.mul_apply', hK.muGenLaplace_eq_mul_laplaceTransform hμ f s,
    hK.muGenLaplace_eq_mul_laplaceTransform hμ g s, LaplaceTransform.laplaceTransform_def]
  field_simp [Complex.ofReal_ne_zero.mpr hμ.ne']

/-- Existence of the $\mu$-scaled transform of the $\mu$-convolution. -/
theorem IsGenLaplaceKernel.hasMuGenLaplace_muConv (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    {f g : ℝ → ℝ} {s : ℂ} (hf : HasMuGenLaplace T α μ f s) (hg : HasMuGenLaplace T α μ g s) :
    HasMuGenLaplace T α μ (muConv T α μ f g) s :=
  (hasMuGenLaplace_iff.mp (hK.hasMuGenLaplace_muConvAlt hμ hf hg)).congr_fun
    (fun _ ht ↦ by rw [hK.muConv_eq_muConvAlt hμ f g (mem_Ioi.mp ht).le]) measurableSet_Ioi

/-- **$\mu$-Convolution Theorem**:
`CC_{T,μ}^α[f *_μ g](s, μ) = μ⁻¹ * CC_{T,μ}^α[f](s, μ) * CC_{T,μ}^α[g](s, μ)`. -/
theorem IsGenLaplaceKernel.muGenLaplace_muConv (hK : IsGenLaplaceKernel T α) (hμ : 0 < μ)
    {f g : ℝ → ℝ} {s : ℂ} (hf : HasMuGenLaplace T α μ f s) (hg : HasMuGenLaplace T α μ g s) :
    muGenLaplace T α μ (muConv T α μ f g) s =
      (μ : ℂ)⁻¹ * muGenLaplace T α μ f s * muGenLaplace T α μ g s := by
  rw [← hK.muGenLaplace_muConvAlt hμ hf hg, muGenLaplace_apply, muGenLaplace_apply]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ by
    rw [hK.muConv_eq_muConvAlt hμ f g (mem_Ioi.mp ht).le]

/-- Real-parameter $\mu$-convolution transform law. -/
theorem IsGenLaplaceKernel.muGenLaplaceReal_muConv {σ : ℝ} (hK : IsGenLaplaceKernel T α)
    (hμ : 0 < μ) {f g : ℝ → ℝ} (hf : HasMuGenLaplaceReal T α μ f σ)
    (hg : HasMuGenLaplaceReal T α μ g σ) : muGenLaplaceReal T α μ (muConv T α μ f g) σ =
      μ⁻¹ * muGenLaplaceReal T α μ f σ * muGenLaplaceReal T α μ g σ := by
  have hc := hK.muGenLaplace_muConv hμ (hasMuGenLaplace_ofReal_iff.mpr hf)
    (hasMuGenLaplace_ofReal_iff.mpr hg)
  rw [muGenLaplace_ofReal, muGenLaplace_ofReal, muGenLaplace_ofReal] at hc
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_mul, Complex.ofReal_inv] using hc)

end Papers.arxiv_2606_18291
