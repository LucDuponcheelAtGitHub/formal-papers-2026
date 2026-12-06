module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Victoria Grushkovskaya,
   Sebastian Eisner, "Implementation of Time-Varying Controllers for a Nonholonomic Mobile
   Robot: Experimental Studies", arXiv:2602.19334, https://arxiv.org/abs/2602.19334, DOI:
   https://doi.org/10.1007/978-3-032-32210-4_16. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19334.AdmissibilityMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import TauCeti.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Quadratic Lyapunov Candidates and Admissibility Measure Bounds on the Unit Cube

Formalizes Section 3, lines 217–252 of `arXiv:2602.19334` (Table `\ref{tab:V}` and Eq.
`\eqref{V_alpha}`): diagonal quadratic potentials $c_1 x_1^2 + c_2 x_2^2 + c_3 x_3^2$, the
anisotropic family $V_\alpha(x) = \alpha(x_1^2 + x_3^2) + \alpha^{-1} x_2^2$, regularity,
positive definiteness, gradients, exact integral formula for $J_{[-1,1]^3}[V]$, monotonicity
in $c_2$ and $c_3$, $J_{[-1,1]^3}[V_1] = 1/3$, table inequalities, and
$J_{[-1,1]^3}[V_\alpha] \le 5/16 < 1/3$ for $\alpha \ge 2$ and $\alpha \in \{2, 4, 10\}$.
-/

public section

namespace Papers.arxiv_2602_19334

open MeasureTheory

section QuadraticDefinitions

/-- Diagonal quadratic Lyapunov candidate $V(x) = c_1 x_1^2 + c_2 x_2^2 + c_3 x_3^2$. -/
@[expose] noncomputable def diagQuadraticPotential
    (c₁ c₂ c₃ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  c₁ * x 0 ^ 2 + c₂ * x 1 ^ 2 + c₃ * x 2 ^ 2

@[simp]
lemma diagQuadraticPotential_apply (c₁ c₂ c₃ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    diagQuadraticPotential c₁ c₂ c₃ x = c₁ * x 0 ^ 2 + c₂ * x 1 ^ 2 + c₃ * x 2 ^ 2 := rfl

/-- Anisotropic quadratic candidate
$V_\alpha(x) = \alpha x_1^2 + \alpha^{-1} x_2^2 + \alpha x_3^2$. -/
@[expose] noncomputable def quadraticPotential (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  diagQuadraticPotential α (1 / α) α x

@[simp]
lemma quadraticPotential_apply (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    quadraticPotential α x = α * x 0 ^ 2 + (1 / α) * x 1 ^ 2 + α * x 2 ^ 2 := rfl

/-- Isotropic quadratic Lyapunov candidate $V_1(x) = \|x\|^2$. -/
@[expose] noncomputable def isotropicQuadraticPotential (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  quadraticPotential 1 x

@[simp]
lemma isotropicQuadraticPotential_apply (x : EuclideanSpace ℝ (Fin 3)) :
    isotropicQuadraticPotential x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [isotropicQuadraticPotential]

lemma isotropicQuadraticPotential_eq_norm_sq (x : EuclideanSpace ℝ (Fin 3)) :
    isotropicQuadraticPotential x = ‖x‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-- `diagQuadraticPotential` is $C^n$ smooth for every order $n$. -/
theorem contDiff_diagQuadraticPotential (c₁ c₂ c₃ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (diagQuadraticPotential c₁ c₂ c₃) :=
  (((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).const_smul c₁).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2).const_smul c₂)).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.pow 2).const_smul c₃))

/-- `quadraticPotential α` is $C^n$ smooth for every order $n$. -/
theorem contDiff_quadraticPotential (α : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (quadraticPotential α) :=
  contDiff_diagQuadraticPotential α (1 / α) α

/-- Nonnegativity of `diagQuadraticPotential` when $c_1, c_2, c_3 \ge 0$. -/
lemma diagQuadraticPotential_nonneg {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ diagQuadraticPotential c₁ c₂ c₃ x := by
  dsimp only [diagQuadraticPotential]; positivity

/-- Zero-set characterization of `diagQuadraticPotential` when $c_1, c_2, c_3 > 0$. -/
lemma diagQuadraticPotential_eq_zero_iff {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (x : EuclideanSpace ℝ (Fin 3)) :
    diagQuadraticPotential c₁ c₂ c₃ x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, by rintro rfl; simp⟩
  dsimp only [diagQuadraticPotential] at hx
  have hx0 : x 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)])).resolve_left hc₁.ne')
  have hx1 : x 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)])).resolve_left hc₂.ne')
  have hx2 : x 2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])).resolve_left hc₃.ne')
  ext i; fin_cases i <;> simp [hx0, hx1, hx2]

/-- Positive definiteness of `diagQuadraticPotential` when $c_1, c_2, c_3 > 0$. -/
theorem isPositiveDefiniteOn_diagQuadraticPotential {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (X : Set (EuclideanSpace ℝ (Fin 3))) :
    ODE.IsPositiveDefiniteOn (diagQuadraticPotential c₁ c₂ c₃) X := by
  rw [ODE.isPositiveDefiniteOn_iff]
  refine ⟨by simp, fun x _ hx0 ↦ lt_of_le_of_ne
    (diagQuadraticPotential_nonneg hc₁.le hc₂.le hc₃.le x) ?_⟩
  rw [ne_comm, ne_eq, diagQuadraticPotential_eq_zero_iff hc₁ hc₂ hc₃]; exact hx0

/-- Nonnegativity of `quadraticPotential α` when $\alpha \ge 0$. -/
lemma quadraticPotential_nonneg {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ quadraticPotential α x :=
  diagQuadraticPotential_nonneg hα (one_div_nonneg.mpr hα) hα x

/-- Zero-set characterization of `quadraticPotential α` when $\alpha > 0$. -/
lemma quadraticPotential_eq_zero_iff {α : ℝ} (hα : 0 < α) (x : EuclideanSpace ℝ (Fin 3)) :
    quadraticPotential α x = 0 ↔ x = 0 :=
  diagQuadraticPotential_eq_zero_iff hα (one_div_pos.mpr hα) hα x

/-- Positive definiteness of `quadraticPotential α` when $\alpha > 0$. -/
theorem isPositiveDefiniteOn_quadraticPotential {α : ℝ} (hα : 0 < α)
    (X : Set (EuclideanSpace ℝ (Fin 3))) : ODE.IsPositiveDefiniteOn (quadraticPotential α) X :=
  isPositiveDefiniteOn_diagQuadraticPotential hα (one_div_pos.mpr hα) hα X

/-- Explicit gradient $\nabla V(x) = (2 c_1 x_1, 2 c_2 x_2, 2 c_3 x_3)^\top$. -/
theorem gradient_diagQuadraticPotential (c₁ c₂ c₃ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    gradient (diagQuadraticPotential c₁ c₂ c₃) x =
      WithLp.toLp 2 ![2 * c₁ * x 0, 2 * c₂ * x 1, 2 * c₃ * x 2] := by
  have hd : HasGradientAt (diagQuadraticPotential c₁ c₂ c₃)
      (WithLp.toLp 2 ![2 * c₁ * x 0, 2 * c₂ * x 1, 2 * c₃ * x 2]) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsum := (((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)).pow 2
      |>.const_mul c₁).add (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
      (x := x)).pow 2 |>.const_mul c₂)).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := x)).pow 2 |>.const_mul c₃))
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
          (WithLp.toLp 2 ![2 * c₁ * x 0, 2 * c₂ * x 1, 2 * c₃ * x 2]) =
        c₁ • ((2 : ℕ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x ^ (2 - 1)) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
          c₂ • ((2 : ℕ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x ^ (2 - 1)) •
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
          c₃ • ((2 : ℕ) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x ^ (2 - 1)) •
            EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) := by
      ext y; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring
    rw [hdual]; exact hsum
  exact hd.gradient

/-- Explicit gradient $\nabla V_\alpha(x) = (2\alpha x_1, 2\alpha^{-1} x_2, 2\alpha x_3)^\top$. -/
theorem gradient_quadraticPotential (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    gradient (quadraticPotential α) x =
      WithLp.toLp 2 ![2 * α * x 0, 2 * (1 / α) * x 1, 2 * α * x 2] :=
  gradient_diagQuadraticPotential α (1 / α) α x

end QuadraticDefinitions

section CubeIntegrals

/-- Measurable bounded functions on `cubePi` are integrable on `cubePi`. -/
lemma integrableOn_cubePi_of_bound {f : (Fin 3 → ℝ) → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ y ∈ cubePi, ‖f y‖ ≤ C) : IntegrableOn f cubePi := by
  have hconst : IntegrableOn (fun _ : Fin 3 → ℝ ↦ C) cubePi :=
    integrableOn_const (by rw [volume_cubePi]; exact ENNReal.ofReal_ne_top)
  exact hconst.mono' hf.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_cubePi hC)

private lemma piCongrLeft_symm_mp (e : Fin 3 ≃ Fin 3) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) e).symm volume volume := by
  simpa [MeasureTheory.volume_pi] using
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ (volume : Measure ℝ)) e).symm _

private lemma piCongrLeft_symm_eq (e : Fin 3 ≃ Fin 3) (y : Fin 3 → ℝ) :
    (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) e).symm y = y ∘ e :=
  funext fun i ↦ Equiv.piCongrLeft_symm_apply (fun _ : Fin 3 ↦ ℝ) e y i

private lemma piCongrLeft_symm_preimage (e : Fin 3 ≃ Fin 3) :
    (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) e).symm ⁻¹' cubePi = cubePi := by
  ext y; simp only [Set.mem_preimage, mem_cubePi_iff, piCongrLeft_symm_eq]
  exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ h (e i)⟩

/-- Invariance of the integral over `cubePi` under coordinate permutations. -/
lemma integral_cubePi_swap (e : Fin 3 ≃ Fin 3) (f : (Fin 3 → ℝ) → ℝ) :
    (∫ y in cubePi, f (y ∘ e)) = ∫ y in cubePi, f y := by
  let φ := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) e
  have hlhs : (∫ y in cubePi, f (y ∘ e)) = ∫ y in φ.symm ⁻¹' cubePi, f (φ.symm y) := by
    rw [piCongrLeft_symm_preimage]
    exact setIntegral_congr_fun measurableSet_cubePi fun y _ ↦ by rw [piCongrLeft_symm_eq]
  exact hlhs.trans ((piCongrLeft_symm_mp e).setIntegral_preimage_emb
    φ.symm.measurableEmbedding f cubePi)

private lemma integrableOn_cubePi_swap {f : (Fin 3 → ℝ) → ℝ} (e : Fin 3 ≃ Fin 3)
    (hf : IntegrableOn f cubePi) : IntegrableOn (fun y ↦ f (y ∘ e)) cubePi := by
  let φ := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) e
  have h1 := ((piCongrLeft_symm_mp e).integrableOn_comp_preimage φ.symm.measurableEmbedding).mpr hf
  rw [piCongrLeft_symm_preimage] at h1
  exact h1.congr_fun (fun y _ ↦ by simp [Function.comp_def, piCongrLeft_symm_eq])
    measurableSet_cubePi

private lemma finThreeArrow_mp :
    MeasurePreserving (TauCeti.finThreeArrow (β := ℝ)).symm
      (volume.prod (volume.prod volume)) volume := by
  simpa [MeasureTheory.volume_pi] using
    (TauCeti.measurePreserving_finThreeArrow (volume : Measure ℝ)).symm

private lemma finThreeArrow_preimage_cubePi :
    (TauCeti.finThreeArrow (β := ℝ)).symm ⁻¹' cubePi =
      Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
  ext ⟨y₀, y₁, y₂⟩
  simp only [Set.mem_preimage, mem_cubePi_iff, TauCeti.finThreeArrow_symm_apply, Set.mem_prod]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma integral_finThreeArrow_cubePi (f : (Fin 3 → ℝ) → ℝ) :
    (∫ y in cubePi, f y) =
      ∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1),
        f ![p.1, p.2.1, p.2.2] := by
  have hset : (∫ p in (TauCeti.finThreeArrow (β := ℝ)).symm ⁻¹' cubePi,
        f ((TauCeti.finThreeArrow (β := ℝ)).symm p) ∂(volume.prod (volume.prod volume))) =
      ∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1),
        f ![p.1, p.2.1, p.2.2] := by
    rw [finThreeArrow_preimage_cubePi]
    exact setIntegral_congr_fun (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
      fun p _ ↦ by rw [TauCeti.finThreeArrow_symm_apply]
  exact (finThreeArrow_mp.setIntegral_preimage_emb
    (TauCeti.finThreeArrow (β := ℝ)).symm.measurableEmbedding f cubePi).symm.trans hset

private lemma integrableOn_finThreeArrow_cubePi {f : (Fin 3 → ℝ) → ℝ} (hf : IntegrableOn f cubePi) :
    IntegrableOn (fun p : ℝ × ℝ × ℝ ↦ f ![p.1, p.2.1, p.2.2])
      (Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := by
  have h1 := (finThreeArrow_mp.integrableOn_comp_preimage
    (TauCeti.finThreeArrow (β := ℝ)).symm.measurableEmbedding).mpr hf
  rw [finThreeArrow_preimage_cubePi] at h1
  rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
  simpa only [Function.comp_def, TauCeti.finThreeArrow_symm_apply] using h1

private lemma integral_cubePi_odd_zero {f : (Fin 3 → ℝ) → ℝ} (hf : IntegrableOn f cubePi)
    (hodd : ∀ y₀ y₁ y₂ : ℝ, f ![-y₀, y₁, y₂] = -f ![y₀, y₁, y₂]) :
    (∫ y in cubePi, f y) = 0 := by
  rw [integral_finThreeArrow_cubePi]
  let I := Set.Icc (-1 : ℝ) 1
  let F : ℝ → ℝ := fun y₀ ↦ ∫ q in I ×ˢ I, f ![y₀, q.1, q.2]
  have hprod : (∫ p in I ×ˢ (I ×ˢ I), f ![p.1, p.2.1, p.2.2]) = ∫ y₀ in I, F y₀ := by
    rw [MeasureTheory.Measure.volume_eq_prod ℝ (ℝ × ℝ)]
    exact MeasureTheory.setIntegral_prod (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (ℝ × ℝ))) (fun p : ℝ × ℝ × ℝ ↦ f ![p.1, p.2.1, p.2.2])
      (integrableOn_finThreeArrow_cubePi hf)
  have hF_odd : ∀ y₀ : ℝ, F (-y₀) = -F y₀ := fun y₀ ↦ by
    dsimp only [F]; simp_rw [hodd y₀]; exact integral_neg _
  have hI : (∫ y₀ in I, F y₀) = ∫ y₀ in (-1 : ℝ)..1, F y₀ := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hcomp : (∫ y₀ in (-1 : ℝ)..1, F (-y₀)) = ∫ y₀ in (-1 : ℝ)..1, F y₀ := by simp
  have hneg : (∫ y₀ in (-1 : ℝ)..1, F (-y₀)) = -(∫ y₀ in (-1 : ℝ)..1, F y₀) := by
    simp_rw [hF_odd]; exact intervalIntegral.integral_neg
  linarith

/-- Factorization of the integral over `cubePi` for products of coordinate functions. -/
lemma integral_cubePi_prod (f₀ f₁ f₂ : ℝ → ℝ) :
    (∫ y in cubePi, f₀ (y 0) * f₁ (y 1) * f₂ (y 2)) =
      (∫ x in (-1 : ℝ)..1, f₀ x) * (∫ x in (-1 : ℝ)..1, f₁ x) *
        (∫ x in (-1 : ℝ)..1, f₂ x) := by
  rw [integral_finThreeArrow_cubePi]
  let I := Set.Icc (-1 : ℝ) 1
  have hprod1 : (∫ p in I ×ˢ (I ×ˢ I), f₀ p.1 * (f₁ p.2.1 * f₂ p.2.2)
        ∂((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ)))) =
      (∫ x in I, f₀ x) * ∫ q in I ×ˢ I, f₁ q.1 * f₂ q.2 :=
    MeasureTheory.setIntegral_prod_mul f₀ (fun q : ℝ × ℝ ↦ f₁ q.1 * f₂ q.2) I (I ×ˢ I)
  have hprod2 : (∫ q in I ×ˢ I, f₁ q.1 * f₂ q.2) = (∫ x in I, f₁ x) * ∫ x in I, f₂ x :=
    MeasureTheory.setIntegral_prod_mul (μ := volume) (ν := volume) f₁ f₂ I I
  have heq : (∫ p in I ×ˢ (I ×ˢ I), f₀ (![p.1, p.2.1, p.2.2] 0) *
        f₁ (![p.1, p.2.1, p.2.2] 1) * f₂ (![p.1, p.2.1, p.2.2] 2)) =
      ∫ p in I ×ˢ (I ×ˢ I), f₀ p.1 * (f₁ p.2.1 * f₂ p.2.2)
        ∂((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) :=
    setIntegral_congr_fun (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
      fun p _ ↦ by simp [mul_assoc]
  have hi : ∀ g : ℝ → ℝ, (∫ x in I, g x) = ∫ x in (-1 : ℝ)..1, g x := fun g ↦ by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [heq, hprod1, hprod2, hi f₀, hi f₁, hi f₂, mul_assoc]

private lemma integrable_swap02_finThree {f : (Fin 3 → ℝ) → ℝ} (hf : IntegrableOn f cubePi) :
    Integrable (fun p : ℝ × ℝ × ℝ ↦ f (![p.1, p.2.1, p.2.2] ∘ Equiv.swap (0 : Fin 3) 2))
      ((volume.restrict (Set.Icc (-1 : ℝ) 1)).prod
        ((volume : Measure (ℝ × ℝ)).restrict (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))) := by
  have hg := integrableOn_finThreeArrow_cubePi
    (integrableOn_cubePi_swap (Equiv.swap (0 : Fin 3) 2) hf)
  rw [MeasureTheory.Measure.prod_restrict]; exact hg

/-- Fubini decomposition of the `cubePi` integral isolating the third coordinate `y 2`. -/
lemma integral_cubePi_inner_y₂ {f : (Fin 3 → ℝ) → ℝ} (hf : IntegrableOn f cubePi) :
    (∫ y in cubePi, f y) =
      ∫ q in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
        ∫ y₂ in (-1 : ℝ)..1, f ![q.2, q.1, y₂] := by
  let g : (Fin 3 → ℝ) → ℝ := fun y ↦ f (y ∘ Equiv.swap (0 : Fin 3) 2)
  have hswap : (∫ y in cubePi, f y) = ∫ y in cubePi, g y :=
    (integral_cubePi_swap (Equiv.swap (0 : Fin 3) 2) f).symm
  rw [hswap, integral_finThreeArrow_cubePi, MeasureTheory.Measure.volume_eq_prod ℝ (ℝ × ℝ),
    MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
  have hsym := MeasureTheory.integral_prod_symm
    (fun p : ℝ × ℝ × ℝ ↦ g ![p.1, p.2.1, p.2.2]) (integrable_swap02_finThree hf)
  rw [MeasureTheory.Measure.prod_restrict] at hsym
  have h0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have h2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  have hg_eq : ∀ y₂ y₁ y₀ : ℝ, g ![y₂, y₁, y₀] = f ![y₀, y₁, y₂] := fun y₂ y₁ y₀ ↦ by
    dsimp only [g]; congr 1; ext i; fin_cases i <;> simp [h0, h1, h2]
  refine hsym.trans (setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun q _ ↦ ?_)
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ hg_eq t q.1 q.2

/-- Integrability of the inner `y 2` interval integral over `[-1, 1]^2`. -/
lemma integrableOn_cubePi_inner_y₂ {f : (Fin 3 → ℝ) → ℝ} (hf : IntegrableOn f cubePi) :
    IntegrableOn (fun q : ℝ × ℝ ↦ ∫ y₂ in (-1 : ℝ)..1, f ![q.2, q.1, y₂])
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
  have h2 : IntegrableOn
      (fun q : ℝ × ℝ ↦ ∫ y₂ in Set.Icc (-1 : ℝ) 1,
        f (![y₂, q.1, q.2] ∘ Equiv.swap (0 : Fin 3) 2))
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
    (integrable_swap02_finThree hf).integral_prod_right
  have h0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have h2' : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  have hg_eq : ∀ y₂ y₁ y₀ : ℝ,
      f (![y₂, y₁, y₀] ∘ Equiv.swap (0 : Fin 3) 2) = f ![y₀, y₁, y₂] := fun y₂ y₁ y₀ ↦ by
    congr 1; ext i; fin_cases i <;> simp [h0, h1, h2']
  rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
  refine h2.congr_fun (fun q _ ↦ ?_) (measurableSet_Icc.prod measurableSet_Icc)
  dsimp only
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y₂ ↦ hg_eq y₂ q.1 q.2)

end CubeIntegrals

section DiagQuadraticFormula

/-- Integrability on `cubePi` of the diagonal quadratic admissibility integrand. -/
lemma diagQuadratic_main_integrableOn (c₁ c₂ c₃ : ℝ) :
    IntegrableOn (fun y : Fin 3 → ℝ ↦
      (c₁ ^ 2 * y 0 ^ 2 * Real.sin (y 2) ^ 2 + c₂ ^ 2 * y 1 ^ 2 * Real.cos (y 2) ^ 2) /
        (c₁ ^ 2 * y 0 ^ 2 + c₂ ^ 2 * y 1 ^ 2 + c₃ ^ 2 * y 2 ^ 2)) cubePi := by
  refine integrableOn_cubePi_of_bound (by fun_prop) 1 fun y _ ↦ ?_
  have hden_nn : 0 ≤ c₁ ^ 2 * y 0 ^ 2 + c₂ ^ 2 * y 1 ^ 2 + c₃ ^ 2 * y 2 ^ 2 := by positivity
  rw [Real.norm_of_nonneg (div_nonneg (by positivity) hden_nn)]
  by_cases hden : c₁ ^ 2 * y 0 ^ 2 + c₂ ^ 2 * y 1 ^ 2 + c₃ ^ 2 * y 2 ^ 2 = 0
  · simp [hden]
  · rw [div_le_one (lt_of_le_of_ne hden_nn (Ne.symm hden))]
    have hs := mul_le_of_le_one_right (by positivity : 0 ≤ c₁ ^ 2 * y 0 ^ 2)
      (Real.sin_sq_le_one (y 2))
    have hc := mul_le_of_le_one_right (by positivity : 0 ≤ c₂ ^ 2 * y 1 ^ 2)
      (Real.cos_sq_le_one (y 2))
    linarith [sq_nonneg (c₃ * y 2)]

private lemma diagQuadratic_cross_integrableOn (c₁ c₂ c₃ : ℝ) :
    IntegrableOn (fun y : Fin 3 → ℝ ↦
      (2 * c₁ * c₂ * y 0 * y 1 * Real.sin (y 2) * Real.cos (y 2)) /
        (c₁ ^ 2 * y 0 ^ 2 + c₂ ^ 2 * y 1 ^ 2 + c₃ ^ 2 * y 2 ^ 2)) cubePi := by
  refine integrableOn_cubePi_of_bound (by fun_prop) 1 fun y _ ↦ ?_
  have hden_nn : 0 ≤ c₁ ^ 2 * y 0 ^ 2 + c₂ ^ 2 * y 1 ^ 2 + c₃ ^ 2 * y 2 ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hden_nn]
  by_cases hden : c₁ ^ 2 * y 0 ^ 2 + c₂ ^ 2 * y 1 ^ 2 + c₃ ^ 2 * y 2 ^ 2 = 0
  · simp [hden]
  · rw [div_le_one (lt_of_le_of_ne hden_nn (Ne.symm hden))]
    have habs : |2 * c₁ * c₂ * y 0 * y 1 * Real.sin (y 2) * Real.cos (y 2)| =
        2 * |c₁ * y 0 * Real.sin (y 2)| * |c₂ * y 1 * Real.cos (y 2)| := by
      rw [show 2 * c₁ * c₂ * y 0 * y 1 * Real.sin (y 2) * Real.cos (y 2) =
          2 * (c₁ * y 0 * Real.sin (y 2)) * (c₂ * y 1 * Real.cos (y 2)) by ring,
        abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq : 2 * |c₁ * y 0 * Real.sin (y 2)| * |c₂ * y 1 * Real.cos (y 2)| ≤
        (c₁ * y 0 * Real.sin (y 2)) ^ 2 + (c₂ * y 1 * Real.cos (y 2)) ^ 2 := by
      nlinarith [sq_nonneg (|c₁ * y 0 * Real.sin (y 2)| - |c₂ * y 1 * Real.cos (y 2)|),
        sq_abs (c₁ * y 0 * Real.sin (y 2)), sq_abs (c₂ * y 1 * Real.cos (y 2))]
    have hs := mul_le_of_le_one_right (by positivity : 0 ≤ c₁ ^ 2 * y 0 ^ 2)
      (Real.sin_sq_le_one (y 2))
    have hc := mul_le_of_le_one_right (by positivity : 0 ≤ c₂ ^ 2 * y 1 ^ 2)
      (Real.cos_sq_le_one (y 2))
    rw [habs]; linarith [sq_nonneg (c₃ * y 2)]

/-- Explicit integral formula for $J_{[-1,1]^3}[V]$ on diagonal quadratic potentials
$V(x) = c_1 x_1^2 + c_2 x_2^2 + c_3 x_3^2$ after cancelling the odd cross term over $[-1,1]^3$. -/
theorem admissibilityMeasure_unitCube_diagQuadratic (c₁ c₂ c₃ : ℝ) :
    admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential c₁ c₂ c₃) =
      (1 / 8 : ℝ) * ∫ y in cubePi,
        (c₁ ^ 2 * y 0 ^ 2 * Real.sin (y 2) ^ 2 + c₂ ^ 2 * y 1 ^ 2 * Real.cos (y 2) ^ 2) /
          (c₁ ^ 2 * y 0 ^ 2 + c₂ ^ 2 * y 1 ^ 2 + c₃ ^ 2 * y 2 ^ 2) := by
  rw [admissibilityMeasure_univ, volume_real_unitCube, one_div]; congr 1
  let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hpull :
      (∫ x in unitCube,
        |gradient (diagQuadraticPotential c₁ c₂ c₃) x 0 * Real.sin (x 2) -
            gradient (diagQuadraticPotential c₁ c₂ c₃) x 1 * Real.cos (x 2)| ^ (2 : ℝ) /
          ‖gradient (diagQuadraticPotential c₁ c₂ c₃) x‖ ^ (2 : ℝ)) =
      ∫ y in cubePi,
        |gradient (diagQuadraticPotential c₁ c₂ c₃) (WithLp.toLp 2 y) 0 * Real.sin (y 2) -
            gradient (diagQuadraticPotential c₁ c₂ c₃) (WithLp.toLp 2 y) 1 *
              Real.cos (y 2)| ^ (2 : ℝ) /
          ‖gradient (diagQuadraticPotential c₁ c₂ c₃) (WithLp.toLp 2 y)‖ ^ (2 : ℝ) := by
    rw [unitCube_eq_preimage_cubePi]
    simpa [e] using (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (ι := Fin 3)).setIntegral_preimage_emb e.measurableEmbedding
      (fun y : Fin 3 → ℝ ↦
        |gradient (diagQuadraticPotential c₁ c₂ c₃) (WithLp.toLp 2 y) 0 * Real.sin (y 2) -
            gradient (diagQuadraticPotential c₁ c₂ c₃) (WithLp.toLp 2 y) 1 *
              Real.cos (y 2)| ^ (2 : ℝ) /
          ‖gradient (diagQuadraticPotential c₁ c₂ c₃) (WithLp.toLp 2 y)‖ ^ (2 : ℝ)) cubePi
  rw [hpull]
  let main : (Fin 3 → ℝ) → ℝ := fun y ↦
    (c₁ ^ 2 * y 0 ^ 2 * Real.sin (y 2) ^ 2 + c₂ ^ 2 * y 1 ^ 2 * Real.cos (y 2) ^ 2) /
      (c₁ ^ 2 * y 0 ^ 2 + c₂ ^ 2 * y 1 ^ 2 + c₃ ^ 2 * y 2 ^ 2)
  let cross : (Fin 3 → ℝ) → ℝ := fun y ↦
    (2 * c₁ * c₂ * y 0 * y 1 * Real.sin (y 2) * Real.cos (y 2)) /
      (c₁ ^ 2 * y 0 ^ 2 + c₂ ^ 2 * y 1 ^ 2 + c₃ ^ 2 * y 2 ^ 2)
  have hcongr :
      (∫ y in cubePi,
        |gradient (diagQuadraticPotential c₁ c₂ c₃) (WithLp.toLp 2 y) 0 * Real.sin (y 2) -
            gradient (diagQuadraticPotential c₁ c₂ c₃) (WithLp.toLp 2 y) 1 *
              Real.cos (y 2)| ^ (2 : ℝ) /
          ‖gradient (diagQuadraticPotential c₁ c₂ c₃) (WithLp.toLp 2 y)‖ ^ (2 : ℝ)) =
      ∫ y in cubePi, (main y - cross y) := by
    refine setIntegral_congr_fun measurableSet_cubePi fun y _ ↦ ?_
    rw [gradient_diagQuadraticPotential]
    have hnorm : ‖WithLp.toLp (2 : ENNReal) ![2 * c₁ * y 0, 2 * c₂ * y 1, 2 * c₃ * y 2]‖ ^
        (2 : ℝ) = 4 * (c₁ ^ 2 * y 0 ^ 2 + c₂ ^ 2 * y 1 ^ 2 + c₃ ^ 2 * y 2 ^ 2) := by
      rw [Real.rpow_two, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]; ring
    have hnum : |2 * c₁ * y 0 * Real.sin (y 2) - 2 * c₂ * y 1 * Real.cos (y 2)| ^ (2 : ℝ) =
        4 * ((c₁ ^ 2 * y 0 ^ 2 * Real.sin (y 2) ^ 2 + c₂ ^ 2 * y 1 ^ 2 * Real.cos (y 2) ^ 2) -
          2 * c₁ * c₂ * y 0 * y 1 * Real.sin (y 2) * Real.cos (y 2)) := by
      rw [Real.rpow_two, sq_abs]; ring
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at *
    rw [hnum, hnorm, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0), sub_div]
  have hcross_zero : (∫ y in cubePi, cross y) = 0 := by
    refine integral_cubePi_odd_zero (diagQuadratic_cross_integrableOn c₁ c₂ c₃) fun y₀ y₁ y₂ ↦ ?_
    simp only [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.isValue]; ring
  rw [hcongr, integral_sub (diagQuadratic_main_integrableOn c₁ c₂ c₃)
    (diagQuadratic_cross_integrableOn c₁ c₂ c₃), hcross_zero, sub_zero]

end DiagQuadraticFormula

section Monotonicity

private lemma diag_c₃_num_lb {c₁ c₂ y₀ y₁ y₂ : ℝ}
    (h0 : 1 / 2 ≤ y₀) (h1 : 1 / 2 ≤ y₁) :
    min (c₁ ^ 2) (c₂ ^ 2) / 4 ≤
      c₁ ^ 2 * y₀ ^ 2 * Real.sin y₂ ^ 2 + c₂ ^ 2 * y₁ ^ 2 * Real.cos y₂ ^ 2 := by
  have h0sq : (1 / 4 : ℝ) ≤ y₀ ^ 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num]
    exact sq_le_sq' (by linarith) h0
  have h1sq : (1 / 4 : ℝ) ≤ y₁ ^ 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num]
    exact sq_le_sq' (by linarith) h1
  have h1' : min (c₁ ^ 2) (c₂ ^ 2) / 4 ≤ c₁ ^ 2 * y₀ ^ 2 :=
    calc min (c₁ ^ 2) (c₂ ^ 2) / 4 ≤ c₁ ^ 2 / 4 :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      _ = c₁ ^ 2 * (1 / 4) := by ring
      _ ≤ c₁ ^ 2 * y₀ ^ 2 := mul_le_mul_of_nonneg_left h0sq (sq_nonneg c₁)
  have h2' : min (c₁ ^ 2) (c₂ ^ 2) / 4 ≤ c₂ ^ 2 * y₁ ^ 2 :=
    calc min (c₁ ^ 2) (c₂ ^ 2) / 4 ≤ c₂ ^ 2 / 4 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      _ = c₂ ^ 2 * (1 / 4) := by ring
      _ ≤ c₂ ^ 2 * y₁ ^ 2 := mul_le_mul_of_nonneg_left h1sq (sq_nonneg c₂)
  calc min (c₁ ^ 2) (c₂ ^ 2) / 4
      = (min (c₁ ^ 2) (c₂ ^ 2) / 4) * Real.sin y₂ ^ 2 +
        (min (c₁ ^ 2) (c₂ ^ 2) / 4) * Real.cos y₂ ^ 2 := by
        rw [← mul_add, Real.sin_sq_add_cos_sq, mul_one]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right h1' (sq_nonneg _))
        (mul_le_mul_of_nonneg_right h2' (sq_nonneg _))

private lemma diag_c₃_den_ub {c₁ c₂ c₃ c₃' y₀ y₁ y₂ : ℝ}
    (hc₃ : 0 < c₃) (hlt : c₃ < c₃')
    (h0 : 1 / 2 ≤ y₀ ∧ y₀ ≤ 1) (h1 : 1 / 2 ≤ y₁ ∧ y₁ ≤ 1) (h2 : 1 / 2 ≤ y₂ ∧ y₂ ≤ 1) :
    (c₁ ^ 2 * y₀ ^ 2 + c₂ ^ 2 * y₁ ^ 2 + c₃ ^ 2 * y₂ ^ 2) *
      (c₁ ^ 2 * y₀ ^ 2 + c₂ ^ 2 * y₁ ^ 2 + c₃' ^ 2 * y₂ ^ 2) ≤ (c₁ ^ 2 + c₂ ^ 2 + c₃' ^ 2) ^ 2 := by
  have h0sq : y₀ ^ 2 ≤ 1 := by rw [← one_pow 2]; exact sq_le_sq' (by linarith) h0.2
  have h1sq : y₁ ^ 2 ≤ 1 := by rw [← one_pow 2]; exact sq_le_sq' (by linarith) h1.2
  have h2sq : y₂ ^ 2 ≤ 1 := by rw [← one_pow 2]; exact sq_le_sq' (by linarith) h2.2
  have hD'_ub : c₁ ^ 2 * y₀ ^ 2 + c₂ ^ 2 * y₁ ^ 2 + c₃' ^ 2 * y₂ ^ 2 ≤
      c₁ ^ 2 + c₂ ^ 2 + c₃' ^ 2 :=
    add_le_add (add_le_add (mul_le_of_le_one_right (sq_nonneg c₁) h0sq)
      (mul_le_of_le_one_right (sq_nonneg c₂) h1sq))
      (mul_le_of_le_one_right (sq_nonneg c₃') h2sq)
  have hc₃_le : c₃ ^ 2 ≤ c₃' ^ 2 := sq_le_sq' (by linarith) hlt.le
  have hD_ub : c₁ ^ 2 * y₀ ^ 2 + c₂ ^ 2 * y₁ ^ 2 + c₃ ^ 2 * y₂ ^ 2 ≤
      c₁ ^ 2 + c₂ ^ 2 + c₃' ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hc₃_le (sq_nonneg y₂)]
  rw [pow_two (c₁ ^ 2 + c₂ ^ 2 + c₃' ^ 2)]
  exact mul_le_mul hD_ub hD'_ub (by positivity) (by positivity)

private lemma diag_c₃_diff_lb {c₁ c₂ c₃ c₃' y₀ y₁ y₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hlt : c₃ < c₃')
    (h0 : 1 / 2 ≤ y₀ ∧ y₀ ≤ 1) (h1 : 1 / 2 ≤ y₁ ∧ y₁ ≤ 1) (h2 : 1 / 2 ≤ y₂ ∧ y₂ ≤ 1) :
    (min (c₁ ^ 2) (c₂ ^ 2) / 4) * ((c₃' ^ 2 - c₃ ^ 2) / 4) / (c₁ ^ 2 + c₂ ^ 2 + c₃' ^ 2) ^ 2 ≤
      (c₁ ^ 2 * y₀ ^ 2 * Real.sin y₂ ^ 2 + c₂ ^ 2 * y₁ ^ 2 * Real.cos y₂ ^ 2) /
        (c₁ ^ 2 * y₀ ^ 2 + c₂ ^ 2 * y₁ ^ 2 + c₃ ^ 2 * y₂ ^ 2) -
      (c₁ ^ 2 * y₀ ^ 2 * Real.sin y₂ ^ 2 + c₂ ^ 2 * y₁ ^ 2 * Real.cos y₂ ^ 2) /
        (c₁ ^ 2 * y₀ ^ 2 + c₂ ^ 2 * y₁ ^ 2 + c₃' ^ 2 * y₂ ^ 2) := by
  have hy0p : 0 < y₀ := by linarith
  have hD_pos : 0 < c₁ ^ 2 * y₀ ^ 2 + c₂ ^ 2 * y₁ ^ 2 + c₃ ^ 2 * y₂ ^ 2 := by
    have := mul_pos (sq_pos_of_pos hc₁) (sq_pos_of_pos hy0p)
    linarith [mul_nonneg (sq_nonneg c₂) (sq_nonneg y₁), mul_nonneg (sq_nonneg c₃) (sq_nonneg y₂)]
  have hD'_pos : 0 < c₁ ^ 2 * y₀ ^ 2 + c₂ ^ 2 * y₁ ^ 2 + c₃' ^ 2 * y₂ ^ 2 := by
    have := mul_pos (sq_pos_of_pos hc₁) (sq_pos_of_pos hy0p)
    linarith [mul_nonneg (sq_nonneg c₂) (sq_nonneg y₁),
      mul_nonneg (sq_nonneg c₃') (sq_nonneg y₂)]
  rw [div_sub_div _ _ hD_pos.ne' hD'_pos.ne']
  have hnum_eq :
      (c₁ ^ 2 * y₀ ^ 2 * Real.sin y₂ ^ 2 + c₂ ^ 2 * y₁ ^ 2 * Real.cos y₂ ^ 2) *
          (c₁ ^ 2 * y₀ ^ 2 + c₂ ^ 2 * y₁ ^ 2 + c₃' ^ 2 * y₂ ^ 2) -
        (c₁ ^ 2 * y₀ ^ 2 + c₂ ^ 2 * y₁ ^ 2 + c₃ ^ 2 * y₂ ^ 2) *
          (c₁ ^ 2 * y₀ ^ 2 * Real.sin y₂ ^ 2 + c₂ ^ 2 * y₁ ^ 2 * Real.cos y₂ ^ 2) =
        (c₁ ^ 2 * y₀ ^ 2 * Real.sin y₂ ^ 2 + c₂ ^ 2 * y₁ ^ 2 * Real.cos y₂ ^ 2) *
          ((c₃' ^ 2 - c₃ ^ 2) * y₂ ^ 2) := by ring
  rw [hnum_eq]
  have hN_lb := diag_c₃_num_lb (c₁ := c₁) (c₂ := c₂) (y₂ := y₂) h0.1 h1.1
  have hprod_ub := diag_c₃_den_ub (c₁ := c₁) (c₂ := c₂) hc₃ hlt h0 h1 h2
  have hc3_sq : 0 ≤ c₃' ^ 2 - c₃ ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) hlt.le)
  have h2sq : (1 / 4 : ℝ) ≤ y₂ ^ 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num]
    exact sq_le_sq' (by linarith) h2.1
  have hdiff_lb : (c₃' ^ 2 - c₃ ^ 2) / 4 ≤ (c₃' ^ 2 - c₃ ^ 2) * y₂ ^ 2 :=
    calc (c₃' ^ 2 - c₃ ^ 2) / 4 = (c₃' ^ 2 - c₃ ^ 2) * (1 / 4) := by ring
      _ ≤ (c₃' ^ 2 - c₃ ^ 2) * y₂ ^ 2 := mul_le_mul_of_nonneg_left h2sq hc3_sq
  have hmin_nn : 0 ≤ min (c₁ ^ 2) (c₂ ^ 2) / 4 := by
    have := lt_min (sq_pos_of_pos hc₁) (sq_pos_of_pos hc₂); positivity
  have hdiff_nn : 0 ≤ (c₃' ^ 2 - c₃ ^ 2) / 4 := div_nonneg hc3_sq (by norm_num)
  have hstep1 : (min (c₁ ^ 2) (c₂ ^ 2) / 4) * ((c₃' ^ 2 - c₃ ^ 2) / 4) /
      ((c₁ ^ 2 * y₀ ^ 2 + c₂ ^ 2 * y₁ ^ 2 + c₃ ^ 2 * y₂ ^ 2) *
        (c₁ ^ 2 * y₀ ^ 2 + c₂ ^ 2 * y₁ ^ 2 + c₃' ^ 2 * y₂ ^ 2)) ≤
      (c₁ ^ 2 * y₀ ^ 2 * Real.sin y₂ ^ 2 + c₂ ^ 2 * y₁ ^ 2 * Real.cos y₂ ^ 2) *
        ((c₃' ^ 2 - c₃ ^ 2) * y₂ ^ 2) /
      ((c₁ ^ 2 * y₀ ^ 2 + c₂ ^ 2 * y₁ ^ 2 + c₃ ^ 2 * y₂ ^ 2) *
        (c₁ ^ 2 * y₀ ^ 2 + c₂ ^ 2 * y₁ ^ 2 + c₃' ^ 2 * y₂ ^ 2)) :=
    div_le_div_of_nonneg_right (mul_le_mul hN_lb hdiff_lb hdiff_nn (le_trans hmin_nn hN_lb))
      (mul_pos hD_pos hD'_pos).le
  have hstep2 : (min (c₁ ^ 2) (c₂ ^ 2) / 4) * ((c₃' ^ 2 - c₃ ^ 2) / 4) /
      (c₁ ^ 2 + c₂ ^ 2 + c₃' ^ 2) ^ 2 ≤
      (min (c₁ ^ 2) (c₂ ^ 2) / 4) * ((c₃' ^ 2 - c₃ ^ 2) / 4) /
      ((c₁ ^ 2 * y₀ ^ 2 + c₂ ^ 2 * y₁ ^ 2 + c₃ ^ 2 * y₂ ^ 2) *
        (c₁ ^ 2 * y₀ ^ 2 + c₂ ^ 2 * y₁ ^ 2 + c₃' ^ 2 * y₂ ^ 2)) :=
    div_le_div_of_nonneg_left (mul_nonneg hmin_nn hdiff_nn) (mul_pos hD_pos hD'_pos) hprod_ub
  exact le_trans hstep2 hstep1

/-- $J_{[-1,1]^3}[c_1 x_1^2 + c_2 x_2^2 + c_3 x_3^2]$ is strictly decreasing in $c_3 > 0$. -/
theorem strictAnti_admissibilityMeasure_diagQuadratic_c₃
    {c₁ c₂ c₃ c₃' : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hlt : c₃ < c₃') :
    admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential c₁ c₂ c₃') <
      admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential c₁ c₂ c₃) := by
  rw [admissibilityMeasure_unitCube_diagQuadratic, admissibilityMeasure_unitCube_diagQuadratic]
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  let f : (Fin 3 → ℝ) → ℝ := fun y ↦
    (c₁ ^ 2 * y 0 ^ 2 * Real.sin (y 2) ^ 2 + c₂ ^ 2 * y 1 ^ 2 * Real.cos (y 2) ^ 2) /
      (c₁ ^ 2 * y 0 ^ 2 + c₂ ^ 2 * y 1 ^ 2 + c₃ ^ 2 * y 2 ^ 2)
  let f' : (Fin 3 → ℝ) → ℝ := fun y ↦
    (c₁ ^ 2 * y 0 ^ 2 * Real.sin (y 2) ^ 2 + c₂ ^ 2 * y 1 ^ 2 * Real.cos (y 2) ^ 2) /
      (c₁ ^ 2 * y 0 ^ 2 + c₂ ^ 2 * y 1 ^ 2 + c₃' ^ 2 * y 2 ^ 2)
  let B : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (1 / 2 : ℝ) 1
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hB_sub : B ⊆ cubePi := fun y hy ↦ (mem_cubePi_iff y).mpr fun i ↦
    ⟨by linarith [(hy i (Set.mem_univ _)).1], (hy i (Set.mem_univ _)).2⟩
  have hB_vol : volume B = ENNReal.ofReal (1 / 8) := by
    rw [show B = Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (1 / 2 : ℝ) 1 from rfl,
      MeasureTheory.volume_pi_pi]
    simp only [Fin.prod_univ_three, Real.volume_Icc]; norm_num [← ENNReal.ofReal_mul]
  let δ : ℝ :=
    (min (c₁ ^ 2) (c₂ ^ 2) / 4) * ((c₃' ^ 2 - c₃ ^ 2) / 4) / (c₁ ^ 2 + c₂ ^ 2 + c₃' ^ 2) ^ 2
  have hc3_sq : 0 < c₃' ^ 2 - c₃ ^ 2 := by nlinarith
  have hδ_pos : 0 < δ := by
    have := lt_min (sq_pos_of_pos hc₁) (sq_pos_of_pos hc₂); positivity
  have hmono : ∀ y ∈ cubePi, B.indicator (fun _ ↦ δ) y ≤ f y - f' y := fun y _ ↦ by
    have hle : f' y ≤ f y := by
      dsimp only [f, f']
      by_cases hden : c₁ ^ 2 * y 0 ^ 2 + c₂ ^ 2 * y 1 ^ 2 + c₃ ^ 2 * y 2 ^ 2 = 0
      · have hy0 : y 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
          nlinarith [sq_nonneg (c₂ * y 1), sq_nonneg (c₃ * y 2)])).resolve_left
            (sq_pos_of_pos hc₁).ne')
        have hy1 : y 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
          nlinarith [sq_nonneg (c₁ * y 0), sq_nonneg (c₃ * y 2)])).resolve_left
            (sq_pos_of_pos hc₂).ne')
        simp [hy0, hy1]
      · exact div_le_div_of_nonneg_left (by positivity)
          (lt_of_le_of_ne (by positivity) (Ne.symm hden)) (by nlinarith [sq_nonneg (y 2)])
    by_cases hyB : y ∈ B
    · rw [Set.indicator_of_mem hyB]; dsimp only [δ, f, f']
      exact diag_c₃_diff_lb hc₁ hc₂ hc₃ hlt (hyB 0 (Set.mem_univ _))
        (hyB 1 (Set.mem_univ _)) (hyB 2 (Set.mem_univ _))
    · rw [Set.indicator_of_notMem hyB]; linarith
  have hintB : IntegrableOn (fun _ : Fin 3 → ℝ ↦ δ) B :=
    integrableOn_const (by rw [hB_vol]; exact ENNReal.ofReal_ne_top)
  have hint_ind : IntegrableOn (B.indicator (fun _ ↦ δ)) cubePi volume :=
    ((MeasureTheory.integrable_indicator_iff (μ := volume) hB_meas).mpr hintB).integrableOn
  have hmono_int := setIntegral_mono_on hint_ind
    ((diagQuadratic_main_integrableOn c₁ c₂ c₃).sub (diagQuadratic_main_integrableOn c₁ c₂ c₃'))
    measurableSet_cubePi hmono
  have hind_val : (∫ y in cubePi, B.indicator (fun _ ↦ δ) y) = δ * (1 / 8) := by
    rw [MeasureTheory.setIntegral_indicator (f := fun _ ↦ δ) (s := cubePi) (t := B) hB_meas,
      Set.inter_eq_right.mpr hB_sub]
    simp [Measure.real, hB_vol, mul_comm]
  have hsub := integral_sub (diagQuadratic_main_integrableOn c₁ c₂ c₃)
    (diagQuadratic_main_integrableOn c₁ c₂ c₃')
  change (∫ y in cubePi, B.indicator (fun _ ↦ δ) y) ≤ ∫ y in cubePi, (f y - f' y) at hmono_int
  change (∫ y in cubePi, (f y - f' y)) = (∫ y in cubePi, f y) - ∫ y in cubePi, f' y at hsub
  linarith [mul_pos hδ_pos (by norm_num : (0 : ℝ) < 1 / 8)]

private lemma cos_two_mul_pair_lb {a b c s : ℝ} (ha : 0 < a) (hb : a ≤ b)
    (hs : s ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    (3 / 8 : ℝ) / ((a + c ^ 2) * (b + c ^ 2)) ≤
      Real.cos (2 * s) / ((a + c ^ 2 * s ^ 2) * (b + c ^ 2 * s ^ 2)) +
        Real.cos (2 * (s + 3 / 4)) /
          ((a + c ^ 2 * (s + 3 / 4) ^ 2) * (b + c ^ 2 * (s + 3 / 4) ^ 2)) := by
  have hden_s : 0 < (a + c ^ 2 * s ^ 2) * (b + c ^ 2 * s ^ 2) :=
    mul_pos (by positivity) (by linarith [show 0 ≤ c ^ 2 * s ^ 2 by positivity])
  have hs2 : s ^ 2 ≤ (s + 3 / 4) ^ 2 := by nlinarith [hs.1]
  have hs1 : (s + 3 / 4) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  have hden_le : (a + c ^ 2 * s ^ 2) * (b + c ^ 2 * s ^ 2) ≤
      (a + c ^ 2 * (s + 3 / 4) ^ 2) * (b + c ^ 2 * (s + 3 / 4) ^ 2) :=
    mul_le_mul (by nlinarith [sq_nonneg c]) (by nlinarith [sq_nonneg c])
      (by nlinarith [sq_nonneg c]) (by nlinarith [sq_nonneg c])
  have hden_ub : (a + c ^ 2 * (s + 3 / 4) ^ 2) * (b + c ^ 2 * (s + 3 / 4) ^ 2) ≤
      (a + c ^ 2) * (b + c ^ 2) :=
    mul_le_mul (by nlinarith [sq_nonneg c]) (by nlinarith [sq_nonneg c])
      (by nlinarith [sq_nonneg c]) (by nlinarith [sq_nonneg c])
  have hcs : (7 / 8 : ℝ) ≤ Real.cos (2 * s) := by
    have hsin : Real.sin s ^ 2 ≤ s ^ 2 :=
      sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using Real.abs_sin_le_abs (x := s))
    have hcos_eq : Real.cos (2 * s) = 1 - 2 * Real.sin s ^ 2 := by
      rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq s]
    nlinarith [hs.1, hs.2]
  have hcos2 : -(1 / 2 : ℝ) < Real.cos 2 := by
    have hcos1 : (1 / 2 : ℝ) < Real.cos 1 := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_gt_three])
    rw [show (2 : ℝ) = 2 * 1 by norm_num, Real.cos_two_mul]; nlinarith
  have hcr : -(1 / 2 : ℝ) ≤ Real.cos (2 * (s + 3 / 4)) :=
    le_trans hcos2.le (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hs.1])
      (by linarith [Real.pi_gt_three]) (by linarith [hs.2]))
  have h1 := div_le_div_of_nonneg_right hcs hden_s.le
  have h2 : -(1 / 2 : ℝ) / ((a + c ^ 2 * s ^ 2) * (b + c ^ 2 * s ^ 2)) ≤
      Real.cos (2 * (s + 3 / 4)) /
        ((a + c ^ 2 * (s + 3 / 4) ^ 2) * (b + c ^ 2 * (s + 3 / 4) ^ 2)) := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hcr (le_trans hden_s.le hden_le))
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by norm_num) hden_s hden_le
  have hcomb : (3 / 8 : ℝ) / ((a + c ^ 2) * (b + c ^ 2)) ≤
      (7 / 8 : ℝ) / ((a + c ^ 2 * s ^ 2) * (b + c ^ 2 * s ^ 2)) +
        -(1 / 2 : ℝ) / ((a + c ^ 2 * s ^ 2) * (b + c ^ 2 * s ^ 2)) := by
    rw [← add_div, show (7 / 8 : ℝ) + -(1 / 2 : ℝ) = 3 / 8 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) hden_s (le_trans hden_le hden_ub)
  linarith

/-- Positive lower bound for the cosine-weighted rational integral on `[-1, 1]`. -/
private lemma intervalIntegral_cos_two_mul_div_ge {a b c : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    (3 / 16 : ℝ) / ((a + c ^ 2) * (b + c ^ 2)) ≤
      ∫ t in (-1 : ℝ)..1, Real.cos (2 * t) / ((a + c ^ 2 * t ^ 2) * (b + c ^ 2 * t ^ 2)) := by
  let h : ℝ → ℝ := fun t ↦ Real.cos (2 * t) / ((a + c ^ 2 * t ^ 2) * (b + c ^ 2 * t ^ 2))
  have hcont : Continuous h :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).div (by fun_prop) fun t ↦
      (mul_pos (by positivity : 0 < a + c ^ 2 * t ^ 2)
        (by linarith [show 0 ≤ c ^ 2 * t ^ 2 by positivity])).ne'
  have hneg_eq : (fun t : ℝ ↦ h (-t)) = h := by
    ext t; dsimp only [h]; rw [mul_neg, Real.cos_neg, neg_sq]
  have heven : (∫ t in (-1 : ℝ)..0, h t) = ∫ t in (0 : ℝ)..1, h t := by
    have hcomp : (∫ t in (0 : ℝ)..1, h (-t)) = ∫ t in (-1 : ℝ)..(-0 : ℝ), h t :=
      intervalIntegral.integral_comp_neg h
    simp only [neg_zero, hneg_eq] at hcomp
    exact hcomp.symm
  have hsplit0 : (∫ t in (-1 : ℝ)..0, h t) + (∫ t in (0 : ℝ)..1, h t) =
      ∫ t in (-1 : ℝ)..1, h t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)
  have hsplit1 : (∫ t in (0 : ℝ)..(1 / 4 : ℝ), h t) + (∫ t in (1 / 4 : ℝ)..(3 / 4 : ℝ), h t) =
      ∫ t in (0 : ℝ)..(3 / 4 : ℝ), h t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / 4)) (hcont.intervalIntegrable (1 / 4) (3 / 4))
  have hsplit2 : (∫ t in (0 : ℝ)..(3 / 4 : ℝ), h t) + (∫ t in (3 / 4 : ℝ)..1, h t) =
      ∫ t in (0 : ℝ)..1, h t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (3 / 4)) (hcont.intervalIntegrable (3 / 4) 1)
  have hmid : 0 ≤ ∫ t in (1 / 4 : ℝ)..(3 / 4), h t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ div_nonneg
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos],
        by linarith [ht.2, Real.pi_gt_three]⟩)
      (mul_pos (by positivity) (by linarith [show 0 ≤ c ^ 2 * t ^ 2 by positivity])).le
  have hshift : (∫ t in (3 / 4 : ℝ)..1, h t) = ∫ s in (0 : ℝ)..(1 / 4), h (s + 3 / 4) := by
    have hs : (∫ s in (0 : ℝ)..(1 / 4), h (s + 3 / 4)) =
        ∫ t in (0 + 3 / 4 : ℝ)..(1 / 4 + 3 / 4), h t :=
      intervalIntegral.integral_comp_add_right h (3 / 4 : ℝ)
    rw [show (0 + 3 / 4 : ℝ) = 3 / 4 by norm_num,
      show (1 / 4 + 3 / 4 : ℝ) = 1 by norm_num] at hs
    exact hs.symm
  have hpair : (3 / 32 : ℝ) / ((a + c ^ 2) * (b + c ^ 2)) ≤
      ∫ s in (0 : ℝ)..(1 / 4), (h s + h (s + 3 / 4)) := by
    have hconst : (3 / 32 : ℝ) / ((a + c ^ 2) * (b + c ^ 2)) =
        ∫ _ in (0 : ℝ)..(1 / 4), (3 / 8 : ℝ) / ((a + c ^ 2) * (b + c ^ 2)) := by simp; ring
    rw [hconst]
    exact intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      ((hcont.intervalIntegrable 0 (1 / 4)).add
        ((hcont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 (1 / 4)))
      fun s hs ↦ cos_two_mul_pair_lb ha hb hs
  have hadd : (∫ s in (0 : ℝ)..(1 / 4), h s) + (∫ s in (0 : ℝ)..(1 / 4), h (s + 3 / 4)) =
      ∫ s in (0 : ℝ)..(1 / 4), (h s + h (s + 3 / 4)) :=
    (intervalIntegral.integral_add (hcont.intervalIntegrable 0 (1 / 4))
      ((hcont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 (1 / 4))).symm
  have h2x : (3 / 16 : ℝ) / ((a + c ^ 2) * (b + c ^ 2)) =
      2 * ((3 / 32 : ℝ) / ((a + c ^ 2) * (b + c ^ 2))) := by ring
  change (3 / 16 : ℝ) / ((a + c ^ 2) * (b + c ^ 2)) ≤ ∫ t in (-1 : ℝ)..1, h t
  linarith [h2x]

/-- $J_{[-1,1]^3}[c_1 x_1^2 + c_2 x_2^2 + c_3 x_3^2]$ is strictly increasing in $c_2 > 0$. -/
theorem strictMono_admissibilityMeasure_diagQuadratic_c₂
    {c₁ c₂ c₂' c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hlt : c₂ < c₂') (hc₃ : 0 < c₃) :
    admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential c₁ c₂ c₃) <
      admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential c₁ c₂' c₃) := by
  rw [admissibilityMeasure_unitCube_diagQuadratic, admissibilityMeasure_unitCube_diagQuadratic]
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  let D : ℝ → (Fin 3 → ℝ) → ℝ := fun c y ↦ c₁ ^ 2 * y 0 ^ 2 + c ^ 2 * y 1 ^ 2 + c₃ ^ 2 * y 2 ^ 2
  let f : (Fin 3 → ℝ) → ℝ := fun y ↦
    (c₁ ^ 2 * y 0 ^ 2 * Real.sin (y 2) ^ 2 + c₂ ^ 2 * y 1 ^ 2 * Real.cos (y 2) ^ 2) / D c₂ y
  let f' : (Fin 3 → ℝ) → ℝ := fun y ↦
    (c₁ ^ 2 * y 0 ^ 2 * Real.sin (y 2) ^ 2 + c₂' ^ 2 * y 1 ^ 2 * Real.cos (y 2) ^ 2) / D c₂' y
  let g : (Fin 3 → ℝ) → ℝ := fun y ↦
    (c₂' ^ 2 - c₂ ^ 2) * c₁ ^ 2 * y 0 ^ 2 * y 1 ^ 2 * Real.cos (2 * y 2) / (D c₂ y * D c₂' y)
  have hc2_sq : 0 < c₂' ^ 2 - c₂ ^ 2 := by nlinarith
  have hg_int : IntegrableOn g cubePi := by
    refine integrableOn_cubePi_of_bound (by fun_prop) 1 fun y _ ↦ ?_
    have hD_nn : 0 ≤ D c₂ y := by dsimp only [D]; positivity
    have hD'_nn : 0 ≤ D c₂' y := by dsimp only [D]; positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (mul_nonneg hD_nn hD'_nn)]
    by_cases hprod : D c₂ y * D c₂' y = 0
    · simp [hprod]
    · rw [div_le_one (lt_of_le_of_ne (mul_nonneg hD_nn hD'_nn) (Ne.symm hprod))]
      have h1 : c₁ ^ 2 * y 0 ^ 2 ≤ D c₂ y := by
        dsimp only [D]; linarith [sq_nonneg (c₂ * y 1), sq_nonneg (c₃ * y 2)]
      have h2 : (c₂' ^ 2 - c₂ ^ 2) * y 1 ^ 2 ≤ D c₂' y := by
        dsimp only [D]; nlinarith [sq_nonneg (c₁ * y 0), sq_nonneg (c₃ * y 2), sq_nonneg (y 1)]
      have habs : |(c₂' ^ 2 - c₂ ^ 2) * c₁ ^ 2 * y 0 ^ 2 * y 1 ^ 2 * Real.cos (2 * y 2)| =
          (c₁ ^ 2 * y 0 ^ 2) * ((c₂' ^ 2 - c₂ ^ 2) * y 1 ^ 2) * |Real.cos (2 * y 2)| := by
        rw [show (c₂' ^ 2 - c₂ ^ 2) * c₁ ^ 2 * y 0 ^ 2 * y 1 ^ 2 * Real.cos (2 * y 2) =
            (c₁ ^ 2 * y 0 ^ 2) * ((c₂' ^ 2 - c₂ ^ 2) * y 1 ^ 2) * Real.cos (2 * y 2) by ring,
          abs_mul, abs_of_nonneg (by positivity)]
      rw [habs]
      calc (c₁ ^ 2 * y 0 ^ 2) * ((c₂' ^ 2 - c₂ ^ 2) * y 1 ^ 2) * |Real.cos (2 * y 2)|
          ≤ (c₁ ^ 2 * y 0 ^ 2) * ((c₂' ^ 2 - c₂ ^ 2) * y 1 ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ ≤ D c₂ y * D c₂' y := by rw [mul_one]; exact mul_le_mul h1 h2 (by positivity) hD_nn
  have hle_g : ∀ y ∈ cubePi, g y ≤ f' y - f y := fun y _ ↦ by
    by_cases hy1 : y 1 = 0
    · simp [g, f, f', D, hy1]
    · have hc2p : 0 < c₂' := by linarith
      have hD_pos : 0 < D c₂ y := by
        dsimp only [D]
        have h1 : 0 < c₂ ^ 2 * y 1 ^ 2 := mul_pos (sq_pos_of_pos hc₂) (sq_pos_of_ne_zero hy1)
        positivity
      have hD'_pos : 0 < D c₂' y := by
        dsimp only [D]
        have h1 : 0 < c₂' ^ 2 * y 1 ^ 2 := mul_pos (sq_pos_of_pos hc2p) (sq_pos_of_ne_zero hy1)
        positivity
      have heq : f' y - f y =
          (c₂' ^ 2 - c₂ ^ 2) * y 1 ^ 2 *
            (c₁ ^ 2 * y 0 ^ 2 * Real.cos (2 * y 2) + c₃ ^ 2 * y 2 ^ 2 * Real.cos (y 2) ^ 2) /
            (D c₂ y * D c₂' y) := by
        dsimp only [f, f', D] at hD_pos hD'_pos ⊢
        rw [div_sub_div _ _ hD'_pos.ne' hD_pos.ne']
        have hcos2 : Real.cos (2 * y 2) = Real.cos (y 2) ^ 2 - Real.sin (y 2) ^ 2 := by
          rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq (y 2)]
        rw [hcos2]; ring
      rw [heq]; dsimp only [g]
      have hrem : 0 ≤ (c₂' ^ 2 - c₂ ^ 2) * y 1 ^ 2 *
          (c₃ ^ 2 * y 2 ^ 2 * Real.cos (y 2) ^ 2) / (D c₂ y * D c₂' y) := by positivity
      linarith [show (c₂' ^ 2 - c₂ ^ 2) * y 1 ^ 2 * (c₁ ^ 2 * y 0 ^ 2 * Real.cos (2 * y 2) +
            c₃ ^ 2 * y 2 ^ 2 * Real.cos (y 2) ^ 2) / (D c₂ y * D c₂' y) =
          (c₂' ^ 2 - c₂ ^ 2) * c₁ ^ 2 * y 0 ^ 2 * y 1 ^ 2 * Real.cos (2 * y 2) /
            (D c₂ y * D c₂' y) +
          (c₂' ^ 2 - c₂ ^ 2) * y 1 ^ 2 * (c₃ ^ 2 * y 2 ^ 2 * Real.cos (y 2) ^ 2) /
            (D c₂ y * D c₂' y) by ring]
  have hint_g : 0 < ∫ y in cubePi, g y := by
    rw [integral_cubePi_inner_y₂ hg_int]
    let I := Set.Icc (-1 : ℝ) 1
    let Q : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (1 / 2 : ℝ) 1
    let δ : ℝ := (c₂' ^ 2 - c₂ ^ 2) * c₁ ^ 2 * (1 / 4) * (1 / 4) *
      ((3 / 16 : ℝ) / ((c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2) * (c₁ ^ 2 + c₂' ^ 2 + c₃ ^ 2)))
    have hδ_pos : 0 < δ := by positivity
    have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
    have hQ_sub : Q ⊆ I ×ˢ I := fun q hq ↦
      ⟨⟨by linarith [hq.1.1], hq.1.2⟩, ⟨by linarith [hq.2.1], hq.2.2⟩⟩
    have hQ_vol : volume Q = ENNReal.ofReal (1 / 4) := by
      rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ, MeasureTheory.Measure.prod_prod,
        Real.volume_Icc]
      norm_num [← ENNReal.ofReal_mul]
    have hq_lb : ∀ q ∈ I ×ˢ I,
        Q.indicator (fun _ ↦ δ) q ≤ ∫ y₂ in (-1 : ℝ)..1, g ![q.2, q.1, y₂] := fun q _ ↦ by
      by_cases h0 : q.2 = 0 ∨ q.1 = 0
      · have hzero : (fun y₂ : ℝ ↦ g ![q.2, q.1, y₂]) = 0 := by
          ext y₂; rcases h0 with h | h <;> simp [g, h]
        rw [hzero]
        change Q.indicator (fun _ ↦ δ) q ≤ ∫ _ in (-1 : ℝ)..1, (0 : ℝ)
        rw [intervalIntegral.integral_zero]
        by_cases hqQ : q ∈ Q
        · rcases h0 with h | h <;> linarith [hqQ.1.1, hqQ.2.1]
        · rw [Set.indicator_of_notMem hqQ]
      · push Not at h0
        let a := c₁ ^ 2 * q.2 ^ 2 + c₂ ^ 2 * q.1 ^ 2
        let b := c₁ ^ 2 * q.2 ^ 2 + c₂' ^ 2 * q.1 ^ 2
        have ha_pos : 0 < a := by
          dsimp only [a]
          have hq2_pos : 0 < c₁ ^ 2 * q.2 ^ 2 :=
            mul_pos (sq_pos_of_pos hc₁) (sq_pos_of_ne_zero h0.1)
          positivity
        have hab_le : a ≤ b := by
          dsimp only [a, b]
          linarith [mul_le_mul_of_nonneg_right (by nlinarith : c₂ ^ 2 ≤ c₂' ^ 2) (sq_nonneg (q.1))]
        have h1d := intervalIntegral_cos_two_mul_div_ge (c := c₃) ha_pos hab_le
        have hscale : (∫ y₂ in (-1 : ℝ)..1, g ![q.2, q.1, y₂]) =
            ((c₂' ^ 2 - c₂ ^ 2) * c₁ ^ 2 * q.2 ^ 2 * q.1 ^ 2) * ∫ t in (-1 : ℝ)..1,
              Real.cos (2 * t) / ((a + c₃ ^ 2 * t ^ 2) * (b + c₃ ^ 2 * t ^ 2)) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          have h0' : (![q.2, q.1, t] : Fin 3 → ℝ) 0 = q.2 := rfl
          have h1' : (![q.2, q.1, t] : Fin 3 → ℝ) 1 = q.1 := rfl
          have h2' : (![q.2, q.1, t] : Fin 3 → ℝ) 2 = t := rfl
          dsimp only [g, D, a, b]; rw [h0', h1', h2']; ring
        by_cases hqQ : q ∈ Q
        · rw [Set.indicator_of_mem hqQ, hscale]
          have hq1 : 1 / 4 ≤ q.1 ^ 2 ∧ q.1 ^ 2 ≤ 1 :=
            ⟨by nlinarith [hqQ.1.1], by nlinarith [hqQ.1.1, hqQ.1.2]⟩
          have hq2 : 1 / 4 ≤ q.2 ^ 2 ∧ q.2 ^ 2 ≤ 1 :=
            ⟨by nlinarith [hqQ.2.1], by nlinarith [hqQ.2.1, hqQ.2.2]⟩
          have hden_ub : (a + c₃ ^ 2) * (b + c₃ ^ 2) ≤
              (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2) * (c₁ ^ 2 + c₂' ^ 2 + c₃ ^ 2) :=
            mul_le_mul (by dsimp only [a]; linarith [mul_le_of_le_one_right (sq_nonneg c₁) hq2.2,
              mul_le_of_le_one_right (sq_nonneg c₂) hq1.2])
              (by dsimp only [b]; linarith [mul_le_of_le_one_right (sq_nonneg c₁) hq2.2,
              mul_le_of_le_one_right (sq_nonneg c₂') hq1.2]) (by positivity) (by positivity)
          have hcoef : (c₂' ^ 2 - c₂ ^ 2) * c₁ ^ 2 * (1 / 4) * (1 / 4) ≤
              (c₂' ^ 2 - c₂ ^ 2) * c₁ ^ 2 * q.2 ^ 2 * q.1 ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left hq2.1
              (by positivity : 0 ≤ (c₂' ^ 2 - c₂ ^ 2) * c₁ ^ 2)
            exact (mul_le_mul_of_nonneg_right h1 (by norm_num)).trans
              (mul_le_mul_of_nonneg_left hq1.1 (by positivity))
          exact mul_le_mul hcoef (le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
            hden_ub) h1d) (by positivity) (by positivity)
        · rw [Set.indicator_of_notMem hqQ, hscale]
          exact mul_nonneg (by positivity) (le_trans (by positivity) h1d)
    have hintQ : IntegrableOn (fun _ : ℝ × ℝ ↦ δ) Q :=
      integrableOn_const (by rw [hQ_vol]; exact ENNReal.ofReal_ne_top)
    have hmono := setIntegral_mono_on ((MeasureTheory.integrable_indicator_iff (μ := volume)
      hQ_meas).mpr hintQ).integrableOn (integrableOn_cubePi_inner_y₂ hg_int)
      (measurableSet_Icc.prod measurableSet_Icc) hq_lb
    have hind : (∫ q in I ×ˢ I, Q.indicator (fun _ ↦ δ) q) = δ * (1 / 4) := by
      rw [MeasureTheory.setIntegral_indicator (f := fun _ ↦ δ) (s := I ×ˢ I) (t := Q) hQ_meas,
        Set.inter_eq_right.mpr hQ_sub]
      simp [Measure.real, hQ_vol, mul_comm]
    linarith [mul_pos hδ_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hmono_int := setIntegral_mono_on hg_int
    ((diagQuadratic_main_integrableOn c₁ c₂' c₃).sub (diagQuadratic_main_integrableOn c₁ c₂ c₃))
    measurableSet_cubePi hle_g
  have hsub := integral_sub (diagQuadratic_main_integrableOn c₁ c₂' c₃)
    (diagQuadratic_main_integrableOn c₁ c₂ c₃)
  change (∫ y in cubePi, g y) ≤ ∫ y in cubePi, (f' y - f y) at hmono_int
  change (∫ y in cubePi, (f' y - f y)) = (∫ y in cubePi, f' y) - ∫ y in cubePi, f y at hsub
  linarith

end Monotonicity

section IsotropicAndTable

private lemma integrableOn_cubePi_div_normSq {num : (Fin 3 → ℝ) → ℝ} (hmeas : Measurable num)
    (hle : ∀ y : Fin 3 → ℝ, 0 ≤ num y ∧ num y ≤ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) :
    IntegrableOn (fun y : Fin 3 → ℝ ↦ num y / (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) cubePi := by
  refine integrableOn_cubePi_of_bound (by fun_prop) 1 fun y _ ↦ ?_
  have hD_nn : 0 ≤ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by positivity
  rw [Real.norm_of_nonneg (div_nonneg (hle y).1 hD_nn)]
  by_cases hD : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 0
  · simp [hD]
  · exact (div_le_one (lt_of_le_of_ne hD_nn (Ne.symm hD))).mpr (hle y).2

/-- Exact value $J_{[-1,1]^3}[V_1] = 1/3$ for $V_1(x) = \|x\|^2$. -/
theorem admissibilityMeasure_unitCube_isotropic :
    admissibilityMeasure unitCube Set.univ 2 isotropicQuadraticPotential = 1 / 3 := by
  have hiso : isotropicQuadraticPotential = diagQuadraticPotential 1 1 1 := by ext x; simp
  rw [hiso, admissibilityMeasure_unitCube_diagQuadratic]
  let D : (Fin 3 → ℝ) → ℝ := fun y ↦ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2
  let term₀ : (Fin 3 → ℝ) → ℝ := fun y ↦ y 0 ^ 2 * Real.sin (y 2) ^ 2 / D y
  let term₁ : (Fin 3 → ℝ) → ℝ := fun y ↦ y 1 ^ 2 * Real.cos (y 2) ^ 2 / D y
  let term₀' : (Fin 3 → ℝ) → ℝ := fun y ↦ y 1 ^ 2 * Real.sin (y 2) ^ 2 / D y
  let g₀ : (Fin 3 → ℝ) → ℝ := fun y ↦ y 0 ^ 2 / D y
  let g₁ : (Fin 3 → ℝ) → ℝ := fun y ↦ y 1 ^ 2 / D y
  let g₂ : (Fin 3 → ℝ) → ℝ := fun y ↦ y 2 ^ 2 / D y
  have hterm₀_int : IntegrableOn term₀ cubePi :=
    integrableOn_cubePi_div_normSq (by fun_prop) fun y ↦
    ⟨by positivity, by
      linarith [mul_le_of_le_one_right (sq_nonneg (y 0)) (Real.sin_sq_le_one (y 2)),
        sq_nonneg (y 1), sq_nonneg (y 2)]⟩
  have hterm₁_int : IntegrableOn term₁ cubePi :=
    integrableOn_cubePi_div_normSq (by fun_prop) fun y ↦
    ⟨by positivity, by
      linarith [mul_le_of_le_one_right (sq_nonneg (y 1)) (Real.cos_sq_le_one (y 2)),
        sq_nonneg (y 0), sq_nonneg (y 2)]⟩
  have hterm₀'_int : IntegrableOn term₀' cubePi :=
    integrableOn_cubePi_div_normSq (by fun_prop) fun y ↦
    ⟨by positivity, by
      linarith [mul_le_of_le_one_right (sq_nonneg (y 1)) (Real.sin_sq_le_one (y 2)),
        sq_nonneg (y 0), sq_nonneg (y 2)]⟩
  have hg₀_int : IntegrableOn g₀ cubePi := integrableOn_cubePi_div_normSq (by fun_prop) fun y ↦
    ⟨sq_nonneg _, by linarith [sq_nonneg (y 1), sq_nonneg (y 2)]⟩
  have hg₁_int : IntegrableOn g₁ cubePi := integrableOn_cubePi_div_normSq (by fun_prop) fun y ↦
    ⟨sq_nonneg _, by linarith [sq_nonneg (y 0), sq_nonneg (y 2)]⟩
  have hg₂_int : IntegrableOn g₂ cubePi := integrableOn_cubePi_div_normSq (by fun_prop) fun y ↦
    ⟨sq_nonneg _, by linarith [sq_nonneg (y 0), sq_nonneg (y 1)]⟩
  have hterm₀_swap : (∫ y in cubePi, term₀ y) = ∫ y in cubePi, term₀' y := by
    refine Eq.trans ?_ (integral_cubePi_swap (Equiv.swap (0 : Fin 3) 1) term₀')
    refine setIntegral_congr_fun measurableSet_cubePi fun y _ ↦ ?_
    have h0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
    have h1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
    have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    dsimp only [term₀, term₀', D, Function.comp_apply]; rw [h0, h1, h2]; ring_nf
  have hsum_term : (∫ y in cubePi, (term₀ y + term₁ y)) = ∫ y in cubePi, g₁ y := by
    rw [integral_add hterm₀_int hterm₁_int, hterm₀_swap, ← integral_add hterm₀'_int hterm₁_int]
    refine setIntegral_congr_fun measurableSet_cubePi fun y _ ↦ ?_
    dsimp only [term₀', term₁, g₁]; rw [← add_div, ← mul_add, Real.sin_sq_add_cos_sq, mul_one]
  have hg01 : (∫ y in cubePi, g₀ y) = ∫ y in cubePi, g₁ y := by
    refine Eq.trans ?_ (integral_cubePi_swap (Equiv.swap (0 : Fin 3) 1) g₁)
    refine setIntegral_congr_fun measurableSet_cubePi fun y _ ↦ ?_
    have h0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
    have h1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
    have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    dsimp only [g₀, g₁, D, Function.comp_apply]; rw [h0, h1, h2]; ring_nf
  have hg12 : (∫ y in cubePi, g₁ y) = ∫ y in cubePi, g₂ y := by
    refine Eq.trans ?_ (integral_cubePi_swap (Equiv.swap (1 : Fin 3) 2) g₂)
    refine setIntegral_congr_fun measurableSet_cubePi fun y _ ↦ ?_
    have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
    have h2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
    dsimp only [g₁, g₂, D, Function.comp_apply]; rw [h0, h1, h2]; ring_nf
  have hsum_g : (∫ y in cubePi, g₀ y) + (∫ y in cubePi, g₁ y) + ∫ y in cubePi, g₂ y = 8 := by
    rw [(integral_add hg₀_int hg₁_int).symm]
    change (∫ y in cubePi, (g₀ + g₁) y) + ∫ y in cubePi, g₂ y = 8
    rw [(integral_add (hg₀_int.add hg₁_int) hg₂_int).symm]
    change (∫ y in cubePi, ((g₀ + g₁) + g₂) y) = 8
    have hae0 : ∀ᵐ y ∂(volume.restrict cubePi), y ≠ 0 := by
      rw [ae_iff]; exact measure_mono_null (fun y hy ↦ by simpa using hy) (measure_singleton 0)
    have hae : (fun y : Fin 3 → ℝ ↦ ((g₀ + g₁) + g₂) y) =ᵐ[volume.restrict cubePi]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [hae0] with y hy
      have hD_ne : D y ≠ 0 := by
        intro hD; apply hy; dsimp only [D] at hD
        have h0 : y 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)])
        have h1 : y 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (y 0), sq_nonneg (y 2)])
        have h2 : y 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)])
        ext i; fin_cases i <;> assumption
      change g₀ y + g₁ y + g₂ y = 1; dsimp only [g₀, g₁, g₂]
      rw [← add_div, ← add_div]; exact div_self hD_ne
    rw [integral_congr_ae hae]; simp [Measure.real, volume_cubePi]
  have hnum_eq :
      (∫ y in cubePi,
        ((1 : ℝ) ^ 2 * y 0 ^ 2 * Real.sin (y 2) ^ 2 +
          (1 : ℝ) ^ 2 * y 1 ^ 2 * Real.cos (y 2) ^ 2) /
          ((1 : ℝ) ^ 2 * y 0 ^ 2 + (1 : ℝ) ^ 2 * y 1 ^ 2 + (1 : ℝ) ^ 2 * y 2 ^ 2)) =
      ∫ y in cubePi, (term₀ y + term₁ y) := by
    refine setIntegral_congr_fun measurableSet_cubePi fun y _ ↦ ?_
    dsimp only [term₀, term₁, D]; rw [add_div]; ring
  rw [hnum_eq, hsum_term]; linarith [hsum_g, hg01, hg12]

/-- Comparative rows for diagonal quadratic potentials around $J_{[-1,1]^3}[V_1] = 1/3$. -/
theorem admissibilityMeasure_diagQuadratic_table :
    (admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 1 1 2) < 1 / 3) ∧
      (1 / 3 < admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 1 1 (1 / 2))) ∧
      (admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 1 (1 / 2) 1) < 1 / 3) ∧
      (1 / 3 < admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 1 2 1)) := by
  have hiso : admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential 1 1 1) = 1 / 3 := by
    rw [show diagQuadraticPotential 1 1 1 = isotropicQuadraticPotential from by ext x; simp]
    exact admissibilityMeasure_unitCube_isotropic
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hiso] using strictAnti_admissibilityMeasure_diagQuadratic_c₃
      (c₁ := 1) (c₂ := 1) (c₃ := 1) (c₃' := 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · simpa [hiso] using strictAnti_admissibilityMeasure_diagQuadratic_c₃
      (c₁ := 1) (c₂ := 1) (c₃ := 1 / 2) (c₃' := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · simpa [hiso] using strictMono_admissibilityMeasure_diagQuadratic_c₂
      (c₁ := 1) (c₂ := 1 / 2) (c₂' := 1) (c₃ := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · simpa [hiso] using strictMono_admissibilityMeasure_diagQuadratic_c₂
      (c₁ := 1) (c₂ := 1) (c₂' := 2) (c₃ := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

end IsotropicAndTable

section AnisotropicUpperBound

private lemma integral_abs_Icc_neg_one_one : (∫ x in (-1 : ℝ)..1, |x|) = 1 := by
  have hd2 : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x :=
    fun x _ ↦ by simpa [mul_comm] using (hasDerivAt_pow 2 x).div_const 2
  have hd1 : ∀ x ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-x) x :=
    fun x _ ↦ by convert ((hasDerivAt_pow 2 x).div_const 2).neg using 1; ring
  have h1 : (∫ x in (-1 : ℝ)..0, |x|) = 1 / 2 := by
    have heq : (∫ x in (-1 : ℝ)..0, |x|) = ∫ x in (-1 : ℝ)..0, (-x) :=
      intervalIntegral.integral_congr fun x hx ↦ abs_of_nonpos (by
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx; exact hx.2)
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
      ((continuous_neg).intervalIntegrable _ _)]
    norm_num
  have h2 : (∫ x in (0 : ℝ)..1, |x|) = 1 / 2 := by
    have heq : (∫ x in (0 : ℝ)..1, |x|) = ∫ x in (0 : ℝ)..1, x :=
      intervalIntegral.integral_congr fun x hx ↦ abs_of_nonneg (by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx; exact hx.1)
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
      (continuous_id.intervalIntegrable _ _)]
    norm_num
  have hadj : (∫ x in (-1 : ℝ)..0, |x|) + (∫ x in (0 : ℝ)..1, |x|) = ∫ x in (-1 : ℝ)..1, |x| :=
    intervalIntegral.integral_add_adjacent_intervals
      (continuous_abs.intervalIntegrable (-1) 0) (continuous_abs.intervalIntegrable 0 1)
  linarith

/-- Exact integral $\int_{-1}^1 x^2\,dx = 2/3$. -/
private lemma integral_sq_neg_one_one : (∫ x in (-1 : ℝ)..1, x ^ 2) = 2 / 3 := by
  have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x :=
    fun x _ ↦ by simpa [mul_comm] using (hasDerivAt_pow 3 x).div_const 3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_pow 2).intervalIntegrable _ _)]
  norm_num

/-- Exact integral of the indicator of $[-a, a]$ over $[-1, 1]$ for $0 \le a \le 1$. -/
private lemma integral_ind_symm {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∫ x in (-1 : ℝ)..1, (Set.Icc (-a) a).indicator (fun _ : ℝ ↦ (1 : ℝ)) x) = 2 * a := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.setIntegral_indicator (f := fun _ ↦ (1 : ℝ)) (s := Set.Icc (-1) 1)
      (t := Set.Icc (-a) a) measurableSet_Icc,
    Set.inter_eq_right.mpr (Set.Icc_subset_Icc (by linarith) ha1)]
  simp only [Measure.real, setIntegral_const, smul_eq_mul, mul_one, Real.volume_Icc,
    sub_neg_eq_add]
  rw [ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma anisotropic_integrand_le {α : ℝ} (hα : 2 ≤ α) {y : Fin 3 → ℝ} (hy : y ∈ cubePi) :
    (α ^ 2 * y 0 ^ 2 * Real.sin (y 2) ^ 2 + (1 / α) ^ 2 * y 1 ^ 2 * Real.cos (y 2) ^ 2) /
      (α ^ 2 * y 0 ^ 2 + (1 / α) ^ 2 * y 1 ^ 2 + α ^ 2 * y 2 ^ 2) ≤
      (1 / 2 : ℝ) * |y 0| * |y 2| +
        ((Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ ↦ 1) (y 0) * (1 - y 1 ^ 2) *
          (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ ↦ 1) (y 2) +
        (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ ↦ 1) (y 0) * ((3 / 4 : ℝ) * y 1 ^ 2) *
          (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ ↦ 1) (y 2) +
        (1 / 4 : ℝ) * y 1 ^ 2) := by
  have hα_pos : 0 < α := by linarith
  have hα4 : (α ^ 4)⁻¹ ≤ 1 / 16 := by
    have h2 : (4 : ℝ) ≤ α ^ 2 := by nlinarith
    have h4 : (16 : ℝ) ≤ α ^ 4 := by nlinarith [sq_nonneg α]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact h4)
  have hdiv :
      (α ^ 2 * y 0 ^ 2 * Real.sin (y 2) ^ 2 + (1 / α) ^ 2 * y 1 ^ 2 * Real.cos (y 2) ^ 2) /
        (α ^ 2 * y 0 ^ 2 + (1 / α) ^ 2 * y 1 ^ 2 + α ^ 2 * y 2 ^ 2) =
      (y 0 ^ 2 * Real.sin (y 2) ^ 2 + (α ^ 4)⁻¹ * y 1 ^ 2 * Real.cos (y 2) ^ 2) /
        (y 0 ^ 2 + (α ^ 4)⁻¹ * y 1 ^ 2 + y 2 ^ 2) := by
    have hnum : α ^ 2 * y 0 ^ 2 * Real.sin (y 2) ^ 2 + (1 / α) ^ 2 * y 1 ^ 2 * Real.cos (y 2) ^ 2 =
        α ^ 2 * (y 0 ^ 2 * Real.sin (y 2) ^ 2 + (α ^ 4)⁻¹ * y 1 ^ 2 * Real.cos (y 2) ^ 2) := by
      field_simp [hα_pos.ne']
    have hden : α ^ 2 * y 0 ^ 2 + (1 / α) ^ 2 * y 1 ^ 2 + α ^ 2 * y 2 ^ 2 =
        α ^ 2 * (y 0 ^ 2 + (α ^ 4)⁻¹ * y 1 ^ 2 + y 2 ^ 2) := by
      field_simp [hα_pos.ne']
    rw [hnum, hden, mul_div_mul_left _ _ (sq_pos_of_pos hα_pos).ne']
  rw [hdiv, add_div]
  have hb1 : y 0 ^ 2 * Real.sin (y 2) ^ 2 / (y 0 ^ 2 + (α ^ 4)⁻¹ * y 1 ^ 2 + y 2 ^ 2) ≤
      (1 / 2 : ℝ) * |y 0| * |y 2| := by
    by_cases h02 : y 0 ^ 2 + y 2 ^ 2 = 0
    · have hy0 : y 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (y 2)])
      simp [hy0]
    · have h02_pos : 0 < y 0 ^ 2 + y 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h02)
      have hstep : y 0 ^ 2 * Real.sin (y 2) ^ 2 / (y 0 ^ 2 + (α ^ 4)⁻¹ * y 1 ^ 2 + y 2 ^ 2) ≤
          y 0 ^ 2 * Real.sin (y 2) ^ 2 / (y 0 ^ 2 + y 2 ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) h02_pos
          (by linarith [show 0 ≤ (α ^ 4)⁻¹ * y 1 ^ 2 by positivity])
      have hsin : Real.sin (y 2) ^ 2 ≤ y 2 ^ 2 :=
        sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using Real.abs_sin_le_abs (x := y 2))
      have ham : 2 * (|y 0| * |y 2|) ≤ y 0 ^ 2 + y 2 ^ 2 := by
        nlinarith [sq_nonneg (|y 0| - |y 2|), sq_abs (y 0), sq_abs (y 2)]
      have hsq : y 0 ^ 2 * y 2 ^ 2 = (|y 0| * |y 2|) * (|y 0| * |y 2|) := by
        rw [← sq_abs (y 0), ← sq_abs (y 2)]; ring
      have hnum_le : y 0 ^ 2 * Real.sin (y 2) ^ 2 ≤ ((y 0 ^ 2 + y 2 ^ 2) / 2) * (|y 0| * |y 2|) :=
        calc y 0 ^ 2 * Real.sin (y 2) ^ 2 ≤ y 0 ^ 2 * y 2 ^ 2 :=
              mul_le_mul_of_nonneg_left hsin (sq_nonneg _)
          _ = (|y 0| * |y 2|) * (|y 0| * |y 2|) := hsq
          _ ≤ ((y 0 ^ 2 + y 2 ^ 2) / 2) * (|y 0| * |y 2|) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact le_trans hstep ((div_le_iff₀ h02_pos).mpr (by linarith))
  have hb2 : (α ^ 4)⁻¹ * y 1 ^ 2 * Real.cos (y 2) ^ 2 /
      (y 0 ^ 2 + (α ^ 4)⁻¹ * y 1 ^ 2 + y 2 ^ 2) ≤
      (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ ↦ 1) (y 0) * (1 - y 1 ^ 2) *
          (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ ↦ 1) (y 2) +
        (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ ↦ 1) (y 0) * ((3 / 4 : ℝ) * y 1 ^ 2) *
          (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ ↦ 1) (y 2) +
        (1 / 4 : ℝ) * y 1 ^ 2 := by
    rw [show y 0 ^ 2 + (α ^ 4)⁻¹ * y 1 ^ 2 + y 2 ^ 2 =
        (α ^ 4)⁻¹ * y 1 ^ 2 + (y 0 ^ 2 + y 2 ^ 2) by ring]
    have hcos : (α ^ 4)⁻¹ * y 1 ^ 2 * Real.cos (y 2) ^ 2 /
          ((α ^ 4)⁻¹ * y 1 ^ 2 + (y 0 ^ 2 + y 2 ^ 2)) ≤
        (α ^ 4)⁻¹ * y 1 ^ 2 / ((α ^ 4)⁻¹ * y 1 ^ 2 + (y 0 ^ 2 + y 2 ^ 2)) :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) (Real.cos_sq_le_one _))
        (by positivity)
    have hmono_x : (α ^ 4)⁻¹ * y 1 ^ 2 / ((α ^ 4)⁻¹ * y 1 ^ 2 + (y 0 ^ 2 + y 2 ^ 2)) ≤
        y 1 ^ 2 / (y 1 ^ 2 + 16 * (y 0 ^ 2 + y 2 ^ 2)) := by
      have h16 : (1 / 16 : ℝ) * y 1 ^ 2 / ((1 / 16 : ℝ) * y 1 ^ 2 + (y 0 ^ 2 + y 2 ^ 2)) =
          y 1 ^ 2 / (y 1 ^ 2 + 16 * (y 0 ^ 2 + y 2 ^ 2)) := by
        rw [show (1 / 16 : ℝ) * y 1 ^ 2 + (y 0 ^ 2 + y 2 ^ 2) =
            (y 1 ^ 2 + 16 * (y 0 ^ 2 + y 2 ^ 2)) / 16 by ring,
          show (1 / 16 : ℝ) * y 1 ^ 2 = y 1 ^ 2 / 16 by ring,
          div_div_div_cancel_right₀ (by norm_num : (16 : ℝ) ≠ 0)]
      rw [← h16]
      by_cases h0 : (α ^ 4)⁻¹ * y 1 ^ 2 + (y 0 ^ 2 + y 2 ^ 2) = 0
      · have hy1 : y 1 = 0 := by
          by_contra hy1_ne
          have hp : 0 < (α ^ 4)⁻¹ * y 1 ^ 2 :=
            mul_pos (inv_pos.mpr (pow_pos hα_pos 4)) (sq_pos_of_ne_zero hy1_ne)
          linarith [sq_nonneg (y 0), sq_nonneg (y 2)]
        simp [hy1]
      · have hp1 : 0 < (α ^ 4)⁻¹ * y 1 ^ 2 + (y 0 ^ 2 + y 2 ^ 2) :=
          lt_of_le_of_ne (by positivity) (Ne.symm h0)
        have hle_t : (α ^ 4)⁻¹ * y 1 ^ 2 ≤ (1 / 16 : ℝ) * y 1 ^ 2 :=
          mul_le_mul_of_nonneg_right hα4 (sq_nonneg _)
        rw [div_le_div_iff₀ hp1 (by linarith)]
        nlinarith [show 0 ≤ y 0 ^ 2 + y 2 ^ 2 by positivity]
    have h1m := (mem_cubePi_iff y).mp hy 1
    have hy1_sq : y 1 ^ 2 ≤ 1 := by nlinarith [h1m.1, h1m.2]
    have hbox : y 1 ^ 2 / (y 1 ^ 2 + 16 * (y 0 ^ 2 + y 2 ^ 2)) ≤
        (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ ↦ 1) (y 0) * (1 - y 1 ^ 2) *
            (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ ↦ 1) (y 2) +
          (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ ↦ 1) (y 0) * ((3 / 4 : ℝ) * y 1 ^ 2) *
            (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ ↦ 1) (y 2) +
          (1 / 4 : ℝ) * y 1 ^ 2 := by
      by_cases hq0 : y 0 ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4) ∧ y 2 ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)
      · have hq1 : y 0 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ y 2 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
          ⟨⟨by linarith [hq0.1.1], by linarith [hq0.1.2]⟩,
            ⟨by linarith [hq0.2.1], by linarith [hq0.2.2]⟩⟩
        rw [Set.indicator_of_mem hq0.1, Set.indicator_of_mem hq0.2,
          Set.indicator_of_mem hq1.1, Set.indicator_of_mem hq1.2]
        have hone : 1 * (1 - y 1 ^ 2) * 1 + 1 * ((3 / 4 : ℝ) * y 1 ^ 2) * 1 +
            (1 / 4 : ℝ) * y 1 ^ 2 = 1 := by ring
        rw [hone]
        by_cases hd : y 1 ^ 2 + 16 * (y 0 ^ 2 + y 2 ^ 2) = 0
        · simp [hd]
        · rw [div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm hd))]
          linarith [show 0 ≤ 16 * (y 0 ^ 2 + y 2 ^ 2) by positivity]
      · have hlb1 : 1 / 16 ≤ y 0 ^ 2 + y 2 ^ 2 := by
          by_contra hlt; push Not at hlt; apply hq0
          have h0s : y 0 ^ 2 ≤ 1 / 16 := by linarith [sq_nonneg (y 2)]
          have h2s : y 2 ^ 2 ≤ 1 / 16 := by linarith [sq_nonneg (y 0)]
          exact ⟨⟨by nlinarith [sq_nonneg (y 0 + 1 / 4)], by nlinarith [sq_nonneg (y 0 - 1 / 4)]⟩,
            ⟨by nlinarith [sq_nonneg (y 2 + 1 / 4)], by nlinarith [sq_nonneg (y 2 - 1 / 4)]⟩⟩
        have hind40 : (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ ↦ (1 : ℝ)) (y 0) *
            (1 - y 1 ^ 2) * (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ ↦ 1) (y 2) = 0 := by
          rcases not_and_or.mp hq0 with h | h
          · rw [Set.indicator_of_notMem h, zero_mul, zero_mul]
          · rw [Set.indicator_of_notMem h, mul_zero]
        by_cases hq1 : y 0 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ y 2 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
        · rw [hind40, zero_add, Set.indicator_of_mem hq1.1, Set.indicator_of_mem hq1.2]
          have hy1eq : 1 * ((3 / 4 : ℝ) * y 1 ^ 2) * 1 + (1 / 4 : ℝ) * y 1 ^ 2 = y 1 ^ 2 := by ring
          rw [hy1eq]
          exact div_le_self (sq_nonneg _) (by linarith [sq_nonneg (y 1)])
        · have hlb2 : 1 / 4 ≤ y 0 ^ 2 + y 2 ^ 2 := by
            by_contra hlt; push Not at hlt; apply hq1
            have h0s : y 0 ^ 2 ≤ 1 / 4 := by linarith [sq_nonneg (y 2)]
            have h2s : y 2 ^ 2 ≤ 1 / 4 := by linarith [sq_nonneg (y 0)]
            exact ⟨⟨by nlinarith [sq_nonneg (y 0 + 1 / 2)], by nlinarith [sq_nonneg (y 0 - 1 / 2)]⟩,
              ⟨by nlinarith [sq_nonneg (y 2 + 1 / 2)], by nlinarith [sq_nonneg (y 2 - 1 / 2)]⟩⟩
          have hind20 : (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) (y 0) *
              ((3 / 4 : ℝ) * y 1 ^ 2) * (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ ↦ 1)
              (y 2) = 0 := by
            rcases not_and_or.mp hq1 with h | h
            · rw [Set.indicator_of_notMem h, zero_mul, zero_mul]
            · rw [Set.indicator_of_notMem h, mul_zero]
          rw [hind40, hind20, zero_add, zero_add, show (1 / 4 : ℝ) * y 1 ^ 2 = y 1 ^ 2 / 4 by ring]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
            (by linarith [sq_nonneg (y 1)])
    exact le_trans hcos (le_trans hmono_x hbox)
  exact add_le_add hb1 hb2

/-- Uniform upper bound $J_{[-1,1]^3}[V_\alpha] \le 5/16$ for all $\alpha \ge 2$. -/
theorem admissibilityMeasure_unitCube_quadraticPotential_le {α : ℝ} (hα : 2 ≤ α) :
    admissibilityMeasure unitCube Set.univ 2 (quadraticPotential α) ≤ 5 / 16 := by
  change admissibilityMeasure unitCube Set.univ 2 (diagQuadraticPotential α (1 / α) α) ≤ 5 / 16
  rw [admissibilityMeasure_unitCube_diagQuadratic]
  let ind₄ : ℝ → ℝ := (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ ↦ 1)
  let ind₂ : ℝ → ℝ := (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ ↦ 1)
  let t₁ : (Fin 3 → ℝ) → ℝ := fun y ↦ ((1 / 2 : ℝ) * |y 0|) * (1 : ℝ) * |y 2|
  let t₂ : (Fin 3 → ℝ) → ℝ := fun y ↦ ind₄ (y 0) * (1 - y 1 ^ 2) * ind₄ (y 2)
  let t₃ : (Fin 3 → ℝ) → ℝ := fun y ↦ ind₂ (y 0) * ((3 / 4 : ℝ) * y 1 ^ 2) * ind₂ (y 2)
  let t₄ : (Fin 3 → ℝ) → ℝ := fun y ↦ (1 : ℝ) * ((1 / 4 : ℝ) * y 1 ^ 2) * (1 : ℝ)
  have ht₁_int : IntegrableOn t₁ cubePi :=
    integrableOn_cubePi_of_bound (by fun_prop) 1 fun y hy ↦ by
      have h0 := abs_le.mpr ((mem_cubePi_iff y).mp hy 0)
      have h2 := abs_le.mpr ((mem_cubePi_iff y).mp hy 2)
      rw [Real.norm_of_nonneg (by positivity)]
      have hmul := mul_le_mul h0 h2 (abs_nonneg _) zero_le_one
      dsimp only [t₁]; linarith
  have hind₄_meas : Measurable ind₄ := measurable_const.indicator measurableSet_Icc
  have hind₂_meas : Measurable ind₂ := measurable_const.indicator measurableSet_Icc
  have hind_bnd : ∀ (a : ℝ) (x : ℝ),
      0 ≤ (Set.Icc (-a) a).indicator (fun _ ↦ (1 : ℝ)) x ∧
        (Set.Icc (-a) a).indicator (fun _ ↦ (1 : ℝ)) x ≤ 1 := fun a x ↦ by
    by_cases hx : x ∈ Set.Icc (-a) a <;> simp [hx]
  have ht₂_int : IntegrableOn t₂ cubePi :=
    integrableOn_cubePi_of_bound ((hind₄_meas.comp (measurable_pi_apply 0)).mul (by fun_prop)
      |>.mul (hind₄_meas.comp (measurable_pi_apply 2))) 1 fun y hy ↦ by
      have h1 := (mem_cubePi_iff y).mp hy 1
      have h1sq : 0 ≤ 1 - y 1 ^ 2 ∧ 1 - y 1 ^ 2 ≤ 1 :=
        ⟨by nlinarith [h1.1, h1.2], by nlinarith [sq_nonneg (y 1)]⟩
      have h0b := hind_bnd (1 / 4) (y 0); have h2b := hind_bnd (1 / 4) (y 2)
      dsimp only [t₂, ind₄]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg h0b.1 h1sq.1) h2b.1)]
      exact (mul_le_mul (mul_le_mul h0b.2 h1sq.2 h1sq.1 zero_le_one) h2b.2 h2b.1
        (by norm_num)).trans (by norm_num)
  have ht₃_int : IntegrableOn t₃ cubePi :=
    integrableOn_cubePi_of_bound ((hind₂_meas.comp (measurable_pi_apply 0)).mul (by fun_prop)
      |>.mul (hind₂_meas.comp (measurable_pi_apply 2))) 1 fun y hy ↦ by
      have h1 := (mem_cubePi_iff y).mp hy 1
      have h1sq : (3 / 4 : ℝ) * y 1 ^ 2 ≤ 1 := by nlinarith [h1.1, h1.2]
      have h0b := hind_bnd (1 / 2) (y 0); have h2b := hind_bnd (1 / 2) (y 2)
      dsimp only [t₃, ind₂]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg h0b.1 (by positivity)) h2b.1)]
      exact (mul_le_mul (mul_le_mul h0b.2 h1sq (by positivity) zero_le_one) h2b.2 h2b.1
        (by norm_num)).trans (by norm_num)
  have ht₄_int : IntegrableOn t₄ cubePi :=
    integrableOn_cubePi_of_bound (by fun_prop) 1 fun y hy ↦ by
      have h1 := (mem_cubePi_iff y).mp hy 1
      rw [Real.norm_of_nonneg (by positivity)]; dsimp only [t₄]; nlinarith [h1.1, h1.2]
  have hmono_int := setIntegral_mono_on (diagQuadratic_main_integrableOn α (1 / α) α)
    (ht₁_int.add ((ht₂_int.add ht₃_int).add ht₄_int)) measurableSet_cubePi
    fun y hy ↦ by simpa [t₁, t₂, t₃, t₄, ind₄, ind₂, mul_assoc] using
      anisotropic_integrand_le hα hy
  have hsum_eq : (∫ y in cubePi, (t₁ + (t₂ + t₃ + t₄)) y) =
      (∫ y in cubePi, t₁ y) + ((∫ y in cubePi, t₂ y) + (∫ y in cubePi, t₃ y) +
        ∫ y in cubePi, t₄ y) := by
    have h1234 : (∫ y in cubePi, (t₁ + (t₂ + t₃ + t₄)) y) =
        (∫ y in cubePi, t₁ y) + ∫ y in cubePi, (t₂ + t₃ + t₄) y :=
      integral_add ht₁_int ((ht₂_int.add ht₃_int).add ht₄_int)
    have h234 : (∫ y in cubePi, (t₂ + t₃ + t₄) y) =
        (∫ y in cubePi, (t₂ + t₃) y) + ∫ y in cubePi, t₄ y :=
      integral_add (ht₂_int.add ht₃_int) ht₄_int
    have h23 : (∫ y in cubePi, (t₂ + t₃) y) = (∫ y in cubePi, t₂ y) + ∫ y in cubePi, t₃ y :=
      integral_add ht₂_int ht₃_int
    linarith
  have ht₁_val : (∫ y in cubePi, t₁ y) = 1 := by
    rw [integral_cubePi_prod (fun x ↦ (1 / 2 : ℝ) * |x|) (fun _ ↦ 1) (fun x ↦ |x|),
      intervalIntegral.integral_const_mul, integral_abs_Icc_neg_one_one,
      intervalIntegral.integral_const]; norm_num
  have h1mx2 : (∫ x in (-1 : ℝ)..1, (1 - x ^ 2)) = 4 / 3 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable _ _), intervalIntegral.integral_const,
      integral_sq_neg_one_one]; norm_num
  have ht₂_val : (∫ y in cubePi, t₂ y) = 1 / 3 := by
    rw [integral_cubePi_prod ind₄ (fun x ↦ 1 - x ^ 2) ind₄]
    dsimp only [ind₄]; rw [integral_ind_symm (by norm_num) (by norm_num), h1mx2]; norm_num
  have ht₃_val : (∫ y in cubePi, t₃ y) = 1 / 2 := by
    rw [integral_cubePi_prod ind₂ (fun x ↦ (3 / 4 : ℝ) * x ^ 2) ind₂]
    dsimp only [ind₂]; rw [integral_ind_symm (by norm_num) (by norm_num),
      intervalIntegral.integral_const_mul, integral_sq_neg_one_one]; norm_num
  have ht₄_val : (∫ y in cubePi, t₄ y) = 2 / 3 := by
    rw [integral_cubePi_prod (fun _ ↦ 1) (fun x ↦ (1 / 4 : ℝ) * x ^ 2) (fun _ ↦ 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_sq_neg_one_one]; norm_num
  linarith

/-- For every $\alpha \ge 2$, $J_{[-1,1]^3}[V_\alpha] < J_{[-1,1]^3}[V_1] = 1/3$. -/
theorem admissibilityMeasure_unitCube_quadraticPotential_lt_isotropic {α : ℝ} (hα : 2 ≤ α) :
    admissibilityMeasure unitCube Set.univ 2 (quadraticPotential α) <
      admissibilityMeasure unitCube Set.univ 2 isotropicQuadraticPotential := by
  rw [admissibilityMeasure_unitCube_isotropic]
  exact lt_of_le_of_lt (admissibilityMeasure_unitCube_quadraticPotential_le hα) (by norm_num)

/-- Experimental parameters $\alpha \in \{2, 4, 10\}$ improve upon the isotropic potential $V_1$. -/
theorem admissibilityMeasure_unitCube_experimental_alphas :
    ∀ α ∈ ({2, 4, 10} : Set ℝ),
      admissibilityMeasure unitCube Set.univ 2 (quadraticPotential α) <
        admissibilityMeasure unitCube Set.univ 2 isotropicQuadraticPotential := by
  intro α hα
  rcases hα with rfl | rfl | rfl <;>
    exact admissibilityMeasure_unitCube_quadraticPotential_lt_isotropic (by norm_num)

end AnisotropicUpperBound

end Papers.arxiv_2602_19334

end
