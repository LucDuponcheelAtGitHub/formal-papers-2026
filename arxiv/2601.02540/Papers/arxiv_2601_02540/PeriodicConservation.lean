module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collin Wittenstein, Vincent Marks, Mario
   Ricchiuto, Hendrik Ranocha, "GPU-Accelerated Energy-Conserving Methods for the
   Two-Dimensional Hyperbolized Serre-Green-Naghdi Equations", arXiv:2601.02540 (v2),
   https://arxiv.org/abs/2601.02540. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2601_02540.Defs
public import Papers.arxiv_2601_02540.SBPOperators

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mass and Energy Conservation for Periodic 2D Hyperbolic SGN Semidiscretizations

Formalization of Section 4.1 (`Hyp_SGN_2D__arXiv.tex:605-750`) of `arXiv:2601.02540v2` under
standard Lean axioms: nodal and discrete energy chain rules (Eq. (4.2)),
diagonal-mass periodic SBP cancellation and SW/NHS energy-rate decomposition, periodic mass and
energy conservation (Theorem 4.1), the $\lambda = 0$ shallow-water
limit (Remark 4.2, Eq. (4.4)), and Picard--Lindelof local trajectory existence.

## Main declarations

- `Papers.arxiv_2601_02540.hasDerivAt_sgnPointEnergy`,
  `Papers.arxiv_2601_02540.hasDerivAt_discreteMass`,
  `Papers.arxiv_2601_02540.hasDerivAt_discreteEnergy`
- `Papers.arxiv_2601_02540.isDiag_one_dotProduct_mulVec_mul`,
  `Papers.arxiv_2601_02540.periodic_sbp_pair_eq_zero`
- `Papers.arxiv_2601_02540.periodicSWRate`, `Papers.arxiv_2601_02540.periodicNHSRate`,
  `Papers.arxiv_2601_02540.periodicSWRate_eq_zero`,
  `Papers.arxiv_2601_02540.periodicNHSRate_eq_zero`,
  `Papers.arxiv_2601_02540.periodic_energy_rate_decomp`
- `Papers.arxiv_2601_02540.splitform_2D_SGN_periodic_hasDerivAt`,
  `Papers.arxiv_2601_02540.splitform_2D_SGN_periodic`,
  `Papers.arxiv_2601_02540.splitform_2D_SGN_periodic_kronecker`
- `Papers.arxiv_2601_02540.periodic_shallowWater_conservation`,
  `Papers.arxiv_2601_02540.periodicSGNVectorField`,
  `Papers.arxiv_2601_02540.exists_periodic_sgn_trajectory`

## Source correspondence

- `Hyp_SGN_2D__arXiv.tex:653-671` (Eq. (4.2)): `hasDerivAt_sgnPointEnergy`,
  `hasDerivAt_discreteMass`, `hasDerivAt_discreteEnergy`.
- `Hyp_SGN_2D__arXiv.tex:689-731`: `isDiag_one_dotProduct_mulVec_mul`,
  `periodic_sbp_pair_eq_zero`, `periodicSWRate_eq_zero`, `periodicNHSRate_eq_zero`,
  `periodic_energy_rate_decomp`.
- `Hyp_SGN_2D__arXiv.tex:625-732` (Theorem 4.1):
  `splitform_2D_SGN_periodic_hasDerivAt`, `splitform_2D_SGN_periodic`,
  `splitform_2D_SGN_periodic_pos`, `splitform_2D_SGN_periodic_Icc`,
  `splitform_2D_SGN_periodic_global`, `splitform_2D_SGN_periodic_kronecker`.
- `Hyp_SGN_2D__arXiv.tex:734-750` (Remark 4.2, Eq. (4.4)):
  `nodalEnergy_shallowWater_limit`, `discreteEnergy_shallowWater_limit`,
  `satisfiesPeriodicSGNAt_zero_lam_iff`, `periodic_shallowWater_conservation`.
- `Hyp_SGN_2D__arXiv.tex:606-623` (Eq. (4.1)): `periodicSGNVectorField`,
  `satisfiesPeriodicSGNAt_iff_periodicSGNVectorField`, `exists_periodic_sgn_trajectory`.
-/

public section

namespace Papers.arxiv_2601_02540

open Matrix

/-! ### Section 4.1.1: Nodal and Discrete Energy Chain Rules -/

private lemma hasDerivWithinAt_sgnPointEnergy {g lam b : ℝ} {h u v w η : ℝ → ℝ}
    {ht ut vt wt ηt : ℝ} {I : Set ℝ} {t : ℝ}
    (hh : HasDerivWithinAt h ht I t) (hu : HasDerivWithinAt u ut I t)
    (hv : HasDerivWithinAt v vt I t) (hw : HasDerivWithinAt w wt I t)
    (hη : HasDerivWithinAt η ηt I t) (hht : h t ≠ 0) :
    HasDerivWithinAt (fun τ ↦ sgnPointEnergy g lam b (h τ) (u τ) (v τ) (w τ) (η τ))
      (((1 / 2 : ℝ) * (u t) ^ 2 + (1 / 2 : ℝ) * (v t) ^ 2 + (1 / 6 : ℝ) * (w t) ^ 2 +
          g * h t + g * b + (lam / 6) * (1 - (η t) ^ 2 / (h t) ^ 2)) * ht +
        (h t * u t) * ut + (h t * v t) * vt + ((1 / 3 : ℝ) * h t * w t) * wt +
        (-(lam / 3) * (1 - η t / h t)) * ηt) I t := by
  have hfn : (fun τ ↦ sgnPointEnergy g lam b (h τ) (u τ) (v τ) (w τ) (η τ)) =
      fun τ ↦ h τ * (((u τ) ^ 2 + (v τ) ^ 2) / 2 + ((1 / 6 : ℝ) * (w τ) ^ 2 +
        (g / 2) * (h τ + 2 * b) + (lam / 6) * (η τ / h τ - 1) ^ 2)) := by
    ext τ; exact sgnPointEnergy_def g lam b (h τ) (u τ) (v τ) (w τ) (η τ)
  rw [hfn]
  have hkin := ((hu.pow 2).add (hv.pow 2)).div_const 2
  have hw2 := (hw.pow 2).const_mul (1 / 6 : ℝ)
  have hpot := (hh.add_const (2 * b)).const_mul (g / 2)
  have hnhs := (((hη.div hh hht).sub_const 1).pow 2).const_mul (lam / 6)
  convert hh.mul (hkin.add ((hw2.add hpot).add hnhs)) using 1
  simp only [Nat.reduceSub, pow_one, Pi.add_apply, Pi.pow_apply, Pi.div_apply]
  field_simp [hht]; ring

/-- Pointwise chain rule for the 2D hyperbolic SGN energy density $E(h, u, v, w, \eta)$ whenever
$h(t) \ne 0$. -/
theorem hasDerivAt_sgnPointEnergy {g lam b : ℝ} {h u v w η : ℝ → ℝ} {ht ut vt wt ηt t : ℝ}
    (hh : HasDerivAt h ht t) (hu : HasDerivAt u ut t) (hv : HasDerivAt v vt t)
    (hw : HasDerivAt w wt t) (hη : HasDerivAt η ηt t) (hht : h t ≠ 0) :
    HasDerivAt (fun τ ↦ sgnPointEnergy g lam b (h τ) (u τ) (v τ) (w τ) (η τ))
      (((1 / 2 : ℝ) * (u t) ^ 2 + (1 / 2 : ℝ) * (v t) ^ 2 + (1 / 6 : ℝ) * (w t) ^ 2 +
          g * h t + g * b + (lam / 6) * (1 - (η t) ^ 2 / (h t) ^ 2)) * ht +
        (h t * u t) * ut + (h t * v t) * vt + ((1 / 3 : ℝ) * h t * w t) * wt +
        (-(lam / 3) * (1 - η t / h t)) * ηt) t := by
  rw [← hasDerivWithinAt_univ] at hh hu hv hw hη ⊢
  exact hasDerivWithinAt_sgnPointEnergy hh hu hv hw hη hht

private lemma eq_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hf : ∀ t ∈ I, HasDerivWithinAt f 0 I t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : f t₂ = f t₁ := by
  have hfd : ∀ t ∈ I, HasFDerivWithinAt f (0 : ℝ →L[ℝ] ℝ) I t := fun t ht ↦ by
    simpa using (hf t ht).hasFDerivWithinAt
  have hnorm := hI.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0) hfd
    (fun _ _ ↦ by simp) ht₁ ht₂
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm

/-- At $\lambda = 0$ and $w = 0$, `nodalEnergy` reduces to `nodalShallowWaterEnergy`. -/
@[simp, grind =]
theorem nodalEnergy_shallowWater_limit {ι : Type*} (g : ℝ) (b h u v η : ι → ℝ) :
    nodalEnergy g 0 b h u v 0 η = nodalShallowWaterEnergy g b h u v := by
  ext i; rw [nodalEnergy_apply, sgnPointEnergy_def, nodalShallowWaterEnergy_apply]
  simp only [Pi.zero_apply]; ring

private def packPeriodicSGNState {ι : Type*} (h u v w η : ι → ℝ) : Fin 5 → ι → ℝ
  | ⟨0, _⟩ => h
  | ⟨1, _⟩ => u
  | ⟨2, _⟩ => v
  | ⟨3, _⟩ => w
  | ⟨_ + 4, _⟩ => η

section Grid

variable {ι : Type*} [Fintype ι]

private lemma hasDerivWithinAt_dotProduct_mulVec (c : ι → ℝ) (M : Matrix ι ι ℝ)
    {f : ℝ → ι → ℝ} {ft : ι → ℝ} {I : Set ℝ} {t : ℝ}
    (hf : ∀ i, HasDerivWithinAt (fun τ ↦ f τ i) (ft i) I t) :
    HasDerivWithinAt (fun τ ↦ c ⬝ᵥ (M *ᵥ f τ)) (c ⬝ᵥ (M *ᵥ ft)) I t := by
  simp only [dotProduct, Matrix.mulVec]
  exact HasDerivWithinAt.fun_sum fun i _ ↦
    (HasDerivWithinAt.fun_sum fun j _ ↦ (hf j).const_mul (M i j)).const_mul (c i)

/-- Pointwise time derivative of the discrete water mass $\mathbf{1}^T M \boldsymbol{h}$. -/
theorem hasDerivAt_discreteMass (M : Matrix ι ι ℝ) {h : ℝ → ι → ℝ} {ht : ι → ℝ} {t : ℝ}
    (hh : ∀ i, HasDerivAt (fun τ ↦ h τ i) (ht i) t) :
    HasDerivAt (fun τ ↦ discreteMass M (h τ)) ((1 : ι → ℝ) ⬝ᵥ (M *ᵥ ht)) t := by
  rw [← hasDerivWithinAt_univ, show (fun τ ↦ discreteMass M (h τ)) =
    fun τ ↦ (1 : ι → ℝ) ⬝ᵥ (M *ᵥ h τ) from funext fun τ ↦ discreteMass_def M (h τ)]
  exact hasDerivWithinAt_dotProduct_mulVec 1 M fun i ↦ (hh i).hasDerivWithinAt

/-- Pointwise time derivative of the discrete total energy $\mathbf{1}^T M \boldsymbol{E}$ in
terms of the nodal partial derivatives of $\boldsymbol{E}$. -/
theorem hasDerivAt_discreteEnergy (g lam : ℝ) (M : Matrix ι ι ℝ) (b : ι → ℝ)
    {h u v w η : ℝ → ι → ℝ} {ht ut vt wt ηt : ι → ℝ} {t : ℝ}
    (hh : ∀ i, HasDerivAt (fun τ ↦ h τ i) (ht i) t)
    (hu : ∀ i, HasDerivAt (fun τ ↦ u τ i) (ut i) t)
    (hv : ∀ i, HasDerivAt (fun τ ↦ v τ i) (vt i) t)
    (hw : ∀ i, HasDerivAt (fun τ ↦ w τ i) (wt i) t)
    (hη : ∀ i, HasDerivAt (fun τ ↦ η τ i) (ηt i) t) (hht : ∀ i, h t i ≠ 0) :
    HasDerivAt (fun τ ↦ discreteEnergy g lam M b (h τ) (u τ) (v τ) (w τ) (η τ))
      ((1 : ι → ℝ) ⬝ᵥ (M *ᵥ (dEdh g lam b (h t) (u t) (v t) (w t) (η t) * ht +
        dEdu (h t) (u t) * ut + dEdv (h t) (v t) * vt +
        dEdw (h t) (w t) * wt + dEdeta lam (h t) (η t) * ηt))) t := by
  rw [← hasDerivWithinAt_univ, show (fun τ ↦ discreteEnergy g lam M b (h τ) (u τ) (v τ) (w τ)
    (η τ)) = fun τ ↦ (1 : ι → ℝ) ⬝ᵥ (M *ᵥ nodalEnergy g lam b (h τ) (u τ) (v τ) (w τ) (η τ))
    from funext fun τ ↦ discreteEnergy_def g lam M b (h τ) (u τ) (v τ) (w τ) (η τ)]
  refine hasDerivWithinAt_dotProduct_mulVec 1 M fun i ↦ ?_
  simp only [nodalEnergy_apply, Pi.add_apply, Pi.mul_apply, dEdh_apply, dEdu_apply, dEdv_apply,
    dEdw_apply, dEdeta_apply]
  exact hasDerivWithinAt_sgnPointEnergy (hh i).hasDerivWithinAt (hu i).hasDerivWithinAt
    (hv i).hasDerivWithinAt (hw i).hasDerivWithinAt (hη i).hasDerivWithinAt (hht i)

/-! ### Section 4.1.2: Diagonal-Mass SBP Cancellation & SW/NHS Decomposition -/

/-- For diagonal $M$, integrating $a \cdot c$ against $\mathbf{1}^T M$ equals $a^T M c$. -/
theorem isDiag_one_dotProduct_mulVec_mul {M : Matrix ι ι ℝ} (hM : M.IsDiag) (a c : ι → ℝ) :
    (1 : ι → ℝ) ⬝ᵥ (M *ᵥ (a * c)) = a ⬝ᵥ (M *ᵥ c) := by
  simp only [dotProduct, Matrix.mulVec, Pi.one_apply, Pi.mul_apply, one_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ∑ j : ι, M i j * (a j * c j) = M i i * (a i * c i) :=
    Finset.sum_eq_single i (fun j _ hji ↦ by rw [hM hji.symm, zero_mul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)
  have h2 : ∑ j : ι, M i j * c j = M i i * c i :=
    Finset.sum_eq_single i (fun j _ hji ↦ by rw [hM hji.symm, zero_mul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)
  rw [h1, h2]; ring

/-- For diagonal $M$ and periodic operator $D$ with $M D + D^T M = 0$,
$a^T M D c + c^T M D a = 0$. -/
theorem periodic_sbp_bilinear_add_eq_zero {M D : Matrix ι ι ℝ} (hM : M.IsDiag)
    (hD : M * D + Dᵀ * M = 0) (a c : ι → ℝ) :
    a ⬝ᵥ (M *ᵥ (D *ᵥ c)) + c ⬝ᵥ (M *ᵥ (D *ᵥ a)) = 0 := by
  have hMc : c ᵥ* M = M *ᵥ c := by
    nth_rw 1 [← hM.isSymm.eq]; exact Matrix.vecMul_transpose M c
  have htr : c ⬝ᵥ (M *ᵥ (D *ᵥ a)) = a ⬝ᵥ (Dᵀ *ᵥ (M *ᵥ c)) := by
    rw [Matrix.dotProduct_mulVec, hMc, Matrix.dotProduct_mulVec]
    nth_rw 1 [← Matrix.transpose_transpose D]; rw [Matrix.vecMul_transpose, dotProduct_comm]
  rw [htr, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← dotProduct_add,
    ← Matrix.add_mulVec, hD, Matrix.zero_mulVec, dotProduct_zero]

/-- Periodic SBP product-rule cancellation: if $M$ is diagonal and $M D + D^T M = 0$, then
$\mathbf{1}^T M (a \cdot D c + c \cdot D a) = 0$. -/
theorem periodic_sbp_pair_eq_zero {M D : Matrix ι ι ℝ} (hM : M.IsDiag)
    (hD : M * D + Dᵀ * M = 0) (a c : ι → ℝ) :
    (1 : ι → ℝ) ⬝ᵥ (M *ᵥ (a * (D *ᵥ c) + c * (D *ᵥ a))) = 0 := by
  rw [Matrix.mulVec_add, dotProduct_add, isDiag_one_dotProduct_mulVec_mul hM,
    isDiag_one_dotProduct_mulVec_mul hM]
  exact periodic_sbp_bilinear_add_eq_zero hM hD a c

private lemma periodic_sbp_smul_pair_eq_zero {M D : Matrix ι ι ℝ} (hM : M.IsDiag)
    (hD : M * D + Dᵀ * M = 0) (α : ℝ) (a c : ι → ℝ) :
    (1 : ι → ℝ) ⬝ᵥ (M *ᵥ (α • (a * (D *ᵥ c) + c * (D *ᵥ a)))) = 0 := by
  rw [Matrix.mulVec_smul, dotProduct_smul, periodic_sbp_pair_eq_zero hM hD a c, smul_eq_mul,
    mul_zero]

/-- Shallow-water (hydrostatic) component of $-\partial_t(\mathbf{1}^T M \boldsymbol{E})$ in the
periodic split-form energy balance of the 2D hyperbolic SGN equations. -/
noncomputable def periodicSWRate (g : ℝ) (Dx Dy M : Matrix ι ι ℝ) (b h u v : ι → ℝ) : ℝ :=
  (1 : ι → ℝ) ⬝ᵥ (M *ᵥ
    ((fun i ↦ (1 / 2 : ℝ) * (u i) ^ 2 + (1 / 2 : ℝ) * (v i) ^ 2 + g * h i + g * b i) *
        periodicContSplit Dx Dy h u v +
      u * shallowWaterMomSplit g Dx Dy b h u v + v * shallowWaterMomSplit g Dy Dx b h v u))

theorem periodicSWRate_def (g : ℝ) (Dx Dy M : Matrix ι ι ℝ) (b h u v : ι → ℝ) :
    periodicSWRate g Dx Dy M b h u v = (1 : ι → ℝ) ⬝ᵥ (M *ᵥ
      ((fun i ↦ (1 / 2 : ℝ) * (u i) ^ 2 + (1 / 2 : ℝ) * (v i) ^ 2 + g * h i + g * b i) *
          periodicContSplit Dx Dy h u v +
        u * shallowWaterMomSplit g Dx Dy b h u v +
        v * shallowWaterMomSplit g Dy Dx b h v u)) := by rfl

/-- Non-hydrostatic ($\lambda, w, \eta$) component of $-\partial_t(\mathbf{1}^T M \boldsymbol{E})$
in the periodic split-form energy balance of the 2D hyperbolic SGN equations. -/
noncomputable def periodicNHSRate (lam : ℝ) (Dx Dy M : Matrix ι ι ℝ) (b h u v w η : ι → ℝ) : ℝ :=
  (1 : ι → ℝ) ⬝ᵥ (M *ᵥ
    ((fun i ↦ (1 / 6 : ℝ) * (w i) ^ 2 + (lam / 6) * (1 - (η i) ^ 2 / (h i) ^ 2)) *
        periodicContSplit Dx Dy h u v +
      u * nonHydrostaticMomSplit lam Dx b h η + v * nonHydrostaticMomSplit lam Dy b h η +
      (fun i ↦ (1 / 3 : ℝ) * w i * (verticalMomSplit Dx Dy h u v w i - lam * (1 - η i / h i))) +
      dEdeta lam h η * (etaTransportSplit Dx Dy b u v η - w)))

theorem periodicNHSRate_def (lam : ℝ) (Dx Dy M : Matrix ι ι ℝ) (b h u v w η : ι → ℝ) :
    periodicNHSRate lam Dx Dy M b h u v w η = (1 : ι → ℝ) ⬝ᵥ (M *ᵥ
      ((fun i ↦ (1 / 6 : ℝ) * (w i) ^ 2 + (lam / 6) * (1 - (η i) ^ 2 / (h i) ^ 2)) *
          periodicContSplit Dx Dy h u v +
        u * nonHydrostaticMomSplit lam Dx b h η + v * nonHydrostaticMomSplit lam Dy b h η +
        (fun i ↦ (1 / 3 : ℝ) * w i * (verticalMomSplit Dx Dy h u v w i - lam * (1 - η i / h i))) +
        dEdeta lam h η * (etaTransportSplit Dx Dy b u v η - w))) := by rfl

/-- Exact vanishing of `periodicSWRate` under diagonal $M$ and periodic operators $D_x, D_y$. -/
theorem periodicSWRate_eq_zero {g : ℝ} {Dx Dy M : Matrix ι ι ℝ} (hM : M.IsDiag)
    (hDx : M * Dx + Dxᵀ * M = 0) (hDy : M * Dy + Dyᵀ * M = 0) (b h u v : ι → ℝ) :
    periodicSWRate g Dx Dy M b h u v = 0 := by
  rw [periodicSWRate_def]
  have hvec :
      (fun i ↦ (1 / 2 : ℝ) * (u i) ^ 2 + (1 / 2 : ℝ) * (v i) ^ 2 + g * h i + g * b i) *
          periodicContSplit Dx Dy h u v +
        u * shallowWaterMomSplit g Dx Dy b h u v + v * shallowWaterMomSplit g Dy Dx b h v u =
      g • ((h * (h + b)) * (Dx *ᵥ u) + u * (Dx *ᵥ (h * (h + b)))) +
        (1 / 2 : ℝ) • ((h * u) * (Dx *ᵥ (u ^ 2)) + (u ^ 2) * (Dx *ᵥ (h * u))) +
        (1 / 2 : ℝ) • (v * (Dx *ᵥ (h * v * u)) + (h * v * u) * (Dx *ᵥ v)) +
        g • ((h * (h + b)) * (Dy *ᵥ v) + v * (Dy *ᵥ (h * (h + b)))) +
        (1 / 2 : ℝ) • ((h * v) * (Dy *ᵥ (v ^ 2)) + (v ^ 2) * (Dy *ᵥ (h * v))) +
        (1 / 2 : ℝ) • (u * (Dy *ᵥ (h * u * v)) + (h * u * v) * (Dy *ᵥ u)) := by
    ext i; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul,
      periodicContSplit_apply, shallowWaterMomSplit_apply]; ring
  rw [hvec]; simp only [Matrix.mulVec_add, dotProduct_add,
    periodic_sbp_smul_pair_eq_zero hM hDx, periodic_sbp_smul_pair_eq_zero hM hDy, add_zero]

/-- Exact vanishing of `periodicNHSRate` under diagonal $M$, periodic SBP operators $D_x, D_y$,
and nonvanishing water depth $h_i \ne 0$. -/
theorem periodicNHSRate_eq_zero {lam : ℝ} {Dx Dy M : Matrix ι ι ℝ} (hM : M.IsDiag)
    (hDx : M * Dx + Dxᵀ * M = 0) (hDy : M * Dy + Dyᵀ * M = 0)
    {b h u v w η : ι → ℝ} (hh : ∀ i, h i ≠ 0) :
    periodicNHSRate lam Dx Dy M b h u v w η = 0 := by
  rw [periodicNHSRate_def]
  have hvec :
      (fun i ↦ (1 / 6 : ℝ) * (w i) ^ 2 + (lam / 6) * (1 - (η i) ^ 2 / (h i) ^ 2)) *
          periodicContSplit Dx Dy h u v +
        u * nonHydrostaticMomSplit lam Dx b h η + v * nonHydrostaticMomSplit lam Dy b h η +
        (fun i ↦ (1 / 3 : ℝ) * w i * (verticalMomSplit Dx Dy h u v w i - lam * (1 - η i / h i))) +
        dEdeta lam h η * (etaTransportSplit Dx Dy b u v η - w) =
      (1 / 6 : ℝ) • (w * (Dx *ᵥ (h * u * w)) + (h * u * w) * (Dx *ᵥ w)) +
        (lam / 6 : ℝ) • (u * (Dx *ᵥ h) + h * (Dx *ᵥ u)) +
        (-(lam / 6 : ℝ)) • (u * (Dx *ᵥ (η ^ 2 / h)) + (η ^ 2 / h) * (Dx *ᵥ u)) +
        (1 / 6 : ℝ) • (w * (Dy *ᵥ (h * v * w)) + (h * v * w) * (Dy *ᵥ w)) +
        (lam / 6 : ℝ) • (v * (Dy *ᵥ h) + h * (Dy *ᵥ v)) +
        (-(lam / 6 : ℝ)) • (v * (Dy *ᵥ (η ^ 2 / h)) + (η ^ 2 / h) * (Dy *ᵥ v)) := by
    ext i; have hhi := hh i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply,
      Pi.smul_apply, smul_eq_mul, periodicContSplit_apply, nonHydrostaticMomSplit_apply,
      verticalMomSplit_apply, dEdeta_apply, etaTransportSplit_apply]
    field_simp [hhi]; ring
  rw [hvec]; simp only [Matrix.mulVec_add, dotProduct_add,
    periodic_sbp_smul_pair_eq_zero hM hDx, periodic_sbp_smul_pair_eq_zero hM hDy, add_zero]

/-- Exact decomposition of $-\mathbf{1}^T M (\partial_{\boldsymbol{q}}\boldsymbol{E} \cdot
\boldsymbol{q}_t)$ into `periodicSWRate` and `periodicNHSRate` for `SatisfiesPeriodicSGNAt`. -/
theorem periodic_energy_rate_decomp {g lam : ℝ} {Dx Dy : Matrix ι ι ℝ} (M : Matrix ι ι ℝ)
    {b h u v w η ht ut vt wt ηt : ι → ℝ}
    (hSGN : SatisfiesPeriodicSGNAt g lam Dx Dy b h u v w η ht ut vt wt ηt) :
    -((1 : ι → ℝ) ⬝ᵥ (M *ᵥ (dEdh g lam b h u v w η * ht + dEdu h u * ut + dEdv h v * vt +
        dEdw h w * wt + dEdeta lam h η * ηt))) =
      periodicSWRate g Dx Dy M b h u v + periodicNHSRate lam Dx Dy M b h u v w η := by
  rcases (satisfiesPeriodicSGNAt_iff g lam Dx Dy b h u v w η ht ut vt wt ηt).mp hSGN with
    ⟨h1, h2, h3, h4, h5⟩
  rw [periodicSWRate_def, periodicNHSRate_def, ← dotProduct_neg, ← Matrix.mulVec_neg,
    ← dotProduct_add, ← Matrix.mulVec_add]
  congr 2; ext i
  have e1 := congr_fun h1 i; have e2 := congr_fun h2 i; have e3 := congr_fun h3 i
  have e4 := congr_fun h4 i; have e5 := congr_fun h5 i
  rw [momentumSplitX_def] at e2; rw [momentumSplitY_def] at e3
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.zero_apply,
    dEdh_apply, dEdu_apply, dEdv_apply, dEdw_apply, dEdeta_apply] at e1 e2 e3 e4 e5 ⊢
  have hut : h i * ut i = -(shallowWaterMomSplit g Dx Dy b h u v i +
      nonHydrostaticMomSplit lam Dx b h η i) := by linarith
  have hvt : h i * vt i = -(shallowWaterMomSplit g Dy Dx b h v u i +
      nonHydrostaticMomSplit lam Dy b h η i) := by linarith
  have hwt : h i * wt i = lam * (1 - η i / h i) - verticalMomSplit Dx Dy h u v w i := by linarith
  rw [show ht i = -periodicContSplit Dx Dy h u v i by linarith,
    show h i * u i * ut i = u i * (h i * ut i) by ring, hut,
    show h i * v i * vt i = v i * (h i * vt i) by ring, hvt,
    show (1 / 3 : ℝ) * h i * w i * wt i = (1 / 3 : ℝ) * w i * (h i * wt i) by ring, hwt,
    show ηt i = w i - etaTransportSplit Dx Dy b u v η i by linarith]; ring

/-! ### Section 4.1.3: Periodic Mass and Energy Conservation -/

private lemma splitform_2D_SGN_periodic_hasDerivWithinAt {g lam : ℝ} {Dx Dy M : Matrix ι ι ℝ}
    (hSBP : IsPeriodic2DSBPOperator Dx Dy M) {b : ι → ℝ} {h u v w η : ℝ → ι → ℝ}
    {ht ut vt wt ηt : ι → ℝ} {I : Set ℝ} {t : ℝ}
    (hh_d : ∀ i, HasDerivWithinAt (fun τ ↦ h τ i) (ht i) I t)
    (hu_d : ∀ i, HasDerivWithinAt (fun τ ↦ u τ i) (ut i) I t)
    (hv_d : ∀ i, HasDerivWithinAt (fun τ ↦ v τ i) (vt i) I t)
    (hw_d : ∀ i, HasDerivWithinAt (fun τ ↦ w τ i) (wt i) I t)
    (hη_d : ∀ i, HasDerivWithinAt (fun τ ↦ η τ i) (ηt i) I t)
    (hSGN : SatisfiesPeriodicSGNAt g lam Dx Dy b (h t) (u t) (v t) (w t) (η t) ht ut vt wt ηt)
    (hh : ∀ i, h t i ≠ 0) :
    HasDerivWithinAt (fun τ ↦ discreteMass M (h τ)) 0 I t ∧
      HasDerivWithinAt
        (fun τ ↦ discreteEnergy g lam M b (h τ) (u τ) (v τ) (w τ) (η τ)) 0 I t := by
  have hcont := ((satisfiesPeriodicSGNAt_iff g lam Dx Dy b (h t) (u t) (v t) (w t) (η t)
    ht ut vt wt ηt).mp hSGN).1
  have hht : ht = -((u t * (Dx *ᵥ h t) + h t * (Dx *ᵥ u t)) +
      (v t * (Dy *ᵥ h t) + h t * (Dy *ᵥ v t))) := by
    ext i; have hi := congr_fun hcont i
    simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply, Pi.mul_apply,
      periodicContSplit_apply] at hi ⊢; linarith
  have hm_z : (1 : ι → ℝ) ⬝ᵥ (M *ᵥ ht) = 0 := by
    rw [hht, Matrix.mulVec_neg, dotProduct_neg, Matrix.mulVec_add, dotProduct_add,
      periodic_sbp_pair_eq_zero hSBP.isDiag hSBP.sbp_x,
      periodic_sbp_pair_eq_zero hSBP.isDiag hSBP.sbp_y, add_zero, neg_zero]
  have he_z : (1 : ι → ℝ) ⬝ᵥ (M *ᵥ (dEdh g lam b (h t) (u t) (v t) (w t) (η t) * ht +
      dEdu (h t) (u t) * ut + dEdv (h t) (v t) * vt + dEdw (h t) (w t) * wt +
      dEdeta lam (h t) (η t) * ηt)) = 0 := by
    have hd := periodic_energy_rate_decomp M hSGN
    rw [periodicSWRate_eq_zero hSBP.isDiag hSBP.sbp_x hSBP.sbp_y,
      periodicNHSRate_eq_zero hSBP.isDiag hSBP.sbp_x hSBP.sbp_y hh, add_zero] at hd; linarith
  refine ⟨?_, ?_⟩
  · rw [show (fun τ ↦ discreteMass M (h τ)) = fun τ ↦ (1 : ι → ℝ) ⬝ᵥ (M *ᵥ h τ)
      from funext fun τ ↦ discreteMass_def M (h τ), ← hm_z]
    exact hasDerivWithinAt_dotProduct_mulVec 1 M hh_d
  · rw [show (fun τ ↦ discreteEnergy g lam M b (h τ) (u τ) (v τ) (w τ) (η τ)) =
      fun τ ↦ (1 : ι → ℝ) ⬝ᵥ (M *ᵥ nodalEnergy g lam b (h τ) (u τ) (v τ) (w τ) (η τ))
      from funext fun τ ↦ discreteEnergy_def g lam M b (h τ) (u τ) (v τ) (w τ) (η τ), ← he_z]
    refine hasDerivWithinAt_dotProduct_mulVec 1 M fun i ↦ ?_
    simp only [nodalEnergy_apply, Pi.add_apply, Pi.mul_apply, dEdh_apply, dEdu_apply, dEdv_apply,
      dEdw_apply, dEdeta_apply]
    exact hasDerivWithinAt_sgnPointEnergy (hh_d i) (hu_d i) (hv_d i) (hw_d i) (hη_d i) (hh i)

/-- Instantaneous conservation ($\partial_t = 0$) of discrete water mass $\mathbf{1}^T M
\boldsymbol{h}$ and discrete total energy $\mathbf{1}^T M \boldsymbol{E}$ for the periodic
split-form semidiscretization of the 2D hyperbolic SGN equations. -/
theorem splitform_2D_SGN_periodic_hasDerivAt {g lam : ℝ} {Dx Dy M : Matrix ι ι ℝ}
    (hSBP : IsPeriodic2DSBPOperator Dx Dy M) {b : ι → ℝ} {h u v w η : ℝ → ι → ℝ}
    {ht ut vt wt ηt : ι → ℝ} {t : ℝ}
    (hh_d : ∀ i, HasDerivAt (fun τ ↦ h τ i) (ht i) t)
    (hu_d : ∀ i, HasDerivAt (fun τ ↦ u τ i) (ut i) t)
    (hv_d : ∀ i, HasDerivAt (fun τ ↦ v τ i) (vt i) t)
    (hw_d : ∀ i, HasDerivAt (fun τ ↦ w τ i) (wt i) t)
    (hη_d : ∀ i, HasDerivAt (fun τ ↦ η τ i) (ηt i) t)
    (hSGN : SatisfiesPeriodicSGNAt g lam Dx Dy b (h t) (u t) (v t) (w t) (η t) ht ut vt wt ηt)
    (hh : ∀ i, h t i ≠ 0) :
    HasDerivAt (fun τ ↦ discreteMass M (h τ)) 0 t ∧
      HasDerivAt (fun τ ↦ discreteEnergy g lam M b (h τ) (u τ) (v τ) (w τ) (η τ)) 0 t := by
  simp only [← hasDerivWithinAt_univ]
  exact splitform_2D_SGN_periodic_hasDerivWithinAt hSBP
    (fun i ↦ (hh_d i).hasDerivWithinAt) (fun i ↦ (hu_d i).hasDerivWithinAt)
    (fun i ↦ (hv_d i).hasDerivWithinAt) (fun i ↦ (hw_d i).hasDerivWithinAt)
    (fun i ↦ (hη_d i).hasDerivWithinAt) hSGN hh

/-- Conservation of total water mass $\mathbf{1}^T M \boldsymbol{h}$ and total energy
$\mathbf{1}^T M \boldsymbol{E}$ on any convex time domain $I \subseteq \mathbb{R}$ for solutions
of the periodic 2D hyperbolic SGN split-form semidiscretization. -/
theorem splitform_2D_SGN_periodic {g lam : ℝ} {Dx Dy M : Matrix ι ι ℝ}
    (hSBP : IsPeriodic2DSBPOperator Dx Dy M) {b : ι → ℝ}
    {h u v w η ht ut vt wt ηt : ℝ → ι → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hh_d : ∀ t ∈ I, ∀ i, HasDerivWithinAt (fun τ ↦ h τ i) (ht t i) I t)
    (hu_d : ∀ t ∈ I, ∀ i, HasDerivWithinAt (fun τ ↦ u τ i) (ut t i) I t)
    (hv_d : ∀ t ∈ I, ∀ i, HasDerivWithinAt (fun τ ↦ v τ i) (vt t i) I t)
    (hw_d : ∀ t ∈ I, ∀ i, HasDerivWithinAt (fun τ ↦ w τ i) (wt t i) I t)
    (hη_d : ∀ t ∈ I, ∀ i, HasDerivWithinAt (fun τ ↦ η τ i) (ηt t i) I t)
    (hSGN : ∀ t ∈ I, SatisfiesPeriodicSGNAt g lam Dx Dy b
      (h t) (u t) (v t) (w t) (η t) (ht t) (ut t) (vt t) (wt t) (ηt t))
    (hh : ∀ t ∈ I, ∀ i, h t i ≠ 0) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    discreteMass M (h t₂) = discreteMass M (h t₁) ∧
      discreteEnergy g lam M b (h t₂) (u t₂) (v t₂) (w t₂) (η t₂) =
        discreteEnergy g lam M b (h t₁) (u t₁) (v t₁) (w t₁) (η t₁) := by
  have hz := fun t ht ↦ splitform_2D_SGN_periodic_hasDerivWithinAt hSBP
    (hh_d t ht) (hu_d t ht) (hv_d t ht) (hw_d t ht) (hη_d t ht) (hSGN t ht) (hh t ht)
  exact ⟨eq_of_hasDerivWithinAt_zero hI (fun t ht ↦ (hz t ht).1) ht₁ ht₂,
    eq_of_hasDerivWithinAt_zero hI (fun t ht ↦ (hz t ht).2) ht₁ ht₂⟩

/-- Positive-depth specialization of `splitform_2D_SGN_periodic` when $h_i(t) > 0$ on $I$. -/
theorem splitform_2D_SGN_periodic_pos {g lam : ℝ} {Dx Dy M : Matrix ι ι ℝ}
    (hSBP : IsPeriodic2DSBPOperator Dx Dy M) {b : ι → ℝ}
    {h u v w η ht ut vt wt ηt : ℝ → ι → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hh_d : ∀ t ∈ I, ∀ i, HasDerivWithinAt (fun τ ↦ h τ i) (ht t i) I t)
    (hu_d : ∀ t ∈ I, ∀ i, HasDerivWithinAt (fun τ ↦ u τ i) (ut t i) I t)
    (hv_d : ∀ t ∈ I, ∀ i, HasDerivWithinAt (fun τ ↦ v τ i) (vt t i) I t)
    (hw_d : ∀ t ∈ I, ∀ i, HasDerivWithinAt (fun τ ↦ w τ i) (wt t i) I t)
    (hη_d : ∀ t ∈ I, ∀ i, HasDerivWithinAt (fun τ ↦ η τ i) (ηt t i) I t)
    (hSGN : ∀ t ∈ I, SatisfiesPeriodicSGNAt g lam Dx Dy b
      (h t) (u t) (v t) (w t) (η t) (ht t) (ut t) (vt t) (wt t) (ηt t))
    (hh_pos : ∀ t ∈ I, ∀ i, 0 < h t i) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    discreteMass M (h t₂) = discreteMass M (h t₁) ∧
      discreteEnergy g lam M b (h t₂) (u t₂) (v t₂) (w t₂) (η t₂) =
        discreteEnergy g lam M b (h t₁) (u t₁) (v t₁) (w t₁) (η t₁) := by
  exact splitform_2D_SGN_periodic hSBP hI hh_d hu_d hv_d hw_d hη_d hSGN
    (fun t ht i ↦ (hh_pos t ht i).ne') ht₁ ht₂

/-- Compact-interval specialization of `splitform_2D_SGN_periodic` on $[t_0, T]$. -/
theorem splitform_2D_SGN_periodic_Icc {g lam : ℝ} {Dx Dy M : Matrix ι ι ℝ}
    (hSBP : IsPeriodic2DSBPOperator Dx Dy M) {b : ι → ℝ}
    {h u v w η ht ut vt wt ηt : ℝ → ι → ℝ} {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    (hh_d : ∀ t ∈ Set.Icc t₀ T, ∀ i, HasDerivWithinAt (fun τ ↦ h τ i) (ht t i) (Set.Icc t₀ T) t)
    (hu_d : ∀ t ∈ Set.Icc t₀ T, ∀ i, HasDerivWithinAt (fun τ ↦ u τ i) (ut t i) (Set.Icc t₀ T) t)
    (hv_d : ∀ t ∈ Set.Icc t₀ T, ∀ i, HasDerivWithinAt (fun τ ↦ v τ i) (vt t i) (Set.Icc t₀ T) t)
    (hw_d : ∀ t ∈ Set.Icc t₀ T, ∀ i, HasDerivWithinAt (fun τ ↦ w τ i) (wt t i) (Set.Icc t₀ T) t)
    (hη_d : ∀ t ∈ Set.Icc t₀ T, ∀ i, HasDerivWithinAt (fun τ ↦ η τ i) (ηt t i) (Set.Icc t₀ T) t)
    (hSGN : ∀ t ∈ Set.Icc t₀ T, SatisfiesPeriodicSGNAt g lam Dx Dy b
      (h t) (u t) (v t) (w t) (η t) (ht t) (ut t) (vt t) (wt t) (ηt t))
    (hh : ∀ t ∈ Set.Icc t₀ T, ∀ i, h t i ≠ 0) :
    discreteMass M (h T) = discreteMass M (h t₀) ∧
      discreteEnergy g lam M b (h T) (u T) (v T) (w T) (η T) =
        discreteEnergy g lam M b (h t₀) (u t₀) (v t₀) (w t₀) (η t₀) := by
  exact splitform_2D_SGN_periodic hSBP (convex_Icc t₀ T) hh_d hu_d hv_d hw_d hη_d hSGN hh
    (Set.left_mem_Icc.mpr ht₀T) (Set.right_mem_Icc.mpr ht₀T)

/-- Global-in-time specialization of `splitform_2D_SGN_periodic` on $\mathbb{R}$. -/
theorem splitform_2D_SGN_periodic_global {g lam : ℝ} {Dx Dy M : Matrix ι ι ℝ}
    (hSBP : IsPeriodic2DSBPOperator Dx Dy M) {b : ι → ℝ} {h u v w η ht ut vt wt ηt : ℝ → ι → ℝ}
    (hh_d : ∀ t i, HasDerivAt (fun τ ↦ h τ i) (ht t i) t)
    (hu_d : ∀ t i, HasDerivAt (fun τ ↦ u τ i) (ut t i) t)
    (hv_d : ∀ t i, HasDerivAt (fun τ ↦ v τ i) (vt t i) t)
    (hw_d : ∀ t i, HasDerivAt (fun τ ↦ w τ i) (wt t i) t)
    (hη_d : ∀ t i, HasDerivAt (fun τ ↦ η τ i) (ηt t i) t)
    (hSGN : ∀ t, SatisfiesPeriodicSGNAt g lam Dx Dy b
      (h t) (u t) (v t) (w t) (η t) (ht t) (ut t) (vt t) (wt t) (ηt t))
    (hh : ∀ t i, h t i ≠ 0) (t₁ t₂ : ℝ) :
    discreteMass M (h t₂) = discreteMass M (h t₁) ∧
      discreteEnergy g lam M b (h t₂) (u t₂) (v t₂) (w t₂) (η t₂) =
        discreteEnergy g lam M b (h t₁) (u t₁) (v t₁) (w t₁) (η t₁) := by
  exact splitform_2D_SGN_periodic hSBP convex_univ
    (fun t _ i ↦ (hh_d t i).hasDerivWithinAt) (fun t _ i ↦ (hu_d t i).hasDerivWithinAt)
    (fun t _ i ↦ (hv_d t i).hasDerivWithinAt) (fun t _ i ↦ (hw_d t i).hasDerivWithinAt)
    (fun t _ i ↦ (hη_d t i).hasDerivWithinAt)
    (fun t _ ↦ hSGN t) (fun t _ i ↦ hh t i) (Set.mem_univ t₁) (Set.mem_univ t₂)

/-! ### Section 4.1.4: Shallow-Water Limit ($\lambda = 0$, $w = 0$) -/

/-- At $\lambda = 0$ and $w = 0$, `discreteEnergy` reduces to `discreteShallowWaterEnergy`. -/
@[simp, grind =]
theorem discreteEnergy_shallowWater_limit (g : ℝ) (M : Matrix ι ι ℝ) (b h u v η : ι → ℝ) :
    discreteEnergy g 0 M b h u v 0 η = discreteShallowWaterEnergy g M b h u v := by
  rw [discreteEnergy_def, discreteShallowWaterEnergy_def, nodalEnergy_shallowWater_limit]

/-- At $\lambda = 0$, any state satisfying `SatisfiesPeriodicSGNAt` satisfies
`SatisfiesPeriodicShallowWaterAt` on $(h, u, v)$. -/
theorem SatisfiesPeriodicSGNAt.toShallowWater {g : ℝ} {Dx Dy : Matrix ι ι ℝ}
    {b h u v w η ht ut vt wt ηt : ι → ℝ}
    (hSGN : SatisfiesPeriodicSGNAt g 0 Dx Dy b h u v w η ht ut vt wt ηt) :
    SatisfiesPeriodicShallowWaterAt g Dx Dy b h u v ht ut vt := by
  rcases (satisfiesPeriodicSGNAt_iff g 0 Dx Dy b h u v w η ht ut vt wt ηt).mp hSGN with
    ⟨h1, h2, h3, _, _⟩
  rw [momentumSplitX_def, nonHydrostaticMomSplit_zero_lam, add_zero] at h2
  rw [momentumSplitY_def, nonHydrostaticMomSplit_zero_lam, add_zero] at h3
  exact (satisfiesPeriodicShallowWaterAt_iff g Dx Dy b h u v ht ut vt).mpr ⟨h1, h2, h3⟩

/-- At $\lambda = 0$, $w = 0$, and $w_t = 0$, `SatisfiesPeriodicSGNAt` is equivalent to
`SatisfiesPeriodicShallowWaterAt` coupled with passive $\eta$-transport. -/
theorem satisfiesPeriodicSGNAt_zero_lam_iff (g : ℝ) (Dx Dy : Matrix ι ι ℝ)
    (b h u v η ht ut vt ηt : ι → ℝ) :
    SatisfiesPeriodicSGNAt g 0 Dx Dy b h u v 0 η ht ut vt 0 ηt ↔
      SatisfiesPeriodicShallowWaterAt g Dx Dy b h u v ht ut vt ∧
        ηt + etaTransportSplit Dx Dy b u v η = 0 := by
  rw [satisfiesPeriodicSGNAt_iff, satisfiesPeriodicShallowWaterAt_iff,
    momentumSplitX_def, momentumSplitY_def]
  simp only [nonHydrostaticMomSplit_zero_lam, add_zero]
  have hw_eq : (h * (0 : ι → ℝ) + verticalMomSplit Dx Dy h u v 0 =
      fun i ↦ (0 : ℝ) * (1 - η i / h i)) := by
    ext i; simp [verticalMomSplit_apply, mul_zero (h * u), mul_zero (h * v)]
  simp only [hw_eq, true_and, and_assoc]

/-- Conservation of discrete water mass and discrete shallow-water energy for solutions of the
periodic 2D shallow-water split-form semidiscretization obtained in the $\lambda = 0$ limit. -/
theorem periodic_shallowWater_conservation {g : ℝ} {Dx Dy M : Matrix ι ι ℝ}
    (hSBP : IsPeriodic2DSBPOperator Dx Dy M) {b : ι → ℝ} {h u v ht ut vt : ℝ → ι → ℝ}
    {I : Set ℝ} (hI : Convex ℝ I)
    (hh_d : ∀ t ∈ I, ∀ i, HasDerivWithinAt (fun τ ↦ h τ i) (ht t i) I t)
    (hu_d : ∀ t ∈ I, ∀ i, HasDerivWithinAt (fun τ ↦ u τ i) (ut t i) I t)
    (hv_d : ∀ t ∈ I, ∀ i, HasDerivWithinAt (fun τ ↦ v τ i) (vt t i) I t)
    (hSW : ∀ t ∈ I, SatisfiesPeriodicShallowWaterAt g Dx Dy b
      (h t) (u t) (v t) (ht t) (ut t) (vt t))
    (hh : ∀ t ∈ I, ∀ i, h t i ≠ 0) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    discreteMass M (h t₂) = discreteMass M (h t₁) ∧
      discreteShallowWaterEnergy g M b (h t₂) (u t₂) (v t₂) =
        discreteShallowWaterEnergy g M b (h t₁) (u t₁) (v t₁) := by
  have hz : ∀ t ∈ I, HasDerivWithinAt (fun τ ↦ discreteMass M (h τ)) 0 I t ∧
      HasDerivWithinAt (fun τ ↦ discreteShallowWaterEnergy g M b (h τ) (u τ) (v τ)) 0 I t := by
    intro t ht_mem
    let ηt₀ : ι → ℝ := -etaTransportSplit Dx Dy b (u t) (v t) 0
    let η_loc : ℝ → ι → ℝ := fun τ i ↦ (τ - t) * ηt₀ i
    have hη_at : η_loc t = 0 := by ext i; simp [η_loc]
    have hw_d : ∀ i, HasDerivWithinAt (fun _ : ℝ ↦ (0 : ι → ℝ) i) ((0 : ι → ℝ) i) I t :=
      fun _ ↦ hasDerivWithinAt_const t I 0
    have hη_d : ∀ i, HasDerivWithinAt (fun τ ↦ η_loc τ i) (ηt₀ i) I t := fun i ↦ by
      simpa [η_loc] using ((hasDerivWithinAt_id t I).sub_const t).mul_const (ηt₀ i)
    have hSGN_t : SatisfiesPeriodicSGNAt g 0 Dx Dy b
        (h t) (u t) (v t) 0 (η_loc t) (ht t) (ut t) (vt t) 0 ηt₀ := by
      rw [hη_at, satisfiesPeriodicSGNAt_zero_lam_iff]; exact ⟨hSW t ht_mem, neg_add_cancel _⟩
    simpa only [discreteEnergy_shallowWater_limit] using
      splitform_2D_SGN_periodic_hasDerivWithinAt hSBP
        (hh_d t ht_mem) (hu_d t ht_mem) (hv_d t ht_mem) hw_d hη_d hSGN_t (hh t ht_mem)
  exact ⟨eq_of_hasDerivWithinAt_zero hI (fun t ht ↦ (hz t ht).1) ht₁ ht₂,
    eq_of_hasDerivWithinAt_zero hI (fun t ht ↦ (hz t ht).2) ht₁ ht₂⟩

/-! ### Section 4.1.5: Picard--Lindelof Local Existence of Periodic Trajectories -/

/-- Explicit ODE right-hand side on `(Fin 5 → ι → ℝ)` representing $(h_t, u_t, v_t, w_t, \eta_t)$
for the periodic 2D hyperbolic SGN split-form semidiscretization when $h_i \ne 0$. -/
noncomputable def periodicSGNVectorField (g lam : ℝ) (Dx Dy : Matrix ι ι ℝ) (b : ι → ℝ)
    (q : Fin 5 → ι → ℝ) : Fin 5 → ι → ℝ
  | ⟨0, _⟩ => -periodicContSplit Dx Dy (q 0) (q 1) (q 2)
  | ⟨1, _⟩ => -(momentumSplitX g lam Dx Dy b (q 0) (q 1) (q 2) (q 4)) / q 0
  | ⟨2, _⟩ => -(momentumSplitY g lam Dx Dy b (q 0) (q 1) (q 2) (q 4)) / q 0
  | ⟨3, _⟩ => (fun i ↦ lam * (1 - q 4 i / q 0 i) -
      verticalMomSplit Dx Dy (q 0) (q 1) (q 2) (q 3) i) / q 0
  | ⟨_ + 4, _⟩ => q 3 - etaTransportSplit Dx Dy b (q 1) (q 2) (q 4)

section VectorFieldApply

variable (g lam : ℝ) (Dx Dy : Matrix ι ι ℝ) (b : ι → ℝ) (q : Fin 5 → ι → ℝ)

@[simp, grind =]
theorem periodicSGNVectorField_zero :
    periodicSGNVectorField g lam Dx Dy b q 0 = -periodicContSplit Dx Dy (q 0) (q 1) (q 2) := by
  rfl

@[simp, grind =]
theorem periodicSGNVectorField_one :
    periodicSGNVectorField g lam Dx Dy b q 1 =
      -(momentumSplitX g lam Dx Dy b (q 0) (q 1) (q 2) (q 4)) / q 0 := by rfl

@[simp, grind =]
theorem periodicSGNVectorField_two :
    periodicSGNVectorField g lam Dx Dy b q 2 =
      -(momentumSplitY g lam Dx Dy b (q 0) (q 1) (q 2) (q 4)) / q 0 := by rfl

@[simp, grind =]
theorem periodicSGNVectorField_three :
    periodicSGNVectorField g lam Dx Dy b q 3 =
      (fun i ↦ lam * (1 - q 4 i / q 0 i) -
        verticalMomSplit Dx Dy (q 0) (q 1) (q 2) (q 3) i) / q 0 := by rfl

@[simp, grind =]
theorem periodicSGNVectorField_four :
    periodicSGNVectorField g lam Dx Dy b q 4 =
      q 3 - etaTransportSplit Dx Dy b (q 1) (q 2) (q 4) := by rfl

end VectorFieldApply

/-- Equivalence between `SatisfiesPeriodicSGNAt` and the explicit ODE system
`qt = periodicSGNVectorField g lam Dx Dy b q` whenever $q_0(i) \ne 0$ at every node $i$. -/
theorem satisfiesPeriodicSGNAt_iff_periodicSGNVectorField (g lam : ℝ) (Dx Dy : Matrix ι ι ℝ)
    (b : ι → ℝ) {q qt : Fin 5 → ι → ℝ} (hq : ∀ i, q 0 i ≠ 0) :
    SatisfiesPeriodicSGNAt g lam Dx Dy b
        (q 0) (q 1) (q 2) (q 3) (q 4) (qt 0) (qt 1) (qt 2) (qt 3) (qt 4) ↔
      qt = periodicSGNVectorField g lam Dx Dy b q := by
  let F := periodicSGNVectorField g lam Dx Dy b q
  have hrhs : (qt = F) ↔ qt 0 = F 0 ∧ qt 1 = F 1 ∧ qt 2 = F 2 ∧ qt 3 = F 3 ∧ qt 4 = F 4 := by
    refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨h0, h1, h2, h3, h4⟩; ext ⟨_ | _ | _ | _ | _ | n, hk⟩ i
    exacts [congr_fun h0 i, congr_fun h1 i, congr_fun h2 i, congr_fun h3 i, congr_fun h4 i,
      by omega]
  have hdiv : ∀ (a r c : ℝ), c ≠ 0 → (c * a + r = 0 ↔ a = -r / c) := fun a r c hc ↦
    ⟨fun h ↦ by rw [eq_div_iff hc]; linarith, fun h ↦ by have := (eq_div_iff hc).mp h; linarith⟩
  rw [satisfiesPeriodicSGNAt_iff, hrhs]
  simp only [F, periodicSGNVectorField_zero, periodicSGNVectorField_one,
    periodicSGNVectorField_two, periodicSGNVectorField_three, periodicSGNVectorField_four,
    funext_iff, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.div_apply,
    Pi.zero_apply]
  refine and_congr (forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
    (and_congr (forall_congr' fun i ↦ hdiv _ _ _ (hq i))
      (and_congr (forall_congr' fun i ↦ hdiv _ _ _ (hq i))
        (and_congr (forall_congr' fun i ↦ ⟨fun h ↦ by rw [eq_div_iff (hq i)]; linarith,
          fun h ↦ by have := (eq_div_iff (hq i)).mp h; linarith⟩)
          (forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩))))

/-- $C^1$ regularity of `periodicSGNVectorField` at any state $q_0$ with $q_0(0, i) \ne 0$. -/
theorem contDiffAt_periodicSGNVectorField (g lam : ℝ) (Dx Dy : Matrix ι ι ℝ) (b : ι → ℝ)
    {q₀ : Fin 5 → ι → ℝ} (hq₀ : ∀ i, q₀ 0 i ≠ 0) :
    ContDiffAt ℝ 1 (periodicSGNVectorField g lam Dx Dy b) q₀ := by
  rw [contDiffAt_pi]; intro k; rw [contDiffAt_pi]; intro i
  have hc : ∀ m j, ContDiffAt ℝ 1 (fun q : Fin 5 → ι → ℝ ↦ q m j) q₀ :=
    fun m j ↦ contDiffAt_pi.mp (contDiffAt_pi.mp contDiffAt_id m) j
  have hq0_sq : ∀ j, (q₀ 0 j) ^ 2 ≠ 0 := fun j ↦ pow_ne_zero 2 (hq₀ j)
  rcases k with ⟨_ | _ | _ | _ | n, hk⟩
  · have hk0 : (⟨0, hk⟩ : Fin 5) = 0 := rfl
    simp only [hk0, periodicSGNVectorField_zero, Pi.neg_apply, periodicContSplit_apply,
      Matrix.mulVec, dotProduct]; fun_prop
  · have hk1 : (⟨1, hk⟩ : Fin 5) = 1 := rfl
    simp only [hk1, periodicSGNVectorField_one, Pi.div_apply, Pi.neg_apply, momentumSplitX_def,
      Pi.add_apply, shallowWaterMomSplit_apply, nonHydrostaticMomSplit_apply, Matrix.mulVec,
      dotProduct, Pi.mul_apply, Pi.pow_apply]
    fun_prop (disch := solve | apply hq₀ | apply hq0_sq)
  · have hk2 : (⟨2, hk⟩ : Fin 5) = 2 := rfl
    simp only [hk2, periodicSGNVectorField_two, Pi.div_apply, Pi.neg_apply, momentumSplitY_def,
      Pi.add_apply, shallowWaterMomSplit_apply, nonHydrostaticMomSplit_apply, Matrix.mulVec,
      dotProduct, Pi.mul_apply, Pi.pow_apply]
    fun_prop (disch := solve | apply hq₀ | apply hq0_sq)
  · have hk3 : (⟨3, hk⟩ : Fin 5) = 3 := rfl
    simp only [hk3, periodicSGNVectorField_three, Pi.div_apply, verticalMomSplit_apply,
      Matrix.mulVec, dotProduct, Pi.mul_apply]; fun_prop (disch := apply hq₀)
  · obtain rfl : n = 0 := by omega
    have hk4 : (⟨4, hk⟩ : Fin 5) = 4 := rfl
    simp only [hk4, periodicSGNVectorField_four, Pi.sub_apply, etaTransportSplit_apply,
      Matrix.mulVec, dotProduct]; fun_prop

/-- Picard--Lindelof local existence of a smooth positive-depth periodic trajectory starting at
$(h_0, u_0, v_0, w_0, \eta_0)$ with $h_0 > 0$ and conserving discrete mass and energy on
$[-\varepsilon, \varepsilon]$. -/
theorem exists_periodic_sgn_trajectory {g lam : ℝ} {Dx Dy M : Matrix ι ι ℝ}
    (hSBP : IsPeriodic2DSBPOperator Dx Dy M) (b h₀ u₀ v₀ w₀ η₀ : ι → ℝ) (hh₀ : ∀ i, 0 < h₀ i) :
    ∃ ε > 0, ∃ h u v w η ht ut vt wt ηt : ℝ → ι → ℝ,
      (h 0 = h₀ ∧ u 0 = u₀ ∧ v 0 = v₀ ∧ w 0 = w₀ ∧ η 0 = η₀) ∧
      (∀ t ∈ Set.Icc (-ε) ε, ∀ i, 0 < h t i) ∧
      (∀ t ∈ Set.Icc (-ε) ε,
        (∀ i, HasDerivWithinAt (fun τ ↦ h τ i) (ht t i) (Set.Icc (-ε) ε) t) ∧
        (∀ i, HasDerivWithinAt (fun τ ↦ u τ i) (ut t i) (Set.Icc (-ε) ε) t) ∧
        (∀ i, HasDerivWithinAt (fun τ ↦ v τ i) (vt t i) (Set.Icc (-ε) ε) t) ∧
        (∀ i, HasDerivWithinAt (fun τ ↦ w τ i) (wt t i) (Set.Icc (-ε) ε) t) ∧
        (∀ i, HasDerivWithinAt (fun τ ↦ η τ i) (ηt t i) (Set.Icc (-ε) ε) t) ∧
        SatisfiesPeriodicSGNAt g lam Dx Dy b (h t) (u t) (v t) (w t) (η t)
          (ht t) (ut t) (vt t) (wt t) (ηt t)) ∧
      (∀ t ∈ Set.Icc (-ε) ε,
        discreteMass M (h t) = discreteMass M h₀ ∧
        discreteEnergy g lam M b (h t) (u t) (v t) (w t) (η t) =
          discreteEnergy g lam M b h₀ u₀ v₀ w₀ η₀) := by
  let q₀ : Fin 5 → ι → ℝ := packPeriodicSGNState h₀ u₀ v₀ w₀ η₀
  have hq₀_pos : ∀ i, 0 < q₀ 0 i := hh₀
  have hcd := contDiffAt_periodicSGNVectorField g lam Dx Dy b (fun i ↦ (hq₀_pos i).ne')
  obtain ⟨ε₁, hε₁, _, r, _, _, _, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hcd
  obtain ⟨α, hα0, hα_deriv⟩ :=
    (hPL 0).exists_eq_forall_mem_Icc_hasDerivWithinAt (Metric.mem_closedBall_self r.coe_nonneg)
  simp only [zero_sub, zero_add] at hα0 hα_deriv
  have hcont0 : ContinuousAt α 0 :=
    (hα_deriv 0 ⟨by linarith, by linarith⟩).continuousWithinAt.continuousAt
      (Icc_mem_nhds (neg_lt_zero.mpr hε₁) hε₁)
  have hU_open : IsOpen {q : Fin 5 → ι → ℝ | ∀ i : ι, 0 < q 0 i} := by
    have hset : {q : Fin 5 → ι → ℝ | ∀ i : ι, 0 < q 0 i} =
        ⋂ i : ι, {q : Fin 5 → ι → ℝ | 0 < q 0 i} := by ext q; simp
    rw [hset]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const ((continuous_apply i).comp (continuous_apply 0))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont0.preimage_mem_nhds (hU_open.mem_nhds (by simpa [hα0] using hq₀_pos)))
  let ε : ℝ := min ε₁ (δ / 2)
  have hε : 0 < ε := lt_min hε₁ (half_pos hδ)
  have hsub : Set.Icc (-ε) ε ⊆ Set.Icc (-ε₁) ε₁ :=
    Set.Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hpos : ∀ t ∈ Set.Icc (-ε) ε, ∀ i, 0 < α t 0 i := fun t ht ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.mpr ht).trans_lt ((min_le_right ε₁ (δ / 2)).trans_lt (half_lt_self hδ))
  let qt : ℝ → Fin 5 → ι → ℝ := fun t ↦ periodicSGNVectorField g lam Dx Dy b (α t)
  have hcomp : ∀ t ∈ Set.Icc (-ε) ε, ∀ (k : Fin 5) (i : ι),
      HasDerivWithinAt (fun τ ↦ α τ k i) (qt t k i) (Set.Icc (-ε) ε) t := by
    intro t ht k i
    have hαk : HasDerivWithinAt (fun τ ↦ α τ k) (qt t k) (Set.Icc (-ε) ε) t :=
      hasDerivWithinAt_pi.mp ((hα_deriv t (hsub ht)).mono hsub) k
    exact hasDerivWithinAt_pi.mp hαk i
  have hSGN_on : ∀ t ∈ Set.Icc (-ε) ε, SatisfiesPeriodicSGNAt g lam Dx Dy b
      (α t 0) (α t 1) (α t 2) (α t 3) (α t 4)
      (qt t 0) (qt t 1) (qt t 2) (qt t 3) (qt t 4) := fun t ht ↦
    (satisfiesPeriodicSGNAt_iff_periodicSGNVectorField g lam Dx Dy b
      (fun i ↦ (hpos t ht i).ne')).mpr rfl
  have hinit : α 0 0 = h₀ ∧ α 0 1 = u₀ ∧ α 0 2 = v₀ ∧ α 0 3 = w₀ ∧ α 0 4 = η₀ := by
    rw [hα0]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-ε) ε := ⟨by linarith, by linarith⟩
  refine ⟨ε, hε, (fun t ↦ α t 0), (fun t ↦ α t 1), (fun t ↦ α t 2), (fun t ↦ α t 3),
    (fun t ↦ α t 4), (fun t ↦ qt t 0), (fun t ↦ qt t 1), (fun t ↦ qt t 2),
    (fun t ↦ qt t 3), (fun t ↦ qt t 4), hinit, hpos,
    fun t ht ↦ ⟨hcomp t ht 0, hcomp t ht 1, hcomp t ht 2, hcomp t ht 3, hcomp t ht 4,
      hSGN_on t ht⟩, fun t ht ↦ ?_⟩
  have hcons := splitform_2D_SGN_periodic_pos hSBP (convex_Icc (-ε) ε)
    (fun s hs ↦ hcomp s hs 0) (fun s hs ↦ hcomp s hs 1) (fun s hs ↦ hcomp s hs 2)
    (fun s hs ↦ hcomp s hs 3) (fun s hs ↦ hcomp s hs 4) hSGN_on hpos h0_mem ht
  rcases hinit with ⟨hh0_eq, hu0_eq, hv0_eq, hw0_eq, hη0_eq⟩
  rwa [hh0_eq, hu0_eq, hv0_eq, hw0_eq, hη0_eq] at hcons

end Grid

open scoped Kronecker in
/-- Mass and energy conservation on a 2D Kronecker tensor-product periodic grid constructed from
two 1D periodic first-derivative SBP operators with diagonal mass matrices. -/
theorem splitform_2D_SGN_periodic_kronecker {Nx Ny : ℕ} {x : Fin Nx → ℝ} {y : Fin Ny → ℝ}
    {Dx Mx : Matrix (Fin Nx) (Fin Nx) ℝ} {Dy My : Matrix (Fin Ny) (Fin Ny) ℝ}
    (hx : IsPeriodicFirstDerivSBPOperator x Dx Mx) (hMx : Mx.IsDiag)
    (hy : IsPeriodicFirstDerivSBPOperator y Dy My) (hMy : My.IsDiag)
    {g lam : ℝ} {b : Fin Nx × Fin Ny → ℝ}
    {h u v w η ht ut vt wt ηt : ℝ → Fin Nx × Fin Ny → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hh_d : ∀ t ∈ I, ∀ i, HasDerivWithinAt (fun τ ↦ h τ i) (ht t i) I t)
    (hu_d : ∀ t ∈ I, ∀ i, HasDerivWithinAt (fun τ ↦ u τ i) (ut t i) I t)
    (hv_d : ∀ t ∈ I, ∀ i, HasDerivWithinAt (fun τ ↦ v τ i) (vt t i) I t)
    (hw_d : ∀ t ∈ I, ∀ i, HasDerivWithinAt (fun τ ↦ w τ i) (wt t i) I t)
    (hη_d : ∀ t ∈ I, ∀ i, HasDerivWithinAt (fun τ ↦ η τ i) (ηt t i) I t)
    (hSGN : ∀ t ∈ I, SatisfiesPeriodicSGNAt g lam
      (Dx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ Dy)
      b (h t) (u t) (v t) (w t) (η t) (ht t) (ut t) (vt t) (wt t) (ηt t))
    (hh : ∀ t ∈ I, ∀ i, h t i ≠ 0) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    discreteMass (Mx ⊗ₖ My) (h t₂) = discreteMass (Mx ⊗ₖ My) (h t₁) ∧
      discreteEnergy g lam (Mx ⊗ₖ My) b (h t₂) (u t₂) (v t₂) (w t₂) (η t₂) =
        discreteEnergy g lam (Mx ⊗ₖ My) b (h t₁) (u t₁) (v t₁) (w t₁) (η t₁) := by
  exact splitform_2D_SGN_periodic (isPeriodic2DSBPOperator_kronecker hx hMx hy hMy) hI
    hh_d hu_d hv_d hw_d hη_d hSGN hh ht₁ ht₂

end Papers.arxiv_2601_02540
