module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Komech, E. A. Kopylova, "On
   single-frequency asymptotics for the Maxwell-Bloch equations: mixed states",
   arXiv:2603.18772v5, https://arxiv.org/abs/2603.18772v5. Original paper copyright (c) 2026
   A. I. Komech, E. A. Kopylova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2603_18772.WellPosedness

import PaperLib.Analysis.Matrix.RealSchur
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Short-Time Asymptotics and Interaction Picture of the Maxwell–Bloch Equations

Formalization of the short-time single-frequency estimate (`\eqref{intriad0}`) in Section 1 and
the interaction-picture transformation (`\label{sav}`, `\eqref{systu}`–`\eqref{fg}`) in Section 3
of Komech and Kopylova, *On single-frequency asymptotics for the Maxwell–Bloch equations: mixed
states* (`arXiv:2603.18772`).

## Main declarations

- `short_time_maxwell_asymptotics`: $O(|p|^{1/2})$ asymptotics on $[0, |p|^{-1/2}]$ with fixed
  coupling ratio $p/\gamma = r \neq 0$ (`\eqref{intriad0}`).
- `expVMat`, `expVMat_eq_matrix_of`, `expVVec`, `hasDerivAt_expVVec`: the rotation group
  $e^{V_\omega t}$ and its explicit trigonometric formula (`\eqref{enu2}`).
- `toInteraction`, `fromInteraction`, `interactionMaxwellField`, `interactionBlochField`,
  `interactionField`, `IsInteractionODESol`, `isBlochMBESol_iff_isInteractionODESol`: interaction
  picture equivalence (`\eqref{intr}`, `\eqref{systim}`, `\eqref{perN}`, `\eqref{fg}`).

## Source correspondence

- §1 (`\eqref{intriad0}`): `short_time_maxwell_asymptotics`.
- §3 (`\label{sav}`, `\eqref{systu}`–`\eqref{fg}`): `expVMat_eq_matrix_of`, `expVVec`,
  `unperturbed_sol_hasDerivAt`, `toInteraction`, `fromInteraction`, `interactionField`,
  `IsInteractionODESol`, `isBlochMBESol_iff_isInteractionODESol`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ComplexOrder Matrix RealInnerProductSpace

namespace Papers.arxiv_2603_18772

private lemma euclid3_ext {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma exp_neg_I_mul_ofReal (w t : ℝ) :
    Complex.exp (-Complex.I * (w : ℂ) * (t : ℂ)) =
      (Real.cos (w * t) : ℂ) - Complex.I * (Real.sin (w * t) : ℂ) := by
  have h : -Complex.I * (w : ℂ) * (t : ℂ) = ((-(w * t) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma exp_pos_I_mul_ofReal (w t : ℝ) :
    Complex.exp (Complex.I * (w : ℂ) * (t : ℂ)) =
      (Real.cos (w * t) : ℂ) + Complex.I * (Real.sin (w * t) : ℂ) := by
  have h : Complex.I * (w : ℂ) * (t : ℂ) = ((w * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I]
  push_cast; ring

/-! ### 1. Short-Time Asymptotics (`\eqref{intriad0}`) -/

section ShortTimeAsymptotics

/-- Short-time single-frequency asymptotics (`\eqref{intriad0}`): for fixed `(Omega, omega, c)`,
nonzero ratio `r = p / gamma`, arbitrary `hbar > 0`, arbitrary pumping `Ae`, and fixed initial
`(M₀, S₀)`, `‖M(t) - e^{-i Ω t} M₀‖ ≤ C √|p|` for all `t ∈ [0, |p|^{-1/2}]` and `0 < |p| ≤ p₀`. -/
theorem short_time_maxwell_asymptotics
    (Omega omega c r p₀ : ℝ)
    (hOmega : 0 < Omega) (homega : 0 < omega) (hc : 0 < c)
    (hr : r ≠ 0) (hp₀ : 0 < p₀)
    (M₀ : ℂ) (S₀ : EuclideanSpace ℝ (Fin 3)) (Ae : ℝ → ℝ) :
    ∃ C > 0, ∀ P : MBEParams,
      P.Omega = Omega → P.omega = omega → P.c = c →
      P.ratio = r → P.p ≠ 0 → |P.p| ≤ p₀ →
      ∀ M : ℝ → ℂ, ∀ S : ℝ → EuclideanSpace ℝ (Fin 3),
        IsBlochMBESol P Ae M S → M 0 = M₀ → S 0 = S₀ →
        ∀ t ∈ Icc (0 : ℝ) (Real.sqrt |P.p|)⁻¹,
          ‖M t - Complex.exp (-Complex.I * (Omega : ℂ) * (t : ℂ)) * M₀‖ ≤
            C * Real.sqrt |P.p| := by
  let gamma0 : ℝ := p₀ / |r|
  let a1 : ℝ := (1 / 4 : ℝ) * min 1 (Omega ^ 2)
  let a2 : ℝ := (3 / 4 : ℝ) * max 1 (Omega ^ 2)
  let dRat : ℝ := (2 * (c * omega) ^ 2 + 1) * 6 *
    (Omega ^ 2 + gamma0 ^ 2 + Omega * gamma0) / Omega ^ 2
  let RM : ℝ := Real.sqrt (max 1 (1 / Omega ^ 2) *
    ((a2 * (MBEParams.maxwellA M₀ ^ 2 + (Omega * M₀.im) ^ 2) +
      ‖S₀‖ ^ 2 * dRat * r ^ 2) / a1))
  let C : ℝ := RM / |r| + (c * omega / Omega) * ‖S₀‖ + p₀
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun P hO hom hc' hr_eq hp_ne hp_le M S hSol hM0 hS0 t ht ↦ ?_⟩
  have hr_abs : 0 < |r| := abs_pos.mpr hr
  have hg_eq : P.gamma = |P.p| / |r| := by
    have h1 : |P.p| / P.gamma = |r| := by
      rw [← abs_of_pos P.gamma_pos, ← abs_div, ← P.ratio_def, hr_eq]
    rw [div_eq_iff P.gamma_pos.ne'] at h1
    rw [eq_div_iff hr_abs.ne']; linarith
  have hg_le : P.gamma ≤ gamma0 := by
    rw [hg_eq]; exact div_le_div_of_nonneg_right hp_le hr_abs.le
  have hM_bound : ∀ s ∈ Ici (0 : ℝ), ‖M s‖ ≤ RM := fun s hs ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq := hSol.maxwell_norm_sq_le hs
    have hrat := P.lyap_ratio_bound_uniform hg_le
    have ha1 : P.lyapA1 = a1 := by simp [MBEParams.lyapA1_def, hO, a1]
    have ha2 : P.lyapA2 = a2 := by simp [MBEParams.lyapA2_def, hO, a2]
    have hB0 : P.maxwellB (M 0) = Omega * M₀.im := by
      simp [MBEParams.maxwellB_apply, hO, hM0]
    have hdRat : P.lyapD / P.lyapB ≤ dRat := by
      simpa [hO, hom, hc', gamma0, dRat] using hrat
    rw [hO, ha1, ha2, hB0, hM0, hS0, hr_eq] at hsq
    refine hsq.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity))
    have hs2 : 0 ≤ ‖S₀‖ ^ 2 := sq_nonneg _
    have hr2 : 0 ≤ r ^ 2 := sq_nonneg _
    gcongr
  let Z : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (Omega : ℂ) * (s : ℂ)) * M s
  have hZ_deriv : ∀ s ∈ Ici (0 : ℝ), ‖(-Complex.I * (P.gamma : ℂ) * ((M s).im : ℂ) +
      Complex.I * (P.c : ℂ) * (P.kappa : ℂ) * ((S s 1 : ℝ) : ℂ) / (P.Omega : ℂ))‖ ≤
      C * |P.p| := fun s hs ↦ by
    have ht1 : ‖-Complex.I * (P.gamma : ℂ) * ((M s).im : ℂ)‖ ≤ RM / |r| * |P.p| := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg P.gamma_pos.le, Real.norm_eq_abs, hg_eq]
      calc (|P.p| / |r|) * |(M s).im| ≤ (|P.p| / |r|) * ‖M s‖ :=
            mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by positivity)
        _ ≤ (|P.p| / |r|) * RM :=
            mul_le_mul_of_nonneg_left (hM_bound s hs) (by positivity)
        _ = RM / |r| * |P.p| := by ring
    have ht2 : ‖Complex.I * (P.c : ℂ) * (P.kappa : ℂ) * ((S s 1 : ℝ) : ℂ) / (P.Omega : ℂ)‖ ≤
        (c * omega / Omega) * ‖S₀‖ * |P.p| := by
      have hS1 : |S s 1| ≤ ‖S₀‖ := (PiLp.norm_apply_le (S s) 1).trans
        (le_of_eq ((hSol.norm_S_const hs).trans (congrArg norm hS0)))
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos P.c_pos, abs_of_pos P.Omega_pos, P.kappa_def, abs_mul,
        abs_of_pos P.omega_pos, hO, hc', hom]
      calc c * (|P.p| * omega) * |S s 1| / Omega
          ≤ c * (|P.p| * omega) * ‖S₀‖ / Omega := by gcongr
        _ = (c * omega / Omega) * ‖S₀‖ * |P.p| := by ring
    have htri := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    have hle : RM / |r| * |P.p| + (c * omega / Omega) * ‖S₀‖ * |P.p| ≤ C * |P.p| := by
      dsimp only [C]; nlinarith [abs_nonneg P.p]
    exact htri.trans hle
  have hZ_bound : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt Z
      (Complex.exp (Complex.I * (Omega : ℂ) * (s : ℂ)) *
        (-Complex.I * (P.gamma : ℂ) * ((M s).im : ℂ) +
          Complex.I * (P.c : ℂ) * (P.kappa : ℂ) * ((S s 1 : ℝ) : ℂ) / (P.Omega : ℂ)))
      (Ici 0) s := fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun u : ℝ ↦ Complex.exp (Complex.I * (Omega : ℂ) * (u : ℂ)))
        (Complex.exp (Complex.I * (Omega : ℂ) * (s : ℂ)) * (Complex.I * (Omega : ℂ)))
        (Ici 0) s := by
      have hlin : HasDerivAt (fun u : ℝ ↦ Complex.I * (Omega : ℂ) * (u : ℂ))
          (Complex.I * (Omega : ℂ)) s := by
        simpa using ((hasDerivAt_id s).ofReal_comp.const_mul (Complex.I * (Omega : ℂ)))
      exact (hlin.cexp).hasDerivWithinAt
    refine (hexp.fun_mul (hSol.hasDerivWithinAt_M hs)).congr_deriv ?_
    rw [hO]; ring
  have hZ_diff : ‖Z t - Z 0‖ ≤ C * |P.p| * ‖t - 0‖ := by
    refine (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Z)
      (f' := fun s ↦ Complex.exp (Complex.I * (Omega : ℂ) * (s : ℂ)) *
        (-Complex.I * (P.gamma : ℂ) * ((M s).im : ℂ) +
          Complex.I * (P.c : ℂ) * (P.kappa : ℂ) * ((S s 1 : ℝ) : ℂ) / (P.Omega : ℂ)))
      hZ_bound (fun s hs ↦ by
        rw [norm_mul,
          show Complex.I * (Omega : ℂ) * (s : ℂ) = ((Omega * s : ℝ) : ℂ) * Complex.I
            by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact hZ_deriv s hs)
      (le_rfl : (0 : ℝ) ∈ Ici 0) ht.1
  have heq : M t - Complex.exp (-Complex.I * (Omega : ℂ) * (t : ℂ)) * M₀ =
      Complex.exp (-Complex.I * (Omega : ℂ) * (t : ℂ)) * (Z t - Z 0) := by
    dsimp only [Z]
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hM0, mul_sub, ← mul_assoc,
      ← Complex.exp_add]
    have hexp0 : -Complex.I * (Omega : ℂ) * (t : ℂ) + Complex.I * (Omega : ℂ) * (t : ℂ) = 0 := by
      ring
    rw [hexp0, Complex.exp_zero, one_mul]
  rw [heq, norm_mul, show -Complex.I * (Omega : ℂ) * (t : ℂ) =
      ((-(Omega * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  have hp_pos : 0 < |P.p| := abs_pos.mpr hp_ne
  have hrt_pos : 0 < Real.sqrt |P.p| := Real.sqrt_pos.mpr hp_pos
  have hpt : |P.p| * ‖t - 0‖ ≤ Real.sqrt |P.p| := by
    rw [sub_zero, Real.norm_of_nonneg ht.1]
    calc |P.p| * t ≤ |P.p| * (Real.sqrt |P.p|)⁻¹ :=
          mul_le_mul_of_nonneg_left ht.2 hp_pos.le
      _ = (Real.sqrt |P.p| * Real.sqrt |P.p|) * (Real.sqrt |P.p|)⁻¹ := by
          rw [Real.mul_self_sqrt hp_pos.le]
      _ = Real.sqrt |P.p| := mul_inv_cancel_right₀ hrt_pos.ne' _
  calc ‖Z t - Z 0‖ ≤ C * |P.p| * ‖t - 0‖ := hZ_diff
    _ = C * (|P.p| * ‖t - 0‖) := by ring
    _ ≤ C * Real.sqrt |P.p| := mul_le_mul_of_nonneg_left hpt hC.le

end ShortTimeAsymptotics

/-! ### 2. Rotation Group `expVMat` and Interaction Picture (Section 3) -/

section InteractionPicture

private def fin2SumFin1Equiv : Fin 2 ⊕ Fin 1 ≃ Fin 3 where
  toFun
    | .inl 0 => 0
    | .inl 1 => 1
    | .inr 0 => 2
  invFun
    | 0 => .inl 0
    | 1 => .inl 1
    | 2 => .inr 0
  left_inv x := by
    rcases x with i | j
    · fin_cases i <;> rfl
    · fin_cases j; rfl
  right_inv i := by fin_cases i <;> rfl

/-- The $3 \times 3$ rotation matrix $e^{V_\omega t} = \exp(t V_\omega)$ (`\eqref{enu2}`). -/
noncomputable def expVMat (w t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  NormedSpace.exp (t • vMat w)

lemma expVMat_def (w t : ℝ) : expVMat w t = NormedSpace.exp (t • vMat w) := rfl

/-- Explicit trigonometric block formula for $e^{V_\omega t}$ (`\eqref{enu2}`). -/
theorem expVMat_eq_matrix_of (w t : ℝ) :
    expVMat w t = Matrix.of
      ![![Real.cos (w * t), Real.sin (w * t), 0],
        ![-Real.sin (w * t), Real.cos (w * t), 0],
        ![0, 0, 1]] := by
  let B := Matrix.fromBlocks (Matrix.rotGen2 (-(w * t))) (0 : Matrix (Fin 2) (Fin 1) ℝ)
    (0 : Matrix (Fin 1) (Fin 2) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)
  have hmat : t • vMat w = Matrix.reindex fin2SumFin1Equiv fin2SumFin1Equiv B := by
    rw [vMat_eq_matrix_of]
    dsimp only [B]; rw [Matrix.rotGen2_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      dsimp [fin2SumFin1Equiv] <;> simp <;> ring
  have hexp_re : NormedSpace.exp (Matrix.reindex fin2SumFin1Equiv fin2SumFin1Equiv B) =
      Matrix.reindex fin2SumFin1Equiv fin2SumFin1Equiv (NormedSpace.exp B) := by
    ext i j
    refine Matrix.exp_apply_eq_of_forall_pow_apply_eq
      (Matrix.reindex fin2SumFin1Equiv fin2SumFin1Equiv B) B i j
      (fin2SumFin1Equiv.symm i) (fin2SumFin1Equiv.symm j) fun k ↦
        congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j)
          ((Matrix.reindexRingEquiv ℝ fin2SumFin1Equiv).map_pow B k).symm
  have hexp_B : NormedSpace.exp B =
      Matrix.fromBlocks (NormedSpace.exp (Matrix.rotGen2 (-(w * t)))) 0 0 1 := by
    dsimp only [B]
    rw [Matrix.exp_fromBlocks_diagonal, NormedSpace.exp_zero]
  rw [expVMat_def, hmat, hexp_re, hexp_B, Matrix.exp_rotGen2, Real.cos_neg, Real.sin_neg, neg_neg]
  ext i j; fin_cases i <;> fin_cases j <;> dsimp [fin2SumFin1Equiv] <;> simp

@[simp] lemma expVMat_zero (w : ℝ) : expVMat w 0 = 1 := by
  simp [expVMat_def]

lemma expVMat_add (w s t : ℝ) : expVMat w (s + t) = expVMat w s * expVMat w t := by
  rw [expVMat_def, expVMat_def, expVMat_def, add_smul]
  exact Matrix.exp_add_of_commute (s • vMat w) (t • vMat w)
    (((Commute.refl (vMat w)).smul_left s).smul_right t)

lemma expVMat_transpose (w t : ℝ) : (expVMat w t)ᵀ = expVMat w (-t) := by
  rw [expVMat_eq_matrix_of, expVMat_eq_matrix_of]
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] lemma expVMat_mul_neg (w t : ℝ) : expVMat w t * expVMat w (-t) = 1 := by
  rw [← expVMat_add, add_neg_cancel, expVMat_zero]

@[simp] lemma expVMat_neg_mul (w t : ℝ) : expVMat w (-t) * expVMat w t = 1 := by
  rw [← expVMat_add, neg_add_cancel, expVMat_zero]

/-- Rotation action $S \mapsto e^{V_\omega t} S$ on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def expVVec (w t : ℝ) (S : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (expVMat w t *ᵥ S.ofLp)

lemma expVVec_def (w t : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    expVVec w t S = WithLp.toLp 2 (expVMat w t *ᵥ S.ofLp) := rfl

@[simp, grind =] lemma expVVec_apply_zero (w t : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    expVVec w t S 0 = Real.cos (w * t) * S 0 + Real.sin (w * t) * S 1 := by
  simp [expVVec_def, expVMat_eq_matrix_of, dotProduct, Fin.sum_univ_three]

@[simp, grind =] lemma expVVec_apply_one (w t : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    expVVec w t S 1 = -Real.sin (w * t) * S 0 + Real.cos (w * t) * S 1 := by
  simp [expVVec_def, expVMat_eq_matrix_of, dotProduct, Fin.sum_univ_three]

@[simp, grind =] lemma expVVec_apply_two (w t : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    expVVec w t S 2 = S 2 := by
  simp [expVVec_def, expVMat_eq_matrix_of, dotProduct, Fin.sum_univ_three]

@[simp] lemma expVVec_zero (w : ℝ) (S : EuclideanSpace ℝ (Fin 3)) : expVVec w 0 S = S := by
  refine euclid3_ext (by simp) (by simp) (by simp)

lemma expVVec_add (w s t : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    expVVec w (s + t) S = expVVec w s (expVVec w t S) := by
  refine euclid3_ext ?_ ?_ ?_
  · simp only [expVVec_apply_zero, expVVec_apply_one, mul_add, Real.cos_add, Real.sin_add]; ring
  · simp only [expVVec_apply_one, expVVec_apply_zero, mul_add, Real.cos_add, Real.sin_add]; ring
  · simp

@[simp] lemma expVVec_expVVec_neg (w t : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    expVVec w t (expVVec w (-t) S) = S := by
  rw [← expVVec_add, add_neg_cancel, expVVec_zero]

@[simp] lemma expVVec_neg_expVVec (w t : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    expVVec w (-t) (expVVec w t S) = S := by
  rw [← expVVec_add, neg_add_cancel, expVVec_zero]

lemma expVVec_sub (w t : ℝ) (S₁ S₂ : EuclideanSpace ℝ (Fin 3)) :
    expVVec w t (S₁ - S₂) = expVVec w t S₁ - expVVec w t S₂ := by
  refine euclid3_ext ?_ ?_ ?_
  · simp only [PiLp.sub_apply, expVVec_apply_zero]; ring
  · simp only [PiLp.sub_apply, expVVec_apply_one]; ring
  · simp only [PiLp.sub_apply, expVVec_apply_two]

@[simp] lemma norm_expVVec (w t : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    ‖expVVec w t S‖ = ‖S‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [expVVec_apply_zero, expVVec_apply_one, expVVec_apply_two]
  have hcs := Real.sin_sq_add_cos_sq (w * t)
  linear_combination (S 0 ^ 2 + S 1 ^ 2) * hcs

lemma hasDerivWithinAt_expVVec_curve {w : ℝ} {S : ℝ → EuclideanSpace ℝ (Fin 3)}
    {S' : EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} {t : ℝ} (hS : HasDerivWithinAt S S' s t) :
    HasDerivWithinAt (fun u ↦ expVVec w u (S u))
      (WithLp.toLp 2 (vMat w *ᵥ (expVVec w t (S t)).ofLp) + expVVec w t S') s t := by
  have hp (k : Fin 3) : HasDerivWithinAt (fun u ↦ S u k) (S' k) s t :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivWithinAt t hS
  have hwt : HasDerivWithinAt (fun u ↦ w * u) w s t := by
    simpa using ((hasDerivAt_id t).const_mul w).hasDerivWithinAt
  have hcos : HasDerivWithinAt (fun u ↦ Real.cos (w * u)) (-Real.sin (w * t) * w) s t :=
    (Real.hasDerivAt_cos (w * t)).comp_hasDerivWithinAt t hwt
  have hsin : HasDerivWithinAt (fun u ↦ Real.sin (w * u)) (Real.cos (w * t) * w) s t :=
    (Real.hasDerivAt_sin (w * t)).comp_hasDerivWithinAt t hwt
  have hpi : HasDerivWithinAt (fun u ↦ (expVVec w u (S u)).ofLp)
      (WithLp.toLp 2 (vMat w *ᵥ (expVVec w t (S t)).ofLp) + expVVec w t S').ofLp s t := by
    rw [hasDerivWithinAt_pi]; intro i; fin_cases i
    · refine (((hcos.fun_mul (hp 0)).fun_add (hsin.fun_mul (hp 1))).congr
        (fun u _ ↦ expVVec_apply_zero w u (S u))
        (expVVec_apply_zero w t (S t))).congr_deriv ?_
      simp [vMat_eq_matrix_of, dotProduct, Fin.sum_univ_three]; ring
    · refine (((hsin.neg.fun_mul (hp 0)).fun_add (hcos.fun_mul (hp 1))).congr
        (fun u _ ↦ expVVec_apply_one w u (S u))
        (expVVec_apply_one w t (S t))).congr_deriv ?_
      simp [vMat_eq_matrix_of, dotProduct, Fin.sum_univ_three]; ring
    · refine ((hp 2).congr (fun u _ ↦ expVVec_apply_two w u (S u))
        (expVVec_apply_two w t (S t))).congr_deriv ?_
      simp [vMat_eq_matrix_of, dotProduct, Fin.sum_univ_three]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivWithinAt t hpi

lemma hasDerivAt_expVVec (w t : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun u ↦ expVVec w u S)
      (WithLp.toLp 2 (vMat w *ᵥ (expVVec w t S).ofLp)) t := by
  have h := hasDerivWithinAt_expVVec_curve (w := w) (hasDerivWithinAt_const t univ S)
  rw [hasDerivWithinAt_univ] at h
  refine h.congr_deriv ?_
  refine euclid3_ext (by simp) (by simp) (by simp)

lemma continuousOn_expVVec_const {w : ℝ} {S : ℝ → EuclideanSpace ℝ (Fin 3)}
    {s : Set ℝ} (hS : ContinuousOn S s) :
    ContinuousOn (fun t ↦ expVVec w t (S t)) s := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn ?_
  rw [continuousOn_pi]; intro i
  have hpi (k : Fin 3) : ContinuousOn (fun t ↦ S t k) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn hS
  fin_cases i
  · change ContinuousOn (fun t ↦ expVVec w t (S t) 0) s
    simp_rw [expVVec_apply_zero]
    exact ((by fun_prop : Continuous fun t ↦ Real.cos (w * t)).continuousOn.mul (hpi 0)).add
      ((by fun_prop : Continuous fun t ↦ Real.sin (w * t)).continuousOn.mul (hpi 1))
  · change ContinuousOn (fun t ↦ expVVec w t (S t) 1) s
    simp_rw [expVVec_apply_one]
    exact ((by fun_prop : Continuous fun t ↦ -Real.sin (w * t)).continuousOn.mul (hpi 0)).add
      ((by fun_prop : Continuous fun t ↦ Real.cos (w * t)).continuousOn.mul (hpi 1))
  · change ContinuousOn (fun t ↦ expVVec w t (S t) 2) s
    simp_rw [expVVec_apply_two]
    exact hpi 2

/-- Unperturbed single-frequency solution `\eqref{systu}`–`\eqref{soli}`. -/
theorem unperturbed_sol_hasDerivAt (Omega omega : ℝ) (M₀ : ℂ) (S₀ : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (-Complex.I * (Omega : ℂ) * (u : ℂ)) * M₀)
      (-Complex.I * (Omega : ℂ) *
        (Complex.exp (-Complex.I * (Omega : ℂ) * (t : ℂ)) * M₀)) t ∧
    HasDerivAt (fun u : ℝ ↦ expVVec omega u S₀)
      (WithLp.toLp 2 (vMat omega *ᵥ (expVVec omega t S₀).ofLp)) t := by
  refine ⟨?_, hasDerivAt_expVVec omega t S₀⟩
  have hlin : HasDerivAt (fun u : ℝ ↦ -Complex.I * (Omega : ℂ) * (u : ℂ))
      (-Complex.I * (Omega : ℂ)) t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (-Complex.I * (Omega : ℂ)))
  exact ((hlin.cexp).mul_const M₀).congr_deriv (by ring)

/-- Map from physical `(M, S)` to interaction coordinates `(𝕄, 𝕊)` (`\eqref{intr}`). -/
noncomputable def toInteraction (P : MBEParams) (t : ℝ)
    (X : ℂ × EuclideanSpace ℝ (Fin 3)) : ℂ × EuclideanSpace ℝ (Fin 3) :=
  (Complex.exp (Complex.I * (P.Omega : ℂ) * (t : ℂ)) * X.1, expVVec P.omega (-t) X.2)

lemma toInteraction_def (P : MBEParams) (t : ℝ) (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    toInteraction P t X =
      (Complex.exp (Complex.I * (P.Omega : ℂ) * (t : ℂ)) * X.1, expVVec P.omega (-t) X.2) := rfl

@[simp, grind =] lemma toInteraction_fst (P : MBEParams) (t : ℝ)
    (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    (toInteraction P t X).1 = Complex.exp (Complex.I * (P.Omega : ℂ) * (t : ℂ)) * X.1 := rfl

@[simp, grind =] lemma toInteraction_snd (P : MBEParams) (t : ℝ)
    (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    (toInteraction P t X).2 = expVVec P.omega (-t) X.2 := rfl

/-- Map from interaction coordinates `(𝕄, 𝕊)` back to physical `(M, S)` (`\eqref{intr}`). -/
noncomputable def fromInteraction (P : MBEParams) (t : ℝ)
    (X : ℂ × EuclideanSpace ℝ (Fin 3)) : ℂ × EuclideanSpace ℝ (Fin 3) :=
  (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * X.1, expVVec P.omega t X.2)

lemma fromInteraction_def (P : MBEParams) (t : ℝ) (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    fromInteraction P t X =
      (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * X.1, expVVec P.omega t X.2) := rfl

@[simp, grind =] lemma fromInteraction_fst (P : MBEParams) (t : ℝ)
    (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    (fromInteraction P t X).1 = Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * X.1 := rfl

@[simp, grind =] lemma fromInteraction_snd (P : MBEParams) (t : ℝ)
    (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    (fromInteraction P t X).2 = expVVec P.omega t X.2 := rfl

@[simp] lemma fromInteraction_toInteraction (P : MBEParams) (t : ℝ)
    (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    fromInteraction P t (toInteraction P t X) = X := by
  ext <;> simp [fromInteraction_def, toInteraction_def, ← mul_assoc, ← Complex.exp_add]

@[simp] lemma toInteraction_fromInteraction (P : MBEParams) (t : ℝ)
    (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    toInteraction P t (fromInteraction P t X) = X := by
  ext <;> simp [fromInteraction_def, toInteraction_def, ← mul_assoc, ← Complex.exp_add]

lemma norm_fromInteraction_sub (P : MBEParams) (t : ℝ)
    (X Y : ℂ × EuclideanSpace ℝ (Fin 3)) :
    ‖fromInteraction P t X - fromInteraction P t Y‖ = ‖X - Y‖ := by
  have h1 : ‖(fromInteraction P t X - fromInteraction P t Y).1‖ = ‖(X - Y).1‖ := by
    simp only [Prod.fst_sub, fromInteraction_fst, ← mul_sub, norm_mul]
    rw [show -Complex.I * (P.Omega : ℂ) * (t : ℂ) = ((-(P.Omega * t) : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 : ‖(fromInteraction P t X - fromInteraction P t Y).2‖ = ‖(X - Y).2‖ := by
    simp only [Prod.snd_sub, fromInteraction_snd, ← expVVec_sub, norm_expVVec]
  rw [Prod.norm_def, Prod.norm_def, h1, h2]

lemma norm_toInteraction_sub (P : MBEParams) (t : ℝ)
    (X Y : ℂ × EuclideanSpace ℝ (Fin 3)) :
    ‖toInteraction P t X - toInteraction P t Y‖ = ‖X - Y‖ := by
  calc ‖toInteraction P t X - toInteraction P t Y‖
      = ‖fromInteraction P t (toInteraction P t X) -
          fromInteraction P t (toInteraction P t Y)‖ := (norm_fromInteraction_sub _ _ _ _).symm
    _ = ‖X - Y‖ := by simp

/-- Maxwell component $f_r(\mathbb{M}, \mathbb{S}, t)$ of the interaction ODE (`\eqref{fg}`). -/
noncomputable def interactionMaxwellField (P : MBEParams) (M : ℂ)
    (S : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℂ :=
  (-Complex.I * (Real.cos (P.Omega * t) : ℂ) + (Real.sin (P.Omega * t) : ℂ)) *
    ((P.gamma1 * (M.im * Real.cos (P.Omega * t) - M.re * Real.sin (P.Omega * t)) -
      P.kappa1 * (-S 0 * Real.sin (P.omega * t) + S 1 * Real.cos (P.omega * t)) : ℝ) : ℂ)

lemma interactionMaxwellField_def (P : MBEParams) (M : ℂ) (S : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    interactionMaxwellField P M S t =
      (-Complex.I * (Real.cos (P.Omega * t) : ℂ) + (Real.sin (P.Omega * t) : ℂ)) *
        ((P.gamma1 * (M.im * Real.cos (P.Omega * t) - M.re * Real.sin (P.Omega * t)) -
          P.kappa1 * (-S 0 * Real.sin (P.omega * t) + S 1 * Real.cos (P.omega * t)) : ℝ) : ℂ) :=
  rfl

@[simp, grind =] lemma interactionMaxwellField_re (P : MBEParams) (M : ℂ)
    (S : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (interactionMaxwellField P M S t).re = Real.sin (P.Omega * t) *
      (P.gamma1 * (M.im * Real.cos (P.Omega * t) - M.re * Real.sin (P.Omega * t)) -
        P.kappa1 * (-S 0 * Real.sin (P.omega * t) + S 1 * Real.cos (P.omega * t))) := by
  simp only [interactionMaxwellField_def, Complex.mul_re, Complex.add_re, Complex.neg_re,
    Complex.mul_im, Complex.add_im, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

@[simp, grind =] lemma interactionMaxwellField_im (P : MBEParams) (M : ℂ)
    (S : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (interactionMaxwellField P M S t).im = -Real.cos (P.Omega * t) *
      (P.gamma1 * (M.im * Real.cos (P.Omega * t) - M.re * Real.sin (P.Omega * t)) -
        P.kappa1 * (-S 0 * Real.sin (P.omega * t) + S 1 * Real.cos (P.omega * t))) := by
  simp only [interactionMaxwellField_def, Complex.mul_re, Complex.add_re, Complex.neg_re,
    Complex.mul_im, Complex.add_im, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Bloch component $g_r(\mathbb{M}, \mathbb{S}, t)$ of the interaction ODE (`\eqref{fg}`). -/
noncomputable def interactionBlochField (P : MBEParams) (Ae : ℝ → ℝ) (M : ℂ)
    (S : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let amp := -P.bParam * (M.re * Real.cos (P.Omega * t) + M.im * Real.sin (P.Omega * t) + Ae t)
  WithLp.toLp 2 ![
    amp * (S 2 * Real.cos (P.omega * t)),
    amp * (S 2 * Real.sin (P.omega * t)),
    amp * (-(S 0 * Real.cos (P.omega * t) + S 1 * Real.sin (P.omega * t)))]

lemma interactionBlochField_def (P : MBEParams) (Ae : ℝ → ℝ) (M : ℂ)
    (S : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    interactionBlochField P Ae M S t =
      WithLp.toLp 2 ![
        (-P.bParam * (M.re * Real.cos (P.Omega * t) + M.im * Real.sin (P.Omega * t) + Ae t)) *
          (S 2 * Real.cos (P.omega * t)),
        (-P.bParam * (M.re * Real.cos (P.Omega * t) + M.im * Real.sin (P.Omega * t) + Ae t)) *
          (S 2 * Real.sin (P.omega * t)),
        (-P.bParam * (M.re * Real.cos (P.Omega * t) + M.im * Real.sin (P.Omega * t) + Ae t)) *
          (-(S 0 * Real.cos (P.omega * t) + S 1 * Real.sin (P.omega * t)))] := rfl

@[simp, grind =] lemma interactionBlochField_apply_zero (P : MBEParams) (Ae : ℝ → ℝ) (M : ℂ)
    (S : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    interactionBlochField P Ae M S t 0 =
      (-P.bParam * (M.re * Real.cos (P.Omega * t) + M.im * Real.sin (P.Omega * t) + Ae t)) *
        (S 2 * Real.cos (P.omega * t)) := rfl

@[simp, grind =] lemma interactionBlochField_apply_one (P : MBEParams) (Ae : ℝ → ℝ) (M : ℂ)
    (S : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    interactionBlochField P Ae M S t 1 =
      (-P.bParam * (M.re * Real.cos (P.Omega * t) + M.im * Real.sin (P.Omega * t) + Ae t)) *
        (S 2 * Real.sin (P.omega * t)) := rfl

@[simp, grind =] lemma interactionBlochField_apply_two (P : MBEParams) (Ae : ℝ → ℝ) (M : ℂ)
    (S : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    interactionBlochField P Ae M S t 2 =
      (-P.bParam * (M.re * Real.cos (P.Omega * t) + M.im * Real.sin (P.Omega * t) + Ae t)) *
        (-(S 0 * Real.cos (P.omega * t) + S 1 * Real.sin (P.omega * t))) := rfl

/-- Full interaction vector field $v_r = (f_r, g_r)$ (`\eqref{perN}`, `\eqref{fg}`). -/
noncomputable def interactionField (P : MBEParams) (Ae : ℝ → ℝ) (t : ℝ)
    (X : ℂ × EuclideanSpace ℝ (Fin 3)) : ℂ × EuclideanSpace ℝ (Fin 3) :=
  (interactionMaxwellField P X.1 X.2 t, interactionBlochField P Ae X.1 X.2 t)

lemma interactionField_def (P : MBEParams) (Ae : ℝ → ℝ) (t : ℝ)
    (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    interactionField P Ae t X =
      (interactionMaxwellField P X.1 X.2 t, interactionBlochField P Ae X.1 X.2 t) := rfl

@[simp, grind =] lemma interactionField_fst (P : MBEParams) (Ae : ℝ → ℝ) (t : ℝ)
    (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    (interactionField P Ae t X).1 = interactionMaxwellField P X.1 X.2 t := rfl

@[simp, grind =] lemma interactionField_snd (P : MBEParams) (Ae : ℝ → ℝ) (t : ℝ)
    (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    (interactionField P Ae t X).2 = interactionBlochField P Ae X.1 X.2 t := rfl

lemma interactionField_congr_params {P₁ P₂ : MBEParams} (hO : P₁.Omega = P₂.Omega)
    (hom : P₁.omega = P₂.omega) (hg1 : P₁.gamma1 = P₂.gamma1)
    (hk1 : P₁.kappa1 = P₂.kappa1) (hb : P₁.bParam = P₂.bParam)
    (Ae : ℝ → ℝ) (t : ℝ) (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    interactionField P₁ Ae t X = interactionField P₂ Ae t X := by
  ext <;> simp [interactionField_def, interactionMaxwellField_def, interactionBlochField_def,
    hO, hom, hg1, hk1, hb]

/-- Interaction ODE solution predicate `\eqref{perN}`:
$\dot X = p \, v_r(X, t)$ on $[0, \infty)$. -/
def IsInteractionODESol (P : MBEParams) (Ae : ℝ → ℝ) (M : ℝ → ℂ)
    (S : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContinuousOn M (Ici 0) ∧ ContinuousOn S (Ici 0) ∧
    ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt M (P.p • interactionMaxwellField P (M t) (S t) t) (Ici 0) t ∧
      HasDerivWithinAt S (P.p • interactionBlochField P Ae (M t) (S t) t) (Ici 0) t

lemma isInteractionODESol_def (P : MBEParams) (Ae : ℝ → ℝ) (M : ℝ → ℂ)
    (S : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsInteractionODESol P Ae M S =
      (ContinuousOn M (Ici 0) ∧ ContinuousOn S (Ici 0) ∧
        ∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt M (P.p • interactionMaxwellField P (M t) (S t) t) (Ici 0) t ∧
          HasDerivWithinAt S (P.p • interactionBlochField P Ae (M t) (S t) t) (Ici 0) t) := rfl

lemma isInteractionODESol_iff (P : MBEParams) (Ae : ℝ → ℝ) (M : ℝ → ℂ)
    (S : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsInteractionODESol P Ae M S ↔
      ContinuousOn M (Ici 0) ∧ ContinuousOn S (Ici 0) ∧
        ∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt (fun u ↦ (M u, S u))
            (P.p • interactionField P Ae t (M t, S t)) (Ici 0) t := by
  refine ⟨fun ⟨hM, hS, hall⟩ ↦ ⟨hM, hS, fun t ht ↦ (hall t ht).1.prodMk (hall t ht).2⟩,
    fun ⟨hM, hS, hall⟩ ↦ ⟨hM, hS, fun t ht ↦ ⟨(hall t ht).fst, (hall t ht).snd⟩⟩⟩

private lemma maxwell_interaction_alg {P : MBEParams} (hp : P.p ≠ 0) (M : ℂ)
    (S : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Complex.exp (Complex.I * (P.Omega : ℂ) * (t : ℂ)) *
        (-Complex.I * (P.gamma : ℂ) *
            ((Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * M).im : ℂ) +
          Complex.I * (P.c : ℂ) * (P.kappa : ℂ) *
            ((expVVec P.omega t S 1 : ℝ) : ℂ) / (P.Omega : ℂ)) =
      (P.p : ℂ) * interactionMaxwellField P M S t := by
  rw [exp_pos_I_mul_ofReal, exp_neg_I_mul_ofReal, expVVec_apply_one]
  simp only [interactionMaxwellField, MBEParams.gamma1_def, MBEParams.kappa1_def,
    MBEParams.kappa_def]
  have hIm : (((Real.cos (P.Omega * t) : ℂ) -
      Complex.I * (Real.sin (P.Omega * t) : ℂ)) * M).im =
      M.im * Real.cos (P.Omega * t) - M.re * Real.sin (P.Omega * t) := by
    simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hIm]
  have hO : (P.Omega : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.Omega_pos.ne'
  have hpC : (P.p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  push_cast
  field_simp [hO, hpC]
  ring_nf; rw [Complex.I_sq]; ring

private lemma bloch_interaction_alg (P : MBEParams) (Ae : ℝ → ℝ) (M : ℂ)
    (S : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    expVVec P.omega (-t)
      (WithLp.toLp 2 (thetaMat P (P.couplingAmp
          (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * M).re (Ae t)) *ᵥ
        (expVVec P.omega t S).ofLp) -
        WithLp.toLp 2 (vMat P.omega *ᵥ (expVVec P.omega t S).ofLp)) =
      P.p • interactionBlochField P Ae M S t := by
  have hre : (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * M).re =
      M.re * Real.cos (P.Omega * t) + M.im * Real.sin (P.Omega * t) := by
    rw [exp_neg_I_mul_ofReal]
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre]
  refine euclid3_ext ?_ ?_ ?_
  · simp [expVVec_apply_zero, expVVec_apply_one, expVVec_apply_two,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      interactionBlochField_apply_zero, dotProduct, Fin.sum_univ_three,
      thetaMat_eq_matrix_of, vMat_eq_matrix_of, MBEParams.couplingAmp_def, MBEParams.kappa_def,
      MBEParams.bParam_def]
    field_simp [P.c_pos.ne', P.hbar_pos.ne']
  · simp [expVVec_apply_zero, expVVec_apply_one, expVVec_apply_two,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      interactionBlochField_apply_one, dotProduct, Fin.sum_univ_three,
      thetaMat_eq_matrix_of, vMat_eq_matrix_of, MBEParams.couplingAmp_def, MBEParams.kappa_def,
      MBEParams.bParam_def]
    field_simp [P.c_pos.ne', P.hbar_pos.ne']
  · simp [expVVec_apply_zero, expVVec_apply_one, expVVec_apply_two,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      interactionBlochField_apply_two, dotProduct, Fin.sum_univ_three,
      thetaMat_eq_matrix_of, vMat_eq_matrix_of, MBEParams.couplingAmp_def, MBEParams.kappa_def,
      MBEParams.bParam_def]
    field_simp [P.c_pos.ne', P.hbar_pos.ne']
    ring_nf

/-- Interaction picture equivalence `\eqref{systim}` / `\eqref{perN}`: for `P.p ≠ 0`,
`(M, S)` solves `IsBlochMBESol P Ae` iff `(𝕄, 𝕊) := toInteraction P · (M ·, S ·)` solves
`IsInteractionODESol P Ae`. -/
theorem isBlochMBESol_iff_isInteractionODESol {P : MBEParams} (hp : P.p ≠ 0) (Ae : ℝ → ℝ)
    (M : ℝ → ℂ) (S : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsBlochMBESol P Ae M S ↔
      IsInteractionODESol P Ae
        (fun t ↦ (toInteraction P t (M t, S t)).1)
        (fun t ↦ (toInteraction P t (M t, S t)).2) := by
  let Mint : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (P.Omega : ℂ) * (t : ℂ)) * M t
  let Sint : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ expVVec P.omega (-t) (S t)
  change IsBlochMBESol P Ae M S ↔ IsInteractionODESol P Ae Mint Sint
  have hexp_cancel (t : ℝ) :
      Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (P.Omega : ℂ) * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have hz : -Complex.I * (P.Omega : ℂ) * (t : ℂ) + Complex.I * (P.Omega : ℂ) * (t : ℂ) = 0 := by
      ring
    rw [hz, Complex.exp_zero]
  have hM_rec : ∀ t, M t = Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * Mint t := by
    intro t; simp only [Mint, ← mul_assoc, hexp_cancel, one_mul]
  have hS_rec : ∀ t, S t = expVVec P.omega t (Sint t) := fun t ↦
    (expVVec_expVVec_neg P.omega t (S t)).symm
  have hexp_pos_deriv (t : ℝ) :
      HasDerivWithinAt (fun u : ℝ ↦ Complex.exp (Complex.I * (P.Omega : ℂ) * (u : ℂ)))
        (Complex.exp (Complex.I * (P.Omega : ℂ) * (t : ℂ)) * (Complex.I * (P.Omega : ℂ)))
        (Ici 0) t := by
    have hl : HasDerivAt (fun u : ℝ ↦ Complex.I * (P.Omega : ℂ) * (u : ℂ))
        (Complex.I * (P.Omega : ℂ)) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (Complex.I * (P.Omega : ℂ)))
    exact (hl.cexp).hasDerivWithinAt
  have hexp_neg_deriv (t : ℝ) :
      HasDerivWithinAt (fun u : ℝ ↦ Complex.exp (-Complex.I * (P.Omega : ℂ) * (u : ℂ)))
        (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * (-Complex.I * (P.Omega : ℂ)))
        (Ici 0) t := by
    have hl : HasDerivAt (fun u : ℝ ↦ -Complex.I * (P.Omega : ℂ) * (u : ℂ))
        (-Complex.I * (P.Omega : ℂ)) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (-Complex.I * (P.Omega : ℂ)))
    exact (hl.cexp).hasDerivWithinAt
  have hSint_cont_deriv : ContinuousOn S (Ici 0) ↔ ContinuousOn Sint (Ici 0) := by
    constructor
    · intro hS
      have heq : Sint = fun t ↦ expVVec (-P.omega) t (S t) := funext fun t ↦ by
        refine euclid3_ext ?_ ?_ ?_ <;> simp [Sint]
      rw [heq]; exact continuousOn_expVVec_const hS
    · intro hSint
      have heq : S = fun t ↦ expVVec P.omega t (Sint t) := funext hS_rec
      rw [heq]; exact continuousOn_expVVec_const hSint
  have hMint_cont : ContinuousOn M (Ici 0) ↔ ContinuousOn Mint (Ici 0) := by
    constructor
    · intro hM
      have hc : Continuous fun t : ℝ ↦ Complex.exp (Complex.I * (P.Omega : ℂ) * (t : ℂ)) := by
        fun_prop
      exact hc.continuousOn.mul hM
    · intro hMint
      rw [show M = fun t : ℝ ↦ Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * Mint t
        from funext hM_rec]
      have hc : Continuous fun t : ℝ ↦ Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) := by
        fun_prop
      exact hc.continuousOn.mul hMint
  constructor
  · intro hSol
    refine ⟨hMint_cont.mp hSol.continuousOn_M, hSint_cont_deriv.mp hSol.continuousOn_S,
      fun t ht ↦ ?_⟩
    refine ⟨?_, ?_⟩
    · have hd := (hexp_pos_deriv t).fun_mul (hSol.hasDerivWithinAt_M ht)
      refine hd.congr_deriv ?_
      have halg : Complex.exp (Complex.I * (P.Omega : ℂ) * (t : ℂ)) *
          (Complex.I * (P.Omega : ℂ)) * M t +
          Complex.exp (Complex.I * (P.Omega : ℂ) * (t : ℂ)) *
            (-Complex.I * (P.Omega : ℂ) * M t -
              Complex.I * (P.gamma : ℂ) * ((M t).im : ℂ) +
              Complex.I * (P.c : ℂ) * (P.kappa : ℂ) * ((S t 1 : ℝ) : ℂ) / (P.Omega : ℂ)) =
          Complex.exp (Complex.I * (P.Omega : ℂ) * (t : ℂ)) *
            (-Complex.I * (P.gamma : ℂ) *
                ((Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * Mint t).im : ℂ) +
              Complex.I * (P.c : ℂ) * (P.kappa : ℂ) *
                ((expVVec P.omega t (Sint t) 1 : ℝ) : ℂ) / (P.Omega : ℂ)) := by
        rw [← hM_rec t, ← hS_rec t]; ring
      rw [halg, maxwell_interaction_alg hp, Complex.real_smul]
    · have hS_neg : ∀ u, expVVec (-P.omega) u (S u) = expVVec P.omega (-u) (S u) := fun u ↦ by
        refine euclid3_ext ?_ ?_ ?_ <;> simp
      have hd := (hasDerivWithinAt_expVVec_curve (w := -P.omega)
        (hSol.hasDerivWithinAt_S_mat ht)).congr (fun u _ ↦ (hS_neg u).symm) (hS_neg t).symm
      refine hd.congr_deriv ?_
      have hv_eq : WithLp.toLp 2 (vMat (-P.omega) *ᵥ (Sint t).ofLp) +
          expVVec (-P.omega) t
            (WithLp.toLp 2 (thetaMat P (P.couplingAmp (M t).re (Ae t)) *ᵥ (S t).ofLp)) =
          expVVec P.omega (-t)
            (WithLp.toLp 2 (thetaMat P (P.couplingAmp
                (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * Mint t).re (Ae t)) *ᵥ
              (expVVec P.omega t (Sint t)).ofLp) -
              WithLp.toLp 2 (vMat P.omega *ᵥ (expVVec P.omega t (Sint t)).ofLp)) := by
        rw [← hM_rec t, ← hS_rec t]
        refine euclid3_ext ?_ ?_ ?_
        · simp [Sint, dotProduct, Fin.sum_univ_three, vMat_eq_matrix_of, thetaMat_eq_matrix_of]
          ring
        · simp [Sint, dotProduct, Fin.sum_univ_three, vMat_eq_matrix_of, thetaMat_eq_matrix_of]
          ring
        · simp [Sint, dotProduct, Fin.sum_univ_three, vMat_eq_matrix_of, thetaMat_eq_matrix_of]
      rw [hS_neg t, hv_eq, bloch_interaction_alg]
  · intro hInt
    refine ⟨hMint_cont.mpr hInt.1, hSint_cont_deriv.mpr hInt.2.1, fun t ht ↦ ?_⟩
    refine ⟨?_, ?_⟩
    · have hd := (hexp_neg_deriv t).fun_mul (hInt.2.2 t ht).1
      refine (hd.congr (fun u _ ↦ hM_rec u) (hM_rec t)).congr_deriv ?_
      rw [Complex.real_smul, ← maxwell_interaction_alg hp, ← hS_rec t]
      have hterm1 : Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) *
          (-Complex.I * (P.Omega : ℂ)) * Mint t = -Complex.I * (P.Omega : ℂ) * M t := by
        rw [hM_rec t]; ring
      have hterm2 : Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) *
          (Complex.exp (Complex.I * (P.Omega : ℂ) * (t : ℂ)) *
            (-Complex.I * (P.gamma : ℂ) *
                ((Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * Mint t).im : ℂ) +
              Complex.I * (P.c : ℂ) * (P.kappa : ℂ) * ((S t 1 : ℝ) : ℂ) / (P.Omega : ℂ))) =
          -Complex.I * (P.gamma : ℂ) * ((M t).im : ℂ) +
            Complex.I * (P.c : ℂ) * (P.kappa : ℂ) * ((S t 1 : ℝ) : ℂ) / (P.Omega : ℂ) := by
        rw [← hM_rec t, ← mul_assoc, hexp_cancel, one_mul]
      rw [hterm1, hterm2]; ring
    · have hd := (hasDerivWithinAt_expVVec_curve (w := P.omega)
        (hInt.2.2 t ht).2).congr (fun u _ ↦ hS_rec u) (hS_rec t)
      refine hd.congr_deriv ?_
      rw [← hS_rec t, ← bloch_interaction_alg]
      have hre_eq :
          (Complex.exp (-Complex.I * (P.Omega : ℂ) * (t : ℂ)) * Mint t).re = (M t).re := by
        rw [← hM_rec t]
      rw [hre_eq, ← hS_rec t]
      refine euclid3_ext ?_ ?_ ?_
      · simp [dotProduct, Fin.sum_univ_three, vMat_eq_matrix_of, thetaMat_eq_matrix_of]
        ring
      · simp [dotProduct, Fin.sum_univ_three, vMat_eq_matrix_of, thetaMat_eq_matrix_of]
      · simp [dotProduct, Fin.sum_univ_three, vMat_eq_matrix_of, thetaMat_eq_matrix_of]

end InteractionPicture

end Papers.arxiv_2603_18772
