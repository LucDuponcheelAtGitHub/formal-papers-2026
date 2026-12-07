module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Xia Shang, Daniel Stilck França,
   "Hamiltonian dynamics from pure dissipation", arXiv:2604.18533,
   https://arxiv.org/abs/2604.18533. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18533.Defs

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Duhamel Identity, Lindblad Contraction, and Lemma 1

Proves Duhamel's identity for finite-dimensional superoperators, establishes complete trace-norm
contractivity `‖e^{t ℒ}‖_◇ ≤ 1` for arbitrary GKSL Lindbladians `ℒ` at `t ≥ 0` via an explicit
second-order Euler–Kraus approximation and `Cslib.Quantum.traceNorm_kraus_le`, and deduces
Lemma 1 (`daml`, `main.tex:253-270`) of `arXiv:2604.18533`.

All results are proved unconditionally under standard Lean axioms.

## Main results

- `Papers.arxiv_2604_18533.duhamel_exp_sub`: Duhamel's identity
  `e^{t ℒ₁} - e^{t ℒ₂} = ∫₀ᵗ e^{(t - s) ℒ₂} (ℒ₁ - ℒ₂) e^{s ℒ₁} ds`.
- `Papers.arxiv_2604_18533.diamondNorm_exp_sub_exp_le`: general exponential perturbation bound
  `‖e^{t ℒ₁} - e^{t ℒ₂}‖_◇ ≤ t e^{t (‖ℒ₁‖_◇ + ‖ℒ₂‖_◇)} ‖ℒ₁ - ℒ₂‖_◇`.
- `Papers.arxiv_2604_18533.diamondNorm_exp_lindbladian_le_one`: `‖e^{t ℒ}‖_◇ ≤ 1` for every
  GKSL Lindbladian `ℒ` and `t ≥ 0`.
- `Papers.arxiv_2604_18533.lemma_daml`: Lemma 1 (`main.tex:253-270`),
  `‖e^{t ℒ₁} - e^{t ℒ₂}‖_◇ ≤ t ‖ℒ₁ - ℒ₂‖_◇` for GKSL Lindbladians `ℒ₁, ℒ₂` and `t ≥ 0`.
-/

public section

namespace Papers.arxiv_2604_18533

open Matrix Complex
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

private lemma hasDerivAt_exp_sub_smul {E : Type*} [NormedRing E] [NormedAlgebra ℚ E]
    [NormedAlgebra ℝ E] [CompleteSpace E] (L : E) (t s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • L))
      (-(NormedSpace.exp ((t - s) • L) * L)) s := by
  have hsplit : ∀ u : ℝ, NormedSpace.exp ((t - u) • L) =
      NormedSpace.exp (t • L) * NormedSpace.exp (u • (-L)) := fun u ↦ by
    have hcomm : Commute (t • L) (u • (-L)) :=
      (Commute.refl L).neg_right.smul_left t |>.smul_right u
    rw [← NormedSpace.exp_add_of_commute hcomm, smul_neg, ← sub_eq_add_neg, ← sub_smul]
  have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-L)))
      (NormedSpace.exp (s • (-L)) * (-L)) s :=
    hasDerivAt_exp_smul_const (-L) s
  have h2 := (hasDerivAt_const s (NormedSpace.exp (t • L))).mul h1
  have heq : (fun u : ℝ ↦ NormedSpace.exp ((t - u) • L)) =
      fun u : ℝ ↦ NormedSpace.exp (t • L) * NormedSpace.exp (u • (-L)) := funext hsplit
  rw [heq]
  have hderiv_eq : -(NormedSpace.exp ((t - s) • L) * L) =
      0 * NormedSpace.exp (s • (-L)) +
        NormedSpace.exp (t • L) * (NormedSpace.exp (s • (-L)) * (-L)) := by
    rw [hsplit s, zero_mul, zero_add, mul_neg, mul_neg, mul_assoc]
  rw [hderiv_eq]
  exact h2

private lemma continuous_duhamel_integrand {E : Type*} [NormedRing E] [NormedAlgebra ℚ E]
    [NormedAlgebra ℝ E] [CompleteSpace E] (L₁ L₂ : E) (t : ℝ) :
    Continuous
      (fun s : ℝ ↦ NormedSpace.exp ((t - s) • L₂) * (L₁ - L₂) * NormedSpace.exp (s • L₁)) := by
  have hc1 : Continuous (fun s : ℝ ↦ NormedSpace.exp ((t - s) • L₂)) :=
    NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
  have hc2 : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • L₁)) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  exact (hc1.mul continuous_const).mul hc2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[instance_reducible]
private noncomputable def superopNormedAlgebraRat' : NormedAlgebra ℚ (Superop ι) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Superop ι)

/-- Duhamel's identity for finite-dimensional superoperators (`main.tex:262`, `main.tex:670`). -/
theorem duhamel_exp_sub (L₁ L₂ : Superop ι) (t : ℝ) :
    NormedSpace.exp (t • L₁) - NormedSpace.exp (t • L₂) =
      ∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((t - s) • L₂) * (L₁ - L₂) * NormedSpace.exp (s • L₁) := by
  let _ : NormedAlgebra ℚ (Superop ι) := superopNormedAlgebraRat'
  let g : ℝ → Superop ι := fun s ↦ NormedSpace.exp ((t - s) • L₂) * NormedSpace.exp (s • L₁)
  let f : ℝ → Superop ι := fun s ↦
    NormedSpace.exp ((t - s) • L₂) * (L₁ - L₂) * NormedSpace.exp (s • L₁)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt g (f s) s := fun s _ ↦ by
    have h1 := hasDerivAt_exp_sub_smul L₂ t s
    have h2 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • L₁))
        (L₁ * NormedSpace.exp (s • L₁)) s := hasDerivAt_exp_smul_const' L₁ s
    have hprod := h1.mul h2
    have halg : f s = (-(NormedSpace.exp ((t - s) • L₂) * L₂)) * NormedSpace.exp (s • L₁) +
        NormedSpace.exp ((t - s) • L₂) * (L₁ * NormedSpace.exp (s • L₁)) := by
      simp only [f, mul_sub, sub_mul, neg_mul, mul_assoc]
      abel
    rw [halg]
    exact hprod
  have hcont : Continuous f := continuous_duhamel_integrand L₁ L₂ t
  have hint : IntervalIntegrable f MeasureTheory.volume 0 t := hcont.intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hgt : g t = NormedSpace.exp (t • L₁) := by simp [g]
  have hg0 : g 0 = NormedSpace.exp (t • L₂) := by simp [g]
  rw [hftc, hgt, hg0]

/-- General diamond-norm perturbation bound via Duhamel's identity (`main.tex:678-682`). -/
theorem diamondNorm_exp_sub_exp_le (L₁ L₂ : Superop ι) {t : ℝ} (ht : 0 ≤ t) :
    diamondNorm (NormedSpace.exp (t • L₁) - NormedSpace.exp (t • L₂)) ≤
      t * Real.exp (t * (diamondNorm L₁ + diamondNorm L₂)) * diamondNorm (L₁ - L₂) := by
  let _ : NormedAlgebra ℚ (Superop ι) := superopNormedAlgebraRat'
  let f : ℝ → Superop ι := fun s ↦
    NormedSpace.exp ((t - s) • L₂) * (L₁ - L₂) * NormedSpace.exp (s • L₁)
  have hcont : Continuous f := continuous_duhamel_integrand L₁ L₂ t
  rw [duhamel_exp_sub L₁ L₂ t]
  refine (diamondNorm_intervalIntegral_le ht hcont.continuousOn).trans ?_
  have hint : IntervalIntegrable (fun s ↦ diamondNorm (f s)) MeasureTheory.volume 0 t :=
    (continuous_diamondNorm.comp hcont).intervalIntegrable 0 t
  let M : ℝ := Real.exp (t * (diamondNorm L₁ + diamondNorm L₂)) * diamondNorm (L₁ - L₂)
  have hmono : ∫ s in (0 : ℝ)..t, diamondNorm (f s) ≤ ∫ _ in (0 : ℝ)..t, M := by
    refine intervalIntegral.integral_mono_on ht hint intervalIntegrable_const fun s hs ↦ ?_
    have hs0 : 0 ≤ s := hs.1
    have hst : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have hdn_diff : 0 ≤ diamondNorm (L₁ - L₂) := diamondNorm_nonneg _
    have hdn_e1 : 0 ≤ diamondNorm (NormedSpace.exp (s • L₁)) := diamondNorm_nonneg _
    have h1 : diamondNorm (NormedSpace.exp ((t - s) • L₂)) ≤
        Real.exp ((t - s) * diamondNorm L₂) := by
      calc diamondNorm (NormedSpace.exp ((t - s) • L₂))
          ≤ Real.exp (diamondNorm ((t - s) • L₂)) := diamondNorm_exp_le _
        _ = Real.exp ((t - s) * diamondNorm L₂) := by
            rw [diamondNorm_real_smul, abs_of_nonneg hst]
    have h2 : diamondNorm (NormedSpace.exp (s • L₁)) ≤ Real.exp (s * diamondNorm L₁) := by
      calc diamondNorm (NormedSpace.exp (s • L₁))
          ≤ Real.exp (diamondNorm (s • L₁)) := diamondNorm_exp_le _
        _ = Real.exp (s * diamondNorm L₁) := by rw [diamondNorm_real_smul, abs_of_nonneg hs0]
    have hexp_le : Real.exp ((t - s) * diamondNorm L₂) * Real.exp (s * diamondNorm L₁) ≤
        Real.exp (t * (diamondNorm L₁ + diamondNorm L₂)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hL1 : 0 ≤ diamondNorm L₁ := diamondNorm_nonneg L₁
      have hL2 : 0 ≤ diamondNorm L₂ := diamondNorm_nonneg L₂
      nlinarith
    calc diamondNorm (f s)
        ≤ diamondNorm (NormedSpace.exp ((t - s) • L₂) * (L₁ - L₂)) *
            diamondNorm (NormedSpace.exp (s • L₁)) := diamondNorm_mul_le _ _
      _ ≤ (diamondNorm (NormedSpace.exp ((t - s) • L₂)) * diamondNorm (L₁ - L₂)) *
            diamondNorm (NormedSpace.exp (s • L₁)) :=
          mul_le_mul_of_nonneg_right (diamondNorm_mul_le _ _) hdn_e1
      _ ≤ (Real.exp ((t - s) * diamondNorm L₂) * diamondNorm (L₁ - L₂)) *
            Real.exp (s * diamondNorm L₁) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 hdn_diff) h2 hdn_e1
            (mul_nonneg (Real.exp_pos _).le hdn_diff)
      _ = (Real.exp ((t - s) * diamondNorm L₂) * Real.exp (s * diamondNorm L₁)) *
            diamondNorm (L₁ - L₂) := by ring
      _ ≤ M := mul_le_mul_of_nonneg_right hexp_le hdn_diff
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  linarith [show t * M = t * Real.exp (t * (diamondNorm L₁ + diamondNorm L₂)) *
    diamondNorm (L₁ - L₂) by simp only [M]; ring]

private lemma norm_exp_le_exp_norm_superop (L : Superop ι) :
    ‖NormedSpace.exp L‖ ≤ Real.exp ‖L‖ := by
  let _ : NormedAlgebra ℚ (Superop ι) := superopNormedAlgebraRat'
  exact TauCeti.norm_exp_le_exp_norm (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := Matrix ι ι ℂ)) L

private lemma norm_exp_sub_one_sub_smul_le (L : Superop ι) {h : ℝ} (hh : 0 ≤ h) :
    ‖NormedSpace.exp (h • L) - (1 + h • L)‖ ≤ h ^ 2 * Real.exp (h * ‖L‖) * ‖L‖ ^ 2 := by
  let _ : NormedAlgebra ℚ (Superop ι) := superopNormedAlgebraRat'
  have h1 : NormedSpace.exp (h • L) - 1 = ∫ u in (0 : ℝ)..h, L * NormedSpace.exp (u • L) := by
    simpa using duhamel_exp_sub L 0 h
  have h2 : NormedSpace.exp (h • L) - (1 + h • L) =
      ∫ u in (0 : ℝ)..h, L * (NormedSpace.exp (u • L) - 1) := by
    have hconst : ∫ _ in (0 : ℝ)..h, L = h • L := by simp
    have hsub : NormedSpace.exp (h • L) - (1 + h • L) = (NormedSpace.exp (h • L) - 1) - h • L := by
      abel
    rw [hsub, h1, ← hconst]
    have hc1 : Continuous (fun u : ℝ ↦ L * NormedSpace.exp (u • L)) :=
      continuous_const.mul (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 h) intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp [mul_sub]
  rw [h2]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) h,
      ‖L * (NormedSpace.exp (u • L) - 1)‖ ≤ h * Real.exp (h * ‖L‖) * ‖L‖ ^ 2 := fun u hu ↦ by
    rw [Set.uIoc_of_le hh] at hu
    have hu0 : 0 ≤ u := hu.1.le
    have huh : u ≤ h := hu.2
    have hstep : ‖NormedSpace.exp (u • L) - 1‖ ≤ u * Real.exp (u * ‖L‖) * ‖L‖ := by
      have hduh : NormedSpace.exp (u • L) - 1 =
          ∫ s in (0 : ℝ)..u, L * NormedSpace.exp (s • L) := by
        simpa using duhamel_exp_sub L 0 u
      rw [hduh]
      have hsub_bd : ∀ s ∈ Set.uIoc (0 : ℝ) u,
          ‖L * NormedSpace.exp (s • L)‖ ≤ Real.exp (u * ‖L‖) * ‖L‖ := fun s hs ↦ by
        rw [Set.uIoc_of_le hu0] at hs
        calc ‖L * NormedSpace.exp (s • L)‖
            ≤ ‖L‖ * ‖NormedSpace.exp (s • L)‖ := norm_mul_le _ _
          _ ≤ ‖L‖ * Real.exp ‖s • L‖ :=
              mul_le_mul_of_nonneg_left (norm_exp_le_exp_norm_superop _) (norm_nonneg L)
          _ = ‖L‖ * Real.exp (s * ‖L‖) := by
              rw [norm_smul, Real.norm_of_nonneg hs.1.le]
          _ ≤ ‖L‖ * Real.exp (u * ‖L‖) := by gcongr; exact hs.2
          _ = Real.exp (u * ‖L‖) * ‖L‖ := mul_comm _ _
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hsub_bd
      calc ‖∫ s in (0 : ℝ)..u, L * NormedSpace.exp (s • L)‖
          ≤ Real.exp (u * ‖L‖) * ‖L‖ * |u - 0| := hnorm
        _ = u * Real.exp (u * ‖L‖) * ‖L‖ := by rw [sub_zero, abs_of_nonneg hu0]; ring
    calc ‖L * (NormedSpace.exp (u • L) - 1)‖
        ≤ ‖L‖ * ‖NormedSpace.exp (u • L) - 1‖ := norm_mul_le _ _
      _ ≤ ‖L‖ * (u * Real.exp (u * ‖L‖) * ‖L‖) :=
          mul_le_mul_of_nonneg_left hstep (norm_nonneg L)
      _ = u * Real.exp (u * ‖L‖) * ‖L‖ ^ 2 := by ring
      _ ≤ h * Real.exp (h * ‖L‖) * ‖L‖ ^ 2 := by gcongr
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  calc ‖∫ u in (0 : ℝ)..h, L * (NormedSpace.exp (u • L) - 1)‖
      ≤ h * Real.exp (h * ‖L‖) * ‖L‖ ^ 2 * |h - 0| := hint
    _ = h ^ 2 * Real.exp (h * ‖L‖) * ‖L‖ ^ 2 := by
        rw [sub_zero, abs_of_nonneg hh]; ring

omit [Fintype ι] [DecidableEq ι] in
private lemma pow_sub_pow_eq_sum (A E : Superop ι) (n : ℕ) :
    A ^ n - E ^ n = ∑ k ∈ Finset.range n, A ^ k * (A - E) * E ^ (n - 1 - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hshift :
          ∑ k ∈ Finset.range n, A ^ k * (A - E) * E ^ (n - k) =
            (∑ k ∈ Finset.range n, A ^ k * (A - E) * E ^ (n - 1 - k)) * E := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hklt : k < n := Finset.mem_range.mp hk
        have hexp : n - k = (n - 1 - k) + 1 := by omega
        rw [hexp, pow_succ]
        simp only [mul_assoc]
      rw [hshift, ← ih, pow_succ, pow_succ]
      simp only [sub_mul, mul_sub]
      abel

private lemma posSemidef_l2OpNorm_sq_add_one_sub_conjTranspose_mul (B : Matrix ι ι ℂ) :
    (((‖B‖ ^ 2 + 1 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Bᴴ * B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_ofReal]
  · let v : EuclideanSpace ℂ ι := WithLp.toLp 2 x
    have h1 : star x ⬝ᵥ ((((‖B‖ ^ 2 + 1 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ x) =
        (((‖B‖ ^ 2 + 1) * ‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hnorm : star x ⬝ᵥ x = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [v, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hnorm, Complex.ofReal_mul]
    have h2 : star x ⬝ᵥ ((Bᴴ * B) *ᵥ x) = ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v‖ ^ 2 : ℝ) : ℂ) := by
      have hcalc : star x ⬝ᵥ ((Bᴴ * B) *ᵥ x) = star (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      rw [hcalc, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.ofLp_toEuclideanCLM, v, Pi.star_apply, Complex.star_def,
        Complex.conj_mul', Complex.ofReal_pow]
    rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2, ← Complex.ofReal_sub, Complex.nonneg_iff,
      Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨?_, rfl⟩
    have hBv : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v‖ ≤ ‖B‖ * ‖v‖ := by
      simpa [Matrix.l2_opNorm_toEuclideanCLM] using (Matrix.toEuclideanCLM (𝕜 := ℂ) B).le_opNorm v
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v‖ ^ 2 ≤ (‖B‖ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hBv 2
    nlinarith [sq_nonneg ‖v‖]

/-- Every finite-dimensional GKSL semigroup `e^{t ℒ}` (`t ≥ 0`) is a trace-norm contraction. -/
theorem traceNorm_exp_gkslLindbladian_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {m : ℕ} (F : Fin m → Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) (X : Matrix ι ι ℂ) :
    (NormedSpace.exp (t • gkslLindbladian H Finset.univ F) X).traceNorm ≤ X.traceNorm := by
  let L : Superop ι := gkslLindbladian H Finset.univ F
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  let _ : NormedAlgebra ℚ (Superop ι) := superopNormedAlgebraRat'
  let G : Matrix ι ι ℂ := (2⁻¹ : ℂ) • ∑ j : Fin m, (F j)ᴴ * F j
  have hG : G.IsHermitian := by
    have hhalf_conj : (starRingEnd ℂ) (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by
      rw [map_inv₀, map_ofNat]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, hhalf_conj,
      Matrix.conjTranspose_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  let B : Matrix ι ι ℂ := I • H + G
  have hBh : Bᴴ = (-I) • H + G := by
    simp [B, hH.eq, hG.eq]
  have hBsum : Bᴴ + B = ∑ j : Fin m, (F j)ᴴ * F j := by
    rw [hBh]
    have h2G : G + G = ∑ j : Fin m, (F j)ᴴ * F j := by
      simp only [G, ← two_smul ℂ, smul_smul]
      norm_num
    calc ((-I) • H + G) + (I • H + G) = ((-I) • H + I • H) + (G + G) := by abel
      _ = G + G := by simp
      _ = ∑ j : Fin m, (F j)ᴴ * F j := h2G
  let M : Matrix ι ι ℂ := Bᴴ * B
  let c : ℝ := ‖B‖ ^ 2 + 1
  have hc_pos : 0 < c := by positivity
  have hcM_psd : ((c : ℂ) • (1 : Matrix ι ι ℂ) - M).PosSemidef :=
    posSemidef_l2OpNorm_sq_add_one_sub_conjTranspose_mul B
  -- For any step size h > 0, build the exact trace-preserving Euler–Kraus channel Φ_h.
  let α : ℝ → ℝ := fun h ↦ (1 + h ^ 2 * c)⁻¹
  let R : ℝ → Matrix ι ι ℂ := fun h ↦ ((h ^ 2 * α h : ℝ) : ℂ) • ((c : ℂ) • 1 - M)
  let K : ℝ → Option (Option (Fin m)) → Matrix ι ι ℂ := fun h a ↦
    match a with
    | none => (Real.sqrt (α h) : ℂ) • ((1 : Matrix ι ι ℂ) - (h : ℂ) • B)
    | some none => CFC.sqrt (R h)
    | some (some j) => ((Real.sqrt (α h) * Real.sqrt h : ℝ) : ℂ) • F j
  let Φ : ℝ → Superop ι := fun h ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun ρ ↦ ∑ a : Option (Option (Fin m)), K h a * ρ * (K h a)ᴴ
        map_add' := fun ρ σ ↦ by simp [mul_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun z ρ ↦ by simp [Finset.smul_sum] }
  have hR_psd : ∀ h : ℝ, 0 < h → (R h).PosSemidef := fun h hh ↦ by
    have hα_pos : 0 < α h := inv_pos.mpr (by positivity)
    exact hcM_psd.smul (by positivity)
  have hK_tp : ∀ h : ℝ, 0 < h →
      ∑ a : Option (Option (Fin m)), (K h a)ᴴ * K h a = 1 := fun h hh ↦ by
    have hα_pos : 0 < α h := inv_pos.mpr (by positivity)
    have hsq_α : (Real.sqrt (α h) : ℂ) * (Real.sqrt (α h) : ℂ) = (α h : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hα_pos.le]
    have hsq_h : (Real.sqrt h : ℂ) * (Real.sqrt h : ℂ) = (h : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hh.le]
    have hR_sq : (CFC.sqrt (R h))ᴴ * CFC.sqrt (R h) = R h := by
      have hsqrt_psd : (CFC.sqrt (R h)).PosSemidef :=
        Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
      rw [hsqrt_psd.isHermitian.eq]
      exact CFC.sqrt_mul_sqrt_self (R h) (hR_psd h hh).nonneg
    have hsum_opt :
        ∑ a : Option (Option (Fin m)), (K h a)ᴴ * K h a =
          (K h none)ᴴ * K h none + (K h (some none))ᴴ * K h (some none) +
            ∑ j : Fin m, (K h (some (some j)))ᴴ * K h (some (some j)) := by
      simp [Fintype.sum_option, add_assoc]
    rw [hsum_opt]
    have hterm0 : (K h none)ᴴ * K h none =
        (α h : ℂ) • (1 - (h : ℂ) • (Bᴴ + B) + ((h ^ 2 : ℝ) : ℂ) • M) := by
      simp only [K, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hsq_α]
      congr 1
      simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, sq, Complex.ofReal_mul, smul_add, M]
      abel
    have hterm_j : ∑ j : Fin m, (K h (some (some j)))ᴴ * K h (some (some j)) =
        (α h : ℂ) • ((h : ℂ) • (Bᴴ + B)) := by
      rw [hBsum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [K, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      rw [Complex.ofReal_mul]
      calc (Real.sqrt (α h) : ℂ) * (Real.sqrt h : ℂ) *
            ((Real.sqrt (α h) : ℂ) * (Real.sqrt h : ℂ))
          = ((Real.sqrt (α h) : ℂ) * (Real.sqrt (α h) : ℂ)) *
            ((Real.sqrt h : ℂ) * (Real.sqrt h : ℂ)) := by ring
        _ = (α h : ℂ) * (h : ℂ) := by rw [hsq_α, hsq_h]
    rw [hterm0, hterm_j]
    change (α h : ℂ) • (1 - (h : ℂ) • (Bᴴ + B) + ((h ^ 2 : ℝ) : ℂ) • M) +
        (CFC.sqrt (R h))ᴴ * CFC.sqrt (R h) + (α h : ℂ) • ((h : ℂ) • (Bᴴ + B)) = 1
    rw [hR_sq]
    have hcoeff : (α h : ℂ) + (h : ℂ) ^ 2 * (α h : ℂ) * (c : ℂ) = 1 := by
      have hreal : α h + h ^ 2 * α h * c = 1 := by
        have hden : (1 + h ^ 2 * c : ℝ) ≠ 0 := by positivity
        simp only [α]
        field_simp
      exact_mod_cast hreal
    ext a b
    simp only [R, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_pow]
    linear_combination (1 : Matrix ι ι ℂ) a b * hcoeff
  have hΦ_contr : ∀ h : ℝ, 0 < h → ∀ Y : Matrix ι ι ℂ, (Φ h Y).traceNorm ≤ Y.traceNorm :=
    fun h hh Y ↦ Cslib.Quantum.traceNorm_kraus_le Finset.univ (K h) (hK_tp h hh) Y
  have hΦ_pow_contr : ∀ h : ℝ, 0 < h → ∀ k : ℕ, ∀ Y : Matrix ι ι ℂ,
      ((Φ h ^ k) Y).traceNorm ≤ Y.traceNorm := fun h hh k ↦ by
    induction k with
    | zero => intro Y; simp
    | succ k ih =>
        intro Y
        rw [pow_succ']
        exact (hΦ_contr h hh _).trans (ih Y)
  -- Second-order approximation bound ‖Φ h - (1 + h • L)‖ ≤ C₁ * h² for 0 < h ≤ 1.
  let C₁ : ℝ := c * (1 + ‖L‖) + ‖B‖ ^ 2 + (c + ‖M‖)
  have hC₁_nonneg : 0 ≤ C₁ := by positivity
  have hΦ_approx : ∀ h : ℝ, 0 < h → h ≤ 1 →
      ‖Φ h - (1 + h • L)‖ ≤ C₁ * h ^ 2 := fun h hh hh1 ↦ by
    have hα_pos : 0 < α h := inv_pos.mpr (by positivity)
    have hα_le_one : α h ≤ 1 := by
      rw [show α h = (1 + h ^ 2 * c)⁻¹ from rfl]
      exact inv_le_one_of_one_le₀ (by nlinarith)
    have h1_sub_α : |α h - 1| ≤ c * h ^ 2 := by
      have hden_ge : (1 : ℝ) ≤ 1 + h ^ 2 * c := by nlinarith
      have hdiff : α h - 1 = -(h ^ 2 * c) / (1 + h ^ 2 * c) := by
        have hden : (1 + h ^ 2 * c : ℝ) ≠ 0 := by positivity
        simp only [α]
        field_simp
        ring
      rw [hdiff, abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact (div_le_self (by positivity) hden_ge).trans (by ring_nf; rfl)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y ↦ ?_
    have hL_alg :
        -(B * Y + Y * Bᴴ) + ∑ j : Fin m, F j * Y * (F j)ᴴ = L Y := by
      simp only [L, gkslLindbladian_apply, hamiltonianSuperop_apply, dissipator_apply]
      have hsum_sub :
          ∑ j : Fin m, (F j * Y * (F j)ᴴ - (2⁻¹ : ℂ) • ((F j)ᴴ * F j * Y + Y * ((F j)ᴴ * F j))) =
          (∑ j : Fin m, F j * Y * (F j)ᴴ) - (G * Y + Y * G) := by
        rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum]
        simp only [G, Matrix.smul_mul, Matrix.mul_smul, smul_add]
      rw [hsum_sub]
      simp only [B, hBh, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, neg_smul, smul_sub,
        mul_neg]
      abel
    have hΦ_eq : Φ h Y - (1 + h • L) Y =
        ((α h - 1 : ℝ) : ℂ) • (Y + (h : ℂ) • L Y) +
        ((α h * h ^ 2 : ℝ) : ℂ) • (B * Y * Bᴴ) +
        CFC.sqrt (R h) * Y * (CFC.sqrt (R h))ᴴ := by
      have hsq_α : (Real.sqrt (α h) : ℂ) * (Real.sqrt (α h) : ℂ) = (α h : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hα_pos.le]
      have hsq_h : (Real.sqrt h : ℂ) * (Real.sqrt h : ℂ) = (h : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hh.le]
      have hΦ_sum : Φ h Y = K h none * Y * (K h none)ᴴ +
          CFC.sqrt (R h) * Y * (CFC.sqrt (R h))ᴴ +
          ∑ j : Fin m, K h (some (some j)) * Y * (K h (some (some j)))ᴴ := by
        change ∑ a : Option (Option (Fin m)), K h a * Y * (K h a)ᴴ = _
        simp [Fintype.sum_option, K, add_assoc]
      have hK0 : K h none * Y * (K h none)ᴴ =
          (α h : ℂ) • (Y - (h : ℂ) • (B * Y + Y * Bᴴ) + ((h ^ 2 : ℝ) : ℂ) • (B * Y * Bᴴ)) := by
        simp only [K, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          hsq_α]
        congr 1
        simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, sq, Complex.ofReal_mul, smul_add]
        abel
      have hKj : ∑ j : Fin m, K h (some (some j)) * Y * (K h (some (some j)))ᴴ =
          (α h : ℂ) • ((h : ℂ) • ∑ j : Fin m, F j * Y * (F j)ᴴ) := by
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [K, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1
        rw [Complex.ofReal_mul]
        calc (Real.sqrt (α h) : ℂ) * (Real.sqrt h : ℂ) *
              ((Real.sqrt (α h) : ℂ) * (Real.sqrt h : ℂ))
            = ((Real.sqrt (α h) : ℂ) * (Real.sqrt (α h) : ℂ)) *
              ((Real.sqrt h : ℂ) * (Real.sqrt h : ℂ)) := by ring
          _ = (α h : ℂ) * (h : ℂ) := by rw [hsq_α, hsq_h]
      have hcomb : K h none * Y * (K h none)ᴴ +
          ∑ j : Fin m, K h (some (some j)) * Y * (K h (some (some j)))ᴴ =
          (α h : ℂ) • (Y + (h : ℂ) • L Y) + ((α h * h ^ 2 : ℝ) : ℂ) • (B * Y * Bᴴ) := by
        rw [hK0, hKj, ← hL_alg]
        ext a b
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
          smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
        ring
      change Φ h Y - (Y + h • L Y) = _
      rw [hΦ_sum]
      have hrearr :
          K h none * Y * (K h none)ᴴ + CFC.sqrt (R h) * Y * (CFC.sqrt (R h))ᴴ +
            ∑ j : Fin m, K h (some (some j)) * Y * (K h (some (some j)))ᴴ =
          (K h none * Y * (K h none)ᴴ +
            ∑ j : Fin m, K h (some (some j)) * Y * (K h (some (some j)))ᴴ) +
          CFC.sqrt (R h) * Y * (CFC.sqrt (R h))ᴴ := by abel
      rw [hrearr, hcomb]
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    change ‖Φ h Y - (1 + h • L) Y‖ ≤ C₁ * h ^ 2 * ‖Y‖
    rw [hΦ_eq]
    have hnorm1 : ‖((α h - 1 : ℝ) : ℂ) • (Y + (h : ℂ) • L Y)‖ ≤ c * (1 + ‖L‖) * h ^ 2 * ‖Y‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hYL : ‖Y + (h : ℂ) • L Y‖ ≤ (1 + ‖L‖) * ‖Y‖ := by
        calc ‖Y + (h : ℂ) • L Y‖
            ≤ ‖Y‖ + ‖(h : ℂ) • L Y‖ := norm_add_le _ _
          _ = ‖Y‖ + h * ‖L Y‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hh.le]
          _ ≤ ‖Y‖ + 1 * (‖L‖ * ‖Y‖) := by
              gcongr
              exact L.le_opNorm Y
          _ = (1 + ‖L‖) * ‖Y‖ := by ring
      calc |α h - 1| * ‖Y + (h : ℂ) • L Y‖
          ≤ (c * h ^ 2) * ((1 + ‖L‖) * ‖Y‖) :=
            mul_le_mul h1_sub_α hYL (norm_nonneg _) (by positivity)
        _ = c * (1 + ‖L‖) * h ^ 2 * ‖Y‖ := by ring
    have hnorm2 : ‖((α h * h ^ 2 : ℝ) : ℂ) • (B * Y * Bᴴ)‖ ≤ ‖B‖ ^ 2 * h ^ 2 * ‖Y‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hBYB : ‖B * Y * Bᴴ‖ ≤ ‖B‖ ^ 2 * ‖Y‖ := by
        calc ‖B * Y * Bᴴ‖ ≤ ‖B * Y‖ * ‖Bᴴ‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖B‖ * ‖Y‖) * ‖Bᴴ‖ :=
              mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ = ‖B‖ ^ 2 * ‖Y‖ := by rw [Matrix.l2_opNorm_conjTranspose]; ring
      calc α h * h ^ 2 * ‖B * Y * Bᴴ‖
          ≤ 1 * h ^ 2 * (‖B‖ ^ 2 * ‖Y‖) := by gcongr
        _ = ‖B‖ ^ 2 * h ^ 2 * ‖Y‖ := by ring
    have hnorm3 : ‖CFC.sqrt (R h) * Y * (CFC.sqrt (R h))ᴴ‖ ≤ (c + ‖M‖) * h ^ 2 * ‖Y‖ := by
      have hsqrt_sq : ‖CFC.sqrt (R h)‖ ^ 2 = ‖R h‖ := by
        have hsqrt_psd : (CFC.sqrt (R h)).PosSemidef :=
          Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
        rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hsqrt_psd.isHermitian.eq,
          CFC.sqrt_mul_sqrt_self (R h) (hR_psd h hh).nonneg]
      have hR_norm : ‖R h‖ ≤ (c + ‖M‖) * h ^ 2 := by
        have hpos : 0 ≤ h ^ 2 * α h := by positivity
        rw [show R h = ((h ^ 2 * α h : ℝ) : ℂ) • ((c : ℂ) • (1 : Matrix ι ι ℂ) - M) from rfl,
          norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos]
        have hcM : ‖(c : ℂ) • (1 : Matrix ι ι ℂ) - M‖ ≤ c + ‖M‖ := by
          calc ‖(c : ℂ) • (1 : Matrix ι ι ℂ) - M‖
              ≤ ‖(c : ℂ) • (1 : Matrix ι ι ℂ)‖ + ‖M‖ := norm_sub_le _ _
            _ = c * ‖(1 : Matrix ι ι ℂ)‖ + ‖M‖ := by
                rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
            _ ≤ c * 1 + ‖M‖ := by gcongr; exact Matrix.l2_opNorm_one_le
            _ = c + ‖M‖ := by ring
        calc h ^ 2 * α h * ‖(c : ℂ) • (1 : Matrix ι ι ℂ) - M‖
            ≤ h ^ 2 * 1 * (c + ‖M‖) := by gcongr
          _ = (c + ‖M‖) * h ^ 2 := by ring
      calc ‖CFC.sqrt (R h) * Y * (CFC.sqrt (R h))ᴴ‖
          ≤ ‖CFC.sqrt (R h) * Y‖ * ‖(CFC.sqrt (R h))ᴴ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖CFC.sqrt (R h)‖ * ‖Y‖) * ‖(CFC.sqrt (R h))ᴴ‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ = ‖CFC.sqrt (R h)‖ ^ 2 * ‖Y‖ := by rw [Matrix.l2_opNorm_conjTranspose]; ring
        _ = ‖R h‖ * ‖Y‖ := by rw [hsqrt_sq]
        _ ≤ (c + ‖M‖) * h ^ 2 * ‖Y‖ := mul_le_mul_of_nonneg_right hR_norm (norm_nonneg Y)
    calc ‖((α h - 1 : ℝ) : ℂ) • (Y + (h : ℂ) • L Y) +
            ((α h * h ^ 2 : ℝ) : ℂ) • (B * Y * Bᴴ) +
            CFC.sqrt (R h) * Y * (CFC.sqrt (R h))ᴴ‖
        ≤ ‖((α h - 1 : ℝ) : ℂ) • (Y + (h : ℂ) • L Y) +
            ((α h * h ^ 2 : ℝ) : ℂ) • (B * Y * Bᴴ)‖ +
            ‖CFC.sqrt (R h) * Y * (CFC.sqrt (R h))ᴴ‖ := norm_add_le _ _
      _ ≤ (‖((α h - 1 : ℝ) : ℂ) • (Y + (h : ℂ) • L Y)‖ +
            ‖((α h * h ^ 2 : ℝ) : ℂ) • (B * Y * Bᴴ)‖) +
            ‖CFC.sqrt (R h) * Y * (CFC.sqrt (R h))ᴴ‖ :=
          add_le_add_left (norm_add_le _ _) _
      _ ≤ (c * (1 + ‖L‖) * h ^ 2 * ‖Y‖ + ‖B‖ ^ 2 * h ^ 2 * ‖Y‖) +
            (c + ‖M‖) * h ^ 2 * ‖Y‖ := by gcongr
      _ = C₁ * h ^ 2 * ‖Y‖ := by simp only [C₁]; ring
  -- Telescoping limit as n → ∞ proves (exp (t • L) X).traceNorm ≤ X.traceNorm.
  let C_tot : ℝ := (C₁ + Real.exp (t * ‖L‖) * ‖L‖ ^ 2) *
    (Fintype.card ι : ℝ) * Real.exp (t * ‖L‖) * t ^ 2 * ‖X‖
  have hC_tot_nonneg : 0 ≤ C_tot := by positivity
  suffices hε : ∀ ε > 0, (NormedSpace.exp (t • L) X).traceNorm ≤ X.traceNorm + ε by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < (NormedSpace.exp (t • L) X).traceNorm - X.traceNorm := sub_pos.mpr hlt
    have := hε (((NormedSpace.exp (t • L) X).traceNorm - X.traceNorm) / 2) (by linarith)
    linarith
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (max t (C_tot / ε))
  have hN_pos : 0 < (N : ℝ) := lt_of_le_of_lt (le_trans ht (le_max_left _ _)) hN
  have hN_gt_t : t < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hN_gt_C : C_tot / ε < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  let h : ℝ := t / (N : ℝ)
  have hh_pos : 0 < h := div_pos ht_pos hN_pos
  have hh_le_one : h ≤ 1 := (div_le_one hN_pos).mpr hN_gt_t.le
  have hh_le_t : h ≤ t := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ N := Nat.pos_of_ne_zero (by intro h0; subst h0; simp at hN_pos)
      exact_mod_cast this
    exact div_le_self ht h1
  let A : Superop ι := Φ h
  let E : Superop ι := NormedSpace.exp (h • L)
  have hEN : E ^ N = NormedSpace.exp (t • L) := by
    rw [← NormedSpace.exp_nsmul]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ t hN_pos.ne']
  have hAE : ‖A - E‖ ≤ (C₁ + Real.exp (t * ‖L‖) * ‖L‖ ^ 2) * h ^ 2 := by
    have hsplit : A - E = (A - (1 + h • L)) - (E - (1 + h • L)) := by abel
    rw [hsplit]
    have hE_approx : ‖E - (1 + h • L)‖ ≤ h ^ 2 * Real.exp (t * ‖L‖) * ‖L‖ ^ 2 := by
      calc ‖E - (1 + h • L)‖
          ≤ h ^ 2 * Real.exp (h * ‖L‖) * ‖L‖ ^ 2 := norm_exp_sub_one_sub_smul_le L hh_pos.le
        _ ≤ h ^ 2 * Real.exp (t * ‖L‖) * ‖L‖ ^ 2 := by gcongr
    calc ‖(A - (1 + h • L)) - (E - (1 + h • L))‖
        ≤ ‖A - (1 + h • L)‖ + ‖E - (1 + h • L)‖ := norm_sub_le _ _
      _ ≤ C₁ * h ^ 2 + h ^ 2 * Real.exp (t * ‖L‖) * ‖L‖ ^ 2 :=
          add_le_add (hΦ_approx h hh_pos hh_le_one) hE_approx
      _ = (C₁ + Real.exp (t * ‖L‖) * ‖L‖ ^ 2) * h ^ 2 := by ring
  have hdiff_tr : ((A ^ N - E ^ N) X).traceNorm ≤ C_tot / (N : ℝ) := by
    rw [pow_sub_pow_eq_sum]
    have hsum_apply :
        ((∑ k ∈ Finset.range N, A ^ k * (A - E) * E ^ (N - 1 - k)) X) =
        ∑ k ∈ Finset.range N, (A ^ k * (A - E) * E ^ (N - 1 - k)) X := by
      simp
    rw [hsum_apply]
    have hsum_tr : ∀ (s : Finset ℕ) (f : ℕ → Matrix ι ι ℂ),
        (∑ k ∈ s, f k).traceNorm ≤ ∑ k ∈ s, (f k).traceNorm := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [Matrix.traceNorm_zero]
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (Matrix.traceNorm_add_le _ _).trans (add_le_add_right ih _)
    refine (hsum_tr (Finset.range N) _).trans ?_
    have hterm : ∀ k ∈ Finset.range N,
        ((A ^ k * (A - E) * E ^ (N - 1 - k)) X).traceNorm ≤ C_tot / ((N : ℝ) ^ 2) := fun k _ ↦ by
      have hk_le : N - 1 - k ≤ N := by omega
      have hEk : E ^ (N - 1 - k) = NormedSpace.exp ((((N - 1 - k : ℕ) : ℝ) * h) • L) := by
        rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      have hEk_norm : ‖E ^ (N - 1 - k)‖ ≤ Real.exp (t * ‖L‖) := by
        rw [hEk]
        have hkh : ((N - 1 - k : ℕ) : ℝ) * h ≤ t := by
          have hcast : ((N - 1 - k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk_le
          calc ((N - 1 - k : ℕ) : ℝ) * h ≤ (N : ℝ) * (t / (N : ℝ)) :=
                mul_le_mul_of_nonneg_right hcast hh_pos.le
            _ = t := mul_div_cancel₀ t hN_pos.ne'
        calc ‖NormedSpace.exp ((((N - 1 - k : ℕ) : ℝ) * h) • L)‖
            ≤ Real.exp ‖(((N - 1 - k : ℕ) : ℝ) * h) • L‖ := norm_exp_le_exp_norm_superop _
          _ = Real.exp ((((N - 1 - k : ℕ) : ℝ) * h) * ‖L‖) := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          _ ≤ Real.exp (t * ‖L‖) := by gcongr
      change ((A ^ k) ((A - E) ((E ^ (N - 1 - k)) X))).traceNorm ≤ C_tot / (N : ℝ) ^ 2
      calc ((A ^ k) ((A - E) ((E ^ (N - 1 - k)) X))).traceNorm
          ≤ ((A - E) ((E ^ (N - 1 - k)) X)).traceNorm := hΦ_pow_contr h hh_pos k _
        _ ≤ (Fintype.card ι : ℝ) * ‖(A - E) ((E ^ (N - 1 - k)) X)‖ :=
            traceNorm_le_card_mul_l2OpNorm _
        _ ≤ (Fintype.card ι : ℝ) * (‖A - E‖ * ‖(E ^ (N - 1 - k)) X‖) :=
            mul_le_mul_of_nonneg_left ((A - E).le_opNorm _) (Nat.cast_nonneg _)
        _ ≤ (Fintype.card ι : ℝ) * (‖A - E‖ * (‖E ^ (N - 1 - k)‖ * ‖X‖)) := by
            gcongr
            exact (E ^ (N - 1 - k)).le_opNorm X
        _ ≤ (Fintype.card ι : ℝ) *
              (((C₁ + Real.exp (t * ‖L‖) * ‖L‖ ^ 2) * h ^ 2) * (Real.exp (t * ‖L‖) * ‖X‖)) := by
            gcongr
        _ = C_tot / (N : ℝ) ^ 2 := by
            simp only [C_tot, h, div_pow]
            ring
    calc ∑ k ∈ Finset.range N, ((A ^ k * (A - E) * E ^ (N - 1 - k)) X).traceNorm
        ≤ ∑ _ ∈ Finset.range N, C_tot / (N : ℝ) ^ 2 := Finset.sum_le_sum hterm
      _ = (N : ℝ) * (C_tot / (N : ℝ) ^ 2) := by simp
      _ = C_tot / (N : ℝ) := by field_simp
  have hC_div : C_tot / (N : ℝ) ≤ ε := by
    rw [div_le_iff₀ hN_pos]
    have hlt := (div_lt_iff₀ hε).mp hN_gt_C
    linarith
  have htri :
      ((E ^ N) X).traceNorm ≤ ((A ^ N) X).traceNorm + ((A ^ N - E ^ N) X).traceNorm := by
    have hEq : (E ^ N) X = (A ^ N) X + -((A ^ N - E ^ N) X) := by
      change (E ^ N) X = (A ^ N) X + -((A ^ N) X - (E ^ N) X)
      abel
    calc ((E ^ N) X).traceNorm
        = ((A ^ N) X + -((A ^ N - E ^ N) X)).traceNorm := by rw [hEq]
      _ ≤ ((A ^ N) X).traceNorm + (-((A ^ N - E ^ N) X)).traceNorm := Matrix.traceNorm_add_le _ _
      _ = ((A ^ N) X).traceNorm + ((A ^ N - E ^ N) X).traceNorm := by rw [Matrix.traceNorm_neg]
  rw [← hEN]
  calc ((E ^ N) X).traceNorm
      ≤ ((A ^ N) X).traceNorm + ((A ^ N - E ^ N) X).traceNorm := htri
    _ ≤ X.traceNorm + C_tot / (N : ℝ) := add_le_add (hΦ_pow_contr h hh_pos N X) hdiff_tr
    _ ≤ X.traceNorm + ε := add_le_add_right hC_div _

/-- Every GKSL Lindbladian semigroup `e^{t ℒ}` (`t ≥ 0`) has diamond norm at most `1`
(`main.tex:269`). -/
theorem diamondNorm_exp_lindbladian_le_one {L : Superop ι} (hL : IsLindbladian L)
    {t : ℝ} (ht : 0 ≤ t) :
    diamondNorm (NormedSpace.exp (t • L)) ≤ 1 := by
  rcases isLindbladian_iff.mp hL with ⟨H, hH, m, F, rfl⟩
  refine diamondNorm_le_iff.mpr fun X hX ↦ ?_
  rw [stabilize_exp_gkslLindbladian]
  have hHkron : (H ⊗ₖ (1 : Matrix ι ι ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext a b
    by_cases h : a.2 = b.2
    · simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, h,
        ↓reduceIte, mul_one, eq_comm]
      exact (congrFun (congrFun hH.eq a.1) b.1).symm
    · have h' : b.2 ≠ a.2 := Ne.symm h
      simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, h, h']
  exact (traceNorm_exp_gkslLindbladian_le hHkron (fun j ↦ F j ⊗ₖ 1) ht X).trans hX

/-- **Lemma 1** (`daml`, `main.tex:253-270`):
Given two GKSL Lindbladians `ℒ₁` and `ℒ₂` and evolution time `t ≥ 0`,
`‖e^{t ℒ₁} - e^{t ℒ₂}‖_◇ ≤ t ‖ℒ₁ - ℒ₂‖_◇`. -/
theorem lemma_daml {L₁ L₂ : Superop ι} (hL₁ : IsLindbladian L₁) (hL₂ : IsLindbladian L₂)
    {t : ℝ} (ht : 0 ≤ t) :
    diamondNorm (NormedSpace.exp (t • L₁) - NormedSpace.exp (t • L₂)) ≤
      t * diamondNorm (L₁ - L₂) := by
  let _ : NormedAlgebra ℚ (Superop ι) := superopNormedAlgebraRat'
  let f : ℝ → Superop ι := fun s ↦
    NormedSpace.exp ((t - s) • L₂) * (L₁ - L₂) * NormedSpace.exp (s • L₁)
  have hcont : Continuous f := continuous_duhamel_integrand L₁ L₂ t
  rw [duhamel_exp_sub L₁ L₂ t]
  refine (diamondNorm_intervalIntegral_le ht hcont.continuousOn).trans ?_
  have hint : IntervalIntegrable (fun s ↦ diamondNorm (f s)) MeasureTheory.volume 0 t :=
    (continuous_diamondNorm.comp hcont).intervalIntegrable 0 t
  have hmono : ∫ s in (0 : ℝ)..t, diamondNorm (f s) ≤ ∫ _ in (0 : ℝ)..t, diamondNorm (L₁ - L₂) := by
    refine intervalIntegral.integral_mono_on ht hint intervalIntegrable_const fun s hs ↦ ?_
    have h1 : diamondNorm (NormedSpace.exp ((t - s) • L₂)) ≤ 1 :=
      diamondNorm_exp_lindbladian_le_one hL₂ (sub_nonneg.mpr hs.2)
    have h2 : diamondNorm (NormedSpace.exp (s • L₁)) ≤ 1 :=
      diamondNorm_exp_lindbladian_le_one hL₁ hs.1
    have hdn_diff : 0 ≤ diamondNorm (L₁ - L₂) := diamondNorm_nonneg _
    have hdn_e1 : 0 ≤ diamondNorm (NormedSpace.exp (s • L₁)) := diamondNorm_nonneg _
    calc diamondNorm (f s)
        ≤ diamondNorm (NormedSpace.exp ((t - s) • L₂) * (L₁ - L₂)) *
            diamondNorm (NormedSpace.exp (s • L₁)) := diamondNorm_mul_le _ _
      _ ≤ (diamondNorm (NormedSpace.exp ((t - s) • L₂)) * diamondNorm (L₁ - L₂)) *
            diamondNorm (NormedSpace.exp (s • L₁)) :=
          mul_le_mul_of_nonneg_right (diamondNorm_mul_le _ _) hdn_e1
      _ ≤ (1 * diamondNorm (L₁ - L₂)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 hdn_diff) h2 hdn_e1 (by linarith)
      _ = diamondNorm (L₁ - L₂) := by ring
  refine hmono.trans ?_
  simp

end Papers.arxiv_2604_18533
