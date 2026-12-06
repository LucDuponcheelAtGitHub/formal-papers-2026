module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sriram Nagaraj, "Joint Lyapunov
   Certificates for K-Agent Generative AI Governance: Stochastic Stability, Emergent Ensemble
   Risk, and Zero-Knowledge Governance Attestation", arXiv:2608.09087v1,
   https://arxiv.org/abs/2608.09087. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09087.CriticalThreshold
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Topology Dependence and Stationary Lyapunov Ordering (Corollary 4.6)

This module formalizes Section 4.2 (Corollary 4.6) of `arXiv:2608.09087v1` under standard Lean
axioms:

1. **Invariant mean and Kronecker Lyapunov trace reduction**: topology-independent stationary mean
   `coupledStationaryMean_eq` and Kronecker algebraic Lyapunov trace formula
   `trace_coupledStationaryCov_eq_mul_trace`.
2. **Closed-form stationary covariance traces**: exact formulas for Complete, Ring (discrete
   Fourier diagonalization), and Star (hub-spoke symmetry ansatz) topologies (`3 ≤ K`,
   `0 ≤ γ < α_self`).
3. **Corollary 4.6**: `E[V_∞]_complete ≤ E[V_∞]_ring ≤ E[V_∞]_star` (strict for
   `4 ≤ K`, `0 < d`, `0 < γ`, `σ₀ ≠ 0`) together with concrete `K = 5` values.
-/

public section

namespace Papers.arxiv_2608_09087

open MeasureTheory Filter Set Matrix ProbabilityTheory
open scoped BigOperators Matrix InnerProductSpace Kronecker ComplexConjugate NNReal Topology

/-! ### Stationary Mean, Traces, and Topology Ordering (Corollary 4.6) -/

private lemma gammaStar_star_eq {K : ℕ} (hK : 2 ≤ K) (α_self : ℝ) :
    gammaStar α_self (starAdjacency K) = α_self := by
  rw [gammaStar_def, minReEigenvalue_starAdjacency hK]; norm_num

private lemma lyap_add_of_symm_mul {K : ℕ} {M₀ X : Matrix (Fin K) (Fin K) ℝ} {σ₀ : ℝ}
    (hMX : M₀ * X = (σ₀ ^ 2 / 2 : ℝ) • 1) (hX : Xᵀ = X) :
    M₀ * X + X * M₀ᵀ = σ₀ ^ 2 • (1 : Matrix (Fin K) (Fin K) ℝ) := by
  have hT := congr_arg Matrix.transpose hMX
  rw [transpose_mul, hX, transpose_smul, transpose_one] at hT; rw [hMX, hT, ← add_smul]
  congr 1; ring

/-- For any Hurwitz-stable admissible system, the stationary mean `μ_∞` equals
`(γ / (α_self + γ)) • kronVec 1 Φ`, independent of the interaction topology `A`. -/
theorem coupledStationaryMean_eq {K d : ℕ} {α_self γ : ℝ} (hα : 0 < α_self) (hγ : 0 ≤ γ)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A)
    (hM : (-jointDriftMatrix d α_self γ A).IsHurwitzStable) (Φ : EuclideanSpace ℝ (Fin d)) :
    multivariateOUStationaryMean (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ) =
      (γ / (α_self + γ)) • kronVec (fun _ ↦ 1) Φ := by
  let M := jointDriftMatrix d α_self γ A
  have hw : M *ᵥ ((γ / (α_self + γ)) • kronVec (fun _ ↦ 1) Φ).ofLp =
      (jointForcing γ A Φ).ofLp :=
    congr_arg WithLp.ofLp (toEuclideanLin_equilibrium_eq_jointForcing hα hγ hA Φ)
  have hinv := congr_arg (M⁻¹ *ᵥ ·) ((mulVec_ofLp_multivariateOUStationaryMean hM _).trans
    hw.symm)
  rw [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp
    (by simpa only [neg_neg] using hM.isUnit.neg)), one_mulVec, one_mulVec] at hinv
  exact WithLp.ofLp_injective 2 hinv

/-- **Kronecker Lyapunov trace reduction**: if `-(α_self I_K + γ A)` is Hurwitz stable and `X`
solves `(α_self I_K + γ A) X + X (α_self I_K + γ A)ᵀ = σ₀ ^ 2 I_K`, then the stationary OU
covariance trace on `JointState K d` equals `d * X.trace`. -/
theorem trace_coupledStationaryCov_eq_mul_trace {K d : ℕ} {α_self γ : ℝ}
    {A X : Matrix (Fin K) (Fin K) ℝ} (σ₀ : ℝ)
    (hM₀ : (-(α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • A)).IsHurwitzStable)
    (hX : (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • A) * X +
        X * (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • A)ᵀ =
      σ₀ ^ 2 • (1 : Matrix (Fin K) (Fin K) ℝ)) :
    (multivariateOUStationaryCov (jointDriftMatrix d α_self γ A) σ₀).trace =
      (d : ℝ) * X.trace := by
  rcases Nat.eq_zero_or_pos d with rfl | hd; · simp [Matrix.trace]
  let M₀ := α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • A
  let Id : Matrix (Fin d) (Fin d) ℝ := 1
  have hM : (-jointDriftMatrix d α_self γ A).IsHurwitzStable := by
    rw [show -jointDriftMatrix d α_self γ A = (-M₀) ⊗ₖ Id by rw [jointDriftMatrix_eq_kronecker_one,
      ← neg_one_smul ℝ, ← smul_kronecker, neg_one_smul], isHurwitzStable_kronecker_one_iff hd]
    exact hM₀
  have hlyap : jointDriftMatrix d α_self γ A * (X ⊗ₖ Id) +
      (X ⊗ₖ Id) * (jointDriftMatrix d α_self γ A)ᵀ =
      σ₀ ^ 2 • (1 : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ) := by
    rw [jointDriftMatrix_transpose, jointDriftMatrix_eq_kronecker_one,
      jointDriftMatrix_eq_kronecker_one, show α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • Aᵀ =
        M₀ᵀ by dsimp [M₀]; simp [transpose_add, transpose_smul],
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, ← add_kronecker, hX,
      smul_kronecker, one_kronecker_one]
  rw [← eq_multivariateOUStationaryCov_of_mul_add_mul_transpose_eq hM hlyap,
    trace_kronecker, show Id.trace = (d : ℝ) by simp [Id], mul_comm]

/-- Exact stationary Lyapunov expectation `E_π[V(W)] = (1 / 2) * (‖μ_∞‖ ^ 2 + Tr Σ_∞)`. -/
theorem integral_jointLyapunov_coupledStationaryMeasure_eq {K d : ℕ} {α_self γ : ℝ}
    (hα : 0 < α_self) (hγ : 0 ≤ γ) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) (hM : (-jointDriftMatrix d α_self γ A).IsHurwitzStable)
    (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) :
    ∫ y, jointLyapunov y ∂(coupledStationaryMeasure d α_self γ A Φ σ₀) =
      (1 / 2 : ℝ) * (‖(γ / (α_self + γ)) • kronVec (fun _ : Fin K ↦ (1 : ℝ)) Φ‖ ^ 2 +
        (multivariateOUStationaryCov (jointDriftMatrix d α_self γ A) σ₀).trace) := by
  rw [coupledStationaryMeasure_def]; simp_rw [jointLyapunov_eq_half_norm_sq, integral_const_mul]
  rw [integral_norm_sq_multivariateOUStationaryMeasure, coupledStationaryMean_eq hα hγ hA hM Φ]

private lemma completeLyapSol_eq {K : ℕ} (hK : 3 ≤ K) {α_self γ : ℝ} (hα : 0 < α_self)
    (hγ : 0 ≤ γ) (hlt : γ < α_self) (σ₀ : ℝ) :
    ∃ X : Matrix (Fin K) (Fin K) ℝ,
      (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • completeAdjacency K) * X +
          X * (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • completeAdjacency K)ᵀ =
        σ₀ ^ 2 • (1 : Matrix (Fin K) (Fin K) ℝ) ∧
      X.trace = (σ₀ ^ 2 / 2) *
        (1 / (α_self + γ) + ((K : ℝ) - 1) / (α_self - γ / ((K : ℝ) - 1))) := by
  have hK3 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1_pos : 0 < (K : ℝ) - 1 := by linarith
  let a := α_self - γ / ((K : ℝ) - 1); let b := γ / ((K : ℝ) - 1)
  let c := b / (a * (α_self + γ)); let M₀ : Matrix (Fin K) (Fin K) ℝ :=
    α_self • 1 + γ • completeAdjacency K
  let X : Matrix (Fin K) (Fin K) ℝ :=
    Matrix.of fun k j ↦ (σ₀ ^ 2 / 2) * ((if k = j then a⁻¹ else 0) - c)
  have ha_pos : 0 < a := by
    have := div_le_div_of_nonneg_left hγ (by norm_num) (show (2 : ℝ) ≤ K - 1 by linarith)
    dsimp [a]; linarith
  have hsum_pos : 0 < α_self + γ := by linarith
  have hkab : a + (K : ℝ) * b = α_self + γ := by dsimp [a, b]; field_simp [hK1_pos.ne']; ring
  have hc_id : (a + (K : ℝ) * b) * c = b * a⁻¹ := by
    rw [hkab]; dsimp [c]; field_simp [ha_pos.ne', hsum_pos.ne']
  have hMX : M₀ * X = (σ₀ ^ 2 / 2 : ℝ) • 1 := by
    ext k j; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hM₀_e (l : Fin K) : M₀ k l = (if k = l then a else 0) + b := by
      simp only [M₀, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        completeAdjacency_apply, smul_eq_mul, mul_ite, mul_zero, mul_one, a, b,
        div_eq_mul_inv]; split_ifs <;> ring
    simp_rw [hM₀_e, X, Matrix.of_apply, add_mul, Finset.sum_add_distrib, ← mul_assoc,
      ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
      mul_sub, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    by_cases hkj : k = j <;> simp only [hkj, ↓reduceIte]
    · linear_combination (σ₀ ^ 2 / 2) * mul_inv_cancel₀ ha_pos.ne' - (σ₀ ^ 2 / 2) * hc_id
    · linear_combination -(σ₀ ^ 2 / 2) * hc_id
  refine ⟨X, lyap_add_of_symm_mul hMX (by ext k j; simp [X, eq_comm]), ?_⟩
  simp only [Matrix.trace, Matrix.diag, X, Matrix.of_apply, ↓reduceIte, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  rw [show (K : ℝ) * ((σ₀ ^ 2 / 2) * (a⁻¹ - c)) = (σ₀ ^ 2 / 2) * ((K : ℝ) * (a⁻¹ - c)) by ring,
    show (K : ℝ) * (a⁻¹ - c) = 1 / (α_self + γ) + ((K : ℝ) - 1) / a by
      dsimp [c]; rw [← hkab]; field_simp [ha_pos.ne', (by rw [hkab]; exact hsum_pos.ne' :
        a + (K : ℝ) * b ≠ 0)]; ring]

/-- Closed-form stationary covariance trace for the `K`-agent complete graph (`3 ≤ K`,
`0 ≤ γ < α_self`). -/
theorem trace_coupledStationaryCov_complete {K d : ℕ} (hK : 3 ≤ K) {α_self γ : ℝ}
    (hα : 0 < α_self) (hγ : 0 ≤ γ) (hlt : γ < α_self) (σ₀ : ℝ) :
    (multivariateOUStationaryCov (jointDriftMatrix d α_self γ (completeAdjacency K)) σ₀).trace =
      (d : ℝ) * ((σ₀ ^ 2 / 2) *
        (1 / (α_self + γ) + ((K : ℝ) - 1) / (α_self - γ / ((K : ℝ) - 1)))) := by
  have h1 := gammaStar_star_le_ring_le_complete hK hα
  rw [gammaStar_star_eq (K := K) (by omega)] at h1
  have hM₀ := (isHurwitzStable_neg_reducedDrift_iff (by omega) hα hγ
    (isAdmissibleAdjacency_completeAdjacency (K := K) (by omega))).mpr (by linarith [h1.1, h1.2])
  obtain ⟨X, hlyap, htr⟩ := completeLyapSol_eq hK hα hγ hlt σ₀
  rw [trace_coupledStationaryCov_eq_mul_trace σ₀ hM₀ hlyap, htr]

private noncomputable def ringEigVal (K : ℕ) (m : Fin K) : ℝ :=
  Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ))

private noncomputable def fourierEntry (K : ℕ) (m k : Fin K) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (k.1 : ℂ) / (K : ℂ))

private lemma sum_root_unity_int {K : ℕ} (hK : 1 ≤ K) (r : ℤ) :
    (∑ k : Fin K, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k.1 : ℂ) / (K : ℂ))) =
      if (K : ℤ) ∣ r then (K : ℂ) else 0 := by
  have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hterm (k : Fin K) : Complex.exp (2 * Real.pi * Complex.I * (((K : ℤ) * q : ℤ) : ℂ) *
        (k.1 : ℂ) / (K : ℂ)) = 1 := Complex.exp_eq_one_iff.mpr ⟨q * (k.1 : ℤ), by
      rw [show 2 * ↑Real.pi * Complex.I * (((K : ℤ) * q : ℤ) : ℂ) * (k.1 : ℂ) / (K : ℂ) =
        ((q * (k.1 : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by
          push_cast; field_simp [hK_ne]]⟩
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k]; simp
  · let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (K : ℂ))
    have hpow (k : ℕ) : Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (K : ℂ)) =
        ω ^ k := by rw [← Complex.exp_nat_mul]; congr 1; ring
    have hω_pow : ω ^ K = 1 := by
      rw [← hpow K]; exact Complex.exp_eq_one_iff.mpr ⟨r, by field_simp [hK_ne]⟩
    have hω_ne : ω ≠ 1 := fun h1 ↦ hdvd <| by
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
      have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul : (2 * ↑Real.pi * Complex.I) * ((r - (K : ℤ) * q : ℤ) : ℂ) = 0 := by
        push_cast; linear_combination (div_eq_iff hK_ne).mp hq
      exact ⟨q, sub_eq_zero.mp (Int.cast_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2pi))⟩
    rw [Finset.sum_congr rfl fun k _ ↦ hpow k.1, Fin.sum_univ_eq_sum_range (fun k ↦ ω ^ k) K]
    exact (mul_eq_zero.mp (by rw [geom_sum_mul, hω_pow, sub_self])).resolve_right
      (sub_ne_zero.mpr hω_ne)

private lemma fourierEntry_orthog {K : ℕ} (hK : 3 ≤ K) (m₁ m₂ : Fin K) :
    ∑ k : Fin K, conj (fourierEntry K m₁ k) * fourierEntry K m₂ k =
      if m₁ = m₂ then (K : ℂ) else 0 := by
  have hterm (k : Fin K) : conj (fourierEntry K m₁ k) * fourierEntry K m₂ k = Complex.exp
      (2 * Real.pi * Complex.I * (((m₂.1 : ℤ) - (m₁.1 : ℤ) : ℤ) : ℂ) * (k.1 : ℂ) / (K : ℂ)) := by
    dsimp [fourierEntry]; rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    push_cast; ring
  simp_rw [hterm, sum_root_unity_int (K := K) (by omega)]
  have hdvd : ((K : ℤ) ∣ (m₂.1 : ℤ) - (m₁.1 : ℤ)) ↔ m₁ = m₂ := by
    refine ⟨fun ⟨q, _⟩ ↦ Fin.ext ?_, fun h ↦ by simp [h]⟩; have := m₁.2; have := m₂.2
    rcases lt_trichotomy q 0 with _ | rfl | _ <;> [exfalso; omega; exfalso] <;> nlinarith
  simp [hdvd]

private lemma ringAdjacency_mul_fourierMatrix {K : ℕ} (hK : 3 ≤ K) :
    (ringAdjacency K).map (algebraMap ℝ ℂ) * Matrix.of (fun k m ↦ fourierEntry K m k) =
      Matrix.of (fun k m ↦ fourierEntry K m k) *
        Matrix.diagonal (fun m : Fin K ↦ (ringEigVal K m : ℂ)) := by
  have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let next : Fin K → Fin K := fun k ↦ if hk : k.1 + 1 < K then ⟨k.1 + 1, hk⟩ else ⟨0, by omega⟩
  let prev : Fin K → Fin K := fun k ↦ if k.1 = 0 then ⟨K - 1, by omega⟩ else ⟨k.1 - 1, by omega⟩
  have hmod (x : Fin K) : (x.1 + 1) % K = if x.1 + 1 < K then x.1 + 1 else 0 := by
    split_ifs with h <;> [exact Nat.mod_eq_of_lt h;
      rw [show x.1 + 1 = K by have := x.2; omega, Nat.mod_self]]
  have hnb (k j : Fin K) : ((j.1 + 1) % K = k.1 ∨ (k.1 + 1) % K = j.1) ↔
      (j = prev k ∨ j = next k) := by
    have := k.2; have := j.2; rw [hmod j, hmod k, Fin.ext_iff, Fin.ext_iff]
    dsimp [prev, next]; split_ifs <;> dsimp <;> omega
  have hne (k : Fin K) : prev k ≠ next k := fun h ↦ by
    have hv := congr_arg Fin.val h; have := k.2; dsimp [prev, next] at hv
    split_ifs at hv <;> dsimp at hv <;> omega
  have hnext_f (m k : Fin K) : fourierEntry K m (next k) =
      fourierEntry K m k * Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) / (K : ℂ)) := by
    dsimp [fourierEntry, next]; rw [← Complex.exp_add]; split_ifs with hk
    · simp only [Nat.cast_add, Nat.cast_one]; congr 1; ring
    · have hk_eq : (k.1 : ℂ) + 1 = K := by have := k.2; exact_mod_cast (by omega : k.1 + 1 = K)
      rw [show 2 * ↑Real.pi * Complex.I * ↑m.1 * ↑k.1 / ↑K +
          2 * ↑Real.pi * Complex.I * ↑m.1 / ↑K = ↑(m.1 : ℤ) * (2 * ↑Real.pi * Complex.I) by
          calc _ = 2 * ↑Real.pi * Complex.I * ↑m.1 * (↑k.1 + 1) / ↑K := by ring
            _ = _ := by rw [hk_eq]; push_cast; field_simp [hK_ne],
        Complex.exp_eq_one_iff.mpr ⟨(m.1 : ℤ), rfl⟩]; simp
  have hprev_f (m k : Fin K) : fourierEntry K m (prev k) =
      fourierEntry K m k * Complex.exp (-(2 * Real.pi * Complex.I * (m.1 : ℂ) / (K : ℂ))) := by
    have hnp : next (prev k) = k := by
      ext; have := k.2; by_cases hk0 : k.1 = 0 <;> simp only [next, prev, hk0, ↓reduceIte] <;>
        split_ifs <;> first | omega | rfl | (dsimp; omega)
    have h := hnext_f m (prev k); rw [hnp] at h
    rw [h, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  ext k m; rw [Matrix.mul_apply, Matrix.mul_diagonal]
  have hcongr (j : Fin K) : (ringAdjacency K).map (algebraMap ℝ ℂ) k j * fourierEntry K m j =
      if j ∈ ({prev k, next k} : Finset (Fin K)) then (1 / 2 : ℂ) * fourierEntry K m j
      else 0 := by
    simp only [Matrix.map_apply, Complex.coe_algebraMap, ringAdjacency_apply]
    by_cases h : j ∈ ({prev k, next k} : Finset (Fin K))
    · simp [h, (hnb k j).mpr (by simpa using h)]
    · simp [h, show ¬ ((j.1 + 1) % K = k.1 ∨ (k.1 + 1) % K = j.1) from
        fun h0 ↦ h (by simpa using (hnb k j).mp h0)]
  simp_rw [Matrix.of_apply, hcongr, ← Finset.sum_filter]
  rw [show Finset.univ.filter (· ∈ ({prev k, next k} : Finset (Fin K))) = {prev k, next k} by
      ext; simp, Finset.sum_pair (hne k), ← mul_add, hprev_f, hnext_f]
  let θ : ℝ := 2 * Real.pi * (m.1 : ℝ) / (K : ℝ)
  rw [show 2 * ↑Real.pi * Complex.I * (m.1 : ℂ) / (K : ℂ) = (θ : ℂ) * Complex.I by
    dsimp [θ]; push_cast; ring]
  change (1 / 2 : ℂ) * _ = fourierEntry K m k * (Real.cos θ : ℂ)
  rw [Complex.ofReal_cos, Complex.cos, neg_mul]; ring

private lemma ringLyapSol_eq {K : ℕ} (hK : 3 ≤ K) {α_self γ : ℝ} (hγ : 0 ≤ γ) (hlt : γ < α_self)
    (σ₀ : ℝ) :
    ∃ X : Matrix (Fin K) (Fin K) ℝ,
      (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • ringAdjacency K) * X +
          X * (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • ringAdjacency K)ᵀ =
        σ₀ ^ 2 • (1 : Matrix (Fin K) (Fin K) ℝ) ∧
      X.trace = (σ₀ ^ 2 / 2) * ∑ m : Fin K, 1 / (α_self + γ * ringEigVal K m) := by
  let F : Matrix (Fin K) (Fin K) ℂ := Matrix.of fun k m ↦ fourierEntry K m k
  have hK_c : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hF_orth : Fᴴ * F = (K : ℂ) • 1 := by
    ext m₁ m₂; simp [F, Matrix.mul_apply, Matrix.conjTranspose_apply,
      fourierEntry_orthog hK m₁ m₂, Matrix.one_apply]
  have hFFH : F * Fᴴ = (K : ℂ) • 1 := by
    have h := congr_arg ((K : ℂ) • ·) (mul_eq_one_comm.mp (show ((K : ℂ)⁻¹ • Fᴴ) * F = 1 by
      rw [Matrix.smul_mul, hF_orth, smul_smul, inv_mul_cancel₀ hK_c, one_smul]))
    rwa [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hK_c, one_smul] at h
  let eigVal (m : Fin K) : ℝ := α_self + γ * ringEigVal K m
  have heig_pos (m : Fin K) : 0 < eigVal m := by
    have := Real.neg_one_le_cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ))
    dsimp [eigVal, ringEigVal]; nlinarith
  let D : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal fun m ↦ (eigVal m : ℂ)
  let Dinv : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal fun m ↦ ((eigVal m)⁻¹ : ℂ)
  have hDDinv : D * Dinv = 1 := by
    ext m₁ m₂; by_cases h : m₁ = m₂ <;> simp [D, Dinv, Matrix.one_apply, h, (heig_pos _).ne']
  let M₀ : Matrix (Fin K) (Fin K) ℝ := α_self • 1 + γ • ringAdjacency K
  let M₀ℂ : Matrix (Fin K) (Fin K) ℂ := M₀.map (algebraMap ℝ ℂ)
  have hM₀F : M₀ℂ * F = F * D := by
    have hM₀_eq : M₀ℂ = (α_self : ℂ) • 1 + (γ : ℂ) • (ringAdjacency K).map (algebraMap ℝ ℂ) := by
      ext k j; simp only [M₀ℂ, M₀, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Complex.coe_algebraMap, Complex.ofReal_add,
        Complex.ofReal_mul]; split_ifs <;> simp
    rw [hM₀_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      ringAdjacency_mul_fourierMatrix hK]; conv_lhs => lhs; rw [← Matrix.mul_one F]
    rw [← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add]
    congr 1; ext m₁ m₂; by_cases h : m₁ = m₂ <;> simp [D, eigVal, h]
  let Z : Matrix (Fin K) (Fin K) ℂ := ((σ₀ ^ 2 / (2 * (K : ℝ)) : ℝ) : ℂ) • (F * Dinv * Fᴴ)
  have hM₀Z : M₀ℂ * Z = ((σ₀ ^ 2 / 2 : ℝ) : ℂ) • 1 := by
    dsimp [Z]; rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hM₀F,
      Matrix.mul_assoc F D Dinv, hDDinv, Matrix.mul_one, hFFH]; ext k j; simp; field_simp [hK_c]
  let X : Matrix (Fin K) (Fin K) ℝ := Z.map Complex.re
  have hMX : M₀ * X = (σ₀ ^ 2 / 2 : ℝ) • 1 := by
    ext k j; have hre := congr_arg Complex.re (congr_fun₂ hM₀Z k j)
    have hlhs : ((M₀ℂ * Z) k j).re = (M₀ * X) k j := by
      simp only [Matrix.mul_apply, M₀ℂ, Matrix.map_apply, Complex.coe_algebraMap, Complex.re_sum,
        Complex.re_ofReal_mul, X]
    have hrhs : ((((σ₀ ^ 2 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)) k j).re =
        ((σ₀ ^ 2 / 2 : ℝ) • (1 : Matrix (Fin K) (Fin K) ℝ)) k j := by
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp only [mul_one, Complex.ofReal_re, mul_zero, Complex.zero_re]
    rw [← hlhs, ← hrhs, hre]
  have hZ_herm : Zᴴ = Z := by
    have hDinvH : Dinvᴴ = Dinv := by
      ext m₁ m₂; by_cases h : m₁ = m₂ <;> simp [Dinv, h, Ne.symm, Matrix.conjTranspose_apply]
    dsimp [Z]; simp [conjTranspose_mul, hDinvH, Matrix.mul_assoc]
  have hX_symm : Xᵀ = X := by
    ext k j; simpa [X, Matrix.conjTranspose_apply] using
      congr_arg Complex.re (congr_fun₂ hZ_herm k j)
  refine ⟨X, lyap_add_of_symm_mul hMX hX_symm, ?_⟩
  have hdiag (k : Fin K) : X k k = (σ₀ ^ 2 / (2 * (K : ℝ))) * ∑ m : Fin K, 1 / eigVal m := by
    have hFD (m : Fin K) : (F * Dinv) k m = fourierEntry K m k * ((eigVal m)⁻¹ : ℂ) := by
      simp [F, Dinv, Matrix.mul_diagonal]
    have hZkk : Z k k = ((σ₀ ^ 2 / (2 * (K : ℝ)) : ℝ) : ℂ) * ∑ m : Fin K, ((eigVal m)⁻¹ : ℂ) := by
      simp only [Z, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, hFD, F, Matrix.of_apply,
        Matrix.conjTranspose_apply]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hunit : fourierEntry K m k * star (fourierEntry K m k) = 1 := by
        dsimp [fourierEntry]; rw [← Complex.exp_conj, ← Complex.exp_add]
        convert Complex.exp_zero; simp [map_ofNat, Complex.conj_ofReal]; ring
      rw [mul_assoc, mul_comm ((eigVal m)⁻¹ : ℂ), ← mul_assoc, hunit, one_mul]
    have hre := congr_arg Complex.re hZkk; rw [Complex.re_ofReal_mul, Complex.re_sum] at hre
    simpa [X, Matrix.map_apply, one_div, ← Complex.ofReal_inv] using hre
  simp only [Matrix.trace, Matrix.diag, hdiag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  dsimp [eigVal]; field_simp [(Nat.cast_ne_zero.mpr (by omega) : (K : ℝ) ≠ 0)]

/-- Closed-form stationary covariance trace for the `K`-agent bidirectional ring graph (`3 ≤ K`,
`0 ≤ γ < α_self`). -/
theorem trace_coupledStationaryCov_ring {K d : ℕ} (hK : 3 ≤ K) {α_self γ : ℝ}
    (hα : 0 < α_self) (hγ : 0 ≤ γ) (hlt : γ < α_self) (σ₀ : ℝ) :
    (multivariateOUStationaryCov (jointDriftMatrix d α_self γ (ringAdjacency K)) σ₀).trace =
      (d : ℝ) * ((σ₀ ^ 2 / 2) *
        ∑ m : Fin K, 1 / (α_self + γ * Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ)))) := by
  have h1 := gammaStar_star_le_ring_le_complete hK hα
  rw [gammaStar_star_eq (K := K) (by omega)] at h1
  have hM₀ := (isHurwitzStable_neg_reducedDrift_iff (by omega) hα hγ
    (isAdmissibleAdjacency_ringAdjacency hK)).mpr (by linarith [h1.1])
  obtain ⟨X, hlyap, htr⟩ := ringLyapSol_eq hK hγ hlt σ₀
  rw [trace_coupledStationaryCov_eq_mul_trace σ₀ hM₀ hlyap, htr]; rfl

private lemma starLyapSol_eq {K : ℕ} (hK : 3 ≤ K) {α_self γ : ℝ} (hα : 0 < α_self)
    (hγ : 0 ≤ γ) (hlt : γ < α_self) (σ₀ : ℝ) :
    ∃ X : Matrix (Fin K) (Fin K) ℝ,
      (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • starAdjacency K) * X +
          X * (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • starAdjacency K)ᵀ =
        σ₀ ^ 2 • (1 : Matrix (Fin K) (Fin K) ℝ) ∧
      X.trace = (σ₀ ^ 2 / 2) * ((K : ℝ) / α_self +
        ((K : ℝ) ^ 2 / (2 * ((K : ℝ) - 1))) * (γ ^ 2 / (α_self * (α_self ^ 2 - γ ^ 2)))) := by
  let z₀ : Fin K := ⟨0, by omega⟩; let S := Finset.univ.erase z₀
  let M₀ : Matrix (Fin K) (Fin K) ℝ := α_self • 1 + γ • starAdjacency K
  have hKm1_pos : 0 < (K : ℝ) - 1 := by linarith [show (3 : ℝ) ≤ K by exact_mod_cast hK]
  have hdiff_pos : 0 < α_self ^ 2 - γ ^ 2 := by nlinarith
  let a : ℝ := (σ₀ ^ 2 / 2) * (1 / α_self +
    ((K : ℝ) / (2 * ((K : ℝ) - 1))) * (γ ^ 2 / (α_self * (α_self ^ 2 - γ ^ 2))))
  let b : ℝ := -(σ₀ ^ 2 / 2) * ((K : ℝ) / (2 * ((K : ℝ) - 1))) * (γ / (α_self ^ 2 - γ ^ 2))
  let d' : ℝ := -(γ / α_self) * b
  let X : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun k j ↦
    if k = j then a else if k.1 = 0 ∨ j.1 = 0 then b else d'
  have hX_diag (k : Fin K) : X k k = a := by simp [X]
  have hX0 {j : Fin K} (hj : j ≠ z₀) : X z₀ j = b ∧ X j z₀ = b := by simp [X, z₀, hj, hj.symm]
  have hX_spoke {k j : Fin K} (hkj : k ≠ j) (hk : k.1 ≠ 0) (hj : j.1 ≠ 0) : X k j = d' := by
    simp [X, hkj, hk, hj]
  have hX_symm : Xᵀ = X := by ext k j; simp [X, eq_comm, or_comm]
  have hcardS : (S.card : ℝ) = (K : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_fin, Nat.cast_sub (by omega),
      Nat.cast_one]
  have hMX_hub (j : Fin K) :
      (M₀ * X) z₀ j = α_self * X z₀ j + (γ / ((K : ℝ) - 1)) * ∑ l ∈ S, X l j := by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]
    simp only [M₀, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, starAdjacency_apply,
      smul_eq_mul, show z₀.1 = 0 from rfl, ↓reduceIte, mul_zero, add_zero, mul_one]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l hl ↦ by
      have hl0 : l.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hl (Fin.ext h)
      simp only [(Finset.ne_of_mem_erase hl).symm, hl0, ↓reduceIte, mul_zero, zero_add]; ring
  have hMX_spoke {k : Fin K} (hk : k.1 ≠ 0) (j : Fin K) :
      (M₀ * X) k j = α_self * X k j + γ * X z₀ j := by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]
    have hkz : k ≠ z₀ := fun h ↦ hk (congr_arg Fin.val h)
    rw [Finset.sum_eq_single k (fun l hl hlk ↦ by
        have hl0 : l.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hl (Fin.ext h)
        simp [M₀, Matrix.add_apply, Matrix.smul_apply, starAdjacency_apply, hk, hl0, hlk.symm])
      (fun h ↦ False.elim (h (Finset.mem_erase.mpr ⟨hkz, Finset.mem_univ k⟩))), add_comm]
    simp [M₀, hkz, hk, show z₀.1 = 0 from rfl]
  have hsum_spoke_spoke {j : Fin K} (hj : j.1 ≠ 0) :
      ∑ l ∈ S, X l j = a + ((K : ℝ) - 2) * d' := by
    have hj_mem : j ∈ S := Finset.mem_erase.mpr
      ⟨fun h ↦ hj (congr_arg Fin.val h), Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj_mem, hX_diag j, Finset.sum_congr rfl (fun l hl ↦ hX_spoke
        (Finset.ne_of_mem_erase hl)
        (fun h ↦ Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl) (Fin.ext h)) hj),
      Finset.sum_const, Finset.card_erase_of_mem hj_mem, nsmul_eq_mul, Nat.cast_sub
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_fin]; omega),
      Nat.cast_one, hcardS]; ring
  have h0j {j : Fin K} (hj : j.1 ≠ 0) : (M₀ * X) z₀ j + (M₀ * X) j z₀ = 0 := by
    have hjz : j ≠ z₀ := fun h ↦ hj (congr_arg Fin.val h)
    rw [hMX_hub j, hMX_spoke hj z₀, hsum_spoke_spoke hj, (hX0 hjz).1, (hX0 hjz).2, hX_diag z₀]
    dsimp [d', a, b]; field_simp [hα.ne', hKm1_pos.ne', hdiff_pos.ne']; ring
  refine ⟨X, ?_, ?_⟩
  · rw [show X * M₀ᵀ = (M₀ * X)ᵀ by rw [transpose_mul, hX_symm]]; ext k j
    rw [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hk : k.1 = 0 <;> by_cases hj : j.1 = 0
    · obtain rfl : k = z₀ := Fin.ext hk; obtain rfl : j = z₀ := Fin.ext hj
      rw [hMX_hub z₀, Finset.sum_congr rfl fun l hl ↦ (hX0 (Finset.ne_of_mem_erase hl)).2,
        Finset.sum_const, nsmul_eq_mul, hcardS, hX_diag z₀]; simp only [↓reduceIte, mul_one]
      dsimp [a, b]; field_simp [hα.ne', hKm1_pos.ne', hdiff_pos.ne']; ring
    · obtain rfl : k = z₀ := Fin.ext hk
      simp only [show z₀ ≠ j from fun h ↦ hj (h ▸ rfl), ↓reduceIte, mul_zero]; exact h0j hj
    · obtain rfl : j = z₀ := Fin.ext hj
      simp only [show k ≠ z₀ from fun h ↦ hk (h ▸ rfl), ↓reduceIte, mul_zero]
      rw [add_comm]; exact h0j hk
    · have hkz : k ≠ z₀ := fun h ↦ hk (congr_arg Fin.val h)
      have hjz : j ≠ z₀ := fun h ↦ hj (congr_arg Fin.val h)
      by_cases hkj : k = j
      · subst hkj; rw [hMX_spoke hk k, hX_diag k, (hX0 hkz).1]; simp only [↓reduceIte, mul_one]
        dsimp [a, b]; field_simp [hα.ne', hKm1_pos.ne', hdiff_pos.ne']; ring
      · rw [hMX_spoke hk j, hMX_spoke hj k, hX_spoke hkj hk hj, hX_spoke (Ne.symm hkj) hj hk,
          (hX0 hjz).1, (hX0 hkz).1]; simp only [hkj, ↓reduceIte, mul_zero]
        dsimp [d']; field_simp [hα.ne']; ring
  · simp only [Matrix.trace, Matrix.diag, hX_diag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    dsimp [a]; field_simp [hα.ne', hKm1_pos.ne', hdiff_pos.ne']

/-- Closed-form stationary covariance trace for the `K`-agent star graph (`3 ≤ K`,
`0 ≤ γ < α_self`). -/
theorem trace_coupledStationaryCov_star {K d : ℕ} (hK : 3 ≤ K) {α_self γ : ℝ} (hα : 0 < α_self)
    (hγ : 0 ≤ γ) (hlt : γ < α_self) (σ₀ : ℝ) :
    (multivariateOUStationaryCov (jointDriftMatrix d α_self γ (starAdjacency K)) σ₀).trace =
      (d : ℝ) * ((σ₀ ^ 2 / 2) * ((K : ℝ) / α_self +
        ((K : ℝ) ^ 2 / (2 * ((K : ℝ) - 1))) * (γ ^ 2 / (α_self * (α_self ^ 2 - γ ^ 2))))) := by
  have hgs : γ < gammaStar α_self (starAdjacency K) := by
    rwa [gammaStar_star_eq (K := K) (by omega)]
  have hM₀ := (isHurwitzStable_neg_reducedDrift_iff (by omega) hα hγ
    (isAdmissibleAdjacency_starAdjacency (by omega))).mpr hgs
  obtain ⟨X, hlyap, htr⟩ := starLyapSol_eq hK hα hγ hlt σ₀
  rw [trace_coupledStationaryCov_eq_mul_trace σ₀ hM₀ hlyap, htr]

private lemma sum_cos_ring_eq_zero {K : ℕ} (hK : 3 ≤ K) :
    ∑ m : Fin K, Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ)) = 0 := by
  have h1 := sum_root_unity_int (by omega : 1 ≤ K) 1
  have hdvd : ¬ ((K : ℤ) ∣ 1) := fun ⟨q, _⟩ ↦ by
    rcases lt_trichotomy q 0 with _ | rfl | _ <;> nlinarith [show (3 : ℤ) ≤ K by omega]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd)] at h1
  have hre := congr_arg Complex.re h1
  simp only [Complex.re_sum, Complex.zero_re, Int.cast_one, mul_one] at hre
  refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans hre
  rw [show (2 * ↑Real.pi * Complex.I * (m.1 : ℂ) / (K : ℂ)) =
    ((2 * Real.pi * (m.1 : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.mul_I_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im,
    neg_zero, add_zero]

private lemma completeTraceFactor_le_and_lt_ringTraceFactor {K : ℕ} (hK : 3 ≤ K)
    {α_self γ : ℝ} (hα : 0 < α_self) (hγ : 0 ≤ γ) (hlt : γ < α_self) :
    1 / (α_self + γ) + ((K : ℝ) - 1) / (α_self - γ / ((K : ℝ) - 1)) ≤
      ∑ m : Fin K, 1 / (α_self + γ * Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ))) ∧
    (4 ≤ K → 0 < γ →
      1 / (α_self + γ) + ((K : ℝ) - 1) / (α_self - γ / ((K : ℝ) - 1)) <
        ∑ m : Fin K, 1 / (α_self + γ * Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ)))) := by
  let z₀ : Fin K := ⟨0, by omega⟩; let S := Finset.univ.erase z₀
  have hK3 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hKm1_pos : 0 < (K : ℝ) - 1 := by linarith
  let x : Fin K → ℝ := fun m ↦ Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ))
  let x₀ : ℝ := -1 / ((K : ℝ) - 1)
  have hx_pos (m : Fin K) : 0 < α_self + γ * x m := by
    have := Real.neg_one_le_cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ)); nlinarith
  have hx₀_pos : 0 < α_self + γ * x₀ := by
    have := div_le_div_of_nonneg_left hγ (by norm_num) (show (2 : ℝ) ≤ K - 1 by linarith)
    rw [show γ * x₀ = -(γ / ((K : ℝ) - 1)) by dsimp [x₀]; ring]; linarith
  have hcardS : (S.card : ℝ) = (K : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_fin, Nat.cast_sub (by omega),
      Nat.cast_one]
  have hsum_er : ∑ m ∈ S, (x m - x₀) = 0 := by
    have hsum0 : ∑ m : Fin K, x m = 0 := sum_cos_ring_eq_zero hK
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀), show x z₀ = 1 by simp [x, z₀]] at hsum0
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcardS,
      show ∑ m ∈ S, x m = -1 by linarith]; dsimp [x₀]; field_simp [hKm1_pos.ne']; ring
  have hconv (m : Fin K) : 1 / (α_self + γ * x m) - 1 / (α_self + γ * x₀) +
      γ * (x m - x₀) / (α_self + γ * x₀) ^ 2 =
      γ ^ 2 * (x m - x₀) ^ 2 / ((α_self + γ * x m) * (α_self + γ * x₀) ^ 2) := by
    field_simp [(hx_pos m).ne', hx₀_pos.ne']; ring
  have hterm_nn (m : Fin K) : 0 ≤ 1 / (α_self + γ * x m) - 1 / (α_self + γ * x₀) +
      γ * (x m - x₀) / (α_self + γ * x₀) ^ 2 := by rw [hconv m]; positivity [(hx_pos m).le]
  have hdiff_eq : (∑ m : Fin K, 1 / (α_self + γ * x m)) -
      (1 / (α_self + γ) + ((K : ℝ) - 1) / (α_self - γ / ((K : ℝ) - 1))) =
      ∑ m ∈ S, (1 / (α_self + γ * x m) - 1 / (α_self + γ * x₀) +
        γ * (x m - x₀) / (α_self + γ * x₀) ^ 2) := by
    have hlin : ∑ m ∈ S, γ * (x m - x₀) / (α_self + γ * x₀) ^ 2 = 0 := by
      simp_rw [mul_div_assoc, ← Finset.mul_sum, div_eq_mul_inv, ← Finset.sum_mul, hsum_er]; simp
    have hconst : ∑ m ∈ S, 1 / (α_self + γ * x₀) =
        ((K : ℝ) - 1) / (α_self - γ / ((K : ℝ) - 1)) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcardS]; dsimp [x₀]; field_simp [hKm1_pos.ne']; ring
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hlin, add_zero, hconst,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ z₀),
      show 1 / (α_self + γ * x z₀) = 1 / (α_self + γ) by simp [x, z₀]]; ring
  refine ⟨?_, fun hK4 hγ_pos ↦ ?_⟩
  · linarith [hdiff_eq, Finset.sum_nonneg fun m (_ : m ∈ S) ↦ hterm_nn m]
  · let m₁ : Fin K := ⟨1, by omega⟩
    have hm₁_mem : m₁ ∈ S := Finset.mem_erase.mpr
      ⟨fun h ↦ by have hv := congr_arg Fin.val h; simp [m₁, z₀] at hv, Finset.mem_univ m₁⟩
    have hm₁_pos : 0 < 1 / (α_self + γ * x m₁) - 1 / (α_self + γ * x₀) +
        γ * (x m₁ - x₀) / (α_self + γ * x₀) ^ 2 := by
      rw [hconv m₁]
      have hx₁_nn : 0 ≤ x m₁ := Real.cos_nonneg_of_mem_Icc
        ⟨le_trans (by linarith [Real.pi_pos])
            (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (m₁.1 : ℝ) / (K : ℝ)), by
          have hK4' : (4 : ℝ) ≤ K := by exact_mod_cast hK4
          dsimp [m₁]; rw [Nat.cast_one, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [Real.pi_pos]⟩
      have hx₀_neg : x₀ < 0 := div_neg_of_neg_of_pos (by norm_num) hKm1_pos
      exact div_pos (mul_pos (sq_pos_of_pos hγ_pos) (sq_pos_of_ne_zero (by linarith)))
        (mul_pos (hx_pos m₁) (sq_pos_of_pos hx₀_pos))
    linarith [hdiff_eq, Finset.sum_pos' (fun m _ ↦ hterm_nn m) ⟨m₁, hm₁_mem, hm₁_pos⟩]

private lemma ring_odd_sum_nonneg {K : ℕ} (hK : 3 ≤ K) {α_self γ : ℝ} (hα : 0 < α_self)
    (hγ : 0 ≤ γ) (hlt : γ < α_self) :
    let x : Fin K → ℝ := fun m ↦ Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ))
    0 ≤ ∑ m : Fin K, γ * x m / (α_self ^ 2 - γ ^ 2 * x m ^ 2) := by
  intro x; rcases eq_or_lt_of_le hγ with rfl | hγ_pos; · simp
  let r : ℝ := (γ / α_self) ^ 2; have hr_nn : 0 ≤ r := sq_nonneg _
  have hr_lt : r < 1 := by
    have := (div_lt_one hα).mpr hlt; have := div_nonneg hγ_pos.le hα.le; dsimp [r]; nlinarith
  have hu_nn (m : Fin K) : 0 ≤ r * x m ^ 2 := mul_nonneg hr_nn (sq_nonneg _)
  have hu_lt (m : Fin K) : r * x m ^ 2 < 1 := by
    have := Real.cos_sq_le_one (2 * Real.pi * (m.1 : ℝ) / (K : ℝ)); nlinarith
  have hterm (m : Fin K) : γ * x m / (α_self ^ 2 - γ ^ 2 * x m ^ 2) =
      (γ / α_self ^ 2) * ∑' n : ℕ, r ^ n * x m ^ (2 * n + 1) := by
    have hmul : x m * ∑' n : ℕ, (r * x m ^ 2) ^ n = ∑' n : ℕ, r ^ n * x m ^ (2 * n + 1) := by
      rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [mul_pow, ← pow_mul]; ring
    rw [tsum_geometric_of_lt_one (hu_nn m) (hu_lt m)] at hmul
    rw [show α_self ^ 2 - γ ^ 2 * x m ^ 2 = α_self ^ 2 * (1 - r * x m ^ 2) by
      dsimp [r]; field_simp [hα.ne'], ← hmul]; field_simp [hα.ne', (sub_pos.mpr (hu_lt m)).ne']
  have hsum_ble (m : Fin K) : Summable fun n : ℕ ↦ r ^ n * x m ^ (2 * n + 1) :=
    ((summable_geometric_of_lt_one (hu_nn m) (hu_lt m)).mul_left (x m)).congr fun n ↦ by
      rw [mul_pow, ← pow_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum]; refine mul_nonneg (by positivity) ?_
  rw [← Summable.tsum_finsetSum (fun m _ ↦ hsum_ble m)]
  exact tsum_nonneg fun n ↦ by
    rw [← Finset.mul_sum]; exact mul_nonneg (pow_nonneg hr_nn n) (sum_cos_pow_ring_nonneg hK _)

private lemma ringTraceFactor_le_and_lt_starTraceFactor {K : ℕ} (hK : 3 ≤ K) {α_self γ : ℝ}
    (hα : 0 < α_self) (hγ : 0 ≤ γ) (hlt : γ < α_self) :
    ∑ m : Fin K, 1 / (α_self + γ * Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ))) ≤
      (K : ℝ) / α_self +
        ((K : ℝ) ^ 2 / (2 * ((K : ℝ) - 1))) * (γ ^ 2 / (α_self * (α_self ^ 2 - γ ^ 2))) ∧
    (0 < γ →
      ∑ m : Fin K, 1 / (α_self + γ * Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ))) <
        (K : ℝ) / α_self +
          ((K : ℝ) ^ 2 / (2 * ((K : ℝ) - 1))) * (γ ^ 2 / (α_self * (α_self ^ 2 - γ ^ 2)))) := by
  let x : Fin K → ℝ := fun m ↦ Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ))
  have hdiff_pos : 0 < α_self ^ 2 - γ ^ 2 := by nlinarith
  have hx_den_pos (m : Fin K) : 0 < α_self ^ 2 - γ ^ 2 * x m ^ 2 := by
    have := Real.cos_sq_le_one (2 * Real.pi * (m.1 : ℝ) / (K : ℝ)); nlinarith [sq_nonneg γ]
  have hx_lin_pos (m : Fin K) : 0 < α_self + γ * x m := by
    have := Real.neg_one_le_cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ)); nlinarith
  have hsplit (m : Fin K) : 1 / (α_self + γ * x m) =
      α_self / (α_self ^ 2 - γ ^ 2 * x m ^ 2) - γ * x m / (α_self ^ 2 - γ ^ 2 * x m ^ 2) := by
    field_simp [(hx_lin_pos m).ne', (hx_den_pos m).ne']; ring
  have heven_le (m : Fin K) : α_self / (α_self ^ 2 - γ ^ 2 * x m ^ 2) ≤
      1 / α_self + (γ ^ 2 / (α_self * (α_self ^ 2 - γ ^ 2))) * x m ^ 2 := by
    have hdiff : α_self / (α_self ^ 2 - γ ^ 2 * x m ^ 2) - 1 / α_self =
        (γ ^ 2 * x m ^ 2) / (α_self * (α_self ^ 2 - γ ^ 2 * x m ^ 2)) := by
      field_simp [hα.ne', (hx_den_pos m).ne']; ring
    have hden_le : α_self * (α_self ^ 2 - γ ^ 2) ≤
        α_self * (α_self ^ 2 - γ ^ 2 * x m ^ 2) := by
      have hcos := Real.cos_sq_le_one (2 * Real.pi * (m.1 : ℝ) / (K : ℝ))
      have hsq_le : γ ^ 2 * x m ^ 2 ≤ γ ^ 2 := by
        simpa [x] using mul_le_of_le_one_right (sq_nonneg γ) hcos
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hsq_le (α_self ^ 2)) hα.le
    have := div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg γ) (sq_nonneg (x m)))
      (mul_pos hα hdiff_pos) hden_le
    linarith [show (γ ^ 2 * x m ^ 2) / (α_self * (α_self ^ 2 - γ ^ 2)) =
      (γ ^ 2 / (α_self * (α_self ^ 2 - γ ^ 2))) * x m ^ 2 by ring]
  have heven_sum : ∑ m : Fin K, α_self / (α_self ^ 2 - γ ^ 2 * x m ^ 2) ≤
      (K : ℝ) / α_self + ((K : ℝ) / 2) * (γ ^ 2 / (α_self * (α_self ^ 2 - γ ^ 2))) :=
    (Finset.sum_le_sum fun m _ ↦ heven_le m).trans_eq <| by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, sum_cos_sq_ring hK]; ring
  have hodd_nn := ring_odd_sum_nonneg hK hα hγ hlt
  have hK0 : (0 : ℝ) < K := by positivity
  have hKm1_pos : 0 < (K : ℝ) - 1 := by linarith [show (3 : ℝ) ≤ K by exact_mod_cast hK]
  have hbase : ∑ m : Fin K, 1 / (α_self + γ * x m) ≤
      (K : ℝ) / α_self + ((K : ℝ) / 2) * (γ ^ 2 / (α_self * (α_self ^ 2 - γ ^ 2))) := by
    simp_rw [hsplit, Finset.sum_sub_distrib]; linarith
  have hcoeff_lt : (K : ℝ) / 2 < (K : ℝ) ^ 2 / (2 * ((K : ℝ) - 1)) := by
    rw [div_lt_div_iff₀ two_pos (by positivity)]; nlinarith
  refine ⟨?_, fun hγ_pos ↦ ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hcoeff_lt.le
      (by positivity : 0 ≤ γ ^ 2 / (α_self * (α_self ^ 2 - γ ^ 2)))]
  · linarith [mul_lt_mul_of_pos_right hcoeff_lt
      (div_pos (sq_pos_of_pos hγ_pos) (mul_pos hα hdiff_pos))]

private lemma coupledStationaryLyap_three_eq {K d : ℕ} (hK : 3 ≤ K) (hd : 0 < d) {α_self γ : ℝ}
    (hα : 0 < α_self) (hγ : 0 ≤ γ) (hstab : γ < gammaStar α_self (starAdjacency K))
    (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) :
    let L := (1 / 2 : ℝ) * ‖(γ / (α_self + γ)) • kronVec (fun _ : Fin K ↦ (1 : ℝ)) Φ‖ ^ 2
    let c := (1 / 2 : ℝ) * ((d : ℝ) * (σ₀ ^ 2 / 2))
    ∫ y, jointLyapunov y ∂(coupledStationaryMeasure d α_self γ (completeAdjacency K) Φ σ₀) =
      L + c * (1 / (α_self + γ) + ((K : ℝ) - 1) / (α_self - γ / ((K : ℝ) - 1))) ∧
    ∫ y, jointLyapunov y ∂(coupledStationaryMeasure d α_self γ (ringAdjacency K) Φ σ₀) =
      L + c * ∑ m : Fin K, 1 / (α_self + γ * Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ))) ∧
    ∫ y, jointLyapunov y ∂(coupledStationaryMeasure d α_self γ (starAdjacency K) Φ σ₀) =
      L + c * ((K : ℝ) / α_self + ((K : ℝ) ^ 2 / (2 * ((K : ℝ) - 1))) *
        (γ ^ 2 / (α_self * (α_self ^ 2 - γ ^ 2)))) := by
  have hord := gammaStar_star_le_ring_le_complete hK hα
  have hlt : γ < α_self := by rwa [gammaStar_star_eq (K := K) (by omega)] at hstab
  have hstab_iff {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A)
      (hltA : γ < gammaStar α_self A) :=
    (isHurwitzStable_neg_jointDriftMatrix_iff (K := K) (d := d) (by omega) hd hα hγ hA).mpr hltA
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_jointLyapunov_coupledStationaryMeasure_eq hα hγ
      (isAdmissibleAdjacency_completeAdjacency (by omega)) (hstab_iff
        (isAdmissibleAdjacency_completeAdjacency (by omega)) (by linarith [hord.1, hord.2]))
      Φ σ₀, trace_coupledStationaryCov_complete hK hα hγ hlt σ₀]; ring
  · rw [integral_jointLyapunov_coupledStationaryMeasure_eq hα hγ
      (isAdmissibleAdjacency_ringAdjacency hK) (hstab_iff (isAdmissibleAdjacency_ringAdjacency hK)
        (by linarith [hord.1])) Φ σ₀, trace_coupledStationaryCov_ring hK hα hγ hlt σ₀]; ring
  · rw [integral_jointLyapunov_coupledStationaryMeasure_eq hα hγ
      (isAdmissibleAdjacency_starAdjacency (by omega))
      (hstab_iff (isAdmissibleAdjacency_starAdjacency (by omega)) hstab) Φ σ₀,
      trace_coupledStationaryCov_star hK hα hγ hlt σ₀]; ring

/-- **Corollary 4.6 — Topology ordering**: for `3 ≤ K` and
`0 ≤ γ < gammaStar α_self (starAdjacency K)`, the exact critical thresholds increase from Star to
Ring to Complete while the stationary Lyapunov expectations satisfy
`E[V_∞]_complete ≤ E[V_∞]_ring ≤ E[V_∞]_star`. -/
theorem corollary_topology_ordering {K d : ℕ} (hK : 3 ≤ K) {α_self γ : ℝ} (hα : 0 < α_self)
    (hγ : 0 ≤ γ) (hstab : γ < gammaStar α_self (starAdjacency K))
    (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) :
    (gammaStar α_self (starAdjacency K) ≤ gammaStar α_self (ringAdjacency K) ∧
      gammaStar α_self (ringAdjacency K) ≤ gammaStar α_self (completeAdjacency K)) ∧
    ∫ y, jointLyapunov y ∂(coupledStationaryMeasure d α_self γ (completeAdjacency K) Φ σ₀) ≤
      ∫ y, jointLyapunov y ∂(coupledStationaryMeasure d α_self γ (ringAdjacency K) Φ σ₀) ∧
    ∫ y, jointLyapunov y ∂(coupledStationaryMeasure d α_self γ (ringAdjacency K) Φ σ₀) ≤
      ∫ y, jointLyapunov y ∂(coupledStationaryMeasure d α_self γ (starAdjacency K) Φ σ₀) := by
  have hord := gammaStar_star_le_ring_le_complete hK hα
  have hlt : γ < α_self := by rwa [gammaStar_star_eq (K := K) (by omega)] at hstab
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero_V (A : Matrix (Fin K) (Fin K) ℝ) :
        ∫ y, jointLyapunov y ∂(coupledStationaryMeasure 0 α_self γ A Φ σ₀) = 0 := by
      simp_rw [fun y : JointState K 0 ↦ show jointLyapunov y = 0 by
          rw [jointLyapunov_eq_half_norm_sq, show y = 0 from Subsingleton.elim y 0]; simp,
        integral_zero]
    rw [hzero_V, hzero_V, hzero_V]; exact ⟨hord, le_rfl, le_rfl⟩
  · obtain ⟨hc, hr, hs⟩ := coupledStationaryLyap_three_eq hK hd hα hγ hstab Φ σ₀; rw [hc, hr, hs]
    have hcr := (completeTraceFactor_le_and_lt_ringTraceFactor hK hα hγ hlt).1
    have hrs := (ringTraceFactor_le_and_lt_starTraceFactor hK hα hγ hlt).1
    have hfac_nn : 0 ≤ (1 / 2 : ℝ) * ((d : ℝ) * (σ₀ ^ 2 / 2)) := by positivity
    refine ⟨hord, ?_, ?_⟩ <;> nlinarith

/-- Strict stationary Lyapunov ordering `E[V_∞]_complete < E[V_∞]_ring < E[V_∞]_star` when
`4 ≤ K`, `0 < d`, `0 < γ < α_self`, and `σ₀ ≠ 0`. -/
theorem corollary_topology_strict_ordering {K d : ℕ} (hK : 4 ≤ K) (hd : 0 < d) {α_self γ : ℝ}
    (hα : 0 < α_self) (hγ : 0 < γ) (hstab : γ < gammaStar α_self (starAdjacency K))
    (Φ : EuclideanSpace ℝ (Fin d)) {σ₀ : ℝ} (hσ : σ₀ ≠ 0) :
    ∫ y, jointLyapunov y ∂(coupledStationaryMeasure d α_self γ (completeAdjacency K) Φ σ₀) <
      ∫ y, jointLyapunov y ∂(coupledStationaryMeasure d α_self γ (ringAdjacency K) Φ σ₀) ∧
    ∫ y, jointLyapunov y ∂(coupledStationaryMeasure d α_self γ (ringAdjacency K) Φ σ₀) <
      ∫ y, jointLyapunov y ∂(coupledStationaryMeasure d α_self γ (starAdjacency K) Φ σ₀) := by
  have hK3 : 3 ≤ K := by omega
  have hlt : γ < α_self := by rwa [gammaStar_star_eq (K := K) (by omega)] at hstab
  obtain ⟨hc, hr, hs⟩ := coupledStationaryLyap_three_eq hK3 hd hα hγ.le hstab Φ σ₀
  rw [hc, hr, hs]
  have hcr := (completeTraceFactor_le_and_lt_ringTraceFactor hK3 hα hγ.le hlt).2 hK hγ
  have hrs := (ringTraceFactor_le_and_lt_starTraceFactor hK3 hα hγ.le hlt).2 hγ
  have hfac_pos : 0 < (1 / 2 : ℝ) * ((d : ℝ) * (σ₀ ^ 2 / 2)) := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have := sq_pos_of_ne_zero hσ; positivity
  exact ⟨by nlinarith, by nlinarith⟩

/-- Concrete `K = 5` non-vacuity and strict separation witness (`α_self = 1 / 10`, `γ = 1 / 20`,
`Φ = 0`, `σ₀ = 1`, `d = 1`): exact critical thresholds and exact stationary Lyapunov expectations
for Complete (`275 / 21`), Ring, and Star (`725 / 48`). -/
theorem topology_ordering_five_concrete :
    gammaStar (1 / 10) (starAdjacency 5) = 1 / 10 ∧
    gammaStar (1 / 10) (starAdjacency 5) < gammaStar (1 / 10) (ringAdjacency 5) ∧
    gammaStar (1 / 10) (ringAdjacency 5) < gammaStar (1 / 10) (completeAdjacency 5) ∧
    gammaStar (1 / 10) (completeAdjacency 5) = 2 / 5 ∧
    ∫ y, jointLyapunov y ∂(coupledStationaryMeasure 1 (1 / 10) (1 / 20)
      (completeAdjacency 5) 0 1) = 275 / 21 ∧
    ∫ y, jointLyapunov y ∂(coupledStationaryMeasure 1 (1 / 10) (1 / 20)
      (starAdjacency 5) 0 1) = 725 / 48 ∧
    ∫ y, jointLyapunov y ∂(coupledStationaryMeasure 1 (1 / 10) (1 / 20)
      (completeAdjacency 5) 0 1) <
      ∫ y, jointLyapunov y ∂(coupledStationaryMeasure 1 (1 / 10) (1 / 20)
        (ringAdjacency 5) 0 1) ∧
    ∫ y, jointLyapunov y ∂(coupledStationaryMeasure 1 (1 / 10) (1 / 20)
      (ringAdjacency 5) 0 1) <
      ∫ y, jointLyapunov y ∂(coupledStationaryMeasure 1 (1 / 10) (1 / 20)
        (starAdjacency 5) 0 1) := by
  have hgs_s := gammaStar_starAdjacency_five
  have hgs_c : gammaStar (1 / 10) (completeAdjacency 5) = 2 / 5 := by
    rw [gammaStar_def, minReEigenvalue_completeAdjacency_five]; norm_num
  have hgs_lt := (gammaStar_star_lt_ring_and_ring_lt_complete_iff (K := 5) (α_self := 1 / 10)
    (by decide) (by norm_num)).mpr ⟨by decide, ⟨2, rfl⟩⟩
  have hstab : (1 / 20 : ℝ) < gammaStar (1 / 10) (starAdjacency 5) := by rw [hgs_s]; norm_num
  let hcA := isAdmissibleAdjacency_completeAdjacency (K := 5) (by decide)
  let hsA := isAdmissibleAdjacency_starAdjacency (K := 5) (by decide)
  have hMc := (isHurwitzStable_neg_jointDriftMatrix_iff (K := 5) (d := 1) (α_self := 1 / 10)
    (γ := 1 / 20) (by decide) (by decide) (by norm_num) (by norm_num) hcA).mpr
    (by linarith [hstab, hgs_lt.1, hgs_lt.2])
  have hMs := (isHurwitzStable_neg_jointDriftMatrix_iff (K := 5) (d := 1) (α_self := 1 / 10)
    (γ := 1 / 20) (by decide) (by decide) (by norm_num) (by norm_num) hsA).mpr hstab
  have hc_val : ∫ y, jointLyapunov y ∂(coupledStationaryMeasure 1 (1 / 10) (1 / 20)
      (completeAdjacency 5) 0 1) = 275 / 21 := by
    rw [integral_jointLyapunov_coupledStationaryMeasure_eq (by norm_num) (by norm_num) hcA hMc 0 1,
      trace_coupledStationaryCov_complete (by decide) (by norm_num) (by norm_num) (by norm_num) 1,
      norm_smul, mul_pow, norm_sq_kronVec, norm_zero]; norm_num
  have hs_val : ∫ y, jointLyapunov y ∂(coupledStationaryMeasure 1 (1 / 10) (1 / 20)
      (starAdjacency 5) 0 1) = 725 / 48 := by
    rw [integral_jointLyapunov_coupledStationaryMeasure_eq (by norm_num) (by norm_num) hsA hMs 0 1,
      trace_coupledStationaryCov_star (by decide) (by norm_num) (by norm_num) (by norm_num) 1,
      norm_smul, mul_pow, norm_sq_kronVec, norm_zero]; norm_num
  have hstrict := corollary_topology_strict_ordering (by decide : 4 ≤ 5) (by decide : 0 < 1)
    (by norm_num) (by norm_num) hstab (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero
  exact ⟨hgs_s, hgs_lt.1, hgs_lt.2, hgs_c, hc_val, hs_val, hstrict.1, hstrict.2⟩

/-- Counterexamples to the unrestricted strict claims of Section 2.4 and Corollary 4.6 at
`K = 2, 3, 4`: at `K = 2`, `ringAdjacency 2` fails admissibility while `starAdjacency 2` equals
`completeAdjacency 2` (same threshold and stationary Lyapunov value); at `K = 3`,
`completeAdjacency 3 = ringAdjacency 3` collapses the Complete–Ring separation; and at `K = 4`,
`gammaStar α_self (ringAdjacency 4) = gammaStar α_self (starAdjacency 4)` collapses the Ring–Star
threshold separation (whereas `E[V_∞]` is strictly ordered by `corollary_topology_strict_ordering`).
See `gammaStar_star_lt_ring_and_ring_lt_complete_iff` for the sharp `5 ≤ K ∧ Odd K` threshold
characterization. -/
theorem counterexample_cor_topology_two_three_four {d : ℕ} (hd : 0 < d) {α_self γ : ℝ}
    (hα : 0 < α_self) (hγ : 0 ≤ γ) (hstab : γ < α_self)
    (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) :
    ¬ IsAdmissibleAdjacency (ringAdjacency 2) ∧
    (starAdjacency 2 = completeAdjacency 2 ∧
      (-jointDriftMatrix d α_self γ (starAdjacency 2)).IsHurwitzStable ∧
      gammaStar α_self (starAdjacency 2) = gammaStar α_self (completeAdjacency 2) ∧
      ∫ y, jointLyapunov y ∂(coupledStationaryMeasure d α_self γ (starAdjacency 2) Φ σ₀) =
        ∫ y, jointLyapunov y ∂(coupledStationaryMeasure d α_self γ (completeAdjacency 2) Φ σ₀)) ∧
    (completeAdjacency 3 = ringAdjacency 3 ∧
      (-jointDriftMatrix d α_self γ (ringAdjacency 3)).IsHurwitzStable ∧
      gammaStar α_self (ringAdjacency 3) = gammaStar α_self (completeAdjacency 3) ∧
      ∫ y, jointLyapunov y ∂(coupledStationaryMeasure d α_self γ (completeAdjacency 3) Φ σ₀) =
        ∫ y, jointLyapunov y ∂(coupledStationaryMeasure d α_self γ (ringAdjacency 3) Φ σ₀)) ∧
    gammaStar α_self (starAdjacency 4) = gammaStar α_self (ringAdjacency 4) := by
  have h2 := starAdjacency_two_degeneracy.1
  have h3 := (completeAdjacency_three_eq_ringAdjacency_three α_self).1
  have hM2 : (-jointDriftMatrix d α_self γ (starAdjacency 2)).IsHurwitzStable :=
    (isHurwitzStable_neg_jointDriftMatrix_iff (by decide) hd hα hγ
      (isAdmissibleAdjacency_starAdjacency (by decide))).mpr
      (by rwa [gammaStar_star_eq (by decide)])
  have hord3 := gammaStar_star_le_ring_le_complete (K := 3) (by decide) hα
  have hM3 : (-jointDriftMatrix d α_self γ (ringAdjacency 3)).IsHurwitzStable :=
    (isHurwitzStable_neg_jointDriftMatrix_iff (by decide) hd hα hγ
      (isAdmissibleAdjacency_ringAdjacency (by decide))).mpr
      (lt_of_lt_of_le (by rwa [gammaStar_star_eq (by decide)]) hord3.1)
  refine ⟨not_isAdmissibleAdjacency_ringAdjacency_two, ⟨h2, hM2, by rw [h2], by rw [h2]⟩,
    ⟨h3, hM3, by rw [h3], by rw [h3]⟩, (gammaStar_ring_four_eq_star_four α_self).symm⟩

end Papers.arxiv_2608_09087
