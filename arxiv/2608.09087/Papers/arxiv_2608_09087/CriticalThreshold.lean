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

public import Papers.arxiv_2608_09087.Defs
public import PaperLib.Probability.Diffusion.MultivariateOUStationary
public import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Critical Coupling Threshold and Phase Regimes (Theorem 4.2)

This module formalizes Section 4.1 (Theorem 4.2) of `arXiv:2608.09087v1` under standard Lean
axioms:

1. **Exact Hurwitz stability characterization**:
   `(-jointDriftMatrix d α_self γ A).IsHurwitzStable ↔ γ < gammaStar α_self A` (for `0 < K`,
   `0 < d`, `0 < α_self`, `0 ≤ γ`, `IsAdmissibleAdjacency A`), plus `gammaCert ≤ gammaStar`.
2. **Theorem 4.2**: full trichotomy across stable (`γ < γ*`), critical (`γ = γ*`), and
   unstable (`γ > γ*`) regimes (uniqueness via characteristic functions, linear covariance trace
   growth `(1 / 2) * d * σ₀ ^ 2 * t ≤ E[V(W_t)]`, nonexistence of invariant laws at criticality,
   and exponential divergence for both real and general complex eigenvectors).
-/

public section

namespace Papers.arxiv_2608_09087

open MeasureTheory Filter Set Matrix ProbabilityTheory
open scoped BigOperators Matrix InnerProductSpace Kronecker ComplexConjugate NNReal Topology

/-! ### Section 1: Coupled Process Definitions and Hurwitz Equivalence -/

/-- Markov transition kernel `P_t(w₀, ·)` of the coupled `K`-agent Ornstein–Uhlenbeck system. -/
@[nolint defsWithUnderscore]
noncomputable def coupledKernel {K : ℕ} (d : ℕ) (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ t : ℝ) : Kernel (JointState K d) (JointState K d) :=
  multivariateOUKernel (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ) σ₀ t

/-- Definitional expansion of `coupledKernel`. -/
theorem coupledKernel_def {K : ℕ} (d : ℕ) (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ t : ℝ) :
    coupledKernel d α_self γ A Φ σ₀ t =
      multivariateOUKernel (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ) σ₀ t := by rfl

/-- Pointwise evaluation of `coupledKernel`. -/
@[simp] theorem coupledKernel_apply {K : ℕ} (d : ℕ) (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ t : ℝ)
    (w₀ : JointState K d) : coupledKernel d α_self γ A Φ σ₀ t w₀ =
      multivariateOUKernel (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ) σ₀ t w₀ := by
  rfl

/-- `coupledKernel` is a Markov kernel. -/
instance instIsMarkovKernelCoupledKernel {K : ℕ} (d : ℕ) (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ t : ℝ) :
    IsMarkovKernel (coupledKernel d α_self γ A Φ σ₀ t) := by
  rw [coupledKernel_def]; infer_instance

/-- Stationary Gaussian probability distribution `π` of the coupled `K`-agent OU system. -/
@[nolint defsWithUnderscore]
noncomputable def coupledStationaryMeasure {K : ℕ} (d : ℕ) (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) :
    Measure (JointState K d) :=
  multivariateOUStationaryMeasure (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ) σ₀

/-- Definitional expansion of `coupledStationaryMeasure`. -/
theorem coupledStationaryMeasure_def {K : ℕ} (d : ℕ) (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) :
    coupledStationaryMeasure d α_self γ A Φ σ₀ =
      multivariateOUStationaryMeasure (jointDriftMatrix d α_self γ A)
        (jointForcing γ A Φ) σ₀ := by rfl

/-- `coupledStationaryMeasure` is a probability measure. -/
instance instIsProbabilityMeasureCoupledStationaryMeasure {K : ℕ} (d : ℕ) (α_self γ : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) :
    IsProbabilityMeasure (coupledStationaryMeasure d α_self γ A Φ σ₀) := by
  rw [coupledStationaryMeasure_def]; infer_instance

private lemma mulVec_kronecker_one_complex {K d : ℕ} (B : Matrix (Fin K) (Fin K) ℝ)
    (v : Fin K × Fin d → ℂ) (k : Fin K) (i : Fin d) :
    (((B ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).map (algebraMap ℝ ℂ)) *ᵥ v) (k, i) =
      ∑ j : Fin K, (B k j : ℂ) * v (j, i) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.map_apply, kronecker_apply,
    Matrix.one_apply, Complex.coe_algebraMap]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp

/-- For `0 < d`, Hurwitz stability of `B ⊗ I_d` is equivalent to Hurwitz stability of `B`. -/
theorem isHurwitzStable_kronecker_one_iff {K d : ℕ} (hd : 0 < d)
    (B : Matrix (Fin K) (Fin K) ℝ) :
    (B ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).IsHurwitzStable ↔ B.IsHurwitzStable := by
  simp only [isHurwitzStable_iff_forall_eigenvector]
  refine ⟨fun h z u hu hBu ↦ ?_, fun h z v hv hBv ↦ ?_⟩
  · let i₀ : Fin d := ⟨0, hd⟩; obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hu
    refine h z (fun p ↦ if p.2 = i₀ then u p.1 else 0)
      (fun h0 ↦ hk₀ (by simpa [i₀] using congr_fun h0 (k₀, i₀))) ?_
    ext ⟨k, i⟩; rw [mulVec_kronecker_one_complex]; by_cases hi : i = i₀
    · subst hi; simpa [mulVec, dotProduct, Matrix.map_apply] using congr_fun hBu k
    · simp [hi]
  · obtain ⟨⟨k₀, i₀⟩, hk₀⟩ := Function.ne_iff.mp hv
    refine h z (fun k ↦ v (k, i₀)) (fun h0 ↦ hk₀ (congr_fun h0 k₀)) ?_
    ext k; have hrow := congr_fun hBv (k, i₀); rw [mulVec_kronecker_one_complex] at hrow
    simpa [mulVec, dotProduct, Matrix.map_apply] using hrow

/-- Exact Hurwitz equivalence for the reduced `K × K` drift matrix `-(α_self • 1 + γ • A)`. -/
theorem isHurwitzStable_neg_reducedDrift_iff {K : ℕ} (hK : 0 < K) {α_self γ : ℝ}
    (hα : 0 < α_self) (hγ : 0 ≤ γ) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) :
    (-(α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • A)).IsHurwitzStable ↔
      γ < gammaStar α_self A := by
  have hmin_neg := minReEigenvalue_neg (hA.two_le hK) hA
  have hmin_pos : 0 < |minReEigenvalue A| := abs_pos.mpr hmin_neg.ne
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · rw [show -(α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + (0 : ℝ) • A) = (-α_self) • 1 from by
      ext _ _; simp, isHurwitzStable_smul_one_iff]
    exact ⟨fun _ ↦ by rw [gammaStar_def]; exact div_pos hα hmin_pos, fun _ ↦ neg_lt_zero.mpr hα⟩
  · rw [isHurwitzStable_iff_forall_eigenvector]
    have hmap : (-(α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • A)).map (algebraMap ℝ ℂ) =
        -((α_self : ℂ) • 1 + (γ : ℂ) • A.map (algebraMap ℝ ℂ)) := by
      ext k j; by_cases h : k = j <;> simp [h]
    have hspec : (∀ (z : ℂ) (v : Fin K → ℂ), v ≠ 0 → (-(α_self • (1 : Matrix (Fin K) (Fin K) ℝ) +
          γ • A)).map (algebraMap ℝ ℂ) *ᵥ v = z • v → z.re < 0) ↔
        ∀ w : ℂ, Polynomial.aeval w A.charpoly = 0 → 0 < α_self + γ * w.re := by
      refine ⟨fun h z hz ↦ ?_, fun hall μ v hv_ne hμv ↦ ?_⟩
      · obtain ⟨v, hv_ne, heig⟩ := exists_right_eigenvector_of_aeval_charpoly_eq_zero hz
        have hμv : (-(α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • A)).map
            (algebraMap ℝ ℂ) *ᵥ v = (-((α_self : ℂ) + (γ : ℂ) * z)) • v := by
          rw [hmap, neg_mulVec, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, heig]
          ext k; simp; ring
        have hre := h _ v hv_ne hμv; simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hre; linarith
      · rw [hmap, neg_mulVec, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec] at hμv
        let w : ℂ := -(μ + (α_self : ℂ)) / (γ : ℂ)
        have heig : A.map (algebraMap ℝ ℂ) *ᵥ v = w • v := by
          ext k; have hk := congr_fun hμv k
          simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
          rw [div_mul_eq_mul_div, eq_div_iff (Complex.ofReal_ne_zero.mpr hγ_pos.ne')]
          linear_combination -hk
        have hre := hall w (aeval_charpoly_eq_zero_of_mulVec_eq_smul hv_ne heig)
        have hw_re : w.re = -(μ.re + α_self) / γ := by dsimp [w]; rw [Complex.div_ofReal_re]; simp
        rw [hw_re, mul_div_cancel₀ _ hγ_pos.ne'] at hre; linarith
    rw [hspec]; refine ⟨fun h ↦ ?_, fun hlt z hz ↦ ?_⟩
    · obtain ⟨z, hz, hre⟩ := exists_aeval_charpoly_eq_zero_re_eq_minReEigenvalue hK A
      have := h z hz; rw [hre, gammaStar_def, lt_div_iff₀ hmin_pos, abs_of_neg hmin_neg] at *
      linarith
    · rw [gammaStar_def, lt_div_iff₀ hmin_pos, abs_of_neg hmin_neg] at hlt
      have := minReEigenvalue_le_re_of_aeval_charpoly_eq_zero hK hz; nlinarith

/-- **Exact Hurwitz stability equivalence for `jointDriftMatrix`** (Theorem 4.2):
`-jointDriftMatrix d α_self γ A` is Hurwitz stable if and only if `γ < gammaStar α_self A`. -/
theorem isHurwitzStable_neg_jointDriftMatrix_iff {K d : ℕ} (hK : 0 < K) (hd : 0 < d)
    {α_self γ : ℝ} (hα : 0 < α_self) (hγ : 0 ≤ γ) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) :
    (-jointDriftMatrix d α_self γ A).IsHurwitzStable ↔ γ < gammaStar α_self A := by
  have heq : -jointDriftMatrix d α_self γ A = (-(α_self • (1 : Matrix (Fin K) (Fin K) ℝ) +
      γ • A)) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [jointDriftMatrix_eq_kronecker_one, ← neg_one_smul ℝ, ← smul_kronecker, neg_one_smul]
  rw [heq, isHurwitzStable_kronecker_one_iff hd, isHurwitzStable_neg_reducedDrift_iff hK hα hγ hA]

/-- Strict Lyapunov stability certificate `γ < gammaCert α_self A` implies
`γ < gammaStar α_self A`. -/
theorem lt_gammaStar_of_lt_gammaCert {K : ℕ} (hK : 2 ≤ K) {α_self γ : ℝ} (hα : 0 < α_self)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A)
    (hlt : γ < gammaCert α_self A) : γ < gammaStar α_self A :=
  lt_of_lt_of_le hlt (gammaCert_le_gammaStar hK hα hA)

/-- Any coupling satisfying the sufficient Lyapunov certificate `γ < gammaCert α_self A` yields
a Hurwitz-stable joint drift matrix `-jointDriftMatrix d α_self γ A`. -/
theorem isHurwitzStable_neg_jointDriftMatrix_of_lt_gammaCert {K d : ℕ} (hK : 0 < K) (hd : 0 < d)
    {α_self γ : ℝ} (hα : 0 < α_self) (hγ : 0 ≤ γ) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) (hlt : γ < gammaCert α_self A) :
    (-jointDriftMatrix d α_self γ A).IsHurwitzStable :=
  (isHurwitzStable_neg_jointDriftMatrix_iff hK hd hα hγ hA).mpr
    (lt_gammaStar_of_lt_gammaCert (hA.two_le hK) hα hA hlt)

/-! ### Section 2: Matrix-Exponential Helpers and Characteristic-Function Uniqueness -/

private lemma mulVec_exp_smul_eq_of_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) {e : ℝ → ι → ℝ} (he : ∀ r : ℝ, HasDerivAt e (B *ᵥ e r) r) (t : ℝ) :
    e t = NormedSpace.exp (t • B) *ᵥ e 0 := by
  open scoped Matrix.Norms.L2Operator in
  let instRatMat : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  let g (r : ℝ) : ι → ℝ := NormedSpace.exp (-r • B) *ᵥ e r
  have hg_const : g t = g 0 := by
    ext i; have hgi (r : ℝ) : HasDerivAt (fun u ↦ g u i) 0 r := by
      have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (-u • B))
          (-(NormedSpace.exp (-r • B) * B)) r := by
        simpa only [smul_neg, ← neg_smul, mul_neg] using hasDerivAt_exp_smul_const (-B) r
      refine (HasDerivAt.fun_sum fun j _ ↦ ((entryLinearMap ℝ ℝ i j).toContinuousLinearMap
        |>.hasFDerivAt.comp_hasDerivAt r hexp).congr_deriv rfl |>.mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt r
          (he r))).congr_deriv ?_
      have hz : (-(NormedSpace.exp (-r • B) * B) *ᵥ e r +
          NormedSpace.exp (-r • B) *ᵥ (B *ᵥ e r)) i = 0 := by
        rw [neg_mulVec, ← mulVec_mulVec, neg_add_cancel, Pi.zero_apply]
      simp only [Pi.add_apply, Pi.neg_apply, neg_mulVec, mulVec, dotProduct, neg_smul] at hz
      simpa [mulVec, dotProduct, Finset.sum_add_distrib, Finset.sum_neg_distrib] using hz
    exact is_const_of_deriv_eq_zero (fun r ↦ (hgi r).differentiableAt) (fun r ↦ (hgi r).deriv) t 0
  have hinv : NormedSpace.exp (t • B) * NormedSpace.exp (-t • B) = 1 := by
    rw [← exp_add_of_commute _ _ (((Commute.refl B).smul_left t).smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  calc e t = (NormedSpace.exp (t • B) * NormedSpace.exp (-t • B)) *ᵥ e t := by
        rw [hinv, one_mulVec]
    _ = NormedSpace.exp (t • B) *ᵥ g 0 := by
        rw [← mulVec_mulVec]; change NormedSpace.exp (t • B) *ᵥ g t = _; rw [hg_const]
    _ = NormedSpace.exp (t • B) *ᵥ e 0 := by
        simp [g, neg_zero, zero_smul, NormedSpace.exp_zero, one_mulVec]

private lemma exp_smul_kronecker_one_mulVec {K d : ℕ} (B : Matrix (Fin K) (Fin K) ℝ)
    (s : ℝ) (ζ : Fin K → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    NormedSpace.exp (s • (B ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))) *ᵥ (kronVec ζ u).ofLp =
      (kronVec (NormedSpace.exp (s • B) *ᵥ ζ) u).ofLp := by
  open scoped Matrix.Norms.L2Operator in
  let instRatMat : NormedAlgebra ℚ (Matrix (Fin K) (Fin K) ℝ) := .restrictScalars ℚ ℝ _
  let e (r : ℝ) : Fin K × Fin d → ℝ := (kronVec (NormedSpace.exp (r • B) *ᵥ ζ) u).ofLp
  let L : Matrix (Fin K) (Fin K) ℝ →L[ℝ] (Fin K × Fin d → ℝ) :=
    { toFun := fun M ↦ (kronVec (M *ᵥ ζ) u).ofLp
      map_add' := fun _ _ ↦ by ext ⟨_, _⟩; simp [add_mulVec]; ring
      map_smul' := fun _ _ ↦ by ext ⟨_, _⟩; simp [smul_mulVec]; ring
      cont := continuous_pi fun ⟨k, _⟩ ↦ (by
        simp_rw [kronVec_apply]
        exact ((continuous_apply k).comp (continuous_id.matrix_mulVec continuous_const)).mul
          continuous_const) }
  have he (r : ℝ) : HasDerivAt e ((B ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ e r) r := by
    refine (L.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_exp_smul_const' B r)).congr_deriv ?_
    change (kronVec ((B * NormedSpace.exp (r • B)) *ᵥ ζ) u).ofLp = _
    rw [← mulVec_mulVec, ← mulVec_kronecker_one_kronVec]
  simpa [e, zero_smul, NormedSpace.exp_zero, one_mulVec] using
    (mulVec_exp_smul_eq_of_hasDerivAt (B ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) he s).symm

/-- Action of `exp (-s • B)` on an eigenvector `ζ` of `B` with eigenvalue `μ`. -/
theorem exp_neg_smul_mulVec_of_mulVec_eq_smul {K : ℕ} (B : Matrix (Fin K) (Fin K) ℝ)
    {μ : ℝ} {ζ : Fin K → ℝ} (hζ : B *ᵥ ζ = μ • ζ) (s : ℝ) :
    NormedSpace.exp (-s • B) *ᵥ ζ = Real.exp (-μ * s) • ζ := by
  have he (r : ℝ) : HasDerivAt (fun τ ↦ Real.exp (-μ * τ) • ζ)
      ((-B) *ᵥ (Real.exp (-μ * r) • ζ)) r := by
    refine (((((hasDerivAt_id r).const_mul (-μ)).exp).smul_const ζ)).congr_deriv ?_
    rw [mulVec_smul, neg_mulVec, hζ, smul_neg, ← neg_smul, smul_smul]; simp only [id_eq]
    congr 1; ring
  simpa only [mul_zero, Real.exp_zero, one_smul, smul_neg, ← neg_smul] using
    (mulVec_exp_smul_eq_of_hasDerivAt (-B) he s).symm

/-- Action of `exp (-t • jointDriftMatrix d α_self γ A)` on a rank-one tensor `kronVec ζ u`. -/
theorem exp_neg_jointDriftMatrix_kronVec {K d : ℕ} (α_self γ t : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (ζ : Fin K → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ) (jointDriftMatrix d α_self γ A))
        (kronVec ζ u) = kronVec (NormedSpace.exp (-t • (α_self • 1 + γ • A)) *ᵥ ζ) u := by
  open scoped Matrix.Norms.L2Operator in
  let instM : NormedAlgebra ℚ (Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ) := .restrictScalars ℚ ℝ _
  let instC : NormedAlgebra ℚ (JointState K d →L[ℝ] JointState K d) := .restrictScalars ℚ ℝ _
  have hmap := NormedSpace.map_exp (toEuclideanCLM (n := Fin K × Fin d) (𝕜 := ℝ))
    (continuous_toEuclideanCLM (ι := Fin K × Fin d) (𝕜 := ℝ)) (-t • jointDriftMatrix d α_self γ A)
  rw [map_smul] at hmap; rw [← hmap, toEuclideanCLM_apply]; ext ⟨k, i⟩
  change (NormedSpace.exp (-t • jointDriftMatrix d α_self γ A) *ᵥ (kronVec ζ u).ofLp) (k, i) = _
  rw [jointDriftMatrix_eq_kronecker_one, exp_smul_kronecker_one_mulVec]

private lemma adjoint_exp_neg_jointDriftMatrix_kronVec {K d : ℕ} (α_self γ s : ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (ζ : Fin K → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    (NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) (jointDriftMatrix d α_self γ A))).adjoint
        (kronVec ζ u) = kronVec (NormedSpace.exp (-s • (α_self • 1 + γ • Aᵀ)) *ᵥ ζ) u := by
  open scoped Matrix.Norms.L2Operator in
  let M := jointDriftMatrix d α_self γ A
  let instM : NormedAlgebra ℚ (Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ) := .restrictScalars ℚ ℝ _
  let instC : NormedAlgebra ℚ (JointState K d →L[ℝ] JointState K d) := .restrictScalars ℚ ℝ _
  have hmap := NormedSpace.map_exp (toEuclideanCLM (n := Fin K × Fin d) (𝕜 := ℝ))
    (continuous_toEuclideanCLM (ι := Fin K × Fin d) (𝕜 := ℝ)) (-s • M)
  rw [map_smul] at hmap; rw [← hmap, adjoint_toEuclideanCLM,
    conjTranspose_eq_transpose_of_trivial, ← exp_transpose, transpose_smul, toEuclideanCLM_apply]
  ext ⟨k, i⟩; change (NormedSpace.exp (-s • Mᵀ) *ᵥ (kronVec ζ u).ofLp) (k, i) = _
  rw [show Mᵀ = (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • Aᵀ) ⊗ₖ
    (1 : Matrix (Fin d) (Fin d) ℝ) by
      dsimp [M]; rw [jointDriftMatrix_transpose, jointDriftMatrix_eq_kronecker_one],
    exp_smul_kronecker_one_mulVec]

private lemma mulVec_map_complex_re_im {K : ℕ} (B : Matrix (Fin K) (Fin K) ℝ) {z : ℂ}
    {w : Fin K → ℂ} (hw : B.map (algebraMap ℝ ℂ) *ᵥ w = z • w) :
    let η₁ : Fin K → ℝ := fun k ↦ (w k).re; let η₂ : Fin K → ℝ := fun k ↦ (w k).im
    B *ᵥ η₁ = z.re • η₁ - z.im • η₂ ∧ B *ᵥ η₂ = z.im • η₁ + z.re • η₂ := by
  refine ⟨?_, ?_⟩ <;> ext k
  · simpa [mulVec, dotProduct, Complex.re_sum, Complex.mul_re] using
      congr_arg Complex.re (congr_fun hw k)
  · have him := congr_arg Complex.im (congr_fun hw k)
    simp only [mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Pi.add_apply] at him ⊢; linarith

private lemma exp_smul_complex_eig_split {K : ℕ} (B : Matrix (Fin K) (Fin K) ℝ) {z : ℂ}
    {w : Fin K → ℂ} (hw : B.map (algebraMap ℝ ℂ) *ᵥ w = z • w) (s : ℝ) :
    let η₁ : Fin K → ℝ := fun k ↦ (w k).re; let η₂ : Fin K → ℝ := fun k ↦ (w k).im
    NormedSpace.exp (-s • B) *ᵥ η₁ =
      Real.exp (-z.re * s) • (Real.cos (z.im * s) • η₁ + Real.sin (z.im * s) • η₂) ∧
    NormedSpace.exp (-s • B) *ᵥ η₂ =
      Real.exp (-z.re * s) • (-Real.sin (z.im * s) • η₁ + Real.cos (z.im * s) • η₂) := by
  intro η₁ η₂; have hsplit := mulVec_map_complex_re_im B hw
  have hB1 : (-B) *ᵥ η₁ = (-z.re) • η₁ + z.im • η₂ := by
    rw [neg_mulVec, hsplit.1]; ext k; simp; ring
  have hB2 : (-B) *ᵥ η₂ = (-z.im) • η₁ + (-z.re) • η₂ := by
    rw [neg_mulVec, hsplit.2]; ext k; simp; ring
  let u₁ (r : ℝ) : Fin K → ℝ := (Real.exp (-z.re * r) * Real.cos (z.im * r)) • η₁ +
    (Real.exp (-z.re * r) * Real.sin (z.im * r)) • η₂
  let u₂ (r : ℝ) : Fin K → ℝ := (-(Real.exp (-z.re * r) * Real.sin (z.im * r))) • η₁ +
    (Real.exp (-z.re * r) * Real.cos (z.im * r)) • η₂
  have hu_ode (r : ℝ) : HasDerivAt u₁ ((-B) *ᵥ u₁ r) r ∧ HasDerivAt u₂ ((-B) *ᵥ u₂ r) r := by
    have he_d := ((hasDerivAt_id r).const_mul (-z.re)).exp
    have hc_d := ((hasDerivAt_id r).const_mul z.im).cos
    have hs_d := ((hasDerivAt_id r).const_mul z.im).sin
    refine ⟨(((he_d.mul hc_d).smul_const η₁).add ((he_d.mul hs_d).smul_const η₂)).congr_deriv ?_,
      ((((he_d.mul hs_d).neg).smul_const η₁).add
        ((he_d.mul hc_d).smul_const η₂)).congr_deriv ?_⟩ <;>
      · dsimp [u₁, u₂]; rw [mulVec_add, mulVec_smul, mulVec_smul, hB1, hB2]; ext k; simp; ring
  have h1 := mulVec_exp_smul_eq_of_hasDerivAt (-B) (fun r ↦ (hu_ode r).1) s
  have h2 := mulVec_exp_smul_eq_of_hasDerivAt (-B) (fun r ↦ (hu_ode r).2) s
  simp only [show u₁ 0 = η₁ by simp [u₁], show u₂ 0 = η₂ by simp [u₂],
    smul_neg, ← neg_smul] at h1 h2
  refine ⟨?_, ?_⟩ <;> [rw [← h1]; rw [← h2]] <;> ext k <;> simp [u₁, u₂] <;> ring

private lemma norm_charFun_le_of_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    (hinv : (multivariateOUKernel M b σ₀ t).Invariant ν) (ξ : EuclideanSpace ℝ ι) :
    ‖charFun ν ξ‖ ≤ Real.exp (-(ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp) / 2) := by
  let A := toEuclideanCLM (𝕜 := ℝ) M; let E_t := NormedSpace.exp (-t • A)
  let c_t : EuclideanSpace ℝ ι := ∫ u in (0 : ℝ)..t, NormedSpace.exp (-u • A) b
  let κ := multivariateOUKernel M b σ₀ t; let cov := multivariateOUCov M σ₀ t
  have hbind : charFun ν ξ = Complex.exp (⟪ξ, c_t⟫_ℝ * Complex.I -
      (ξ.ofLp ⬝ᵥ cov *ᵥ ξ.ofLp : ℝ) / 2) * charFun ν (E_t.adjoint ξ) := by
    rw [show charFun ν ξ = charFun (ν.bind κ) ξ by rw [hinv.def], charFun_apply,
      Measure.integral_bind κ.measurable.aemeasurable
        (Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun _ ↦ by simp [mul_comm]))]
    have hinner (y : EuclideanSpace ℝ ι) : ∫ z, Complex.exp (⟪z, ξ⟫_ℝ * Complex.I) ∂(κ y) =
        Complex.exp (⟪ξ, c_t⟫_ℝ * Complex.I - (ξ.ofLp ⬝ᵥ cov *ᵥ ξ.ofLp : ℝ) / 2) *
          Complex.exp (⟪y, E_t.adjoint ξ⟫_ℝ * Complex.I) := by
      rw [← charFun_apply, multivariateOUKernel_of_nonneg M b σ₀ ht y,
        charFun_multivariateGaussian (posSemidef_multivariateOUCov M σ₀ t) ξ,
        multivariateOUMean_apply, inner_add_right, ← ContinuousLinearMap.adjoint_inner_left,
        real_inner_comm (E_t.adjoint ξ) y, ← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hinner]; rw [integral_const_mul, ← charFun_apply]
  rw [hbind, norm_mul, show ‖Complex.exp (⟪ξ, c_t⟫_ℝ * Complex.I -
      (ξ.ofLp ⬝ᵥ cov *ᵥ ξ.ofLp : ℝ) / 2)‖ =
      Real.exp (-(ξ.ofLp ⬝ᵥ cov *ᵥ ξ.ofLp) / 2) by rw [Complex.norm_exp]; simp [neg_div]]
  exact (mul_le_mul_of_nonneg_left (norm_charFun_le_one _)
    (Real.exp_pos _).le).trans_eq (mul_one _)

private lemma invariant_multivariateOUKernel_nat_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {ν : Measure (EuclideanSpace ℝ ι)} (hinv : (multivariateOUKernel M b σ₀ t).Invariant ν)
    (n : ℕ) : (multivariateOUKernel M b σ₀ ((n : ℝ) * t)).Invariant ν := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, multivariateOUKernel_zero, Kernel.Invariant,
      show (⇑(Kernel.id : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))) = Measure.dirac from
        funext Kernel.id_apply, Measure.bind_dirac]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul,
      multivariateOUKernel_add M b σ₀ (mul_nonneg (Nat.cast_nonneg n) ht) ht]; exact hinv.comp ih

private lemma unique_invariant_multivariateOUStationaryMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : (-M).IsHurwitzStable) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) {t : ℝ} (ht : 0 < t) {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    (hinv : (multivariateOUKernel M b σ₀ t).Invariant ν) :
    ν = multivariateOUStationaryMeasure M b σ₀ := by
  apply Measure.ext_of_charFun; ext ξ
  let s (n : ℕ) : ℝ := (n : ℝ) * t; let κ (n : ℕ) := multivariateOUKernel M b σ₀ (s n)
  let μ := multivariateOUStationaryMeasure M b σ₀
  let mean := multivariateOUMean M b; let cov := multivariateOUCov M σ₀
  have hchar_eq (n : ℕ) : charFun ν ξ = ∫ y, charFun (κ n y) ξ ∂ν := by
    conv_lhs => rw [← (invariant_multivariateOUKernel_nat_mul M b σ₀ ht.le hinv n).def]
    rw [charFun_apply, Measure.integral_bind (κ n).measurable.aemeasurable (Integrable.of_bound
      (by fun_prop) 1 (Eventually.of_forall fun _ ↦ by simp [mul_comm]))]
    simp_rw [← charFun_apply]
  have hchar_pt (n : ℕ) (y : EuclideanSpace ℝ ι) : charFun (κ n y) ξ =
      Complex.exp (⟪ξ, mean (s n) y⟫_ℝ * Complex.I -
        (ξ.ofLp ⬝ᵥ cov (s n) *ᵥ ξ.ofLp : ℝ) / 2) := by
    rw [multivariateOUKernel_of_nonneg M b σ₀ (mul_nonneg (Nat.cast_nonneg n) ht.le) y,
      charFun_multivariateGaussian (posSemidef_multivariateOUCov M σ₀ (s n)) ξ]
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun y ↦ charFun (κ n y) ξ) ν := by
    simp_rw [hchar_pt n]
    have hcm : Continuous (fun y ↦ mean (s n) y) := by
      simp_rw [mean, multivariateOUMean_apply]
      exact (ContinuousLinearMap.continuous _).add continuous_const
    exact (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp (continuous_const.inner
      hcm)).mul continuous_const).sub continuous_const)).aestronglyMeasurable
  have hlim : ∀ᵐ y ∂ν, Tendsto (fun n ↦ charFun (κ n y) ξ) atTop (𝓝 (charFun μ ξ)) :=
    Eventually.of_forall fun y ↦ by
      simp_rw [hchar_pt, μ, multivariateOUStationaryMeasure_def,
        charFun_multivariateGaussian (posSemidef_multivariateOUStationaryCov M σ₀) ξ]
      have hs_lim : Tendsto s atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const ht
      have hquad : Tendsto (fun n ↦ ξ.ofLp ⬝ᵥ cov (s n) *ᵥ ξ.ofLp) atTop
          (𝓝 (ξ.ofLp ⬝ᵥ multivariateOUStationaryCov M σ₀ *ᵥ ξ.ofLp)) := by
        open scoped Matrix.Norms.L2Operator in
        exact (continuous_const.dotProduct
          (continuous_id.matrix_mulVec continuous_const)).continuousAt.tendsto.comp
            ((tendsto_multivariateOUCov hM σ₀).comp hs_lim)
      exact Complex.continuous_exp.continuousAt.tendsto.comp
        (((Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.inner
          ((tendsto_multivariateOUMean hM b y).comp hs_lim))).mul tendsto_const_nhds).sub
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp hquad).div_const 2))
  have htend := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hmeas
    (integrable_const (1 : ℝ)) (fun _ ↦ Eventually.of_forall fun _ ↦ norm_charFun_le_one ξ) hlim
  simp_rw [← hchar_eq] at htend
  rw [show ∫ _y : EuclideanSpace ℝ ι, charFun μ ξ ∂ν = charFun μ ξ by simp] at htend
  exact tendsto_const_nhds_iff.mp htend

/-! ### Section 3: Theorem 4.2 — Stable, Critical, and Unstable Regimes -/

/-- **Theorem 4.2 (i) — Stable regime**: when `0 ≤ γ < gammaStar α_self A`,
`-jointDriftMatrix d α_self γ A` is Hurwitz stable, `coupledStationaryMeasure` is the unique
invariant probability measure of `coupledKernel` for every `t > 0` (and invariant for all
`t ≥ 0`), and `E[V(W_t)]` converges exponentially fast to `E_π[V(W)]`. -/
theorem phase_stable_regime {K d : ℕ} (hK : 0 < K) (hd : 0 < d) {α_self γ : ℝ}
    (hα : 0 < α_self) (hγ : 0 ≤ γ) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) (hlt : γ < gammaStar α_self A)
    (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) :
    (-jointDriftMatrix d α_self γ A).IsHurwitzStable ∧
    (∀ t : ℝ, 0 ≤ t → (coupledKernel d α_self γ A Φ σ₀ t).Invariant
        (coupledStationaryMeasure d α_self γ A Φ σ₀)) ∧
    (∀ t : ℝ, 0 < t → ∀ ν : Measure (JointState K d), IsProbabilityMeasure ν →
      (coupledKernel d α_self γ A Φ σ₀ t).Invariant ν →
      ν = coupledStationaryMeasure d α_self γ A Φ σ₀) ∧
    (∀ w₀ : JointState K d, ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
      |∫ y, jointLyapunov y ∂(coupledKernel d α_self γ A Φ σ₀ t w₀) -
          ∫ y, jointLyapunov y ∂(coupledStationaryMeasure d α_self γ A Φ σ₀)| ≤
        C * Real.exp (-α * t)) ∧
    (∀ w₀ : JointState K d, Tendsto
      (fun t ↦ ∫ y, jointLyapunov y ∂(coupledKernel d α_self γ A Φ σ₀ t w₀)) atTop
      (𝓝 (∫ y, jointLyapunov y ∂(coupledStationaryMeasure d α_self γ A Φ σ₀)))) := by
  have hM := (isHurwitzStable_neg_jointDriftMatrix_iff hK hd hα hγ hA).mpr hlt
  have hV (μ : Measure (JointState K d)) :
      ∫ y, jointLyapunov y ∂μ = (1 / 2 : ℝ) * ∫ y, ‖y‖ ^ 2 ∂μ := by
    simp_rw [jointLyapunov_eq_half_norm_sq, integral_const_mul]
  refine ⟨hM, fun t ht ↦ invariant_multivariateOUKernel hM _ σ₀ ht,
    fun t ht ν _ hinv ↦ unique_invariant_multivariateOUStationaryMeasure hM _ σ₀ ht hinv,
    fun w₀ ↦ ?_, fun w₀ ↦ ?_⟩
  · obtain ⟨C, α, hC, hα_pos, hbd⟩ :=
      exists_abs_integral_norm_sq_multivariateOUKernel_sub_le hM (jointForcing γ A Φ) σ₀ w₀
    refine ⟨C / 2, α, half_pos hC, hα_pos, fun t ht ↦ ?_⟩
    rw [coupledKernel_def, coupledStationaryMeasure_def, hV, hV, ← mul_sub, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]; linarith [hbd t ht]
  · simp_rw [coupledKernel_def, coupledStationaryMeasure_def, hV]
    exact (tendsto_integral_norm_sq_multivariateOUKernel hM (jointForcing γ A Φ) σ₀ w₀).const_mul _

private lemma normalize_complex_vec {K : ℕ} (v : Fin K → ℂ) (hv_ne : v ≠ 0) :
    ∃ c : ℂ, ∑ k : Fin K, (((c • v) k).re ^ 2 + ((c • v) k).im ^ 2) = 1 := by
  let S : ℝ := ∑ k : Fin K, ((v k).re ^ 2 + (v k).im ^ 2)
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hv_ne
  have hS : 0 < S := lt_of_lt_of_le
    (by simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr hk₀)
    (Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_univ k₀))
  refine ⟨((Real.sqrt S : ℝ) : ℂ)⁻¹, ?_⟩
  have hterm (k : Fin K) : ((((Real.sqrt S : ℝ) : ℂ)⁻¹ • v) k).re ^ 2 +
      ((((Real.sqrt S : ℝ) : ℂ)⁻¹ • v) k).im ^ 2 = ((v k).re ^ 2 + (v k).im ^ 2) / S := by
    have hre : ((((Real.sqrt S : ℝ) : ℂ)⁻¹ • v) k).re = (v k).re / Real.sqrt S := by
      simp [← Complex.ofReal_inv, div_eq_inv_mul, mul_comm]
    have him : ((((Real.sqrt S : ℝ) : ℂ)⁻¹ • v) k).im = (v k).im / Real.sqrt S := by
      simp [← Complex.ofReal_inv, div_eq_inv_mul, mul_comm]
    rw [hre, him, div_pow, div_pow, ← add_div, Real.sq_sqrt hS.le]
  simp_rw [hterm, ← Finset.sum_div]; exact div_self hS.ne'

private lemma sum_kronVec_pair_dotProduct_cov_le_trace {K d : ℕ}
    (covMat : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ) (hcov_psd : covMat.PosSemidef)
    {η₁ η₂ : Fin K → ℝ} (hη : η₁ ⬝ᵥ η₁ + η₂ ⬝ᵥ η₂ = 1) :
    ∑ i : Fin d, ((kronVec η₁ (EuclideanSpace.single i 1)).ofLp ⬝ᵥ
          covMat *ᵥ (kronVec η₁ (EuclideanSpace.single i 1)).ofLp +
        (kronVec η₂ (EuclideanSpace.single i 1)).ofLp ⬝ᵥ
          covMat *ᵥ (kronVec η₂ (EuclideanSpace.single i 1)).ofLp) ≤ covMat.trace := by
  have hcov_herm : covMat.IsHermitian := hcov_psd.1; let b := hcov_herm.eigenvectorBasis
  let e (i : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  change ∑ i : Fin d, ((kronVec η₁ (e i)).ofLp ⬝ᵥ covMat *ᵥ (kronVec η₁ (e i)).ofLp +
    (kronVec η₂ (e i)).ofLp ⬝ᵥ covMat *ᵥ (kronVec η₂ (e i)).ofLp) ≤ covMat.trace
  have hquad (u : JointState K d) :
      u.ofLp ⬝ᵥ covMat *ᵥ u.ofLp = ∑ q, hcov_herm.eigenvalues q * ⟪b q, u⟫_ℝ ^ 2 := by
    have hin : u.ofLp ⬝ᵥ covMat *ᵥ u.ofLp = ⟪u, covMat.toEuclideanLin u⟫_ℝ := by
      rw [PiLp.inner_apply]; simp [toLpLin_apply, mulVec, dotProduct, mul_comm]
    have hbe q : covMat.toEuclideanLin (b q) = hcov_herm.eigenvalues q • b q := by
      ext p; simpa [toLpLin_apply] using congr_fun (hcov_herm.mulVec_eigenvectorBasis q) p
    rw [hin]; conv_lhs => rw [(b.sum_repr' u).symm]
    simp only [map_sum, map_smul, inner_sum, sum_inner, real_inner_smul_left,
      real_inner_smul_right, hbe]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [Finset.sum_eq_single q (fun _ _ h ↦ by rw [b.orthonormal.2 h]; ring) (by simp),
        real_inner_self_eq_norm_sq, b.orthonormal.1 q, one_pow]; ring
  have heig_nn q : 0 ≤ hcov_herm.eigenvalues q := by
    have hdot := hcov_psd.dotProduct_mulVec_nonneg (b q).ofLp
    rw [star_trivial] at hdot; rwa [hcov_herm.eigenvalues_eq q, star_trivial, RCLike.re_to_real]
  have hinner_kron q (η : Fin K → ℝ) (i : Fin d) :
      ⟪b q, kronVec η (e i)⟫_ℝ = ∑ k : Fin K, (b q).ofLp (k, i) * η k := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [e, h]) (by simp)]; simp [e, mul_comm]
  have hslice_le q :
      ∑ i, (⟪b q, kronVec η₁ (e i)⟫_ℝ ^ 2 + ⟪b q, kronVec η₂ (e i)⟫_ℝ ^ 2) ≤ 1 := by
    have hcs (i : Fin d) : ⟪b q, kronVec η₁ (e i)⟫_ℝ ^ 2 + ⟪b q, kronVec η₂ (e i)⟫_ℝ ^ 2 ≤
        ∑ k : Fin K, (b q).ofLp (k, i) ^ 2 := by
      rw [hinner_kron, hinner_kron]
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ (b q).ofLp (k, i)) η₁
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ (b q).ofLp (k, i)) η₂
      have hsum : (∑ k, η₁ k ^ 2) + (∑ k, η₂ k ^ 2) = 1 := by simpa [dotProduct, sq] using hη
      nlinarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ sq_nonneg ((b q).ofLp (k, i))]
    calc _ ≤ ∑ i, ∑ k, (b q).ofLp (k, i) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcs i
      _ = ∑ k, ∑ i, (b q).ofLp (k, i) ^ 2 := Finset.sum_comm
      _ = ‖b q‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; simp [sq_abs]
      _ = 1 := by rw [b.orthonormal.1 q, one_pow]
  simp_rw [hquad]
  have hswap : ∑ i, ((∑ q, hcov_herm.eigenvalues q * ⟪b q, kronVec η₁ (e i)⟫_ℝ ^ 2) +
      (∑ q, hcov_herm.eigenvalues q * ⟪b q, kronVec η₂ (e i)⟫_ℝ ^ 2)) =
      ∑ q, hcov_herm.eigenvalues q * ∑ i,
        (⟪b q, kronVec η₁ (e i)⟫_ℝ ^ 2 + ⟪b q, kronVec η₂ (e i)⟫_ℝ ^ 2) := by
    simp_rw [← Finset.sum_add_distrib, ← mul_add]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [Finset.mul_sum]
  rw [hswap, hcov_herm.trace_eq_sum_eigenvalues]
  exact Finset.sum_le_sum fun q _ ↦ by
    simpa using mul_le_mul_of_nonneg_left (hslice_le q) (heig_nn q)

private lemma dotProduct_linear_comb {K : ℕ} (c₁ c₂ : ℝ) (η₁ η₂ : Fin K → ℝ) :
    (c₁ • η₁ + c₂ • η₂) ⬝ᵥ (c₁ • η₁ + c₂ • η₂) =
      c₁ ^ 2 * (η₁ ⬝ᵥ η₁) + 2 * c₁ * c₂ * (η₁ ⬝ᵥ η₂) + c₂ ^ 2 * (η₂ ⬝ᵥ η₂) := by
  simp only [dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm η₂ η₁]; ring

private lemma linear_comb_map_complex_eig {K : ℕ} (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    {z z₀ : ℂ} {w : Fin K → ℂ} (hw : A.map (algebraMap ℝ ℂ) *ᵥ w = z • w)
    (hz : (α_self : ℂ) + (γ : ℂ) * z = z₀) :
    (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • A).map (algebraMap ℝ ℂ) *ᵥ w = z₀ • w := by
  have hmap : (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • A).map (algebraMap ℝ ℂ) =
      (α_self : ℂ) • 1 + (γ : ℂ) • A.map (algebraMap ℝ ℂ) := by
    ext k j; by_cases h : k = j <;> simp [h]
  rw [hmap, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hw]; ext k; simp [← hz]; ring

/-- **Theorem 4.2 (ii) — Critical point**: at `γ = gammaStar α_self A`,
`-jointDriftMatrix d α_self γ A` fails to be Hurwitz stable, the covariance trace and expected
Lyapunov functional grow at least linearly in `t`, and when `σ₀ ≠ 0`, `E[V(W_t)] → +∞` and no
invariant probability measure exists for any `t > 0`. -/
theorem phase_critical_regime {K d : ℕ} (hK : 0 < K) (hd : 0 < d) {α_self γ : ℝ}
    (hα : 0 < α_self) {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A)
    (hγ : γ = gammaStar α_self A) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) :
    ¬ (-jointDriftMatrix d α_self γ A).IsHurwitzStable ∧
    (∀ t : ℝ, 0 ≤ t →
      (d : ℝ) * (σ₀ ^ 2 * t) ≤
        (multivariateOUCov (jointDriftMatrix d α_self γ A) σ₀ t).trace) ∧
    (∀ (t : ℝ) (w₀ : JointState K d), 0 ≤ t →
      (1 / 2 : ℝ) * (d : ℝ) * σ₀ ^ 2 * t ≤
        ∫ y, jointLyapunov y ∂(coupledKernel d α_self γ A Φ σ₀ t w₀)) ∧
    (σ₀ ≠ 0 → ∀ w₀ : JointState K d, Tendsto
      (fun t ↦ ∫ y, jointLyapunov y ∂(coupledKernel d α_self γ A Φ σ₀ t w₀)) atTop atTop) ∧
    (σ₀ ≠ 0 → ∀ t : ℝ, 0 < t → ¬ ∃ ν : Measure (JointState K d),
      IsProbabilityMeasure ν ∧ (coupledKernel d α_self γ A Φ σ₀ t).Invariant ν) := by
  let J := jointDriftMatrix d α_self γ A; let b := jointForcing γ A Φ
  let cov := multivariateOUCov J σ₀
  let E (s : ℝ) := (NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) J)).adjoint
  let e (i : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have hmin_neg := minReEigenvalue_neg (hA.two_le hK) hA
  have hγ_nn : 0 ≤ γ := by rw [hγ, gammaStar_def]; exact div_nonneg hα.le (abs_nonneg _)
  have hnot_stab : ¬ (-J).IsHurwitzStable := by
    rw [isHurwitzStable_neg_jointDriftMatrix_iff hK hd hα hγ_nn hA, hγ]; exact lt_irrefl _
  obtain ⟨z, hz, hz_re⟩ := exists_aeval_charpoly_eq_zero_re_eq_minReEigenvalue hK A
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_left_eigenvector_of_aeval_charpoly_eq_zero hz
  obtain ⟨c₀, hw_norm⟩ := normalize_complex_vec v hv_ne
  have hw_eig : Aᵀ.map (algebraMap ℝ ℂ) *ᵥ (c₀ • v) = z • (c₀ • v) := by
    rw [mulVec_smul, hv_eig, smul_comm]
  have hsum_zero : α_self + γ * z.re = 0 := by
    rw [hz_re, hγ, gammaStar_def, abs_of_neg hmin_neg]; field_simp [hmin_neg.ne]; ring
  let η₁ : Fin K → ℝ := fun k ↦ ((c₀ • v) k).re; let η₂ : Fin K → ℝ := fun k ↦ ((c₀ • v) k).im
  have hη : η₁ ⬝ᵥ η₁ + η₂ ⬝ᵥ η₂ = 1 := by
    simpa [η₁, η₂, dotProduct, sq, Finset.sum_add_distrib] using hw_norm
  let M₀T : Matrix (Fin K) (Fin K) ℝ := α_self • 1 + γ • Aᵀ; let z₀ : ℂ := ⟨0, γ * z.im⟩
  have hM₀_eig : M₀T.map (algebraMap ℝ ℂ) *ᵥ (c₀ • v) = z₀ • (c₀ • v) :=
    linear_comb_map_complex_eig α_self γ Aᵀ hw_eig
      (Complex.ext (by simp [z₀, hsum_zero]) (by simp [z₀]))
  have hadj_rot (s : ℝ) (i : Fin d) :
      ‖E s (kronVec η₁ (e i))‖ ^ 2 = (Real.cos (z₀.im * s) • η₁ + Real.sin (z₀.im * s) • η₂) ⬝ᵥ
        (Real.cos (z₀.im * s) • η₁ + Real.sin (z₀.im * s) • η₂) ∧
      ‖E s (kronVec η₂ (e i))‖ ^ 2 = (-Real.sin (z₀.im * s) • η₁ + Real.cos (z₀.im * s) • η₂) ⬝ᵥ
        (-Real.sin (z₀.im * s) • η₁ + Real.cos (z₀.im * s) • η₂) := by
    dsimp [E, J]; rw [adjoint_exp_neg_jointDriftMatrix_kronVec,
      adjoint_exp_neg_jointDriftMatrix_kronVec, norm_sq_kronVec, norm_sq_kronVec,
      show ‖e i‖ ^ 2 = 1 by simp [e], mul_one, mul_one]
    have hsplit := exp_smul_complex_eig_split M₀T hM₀_eig s
    rw [hsplit.1, hsplit.2, show z₀.re = 0 from rfl, neg_zero, zero_mul, Real.exp_zero, one_smul,
      one_smul]; exact ⟨rfl, rfl⟩
  have hpair_norm (s : ℝ) (i : Fin d) :
      ‖E s (kronVec η₁ (e i))‖ ^ 2 + ‖E s (kronVec η₂ (e i))‖ ^ 2 = 1 := by
    rw [(hadj_rot s i).1, (hadj_rot s i).2]
    calc _ = (Real.cos (z₀.im * s) ^ 2 + Real.sin (z₀.im * s) ^ 2) * (η₁ ⬝ᵥ η₁ + η₂ ⬝ᵥ η₂) := by
          rw [dotProduct_linear_comb, dotProduct_linear_comb]; ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, hη, mul_one]
  have hpair_cov (t : ℝ) (ht : 0 ≤ t) (i : Fin d) : (kronVec η₁ (e i)).ofLp ⬝ᵥ cov t *ᵥ
      (kronVec η₁ (e i)).ofLp + (kronVec η₂ (e i)).ofLp ⬝ᵥ cov t *ᵥ (kronVec η₂ (e i)).ofLp =
      σ₀ ^ 2 * t := by
    dsimp [cov]; rw [dotProduct_multivariateOUCov_mulVec _ σ₀ ht,
      dotProduct_multivariateOUCov_mulVec _ σ₀ ht, ← mul_add]
    have hc1 : Continuous fun s : ℝ ↦ ‖E s (kronVec η₁ (e i))‖ ^ 2 := by
      simp_rw [fun s ↦ (hadj_rot s i).1, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    have hc2 : Continuous fun s : ℝ ↦ ‖E s (kronVec η₂ (e i))‖ ^ 2 := by
      simp_rw [fun s ↦ (hadj_rot s i).2, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    rw [← intervalIntegral.integral_add (hc1.intervalIntegrable 0 t) (hc2.intervalIntegrable 0 t)]
    simp_rw [hpair_norm _ i, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have htrace (t : ℝ) (ht : 0 ≤ t) : (d : ℝ) * (σ₀ ^ 2 * t) ≤ (cov t).trace := by
    have hsum := sum_kronVec_pair_dotProduct_cov_le_trace (cov t)
      (posSemidef_multivariateOUCov J σ₀ t) hη
    dsimp [e] at hpair_cov; simp_rw [hpair_cov t ht] at hsum
    rwa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
  have hlyap (t : ℝ) (w₀ : JointState K d) (ht : 0 ≤ t) : (1 / 2 : ℝ) * (d : ℝ) * σ₀ ^ 2 * t ≤
      ∫ y, jointLyapunov y ∂(coupledKernel d α_self γ A Φ σ₀ t w₀) := by
    simp_rw [coupledKernel_def, jointLyapunov_eq_half_norm_sq, integral_const_mul,
      integral_norm_sq_multivariateOUKernel _ _ _ ht]
    nlinarith [htrace t ht, sq_nonneg ‖multivariateOUMean J b t w₀‖]
  refine ⟨hnot_stab, htrace, hlyap, fun hσ w₀ ↦ ?_, fun hσ t ht ⟨ν, hν, hinv⟩ ↦ ?_⟩
  · have hrate : 0 < (1 / 2 : ℝ) * (d : ℝ) * σ₀ ^ 2 := by
      have : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have := sq_pos_of_ne_zero hσ; positivity
    exact tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hlyap t w₀ ht)
      (tendsto_id.const_mul_atTop hrate)
  · let i₀ : Fin d := ⟨0, hd⟩; let x₁ := kronVec η₁ (e i₀); let x₂ := kronVec η₂ (e i₀)
    have hinv_n := fun n ↦ invariant_multivariateOUKernel_nat_mul J b σ₀ ht.le hinv n
    have hprod_zero (r : ℝ) (hr : r ≠ 0) : ‖charFun ν (r • x₁)‖ * ‖charFun ν (r • x₂)‖ = 0 := by
      have hbd (n : ℕ) : ‖charFun ν (r • x₁)‖ * ‖charFun ν (r • x₂)‖ ≤
          Real.exp (-(σ₀ ^ 2 * r ^ 2 * ((n : ℝ) * t)) / 2) := by
        have hn_nn : 0 ≤ (n : ℝ) * t := mul_nonneg (Nat.cast_nonneg n) ht.le
        have hmul := mul_le_mul (norm_charFun_le_of_invariant J b σ₀ hn_nn (hinv_n n) (r • x₁))
          (norm_charFun_le_of_invariant J b σ₀ hn_nn (hinv_n n) (r • x₂))
          (norm_nonneg _) (Real.exp_pos _).le
        have hq : ((r • x₁).ofLp ⬝ᵥ cov ((n : ℝ) * t) *ᵥ (r • x₁).ofLp) +
            ((r • x₂).ofLp ⬝ᵥ cov ((n : ℝ) * t) *ᵥ (r • x₂).ofLp) =
            σ₀ ^ 2 * r ^ 2 * ((n : ℝ) * t) := by
          have hsmul (y : JointState K d) : (r • y).ofLp = r • y.ofLp := rfl
          rw [hsmul, hsmul, mulVec_smul, mulVec_smul, smul_dotProduct, smul_dotProduct,
            dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
            ← mul_add, ← mul_add, hpair_cov _ hn_nn i₀]; ring
        rw [← Real.exp_add] at hmul; convert hmul using 2; linarith
      have hc : 0 < σ₀ ^ 2 * r ^ 2 * t / 2 := by
        have := sq_pos_of_ne_zero hσ; have := sq_pos_of_ne_zero hr; positivity
      have harg : Tendsto (fun n : ℕ ↦ -(σ₀ ^ 2 * r ^ 2 * ((n : ℝ) * t)) / 2) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hc)).congr
          fun n ↦ by dsimp; ring
      exact le_antisymm (ge_of_tendsto (Real.tendsto_exp_atBot.comp harg)
        (Eventually.of_forall hbd)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hcont : Continuous fun r : ℝ ↦ ‖charFun ν (r • x₁)‖ * ‖charFun ν (r • x₂)‖ :=
      ((continuous_charFun.comp (continuous_id.smul continuous_const)).norm).mul
        ((continuous_charFun.comp (continuous_id.smul continuous_const)).norm)
    have hseq_lim := hcont.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    rw [show ((fun r : ℝ ↦ ‖charFun ν (r • x₁)‖ * ‖charFun ν (r • x₂)‖) ∘
        fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) = fun _ ↦ (0 : ℝ) from
      funext fun m ↦ hprod_zero _ (one_div_ne_zero (by positivity))] at hseq_lim
    have h01 := tendsto_const_nhds_iff.mp hseq_lim; simp [charFun_zero] at h01

private lemma multivariateOUMean_sub_eq_of_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {b w_eq : EuclideanSpace ℝ ι} (hw : M.toEuclideanLin w_eq = b)
    (t : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    multivariateOUMean M b t x₀ - w_eq =
      NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ) M) (x₀ - w_eq) := by
  let A := toEuclideanCLM (𝕜 := ℝ) M; have hb : A w_eq = b := by rw [toEuclideanCLM_apply]; exact hw
  have hint :
      ∫ s in (0 : ℝ)..t, NormedSpace.exp (-s • A) b = w_eq - NormedSpace.exp (-t • A) w_eq := by
    let instRat : NormedAlgebra ℚ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
      .restrictScalars ℚ ℝ _
    have hc : Continuous fun s : ℝ ↦ NormedSpace.exp (-s • A) b :=
      (NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)).clm_apply
        continuous_const
    have hd (s : ℝ) : HasDerivAt (fun u : ℝ ↦ -NormedSpace.exp (-u • A) w_eq)
        (NormedSpace.exp (-s • A) b) s := by
      refine ((by simpa only [smul_neg, ← neg_smul, map_zero, add_zero] using
        (hasDerivAt_exp_smul_const (-A) s).clm_apply (hasDerivAt_const s w_eq) :
        HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (-u • A) w_eq)
          ((NormedSpace.exp (-s • A) * (-A)) w_eq) s)).neg.congr_deriv ?_
      change -(NormedSpace.exp (-s • A) (-A w_eq)) = NormedSpace.exp (-s • A) b
      rw [map_neg, neg_neg, hb]
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) (hc.intervalIntegrable 0 t)
    rwa [neg_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self, sub_neg_eq_add, add_comm,
      ← sub_eq_add_neg] at hftc
  rw [multivariateOUMean_apply, map_sub]
  change (NormedSpace.exp (-t • A) x₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp (-s • A) b) - w_eq = _
  rw [hint]; abel

/-- For any row-stochastic adjacency matrix `A`, the all-ones vector is an eigenvector of the
reduced drift matrix `α_self • 1 + γ • A` with eigenvalue `α_self + γ`. -/
theorem reducedDrift_mulVec_ones {K : ℕ} (α_self γ : ℝ) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) :
    (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • A) *ᵥ (fun _ ↦ (1 : ℝ)) =
      (α_self + γ) • (fun _ ↦ (1 : ℝ)) := by
  rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
    show (fun _ : Fin K ↦ (1 : ℝ)) = 1 from rfl, hA.mulVec_ones, ← add_smul]

/-- The equilibrium state `(γ / (α_self + γ)) • kronVec 1 Φ` solves
`M.toEuclideanLin w_eq = jointForcing γ A Φ` for every admissible topology `A`. -/
theorem toEuclideanLin_equilibrium_eq_jointForcing {K d : ℕ} {α_self γ : ℝ}
    (hα : 0 < α_self) (hγ : 0 ≤ γ) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) (Φ : EuclideanSpace ℝ (Fin d)) :
    (jointDriftMatrix d α_self γ A).toEuclideanLin
        ((γ / (α_self + γ)) • kronVec (fun _ ↦ 1) Φ) = jointForcing γ A Φ := by
  rw [map_smul, toEuclideanLin_jointDriftMatrix_kronVec, reducedDrift_mulVec_ones α_self γ hA,
    show kronVec ((α_self + γ) • fun _ ↦ (1 : ℝ)) Φ =
      (α_self + γ) • kronVec (fun _ ↦ 1) Φ from by ext ⟨_, _⟩; simp,
    smul_smul, div_mul_cancel₀ _ (by linarith : α_self + γ ≠ 0),
    jointForcing_eq_kronVec_of_admissible γ hA Φ]

private lemma lyap_ge_half_norm_sq_mean {K d : ℕ} {α_self γ : ℝ} (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ t : ℝ) (ht : 0 ≤ t) (w₀ : JointState K d) :
    (1 / 2 : ℝ) * ‖multivariateOUMean (jointDriftMatrix d α_self γ A)
        (jointForcing γ A Φ) t w₀‖ ^ 2 ≤
      ∫ y, jointLyapunov y ∂(coupledKernel d α_self γ A Φ σ₀ t w₀) := by
  simp_rw [coupledKernel_def, jointLyapunov_eq_half_norm_sq, integral_const_mul,
    integral_norm_sq_multivariateOUKernel _ _ _ ht]
  nlinarith [trace_multivariateOUCov_nonneg (jointDriftMatrix d α_self γ A) σ₀ t]

private lemma tendsto_lyap_of_exp_lb {K d : ℕ} {α_self γ : ℝ} (A : Matrix (Fin K) (Fin K) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (w₀ : JointState K d)
    {c C₀ ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hbd : ∀ t : ℝ, 0 ≤ t → c * Real.exp (ρ * t) - C₀ ≤
      ‖multivariateOUMean (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ) t w₀‖) :
    Tendsto (fun t ↦ ‖multivariateOUMean (jointDriftMatrix d α_self γ A)
      (jointForcing γ A Φ) t w₀‖) atTop atTop ∧
    Tendsto (fun t ↦ ∫ y, jointLyapunov y ∂(coupledKernel d α_self γ A Φ σ₀ t w₀))
      atTop atTop := by
  have hm_top : Tendsto (fun t ↦ ‖multivariateOUMean (jointDriftMatrix d α_self γ A)
      (jointForcing γ A Φ) t w₀‖) atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono hbd)
      (((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hρ)).const_mul_atTop
        hc).atTop_add tendsto_const_nhds)
  exact ⟨hm_top, tendsto_atTop_mono' atTop
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ lyap_ge_half_norm_sq_mean A Φ σ₀ t ht w₀)
    (((tendsto_pow_atTop (by norm_num)).comp hm_top).const_mul_atTop (by positivity))⟩

private lemma exp_neg_drift_real_eig {K d : ℕ} {α_self γ : ℝ} (hK : 0 < K) (hα : 0 < α_self)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A)
    (hgt : gammaStar α_self A < γ) {ζ : Fin K → ℝ} (hζ_ne : ζ ≠ 0)
    (hζ_eig : A *ᵥ ζ = minReEigenvalue A • ζ) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    0 < ‖kronVec ζ u‖ ∧ 0 < γ * |minReEigenvalue A| - α_self ∧ 0 < γ ∧
      ∀ t : ℝ, NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ) (jointDriftMatrix d α_self γ A))
        (kronVec ζ u) = Real.exp ((γ * |minReEigenvalue A| - α_self) * t) • kronVec ζ u := by
  have hmin_neg := minReEigenvalue_neg (hA.two_le hK) hA
  have hmin_pos : 0 < |minReEigenvalue A| := abs_pos.mpr hmin_neg.ne
  have hγ_pos : 0 < γ := lt_trans (by rw [gammaStar_def]; exact div_pos hα hmin_pos) hgt
  have hrate_pos : 0 < γ * |minReEigenvalue A| - α_self := by
    rw [gammaStar_def, div_lt_iff₀ hmin_pos] at hgt; linarith
  have hv_pos : 0 < ‖kronVec ζ u‖ := by
    have hsq : ‖kronVec ζ u‖ ^ 2 = ζ ⬝ᵥ ζ := by rw [norm_sq_kronVec, hu, one_pow, mul_one]
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hζ_ne
    have : 0 < ζ ⬝ᵥ ζ := Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (ζ k))
      ⟨k₀, Finset.mem_univ k₀, mul_self_pos.mpr hk₀⟩
    nlinarith [norm_nonneg (kronVec ζ u)]
  let ρ : ℝ := γ * |minReEigenvalue A| - α_self
  have hM₀_eig : (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • A) *ᵥ ζ = (-ρ) • ζ := by
    rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hζ_eig, smul_smul, ← add_smul]
    congr 1; dsimp [ρ]; rw [abs_of_neg hmin_neg]; ring
  refine ⟨hv_pos, hrate_pos, hγ_pos, fun t ↦ ?_⟩
  rw [exp_neg_jointDriftMatrix_kronVec, exp_neg_smul_mulVec_of_mulVec_eq_smul _ hM₀_eig t,
    neg_neg]; ext ⟨_, _⟩; simp [ρ]; ring

private lemma norm_sub_le_norm_add_left {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖y‖ - ‖x‖ ≤ ‖x + y‖ := by
  have h := norm_add_le (x + y) (-x); rw [add_neg_cancel_comm, norm_neg] at h; linarith

/-- **Theorem 4.2 (iii) — Unstable regime (real eigenvector, shifted from equilibrium)**:
for `γ > gammaStar α_self A`, given a nonzero real eigenvector `ζ` of `A` with eigenvalue
`minReEigenvalue A` and a unit vector `u`, the trajectory initialized at `w₀ = w_eq + s • (ζ ⊗ u)`
diverges exponentially at rate `γ * |minReEigenvalue A| - α_self > 0` for all `t ≥ 0`. -/
theorem phase_unstable_regime_of_eigenvector {K d : ℕ} (hK : 0 < K) (_hd : 0 < d)
    {α_self γ : ℝ} (hα : 0 < α_self) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) (hgt : gammaStar α_self A < γ)
    {ζ : Fin K → ℝ} (hζ_ne : ζ ≠ 0) (hζ_eig : A *ᵥ ζ = minReEigenvalue A • ζ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) :
    let v : JointState K d := kronVec ζ u
    let w_eq : JointState K d := (γ / (α_self + γ)) • kronVec (fun _ ↦ 1) Φ
    let s : ℝ := if 0 ≤ ⟪w_eq, v⟫_ℝ then 1 else -1
    let w₀ : JointState K d := w_eq + s • v
    0 < ‖v‖ ∧
    (∀ t : ℝ, 0 ≤ t → ‖v‖ * Real.exp ((γ * |minReEigenvalue A| - α_self) * t) ≤
      ‖multivariateOUMean (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ) t w₀‖) ∧
    (∀ t : ℝ, 0 ≤ t →
      (1 / 2 : ℝ) * ‖multivariateOUMean (jointDriftMatrix d α_self γ A)
          (jointForcing γ A Φ) t w₀‖ ^ 2 ≤
        ∫ y, jointLyapunov y ∂(coupledKernel d α_self γ A Φ σ₀ t w₀)) ∧
    Tendsto (fun t ↦ ‖multivariateOUMean (jointDriftMatrix d α_self γ A)
      (jointForcing γ A Φ) t w₀‖) atTop atTop ∧
    Tendsto (fun t ↦ ∫ y, jointLyapunov y ∂(coupledKernel d α_self γ A Φ σ₀ t w₀))
      atTop atTop := by
  intro v w_eq s w₀
  obtain ⟨hv_pos, hrate_pos, hγ_pos, hexp_v⟩ :=
    exp_neg_drift_real_eig (d := d) hK hα hA hgt hζ_ne hζ_eig hu
  let ρ : ℝ := γ * |minReEigenvalue A| - α_self
  let mean := multivariateOUMean (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ)
  have hmean_bd (t : ℝ) (_ : 0 ≤ t) : ‖v‖ * Real.exp (ρ * t) ≤ ‖mean t w₀‖ := by
    have heq := multivariateOUMean_sub_eq_of_toEuclideanLin
      (toEuclideanLin_equilibrium_eq_jointForcing hα hγ_pos.le hA Φ) t w₀
    rw [show w₀ - w_eq = s • v by dsimp [w₀]; abel, map_smul, hexp_v t, smul_smul] at heq
    rw [show mean t w₀ = w_eq + (s * Real.exp (ρ * t)) • v from eq_add_of_sub_eq' heq]
    have hs_inner : 0 ≤ s * ⟪w_eq, v⟫_ℝ := by
      dsimp [s]; split_ifs with h <;> [simpa using h; linarith [not_le.mp h]]
    have hnorm_sv : ‖(s * Real.exp (ρ * t)) • v‖ = ‖v‖ * Real.exp (ρ * t) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        show |s| = 1 by dsimp [s]; split_ifs <;> norm_num, one_mul, mul_comm]
    have hsq : (‖v‖ * Real.exp (ρ * t)) ^ 2 ≤ ‖w_eq + (s * Real.exp (ρ * t)) • v‖ ^ 2 := by
      rw [norm_add_sq_real, hnorm_sv, inner_smul_right]
      have : 0 ≤ 2 * (s * Real.exp (ρ * t) * ⟪w_eq, v⟫_ℝ) := by
        have := (Real.exp_pos (ρ * t)).le; nlinarith
      nlinarith [sq_nonneg ‖w_eq‖]
    nlinarith [norm_nonneg (w_eq + (s * Real.exp (ρ * t)) • v),
      mul_nonneg (norm_nonneg v) (Real.exp_pos (ρ * t)).le]
  have hlim := tendsto_lyap_of_exp_lb A Φ σ₀ w₀ (C₀ := 0) hv_pos hrate_pos
    (fun t ht ↦ by linarith [hmean_bd t ht])
  exact ⟨hv_pos, hmean_bd, fun t ht ↦ lyap_ge_half_norm_sq_mean A Φ σ₀ t ht w₀, hlim.1, hlim.2⟩

/-- **Theorem 4.2 (iii) — Unstable regime (unshifted initialization `w₀ = ζ ⊗ u`)**:
even starting directly at `kronVec ζ u` without shifting by `w_eq`, for sufficiently large
`t ≥ T₀` the mean norm grows at least as `c * exp ((γ * |minReEigenvalue A| - α_self) * t)` with
`c > 0`, and both mean norm and `E[V(W_t)]` diverge to `+∞`. -/
theorem phase_unstable_regime_unshifted {K d : ℕ} (hK : 0 < K) (_hd : 0 < d)
    {α_self γ : ℝ} (hα : 0 < α_self) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) (hgt : gammaStar α_self A < γ)
    {ζ : Fin K → ℝ} (hζ_ne : ζ ≠ 0) (hζ_eig : A *ᵥ ζ = minReEigenvalue A • ζ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) :
    let w₀ : JointState K d := kronVec ζ u
    ∃ c > 0, ∃ T₀ ≥ 0,
      (∀ t : ℝ, T₀ ≤ t → c * Real.exp ((γ * |minReEigenvalue A| - α_self) * t) ≤
          ‖multivariateOUMean (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ) t w₀‖ ∧
        (1 / 2 : ℝ) * (c * Real.exp ((γ * |minReEigenvalue A| - α_self) * t)) ^ 2 ≤
          ∫ y, jointLyapunov y ∂(coupledKernel d α_self γ A Φ σ₀ t w₀)) ∧
      Tendsto (fun t ↦ ‖multivariateOUMean (jointDriftMatrix d α_self γ A)
        (jointForcing γ A Φ) t w₀‖) atTop atTop ∧
      Tendsto (fun t ↦ ∫ y, jointLyapunov y ∂(coupledKernel d α_self γ A Φ σ₀ t w₀))
        atTop atTop := by
  intro w₀; obtain ⟨hw₀_pos, hrate_pos, hγ_pos, hexp_w₀⟩ :=
    exp_neg_drift_real_eig (d := d) hK hα hA hgt hζ_ne hζ_eig hu
  let ρ : ℝ := γ * |minReEigenvalue A| - α_self
  let w_eq : JointState K d := (γ / (α_self + γ)) • kronVec (fun _ ↦ 1) Φ
  let mean := multivariateOUMean (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ)
  have hexp_weq (t : ℝ) : NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ)
      (jointDriftMatrix d α_self γ A)) w_eq = Real.exp (-(α_self + γ) * t) • w_eq := by
    dsimp [w_eq]; rw [map_smul, exp_neg_jointDriftMatrix_kronVec,
      exp_neg_smul_mulVec_of_mulVec_eq_smul _ (reducedDrift_mulVec_ones α_self γ hA) t]
    ext ⟨_, _⟩; simp; ring
  have hmean_bd_raw (t : ℝ) (ht : 0 ≤ t) : ‖w₀‖ * Real.exp (ρ * t) - ‖w_eq‖ ≤ ‖mean t w₀‖ := by
    have heq := multivariateOUMean_sub_eq_of_toEuclideanLin
      (toEuclideanLin_equilibrium_eq_jointForcing hα hγ_pos.le hA Φ) t w₀
    rw [map_sub, hexp_w₀ t, hexp_weq t] at heq
    rw [show mean t w₀ = (1 - Real.exp (-(α_self + γ) * t)) • w_eq + Real.exp (ρ * t) • w₀ by
      dsimp [mean]; rw [eq_add_of_sub_eq' heq, sub_smul, one_smul]; abel]
    have htri := norm_sub_le_norm_add_left ((1 - Real.exp (-(α_self + γ) * t)) • w_eq)
      (Real.exp (ρ * t) • w₀)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
      at htri
    have hle1 : Real.exp (-(α_self + γ) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hα.le, hγ_pos.le])
    have habs : |1 - Real.exp (-(α_self + γ) * t)| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]; linarith [(Real.exp_pos (-(α_self + γ) * t)).le]
    have hmw := mul_le_mul_of_nonneg_right habs (norm_nonneg w_eq)
    linarith [hmw, mul_comm (Real.exp (ρ * t)) ‖w₀‖]
  let c : ℝ := (1 / 2 : ℝ) * ‖w₀‖; let T₀ : ℝ := max 0 (Real.log (2 * (‖w_eq‖ + 1) / ‖w₀‖) / ρ)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hT₀_nn : 0 ≤ T₀ := le_max_left 0 _
  have hlim := tendsto_lyap_of_exp_lb A Φ σ₀ w₀ hw₀_pos hrate_pos hmean_bd_raw
  refine ⟨c, hc_pos, T₀, hT₀_nn, fun t ht ↦ ?_, hlim.1, hlim.2⟩
  have ht0 : 0 ≤ t := hT₀_nn.trans ht
  have hexp_ge : 2 * (‖w_eq‖ + 1) / ‖w₀‖ ≤ Real.exp (ρ * t) := by
    rw [← Real.exp_log (by positivity : 0 < 2 * (‖w_eq‖ + 1) / ‖w₀‖)]
    exact Real.exp_le_exp.mpr (((div_le_iff₀ hrate_pos).mp
      ((le_max_right 0 _).trans ht)).trans_eq (mul_comm t ρ))
  have hweq_bd : ‖w_eq‖ ≤ c * Real.exp (ρ * t) := by
    have := mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖w₀‖)
    rw [show (1 / 2 : ℝ) * ‖w₀‖ * (2 * (‖w_eq‖ + 1) / ‖w₀‖) = ‖w_eq‖ + 1 by
      field_simp [hw₀_pos.ne']; rw [div_self hw₀_pos.ne']] at this; dsimp [c]; linarith
  have hmean_ge : c * Real.exp (ρ * t) ≤ ‖mean t w₀‖ := by
    have := hmean_bd_raw t ht0
    have : ‖w₀‖ * Real.exp (ρ * t) = c * Real.exp (ρ * t) + c * Real.exp (ρ * t) := by
      dsimp [c]; ring
    linarith
  have hsq : (c * Real.exp (ρ * t)) ^ 2 ≤ ‖mean t w₀‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmean_ge 2
  exact ⟨hmean_ge, le_trans (by gcongr) (lyap_ge_half_norm_sq_mean A Φ σ₀ t ht0 w₀)⟩

private lemma gram_det_pos_of_complex_eig {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) {z : ℂ}
    (him0 : z.im ≠ 0) {w : Fin K → ℂ} (hw_eig : A.map (algebraMap ℝ ℂ) *ᵥ w = z • w)
    (hw_norm : ∑ k : Fin K, ((w k).re ^ 2 + (w k).im ^ 2) = 1) :
    let η₁ : Fin K → ℝ := fun k ↦ (w k).re; let η₂ : Fin K → ℝ := fun k ↦ (w k).im
    0 < (η₁ ⬝ᵥ η₁) * (η₂ ⬝ᵥ η₂) - (η₁ ⬝ᵥ η₂) ^ 2 := by
  intro η₁ η₂; let a := η₁ ⬝ᵥ η₁; let b := η₁ ⬝ᵥ η₂; let d₀ := η₂ ⬝ᵥ η₂
  have hη : a + d₀ = 1 := by
    simpa [a, d₀, η₁, η₂, dotProduct, sq, Finset.sum_add_distrib] using hw_norm
  have hΔ_nn : 0 ≤ a * d₀ - b ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ η₁ η₂
    have ha : ∑ k : Fin K, η₁ k ^ 2 = a := by simp [a, dotProduct, sq]
    have hd₀ : ∑ k : Fin K, η₂ k ^ 2 = d₀ := by simp [d₀, dotProduct, sq]
    rw [ha, hd₀] at hcs; change b ^ 2 ≤ a * d₀ at hcs; linarith
  refine lt_of_le_of_ne hΔ_nn fun h0 ↦ ?_; have hsplitA := mulVec_map_complex_re_im A hw_eig
  have hlin_kill (c₁ c₂ : ℝ) (hlin : c₁ • η₁ + c₂ • η₂ = 0) : c₁ ^ 2 + c₂ ^ 2 = 0 := by
    have hA_kill : A *ᵥ (c₁ • η₁ + c₂ • η₂) = 0 := by rw [hlin, mulVec_zero]
    rw [mulVec_add, mulVec_smul, mulVec_smul, hsplitA.1, hsplitA.2,
      show c₁ • (z.re • η₁ - z.im • η₂) + c₂ • (z.im • η₁ + z.re • η₂) =
        z.re • (c₁ • η₁ + c₂ • η₂) + z.im • (c₂ • η₁ - c₁ • η₂) by ext k; simp; ring,
      hlin, smul_zero, zero_add] at hA_kill
    have horth : c₂ • η₁ - c₁ • η₂ = 0 := by
      ext k; exact (mul_eq_zero.mp (congr_fun hA_kill k)).resolve_left him0
    by_contra hne; have hkill (k : Fin K) : η₁ k = 0 ∧ η₂ k = 0 := by
      have h1 : c₁ * η₁ k + c₂ * η₂ k = 0 := congr_fun hlin k
      have h2 : c₂ * η₁ k - c₁ * η₂ k = 0 := congr_fun horth k
      exact ⟨(mul_eq_zero.mp (by linear_combination c₁ * h1 + c₂ * h2)).resolve_left hne,
        (mul_eq_zero.mp (by linear_combination c₂ * h1 - c₁ * h2)).resolve_left hne⟩
    simp [a, d₀, funext fun k ↦ (hkill k).1, funext fun k ↦ (hkill k).2] at hη
  have hvec0 (α₁ α₂ : ℝ) (hq : α₁ ^ 2 * a + 2 * α₁ * α₂ * b + α₂ ^ 2 * d₀ = 0) :
      α₁ • η₁ + α₂ • η₂ = 0 := by
    have hdot : (α₁ • η₁ + α₂ • η₂) ⬝ᵥ (α₁ • η₁ + α₂ • η₂) = 0 := by
      rw [dotProduct_linear_comb]; dsimp [a, b, d₀] at hq ⊢; linear_combination hq
    ext k; exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_self_nonneg ((α₁ • η₁ + α₂ • η₂) j))).mp hdot k (Finset.mem_univ k))
  have hk1 := hlin_kill d₀ (-b) (hvec0 d₀ (-b) (by linear_combination -d₀ * h0))
  have hk2 := hlin_kill b (-a) (hvec0 b (-a) (by linear_combination -a * h0))
  have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hd0 : d₀ = 0 := by nlinarith [sq_nonneg d₀, sq_nonneg b]
  linarith

/-- **Theorem 4.2 (iii) — General unstable regime** (requiring no real eigenvector
of `A`): for every admissible `A` and every `γ > gammaStar α_self A`,
`-jointDriftMatrix d α_self γ A` is not Hurwitz stable and there exists an initial state `w₀` whose
expected mean norm grows exponentially at rate `γ * |minReEigenvalue A| - α_self > 0`, driving
`E[V(W_t)] → +∞`. -/
theorem phase_unstable_regime {K d : ℕ} (hK : 0 < K) (hd : 0 < d) {α_self γ : ℝ}
    (hα : 0 < α_self) {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A)
    (hgt : gammaStar α_self A < γ) (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) :
    ¬ (-jointDriftMatrix d α_self γ A).IsHurwitzStable ∧
    ∃ w₀ : JointState K d, ∃ c > 0,
      (∀ t : ℝ, 0 ≤ t → c * Real.exp ((γ * |minReEigenvalue A| - α_self) * t) ≤
          ‖multivariateOUMean (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ) t w₀‖ ∧
        (1 / 2 : ℝ) * ‖multivariateOUMean (jointDriftMatrix d α_self γ A)
            (jointForcing γ A Φ) t w₀‖ ^ 2 ≤
          ∫ y, jointLyapunov y ∂(coupledKernel d α_self γ A Φ σ₀ t w₀)) ∧
      Tendsto (fun t ↦ ‖multivariateOUMean (jointDriftMatrix d α_self γ A)
        (jointForcing γ A Φ) t w₀‖) atTop atTop ∧
      Tendsto (fun t ↦ ∫ y, jointLyapunov y ∂(coupledKernel d α_self γ A Φ σ₀ t w₀))
        atTop atTop := by
  have hmin_neg := minReEigenvalue_neg (hA.two_le hK) hA
  have hmin_pos : 0 < |minReEigenvalue A| := abs_pos.mpr hmin_neg.ne
  have hγ_pos : 0 < γ := lt_trans (by rw [gammaStar_def]; exact div_pos hα hmin_pos) hgt
  have hrate_pos : 0 < γ * |minReEigenvalue A| - α_self := by
    rw [gammaStar_def, div_lt_iff₀ hmin_pos] at hgt; linarith
  have hnot_stab : ¬ (-jointDriftMatrix d α_self γ A).IsHurwitzStable := by
    rw [isHurwitzStable_neg_jointDriftMatrix_iff hK hd hα hγ_pos.le hA]; exact not_lt.mpr hgt.le
  let ρ : ℝ := γ * |minReEigenvalue A| - α_self
  let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hu : ‖u‖ = 1 := by simp [u]
  let w_eq : JointState K d := (γ / (α_self + γ)) • kronVec (fun _ ↦ 1) Φ
  let mean := multivariateOUMean (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ)
  obtain ⟨z, hz, hz_re⟩ := exists_aeval_charpoly_eq_zero_re_eq_minReEigenvalue hK A
  obtain ⟨v₀, hv₀_ne, hv₀_eig⟩ := exists_right_eigenvector_of_aeval_charpoly_eq_zero hz
  obtain ⟨c₀, hw_norm⟩ := normalize_complex_vec v₀ hv₀_ne
  have hw_eig : A.map (algebraMap ℝ ℂ) *ᵥ (c₀ • v₀) = z • (c₀ • v₀) := by
    rw [mulVec_smul, hv₀_eig, smul_comm]
  let η₁ : Fin K → ℝ := fun k ↦ ((c₀ • v₀) k).re; let η₂ : Fin K → ℝ := fun k ↦ ((c₀ • v₀) k).im
  have hη : η₁ ⬝ᵥ η₁ + η₂ ⬝ᵥ η₂ = 1 := by
    simpa [η₁, η₂, dotProduct, sq, Finset.sum_add_distrib] using hw_norm
  by_cases him0 : z.im = 0
  · have ⟨hA1, hA2⟩ := mulVec_map_complex_re_im A hw_eig
    simp only [hz_re, him0, zero_smul, sub_zero, zero_add] at hA1 hA2
    have hor : η₁ ≠ 0 ∨ η₂ ≠ 0 := by
      by_contra hnot; push Not at hnot; rw [hnot.1, hnot.2] at hη; simp at hη
    have hreal {η : Fin K → ℝ} (hη_ne : η ≠ 0) (hη_eig : A *ᵥ η = minReEigenvalue A • η) :
        ¬ (-jointDriftMatrix d α_self γ A).IsHurwitzStable ∧ ∃ w₀ : JointState K d, ∃ c > 0,
          (∀ t : ℝ, 0 ≤ t → c * Real.exp (ρ * t) ≤ ‖mean t w₀‖ ∧
            (1 / 2 : ℝ) * ‖mean t w₀‖ ^ 2 ≤
              ∫ y, jointLyapunov y ∂(coupledKernel d α_self γ A Φ σ₀ t w₀)) ∧
          Tendsto (fun t ↦ ‖mean t w₀‖) atTop atTop ∧
          Tendsto (fun t ↦ ∫ y, jointLyapunov y ∂(coupledKernel d α_self γ A Φ σ₀ t w₀))
            atTop atTop := by
      obtain ⟨hv_pos, hm_bd, hV_bd, hm_top, hV_top⟩ :=
        phase_unstable_regime_of_eigenvector hK hd hα hA hgt hη_ne hη_eig hu Φ σ₀
      exact ⟨hnot_stab, _, ‖kronVec η u‖, hv_pos, fun t ht ↦ ⟨hm_bd t ht, hV_bd t ht⟩,
        hm_top, hV_top⟩
    rcases hor with hη₁ | hη₂ <;> exact hreal ‹_› ‹_›
  · let M₀ : Matrix (Fin K) (Fin K) ℝ := α_self • 1 + γ • A; let z₀ : ℂ := ⟨-ρ, γ * z.im⟩
    have hM₀_eig : M₀.map (algebraMap ℝ ℂ) *ᵥ (c₀ • v₀) = z₀ • (c₀ • v₀) :=
      linear_comb_map_complex_eig α_self γ A hw_eig
        (Complex.ext (by simp [z₀, ρ, hz_re, abs_of_neg hmin_neg]) (by simp [z₀]))
    let a := η₁ ⬝ᵥ η₁; let b := η₁ ⬝ᵥ η₂; let d₀ := η₂ ⬝ᵥ η₂; let Δ := a * d₀ - b ^ 2
    have hΔ_pos : 0 < Δ := gram_det_pos_of_complex_eig A him0 hw_eig hw_norm
    let v : JointState K d := kronVec η₁ u; let c₁₀ : ℝ := Real.sqrt Δ
    have hc₁₀_pos : 0 < c₁₀ := Real.sqrt_pos.mpr hΔ_pos
    let R : ℝ := 2 * (‖w_eq‖ + 1) / c₁₀; have hR_pos : 0 < R := by positivity
    let w₀ : JointState K d := w_eq + R • v; let c : ℝ := ‖w_eq‖ + 1
    have hc_pos : 0 < c := by positivity
    have hm_bd (t : ℝ) (ht : 0 ≤ t) : c * Real.exp (ρ * t) ≤ ‖mean t w₀‖ := by
      have heq := multivariateOUMean_sub_eq_of_toEuclideanLin
        (toEuclideanLin_equilibrium_eq_jointForcing hα hγ_pos.le hA Φ) t w₀
      rw [show w₀ - w_eq = R • v by dsimp [w₀]; abel, map_smul] at heq
      have hexp_v : NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ)
          (jointDriftMatrix d α_self γ A)) v = Real.exp (ρ * t) •
          (Real.cos (z₀.im * t) • kronVec η₁ u + Real.sin (z₀.im * t) • kronVec η₂ u) := by
        rw [exp_neg_jointDriftMatrix_kronVec, (exp_smul_complex_eig_split M₀ hM₀_eig t).1,
          show -z₀.re = ρ from neg_neg ρ]
        ext ⟨_, _⟩; simp [η₁, η₂, Complex.mul_re, Complex.mul_im]; ring
      rw [hexp_v, smul_smul] at heq; rw [show mean t w₀ = w_eq + (R * Real.exp (ρ * t)) •
        (Real.cos (z₀.im * t) • kronVec η₁ u + Real.sin (z₀.im * t) • kronVec η₂ u) from
          eq_add_of_sub_eq' heq]
      let dir : JointState K d :=
        Real.cos (z₀.im * t) • kronVec η₁ u + Real.sin (z₀.im * t) • kronVec η₂ u
      have hdir_sq : c₁₀ ^ 2 ≤ ‖dir‖ ^ 2 := by
        let cs := Real.cos (z₀.im * t); let sn := Real.sin (z₀.im * t)
        have hdot : ‖dir‖ ^ 2 = a * cs ^ 2 + 2 * b * cs * sn + d₀ * sn ^ 2 := by
          have hvec : dir = kronVec (cs • η₁ + sn • η₂) u := by
            ext ⟨_, _⟩; simp [dir, cs, sn]; ring
          rw [hvec, norm_sq_kronVec, hu, one_pow, mul_one, dotProduct_linear_comb]
          dsimp [a, b, d₀]; ring
        rw [hdot, show c₁₀ ^ 2 = Δ from Real.sq_sqrt hΔ_pos.le]
        have hid : (a + d₀) * (a * cs ^ 2 + 2 * b * cs * sn + d₀ * sn ^ 2) =
            (a * cs + b * sn) ^ 2 + (b * cs + d₀ * sn) ^ 2 + Δ * (cs ^ 2 + sn ^ 2) := by
          dsimp [Δ]; ring
        rw [hη, one_mul, Real.cos_sq_add_sin_sq (z₀.im * t), mul_one] at hid
        nlinarith [sq_nonneg (a * cs + b * sn), sq_nonneg (b * cs + d₀ * sn)]
      have hdir_norm : c₁₀ ≤ ‖dir‖ := by nlinarith [norm_nonneg dir]
      have htri := norm_sub_le_norm_add_left w_eq ((R * Real.exp (ρ * t)) • dir)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hR_pos (Real.exp_pos _))] at htri
      have hmul_ge : 2 * c * Real.exp (ρ * t) ≤ R * Real.exp (ρ * t) * ‖dir‖ := by
        rw [show 2 * c = R * c₁₀ by dsimp [R, c]; field_simp [hc₁₀_pos.ne'], mul_assoc,
          mul_comm c₁₀, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hdir_norm (mul_nonneg hR_pos.le (Real.exp_pos _).le)
      have hc_le : ‖w_eq‖ ≤ c * Real.exp (ρ * t) := (show ‖w_eq‖ ≤ c by dsimp [c]; linarith).trans
        (le_mul_of_one_le_right hc_pos.le (Real.one_le_exp (mul_nonneg hrate_pos.le ht)))
      linarith
    have hlim := tendsto_lyap_of_exp_lb A Φ σ₀ w₀ (C₀ := 0) hc_pos hrate_pos
      (fun t ht ↦ by linarith [hm_bd t ht])
    exact ⟨hnot_stab, w₀, c, hc_pos,
      fun t ht ↦ ⟨hm_bd t ht, lyap_ge_half_norm_sq_mean A Φ σ₀ t ht w₀⟩, hlim.1, hlim.2⟩

/-! ### Section 4: Critical-Regime Cubic Growth Counterexample and Normal Linear Growth -/

private lemma sum_kronVec_vec_dotProduct_cov_le_trace {K d : ℕ}
    (covMat : Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ) (hcov_psd : covMat.PosSemidef)
    (v : Fin K → ℝ) :
    ∑ i : Fin d, (kronVec v (EuclideanSpace.single i 1)).ofLp ⬝ᵥ
        covMat *ᵥ (kronVec v (EuclideanSpace.single i 1)).ofLp ≤
      (v ⬝ᵥ v) * covMat.trace := by
  have hcov_herm : covMat.IsHermitian := hcov_psd.1; let b := hcov_herm.eigenvectorBasis
  let e (i : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have hquad (u : JointState K d) :
      u.ofLp ⬝ᵥ covMat *ᵥ u.ofLp = ∑ q, hcov_herm.eigenvalues q * ⟪b q, u⟫_ℝ ^ 2 := by
    have hin : u.ofLp ⬝ᵥ covMat *ᵥ u.ofLp = ⟪u, covMat.toEuclideanLin u⟫_ℝ := by
      rw [PiLp.inner_apply]; simp [toLpLin_apply, mulVec, dotProduct, mul_comm]
    have hbe q : covMat.toEuclideanLin (b q) = hcov_herm.eigenvalues q • b q := by
      ext p; simpa [toLpLin_apply] using congr_fun (hcov_herm.mulVec_eigenvectorBasis q) p
    rw [hin]; conv_lhs => rw [(b.sum_repr' u).symm]
    simp only [map_sum, map_smul, inner_sum, sum_inner, real_inner_smul_left,
      real_inner_smul_right, hbe]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [Finset.sum_eq_single q (fun _ _ h ↦ by rw [b.orthonormal.2 h]; ring) (by simp),
        real_inner_self_eq_norm_sq, b.orthonormal.1 q, one_pow]; ring
  have heig_nn q : 0 ≤ hcov_herm.eigenvalues q := by
    have hdot := hcov_psd.dotProduct_mulVec_nonneg (b q).ofLp
    rw [star_trivial] at hdot; rwa [hcov_herm.eigenvalues_eq q, star_trivial, RCLike.re_to_real]
  have hinner_kron q (i : Fin d) :
      ⟪b q, kronVec v (e i)⟫_ℝ = ∑ k : Fin K, (b q).ofLp (k, i) * v k := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [e, h]) (by simp)]; simp [e, mul_comm]
  have hslice_le q : ∑ i : Fin d, ⟪b q, kronVec v (e i)⟫_ℝ ^ 2 ≤ v ⬝ᵥ v := by
    have hcs (i : Fin d) : ⟪b q, kronVec v (e i)⟫_ℝ ^ 2 ≤
        (∑ k : Fin K, (b q).ofLp (k, i) ^ 2) * (v ⬝ᵥ v) := by
      rw [hinner_kron]
      simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k ↦ (b q).ofLp (k, i)) v
    calc ∑ i : Fin d, ⟪b q, kronVec v (e i)⟫_ℝ ^ 2
        ≤ ∑ i : Fin d, (∑ k : Fin K, (b q).ofLp (k, i) ^ 2) * (v ⬝ᵥ v) :=
          Finset.sum_le_sum fun i _ ↦ hcs i
      _ = (∑ i : Fin d, ∑ k : Fin K, (b q).ofLp (k, i) ^ 2) * (v ⬝ᵥ v) := by
          rw [← Finset.sum_mul]
      _ = ‖b q‖ ^ 2 * (v ⬝ᵥ v) := by
          rw [Finset.sum_comm, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          simp [sq_abs]
      _ = v ⬝ᵥ v := by rw [b.orthonormal.1 q, one_pow, one_mul]
  change ∑ i : Fin d, (kronVec v (e i)).ofLp ⬝ᵥ covMat *ᵥ (kronVec v (e i)).ofLp ≤
    (v ⬝ᵥ v) * covMat.trace
  simp_rw [hquad]
  have hswap : ∑ i : Fin d, ∑ q, hcov_herm.eigenvalues q * ⟪b q, kronVec v (e i)⟫_ℝ ^ 2 =
      ∑ q, hcov_herm.eigenvalues q * ∑ i : Fin d, ⟪b q, kronVec v (e i)⟫_ℝ ^ 2 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ ↦ by rw [Finset.mul_sum]
  rw [hswap, hcov_herm.trace_eq_sum_eigenvalues, Finset.mul_sum]
  exact Finset.sum_le_sum fun q _ ↦ by
    rw [mul_comm (v ⬝ᵥ v)]
    exact mul_le_mul_of_nonneg_left (hslice_le q) (heig_nn q)

/-- **Counterexample to Theorem 4.2 (ii) linear growth on defective `defectiveAdmissibleFive`**:
at `γ = gammaStar α_self defectiveAdmissibleFive = 2 * α_self`, the rank-2 Jordan block at
`minReEigenvalue = -1 / 2` drives cubic `Θ(t ^ 3)` divergence of both the covariance trace and
`E[V(W_t)]`, refuting any linear `C₁ * t + C₀` upper bound whenever `0 < d`, `0 < α_self`, and
`σ₀ ≠ 0`. -/
theorem counterexample_phase_critical_cubic_defective {d : ℕ} (hd : 0 < d) {α_self γ : ℝ}
    (hα : 0 < α_self) (hγ : γ = gammaStar α_self defectiveAdmissibleFive)
    (Φ : EuclideanSpace ℝ (Fin d)) {σ₀ : ℝ} (hσ : σ₀ ≠ 0) (w₀ : JointState 5 d) :
    IsAdmissibleAdjacency defectiveAdmissibleFive ∧
    (∀ t : ℝ, 0 ≤ t →
      (d : ℝ) * σ₀ ^ 2 * (t + (1 / 3 : ℝ) * α_self ^ 2 * t ^ 3) ≤
        (multivariateOUCov (jointDriftMatrix d α_self γ defectiveAdmissibleFive) σ₀ t).trace) ∧
    (∀ t : ℝ, 0 ≤ t →
      (1 / 2 : ℝ) * (d : ℝ) * σ₀ ^ 2 * (t + (1 / 3 : ℝ) * α_self ^ 2 * t ^ 3) ≤
        ∫ y, jointLyapunov y ∂(coupledKernel d α_self γ defectiveAdmissibleFive Φ σ₀ t w₀)) ∧
    ¬ ∃ C₁ C₀ : ℝ, ∀ t : ℝ, 0 ≤ t →
      ∫ y, jointLyapunov y ∂(coupledKernel d α_self γ defectiveAdmissibleFive Φ σ₀ t w₀) ≤
        C₁ * t + C₀ := by
  have hγ_eq : γ = 2 * α_self := by
    rw [hγ, gammaStar_def, minReEigenvalue_defectiveAdmissibleFive,
      show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
    ring
  let v₁ : Fin 5 → ℝ := ![0, 0, 1, -1, 0]
  let v₂ : Fin 5 → ℝ := ![1, -1, 0, 0, 0]
  let M₀T : Matrix (Fin 5) (Fin 5) ℝ := α_self • 1 + γ • defectiveAdmissibleFiveᵀ
  have hM₀_fac : M₀T = (2 * α_self) •
      (defectiveAdmissibleFiveᵀ + (1 / 2 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ)) := by
    ext i j; simp [M₀T, hγ_eq, Matrix.one_apply]; split_ifs <;> ring
  have hM₀_v₁ : M₀T *ᵥ v₁ = 0 := by
    rw [hM₀_fac, smul_mulVec, jordanChain_transpose_defectiveAdmissibleFive.2, smul_zero]
  have hM₀_v₂ : M₀T *ᵥ v₂ = α_self • v₁ := by
    rw [hM₀_fac, smul_mulVec, jordanChain_transpose_defectiveAdmissibleFive.1, smul_smul]
    congr 1; ring
  have hexp_v₂ (s : ℝ) :
      NormedSpace.exp (-s • M₀T) *ᵥ v₂ = v₂ - (α_self * s) • v₁ := by
    let e (r : ℝ) : Fin 5 → ℝ := v₂ - (α_self * r) • v₁
    have he (r : ℝ) : HasDerivAt e ((-M₀T) *ᵥ e r) r := by
      have hd_e : HasDerivAt e (-(α_self • v₁)) r := by
        dsimp only [e]
        refine ((hasDerivAt_const r v₂).sub
          (((hasDerivAt_id r).const_mul α_self).smul_const v₁)).congr_deriv (by simp)
      refine hd_e.congr_deriv ?_
      rw [neg_mulVec, mulVec_sub, mulVec_smul, hM₀_v₁, hM₀_v₂, smul_zero, sub_zero]
    have hsol := mulVec_exp_smul_eq_of_hasDerivAt (-M₀T) he s
    simpa [e, smul_neg, ← neg_smul] using hsol.symm
  let J := jointDriftMatrix d α_self γ defectiveAdmissibleFive
  let cov := multivariateOUCov J σ₀
  let E (s : ℝ) := (NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) J)).adjoint
  let e (i : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have hv₁_dot : v₁ ⬝ᵥ v₁ = 2 := by simp [v₁, dotProduct, Fin.sum_univ_five]; norm_num
  have hv₂_dot : v₂ ⬝ᵥ v₂ = 2 := by simp [v₂, dotProduct, Fin.sum_univ_five]; norm_num
  have hv₁₂_dot : v₁ ⬝ᵥ v₂ = 0 := by simp [v₁, v₂, dotProduct, Fin.sum_univ_five]
  have hquad_i (t : ℝ) (ht : 0 ≤ t) (i : Fin d) :
      (kronVec v₂ (e i)).ofLp ⬝ᵥ cov t *ᵥ (kronVec v₂ (e i)).ofLp =
        σ₀ ^ 2 * (2 * t + (2 / 3 : ℝ) * α_self ^ 2 * t ^ 3) := by
    rw [show cov t = multivariateOUCov J σ₀ t from rfl, dotProduct_multivariateOUCov_mulVec _ σ₀ ht]
    have hnorm_s (s : ℝ) :
        ‖(NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) J)).adjoint (kronVec v₂ (e i))‖ ^ 2 =
          2 + 2 * α_self ^ 2 * s ^ 2 := by
      rw [adjoint_exp_neg_jointDriftMatrix_kronVec, show α_self • 1 +
          γ • defectiveAdmissibleFiveᵀ = M₀T from rfl, hexp_v₂ s, norm_sq_kronVec,
        show ‖e i‖ ^ 2 = 1 by simp [e], mul_one,
        show v₂ - (α_self * s) • v₁ = (1 : ℝ) • v₂ + (-(α_self * s)) • v₁ by ext k; simp; ring,
        dotProduct_linear_comb, hv₂_dot, hv₁_dot, dotProduct_comm v₂ v₁, hv₁₂_dot]
      ring
    simp_rw [hnorm_s]
    have hderiv (s : ℝ) : HasDerivAt (fun u : ℝ ↦ 2 * u + (2 / 3 : ℝ) * α_self ^ 2 * u ^ 3)
        (2 + 2 * α_self ^ 2 * s ^ 2) s := by
      have hd1 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 s := by
        simpa using (hasDerivAt_id s).const_mul 2
      have hd2 : HasDerivAt (fun u : ℝ ↦ (2 / 3 : ℝ) * α_self ^ 2 * u ^ 3)
          (2 * α_self ^ 2 * s ^ 2) s := by
        exact ((hasDerivAt_pow 3 s).const_mul ((2 / 3 : ℝ) * α_self ^ 2)).congr_deriv
          (by norm_num; ring)
      exact hd1.add hd2
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      ((by fun_prop : Continuous fun s : ℝ ↦ 2 + 2 * α_self ^ 2 * s ^ 2).intervalIntegrable 0 t)
    rw [hint]; ring
  have htrace (t : ℝ) (ht : 0 ≤ t) :
      (d : ℝ) * σ₀ ^ 2 * (t + (1 / 3 : ℝ) * α_self ^ 2 * t ^ 3) ≤ (cov t).trace := by
    have hsum := sum_kronVec_vec_dotProduct_cov_le_trace (cov t)
      (posSemidef_multivariateOUCov J σ₀ t) v₂
    rw [hv₂_dot] at hsum
    dsimp [e] at hquad_i
    simp_rw [hquad_i t ht, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    linarith
  have hlyap (t : ℝ) (ht : 0 ≤ t) :
      (1 / 2 : ℝ) * (d : ℝ) * σ₀ ^ 2 * (t + (1 / 3 : ℝ) * α_self ^ 2 * t ^ 3) ≤
        ∫ y, jointLyapunov y ∂(coupledKernel d α_self γ defectiveAdmissibleFive Φ σ₀ t w₀) := by
    simp_rw [coupledKernel_def, jointLyapunov_eq_half_norm_sq, integral_const_mul,
      integral_norm_sq_multivariateOUKernel _ _ _ ht]
    nlinarith [htrace t ht,
      sq_nonneg ‖multivariateOUMean J (jointForcing γ defectiveAdmissibleFive Φ) t w₀‖]
  refine ⟨isAdmissibleAdjacency_defectiveAdmissibleFive, htrace, hlyap, ?_⟩
  rintro ⟨C₁, C₀, hlin⟩
  let c₃ : ℝ := (1 / 6 : ℝ) * (d : ℝ) * σ₀ ^ 2 * α_self ^ 2
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hσ_pos : 0 < σ₀ ^ 2 := sq_pos_of_ne_zero hσ
  have hc₃_pos : 0 < c₃ := by dsimp [c₃]; positivity
  let t : ℝ := max 1 ((|C₁| + |C₀| + 1) / c₃)
  have ht1 : 1 ≤ t := le_max_left 1 _
  have ht0 : 0 ≤ t := by linarith
  have htc : |C₁| + |C₀| + 1 ≤ c₃ * t := by
    rw [mul_comm c₃ t, ← div_le_iff₀ hc₃_pos]; exact le_max_right 1 _
  have ht_sq : 1 ≤ t ^ 2 := by nlinarith
  have ht_cub_ge : (|C₁| + |C₀| + 1) * t ^ 2 ≤ c₃ * t ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right htc (by positivity : 0 ≤ t ^ 2)]
  have hlin_t := hlin t ht0
  have hcub_t := hlyap t ht0
  have hdrop : c₃ * t ^ 3 ≤
      (1 / 2 : ℝ) * (d : ℝ) * σ₀ ^ 2 * (t + (1 / 3 : ℝ) * α_self ^ 2 * t ^ 3) := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * (d : ℝ) * σ₀ ^ 2 * t := by positivity
    linarith [show (1 / 2 : ℝ) * (d : ℝ) * σ₀ ^ 2 * (t + (1 / 3 : ℝ) * α_self ^ 2 * t ^ 3) =
      (1 / 2 : ℝ) * (d : ℝ) * σ₀ ^ 2 * t + c₃ * t ^ 3 by dsimp [c₃]; ring]
  have hC1 : C₁ * t ≤ |C₁| * t ^ 2 := by
    have h1 : C₁ * t ≤ |C₁| * t := mul_le_mul_of_nonneg_right (le_abs_self C₁) ht0
    have h2 : |C₁| * t ≤ |C₁| * t ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg C₁)
    linarith
  have hC0 : C₀ ≤ |C₀| * t ^ 2 := (le_abs_self C₀).trans
    (le_mul_of_one_le_right (abs_nonneg C₀) ht_sq)
  have h1 : 1 ≤ t ^ 2 := ht_sq
  nlinarith

private lemma norm_exp_neg_smul_le_of_inner_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (B : E →L[ℝ] E)
    (hB : ∀ z : E, 0 ≤ ⟪z, B z⟫_ℝ) (x : E) {s : ℝ} (hs : 0 ≤ s) :
    ‖NormedSpace.exp (-s • B) x‖ ≤ ‖x‖ := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  let z (r : ℝ) : E := NormedSpace.exp (r • (-B)) x
  have hdz (r : ℝ) : HasDerivAt z (-B (z r)) r := by
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-B)))
        ((-B) * NormedSpace.exp (r • (-B))) r := hasDerivAt_exp_smul_const' (-B) r
    exact (hexp.clm_apply (hasDerivAt_const r x)).congr_deriv (by simp [z])
  have hdn (r : ℝ) : HasDerivAt (fun u : ℝ ↦ ‖z u‖ ^ 2) (-(2 * ⟪z r, B (z r)⟫_ℝ)) r := by
    have hin : (fun u : ℝ ↦ ‖z u‖ ^ 2) = fun u : ℝ ↦ ⟪z u, z u⟫_ℝ :=
      funext fun u ↦ (real_inner_self_eq_norm_sq (z u)).symm
    rw [hin]
    refine ((hdz r).inner ℝ (hdz r)).congr_deriv ?_
    rw [inner_neg_left, inner_neg_right, real_inner_comm (B (z r)) (z r)]
    ring
  have hant : Antitone (fun r : ℝ ↦ ‖z r‖ ^ 2) :=
    antitone_of_hasDerivAt_nonpos (f' := fun r ↦ -(2 * ⟪z r, B (z r)⟫_ℝ)) hdn
      (fun r ↦ by dsimp; linarith [hB (z r)])
  have hsq : ‖NormedSpace.exp (-s • B) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa [z, smul_neg, ← neg_smul, zero_smul, NormedSpace.exp_zero] using hant hs
  nlinarith [norm_nonneg (NormedSpace.exp (-s • B) x), norm_nonneg x]

/-- **Sharp positive repair of Theorem 4.2 (ii) for normal `A`**: when `A` is normal
(`A * Aᵀ = Aᵀ * A`) and `γ = gammaStar α_self A = gammaCert α_self A`, the drift operator is
positive semidefinite, keeping the mean uniformly bounded and yielding exact `Θ(t)` linear growth
bounds `(1 / 2) * d * σ₀ ^ 2 * t ≤ E[V(W_t)] ≤ C₀ + (1 / 2) * (K * d) * σ₀ ^ 2 * t` for all
`t ≥ 0`. -/
theorem phase_critical_regime_linear_growth_of_normal {K d : ℕ} (hK : 0 < K) (hd : 0 < d)
    {α_self γ : ℝ} (hα : 0 < α_self) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) (hnorm : A * Aᵀ = Aᵀ * A) (hγ : γ = gammaStar α_self A)
    (Φ : EuclideanSpace ℝ (Fin d)) (σ₀ : ℝ) (w₀ : JointState K d) :
    let w_eq : JointState K d := (γ / (α_self + γ)) • kronVec (fun _ ↦ 1) Φ
    let C₀ : ℝ := (1 / 2 : ℝ) * (‖w_eq‖ + ‖w₀ - w_eq‖) ^ 2
    (∀ t : ℝ, 0 ≤ t →
      (d : ℝ) * σ₀ ^ 2 * t ≤
        (multivariateOUCov (jointDriftMatrix d α_self γ A) σ₀ t).trace ∧
      (multivariateOUCov (jointDriftMatrix d α_self γ A) σ₀ t).trace ≤
        (K * d : ℝ) * σ₀ ^ 2 * t) ∧
    (∀ t : ℝ, 0 ≤ t →
      (1 / 2 : ℝ) * (d : ℝ) * σ₀ ^ 2 * t ≤
        ∫ y, jointLyapunov y ∂(coupledKernel d α_self γ A Φ σ₀ t w₀) ∧
      ∫ y, jointLyapunov y ∂(coupledKernel d α_self γ A Φ σ₀ t w₀) ≤
        C₀ + (1 / 2 : ℝ) * (K * d : ℝ) * σ₀ ^ 2 * t) := by
  intro w_eq C₀
  have hcrit := phase_critical_regime hK hd hα hA hγ Φ σ₀
  have hsym_neg := minSymEigenvalue_neg (hA.two_le hK) hA
  have hγ_cert : γ = gammaCert α_self A :=
    hγ.trans (gammaCert_eq_gammaStar_of_normal hK α_self hnorm).symm
  have hγ_nn : 0 ≤ γ := by rw [hγ_cert, gammaCert_def]; exact div_nonneg hα.le (abs_nonneg _)
  have hzero : α_self + γ * minSymEigenvalue A = 0 := by
    rw [hγ_cert, gammaCert_def, abs_of_neg hsym_neg]; field_simp [hsym_neg.ne]; ring
  let J := jointDriftMatrix d α_self γ A
  have hJ_psd : ∀ y : JointState K d, 0 ≤ ⟪y, J.toEuclideanLin y⟫_ℝ := fun y ↦ by
    have hJ_mul (k : Fin K) (i : Fin d) : (J *ᵥ y.ofLp) (k, i) =
        α_self * y.ofLp (k, i) + γ * ∑ j : Fin K, A k j * y.ofLp (j, i) := by
      simp only [J, jointDriftMatrix_eq_kronecker_one, mulVec, dotProduct, Fintype.sum_prod_type,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, kronecker_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl fun j _ ↦
        Finset.sum_eq_single i (fun l _ hli ↦ by simp [Ne.symm hli]) (by simp)]
      simp only [↓reduceIte, mul_ite, mul_one, mul_zero, add_mul, ite_mul, zero_mul,
        Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm]) (by simp)]; simp
    have hdecomp : ⟪y, J.toEuclideanLin y⟫_ℝ = ∑ i : Fin d,
        (α_self * ∑ k : Fin K, y.ofLp (k, i) ^ 2 +
          γ * ((fun k ↦ y.ofLp (k, i)) ⬝ᵥ A *ᵥ (fun k ↦ y.ofLp (k, i)))) := by
      rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [toLpLin_apply, RCLike.inner_apply, conj_trivial]
      simp_rw [hJ_mul]
      simp only [add_mul, Finset.sum_add_distrib, dotProduct, mulVec]
      congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdecomp]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    let yi : Fin K → ℝ := fun k ↦ y.ofLp (k, i)
    have hray := minSymEigenvalue_mul_dotProduct_self_le hK A yi
    have hdot : yi ⬝ᵥ yi = ∑ k : Fin K, y.ofLp (k, i) ^ 2 := by simp [yi, dotProduct, sq]
    have hmul : γ * (minSymEigenvalue A * (yi ⬝ᵥ yi)) ≤ γ * (yi ⬝ᵥ A *ᵥ yi) :=
      mul_le_mul_of_nonneg_left hray hγ_nn
    have hzero_yi : α_self * (yi ⬝ᵥ yi) + γ * (minSymEigenvalue A * (yi ⬝ᵥ yi)) = 0 := by
      calc α_self * (yi ⬝ᵥ yi) + γ * (minSymEigenvalue A * (yi ⬝ᵥ yi))
          = (α_self + γ * minSymEigenvalue A) * (yi ⬝ᵥ yi) := by ring
        _ = 0 := by rw [hzero, zero_mul]
    change 0 ≤ α_self * ∑ k : Fin K, y.ofLp (k, i) ^ 2 + γ * (yi ⬝ᵥ A *ᵥ yi)
    rw [← hdot]; linarith [hmul, hzero_yi]
  have hJT_psd : ∀ y : JointState K d, 0 ≤ ⟪y, Jᵀ.toEuclideanLin y⟫_ℝ := fun y ↦ by
    have hsym : ⟪y, Jᵀ.toEuclideanLin y⟫_ℝ = ⟪y, J.toEuclideanLin y⟫_ℝ := by
      have h1 : ⟪y, Jᵀ.toEuclideanLin y⟫_ℝ = y.ofLp ⬝ᵥ Jᵀ *ᵥ y.ofLp := by
        rw [PiLp.inner_apply]; simp [toLpLin_apply, mulVec, dotProduct, mul_comm]
      have h2 : ⟪y, J.toEuclideanLin y⟫_ℝ = y.ofLp ⬝ᵥ J *ᵥ y.ofLp := by
        rw [PiLp.inner_apply]; simp [toLpLin_apply, mulVec, dotProduct, mul_comm]
      rw [h1, h2, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [hsym]; exact hJ_psd y
  have hexp_J (t : ℝ) (ht : 0 ≤ t) (x : JointState K d) :
      ‖NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ) J) x‖ ≤ ‖x‖ := by
    refine norm_exp_neg_smul_le_of_inner_nonneg (toEuclideanCLM (𝕜 := ℝ) J) (fun z ↦ ?_) x ht
    simpa [toEuclideanCLM_apply] using hJ_psd z
  have hexp_adj (s : ℝ) (hs : 0 ≤ s) (x : JointState K d) :
      ‖(NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) J)).adjoint x‖ ≤ ‖x‖ := by
    open scoped Matrix.Norms.L2Operator in
    let _ : NormedAlgebra ℚ (Matrix (Fin K × Fin d) (Fin K × Fin d) ℝ) :=
      .restrictScalars ℚ ℝ _
    let _ : NormedAlgebra ℚ (JointState K d →L[ℝ] JointState K d) := .restrictScalars ℚ ℝ _
    have hmap := NormedSpace.map_exp (toEuclideanCLM (n := Fin K × Fin d) (𝕜 := ℝ))
      (continuous_toEuclideanCLM (ι := Fin K × Fin d) (𝕜 := ℝ)) (-s • J)
    rw [map_smul] at hmap
    have hadj : (NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) J)).adjoint =
        NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) Jᵀ) := by
      rw [← hmap, adjoint_toEuclideanCLM, conjTranspose_eq_transpose_of_trivial, ← exp_transpose,
        transpose_smul]
      have hmapT := NormedSpace.map_exp (toEuclideanCLM (n := Fin K × Fin d) (𝕜 := ℝ))
        (continuous_toEuclideanCLM (ι := Fin K × Fin d) (𝕜 := ℝ)) (-s • Jᵀ)
      rw [map_smul] at hmapT; exact hmapT
    rw [hadj]
    refine norm_exp_neg_smul_le_of_inner_nonneg (toEuclideanCLM (𝕜 := ℝ) Jᵀ) (fun z ↦ ?_) x hs
    simpa [toEuclideanCLM_apply] using hJT_psd z
  have htrace_le (t : ℝ) (ht : 0 ≤ t) :
      (multivariateOUCov J σ₀ t).trace ≤ (K * d : ℝ) * σ₀ ^ 2 * t := by
    let eq_vec (q : Fin K × Fin d) : JointState K d := EuclideanSpace.single q 1
    have htr : (multivariateOUCov J σ₀ t).trace =
        ∑ q : Fin K × Fin d, (eq_vec q).ofLp ⬝ᵥ multivariateOUCov J σ₀ t *ᵥ (eq_vec q).ofLp := by
      dsimp [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [eq_vec, mulVec, dotProduct]
    rw [htr]
    calc ∑ q : Fin K × Fin d, (eq_vec q).ofLp ⬝ᵥ multivariateOUCov J σ₀ t *ᵥ (eq_vec q).ofLp
        = ∑ q : Fin K × Fin d, σ₀ ^ 2 * ∫ s in (0 : ℝ)..t,
            ‖(NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) J)).adjoint (eq_vec q)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun q _ ↦
            dotProduct_multivariateOUCov_mulVec J σ₀ ht (eq_vec q)
      _ ≤ ∑ _q : Fin K × Fin d, σ₀ ^ 2 * t := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          have hbd_int : ∀ s ∈ Set.Icc (0 : ℝ) t,
              ‖(NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) J)).adjoint (eq_vec q)‖ ^ 2 ≤
                1 := fun s hs ↦ by
            have hle := hexp_adj s hs.1 (eq_vec q)
            have heq1 : ‖eq_vec q‖ = 1 := by simp [eq_vec]
            nlinarith [norm_nonneg ((NormedSpace.exp
              (-s • toEuclideanCLM (𝕜 := ℝ) J)).adjoint (eq_vec q))]
          have hcont : Continuous fun s : ℝ ↦
              ‖(NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) J)).adjoint (eq_vec q)‖ ^ 2 := by
            let _ : NormedAlgebra ℚ (JointState K d →L[ℝ] JointState K d) :=
              .restrictScalars ℚ ℝ _
            exact (((ContinuousLinearMap.adjoint.continuous.comp (NormedSpace.exp_continuous.comp
              (continuous_neg.smul continuous_const))).clm_apply continuous_const).norm).pow 2
          have hint : ∫ s in (0 : ℝ)..t, ‖(NormedSpace.exp
                (-s • toEuclideanCLM (𝕜 := ℝ) J)).adjoint (eq_vec q)‖ ^ 2 ≤
              ∫ _s in (0 : ℝ)..t, (1 : ℝ) :=
            intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable 0 t)
              intervalIntegrable_const hbd_int
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hint
          exact mul_le_mul_of_nonneg_left hint (sq_nonneg σ₀)
      _ = (K * d : ℝ) * σ₀ ^ 2 * t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]; ring
  have hmean_le (t : ℝ) (ht : 0 ≤ t) :
      ‖multivariateOUMean J (jointForcing γ A Φ) t w₀‖ ≤ ‖w_eq‖ + ‖w₀ - w_eq‖ := by
    have heq := multivariateOUMean_sub_eq_of_toEuclideanLin
      (toEuclideanLin_equilibrium_eq_jointForcing hα hγ_nn hA Φ) t w₀
    have hmean_eq : multivariateOUMean J (jointForcing γ A Φ) t w₀ =
        w_eq + NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ) J) (w₀ - w_eq) :=
      eq_add_of_sub_eq' heq
    rw [hmean_eq]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hexp_J t ht (w₀ - w_eq)))
  refine ⟨fun t ht ↦ ⟨by linarith [hcrit.2.1 t ht], htrace_le t ht⟩,
    fun t ht ↦ ⟨hcrit.2.2.1 t w₀ ht, ?_⟩⟩
  simp_rw [coupledKernel_def, jointLyapunov_eq_half_norm_sq, integral_const_mul,
    integral_norm_sq_multivariateOUKernel _ _ _ ht]
  have hmean_sq : ‖multivariateOUMean J (jointForcing γ A Φ) t w₀‖ ^ 2 ≤
      (‖w_eq‖ + ‖w₀ - w_eq‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hmean_le t ht) 2
  have htr_bd := htrace_le t ht
  dsimp only [J] at hmean_sq htr_bd
  dsimp only [C₀]
  linarith [htr_bd, hmean_sq]

end Papers.arxiv_2608_09087
