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

public import Papers.arxiv_2608_09087.TopologyOrdering
public import Papers.arxiv_2608_09087.EmergentRisk
public import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Hautus
import PaperLib.Probability.Diffusion.MultivariateOUStability
import Mathlib.Analysis.Matrix.Order

/-!
# Perron Stability, Weighted Lyapunov Certificates, Coupling Gap, CUSUM, and Study Baselines

This module formalizes the structural remarks, governance risk metrics, monitoring recursion, and
theoretical parameter baselines of `arXiv:2608.09087v1` under standard Lean axioms:

1. **Perron consensus stability and sign-error resolution (Remarks 4.1 and 4.4)**:
   `1` is a topology-independent eigenvalue of every admissible `A`, the consensus mode decays
   exponentially at rate `-(α_self + γ) < 0` (`-(α_self + γ)` being the most stabilized real-part
   direction rather than an unstable one), and an explicit `K = 5` counterexample refutes the
   naive Perron drift-rate sign formula `γ * λ_max(A) - α_self`.
2. **Weighted quadratic Lyapunov certificates (Remark 4.5)**: existence of a positive-definite
   weight matrix `P` solving `(α_self I + γ A)ᵀ P + P (α_self I + γ A) ≻ 0` holds if and only
   if `γ < gammaStar α_self A`, lifts to `JointState K d` via `P ⊗ I_d`, and closes the
   non-normal `starAdjacency 5` gap on `γ ∈ (2 / 25, 1 / 10)`.
3. **Coupling gap (Eq. (23))**: `couplingGap α_self γ A := γ * |minReEigenvalue A| -
   α_self`, its positivity equivalence `gammaStar < γ`, and the conservative spectral trigger.
4. **CUSUM monitoring recursion (Section 9.4)**: nonnegativity, zero/drift-bounded behavior under
   the Foster–Lyapunov condition, and linear alarm growth under persistent upward shifts.
5. **Theoretical Study C1–C3 tables (Section 8)**: exact analytical values and intervals matching
   Studies C1, C2 (`complete`, `ring`, `star` at `K = 5`), and all eight C3 configurations.
-/

public section

namespace Papers.arxiv_2608_09087

open Filter Matrix ProbabilityTheory
open scoped BigOperators Matrix InnerProductSpace Kronecker Topology

/-! ### Section 1: Perron Consensus Stability and Sign-Error Resolution -/

/-- **Remark 4.1**: every admissible interaction matrix `A` on `K ≥ 1` agents has the
topology-independent Perron consensus eigenvalue `1` (`A *ᵥ 1 = 1`), and every complex eigenvalue
`z` of `A` satisfies `‖z‖ ≤ 1` and `z.re ≤ 1`. -/
theorem perron_consensus_spectrum {K : ℕ} (hK : 0 < K) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) :
    A *ᵥ (1 : Fin K → ℝ) = 1 ∧
      Polynomial.aeval (1 : ℂ) A.charpoly = 0 ∧
      ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → ‖z‖ ≤ 1 ∧ z.re ≤ 1 := by
  refine ⟨hA.mulVec_ones, hA.aeval_one_charpoly_eq_zero hK, fun z hz ↦ ?_⟩
  have hnorm := hA.norm_le_one_of_aeval_charpoly_eq_zero hz
  exact ⟨hnorm, (Complex.re_le_norm z).trans hnorm⟩

/-- **Remark 4.4 (consensus mode dynamics)**: perturbations along the Perron consensus
direction `kronVec 1 u` satisfy `E[W_t] - w_eq = (c * exp (-(α_self + γ) * t)) • kronVec 1 u`,
exponentially decaying to `w_eq` for all `α_self > 0` and `γ ≥ 0`. -/
theorem multivariateOUMean_perronConsensus {K d : ℕ} {α_self γ : ℝ} (hα : 0 < α_self)
    (hγ : 0 ≤ γ) {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A)
    (Φ u : EuclideanSpace ℝ (Fin d)) (c t : ℝ) :
    let w_eq : JointState K d := (γ / (α_self + γ)) • kronVec (fun _ ↦ 1) Φ
    multivariateOUMean (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ) t
        (w_eq + c • kronVec (fun _ ↦ 1) u) =
      w_eq + (c * Real.exp (-(α_self + γ) * t)) • kronVec (fun _ ↦ 1) u ∧
    Tendsto (fun s ↦ multivariateOUMean (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ) s
        (w_eq + c • kronVec (fun _ ↦ 1) u)) atTop (𝓝 w_eq) := by
  intro w_eq
  let p := kronVec (fun _ : Fin K ↦ (1 : ℝ)) u
  have hweq : (jointDriftMatrix d α_self γ A).toEuclideanLin w_eq = jointForcing γ A Φ :=
    toEuclideanLin_equilibrium_eq_jointForcing hα hγ hA Φ
  have hM : (jointDriftMatrix d α_self γ A).toEuclideanLin p = (α_self + γ) • p := by
    rw [toEuclideanLin_jointDriftMatrix_kronVec, reducedDrift_mulVec_ones α_self γ hA]
    ext ⟨_, _⟩; simp [p]
  have heval (s : ℝ) :
      multivariateOUMean (jointDriftMatrix d α_self γ A) (jointForcing γ A Φ) s
          (w_eq + c • p) =
        w_eq + (c * Real.exp (-(α_self + γ) * s)) • p := by
    have heq := multivariateOUMean_add_eigenvector hweq (lam := -(α_self + γ))
      (by simpa [neg_neg] using hM) c s
    simpa [neg_neg] using heq
  refine ⟨heval t, ?_⟩
  have hlim :
      Tendsto (fun s ↦ w_eq + (c * Real.exp (-(α_self + γ) * s)) • p) atTop (𝓝 w_eq) := by
    have hrate : 0 < α_self + γ := by linarith
    have hbot : Tendsto (fun s : ℝ ↦ -(α_self + γ) * s) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hrate)).congr
        fun s ↦ by dsimp; ring
    have hexp : Tendsto (fun s : ℝ ↦ c * Real.exp (-(α_self + γ) * s)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hbot)
    simpa using tendsto_const_nhds.add (hexp.smul_const p)
  exact hlim.congr fun s ↦ (heval s).symm

/-- **Remark 4.4 (most-stabilized spectrum)**: `-((α_self + γ) : ℂ)` is an eigenvalue
of the reduced drift `-(α_self • 1 + γ • A)`, and no eigenvalue has real part strictly below
`-(α_self + γ)`. -/
theorem perron_eigenvalue_most_stabilized {K : ℕ} (hK : 0 < K) {α_self γ : ℝ} (hγ : 0 ≤ γ)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A) :
    Polynomial.aeval (-((α_self + γ : ℝ) : ℂ))
        (-(α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • A)).charpoly = 0 ∧
      ∀ μ : ℂ,
        Polynomial.aeval μ (-(α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • A)).charpoly = 0 →
        -(α_self + γ) ≤ μ.re := by
  have hone : (-(α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • A)).map (algebraMap ℝ ℂ) *ᵥ
      (fun _ : Fin K ↦ (1 : ℂ)) = (-((α_self + γ : ℝ) : ℂ)) • (fun _ : Fin K ↦ (1 : ℂ)) := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.neg_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Complex.coe_algebraMap, Pi.smul_apply, smul_eq_mul,
      mul_one]
    have h1 : ∀ i : Fin K,
        (↑(-((α_self * if k = i then (1 : ℝ) else 0) + γ * A k i)) : ℂ) =
          -(if k = i then (α_self : ℂ) else 0) - (γ : ℂ) * (A k i : ℂ) := by
      intro i; split_ifs <;> push_cast <;> ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, ← Complex.ofReal_sum,
      hA.row_sum_eq_one k, Complex.ofReal_one, mul_one, Complex.ofReal_add]
    ring
  refine ⟨aeval_charpoly_eq_zero_of_mulVec_eq_smul
      (fun h0 ↦ one_ne_zero (congr_fun h0 ⟨0, hK⟩)) hone, fun μ hμ ↦ ?_⟩
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · have hdiag : (-(α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + (0 : ℝ) • A)).charpoly =
        ∏ _k : Fin K, (Polynomial.X - Polynomial.C (-α_self)) := by
      rw [zero_smul, add_zero,
        show -(α_self • (1 : Matrix (Fin K) (Fin K) ℝ)) =
          Matrix.diagonal (fun _ : Fin K ↦ -α_self) by
            ext k j; simp [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> simp,
        Matrix.charpoly_diagonal]
    rw [hdiag, map_prod] at hμ
    obtain ⟨_, _, hm⟩ := Finset.prod_eq_zero_iff.mp hμ
    have hμ_eq : μ = (-α_self : ℂ) := sub_eq_zero.mp (by simpa using hm)
    rw [hμ_eq]; simp
  · obtain ⟨v, hv_ne, heig⟩ := exists_right_eigenvector_of_aeval_charpoly_eq_zero hμ
    let z : ℂ := -(μ + (α_self : ℂ)) / (γ : ℂ)
    have hAz : A.map (algebraMap ℝ ℂ) *ᵥ v = z • v := by
      ext k; have hk := congr_fun heig k
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.neg_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, Complex.coe_algebraMap, Pi.smul_apply,
        smul_eq_mul] at hk ⊢
      have hsum :
          ∑ j : Fin K, (↑(-((α_self * if k = j then (1 : ℝ) else 0) + γ * A k j)) : ℂ) * v j =
            -(α_self : ℂ) * v k - (γ : ℂ) * ∑ j : Fin K, (A k j : ℂ) * v j := by
        have h1 : ∀ j : Fin K,
            (↑(-((α_self * if k = j then (1 : ℝ) else 0) + γ * A k j)) : ℂ) * v j =
              -(if k = j then (α_self : ℂ) * v j else 0) - (γ : ℂ) * ((A k j : ℂ) * v j) := by
          intro j; split_ifs <;> push_cast <;> ring
        simp only [h1, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]; ring
      rw [hsum] at hk
      rw [div_mul_eq_mul_div, eq_div_iff (Complex.ofReal_ne_zero.mpr hγ_pos.ne')]
      linear_combination -hk
    have hz_re : z.re ≤ 1 :=
      (perron_consensus_spectrum hK hA).2.2 z (aeval_charpoly_eq_zero_of_mulVec_eq_smul hv_ne hAz)
        |>.2
    have hz_eq : z.re = -(μ.re + α_self) / γ := by
      dsimp [z]; rw [Complex.div_ofReal_re]; simp
    rw [hz_eq, div_le_one hγ_pos] at hz_re; linarith

/-- Explicit `K = 5` counterexample refuting the wrong Perron drift-rate sign formula
`γ * λ_max(A) - α_self`: at `α_self = 1 / 10, γ = 1 / 5` on `completeAdjacency 5`, `0 < γ * 1 -
α_self`, yet `γ < gammaStar α_self A`, the joint system is Hurwitz stable, and the Perron mode
decays exponentially at rate `-(3 / 10)`. -/
theorem perron_sign_error_counterexample :
    let α_self : ℝ := 1 / 10
    let γ : ℝ := 1 / 5
    let A := completeAdjacency 5
    0 < γ * (1 : ℝ) - α_self ∧
      γ < gammaStar α_self A ∧
      (-jointDriftMatrix 1 α_self γ A).IsHurwitzStable ∧
      ∀ (Φ u : EuclideanSpace ℝ (Fin 1)) (c t : ℝ),
        let w_eq : JointState 5 1 := (γ / (α_self + γ)) • kronVec (fun _ ↦ 1) Φ
        multivariateOUMean (jointDriftMatrix 1 α_self γ A) (jointForcing γ A Φ) t
            (w_eq + c • kronVec (fun _ ↦ 1) u) =
          w_eq + (c * Real.exp (-(3 / 10 : ℝ) * t)) • kronVec (fun _ ↦ 1) u := by
  intro α_self γ A
  have hA := isAdmissibleAdjacency_completeAdjacency (K := 5) (by decide)
  have hgs : gammaStar α_self A = 2 / 5 := by
    rw [gammaStar_def, minReEigenvalue_completeAdjacency_five]; norm_num [α_self]
  have hlt : γ < gammaStar α_self A := by rw [hgs]; norm_num [γ]
  have hM := (isHurwitzStable_neg_jointDriftMatrix_iff (K := 5) (d := 1) (by decide) (by decide)
    (by norm_num [α_self]) (by norm_num [γ]) hA).mpr hlt
  refine ⟨by norm_num [α_self, γ], hlt, hM, fun Φ u c t ↦ ?_⟩
  have hp := (multivariateOUMean_perronConsensus (K := 5) (d := 1) (α_self := α_self) (γ := γ)
    (by norm_num [α_self]) (by norm_num [γ]) hA Φ u c t).1
  dsimp only at hp ⊢
  rw [show α_self + γ = (3 / 10 : ℝ) by norm_num [α_self, γ]] at hp ⊢
  exact hp

/-! ### Section 2: Weighted Quadratic Lyapunov Certificates (Remark 4.5) -/

/-- Weighted joint quadratic Lyapunov function `V_P(W) = (1 / 2) * wᵀ (P ⊗ I_d) w`. -/
@[nolint defsWithUnderscore]
noncomputable def weightedJointLyapunov {K d : ℕ} (P : Matrix (Fin K) (Fin K) ℝ)
    (w : JointState K d) : ℝ :=
  (1 / 2 : ℝ) * (w.ofLp ⬝ᵥ (P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w.ofLp)

/-- Definitional expansion of `weightedJointLyapunov`. -/
theorem weightedJointLyapunov_def {K d : ℕ} (P : Matrix (Fin K) (Fin K) ℝ) :
    weightedJointLyapunov (d := d) P =
      fun w ↦ (1 / 2 : ℝ) * (w.ofLp ⬝ᵥ (P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w.ofLp) := by
  rfl

/-- Pointwise evaluation of `weightedJointLyapunov`. -/
@[simp] theorem weightedJointLyapunov_apply {K d : ℕ} (P : Matrix (Fin K) (Fin K) ℝ)
    (w : JointState K d) :
    weightedJointLyapunov P w =
      (1 / 2 : ℝ) * (w.ofLp ⬝ᵥ (P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ w.ofLp) := by
  rfl

/-- Taking `P = 1` recovers the standard `jointLyapunov` function. -/
theorem weightedJointLyapunov_one_eq {K d : ℕ} (w : JointState K d) :
    weightedJointLyapunov (1 : Matrix (Fin K) (Fin K) ℝ) w = jointLyapunov w := by
  rw [weightedJointLyapunov_apply, Matrix.one_kronecker_one, Matrix.one_mulVec,
    jointLyapunov_eq_half_norm_sq, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

/-- When `P.PosDef`, `weightedJointLyapunov P` is strictly positive on every `w ≠ 0`. -/
theorem weightedJointLyapunov_pos_of_ne_zero {K d : ℕ} {P : Matrix (Fin K) (Fin K) ℝ}
    (hP : P.PosDef) {w : JointState K d} (hw : w ≠ 0) : 0 < weightedJointLyapunov P w := by
  have hP_pos := hP.kronecker (Matrix.PosDef.one : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef)
  have hne : w.ofLp ≠ 0 := fun h0 ↦ hw (WithLp.ofLp_injective 2 h0)
  rw [weightedJointLyapunov_apply]
  exact mul_pos (by norm_num) (by simpa using hP_pos.dotProduct_mulVec_pos hne)

/-- **Remark 4.5**: a positive-definite weighted Lyapunov matrix `P` satisfying
`(α_self I + γ A)ᵀ P + P (α_self I + γ A) ≻ 0` exists if and only if `γ < gammaStar α_self A`.
-/
theorem exists_posDef_lyapunovMatrix_iff_lt_gammaStar {K : ℕ} (hK : 0 < K) {α_self γ : ℝ}
    (hα : 0 < α_self) (hγ : 0 ≤ γ) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) :
    let M₀ : Matrix (Fin K) (Fin K) ℝ := α_self • 1 + γ • A
    (∃ P : Matrix (Fin K) (Fin K) ℝ, P.PosDef ∧ (M₀ᵀ * P + P * M₀).PosDef) ↔
      γ < gammaStar α_self A := by
  intro M₀
  rw [← isHurwitzStable_neg_reducedDrift_iff hK hα hγ hA]
  constructor
  · rintro ⟨P, hP, hQ⟩
    rw [Matrix.isHurwitzStable_iff]; intro z hz
    obtain ⟨v, hv_ne, heig⟩ := exists_right_eigenvector_of_aeval_charpoly_eq_zero hz
    have hM₀v : M₀.map (algebraMap ℝ ℂ) *ᵥ v = (-z) • v := by
      change (-M₀).map (algebraMap ℝ ℂ) *ᵥ v = z • v at heig
      have hneg := congr_arg (-·) heig
      rw [Matrix.map_neg _ (map_neg _), Matrix.neg_mulVec, neg_neg] at hneg
      simpa only [neg_smul] using hneg
    let u : Fin K → ℝ := fun k ↦ (v k).re
    let w : Fin K → ℝ := fun k ↦ (v k).im
    have huw_ne : u ≠ 0 ∨ w ≠ 0 := by
      by_contra hnot; push Not at hnot
      exact hv_ne (funext fun k ↦ Complex.ext (congr_fun hnot.1 k) (congr_fun hnot.2 k))
    have quad_pos : ∀ {R : Matrix (Fin K) (Fin K) ℝ}, R.PosDef →
        0 < u ⬝ᵥ R *ᵥ u + w ⬝ᵥ R *ᵥ w := fun {R} hR ↦ by
      have hu_nn : 0 ≤ u ⬝ᵥ R *ᵥ u := by simpa using hR.posSemidef.dotProduct_mulVec_nonneg u
      have hw_nn : 0 ≤ w ⬝ᵥ R *ᵥ w := by simpa using hR.posSemidef.dotProduct_mulVec_nonneg w
      rcases huw_ne with hu_ne | hw_ne
      · exact add_pos_of_pos_of_nonneg (by simpa using hR.dotProduct_mulVec_pos hu_ne) hw_nn
      · exact add_pos_of_nonneg_of_pos hu_nn (by simpa using hR.dotProduct_mulVec_pos hw_ne)
    have hre_quad : ∀ R : Matrix (Fin K) (Fin K) ℝ,
        (star v ⬝ᵥ (R.map (algebraMap ℝ ℂ) *ᵥ v)).re = u ⬝ᵥ R *ᵥ u + w ⬝ᵥ R *ᵥ w := fun R ↦ by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Matrix.map_apply,
        Complex.coe_algebraMap, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [u, w]
    have hQℂ_eq : (M₀ᵀ * P + P * M₀).map (algebraMap ℝ ℂ) =
        (M₀.map (algebraMap ℝ ℂ))ᴴ * (P.map (algebraMap ℝ ℂ)) +
          (P.map (algebraMap ℝ ℂ)) * (M₀.map (algebraMap ℝ ℂ)) := by
      ext k j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hQ_eig : star v ⬝ᵥ ((M₀ᵀ * P + P * M₀).map (algebraMap ℝ ℂ) *ᵥ v) =
        ((-2 * z.re : ℝ) : ℂ) * (star v ⬝ᵥ (P.map (algebraMap ℝ ℂ) *ᵥ v)) := by
      let Pℂ := P.map (algebraMap ℝ ℂ); let M₀ℂ := M₀.map (algebraMap ℝ ℂ)
      rw [hQℂ_eq, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
      change star (M₀ℂ *ᵥ v) ⬝ᵥ (Pℂ *ᵥ v) + star v ⬝ᵥ (Pℂ *ᵥ (M₀ℂ *ᵥ v)) =
        ((-2 * z.re : ℝ) : ℂ) * (star v ⬝ᵥ (Pℂ *ᵥ v))
      rw [hM₀v, star_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, ← add_mul]
      congr 1; apply Complex.ext
      · simp; ring
      · simp
    have hid := congr_arg Complex.re hQ_eig
    rw [Complex.re_ofReal_mul, hre_quad (M₀ᵀ * P + P * M₀), hre_quad P] at hid
    nlinarith [quad_pos hP, quad_pos hQ]
  · intro hM₀
    have hctrl : (-M₀ᵀ).IsControllable (1 : Matrix (Fin K) (Fin K) ℝ) :=
      Matrix.isControllable_real_iff_pbh.mpr fun _ v hv _ ↦ by
        simpa [Matrix.transpose_one, Matrix.map_one, Matrix.one_mulVec] using hv
    let P := Matrix.infiniteControllabilityGramian (-M₀ᵀ) (1 : Matrix (Fin K) (Fin K) ℝ)
    refine ⟨P, hM₀.transpose.posDef_infiniteControllabilityGramian hctrl, ?_⟩
    have hlyap := hM₀.transpose.mul_infiniteControllabilityGramian_add_mul_transpose
      (1 : Matrix (Fin K) (Fin K) ℝ)
    have hT : (-M₀ᵀ)ᵀ = -M₀ := by ext i j; simp
    rw [show ((-M₀)ᵀ : Matrix (Fin K) (Fin K) ℝ) = -M₀ᵀ by ext i j; simp] at hlyap
    rw [hT, Matrix.transpose_one, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, ← neg_add,
      neg_inj] at hlyap
    change (M₀ᵀ * P + P * M₀).PosDef
    rw [hlyap]; exact Matrix.PosDef.one

/-- Kronecker lift of a weighted Lyapunov matrix `P` from `K × K` to `JointState K d`. -/
theorem exists_posDef_jointLyapunovMatrix_of_lt_gammaStar {K d : ℕ} (hK : 0 < K)
    {α_self γ : ℝ} (hα : 0 < α_self) (hγ : 0 ≤ γ) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) (hlt : γ < gammaStar α_self A) :
    ∃ P : Matrix (Fin K) (Fin K) ℝ,
      let PJ := P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
      let J := jointDriftMatrix d α_self γ A
      PJ.PosDef ∧ (Jᵀ * PJ + PJ * J).PosDef := by
  obtain ⟨P, hP, hQ⟩ :=
    (exists_posDef_lyapunovMatrix_iff_lt_gammaStar hK hα hγ hA).mpr hlt
  refine ⟨P, hP.kronecker Matrix.PosDef.one, ?_⟩
  have hid : (jointDriftMatrix d α_self γ A)ᵀ * (P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) +
      (P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) * jointDriftMatrix d α_self γ A =
      ((α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • A)ᵀ * P +
        P * (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • A)) ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [jointDriftMatrix_transpose, jointDriftMatrix_eq_kronecker_one,
      jointDriftMatrix_eq_kronecker_one,
      show α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • Aᵀ =
        (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • A)ᵀ by
          simp [Matrix.transpose_add, Matrix.transpose_smul],
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      ← Matrix.add_kronecker]
  rw [hid]
  exact hQ.kronecker Matrix.PosDef.one

/-- **Remark 4.5 non-normal separation**: on `starAdjacency 5` with `α_self = 1 / 10`
and `γ = 9 / 100 ∈ (gammaCert, gammaStar) = (2 / 25, 1 / 10)`, the unweighted certificate `P = 1`
fails `(M₀ᵀ * 1 + 1 * M₀).PosDef`, whereas a weighted matrix `P ≻ 0` solving `M₀ᵀ P + P M₀ ≻ 0`
exists. -/
theorem starAdjacency_five_weighted_lyapunov_gap :
    let α_self : ℝ := 1 / 10
    let γ : ℝ := 9 / 100
    let M₀ : Matrix (Fin 5) (Fin 5) ℝ := α_self • 1 + γ • starAdjacency 5
    γ ∈ Set.Ioo (gammaCert α_self (starAdjacency 5)) (gammaStar α_self (starAdjacency 5)) ∧
      ¬ (M₀ᵀ * (1 : Matrix (Fin 5) (Fin 5) ℝ) + 1 * M₀).PosDef ∧
      ∃ P : Matrix (Fin 5) (Fin 5) ℝ, P.PosDef ∧ (M₀ᵀ * P + P * M₀).PosDef := by
  intro α_self γ M₀
  have hA := isAdmissibleAdjacency_starAdjacency (K := 5) (by decide)
  have hmem : γ ∈ Set.Ioo (gammaCert α_self (starAdjacency 5))
      (gammaStar α_self (starAdjacency 5)) := by
    rw [gammaCert_starAdjacency_five, gammaStar_starAdjacency_five]; constructor <;> norm_num [γ]
  have hnot_id : ¬ (M₀ᵀ * (1 : Matrix (Fin 5) (Fin 5) ℝ) + 1 * M₀).PosDef := by
    have heq : M₀ᵀ * (1 : Matrix (Fin 5) (Fin 5) ℝ) + 1 * M₀ =
        (2 : ℝ) • (α_self • 1 + γ • symPart (starAdjacency 5)) := by
      rw [Matrix.mul_one, Matrix.one_mul, symPart_def]
      ext k j
      simp only [M₀, Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply]
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte]; ring
      · simp only [hkj, Ne.symm hkj, ↓reduceIte]; ring
    rw [heq]; intro hpd
    have hpd' :
        (α_self • (1 : Matrix (Fin 5) (Fin 5) ℝ) + γ • symPart (starAdjacency 5)).PosDef := by
      simpa [smul_smul] using hpd.smul (by norm_num : (0 : ℝ) < 1 / 2)
    have hlt := (lt_gammaCert_iff_posDef (by decide) (by norm_num [α_self])
      (by norm_num [γ]) hA).mpr hpd'
    linarith [hmem.1]
  exact ⟨hmem, hnot_id,
    (exists_posDef_lyapunovMatrix_iff_lt_gammaStar (by decide) (by norm_num [α_self])
      (by norm_num [γ]) hA).mpr hmem.2⟩

/-! ### Section 3: Coupling Gap Risk Metric (Eq. (23)) -/

/-- Coupling gap `Δ_coup := γ * |minReEigenvalue A| - α_self` (Eq. (23)). -/
@[nolint defsWithUnderscore]
noncomputable def couplingGap {K : ℕ} (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  γ * |minReEigenvalue A| - α_self

/-- Definitional expansion of `couplingGap`. -/
theorem couplingGap_def {K : ℕ} (α_self γ : ℝ) (A : Matrix (Fin K) (Fin K) ℝ) :
    couplingGap α_self γ A = γ * |minReEigenvalue A| - α_self := by rfl

/-- The coupling gap is strictly positive if and only if `γ > gammaStar α_self A`. -/
theorem couplingGap_pos_iff_gammaStar_lt {K : ℕ} (hK : 2 ≤ K) (α_self γ : ℝ)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A) :
    0 < couplingGap α_self γ A ↔ gammaStar α_self A < γ := by
  have hmin_pos : 0 < |minReEigenvalue A| := abs_pos.mpr (minReEigenvalue_neg hK hA).ne
  rw [couplingGap_def, gammaStar_def, div_lt_iff₀ hmin_pos]; constructor <;> intro h <;> linarith

/-- Conservative non-normality-safe spectral trigger (`jlp.tex:1494-1497`):
`α_self I + γ A_sym` fails positive definiteness if and only if `gammaCert α_self A ≤ γ`
(at the critical certificate boundary `γ = gammaCert α_self A`, `α_self I + γ A_sym` already has a
zero eigenvalue and fails positive definiteness; see `not_posDef_at_gammaCert`). -/
theorem conservative_trigger_iff_not_posDef {K : ℕ} (hK : 2 ≤ K) {α_self γ : ℝ}
    (hα : 0 < α_self) (hγ : 0 ≤ γ) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) :
    gammaCert α_self A ≤ γ ↔
      ¬ (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • symPart A).PosDef := by
  rw [← not_lt, not_iff_not]
  exact lt_gammaCert_iff_posDef hK hα hγ hA

/-- At the critical certificate boundary `γ = gammaCert α_self A`, `α_self I + γ A_sym` fails
positive definiteness. -/
theorem not_posDef_at_gammaCert {K : ℕ} (hK : 2 ≤ K) {α_self : ℝ} (hα : 0 < α_self)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A) :
    ¬ (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + gammaCert α_self A • symPart A).PosDef := by
  have hnn : 0 ≤ gammaCert α_self A := by rw [gammaCert_def]; positivity
  exact (conservative_trigger_iff_not_posDef hK hα hnn hA).mp le_rfl

/-! ### Section 4: CUSUM Governance Monitoring Recursion (Section 9.4) -/

/-- One-step CUSUM update `S_n = max(0, S_{n-1} + LV - (-α_eff V + β) + κ)`. -/
@[nolint defsWithUnderscore]
def cusumStep (α_eff β κ V LV S_prev : ℝ) : ℝ :=
  max 0 (S_prev + LV - (-α_eff * V + β) + κ)

/-- Definitional expansion of `cusumStep`. -/
theorem cusumStep_def (α_eff β κ V LV S_prev : ℝ) :
    cusumStep α_eff β κ V LV S_prev = max 0 (S_prev + LV - (-α_eff * V + β) + κ) := by rfl

/-- CUSUM process-control series `{S_n}_{n ≥ 0}` along monitoring epochs `τ_n`. -/
@[nolint defsWithUnderscore]
def cusumSeries (α_eff β κ S₀ : ℝ) (V LV : ℕ → ℝ) : ℕ → ℝ
  | 0 => S₀
  | n + 1 => cusumStep α_eff β κ (V (n + 1)) (LV (n + 1)) (cusumSeries α_eff β κ S₀ V LV n)

/-- Every CUSUM iterate is nonnegative whenever `0 ≤ S₀`. -/
theorem cusumSeries_nonneg {α_eff β κ S₀ : ℝ} (hS₀ : 0 ≤ S₀) (V LV : ℕ → ℝ) (n : ℕ) :
    0 ≤ cusumSeries α_eff β κ S₀ V LV n := by
  induction n with
  | zero => exact hS₀
  | succ n _ => simp [cusumSeries, cusumStep]

/-- When the Foster–Lyapunov bound `LV ≤ -α_eff V + β` holds at every epoch and `0 ≤ κ`, the CUSUM
statistic is bounded above by `S₀ + n * κ` (identically `0` when `S₀ = 0, κ = 0`). -/
theorem cusumSeries_le_of_foster {α_eff β κ S₀ : ℝ} (hS₀ : 0 ≤ S₀) (hκ : 0 ≤ κ)
    {V LV : ℕ → ℝ} (hfost : ∀ k : ℕ, LV k ≤ -α_eff * V k + β) (n : ℕ) :
    cusumSeries α_eff β κ S₀ V LV n ≤ S₀ + (n : ℝ) * κ := by
  induction n with
  | zero => simp [cusumSeries]
  | succ n ih =>
    rw [cusumSeries, cusumStep_def, max_le_iff]; refine ⟨by positivity, ?_⟩
    push_cast; linarith [hfost (n + 1)]

/-- When a persistent upward shift `LV k - (-α_eff V k + β) + κ ≥ δ` occurs across epochs, the
CUSUM statistic grows at least linearly (`S₀ + n * δ ≤ S_n`) and crosses any threshold `h_cusum`
when `δ > 0`. -/
theorem cusumSeries_ge_of_persistent_shift {α_eff β κ S₀ δ : ℝ}
    {V LV : ℕ → ℝ} (hshift : ∀ k : ℕ, 1 ≤ k → δ ≤ LV k - (-α_eff * V k + β) + κ) (n : ℕ) :
    S₀ + (n : ℝ) * δ ≤ cusumSeries α_eff β κ S₀ V LV n := by
  induction n with
  | zero => simp [cusumSeries]
  | succ n ih =>
    rw [cusumSeries, cusumStep_def]; refine le_trans ?_ (le_max_right 0 _)
    push_cast; linarith [hshift (n + 1) (by omega)]

/-- Finite-time CUSUM alarm crossing under a strictly positive persistent shift `δ > 0`. -/
theorem cusumSeries_alarm_of_persistent_shift {α_eff β κ S₀ δ : ℝ} (hδ : 0 < δ)
    {V LV : ℕ → ℝ} (hshift : ∀ k : ℕ, 1 ≤ k → δ ≤ LV k - (-α_eff * V k + β) + κ)
    (h_cusum : ℝ) :
    ∃ N : ℕ, h_cusum < cusumSeries α_eff β κ S₀ V LV N := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((h_cusum - S₀) / δ)
  refine ⟨N, ?_⟩
  have h1 : h_cusum - S₀ < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  linarith [cusumSeries_ge_of_persistent_shift (S₀ := S₀) hshift N]

/-! ### Section 5: Theoretical Baseline Verification for Studies C1–C3 (Section 8) -/

/-- Exact theoretical baseline parameters for **Study C1** (`K = 5, d = 4, α_self = 1 / 10,
σ₀ = 1 / 20`): noise floor `V^∞ = 1 / 8` (`0.025` per agent), `β_naive = 1 / 40` (`0.025`), exact
threshold `gammaStar = 2 / 5` (`0.40`), and effective decay rate `2 * (α_self - γ / 4) - ε₀`
strictly decreasing across `γ` and crossing zero at `γ = 0.40`. -/
theorem studyC1_theoretical_baseline :
    let α_self : ℝ := 1 / 10
    let σ₀ : ℝ := 1 / 20
    let A := completeAdjacency 5
    honestNoiseFloor 5 4 α_self σ₀ = 1 / 8 ∧
      honestNoiseFloor 5 4 α_self σ₀ / 5 = 1 / 40 ∧
      lyapunovDriftConstant 5 4 0 0 σ₀ 1 = 1 / 40 ∧
      gammaStar α_self A = 2 / 5 ∧
      (∀ ε₀ : ℝ, ∀ γ₁ γ₂ : ℝ, γ₁ < γ₂ →
        lyapunovEffectiveRate α_self γ₂ A ε₀ < lyapunovEffectiveRate α_self γ₁ A ε₀) ∧
      lyapunovEffectiveRate α_self (2 / 5) A 0 = 0 ∧
      0 < lyapunovEffectiveRate α_self (3 / 10) A 0 ∧
      lyapunovEffectiveRate α_self (1 / 2) A 0 < 0 := by
  intro α_self σ₀ A
  have hmin : minSymEigenvalue A = -1 / 4 := minSymEigenvalue_completeAdjacency_five
  have hmin_re : minReEigenvalue A = -1 / 4 := minReEigenvalue_completeAdjacency_five
  refine ⟨?_, ?_, ?_, ?_, fun ε₀ γ₁ γ₂ hlt ↦ ?_, ?_, ?_, ?_⟩
  · rw [honestNoiseFloor_def]; norm_num [α_self, σ₀]
  · rw [honestNoiseFloor_def]; norm_num [α_self, σ₀]
  · rw [lyapunovDriftConstant_def]; norm_num [σ₀]
  · rw [gammaStar_def, hmin_re]; norm_num [α_self]
  · rw [lyapunovEffectiveRate_def, lyapunovEffectiveRate_def, hmin]; linarith
  · rw [lyapunovEffectiveRate_def, hmin]; norm_num [α_self]
  · rw [lyapunovEffectiveRate_def, hmin]; norm_num [α_self]
  · rw [lyapunovEffectiveRate_def, hmin]; norm_num [α_self]

/-- Exact theoretical critical thresholds for **Study C2** (`K = 5, α_self = 1 / 10`):
Complete `(2 / 5, 2 / 5)`, Ring `(2 / (5 * (1 + √5)) ∈ (0.1236, 0.1237))`, and Star
`(1 / 10, 2 / 25)`. -/
theorem studyC2_critical_thresholds :
    let α_self : ℝ := 1 / 10
    gammaStar α_self (completeAdjacency 5) = 2 / 5 ∧
      gammaCert α_self (completeAdjacency 5) = 2 / 5 ∧
      gammaStar α_self (ringAdjacency 5) = 2 / (5 * (1 + Real.sqrt 5)) ∧
      gammaCert α_self (ringAdjacency 5) = gammaStar α_self (ringAdjacency 5) ∧
      gammaStar α_self (ringAdjacency 5) ∈ Set.Ioo (0.1236 : ℝ) (0.1237 : ℝ) ∧
      gammaStar α_self (starAdjacency 5) = 1 / 10 ∧
      gammaCert α_self (starAdjacency 5) = 2 / 25 := by
  intro α_self
  have hcomp_s : gammaStar α_self (completeAdjacency 5) = 2 / 5 := by
    rw [gammaStar_def, minReEigenvalue_completeAdjacency_five]; norm_num [α_self]
  have hcomp_c : gammaCert α_self (completeAdjacency 5) = 2 / 5 := by
    rwa [gammaCert_eq_gammaStar_of_normal (by decide) α_self
      (by rw [(isSymm_completeAdjacency 5).eq])]
  have hring_abs : |minReEigenvalue (ringAdjacency 5)| = (1 + Real.sqrt 5) / 4 := by
    rw [minReEigenvalue_ringAdjacency_five, show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring,
      Real.cos_pi_sub, abs_neg, Real.cos_pi_div_five, abs_of_pos (by positivity)]
  have hring_s : gammaStar α_self (ringAdjacency 5) = 2 / (5 * (1 + Real.sqrt 5)) := by
    rw [gammaStar_def, hring_abs]; dsimp [α_self]; field_simp [show (1 + Real.sqrt 5 : ℝ) ≠ 0 by
      positivity]; ring
  have hring_c : gammaCert α_self (ringAdjacency 5) = gammaStar α_self (ringAdjacency 5) :=
    gammaCert_eq_gammaStar_of_normal (by decide) α_self (by rw [(isSymm_ringAdjacency 5).eq])
  have hring_ioo : gammaStar α_self (ringAdjacency 5) ∈ Set.Ioo (0.1236 : ℝ) (0.1237 : ℝ) := by
    have hsqrt5_gt : (2.2360 : ℝ) < Real.sqrt 5 := by
      nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    have hsqrt5_lt : Real.sqrt 5 < (2.2361 : ℝ) := by
      nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    rw [hring_s]; constructor
    · rw [lt_div_iff₀ (by positivity)]; linarith
    · rw [div_lt_iff₀ (by positivity)]; linarith
  exact ⟨hcomp_s, hcomp_c, hring_s, hring_c, hring_ioo, gammaStar_starAdjacency_five,
    gammaCert_starAdjacency_five⟩

/-- Exact theoretical `β₀ = (1 / 2) * K * d * σ₀ ^ 2` and noise floor `V^∞ = β₀ / (2 * α_self)`
matching all eight parameter configurations of **Study C3** (Table 3, `α_self = 1 / 10`). -/
theorem studyC3_noise_floor_configs :
    let β₀ (K d : ℕ) (σ₀ : ℝ) : ℝ := (1 / 2 : ℝ) * (K : ℝ) * (d : ℝ) * σ₀ ^ 2
    let chk (K d : ℕ) (σ₀ b v : ℝ) : Prop :=
      β₀ K d σ₀ = b ∧ honestNoiseFloor K d (1 / 10) σ₀ = v
    chk 3 4 (0.05 : ℝ) (0.015 : ℝ) (0.075 : ℝ) ∧
      chk 5 4 (0.05 : ℝ) (0.025 : ℝ) (0.125 : ℝ) ∧
      chk 8 4 (0.05 : ℝ) (0.04 : ℝ) (0.2 : ℝ) ∧
      chk 5 4 (0.02 : ℝ) (0.004 : ℝ) (0.02 : ℝ) ∧
      chk 5 4 (0.1 : ℝ) (0.1 : ℝ) (0.5 : ℝ) ∧
      chk 5 4 (0.2 : ℝ) (0.4 : ℝ) (2 : ℝ) ∧
      chk 5 2 (0.05 : ℝ) (0.0125 : ℝ) (0.0625 : ℝ) ∧
      chk 5 8 (0.05 : ℝ) (0.05 : ℝ) (0.25 : ℝ) := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩,
      ⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩⟩ <;>
    · rw [honestNoiseFloor_def]; norm_num

end Papers.arxiv_2608_09087
