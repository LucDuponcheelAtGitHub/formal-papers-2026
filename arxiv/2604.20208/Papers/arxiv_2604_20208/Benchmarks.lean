module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Mazouz, Luca Laurenti, Morteza
   Lahijanian, "Stochastic Barrier Certificates in the Presence of Dynamic Obstacles",
   arXiv:2604.20208 (v2), https://arxiv.org/abs/2604.20208. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2604_20208.BarrierPrelim

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Benchmark Systems

Formalization of the Appendix (`CDC26/sections/Appendix.tex`) of Mazouz, Laurenti, and Lahijanian,
*"Stochastic Barrier Certificates in the Presence of Dynamic Obstacles"* (`arXiv:2604.20208v2`):
centered multivariate Gaussian disturbance measures on `ℝ^d`, all five Appendix benchmark systems
(1D/2D unstable systems, Van der Pol oscillator, Lotka-Volterra, Dubin's car, planar quadrotor),
their dynamic obstacles, and a quadratic SBF certification on `unstable1DSystem`.
-/

public section

namespace Papers.arxiv_2604_20208

open Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

/-! ### Canonical multivariate Gaussian disturbance carrier -/

/-- Centered multivariate Gaussian probability measure on `ℝ^d` (`Fin d → ℝ`) with covariance
matrix `S`, induced from `ProbabilityTheory.multivariateGaussian 0 S`. -/
noncomputable def gaussianNoiseMeasure {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    Measure (Fin d → ℝ) :=
  (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S).map
    (EuclideanSpace.equiv (Fin d) ℝ)

/-- Every `gaussianNoiseMeasure S` is a probability measure. -/
scoped instance instIsProbabilityMeasureGaussianNoise {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (gaussianNoiseMeasure S) := by
  unfold gaussianNoiseMeasure
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Helper: coordinate projection on `EuclideanSpace ℝ (Fin d)` lies in `L²` under any
centered multivariate Gaussian measure. -/
private lemma memLp_proj_multivariateGaussian {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    MemLp (EuclideanSpace.proj (𝕜 := ℝ) i) 2
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S) := by
  refine (IsGaussian.memLp_two_id.norm.const_mul ‖EuclideanSpace.proj (𝕜 := ℝ) i‖).mono'
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).le_opNorm x

/-- Each coordinate projection `u ↦ u i` is integrable under `gaussianNoiseMeasure S`. -/
theorem integrable_coord_gaussianNoiseMeasure {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    Integrable (fun u : Fin d → ℝ ↦ u i) (gaussianNoiseMeasure S) := by
  unfold gaussianNoiseMeasure
  refine (integrable_map_measure (measurable_pi_apply i).aestronglyMeasurable
    (by fun_prop)).mpr ?_
  have hproj : ((fun u : Fin d → ℝ ↦ u i) ∘ EuclideanSpace.equiv (Fin d) ℝ) =
      EuclideanSpace.proj (𝕜 := ℝ) i := rfl
  rw [hproj]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp IsGaussian.integrable_fun_id

/-- Each squared coordinate `u ↦ (u i) ^ 2` is integrable under `gaussianNoiseMeasure S`. -/
theorem integrable_coord_sq_gaussianNoiseMeasure {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) :
    Integrable (fun u : Fin d → ℝ ↦ (u i) ^ 2) (gaussianNoiseMeasure S) := by
  unfold gaussianNoiseMeasure
  refine (integrable_map_measure ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable
    (by fun_prop)).mpr ?_
  simpa [Function.comp_def] using (memLp_proj_multivariateGaussian S i).integrable_sq

/-- Every coordinate of `gaussianNoiseMeasure S` has zero mean. -/
theorem integral_coord_gaussianNoiseMeasure {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    ∫ u : Fin d → ℝ, u i ∂(gaussianNoiseMeasure S) = 0 := by
  unfold gaussianNoiseMeasure
  rw [integral_map (φ := EuclideanSpace.equiv (Fin d) ℝ) (f := fun u : Fin d → ℝ ↦ u i)
    (by fun_prop) (measurable_pi_apply i).aestronglyMeasurable]
  have hproj : (fun x : EuclideanSpace ℝ (Fin d) ↦ (EuclideanSpace.equiv (Fin d) ℝ x) i) =
      EuclideanSpace.proj (𝕜 := ℝ) i := rfl
  rw [hproj, ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
    ProbabilityTheory.integral_id_multivariateGaussian, map_zero]

/-- For positive semidefinite `S`, the second moment of coordinate `i` under
`gaussianNoiseMeasure S` equals `S i i`. -/
theorem integral_coord_sq_gaussianNoiseMeasure {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (i : Fin d) :
    ∫ u : Fin d → ℝ, (u i) ^ 2 ∂(gaussianNoiseMeasure S) = S i i := by
  unfold gaussianNoiseMeasure
  rw [integral_map (φ := EuclideanSpace.equiv (Fin d) ℝ) (f := fun u : Fin d → ℝ ↦ (u i) ^ 2)
    (by fun_prop) ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable]
  let μ := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S
  have hmem : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2 μ :=
    memLp_proj_multivariateGaussian S i
  have hmean : ∫ x : EuclideanSpace ℝ (Fin d), x i ∂μ = 0 := by
    have hproj : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) =
        EuclideanSpace.proj (𝕜 := ℝ) i := rfl
    rw [hproj, ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
      ProbabilityTheory.integral_id_multivariateGaussian, map_zero]
  have hvar := ProbabilityTheory.variance_eval_multivariateGaussian (μ := 0) hS i
  rw [variance_eq_integral hmem.aemeasurable] at hvar
  simpa [μ, hmean] using hvar

/-! ### Private Lipschitz and polynomial continuity helpers -/

/-- Helper: scalar multiplication `x ↦ c * x` with `0 ≤ c` is Lipschitz on `ℝ^d`. -/
private lemma lipschitzWith_smul_pi {d : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ∃ K : NNReal, LipschitzWith K (fun x : Fin d → ℝ ↦ fun i ↦ c * x i) := by
  let K : ℝ≥0 := ⟨c, hc⟩
  refine ⟨K, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
  rw [dist_pi_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)]
  intro i
  simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hc, K]
  exact mul_le_mul_of_nonneg_left (dist_le_pi_dist a b i) hc

/-- Helper: affine-noise linear map `(x, w) ↦ c * x + w` with `0 ≤ c` is Lipschitz. -/
private lemma lipschitzWith_smul_add_pi {d : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ∃ K : NNReal,
      LipschitzWith K (fun xw : (Fin d → ℝ) × (Fin d → ℝ) ↦ fun i ↦ c * xw.1 i + xw.2 i) := by
  let K : ℝ≥0 := ⟨c + 1, by linarith⟩
  refine ⟨K, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
  rw [dist_pi_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)]
  intro i
  rw [Real.dist_eq]
  have htri : |c * a.1 i + a.2 i - (c * b.1 i + b.2 i)| ≤
      c * |a.1 i - b.1 i| + |a.2 i - b.2 i| := by
    have hrew : c * a.1 i + a.2 i - (c * b.1 i + b.2 i) =
        c * (a.1 i - b.1 i) + (a.2 i - b.2 i) := by ring
    rw [hrew]
    calc |c * (a.1 i - b.1 i) + (a.2 i - b.2 i)|
        ≤ |c * (a.1 i - b.1 i)| + |a.2 i - b.2 i| := abs_add_le _ _
      _ = |c| * |a.1 i - b.1 i| + |a.2 i - b.2 i| := by rw [abs_mul]
      _ = c * |a.1 i - b.1 i| + |a.2 i - b.2 i| := by rw [abs_of_nonneg hc]
  have h1 : |a.1 i - b.1 i| ≤ dist a b :=
    (dist_le_pi_dist a.1 b.1 i).trans (le_max_left (dist a.1 b.1) (dist a.2 b.2))
  have h2 : |a.2 i - b.2 i| ≤ dist a b :=
    (dist_le_pi_dist a.2 b.2 i).trans (le_max_right (dist a.1 b.1) (dist a.2 b.2))
  have hK : ((K : ℝ)) * dist a b = (c + 1) * dist a b := rfl
  rw [hK]; nlinarith

/-- Helper: matrix multiplication `o ↦ M *ᵥ o` is Lipschitz on `ℝ^p`. -/
private lemma lipschitzWith_mulVec {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    ∃ K : NNReal, LipschitzWith K (fun o : Fin p → ℝ ↦ M.mulVec o) := by
  let f : Fin p → ℝ≥0 := fun i ↦ ∑ j : Fin p, ‖M i j‖₊
  let K : ℝ≥0 := Finset.univ.sup f
  refine ⟨K, LipschitzWith.of_dist_le_mul fun o₁ o₂ ↦ ?_⟩
  rw [dist_pi_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)]
  intro i
  rw [Real.dist_eq]
  have hdiff : (M.mulVec o₁) i - (M.mulVec o₂) i = ∑ j : Fin p, M i j * (o₁ j - o₂ j) := by
    simp [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, mul_sub]
  have hsum_le : (f i : ℝ) ≤ (K : ℝ) :=
    NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ i))
  simp only [f, NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] at hsum_le
  rw [hdiff]
  calc
    |∑ j : Fin p, M i j * (o₁ j - o₂ j)|
        ≤ ∑ j : Fin p, |M i j| * |o₁ j - o₂ j| := by
        simpa [abs_mul] using
          Finset.abs_sum_le_sum_abs (fun j ↦ M i j * (o₁ j - o₂ j)) Finset.univ
    _ ≤ (∑ j : Fin p, |M i j|) * dist o₁ o₂ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (dist_le_pi_dist o₁ o₂ j) (abs_nonneg _)
    _ ≤ (K : ℝ) * dist o₁ o₂ := mul_le_mul_of_nonneg_right hsum_le dist_nonneg

/-- Helper: evaluation of a multivariate polynomial on `ℝ^m` is continuous. -/
private lemma continuous_mvPolynomial_eval {m : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    Continuous (fun z : Fin m → ℝ ↦ MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa only [MvPolynomial.eval_C] using (continuous_const : Continuous fun _ : Fin m → ℝ ↦ c)
  | add p q ihp ihq =>
    have hadd : (fun z : Fin m → ℝ ↦ MvPolynomial.eval z (p + q)) =
        fun z ↦ MvPolynomial.eval z p + MvPolynomial.eval z q := by
      ext z; exact map_add (MvPolynomial.eval z) p q
    rw [hadd]; exact ihp.add ihq
  | mul_X p i ihp =>
    have hmul : (fun z : Fin m → ℝ ↦ MvPolynomial.eval z (p * MvPolynomial.X i)) =
        fun z ↦ MvPolynomial.eval z p * z i := by
      ext z; simp [map_mul, MvPolynomial.eval_X]
    rw [hmul]; exact ihp.mul (continuous_apply i)

/-- Helper: any polynomial map `F : (Fin n → ℝ) × (Fin w → ℝ) → (Fin n → ℝ)` in the sense of
`IsPolynomialMap` on `Fin (n + w) → ℝ` is continuous. -/
private lemma continuous_of_isPolynomialMap_prod {n w : ℕ}
    {F : (Fin n → ℝ) × (Fin w → ℝ) → (Fin n → ℝ)}
    (hF : IsPolynomialMap (fun z : Fin (n + w) → ℝ ↦
      F (fun i ↦ z (Fin.castAdd w i), fun j ↦ z (Fin.natAdd n j)))) :
    Continuous F := by
  rw [isPolynomialMap_iff] at hF
  obtain ⟨P, hP⟩ := hF
  let join : (Fin n → ℝ) × (Fin w → ℝ) → (Fin (n + w) → ℝ) :=
    fun xw k ↦ Fin.addCases xw.1 xw.2 k
  have hjoin : Continuous join := by
    refine continuous_pi fun k ↦ ?_
    cases k using Fin.addCases with
    | left i =>
      have heq : (fun a : (Fin n → ℝ) × (Fin w → ℝ) ↦ join a (Fin.castAdd w i)) =
          fun a ↦ a.1 i := by ext a; simp [join]
      rw [heq]; exact (continuous_apply i).comp continuous_fst
    | right j =>
      have heq : (fun a : (Fin n → ℝ) × (Fin w → ℝ) ↦ join a (Fin.natAdd n j)) =
          fun a ↦ a.2 j := by ext a; simp [join]
      rw [heq]; exact (continuous_apply j).comp continuous_snd
  have hdecomp : F = fun xw i ↦ MvPolynomial.eval (join xw) (P i) := by
    ext xw i
    have h1 : (fun i' ↦ join xw (Fin.castAdd w i')) = xw.1 := by ext i'; simp [join]
    have h2 : (fun j' ↦ join xw (Fin.natAdd n j')) = xw.2 := by ext j'; simp [join]
    simpa [h1, h2] using hP (join xw) i
  rw [hdecomp]
  exact continuous_pi fun i ↦ (continuous_mvPolynomial_eval (P i)).comp hjoin

/-! ### Appendix A: Unstable Systems (1D and 2D) (`Appendix.tex:5-24`) -/

/-- 1D unstable linear stochastic system `x_{k+1} = (21/20) x_k + w_k`, `w_k ~ N(0, 1/100)`. -/
noncomputable def unstable1DSystem : StochasticSystem 1 1 where
  f := fun xw i ↦ (21 / 20 : ℝ) * xw.1 i + xw.2 i
  hf_lipschitz := lipschitzWith_smul_add_pi (by norm_num)
  p_w := gaussianNoiseMeasure (Matrix.diagonal ![1 / 100])
  hp_w := inferInstance

/-- Safe set `X_s = [-1, 1]` for the 1D unstable system (`Appendix.tex:11`). -/
def unstable1DSafeSet : Set (Fin 1 → ℝ) := {x | -1 ≤ x 0 ∧ x 0 ≤ 1}

/-- Initial set `X₀ = [-1/10, 1/10]` for the 1D unstable system (`Appendix.tex:11`). -/
def unstable1DInitSet : Set (Fin 1 → ℝ) := {x | -(1 / 10 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 10}

/-- Dynamic obstacle `o_{k+1} = (51/50) o_k` on `[o_k - 1/5, o_k + 1/5]` (`Appendix.tex:23`). -/
noncomputable def unstable1DObstacle : DynamicObstacle 1 1 where
  g := fun o i ↦ (51 / 50 : ℝ) * o i
  hg_lipschitz := lipschitzWith_smul_pi (by norm_num)
  region := fun o ↦ {x : Fin 1 → ℝ | |x 0 - o 0| ≤ 1 / 5}
  hregion_compact := by
    intro o
    have heq : {x : Fin 1 → ℝ | |x 0 - o 0| ≤ 1 / 5} = Metric.closedBall o (1 / 5) := by
      ext x
      simp only [Metric.mem_closedBall, dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 5),
        Fin.forall_fin_one, Real.dist_eq, Set.mem_ofPred_eq]
    rw [heq]; exact isCompact_closedBall o (1 / 5)

/-- Initial obstacle center `o₀ = 4/5` for the 1D unstable system (`Appendix.tex:23`). -/
noncomputable def unstable1DObstacleInit : Fin 1 → ℝ := fun _ ↦ 4 / 5

/-- 2D unstable linear stochastic system `x_{k+1} = (21/20) x_k + w_k` (`Appendix.tex:13-18`). -/
noncomputable def unstable2DSystem : StochasticSystem 2 2 where
  f := fun xw i ↦ (21 / 20 : ℝ) * xw.1 i + xw.2 i
  hf_lipschitz := lipschitzWith_smul_add_pi (by norm_num)
  p_w := gaussianNoiseMeasure (Matrix.diagonal ![1 / 100, 1 / 100])
  hp_w := inferInstance

/-- Safe set `X_s = [-1, 1/2]^2` for the 2D unstable system (`Appendix.tex:18`). -/
def unstable2DSafeSet : Set (Fin 2 → ℝ) := {x | ∀ i, -1 ≤ x i ∧ x i ≤ 1 / 2}

/-- Initial set `X₀ = [-1/20, 1/20]^2` for the 2D unstable system (`Appendix.tex:18`). -/
def unstable2DInitSet : Set (Fin 2 → ℝ) := {x | ∀ i, -(1 / 20 : ℝ) ≤ x i ∧ x i ≤ 1 / 20}

/-! ### Appendix B: Van der Pol Oscillator (`Appendix.tex:26-44`) -/

/-- Discrete-time Van der Pol oscillator dynamics (`λ = 1/10`, `Appendix.tex:31-35`). -/
noncomputable def oscillatorDynamics (xw : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Fin 2 → ℝ :=
  ![xw.1 0 + (1 / 10 : ℝ) * xw.1 1 + xw.2 0,
    xw.1 1 + (1 / 10 : ℝ) * (-xw.1 0 + (1 - (xw.1 0) ^ 2) * xw.1 1) + xw.2 1]

/-- Gaussian disturbance `w_k ~ N(0, diag(1/2500, 1/2500))` (`Appendix.tex:35`). -/
noncomputable def oscillatorNoise : Measure (Fin 2 → ℝ) :=
  gaussianNoiseMeasure (Matrix.diagonal ![1 / 2500, 1 / 2500])

/-- Safe set `X_s = [-7, 7]^2` for the Van der Pol oscillator (`Appendix.tex:38`). -/
def oscillatorSafeSet : Set (Fin 2 → ℝ) := {x | ∀ i, -7 ≤ x i ∧ x i ≤ 7}

/-- Initial set `X₀ = [-5, 5]^2` for the Van der Pol oscillator (`Appendix.tex:38`). -/
def oscillatorInitSet : Set (Fin 2 → ℝ) := {x | ∀ i, -5 ≤ x i ∧ x i ≤ 5}

/-- `oscillatorDynamics` is a polynomial map (`Appendix.tex:27-33`). -/
theorem oscillatorDynamics_isPolynomial :
    IsPolynomialMap (fun z : Fin (2 + 2) → ℝ ↦
      oscillatorDynamics (fun i ↦ z (Fin.castAdd 2 i), fun j ↦ z (Fin.natAdd 2 j))) := by
  rw [isPolynomialMap_iff]
  refine ⟨![MvPolynomial.X 0 + MvPolynomial.C (1 / 10) * MvPolynomial.X 1 + MvPolynomial.X 2,
    MvPolynomial.X 1 + MvPolynomial.C (1 / 10) *
      (-MvPolynomial.X 0 + (1 - MvPolynomial.X 0 ^ 2) * MvPolynomial.X 1) +
      MvPolynomial.X 3], fun z i ↦ ?_⟩
  fin_cases i <;> simp [oscillatorDynamics]

/-- `oscillatorDynamics` is continuous on `ℝ^2 × ℝ^2`. -/
theorem oscillatorDynamics_continuous : Continuous oscillatorDynamics :=
  continuous_of_isPolynomialMap_prod oscillatorDynamics_isPolynomial

/-- Dynamic disk obstacle of radius `1/2` under `o_{k+1} = A o_k` (`Appendix.tex:42-43`). -/
noncomputable def oscillatorObstacle : DynamicObstacle 2 2 where
  g := (!![(17 / 20 : ℝ), -(3 / 20 : ℝ); (1 / 50 : ℝ), 1]).mulVec
  hg_lipschitz := lipschitzWith_mulVec _
  region := fun o ↦ {x : Fin 2 → ℝ | (x 0 - o 0) ^ 2 + (x 1 - o 1) ^ 2 ≤ 1 / 4}
  hregion_compact := by
    intro o
    have hclosed : IsClosed {x : Fin 2 → ℝ | (x 0 - o 0) ^ 2 + (x 1 - o 1) ^ 2 ≤ 1 / 4} :=
      isClosed_le (((continuous_apply 0).sub continuous_const).pow 2 |>.add
        (((continuous_apply 1).sub continuous_const).pow 2)) continuous_const
    have hsub : {x : Fin 2 → ℝ | (x 0 - o 0) ^ 2 + (x 1 - o 1) ^ 2 ≤ 1 / 4} ⊆
        Metric.closedBall o (1 / 2) := by
      intro x (hx : (x 0 - o 0) ^ 2 + (x 1 - o 1) ^ 2 ≤ 1 / 4)
      have h0 : |x 0 - o 0| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 0 - o 0), sq_nonneg (x 1 - o 1)]
      have h1 : |x 1 - o 1| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 0 - o 0), sq_nonneg (x 1 - o 1)]
      rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      intro i; rw [Real.dist_eq]; fin_cases i <;> assumption
    exact IsCompact.of_isClosed_subset (isCompact_closedBall o (1 / 2)) hclosed hsub

/-- Initial configuration `o₀^1 = (-6, -6)` of the first oscillator obstacle (`Appendix.tex:42`). -/
def oscillatorObstacle1Init : Fin 2 → ℝ := ![-6, -6]

/-- Initial configuration `o₀^2 = (6, 6)` of the second oscillator obstacle (`Appendix.tex:43`). -/
def oscillatorObstacle2Init : Fin 2 → ℝ := ![6, 6]

/-! ### Appendix C: Lotka-Volterra (`Appendix.tex:46-55`) -/

/-- Discrete-time Lotka-Volterra predator-prey dynamics (`T = 1/10`, `θ = 11/10`, `φ = 2/5`,
`ψ = 2/5`, `δ = 1/10`, `Appendix.tex:50-53`). -/
noncomputable def lotkaVolterraDynamics (xw : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Fin 2 → ℝ :=
  ![xw.1 0 + (1 / 10 : ℝ) *
      ((11 / 10 : ℝ) * xw.1 0 * (1 - xw.1 0) - (2 / 5 : ℝ) * xw.1 0 * xw.1 1) + xw.2 0,
    xw.1 1 - (1 / 10 : ℝ) *
      ((2 / 5 : ℝ) * xw.1 1 - (1 / 10 : ℝ) * xw.1 0 * xw.1 1) + xw.2 1]

/-- Gaussian disturbance `w_k ~ N(0, diag(1/100, 1/200))` for Lotka-Volterra (`Appendix.tex:53`). -/
noncomputable def lotkaVolterraNoise : Measure (Fin 2 → ℝ) :=
  gaussianNoiseMeasure (Matrix.diagonal ![1 / 100, 1 / 200])

/-- Safe set `X_s = [0, 10] × [0, 5]` for Lotka-Volterra (`Appendix.tex:55`). -/
def lotkaVolterraSafeSet : Set (Fin 2 → ℝ) := {x | (0 ≤ x 0 ∧ x 0 ≤ 10) ∧ (0 ≤ x 1 ∧ x 1 ≤ 5)}
/-- Initial set `X₀ = [6, 7] × [2, 3]` for Lotka-Volterra (`Appendix.tex:55`). -/
def lotkaVolterraInitSet : Set (Fin 2 → ℝ) := {x | (6 ≤ x 0 ∧ x 0 ≤ 7) ∧ (2 ≤ x 1 ∧ x 1 ≤ 3)}

/-- `lotkaVolterraDynamics` is a polynomial map (`Appendix.tex:50-52`). -/
theorem lotkaVolterraDynamics_isPolynomial :
    IsPolynomialMap (fun z : Fin (2 + 2) → ℝ ↦
      lotkaVolterraDynamics (fun i ↦ z (Fin.castAdd 2 i), fun j ↦ z (Fin.natAdd 2 j))) := by
  rw [isPolynomialMap_iff]
  refine ⟨![MvPolynomial.X 0 + MvPolynomial.C (1 / 10) *
      (MvPolynomial.C (11 / 10) * MvPolynomial.X 0 * (1 - MvPolynomial.X 0) -
        MvPolynomial.C (2 / 5) * MvPolynomial.X 0 * MvPolynomial.X 1) + MvPolynomial.X 2,
    MvPolynomial.X 1 - MvPolynomial.C (1 / 10) *
      (MvPolynomial.C (2 / 5) * MvPolynomial.X 1 -
        MvPolynomial.C (1 / 10) * MvPolynomial.X 0 * MvPolynomial.X 1) + MvPolynomial.X 3],
    fun z i ↦ ?_⟩
  fin_cases i <;> simp [lotkaVolterraDynamics]

/-- `lotkaVolterraDynamics` is continuous on `ℝ^2 × ℝ^2`. -/
theorem lotkaVolterraDynamics_continuous : Continuous lotkaVolterraDynamics :=
  continuous_of_isPolynomialMap_prod lotkaVolterraDynamics_isPolynomial

/-! ### Appendix D: Dubin's Car (`Appendix.tex:58-68`) -/

/-- Discrete-time Dubin's car polynomial Taylor dynamics (`T = 1/20`, `ω = 4/5`). -/
noncomputable def dubinsCarDynamics (xw : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : Fin 4 → ℝ :=
  ![xw.1 0 + (1 / 20 : ℝ) * xw.1 3 * (1 - (1 / 2 : ℝ) * (xw.1 2) ^ 2) + xw.2 0,
    xw.1 1 + (1 / 20 : ℝ) * xw.1 3 * (xw.1 2 - (1 / 6 : ℝ) * (xw.1 2) ^ 3) + xw.2 1,
    xw.1 2 + (1 / 20 : ℝ) * (4 / 5 : ℝ) + xw.2 2,
    xw.1 3 + xw.2 3]

/-- Gaussian disturbance `w_k ~ N(0, diag(1/20, 1/20, 1/50, 1/50))` (`Appendix.tex:66`). -/
noncomputable def dubinsCarNoise : Measure (Fin 4 → ℝ) :=
  gaussianNoiseMeasure (Matrix.diagonal ![1 / 20, 1 / 20, 1 / 50, 1 / 50])

/-- Safe set `X_s = [-5, 5] × [-5, 5] × [-3/2, 3/2] × [0, 3]` (`Appendix.tex:68`). -/
def dubinsCarSafeSet : Set (Fin 4 → ℝ) :=
  {x | (-5 ≤ x 0 ∧ x 0 ≤ 5) ∧ (-5 ≤ x 1 ∧ x 1 ≤ 5) ∧
    (-(3 / 2 : ℝ) ≤ x 2 ∧ x 2 ≤ 3 / 2) ∧ (0 ≤ x 3 ∧ x 3 ≤ 3)}
/-- Initial set `X₀ = [-1/2, 1/2] × [-1/2, 1/2] × [-1/5, 1/5] × [1/2, 1]` (`Appendix.tex:68`). -/
def dubinsCarInitSet : Set (Fin 4 → ℝ) :=
  {x | (-(1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 2) ∧ (-(1 / 2 : ℝ) ≤ x 1 ∧ x 1 ≤ 1 / 2) ∧
    (-(1 / 5 : ℝ) ≤ x 2 ∧ x 2 ≤ 1 / 5) ∧ (1 / 2 ≤ x 3 ∧ x 3 ≤ 1)}

/-- `dubinsCarDynamics` is a polynomial map (`Appendix.tex:59-65`). -/
theorem dubinsCarDynamics_isPolynomial :
    IsPolynomialMap (fun z : Fin (4 + 4) → ℝ ↦
      dubinsCarDynamics (fun i ↦ z (Fin.castAdd 4 i), fun j ↦ z (Fin.natAdd 4 j))) := by
  rw [isPolynomialMap_iff]
  refine ⟨![MvPolynomial.X 0 + MvPolynomial.C (1 / 20) * MvPolynomial.X 3 *
      (1 - MvPolynomial.C (1 / 2) * MvPolynomial.X 2 ^ 2) + MvPolynomial.X 4,
    MvPolynomial.X 1 + MvPolynomial.C (1 / 20) * MvPolynomial.X 3 *
      (MvPolynomial.X 2 - MvPolynomial.C (1 / 6) * MvPolynomial.X 2 ^ 3) + MvPolynomial.X 5,
    MvPolynomial.X 2 + MvPolynomial.C ((1 / 20 : ℝ) * (4 / 5)) + MvPolynomial.X 6,
    MvPolynomial.X 3 + MvPolynomial.X 7], fun z i ↦ ?_⟩
  fin_cases i <;> simp [dubinsCarDynamics]

/-- `dubinsCarDynamics` is continuous on `ℝ^4 × ℝ^4`. -/
theorem dubinsCarDynamics_continuous : Continuous dubinsCarDynamics :=
  continuous_of_isPolynomialMap_prod dubinsCarDynamics_isPolynomial

/-! ### Appendix E: Planar Quadrotor (`Appendix.tex:72-93`) -/

/-- Discrete-time planar quadrotor polynomial dynamics parameterized by `T, k_T, g, k_τ`
(`Appendix.tex:76-80`). -/
noncomputable def quadrotorDynamics (T k_T g k_τ : ℝ) (xw : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    Fin 4 → ℝ :=
  ![xw.1 0 + T * xw.1 1 + xw.2 0,
    xw.1 1 + T * (k_T * (xw.1 2 - (1 / 6 : ℝ) * (xw.1 2) ^ 3) - g) + xw.2 1,
    xw.1 2 + T * xw.1 3 + xw.2 2,
    xw.1 3 + T * (k_τ * xw.1 2 + (1 / 2 : ℝ) * (xw.1 2) ^ 3) + xw.2 3]

/-- Gaussian disturbance `w_k ~ N(0, diag(1/20, 1/10, 1/50, 1/20))` (`Appendix.tex:81`). -/
noncomputable def quadrotorNoise : Measure (Fin 4 → ℝ) :=
  gaussianNoiseMeasure (Matrix.diagonal ![1 / 20, 1 / 10, 1 / 50, 1 / 20])

/-- Safe set `X_s = [-5, 5] × [-5, 5] × [-3/2, 3/2] × [-5, 5]` (`Appendix.tex:84`). -/
def quadrotorSafeSet : Set (Fin 4 → ℝ) :=
  {x | (-5 ≤ x 0 ∧ x 0 ≤ 5) ∧ (-5 ≤ x 1 ∧ x 1 ≤ 5) ∧
    (-(3 / 2 : ℝ) ≤ x 2 ∧ x 2 ≤ 3 / 2) ∧ (-5 ≤ x 3 ∧ x 3 ≤ 5)}
/-- Initial set `X₀ = [-1/2, 1/2] × [-1/2, 1/2] × [-1/5, 1/5] × [-1/2, 1/2]` (`Appendix.tex:87`). -/
def quadrotorInitSet : Set (Fin 4 → ℝ) :=
  {x | (-(1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 2) ∧ (-(1 / 2 : ℝ) ≤ x 1 ∧ x 1 ≤ 1 / 2) ∧
    (-(1 / 5 : ℝ) ≤ x 2 ∧ x 2 ≤ 1 / 5) ∧ (-(1 / 2 : ℝ) ≤ x 3 ∧ x 3 ≤ 1 / 2)}

/-- `quadrotorDynamics T k_T g k_τ` is a polynomial map (`Appendix.tex:74-80`). -/
theorem quadrotorDynamics_isPolynomial (T k_T g k_τ : ℝ) :
    IsPolynomialMap (fun z : Fin (4 + 4) → ℝ ↦
      quadrotorDynamics T k_T g k_τ
        (fun i ↦ z (Fin.castAdd 4 i), fun j ↦ z (Fin.natAdd 4 j))) := by
  rw [isPolynomialMap_iff]
  refine ⟨![MvPolynomial.X 0 + MvPolynomial.C T * MvPolynomial.X 1 + MvPolynomial.X 4,
    MvPolynomial.X 1 + MvPolynomial.C T *
      (MvPolynomial.C k_T * (MvPolynomial.X 2 - MvPolynomial.C (1 / 6) * MvPolynomial.X 2 ^ 3) -
        MvPolynomial.C g) + MvPolynomial.X 5,
    MvPolynomial.X 2 + MvPolynomial.C T * MvPolynomial.X 3 + MvPolynomial.X 6,
    MvPolynomial.X 3 + MvPolynomial.C T *
      (MvPolynomial.C k_τ * MvPolynomial.X 2 + MvPolynomial.C (1 / 2) * MvPolynomial.X 2 ^ 3) +
      MvPolynomial.X 7], fun z i ↦ ?_⟩
  fin_cases i <;> simp [quadrotorDynamics]

/-- `quadrotorDynamics T k_T g k_τ` is continuous on `ℝ^4 × ℝ^4`. -/
theorem quadrotorDynamics_continuous (T k_T g k_τ : ℝ) :
    Continuous (quadrotorDynamics T k_T g k_τ) :=
  continuous_of_isPolynomialMap_prod (quadrotorDynamics_isPolynomial T k_T g k_τ)

/-- Dynamic disk obstacle of radius `1/2` in `(p_x, v_x)` evolving under
`o_{k+1} = [[1, 1/20], [0, 1]] o_k`, intersected with `|θ| ≤ 3/2 ∧ |ω| ≤ 5` so every `region o`
is compact in `ℝ^4` while agreeing identically with disk collision on `quadrotorSafeSet`. -/
noncomputable def quadrotorObstacle : DynamicObstacle 4 2 where
  g := (!![(1 : ℝ), (1 / 20 : ℝ); 0, 1]).mulVec
  hg_lipschitz := lipschitzWith_mulVec _
  region := fun o ↦ {x : Fin 4 → ℝ |
    (x 0 - o 0) ^ 2 + (x 1 - o 1) ^ 2 ≤ 1 / 4 ∧ |x 2| ≤ 3 / 2 ∧ |x 3| ≤ 5}
  hregion_compact := by
    intro o
    have hclosed : IsClosed {x : Fin 4 → ℝ |
        (x 0 - o 0) ^ 2 + (x 1 - o 1) ^ 2 ≤ 1 / 4 ∧ |x 2| ≤ 3 / 2 ∧ |x 3| ≤ 5} :=
      (isClosed_le (((continuous_apply 0).sub continuous_const).pow 2 |>.add
        (((continuous_apply 1).sub continuous_const).pow 2)) continuous_const).inter
        ((isClosed_le (continuous_abs.comp (continuous_apply 2)) continuous_const).inter
          (isClosed_le (continuous_abs.comp (continuous_apply 3)) continuous_const))
    let center : Fin 4 → ℝ := ![o 0, o 1, 0, 0]
    have hsub : {x : Fin 4 → ℝ |
        (x 0 - o 0) ^ 2 + (x 1 - o 1) ^ 2 ≤ 1 / 4 ∧ |x 2| ≤ 3 / 2 ∧ |x 3| ≤ 5} ⊆
        Metric.closedBall center 5 := by
      intro x ⟨hball, hθ, hω⟩
      have h0 : |x 0 - center 0| ≤ 5 := by
        change |x 0 - o 0| ≤ 5; rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (x 0 - o 0), sq_nonneg (x 1 - o 1)]
      have h1 : |x 1 - center 1| ≤ 5 := by
        change |x 1 - o 1| ≤ 5; rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (x 0 - o 0), sq_nonneg (x 1 - o 1)]
      have h2 : |x 2 - center 2| ≤ 5 := by change |x 2 - 0| ≤ 5; rw [sub_zero]; linarith
      have h3 : |x 3 - center 3| ≤ 5 := by change |x 3 - 0| ≤ 5; rw [sub_zero]; exact hω
      rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 5)]
      intro i; rw [Real.dist_eq]; fin_cases i <;> assumption
    exact IsCompact.of_isClosed_subset (isCompact_closedBall center 5) hclosed hsub

/-- Initial configuration `o₀^1 = (3, -1)` of the planar quadrotor obstacle (`Appendix.tex:92`). -/
def quadrotorObstacleInit : Fin 2 → ℝ := ![3, -1]

/-! ### Concrete Non-Vacuous Gaussian SBF Certification on `unstable1DSystem` -/

/-- `B(x) = x₀²` is a valid time-invariant SBF for `unstable1DSystem` on `[-1, 1]` and
`[-1/10, 1/10]` with parameters `α = 1/100` and `β = 9/80`. -/
theorem unstable1D_quadratic_sbf :
    IsTimeInvariantSBF unstable1DSystem unstable1DSafeSet unstable1DInitSet
      (fun x ↦ (x 0) ^ 2) (1 / 100) (9 / 80) where
  hα := by norm_num
  hβ := by norm_num
  hB_meas := (measurable_pi_apply 0).pow_const 2
  hnonneg := fun x ↦ sq_nonneg (x 0)
  hunsafe := by
    intro x hx
    simp only [unstable1DSafeSet, Set.mem_ofPred_eq, not_and_or, not_le] at hx
    rcases hx with hlt | hgt <;> nlinarith
  hinit := by
    intro x hx
    simp only [unstable1DInitSet, Set.mem_ofPred_eq] at hx
    nlinarith
  hdrift := by
    intro x hx
    simp only [unstable1DSafeSet, Set.mem_ofPred_eq] at hx
    let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1 / 100]
    have hpw : unstable1DSystem.p_w = gaussianNoiseMeasure S := rfl
    have hf0 : ∀ u : Fin 1 → ℝ, unstable1DSystem.f (x, u) 0 = (21 / 20 : ℝ) * x 0 + u 0 :=
      fun _ ↦ rfl
    have hS : S.PosSemidef := by
      refine Matrix.PosSemidef.diagonal fun i ↦ ?_; fin_cases i; norm_num
    have hint0 : Integrable (fun u : Fin 1 → ℝ ↦ u 0) (gaussianNoiseMeasure S) :=
      integrable_coord_gaussianNoiseMeasure S 0
    have hint2 : Integrable (fun u : Fin 1 → ℝ ↦ (u 0) ^ 2) (gaussianNoiseMeasure S) :=
      integrable_coord_sq_gaussianNoiseMeasure S 0
    have hpoly : (fun u : Fin 1 → ℝ ↦ (unstable1DSystem.f (x, u) 0) ^ 2) =
        fun u ↦ (441 / 400 : ℝ) * (x 0) ^ 2 + ((21 / 10 : ℝ) * x 0) * u 0 + (u 0) ^ 2 := by
      ext u; rw [hf0]; ring
    rw [hpw, hpoly]
    have h1 : Integrable (fun _ : Fin 1 → ℝ ↦ (441 / 400 : ℝ) * (x 0) ^ 2)
        (gaussianNoiseMeasure S) := integrable_const _
    have h2 : Integrable (fun u : Fin 1 → ℝ ↦ ((21 / 10 : ℝ) * x 0) * u 0)
        (gaussianNoiseMeasure S) := hint0.const_mul _
    have h12 : Integrable (fun u : Fin 1 → ℝ ↦
        (441 / 400 : ℝ) * (x 0) ^ 2 + ((21 / 10 : ℝ) * x 0) * u 0)
        (gaussianNoiseMeasure S) := h1.add h2
    refine ⟨h12.add hint2, ?_⟩
    rw [integral_add h12 hint2, integral_add h1 h2, integral_const,
      integral_const_mul, integral_coord_gaussianNoiseMeasure S 0,
      integral_coord_sq_gaussianNoiseMeasure hS 0]
    have hprob : (gaussianNoiseMeasure S).real Set.univ = 1 := probReal_univ
    have hS00 : S 0 0 = 1 / 100 := by simp [S]
    rw [hprob, hS00, one_smul, mul_zero, add_zero]
    nlinarith [sq_nonneg (x 0)]

/-- Finite-horizon safety probability lower bound on `unstable1DSystem`:
`P_s(X_s, X₀, H) ≥ 1 - min(1/100 + (9/80) * H, 1)` for every horizon `H : ℕ`. -/
theorem unstable1D_safety_lower_bound (H : ℕ) :
    1 - min (1 / 100 + (9 / 80) * (H : ℝ)) 1 ≤
      probabilisticSafetyStatic unstable1DSystem unstable1DSafeSet unstable1DInitSet H := by
  have hXs : MeasurableSet unstable1DSafeSet :=
    (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
      (measurableSet_le (measurable_pi_apply 0) measurable_const)
  have hX0 : unstable1DInitSet.Nonempty := ⟨0, by simp [unstable1DInitSet]⟩
  exact theorem_barrier unstable1DSystem hXs hX0 unstable1D_quadratic_sbf H

/-- Concrete horizon-5 safety lower bound `P_s(X_s, X₀, 5) ≥ 171/400` on `unstable1DSystem`. -/
theorem unstable1D_safety_H5 :
    (171 / 400 : ℝ) ≤
      probabilisticSafetyStatic unstable1DSystem unstable1DSafeSet unstable1DInitSet 5 := by
  have h5 := unstable1D_safety_lower_bound 5
  have hmin : min ((1 / 100 : ℝ) + (9 / 80 : ℝ) * (5 : ℕ)) 1 = 229 / 400 := by norm_num
  linarith

end Papers.arxiv_2604_20208
