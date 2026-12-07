module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea P. Hernandez, Michael Ibrahim, Nagi
   Gebraeel, "Private and Distributionally Robust Federated Multiclass Classification",
   arXiv:2610.13631 (v1), https://arxiv.org/abs/2610.13631v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import Papers.arxiv_2610_13631.DPAlgorithm

/-!
# Trajectory Probability Space, Measurability, Independence, and Gaussian Moments

Constructs the canonical `T`-round product Gaussian probability space for DP-Fed DRO
(`arXiv:2610.13631v1`, Section 6, Theorem 3, and Appendix A.7):

1. **General probability-space expectations and second moments**:
   `integral_inner_eq_zero_of_indepFun`, `integral_mul_eq_zero_of_indepFun`,
   `integral_norm_sub_smul_sq_le`, `integral_abs_sub_mul_sq_le`.
2. **Canonical `T`-round Gaussian trace space**: `ConvergenceRoundSpace`, `ConvergenceTraceSpace`,
   `roundMeasure`, `traceMeasure`, `traceXi`, `traceZeta`, `indepFun_past_traceRound`, zero means,
   and exact second moments (`integral_norm_traceXi_sq`, `integral_traceZeta_sq`).
3. **Measurability along the Gaussian trajectory**: `aestronglyMeasurable_dpFedDROTrace`,
   `aestronglyMeasurable_subgradBertsekas_trace`, and `continuous_dualNormPenalty_euclid`.

## Main declarations

- `Papers.arxiv_2610_13631.ConvergenceRoundSpace`,
  `Papers.arxiv_2610_13631.ConvergenceTraceSpace`, `Papers.arxiv_2610_13631.roundMeasure`,
  `Papers.arxiv_2610_13631.traceMeasure`, `Papers.arxiv_2610_13631.traceXi`,
  `Papers.arxiv_2610_13631.traceZeta`, `Papers.arxiv_2610_13631.indepFun_past_traceRound`.
- `Papers.arxiv_2610_13631.integral_inner_eq_zero_of_indepFun`,
  `Papers.arxiv_2610_13631.integral_mul_eq_zero_of_indepFun`,
  `Papers.arxiv_2610_13631.integral_norm_sub_smul_sq_le`,
  `Papers.arxiv_2610_13631.integral_abs_sub_mul_sq_le`,
  `Papers.arxiv_2610_13631.integral_traceXi_euclid`,
  `Papers.arxiv_2610_13631.integral_traceZeta`,
  `Papers.arxiv_2610_13631.integral_norm_traceXi_sq`,
  `Papers.arxiv_2610_13631.integral_traceZeta_sq`,
  `Papers.arxiv_2610_13631.aestronglyMeasurable_dpFedDROTrace`,
  `Papers.arxiv_2610_13631.aestronglyMeasurable_subgradBertsekas_trace`,
  `Papers.arxiv_2610_13631.continuous_dualNormPenalty_euclid`.

## Source correspondence

- `main.tex`, Theorem 3 (lines 600–624) and Appendix A.7 (lines 3013–3200).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Matrix Matrix.Norms.Frobenius NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2610_13631

/-! ### 1. General probability-space expectations and quadratic noise expansions -/

section GeneralMoments

private lemma inner_matrixFrobeniusEquiv {K P : ℕ}
    (u v : EuclideanSpace ℝ (Fin K × Fin P)) :
    ⟪matrixFrobeniusEquiv K P u, matrixFrobeniusEquiv K P v⟫ = ⟪u, v⟫ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply, ← Finset.univ_product_univ,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

theorem inner_symm_matrixFrobeniusEquiv {K P : ℕ}
    (A B : Matrix (Fin K) (Fin P) ℝ) :
    ⟪(matrixFrobeniusEquiv K P).symm A, (matrixFrobeniusEquiv K P).symm B⟫ = ⟪A, B⟫ := by
  have h := inner_matrixFrobeniusEquiv
    ((matrixFrobeniusEquiv K P).symm A) ((matrixFrobeniusEquiv K P).symm B)
  simpa using h.symm

private lemma abs_euclid_coord_le_norm {ι : Type*} [Fintype ι]
    (u : EuclideanSpace ℝ ι) (p : ι) : |u p| ≤ ‖u‖ :=
  PiLp.norm_apply_le u p

private lemma memLp_two_euclid_coord {Ω : Type*} {mΩ : MeasurableSpace Ω} {P_meas : Measure Ω}
    {ι : Type*} [Fintype ι] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P_meas) (p : ι) :
    MemLp (fun ω ↦ X ω p) 2 P_meas := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ X ω p) P_meas :=
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) p).comp_aestronglyMeasurable hX.aestronglyMeasurable
  exact hX.norm.mono' hmeas (ae_of_all P_meas fun ω ↦ by
    simpa [Real.norm_eq_abs] using abs_euclid_coord_le_norm (X ω) p)

/-- Zero-mean Euclidean inner-product expectation `∫ ω, ⟪Y ω, X ω⟫ ∂P = 0` when `Y` and `X` are
independent, square-integrable, and `∫ ω, X ω ∂P = 0`. -/
theorem integral_inner_eq_zero_of_indepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] {ι : Type*} [Fintype ι]
    {Y X : Ω → EuclideanSpace ℝ ι} (hind : IndepFun Y X P_meas)
    (hY : MemLp Y 2 P_meas) (hX : MemLp X 2 P_meas) (hmean : ∫ ω, X ω ∂P_meas = 0) :
    ∫ ω, ⟪Y ω, X ω⟫ ∂P_meas = 0 := by
  simp_rw [PiLp.inner_apply]
  have hint_coord : ∀ p : ι, Integrable (fun ω ↦ ⟪Y ω p, X ω p⟫) P_meas := fun p ↦
    ((memLp_two_euclid_coord hY p).integrable_mul (memLp_two_euclid_coord hX p)).congr
      (ae_of_all P_meas fun ω ↦ mul_comm _ _)
  rw [integral_finsetSum Finset.univ fun p _ ↦ hint_coord p]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hind_p : IndepFun (fun ω ↦ X ω p) (fun ω ↦ Y ω p) P_meas :=
    hind.symm.comp (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) p).measurable
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) p).measurable
  have hmul := hind_p.integral_fun_mul_eq_mul_integral
    (memLp_two_euclid_coord hX p).aestronglyMeasurable
    (memLp_two_euclid_coord hY p).aestronglyMeasurable
  have hmean_p : ∫ ω, X ω p ∂P_meas = 0 := by
    let pr : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj p
    have hcomm := pr.integral_comp_comm (hX.integrable one_le_two)
    change ∫ ω, pr (X ω) ∂P_meas = 0
    rw [hcomm, hmean, map_zero]
  change ∫ ω, X ω p * Y ω p ∂P_meas = 0
  rw [hmul, hmean_p, zero_mul]

/-- Zero-mean scalar product expectation `∫ ω, Y ω * X ω ∂P = 0` when `Y` and `X` are
independent, square-integrable, and `∫ ω, X ω ∂P = 0`. -/
theorem integral_mul_eq_zero_of_indepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P_meas : Measure Ω}
    {Y X : Ω → ℝ} (hind : IndepFun Y X P_meas)
    (hY : MemLp Y 2 P_meas) (hX : MemLp X 2 P_meas) (hmean : ∫ ω, X ω ∂P_meas = 0) :
    ∫ ω, Y ω * X ω ∂P_meas = 0 := by
  rw [hind.integral_fun_mul_eq_mul_integral hY.aestronglyMeasurable hX.aestronglyMeasurable,
    hmean, mul_zero]

/-- Expected squared Frobenius norm bound for `‖A ω - c • ξ ω‖_F^2` under independent zero-mean
noise `ξ` (expressed via `matrixFrobeniusEquiv`) with `‖A ω‖_F ≤ B_A` and
`∫ ω, ‖ξ ω‖_F^2 ∂P ≤ V_ξ`. -/
theorem integral_norm_sub_smul_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] {K P : ℕ}
    {A ξ : Ω → Matrix (Fin K) (Fin P) ℝ} (c B_A V_ξ : ℝ) (hBA : 0 ≤ B_A)
    (hind : IndepFun (fun ω ↦ (matrixFrobeniusEquiv K P).symm (A ω))
      (fun ω ↦ (matrixFrobeniusEquiv K P).symm (ξ ω)) P_meas)
    (hA_meas : AEStronglyMeasurable (fun ω ↦ (matrixFrobeniusEquiv K P).symm (A ω)) P_meas)
    (hA_bd : ∀ ω, ‖A ω‖ ≤ B_A)
    (hξ_memLp : MemLp (fun ω ↦ (matrixFrobeniusEquiv K P).symm (ξ ω)) 2 P_meas)
    (hξ_mean : ∫ ω, (matrixFrobeniusEquiv K P).symm (ξ ω) ∂P_meas = 0)
    (hξ_var : ∫ ω, ‖ξ ω‖ ^ 2 ∂P_meas ≤ V_ξ) :
    ∫ ω, ‖A ω - c • ξ ω‖ ^ 2 ∂P_meas ≤ B_A ^ 2 + c ^ 2 * V_ξ := by
  let uA : Ω → EuclideanSpace ℝ (Fin K × Fin P) :=
    fun ω ↦ (matrixFrobeniusEquiv K P).symm (A ω)
  let uξ : Ω → EuclideanSpace ℝ (Fin K × Fin P) :=
    fun ω ↦ (matrixFrobeniusEquiv K P).symm (ξ ω)
  have huA_bd : ∀ ω, ‖uA ω‖ ≤ B_A := fun ω ↦ by
    dsimp [uA]
    rw [(matrixFrobeniusEquiv K P).symm.norm_map]
    exact hA_bd ω
  have huA_memLp : MemLp uA 2 P_meas := MemLp.of_bound hA_meas B_A (ae_of_all P_meas huA_bd)
  have hnorm_eq : ∀ ω, ‖A ω - c • ξ ω‖ ^ 2 = ‖uA ω - c • uξ ω‖ ^ 2 := fun ω ↦ by
    dsimp [uA, uξ]
    rw [← map_smul, ← map_sub, (matrixFrobeniusEquiv K P).symm.norm_map]
  have hξ_norm : ∀ ω, ‖uξ ω‖ ^ 2 = ‖ξ ω‖ ^ 2 := fun ω ↦ by
    dsimp [uξ]
    rw [(matrixFrobeniusEquiv K P).symm.norm_map]
  have hexp : ∀ ω, ‖uA ω - c • uξ ω‖ ^ 2 =
      (‖uA ω‖ ^ 2 + (-2 * c) * ⟪uA ω, uξ ω⟫) + c ^ 2 * ‖uξ ω‖ ^ 2 := fun ω ↦ by
    rw [@norm_sub_sq_real (EuclideanSpace ℝ (Fin K × Fin P)) _ _ (uA ω) (c • uξ ω),
      inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp_rw [hnorm_eq, hexp]
  have hint1 : Integrable (fun ω ↦ ‖uA ω‖ ^ 2) P_meas := huA_memLp.norm.integrable_sq
  have hint2 : Integrable (fun ω ↦ (-2 * c) * ⟪uA ω, uξ ω⟫) P_meas := by
    refine Integrable.const_mul ?_ (-2 * c)
    simp_rw [PiLp.inner_apply]
    exact integrable_finsetSum Finset.univ fun p _ ↦
      (memLp_two_euclid_coord hξ_memLp p).integrable_mul (memLp_two_euclid_coord huA_memLp p)
  have hint3 : Integrable (fun ω ↦ c ^ 2 * ‖uξ ω‖ ^ 2) P_meas :=
    hξ_memLp.norm.integrable_sq.const_mul (c ^ 2)
  have hcross := integral_inner_eq_zero_of_indepFun hind huA_memLp hξ_memLp hξ_mean
  have hint12 : Integrable (fun ω ↦ ‖uA ω‖ ^ 2 + (-2 * c) * ⟪uA ω, uξ ω⟫) P_meas :=
    hint1.add hint2
  have h12 : ∫ ω, ‖uA ω‖ ^ 2 + (-2 * c) * ⟪uA ω, uξ ω⟫ ∂P_meas =
      ∫ ω, ‖uA ω‖ ^ 2 ∂P_meas + ∫ ω, (-2 * c) * ⟪uA ω, uξ ω⟫ ∂P_meas :=
    integral_add hint1 hint2
  have h123 : ∫ ω, (‖uA ω‖ ^ 2 + (-2 * c) * ⟪uA ω, uξ ω⟫) + c ^ 2 * ‖uξ ω‖ ^ 2 ∂P_meas =
      ∫ ω, ‖uA ω‖ ^ 2 + (-2 * c) * ⟪uA ω, uξ ω⟫ ∂P_meas +
        ∫ ω, c ^ 2 * ‖uξ ω‖ ^ 2 ∂P_meas :=
    integral_add hint12 hint3
  rw [h123, h12, integral_const_mul (-2 * c), hcross, mul_zero, add_zero,
    integral_const_mul (c ^ 2)]
  have h1 : ∫ ω, ‖uA ω‖ ^ 2 ∂P_meas ≤ B_A ^ 2 := by
    have hpt : ∀ ω, ‖uA ω‖ ^ 2 ≤ B_A ^ 2 := fun ω ↦
      sq_le_sq' (by linarith [norm_nonneg (uA ω)]) (huA_bd ω)
    calc
      ∫ ω, ‖uA ω‖ ^ 2 ∂P_meas ≤ ∫ _ω, B_A ^ 2 ∂P_meas :=
        integral_mono hint1 (integrable_const (B_A ^ 2)) hpt
      _ = B_A ^ 2 := by simp
  have h2 : c ^ 2 * ∫ ω, ‖uξ ω‖ ^ 2 ∂P_meas ≤ c ^ 2 * V_ξ := by
    simp_rw [hξ_norm]
    exact mul_le_mul_of_nonneg_left hξ_var (sq_nonneg c)
  linarith

/-- Expected squared absolute value bound for `|a ω - d * ζ ω|^2` under independent zero-mean
scalar noise `ζ` with `|a ω| ≤ B_a` and `∫ ω, (ζ ω)^2 ∂P ≤ V_ζ`. -/
theorem integral_abs_sub_mul_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    {a ζ : Ω → ℝ} (d B_a V_ζ : ℝ) (hBa : 0 ≤ B_a)
    (hind : IndepFun a ζ P_meas) (ha_meas : AEStronglyMeasurable a P_meas)
    (ha_bd : ∀ ω, |a ω| ≤ B_a) (hζ_memLp : MemLp ζ 2 P_meas)
    (hζ_mean : ∫ ω, ζ ω ∂P_meas = 0) (hζ_var : ∫ ω, (ζ ω) ^ 2 ∂P_meas ≤ V_ζ) :
    ∫ ω, |a ω - d * ζ ω| ^ 2 ∂P_meas ≤ B_a ^ 2 + d ^ 2 * V_ζ := by
  have ha_memLp : MemLp a 2 P_meas := MemLp.of_bound ha_meas B_a (ae_of_all P_meas (fun ω ↦ by
    simpa [Real.norm_eq_abs] using ha_bd ω))
  have hexp : ∀ ω, |a ω - d * ζ ω| ^ 2 =
      ((a ω) ^ 2 + (-2 * d) * (a ω * ζ ω)) + d ^ 2 * (ζ ω) ^ 2 := fun ω ↦ by
    rw [sq_abs]
    ring
  simp_rw [hexp]
  have hint1 : Integrable (fun ω ↦ (a ω) ^ 2) P_meas := ha_memLp.integrable_sq
  have hint2 : Integrable (fun ω ↦ (-2 * d) * (a ω * ζ ω)) P_meas :=
    (ha_memLp.integrable_mul hζ_memLp).const_mul (-2 * d)
  have hint3 : Integrable (fun ω ↦ d ^ 2 * (ζ ω) ^ 2) P_meas :=
    hζ_memLp.integrable_sq.const_mul (d ^ 2)
  have hcross := integral_mul_eq_zero_of_indepFun hind ha_memLp hζ_memLp hζ_mean
  have hint12 : Integrable (fun ω ↦ (a ω) ^ 2 + (-2 * d) * (a ω * ζ ω)) P_meas :=
    hint1.add hint2
  have h12 : ∫ ω, (a ω) ^ 2 + (-2 * d) * (a ω * ζ ω) ∂P_meas =
      ∫ ω, (a ω) ^ 2 ∂P_meas + ∫ ω, (-2 * d) * (a ω * ζ ω) ∂P_meas :=
    integral_add hint1 hint2
  have h123 : ∫ ω, ((a ω) ^ 2 + (-2 * d) * (a ω * ζ ω)) + d ^ 2 * (ζ ω) ^ 2 ∂P_meas =
      ∫ ω, (a ω) ^ 2 + (-2 * d) * (a ω * ζ ω) ∂P_meas + ∫ ω, d ^ 2 * (ζ ω) ^ 2 ∂P_meas :=
    integral_add hint12 hint3
  rw [h123, h12, integral_const_mul (-2 * d), hcross, mul_zero, add_zero,
    integral_const_mul (d ^ 2)]
  have h1 : ∫ ω, (a ω) ^ 2 ∂P_meas ≤ B_a ^ 2 := by
    have hpt : ∀ ω, (a ω) ^ 2 ≤ B_a ^ 2 := fun ω ↦ by
      rw [← sq_abs (a ω)]
      exact sq_le_sq' (by linarith [abs_nonneg (a ω)]) (ha_bd ω)
    calc
      ∫ ω, (a ω) ^ 2 ∂P_meas ≤ ∫ _ω, B_a ^ 2 ∂P_meas :=
        integral_mono hint1 (integrable_const (B_a ^ 2)) hpt
      _ = B_a ^ 2 := by simp
  have h2 : d ^ 2 * ∫ ω, (ζ ω) ^ 2 ∂P_meas ≤ d ^ 2 * V_ζ :=
    mul_le_mul_of_nonneg_left hζ_var (sq_nonneg d)
  linarith

end GeneralMoments

/-! ### 2. Canonical `T`-round Gaussian trace probability space -/

section GaussianTraceSpace

/-- Single-round sample space `(Fin G → EuclideanSpace ℝ (Fin K × Fin P)) × (Fin G → ℝ)` carrying
the matrix and scalar Gaussian perturbations across `G` clients. -/
abbrev ConvergenceRoundSpace (G K P : ℕ) : Type :=
  (Fin G → EuclideanSpace ℝ (Fin K × Fin P)) × (Fin G → ℝ)

/-- Canonical `T`-round sample space `Fin T → ConvergenceRoundSpace G K P` for DP-Fed DRO. -/
abbrev ConvergenceTraceSpace (G K P T : ℕ) : Type :=
  Fin T → ConvergenceRoundSpace G K P

/-- Single-round product Gaussian probability measure on `ConvergenceRoundSpace G K P` with
matrix standard deviations `σ_M` and scalar standard deviations `σ_lam`. -/
@[expose]
noncomputable def roundMeasure (G K P : ℕ) (σ_M σ_lam : Fin G → ℝ) :
    Measure (ConvergenceRoundSpace G K P) :=
  (Measure.pi fun g : Fin G ↦
    ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin K × Fin P))
      ((σ_M g ^ 2) • (1 : Matrix (Fin K × Fin P) (Fin K × Fin P) ℝ))).prod
  (Measure.pi fun g : Fin G ↦
    ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ_lam g ^ 2)))

instance isProbabilityMeasure_roundMeasure (G K P : ℕ) (σ_M σ_lam : Fin G → ℝ) :
    IsProbabilityMeasure (roundMeasure G K P σ_M σ_lam) := by
  rw [roundMeasure]
  infer_instance

/-- Canonical `T`-round i.i.d. product Gaussian probability measure on
`ConvergenceTraceSpace G K P T`. -/
@[expose]
noncomputable def traceMeasure (G K P T : ℕ) (σ_M σ_lam : Fin G → ℝ) :
    Measure (ConvergenceTraceSpace G K P T) :=
  Measure.pi fun _ : Fin T ↦ roundMeasure G K P σ_M σ_lam

instance isProbabilityMeasure_traceMeasure (G K P T : ℕ) (σ_M σ_lam : Fin G → ℝ) :
    IsProbabilityMeasure (traceMeasure G K P T σ_M σ_lam) := by
  rw [traceMeasure]
  infer_instance

/-- Matrix Gaussian perturbation sequence `ξ_g^t(ω)` extracted from `ω : ConvergenceTraceSpace`. -/
@[expose]
noncomputable def traceXi {G K P T : ℕ} (ω : ConvergenceTraceSpace G K P T) :
    ℕ → Fin G → Matrix (Fin K) (Fin P) ℝ
  | t => if h : t < T then fun g ↦ matrixFrobeniusEquiv K P ((ω ⟨t, h⟩).1 g) else 0

/-- Scalar Gaussian perturbation sequence `ζ_g^t(ω)` extracted from `ω : ConvergenceTraceSpace`. -/
@[expose]
def traceZeta {G K P T : ℕ} (ω : ConvergenceTraceSpace G K P T) :
    ℕ → Fin G → ℝ
  | t => if h : t < T then fun g ↦ (ω ⟨t, h⟩).2 g else 0

@[simp]
theorem traceXi_apply_lt {G K P T : ℕ} (ω : ConvergenceTraceSpace G K P T)
    (t : Fin T) (g : Fin G) :
    traceXi ω t.1 g = matrixFrobeniusEquiv K P ((ω t).1 g) := by
  rw [traceXi, dite_eq_left t.isLt]

@[simp]
theorem traceZeta_apply_lt {G K P T : ℕ} (ω : ConvergenceTraceSpace G K P T)
    (t : Fin T) (g : Fin G) :
    traceZeta ω t.1 g = (ω t).2 g := by
  rw [traceZeta, dite_eq_left t.isLt]

private lemma measurePreserving_traceRound {G K P T : ℕ} (σ_M σ_lam : Fin G → ℝ) (t : Fin T) :
    MeasurePreserving (fun ω : ConvergenceTraceSpace G K P T ↦ ω t)
      (traceMeasure G K P T σ_M σ_lam) (roundMeasure G K P σ_M σ_lam) :=
  measurePreserving_eval (fun _ : Fin T ↦ roundMeasure G K P σ_M σ_lam) t

private lemma measurePreserving_traceVec {G K P T : ℕ} (σ_M σ_lam : Fin G → ℝ)
    (t : Fin T) (g : Fin G) :
    MeasurePreserving (fun ω : ConvergenceTraceSpace G K P T ↦ (ω t).1 g)
      (traceMeasure G K P T σ_M σ_lam)
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin K × Fin P))
        ((σ_M g ^ 2) • (1 : Matrix (Fin K × Fin P) (Fin K × Fin P) ℝ))) :=
  (measurePreserving_eval _ g).comp
    (measurePreserving_fst.comp (measurePreserving_traceRound σ_M σ_lam t))

private lemma measurePreserving_traceZeta {G K P T : ℕ} (σ_M σ_lam : Fin G → ℝ)
    (t : Fin T) (g : Fin G) :
    MeasurePreserving (fun ω : ConvergenceTraceSpace G K P T ↦ traceZeta ω t.1 g)
      (traceMeasure G K P T σ_M σ_lam)
      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ_lam g ^ 2))) := by
  have hfun : (fun ω : ConvergenceTraceSpace G K P T ↦ traceZeta ω t.1 g) =
      fun ω ↦ (ω t).2 g := by
    ext ω
    exact traceZeta_apply_lt ω t g
  rw [hfun]
  exact (measurePreserving_eval _ g).comp
    (measurePreserving_snd.comp (measurePreserving_traceRound σ_M σ_lam t))

/-- Square-integrability (`MemLp 2`) of round-`t` Euclidean matrix noise
`(matrixFrobeniusEquiv K P).symm ∘ ξ_g^t` under `traceMeasure`. -/
theorem memLp_two_traceXi_euclid {G K P T : ℕ} (σ_M σ_lam : Fin G → ℝ) (t : Fin T) (g : Fin G) :
    MemLp (fun ω : ConvergenceTraceSpace G K P T ↦
      (matrixFrobeniusEquiv K P).symm (traceXi ω t.1 g)) 2
      (traceMeasure G K P T σ_M σ_lam) := by
  have mp : MeasurePreserving (fun ω : ConvergenceTraceSpace G K P T ↦ (ω t).1 g) _ _ :=
    measurePreserving_traceVec σ_M σ_lam t g
  have hfun : (fun ω : ConvergenceTraceSpace G K P T ↦
      (matrixFrobeniusEquiv K P).symm (traceXi ω t.1 g)) =
      fun ω ↦ (ω t).1 g := by
    ext ω p
    simp [traceXi_apply_lt]
  rw [hfun]
  exact IsGaussian.memLp_two_id.comp_measurePreserving mp

/-- Square-integrability (`MemLp 2`) of round-`t` scalar noise `ζ_g^t` under `traceMeasure`. -/
theorem memLp_two_traceZeta {G K P T : ℕ} (σ_M σ_lam : Fin G → ℝ) (t : Fin T) (g : Fin G) :
    MemLp (fun ω : ConvergenceTraceSpace G K P T ↦ traceZeta ω t.1 g) 2
      (traceMeasure G K P T σ_M σ_lam) :=
  (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).comp_measurePreserving
    (measurePreserving_traceZeta σ_M σ_lam t g)

/-- Zero Bochner mean `∫ ω, (matrixFrobeniusEquiv K P).symm (ξ_g^t ω) ∂P = 0` under
`traceMeasure`. -/
theorem integral_traceXi_euclid {G K P T : ℕ} (σ_M σ_lam : Fin G → ℝ) (t : Fin T) (g : Fin G) :
    ∫ ω : ConvergenceTraceSpace G K P T,
      (matrixFrobeniusEquiv K P).symm (traceXi ω t.1 g)
      ∂(traceMeasure G K P T σ_M σ_lam) = 0 := by
  have mp : MeasurePreserving (fun ω : ConvergenceTraceSpace G K P T ↦ (ω t).1 g) _ _ :=
    measurePreserving_traceVec σ_M σ_lam t g
  have hfun : (fun ω : ConvergenceTraceSpace G K P T ↦
      (matrixFrobeniusEquiv K P).symm (traceXi ω t.1 g)) =
      fun ω ↦ (ω t).1 g := by
    ext ω p
    simp [traceXi_apply_lt]
  have hmap : ∫ ω : ConvergenceTraceSpace G K P T, (ω t).1 g
      ∂(traceMeasure G K P T σ_M σ_lam) =
      ∫ v : EuclideanSpace ℝ (Fin K × Fin P), v
        ∂((traceMeasure G K P T σ_M σ_lam).map fun ω ↦ (ω t).1 g) :=
    (integral_map mp.measurable.aemeasurable aestronglyMeasurable_id).symm
  rw [hfun, hmap, mp.map_eq, integral_id_multivariateGaussian]

/-- Zero Bochner mean `∫ ω, ζ_g^t ω ∂P = 0` under `traceMeasure`. -/
theorem integral_traceZeta {G K P T : ℕ} (σ_M σ_lam : Fin G → ℝ) (t : Fin T) (g : Fin G) :
    ∫ ω : ConvergenceTraceSpace G K P T, traceZeta ω t.1 g
      ∂(traceMeasure G K P T σ_M σ_lam) = 0 := by
  have mp : MeasurePreserving (fun ω : ConvergenceTraceSpace G K P T ↦ traceZeta ω t.1 g) _ _ :=
    measurePreserving_traceZeta σ_M σ_lam t g
  have hmap : ∫ ω : ConvergenceTraceSpace G K P T, traceZeta ω t.1 g
      ∂(traceMeasure G K P T σ_M σ_lam) =
      ∫ x : ℝ, x ∂((traceMeasure G K P T σ_M σ_lam).map fun ω ↦ traceZeta ω t.1 g) :=
    (integral_map mp.measurable.aemeasurable aestronglyMeasurable_id).symm
  rw [hmap, mp.map_eq, integral_id_gaussianReal]

/-- Exact Frobenius second moment `∫ ω, ‖ξ_g^t ω‖_F^2 ∂P = K * P * σ_{M,g}^2` under
`traceMeasure`. -/
theorem integral_norm_traceXi_sq {G K P T : ℕ} (σ_M σ_lam : Fin G → ℝ) (t : Fin T) (g : Fin G) :
    ∫ ω : ConvergenceTraceSpace G K P T, ‖traceXi ω t.1 g‖ ^ 2
      ∂(traceMeasure G K P T σ_M σ_lam) = (K * P : ℝ) * σ_M g ^ 2 := by
  have mp : MeasurePreserving (fun ω : ConvergenceTraceSpace G K P T ↦ (ω t).1 g) _ _ :=
    measurePreserving_traceVec σ_M σ_lam t g
  let S : Matrix (Fin K × Fin P) (Fin K × Fin P) ℝ := (σ_M g ^ 2) • 1
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg (σ_M g))
  have hfun : (fun ω : ConvergenceTraceSpace G K P T ↦ ‖traceXi ω t.1 g‖ ^ 2) =
      fun ω ↦ ∑ p : Fin K × Fin P, ((ω t).1 g p) ^ 2 := by
    ext ω
    rw [traceXi_apply_lt, (matrixFrobeniusEquiv K P).norm_map, EuclideanSpace.real_norm_sq_eq]
  rw [hfun, integral_finsetSum Finset.univ fun p _ ↦ ?_]
  · have hcoord : ∀ p : Fin K × Fin P,
        ∫ ω : ConvergenceTraceSpace G K P T, ((ω t).1 g p) ^ 2
          ∂(traceMeasure G K P T σ_M σ_lam) = σ_M g ^ 2 := fun p ↦ by
      have mp_p := (measurePreserving_eval_multivariateGaussian hS (i := p)
        (μ := (0 : EuclideanSpace ℝ (Fin K × Fin P)))).comp mp
      have h0 : (0 : EuclideanSpace ℝ (Fin K × Fin P)) p = 0 := rfl
      rw [h0] at mp_p
      have hmap : ∫ ω : ConvergenceTraceSpace G K P T, ((ω t).1 g p) ^ 2
          ∂(traceMeasure G K P T σ_M σ_lam) =
          ∫ x : ℝ, x ^ 2
            ∂((traceMeasure G K P T σ_M σ_lam).map
              ((fun v : EuclideanSpace ℝ (Fin K × Fin P) ↦ v p) ∘ fun ω ↦ (ω t).1 g)) :=
        (integral_map mp_p.measurable.aemeasurable
          (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _)).symm
      rw [hmap, mp_p.map_eq, TauCeti.Probability.integral_sq_gaussianReal]
      simp [S, Real.coe_toNNReal _ (sq_nonneg _)]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  · have mp_p := (measurePreserving_eval_multivariateGaussian hS (i := p)
      (μ := (0 : EuclideanSpace ℝ (Fin K × Fin P)))).comp mp
    exact ((memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).comp_measurePreserving
      mp_p).integrable_sq

/-- Exact scalar second moment `∫ ω, (ζ_g^t ω)^2 ∂P = σ_{λ,g}^2` under `traceMeasure`. -/
theorem integral_traceZeta_sq {G K P T : ℕ} (σ_M σ_lam : Fin G → ℝ) (t : Fin T) (g : Fin G) :
    ∫ ω : ConvergenceTraceSpace G K P T, (traceZeta ω t.1 g) ^ 2
      ∂(traceMeasure G K P T σ_M σ_lam) = σ_lam g ^ 2 := by
  have mp : MeasurePreserving (fun ω : ConvergenceTraceSpace G K P T ↦ traceZeta ω t.1 g) _ _ :=
    measurePreserving_traceZeta σ_M σ_lam t g
  have hmap : ∫ ω : ConvergenceTraceSpace G K P T, (traceZeta ω t.1 g) ^ 2
      ∂(traceMeasure G K P T σ_M σ_lam) =
      ∫ x : ℝ, x ^ 2 ∂((traceMeasure G K P T σ_M σ_lam).map fun ω ↦ traceZeta ω t.1 g) :=
    (integral_map mp.measurable.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _)).symm
  rw [hmap, mp.map_eq, TauCeti.Probability.integral_sq_gaussianReal]
  simp [Real.coe_toNNReal _ (sq_nonneg _)]

/-- Any `AEStronglyMeasurable` random variable on `ConvergenceTraceSpace` that depends only on
rounds strictly before `t` is independent (`IndepFun`) of the round-`t` perturbation `ω t`. -/
theorem indepFun_past_traceRound {G K P T : ℕ} (σ_M σ_lam : Fin G → ℝ) (t : Fin T)
    {β : Type*} [MeasurableSpace β] [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [BorelSpace β]
    {Y : ConvergenceTraceSpace G K P T → β}
    (hY_meas : AEStronglyMeasurable Y (traceMeasure G K P T σ_M σ_lam))
    (hY_dep : ∀ ω₁ ω₂ : ConvergenceTraceSpace G K P T,
      (∀ s : Fin T, s.1 < t.1 → ω₁ s = ω₂ s) → Y ω₁ = Y ω₂) :
    IndepFun Y (fun ω : ConvergenceTraceSpace G K P T ↦ ω t)
      (traceMeasure G K P T σ_M σ_lam) := by
  let P_tr := traceMeasure G K P T σ_M σ_lam
  let p : Fin T → Prop := fun s ↦ s.1 < t.1
  let e_split := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Fin T ↦ ConvergenceRoundSpace G K P) p
  have mp := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin T ↦ roundMeasure G K P σ_M σ_lam) p
  have hind_split : IndepFun (Prod.fst ∘ e_split) (Prod.snd ∘ e_split) P_tr := by
    refine (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.comp e_split.measurable).aemeasurable
      (measurable_snd.comp e_split.measurable).aemeasurable).mpr ?_
    have hfst : P_tr.map (Prod.fst ∘ e_split) =
        Measure.pi fun _ : Subtype p ↦ roundMeasure G K P σ_M σ_lam :=
      (measurePreserving_fst.comp mp).map_eq
    have hsnd : P_tr.map (Prod.snd ∘ e_split) =
        Measure.pi fun _ : {s : Fin T // ¬ p s} ↦ roundMeasure G K P σ_M σ_lam :=
      (measurePreserving_snd.comp mp).map_eq
    rw [hfst, hsnd]
    exact mp.map_eq
  let extend : (∀ s : Subtype p, ConvergenceRoundSpace G K P) → ConvergenceTraceSpace G K P T :=
    fun η s ↦ if h : s.1 < t.1 then η ⟨s, h⟩ else (0, 0)
  have hfactor : Y ∘ e_split.symm = (Y ∘ extend) ∘ Prod.fst := by
    ext ⟨η_lt, η_ge⟩
    refine hY_dep (e_split.symm (η_lt, η_ge)) (extend η_lt) fun s hs ↦ ?_
    change (if h : p s then η_lt ⟨s, h⟩ else η_ge ⟨s, _⟩) = if h : s.1 < t.1 then η_lt ⟨s, h⟩ else _
    split_ifs
    · rfl
    · contradiction
  have hcomp_meas : AEStronglyMeasurable (Y ∘ extend)
      (Measure.pi fun _ : Subtype p ↦ roundMeasure G K P σ_M σ_lam) := by
    have hprod_meas : AEStronglyMeasurable ((Y ∘ extend) ∘ Prod.fst)
        ((Measure.pi fun _ : Subtype p ↦ roundMeasure G K P σ_M σ_lam).prod
          (Measure.pi fun _ : {s : Fin T // ¬ p s} ↦ roundMeasure G K P σ_M σ_lam)) := by
      rw [← hfactor]
      exact hY_meas.comp_measurePreserving mp.symm
    exact hprod_meas.of_comp_fst (IsProbabilityMeasure.ne_zero _)
  let G_meas := hcomp_meas.aemeasurable.mk (Y ∘ extend)
  have hG_meas : Measurable G_meas := hcomp_meas.aemeasurable.measurable_mk
  have hG_ae : (Y ∘ extend) =ᵐ[Measure.pi fun _ : Subtype p ↦ roundMeasure G K P σ_M σ_lam]
      G_meas := hcomp_meas.aemeasurable.ae_eq_mk
  have hY_eq : Y = (Y ∘ extend) ∘ (Prod.fst ∘ e_split) := by
    ext ω
    refine hY_dep ω (extend (Prod.fst (e_split ω))) fun s hs ↦ ?_
    change ω s = if h : s.1 < t.1 then (e_split ω).1 ⟨s, h⟩ else _
    split_ifs
    rfl
  have mp_fst : MeasurePreserving (Prod.fst ∘ e_split) P_tr
      (Measure.pi fun _ : Subtype p ↦ roundMeasure G K P σ_M σ_lam) :=
    measurePreserving_fst.comp mp
  have hY_ae : Y =ᵐ[P_tr] G_meas ∘ (Prod.fst ∘ e_split) := by
    rw [hY_eq]
    exact mp_fst.quasiMeasurePreserving.ae_eq_comp hG_ae
  have ht_eq : (fun ω : ConvergenceTraceSpace G K P T ↦ ω t) =
      (fun η : ∀ s : {s : Fin T // ¬ p s}, ConvergenceRoundSpace G K P ↦
        η ⟨t, Nat.lt_irrefl t.1⟩) ∘ (Prod.snd ∘ e_split) := by
    funext ω
    rfl
  rw [ht_eq]
  exact (hind_split.comp hG_meas (measurable_pi_apply ⟨t, Nat.lt_irrefl t.1⟩)).congr
    hY_ae.symm Filter.EventuallyEq.rfl

end GaussianTraceSpace

/-! ### 3. Measurability along the Gaussian trajectory -/

section TrajectoryMeasurability

/-- Round-`k` state of `dpFedDROTrace` depends only on perturbations at rounds `s < k`. -/
theorem dpFedDROTrace_eq_of_eq_lt {G K P : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r : Fin G → ℝ) (κ γ ρ : ℝ) (η ν α : Fin G → ℝ) (N : Fin G → ℕ)
    (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    {ξ₁ ξ₂ : ℕ → Fin G → Matrix (Fin K) (Fin P) ℝ}
    {ζ₁ ζ₂ : ℕ → Fin G → ℝ} :
    ∀ k : ℕ, (∀ s : ℕ, s < k → ξ₁ s = ξ₂ s ∧ ζ₁ s = ζ₂ s) →
      dpFedDROTrace e r κ γ ρ η ν α N samples ξ₁ ζ₁ k =
        dpFedDROTrace e r κ γ ρ η ν α N samples ξ₂ ζ₂ k
  | 0, _ => rfl
  | k + 1, h => by
    have hk := dpFedDROTrace_eq_of_eq_lt e r κ γ ρ η ν α N samples k
      (fun s hs ↦ h s (Nat.lt_succ_of_lt hs))
    have hcurr := h k (Nat.lt_succ_self k)
    simp only [dpFedDROTrace_succ, hk, hcurr.1, hcurr.2]

/-- Round-`m_fin` state along `ConvergenceTraceSpace` depends only on coordinates `s < m_fin`. -/
theorem dpFedDROTrace_trace_eq_of_eq_lt {G K P T : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r : Fin G → ℝ) (κ γ ρ : ℝ) (η ν α : Fin G → ℝ) (N : Fin G → ℕ)
    (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    (m_fin : Fin T) {ω₁ ω₂ : ConvergenceTraceSpace G K P T}
    (hs : ∀ s : Fin T, s.1 < m_fin.1 → ω₁ s = ω₂ s) :
    dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω₁) (traceZeta ω₁) m_fin.1 =
      dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω₂) (traceZeta ω₂) m_fin.1 := by
  refine dpFedDROTrace_eq_of_eq_lt e r κ γ ρ η ν α N samples m_fin.1 fun s hsm ↦ ?_
  have hsT : s < T := Nat.lt_trans hsm m_fin.isLt
  have hround := hs ⟨s, hsT⟩ hsm
  refine ⟨?_, ?_⟩
  · ext g' i j
    change traceXi ω₁ (⟨s, hsT⟩ : Fin T).1 g' i j = traceXi ω₂ (⟨s, hsT⟩ : Fin T).1 g' i j
    rw [traceXi_apply_lt, traceXi_apply_lt]
    exact congrArg (fun x ↦ matrixFrobeniusEquiv K P (x.1 g') i j) hround
  · ext g'
    change traceZeta ω₁ (⟨s, hsT⟩ : Fin T).1 g' = traceZeta ω₂ (⟨s, hsT⟩ : Fin T).1 g'
    rw [traceZeta_apply_lt, traceZeta_apply_lt]
    exact congrArg (fun x ↦ x.2 g') hround

/-- Global continuity of `u ↦ dualNormPenalty e (matrixFrobeniusEquiv K P u)` on Euclidean
space. -/
theorem continuous_dualNormPenalty_euclid {K P : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) :
    Continuous (fun u : EuclideanSpace ℝ (Fin K × Fin P) ↦
      dualNormPenalty e (matrixFrobeniusEquiv K P u)) := by
  refine continuous_iff_continuousAt.mpr fun u₀ ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C₁ := max (dualNormEquivConst e) 1
  refine ⟨ε / C₁, div_pos hε (by positivity), fun u₁ hdist ↦ ?_⟩
  have hnorm : ‖matrixFrobeniusEquiv K P u₁ - matrixFrobeniusEquiv K P u₀‖ = ‖u₁ - u₀‖ := by
    rw [← map_sub, (matrixFrobeniusEquiv K P).norm_map]
  have h1 : dualNormPenalty e (matrixFrobeniusEquiv K P u₁) -
      dualNormPenalty e (matrixFrobeniusEquiv K P u₀) ≤ dualNormEquivConst e * ‖u₁ - u₀‖ := by
    calc
      dualNormPenalty e (matrixFrobeniusEquiv K P u₁) -
          dualNormPenalty e (matrixFrobeniusEquiv K P u₀)
          ≤ -⟪subgradDualNormPenalty e (matrixFrobeniusEquiv K P u₁),
              matrixFrobeniusEquiv K P u₀ - matrixFrobeniusEquiv K P u₁⟫ := by
              linarith [subgradDualNormPenalty_ineq e
                (matrixFrobeniusEquiv K P u₁) (matrixFrobeniusEquiv K P u₀)]
      _ = ⟪subgradDualNormPenalty e (matrixFrobeniusEquiv K P u₁),
            matrixFrobeniusEquiv K P u₁ - matrixFrobeniusEquiv K P u₀⟫ := by
            rw [← inner_neg_right, neg_sub]
      _ ≤ |⟪subgradDualNormPenalty e (matrixFrobeniusEquiv K P u₁),
            matrixFrobeniusEquiv K P u₁ - matrixFrobeniusEquiv K P u₀⟫| := le_abs_self _
      _ ≤ ‖subgradDualNormPenalty e (matrixFrobeniusEquiv K P u₁)‖ *
            ‖matrixFrobeniusEquiv K P u₁ - matrixFrobeniusEquiv K P u₀‖ :=
            abs_real_inner_le_norm _ _
      _ ≤ dualNormEquivConst e * ‖u₁ - u₀‖ := by
            rw [hnorm]
            exact mul_le_mul_of_nonneg_right
              (norm_subgradDualNormPenalty_le e (matrixFrobeniusEquiv K P u₁)) (norm_nonneg _)
  have h2 : dualNormPenalty e (matrixFrobeniusEquiv K P u₀) -
      dualNormPenalty e (matrixFrobeniusEquiv K P u₁) ≤ dualNormEquivConst e * ‖u₁ - u₀‖ := by
    calc
      dualNormPenalty e (matrixFrobeniusEquiv K P u₀) -
          dualNormPenalty e (matrixFrobeniusEquiv K P u₁)
          ≤ -⟪subgradDualNormPenalty e (matrixFrobeniusEquiv K P u₀),
              matrixFrobeniusEquiv K P u₁ - matrixFrobeniusEquiv K P u₀⟫ := by
              linarith [subgradDualNormPenalty_ineq e
                (matrixFrobeniusEquiv K P u₀) (matrixFrobeniusEquiv K P u₁)]
      _ = ⟪subgradDualNormPenalty e (matrixFrobeniusEquiv K P u₀),
            matrixFrobeniusEquiv K P u₀ - matrixFrobeniusEquiv K P u₁⟫ := by
            rw [← inner_neg_right, neg_sub]
      _ ≤ |⟪subgradDualNormPenalty e (matrixFrobeniusEquiv K P u₀),
            matrixFrobeniusEquiv K P u₀ - matrixFrobeniusEquiv K P u₁⟫| := le_abs_self _
      _ ≤ ‖subgradDualNormPenalty e (matrixFrobeniusEquiv K P u₀)‖ *
            ‖matrixFrobeniusEquiv K P u₀ - matrixFrobeniusEquiv K P u₁‖ :=
            abs_real_inner_le_norm _ _
      _ ≤ dualNormEquivConst e * ‖u₁ - u₀‖ := by
            rw [norm_sub_rev, hnorm]
            exact mul_le_mul_of_nonneg_right
              (norm_subgradDualNormPenalty_le e (matrixFrobeniusEquiv K P u₀)) (norm_nonneg _)
  rw [Real.dist_eq, abs_lt]
  rw [dist_eq_norm] at hdist
  have hmul : dualNormEquivConst e * ‖u₁ - u₀‖ < ε := by
    calc
      dualNormEquivConst e * ‖u₁ - u₀‖ ≤ C₁ * ‖u₁ - u₀‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ < C₁ * (ε / C₁) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact ⟨by linarith, by linarith⟩

private lemma aestronglyMeasurable_of_subgrad_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
    [Measure.IsAddHaarMeasure (volume : Measure H)]
    (f : H → ℝ) (g : H → H)
    (hsub : ∀ x y : H, ⟪g x, y - x⟫ ≤ f y - f x)
    (hbd : ∃ C : ℝ, ∀ x : H, ‖g x‖ ≤ C) :
    ∃ g_meas : H → H, Measurable g_meas ∧ ∀ᵐ x ∂(volume : Measure H), g x = g_meas x := by
  obtain ⟨C, hC⟩ := hbd
  let C_nn : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hf_lip : LipschitzWith C_nn f := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    have h1 : f x - f y ≤ C_nn * ‖x - y‖ := by
      calc
        f x - f y ≤ -⟪g x, y - x⟫ := by linarith [hsub x y]
        _ = ⟪g x, x - y⟫ := by rw [← inner_neg_right, neg_sub]
        _ ≤ |⟪g x, x - y⟫| := le_abs_self _
        _ ≤ ‖g x‖ * ‖x - y‖ := abs_real_inner_le_norm (g x) (x - y)
        _ ≤ C_nn * ‖x - y‖ := mul_le_mul_of_nonneg_right ((hC x).trans (le_max_left C 0))
              (norm_nonneg _)
    have h2 : f y - f x ≤ C_nn * ‖x - y‖ := by
      calc
        f y - f x ≤ -⟪g y, x - y⟫ := by linarith [hsub y x]
        _ = ⟪g y, y - x⟫ := by rw [← inner_neg_right, neg_sub]
        _ ≤ |⟪g y, y - x⟫| := le_abs_self _
        _ ≤ ‖g y‖ * ‖y - x‖ := abs_real_inner_le_norm (g y) (y - x)
        _ ≤ C_nn * ‖x - y‖ := by
              rw [norm_sub_rev]
              exact mul_le_mul_of_nonneg_right ((hC y).trans (le_max_left C 0)) (norm_nonneg _)
    exact abs_le.mpr ⟨by linarith, h1⟩
  let grad_f : H → H := fun x ↦ (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f x)
  have hgrad_meas : Measurable grad_f := by fun_prop
  refine ⟨grad_f, hgrad_meas, ?_⟩
  filter_upwards [hf_lip.ae_differentiableAt (μ := (volume : Measure H))] with x hx
  have hle_all : ∀ v : H, ⟪g x, v⟫ ≤ ⟪grad_f x, v⟫ := fun v ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 := by
      have hφ : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hx0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
        simpa using hx.hasFDerivAt
      exact hx0.comp_hasDerivAt 0 hφ
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • v) - f x))
        (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (fderiv ℝ f x v)) := by
      simpa [smul_eq_mul] using hline.tendsto_slope_zero_right
    have hineq : ∀ᶠ t : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
        ⟪g x, v⟫ ≤ t⁻¹ * (f (x + t • v) - f x) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hsub_t := hsub x (x + t • v)
      rw [add_sub_cancel_left, real_inner_smul_right] at hsub_t
      have hmul := mul_le_mul_of_nonneg_left hsub_t (inv_nonneg.mpr ht.le)
      rwa [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at hmul
    have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds htend hineq
    simpa [grad_f, InnerProductSpace.toDual_symm_apply] using hlim
  have h_inner : ⟪g x - grad_f x, g x - grad_f x⟫ ≤ 0 := by
    rw [inner_sub_left]
    linarith [hle_all (g x - grad_f x)]
  rw [real_inner_self_eq_norm_mul_norm] at h_inner
  have hzero : ‖g x - grad_f x‖ = 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private lemma aestronglyMeasurable_subgradDualNormPenalty_ae {K P : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) :
    ∃ g_meas : EuclideanSpace ℝ (Fin K × Fin P) → EuclideanSpace ℝ (Fin K × Fin P),
      Measurable g_meas ∧
      ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin K × Fin P))),
        (matrixFrobeniusEquiv K P).symm
          (subgradDualNormPenalty e (matrixFrobeniusEquiv K P u)) = g_meas u := by
  let f : EuclideanSpace ℝ (Fin K × Fin P) → ℝ :=
    fun u ↦ dualNormPenalty e (matrixFrobeniusEquiv K P u)
  let g : EuclideanSpace ℝ (Fin K × Fin P) → EuclideanSpace ℝ (Fin K × Fin P) :=
    fun u ↦ (matrixFrobeniusEquiv K P).symm (subgradDualNormPenalty e (matrixFrobeniusEquiv K P u))
  have hsub : ∀ u v, ⟪g u, v - u⟫ ≤ f v - f u := fun u v ↦ by
    rw [← inner_matrixFrobeniusEquiv, (matrixFrobeniusEquiv K P).apply_symm_apply, map_sub]
    exact subgradDualNormPenalty_ineq e _ _
  have hbd : ∃ C : ℝ, ∀ u, ‖g u‖ ≤ C := ⟨dualNormEquivConst e, fun u ↦ by
    dsimp [g]
    rw [(matrixFrobeniusEquiv K P).symm.norm_map]
    exact norm_subgradDualNormPenalty_le e _⟩
  exact aestronglyMeasurable_of_subgrad_bound f g hsub hbd

private lemma aestronglyMeasurable_subgradRobustLoss_ae {K P : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (κ : ℝ) (x_n : E) (y_n : EuclideanSpace ℝ (Fin K)) :
    ∃ (gM_meas : EuclideanSpace ℝ (Fin K × Fin P) × ℝ → EuclideanSpace ℝ (Fin K × Fin P))
      (glam_meas : EuclideanSpace ℝ (Fin K × Fin P) × ℝ → ℝ),
      Measurable gM_meas ∧ Measurable glam_meas ∧
      ∀ᵐ p ∂((volume : Measure (EuclideanSpace ℝ (Fin K × Fin P))).prod (volume : Measure ℝ)),
        (matrixFrobeniusEquiv K P).symm
          (subgradRobustLossM e κ (matrixFrobeniusEquiv K P p.1) x_n y_n p.2) = gM_meas p ∧
        subgradRobustLossLam e κ (matrixFrobeniusEquiv K P p.1) x_n y_n p.2 = glam_meas p := by
  let H := WithLp 2 (EuclideanSpace ℝ (Fin K × Fin P) × ℝ)
  let f : H → ℝ := fun z ↦
    localRobustLoss e κ (matrixFrobeniusEquiv K P (WithLp.ofLp z).1) x_n y_n (WithLp.ofLp z).2
  let g : H → H := fun z ↦
    WithLp.toLp 2
      ((matrixFrobeniusEquiv K P).symm
        (subgradRobustLossM e κ (matrixFrobeniusEquiv K P (WithLp.ofLp z).1) x_n y_n
          (WithLp.ofLp z).2),
       subgradRobustLossLam e κ (matrixFrobeniusEquiv K P (WithLp.ofLp z).1) x_n y_n
         (WithLp.ofLp z).2)
  have hsub : ∀ z₁ z₂ : H, ⟪g z₁, z₂ - z₁⟫ ≤ f z₂ - f z₁ := fun z₁ z₂ ↦ by
    rw [WithLp.prod_inner_apply]
    have h1 : ⟪(WithLp.ofLp (g z₁)).1, (WithLp.ofLp (z₂ - z₁)).1⟫ =
        ⟪subgradRobustLossM e κ (matrixFrobeniusEquiv K P (WithLp.ofLp z₁).1)
          x_n y_n (WithLp.ofLp z₁).2,
          matrixFrobeniusEquiv K P (WithLp.ofLp z₂).1 -
            matrixFrobeniusEquiv K P (WithLp.ofLp z₁).1⟫ := by
      have hsub_fst : (WithLp.ofLp (z₂ - z₁)).1 = (WithLp.ofLp z₂).1 - (WithLp.ofLp z₁).1 := rfl
      rw [hsub_fst, ← map_sub, ← inner_matrixFrobeniusEquiv]
      simp [g]
    have h2 : ⟪(WithLp.ofLp (g z₁)).2, (WithLp.ofLp (z₂ - z₁)).2⟫ =
        subgradRobustLossLam e κ (matrixFrobeniusEquiv K P (WithLp.ofLp z₁).1)
          x_n y_n (WithLp.ofLp z₁).2 * ((WithLp.ofLp z₂).2 - (WithLp.ofLp z₁).2) := by
      have hsub_snd : (WithLp.ofLp (z₂ - z₁)).2 = (WithLp.ofLp z₂).2 - (WithLp.ofLp z₁).2 := rfl
      rw [hsub_snd]
      simp [g, mul_comm]
    rw [h1, h2]
    exact subgradRobustLoss_ineq e κ _ _ x_n y_n _ _
  have hbd : ∃ C : ℝ, ∀ z : H, ‖g z‖ ≤ C :=
    ⟨Real.sqrt 2 * ‖WithLp.toLp 2 (e x_n)‖ + |κ|, fun z ↦ by
      have hnorm : ‖g z‖ ≤ ‖(WithLp.ofLp (g z)).1‖ + ‖(WithLp.ofLp (g z)).2‖ := by
        have h12 : (1 / ENNReal.toReal 2 : ℝ) = 1 / 2 := by norm_num
        rw [WithLp.prod_norm_eq_add (by norm_num), h12]
        simp only [ENNReal.toReal_ofNat]
        have hrpow : (‖WithLp.fst (g z)‖ ^ (2 : ℝ) + ‖WithLp.snd (g z)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
            ((‖(WithLp.ofLp (g z)).1‖ + ‖(WithLp.ofLp (g z)).2‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
          norm_num
          rw [add_sq, sq_abs]
          nlinarith [norm_nonneg (WithLp.fst (g z)), abs_nonneg (WithLp.snd (g z))]
        have hsq : ((‖(WithLp.ofLp (g z)).1‖ + ‖(WithLp.ofLp (g z)).2‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
            ‖(WithLp.ofLp (g z)).1‖ + ‖(WithLp.ofLp (g z)).2‖ := by
          rw [one_div]
          exact Real.rpow_rpow_inv (add_nonneg (norm_nonneg _) (norm_nonneg _)) (y := (2 : ℝ))
            (by norm_num)
        exact hrpow.trans_eq hsq
      refine hnorm.trans (add_le_add ?_ ?_)
      · dsimp [g]
        rw [(matrixFrobeniusEquiv K P).symm.norm_map]
        exact norm_subgradRobustLossM_le e κ _ x_n y_n _
      · change |subgradRobustLossLam e κ (matrixFrobeniusEquiv K P (WithLp.ofLp z).1)
            x_n y_n (WithLp.ofLp z).2| ≤ |κ|
        have hdef : subgradRobustLossLam e κ (matrixFrobeniusEquiv K P (WithLp.ofLp z).1)
            x_n y_n (WithLp.ofLp z).2 =
            if oneHotLabel (robustLossActivePair e κ (matrixFrobeniusEquiv K P (WithLp.ofLp z).1)
              x_n y_n (WithLp.ofLp z).2).1 = y_n then 0 else -κ := rfl
        rw [hdef]
        split_ifs <;> simp⟩
  obtain ⟨g_m, hg_m, hg_ae⟩ := aestronglyMeasurable_of_subgrad_bound f g hsub hbd
  let gm : EuclideanSpace ℝ (Fin K × Fin P) × ℝ →
      WithLp 2 (EuclideanSpace ℝ (Fin K × Fin P) × ℝ) := fun p ↦ g_m (WithLp.toLp 2 p)
  have hgm : Measurable gm := hg_m.comp (by fun_prop)
  refine ⟨fun p ↦ (WithLp.ofLp (gm p)).1, fun p ↦ (WithLp.ofLp (gm p)).2,
    by fun_prop, by fun_prop, ?_⟩
  have mp_toLp : MeasurePreserving (@WithLp.toLp 2 (EuclideanSpace ℝ (Fin K × Fin P) × ℝ))
      ((volume : Measure (EuclideanSpace ℝ (Fin K × Fin P))).prod (volume : Measure ℝ))
      (volume : Measure H) :=
    WithLp.volume_preserving_toLp _ _
  filter_upwards [mp_toLp.quasiMeasurePreserving.ae hg_ae] with p hp
  have h1 : (WithLp.ofLp (g (WithLp.toLp 2 p))).1 = (WithLp.ofLp (gm p)).1 :=
    congrArg (fun z : H ↦ (WithLp.ofLp z).1) hp
  have h2 : (WithLp.ofLp (g (WithLp.toLp 2 p))).2 = (WithLp.ofLp (gm p)).2 :=
    congrArg (fun z : H ↦ (WithLp.ofLp z).2) hp
  exact ⟨h1, h2⟩

private lemma aestronglyMeasurable_subgradRobustLossM_kappa_zero_ae {K P : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (x_n : E) (y_n : EuclideanSpace ℝ (Fin K)) :
    ∃ gM_meas : EuclideanSpace ℝ (Fin K × Fin P) → EuclideanSpace ℝ (Fin K × Fin P),
      Measurable gM_meas ∧
      ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin K × Fin P))),
        (matrixFrobeniusEquiv K P).symm
          (subgradRobustLossM e 0 (matrixFrobeniusEquiv K P u) x_n y_n 0) = gM_meas u := by
  let f : EuclideanSpace ℝ (Fin K × Fin P) → ℝ :=
    fun u ↦ localRobustLoss e 0 (matrixFrobeniusEquiv K P u) x_n y_n 0
  let g : EuclideanSpace ℝ (Fin K × Fin P) → EuclideanSpace ℝ (Fin K × Fin P) :=
    fun u ↦ (matrixFrobeniusEquiv K P).symm
      (subgradRobustLossM e 0 (matrixFrobeniusEquiv K P u) x_n y_n 0)
  have hsub : ∀ u v, ⟪g u, v - u⟫ ≤ f v - f u := fun u v ↦ by
    rw [← inner_matrixFrobeniusEquiv, (matrixFrobeniusEquiv K P).apply_symm_apply, map_sub]
    have h := subgradRobustLoss_ineq e 0 (matrixFrobeniusEquiv K P u)
      (matrixFrobeniusEquiv K P v) x_n y_n 0 0
    simpa using h
  have hbd : ∃ C : ℝ, ∀ u, ‖g u‖ ≤ C := ⟨Real.sqrt 2 * ‖WithLp.toLp 2 (e x_n)‖, fun u ↦ by
    dsimp [g]
    rw [(matrixFrobeniusEquiv K P).symm.norm_map]
    exact norm_subgradRobustLossM_le e 0 _ x_n y_n 0⟩
  exact aestronglyMeasurable_of_subgrad_bound f g hsub hbd

private lemma measure_pi_absolutelyContinuous {n : ℕ} {α : Fin n → Type*}
    {m : ∀ i, MeasurableSpace (α i)} {μ ν : ∀ i, Measure (α i)}
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (h : ∀ i, μ i ≪ ν i) :
    Measure.pi μ ≪ Measure.pi ν := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty μ default, Measure.pi_of_empty ν default]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove α 0
    have mp1 := measurePreserving_piFinSuccAbove μ 0
    have mp2 := measurePreserving_piFinSuccAbove ν 0
    have hprod : (μ 0).prod (Measure.pi fun j ↦ μ (Fin.succAbove 0 j)) ≪
        (ν 0).prod (Measure.pi fun j ↦ ν (Fin.succAbove 0 j)) :=
      (h 0).prod (ih fun j ↦ h (Fin.succAbove 0 j))
    intro s hs
    let t := toMeasurable (Measure.pi ν) s
    have ht_meas : MeasurableSet t := measurableSet_toMeasurable (Measure.pi ν) s
    have ht_zero : (Measure.pi ν) t = 0 := by
      rw [measure_toMeasurable]
      exact hs
    have hpre : ((ν 0).prod (Measure.pi fun j ↦ ν (Fin.succAbove 0 j))) (e.symm ⁻¹' t) = 0 := by
      rw [← Measure.map_apply e.symm.measurable ht_meas, mp2.symm.map_eq, ht_zero]
    have hμt : (Measure.pi μ) t = 0 := by
      rw [← mp1.symm.map_eq, Measure.map_apply e.symm.measurable ht_meas]
      exact hprod hpre
    exact measure_mono_null (subset_toMeasurable (Measure.pi ν) s) hμt

private lemma multivariateGaussian_diag_absolutelyContinuous {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ : σ ≠ 0) :
    ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι)
      ((σ ^ 2) • (1 : Matrix ι ι ℝ)) ≪ (volume : Measure (EuclideanSpace ℝ ι)) := by
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv : v ≠ 0 := by simp [v, hσ]
  have heq : ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι)
      ((σ ^ 2) • (1 : Matrix ι ι ℝ)) =
      (Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 v).map (WithLp.toLp 2) := by
    apply Measure.ext_of_charFun
    ext t
    have hS : ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sq_nonneg σ)
    rw [charFun_multivariateGaussian hS]
    have hmap : charFun
        ((Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 v).map (WithLp.toLp 2)) t =
        ∏ i : ι, charFun (ProbabilityTheory.gaussianReal 0 v) (t i) := by
      rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
      have hexp : (fun y : ι → ℝ ↦
          Complex.exp (⟪WithLp.toLp 2 y, t⟫ * Complex.I)) =
          fun y : ι → ℝ ↦ ∏ i : ι, Complex.exp ((y i * t.ofLp i) * Complex.I) := by
        ext y
        rw [← Complex.exp_sum Finset.univ]
        congr 1
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
          Complex.ofReal_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hprod := MeasureTheory.integral_fintype_prod_eq_prod
        (fun i (y : ℝ) ↦ Complex.exp ((y * t.ofLp i) * Complex.I))
        (μ := fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 v)
      rw [hexp, hprod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [charFun_apply]
      congr 1
      ext y
      simp [mul_comm]
    rw [hmap]
    simp_rw [charFun_gaussianReal, ← Complex.exp_sum Finset.univ]
    congr 1
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, dotProduct, v,
      Real.coe_toNNReal _ (sq_nonneg _), Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq]
  have hpi : (Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 v) ≪
      (volume : Measure (ι → ℝ)) := by
    let e_fin := (Fintype.equivFin ι).symm
    have mp_g :=
      measurePreserving_piCongrLeft (fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 v) e_fin
    have mp_v := measurePreserving_piCongrLeft (fun _ : ι ↦ (volume : Measure ℝ)) e_fin
    have hfin : (Measure.pi fun _ : Fin (Fintype.card ι) ↦ ProbabilityTheory.gaussianReal 0 v) ≪
        Measure.pi fun _ : Fin (Fintype.card ι) ↦ (volume : Measure ℝ) :=
      measure_pi_absolutelyContinuous fun _ ↦ gaussianReal_absolutelyContinuous 0 hv
    have hpi_fin : (Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 v) ≪
        Measure.pi fun _ : ι ↦ (volume : Measure ℝ) := by
      rw [← mp_g.map_eq, ← mp_v.map_eq]
      exact hfin.map (by fun_prop)
    have hvol : (Measure.pi fun _ : ι ↦ (volume : Measure ℝ)) = (volume : Measure (ι → ℝ)) := rfl
    rwa [hvol] at hpi_fin
  have mp_toLp : MeasurePreserving (@WithLp.toLp 2 (ι → ℝ)) (volume : Measure (ι → ℝ))
      (volume : Measure (EuclideanSpace ℝ ι)) :=
    PiLp.volume_preserving_toLp ι
  rw [← mp_toLp.map_eq]
  exact hpi.map (by fun_prop)

private lemma ae_comp_add_of_ae_eq {Ω U W : Type*} {mΩ : MeasurableSpace Ω}
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    [AddCommGroup U] [MeasurableSpace U] [MeasurableAdd₂ U]
    {μ₀ : Measure U} [Measure.IsAddLeftInvariant μ₀]
    {X_det ξ : Ω → U} (hind : IndepFun X_det ξ P_meas)
    (hX : AEMeasurable X_det P_meas) (hξ : AEMeasurable ξ P_meas)
    (hac : P_meas.map ξ ≪ μ₀)
    {F F_meas : U → W} (hF_ae : ∀ᵐ u ∂μ₀, F u = F_meas u) :
    ∀ᵐ ω ∂P_meas, F (X_det ω + ξ ω) = F_meas (X_det ω + ξ ω) := by
  let N : Set U := toMeasurable μ₀ {u : U | F u ≠ F_meas u}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable μ₀ _
  have hN_zero : μ₀ N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hF_ae
  let X' := hX.mk X_det
  let ξ' := hξ.mk ξ
  have hX'_meas : Measurable X' := hX.measurable_mk
  have hξ'_meas : Measurable ξ' := hξ.measurable_mk
  have hind' : IndepFun X' ξ' P_meas :=
    hind.congr hX.ae_eq_mk hξ.ae_eq_mk
  have hmap_prod : P_meas.map (fun ω ↦ (X' ω, ξ' ω)) =
      (P_meas.map X').prod (P_meas.map ξ') :=
    (indepFun_iff_map_prod_eq_prod_map_map hX'_meas.aemeasurable hξ'_meas.aemeasurable).mp hind'
  let S_prod : Set (U × U) := {p : U × U | p.1 + p.2 ∈ N}
  have hS_meas : MeasurableSet S_prod :=
    hN_meas.preimage (measurable_fst.add measurable_snd)
  have hprod_zero : ((P_meas.map X').prod (P_meas.map ξ')) S_prod = 0 := by
    rw [Measure.prod_apply hS_meas]
    have hzero_fun : (fun x : U ↦ (P_meas.map ξ') (Prod.mk x ⁻¹' S_prod)) = 0 := by
      ext x
      have hpre_eq : Prod.mk x ⁻¹' S_prod = (-x) +ᵥ N := by
        ext y
        simp only [S_prod, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_vadd_set_iff_neg_vadd_mem,
          neg_neg, vadd_eq_add]
      rw [hpre_eq, Pi.zero_apply]
      have hξ'_eq : P_meas.map ξ' = P_meas.map ξ := Measure.map_congr hξ.ae_eq_mk.symm
      rw [hξ'_eq]
      exact hac (by simpa [measure_vadd] using hN_zero)
    rw [hzero_fun]
    exact lintegral_zero
  have hP_zero : P_meas {ω | X' ω + ξ' ω ∈ N} = 0 := by
    have hpre : {ω | X' ω + ξ' ω ∈ N} = (fun ω ↦ (X' ω, ξ' ω)) ⁻¹' S_prod := rfl
    rw [hpre, ← Measure.map_apply (hX'_meas.prodMk hξ'_meas) hS_meas, hmap_prod, hprod_zero]
  have hae_not_mem : ∀ᵐ ω ∂P_meas, X_det ω + ξ ω ∉ N := by
    have h1 : ∀ᵐ ω ∂P_meas, X' ω + ξ' ω ∉ N := ae_iff.mpr (by simpa using hP_zero)
    filter_upwards [h1, hX.ae_eq_mk, hξ.ae_eq_mk] with ω hN hx hxi
    rwa [hx, hxi]
  filter_upwards [hae_not_mem] with ω hω
  by_contra hne
  exact hω (subset_toMeasurable μ₀ {u : U | F u ≠ F_meas u} hne)

private lemma aestronglyMeasurable_bertsekas_succ {G K P T : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r : Fin G → ℝ) (κ γ ρ : ℝ) (η ν α : Fin G → ℝ) (N : Fin G → ℕ)
    (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    {σ_M σ_lam : Fin G → ℝ} (hσM : ∀ g : Fin G, σ_M g ≠ 0) (m_fin : Fin T) (g : Fin G)
    (hm_Mt : AEStronglyMeasurable (fun ω : ConvergenceTraceSpace G K P T ↦
      (matrixFrobeniusEquiv K P).symm
        ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω)
          (m_fin.1 + 1)).MTilde g))
      (traceMeasure G K P T σ_M σ_lam))
    (hm_lt : AEStronglyMeasurable (fun ω : ConvergenceTraceSpace G K P T ↦
      (dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω)
        (m_fin.1 + 1)).lamTilde g)
      (traceMeasure G K P T σ_M σ_lam))
    (hm_tau : AEStronglyMeasurable (fun ω : ConvergenceTraceSpace G K P T ↦
      (dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω)
        (m_fin.1 + 1)).tau g)
      (traceMeasure G K P T σ_M σ_lam)) :
    let st_s := fun ω : ConvergenceTraceSpace G K P T ↦
      dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) (m_fin.1 + 1)
    AEStronglyMeasurable (fun ω ↦ (matrixFrobeniusEquiv K P).symm
      (subgradBertsekasM e γ ((st_s ω).tau g) ((st_s ω).MTilde g) ((st_s ω).lamTilde g)))
      (traceMeasure G K P T σ_M σ_lam) ∧
    AEStronglyMeasurable (fun ω ↦ subgradBertsekasLam e γ
      ((st_s ω).tau g) ((st_s ω).MTilde g) ((st_s ω).lamTilde g))
      (traceMeasure G K P T σ_M σ_lam) := by
  let P_tr := traceMeasure G K P T σ_M σ_lam
  let st_m := fun ω : ConvergenceTraceSpace G K P T ↦
    dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) m_fin.1
  let st_s := fun ω : ConvergenceTraceSpace G K P T ↦
    dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) (m_fin.1 + 1)
  let u_det : ConvergenceTraceSpace G K P T → EuclideanSpace ℝ (Fin K × Fin P) := fun ω ↦
    (matrixFrobeniusEquiv K P).symm (dpClientUpdateM e κ γ ρ (η g) (samples g)
      (st_m ω).M ((st_m ω).MTilde g) ((st_m ω).lamTilde g) ((st_m ω).mu g) ((st_m ω).tau g))
  let u_noise : ConvergenceTraceSpace G K P T → EuclideanSpace ℝ (Fin K × Fin P) :=
    fun ω ↦ (ω m_fin).1 g
  have hu_sum_eq : ∀ ω, u_det ω + u_noise ω =
      (matrixFrobeniusEquiv K P).symm ((st_s ω).MTilde g) := fun ω ↦ by
    have hstep : (st_s ω).MTilde g = dpClientUpdateM e κ γ ρ (η g) (samples g)
        (st_m ω).M ((st_m ω).MTilde g) ((st_m ω).lamTilde g) ((st_m ω).mu g)
        ((st_m ω).tau g) + traceXi ω m_fin.1 g :=
      dpFedDROStep_M_tilde e r κ γ ρ η ν α N samples
        (st_m ω) (traceXi ω m_fin.1) (traceZeta ω m_fin.1) g
    have hxi : u_noise ω = (matrixFrobeniusEquiv K P).symm (traceXi ω m_fin.1 g) := by
      ext p
      exact (congrArg (fun M : Matrix (Fin K) (Fin P) ℝ ↦ M p.1 p.2)
        (traceXi_apply_lt ω m_fin g)).symm
    rw [hstep, LinearIsometryEquiv.map_add, hxi]
  have hu_det_meas : AEStronglyMeasurable u_det P_tr := by
    have hsub : u_det = fun ω ↦
        (matrixFrobeniusEquiv K P).symm ((st_s ω).MTilde g) - u_noise ω := by
      ext ω; rw [← hu_sum_eq ω, add_sub_cancel_right]
    rw [hsub]; exact hm_Mt.sub (by fun_prop)
  have hu_det_dep : ∀ ω₁ ω₂ : ConvergenceTraceSpace G K P T,
      (∀ s : Fin T, s.1 < m_fin.1 → ω₁ s = ω₂ s) → u_det ω₁ = u_det ω₂ := fun ω₁ ω₂ hs ↦ by
    dsimp [u_det, st_m]
    rw [dpFedDROTrace_trace_eq_of_eq_lt e r κ γ ρ η ν α N samples m_fin hs]
  have hu_noise_meas : Measurable u_noise := by fun_prop
  have hind_u : IndepFun u_det u_noise P_tr :=
    (indepFun_past_traceRound σ_M σ_lam m_fin hu_det_meas hu_det_dep).comp measurable_id
      ((continuous_apply g).comp continuous_fst).measurable
  have hac_u : P_tr.map u_noise ≪ (volume : Measure (EuclideanSpace ℝ (Fin K × Fin P))) := by
    rw [(measurePreserving_traceVec σ_M σ_lam m_fin g).map_eq]
    exact multivariateGaussian_diag_absolutelyContinuous (hσM g)
  obtain ⟨gφ_m, hgφ_m, hgφ_ae⟩ := aestronglyMeasurable_subgradDualNormPenalty_ae (K := K) e
  have hsub_phi_ae : (fun ω ↦ (matrixFrobeniusEquiv K P).symm
      (subgradDualNormPenalty e ((st_s ω).MTilde g))) =ᵐ[P_tr]
      (fun ω ↦ gφ_m (u_det ω + u_noise ω)) := by
    filter_upwards [ae_comp_add_of_ae_eq hind_u hu_det_meas.aemeasurable
      hu_noise_meas.aemeasurable hac_u hgφ_ae] with ω hω
    have hmat : matrixFrobeniusEquiv K P (u_det ω + u_noise ω) = (st_s ω).MTilde g := by
      rw [hu_sum_eq ω, (matrixFrobeniusEquiv K P).apply_symm_apply]
    rwa [← hmat]
  have hsub_phi_meas : AEStronglyMeasurable (fun ω ↦ (matrixFrobeniusEquiv K P).symm
      (subgradDualNormPenalty e ((st_s ω).MTilde g))) P_tr :=
    AEStronglyMeasurable.congr
      (hgφ_m.comp_aemeasurable
        (hu_det_meas.aemeasurable.add hu_noise_meas.aemeasurable)).aestronglyMeasurable
      hsub_phi_ae.symm
  have hcont_tau : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin K × Fin P) × ℝ ↦
      max 0 (q.1 + γ * (dualNormPenalty e (matrixFrobeniusEquiv K P q.2.1) - q.2.2))) :=
    continuous_const.max (continuous_fst.add (continuous_const.mul
      (((continuous_dualNormPenalty_euclid e).comp (continuous_fst.comp continuous_snd)).sub
        (continuous_snd.comp continuous_snd))))
  have hbert_coeff_meas : AEStronglyMeasurable (fun ω ↦ max 0
      ((st_s ω).tau g + γ * (dualNormPenalty e (matrixFrobeniusEquiv K P
        ((matrixFrobeniusEquiv K P).symm ((st_s ω).MTilde g))) -
        (st_s ω).lamTilde g))) P_tr :=
    hcont_tau.comp_aestronglyMeasurable (hm_tau.prodMk (hm_Mt.prodMk hm_lt))
  refine ⟨?_, ?_⟩
  · have heq : (fun ω ↦ (matrixFrobeniusEquiv K P).symm
        (subgradBertsekasM e γ ((st_s ω).tau g) ((st_s ω).MTilde g)
          ((st_s ω).lamTilde g))) =
        fun ω ↦ max 0 ((st_s ω).tau g + γ * (dualNormPenalty e (matrixFrobeniusEquiv K P
          ((matrixFrobeniusEquiv K P).symm ((st_s ω).MTilde g))) -
          (st_s ω).lamTilde g)) •
          (matrixFrobeniusEquiv K P).symm
            (subgradDualNormPenalty e ((st_s ω).MTilde g)) := by
      ext ω p
      have hdef : subgradBertsekasM e γ ((st_s ω).tau g) ((st_s ω).MTilde g)
          ((st_s ω).lamTilde g) =
          max 0 ((st_s ω).tau g + γ * (dualNormPenalty e ((st_s ω).MTilde g) -
            (st_s ω).lamTilde g)) •
            subgradDualNormPenalty e ((st_s ω).MTilde g) := rfl
      rw [hdef]; simp
    rw [heq]; exact hbert_coeff_meas.smul hsub_phi_meas
  · have heq : (fun ω ↦ subgradBertsekasLam e γ ((st_s ω).tau g) ((st_s ω).MTilde g)
        ((st_s ω).lamTilde g)) =
        fun ω ↦ -max 0 ((st_s ω).tau g + γ * (dualNormPenalty e (matrixFrobeniusEquiv K P
          ((matrixFrobeniusEquiv K P).symm ((st_s ω).MTilde g))) -
          (st_s ω).lamTilde g)) := by
      ext ω
      have hdef : subgradBertsekasLam e γ ((st_s ω).tau g) ((st_s ω).lamTilde g
          |> fun _ ↦ ((st_s ω).MTilde g)) ((st_s ω).lamTilde g) =
          -max 0 ((st_s ω).tau g + γ * (dualNormPenalty e ((st_s ω).MTilde g) -
            (st_s ω).lamTilde g)) := rfl
      rw [hdef]; simp
    rw [heq]; exact hbert_coeff_meas.neg

/-- Almost-everywhere strong measurability (`AEStronglyMeasurable`) of all iterates (with
matrix coordinates represented via `(matrixFrobeniusEquiv K P).symm`) along the canonical `T`-round
Gaussian trajectory `dpFedDROTrace` under `traceMeasure`. -/
theorem aestronglyMeasurable_dpFedDROTrace {G K P T : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r : Fin G → ℝ) (κ γ ρ : ℝ) (η ν α : Fin G → ℝ) (N : Fin G → ℕ)
    (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    {σ_M σ_lam : Fin G → ℝ} (hσM : ∀ g : Fin G, σ_M g ≠ 0)
    (hσlam : κ = 0 ∨ ∀ g : Fin G, σ_lam g ≠ 0) :
    ∀ k : ℕ, k ≤ T →
      AEStronglyMeasurable
        (fun ω : ConvergenceTraceSpace G K P T ↦ (matrixFrobeniusEquiv K P).symm
          (dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).M)
        (traceMeasure G K P T σ_M σ_lam) ∧
      (∀ g : Fin G,
        AEStronglyMeasurable
          (fun ω : ConvergenceTraceSpace G K P T ↦ (matrixFrobeniusEquiv K P).symm
            ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).MTilde g))
          (traceMeasure G K P T σ_M σ_lam) ∧
        AEStronglyMeasurable
          (fun ω : ConvergenceTraceSpace G K P T ↦
            (dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).lamTilde g)
          (traceMeasure G K P T σ_M σ_lam) ∧
        AEStronglyMeasurable
          (fun ω : ConvergenceTraceSpace G K P T ↦ (matrixFrobeniusEquiv K P).symm
            ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).mu g))
          (traceMeasure G K P T σ_M σ_lam) ∧
        AEStronglyMeasurable
          (fun ω : ConvergenceTraceSpace G K P T ↦
            (dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).tau g)
          (traceMeasure G K P T σ_M σ_lam)) := by
  let P_tr := traceMeasure G K P T σ_M σ_lam
  have hdual_cont : Continuous (fun u : EuclideanSpace ℝ (Fin K × Fin P) ↦
      dualNormPenalty e (matrixFrobeniusEquiv K P u)) :=
    continuous_dualNormPenalty_euclid e
  have hcont_tau : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin K × Fin P) × ℝ ↦
      max 0 (q.1 + γ * (dualNormPenalty e (matrixFrobeniusEquiv K P q.2.1) - q.2.2))) :=
    continuous_const.max (continuous_fst.add (continuous_const.mul
      ((hdual_cont.comp (continuous_fst.comp continuous_snd)).sub
        (continuous_snd.comp continuous_snd))))
  intro k hk
  induction k with
  | zero =>
    simp only [dpFedDROTrace_zero]
    refine ⟨aestronglyMeasurable_const, fun g ↦ ⟨aestronglyMeasurable_const,
      aestronglyMeasurable_const, aestronglyMeasurable_const, aestronglyMeasurable_const⟩⟩
  | succ k ih =>
    obtain ⟨ih_M, ih_g⟩ := ih (Nat.le_of_succ_le hk)
    let k_fin : Fin T := ⟨k, hk⟩
    have hξ_meas : ∀ g : Fin G, AEStronglyMeasurable
        (fun ω : ConvergenceTraceSpace G K P T ↦
          (matrixFrobeniusEquiv K P).symm (traceXi ω k g)) P_tr := fun g ↦
      (memLp_two_traceXi_euclid σ_M σ_lam k_fin g).aestronglyMeasurable
    have hζ_meas : ∀ g : Fin G, AEStronglyMeasurable
        (fun ω : ConvergenceTraceSpace G K P T ↦ traceZeta ω k g) P_tr := fun g ↦
      (memLp_two_traceZeta σ_M σ_lam k_fin g).aestronglyMeasurable
    have hsubgrad_meas : ∀ g : Fin G,
        AEStronglyMeasurable (fun ω : ConvergenceTraceSpace G K P T ↦
          (matrixFrobeniusEquiv K P).symm (subgradNonsmoothM e κ γ (samples g)
            ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).tau g)
            ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).MTilde g)
            ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).lamTilde g)))
          P_tr ∧
        AEStronglyMeasurable (fun ω : ConvergenceTraceSpace G K P T ↦
          subgradNonsmoothLam e κ γ (samples g)
            ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).tau g)
            ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).MTilde g)
            ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).lamTilde g))
          P_tr := fun g ↦ by
      cases k with
      | zero =>
        simp only [dpFedDROTrace_zero]
        exact ⟨aestronglyMeasurable_const, aestronglyMeasurable_const⟩
      | succ m =>
        let m_fin : Fin T := ⟨m, Nat.lt_of_succ_lt hk⟩
        let st_m := fun ω : ConvergenceTraceSpace G K P T ↦
          dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) m
        let st_s := fun ω : ConvergenceTraceSpace G K P T ↦
          dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) (m + 1)
        let u_det : ConvergenceTraceSpace G K P T → EuclideanSpace ℝ (Fin K × Fin P) := fun ω ↦
          (matrixFrobeniusEquiv K P).symm (dpClientUpdateM e κ γ ρ (η g) (samples g)
            (st_m ω).M ((st_m ω).MTilde g) ((st_m ω).lamTilde g) ((st_m ω).mu g) ((st_m ω).tau g))
        let lam_det : ConvergenceTraceSpace G K P T → ℝ := fun ω ↦
          dpClientUpdateLam e (r g) κ γ (ν g) (samples g)
            ((st_m ω).MTilde g) ((st_m ω).lamTilde g) ((st_m ω).tau g)
        let u_noise : ConvergenceTraceSpace G K P T → EuclideanSpace ℝ (Fin K × Fin P) :=
          fun ω ↦ (ω m_fin).1 g
        have hu_sum_eq : ∀ ω, u_det ω + u_noise ω =
            (matrixFrobeniusEquiv K P).symm ((st_s ω).MTilde g) := fun ω ↦ by
          have hstep : (st_s ω).MTilde g = dpClientUpdateM e κ γ ρ (η g) (samples g)
              (st_m ω).M ((st_m ω).MTilde g) ((st_m ω).lamTilde g) ((st_m ω).mu g)
              ((st_m ω).tau g) + traceXi ω m g :=
            dpFedDROStep_M_tilde e r κ γ ρ η ν α N samples (st_m ω) (traceXi ω m) (traceZeta ω m) g
          have hxi : u_noise ω = (matrixFrobeniusEquiv K P).symm (traceXi ω m g) := by
            ext p
            exact (congrArg (fun M : Matrix (Fin K) (Fin P) ℝ ↦ M p.1 p.2)
              (traceXi_apply_lt ω m_fin g)).symm
          rw [hstep, LinearIsometryEquiv.map_add, hxi]
        have hlam_sum_eq : ∀ ω, lam_det ω + (ω m_fin).2 g = (st_s ω).lamTilde g := fun ω ↦ by
          have hstep : (st_s ω).lamTilde g = dpClientUpdateLam e (r g) κ γ (ν g) (samples g)
              ((st_m ω).MTilde g) ((st_m ω).lamTilde g) ((st_m ω).tau g) + traceZeta ω m g :=
            dpFedDROStep_lam_tilde e r κ γ ρ η ν α N samples
              (st_m ω) (traceXi ω m) (traceZeta ω m) g
          rw [hstep]
          exact congrArg (_ + ·) (traceZeta_apply_lt ω m_fin g).symm
        have hu_det_meas : AEStronglyMeasurable u_det P_tr := by
          have hsub : u_det = fun ω ↦
              (matrixFrobeniusEquiv K P).symm ((st_s ω).MTilde g) - u_noise ω := by
            ext ω
            rw [← hu_sum_eq ω, add_sub_cancel_right]
          rw [hsub]
          exact (ih_g g).1.sub (by fun_prop)
        have hlam_det_meas : AEStronglyMeasurable lam_det P_tr := by
          have hsub : lam_det = fun ω ↦ (st_s ω).lamTilde g - traceZeta ω m g := by
            ext ω
            have h1 := hlam_sum_eq ω
            rw [← traceZeta_apply_lt ω m_fin g] at h1
            rw [← h1, add_sub_cancel_right]
          rw [hsub]
          exact (ih_g g).2.1.sub (memLp_two_traceZeta σ_M σ_lam m_fin g).aestronglyMeasurable
        have hu_det_dep : ∀ ω₁ ω₂ : ConvergenceTraceSpace G K P T,
            (∀ s : Fin T, s.1 < m_fin.1 → ω₁ s = ω₂ s) → u_det ω₁ = u_det ω₂ := fun ω₁ ω₂ hs ↦ by
          have hst := dpFedDROTrace_trace_eq_of_eq_lt e r κ γ ρ η ν α N samples m_fin hs
          dsimp [u_det, st_m]
          rw [hst]
        have hlam_det_dep : ∀ ω₁ ω₂ : ConvergenceTraceSpace G K P T,
            (∀ s : Fin T, s.1 < m_fin.1 → ω₁ s = ω₂ s) → lam_det ω₁ = lam_det ω₂ :=
          fun ω₁ ω₂ hs ↦ by
            have hst := dpFedDROTrace_trace_eq_of_eq_lt e r κ γ ρ η ν α N samples m_fin hs
            dsimp [lam_det, st_m]
            rw [hst]
        have hu_noise_meas : Measurable u_noise := by fun_prop
        have hind_u : IndepFun u_det u_noise P_tr := by
          have hind_round := indepFun_past_traceRound σ_M σ_lam m_fin hu_det_meas hu_det_dep
          exact hind_round.comp measurable_id ((continuous_apply g).comp continuous_fst).measurable
        have hac_u : P_tr.map u_noise ≪ (volume : Measure (EuclideanSpace ℝ (Fin K × Fin P))) := by
          rw [(measurePreserving_traceVec σ_M σ_lam m_fin g).map_eq]
          exact multivariateGaussian_diag_absolutelyContinuous (hσM g)
        obtain ⟨hbert_M_meas, hbert_lam_meas⟩ := aestronglyMeasurable_bertsekas_succ e r κ γ ρ
          η ν α N samples hσM m_fin g (ih_g g).1 (ih_g g).2.1 (ih_g g).2.2.2
        have hloss_meas : ∀ n : Fin (N g),
            AEStronglyMeasurable (fun ω ↦ (matrixFrobeniusEquiv K P).symm (subgradRobustLossM e κ
              ((st_s ω).MTilde g) (samples g n).1 (samples g n).2 ((st_s ω).lamTilde g))) P_tr ∧
            AEStronglyMeasurable (fun ω ↦ subgradRobustLossLam e κ
              ((st_s ω).MTilde g) (samples g n).1 (samples g n).2 ((st_s ω).lamTilde g))
              P_tr := fun n ↦ by
          rcases hσlam with rfl | hσlam_pos
          · have hlam0 : (fun ω ↦ subgradRobustLossLam e 0 ((st_s ω).MTilde g)
                (samples g n).1 (samples g n).2 ((st_s ω).lamTilde g)) = fun _ ↦ 0 := by
              ext ω
              have hdef : subgradRobustLossLam e 0 ((st_s ω).MTilde g)
                  (samples g n).1 (samples g n).2 ((st_s ω).lamTilde g) =
                  if oneHotLabel (robustLossActivePair e 0 ((st_s ω).MTilde g)
                    (samples g n).1 (samples g n).2 ((st_s ω).lamTilde g)).1 =
                    (samples g n).2 then 0 else -(0 : ℝ) := rfl
              rw [hdef]
              split_ifs <;> simp
            refine ⟨?_, hlam0 ▸ aestronglyMeasurable_const⟩
            obtain ⟨gM_m, hgM_m, hgM_ae⟩ :=
              aestronglyMeasurable_subgradRobustLossM_kappa_zero_ae (K := K) e
                (samples g n).1 (samples g n).2
            have hae := ae_comp_add_of_ae_eq hind_u hu_det_meas.aemeasurable
              hu_noise_meas.aemeasurable hac_u hgM_ae
            have hM_eq : (fun ω ↦ (matrixFrobeniusEquiv K P).symm (subgradRobustLossM e 0
                ((st_s ω).MTilde g) (samples g n).1 (samples g n).2
                  ((st_s ω).lamTilde g))) =ᵐ[P_tr]
                fun ω ↦ gM_m (u_det ω + u_noise ω) := by
              filter_upwards [hae] with ω hω
              have hmat : matrixFrobeniusEquiv K P (u_det ω + u_noise ω) = (st_s ω).MTilde g := by
                rw [hu_sum_eq ω, (matrixFrobeniusEquiv K P).apply_symm_apply]
              have hpair_def : ∀ (M : Matrix (Fin K) (Fin P) ℝ) (lam : ℝ),
                  robustLossActivePair e 0 M (samples g n).1 (samples g n).2 lam =
                  Classical.choose (Finset.exists_max_image Finset.univ
                    (fun q : Fin K × Fin K ↦
                      (M *ᵥ e (samples g n).1) q.2 - (M *ᵥ e (samples g n).1) q.1 +
                        (if q.2 = q.1 then (0 : ℝ) else 1) -
                        (if oneHotLabel q.1 = (samples g n).2 then 0 else 0 * lam))
                    Finset.univ_nonempty) :=
                fun _ _ ↦ rfl
              have hpair_eq : robustLossActivePair e 0 ((st_s ω).MTilde g)
                  (samples g n).1 (samples g n).2 ((st_s ω).lamTilde g) =
                  robustLossActivePair e 0 (matrixFrobeniusEquiv K P (u_det ω + u_noise ω))
                    (samples g n).1 (samples g n).2 0 := by
                rw [hpair_def, hpair_def, hmat]
                congr 2
                ext q
                simp
              have hsubM_def : ∀ (M : Matrix (Fin K) (Fin P) ℝ) (lam : ℝ),
                  subgradRobustLossM e 0 M (samples g n).1 (samples g n).2 lam =
                  let p := robustLossActivePair e 0 M (samples g n).1 (samples g n).2 lam
                  Matrix.vecMulVec (oneHotLabel p.2 - oneHotLabel p.1).ofLp (e (samples g n).1) :=
                fun _ _ ↦ rfl
              have hsubM_eq : subgradRobustLossM e 0 ((st_s ω).MTilde g)
                  (samples g n).1 (samples g n).2 ((st_s ω).lamTilde g) =
                  subgradRobustLossM e 0 (matrixFrobeniusEquiv K P (u_det ω + u_noise ω))
                    (samples g n).1 (samples g n).2 0 := by
                rw [hsubM_def, hsubM_def, hpair_eq]
              exact (congrArg (matrixFrobeniusEquiv K P).symm hsubM_eq).trans hω
            refine AEStronglyMeasurable.congr ?_ hM_eq.symm
            exact (hgM_m.comp_aemeasurable
              (hu_det_meas.aemeasurable.add hu_noise_meas.aemeasurable)).aestronglyMeasurable
          · let p_det : ConvergenceTraceSpace G K P T → EuclideanSpace ℝ (Fin K × Fin P) × ℝ :=
              fun ω ↦ (u_det ω, lam_det ω)
            let p_noise : ConvergenceTraceSpace G K P T → EuclideanSpace ℝ (Fin K × Fin P) × ℝ :=
              fun ω ↦ ((ω m_fin).1 g, (ω m_fin).2 g)
            have hp_det_meas : AEStronglyMeasurable p_det P_tr := hu_det_meas.prodMk hlam_det_meas
            have hp_noise_meas : Measurable p_noise := by fun_prop
            have hind_p : IndepFun p_det p_noise P_tr := by
              have hind_round := indepFun_past_traceRound σ_M σ_lam m_fin hp_det_meas
                (fun ω₁ ω₂ hs ↦ by simp [p_det, hu_det_dep ω₁ ω₂ hs, hlam_det_dep ω₁ ω₂ hs])
              exact hind_round.comp measurable_id
                (((continuous_apply g).comp continuous_fst).prodMk
                  ((continuous_apply g).comp continuous_snd)).measurable
            have hac_p : P_tr.map p_noise ≪
                ((volume : Measure (EuclideanSpace ℝ (Fin K × Fin P))).prod
                  (volume : Measure ℝ)) := by
              have mp_p : MeasurePreserving p_noise P_tr
                  ((ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin K × Fin P))
                    ((σ_M g ^ 2) • (1 : Matrix (Fin K × Fin P) (Fin K × Fin P) ℝ))).prod
                    (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ_lam g ^ 2)))) := by
                have mp_r := measurePreserving_traceRound (K := K) (P := P) σ_M σ_lam m_fin
                have mp_prod : MeasurePreserving
                    (fun r : ConvergenceRoundSpace G K P ↦ (r.1 g, r.2 g))
                    (roundMeasure G K P σ_M σ_lam)
                    ((ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin K × Fin P))
                      ((σ_M g ^ 2) • (1 : Matrix (Fin K × Fin P) (Fin K × Fin P) ℝ))).prod
                      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ_lam g ^ 2)))) :=
                  (measurePreserving_eval _ g).prod (measurePreserving_eval _ g)
                exact mp_prod.comp mp_r
              rw [mp_p.map_eq]
              have hv_lam : Real.toNNReal (σ_lam g ^ 2) ≠ 0 := by
                simp [hσlam_pos g]
              exact (multivariateGaussian_diag_absolutelyContinuous (hσM g)).prod
                (gaussianReal_absolutelyContinuous 0 hv_lam)
            obtain ⟨gM_m, glam_m, hgM_m, hglam_m, hg_ae⟩ :=
              aestronglyMeasurable_subgradRobustLoss_ae (K := K) e κ (samples g n).1 (samples g n).2
            have haeM := ae_comp_add_of_ae_eq hind_p hp_det_meas.aemeasurable
              hp_noise_meas.aemeasurable hac_p (hg_ae.mono fun p hp ↦ hp.1)
            have haelam := ae_comp_add_of_ae_eq hind_p hp_det_meas.aemeasurable
              hp_noise_meas.aemeasurable hac_p (hg_ae.mono fun p hp ↦ hp.2)
            have hM_eq : (fun ω ↦ (matrixFrobeniusEquiv K P).symm (subgradRobustLossM e κ
                ((st_s ω).MTilde g) (samples g n).1 (samples g n).2
                  ((st_s ω).lamTilde g))) =ᵐ[P_tr]
                fun ω ↦ gM_m (p_det ω + p_noise ω) := by
              filter_upwards [haeM] with ω hω
              have hp1 : matrixFrobeniusEquiv K P (p_det ω + p_noise ω).1 = (st_s ω).MTilde g := by
                change matrixFrobeniusEquiv K P (u_det ω + u_noise ω) = (st_s ω).MTilde g
                rw [hu_sum_eq ω, (matrixFrobeniusEquiv K P).apply_symm_apply]
              have hp2 : (p_det ω + p_noise ω).2 = (st_s ω).lamTilde g :=
                hlam_sum_eq ω
              rwa [← hp1, ← hp2]
            have hlam_eq : (fun ω ↦ subgradRobustLossLam e κ ((st_s ω).MTilde g)
                (samples g n).1 (samples g n).2 ((st_s ω).lamTilde g)) =ᵐ[P_tr]
                fun ω ↦ glam_m (p_det ω + p_noise ω) := by
              filter_upwards [haelam] with ω hω
              have hp1 : matrixFrobeniusEquiv K P (p_det ω + p_noise ω).1 = (st_s ω).MTilde g := by
                change matrixFrobeniusEquiv K P (u_det ω + u_noise ω) = (st_s ω).MTilde g
                rw [hu_sum_eq ω, (matrixFrobeniusEquiv K P).apply_symm_apply]
              have hp2 : (p_det ω + p_noise ω).2 = (st_s ω).lamTilde g :=
                hlam_sum_eq ω
              rwa [← hp1, ← hp2]
            exact ⟨AEStronglyMeasurable.congr
                (hgM_m.comp_aemeasurable
                  (hp_det_meas.aemeasurable.add hp_noise_meas.aemeasurable)).aestronglyMeasurable
                hM_eq.symm,
              AEStronglyMeasurable.congr
                (hglam_m.comp_aemeasurable
                  (hp_det_meas.aemeasurable.add hp_noise_meas.aemeasurable)).aestronglyMeasurable
                hlam_eq.symm⟩
        refine ⟨?_, ?_⟩
        · have heq : (fun ω ↦ (matrixFrobeniusEquiv K P).symm (subgradNonsmoothM e κ γ (samples g)
              ((st_s ω).tau g) ((st_s ω).MTilde g) ((st_s ω).lamTilde g))) =
              fun ω ↦ ((N g : ℝ)⁻¹ • ∑ n : Fin (N g), (matrixFrobeniusEquiv K P).symm
                (subgradRobustLossM e κ ((st_s ω).MTilde g) (samples g n).1 (samples g n).2
                  ((st_s ω).lamTilde g))) +
                (matrixFrobeniusEquiv K P).symm (subgradBertsekasM e γ
                  ((st_s ω).tau g) ((st_s ω).MTilde g) ((st_s ω).lamTilde g)) := by
            ext ω p
            have hdef : subgradNonsmoothM e κ γ (samples g) ((st_s ω).tau g)
                ((st_s ω).MTilde g) ((st_s ω).lamTilde g) =
                (N g : ℝ)⁻¹ • (∑ n : Fin (N g), subgradRobustLossM e κ ((st_s ω).MTilde g)
                  (samples g n).1 (samples g n).2 ((st_s ω).lamTilde g)) +
                  subgradBertsekasM e γ ((st_s ω).tau g) ((st_s ω).MTilde g)
                    ((st_s ω).lamTilde g) := rfl
            rw [hdef]
            simp
          rw [heq]
          exact ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun n _ ↦
            (hloss_meas n).1).const_smul ((N g : ℝ)⁻¹)).add hbert_M_meas
        · exact ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun n _ ↦
            (hloss_meas n).2).const_mul ((N g : ℝ)⁻¹)).add hbert_lam_meas
    have hM_tilde_next : ∀ g : Fin G, AEStronglyMeasurable
        (fun ω : ConvergenceTraceSpace G K P T ↦ (matrixFrobeniusEquiv K P).symm
          ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) (k + 1)).MTilde g))
        P_tr := fun g ↦ by
      have heq : (fun ω : ConvergenceTraceSpace G K P T ↦ (matrixFrobeniusEquiv K P).symm
          ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) (k + 1)).MTilde g)) =
          fun ω ↦ (ρ + (η g)⁻¹)⁻¹ • (-(matrixFrobeniusEquiv K P).symm (subgradNonsmoothM e κ γ
            (samples g)
            ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).tau g)
            ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).MTilde g)
            ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).lamTilde g)) +
            ρ • ((matrixFrobeniusEquiv K P).symm
              (dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).M -
              (matrixFrobeniusEquiv K P).symm
                ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).mu g)) +
            (η g)⁻¹ • (matrixFrobeniusEquiv K P).symm
              ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).MTilde g)) +
            (matrixFrobeniusEquiv K P).symm (traceXi ω k g) := by
        ext ω p
        simp [dpFedDROTrace_succ, dpFedDROStep_M_tilde, dpClientUpdateM_def]
      rw [heq]
      exact ((((hsubgrad_meas g).1.neg.add ((ih_M.sub (ih_g g).2.2.1).const_smul ρ)).add
        ((ih_g g).1.const_smul ((η g)⁻¹))).const_smul ((ρ + (η g)⁻¹)⁻¹)).add (hξ_meas g)
    have hlam_tilde_next : ∀ g : Fin G, AEStronglyMeasurable
        (fun ω : ConvergenceTraceSpace G K P T ↦
          (dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) (k + 1)).lamTilde g)
        P_tr := fun g ↦ by
      simp_rw [dpFedDROTrace_succ, dpFedDROStep_lam_tilde, dpClientUpdateLam_def]
      exact ((ih_g g).2.1.sub
        ((aestronglyMeasurable_const.add (hsubgrad_meas g).2).const_mul (ν g))).add (hζ_meas g)
    have hM_next : AEStronglyMeasurable
        (fun ω : ConvergenceTraceSpace G K P T ↦ (matrixFrobeniusEquiv K P).symm
          (dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) (k + 1)).M)
        P_tr := by
      have heq : (fun ω : ConvergenceTraceSpace G K P T ↦ (matrixFrobeniusEquiv K P).symm
          (dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) (k + 1)).M) =
          fun ω ↦ ∑ g : Fin G, α g • ((matrixFrobeniusEquiv K P).symm
            ((dpFedDROTrace e r κ γ ρ η ν α N samples
              (traceXi ω) (traceZeta ω) (k + 1)).MTilde g) +
            (matrixFrobeniusEquiv K P).symm
              ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).mu g)) := by
        ext ω p
        simp [dpFedDROTrace_succ, dpFedDROStep_M]
      rw [heq]
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun g _ ↦
        ((hM_tilde_next g).add (ih_g g).2.2.1).const_smul (α g)
    have hmu_next : ∀ g : Fin G, AEStronglyMeasurable
        (fun ω : ConvergenceTraceSpace G K P T ↦ (matrixFrobeniusEquiv K P).symm
          ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) (k + 1)).mu g))
        P_tr := fun g ↦ by
      have heq : (fun ω : ConvergenceTraceSpace G K P T ↦ (matrixFrobeniusEquiv K P).symm
          ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) (k + 1)).mu g)) =
          fun ω ↦ (matrixFrobeniusEquiv K P).symm
            ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k).mu g) +
            (matrixFrobeniusEquiv K P).symm
              ((dpFedDROTrace e r κ γ ρ η ν α N samples
                (traceXi ω) (traceZeta ω) (k + 1)).MTilde g) -
            (matrixFrobeniusEquiv K P).symm
              (dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) (k + 1)).M := by
        ext ω p
        simp [dpFedDROTrace_succ, dpFedDROStep_mu]
      rw [heq]
      exact ((ih_g g).2.2.1.add (hM_tilde_next g)).sub hM_next
    have htau_next : ∀ g : Fin G, AEStronglyMeasurable
        (fun ω : ConvergenceTraceSpace G K P T ↦
          (dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) (k + 1)).tau g)
        P_tr := fun g ↦ by
      have heq : (fun ω : ConvergenceTraceSpace G K P T ↦
          (dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) (k + 1)).tau g) =
          fun ω ↦ max 0 ((dpFedDROTrace e r κ γ ρ η ν α N samples
            (traceXi ω) (traceZeta ω) k).tau g +
            γ * (dualNormPenalty e (matrixFrobeniusEquiv K P ((matrixFrobeniusEquiv K P).symm
              ((dpFedDROTrace e r κ γ ρ η ν α N samples
                (traceXi ω) (traceZeta ω) (k + 1)).MTilde g))) -
              (dpFedDROTrace e r κ γ ρ η ν α N samples
                (traceXi ω) (traceZeta ω) (k + 1)).lamTilde g)) := by
        ext ω
        simp [dpFedDROTrace_succ, dpFedDROStep_tau]
      rw [heq]
      exact hcont_tau.comp_aestronglyMeasurable
        ((ih_g g).2.2.2.prodMk ((hM_tilde_next g).prodMk (hlam_tilde_next g)))
    exact ⟨hM_next, fun g ↦ ⟨hM_tilde_next g, hlam_tilde_next g, hmu_next g, htau_next g⟩⟩

/-- Almost-everywhere strong measurability of `subgradBertsekasM` (in Euclidean coordinates) and
`subgradBertsekasLam` along the canonical `T`-round Gaussian trajectory `dpFedDROTrace`. -/
theorem aestronglyMeasurable_subgradBertsekas_trace {G K P T : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r : Fin G → ℝ) (κ γ ρ : ℝ) (η ν α : Fin G → ℝ) (N : Fin G → ℕ)
    (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    {σ_M σ_lam : Fin G → ℝ} (hσM : ∀ g : Fin G, σ_M g ≠ 0)
    (hσlam : κ = 0 ∨ ∀ g : Fin G, σ_lam g ≠ 0) (k : ℕ) (hk : k ≤ T) (g : Fin G) :
    let st := fun ω : ConvergenceTraceSpace G K P T ↦
      dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k
    AEStronglyMeasurable (fun ω ↦ (matrixFrobeniusEquiv K P).symm
      (subgradBertsekasM e γ ((st ω).tau g) ((st ω).MTilde g) ((st ω).lamTilde g)))
      (traceMeasure G K P T σ_M σ_lam) ∧
    AEStronglyMeasurable (fun ω ↦ subgradBertsekasLam e γ
      ((st ω).tau g) ((st ω).MTilde g) ((st ω).lamTilde g))
      (traceMeasure G K P T σ_M σ_lam) := by
  have hae := aestronglyMeasurable_dpFedDROTrace (T := T) e r κ γ ρ η ν α N samples hσM hσlam
  cases k with
  | zero =>
    simp only [dpFedDROTrace_zero]
    exact ⟨aestronglyMeasurable_const, aestronglyMeasurable_const⟩
  | succ m =>
    obtain ⟨_, ih_g⟩ := hae (m + 1) hk
    exact aestronglyMeasurable_bertsekas_succ e r κ γ ρ η ν α N samples hσM ⟨m, hk⟩ g
      (ih_g g).1 (ih_g g).2.1 (ih_g g).2.2.2

end TrajectoryMeasurability

end Papers.arxiv_2610_13631
