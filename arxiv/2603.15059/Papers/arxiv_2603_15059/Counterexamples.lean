module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideaki Iiduka, "Muon Converges under
   Heavy-Tailed Noise: Nonconvex Hölder-Smooth Empirical Risk Minimization", arXiv:2603.15059
   (v2), https://arxiv.org/abs/2603.15059. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15059.MuonNoMomentum
public import Papers.arxiv_2603_15059.StepSizeSchedules

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Genuine-Carrier Source Discrepancy Counterexamples and Non-Degenerate Domain Witness

Formalizes genuine-carrier counterexamples for every mathematical discrepancy identified in
Hideaki Iiduka's *"Muon Converges under Heavy-Tailed Noise: Nonconvex Hölder-Smooth Empirical Risk
Minimization"* (`arXiv:2603.15059v2`), together with an end-to-end non-degenerate rectangular
matrix witness (`Matrix (Fin 3) (Fin 2) ℝ`) jointly inhabiting the heavy-tailed non-Lipschitz
Hölder-smooth ERM hypotheses and schedule conditions:

- **Momentum initial-index (`M₀` vs `M_{-1}`) and noise-prefactor counterexamples** (Section 5,
  Lemma 5.1(i)–(ii), `L1062–1081`, and Theorem 5.2, `L1200–1255`): constructs an explicit
  `Matrix (Fin 1) (Fin 1) ℝ` quadratic ERM instance (`w^\star = √2`, `W_0 = 0`, `M_{-1} = 30`,
  `β = 1/20`, `σ = 1/50`, `η_t = 1/(t + 1)`, `b_t = 4^t`) satisfying `HolderErmAssumption`,
  `StochasticBatchProcess`, the exact Muon recursion, `∀ t ω, ∇f(W_t(ω)) ≠ 0`, and all five series
  conditions in `\eqref{muon_condition}`, yet refuting on a positive-probability event (`ω₀ =
  false`, where `M_0(ω₀) = ∇f(W_0(ω₀))`) the literal `M₀`-indexed conditional search-direction
  bound of Lemma 5.1(i) at `t = 0`, the literal `M₀`-indexed conditional risk descent inequality of
  Lemma 5.1(ii) at `t = 0`, and the literal `M₀`-indexed Cesàro upper bound of Theorem 5.2 at
  `T = 2`; also proves `2 ^ ((3 - p) / p) < 2 ^ (2 / p)` for all `p > 1`.
- **Step-size and batch-size sum counterexamples** (Section 1.3.3, `L159`, and Appendix A,
  `L1378`, `L1382–1387`, `L1399–1406`): refutes the un-shifted lower integral bound
  `T^{1 - a} / (1 - a) ≤ ∑_{t=1}^T 1 / t^a` at `T = 1` (both at `a = 1 / 2` and on a full
  `HolderErmAssumption` + `StochasticBatchProcess` witness with `ν = 1 / 2, a = 4 / 5` satisfying
  `a ∈ (0, 1)` and `(1 + ν) a > 1`), the omitted `δ^{p - 1}` and `δ^{(p - 1) / p}` numerators in
  Appendix A.1, and the un-repaired double-sum bound `η^{1 + ν} / (1 - β)` in Appendix A.2 at
  `T = 12`.
- **Infimal constant `C₄ = 0` in Assumption 3.1(A4)** (`\label{assum:2}` and Theorem 3.3):
  proves `C₄ = 0` universally and exhibits a quadratic
  ERM instance where all assumptions of Theorem 3.3 hold at `t₂ = 1` while the Cesàro mean squared
  gradient norm is identically `0 < c / ∑ η_t` for every `c > 0`.
- **Non-degenerate rectangular heavy-tailed Hölder ERM witness**
  (`intended_domain_heavy_tailed_erm_witness`): constructs a rectangular `Matrix (Fin 3) (Fin 2) ℝ`
  ERM instance with `N = 2` distinct strictly non-Lipschitz `(1/2, 1)`-Hölder-smooth losses,
  `∇f(W_0) ≠ 0`, and i.i.d. Rademacher gradient noise on an infinite-product probability space
  `(Ω, μ, ℱ, ξ)` with heavy-tailed exponent `p = 3 / 2 ∈ (1, 2)` and strictly positive `p`-variance
  `pVariance (3 / 2) μ ... = 1 > 0` (`σ = 1`), jointly satisfying `HolderErmAssumption`,
  `StochasticBatchProcess`, `\eqref{sgd_condition}`, `\eqref{muon_without_condition}`,
  `\eqref{muon_condition}`, almost-sure convergence, and the `O(1 / T^{1/5})` polynomial rate.

## Main declarations

- `erratum_lemma_5_1_i_t0_counterexample`, `erratum_lemma_5_1_ii_t0_counterexample`,
  `erratum_thm_5_2_counterexample`, `erratum_muon_exponent_strict_lt`
- `erratum_sec133_sum_eta_lower_counterexample`, `erratum_appendix_l1378_counterexample`,
  `erratum_appendix_l1387_counterexample`, `erratum_appendix_l1399_counterexample`
- `erratum_assum2_C4_eq_zero`, `erratum_lower_omega_counterexample`
- `intended_domain_heavy_tailed_erm_witness`

## Source correspondence

- Section 1.3.3 (`L159`), `\label{assum:2}` (`L579–588`), `\label{thm:sgd_convergence_rate_lower}`
  (`L699–714`), `\label{lem:muon_descent}` (`L1057–1085`),
  `\label{thm:muon_convergence_rate_upper}` (`L1200–1255`), and `\label{app:conditions}`
  (`L1346–1415`) in `iiduka2026_v1.tex` (`arXiv:2603.15059v2`).

## Formalization Notes

- Formalizes the genuine-carrier counterexamples documented in
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15059

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology
open scoped Papers.arxiv_2603_15059

/-! ### Private matrix, Hölder-smoothness, and finite-measure helpers -/

section PrivateHelpers

private lemma matrix_frobenius_smul_eq {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (X : Matrix m n ℝ) :
    @HSMul.hSMul ℝ (Matrix m n ℝ) (Matrix m n ℝ)
      (@instHSMul ℝ (Matrix m n ℝ) Matrix.frobeniusInnerProductSpace.toModule.toSMul) c X =
      c • X := by
  let s : Matrix m n ℝ := @HSMul.hSMul ℝ (Matrix m n ℝ) (Matrix m n ℝ)
    (@instHSMul ℝ (Matrix m n ℝ) Matrix.frobeniusInnerProductSpace.toModule.toSMul) c X
  have hdiff : ⟪s - c • X, s - c • X⟫_ℝ = 0 := by
    rw [inner_sub_left,
      @real_inner_smul_left (Matrix m n ℝ) _ Matrix.frobeniusInnerProductSpace X (s - c • X) c,
      frobenius_inner_smul_left, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hdiff)

private lemma hasHolderGradOn_matrix_max_inner_rpow {m n : Type*} [Fintype m] [Fintype n]
    {ν M : ℝ} {u : Matrix m n ℝ} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1) (hM : 0 ≤ M) (hu : ‖u‖ = 1) :
    Optimization.HasHolderGradOn ν M
      (fun W : Matrix m n ℝ ↦ (M / (1 + ν)) * (max 0 ⟪u, W⟫_ℝ) ^ (1 + ν))
      (fun W : Matrix m n ℝ ↦ (M * (max 0 ⟪u, W⟫_ℝ) ^ ν) • u) Set.univ := by
  have hraw := Optimization.hasHolderGradOn_max_inner_rpow (E := Matrix m n ℝ) hν₀ hν₁ hM hu
  have hgrad : (fun W : Matrix m n ℝ ↦
      @HSMul.hSMul ℝ (Matrix m n ℝ) (Matrix m n ℝ)
        (@instHSMul ℝ (Matrix m n ℝ) Matrix.frobeniusInnerProductSpace.toModule.toSMul)
        (M * (max 0 ⟪u, W⟫_ℝ) ^ ν) u) =
      fun W : Matrix m n ℝ ↦ (M * (max 0 ⟪u, W⟫_ℝ) ^ ν) • u :=
    funext fun W ↦ matrix_frobenius_smul_eq _ u
  simpa only [hgrad] using hraw

private lemma inner_matrix_single_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (i : m) (j : n) (W : Matrix m n ℝ) :
    ⟪Matrix.single i j (1 : ℝ), W⟫_ℝ = W i j := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp [Matrix.single_apply, ite_and]

private lemma norm_matrix_single_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (i : m) (j : n) :
    ‖Matrix.single i j (1 : ℝ)‖ = 1 := by
  have hsq : ‖Matrix.single i j (1 : ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_matrix_single_one, Matrix.single_apply]
    simp
  nlinarith [norm_nonneg (Matrix.single i j (1 : ℝ))]

private lemma integrable_matrix_of_finite_space {m n α : Type*} [Fintype m] [Fintype n]
    [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (φ : α → Matrix m n ℝ) :
    Integrable φ μ := by
  let _ : Fintype α := Fintype.ofFinite α
  have hsm : StronglyMeasurable φ :=
    stronglyMeasurable_of_measurable_matrix (measurable_of_finite φ)
  have hg : Integrable (fun _ : α ↦ ∑ j : α, ‖φ j‖) μ := integrable_const _
  exact ⟨hsm.aestronglyMeasurable, hg.hasFiniteIntegral.mono'
    (ae_of_all μ fun i ↦ Finset.single_le_sum (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i))⟩

private lemma integrable_real_of_finite_space {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] (φ : α → ℝ) :
    Integrable φ μ := by
  let _ : Fintype α := Fintype.ofFinite α
  have hsm : StronglyMeasurable φ := (measurable_of_finite φ).stronglyMeasurable
  have hg : Integrable (fun _ : α ↦ ∑ j : α, ‖φ j‖) μ := integrable_const _
  exact ⟨hsm.aestronglyMeasurable, hg.hasFiniteIntegral.mono'
    (ae_of_all μ fun i ↦ Finset.single_le_sum (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i))⟩

private def mat1 (x : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ x

private lemma mat1_sub (x y : ℝ) : mat1 x - mat1 y = mat1 (x - y) := by
  ext i j; simp [mat1]

private lemma inner_mat1 (A B : Matrix (Fin 1) (Fin 1) ℝ) :
    ⟪A, B⟫_ℝ = A 0 0 * B 0 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]; simp

private lemma norm_mat1 (x : ℝ) : ‖mat1 x‖ = |x| := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_mat1,
    show mat1 x 0 0 = x from rfl, ← sq, Real.sqrt_sq_eq_abs]

private lemma mem_stiefelMatrixSet_fin1_iff (O : Matrix (Fin 1) (Fin 1) ℝ) :
    O ∈ Matrix.stiefelMatrixSet (Fin 1) (Fin 1) ↔ O = mat1 1 ∨ O = mat1 (-1) := by
  rw [Matrix.stiefelMatrixSet_def]
  change O.IsOrthonormalCols ↔ O = mat1 1 ∨ O = mat1 (-1)
  rw [Matrix.isOrthonormalCols_iff]
  constructor
  · intro h
    have h00 : (Oᵀ * O) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := congr_fun (congr_fun h 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.one_apply_eq] at h00
    rcases sq_eq_one_iff.mp (by nlinarith : O 0 0 ^ 2 = 1) with h1 | hm1
    · left; ext i j; fin_cases i; fin_cases j; exact h1
    · right; ext i j; fin_cases i; fin_cases j; exact hm1
  · rintro (rfl | rfl) <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [mat1, Matrix.mul_apply]

private lemma mat1_pos_mem_metricProjSet {x : ℝ} (hx : 0 ≤ x) :
    mat1 1 ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin 1) (Fin 1)) (mat1 x) := by
  have hne : (Matrix.stiefelMatrixSet (Fin 1) (Fin 1)).Nonempty :=
    ⟨mat1 1, (mem_stiefelMatrixSet_fin1_iff _).mpr (Or.inl rfl)⟩
  rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le hne]
  refine ⟨(mem_stiefelMatrixSet_fin1_iff _).mpr (Or.inl rfl), fun Z hZ ↦ ?_⟩
  rcases (mem_stiefelMatrixSet_fin1_iff Z).mp hZ with rfl | rfl
  · exact le_rfl
  · rw [mat1_sub, mat1_sub, norm_mat1, norm_mat1]
    exact sq_le_sq.mp (by nlinarith)

private lemma mat1_neg_mem_metricProjSet {x : ℝ} (hx : x ≤ 0) :
    mat1 (-1) ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin 1) (Fin 1)) (mat1 x) := by
  have hne : (Matrix.stiefelMatrixSet (Fin 1) (Fin 1)).Nonempty :=
    ⟨mat1 1, (mem_stiefelMatrixSet_fin1_iff _).mpr (Or.inl rfl)⟩
  rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le hne]
  refine ⟨(mem_stiefelMatrixSet_fin1_iff _).mpr (Or.inr rfl), fun Z hZ ↦ ?_⟩
  rcases (mem_stiefelMatrixSet_fin1_iff Z).mp hZ with rfl | rfl
  · rw [mat1_sub, mat1_sub, norm_mat1, norm_mat1]
    exact sq_le_sq.mp (by nlinarith)
  · exact le_rfl

private lemma hasHolderGradOn_shifted_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x₀ : E) :
    Optimization.HasHolderGradOn 1 1 (fun x ↦ (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2)
      (fun x ↦ x - x₀) Set.univ := by
  refine ⟨zero_le_one, le_rfl, zero_le_one, fun x _ ↦ ?_, fun _ _ _ _ ↦ by
    simp only [Real.rpow_one, one_mul, sub_sub_sub_cancel_right, le_rfl]⟩
  have hquad := (Optimization.hasHolderGradOn_half_norm_sq (E := E) Set.univ).hasFDerivAt
    (Set.mem_univ (x - x₀))
  have hsub : HasFDerivAt (fun y : E ↦ y - x₀) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const x₀
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hquad.comp x hsub

private lemma holderErm_shifted_quad (c : ℝ) :
    HolderErmAssumption (m := Fin 1) (n := Fin 1) (N := 1) 1 (fun _ ↦ (1 : ℝ))
      (fun _ W ↦ (1 / 2 : ℝ) * ‖W - mat1 c‖ ^ 2)
      (fun _ W ↦ W - mat1 c) (fun _ ↦ (0 : ℝ)) :=
  ⟨Nat.one_pos, zero_lt_one, le_rfl, fun _ ↦ zero_lt_one,
    fun _ ↦ hasHolderGradOn_shifted_half_norm_sq (mat1 c),
    fun _ _ ↦ by positivity⟩

private lemma iIndepFun_of_subsingleton {Ω ι : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [∀ i, MeasurableSpace (β i)] [Subsingleton ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (f : ∀ i, Ω → β i) :
    iIndepFun f μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S _ _
  by_cases hS : S = ∅
  · simp [hS]
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hSeq : S = {i₀} := by ext i; simp [Subsingleton.elim i i₀, hi₀]
    simp [hSeq]

private lemma iIndepFun_of_const {Ω ι α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (c : α) :
    iIndepFun (fun (_ : ι) (_ : Ω) ↦ c) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases hmem : ∀ i ∈ S, c ∈ sets i
  · have hlhs : (⋂ i ∈ S, (fun _ : Ω ↦ c) ⁻¹' sets i) = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ Set.mem_biInter fun i hi ↦ hmem i hi
    rw [hlhs, measure_univ]
    symm
    refine Finset.prod_eq_one fun i hi ↦ ?_
    rw [show (fun _ : Ω ↦ c) ⁻¹' sets i = Set.univ from Set.eq_univ_of_forall fun _ ↦ hmem i hi,
      measure_univ]
  · push Not at hmem
    obtain ⟨i₀, hi₀, hc₀⟩ := hmem
    have hlhs : (⋂ i ∈ S, (fun _ : Ω ↦ c) ⁻¹' sets i) = ∅ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      push Not; exact ⟨i₀, hi₀, hc₀⟩
    rw [hlhs, measure_empty]
    symm
    exact Finset.prod_eq_zero hi₀
      (by rw [show (fun _ : Ω ↦ c) ⁻¹' sets i₀ = ∅ by ext ω; simp [hc₀], measure_empty])

private lemma comap_const_eq_bot {Ω α : Type*} [mα : MeasurableSpace α] (c : α) :
    MeasurableSpace.comap (fun _ : Ω ↦ c) mα = ⊥ := by
  apply le_antisymm _ bot_le
  rintro s ⟨u, _, rfl⟩
  by_cases h0 : c ∈ u
  · rw [show (fun _ : Ω ↦ c) ⁻¹' u = Set.univ by ext ω; simp [h0]]
    exact @MeasurableSet.univ Ω ⊥
  · rw [show (fun _ : Ω ↦ c) ⁻¹' u = ∅ by ext ω; simp [h0]]
    exact @MeasurableSet.empty Ω ⊥

private def constDiscreteFiltration (Ω : Type*) [mΩ : MeasurableSpace Ω] :
    Filtration ℕ mΩ where
  seq _ := mΩ
  mono' _ _ _ := le_rfl
  le' _ := le_rfl

private def boolProbMeasure (pt pf : ℝ≥0) : Measure Bool :=
  (pt : ℝ≥0∞) • Measure.dirac true + (pf : ℝ≥0∞) • Measure.dirac false

private lemma boolProbMeasure_isProb {pt pf : ℝ≥0} (hsum : pt + pf = 1) :
    IsProbabilityMeasure (boolProbMeasure pt pf) := by
  constructor
  simp only [boolProbMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact_mod_cast hsum

private lemma integral_boolProbMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {pt pf : ℝ≥0} (φ : Bool → E) :
    ∫ ω, φ ω ∂(boolProbMeasure pt pf) = (pt : ℝ) • φ true + (pf : ℝ) • φ false := by
  have h1 : Integrable φ ((pt : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have h2 : Integrable φ ((pf : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  rw [boolProbMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.coe_toReal, ENNReal.coe_toReal]

end PrivateHelpers

/-! ### Genuine-carrier counterexamples for source discrepancies -/

section ErrataCounterexamples

private def muonErratumMeasure : Measure Bool := boolProbMeasure (9999 / 10000) (1 / 10000)

private lemma muonErratumMeasure_isProb : IsProbabilityMeasure muonErratumMeasure :=
  boolProbMeasure_isProb (by ext; norm_num)

private def muonErratumLoss : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ → ℝ :=
  fun _ W ↦ (1 / 2 : ℝ) * ‖W - mat1 (Real.sqrt 2)‖ ^ 2

private def muonErratumGrad : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ W ↦ W - mat1 (Real.sqrt 2)

private def muonErratumOracle (x : ℝ) (W : Matrix (Fin 1) (Fin 1) ℝ) :
    Matrix (Fin 1) (Fin 1) ℝ :=
  (W - mat1 (Real.sqrt 2)) + mat1 x

private def muonErratumNoise : ∀ t : ℕ, Bool → Fin (4 ^ t) → ℝ
  | 0, ω, _ => if ω then (30 + Real.sqrt 2) / (19 * 9999) else -(30 + Real.sqrt 2) / 19
  | _ + 1, _, _ => 0

private def muonErratumState :
    ℕ → Bool → Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ
  | 0, ω =>
      (0, (1 / 20 : ℝ) • mat1 30 +
        (1 - (1 / 20 : ℝ)) •
          miniBatchGrad (4 ^ 0) muonErratumOracle (muonErratumNoise 0 ω) 0)
  | t + 1, ω =>
      let prev := muonErratumState t ω
      let wNext := prev.1 - (1 / (t + 1 : ℝ)) •
        (if 0 ≤ prev.2 0 0 then mat1 1 else mat1 (-1))
      (wNext, (1 / 20 : ℝ) • prev.2 +
        (1 - (1 / 20 : ℝ)) •
          miniBatchGrad (4 ^ (t + 1)) muonErratumOracle (muonErratumNoise (t + 1) ω) wNext)

private def muonErratumW (t : ℕ) (ω : Bool) : Matrix (Fin 1) (Fin 1) ℝ :=
  (muonErratumState t ω).1

private def muonErratumM (t : ℕ) (ω : Bool) : Matrix (Fin 1) (Fin 1) ℝ :=
  (muonErratumState t ω).2

private def muonErratumO (t : ℕ) (ω : Bool) : Matrix (Fin 1) (Fin 1) ℝ :=
  if 0 ≤ muonErratumM t ω 0 0 then mat1 1 else mat1 (-1)

private lemma muonErratumW_zero (ω : Bool) : muonErratumW 0 ω = 0 := rfl

private lemma muonErratumW_succ (t : ℕ) (ω : Bool) :
    muonErratumW (t + 1) ω = muonErratumW t ω - (1 / (t + 1 : ℝ)) • muonErratumO t ω := rfl

private lemma muonErratumM_rec (t : ℕ) (ω : Bool) :
    muonErratumM t ω =
      (1 / 20 : ℝ) • (if t = 0 then mat1 30 else muonErratumM (t - 1) ω) +
        (1 - (1 / 20 : ℝ)) •
          miniBatchGrad (4 ^ t) muonErratumOracle (muonErratumNoise t ω) (muonErratumW t ω) := by
  cases t <;> rfl

private lemma muonErratum_ermGrad_eq (X : Matrix (Fin 1) (Fin 1) ℝ) :
    ermGrad muonErratumGrad X = X - mat1 (Real.sqrt 2) := by
  simp [ermGrad_apply, muonErratumGrad]

private lemma muonErratum_sqrt2_bounds :
    0 < Real.sqrt 2 ∧ Real.sqrt 2 ^ 2 = 2 ∧ Real.sqrt 2 < 3 / 2 ∧ 7 / 5 < Real.sqrt 2 := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  refine ⟨hpos, hsq, ?_, ?_⟩
  · have : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by rw [hsq]; norm_num
    nlinarith
  · have : (7 / 5 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [hsq]; norm_num
    nlinarith

private lemma muonErratum_process :
    StochasticBatchProcess muonErratumMeasure (constDiscreteFiltration Bool) 2 (1 / 50)
      (fun t ↦ 4 ^ t) (ermGrad muonErratumGrad) muonErratumOracle
      muonErratumW muonErratumNoise := by
  have hprob : IsProbabilityMeasure muonErratumMeasure := muonErratumMeasure_isProb
  obtain ⟨_, _, hlt, _⟩ := muonErratum_sqrt2_bounds
  have hg_meas : Measurable (Function.uncurry muonErratumOracle) :=
    Measurable.of_eval_matrix _ fun i j ↦ by
      have hp2 : Measurable fun p : ℝ × Matrix (Fin 1) (Fin 1) ℝ ↦ p.2 i j :=
        (measurable_snd : Measurable (Prod.snd : ℝ × Matrix (Fin 1) (Fin 1) ℝ → _)).eval_matrix
          (i := i) (j := j)
      exact (hp2.sub measurable_const).add measurable_fst
  refine ⟨hprob, fun t ↦ pow_pos (by norm_num) t, hg_meas,
    by rw [show ermGrad muonErratumGrad = fun X ↦ X - mat1 (Real.sqrt 2) from
         funext muonErratum_ermGrad_eq]
       exact continuous_id.sub continuous_const,
    fun t ↦ show Measurable (muonErratumNoise t) from measurable_of_finite _,
    ⟨0, muonErratumW_zero⟩,
    fun t ↦ show Measurable (muonErratumW (t + 1)) from measurable_of_finite _,
    fun t ↦ match t with
      | 0 => by
        have : Subsingleton (Fin (4 ^ 0)) := ⟨fun a b ↦ Fin.ext (by omega)⟩
        exact iIndepFun_of_subsingleton _
      | _ + 1 => iIndepFun_of_const 0,
    fun t i ↦ match t with
      | 0 => by
        have hi : i = ⟨0, pow_pos (by norm_num) 0⟩ := Fin.ext (by omega)
        rw [hi]
      | _ + 1 => rfl,
    fun t ↦ ?_,
    fun t ↦ by
      rw [show muonErratumNoise (t + 1) = fun _ ↦ (0 : Fin (4 ^ (t + 1)) → ℝ) from rfl,
        comap_const_eq_bot]
      exact (indep_bot_right _).symm⟩
  have hunb : ∀ X, (∫ ω, muonErratumOracle (muonErratumNoise t ω ⟨0, pow_pos (by norm_num) t⟩) X
      ∂muonErratumMeasure) = X - mat1 (Real.sqrt 2) := by
    intro X
    rw [muonErratumMeasure, integral_boolProbMeasure]
    cases t with
    | zero =>
      ext i j; fin_cases i; fin_cases j
      simp only [muonErratumNoise, ↓reduceIte, Bool.false_eq_true, muonErratumOracle, mat1,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      push_cast; ring
    | succ k =>
      ext i j; fin_cases i; fin_cases j
      simp only [muonErratumNoise, muonErratumOracle, mat1, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, add_zero]
      push_cast; ring
  refine ⟨hprob, one_lt_two, le_rfl, by norm_num, measurable_of_finite _,
    fun _ ↦ Measurable.of_eval_matrix _ fun _ _ ↦ measurable_const.add measurable_id,
    fun X ↦ integrable_matrix_of_finite_space
      (fun ω ↦ muonErratumOracle (muonErratumNoise t ω ⟨0, pow_pos (by norm_num) t⟩) X),
    fun X ↦ integrable_real_of_finite_space
      (fun ω ↦ ‖muonErratumOracle (muonErratumNoise t ω ⟨0, pow_pos (by norm_num) t⟩) X -
        ermGrad muonErratumGrad X‖ ^ (2 : ℝ)),
    fun X ↦ by rw [hunb X, muonErratum_ermGrad_eq], fun X ↦ ?_⟩
  rw [pVariance_apply, hunb X, muonErratumMeasure, integral_boolProbMeasure]
  cases t with
  | zero =>
    simp only [muonErratumNoise, ↓reduceIte, Bool.false_eq_true, muonErratumOracle,
      add_sub_cancel_left, norm_mat1, smul_eq_mul, Real.rpow_two, sq_abs]
    push_cast
    have hnum : (30 + Real.sqrt 2) ^ 2 < 32 ^ 2 := by nlinarith
    have hval : (9999 / 10000 : ℝ) * ((30 + Real.sqrt 2) / (19 * 9999)) ^ 2 +
        (1 / 10000 : ℝ) * (-(30 + Real.sqrt 2) / 19) ^ 2 =
        (30 + Real.sqrt 2) ^ 2 / (9999 * 361) := by ring
    rw [hval]
    have hbound : (32 : ℝ) ^ 2 / (9999 * 361) ≤ (1 / 50 : ℝ) ^ 2 := by norm_num
    linarith [div_lt_div_of_pos_right hnum (by positivity : (0 : ℝ) < 9999 * 361)]
  | succ k =>
    have hzero : ∀ ω, muonErratumOracle
        (muonErratumNoise (k + 1) ω ⟨0, pow_pos (by norm_num) (k + 1)⟩) X -
        (X - mat1 (Real.sqrt 2)) = 0 :=
      fun _ ↦ by ext i j; simp [muonErratumNoise, muonErratumOracle, mat1]
    simp only [hzero, norm_zero, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), smul_zero, add_zero]
    exact Real.rpow_nonneg (by norm_num) 2

private lemma muonErratum_orth_proj (t : ℕ) (ω : Bool) :
    muonErratumO t ω ∈ NormedSpace.metricProjSet
      (Matrix.stiefelMatrixSet (Fin 1) (Fin 1)) (muonErratumM t ω) := by
  rw [show muonErratumM t ω = mat1 (muonErratumM t ω 0 0) by ext i j; fin_cases i; fin_cases j; rfl]
  dsimp only [muonErratumO]
  split_ifs with hsign
  · exact mat1_pos_mem_metricProjSet hsign
  · exact mat1_neg_mem_metricProjSet (le_of_not_ge hsign)

private lemma muonErratum_grad_ne (t : ℕ) (ω : Bool) :
    ermGrad muonErratumGrad (muonErratumW t ω) ≠ 0 := by
  have hW_rat : ∀ s, ∃ q : ℚ, muonErratumW s ω 0 0 = (q : ℝ) := by
    intro s
    induction s with
    | zero => exact ⟨0, by simp [muonErratumW_zero]⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hstep : muonErratumW (k + 1) ω 0 0 =
          muonErratumW k ω 0 0 - (1 / (k + 1 : ℝ)) * muonErratumO k ω 0 0 := by
        rw [muonErratumW_succ]; simp [Matrix.sub_apply, Matrix.smul_apply]
      rw [hstep, hq]
      dsimp only [muonErratumO]
      split_ifs
      · exact ⟨q - 1 / ((k : ℚ) + 1), by push_cast; simp [mat1]⟩
      · exact ⟨q + 1 / ((k : ℚ) + 1), by push_cast; simp [mat1]⟩
  intro hzero
  obtain ⟨q, hq⟩ := hW_rat t
  have h00 : ermGrad muonErratumGrad (muonErratumW t ω) 0 0 = 0 := congr_fun (congr_fun hzero 0) 0
  rw [muonErratum_ermGrad_eq, Matrix.sub_apply, show mat1 (Real.sqrt 2) 0 0 = Real.sqrt 2 from rfl,
    hq, sub_eq_zero] at h00
  exact irrational_sqrt_two ⟨q, h00⟩

private lemma muonErratum_step0_eval :
    0 < muonErratumMeasure {false} ∧
    muonErratumM 0 false = ermGrad muonErratumGrad (muonErratumW 0 false) ∧
    muonErratumO 0 true = mat1 1 ∧
    muonErratumO 0 false = mat1 (-1) ∧
    muonErratumW 1 true = mat1 (-1) ∧
    muonErratumW 1 false = mat1 1 := by
  obtain ⟨hpos, _, hlt, _⟩ := muonErratum_sqrt2_bounds
  have hmu : 0 < muonErratumMeasure {false} := by
    simp only [muonErratumMeasure, boolProbMeasure, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton false), Set.indicator_singleton]
    norm_num
  have hM0_true : 0 < muonErratumM 0 true 0 0 := by
    have heq : muonErratumM 0 true 0 0 =
        (1 / 20 : ℝ) * 30 + (1 - (1 / 20 : ℝ)) * (-Real.sqrt 2 +
          (30 + Real.sqrt 2) / (19 * 9999)) := by
      simp [muonErratumM, muonErratumState, miniBatchGrad_apply, muonErratumOracle,
        muonErratumNoise, mat1]
      ring
    rw [heq]
    have ha_pos : 0 < (30 + Real.sqrt 2) / (19 * 9999) := by positivity
    nlinarith
  have hM0_false : muonErratumM 0 false = ermGrad muonErratumGrad (muonErratumW 0 false) := by
    rw [muonErratum_ermGrad_eq, muonErratumW_zero]
    ext i j; fin_cases i; fin_cases j
    simp [muonErratumM, muonErratumState, miniBatchGrad_apply, muonErratumOracle,
      muonErratumNoise, mat1]
    ring
  have hO0_true : muonErratumO 0 true = mat1 1 := by
    simp only [muonErratumO, hM0_true.le, ↓reduceIte]
  have hM0_false_neg : ¬ (0 ≤ muonErratumM 0 false 0 0) := by
    rw [hM0_false, muonErratum_ermGrad_eq, muonErratumW_zero]
    simp [mat1, hpos]
  have hO0_false : muonErratumO 0 false = mat1 (-1) := by
    simp only [muonErratumO, hM0_false_neg, ↓reduceIte]
  have hW1_true : muonErratumW 1 true = mat1 (-1) := by
    rw [muonErratumW_succ 0 true, muonErratumW_zero, hO0_true]
    ext i j; simp [mat1]
  have hW1_false : muonErratumW 1 false = mat1 1 := by
    rw [muonErratumW_succ 0 false, muonErratumW_zero, hO0_false]
    ext i j; simp [mat1]
  exact ⟨hmu, hM0_false, hO0_true, hO0_false, hW1_true, hW1_false⟩

/-- Counterexample on `Matrix (Fin 1) (Fin 1) ℝ` refuting the literal `M₀`-indexed conditional
search-direction bound of `\label{lem:muon_descent}`(i) (`L1062–1071`) at `t = 0`: under
`HolderErmAssumption`, `StochasticBatchProcess`, exact Muon recursion, and
`∀ t ω, ermGrad grad (W t ω) ≠ 0`, there is a positive-probability outcome `ω₀`
(`M 0 ω₀ = ermGrad grad (W 0 ω₀)`) at which the literal RHS is strictly smaller than
`𝔼[⟪∇f(W_0), -O_0⟫ | ℱ_{-1}](ω₀)`. -/
theorem erratum_lemma_5_1_i_t0_counterexample :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (f : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ → ℝ)
      (grad : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (g : ℝ → Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (W M O : ℕ → Bool → Matrix (Fin 1) (Fin 1) ℝ)
      (ξ : ∀ t : ℕ, Bool → Fin (4 ^ t) → ℝ) (ω₀ : Bool),
      let β : ℝ := 1 / 20
      let σ : ℝ := 1 / 50
      let b : ℕ → ℕ := fun t ↦ 4 ^ t
      HolderErmAssumption 1 (fun _ ↦ (1 : ℝ)) f grad (fun _ ↦ 0) ∧
      StochasticBatchProcess μ ℱ 2 σ b (ermGrad grad) g W ξ ∧
      (∀ ω, W 0 ω = 0) ∧
      (∀ t ω, M t ω = β • (if t = 0 then Matrix.of fun _ _ ↦ (30 : ℝ) else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω)) ∧
      (∀ t ω, O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin 1) (Fin 1))
        (M t ω)) ∧
      (∀ t ω, W (t + 1) ω = W t ω - (1 / (t + 1 : ℝ)) • O t ω) ∧
      (∀ t ω, ermGrad grad (W t ω) ≠ 0) ∧
      0 < μ {ω₀} ∧
      -(‖ermGrad grad (W 0 ω₀)‖) +
          2 * Real.sqrt (Fintype.card (Fin 1)) *
            (β ^ 0 * ‖M 0 ω₀ - ermGrad grad (W 0 ω₀)‖ +
              (1 - β) * (2 : ℝ) ^ ((2 - (2 : ℝ)) / 2) * σ /
                ((b 0 : ℝ) ^ (((2 : ℝ) - 1) / 2))) <
        μ[fun ω ↦ ⟪ermGrad grad (W 0 ω), -O 0 ω⟫_ℝ | pastSigma ℱ 0] ω₀ := by
  have : IsProbabilityMeasure muonErratumMeasure := muonErratumMeasure_isProb
  obtain ⟨hpos, _, _, hgt⟩ := muonErratum_sqrt2_bounds
  obtain ⟨hmu, hM0_false, hO0_true, hO0_false, _, _⟩ := muonErratum_step0_eval
  refine ⟨muonErratumMeasure, constDiscreteFiltration Bool, muonErratumLoss, muonErratumGrad,
    muonErratumOracle, muonErratumW, muonErratumM, muonErratumO, muonErratumNoise, false,
    holderErm_shifted_quad (Real.sqrt 2), muonErratum_process, muonErratumW_zero,
    muonErratumM_rec, muonErratum_orth_proj, muonErratumW_succ, muonErratum_grad_ne, hmu, ?_⟩
  have hce : muonErratumMeasure[fun ω ↦
      ⟪ermGrad muonErratumGrad (muonErratumW 0 ω), -muonErratumO 0 ω⟫_ℝ |
      pastSigma (constDiscreteFiltration Bool) 0] false =
      ((9999 / 10000 : ℝ) - (1 / 10000 : ℝ)) * Real.sqrt 2 := by
    rw [pastSigma_zero, condExp_bot, muonErratumMeasure, integral_boolProbMeasure]
    have htrue : ⟪ermGrad muonErratumGrad (muonErratumW 0 true), -muonErratumO 0 true⟫_ℝ =
        Real.sqrt 2 := by
      rw [muonErratum_ermGrad_eq, muonErratumW_zero, hO0_true, inner_mat1]; simp [mat1]
    have hfalse : ⟪ermGrad muonErratumGrad (muonErratumW 0 false), -muonErratumO 0 false⟫_ℝ =
        -Real.sqrt 2 := by
      rw [muonErratum_ermGrad_eq, muonErratumW_zero, hO0_false, inner_mat1]; simp [mat1]
    rw [htrue, hfalse, smul_eq_mul, smul_eq_mul]
    push_cast; ring
  have hnorm0 : ‖ermGrad muonErratumGrad (muonErratumW 0 false)‖ = Real.sqrt 2 := by
    rw [muonErratum_ermGrad_eq, muonErratumW_zero, zero_sub, norm_neg, norm_mat1,
      abs_of_pos hpos]
  rw [hce, hM0_false, sub_self, norm_zero, hnorm0]
  simp only [Fintype.card_unique, Nat.cast_one, Real.sqrt_one, pow_zero, mul_one, sub_self,
    zero_div, Real.rpow_zero, Real.one_rpow, div_one]
  linarith

/-- Counterexample on `Matrix (Fin 1) (Fin 1) ℝ` refuting the literal `M₀`-indexed conditional risk
descent inequality of `\label{lem:muon_descent}`(ii) (`L1073–1081`) at `t = 0`: under
`HolderErmAssumption`, `StochasticBatchProcess`, exact Muon recursion, and
`∀ t ω, ermGrad grad (W t ω) ≠ 0`, there is a positive-probability outcome `ω₁`
(`M 0 ω₁ = ermGrad grad (W 0 ω₁)`) at which the literal RHS of Lemma 5.1(ii) is strictly smaller
than `𝔼[f(W_1) | ℱ_{-1}](ω₁)`. -/
theorem erratum_lemma_5_1_ii_t0_counterexample :
    ∃ (μ₁ : Measure Bool) (ℱ₁ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (f₁ : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ → ℝ)
      (grad₁ : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (g₁ : ℝ → Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (W₁ M₁ O₁ : ℕ → Bool → Matrix (Fin 1) (Fin 1) ℝ)
      (ξ₁ : ∀ t : ℕ, Bool → Fin (4 ^ t) → ℝ) (ω₁ : Bool),
      let η : ℕ → ℝ := fun t ↦ 1 / (t + 1 : ℝ)
      let b : ℕ → ℕ := fun t ↦ 4 ^ t
      HolderErmAssumption 1 (fun _ ↦ (1 : ℝ)) f₁ grad₁ (fun _ ↦ 0) ∧
      StochasticBatchProcess μ₁ ℱ₁ 2 (1 / 50) b (ermGrad grad₁) g₁ W₁ ξ₁ ∧
      (∀ ω, W₁ 0 ω = 0) ∧ (∀ t ω, W₁ (t + 1) ω = W₁ t ω - η t • O₁ t ω) ∧
      (∀ t ω, M₁ t ω =
        (1 / 20 : ℝ) • (if t = 0 then Matrix.of fun _ _ ↦ (30 : ℝ) else M₁ (t - 1) ω) +
          (1 - (1 / 20 : ℝ)) • miniBatchGrad (b t) g₁ (ξ₁ t ω) (W₁ t ω)) ∧
      (∀ t ω, O₁ t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin 1) (Fin 1))
        (M₁ t ω)) ∧
      (∀ t ω, ermGrad grad₁ (W₁ t ω) ≠ 0) ∧ 0 < μ₁ {ω₁} ∧
      erm f₁ (W₁ 0 ω₁) +
          (avgHolderConst (fun _ : Fin 1 ↦ (1 : ℝ)) *
              (Fintype.card (Fin 1) : ℝ) ^ (((1 : ℝ) + 1) / 2) *
              (η 0) ^ ((1 : ℝ) + 1)) / (1 + 1) +
          2 * Real.sqrt (Fintype.card (Fin 1)) *
            ‖M₁ 0 ω₁ - ermGrad grad₁ (W₁ 0 ω₁)‖ * η 0 * (1 / 20 : ℝ) ^ 0 +
          2 * avgHolderConst (fun _ : Fin 1 ↦ (1 : ℝ)) *
            (Fintype.card (Fin 1) : ℝ) ^ (((1 : ℝ) + 1) / 2) * η 0 *
            (∑ i ∈ Finset.Icc 1 0, (1 / 20 : ℝ) ^ i * η (0 - i) ^ (1 : ℝ)) +
          (2 : ℝ) ^ ((3 - (2 : ℝ)) / 2) * (1 - (1 / 20 : ℝ)) *
            Real.sqrt (Fintype.card (Fin 1)) * (1 / 50 : ℝ) * η 0 *
            (∑ i ∈ Finset.range (0 + 1),
              (1 / 20 : ℝ) ^ i / (b (0 - i) : ℝ) ^ (((2 : ℝ) - 1) / 2)) <
        μ₁[fun ω ↦ erm f₁ (W₁ (0 + 1) ω) | pastSigma ℱ₁ 0] ω₁ := by
  have : IsProbabilityMeasure muonErratumMeasure := muonErratumMeasure_isProb
  obtain ⟨hpos, hsq, _, hgt⟩ := muonErratum_sqrt2_bounds
  obtain ⟨hmu, hM0_false, _, _, hW1_true, hW1_false⟩ := muonErratum_step0_eval
  refine ⟨muonErratumMeasure, constDiscreteFiltration Bool, muonErratumLoss, muonErratumGrad,
    muonErratumOracle, muonErratumW, muonErratumM, muonErratumO, muonErratumNoise, false,
    holderErm_shifted_quad (Real.sqrt 2), muonErratum_process, muonErratumW_zero,
    muonErratumW_succ, muonErratumM_rec, muonErratum_orth_proj, muonErratum_grad_ne, hmu, ?_⟩
  have hf0 : erm muonErratumLoss (muonErratumW 0 false) = 1 := by
    rw [erm_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      muonErratumW_zero]
    simp only [muonErratumLoss, Nat.cast_one, inv_one, one_mul, zero_sub, norm_neg, norm_mat1,
      abs_of_pos hpos, hsq]
    norm_num
  have hce : muonErratumMeasure[fun ω ↦ erm muonErratumLoss (muonErratumW (0 + 1) ω) |
      pastSigma (constDiscreteFiltration Bool) 0] false =
      3 / 2 + ((9999 / 10000 : ℝ) - (1 / 10000 : ℝ)) * Real.sqrt 2 := by
    rw [Nat.zero_add, pastSigma_zero, condExp_bot, muonErratumMeasure, integral_boolProbMeasure]
    have hft : erm muonErratumLoss (muonErratumW 1 true) = 3 / 2 + Real.sqrt 2 := by
      rw [erm_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hW1_true]
      simp only [muonErratumLoss, Nat.cast_one, inv_one, one_mul, mat1_sub, norm_mat1, sq_abs]
      nlinarith [hsq]
    have hff : erm muonErratumLoss (muonErratumW 1 false) = 3 / 2 - Real.sqrt 2 := by
      rw [erm_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hW1_false]
      simp only [muonErratumLoss, Nat.cast_one, inv_one, one_mul, mat1_sub, norm_mat1, sq_abs]
      nlinarith [hsq]
    rw [hft, hff, smul_eq_mul, smul_eq_mul]
    push_cast; ring
  have h2pow : (2 : ℝ) ^ ((3 - (2 : ℝ)) / 2) ≤ 2 := by
    rw [show (3 - (2 : ℝ)) / 2 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
    nlinarith [hsq, hpos]
  have hIcc0 : (Finset.Icc 1 0 : Finset ℕ) = ∅ := Finset.Icc_eq_empty_of_lt zero_lt_one
  rw [hf0, hce, hM0_false, sub_self, norm_zero, hIcc0]
  simp only [avgHolderConst_apply, Fintype.card_unique, Nat.cast_one, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, inv_one, Nat.cast_zero, zero_add, div_one,
    Real.one_rpow, Real.sqrt_one, pow_zero, mul_one, mul_zero, add_zero, Finset.sum_empty,
    Finset.sum_range_one, Nat.sub_zero]
  nlinarith

/-- Counterexample on `Matrix (Fin 1) (Fin 1) ℝ` refuting the literal `M₀`-indexed upper convergence
bound of `\label{thm:muon_convergence_rate_upper}` at `T = 2`: all assumptions
(`HolderErmAssumption`, `StochasticBatchProcess`, Muon recursion, and all five series conditions in
`\eqref{muon_condition}`) hold, yet at a positive-probability outcome `ω₀` where
`M 0 ω₀ = ermGrad grad (W 0 ω₀)`, the literal `C₃(ω₀)` RHS is strictly less than the Cesàro LHS
at `T = 2`. -/
theorem erratum_thm_5_2_counterexample :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (f : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ → ℝ)
      (grad : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (g : ℝ → Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (W M O : ℕ → Bool → Matrix (Fin 1) (Fin 1) ℝ)
      (ξ : ∀ t : ℕ, Bool → Fin (4 ^ t) → ℝ) (ω₀ : Bool),
      let β : ℝ := 1 / 20
      let σ : ℝ := 1 / 50
      let η : ℕ → ℝ := fun t ↦ 1 / (t + 1 : ℝ)
      let b : ℕ → ℕ := fun t ↦ 4 ^ t
      HolderErmAssumption 1 (fun _ ↦ (1 : ℝ)) f grad (fun _ ↦ 0) ∧
      StochasticBatchProcess μ ℱ 2 σ b (ermGrad grad) g W ξ ∧
      (∀ ω, W 0 ω = 0) ∧
      (∀ t ω, M t ω = β • (if t = 0 then Matrix.of fun _ _ ↦ (30 : ℝ) else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω)) ∧
      (∀ t ω, O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin 1) (Fin 1))
        (M t ω)) ∧
      (∀ t ω, W (t + 1) ω = W t ω - η t • O t ω) ∧
      (¬ Summable η ∧ Summable (fun t ↦ η t ^ ((1 : ℝ) + 1)) ∧
        Summable (fun t ↦ η t * β ^ t) ∧
        Summable (fun t ↦ η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * η (t - i) ^ (1 : ℝ)) ∧
        Summable (fun t ↦ η t * ∑ i ∈ Finset.range (t + 1),
          β ^ i / (b (t - i) : ℝ) ^ (((2 : ℝ) - 1) / 2))) ∧
      0 < μ {ω₀} ∧
      ((erm f (W 0 ω₀) - avgLowerBound (fun _ : Fin 1 ↦ (0 : ℝ))) +
          (avgHolderConst (fun _ : Fin 1 ↦ (1 : ℝ)) *
              (Fintype.card (Fin 1) : ℝ) ^ (((1 : ℝ) + 1) / 2) / (1 + 1)) *
            (∑' t : ℕ, η t ^ ((1 : ℝ) + 1)) +
          (2 * Real.sqrt (Fintype.card (Fin 1)) *
              ‖M 0 ω₀ - ermGrad grad (W 0 ω₀)‖) *
            (∑' t : ℕ, η t * β ^ t) +
          (2 * avgHolderConst (fun _ : Fin 1 ↦ (1 : ℝ)) *
              (Fintype.card (Fin 1) : ℝ) ^ (((1 : ℝ) + 1) / 2)) *
            (∑' t : ℕ, η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * η (t - i) ^ (1 : ℝ)) +
          ((2 : ℝ) ^ ((3 - (2 : ℝ)) / 2) * (1 - β) * Real.sqrt (Fintype.card (Fin 1)) * σ) *
            (∑' t : ℕ, η t * ∑ i ∈ Finset.range (t + 1),
              β ^ i / (b (t - i) : ℝ) ^ (((2 : ℝ) - 1) / 2))) /
          (∑ t ∈ Finset.range 2, η t) <
        (∑ t ∈ Finset.range 2, η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) /
          (∑ t ∈ Finset.range 2, η t) := by
  obtain ⟨hpos, hsq, _, hgt⟩ := muonErratum_sqrt2_bounds
  obtain ⟨hmu, hM0_false, _, _, hW1_true, _⟩ := muonErratum_step0_eval
  have hcond_raw := appendix_muon_series_conditions (η := 1) (a := 1) (ν := 1) (p := 2) (δ := 4)
    (β := 1 / 20) (b := 1) zero_lt_one zero_le_one le_rfl zero_le_one (by norm_num) one_lt_two
    le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hcond : ¬ Summable (fun t : ℕ ↦ 1 / (t + 1 : ℝ)) ∧
      Summable (fun t : ℕ ↦ (1 / (t + 1 : ℝ)) ^ ((1 : ℝ) + 1)) ∧
      Summable (fun t : ℕ ↦ (1 / (t + 1 : ℝ)) * (1 / 20 : ℝ) ^ t) ∧
      Summable (fun t : ℕ ↦ (1 / (t + 1 : ℝ)) *
        ∑ i ∈ Finset.Icc 1 t, (1 / 20 : ℝ) ^ i * (1 / ((t - i : ℕ) + 1 : ℝ)) ^ (1 : ℝ)) ∧
      Summable (fun t : ℕ ↦ (1 / (t + 1 : ℝ)) *
        ∑ i ∈ Finset.range (t + 1),
          (1 / 20 : ℝ) ^ i / ((4 ^ (t - i) : ℕ) : ℝ) ^ (((2 : ℝ) - 1) / 2)) := by
    simpa only [Real.rpow_one, Nat.cast_one, one_mul, Nat.cast_pow, Nat.cast_ofNat]
      using hcond_raw
  have hden : 0 < ∑ t ∈ Finset.range 2, (1 / (t + 1 : ℝ)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  refine ⟨muonErratumMeasure, constDiscreteFiltration Bool, muonErratumLoss, muonErratumGrad,
    muonErratumOracle, muonErratumW, muonErratumM, muonErratumO, muonErratumNoise, false,
    holderErm_shifted_quad (Real.sqrt 2), muonErratum_process, muonErratumW_zero,
    muonErratumM_rec, muonErratum_orth_proj, muonErratumW_succ, hcond, hmu,
    div_lt_div_of_pos_right ?_ hden⟩
  have hC1 : erm muonErratumLoss (muonErratumW 0 false) -
      avgLowerBound (fun _ : Fin 1 ↦ (0 : ℝ)) = 1 := by
    rw [erm_apply, avgLowerBound_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, muonErratumW_zero]
    simp only [muonErratumLoss, Nat.cast_one, inv_one, one_mul, zero_sub, norm_neg, norm_mat1,
      abs_of_pos hpos, hsq]
    norm_num
  have hS1 : ∑' t : ℕ, (1 / (t + 1 : ℝ)) ^ ((1 : ℝ) + 1) ≤ 2 :=
    Real.tsum_le_of_sum_range_le
      (fun t ↦ Real.rpow_nonneg (by positivity) _) fun T ↦ by
        simpa only [Real.rpow_one, Real.one_rpow] using
          (appendix_sum_eta_rpow_le_of_one_lt (η := 1) (a := 1) (ν := 1)
            zero_le_one (by norm_num) (by norm_num) T).trans (by norm_num)
  have hS3 : ∑' t : ℕ, (1 / (t + 1 : ℝ)) *
        ∑ i ∈ Finset.Icc 1 t, (1 / 20 : ℝ) ^ i * (1 / ((t - i : ℕ) + 1 : ℝ)) ^ (1 : ℝ) ≤
      2 / 19 :=
    Real.tsum_le_of_sum_range_le
      (fun t ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg (by norm_num) i)
          (Real.rpow_nonneg (by positivity) _))) fun T ↦ by
        simpa only [Real.rpow_one, Real.one_rpow] using
          (appendix_double_sum_eta_beta_le (η := 1) (a := 1) (ν := 1) (β := 1 / 20)
            zero_le_one zero_le_one zero_le_one (by norm_num) (by norm_num)
            (by norm_num) T).trans (by norm_num)
  have hS4 : ∑' t : ℕ, (1 / (t + 1 : ℝ)) * ∑ i ∈ Finset.range (t + 1),
        (1 / 20 : ℝ) ^ i / ((4 ^ (t - i) : ℕ) : ℝ) ^ (((2 : ℝ) - 1) / 2) ≤ 40 / 19 :=
    Real.tsum_le_of_sum_range_le
      (fun t ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ div_nonneg (pow_nonneg (by norm_num) i)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))) fun T ↦ by
        have h4half : (4 : ℝ) ^ (((2 : ℝ) - 1) / 2) = 2 := by
          rw [show ((2 : ℝ) - 1) / 2 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        have h := appendix_double_sum_eta_beta_batch_le (η := 1) (a := 1) (p := 2) (δ := 4)
          (β := 1 / 20) (b := 1) zero_le_one zero_le_one one_lt_two le_rfl (by norm_num)
          (by norm_num) (by norm_num) T
        simp_rw [show ∀ t : ℕ, (1 / (t + 1 : ℝ)) * ∑ i ∈ Finset.range (t + 1),
              (1 / 20 : ℝ) ^ i / ((4 ^ (t - i) : ℕ) : ℝ) ^ (((2 : ℝ) - 1) / 2) =
            (1 / (t + 1 : ℝ) ^ (1 : ℝ)) * ∑ i ∈ Finset.range (t + 1),
              (1 / 20 : ℝ) ^ i / ((1 : ℕ) * (4 : ℝ) ^ (t - i)) ^ (((2 : ℝ) - 1) / 2) from
            fun t ↦ by simp [Real.rpow_one]]
        refine h.trans ?_
        rw [Nat.cast_one, Real.one_rpow, h4half]; norm_num
  have hS4_nonneg : 0 ≤ ∑' t : ℕ, (1 / (t + 1 : ℝ)) * ∑ i ∈ Finset.range (t + 1),
      (1 / 20 : ℝ) ^ i / ((4 ^ (t - i) : ℕ) : ℝ) ^ (((2 : ℝ) - 1) / 2) :=
    tsum_nonneg fun t ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ div_nonneg (pow_nonneg (by norm_num) i)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hLHS : 1 * Real.sqrt 2 + (1 / 2 : ℝ) * ((9999 / 10000 : ℝ) * (1 + Real.sqrt 2)) ≤
      ∑ t ∈ Finset.range 2, (1 / (t + 1 : ℝ)) *
        ∫ ω, ‖ermGrad muonErratumGrad (muonErratumW t ω)‖ ∂muonErratumMeasure := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (1 / ((0 : ℕ) + 1 : ℝ)) *
        ∫ ω, ‖ermGrad muonErratumGrad (muonErratumW 0 ω)‖ ∂muonErratumMeasure =
        1 * Real.sqrt 2 := by
      rw [show (1 / ((0 : ℕ) + 1 : ℝ)) = 1 by norm_num, muonErratumMeasure,
        integral_boolProbMeasure]
      have hnorm_all : ∀ ω, ‖ermGrad muonErratumGrad (muonErratumW 0 ω)‖ = Real.sqrt 2 :=
        fun ω ↦ by
          rw [muonErratum_ermGrad_eq, muonErratumW_zero, zero_sub, norm_neg, norm_mat1,
            abs_of_pos hpos]
      simp only [hnorm_all, smul_eq_mul]
      push_cast; ring
    have h1 : (1 / 2 : ℝ) * ((9999 / 10000 : ℝ) * (1 + Real.sqrt 2)) ≤
        (1 / ((1 : ℕ) + 1 : ℝ)) *
          ∫ ω, ‖ermGrad muonErratumGrad (muonErratumW 1 ω)‖ ∂muonErratumMeasure := by
      rw [show (1 / ((1 : ℕ) + 1 : ℝ)) = 1 / 2 by norm_num, muonErratumMeasure,
        integral_boolProbMeasure]
      have hnorm_true : ‖ermGrad muonErratumGrad (muonErratumW 1 true)‖ = 1 + Real.sqrt 2 := by
        rw [muonErratum_ermGrad_eq, hW1_true, mat1_sub, norm_mat1, abs_of_neg (by linarith)]; ring
      have hnonneg : 0 ≤ ((1 / 10000 : ℝ≥0) : ℝ) *
          ‖ermGrad muonErratumGrad (muonErratumW 1 false)‖ := by positivity
      rw [hnorm_true, smul_eq_mul, smul_eq_mul]
      push_cast at hnonneg ⊢; linarith
    exact add_le_add h0.ge h1
  have h2pow : (2 : ℝ) ^ ((3 - (2 : ℝ)) / 2) ≤ 2 := by
    rw [show (3 - (2 : ℝ)) / 2 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
    nlinarith [hsq, hpos]
  have hpref : (2 : ℝ) ^ ((3 - (2 : ℝ)) / 2) * (1 - (1 / 20 : ℝ)) * (1 / 50 : ℝ) ≤
      2 * (1 - (1 / 20 : ℝ)) * (1 / 50 : ℝ) := by nlinarith [h2pow]
  have hterm4 : (2 : ℝ) ^ ((3 - (2 : ℝ)) / 2) * (1 - (1 / 20 : ℝ)) * (1 / 50 : ℝ) *
      (∑' t : ℕ, (1 / (t + 1 : ℝ)) * ∑ i ∈ Finset.range (t + 1),
        (1 / 20 : ℝ) ^ i / ((4 ^ (t - i) : ℕ) : ℝ) ^ (((2 : ℝ) - 1) / 2)) ≤
      2 * (1 - (1 / 20 : ℝ)) * (1 / 50 : ℝ) * (40 / 19) :=
    (mul_le_mul_of_nonneg_right hpref hS4_nonneg).trans
      (mul_le_mul_of_nonneg_left hS4 (by norm_num))
  rw [hC1, hM0_false, sub_self, norm_zero]
  simp only [avgHolderConst_apply, Fintype.card_unique, Nat.cast_one, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, inv_one, Real.one_rpow, Real.sqrt_one,
    mul_zero, zero_mul, add_zero, mul_one]
  linarith [hS1, hS3, hterm4, hLHS, hgt]

/-- Strict gap between the printed noise prefactor `2 ^ ((3 - p) / p)` in `\label{lem:muon_descent}`
(ii) / `\label{thm:muon_convergence_rate_upper}` (`C₅`) and the true prefactor
`2 * 2 ^ ((2 - p) / p) = 2 ^ (2 / p)` for every `p > 1`. -/
theorem erratum_muon_exponent_strict_lt {p : ℝ} (hp : 1 < p) :
    (2 : ℝ) ^ ((3 - p) / p) < (2 : ℝ) ^ (2 / p) := by
  refine Real.rpow_lt_rpow_of_exponent_lt one_lt_two ?_
  rw [div_lt_div_iff_of_pos_right (zero_lt_one.trans hp)]; linarith

/-- Counterexample refuting the un-shifted lower integral bound
`T ^ (1 - a) / (1 - a) ≤ ∑_{t=1}^T 1 / t ^ a` in Section 1.3.3 (`L159`): both directly at
`a = 1 / 2, T = 1` (`1 < 2`) and on a genuine `Matrix (Fin 1) (Fin 1) ℝ` ERM instance with
`ν = 1 / 2, a = 4 / 5, T = 1` (`1 < 5`) satisfying every standing condition of Section 1.3.3
(`0 < a < 1`, `1 < (1 + ν) * a = 6 / 5`, `HolderErmAssumption`, `StochasticBatchProcess`,
`muonNoMomentumSeq`, and `\eqref{muon_without_condition}`). -/
theorem erratum_sec133_sum_eta_lower_counterexample :
    ((∑ t ∈ Finset.range 1, 1 / (t + 1 : ℝ) ^ (1 / 2 : ℝ)) <
      (1 : ℝ) ^ (1 - (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ))) ∧
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (f : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ → ℝ)
      (grad : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (g : Bool → Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (W : ℕ → Bool → Matrix (Fin 1) (Fin 1) ℝ)
      (ξ : ∀ t : ℕ, Bool → Fin (2 ^ t) → Bool),
      let ν : ℝ := 1 / 2
      let a : ℝ := 4 / 5
      let η : ℕ → ℝ := fun t ↦ 1 / (t + 1 : ℝ) ^ a
      let b : ℕ → ℕ := fun t ↦ 2 ^ t
      0 < a ∧ a < 1 ∧ 1 < (1 + ν) * a ∧
      HolderErmAssumption ν (fun _ ↦ (1 : ℝ)) f grad (fun _ ↦ 0) ∧
      StochasticBatchProcess μ ℱ (3 / 2) 1 b (ermGrad grad) g W ξ ∧
      (¬ Summable η ∧ Summable (fun t ↦ η t ^ (1 + ν)) ∧
        Summable (fun t ↦ η t / (b t : ℝ) ^ (((3 / 2 : ℝ) - 1) / (3 / 2)))) ∧
      (∑ t ∈ Finset.range 1, 1 / (t + 1 : ℝ) ^ a) <
        (1 : ℝ) ^ (1 - a) / (1 - a) := by
  constructor
  · simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Real.one_rpow, div_one]
    norm_num
  let μ : Measure Bool := boolProbMeasure (1 / 2) (1 / 2)
  have hprob : IsProbabilityMeasure μ := boolProbMeasure_isProb (by ext; norm_num)
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) := constDiscreteFiltration Bool
  let u1 : Matrix (Fin 1) (Fin 1) ℝ := mat1 1
  have hu1 : ‖u1‖ = 1 := by rw [norm_mat1]; norm_num
  let f : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ → ℝ :=
    fun _ W ↦ (1 / (1 + (1 / 2 : ℝ))) * (max 0 ⟪u1, W⟫_ℝ) ^ (1 + (1 / 2 : ℝ))
  let grad : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ W ↦ ((1 : ℝ) * (max 0 ⟪u1, W⟫_ℝ) ^ (1 / 2 : ℝ)) • u1
  let g : Bool → Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ W ↦ ermGrad grad W
  let η : ℕ → ℝ := fun t ↦ 1 / (t + 1 : ℝ) ^ (4 / 5 : ℝ)
  let b : ℕ → ℕ := fun t ↦ 2 ^ t
  let ξ : ∀ t : ℕ, Bool → Fin (b t) → Bool := fun _ _ _ ↦ true
  have hcard : Fintype.card (Fin 1) ≤ Fintype.card (Fin 1) := le_rfl
  let W : ℕ → Bool → Matrix (Fin 1) (Fin 1) ℝ := muonNoMomentumSeq hcard η b g ξ (mat1 1)
  have hHolder : HolderErmAssumption (1 / 2) (fun _ ↦ (1 : ℝ)) f grad (fun _ ↦ 0) :=
    ⟨Nat.one_pos, by norm_num, by norm_num, fun _ ↦ zero_lt_one,
      fun _ ↦ hasHolderGradOn_matrix_max_inner_rpow (by norm_num) (by norm_num) zero_le_one hu1,
      fun _ _ ↦ mul_nonneg (by norm_num) (Real.rpow_nonneg (le_max_left 0 _) _)⟩
  have hProcess : StochasticBatchProcess μ ℱ (3 / 2) 1 b (ermGrad grad) g W ξ :=
    stochasticBatchProcess_muonNoMomentumSeq hcard η (mat1 1) (fun t ↦ pow_pos zero_lt_two t)
      (fun _ ↦ hHolder.continuous_ermGrad) hHolder.continuous_ermGrad
      (fun _ ↦ measurable_const)
      (fun _ ↦ iIndepFun_of_const true)
      (fun _ _ ↦ rfl)
      (fun t ↦
        { isProb := hprob
          one_lt_p := by norm_num
          p_le_two := by norm_num
          sigma_nonneg := zero_le_one
          measurable_xi := measurable_const
          measurable_g := fun _ ↦ measurable_of_finite _
          integrable_g := fun X ↦ integrable_matrix_of_finite_space (fun _ ↦ ermGrad grad X)
          integrable_noise_rpow := fun X ↦ integrable_real_of_finite_space
            (fun _ ↦ ‖ermGrad grad X - ermGrad grad X‖ ^ (3 / 2 : ℝ))
          unbiased := fun X ↦ by
            rw [integral_boolProbMeasure]; ext i j; simp [g, Matrix.smul_apply]; ring
          pVariance_le := fun X ↦ by
            rw [pVariance_apply, integral_boolProbMeasure, integral_boolProbMeasure]
            have hm : ((1 / 2 : ℝ≥0) : ℝ) • g true X + ((1 / 2 : ℝ≥0) : ℝ) • g false X =
                ermGrad grad X := by
              ext i j; simp [g, Matrix.smul_apply]; ring
            rw [hm]
            simp [g, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] })
      (fun _ ↦ by rw [comap_const_eq_bot]; exact (indep_bot_right _).symm)
  have hcond_raw := appendix_muon_without_series_conditions (η := 1) (a := 4 / 5) (ν := 1 / 2)
    (p := 3 / 2) (δ := 2) (b := 1) zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl one_lt_two
  have hcond : ¬ Summable η ∧ Summable (fun t ↦ η t ^ (1 + (1 / 2 : ℝ))) ∧
      Summable (fun t ↦ η t / (b t : ℝ) ^ (((3 / 2 : ℝ) - 1) / (3 / 2))) := by
    simpa only [η, b, Nat.cast_one, one_mul, Nat.cast_pow, Nat.cast_ofNat] using hcond_raw
  refine ⟨μ, ℱ, f, grad, g, W, ξ, by norm_num, by norm_num, by norm_num, hHolder, hProcess, hcond,
    ?_⟩
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Real.one_rpow, div_one]
  norm_num

/-- Counterexample to the un-repaired SGD batch-size inequality in `\label{app:conditions}`
(`L1378`): at `T = 1, η = 1, a = 1/2, ν = 1, p = 2, b = 1, δ = 3`, the LHS equals `1` while the
printed RHS without the numerator factor `δ^{p - 1}` equals `1 / 2`. -/
theorem erratum_appendix_l1378_counterexample :
    (1 : ℝ) ^ ((1 : ℝ) + 1) / ((1 : ℝ) ^ ((2 : ℝ) - 1) * ((3 : ℝ) ^ ((2 : ℝ) - 1) - 1)) <
      ∑ t ∈ Finset.range 1,
        (1 / (t + 1 : ℝ) ^ (1 / 2 : ℝ)) ^ ((1 : ℝ) + 1) /
          ((1 : ℝ) * (3 : ℝ) ^ t) ^ ((2 : ℝ) - 1) := by
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_zero, mul_one,
    Real.one_rpow, div_one]
  norm_num

/-- Counterexample to the un-repaired Muon batch-size inequality in `\label{app:conditions}`
(`L1382–1387`): at `T = 1, η = 1, a = 1/2, ν = 1, p = 2, b = 1, δ = 16`, both the printed
`η_t^{1 + ν}` sum and the `\eqref{muon_without_condition}` `η_t` sum equal `1` while the printed
RHS without the numerator factor `δ^{(p - 1) / p}` equals `1 / 3`. -/
theorem erratum_appendix_l1387_counterexample :
    ((1 : ℝ) ^ ((1 : ℝ) + 1) /
        ((1 : ℝ) ^ (((2 : ℝ) - 1) / 2) * ((16 : ℝ) ^ (((2 : ℝ) - 1) / 2) - 1)) <
      ∑ t ∈ Finset.range 1,
        (1 / (t + 1 : ℝ) ^ (1 / 2 : ℝ)) ^ ((1 : ℝ) + 1) /
          ((1 : ℝ) * (16 : ℝ) ^ t) ^ (((2 : ℝ) - 1) / 2)) ∧
    ((1 : ℝ) ^ ((1 : ℝ) + 1) /
        ((1 : ℝ) ^ (((2 : ℝ) - 1) / 2) * ((16 : ℝ) ^ (((2 : ℝ) - 1) / 2) - 1)) <
      ∑ t ∈ Finset.range 1,
        (1 / (t + 1 : ℝ) ^ (1 / 2 : ℝ)) /
          ((1 : ℝ) * (16 : ℝ) ^ t) ^ (((2 : ℝ) - 1) / 2)) := by
  have h16 : (16 : ℝ) ^ (((2 : ℝ) - 1) / 2) = 4 := by
    rw [show ((2 : ℝ) - 1) / 2 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_zero, mul_one,
    Real.one_rpow, div_one, h16]
  norm_num

private lemma inv_add_one_rpow_three_fifths_ge (t m : ℕ) (hm : 0 < m)
    (hpow : (m : ℝ) ^ 5 * (t + 1 : ℝ) ^ 3 ≤ (256 : ℝ) ^ 5) :
    (m : ℝ) / 256 ≤ 1 / (t + 1 : ℝ) ^ (3 / 5 : ℝ) := by
  have ht_pos : (0 : ℝ) < (t + 1 : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hle : (t + 1 : ℝ) ^ (3 / 5 : ℝ) ≤ 256 / (m : ℝ) := by
    by_contra! hlt
    have h5 : (256 / (m : ℝ)) ^ 5 < ((t + 1 : ℝ) ^ (3 / 5 : ℝ)) ^ 5 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    rw [← Real.rpow_natCast ((t + 1 : ℝ) ^ (3 / 5 : ℝ)) 5, ← Real.rpow_mul ht_pos.le,
      show (3 / 5 : ℝ) * (5 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      div_pow, div_lt_iff₀ (pow_pos hm_pos 5)] at h5
    linarith
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 256) (Real.rpow_pos_of_pos ht_pos _)]
  have hmul := mul_le_mul_of_nonneg_left hle hm_pos.le
  rw [mul_div_cancel₀ _ hm_pos.ne'] at hmul
  linarith

/-- Counterexample to the un-repaired double-sum bound in `\label{app:conditions}` (`L1399–1406`):
at `η = 1, ν = 1, a = 3/5, β = 3/4, T = 12` (satisfying `1 < (1 + ν) * a = 6 / 5`), the finite
double sum exceeds `η^{1 + ν} / (1 - β) = 4`. -/
theorem erratum_appendix_l1399_counterexample :
    (1 : ℝ) ^ ((1 : ℝ) + 1) / (1 - (3 / 4 : ℝ)) <
      ∑ t ∈ Finset.range 12,
        (1 / (t + 1 : ℝ) ^ (3 / 5 : ℝ)) *
          (∑ i ∈ Finset.Icc 1 t,
            (3 / 4 : ℝ) ^ i * (1 / ((t - i : ℕ) + 1 : ℝ) ^ (3 / 5 : ℝ)) ^ (1 : ℝ)) := by
  let lbNum : ℕ → ℕ
    | 0 => 256 | 1 => 168 | 2 => 132 | 3 => 111
    | 4 => 97 | 5 => 87 | 6 => 79 | 7 => 73
    | 8 => 68 | 9 => 64 | 10 => 60 | _ => 57
  let lb : ℕ → ℝ := fun t ↦ (lbNum t : ℝ) / 256
  have hlb_nonneg : ∀ t < 12, 0 ≤ lb t := fun _ _ ↦ by dsimp only [lb]; positivity
  have hlb_le : ∀ t < 12, lb t ≤ 1 / (t + 1 : ℝ) ^ (3 / 5 : ℝ) := fun t ht ↦
    inv_add_one_rpow_three_fifths_ge t (lbNum t)
      (by interval_cases t <;> decide)
      (by interval_cases t <;> norm_num [lbNum])
  have hsum_le :
      ∑ t ∈ Finset.range 12, lb t * ∑ i ∈ Finset.Icc 1 t, (3 / 4 : ℝ) ^ i * lb (t - i) ≤
        ∑ t ∈ Finset.range 12,
          (1 / (t + 1 : ℝ) ^ (3 / 5 : ℝ)) *
            (∑ i ∈ Finset.Icc 1 t,
              (3 / 4 : ℝ) ^ i * (1 / ((t - i : ℕ) + 1 : ℝ) ^ (3 / 5 : ℝ)) ^ (1 : ℝ)) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht' : t < 12 := Finset.mem_range.mp ht
    refine mul_le_mul (hlb_le t ht') ?_
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (hlb_nonneg (t - i) (by omega)))
      (by positivity)
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (hlb_le (t - i) (by omega)) (by positivity)
  have hnum : (1 : ℝ) ^ ((1 : ℝ) + 1) / (1 - (3 / 4 : ℝ)) <
      ∑ t ∈ Finset.range 12, lb t * ∑ i ∈ Finset.Icc 1 t, (3 / 4 : ℝ) ^ i * lb (t - i) := by
    have hnat : 4 * (256 * 256 * 4 ^ 11) <
        ∑ t ∈ Finset.range 12, lbNum t *
          ∑ i ∈ Finset.Icc 1 t, 3 ^ i * 4 ^ (11 - i) * lbNum (t - i) := by decide
    have hnat_r : (4 : ℝ) * (256 * 256 * 4 ^ 11 : ℝ) <
        ((∑ t ∈ Finset.range 12, lbNum t *
          ∑ i ∈ Finset.Icc 1 t, 3 ^ i * 4 ^ (11 - i) * lbNum (t - i) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hterm_eq :
        ∑ t ∈ Finset.range 12, lb t * ∑ i ∈ Finset.Icc 1 t, (3 / 4 : ℝ) ^ i * lb (t - i) =
          ((∑ t ∈ Finset.range 12, lbNum t *
            ∑ i ∈ Finset.Icc 1 t, 3 ^ i * 4 ^ (11 - i) * lbNum (t - i) : ℕ) : ℝ) /
            (256 * 256 * 4 ^ 11 : ℝ) := by
      push_cast [lb]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht12 : t < 12 := Finset.mem_range.mp ht
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi11 : i ≤ 11 := le_trans (Finset.mem_Icc.mp hi).2 (by omega)
      have hpow4 : (3 / 4 : ℝ) ^ i = (3 : ℝ) ^ i * (4 : ℝ) ^ (11 - i) / (4 : ℝ) ^ 11 := by
        rw [div_pow, div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add,
          show 11 - i + i = 11 by omega]
      rw [hpow4]; field_simp
    rw [hterm_eq, show (1 : ℝ) ^ ((1 : ℝ) + 1) / (1 - (3 / 4 : ℝ)) = 4 by
      rw [Real.one_rpow]; norm_num, lt_div_iff₀ (by positivity)]
    exact hnat_r
  exact hnum.trans_le hsum_le

/-- Under `LocalConvexDescentAssumption` (Assumption 3.1(A4)), the infimum
`C₄ := sInf {x | ∃ t ≥ t₂, x = ∫ f(W_{t₂}) - ∫ f(W_t)}` always equals `0`. -/
theorem erratum_assum2_C4_eq_zero {m n Ω : Type*} [Fintype m] [Fintype n]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f : Matrix m n ℝ → ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {t₂ : ℕ}
    (hL : LocalConvexDescentAssumption μ f W t₂) :
    sInf {x : ℝ | ∃ t : ℕ, t₂ ≤ t ∧ x = (∫ ω, f (W t₂ ω) ∂μ) - (∫ ω, f (W t ω) ∂μ)} = 0 :=
  hL.c4_eq_zero

/-- Counterexample on `Matrix (Fin 1) (Fin 1) ℝ` refuting a strict positive-constant
`Ω(1 / ∑ η_t)` lower convergence rate in `\label{thm:sgd_convergence_rate_lower}`: on the
quadratic `f(W) = (1/2)‖W‖²` with noiseless mini-batch SGD (`σ = 0`), `W_0 = 1`,
`η_t = 1 / (t + 1)`, and `b_t = 1`, all standing assumptions (`HolderErmAssumption`,
`StochasticBatchProcess`, `\eqref{sgd_condition}`, and `LocalConvexDescentAssumption` at `t₂ = 1`)
hold, yet `W_t = 0` for all `t ≥ 1`, so `C₄ = 0` and the Cesàro mean gradient norm is identically
`0 < c / ∑ η_t` for every `c > 0` and every `T ≥ 1`. -/
theorem erratum_lower_omega_counterexample :
    ∃ (μ : Measure Unit) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (f : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ → ℝ)
      (grad : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (g : Unit → Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (W : ℕ → Unit → Matrix (Fin 1) (Fin 1) ℝ)
      (ξ : ℕ → Unit → Fin 1 → Unit),
      let η : ℕ → ℝ := fun t ↦ 1 / (t + 1 : ℝ)
      let b : ℕ → ℕ := fun _ ↦ 1
      HolderErmAssumption 1 (fun _ ↦ (1 : ℝ)) f grad (fun _ ↦ 0) ∧
      StochasticBatchProcess μ ℱ 2 0 b (ermGrad grad) g W ξ ∧
      (∀ ω, W 0 ω = Matrix.of fun _ _ ↦ (1 : ℝ)) ∧
      (∀ t ω, W (t + 1) ω = W t ω - η t • miniBatchGrad (b t) g (ξ t ω) (W t ω)) ∧
      (¬ Summable η ∧ Summable (fun t ↦ η t ^ ((1 : ℝ) + 1)) ∧
        Summable (fun t ↦ η t ^ ((1 : ℝ) + 1) / (b t : ℝ) ^ ((2 : ℝ) - 1))) ∧
      LocalConvexDescentAssumption μ (erm f) W 1 ∧
      sInf {x : ℝ | ∃ t : ℕ, 1 ≤ t ∧
        x = (∫ ω, erm f (W 1 ω) ∂μ) - (∫ ω, erm f (W t ω) ∂μ)} = 0 ∧
      ∀ c : ℝ, 0 < c → ∀ T : ℕ, 1 ≤ T →
        (∑ t ∈ Finset.Ico 1 (T + 1), η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ) /
            (∑ t ∈ Finset.Ico 1 (T + 1), η t) <
          c / (∑ t ∈ Finset.Ico 1 (T + 1), η t) := by
  let μ : Measure Unit := Measure.dirac ()
  have hprob : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) := constDiscreteFiltration Unit
  let f : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun _ W ↦ (1 / 2 : ℝ) * ‖W‖ ^ 2
  let grad : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ W ↦ W
  let g : Unit → Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ W ↦ W
  let η : ℕ → ℝ := fun t ↦ 1 / (t + 1 : ℝ)
  let b : ℕ → ℕ := fun _ ↦ 1
  let W : ℕ → Unit → Matrix (Fin 1) (Fin 1) ℝ := fun t _ ↦ if t = 0 then mat1 1 else 0
  let ξ : ℕ → Unit → Fin 1 → Unit := fun _ _ _ ↦ ()
  have herm_eq : ∀ X : Matrix (Fin 1) (Fin 1) ℝ, erm f X = (1 / 2 : ℝ) * ‖X‖ ^ 2 :=
    fun X ↦ by simp [erm_apply, f]
  have hermGrad_eq : ∀ X : Matrix (Fin 1) (Fin 1) ℝ, ermGrad grad X = X :=
    fun X ↦ by simp [ermGrad_apply, grad]
  have hHolder : HolderErmAssumption 1 (fun _ ↦ (1 : ℝ)) f grad (fun _ ↦ 0) := by
    have hmat0 : mat1 0 = (0 : Matrix (Fin 1) (Fin 1) ℝ) := by ext i j; rfl
    simpa only [hmat0, sub_zero] using holderErm_shifted_quad 0
  have hProcess : StochasticBatchProcess μ ℱ 2 0 b (ermGrad grad) g W ξ := by
    refine ⟨hprob, fun _ ↦ Nat.one_pos, measurable_snd,
      by rw [show ermGrad grad = id from funext hermGrad_eq]; exact continuous_id,
      fun _ ↦ measurable_of_finite _, ⟨mat1 1, fun _ ↦ rfl⟩,
      fun _ ↦ measurable_of_finite _, fun _ ↦ iIndepFun_of_subsingleton _,
      fun _ i ↦ by rw [Subsingleton.elim i ⟨0, Nat.one_pos⟩], fun _ ↦ ?_,
      fun _ ↦ by rw [comap_const_eq_bot]; exact (indep_bot_right _).symm⟩
    refine ⟨hprob, one_lt_two, le_rfl, le_rfl, measurable_of_finite _,
      fun _ ↦ measurable_const,
      fun X ↦ integrable_matrix_of_finite_space (fun _ : Unit ↦ X),
      fun X ↦ integrable_real_of_finite_space (fun _ : Unit ↦ ‖X - ermGrad grad X‖ ^ (2 : ℝ)),
      fun X ↦ by rw [integral_dirac, hermGrad_eq], fun X ↦ by
        simp [pVariance_apply, μ, g, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]⟩
  have hW_rec : ∀ t ω, W (t + 1) ω = W t ω - η t • miniBatchGrad (b t) g (ξ t ω) (W t ω) := by
    intro t ω
    cases t with
    | zero =>
      ext i j; fin_cases i; fin_cases j
      simp [W, η, b, miniBatchGrad_apply, g, mat1]
    | succ k =>
      simp [W, b, miniBatchGrad_apply, g]
  have hcond : ¬ Summable η ∧ Summable (fun t ↦ η t ^ ((1 : ℝ) + 1)) ∧
      Summable (fun t ↦ η t ^ ((1 : ℝ) + 1) / (b t : ℝ) ^ ((2 : ℝ) - 1)) := by
    have hnot : ¬ Summable η := by
      simpa only [η, Real.rpow_one] using
        appendix_not_summable_eta (η := 1) (a := 1) zero_lt_one le_rfl
    have hsum2 : Summable (fun t ↦ η t ^ ((1 : ℝ) + 1)) := by
      simpa only [η, Real.rpow_one] using
        appendix_summable_eta_rpow (η := 1) (a := 1) (ν := 1) zero_le_one (by norm_num)
          (by norm_num)
    exact ⟨hnot, hsum2, by simpa only [b, Nat.cast_one, Real.one_rpow, div_one] using hsum2⟩
  have hset : {x : ℝ | ∃ t : ℕ, 1 ≤ t ∧
      x = (∫ ω, erm f (W 1 ω) ∂μ) - (∫ ω, erm f (W t ω) ∂μ)} = {0} := by
    ext x
    change (∃ t : ℕ, 1 ≤ t ∧ x = (∫ ω, erm f (W 1 ω) ∂μ) - (∫ ω, erm f (W t ω) ∂μ)) ↔ x = 0
    refine ⟨?_, fun h ↦ h ▸ ⟨1, le_rfl, (sub_self _).symm⟩⟩
    rintro ⟨t, ht, rfl⟩
    have ht0 : t ≠ 0 := by omega
    have hWt : W t () = 0 := by simp only [W, ht0, ↓reduceIte]
    have hW1 : W 1 () = 0 := by simp only [W, one_ne_zero, ↓reduceIte]
    simp only [μ, integral_dirac, hWt, hW1, sub_self]
  have hLoc : LocalConvexDescentAssumption μ (erm f) W 1 := by
    refine ⟨⟨0, 1, zero_lt_one, ?_, fun t ht ↦ ae_of_all μ fun _ ↦ by
        have ht0 : t ≠ 0 := by omega
        simp only [W, ht0, ↓reduceIte, Metric.mem_closedBall, dist_self, zero_le_one]⟩,
      by rw [hset]; exact bddBelow_singleton, by rw [hset, csInf_singleton]⟩
    have hconv_all : ConvexOn ℝ Set.univ (erm f) := by
      rw [show erm f = fun X ↦ (1 / 2 : ℝ) * ‖X‖ ^ 2 from funext herm_eq]
      refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
      have htri : ‖a • X + b • Y‖ ≤ a * ‖X‖ + b * ‖Y‖ :=
        (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
      have hsq : ‖a • X + b • Y‖ ^ 2 ≤ a * ‖X‖ ^ 2 + b * ‖Y‖ ^ 2 := by
        have h1 : ‖a • X + b • Y‖ ^ 2 ≤ (a * ‖X‖ + b * ‖Y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2 : a * ‖X‖ ^ 2 + b * ‖Y‖ ^ 2 - (a * ‖X‖ + b * ‖Y‖) ^ 2 =
            a * b * (‖X‖ - ‖Y‖) ^ 2 := by
          rw [show a = 1 - b by linarith]; ring
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖X‖ - ‖Y‖))]
      simp only [smul_eq_mul]; nlinarith
    exact hconv_all.subset (Set.subset_univ _) (convex_closedBall 0 1)
  refine ⟨μ, ℱ, f, grad, g, W, ξ, hHolder, hProcess, fun _ ↦ rfl, hW_rec, hcond, hLoc,
    hLoc.c4_eq_zero, fun c hc T hT ↦ ?_⟩
  have hnum_zero : ∑ t ∈ Finset.Ico 1 (T + 1), η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by
      have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
      have ht0 : t ≠ 0 := by omega
      have hWt : W t () = 0 := by simp only [W, ht0, ↓reduceIte]
      simp only [μ, integral_dirac, hermGrad_eq, hWt, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero]
  have hden_pos : 0 < ∑ t ∈ Finset.Ico 1 (T + 1), η t :=
    Finset.sum_pos (fun t _ ↦ by dsimp only [η]; positivity)
      ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  rw [hnum_zero, zero_div]
  exact div_pos hc hden_pos

end ErrataCounterexamples

/-! ### Non-degenerate rectangular heavy-tailed Hölder ERM witness (`Matrix (Fin 3) (Fin 2) ℝ`) -/

section IntendedDomainWitness

/-- Non-degenerate intended-domain joint-inhabitation witness on rectangular `3 × 2` real matrices
(`Matrix (Fin 3) (Fin 2) ℝ`, `2 = card (Fin 2) < card (Fin 3) = 3`): constructs `N = 2` distinct
strictly non-Lipschitz `(1/2, 1)`-Hölder-smooth losses with `ermGrad grad W₀ ≠ 0`, an
infinite-product probability space `(Ω, μ, ℱ, ξ)` carrying i.i.d. Rademacher mini-batches of size
`b_t = 2 ^ t` with heavy-tailed moment exponent `p = 3 / 2 ∈ (1, 2)` (`1 + ν = p < 2`) and strictly
positive `p`-variance `pVariance (3 / 2) μ ... = 1 > 0` (`σ = 1`), and the canonical Muon (`β = 0`)
trajectory, jointly satisfying `HolderErmAssumption`, `StochasticBatchProcess`,
`\eqref{sgd_condition}`, `\eqref{muon_without_condition}`, `\eqref{muon_condition}`, almost-sure
convergence, and the `O(1 / T ^ (1 / 5))` polynomial rate. -/
theorem intended_domain_heavy_tailed_erm_witness :
    let Ω := ∀ t : ℕ, Fin (2 ^ t) → Bool
    ∃ (μ : Measure Ω) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω))
      (f : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ → ℝ)
      (grad : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ → Matrix (Fin 3) (Fin 2) ℝ)
      (g : Bool → Matrix (Fin 3) (Fin 2) ℝ → Matrix (Fin 3) (Fin 2) ℝ)
      (W O : ℕ → Ω → Matrix (Fin 3) (Fin 2) ℝ)
      (ξ : ∀ t : ℕ, Ω → Fin (2 ^ t) → Bool)
      (W₀ : Matrix (Fin 3) (Fin 2) ℝ),
      let ν : ℝ := 1 / 2; let p : ℝ := 3 / 2; let σ : ℝ := 1
      let a : ℝ := 4 / 5; let β : ℝ := 1 / 2; let η : ℕ → ℝ := fun t ↦ 1 / (t + 1 : ℝ) ^ a
      let b : ℕ → ℕ := fun t ↦ 2 ^ t
      let L : Fin 2 → ℝ := fun _ ↦ 1; let fStar : Fin 2 → ℝ := fun _ ↦ 0
      (2 ≤ Fintype.card (Fin 2) ∧ Fintype.card (Fin 2) < Fintype.card (Fin 3)) ∧
      HolderErmAssumption ν L f grad fStar ∧
      f 0 ≠ f 1 ∧
      (∀ M : ℝ, ¬ Optimization.HasHolderGradOn 1 M (f 0) (grad 0) Set.univ) ∧
      ermGrad grad W₀ ≠ 0 ∧
      StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ ∧
      (1 + ν ≤ p ∧ p < 2) ∧
      (∀ (t : ℕ) (X : Matrix (Fin 3) (Fin 2) ℝ),
        0 < pVariance p μ (fun ω ↦ g (ξ t ω ⟨0, pow_pos zero_lt_two t⟩) X)) ∧
      (∀ ω, W 0 ω = W₀) ∧
      (∀ t ω, O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin 3) (Fin 2))
        (miniBatchGrad (b t) g (ξ t ω) (W t ω))) ∧
      (∀ t ω, W (t + 1) ω = W t ω - η t • O t ω) ∧
      (¬ Summable η ∧ Summable (fun t ↦ η t ^ (1 + ν)) ∧
        Summable (fun t ↦ η t ^ (1 + ν) / (b t : ℝ) ^ (p - 1)) ∧
        Summable (fun t ↦ η t / (b t : ℝ) ^ ((p - 1) / p)) ∧
        Summable (fun t ↦ η t * β ^ t) ∧
        Summable (fun t ↦ η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * η (t - i) ^ ν) ∧
        Summable (fun t ↦ η t * ∑ i ∈ Finset.range (t + 1),
          β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p))) ∧
      (∀ᵐ ω ∂μ, Filter.liminf (fun t ↦ ‖ermGrad grad (W t ω)‖) atTop = 0) ∧
      (∃ C > 0, ∀ T ≥ 1,
        (∑ t ∈ Finset.range T, η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) /
          (∑ t ∈ Finset.range T, η t) ≤ C / (T : ℝ) ^ (1 - a) ∧
        ∃ t ∈ Finset.range T,
          (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) ≤ C / (T : ℝ) ^ (1 - a)) := by
  let coin : Measure Bool := boolProbMeasure (1 / 2) (1 / 2)
  have hcoin_prob : IsProbabilityMeasure coin := boolProbMeasure_isProb (by ext; norm_num)
  let b : ℕ → ℕ := fun t ↦ 2 ^ t
  have hb_pos : ∀ t : ℕ, 0 < b t := fun t ↦ pow_pos zero_lt_two t
  let batchMeasure : ∀ t : ℕ, Measure (Fin (b t) → Bool) :=
    fun t ↦ Measure.infinitePi (fun _ : Fin (b t) ↦ coin)
  let Ω : Type := ∀ t : ℕ, Fin (b t) → Bool
  let μ : Measure Ω := Measure.infinitePi batchMeasure
  let ξ : ∀ t : ℕ, Ω → Fin (b t) → Bool := fun t ω ↦ ω t
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun t ↦ TauCeti.Probability.blockSigma ξ (Set.Iic t)
      mono' := fun _ _ hst ↦ TauCeti.Probability.blockSigma_mono (Set.Iic_subset_Iic.mpr hst)
      le' := fun t ↦ TauCeti.Probability.blockSigma_le _ fun s _ ↦ measurable_pi_apply s }
  have hξ_step_indep : iIndepFun ξ μ :=
    iIndepFun_infinitePi (P := batchMeasure) (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have hmap_batch : ∀ t : ℕ, μ.map (ξ t) = batchMeasure t :=
    fun t ↦ Measure.infinitePi_map_eval batchMeasure t
  have hmap_coord : ∀ (t : ℕ) (i : Fin (b t)), μ.map (fun ω : Ω ↦ ξ t ω i) = coin := by
    intro t i
    have hcomp : (fun ω : Ω ↦ ξ t ω i) = (fun x : Fin (b t) → Bool ↦ x i) ∘ ξ t := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply t), hmap_batch t]
    exact Measure.infinitePi_map_eval (fun _ : Fin (b t) ↦ coin) i
  have hξ_coord_indep : ∀ t : ℕ, iIndepFun (fun i (ω : Ω) ↦ ξ t ω i) μ := by
    intro t
    have hmeas : ∀ i : Fin (b t), Measurable (fun ω : Ω ↦ ξ t ω i) :=
      fun i ↦ (measurable_pi_apply i).comp (measurable_pi_apply t)
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hmeas]
    change μ.map (ξ t) = Measure.infinitePi (fun i : Fin (b t) ↦ μ.map (fun ω : Ω ↦ ξ t ω i))
    simp_rw [hmap_batch t, hmap_coord t]
    rfl
  have hindep_past : ∀ t : ℕ,
      Indep (MeasurableSpace.comap (ξ (t + 1)) inferInstance) (ℱ t) μ := by
    intro t
    have hdisj : Disjoint ({t + 1} : Set ℕ) (Set.Iic t) := by
      rw [Set.disjoint_singleton_left, Set.mem_Iic]; omega
    have hblk := TauCeti.Probability.indep_blockSigma_of_disjoint hξ_step_indep
      (fun s ↦ measurable_pi_apply s) hdisj
    have hle : MeasurableSpace.comap (ξ (t + 1)) inferInstance ≤
        TauCeti.Probability.blockSigma ξ {t + 1} :=
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := ξ)
        (Set.mem_singleton (t + 1))).comap_le
    exact indep_of_indep_of_le_left hblk hle
  let E₀₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.single 0 0 1
  let E₁₁ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.single 1 1 1
  let E₂₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.single 2 0 1
  have hE₀₀_norm : ‖E₀₀‖ = 1 := norm_matrix_single_one 0 0
  have hE₁₁_norm : ‖E₁₁‖ = 1 := norm_matrix_single_one 1 1
  have hE₂₀_norm : ‖E₂₀‖ = 1 := norm_matrix_single_one 2 0
  let u : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ := fun k ↦ if k = 0 then E₀₀ else E₁₁
  have hu_norm : ∀ k : Fin 2, ‖u k‖ = 1 := fun k ↦ by fin_cases k <;> simp [u, hE₀₀_norm, hE₁₁_norm]
  let ν : ℝ := 1 / 2; let p : ℝ := 3 / 2; let σ : ℝ := 1
  let a : ℝ := 4 / 5; let β : ℝ := 1 / 2; let η : ℕ → ℝ := fun t ↦ 1 / (t + 1 : ℝ) ^ a
  let L : Fin 2 → ℝ := fun _ ↦ 1; let fStar : Fin 2 → ℝ := fun _ ↦ 0
  let f : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ → ℝ :=
    fun k X ↦ (1 / (1 + ν)) * (max 0 ⟪u k, X⟫_ℝ) ^ (1 + ν)
  let grad : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ → Matrix (Fin 3) (Fin 2) ℝ :=
    fun k X ↦ ((1 : ℝ) * (max 0 ⟪u k, X⟫_ℝ) ^ ν) • u k
  let W₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.single 0 0 2 + Matrix.single 1 1 2
  let g : Bool → Matrix (Fin 3) (Fin 2) ℝ → Matrix (Fin 3) (Fin 2) ℝ :=
    fun s X ↦ ermGrad grad X + (if s then (1 : ℝ) else -1) • E₂₀
  have hcard : Fintype.card (Fin 2) ≤ Fintype.card (Fin 3) := by decide
  let W : ℕ → Ω → Matrix (Fin 3) (Fin 2) ℝ := muonNoMomentumSeq hcard η b g ξ W₀
  let O : ℕ → Ω → Matrix (Fin 3) (Fin 2) ℝ := muonNoMomentumOrth hcard η b g ξ W₀
  have hHolder : HolderErmAssumption ν L f grad fStar :=
    ⟨by decide, by norm_num [ν], by norm_num [ν], fun _ ↦ zero_lt_one,
      fun k ↦ hasHolderGradOn_matrix_max_inner_rpow (by norm_num [ν]) (by norm_num [ν])
        zero_le_one (hu_norm k),
      fun _ _ ↦ mul_nonneg (by norm_num [ν]) (Real.rpow_nonneg (le_max_left 0 _) _)⟩
  have hf_distinct : f 0 ≠ f 1 := by
    intro heq
    have hval := congr_fun heq E₀₀
    have h0 : ⟪u 0, E₀₀⟫_ℝ = 1 := by
      change ⟪Matrix.single 0 0 (1 : ℝ), E₀₀⟫_ℝ = 1
      rw [inner_matrix_single_one]; simp [E₀₀]
    have h1 : ⟪u 1, E₀₀⟫_ℝ = 0 := by
      change ⟪Matrix.single 1 1 (1 : ℝ), E₀₀⟫_ℝ = 0
      rw [inner_matrix_single_one]; simp [E₀₀]
    dsimp only [f] at hval
    rw [h0, h1, max_eq_right zero_le_one, max_self, Real.one_rpow, mul_one,
      Real.zero_rpow (by norm_num [ν] : (1 : ℝ) + ν ≠ 0), mul_zero] at hval
    norm_num [ν] at hval
  have hf_not_lip : ∀ M : ℝ, ¬ Optimization.HasHolderGradOn 1 M (f 0) (grad 0) Set.univ := by
    intro M hLip
    have hM : 0 ≤ M := hLip.nonneg
    have hM1_pos : 0 < M + 1 := by linarith
    let r : ℝ := 1 / (M + 1) ^ 2
    have hr_pos : 0 < r := div_pos zero_lt_one (sq_pos_of_pos hM1_pos)
    have hbd := hLip.norm_sub_le (Set.mem_univ 0) (Set.mem_univ (r • E₀₀))
    have hg0 : grad 0 0 = 0 := by
      simp [grad, Real.zero_rpow (by norm_num [ν] : ν ≠ 0)]
    have hinner_r : ⟪u 0, r • E₀₀⟫_ℝ = r := by
      change ⟪Matrix.single 0 0 (1 : ℝ), r • E₀₀⟫_ℝ = r
      rw [inner_matrix_single_one]; simp [E₀₀]
    have hr_sqrt : r ^ ν = 1 / (M + 1) := by
      dsimp only [ν, r]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hM1_pos.le]
    have hgy : grad 0 (r • E₀₀) = (1 / (M + 1)) • E₀₀ := by
      dsimp only [grad]
      rw [hinner_r, max_eq_right hr_pos.le, hr_sqrt, one_mul]
      rfl
    rw [hg0, hgy, sub_zero, sub_zero, Real.rpow_one, norm_smul, norm_smul,
      Real.norm_of_nonneg (div_nonneg zero_le_one hM1_pos.le),
      Real.norm_of_nonneg hr_pos.le, hE₀₀_norm, mul_one, mul_one] at hbd
    have hmul := mul_le_mul_of_nonneg_right hbd (sq_nonneg (M + 1))
    have hlhs : 1 / (M + 1) * (M + 1) ^ 2 = M + 1 := by field_simp [hM1_pos.ne']
    have hrhs : M * r * (M + 1) ^ 2 = M := by dsimp only [r]; field_simp [hM1_pos.ne']
    linarith
  have hgrad_W0_ne : ermGrad grad W₀ ≠ 0 := by
    intro hzero
    have h00 : ermGrad grad W₀ 0 0 = 0 := congr_fun (congr_fun hzero 0) 0
    have hu0 : ⟪u 0, W₀⟫_ℝ = 2 := by
      change ⟪Matrix.single 0 0 (1 : ℝ), W₀⟫_ℝ = 2
      rw [inner_matrix_single_one]; simp [W₀]
    have hg0_00 : grad 0 W₀ 0 0 = (2 : ℝ) ^ ν := by
      dsimp only [grad]
      rw [hu0, max_eq_right zero_le_two, one_mul]
      change ((2 : ℝ) ^ ν • E₀₀) 0 0 = (2 : ℝ) ^ ν
      simp [E₀₀]
    have hg1_00 : grad 1 W₀ 0 0 = 0 := by
      dsimp only [grad]
      change ((1 * max 0 ⟪u 1, W₀⟫_ℝ ^ ν) • E₁₁) 0 0 = 0
      simp [E₁₁]
    rw [ermGrad_apply, Fin.sum_univ_two] at h00
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Nat.cast_ofNat,
      hg0_00, hg1_00] at h00
    linarith [Real.rpow_pos_of_pos zero_lt_two ν]
  have hnoise_norm : ∀ (s : Bool) (X : Matrix (Fin 3) (Fin 2) ℝ),
      ‖g s X - ermGrad grad X‖ = 1 := fun s X ↦ by
    dsimp only [g]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hE₂₀_norm, mul_one]
    cases s <;> norm_num
  have hcoord_pvar : ∀ (t : ℕ) (X : Matrix (Fin 3) (Fin 2) ℝ),
      Integrable (fun ω : Ω ↦ g (ξ t ω ⟨0, hb_pos t⟩) X) μ ∧
      (∫ ω : Ω, g (ξ t ω ⟨0, hb_pos t⟩) X ∂μ) = ermGrad grad X ∧
      pVariance p μ (fun ω : Ω ↦ g (ξ t ω ⟨0, hb_pos t⟩) X) = 1 := by
    intro t X
    set ξ₀ : Ω → Bool := fun ω ↦ ξ t ω ⟨0, hb_pos t⟩
    have hξ₀_meas : Measurable ξ₀ := (measurable_pi_apply _).comp (measurable_pi_apply t)
    have hsm_g : StronglyMeasurable (fun s : Bool ↦ g s X) :=
      stronglyMeasurable_of_measurable_matrix (measurable_of_finite _)
    have hint_coin : Integrable (fun s : Bool ↦ g s X) coin :=
      integrable_matrix_of_finite_space (fun s : Bool ↦ g s X)
    have hint_μ : Integrable (fun ω : Ω ↦ g (ξ₀ ω) X) μ := by
      rw [← hmap_coord t ⟨0, hb_pos t⟩] at hint_coin
      exact (integrable_map_measure hsm_g.aestronglyMeasurable hξ₀_meas.aemeasurable).mp hint_coin
    have hunb : (∫ ω : Ω, g (ξ₀ ω) X ∂μ) = ermGrad grad X := by
      calc (∫ ω : Ω, g (ξ₀ ω) X ∂μ)
          = ∫ s : Bool, g s X ∂(μ.map ξ₀) :=
              (integral_map hξ₀_meas.aemeasurable hsm_g.aestronglyMeasurable).symm
        _ = ∫ s : Bool, g s X ∂coin := by rw [hmap_coord t ⟨0, hb_pos t⟩]
        _ = ((1 / 2 : ℝ≥0) : ℝ) • g true X + ((1 / 2 : ℝ≥0) : ℝ) • g false X :=
              integral_boolProbMeasure _
        _ = ermGrad grad X := by
              ext i j; simp [g, Matrix.add_apply, Matrix.smul_apply]; ring
    have hpv : pVariance p μ (fun ω : Ω ↦ g (ξ₀ ω) X) = 1 := by
      rw [pVariance_apply, hunb]
      have hconst1 : (fun ω : Ω ↦ ‖g (ξ₀ ω) X - ermGrad grad X‖ ^ p) = fun _ ↦ (1 : ℝ) := by
        ext ω; rw [hnoise_norm, Real.one_rpow]
      rw [hconst1, integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact ⟨hint_μ, hunb, hpv⟩
  have hProcess : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ :=
    stochasticBatchProcess_muonNoMomentumSeq hcard η W₀ hb_pos
      (fun s ↦ hHolder.continuous_ermGrad.add continuous_const)
      hHolder.continuous_ermGrad
      (fun t ↦ TauCeti.Probability.measurable_blockSigma_of_mem (Z := ξ) (Set.mem_Iic.mpr le_rfl))
      hξ_coord_indep
      (fun t i ↦ by rw [hmap_coord t i, hmap_coord t ⟨0, hb_pos t⟩])
      (fun t ↦
        { isProb := inferInstance
          one_lt_p := by norm_num [p]
          p_le_two := by norm_num [p]
          sigma_nonneg := by norm_num [σ]
          measurable_xi := (measurable_pi_apply _).comp (measurable_pi_apply t)
          measurable_g := fun _ ↦ measurable_of_finite _
          integrable_g := fun X ↦ (hcoord_pvar t X).1
          integrable_noise_rpow := fun X ↦ by
            have h1 : (fun ω : Ω ↦ ‖g (ξ t ω ⟨0, hb_pos t⟩) X - ermGrad grad X‖ ^ p) =
                fun _ ↦ (1 : ℝ) := by
              ext ω; rw [hnoise_norm, Real.one_rpow]
            rw [h1]; exact integrable_const 1
          unbiased := fun X ↦ (hcoord_pvar t X).2.1
          pVariance_le := fun X ↦ by rw [(hcoord_pvar t X).2.2]; norm_num [σ, p] })
      hindep_past
  have hsgd_cond := appendix_sgd_series_conditions (η := 1) (a := a) (ν := ν) (p := p) (δ := 2)
    (b := 1) zero_lt_one (by norm_num [a]) (by norm_num [a]) (by norm_num [ν])
    (by norm_num [a, ν]) (by norm_num [p]) le_rfl one_lt_two
  have hmuon_cond := appendix_muon_series_conditions (η := 1) (a := a) (ν := ν) (p := p) (δ := 2)
    (β := β) (b := 1) zero_lt_one (by norm_num [a]) (by norm_num [a]) (by norm_num [ν])
    (by norm_num [a, ν]) (by norm_num [p]) le_rfl one_lt_two (by norm_num [β]) (by norm_num [β])
  have hmuon0_cond := appendix_muon_without_series_conditions (η := 1) (a := a) (ν := ν) (p := p)
    (δ := 2) (b := 1) zero_lt_one (by norm_num [a]) (by norm_num [a]) (by norm_num [ν])
    (by norm_num [a, ν]) (by norm_num [p]) le_rfl one_lt_two
  have hall_series : ¬ Summable η ∧ Summable (fun t ↦ η t ^ (1 + ν)) ∧
      Summable (fun t ↦ η t ^ (1 + ν) / (b t : ℝ) ^ (p - 1)) ∧
      Summable (fun t ↦ η t / (b t : ℝ) ^ ((p - 1) / p)) ∧
      Summable (fun t ↦ η t * β ^ t) ∧
      Summable (fun t ↦ η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * η (t - i) ^ ν) ∧
      Summable (fun t ↦ η t * ∑ i ∈ Finset.range (t + 1),
        β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) := by
    refine ⟨hmuon_cond.1, hmuon_cond.2.1, ?_, ?_, hmuon_cond.2.2.1, hmuon_cond.2.2.2.1, ?_⟩
    · simpa only [η, b, Nat.cast_one, one_mul, Nat.cast_pow, Nat.cast_ofNat] using hsgd_cond.2.2
    · simpa only [η, b, Nat.cast_one, one_mul, Nat.cast_pow, Nat.cast_ofNat] using hmuon0_cond.2.2
    · simpa only [η, b, Nat.cast_one, one_mul, Nat.cast_pow, Nat.cast_ofNat] using
        hmuon_cond.2.2.2.2
  have hae_conv : ∀ᵐ ω ∂μ, Filter.liminf (fun t ↦ ‖ermGrad grad (W t ω)‖) atTop = 0 :=
    (muon_no_momentum_ae_convergence hHolder hProcess hcard
      (fun t ↦ by dsimp only [η]; positivity)
      (muonNoMomentumOrth_mem_metricProjSet hcard η b g ξ W₀)
      (fun t ω ↦ muonNoMomentumSeq_succ hcard η b g ξ W₀ t ω)
      hall_series.1 hall_series.2.1 hall_series.2.2.2.1).mono fun _ h ↦ h.2.2.2.1.2.2
  have hpoly_rate := muon_no_momentum_polynomial_step_rate (η₀ := 1) (a := a) (δ := 2) (b₀ := 1)
    hHolder hProcess hcard zero_lt_one (by norm_num [a]) (by norm_num [a]) (by norm_num [a, ν])
    le_rfl one_lt_two (fun t ↦ by simp [b])
    (muonNoMomentumOrth_mem_metricProjSet hcard η b g ξ W₀)
    (fun t ω ↦ muonNoMomentumSeq_succ hcard η b g ξ W₀ t ω)
    (fun ω ↦ muonNoMomentumSeq_zero hcard η b g ξ W₀ ω)
  exact ⟨μ, ℱ, f, grad, g, W, O, ξ, W₀, ⟨by decide, by decide⟩, hHolder,
    hf_distinct, hf_not_lip, hgrad_W0_ne, hProcess, ⟨by norm_num [ν, p], by norm_num [p]⟩,
    fun t X ↦ by rw [(hcoord_pvar t X).2.2]; exact zero_lt_one,
    fun ω ↦ muonNoMomentumSeq_zero hcard η b g ξ W₀ ω,
    muonNoMomentumOrth_mem_metricProjSet hcard η b g ξ W₀,
    fun t ω ↦ muonNoMomentumSeq_succ hcard η b g ξ W₀ t ω,
    hall_series, hae_conv, hpoly_rate⟩

end IntendedDomainWitness

end Papers.arxiv_2603_15059

end
