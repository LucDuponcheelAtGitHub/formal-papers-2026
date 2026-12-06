module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youwei Yu, Jionghao Wang, Zhengming Yu,
   Wenping Wang, Lantao Liu, "Learning What Matters: Adaptive Information-Theoretic Objectives
   for Robot Exploration", arXiv:2605.12084 (v1), https://arxiv.org/abs/2605.12084v1, DOI:
   https://doi.org/10.15607/RSS.2026.XXII.137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Defs
public import Papers.arxiv_2605_12084.FisherRegularity
public import Papers.arxiv_2605_12084.MDP
public import TauCeti.Analysis.Matrix.Sqrt
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Quasi-Optimal Experimental Design, Residual Score Prediction, and Agnostic Suboptimality

This module formalizes the Schur-complement Quasi-Optimal Experimental Design (QOED) objective,
its minimum-mean-squared-error linear-prediction characterization, the trace quasi-optimality
guarantee with respect to full Bayesian Optimal Experimental Design (BOED), adaptive index
selection, and the non-quasi-optimality of the coordinate-restricted agnostic trace objective for
Youwei Yu, Jionghao Wang, Zhengming Yu, Wenping Wang, and Lantao Liu, *Learning What Matters:
Adaptive Information-Theoretic Objectives for Robot Exploration*, `arXiv:2605.12084v1` (DOI:
`10.15607/RSS.2026.XXII.137`), under standard Lean axioms.

## Source correspondence & formalization notes

* `main.tex` (`arXiv:2605.12084v1`): Algorithm 1, Eq. (10)–(15), Theorem 1, Corollary 1,
  and Proposition 2 (Appendix E).
* When $\mathbf{k} = \{1, \dots, m\}$ ($\overline{\mathbf{k}} = \emptyset$), `agnosticObjective`
  equals the full BOED trace (`agnosticObjective_univ`), so `kᶜ.Nonempty` is required in
  `agnostic_not_quasi_optimal_two_policy` and `agnostic_not_quasi_optimal_mdp`; see
  `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_12084

open Filter InnerProductSpace MeasureTheory ProbabilityTheory TauCeti.Probability Topology
open scoped ENNReal Matrix MatrixOrder

/-! ### QOED Schur Complement, Confounding Penalty, and Empirical FIM -/

/-- Nuisance-adjusted Fisher information matrix (Schur complement)
$\mathcal{I}_{\mathbf{k} \mid \overline{\mathbf{k}}}$. -/
def schurInfo {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m)) : Matrix k k ℝ :=
  principalBlock F k - fimBlock F k (kᶜ) * (principalBlock F (kᶜ))⁻¹ * fimBlock F (kᶜ) k
theorem schurInfo_def {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m)) :
    schurInfo F k = principalBlock F k -
      fimBlock F k (kᶜ) * (principalBlock F (kᶜ))⁻¹ * fimBlock F (kᶜ) k := by rfl

/-- Ridge-stabilized Schur complement using $(\mathcal{F}_{\overline{\mathbf{k}}
\overline{\mathbf{k}}} + \varepsilon I)^{-1}$. -/
def stabilizedSchurInfo {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m)) (ε : ℝ) :
    Matrix k k ℝ :=
  principalBlock F k - fimBlock F k (kᶜ) * (principalBlock F (kᶜ) + ε • 1)⁻¹ * fimBlock F (kᶜ) k
theorem stabilizedSchurInfo_def {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m))
    (ε : ℝ) : stabilizedSchurInfo F k ε = principalBlock F k -
      fimBlock F k (kᶜ) * (principalBlock F (kᶜ) + ε • 1)⁻¹ * fimBlock F (kᶜ) k := by rfl

/-- Positive definiteness of $\mathcal{F}_{\overline{\mathbf{k}}\overline{\mathbf{k}}} +
\varepsilon I$ for $\mathcal{F} \succeq 0$ and $\varepsilon > 0$. -/
theorem posDef_principalBlock_add_smul_one {m : ℕ} {F : Matrix (Fin m) (Fin m) ℝ}
    (hF : F.PosSemidef) (k : Finset (Fin m)) {ε : ℝ} (hε : 0 < ε) :
    (principalBlock F (kᶜ) + ε • 1).PosDef := by
  rw [add_comm, principalBlock_def, fimBlock_def]
  exact (Matrix.PosDef.one.smul hε).add_posSemidef (hF.submatrix Subtype.val)

/-- Confounding trace penalty $C = \mathrm{tr}(\mathcal{F}_{\mathbf{k}\overline{\mathbf{k}}}
\mathcal{F}_{\overline{\mathbf{k}}\overline{\mathbf{k}}}^{-1}
\mathcal{F}_{\overline{\mathbf{k}}\mathbf{k}})$. -/
def confoundingPenalty {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m)) : ℝ :=
  (fimBlock F k (kᶜ) * (principalBlock F (kᶜ))⁻¹ * fimBlock F (kᶜ) k).trace
theorem confoundingPenalty_def {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m)) :
    confoundingPenalty F k =
      (fimBlock F k (kᶜ) * (principalBlock F (kᶜ))⁻¹ * fimBlock F (kᶜ) k).trace := by rfl

/-- QOED trace objective $\mathcal{B}_{\mathrm{QOED}} =
\mathrm{tr}(\mathcal{I}_{\mathbf{k} \mid \overline{\mathbf{k}}})$. -/
def qoedObjective {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m)) : ℝ :=
  (schurInfo F k).trace
theorem qoedObjective_def {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m)) :
    qoedObjective F k = (schurInfo F k).trace := by rfl

/-- Expansion $\mathcal{B}_{\mathrm{QOED}} = \mathcal{B}_{\mathrm{Agnostic}} - C$. -/
theorem qoedObjective_eq_sub_confoundingPenalty {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ)
    (k : Finset (Fin m)) :
    qoedObjective F k = agnosticObjective F k - confoundingPenalty F k := by
  rw [qoedObjective_def, schurInfo_def, Matrix.trace_sub, agnosticObjective_def,
    confoundingPenalty_def]

/-- Empirical Monte Carlo Fisher information matrix $\frac{1}{N} \sum_{n=1}^N g_n g_n^\top$. -/
def empiricalFIM {m N : ℕ} (g_samples : Fin N → ParamSpace m) : Matrix (Fin m) (Fin m) ℝ :=
  (N : ℝ)⁻¹ • ∑ n : Fin N, Matrix.of fun i j ↦ g_samples n i * g_samples n j
theorem empiricalFIM_def {m N : ℕ} (g_samples : Fin N → ParamSpace m) :
    empiricalFIM g_samples =
      (N : ℝ)⁻¹ • ∑ n : Fin N, Matrix.of fun i j ↦ g_samples n i * g_samples n j := by rfl
@[simp] theorem empiricalFIM_apply {m N : ℕ} (g_samples : Fin N → ParamSpace m) (i j : Fin m) :
    empiricalFIM g_samples i j = (N : ℝ)⁻¹ * ∑ n : Fin N, g_samples n i * g_samples n j := by
  simp [empiricalFIM_def, Matrix.sum_apply]

/-- Every empirical Monte Carlo Fisher information matrix is positive semidefinite. -/
theorem posSemidef_empiricalFIM {m N : ℕ} (g_samples : Fin N → ParamSpace m) :
    (empiricalFIM g_samples).PosSemidef := by
  rw [empiricalFIM_def]
  refine (Matrix.posSemidef_sum Finset.univ fun n _ ↦ ?_).smul (inv_nonneg.mpr (Nat.cast_nonneg N))
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun _ _ ↦ mul_comm _ _), fun v ↦ ?_⟩
  rw [star_trivial]
  have hq : v ⬝ᵥ (Matrix.of (fun i j ↦ g_samples n i * g_samples n j) *ᵥ v) =
      (∑ i : Fin m, v i * g_samples n i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  exact hq ▸ sq_nonneg _

/-! ### Residual Linear Score Prediction Characterization -/

private lemma transpose_fimBlock {m : ℕ} {F : Matrix (Fin m) (Fin m) ℝ} (hF : F.IsSymm)
    (k l : Finset (Fin m)) : (fimBlock F k l)ᵀ = fimBlock F l k := by
  ext i j; simp [fimBlock_apply, hF.apply i.1 j.1]
private lemma isSymm_principalBlock {m : ℕ} {F : Matrix (Fin m) (Fin m) ℝ} (hF : F.IsSymm)
    (k : Finset (Fin m)) : (principalBlock F k).IsSymm := by
  rw [principalBlock_def]
  exact Matrix.IsSymm.ext fun i j ↦ by simp [fimBlock_apply, hF.apply i.1 j.1]
private lemma posSemidef_mul_posSemidef_mul_transpose {ι κ : Type*} [Finite ι] [Fintype κ]
    {D : Matrix κ κ ℝ} (hD : D.PosSemidef) (B : Matrix ι κ ℝ) : (B * D * Bᵀ).PosSemidef := by
  cases nonempty_fintype ι; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; simpa [Matrix.mul_assoc] using
    Matrix.isHermitian_conjTranspose_mul_mul Bᵀ hD.isHermitian, fun v ↦ ?_⟩
  rw [star_trivial, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hD).2 (Bᵀ *ᵥ v)

/-- Optimal linear predictor $\mathcal{F}_{\mathbf{k}\overline{\mathbf{k}}}
\mathcal{F}_{\overline{\mathbf{k}}\overline{\mathbf{k}}}^{-1}$ of critical score coordinates. -/
def optimalNuisancePredictor {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m)) :
    Matrix k (↥(kᶜ)) ℝ :=
  fimBlock F k (kᶜ) * (principalBlock F (kᶜ))⁻¹
theorem optimalNuisancePredictor_def {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m)) :
    optimalNuisancePredictor F k = fimBlock F k (kᶜ) * (principalBlock F (kᶜ))⁻¹ := by rfl

private lemma memLp_coord_local {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {μ : Measure Ω}
    {g : Ω → ParamSpace m} (hg : MemLp g 2 μ) (i : Fin m) : MemLp (fun ω ↦ g ω i) 2 μ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hg).ae_eq (Eventually.of_forall fun _ ↦ rfl)
private lemma memLp_finset_sum_local {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma integrable_finset_sum_local {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma integral_finset_sum_local {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) (integrable_finset_sum_local s fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
private lemma residual_mse_eq_schur_add_excess {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {μ : Measure Ω} {g : Ω → ParamSpace m} (hg : MemLp g 2 μ) (k : Finset (Fin m))
    (hkc : (principalBlock (scoreOuterMatrix μ g) (kᶜ)).PosDef) (A : Matrix k (↥(kᶜ)) ℝ) :
    ∫ ω, ‖(WithLp.toLp 2 fun i : k ↦ g ω i.1) -
        Matrix.toEuclideanLin A (WithLp.toLp 2 fun j : ↥(kᶜ) ↦ g ω j.1)‖ ^ 2 ∂μ =
      qoedObjective (scoreOuterMatrix μ g) k +
        ((A - optimalNuisancePredictor (scoreOuterMatrix μ g) k) *
          principalBlock (scoreOuterMatrix μ g) (kᶜ) *
          (A - optimalNuisancePredictor (scoreOuterMatrix μ g) k)ᵀ).trace := by
  let F := scoreOuterMatrix μ g; have hFs : F.IsSymm := isSymm_scoreOuterMatrix μ g
  let r : Ω → EuclideanSpace ℝ k := fun ω ↦ (WithLp.toLp 2 fun i : k ↦ g ω i.1) -
    Matrix.toEuclideanLin A (WithLp.toLp 2 fun j : ↥(kᶜ) ↦ g ω j.1)
  have hr_c : ∀ (i : k) (ω : Ω), r ω i = g ω i.1 - ∑ j : ↥(kᶜ), A i j * g ω j.1 :=
    fun i ω ↦ by simp [r, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hint_p : ∀ a b : Fin m, Integrable (fun ω ↦ g ω a * g ω b) μ :=
    fun a b ↦ (memLp_coord_local hg a).integrable_mul (memLp_coord_local hg b)
  have hr_lp : ∀ i : k, MemLp (fun ω ↦ r ω i) 2 μ := fun i ↦
    ((memLp_coord_local hg i.1).sub (memLp_finset_sum_local Finset.univ fun j _ ↦
      (memLp_coord_local hg j.1).const_mul (A i j))).ae_eq
        (Eventually.of_forall fun ω ↦ (hr_c i ω).symm)
  have hint_ri : ∀ i ∈ (Finset.univ : Finset k), Integrable (fun ω ↦ (r ω i) ^ 2) μ := fun i _ ↦ by
    have hm : Integrable (fun ω ↦ r ω i * r ω i) μ := (hr_lp i).integrable_mul (hr_lp i)
    simpa only [sq] using hm
  have hnorm_eq : ∫ ω, ‖r ω‖ ^ 2 ∂μ = ∑ i : k, ∫ ω, (r ω i) ^ 2 ∂μ := by
    rw [← integral_finset_sum_local Finset.univ hint_ri]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hcoord : ∀ i : k, ∫ ω, (r ω i) ^ 2 ∂μ = Matrix.diag (principalBlock F k -
      A * fimBlock F (kᶜ) k - fimBlock F k (kᶜ) * Aᵀ +
      A * principalBlock F (kᶜ) * Aᵀ) i := fun i ↦ by
    let f1 : Ω → ℝ := fun ω ↦ g ω i.1 * g ω i.1
    let f2 : Ω → ℝ := fun ω ↦ ∑ j : ↥(kᶜ), (2 * A i j) * (g ω i.1 * g ω j.1)
    let f3 : Ω → ℝ := fun ω ↦ ∑ j : ↥(kᶜ), ∑ l : ↥(kᶜ), (A i j * A i l) * (g ω j.1 * g ω l.1)
    have hexp : ∀ ω, (r ω i) ^ 2 = (f1 ω - f2 ω) + f3 ω := fun ω ↦ by
      dsimp only [f1, f2, f3]
      have h1 : 2 * g ω i.1 * ∑ j : ↥(kᶜ), A i j * g ω j.1 =
          ∑ j : ↥(kᶜ), (2 * A i j) * (g ω i.1 * g ω j.1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : (∑ j : ↥(kᶜ), A i j * g ω j.1) ^ 2 =
          ∑ j : ↥(kᶜ), ∑ l : ↥(kᶜ), (A i j * A i l) * (g ω j.1 * g ω l.1) := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hr_c i ω, sub_sq, sq (g ω i.1), h1, h2]
    have hi1 : Integrable f1 μ := hint_p i.1 i.1
    have hi2 : Integrable f2 μ :=
      integrable_finset_sum_local Finset.univ fun j _ ↦ (hint_p i.1 j.1).const_mul _
    have hi3 : Integrable f3 μ := integrable_finset_sum_local Finset.univ fun j _ ↦
      integrable_finset_sum_local Finset.univ fun l _ ↦ (hint_p j.1 l.1).const_mul _
    have hi12 : Integrable (fun ω ↦ f1 ω - f2 ω) μ := hi1.sub hi2
    simp_rw [hexp]; rw [integral_add hi12 hi3, integral_sub hi1 hi2]
    dsimp only [f1, f2, f3]
    rw [integral_finset_sum_local Finset.univ fun j _ ↦ (hint_p i.1 j.1).const_mul _,
      integral_finset_sum_local Finset.univ fun j _ ↦
        integrable_finset_sum_local Finset.univ fun l _ ↦ (hint_p j.1 l.1).const_mul _]
    simp only [integral_const_mul]
    have hs3 : (∑ j : ↥(kᶜ), ∫ ω, (∑ l : ↥(kᶜ), (A i j * A i l) * (g ω j.1 * g ω l.1)) ∂μ) =
        ∑ j : ↥(kᶜ), ∑ l : ↥(kᶜ), A i j * F j.1 l.1 * A i l :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [integral_finset_sum_local Finset.univ fun l _ ↦ (hint_p j.1 l.1).const_mul _]
        exact Finset.sum_congr rfl fun l _ ↦ by
          rw [integral_const_mul, ← scoreOuterMatrix_apply μ g j.1 l.1]; ring
    rw [hs3]; simp_rw [← scoreOuterMatrix_apply μ g]
    simp only [Matrix.diag_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, principalBlock_apply, fimBlock_apply, Finset.sum_mul]
    have hc1 : (∑ j : ↥(kᶜ), A i j * F j.1 i.1) = ∑ j : ↥(kᶜ), A i j * F i.1 j.1 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hFs.apply j.1 i.1]
    have hc2 : (∑ j : ↥(kᶜ), F i.1 j.1 * A i j) = ∑ j : ↥(kᶜ), A i j * F i.1 j.1 :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have htwo : ∑ j : ↥(kᶜ), 2 * A i j * F i.1 j.1 =
        (∑ j : ↥(kᶜ), A i j * F i.1 j.1) + ∑ j : ↥(kᶜ), A i j * F i.1 j.1 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcomm : (∑ x : ↥(kᶜ), ∑ y : ↥(kᶜ), A i y * F y.1 x.1 * A i x) =
        ∑ x : ↥(kᶜ), ∑ y : ↥(kᶜ), A i x * F x.1 y.1 * A i y := Finset.sum_comm
    rw [hc1, hc2, htwo, hcomm]; change F i.1 i.1 - _ + _ = _; ring
  have hmat : principalBlock F k - A * fimBlock F (kᶜ) k - fimBlock F k (kᶜ) * Aᵀ +
      A * principalBlock F (kᶜ) * Aᵀ = schurInfo F k +
        (A - optimalNuisancePredictor F k) * principalBlock F (kᶜ) *
          (A - optimalNuisancePredictor F k)ᵀ := by
    let D := principalBlock F (kᶜ); let B := fimBlock F k (kᶜ)
    have hDu : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hkc.isUnit
    rw [schurInfo_def, optimalNuisancePredictor_def]
    change principalBlock F k - A * fimBlock F (kᶜ) k - B * Aᵀ + A * D * Aᵀ =
      (principalBlock F k - B * D⁻¹ * fimBlock F (kᶜ) k) + (A - B * D⁻¹) * D * (A - B * D⁻¹)ᵀ
    rw [Matrix.transpose_sub, Matrix.transpose_mul, (isSymm_principalBlock hFs (kᶜ)).inv,
      transpose_fimBlock hFs k (kᶜ), Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
    have h1 : B * D⁻¹ * D = B := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul D hDu, Matrix.mul_one]
    have h2 : A * D * (D⁻¹ * fimBlock F (kᶜ) k) = A * fimBlock F (kᶜ) k := by
      rw [← Matrix.mul_assoc (A * D), Matrix.mul_assoc A D, Matrix.mul_nonsing_inv D hDu,
        Matrix.mul_one]
    rw [h1, h2, Matrix.mul_assoc B D⁻¹]; abel
  rw [hnorm_eq, show (∑ i : k, ∫ ω, (r ω i) ^ 2 ∂μ) = (principalBlock F k - A * fimBlock F (kᶜ) k -
      fimBlock F k (kᶜ) * Aᵀ + A * principalBlock F (kᶜ) * Aᵀ).trace from by
    rw [Matrix.trace]; exact Finset.sum_congr rfl fun i _ ↦ hcoord i,
    hmat, Matrix.trace_add, qoedObjective_def]

/-- Exact minimum residual mean-squared error attained by `optimalNuisancePredictor`. -/
theorem residual_mse_optimalNuisancePredictor {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {μ : Measure Ω} {g : Ω → ParamSpace m} (hg : MemLp g 2 μ) (k : Finset (Fin m))
    (hkc : (principalBlock (scoreOuterMatrix μ g) (kᶜ)).PosDef) :
    ∫ ω, ‖(WithLp.toLp 2 fun i : k ↦ g ω i.1) -
        Matrix.toEuclideanLin (optimalNuisancePredictor (scoreOuterMatrix μ g) k)
          (WithLp.toLp 2 fun j : ↥(kᶜ) ↦ g ω j.1)‖ ^ 2 ∂μ =
      qoedObjective (scoreOuterMatrix μ g) k := by
  rw [residual_mse_eq_schur_add_excess hg k hkc, sub_self, Matrix.zero_mul, Matrix.zero_mul,
    Matrix.trace_zero, add_zero]

/-- For every linear predictor $A$, `qoedObjective` lower-bounds the expected squared score
prediction residual $\mathbb{E}[\|g_{\mathbf{k}} - A g_{\overline{\mathbf{k}}}\|_2^2]$. -/
theorem qoedObjective_le_residual_mse {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {μ : Measure Ω} {g : Ω → ParamSpace m} (hg : MemLp g 2 μ) (k : Finset (Fin m))
    (hkc : (principalBlock (scoreOuterMatrix μ g) (kᶜ)).PosDef) (A : Matrix k (↥(kᶜ)) ℝ) :
    qoedObjective (scoreOuterMatrix μ g) k ≤
      ∫ ω, ‖(WithLp.toLp 2 fun i : k ↦ g ω i.1) -
          Matrix.toEuclideanLin A (WithLp.toLp 2 fun j : ↥(kᶜ) ↦ g ω j.1)‖ ^ 2 ∂μ := by
  rw [residual_mse_eq_schur_add_excess hg k hkc A]
  linarith [(posSemidef_mul_posSemidef_mul_transpose hkc.posSemidef
    (A - optimalNuisancePredictor (scoreOuterMatrix μ g) k)).trace_nonneg]

/-- `IsLeast` characterization of `qoedObjective` over all linear nuisance predictors. -/
theorem isLeast_residual_mse_qoedObjective {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {μ : Measure Ω} {g : Ω → ParamSpace m} (hg : MemLp g 2 μ) (k : Finset (Fin m))
    (hkc : (principalBlock (scoreOuterMatrix μ g) (kᶜ)).PosDef) :
    IsLeast (Set.range fun A : Matrix k (↥(kᶜ)) ℝ ↦
        ∫ ω, ‖(WithLp.toLp 2 fun i : k ↦ g ω i.1) -
            Matrix.toEuclideanLin A (WithLp.toLp 2 fun j : ↥(kᶜ) ↦ g ω j.1)‖ ^ 2 ∂μ)
      (qoedObjective (scoreOuterMatrix μ g) k) :=
  ⟨⟨optimalNuisancePredictor (scoreOuterMatrix μ g) k,
    residual_mse_optimalNuisancePredictor hg k hkc⟩,
    by rintro _ ⟨A, rfl⟩; exact qoedObjective_le_residual_mse hg k hkc A⟩

/-! ### Normalized Cross-Block Ratios and Appendix E Matrix Inequalities -/

/-- Normalized cross-block matrix $M = \mathcal{F}_{\mathbf{k}\mathbf{k}}^{-1/2}
\mathcal{F}_{\mathbf{k}\overline{\mathbf{k}}}
\mathcal{F}_{\overline{\mathbf{k}}\overline{\mathbf{k}}}^{-1/2}$. -/
def normalizedCrossBlock {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m)) :
    Matrix k (↥(kᶜ)) ℝ :=
  (CFC.sqrt (principalBlock F k))⁻¹ * fimBlock F k (kᶜ) * (CFC.sqrt (principalBlock F (kᶜ)))⁻¹
theorem normalizedCrossBlock_def {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m)) :
    normalizedCrossBlock F k = (CFC.sqrt (principalBlock F k))⁻¹ * fimBlock F k (kᶜ) *
      (CFC.sqrt (principalBlock F (kᶜ)))⁻¹ := by rfl

/-- Relative nuisance-to-critical trace ratio
$\eta = \mathrm{tr}(\mathcal{F}_{\overline{\mathbf{k}}\overline{\mathbf{k}}}) /
\mathrm{tr}(\mathcal{F}_{\mathbf{k}\mathbf{k}})$. -/
def nuisanceRatio {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m)) : ℝ :=
  (principalBlock F (kᶜ)).trace / (principalBlock F k).trace
theorem nuisanceRatio_def {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m)) :
    nuisanceRatio F k = (principalBlock F (kᶜ)).trace / (principalBlock F k).trace := by rfl

/-- Squared spectral norm $\|M\|_2^2$ of `normalizedCrossBlock`. -/
def confoundingNormSq {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m)) : ℝ :=
  Matrix.l2OpNorm (normalizedCrossBlock F k) ^ 2
theorem confoundingNormSq_def {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m)) :
    confoundingNormSq F k = Matrix.l2OpNorm (normalizedCrossBlock F k) ^ 2 := by rfl

/-- Policy-class supremum $\eta = \sup_{\pi \in \Pi} \eta(\pi)$ of `nuisanceRatio`. -/
def etaSup {Pol : Type*} {m : ℕ} (polSet : Set Pol) (F : Pol → Matrix (Fin m) (Fin m) ℝ)
    (k : Finset (Fin m)) : ℝ :=
  sSup ((fun π ↦ nuisanceRatio (F π) k) '' polSet)
theorem etaSup_def {Pol : Type*} {m : ℕ} (polSet : Set Pol) (F : Pol → Matrix (Fin m) (Fin m) ℝ)
    (k : Finset (Fin m)) :
    etaSup polSet F k = sSup ((fun π ↦ nuisanceRatio (F π) k) '' polSet) := by rfl

/-- Policy-class supremum $\beta = \sup_{\pi \in \Pi} \beta(\pi)$ of `confoundingNormSq`. -/
def betaSup {Pol : Type*} {m : ℕ} (polSet : Set Pol) (F : Pol → Matrix (Fin m) (Fin m) ℝ)
    (k : Finset (Fin m)) : ℝ :=
  sSup ((fun π ↦ confoundingNormSq (F π) k) '' polSet)
theorem betaSup_def {Pol : Type*} {m : ℕ} (polSet : Set Pol) (F : Pol → Matrix (Fin m) (Fin m) ℝ)
    (k : Finset (Fin m)) :
    betaSup polSet F k = sSup ((fun π ↦ confoundingNormSq (F π) k) '' polSet) := by rfl

/-- Strict positivity of $\mathrm{tr}(\mathcal{F}_{\mathbf{k}\mathbf{k}})$ when $\mathbf{k} \ne
\emptyset$ and $\mathcal{F}_{\mathbf{k}\mathbf{k}} \succ 0$. -/
theorem posDef_principalBlock_trace_pos {m : ℕ} {F : Matrix (Fin m) (Fin m) ℝ}
    {k : Finset (Fin m)} (hk : k.Nonempty) (hpos : (principalBlock F k).PosDef) :
    0 < (principalBlock F k).trace := by
  have _ : Nonempty k := hk.to_subtype
  exact Finset.sum_pos (fun _ _ ↦ hpos.diag_pos) Finset.univ_nonempty

/-- Nonnegativity of `confoundingPenalty` for symmetric $\mathcal{F}$ with
$\mathcal{F}_{\overline{\mathbf{k}}\overline{\mathbf{k}}} \succ 0$. -/
theorem confoundingPenalty_nonneg {m : ℕ} {F : Matrix (Fin m) (Fin m) ℝ} {k : Finset (Fin m)}
    (hF : F.IsSymm) (hkc : (principalBlock F (kᶜ)).PosDef) : 0 ≤ confoundingPenalty F k := by
  rw [confoundingPenalty_def, ← transpose_fimBlock hF k (kᶜ)]
  exact (posSemidef_mul_posSemidef_mul_transpose hkc.inv.posSemidef _).trace_nonneg

/-- Positive semidefiniteness of `schurInfo` when $\mathcal{F} \succeq 0$ and
$\mathcal{F}_{\overline{\mathbf{k}}\overline{\mathbf{k}}} \succ 0$. -/
theorem posSemidef_schurInfo {m : ℕ} {F : Matrix (Fin m) (Fin m) ℝ} {k : Finset (Fin m)}
    (hF : F.PosSemidef) (hkc : (principalBlock F (kᶜ)).PosDef) : (schurInfo F k).PosSemidef := by
  have hFs : F.IsSymm := Matrix.isHermitian_iff_isSymm.mp hF.isHermitian
  let e : k ⊕ ↥(kᶜ) → Fin m := Sum.elim Subtype.val Subtype.val
  have hsub : (F.submatrix e e).PosSemidef := hF.submatrix e
  have hbl : F.submatrix e e = Matrix.fromBlocks (principalBlock F k) (fimBlock F k (kᶜ))
      (fimBlock F k (kᶜ))ᴴ (principalBlock F (kᶜ)) := by
    ext x y; rcases x with i | i <;> rcases y with j | j <;>
      simp [e, principalBlock_apply, fimBlock_apply, hFs.apply j.1 i.1]
  rw [hbl] at hsub
  let _ : Invertible (principalBlock F (kᶜ)) := hkc.isUnit.invertible
  have hsch := (Matrix.PosDef.fromBlocks₂₂ (principalBlock F k) (fimBlock F k (kᶜ)) hkc).mp hsub
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_fimBlock hFs k (kᶜ),
    ← schurInfo_def] at hsch

/-- For symmetric PSD matrices $A, B$, $\mathrm{tr}(AB) \le \|B\|_2 \,\mathrm{tr}(A)$. -/
theorem trace_mul_le_l2OpNorm_mul_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace ≤ Matrix.l2OpNorm B * A.trace := by
  let D : Matrix ι ι ℝ := Matrix.l2OpNorm B • 1 - B
  have hD : D.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.PosDef.one.posSemidef.smul
      (Matrix.l2OpNorm_nonneg B)).isHermitian.sub hB.isHermitian, fun v ↦ ?_⟩
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    have h1 : v ⬝ᵥ (B *ᵥ v) = ⟪x, Matrix.toEuclideanRectCLM B x⟫_ℝ := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
        change v i * (B *ᵥ v) i = (B *ᵥ v) i * v i; exact mul_comm _ _
    have h2 : v ⬝ᵥ v = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [x, Real.norm_eq_abs, sq]
    rw [h1, h2]
    calc ⟪x, Matrix.toEuclideanRectCLM B x⟫_ℝ
        ≤ ‖x‖ * ‖Matrix.toEuclideanRectCLM B x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (Matrix.l2OpNorm B * ‖x‖) := by
          gcongr; exact (Matrix.toEuclideanRectCLM B).le_opNorm x
      _ = Matrix.l2OpNorm B * ‖x‖ ^ 2 := by ring
  have hS : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hnn := (posSemidef_mul_posSemidef_mul_transpose hD (CFC.sqrt A)).trace_nonneg
  rwa [hS, hA.trace_sqrt_mul_mul_sqrt D, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm B A, sub_nonneg] at hnn

private lemma sqrt_sandwich_normalizedCrossBlock {m : ℕ} {F : Matrix (Fin m) (Fin m) ℝ}
    {k : Finset (Fin m)} (hF : F.IsSymm) (hk : (principalBlock F k).PosDef)
    (hkc : (principalBlock F (kᶜ)).PosDef) :
    CFC.sqrt (principalBlock F k) * (normalizedCrossBlock F k * (normalizedCrossBlock F k)ᵀ) *
        CFC.sqrt (principalBlock F k) =
      fimBlock F k (kᶜ) * (principalBlock F (kᶜ))⁻¹ * fimBlock F (kᶜ) k := by
  let Pk := principalBlock F k; let Pkc := principalBlock F (kᶜ)
  let Sk := CFC.sqrt Pk; let Skc := CFC.sqrt Pkc
  have hSk_s : Sk.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Pk)).isHermitian.eq
  have hSkc_s : Skc.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Pkc)).isHermitian.eq
  have hSk_u : IsUnit Sk.det := (Matrix.isUnit_iff_isUnit_det Sk).mp
    (hk.isStrictlyPositive.isUnit_cfcSqrt Pk)
  have hSkc_u : IsUnit Skc.det := (Matrix.isUnit_iff_isUnit_det Skc).mp
    (hkc.isStrictlyPositive.isUnit_cfcSqrt Pkc)
  have hSkc_sq : Skc⁻¹ * Skc⁻¹ = Pkc⁻¹ := (Matrix.inv_eq_left_inv (by
    rw [← CFC.sqrt_mul_sqrt_self Pkc hkc.posSemidef.nonneg, Matrix.mul_assoc Skc⁻¹,
      ← Matrix.mul_assoc Skc⁻¹ Skc, Matrix.nonsing_inv_mul Skc hSkc_u, Matrix.one_mul,
      Matrix.nonsing_inv_mul Skc hSkc_u])).symm
  have hMt : (normalizedCrossBlock F k)ᵀ = Skc⁻¹ * fimBlock F (kᶜ) k * Sk⁻¹ := by
    rw [normalizedCrossBlock_def, Matrix.transpose_mul, Matrix.transpose_mul, hSk_s.inv,
      hSkc_s.inv, transpose_fimBlock hF k (kᶜ), Matrix.mul_assoc]
  rw [hMt, normalizedCrossBlock_def]
  calc Sk * ((Sk⁻¹ * fimBlock F k (kᶜ) * Skc⁻¹) * (Skc⁻¹ * fimBlock F (kᶜ) k * Sk⁻¹)) * Sk
      = (Sk * Sk⁻¹) * fimBlock F k (kᶜ) * (Skc⁻¹ * Skc⁻¹) * fimBlock F (kᶜ) k * (Sk⁻¹ * Sk) := by
        simp only [Matrix.mul_assoc]
    _ = fimBlock F k (kᶜ) * Pkc⁻¹ * fimBlock F (kᶜ) k := by
        rw [Matrix.mul_nonsing_inv Sk hSk_u, Matrix.one_mul, hSkc_sq,
          Matrix.nonsing_inv_mul Sk hSk_u, Matrix.mul_one]

/-- Confounding-penalty bound $C \le \|M\|_2^2 \mathrm{tr}(\mathcal{F}_{\mathbf{k}\mathbf{k}})$. -/
theorem confoundingPenalty_le_confoundingNormSq_mul_trace {m : ℕ} {F : Matrix (Fin m) (Fin m) ℝ}
    {k : Finset (Fin m)} (hF : F.IsSymm) (hk : (principalBlock F k).PosDef)
    (hkc : (principalBlock F (kᶜ)).PosDef) :
    confoundingPenalty F k ≤ confoundingNormSq F k * (principalBlock F k).trace := by
  let M := normalizedCrossBlock F k
  have htr : confoundingPenalty F k = (principalBlock F k * (M * Mᵀ)).trace := by
    rw [confoundingPenalty_def, ← sqrt_sandwich_normalizedCrossBlock hF hk hkc,
      hk.posSemidef.trace_sqrt_mul_mul_sqrt, Matrix.trace_mul_comm]
  have hpsd : (M * Mᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose M
  have hc : Matrix.l2OpNorm ((Mᵀ)ᴴ * Mᵀ) = Matrix.l2OpNorm Mᵀ * Matrix.l2OpNorm Mᵀ := by
    open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_conjTranspose_mul_self Mᵀ
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    Matrix.l2OpNorm_transpose] at hc
  rw [htr, confoundingNormSq_def, sq, ← hc]
  exact trace_mul_le_l2OpNorm_mul_trace hk.posSemidef hpsd

/-- Lower bound $\mathcal{B}_{\mathrm{QOED}} \ge (1 - \|M\|_2^2)
\mathrm{tr}(\mathcal{F}_{\mathbf{k}\mathbf{k}})$. -/
theorem le_qoedObjective_of_posDef {m : ℕ} {F : Matrix (Fin m) (Fin m) ℝ} {k : Finset (Fin m)}
    (hF : F.IsSymm) (hk : (principalBlock F k).PosDef) (hkc : (principalBlock F (kᶜ)).PosDef) :
    (1 - confoundingNormSq F k) * (principalBlock F k).trace ≤ qoedObjective F k := by
  rw [qoedObjective_eq_sub_confoundingPenalty, agnosticObjective_def]
  linarith [confoundingPenalty_le_confoundingNormSq_mul_trace hF hk hkc]

/-- Contraction bound $\|M\|_2^2 \le 1$ when $\mathcal{F} \succeq 0$,
$\mathcal{F}_{\mathbf{k}\mathbf{k}} \succ 0$, and
$\mathcal{F}_{\overline{\mathbf{k}}\overline{\mathbf{k}}} \succ 0$. -/
theorem confoundingNormSq_le_one_of_posSemidef {m : ℕ} {F : Matrix (Fin m) (Fin m) ℝ}
    {k : Finset (Fin m)} (hF : F.PosSemidef) (hk : (principalBlock F k).PosDef)
    (hkc : (principalBlock F (kᶜ)).PosDef) : confoundingNormSq F k ≤ 1 := by
  have hFs : F.IsSymm := Matrix.isHermitian_iff_isSymm.mp hF.isHermitian
  let Pk := principalBlock F k; let Sk := CFC.sqrt Pk; let M := normalizedCrossBlock F k
  have hSk_s : Sk.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Pk)).isHermitian.eq
  have hSk_u : IsUnit Sk.det :=
    (Matrix.isUnit_iff_isUnit_det Sk).mp (hk.isStrictlyPositive.isUnit_cfcSqrt Pk)
  have h1 : Sk⁻¹ * Sk = 1 := Matrix.nonsing_inv_mul Sk hSk_u
  have h2 : Sk * Sk⁻¹ = 1 := Matrix.mul_nonsing_inv Sk hSk_u
  have hsub : 1 - M * Mᵀ = Sk⁻¹ * schurInfo F k * (Sk⁻¹)ᵀ := by
    rw [hSk_s.inv, schurInfo_def, ← sqrt_sandwich_normalizedCrossBlock hFs hk hkc,
      Matrix.mul_sub, Matrix.sub_mul]
    have hl : Sk⁻¹ * Pk * Sk⁻¹ = 1 := by
      rw [← CFC.sqrt_mul_sqrt_self Pk hk.posSemidef.nonneg, ← Matrix.mul_assoc, h1,
        Matrix.one_mul, h2]
    have hr : Sk⁻¹ * (Sk * (M * Mᵀ) * Sk) * Sk⁻¹ = M * Mᵀ := by
      calc Sk⁻¹ * (Sk * (M * Mᵀ) * Sk) * Sk⁻¹
          = (Sk⁻¹ * Sk) * (M * Mᵀ) * (Sk * Sk⁻¹) := by simp only [Matrix.mul_assoc]
        _ = M * Mᵀ := by rw [h1, Matrix.one_mul, h2, Matrix.mul_one]
    rw [hl, hr]
  have hpsd : (1 - M * Mᵀ).PosSemidef :=
    hsub ▸ posSemidef_mul_posSemidef_mul_transpose (posSemidef_schurInfo hF hkc) Sk⁻¹
  have hMt : Matrix.l2OpNorm Mᵀ ≤ 1 := by
    rw [Matrix.l2OpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x.ofLp
    rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg] at hnn
    have hns : ‖Matrix.toEuclideanRectCLM Mᵀ x‖ ^ 2 = x.ofLp ⬝ᵥ ((M * Mᵀ) *ᵥ x.ofLp) := by
      rw [EuclideanSpace.norm_sq_eq]
      have hs : (∑ j : ↥(kᶜ), ‖(Matrix.toEuclideanRectCLM Mᵀ x).ofLp j‖ ^ 2) =
          (Mᵀ *ᵥ x.ofLp) ⬝ᵥ (Mᵀ *ᵥ x.ofLp) := by
        rw [dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ by
          change ‖(Mᵀ *ᵥ x.ofLp) j‖ ^ 2 = (Mᵀ *ᵥ x.ofLp) j * (Mᵀ *ᵥ x.ofLp) j
          rw [Real.norm_eq_abs, sq_abs, sq]
      rw [hs, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, dotProduct_comm]
    have hxs : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    rw [one_mul]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  rw [Matrix.l2OpNorm_transpose] at hMt
  rw [confoundingNormSq_def]; nlinarith [Matrix.l2OpNorm_nonneg M]

/-- Automatic `BddAbove` of `confoundingNormSq` over any PSD policy family with PosDef blocks. -/
theorem bddAbove_confoundingNormSq_image {Pol : Type*} {m : ℕ} (polSet : Set Pol)
    (F : Pol → Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m))
    (h_psd : ∀ π ∈ polSet, (F π).PosSemidef)
    (h_pos_k : ∀ π ∈ polSet, (principalBlock (F π) k).PosDef)
    (h_pos_kc : ∀ π ∈ polSet, (principalBlock (F π) (kᶜ)).PosDef) :
    BddAbove ((fun π ↦ confoundingNormSq (F π) k) '' polSet) :=
  ⟨1, by rintro _ ⟨π, hπ, rfl⟩; exact
    confoundingNormSq_le_one_of_posSemidef (h_psd π hπ) (h_pos_k π hπ) (h_pos_kc π hπ)⟩

/-- Block trace additivity
$\mathrm{tr}(\mathcal{F}) = \mathrm{tr}(\mathcal{F}_{\mathbf{k}\mathbf{k}})
+ \mathrm{tr}(\mathcal{F}_{\overline{\mathbf{k}}\overline{\mathbf{k}}})$. -/
theorem trace_eq_add_principalBlock_compl {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ)
    (k : Finset (Fin m)) :
    F.trace = (principalBlock F k).trace + (principalBlock F (kᶜ)).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, principalBlock_apply]
  rw [Finset.sum_coe_sort k (fun i ↦ F i i), Finset.sum_coe_sort (kᶜ) (fun i ↦ F i i),
    Finset.sum_add_sum_compl k (fun i ↦ F i i)]

/-! ### Theorem 1: Quasi-Optimality w.r.t. Full BOED and Adaptive Corollary 1 -/

/-- Quasi-optimality of QOED with respect to full BOED: any QOED maximizer $\widehat{\pi}$ achieves
at least a $\frac{1 - \beta}{1 + \eta}$-fraction of the full BOED optimum
$\mathrm{tr}(\mathcal{F}^{\pi^\star})$. -/
theorem qoed_quasi_optimal_trace {Pol : Type*} {m : ℕ} (polSet : Set Pol)
    (F : Pol → Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m)) (hk : k.Nonempty)
    (h_psd : ∀ π ∈ polSet, (F π).PosSemidef)
    (h_pos_k : ∀ π ∈ polSet, (principalBlock (F π) k).PosDef)
    (h_pos_kc : ∀ π ∈ polSet, (principalBlock (F π) (kᶜ)).PosDef)
    {π_star π_hat : Pol}
    (h_boed : π_star ∈ polSet ∧ ∀ π ∈ polSet, boedObjective (F π) ≤ boedObjective (F π_star))
    (h_qoed : π_hat ∈ polSet ∧ ∀ π ∈ polSet, qoedObjective (F π) k ≤ qoedObjective (F π_hat) k)
    (h_eta : BddAbove ((fun π ↦ nuisanceRatio (F π) k) '' polSet))
    (h_beta : betaSup polSet F k < 1) :
    ((1 - betaSup polSet F k) / (1 + etaSup polSet F k)) * (F π_star).trace ≤ (F π_hat).trace := by
  let β := betaSup polSet F k; let η := etaSup polSet F k
  have hβ_le : confoundingNormSq (F π_star) k ≤ β :=
    le_csSup (bddAbove_confoundingNormSq_image polSet F k h_psd h_pos_k h_pos_kc)
      ⟨π_star, h_boed.1, rfl⟩
  have hη_le : nuisanceRatio (F π_star) k ≤ η := le_csSup h_eta ⟨π_star, h_boed.1, rfl⟩
  have hk_pos : 0 < (principalBlock (F π_star) k).trace :=
    posDef_principalBlock_trace_pos hk (h_pos_k π_star h_boed.1)
  have hkc_nn : 0 ≤ (principalBlock (F π_star) (kᶜ)).trace :=
    (h_pos_kc π_star h_boed.1).posSemidef.trace_nonneg
  have h1η : 0 < 1 + η := by linarith [(div_nonneg hkc_nn hk_pos.le).trans hη_le]
  have hkc_le : (principalBlock (F π_star) (kᶜ)).trace ≤
      η * (principalBlock (F π_star) k).trace := by
    rwa [nuisanceRatio_def, div_le_iff₀ hk_pos] at hη_le
  have hfull : (F π_star).trace ≤ (1 + η) * (principalBlock (F π_star) k).trace := by
    rw [trace_eq_add_principalBlock_compl (F π_star) k]; linarith
  have hs1 : ((1 - β) / (1 + η)) * (F π_star).trace ≤
      (1 - β) * (principalBlock (F π_star) k).trace := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h1η]; nlinarith [sub_pos.mpr h_beta]
  have hs2 : (1 - β) * (principalBlock (F π_star) k).trace ≤ qoedObjective (F π_star) k := by
    nlinarith [le_qoedObjective_of_posDef
      (Matrix.isHermitian_iff_isSymm.mp (h_psd π_star h_boed.1).isHermitian)
      (h_pos_k π_star h_boed.1) (h_pos_kc π_star h_boed.1)]
  have hs3 : qoedObjective (F π_hat) k ≤ (F π_hat).trace := by
    have hp := confoundingPenalty_nonneg
      (Matrix.isHermitian_iff_isSymm.mp (h_psd π_hat h_qoed.1).isHermitian)
      (h_pos_kc π_hat h_qoed.1)
    rw [qoedObjective_eq_sub_confoundingPenalty, agnosticObjective_def,
      trace_eq_add_principalBlock_compl (F π_hat) k]
    linarith [(h_pos_kc π_hat h_qoed.1).posSemidef.trace_nonneg]
  exact hs1.trans (hs2.trans ((h_qoed.2 π_star h_boed.1).trans hs3))

namespace HiddenParamMDP

/-- Trajectory-FIM quasi-optimality under $L^2$ score integrability, uniform trace upper bound
$B_{\max}$, and uniform critical-block trace lower bound $c_{\min} > 0$. -/
theorem qoed_quasi_optimal_trajFIM_of_memLp {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m)
    (t : ℕ) (φ : ParamSpace m) (polSet : Set (StochasticPolicy d_s d_a))
    (k : Finset (Fin m)) (hk : k.Nonempty) {B_max c_min : ℝ} (hc_min : 0 < c_min)
    (h_lp : ∀ π ∈ polSet, MemLp (fun τ ↦ M.trajScore t π τ φ) 2 (M.trajMeasure t π φ))
    (h_tr_le : ∀ π ∈ polSet, (M.trajFIM t π φ).trace ≤ B_max)
    (h_pos_k : ∀ π ∈ polSet, (principalBlock (M.trajFIM t π φ) k).PosDef)
    (h_pos_kc : ∀ π ∈ polSet, (principalBlock (M.trajFIM t π φ) (kᶜ)).PosDef)
    (h_cmin : ∀ π ∈ polSet, c_min ≤ (principalBlock (M.trajFIM t π φ) k).trace)
    {π_star π_hat : StochasticPolicy d_s d_a}
    (h_boed : π_star ∈ polSet ∧
      ∀ π ∈ polSet, boedObjective (M.trajFIM t π φ) ≤ boedObjective (M.trajFIM t π_star φ))
    (h_qoed : π_hat ∈ polSet ∧
      ∀ π ∈ polSet, qoedObjective (M.trajFIM t π φ) k ≤ qoedObjective (M.trajFIM t π_hat φ) k)
    (h_beta : betaSup polSet (fun π ↦ M.trajFIM t π φ) k < 1) :
    ((1 - betaSup polSet (fun π ↦ M.trajFIM t π φ) k) /
        (1 + etaSup polSet (fun π ↦ M.trajFIM t π φ) k)) *
      (M.trajFIM t π_star φ).trace ≤ (M.trajFIM t π_hat φ).trace := by
  refine qoed_quasi_optimal_trace polSet (fun π ↦ M.trajFIM t π φ) k hk
    (fun π hπ ↦ M.posSemidef_trajFIM (h_lp π hπ)) h_pos_k h_pos_kc h_boed h_qoed ⟨B_max / c_min, ?_⟩
    h_beta
  rintro _ ⟨π, hπ, rfl⟩; dsimp only; rw [nuisanceRatio_def]
  have hkc_nn : 0 ≤ (principalBlock (M.trajFIM t π φ) (kᶜ)).trace :=
    (h_pos_kc π hπ).posSemidef.trace_nonneg
  have hkc_le : (principalBlock (M.trajFIM t π φ) (kᶜ)).trace ≤ B_max := by
    linarith [trace_eq_add_principalBlock_compl (M.trajFIM t π φ) k, h_tr_le π hπ,
      hc_min.le.trans (h_cmin π hπ)]
  exact div_le_div₀ (hkc_nn.trans hkc_le) hkc_le hc_min (h_cmin π hπ)

/-- Direct `HiddenParamMDP` specialization deriving PSDness and $\eta < \infty$ from
`M.ScoreRegularity t π δ_reg` and uniform critical-block trace lower bound $c_{\min} > 0$. -/
theorem qoed_quasi_optimal_trajFIM {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m)
    (t : ℕ) {φ : ParamSpace m} (hφ : φ ∈ M.paramSet) (polSet : Set (StochasticPolicy d_s d_a))
    (k : Finset (Fin m)) (hk : k.Nonempty) {δ_reg c_min : ℝ} (hc_min : 0 < c_min)
    (h_prob : ∀ π ∈ polSet, IsProbabilityMeasure (M.trajMeasure t π φ))
    (h_meas : ∀ π ∈ polSet,
      AEStronglyMeasurable (fun τ ↦ M.trajScore t π τ φ) (M.trajMeasure t π φ))
    (h_reg : ∀ π ∈ polSet, M.ScoreRegularity t π δ_reg)
    (h_pos_k : ∀ π ∈ polSet, (principalBlock (M.trajFIM t π φ) k).PosDef)
    (h_pos_kc : ∀ π ∈ polSet, (principalBlock (M.trajFIM t π φ) (kᶜ)).PosDef)
    (h_cmin : ∀ π ∈ polSet, c_min ≤ (principalBlock (M.trajFIM t π φ) k).trace)
    {π_star π_hat : StochasticPolicy d_s d_a}
    (h_boed : π_star ∈ polSet ∧
      ∀ π ∈ polSet, boedObjective (M.trajFIM t π φ) ≤ boedObjective (M.trajFIM t π_star φ))
    (h_qoed : π_hat ∈ polSet ∧
      ∀ π ∈ polSet, qoedObjective (M.trajFIM t π φ) k ≤ qoedObjective (M.trajFIM t π_hat φ) k)
    (h_beta : betaSup polSet (fun π ↦ M.trajFIM t π φ) k < 1) :
    ((1 - betaSup polSet (fun π ↦ M.trajFIM t π φ) k) /
        (1 + etaSup polSet (fun π ↦ M.trajFIM t π φ) k)) *
      (M.trajFIM t π_star φ).trace ≤ (M.trajFIM t π_hat φ).trace :=
  M.qoed_quasi_optimal_trajFIM_of_memLp t φ polSet k hk hc_min
    (fun π hπ ↦ by let _ := h_prob π hπ; exact (h_reg π hπ).memLp_trajScore hφ (h_meas π hπ))
    (fun π hπ ↦ by let _ := h_prob π hπ; exact (h_reg π hπ).trace_trajFIM_le hφ (h_meas π hπ))
    h_pos_k h_pos_kc h_cmin h_boed h_qoed h_beta

end HiddenParamMDP

/-- Adaptive QOED objective $\widetilde{\mathcal{B}}_{\mathrm{QOED}}(\pi) =
\mathrm{tr}(\mathcal{I}^\pi_{K(\pi) \mid \overline{K(\pi)}})$ for policy-dependent $K(\pi)$. -/
def adaptiveQoedObjective {Pol : Type*} {m : ℕ} (F : Pol → Matrix (Fin m) (Fin m) ℝ)
    (K : Pol → Finset (Fin m)) (π : Pol) : ℝ :=
  qoedObjective (F π) (K π)

theorem adaptiveQoedObjective_def {Pol : Type*} {m : ℕ} (F : Pol → Matrix (Fin m) (Fin m) ℝ)
    (K : Pol → Finset (Fin m)) (π : Pol) :
    adaptiveQoedObjective F K π = qoedObjective (F π) (K π) := by rfl

/-- Quasi-optimality of QOED under an adaptive policy-dependent index selection rule $K(\pi)$ with
uniform bounds $\eta(\pi) \le \bar\eta$ and $\beta(\pi) \le \bar\beta < 1$. -/
theorem adaptive_qoed_quasi_optimal_trace {Pol : Type*} {m : ℕ} (polSet : Set Pol)
    (F : Pol → Matrix (Fin m) (Fin m) ℝ) (K : Pol → Finset (Fin m))
    (hK : ∀ π ∈ polSet, (K π).Nonempty)
    (h_psd : ∀ π ∈ polSet, (F π).PosSemidef)
    (h_pos_k : ∀ π ∈ polSet, (principalBlock (F π) (K π)).PosDef)
    (h_pos_kc : ∀ π ∈ polSet, (principalBlock (F π) (K π)ᶜ).PosDef)
    {η_bar β_bar : ℝ}
    (h_eta : ∀ π ∈ polSet, nuisanceRatio (F π) (K π) ≤ η_bar)
    (h_beta : ∀ π ∈ polSet, confoundingNormSq (F π) (K π) ≤ β_bar)
    (h_beta_lt : β_bar < 1)
    {π_star π_hat : Pol}
    (h_boed : π_star ∈ polSet ∧ ∀ π ∈ polSet, boedObjective (F π) ≤ boedObjective (F π_star))
    (h_qoed : π_hat ∈ polSet ∧
      ∀ π ∈ polSet, adaptiveQoedObjective F K π ≤ adaptiveQoedObjective F K π_hat) :
    ((1 - β_bar) / (1 + η_bar)) * (F π_star).trace ≤ (F π_hat).trace ∧
      ∀ π ∈ polSet, ((1 - β_bar) / (1 + η_bar)) * (F π).trace ≤ (F π_hat).trace := by
  let Pk := principalBlock (F π_star) (K π_star); let Pkc := principalBlock (F π_star) (K π_star)ᶜ
  have hk_pos : 0 < Pk.trace :=
    posDef_principalBlock_trace_pos (hK π_star h_boed.1) (h_pos_k π_star h_boed.1)
  have hη_le := h_eta π_star h_boed.1
  have h1η : 0 < 1 + η_bar := by
    linarith [(div_nonneg (h_pos_kc π_star h_boed.1).posSemidef.trace_nonneg hk_pos.le).trans hη_le]
  have hkc_le : Pkc.trace ≤ η_bar * Pk.trace := by
    rwa [nuisanceRatio_def, div_le_iff₀ hk_pos] at hη_le
  have hfull : (F π_star).trace ≤ (1 + η_bar) * Pk.trace := by
    rw [trace_eq_add_principalBlock_compl (F π_star) (K π_star)]; linarith
  have hs1 : ((1 - β_bar) / (1 + η_bar)) * (F π_star).trace ≤ (1 - β_bar) * Pk.trace := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h1η]; nlinarith [sub_pos.mpr h_beta_lt]
  have hs2 : (1 - β_bar) * Pk.trace ≤ adaptiveQoedObjective F K π_star := by
    rw [adaptiveQoedObjective_def]
    nlinarith [le_qoedObjective_of_posDef
      (Matrix.isHermitian_iff_isSymm.mp (h_psd π_star h_boed.1).isHermitian)
      (h_pos_k π_star h_boed.1) (h_pos_kc π_star h_boed.1), h_beta π_star h_boed.1]
  have hs3 : adaptiveQoedObjective F K π_hat ≤ (F π_hat).trace := by
    rw [adaptiveQoedObjective_def, qoedObjective_eq_sub_confoundingPenalty, agnosticObjective_def,
      trace_eq_add_principalBlock_compl (F π_hat) (K π_hat)]
    linarith [confoundingPenalty_nonneg
      (Matrix.isHermitian_iff_isSymm.mp (h_psd π_hat h_qoed.1).isHermitian)
      (h_pos_kc π_hat h_qoed.1), (h_pos_kc π_hat h_qoed.1).posSemidef.trace_nonneg]
  have hstar := hs1.trans (hs2.trans ((h_qoed.2 π_star h_boed.1).trans hs3))
  refine ⟨hstar, fun π hπ ↦ (mul_le_mul_of_nonneg_left ?_
    (div_nonneg (sub_nonneg.mpr h_beta_lt.le) h1η.le)).trans hstar⟩
  simpa [boedObjective_def] using h_boed.2 π hπ

/-! ### Proposition 2: Suboptimality of the Agnostic Objective and Concrete MDP Realizations -/

/-- When $\mathbf{k} = \mathrm{Finset.univ}$ ($\overline{\mathbf{k}} = \emptyset$),
`agnosticObjective` coincides with the full BOED trace, showing `kᶜ.Nonempty` is necessary. -/
theorem agnosticObjective_univ {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) :
    agnosticObjective F Finset.univ = F.trace := by
  rw [agnosticObjective_def, trace_eq_add_principalBlock_compl F Finset.univ, Finset.compl_univ]
  simp [Matrix.trace]

private def twoPolicyAgnosticFIM {m : ℕ} (i₀ j₀ : Fin m) (ρ : ℝ) (b : Bool) :
    Matrix (Fin m) (Fin m) ℝ :=
  if b then Matrix.diagonal fun i ↦ if i = i₀ then 2 - ρ else 0
  else Matrix.diagonal fun i ↦ if i = i₀ then 1 else if i = j₀ then 2 / ρ else 0

private lemma trace_principalBlock_diagonal {m : ℕ} (d : Fin m → ℝ) (k : Finset (Fin m)) :
    (principalBlock (Matrix.diagonal d) k).trace = ∑ i ∈ k, d i := by
  rw [Matrix.trace]; simp only [Matrix.diag_apply, principalBlock_apply, Matrix.diagonal_apply_eq]
  exact Finset.sum_coe_sort k d

private lemma twoPolicyAgnosticFIM_props {m : ℕ} {k : Finset (Fin m)} {i₀ j₀ : Fin m}
    (hi₀ : i₀ ∈ k) (hj₀ : j₀ ∈ kᶜ) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    (∀ b : Bool, (twoPolicyAgnosticFIM i₀ j₀ ρ b).PosSemidef) ∧
      agnosticObjective (twoPolicyAgnosticFIM i₀ j₀ ρ false) k <
        agnosticObjective (twoPolicyAgnosticFIM i₀ j₀ ρ true) k ∧
      (∀ b_hat : Bool,
        (∀ b : Bool, agnosticObjective (twoPolicyAgnosticFIM i₀ j₀ ρ b) k ≤
          agnosticObjective (twoPolicyAgnosticFIM i₀ j₀ ρ b_hat) k) ↔ b_hat = true) ∧
      (twoPolicyAgnosticFIM i₀ j₀ ρ true).trace <
        ρ * (twoPolicyAgnosticFIM i₀ j₀ ρ false).trace := by
  have hj₀_not : j₀ ∉ k := Finset.mem_compl.mp hj₀
  have hne : i₀ ≠ j₀ := fun h ↦ hj₀_not (h ▸ hi₀)
  have hag_t : agnosticObjective (twoPolicyAgnosticFIM i₀ j₀ ρ true) k = 2 - ρ := by
    rw [agnosticObjective_def]
    change (principalBlock (Matrix.diagonal fun i ↦ if i = i₀ then 2 - ρ else 0) k).trace = 2 - ρ
    rw [trace_principalBlock_diagonal]; simp [hi₀]
  have hag_f : agnosticObjective (twoPolicyAgnosticFIM i₀ j₀ ρ false) k = 1 := by
    rw [agnosticObjective_def]
    change (principalBlock
      (Matrix.diagonal fun i ↦ if i = i₀ then 1 else if i = j₀ then 2 / ρ else 0) k).trace = 1
    rw [trace_principalBlock_diagonal]
    have hc : (∑ i ∈ k, (if i = i₀ then (1 : ℝ) else if i = j₀ then 2 / ρ else 0)) =
        ∑ i ∈ k, if i = i₀ then (1 : ℝ) else 0 := Finset.sum_congr rfl fun i hi ↦ by
      have hij : i ≠ j₀ := fun h ↦ hj₀_not (h ▸ hi); simp [hij]
    rw [hc]; simp [hi₀]
  have htr_t : (twoPolicyAgnosticFIM i₀ j₀ ρ true).trace = 2 - ρ := by
    change (Matrix.diagonal fun i ↦ if i = i₀ then 2 - ρ else 0).trace = 2 - ρ
    rw [Matrix.trace_diagonal]; simp
  have htr_f : (twoPolicyAgnosticFIM i₀ j₀ ρ false).trace = 1 + 2 / ρ := by
    change (Matrix.diagonal fun i ↦ if i = i₀ then 1 else if i = j₀ then 2 / ρ else 0).trace =
      1 + 2 / ρ
    rw [Matrix.trace_diagonal]
    have hsp : (∑ i : Fin m, (if i = i₀ then (1 : ℝ) else if i = j₀ then 2 / ρ else 0)) =
        (∑ i : Fin m, if i = i₀ then (1 : ℝ) else 0) +
          ∑ i : Fin m, if i = j₀ then 2 / ρ else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h1 : i = i₀ <;> [ (subst h1; simp [hne]); simp [h1] ]
    rw [hsp]; simp
  refine ⟨fun b ↦ ?_, by linarith, fun b_hat ↦ ?_, ?_⟩
  · cases b <;> refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    · change (0 : ℝ) ≤ _; split_ifs <;> [norm_num; positivity; norm_num]
    · change (0 : ℝ) ≤ _; split_ifs <;> linarith
  · cases b_hat <;> simp only [Bool.false_eq_true, iff_false, iff_true, not_forall]
    · exact ⟨true, by linarith⟩
    · intro b; cases b <;> linarith
  · rw [htr_t, htr_f]; have hm : ρ * (1 + 2 / ρ) = ρ + 2 := by field_simp [hρ₀.ne']
    linarith

/-- Repaired Proposition 2 (matrix-map form): for any nonempty proper critical index set
($\mathbf{k} \ne \emptyset$ and $\overline{\mathbf{k}} \ne \emptyset$) and $\rho \in (0, 1)$,
there exists a two-policy PSD Fisher family where `true` uniquely maximizes `agnosticObjective`
yet achieves strictly less than a $\rho$-fraction of `(F false).trace`. -/
theorem agnostic_not_quasi_optimal_two_policy {m : ℕ} {k : Finset (Fin m)} (hk : k.Nonempty)
    (hkc : kᶜ.Nonempty) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∃ F : Bool → Matrix (Fin m) (Fin m) ℝ, (∀ b : Bool, (F b).PosSemidef) ∧
      agnosticObjective (F false) k < agnosticObjective (F true) k ∧
      (∀ b_hat : Bool,
        (∀ b : Bool, agnosticObjective (F b) k ≤ agnosticObjective (F b_hat) k) ↔ b_hat = true) ∧
      (F true).trace < ρ * (F false).trace := by
  obtain ⟨i₀, hi₀⟩ := hk; obtain ⟨j₀, hj₀⟩ := hkc
  exact ⟨twoPolicyAgnosticFIM i₀ j₀ ρ, twoPolicyAgnosticFIM_props hi₀ hj₀ hρ₀ hρ₁⟩

/-! ### Gaussian One-Step Fisher Information and Concrete MDP Witnesses -/

private lemma multivariateGaussian_map_sub_self {d : ℕ} (μ : StateSpace d) :
    (multivariateGaussian μ (1 : Matrix (Fin d) (Fin d) ℝ)).map (fun x ↦ x - μ) =
      multivariateGaussian 0 1 := by
  have h1 : (CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by simp
  have hma : Measurable (fun x : StateSpace d ↦ μ + x) :=
    (continuous_const.add continuous_id).measurable
  have hms : Measurable (fun x : StateSpace d ↦ x - μ) :=
    (continuous_id.sub continuous_const).measurable
  simp only [multivariateGaussian, h1, map_one, ContinuousLinearMap.one_def,
    ContinuousLinearMap.coe_id', id_eq, zero_add]
  rw [Measure.map_map hms hma,
    show (fun x : StateSpace d ↦ x - μ) ∘ (fun x ↦ μ + x) = fun x ↦ x from
      funext (add_sub_cancel_left μ)]

private lemma integral_adjoint_mul_stdMultivariateGaussian {d_s m : ℕ}
    (L : ParamSpace m →L[ℝ] StateSpace d_s) (i j : Fin m) :
    ∫ z, L.adjoint z i * L.adjoint z j ∂(multivariateGaussian (0 : StateSpace d_s) 1) =
      ⟪L (EuclideanSpace.single i 1), L (EuclideanSpace.single j 1)⟫_ℝ := by
  let ν := multivariateGaussian (0 : StateSpace d_s) (1 : Matrix (Fin d_s) (Fin d_s) ℝ)
  have hid : MemLp (fun z : StateSpace d_s ↦ z) 2 ν := IsGaussian.memLp_two_id
  have hcov : ∀ r c : Fin d_s, ∫ z : StateSpace d_s, z r * z c ∂ν = if r = c then 1 else 0 :=
    fun r c ↦ by
      have hc : cov[fun z : StateSpace d_s ↦ z r, fun z : StateSpace d_s ↦ z c; ν] =
          (1 : Matrix (Fin d_s) (Fin d_s) ℝ) r c :=
        covariance_eval_multivariateGaussian (μ := 0) Matrix.PosDef.one.posSemidef r c
      rw [covariance_eq_sub (memLp_coord_local hid r) (memLp_coord_local hid c),
        integral_eval_multivariateGaussian, integral_eval_multivariateGaussian] at hc
      simpa [Matrix.one_apply] using hc
  let ui := L (EuclideanSpace.single i 1); let uj := L (EuclideanSpace.single j 1)
  have hadj : ∀ (k : Fin m) (z : StateSpace d_s),
      L.adjoint z k = ∑ r : Fin d_s, L (EuclideanSpace.single k 1) r * z r := fun k z ↦ by
    have h1 : L.adjoint z k = ⟪L.adjoint z, EuclideanSpace.single k 1⟫_ℝ := by
      rw [PiLp.inner_apply]; simp [EuclideanSpace.single]
    rw [h1, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply]; simp [RCLike.inner_apply]
  have hexp : (fun z : StateSpace d_s ↦ L.adjoint z i * L.adjoint z j) =
      fun z ↦ ∑ r : Fin d_s, ∑ c : Fin d_s, (ui r * uj c) * (z r * z c) := by
    ext z; rw [hadj i z, hadj j z, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by dsimp [ui, uj]; ring
  have hint : ∀ r c : Fin d_s, Integrable (fun z ↦ (ui r * uj c) * (z r * z c)) ν := fun r c ↦
    ((memLp_coord_local hid r).integrable_mul (memLp_coord_local hid c)).const_mul _
  rw [hexp, integral_finset_sum_local Finset.univ fun r _ ↦
    integrable_finset_sum_local Finset.univ fun c _ ↦ hint r c]
  have hs : (∑ r : Fin d_s, ∫ z, (∑ c : Fin d_s, (ui r * uj c) * (z r * z c)) ∂ν) =
      ∑ r : Fin d_s, ui r * uj r := Finset.sum_congr rfl fun r _ ↦ by
    rw [integral_finset_sum_local Finset.univ fun c _ ↦ hint r c]
    simp_rw [integral_const_mul, hcov]; simp
  rw [hs, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [ui, uj, RCLike.inner_apply, mul_comm]

private def trajOneEquiv (d_s d_a : ℕ) :
    TrajPrefix d_s d_a 1 ≃ᵐ StateSpace d_s × (ActionSpace d_a × StateSpace d_s) :=
  (MeasurableEquiv.toLp 2 _).symm.trans <| (MeasurableEquiv.refl _).prodCongr <|
    (MeasurableEquiv.toLp 2 (∀ _ : Fin 1, TrajStep d_s d_a)).symm.trans <|
      (MeasurableEquiv.funUnique (Fin 1) _).trans (MeasurableEquiv.toLp 2 _).symm

private lemma measurePreserving_trajOneEquiv {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m)
    [SigmaFinite M.stateRef] [SigmaFinite M.actionRef] :
    MeasurePreserving (trajOneEquiv d_s d_a) (M.trajRef 1)
      (M.stateRef.prod (M.actionRef.prod M.stateRef)) := by
  let stepR := (M.actionRef.prod M.stateRef).map (WithLp.toLp 2)
  let stepsR := (Measure.pi fun _ : Fin 1 ↦ stepR).map (WithLp.toLp 2)
  have _ : SigmaFinite stepR := (MeasurableEquiv.toLp 2 _).sigmaFinite_map
  have _ : SigmaFinite stepsR := (MeasurableEquiv.toLp 2 _).sigmaFinite_map
  have hstep : MeasurePreserving (MeasurableEquiv.toLp 2 _).symm stepR
      (M.actionRef.prod M.stateRef) :=
    ((MeasurableEquiv.toLp 2 _).measurable.measurePreserving (M.actionRef.prod M.stateRef)).symm
  rw [M.trajRef_def]
  exact ((MeasurePreserving.id M.stateRef).prod (hstep.comp ((measurePreserving_funUnique stepR
    (Fin 1)).comp ((MeasurableEquiv.toLp 2 _).measurable.measurePreserving _).symm))).comp
    ((MeasurableEquiv.toLp 2 _).measurable.measurePreserving _).symm

private lemma multivariateGaussianPDFReal_one_eq {d : ℕ} (μ x : StateSpace d) :
    multivariateGaussianPDFReal μ 1 x =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - μ‖ ^ 2 / 2) := by
  rw [congr_fun (multivariateGaussianPDFReal_def μ 1) x, Fintype.card_fin, Matrix.det_one,
    Real.one_rpow, mul_one, inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
    real_inner_self_eq_norm_sq]
private lemma hasGradientAt_gaussianLogPDF_local {d_s m : ℕ} (L : ParamSpace m →L[ℝ] StateSpace d_s)
    (s s' : StateSpace d_s) (φ : ParamSpace m) :
    HasGradientAt (fun φ' ↦ Real.log (multivariateGaussianPDFReal (s + L φ') 1 s'))
      (L.adjoint (s' - (s + L φ))) φ := by
  have hC : 0 < (2 * Real.pi) ^ (-(d_s : ℝ) / 2) := Real.rpow_pos_of_pos Real.two_pi_pos _
  have hlog : (fun φ' ↦ Real.log (multivariateGaussianPDFReal (s + L φ') 1 s')) = fun φ' ↦
      Real.log ((2 * Real.pi) ^ (-(d_s : ℝ) / 2)) - (1 / 2 : ℝ) * ‖s' - (s + L φ')‖ ^ 2 := by
    ext φ'; rw [multivariateGaussianPDFReal_one_eq, Real.log_mul hC.ne' (Real.exp_pos _).ne',
      Real.log_exp]; ring
  rw [hlog, hasGradientAt_iff_isLittleO_nhds_zero]
  have hdiff : (fun h : ParamSpace m ↦
      (Real.log ((2 * Real.pi) ^ (-(d_s : ℝ) / 2)) - (1 / 2 : ℝ) * ‖s' - (s + L (φ + h))‖ ^ 2) -
        (Real.log ((2 * Real.pi) ^ (-(d_s : ℝ) / 2)) - (1 / 2 : ℝ) * ‖s' - (s + L φ)‖ ^ 2) -
        ⟪L.adjoint (s' - (s + L φ)), h⟫_ℝ) = fun h ↦ -((1 / 2 : ℝ) * ‖L h‖ ^ 2) := by
    ext h; have hs : s' - (s + L (φ + h)) = (s' - (s + L φ)) - L h := by rw [map_add]; abel
    rw [hs, norm_sub_sq_real, ContinuousLinearMap.adjoint_inner_left]; ring
  rw [hdiff]; refine Asymptotics.IsLittleO.neg_left (Asymptotics.IsLittleO.const_mul_left ?_ _)
  have hb : (fun h : ParamSpace m ↦ ‖L h‖ ^ 2) =O[𝓝 0] fun h : ParamSpace m ↦ ‖h‖ ^ 2 := by
    refine Asymptotics.isBigO_iff.mpr ⟨‖L‖ ^ 2, Eventually.of_forall fun h ↦ ?_⟩
    simp only [Real.norm_eq_abs, abs_sq]
    exact (sq_le_sq' ((neg_nonpos.mpr (by positivity)).trans (norm_nonneg _))
      (L.le_opNorm h)).trans_eq (by ring)
  exact hb.trans_isLittleO <|
    ((Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (by norm_num : 1 < 2)).comp_tendsto
      (continuous_norm.tendsto' 0 0 norm_zero)).of_norm_right
private lemma continuous_initState_one {d_s d_a : ℕ} :
    Continuous (initState (d_s := d_s) (d_a := d_a) (t := 1)) := by
  rw [funext initState_def]; exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)
private lemma continuous_actionAt_zero {d_s d_a : ℕ} :
    Continuous (fun τ : TrajPrefix d_s d_a 1 ↦ actionAt τ 0) := by
  rw [funext fun τ ↦ actionAt_def τ 0]
  exact continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp ((continuous_apply 0).comp
    ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)))))
private lemma continuous_nextStateAt_zero {d_s d_a : ℕ} :
    Continuous (fun τ : TrajPrefix d_s d_a 1 ↦ nextStateAt τ 0) := by
  rw [funext fun τ ↦ nextStateAt_def τ 0]
  exact continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp ((continuous_apply 0).comp
    ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)))))
private lemma gaussianOneStep_fim {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m)
    (hsRef : M.stateRef = volume) [SigmaFinite M.actionRef]
    (hinit : M.initDensity = multivariateGaussianPDFReal 0 1)
    (π : StochasticPolicy d_s d_a) (hπ_meas : Measurable (Function.uncurry π))
    (hπ_nn : ∀ s a, 0 ≤ π s a) (hπ_int : ∀ s, ∫ a, π s a ∂M.actionRef = 1)
    (L : ParamSpace m →L[ℝ] StateSpace d_s)
    (hP_on : ∀ s a, 0 < π s a → ∀ φ' s',
      M.transDensity s a φ' s' = multivariateGaussianPDFReal (s + L φ') 1 s') :
    IsProbabilityMeasure (M.trajMeasure 1 π 0) ∧
      MemLp (fun τ ↦ M.trajScore 1 π τ 0) 2 (M.trajMeasure 1 π 0) ∧
      M.trajFIM 1 π 0 = Matrix.of fun i j ↦
        ⟪L (EuclideanSpace.single i 1), L (EuclideanSpace.single j 1)⟫_ℝ := by
  have _ : SigmaFinite M.stateRef := hsRef ▸ inferInstance
  let μ_fn : StateSpace d_s → StateSpace d_s := fun s ↦ s + L 0
  have hμ_cont : Continuous μ_fn := continuous_id.add continuous_const
  let Z : TrajPrefix d_s d_a 1 → StateSpace d_s := fun τ ↦ nextStateAt τ 0 - μ_fn (initState τ)
  have hZ_meas : Measurable Z :=
    (continuous_nextStateAt_zero.sub (hμ_cont.comp continuous_initState_one)).measurable
  have hπP : ∀ s a s', π s a * M.transDensity s a 0 s' =
      π s a * multivariateGaussianPDFReal (μ_fn s) 1 s' := fun s a s' ↦ by
    by_cases h0 : π s a = 0
    · simp [h0]
    · rw [hP_on s a (lt_of_le_of_ne (hπ_nn s a) (Ne.symm h0))]
  have hd_eq : ∀ τ : TrajPrefix d_s d_a 1, M.trajDensity 1 π 0 τ =
      multivariateGaussianPDFReal 0 1 (initState τ) * (π (initState τ) (actionAt τ 0) *
        multivariateGaussianPDFReal (μ_fn (initState τ)) 1 (nextStateAt τ 0)) := fun τ ↦ by
    rw [M.trajDensity_def, Fin.prod_univ_one, Fin.castSucc_zero, stateAt_zero, hinit, hπP]
  have hπ_lint : ∀ s, ∫⁻ a, ENNReal.ofReal (π s a) ∂M.actionRef = 1 := fun s ↦ by
    have hi : Integrable (π s) M.actionRef := by
      by_contra hni; have hs := hπ_int s; rw [integral_undef hni] at hs; exact zero_ne_one hs
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (hπ_nn s)), hπ_int s,
      ENNReal.ofReal_one]
  have hp0_lint : ∫⁻ s, ENNReal.ofReal (multivariateGaussianPDFReal 0 1 s) ∂M.stateRef = 1 := by
    have hu := measure_univ (μ := multivariateGaussian (0 : StateSpace d_s) 1)
    rwa [multivariateGaussian_eq_withDensity Matrix.PosDef.one 0,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      multivariateGaussianPDF_def, ← hsRef] at hu
  have hmap_Z : (M.trajMeasure 1 π 0).map Z = multivariateGaussian (0 : StateSpace d_s) 1 := by
    ext S hS
    rw [Measure.map_apply hZ_meas hS, M.trajMeasure_def, withDensity_apply _ (hZ_meas hS),
      ← lintegral_indicator (hZ_meas hS)]
    let e := trajOneEquiv d_s d_a; have he_mp := measurePreserving_trajOneEquiv M
    let F : StateSpace d_s × (ActionSpace d_a × StateSpace d_s) → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (multivariateGaussianPDFReal 0 1 p.1) * (ENNReal.ofReal (π p.1 p.2.1) *
        Set.indicator ((fun x ↦ x - μ_fn p.1) ⁻¹' S)
          (fun s' ↦ ENNReal.ofReal (multivariateGaussianPDFReal (μ_fn p.1) 1 s')) p.2.2)
    have hFc : (Set.indicator (Z ⁻¹' S) fun τ ↦ ENNReal.ofReal (M.trajDensity 1 π 0 τ)) =
        fun τ ↦ F (e τ) := by
      ext τ; have hev : e τ = (initState τ, (actionAt τ 0, nextStateAt τ 0)) := by
        rw [initState_def, actionAt_def]; rw [nextStateAt_def]; rfl
      rw [hev]; dsimp only [F]
      by_cases hm : τ ∈ Z ⁻¹' S
      · have hm' : nextStateAt τ 0 ∈ (fun x ↦ x - μ_fn (initState τ)) ⁻¹' S := hm
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm', hd_eq τ,
          ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg 0 1 _),
          ENNReal.ofReal_mul (hπ_nn _ _)]
      · have hm' : nextStateAt τ 0 ∉ (fun x ↦ x - μ_fn (initState τ)) ⁻¹' S := hm
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm', mul_zero, mul_zero]
    have hFm : Measurable F := by
      have hm_pdf : Measurable (fun p : StateSpace d_s × (ActionSpace d_a × StateSpace d_s) ↦
          ENNReal.ofReal (multivariateGaussianPDFReal (μ_fn p.1) 1 p.2.2)) := by
        simp_rw [multivariateGaussianPDFReal_one_eq]
        exact (continuous_const.mul (Real.continuous_exp.comp ((((continuous_snd.comp
          continuous_snd).sub (hμ_cont.comp continuous_fst)).norm.pow 2).neg.div_const
          2))).measurable.ennreal_ofReal
      have hm3 : Measurable (fun p : StateSpace d_s × (ActionSpace d_a × StateSpace d_s) ↦
          Set.indicator ((fun x ↦ x - μ_fn p.1) ⁻¹' S)
            (fun s' ↦ ENNReal.ofReal (multivariateGaussianPDFReal (μ_fn p.1) 1 s')) p.2.2) := by
        convert hm_pdf.indicator (((continuous_snd.comp continuous_snd).sub
          (hμ_cont.comp continuous_fst)).measurable hS) with p
        by_cases hp : p.2.2 - μ_fn p.1 ∈ S <;> simp [Set.indicator, hp]
      exact (((measurable_multivariateGaussianPDFReal 0 1).comp measurable_fst).ennreal_ofReal).mul
        (((hπ_meas.comp (measurable_fst.prodMk (measurable_fst.comp
          measurable_snd))).ennreal_ofReal).mul hm3)
    rw [hFc, he_mp.lintegral_comp_emb e.measurableEmbedding F, lintegral_prod F hFm.aemeasurable]
    have hinner : ∀ s, ∫⁻ q, F (s, q) ∂(M.actionRef.prod M.stateRef) = ENNReal.ofReal
        (multivariateGaussianPDFReal 0 1 s) * (multivariateGaussian (0 : StateSpace d_s) 1) S :=
      fun s ↦ by
        have hmFs : Measurable (fun q : ActionSpace d_a × StateSpace d_s ↦ F (s, q)) :=
          hFm.comp ((measurable_const (a := s)).prodMk measurable_id)
        rw [lintegral_prod _ hmFs.aemeasurable]
        have hs' : ∀ a, ∫⁻ s', F (s, (a, s')) ∂M.stateRef =
            ENNReal.ofReal (multivariateGaussianPDFReal 0 1 s) *
              (ENNReal.ofReal (π s a) *
                (multivariateGaussian (0 : StateSpace d_s) 1) S) := fun a ↦ by
          dsimp only [F]
          have hsm : Measurable (fun x : StateSpace d_s ↦ x - μ_fn s) :=
            (continuous_id.sub continuous_const).measurable
          have hmi : Measurable (Set.indicator ((fun x ↦ x - μ_fn s) ⁻¹' S)
              fun s' ↦ ENNReal.ofReal (multivariateGaussianPDFReal (μ_fn s) 1 s')) :=
            (measurable_multivariateGaussianPDFReal (μ_fn s) 1).ennreal_ofReal.indicator (hsm hS)
          rw [lintegral_const_mul _ (hmi.const_mul _), lintegral_const_mul _ hmi, hsRef,
            lintegral_indicator (hsm hS), ← multivariateGaussianPDF_def,
            ← withDensity_apply _ (hsm hS),
            ← multivariateGaussian_eq_withDensity Matrix.PosDef.one (μ_fn s),
            ← Measure.map_apply hsm hS, multivariateGaussian_map_sub_self (μ_fn s)]
        simp_rw [hs', ← mul_assoc]
        have hmp : Measurable (fun a ↦ ENNReal.ofReal (π s a)) :=
          (hπ_meas.comp ((measurable_const (a := s)).prodMk measurable_id)).ennreal_ofReal
        rw [lintegral_mul_const _ (hmp.const_mul _), lintegral_const_mul _ hmp, hπ_lint s, mul_one]
    simp_rw [hinner]
    rw [lintegral_mul_const _ (measurable_multivariateGaussianPDFReal 0 1).ennreal_ofReal,
      hp0_lint, one_mul]
  have hprob : IsProbabilityMeasure (M.trajMeasure 1 π 0) := ⟨by
    have hu := measure_univ (μ := multivariateGaussian (0 : StateSpace d_s) 1)
    rwa [← hmap_Z, Measure.map_apply hZ_meas MeasurableSet.univ, Set.preimage_univ] at hu⟩
  have hscore_ae : (fun τ ↦ M.trajScore 1 π τ 0) =ᵐ[M.trajMeasure 1 π 0]
      fun τ ↦ L.adjoint (Z τ) := by
    let E : Set (TrajPrefix d_s d_a 1) := {τ | π (initState τ) (actionAt τ 0) = 0}
    have hEm : MeasurableSet E := (hπ_meas.comp (continuous_initState_one.measurable.prodMk
      continuous_actionAt_zero.measurable)) (measurableSet_singleton 0)
    have hE0 : (M.trajMeasure 1 π 0) E = 0 := by
      rw [M.trajMeasure_def, withDensity_apply _ hEm]
      have hdm : Measurable (fun τ ↦ ENNReal.ofReal (M.trajDensity 1 π 0 τ)) := by
        simp_rw [hd_eq, multivariateGaussianPDFReal_one_eq (μ_fn _)]
        exact (((measurable_multivariateGaussianPDFReal 0 1).comp
          continuous_initState_one.measurable).mul ((hπ_meas.comp
          (continuous_initState_one.measurable.prodMk continuous_actionAt_zero.measurable)).mul
          (continuous_const.mul (Real.continuous_exp.comp
            ((continuous_nextStateAt_zero.sub (hμ_cont.comp
              continuous_initState_one)).norm.pow 2 |>.neg.div_const
              2))).measurable)).ennreal_ofReal
      exact (lintegral_eq_zero_iff hdm).mpr ((ae_restrict_iff' hEm).mpr
        (Eventually.of_forall fun τ hτ ↦ by have h0 : π _ _ = 0 := hτ; simp [hd_eq τ, h0]))
    filter_upwards [compl_mem_ae_iff.mpr hE0] with τ hτ
    have hpos : 0 < π (initState τ) (actionAt τ 0) := lt_of_le_of_ne (hπ_nn _ _) (Ne.symm hτ)
    have hdet : 0 < (1 : Matrix (Fin d_s) (Fin d_s) ℝ).det := by simp
    rw [M.trajScore_eq_sum_stepScore]
    · rw [Fin.sum_univ_one, Fin.castSucc_zero, stateAt_zero, M.stepScore_def]
      have hll : M.stepLogLikelihood (initState τ) (actionAt τ 0) (nextStateAt τ 0) =
          fun φ' ↦ Real.log (multivariateGaussianPDFReal (initState τ + L φ') 1
            (nextStateAt τ 0)) :=
        funext fun φ' ↦ by rw [M.stepLogLikelihood_def, hP_on _ _ hpos]
      rw [hll]; exact (hasGradientAt_gaussianLogPDF_local L _ _ 0).gradient
    · rw [hinit]; exact multivariateGaussianPDFReal_pos hdet 0 _
    · intro k; fin_cases k; simpa using hpos
    · intro k; fin_cases k
      change 0 < M.transDensity (stateAt τ (0 : Fin 1).castSucc) (actionAt τ 0) 0 (nextStateAt τ 0)
      rw [Fin.castSucc_zero, stateAt_zero, hP_on _ _ hpos]
      exact multivariateGaussianPDFReal_pos hdet _ _
    · intro k; fin_cases k
      change DifferentiableAt ℝ (fun φ' ↦ M.transDensity (stateAt τ (0 : Fin 1).castSucc)
        (actionAt τ 0) φ' (nextStateAt τ 0)) 0
      have hexp : (fun φ' ↦ M.transDensity (stateAt τ (0 : Fin 1).castSucc) (actionAt τ 0) φ'
          (nextStateAt τ 0)) = Real.exp ∘ fun φ' ↦ Real.log (multivariateGaussianPDFReal
            (initState τ + L φ') 1 (nextStateAt τ 0)) := funext fun φ' ↦ by
        dsimp only [Function.comp_apply]; rw [Fin.castSucc_zero, stateAt_zero, hP_on _ _ hpos,
          Real.exp_log (multivariateGaussianPDFReal_pos hdet _ _)]
      rw [hexp]; exact Real.differentiableAt_exp.comp 0
        (hasGradientAt_gaussianLogPDF_local L _ _ 0).differentiableAt
  have hg_map : MemLp L.adjoint 2 ((M.trajMeasure 1 π 0).map Z) := by
    rw [hmap_Z]; exact L.adjoint.comp_memLp' IsGaussian.memLp_two_id
  refine ⟨hprob, (hg_map.comp_of_map hZ_meas.aemeasurable).ae_eq hscore_ae.symm, ?_⟩
  ext i j; rw [M.trajFIM_apply, Matrix.of_apply, integral_congr_ae (by
    filter_upwards [hscore_ae] with τ hτ; rw [hτ])]
  have hcij : Continuous (fun z : StateSpace d_s ↦ L.adjoint z i * L.adjoint z j) :=
    ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp L.adjoint.continuous)).mul
      ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp L.adjoint.continuous))
  rw [← integral_map hZ_meas.aemeasurable hcij.aestronglyMeasurable, hmap_Z,
    integral_adjoint_mul_stdMultivariateGaussian L i j]

/-- Repaired Proposition 2 (`HiddenParamMDP` realization): for $\mathbf{k} \ne \emptyset$,
$\overline{\mathbf{k}} \ne \emptyset$, and $\rho \in (0, 1)$, there exist a `HiddenParamMDP m 1 m`,
parameter $\phi \in \Phi$, and two stochastic policies $\pi_{\mathrm{true}}, \pi_{\mathrm{false}}$
such that $\pi_{\mathrm{true}}$ uniquely maximizes `agnosticObjective` yet achieves strictly less
than a $\rho$-fraction of `(M.trajFIM 1 π_false φ).trace`. -/
theorem agnostic_not_quasi_optimal_mdp {m : ℕ} {k : Finset (Fin m)} (hk : k.Nonempty)
    (hkc : kᶜ.Nonempty) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∃ (M : HiddenParamMDP m 1 m) (φ : ParamSpace m) (π : Bool → StochasticPolicy m 1),
      φ ∈ M.paramSet ∧
      (∀ b : Bool, IsProbabilityMeasure (M.trajMeasure 1 (π b) φ)) ∧
      (∀ b : Bool, MemLp (fun τ ↦ M.trajScore 1 (π b) τ φ) 2 (M.trajMeasure 1 (π b) φ)) ∧
      agnosticObjective (M.trajFIM 1 (π false) φ) k <
        agnosticObjective (M.trajFIM 1 (π true) φ) k ∧
      (∀ b_hat : Bool,
        (∀ b : Bool, agnosticObjective (M.trajFIM 1 (π b) φ) k ≤
          agnosticObjective (M.trajFIM 1 (π b_hat) φ) k) ↔ b_hat = true) ∧
      (M.trajFIM 1 (π true) φ).trace < ρ * (M.trajFIM 1 (π false) φ).trace := by
  obtain ⟨i₀, hi₀⟩ := hk; obtain ⟨j₀, hj₀⟩ := hkc
  let d : Bool → Fin m → ℝ
    | true, i => if i = i₀ then Real.sqrt (2 - ρ) else 0
    | false, i => if i = i₀ then 1 else if i = j₀ then Real.sqrt (2 / ρ) else 0
  let L : Bool → (ParamSpace m →L[ℝ] StateSpace m) :=
    fun b ↦ Matrix.toEuclideanRectCLM (Matrix.diagonal (d b))
  let a₁ : ActionSpace 1 := EuclideanSpace.single 0 1
  let M : HiddenParamMDP m 1 m :=
    { stateSet := Set.univ, actionSet := Set.univ, paramSet := Set.univ,
      stateRef := volume, actionRef := Measure.dirac 0 + Measure.dirac a₁,
      initDensity := multivariateGaussianPDFReal 0 1,
      transDensity := fun s a φ s' ↦
        multivariateGaussianPDFReal (s + L (decide (a 0 < 1 / 2)) φ) 1 s',
      paramPrior := Measure.dirac 0, reward := fun _ _ ↦ 0,
      horizon := 1, horizon_pos := Nat.zero_lt_one,
      discount := 1, discount_pos := zero_lt_one, discount_le_one := le_rfl }
  let π : Bool → StochasticPolicy m 1 := fun b _ a ↦ if decide (a 0 < 1 / 2) = b then 1 else 0
  have h_fim : ∀ b, IsProbabilityMeasure (M.trajMeasure 1 (π b) 0) ∧
      MemLp (fun τ ↦ M.trajScore 1 (π b) τ 0) 2 (M.trajMeasure 1 (π b) 0) ∧
      M.trajFIM 1 (π b) 0 = twoPolicyAgnosticFIM i₀ j₀ ρ b := fun b ↦ by
    have hmlt : MeasurableSet {p : StateSpace m × ActionSpace 1 | p.2 0 < (1 / 2 : ℝ)} :=
      (isOpen_lt ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
        continuous_const).measurableSet
    have hπm : Measurable (Function.uncurry (π b)) :=
      Measurable.ite (by cases b <;> [simpa [Set.compl_def] using hmlt.compl; simpa using hmlt])
        measurable_const measurable_const
    have hπi : ∀ s, ∫ a, π b s a ∂M.actionRef = 1 := fun s ↦ by
      have hms := hπm.comp ((measurable_const (a := s)).prodMk measurable_id)
      have hbnd : ∀ μ : Measure (ActionSpace 1), [IsFiniteMeasure μ] → Integrable (π b s) μ :=
        fun μ _ ↦ Integrable.of_bound hms.aestronglyMeasurable 1
          (Eventually.of_forall fun a ↦ by dsimp only [π]; split_ifs <;> norm_num)
      change ∫ a, π b s a ∂(Measure.dirac 0 + Measure.dirac a₁) = 1
      rw [integral_add_measure (hbnd _) (hbnd _), integral_dirac, integral_dirac]
      have ha1 : a₁ 0 = 1 := by simp [a₁, EuclideanSpace.single]
      dsimp only [π]; rw [show (0 : ActionSpace 1) 0 = 0 from rfl, ha1]; cases b <;> norm_num
    obtain ⟨hpr, hlp, hfm⟩ := gaussianOneStep_fim M rfl rfl (π b) hπm
      (fun _ _ ↦ by dsimp only [π]; split_ifs <;> norm_num) hπi (L b) fun s a hp φ' s' ↦ by
        have hdec : decide (a 0 < 1 / 2) = b := by
          by_contra hn; dsimp only [π] at hp
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn] at hp; exact lt_irrefl 0 hp
        dsimp only [M]; rw [hdec]
    refine ⟨hpr, hlp, hfm.trans ?_⟩; ext i j; rw [Matrix.of_apply, PiLp.inner_apply]
    have hcol : ∀ (k r : Fin m), L b (EuclideanSpace.single k 1) r = if r = k then d b r else 0 :=
      fun k r ↦ by
        simp only [L, EuclideanSpace.single]; change (Matrix.diagonal (d b) *ᵥ Pi.single k 1) r = _
        rw [Matrix.mulVec_diagonal]; by_cases hrk : r = k <;> [ (subst hrk; simp); simp [hrk] ]
    simp_rw [hcol i, hcol j, RCLike.inner_apply, conj_trivial]
    have hs : (∑ r : Fin m, (if r = j then d b r else 0) * (if r = i then d b r else 0)) =
        if i = j then (d b i) ^ 2 else 0 := by
      by_cases hij : i = j
      · subst hij; simp [sq]
      · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hri : r = i <;> [ (subst hri; simp [hij]); simp [hri] ]
    rw [hs]; cases b <;> dsimp only [twoPolicyAgnosticFIM, d] <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, Matrix.diagonal_apply_eq]
      split_ifs <;> [norm_num; exact Real.sq_sqrt (by positivity); norm_num]
    · simp [hij]
    · subst hij; simp only [↓reduceIte, Matrix.diagonal_apply_eq]
      split_ifs <;> [exact Real.sq_sqrt (by linarith); norm_num]
    · simp [hij]
  have hp := twoPolicyAgnosticFIM_props hi₀ hj₀ hρ₀ hρ₁
  refine ⟨M, 0, π, Set.mem_univ 0, fun b ↦ (h_fim b).1, fun b ↦ (h_fim b).2.1, ?_, ?_, ?_⟩
  · rw [(h_fim false).2.2, (h_fim true).2.2]; exact hp.2.1
  · intro b_hat; simp_rw [(h_fim _).2.2]; exact hp.2.2.1 b_hat
  · rw [(h_fim true).2.2, (h_fim false).2.2]; exact hp.2.2.2

private lemma cfcSqrt_subsingleton_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]
    (P : Matrix ι ι ℝ) {p : ℝ} (hp : 0 < p) (hP_val : P default default = p) :
    (CFC.sqrt P)⁻¹ = Matrix.of fun _ _ ↦ (Real.sqrt p)⁻¹ := by
  have hPe : P = Matrix.of fun _ _ ↦ p := by
    ext i j; rw [Unique.eq_default i, Unique.eq_default j, hP_val, Matrix.of_apply]
  let S : Matrix ι ι ℝ := Matrix.of fun _ _ ↦ Real.sqrt p
  have hconst_psd : ∀ {q : ℝ}, 0 ≤ q → (Matrix.of fun (_ _ : ι) ↦ q).PosSemidef := fun hq ↦ by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun _ _ ↦ rfl), fun v ↦ ?_⟩
    rw [star_trivial, dotProduct, Fintype.sum_unique, Matrix.mulVec, dotProduct, Fintype.sum_unique,
      Matrix.of_apply]; nlinarith [sq_nonneg (v default)]
  have hsqrt : CFC.sqrt P = S := (CFC.sqrt_eq_iff P S (hPe ▸ hconst_psd hp.le).nonneg
    (hconst_psd (Real.sqrt_nonneg p)).nonneg).mpr (by
      ext i j; rw [hPe, Matrix.mul_apply, Fintype.sum_unique]; exact Real.mul_self_sqrt hp.le)
  rw [hsqrt]; refine Matrix.inv_eq_left_inv ?_; ext i j
  rw [Unique.eq_default i, Unique.eq_default j, Matrix.mul_apply, Fintype.sum_unique,
    Matrix.one_apply_eq]; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr hp).ne'

private lemma twoByTwoPosDef_stats {F : Matrix (Fin 2) (Fin 2) ℝ} {a b c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hdet : b ^ 2 < a * c)
    (h00 : F 0 0 = a) (h01 : F 0 1 = b) (h10 : F 1 0 = b) (h11 : F 1 1 = c) :
    F.PosDef ∧ (principalBlock F {0}).PosDef ∧ (principalBlock F ({0} : Finset (Fin 2))ᶜ).PosDef ∧
      (principalBlock F {0}).trace = a ∧ F.trace = a + c ∧
      nuisanceRatio F {0} = c / a ∧ confoundingNormSq F {0} = b ^ 2 / (a * c) := by
  have hF_pd : F.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]), fun v hv ↦ ?_⟩
    rw [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.mulVec, dotProduct,
      dotProduct, Fin.sum_univ_two, Fin.sum_univ_two, h00, h01, h10, h11]
    have hid : v 0 * (a * v 0 + b * v 1) + v 1 * (b * v 0 + c * v 1) =
        a * (v 0 + (b / a) * v 1) ^ 2 + ((a * c - b ^ 2) / a) * (v 1) ^ 2 := by
      field_simp [ha.ne']; ring
    rw [hid]; by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
      rw [hv1]; simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
      exact mul_pos ha (sq_pos_of_ne_zero hv0)
    · linarith [mul_pos (div_pos (sub_pos.mpr hdet) ha) (sq_pos_of_ne_zero hv1),
        mul_nonneg ha.le (sq_nonneg (v 0 + (b / a) * v 1))]
  have hk_pd : (principalBlock F {0}).PosDef := by
    rw [principalBlock_def, fimBlock_def]; exact hF_pd.submatrix Subtype.val_injective
  have hkc_pd : (principalBlock F ({0} : Finset (Fin 2))ᶜ).PosDef := by
    rw [principalBlock_def, fimBlock_def]; exact hF_pd.submatrix Subtype.val_injective
  let k0 : ({0} : Finset (Fin 2)) := ⟨0, Finset.mem_singleton_self 0⟩
  let kc1 : ↥(({0} : Finset (Fin 2))ᶜ) := ⟨1, by decide⟩
  let _ : Unique ({0} : Finset (Fin 2)) := ⟨⟨k0⟩, fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2)⟩
  let _ : Unique ↥(({0} : Finset (Fin 2))ᶜ) := ⟨⟨kc1⟩, fun x ↦ Subtype.ext
    (by have hx := x.2; revert hx; generalize x.1 = i; fin_cases i <;> decide)⟩
  have hdk0 : (default : ({0} : Finset (Fin 2))) = k0 := rfl
  have hdkc1 : (default : ↥(({0} : Finset (Fin 2))ᶜ)) = kc1 := rfl
  have hPk : principalBlock F {0} default default = a := by rw [hdk0, principalBlock_apply, h00]
  have hPkc : principalBlock F ({0} : Finset (Fin 2))ᶜ default default = c := by
    rw [hdkc1, principalBlock_apply, h11]
  have htr_k : (principalBlock F {0}).trace = a := by
    rw [Matrix.trace, Fintype.sum_unique, Matrix.diag_apply]; exact hPk
  have htr_kc : (principalBlock F ({0} : Finset (Fin 2))ᶜ).trace = c := by
    rw [Matrix.trace, Fintype.sum_unique, Matrix.diag_apply]; exact hPkc
  have hM : normalizedCrossBlock F {0} =
      Matrix.single k0 kc1 ((Real.sqrt a)⁻¹ * b * (Real.sqrt c)⁻¹) := by
    ext x y; have hx := Unique.eq_default x; have hy := Unique.eq_default y; subst hx hy
    rw [normalizedCrossBlock_def, cfcSqrt_subsingleton_eq _ ha hPk,
      cfcSqrt_subsingleton_eq _ hc hPkc, Matrix.mul_apply, Fintype.sum_unique, Matrix.mul_apply,
      Fintype.sum_unique, hdk0, hdkc1, Matrix.of_apply, Matrix.of_apply, fimBlock_apply,
      Matrix.single_apply_same]; dsimp only [k0, kc1]; rw [h01]
  refine ⟨hF_pd, hk_pd, hkc_pd, htr_k, by rw [Matrix.trace, Fin.sum_univ_two]; simp [h00, h11],
    by rw [nuisanceRatio_def, htr_kc, htr_k], ?_⟩
  rw [confoundingNormSq_def, hM, Matrix.l2OpNorm_single, Real.norm_eq_abs, sq_abs, mul_pow,
    mul_pow, inv_pow, inv_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hc.le]; field_simp [ha.ne', hc.ne']

/-- Non-degenerate witness on `gaussianLinearMDP` (`m = 2`, `k = {0}`) with two distinct policies
and genuinely correlated PosDef $2 \times 2$ FIMs (`nuisanceRatio = 1/2`, `confoundingNormSq = 1/2
< 1`) jointly inhabiting `qoed_quasi_optimal_trace` and `qoed_quasi_optimal_trajFIM_of_memLp`. -/
theorem gaussianCorrelatedMDP_quasiOptimal_witness :
    ∃ (A : ParamSpace 2 →L[ℝ] StateSpace 2)
      (polSet : Set (StochasticPolicy 2 1)) (π₁ π₂ : StochasticPolicy 2 1),
      let M := gaussianLinearMDP (d_a := 1) A (Measure.dirac 0) (fun _ _ ↦ 0) 1 Nat.zero_lt_one 1
        zero_lt_one le_rfl
      π₁ ∈ polSet ∧ π₂ ∈ polSet ∧ π₁ ≠ π₂ ∧
      (∀ π ∈ polSet, IsProbabilityMeasure (M.trajMeasure 1 π 0)) ∧
      (∀ π ∈ polSet, MemLp (fun τ ↦ M.trajScore 1 π τ 0) 2 (M.trajMeasure 1 π 0)) ∧
      (∀ π ∈ polSet, (M.trajFIM 1 π 0).PosDef) ∧
      (∀ π ∈ polSet, (principalBlock (M.trajFIM 1 π 0) {0}).PosDef) ∧
      (∀ π ∈ polSet, (principalBlock (M.trajFIM 1 π 0) ({0} : Finset (Fin 2))ᶜ).PosDef) ∧
      (∀ π ∈ polSet, nuisanceRatio (M.trajFIM 1 π 0) {0} = 1 / 2) ∧
      (∀ π ∈ polSet, confoundingNormSq (M.trajFIM 1 π 0) {0} = 1 / 2) ∧
      betaSup polSet (fun π ↦ M.trajFIM 1 π 0) {0} < 1 ∧
      ((1 - betaSup polSet (fun π ↦ M.trajFIM 1 π 0) {0}) /
          (1 + etaSup polSet (fun π ↦ M.trajFIM 1 π 0) {0})) *
        (M.trajFIM 1 π₁ 0).trace ≤ (M.trajFIM 1 π₂ 0).trace := by
  let A : ParamSpace 2 →L[ℝ] StateSpace 2 := Matrix.toEuclideanRectCLM !![(1 : ℝ), 0; 1, 1]
  let M := gaussianLinearMDP (d_a := 1) A (Measure.dirac 0) (fun _ _ ↦ 0) 1 Nat.zero_lt_one 1
    zero_lt_one le_rfl
  let a₁ : ActionSpace 1 := EuclideanSpace.single 0 1
  let π₁ : StochasticPolicy 2 1 := gaussianStdPolicy 2 1
  let π₂ : StochasticPolicy 2 1 := fun _ a ↦ multivariateGaussianPDFReal a₁ 1 a
  let polSet : Set (StochasticPolicy 2 1) := {π₁, π₂}
  have hne : π₁ ≠ π₂ := fun h ↦ by
    have hv := congr_fun (congr_fun h 0) 0; dsimp only [π₁, π₂] at hv
    rw [gaussianStdPolicy_apply, multivariateGaussianPDFReal_one_eq,
      multivariateGaussianPDFReal_one_eq] at hv
    have hex := Real.exp_injective (mul_left_cancel₀
      (Real.rpow_pos_of_pos Real.two_pi_pos (-(1 : ℕ) / 2 : ℝ)).ne' hv)
    have hn1 : ‖(0 : ActionSpace 1) - a₁‖ ^ 2 = 1 := by simp [a₁, norm_neg, PiLp.norm_single]
    have hn0 : ‖(0 : ActionSpace 1) - 0‖ ^ 2 = 0 := by simp
    linarith
  have h_fim : ∀ π ∈ polSet, IsProbabilityMeasure (M.trajMeasure 1 π 0) ∧
      MemLp (fun τ ↦ M.trajScore 1 π τ 0) 2 (M.trajMeasure 1 π 0) ∧ M.trajFIM 1 π 0 =
        Matrix.of fun i j ↦ ⟪A (EuclideanSpace.single i 1), A (EuclideanSpace.single j 1)⟫_ℝ := by
    intro π hπ
    obtain ⟨μ_a, rfl⟩ : ∃ μ_a, π = fun _ a ↦ multivariateGaussianPDFReal μ_a 1 a := by
      rcases hπ with rfl | rfl
      · exact ⟨0, funext fun s ↦ funext fun a ↦ gaussianStdPolicy_apply s a⟩
      · exact ⟨a₁, rfl⟩
    let pol_μ : StochasticPolicy 2 1 := fun _ a ↦ multivariateGaussianPDFReal μ_a 1 a
    have hpm : Measurable (Function.uncurry pol_μ) :=
      (measurable_multivariateGaussianPDFReal μ_a 1).comp measurable_snd
    refine gaussianOneStep_fim M (stateRef_gaussianLinearMDP ..) (initDensity_gaussianLinearMDP ..)
      pol_μ hpm (fun _ a ↦ multivariateGaussianPDFReal_nonneg μ_a 1 a) (fun _ ↦ ?_) A
      (fun _ _ _ _ _ ↦ transDensity_gaussianLinearMDP ..)
    rw [actionRef_gaussianLinearMDP]
    have hu := measure_univ (μ := multivariateGaussian μ_a 1)
    rw [multivariateGaussian_eq_withDensity Matrix.PosDef.one μ_a,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      multivariateGaussianPDF_def] at hu
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (multivariateGaussianPDFReal_nonneg μ_a 1))
      (measurable_multivariateGaussianPDFReal μ_a 1).aestronglyMeasurable, hu, ENNReal.toReal_one]
  let F₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    ⟪A (EuclideanSpace.single i 1), A (EuclideanSpace.single j 1)⟫_ℝ
  obtain ⟨hpd, hk_pd, hkc_pd, htr_k, htr_F, heta, hbeta⟩ :=
    twoByTwoPosDef_stats (F := F₀) (a := 2) (b := 1) (c := 1) (by norm_num) (by norm_num)
      (by norm_num)
      (by simp [F₀, A, PiLp.inner_apply, Matrix.toLpLin_apply, Fin.sum_univ_two,
        EuclideanSpace.single]; norm_num)
      (by simp [F₀, A, PiLp.inner_apply, Matrix.toLpLin_apply, Fin.sum_univ_two,
        EuclideanSpace.single])
      (by simp [F₀, A, PiLp.inner_apply, Matrix.toLpLin_apply, Fin.sum_univ_two,
        EuclideanSpace.single])
      (by simp [F₀, A, PiLp.inner_apply, Matrix.toLpLin_apply, Fin.sum_univ_two,
        EuclideanSpace.single])
  have hp1 : π₁ ∈ polSet := Set.mem_insert π₁ {π₂}
  have hp2 : π₂ ∈ polSet := Set.mem_insert_of_mem π₁ rfl
  have hb' : confoundingNormSq F₀ {0} = 1 / 2 := by rw [hbeta]; norm_num
  have hb_lt : betaSup polSet (fun π ↦ M.trajFIM 1 π 0) {0} < 1 := by
    rw [betaSup_def]
    refine lt_of_le_of_lt (csSup_le ⟨_, ⟨π₁, hp1, rfl⟩⟩ ?_) (by norm_num : (1 / 2 : ℝ) < 1)
    rintro _ ⟨π, hπ, rfl⟩; dsimp only; rw [(h_fim π hπ).2.2, hb']
  exact ⟨A, polSet, π₁, π₂, hp1, hp2, hne, fun π hπ ↦ (h_fim π hπ).1, fun π hπ ↦ (h_fim π hπ).2.1,
    fun π hπ ↦ (h_fim π hπ).2.2 ▸ hpd, fun π hπ ↦ (h_fim π hπ).2.2 ▸ hk_pd,
    fun π hπ ↦ (h_fim π hπ).2.2 ▸ hkc_pd, fun π hπ ↦ by rw [(h_fim π hπ).2.2, heta],
    fun π hπ ↦ by rw [(h_fim π hπ).2.2, hb'], hb_lt,
    M.qoed_quasi_optimal_trajFIM_of_memLp 1 0 polSet {0} (Finset.singleton_nonempty 0)
      (B_max := 3) (c_min := 2) (by norm_num) (fun π hπ ↦ (h_fim π hπ).2.1)
      (fun π hπ ↦ by rw [(h_fim π hπ).2.2, htr_F]; norm_num) (fun π hπ ↦ (h_fim π hπ).2.2 ▸ hk_pd)
      (fun π hπ ↦ (h_fim π hπ).2.2 ▸ hkc_pd) (fun π hπ ↦ by rw [(h_fim π hπ).2.2, htr_k])
      ⟨hp1, fun π hπ ↦ by rw [(h_fim π hπ).2.2, (h_fim π₁ hp1).2.2]⟩
      ⟨hp2, fun π hπ ↦ by rw [(h_fim π hπ).2.2, (h_fim π₂ hp2).2.2]⟩ hb_lt⟩

/-- Concrete bounded-score `HiddenParamMDP 2 1 2` witness (`k = {0}`) with correlated PosDef FIM
(`nuisanceRatio = 1/2`, `confoundingNormSq = 1/2 < 1`) and `ScoreRegularity`, jointly inhabiting
all hypotheses of `HiddenParamMDP.qoed_quasi_optimal_trajFIM`. -/
theorem boundedScoreCorrelatedMDP_quasiOptimal_witness :
    ∃ (M : HiddenParamMDP 2 1 2) (π₀ : StochasticPolicy 2 1),
      (0 : ParamSpace 2) ∈ M.paramSet ∧ IsProbabilityMeasure (M.trajMeasure 1 π₀ 0) ∧
      AEStronglyMeasurable (fun τ ↦ M.trajScore 1 π₀ τ 0) (M.trajMeasure 1 π₀ 0) ∧
      M.ScoreRegularity 1 π₀ 3 ∧ (M.trajFIM 1 π₀ 0).PosDef ∧
      (principalBlock (M.trajFIM 1 π₀ 0) {0}).PosDef ∧
      (principalBlock (M.trajFIM 1 π₀ 0) ({0} : Finset (Fin 2))ᶜ).PosDef ∧
      nuisanceRatio (M.trajFIM 1 π₀ 0) {0} = 1 / 2 ∧
      confoundingNormSq (M.trajFIM 1 π₀ 0) {0} = 1 / 2 ∧
      ((1 - betaSup {π₀} (fun π ↦ M.trajFIM 1 π 0) {0}) /
          (1 + etaSup {π₀} (fun π ↦ M.trajFIM 1 π 0) {0})) *
        (M.trajFIM 1 π₀ 0).trace ≤ (M.trajFIM 1 π₀ 0).trace := by
  let e₀ : StateSpace 2 := EuclideanSpace.single 0 1
  let e₁ : StateSpace 2 := EuclideanSpace.single 1 1
  let L : StateSpace 2 →L[ℝ] ParamSpace 2 :=
    Matrix.toEuclideanRectCLM !![(1 / 2 : ℝ), 0; 1 / 4, 1 / 4]
  let h : StateSpace 2 → ParamSpace 2 := fun s' ↦ if ‖s'‖ ≤ 1 then L s' else 0
  let sRef : Measure (StateSpace 2) := (4⁻¹ : ℝ≥0∞) •
    ((Measure.dirac e₀ + Measure.dirac (-e₀)) + (Measure.dirac e₁ + Measure.dirac (-e₁)))
  let M : HiddenParamMDP 2 1 2 :=
    { stateSet := Set.univ, actionSet := Set.univ, paramSet := Metric.closedBall 0 1,
      stateRef := sRef, actionRef := Measure.dirac 0, initDensity := fun _ ↦ 1,
      transDensity := fun _ _ φ s' ↦ 1 + ⟪h s', φ⟫_ℝ, paramPrior := Measure.dirac 0,
      reward := fun _ _ ↦ 0, horizon := 1, horizon_pos := Nat.zero_lt_one,
      discount := 1, discount_pos := zero_lt_one, discount_le_one := le_rfl }
  let π₀ : StochasticPolicy 2 1 := fun _ _ ↦ 1
  have _ : IsProbabilityMeasure M.stateRef := ⟨by
    change sRef Set.univ = 1; dsimp only [sRef]; simp only [smul_apply, add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [show (1 + 1 + (1 + 1) : ℝ≥0∞) = 4 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have _ : IsProbabilityMeasure M.actionRef := by
    change IsProbabilityMeasure (Measure.dirac 0); infer_instance
  have hh_m : Measurable h :=
    Measurable.ite (measurableSet_Iic.preimage continuous_norm.measurable)
      L.continuous.measurable measurable_const
  have hh_norm : ∀ s', ‖h s'‖ ≤ 3 / 4 := fun s' ↦ by
    dsimp only [h]; split_ifs with hs; swap; · norm_num
    have hsq : ‖L s'‖ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      have hs2 : (s' 0) ^ 2 + (s' 1) ^ 2 ≤ 1 := by
        have h1 : ‖s'‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg s']
        rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs] at h1
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      change ((!![(1 / 2 : ℝ), 0; 1 / 4, 1 / 4] *ᵥ s'.ofLp) 0) ^ 2 +
        ((!![(1 / 2 : ℝ), 0; 1 / 4, 1 / 4] *ᵥ s'.ofLp) 1) ^ 2 ≤ (3 / 4) ^ 2
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (s' 0 - s' 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hmeas_eq_ref : M.trajMeasure 1 π₀ 0 = M.trajRef 1 := by
    rw [M.trajMeasure_def, show (fun τ ↦ ENNReal.ofReal (M.trajDensity 1 π₀ 0 τ)) = 1 from
      funext fun τ ↦ by simp [M.trajDensity_def, M, π₀], withDensity_one]
  have he_mp := measurePreserving_trajOneEquiv M
  have hprob : IsProbabilityMeasure (M.trajMeasure 1 π₀ 0) := ⟨by
    have hp : (trajOneEquiv 2 1) ⁻¹' Set.univ = Set.univ := Set.preimage_univ
    rw [hmeas_eq_ref, ← hp, he_mp.measure_preimage MeasurableSet.univ.nullMeasurableSet,
      measure_univ]⟩
  have hgrad : ∀ (s' : StateSpace 2) (φ : ParamSpace 2), φ ∈ M.paramSet →
      0 < 1 + ⟪h s', φ⟫_ℝ ∧ (1 / 4 : ℝ) ≤ 1 + ⟪h s', φ⟫_ℝ ∧
        HasGradientAt (fun φ' ↦ Real.log (1 + ⟪h s', φ'⟫_ℝ))
          ((1 + ⟪h s', φ⟫_ℝ)⁻¹ • h s') φ := fun s' φ hφ ↦ by
    have hφn : ‖φ‖ ≤ 1 := by simpa [M, Metric.mem_closedBall] using hφ
    have hin : |⟪h s', φ⟫_ℝ| ≤ 3 / 4 := (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hh_norm s') hφn (norm_nonneg _) (by norm_num)).trans (by norm_num))
    have hlb : (1 / 4 : ℝ) ≤ 1 + ⟪h s', φ⟫_ℝ := by linarith [(abs_le.mp hin).1]
    have hpos : 0 < 1 + ⟪h s', φ⟫_ℝ := by linarith
    have hfl : HasFDerivAt (fun φ' ↦ 1 + ⟪h s', φ'⟫_ℝ) (innerSL ℝ (h s')) φ :=
      (innerSL ℝ (h s')).hasFDerivAt.const_add 1
    have hfd := (Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt φ hfl
    refine ⟨hpos, hlb, hasGradientAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv ?_)⟩
    ext u; change (1 + ⟪h s', φ⟫_ℝ)⁻¹ * ⟪h s', u⟫_ℝ = ⟪(1 + ⟪h s', φ⟫_ℝ)⁻¹ • h s', u⟫_ℝ
    rw [real_inner_smul_left]
  have hsc : ∀ τ : TrajPrefix 2 1 1, ∀ φ ∈ M.paramSet,
      M.trajScore 1 π₀ τ φ = (1 + ⟪h (nextStateAt τ 0), φ⟫_ℝ)⁻¹ • h (nextStateAt τ 0) :=
    fun τ φ hφ ↦ by
      obtain ⟨hpos, _, hgr⟩ := hgrad (nextStateAt τ 0) φ hφ
      rw [M.trajScore_eq_sum_stepScore (by simp [M]) (fun _ ↦ by simp [π₀])
        (fun k ↦ by fin_cases k; simpa [M] using hpos) (fun k ↦ by
          fin_cases k; exact (differentiableAt_const 1).add (innerSL ℝ _).differentiableAt),
        Fin.sum_univ_one, M.stepScore_def]
      exact (show M.stepLogLikelihood _ _ _ = _ from funext fun _ ↦ M.stepLogLikelihood_def ..) ▸
        hgr.gradient
  have hreg : M.ScoreRegularity 1 π₀ 3 :=
    HiddenParamMDP.ScoreRegularity.of_contDiff_and_norm_le (by norm_num)
      (fun τ ↦ by
        rw [show (fun φ ↦ M.trajDensity 1 π₀ φ τ) = fun φ ↦ 1 + ⟪h (nextStateAt τ 0), φ⟫_ℝ from
          funext fun φ ↦ by simp [M.trajDensity_def, M, π₀]]
        exact contDiff_const.add (innerSL ℝ _).contDiff)
      (fun φ hφ τ ↦ by
        rw [hsc τ φ hφ, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (hgrad (nextStateAt τ 0) φ hφ).1)]
        have hi : (1 + ⟪h (nextStateAt τ 0), φ⟫_ℝ)⁻¹ ≤ 4 := by
          simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) (hgrad _ φ hφ).2.1
        nlinarith [hh_norm (nextStateAt τ 0), norm_nonneg (h (nextStateAt τ 0))])
  have h0m : (0 : ParamSpace 2) ∈ M.paramSet := by simp [M]
  have hsc0 : ∀ τ, M.trajScore 1 π₀ τ 0 = h (nextStateAt τ 0) := fun τ ↦ by simp [hsc τ 0 h0m]
  have hmeas0 : AEStronglyMeasurable (fun τ ↦ M.trajScore 1 π₀ τ 0) (M.trajMeasure 1 π₀ 0) := by
    simp_rw [hsc0]; exact (hh_m.comp continuous_nextStateAt_zero.measurable).aestronglyMeasurable
  have hmap_next : (M.trajMeasure 1 π₀ 0).map (fun τ ↦ nextStateAt τ 0) = M.stateRef := by
    rw [hmeas_eq_ref, show (fun τ : TrajPrefix 2 1 1 ↦ nextStateAt τ 0) =
      (Prod.snd ∘ Prod.snd) ∘ trajOneEquiv 2 1 from funext fun τ ↦ by rw [nextStateAt_def]; rfl]
    exact (((measurePreserving_snd (μ := M.actionRef) (ν := M.stateRef)).comp
      (measurePreserving_snd (μ := M.stateRef) (ν := M.actionRef.prod M.stateRef))).comp
        he_mp).map_eq
  have hfim_e : ∀ i j : Fin 2, M.trajFIM 1 π₀ 0 i j =
      (1 / 2 : ℝ) * (L e₀ i * L e₀ j + L e₁ i * L e₁ j) := fun i j ↦ by
    rw [M.trajFIM_apply]; simp_rw [hsc0]
    have hmij : Measurable (fun s' : StateSpace 2 ↦ h s' i * h s' j) :=
      (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable.comp hh_m).mul
        (((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable.comp hh_m)
    change ∫ τ, (fun s' ↦ h s' i * h s' j) (nextStateAt τ 0) ∂(M.trajMeasure 1 π₀ 0) = _
    rw [← integral_map continuous_nextStateAt_zero.measurable.aemeasurable
      hmij.aestronglyMeasurable, hmap_next]
    have hbnd : ∀ μ : Measure (StateSpace 2), [IsFiniteMeasure μ] →
        Integrable (fun s' ↦ h s' i * h s' j) μ := fun μ _ ↦
      Integrable.of_bound hmij.aestronglyMeasurable 1 (Eventually.of_forall fun s' ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hi := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (h s') i).trans (hh_norm s')
        have hj := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (h s') j).trans (hh_norm s')
        nlinarith [abs_nonneg (h s' i), abs_nonneg (h s' j)])
    change ∫ s', h s' i * h s' j ∂sRef = _; dsimp only [sRef]
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      integral_add_measure (hbnd _) (hbnd _), integral_add_measure (hbnd _) (hbnd _),
      integral_add_measure (hbnd _) (hbnd _)]
    have hn0 : ‖e₀‖ ≤ 1 := by simp [e₀, PiLp.norm_single]
    have hn1 : ‖e₁‖ ≤ 1 := by simp [e₁, PiLp.norm_single]
    simp only [integral_dirac, smul_eq_mul, h, norm_neg, hn0, hn1, ↓reduceIte, map_neg,
      PiLp.neg_apply]; ring
  obtain ⟨hpd, hk_pd, hkc_pd, htr_k, _, heta, hbeta⟩ :=
    twoByTwoPosDef_stats (F := M.trajFIM 1 π₀ 0) (a := 1 / 8) (b := 1 / 16) (c := 1 / 16)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [hfim_e]; simp [L, e₀, e₁, Matrix.toLpLin_apply, EuclideanSpace.single]; norm_num)
      (by rw [hfim_e]; simp [L, e₀, e₁, Matrix.toLpLin_apply, EuclideanSpace.single]; norm_num)
      (by rw [hfim_e]; simp [L, e₀, e₁, Matrix.toLpLin_apply, EuclideanSpace.single]; norm_num)
      (by rw [hfim_e]; simp [L, e₀, e₁, Matrix.toLpLin_apply, EuclideanSpace.single]; norm_num)
  have heta' : nuisanceRatio (M.trajFIM 1 π₀ 0) {0} = 1 / 2 := by rw [heta]; norm_num
  have hbeta' : confoundingNormSq (M.trajFIM 1 π₀ 0) {0} = 1 / 2 := by rw [hbeta]; norm_num
  have hbs : betaSup {π₀} (fun π ↦ M.trajFIM 1 π 0) {0} < 1 := by
    rw [betaSup_def, Set.image_singleton, csSup_singleton, hbeta']; norm_num
  exact ⟨M, π₀, h0m, hprob, hmeas0, hreg, hpd, hk_pd, hkc_pd, heta', hbeta',
    M.qoed_quasi_optimal_trajFIM 1 h0m {π₀} {0} (Finset.singleton_nonempty 0)
      (by norm_num : (0 : ℝ) < 1 / 8) (fun _ hπ ↦ (Set.mem_singleton_iff.mp hπ) ▸ hprob)
      (fun _ hπ ↦ (Set.mem_singleton_iff.mp hπ) ▸ hmeas0)
      (fun _ hπ ↦ (Set.mem_singleton_iff.mp hπ) ▸ hreg)
      (fun _ hπ ↦ (Set.mem_singleton_iff.mp hπ) ▸ hk_pd)
      (fun _ hπ ↦ (Set.mem_singleton_iff.mp hπ) ▸ hkc_pd)
      (fun _ hπ ↦ by rw [Set.mem_singleton_iff.mp hπ, htr_k])
      ⟨Set.mem_singleton π₀, fun _ hπ ↦ by rw [Set.mem_singleton_iff.mp hπ]⟩
      ⟨Set.mem_singleton π₀, fun _ hπ ↦ by rw [Set.mem_singleton_iff.mp hπ]⟩ hbs⟩

end Papers.arxiv_2605_12084

end
