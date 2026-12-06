module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianmarco Del Sarto, Franco Flandoli, Marta
   Lenzi, "A Multiplicative-Noise Mechanism for Variability Amplification under Radiative
   Forcing in an Arctic Energy-Balance Model", arXiv:2603.01617 (v1),
   https://arxiv.org/abs/2603.01617. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LinearQuadraticGaussian.Picard
public import Papers.arxiv_2603_01617.MonotoneCovariance
import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto

/-!
# Strong Solutions and Covariance Dynamics for the Semi-Discrete Anomaly SDE

Global strong `L²` existence and pathwise uniqueness for the semi-discrete temperature anomaly SDE
`dY_t = M Y_t dt + √τ diag(D Y_t + f) L dW_t` (`Y_0 = y₀`) on `ℝ^d` via Picard iteration
(`ProbabilityTheory.linearItoSDE`), discharging all unconstructed solution binders across
Sections 2.2–2.4 of Del Sarto, Flandoli, and Lenzi (`arXiv:2603.01617v1`), together with concrete
`Nontrivial` witnesses on `MultiWienerSpace (Fin 2)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_01617

open scoped Matrix Kronecker NNReal ENNReal Topology InnerProductSpace
open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability

/-! ### 1. Global Strong `L²` Existence and Pathwise Uniqueness -/

section WellPosedness

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma timeMeasure_eq_nnvolume_restrict' (T : ℝ≥0) :
    timeMeasure T = nnvolume.restrict (Set.Ioc 0 T) := by
  rw [timeMeasure_def, ← nnvolume_def]

private lemma diff_entry_eq {d : ℕ} (τ : ℝ) (D L : Matrix (Fin d) (Fin d) ℝ)
    (f v : Fin d → ℝ) (i k : Fin d) :
    ((Matrix.of fun r j ↦ Real.sqrt τ * L r k * D r j) *ᵥ v) i +
        (WithLp.toLp 2 fun r ↦ Real.sqrt τ * f r * L r k).ofLp i =
      Real.sqrt τ * ((D *ᵥ v) i + f i) * L i k := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Canonical strong `L²` solution `Y : Fin d → ℝ≥0 → Ω → ℝ` of the semi-discrete anomaly SDE
`dY_t = M Y_t dt + √τ diag(D Y_t + f) L dW_t` with deterministic initial condition `y₀`. -/
def semiDiscreteAnomalySolution {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P) (τ : ℝ)
    (M D L : Matrix (Fin d) (Fin d) ℝ) (f y₀ : Fin d → ℝ) : Fin d → ℝ≥0 → Ω → ℝ :=
  fun i t ω ↦ (linearItoSDE ℱ W P hW.coord_isFilteredPreBrownianReal (fun _ ↦ M) 0
    (fun k _ ↦ Matrix.of fun i j ↦ Real.sqrt τ * L i k * D i j)
    (fun k _ _ ↦ WithLp.toLp 2 fun i ↦ Real.sqrt τ * f i * L i k)
    (fun _ ↦ WithLp.toLp 2 y₀) t ω).ofLp i

/-- Definitional expansion of `semiDiscreteAnomalySolution`. -/
theorem semiDiscreteAnomalySolution_def {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P) (τ : ℝ)
    (M D L : Matrix (Fin d) (Fin d) ℝ) (f y₀ : Fin d → ℝ) :
    semiDiscreteAnomalySolution hW τ M D L f y₀ = fun i t ω ↦
      (linearItoSDE ℱ W P hW.coord_isFilteredPreBrownianReal (fun _ ↦ M) 0
        (fun k _ ↦ Matrix.of fun i j ↦ Real.sqrt τ * L i k * D i j)
        (fun k _ _ ↦ WithLp.toLp 2 fun i ↦ Real.sqrt τ * f i * L i k)
        (fun _ ↦ WithLp.toLp 2 y₀) t ω).ofLp i := by
  unfold semiDiscreteAnomalySolution; rfl

/-- Pointwise evaluation of `semiDiscreteAnomalySolution`. -/
@[simp]
theorem semiDiscreteAnomalySolution_apply {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P) (τ : ℝ)
    (M D L : Matrix (Fin d) (Fin d) ℝ) (f y₀ : Fin d → ℝ) (i : Fin d) (t : ℝ≥0) (ω : Ω) :
    semiDiscreteAnomalySolution hW τ M D L f y₀ i t ω =
      (linearItoSDE ℱ W P hW.coord_isFilteredPreBrownianReal (fun _ ↦ M) 0
        (fun k _ ↦ Matrix.of fun i j ↦ Real.sqrt τ * L i k * D i j)
        (fun k _ _ ↦ WithLp.toLp 2 fun i ↦ Real.sqrt τ * f i * L i k)
        (fun _ ↦ WithLp.toLp 2 y₀) t ω).ofLp i := by
  unfold semiDiscreteAnomalySolution; rfl

section PicardBridge

variable {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ}
  (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))

include hW hc

private lemma isLinearItoSDESolution_picard (τ : ℝ) (M D L : Matrix (Fin d) (Fin d) ℝ)
    (f y₀ : Fin d → ℝ) :
    IsLinearItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal (fun _ ↦ M) 0
      (fun k _ ↦ Matrix.of fun i j ↦ Real.sqrt τ * L i k * D i j)
      (fun k _ _ ↦ WithLp.toLp 2 fun i ↦ Real.sqrt τ * f i * L i k)
      (fun _ ↦ WithLp.toLp 2 y₀)
      (linearItoSDE ℱ W P hW.coord_isFilteredPreBrownianReal (fun _ ↦ M) 0
        (fun k _ ↦ Matrix.of fun i j ↦ Real.sqrt τ * L i k * D i j)
        (fun k _ _ ↦ WithLp.toLp 2 fun i ↦ Real.sqrt τ * f i * L i k)
        (fun _ ↦ WithLp.toLp 2 y₀)) := by
  have := hW.isProbabilityMeasure
  exact isLinearItoSDESolution_linearItoSDE hW.coord_isFilteredPreBrownianReal hc measurable_const
    (fun _ i j ↦ ⟨|M i j|, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩)
    (fun _ ↦ by simpa only [Pi.zero_apply, WithLp.ofLp_zero] using
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩)
    (fun _ ↦ measurable_const)
    (fun _ k i j ↦ ⟨|Real.sqrt τ * L i k * D i j|, by rintro _ ⟨_, _, rfl⟩; simp⟩)
    (fun _ _ ↦ by simpa only [WithLp.ofLp_toLp] using
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩)
    stronglyMeasurable_const (memLp_const _)

private lemma indist_picard_of_isLinearItoSDESolution (τ : ℝ) (M D L : Matrix (Fin d) (Fin d) ℝ)
    (f y₀ : Fin d → ℝ) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsLinearItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal (fun _ ↦ M) 0
      (fun k _ ↦ Matrix.of fun i j ↦ Real.sqrt τ * L i k * D i j)
      (fun k _ _ ↦ WithLp.toLp 2 fun i ↦ Real.sqrt τ * f i * L i k)
      (fun _ ↦ WithLp.toLp 2 y₀) X) :
    X ≡ᵐ[P] linearItoSDE ℱ W P hW.coord_isFilteredPreBrownianReal (fun _ ↦ M) 0
      (fun k _ ↦ Matrix.of fun i j ↦ Real.sqrt τ * L i k * D i j)
      (fun k _ _ ↦ WithLp.toLp 2 fun i ↦ Real.sqrt τ * f i * L i k)
      (fun _ ↦ WithLp.toLp 2 y₀) := by
  have := hW.isProbabilityMeasure
  exact indist_linearItoSDE_of_isLinearItoSDESolution hW.coord_isFilteredPreBrownianReal hc
    measurable_const (fun _ i j ↦ ⟨|M i j|, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩)
    (fun _ ↦ by simpa only [Pi.zero_apply, WithLp.ofLp_zero] using
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩)
    (fun _ ↦ measurable_const)
    (fun _ k i j ↦ ⟨|Real.sqrt τ * L i k * D i j|, by rintro _ ⟨_, _, rfl⟩; simp⟩)
    (fun _ _ ↦ by simpa only [WithLp.ofLp_toLp] using
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩)
    stronglyMeasurable_const (memLp_const _) Filter.EventuallyEq.rfl hX

/-- Every coordinate of `semiDiscreteAnomalySolution` is strongly predictable for `ℱ`. -/
theorem isStronglyPredictable_semiDiscreteAnomalySolution (τ : ℝ)
    (M D L : Matrix (Fin d) (Fin d) ℝ) (f y₀ : Fin d → ℝ) (i : Fin d) :
    IsStronglyPredictable ℱ (semiDiscreteAnomalySolution hW τ M D L f y₀ i) := by
  rw [semiDiscreteAnomalySolution_def]
  exact isStronglyPredictable_euclidean_iff.mp
    (isLinearItoSDESolution_picard hW hc τ M D L f y₀).isStronglyPredictable i

/-- `semiDiscreteAnomalySolution` satisfies `IsSemiDiscreteAnomalySolution` for arbitrary `d`,
`τ`, `M`, `D`, `L`, `f`, and `y₀`. -/
theorem isSemiDiscreteAnomalySolution_semiDiscreteAnomalySolution (τ : ℝ)
    (M D L : Matrix (Fin d) (Fin d) ℝ) (f y₀ : Fin d → ℝ) :
    IsSemiDiscreteAnomalySolution hW τ M D L f y₀
      (semiDiscreteAnomalySolution hW τ M D L f y₀) := by
  have := hW.isProbabilityMeasure
  have hX := isLinearItoSDESolution_picard hW hc τ M D L f y₀
  have hY_eq := semiDiscreteAnomalySolution_def hW τ M D L f y₀
  have hdiff_eq (i k : Fin d) :
      (fun s ω ↦ ((Matrix.of fun r j ↦ Real.sqrt τ * L r k * D r j) *ᵥ
        (linearItoSDE ℱ W P hW.coord_isFilteredPreBrownianReal (fun _ ↦ M) 0
          (fun k _ ↦ Matrix.of fun i j ↦ Real.sqrt τ * L i k * D i j)
          (fun k _ _ ↦ WithLp.toLp 2 fun i ↦ Real.sqrt τ * f i * L i k)
          (fun _ ↦ WithLp.toLp 2 y₀) s ω).ofLp) i +
        (WithLp.toLp 2 fun r ↦ Real.sqrt τ * f r * L r k).ofLp i) =
      fun t ω ↦ Real.sqrt τ * ((D *ᵥ fun j ↦
        semiDiscreteAnomalySolution hW τ M D L f y₀ j t ω) i + f i) * L i k :=
    funext fun _ ↦ funext fun _ ↦ diff_entry_eq τ D L f _ i k
  rw [isSemiDiscreteAnomalySolution_iff]
  refine ⟨fun i ↦ (isStronglyPredictable_semiDiscreteAnomalySolution hW hc τ M D L f y₀
      i).stronglyAdapted,
    by simpa only [semiDiscreteAnomalySolution_apply] using
      ae_continuous_euclidean_iff.mp hX.ae_continuous,
    ?_, fun i k ↦ hdiff_eq i k ▸ (hX i).brownianIntegrable_diff k, fun i t ↦ ?_⟩
  · intro i
    simpa only [semiDiscreteAnomalySolution_apply] using
      brownianIntegrable_mulVec_coord measurable_const
        (fun _ i j ↦ ⟨|M i j|, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩)
        (hX.brownianIntegrable_coord hc) i
  · have hae := (hX i).ae_eq t
    simp only [hdiff_eq, hY_eq, ← timeMeasure_eq_nnvolume_restrict',
      WithLp.ofLp_zero, Pi.zero_apply, add_zero] at hae
    rw [hY_eq]; exact hae

/-- Global strong `L²` existence of a solution to the semi-discrete anomaly SDE. -/
theorem exists_isSemiDiscreteAnomalySolution (τ : ℝ) (M D L : Matrix (Fin d) (Fin d) ℝ)
    (f y₀ : Fin d → ℝ) :
    ∃ Y : Fin d → ℝ≥0 → Ω → ℝ, IsSemiDiscreteAnomalySolution hW τ M D L f y₀ Y :=
  ⟨semiDiscreteAnomalySolution hW τ M D L f y₀,
    isSemiDiscreteAnomalySolution_semiDiscreteAnomalySolution hW hc τ M D L f y₀⟩

private lemma memLp_of_isSemiDiscreteAnomalySolution {τ : ℝ} {M D L : Matrix (Fin d) (Fin d) ℝ}
    {f y₀ : Fin d → ℝ} {Y : Fin d → ℝ≥0 → Ω → ℝ}
    (hsol : IsSemiDiscreteAnomalySolution hW τ M D L f y₀ Y) (i : Fin d) (t : ℝ≥0) :
    MemLp (Y i t) 2 P := by
  have := hW.isProbabilityMeasure
  obtain ⟨_, _, hbiM, hbiD, hae⟩ := isSemiDiscreteAnomalySolution_iff.mp hsol
  by_cases hd : 0 < d
  · let k₀ : Fin d := ⟨0, hd⟩
    have hproc := (hW.coord_isFilteredPreBrownianReal k₀).isBrownianItoProcess_itoProcess (hc k₀)
      stronglyMeasurable_const (memLp_const (y₀ i)) (hbiM i)
      ((brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩)
    have hind : (hW.coord_isFilteredPreBrownianReal k₀).itoProcess (fun _ ↦ y₀ i)
        (fun t ω ↦ (M *ᵥ fun j ↦ Y j t ω) i) 0 ≡ᵐ[P]
        fun t ω ↦ y₀ i + ∫ s, (M *ᵥ fun j ↦ Y j s ω) i ∂(timeMeasure t) := by
      filter_upwards [(hW.coord_isFilteredPreBrownianReal k₀).itoIntegral_zero_indist (hc k₀)]
        with ω h0 s
      simp [IsFilteredPreBrownianReal.itoProcess_apply, show _ = (0 : ℝ) from h0 s]
    exact (((hproc.memLp (hc k₀) t).ae_eq (hind.ae_eq_eval t)).add
      (memLp_finsetSum Finset.univ fun k (_ : k ∈ Finset.univ) ↦
        (hW.coord_isFilteredPreBrownianReal k).memLp_itoIntegral (hc k) (hbiD i k) t)).ae_eq
      (hae i t).symm
  · exact Fin.elim0 (Nat.eq_zero_of_not_pos hd ▸ i)

private lemma exists_linearItoSDESolution_of_isSemiDiscreteAnomalySolution {τ : ℝ}
    {M D L : Matrix (Fin d) (Fin d) ℝ} {f y₀ : Fin d → ℝ} {Y : Fin d → ℝ≥0 → Ω → ℝ}
    (hsol : IsSemiDiscreteAnomalySolution hW τ M D L f y₀ Y) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      (∀ i : Fin d, (fun t ω ↦ (X t ω).ofLp i) ≡ᵐ[P] Y i) ∧
      IsLinearItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal (fun _ ↦ M) 0
        (fun k _ ↦ Matrix.of fun i j ↦ Real.sqrt τ * L i k * D i j)
        (fun k _ _ ↦ WithLp.toLp 2 fun i ↦ Real.sqrt τ * f i * L i k)
        (fun _ ↦ WithLp.toLp 2 y₀) X := by
  have := hW.isProbabilityMeasure
  obtain ⟨had, hcont, hbiM, hbiD, hae⟩ := isSemiDiscreteAnomalySolution_iff.mp hsol
  choose Ytilde hY_pred hY_ind using fun i : Fin d ↦
    (had i).exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      ((hcont i).mono fun _ h ↦ h.isLeftContinuous)
  let B : Fin d → ℝ≥0 → Matrix (Fin d) (Fin d) ℝ :=
    fun k _ ↦ Matrix.of fun i j ↦ Real.sqrt τ * L i k * D i j
  let b : Fin d → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k _ _ ↦ WithLp.toLp 2 fun i ↦ Real.sqrt τ * f i * L i k
  refine ⟨fun t ω ↦ WithLp.toLp 2 fun i ↦ Ytilde i t ω, hY_ind, fun i ↦ ?_⟩
  rw [isMultiItoProcess_iff]
  have hpred_M : IsStronglyPredictable ℱ (fun s ω ↦ (M *ᵥ fun j ↦ Ytilde j s ω) i + 0) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    change StronglyMeasurable (Function.uncurry fun s ω ↦ (M *ᵥ fun j ↦ Ytilde j s ω) i + 0)
    rw [show Function.uncurry (fun s ω ↦ (M *ᵥ fun j ↦ Ytilde j s ω) i + 0) =
        fun p : ℝ≥0 × Ω ↦ ∑ j : Fin d, M i j * Ytilde j p.1 p.2 from by
      ext ⟨s, ω⟩; simp [Matrix.mulVec, dotProduct]]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hY_pred j).const_mul (M i j)
  have hbi_M : BrownianIntegrable ℱ P (fun s ω ↦ (M *ᵥ fun j ↦ Ytilde j s ω) i + 0) := by
    refine (hbiM i).congr hpred_M fun T ↦ ?_
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr hY_ind)] with ⟨s, ω⟩ hω
    simp [show (fun j ↦ Y j s ω) = fun j ↦ Ytilde j s ω from funext fun j ↦ (hω j s).symm]
  have hpred_D (k : Fin d) : IsStronglyPredictable ℱ
      (fun s ω ↦ (B k s *ᵥ fun j ↦ Ytilde j s ω) i + (b k s ω).ofLp i) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    change StronglyMeasurable
      (Function.uncurry fun s ω ↦ (B k s *ᵥ fun j ↦ Ytilde j s ω) i + (b k s ω).ofLp i)
    rw [show Function.uncurry (fun s ω ↦ (B k s *ᵥ fun j ↦ Ytilde j s ω) i + (b k s ω).ofLp i) =
        fun p : ℝ≥0 × Ω ↦ Real.sqrt τ * ((∑ j : Fin d, D i j * Ytilde j p.1 p.2) + f i) * L i k
        from by
      ext ⟨s, ω⟩
      simpa [B, b, Matrix.mulVec,
        dotProduct] using diff_entry_eq τ D L f (fun j ↦ Ytilde j s ω) i k]
    exact (((Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (hY_pred j).const_mul (D i j)).add stronglyMeasurable_const).const_mul _).mul_const _
  have hdiff_ae (k : Fin d) (T : ℝ≥0) :
      Function.uncurry (fun s ω ↦ Real.sqrt τ * ((D *ᵥ fun j ↦ Y j s ω) i + f i) * L i k)
        =ᵐ[(timeMeasure T).prod P]
      Function.uncurry (fun s ω ↦ (B k s *ᵥ fun j ↦ Ytilde j s ω) i + (b k s ω).ofLp i) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr hY_ind)] with ⟨s, ω⟩ hω
    simp only [Function.uncurry_apply_pair, B, b]
    rw [← diff_entry_eq,
      show (fun j ↦ Y j s ω) = fun j ↦ Ytilde j s ω from funext fun j ↦ (hω j s).symm]
  have hbi_D (k : Fin d) : BrownianIntegrable ℱ P
      (fun s ω ↦ (B k s *ᵥ fun j ↦ Ytilde j s ω) i + (b k s ω).ofLp i) :=
    (hbiD i k).congr (hpred_D k) fun T ↦ by
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]; exact hdiff_ae k T
  refine ⟨stronglyMeasurable_const, memLp_const _, hY_pred i,
    by filter_upwards [hY_ind i, hcont i] with ω hi hcY; exact hcY.congr fun t ↦ (hi t).symm,
    fun t ↦ (memLp_of_isSemiDiscreteAnomalySolution hW hc hsol i t).ae_eq
      ((hY_ind i).ae_eq_eval t).symm, hbi_M, hbi_D, fun t ↦ ?_⟩
  have hito_eq (k : Fin d) := ((hW.coord_isFilteredPreBrownianReal k).itoIntegral_congr_indist
    (hc k) (hbiD i k) (hpred_D k) (hdiff_ae k)).ae_eq_eval t
  filter_upwards [(hY_ind i).ae_eq_eval t, hae i t,
    ae_all_iff.mpr hY_ind, ae_all_iff.mpr hito_eq] with ω hyi hsol_t hall hito
  have hdr : ∫ s, (M *ᵥ fun j ↦ Y j s ω) i ∂(timeMeasure t) =
      ∫ s in Set.Ioc 0 t, ((M *ᵥ fun j ↦ Ytilde j s ω) i +
        ((0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) s ω).ofLp i) ∂nnvolume := by
    rw [← timeMeasure_eq_nnvolume_restrict']
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    simp [show (fun j ↦ Y j s ω) = fun j ↦ Ytilde j s ω from funext fun j ↦ (hall j s).symm]
  rw [hyi, hsol_t, hdr, Finset.sum_congr rfl fun k _ ↦ hito k]

/-- **Pathwise uniqueness up to indistinguishability** for `IsSemiDiscreteAnomalySolution`: any two
strong `L²` solutions with the same parameters and initial condition are coordinatewise
`P`-indistinguishable. -/
theorem isSemiDiscreteAnomalySolution_indist {τ : ℝ} {M D L : Matrix (Fin d) (Fin d) ℝ}
    {f y₀ : Fin d → ℝ} {Y₁ Y₂ : Fin d → ℝ≥0 → Ω → ℝ}
    (h₁ : IsSemiDiscreteAnomalySolution hW τ M D L f y₀ Y₁)
    (h₂ : IsSemiDiscreteAnomalySolution hW τ M D L f y₀ Y₂) :
    ∀ i : Fin d, Y₁ i ≡ᵐ[P] Y₂ i := by
  obtain ⟨_, hX₁_eq, hX₁_sol⟩ :=
    exists_linearItoSDESolution_of_isSemiDiscreteAnomalySolution hW hc h₁
  obtain ⟨_, hX₂_eq, hX₂_sol⟩ :=
    exists_linearItoSDESolution_of_isSemiDiscreteAnomalySolution hW hc h₂
  have h1 := indist_picard_of_isLinearItoSDESolution hW hc τ M D L f y₀ hX₁_sol
  have h2 := indist_picard_of_isLinearItoSDESolution hW hc τ M D L f y₀ hX₂_sol
  intro i
  filter_upwards [hX₁_eq i, h1, h2, hX₂_eq i] with ω hω1 h1' h2' hω2 t
  exact (hω1 t).symm.trans ((congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i)
    (h1' t)).trans ((congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i)
    (h2' t)).symm.trans (hω2 t)))

/-- Every solution of `IsSemiDiscreteAnomalySolution` is coordinatewise indistinguishable from
`semiDiscreteAnomalySolution`. -/
theorem indist_semiDiscreteAnomalySolution {τ : ℝ} {M D L : Matrix (Fin d) (Fin d) ℝ}
    {f y₀ : Fin d → ℝ} {Y : Fin d → ℝ≥0 → Ω → ℝ}
    (hY : IsSemiDiscreteAnomalySolution hW τ M D L f y₀ Y) :
    ∀ i : Fin d, Y i ≡ᵐ[P] semiDiscreteAnomalySolution hW τ M D L f y₀ i :=
  isSemiDiscreteAnomalySolution_indist hW hc hY
    (isSemiDiscreteAnomalySolution_semiDiscreteAnomalySolution hW hc τ M D L f y₀)

/-- **Global strong existence and pathwise uniqueness** for the semi-discrete anomaly SDE on
`ℝ^d`. -/
theorem existsUnique_isSemiDiscreteAnomalySolution (τ : ℝ) (M D L : Matrix (Fin d) (Fin d) ℝ)
    (f y₀ : Fin d → ℝ) :
    ∃ Y : Fin d → ℝ≥0 → Ω → ℝ, IsSemiDiscreteAnomalySolution hW τ M D L f y₀ Y ∧
      ∀ Y' : Fin d → ℝ≥0 → Ω → ℝ, IsSemiDiscreteAnomalySolution hW τ M D L f y₀ Y' →
        ∀ i : Fin d, Y' i ≡ᵐ[P] Y i :=
  ⟨semiDiscreteAnomalySolution hW τ M D L f y₀,
    isSemiDiscreteAnomalySolution_semiDiscreteAnomalySolution hW hc τ M D L f y₀,
    fun _ hY' ↦ indist_semiDiscreteAnomalySolution hW hc hY'⟩

end PicardBridge

end WellPosedness

/-! ### 2. Discharging Solution Binders across Sections 2–4 -/

section DischargedResults

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

section GeneralDimension

variable {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ}
  (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))

include hW hc

/-- Every coordinate marginal `semiDiscreteAnomalySolution ... i t` belongs to `L²(P)`. -/
theorem memLp_semiDiscreteAnomalySolution (τ : ℝ) (M D L : Matrix (Fin d) (Fin d) ℝ)
    (f y₀ : Fin d → ℝ) (i : Fin d) (t : ℝ≥0) :
    MemLp (semiDiscreteAnomalySolution hW τ M D L f y₀ i t) 2 P :=
  memLp_of_isSemiDiscreteAnomalySolution hW hc
    (isSemiDiscreteAnomalySolution_semiDiscreteAnomalySolution hW hc τ M D L f y₀) i t

/-- When `y₀ = 0`, `semiDiscreteAnomalySolution` has identically zero mean `𝔼[Y_t] = 0`. -/
theorem integral_semiDiscreteAnomalySolution_eq_zero (τ : ℝ) (M D L : Matrix (Fin d) (Fin d) ℝ)
    (f : Fin d → ℝ) {y₀ : Fin d → ℝ} (hy₀ : y₀ = 0) (i : Fin d) (t : ℝ≥0) :
    ∫ ω, semiDiscreteAnomalySolution hW τ M D L f y₀ i t ω ∂P = 0 := by
  subst hy₀
  exact integral_eq_zero_of_isSemiDiscreteAnomalySolution hW hc
    (isSemiDiscreteAnomalySolution_semiDiscreteAnomalySolution hW hc τ M D L f 0) i t

/-- **Section 2.2 spatial-variance tail bound** for `Y = semiDiscreteAnomalySolution ... 0`:
`P(max_i |Y_i(t)| ≥ ϑ) ≤ Var_sp(Γ_t) / ϑ²` for any `ϑ > 0`. -/
theorem prob_sup_abs_ge_le_spatialVariance_solution (τ : ℝ) (M D L : Matrix (Fin d) (Fin d) ℝ)
    (f : Fin d → ℝ) (t : ℝ≥0) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    let Y := semiDiscreteAnomalySolution hW τ M D L f 0
    P.real {ω | ∃ i : Fin d, ϑ ≤ |Y i t ω|} ≤
      spatialVariance (covarianceMatrix P Y t) / ϑ ^ 2 := by
  have := hW.isProbabilityMeasure
  let Y := semiDiscreteAnomalySolution hW τ M D L f 0
  refine prob_sup_abs_ge_le_spatialVariance_div_of_diag_eq
    (fun i ↦ memLp_semiDiscreteAnomalySolution hW hc τ M D L f 0 i t) (fun i ↦ ?_) hϑ
  rw [covarianceMatrix_apply,
    integral_semiDiscreteAnomalySolution_eq_zero hW hc τ M D L f rfl i t]
  simp only [sub_zero, sq]

/-- **Matrix covariance ODE on `[0, ∞)` (Lemma 2.4)** for
`Y = semiDiscreteAnomalySolution hW τ M D L f 0`. -/
theorem hasDerivWithinAt_covarianceMatrix_solution {τ : ℝ} (hτ : 0 ≤ τ)
    (M D L : Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let Y := semiDiscreteAnomalySolution hW τ M D L f 0
    HasDerivWithinAt (fun s : ℝ ↦ covarianceMatrix P Y s.toNNReal)
      (M * covarianceMatrix P Y t.toNNReal + covarianceMatrix P Y t.toNNReal * Mᵀ +
        τ • ∑ k : Fin d, Matrix.diagonal (fun i ↦ L i k) *
          (D * covarianceMatrix P Y t.toNNReal * Dᵀ + Matrix.vecMulVec f f) *
          Matrix.diagonal (fun i ↦ L i k)) (Set.Ici 0) t :=
  hasDerivWithinAt_covarianceMatrix hW hc hτ
    (isSemiDiscreteAnomalySolution_semiDiscreteAnomalySolution hW hc τ M D L f 0) ht

/-- **Matrix covariance ODE on `(0, ∞)` (Lemma 2.4)** for
`Y = semiDiscreteAnomalySolution hW τ M D L f 0`. -/
theorem hasDerivAt_covarianceMatrix_solution {τ : ℝ} (hτ : 0 ≤ τ)
    (M D L : Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ) {t : ℝ} (ht : 0 < t) :
    let Y := semiDiscreteAnomalySolution hW τ M D L f 0
    HasDerivAt (fun s : ℝ ↦ covarianceMatrix P Y s.toNNReal)
      (M * covarianceMatrix P Y t.toNNReal + covarianceMatrix P Y t.toNNReal * Mᵀ +
        τ • ∑ k : Fin d, Matrix.diagonal (fun i ↦ L i k) *
          (D * covarianceMatrix P Y t.toNNReal * Dᵀ + Matrix.vecMulVec f f) *
          Matrix.diagonal (fun i ↦ L i k)) t :=
  hasDerivAt_covarianceMatrix hW hc hτ
    (isSemiDiscreteAnomalySolution_semiDiscreteAnomalySolution hW hc τ M D L f 0) ht

/-- **Vectorised Lyapunov ODE on `[0, ∞)` (Lemma 2.5, `\label{lemma: vectorisation problem in
Rd}`)** for
`Y = semiDiscreteAnomalySolution hW τ M D L f 0`. -/
theorem hasDerivWithinAt_vec_covarianceMatrix_solution {τ : ℝ} (hτ : 0 ≤ τ)
    (M D L : Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let Y := semiDiscreteAnomalySolution hW τ M D L f 0
    HasDerivWithinAt (fun s : ℝ ↦ (covarianceMatrix P Y s.toNNReal).vec)
      (lyapunovOperator τ M D (L * Lᵀ) *ᵥ (covarianceMatrix P Y t.toNNReal).vec +
        lyapunovForcing τ (L * Lᵀ) f) (Set.Ici 0) t :=
  hasDerivWithinAt_vec_covarianceMatrix hW hc hτ
    (isSemiDiscreteAnomalySolution_semiDiscreteAnomalySolution hW hc τ M D L f 0) ht

/-- **Vectorised Lyapunov ODE on `(0, ∞)` (Lemma 2.5, `\label{lemma: vectorisation problem in
Rd}`)** for
`Y = semiDiscreteAnomalySolution hW τ M D L f 0`. -/
theorem hasDerivAt_vec_covarianceMatrix_solution {τ : ℝ} (hτ : 0 ≤ τ)
    (M D L : Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ) {t : ℝ} (ht : 0 < t) :
    let Y := semiDiscreteAnomalySolution hW τ M D L f 0
    HasDerivAt (fun s : ℝ ↦ (covarianceMatrix P Y s.toNNReal).vec)
      (lyapunovOperator τ M D (L * Lᵀ) *ᵥ (covarianceMatrix P Y t.toNNReal).vec +
        lyapunovForcing τ (L * Lᵀ) f) t :=
  hasDerivAt_vec_covarianceMatrix hW hc hτ
    (isSemiDiscreteAnomalySolution_semiDiscreteAnomalySolution hW hc τ M D L f 0) ht

/-- **Asymptotic covariance convergence** for `Y = semiDiscreteAnomalySolution hW τ M D L f 0`. -/
theorem tendsto_covarianceMatrix_solution {τ : ℝ} (hτ : 0 ≤ τ) {M D : Matrix (Fin d) (Fin d) ℝ}
    (L : Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ)
    (hK : (-lyapunovOperator τ M D (L * Lᵀ)).PosDef) :
    let Y := semiDiscreteAnomalySolution hW τ M D L f 0
    Tendsto (fun t : ℝ ↦ covarianceMatrix P Y t.toNNReal) atTop
      (nhds (stationaryCovariance τ M D (L * Lᵀ) f)) := by
  obtain ⟨Γ_inf, hvec, ht⟩ := tendsto_covarianceMatrix hW hc hτ
    (isSemiDiscreteAnomalySolution_semiDiscreteAnomalySolution hW hc τ M D L f 0) hK
  exact (show Γ_inf = stationaryCovariance τ M D (L * Lᵀ) f from
    Matrix.ext fun i j ↦ congrFun hvec (j, i)) ▸ ht

/-- **Corollary 2.6 (`\label{cor: non negative  minus inverse K}`)** for
`Y = semiDiscreteAnomalySolution hW τ M (diagonal d_vec) L f 0`. -/
theorem stationaryCovariance_tendsto_and_nonneg_solution {τ : ℝ} (hτ : 0 ≤ τ)
    {M : Matrix (Fin d) (Fin d) ℝ} (L : Matrix (Fin d) (Fin d) ℝ) (d_vec : Fin d → ℝ)
    (hMZ : (-M).IsZMatrix) (hK : (-lyapunovOperator τ M (Matrix.diagonal d_vec) (L * Lᵀ)).PosDef)
    (f : Fin d → ℝ) :
    let Y := semiDiscreteAnomalySolution hW τ M (Matrix.diagonal d_vec) L f 0
    Tendsto (fun t : ℝ ↦ covarianceMatrix P Y t.toNNReal) atTop
        (nhds (stationaryCovariance τ M (Matrix.diagonal d_vec) (L * Lᵀ) f)) ∧
      (-lyapunovOperator τ M (Matrix.diagonal d_vec) (L * Lᵀ)).IsNonsingularMMatrix ∧
      (-lyapunovOperator τ M (Matrix.diagonal d_vec) (L * Lᵀ))⁻¹.IsEntrywiseNonneg :=
  stationaryCovariance_tendsto_and_nonneg hW hc hτ d_vec hMZ hK
    (isSemiDiscreteAnomalySolution_semiDiscreteAnomalySolution hW hc τ M (Matrix.diagonal d_vec)
      L f 0)

/-- Convergence of the spatial variance `Var_sp(Γ_t) → Var_sp(Γ_∞)` as `t → +∞` for the
constructed semi-discrete anomaly solution. -/
theorem tendsto_spatialVariance_covarianceMatrix_solution {τ : ℝ} (hτ : 0 ≤ τ)
    {M D : Matrix (Fin d) (Fin d) ℝ} (L : Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ)
    (hK : (-lyapunovOperator τ M D (L * Lᵀ)).PosDef) :
    let Y := semiDiscreteAnomalySolution hW τ M D L f 0
    Tendsto (fun t : ℝ ↦ spatialVariance (covarianceMatrix P Y t.toNNReal)) atTop
      (nhds (spatialVariance (stationaryCovariance τ M D (L * Lᵀ) f))) := by
  have hcont : Continuous (spatialVariance (d := d)) := by
    rw [show (spatialVariance (d := d)) = fun Γ ↦ ∑ i : Fin d, Γ i i from
      funext spatialVariance_eq_sum_diag]
    exact continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).comp (continuous_apply i)
  exact (hcont.tendsto _).comp (tendsto_covarianceMatrix_solution hW hc hτ L f hK)

end GeneralDimension

/-- Semi-discrete anomaly SDE solution sampled at an equilibrium temperature profile `Tstar`
on the rectangular interior grid `rectGridPoint Lx Ly Nx Ny`. -/
def equilibriumAnomalySolution {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {Lx Ly : ℝ} {Nx Ny : ℕ} {W : Fin ((Nx - 1) * (Ny - 1)) → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (τ : ℝ) (Q : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r₁ βmin βmax Tl Tu : ℝ)
    (L : Matrix (Fin ((Nx - 1) * (Ny - 1))) (Fin ((Nx - 1) * (Ny - 1))) ℝ)
    (Tstar : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Fin ((Nx - 1) * (Ny - 1)) → ℝ≥0 → Ω → ℝ :=
  semiDiscreteAnomalySolution hW τ
    (semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu Tstar)
    (Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu Tstar))
    L (sampledNoiseConst Lx Ly Nx Ny βmin βmax Tl Tu Tstar) 0

/-- Definitional expansion of `equilibriumAnomalySolution`. -/
theorem equilibriumAnomalySolution_def {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {Lx Ly : ℝ} {Nx Ny : ℕ} {W : Fin ((Nx - 1) * (Ny - 1)) → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (τ : ℝ) (Q : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r₁ βmin βmax Tl Tu : ℝ)
    (L : Matrix (Fin ((Nx - 1) * (Ny - 1))) (Fin ((Nx - 1) * (Ny - 1))) ℝ)
    (Tstar : EuclideanSpace ℝ (Fin 2) → ℝ) :
    equilibriumAnomalySolution (Lx := Lx) (Ly := Ly) hW τ Q r₁ βmin βmax Tl Tu L Tstar =
      semiDiscreteAnomalySolution hW τ
        (semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu Tstar)
        (Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu Tstar))
        L (sampledNoiseConst Lx Ly Nx Ny βmin βmax Tl Tu Tstar) 0 := by
  unfold equilibriumAnomalySolution; rfl

/-- Stationary covariance matrix sampled at an equilibrium temperature profile `Tstar`
on the rectangular interior grid `rectGridPoint Lx Ly Nx Ny`. -/
def equilibriumStationaryCovariance (Lx Ly : ℝ) (Nx Ny : ℕ) (τ : ℝ)
    (Q : EuclideanSpace ℝ (Fin 2) → ℝ) (r₁ βmin βmax Tl Tu : ℝ)
    (C : Matrix (Fin ((Nx - 1) * (Ny - 1))) (Fin ((Nx - 1) * (Ny - 1))) ℝ)
    (Tstar : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Matrix (Fin ((Nx - 1) * (Ny - 1))) (Fin ((Nx - 1) * (Ny - 1))) ℝ :=
  stationaryCovariance τ
    (semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu Tstar)
    (Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu Tstar))
    C (sampledNoiseConst Lx Ly Nx Ny βmin βmax Tl Tu Tstar)

/-- Definitional expansion of `equilibriumStationaryCovariance`. -/
theorem equilibriumStationaryCovariance_def (Lx Ly : ℝ) (Nx Ny : ℕ) (τ : ℝ)
    (Q : EuclideanSpace ℝ (Fin 2) → ℝ) (r₁ βmin βmax Tl Tu : ℝ)
    (C : Matrix (Fin ((Nx - 1) * (Ny - 1))) (Fin ((Nx - 1) * (Ny - 1))) ℝ)
    (Tstar : EuclideanSpace ℝ (Fin 2) → ℝ) :
    equilibriumStationaryCovariance Lx Ly Nx Ny τ Q r₁ βmin βmax Tl Tu C Tstar =
      stationaryCovariance τ
        (semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu Tstar)
        (Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu Tstar))
        C (sampledNoiseConst Lx Ly Nx Ny βmin βmax Tl Tu Tstar) := by
  unfold equilibriumStationaryCovariance; rfl

section EquilibriumSolutions

variable {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_open : IsOpen D)
  (hD_compact : IsCompact (closure D)) {Q θ : EuclideanSpace ℝ (Fin 2) → ℝ}
  {τ r₀ r₁ βmin βmax Tl Tu Lx Ly : ℝ} {Nx Ny : ℕ} (hτ : 0 < τ) (hβ₀ : 0 < βmin)
  (hβ : βmin < βmax) (hT : Tl < Tu) (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny)
  (hgrid : ∀ ij : Fin (Nx - 1) × Fin (Ny - 1), rectGridPoint Lx Ly Nx Ny ij ∈ D)
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin ((Nx - 1) * (Ny - 1)) → ℝ≥0 → Ω → ℝ}
  (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
  {Tstar : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}

include hD_open hD_compact hτ hβ₀ hβ hT hLx hLy hNx hNy hgrid hW hc

section Pointwise

variable {u : EuclideanSpace ℝ (Fin 2) → ℝ} {lam : ℝ}
  (hpde_ev : ∀ᶠ lam' in nhds lam, ∀ x ∈ D, euclideanLaplacian (Tstar lam') x +
    Q x * coAlbedo βmin βmax Tl Tu (Tstar lam' x) + lam' -
    emittedRadiation r₀ r₁ (Tstar lam' x) = 0)
  (hbdry_ev : ∀ᶠ lam' in nhds lam, ∀ ξ ∈ frontier D, Tstar lam' ξ = θ ξ)
  (hmem : ∀ x ∈ D, Tstar lam x ∈ Set.Ioo Tl Tu)
  (hT_deriv : ∀ x ∈ closure D, HasDerivAt (fun lam' ↦ Tstar lam' x) (u x) lam)
  (hlap_deriv : ∀ x ∈ D, HasDerivAt (fun lam' ↦ euclideanLaplacian (Tstar lam') x)
    (euclideanLaplacian u x) lam)
  (hu_cont : ContinuousOn u (closure D)) (hu_smooth : ∀ x ∈ D, ContDiffAt ℝ 2 u x)
  (hcoerc : ∀ x ∈ D, 0 ≤ r₁ - Q x * coAlbedoSlope βmin βmax Tl Tu)
  {L : Matrix (Fin ((Nx - 1) * (Ny - 1))) (Fin ((Nx - 1) * (Ny - 1))) ℝ}
  (hC_nn : (L * Lᵀ).IsEntrywiseNonneg) (hC_ne : L * Lᵀ ≠ 0)
  (hK : (-lyapunovOperator τ
    (semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu (Tstar lam))
    (Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam)))
    (L * Lᵀ)).PosDef)

include hpde_ev hbdry_ev hmem hT_deriv hlap_deriv hu_cont hu_smooth hcoerc hC_nn hC_ne hK

/-- **Proposition 2.7 (`\label{prop:monotone-covariance}`)** coupled to the constructed SDE solution
family `Y^λ' = equilibriumAnomalySolution hW τ Q r₁ βmin βmax Tl Tu L (Tstar λ')`. -/
theorem hasDerivAt_stationaryCovariance_of_equilibrium_solution :
    let d := (Nx - 1) * (Ny - 1)
    let K := fun lam' ↦ lyapunovOperator τ
      (semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu (Tstar lam'))
      (Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam'))) (L * Lᵀ)
    let Y := fun lam' ↦
      equilibriumAnomalySolution (Lx := Lx) (Ly := Ly) hW τ Q r₁ βmin βmax Tl Tu L (Tstar lam')
    let Γ_inf := fun lam' ↦
      equilibriumStationaryCovariance Lx Ly Nx Ny τ Q r₁ βmin βmax Tl Tu (L * Lᵀ) (Tstar lam')
    let s := coAlbedoSlope βmin βmax Tl Tu
    let f_lam := sampledNoiseConst Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam)
    let df : Fin d → ℝ := fun m ↦ s * u (rectGridPoint Lx Ly Nx Ny ((rectGridEquiv Nx Ny).symm m))
    let dF : Fin d × Fin d → ℝ := fun kl ↦
      τ * ((L * Lᵀ) kl.2 kl.1 * (df kl.2 * f_lam kl.1 + f_lam kl.2 * df kl.1))
    (∀ᶠ lam' in nhds lam, K lam' = K lam) ∧
      (∀ᶠ lam' in nhds lam,
        Tendsto (fun t : ℝ ↦ covarianceMatrix P (Y lam') t.toNNReal) atTop (nhds (Γ_inf lam'))) ∧
      (∀ i j : Fin d, HasDerivAt (fun lam' ↦ Γ_inf lam' i j) (((-K lam)⁻¹ *ᵥ dF) (j, i)) lam) ∧
      (∀ i j : Fin d, 0 < ((-K lam)⁻¹ *ᵥ dF) (j, i)) := by
  dsimp only
  simp_rw [equilibriumAnomalySolution_def, equilibriumStationaryCovariance_def]
  obtain ⟨hK_const, hderiv, hpos⟩ :=
    hasDerivAt_stationaryCovariance_of_equilibrium hD_open hD_compact
    hτ hβ₀ hβ hT hLx hLy hNx hNy hgrid hpde_ev hbdry_ev hmem hT_deriv hlap_deriv hu_cont hu_smooth
    hcoerc hC_nn hC_ne hK
  refine ⟨hK_const, ?_, hderiv, hpos⟩
  filter_upwards [hK_const] with lam' hK'
  exact tendsto_covarianceMatrix_solution hW hc hτ.le L _ (by rw [hK']; exact hK)

/-- **Proposition 2.7 (`\label{prop:monotone-covariance}`)** with SDE solution family:
`Γ_t^λ' → Γ_∞^λ'` near `λ` and `∂_λ (Γ_∞^λ)_{ij} > 0` for all `i, j`. -/
theorem deriv_stationaryCovariance_pos_of_equilibrium_solution :
    let Y := fun lam' ↦
      equilibriumAnomalySolution (Lx := Lx) (Ly := Ly) hW τ Q r₁ βmin βmax Tl Tu L (Tstar lam')
    let Γ_inf := fun lam' ↦
      equilibriumStationaryCovariance Lx Ly Nx Ny τ Q r₁ βmin βmax Tl Tu (L * Lᵀ) (Tstar lam')
    (∀ᶠ lam' in nhds lam,
      Tendsto (fun t : ℝ ↦ covarianceMatrix P (Y lam') t.toNNReal) atTop (nhds (Γ_inf lam'))) ∧
      ∀ i j : Fin ((Nx - 1) * (Ny - 1)), 0 < deriv (fun lam' ↦ Γ_inf lam' i j) lam := by
  obtain ⟨_, htend, hderiv, hpos⟩ := hasDerivAt_stationaryCovariance_of_equilibrium_solution
    hD_open hD_compact hτ hβ₀ hβ hT hLx hLy hNx hNy hgrid hW hc
    hpde_ev hbdry_ev hmem hT_deriv hlap_deriv hu_cont hu_smooth hcoerc hC_nn hC_ne hK
  exact ⟨htend, fun i j ↦ (hderiv i j).deriv ▸ hpos i j⟩

/-- **Corollary 2.8** with SDE solution family:
`Var_sp(Γ_t^λ') → Var_sp(Γ_∞^λ')` near `λ` and `∂_λ Var_sp(Γ_∞^λ) > 0`. -/
theorem deriv_spatialVariance_stationaryCovariance_pos_solution :
    let Y := fun lam' ↦
      equilibriumAnomalySolution (Lx := Lx) (Ly := Ly) hW τ Q r₁ βmin βmax Tl Tu L (Tstar lam')
    let Γ_inf := fun lam' ↦
      equilibriumStationaryCovariance Lx Ly Nx Ny τ Q r₁ βmin βmax Tl Tu (L * Lᵀ) (Tstar lam')
    (∀ᶠ lam' in nhds lam,
      Tendsto (fun t : ℝ ↦ spatialVariance (covarianceMatrix P (Y lam') t.toNNReal))
        atTop (nhds (spatialVariance (Γ_inf lam')))) ∧
      0 < deriv (fun lam' ↦ spatialVariance (Γ_inf lam')) lam := by
  obtain ⟨hK_const, _, _, _⟩ := hasDerivAt_stationaryCovariance_of_equilibrium_solution
    hD_open hD_compact hτ hβ₀ hβ hT hLx hLy hNx hNy hgrid hW hc
    hpde_ev hbdry_ev hmem hT_deriv hlap_deriv hu_cont hu_smooth hcoerc hC_nn hC_ne hK
  dsimp only
  simp_rw [equilibriumAnomalySolution_def, equilibriumStationaryCovariance_def]
  refine ⟨?_, deriv_spatialVariance_stationaryCovariance_pos_of_equilibrium hD_open hD_compact
    hτ hβ₀ hβ hT hLx hLy hNx hNy hgrid hpde_ev hbdry_ev hmem hT_deriv hlap_deriv
    hu_cont hu_smooth hcoerc hC_nn hC_ne hK⟩
  filter_upwards [hK_const] with lam' hK'
  exact tendsto_spatialVariance_covarianceMatrix_solution hW hc hτ.le L _ (by rw [hK']; exact hK)

end Pointwise

/-- **Corollary 2.8 (interval strict monotonicity)** with
SDE solution family on `[λ₁, λ₂]`. -/
theorem strictMonoOn_spatialVariance_stationaryCovariance_solution
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : Matrix (Fin ((Nx - 1) * (Ny - 1))) (Fin ((Nx - 1) * (Ny - 1))) ℝ}
    (hC_nn : (L * Lᵀ).IsEntrywiseNonneg) (hC_ne : L * Lᵀ ≠ 0) {lam₁ lam₂ : ℝ}
    (hreg : ∀ lam ∈ Set.Icc lam₁ lam₂,
      (∀ᶠ lam' in nhds lam, ∀ x ∈ D, euclideanLaplacian (Tstar lam') x +
        Q x * coAlbedo βmin βmax Tl Tu (Tstar lam' x) + lam' -
        emittedRadiation r₀ r₁ (Tstar lam' x) = 0) ∧
      (∀ᶠ lam' in nhds lam, ∀ ξ ∈ frontier D, Tstar lam' ξ = θ ξ) ∧
      (∀ x ∈ D, Tstar lam x ∈ Set.Ioo Tl Tu) ∧
      (∀ x ∈ closure D, HasDerivAt (fun lam' ↦ Tstar lam' x) (u lam x) lam) ∧
      (∀ x ∈ D, HasDerivAt (fun lam' ↦ euclideanLaplacian (Tstar lam') x)
        (euclideanLaplacian (u lam) x) lam) ∧
      ContinuousOn (u lam) (closure D) ∧ (∀ x ∈ D, ContDiffAt ℝ 2 (u lam) x) ∧
      (∀ x ∈ D, 0 ≤ r₁ - Q x * coAlbedoSlope βmin βmax Tl Tu) ∧
      (-lyapunovOperator τ
        (semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu (Tstar lam))
        (Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam)))
        (L * Lᵀ)).PosDef) :
    let Y := fun lam' ↦
      equilibriumAnomalySolution (Lx := Lx) (Ly := Ly) hW τ Q r₁ βmin βmax Tl Tu L (Tstar lam')
    let Γ_inf := fun lam' ↦
      equilibriumStationaryCovariance Lx Ly Nx Ny τ Q r₁ βmin βmax Tl Tu (L * Lᵀ) (Tstar lam')
    (∀ lam ∈ Set.Icc lam₁ lam₂,
      Tendsto (fun t : ℝ ↦ spatialVariance (covarianceMatrix P (Y lam) t.toNNReal))
        atTop (nhds (spatialVariance (Γ_inf lam)))) ∧
      StrictMonoOn (fun lam' ↦ spatialVariance (Γ_inf lam')) (Set.Icc lam₁ lam₂) := by
  dsimp only
  simp_rw [equilibriumAnomalySolution_def, equilibriumStationaryCovariance_def]
  exact ⟨fun lam hlam ↦ tendsto_spatialVariance_covarianceMatrix_solution hW hc hτ.le L _
      (hreg lam hlam).2.2.2.2.2.2.2.2,
    strictMonoOn_spatialVariance_stationaryCovariance hD_open hD_compact
      hτ hβ₀ hβ hT hLx hLy hNx hNy hgrid hC_nn hC_ne hreg⟩

end EquilibriumSolutions

/-- Asymptotic convergence of the covariance matrix to `Γ_∞^λ` in the 2D negative-correlation
counterexample (`main8.tex:1854-1968`) for the constructed SDE solution `Y`. -/
theorem negCorr_tendsto_stationaryCovariance_solution {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {s c : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hc0 : 0 < c) (hc1 : c < 1) (lam : ℝ) :
    let Y := semiDiscreteAnomalySolution hW 1 (negCorrDriftMatrix s) 0
      (negCorrNoiseFactor c) (negCorrForcing lam) 0
    Tendsto (fun t : ℝ ↦ covarianceMatrix P Y t.toNNReal) atTop
      (nhds (stationaryCovariance 1 (negCorrDriftMatrix s) 0
        (negCorrCovMatrix c) (negCorrForcing lam))) :=
  negCorr_tendsto_stationaryCovariance hW hc hs0 hs1 hc0 hc1 lam
    (isSemiDiscreteAnomalySolution_semiDiscreteAnomalySolution hW hc 1
      (negCorrDriftMatrix s) 0 (negCorrNoiseFactor c) (negCorrForcing lam) 0)

end DischargedResults

/-! ### 3. Concrete `[Nontrivial]` `MultiWienerSpace (Fin 2)` Witnesses -/

section Witnesses

private lemma nontrivial_multiWienerSpace_fin2 : Nontrivial (MultiWienerSpace (Fin 2)) :=
  ⟨fun _ _ ↦ ContinuousMap.const unitInterval 0,
    fun _ _ ↦ ContinuousMap.const unitInterval 1, fun h ↦ by
      have h01 := congrArg (fun ω : MultiWienerSpace (Fin 2) ↦ ω 0 0 0) h; norm_num at h01⟩

private lemma ae_continuous_multiWienerCoord_fin2 :
    ∀ k : Fin 2, ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)),
      Continuous (fun t ↦ multiWienerCoord (κ := Fin 2) k t ω) :=
  fun k ↦ .of_forall (continuous_multiWienerCoord k)

/-- **Witness 1**: concrete `[Nontrivial]` `MultiWienerSpace (Fin 2)` witness for the two-node
semi-discrete anomaly SDE with off-diagonal coupling (`M 0 1 ≠ 0`), multiplicative noise (`D ≠ 0`),
additive forcing (`f ≠ 0`), nonsingular M-matrix `-K`, entrywise nonnegative inverse `(-K)⁻¹`,
and convergence `Γ_t → Γ_∞`. -/
theorem exists_nontrivial_semiDiscrete_lyapunov_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : Fin 2 → ℝ≥0 → Ω → ℝ) (hW : IsFilteredIndepPreBrownian ℱ W P)
      (τ : ℝ) (M D L : Matrix (Fin 2) (Fin 2) ℝ) (f : Fin 2 → ℝ) (Y : Fin 2 → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ 0 ≤ τ ∧ M 0 1 ≠ 0 ∧ D ≠ 0 ∧ f ≠ 0 ∧ (-M).IsZMatrix ∧ (-M).PosDef ∧
      (L * Lᵀ).IsEntrywiseNonneg ∧ IsSemiDiscreteAnomalySolution hW τ M D L f 0 Y ∧
      (-lyapunovOperator τ M D (L * Lᵀ)).PosDef ∧
      (-lyapunovOperator τ M D (L * Lᵀ)).IsNonsingularMMatrix ∧
      (-lyapunovOperator τ M D (L * Lᵀ))⁻¹.IsEntrywiseNonneg ∧
      Tendsto (fun t : ℝ ↦ covarianceMatrix P Y t.toNNReal) atTop
        (nhds (stationaryCovariance τ M D (L * Lᵀ) f)) := by
  let hW := isFilteredIndepPreBrownian_multiWiener (Fin 2)
  have hc := ae_continuous_multiWienerCoord_fin2
  let τ : ℝ := 1; let M : Matrix (Fin 2) (Fin 2) ℝ := !![(-3 : ℝ), 1; 1, -3]
  let d_vec : Fin 2 → ℝ := ![1, 1]; let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d_vec
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]; let f : Fin 2 → ℝ := ![1, 1]
  have hMZ : (-M).IsZMatrix := Matrix.isZMatrix_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [M]
  have hMpos : (-M).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [M]) fun v hv ↦ ?_
    have hq : star v ⬝ᵥ ((-M) *ᵥ v) = 2 * (v 0 ^ 2 + v 1 ^ 2) + (v 0 - v 1) ^ 2 := by
      simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, M]; ring
    have hs : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      simpa [Fin.sum_univ_two] using Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨_, Finset.mem_univ _, sq_pos_of_ne_zero (Function.ne_iff.mp hv).choose_spec⟩
    rw [hq]; linarith [sq_nonneg (v 0 - v 1)]
  have hLL : L * Lᵀ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply]
  have hD1 : D = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [D, d_vec]
  have hKpos : (-lyapunovOperator τ M D (L * Lᵀ)).PosDef := by
    rw [hLL, hD1]; refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases k₁ <;> fin_cases k₂ <;>
        simp [lyapunovOperator_apply, τ, M, Matrix.kroneckerSum_apply]
    · have hq : star x ⬝ᵥ ((-lyapunovOperator τ M 1 1) *ᵥ x) =
          3 * (x (0, 0) ^ 2 + x (0, 1) ^ 2 + x (1, 0) ^ 2 + x (1, 1) ^ 2) +
            x (0, 1) ^ 2 + x (1, 0) ^ 2 + (x (0, 0) - x (0, 1)) ^ 2 + (x (0, 0) - x (1, 0)) ^ 2 +
            (x (0, 1) - x (1, 1)) ^ 2 + (x (1, 0) - x (1, 1)) ^ 2 := by
        simp [star_trivial, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          lyapunovOperator_apply, τ, M, Matrix.mulVec]; ring
      have hs : 0 < x (0, 0) ^ 2 + x (0, 1) ^ 2 + x (1, 0) ^ 2 + x (1, 1) ^ 2 := by
        simpa [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using Finset.sum_pos'
          (fun _ _ ↦ sq_nonneg _)
          ⟨_, Finset.mem_univ _, sq_pos_of_ne_zero (Function.ne_iff.mp hx).choose_spec⟩
      have hnn : 0 ≤ x (0, 1) ^ 2 + x (1, 0) ^ 2 + (x (0, 0) - x (0, 1)) ^ 2 +
          (x (0, 0) - x (1, 0)) ^ 2 + (x (0, 1) - x (1, 1)) ^ 2 +
          (x (1, 0) - x (1, 1)) ^ 2 := by positivity
      rw [hq]; linarith
  exact ⟨MultiWienerSpace (Fin 2), inferInstance, multiWienerMeasure (Fin 2),
    multiWienerFiltration (Fin 2), multiWienerCoord, hW, τ, M, D, L, f,
    semiDiscreteAnomalySolution hW τ M D L f 0, nontrivial_multiWienerSpace_fin2, zero_le_one,
    by simp [M], fun h ↦ by have := congrFun (congrFun h 0) 0; simp [D, d_vec] at this,
    fun h ↦ by have := congrFun h 0; simp [f] at this, hMZ, hMpos,
    hLL ▸ Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
    isSemiDiscreteAnomalySolution_semiDiscreteAnomalySolution hW hc τ M D L f 0,
    hKpos, isNonsingularMMatrix_neg_lyapunovOperator d_vec hMZ hKpos,
    inv_neg_lyapunovOperator_isEntrywiseNonneg d_vec hMZ hKpos,
    tendsto_covarianceMatrix_solution hW hc zero_le_one L f hKpos⟩

/-- **Witness 2**: concrete `[Nontrivial]` `MultiWienerSpace (Fin 2)` witness on `Metric.ball 0 1`
constructing the equilibrium-coupled SDE solution family `Y^λ'`, proving `Γ_t^λ' → Γ_∞^λ'`,
`∂_λ (Γ_∞^λ)_{ij} > 0`, and `∂_λ Var_sp(Γ_∞^λ) > 0`. -/
theorem exists_nontrivial_monotone_covariance_with_solution :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : Fin 2 → ℝ≥0 → Ω → ℝ) (hW : IsFilteredIndepPreBrownian ℱ W P), Nontrivial Ω ∧
      let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
      let Lx : ℝ := 0.75; let Ly : ℝ := 0.5; let Nx : ℕ := 3; let Ny : ℕ := 2
      let βmin : ℝ := 0.38; let βmax : ℝ := 0.70; let Tl : ℝ := 263; let Tu : ℝ := 300
      let s : ℝ := coAlbedoSlope βmin βmax Tl Tu
      let Q : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 100
      let r₁ : ℝ := 100 * s; let τ : ℝ := 1 / 365
      let L : Matrix (Fin ((Nx - 1) * (Ny - 1))) (Fin ((Nx - 1) * (Ny - 1))) ℝ := 1
      let Tstar : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun lam x ↦ 280 + lam * (1 - ‖x‖ ^ 2) / 4
      let Y := fun lam' ↦
        equilibriumAnomalySolution (Lx := Lx) (Ly := Ly) hW τ Q r₁ βmin βmax Tl Tu L (Tstar lam')
      let Γ_inf := fun lam' ↦
        equilibriumStationaryCovariance Lx Ly Nx Ny τ Q r₁ βmin βmax Tl Tu (L * Lᵀ) (Tstar lam')
      IsOpen D ∧ IsCompact (closure D) ∧
        (∀ ij : Fin (Nx - 1) × Fin (Ny - 1), rectGridPoint Lx Ly Nx Ny ij ∈ D) ∧
        (∀ lam' : ℝ, IsSemiDiscreteAnomalySolution hW τ
          (semiDiscreteDriftMatrix Lx Ly Nx Ny Q r₁ βmin βmax Tl Tu (Tstar lam'))
          (Matrix.diagonal (sampledNoiseSlope Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam')))
          L (sampledNoiseConst Lx Ly Nx Ny βmin βmax Tl Tu (Tstar lam')) 0 (Y lam')) ∧
        (∀ᶠ lam' in nhds (0 : ℝ),
          Tendsto (fun t : ℝ ↦ covarianceMatrix P (Y lam') t.toNNReal)
            atTop (nhds (Γ_inf lam'))) ∧
        (∀ i j : Fin ((Nx - 1) * (Ny - 1)), 0 < deriv (fun lam' ↦ Γ_inf lam' i j) 0) ∧
        0 < deriv (fun lam' ↦ spatialVariance (Γ_inf lam')) 0 := by
  let hW := isFilteredIndepPreBrownian_multiWiener (Fin 2)
  have hc := ae_continuous_multiWienerCoord_fin2
  obtain ⟨hD_open, hD_compact, hgrid, hpde_ev, hbdry_ev, hmem0, hT_deriv, hlap_deriv,
    hu_cont, hu_smooth, hcoerc, hC_nn, hC_ne, hK, _, _⟩ :=
    exists_nontrivial_monotone_covariance
  let L1 : Matrix (Fin ((3 - 1) * (2 - 1))) (Fin ((3 - 1) * (2 - 1))) ℝ := 1
  have hLL : L1 * L1ᵀ = 1 := by simp [L1]
  have hC_nn' : (L1 * L1ᵀ).IsEntrywiseNonneg := hLL.symm ▸ hC_nn
  have hC_ne' : L1 * L1ᵀ ≠ 0 := hLL.symm ▸ hC_ne
  have hK' := hLL.symm ▸ hK
  obtain ⟨htend, hderiv_pos⟩ := deriv_stationaryCovariance_pos_of_equilibrium_solution
    hD_open hD_compact (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by omega) (by omega) hgrid hW hc hpde_ev hbdry_ev hmem0 hT_deriv hlap_deriv
    hu_cont hu_smooth hcoerc hC_nn' hC_ne' hK'
  obtain ⟨_, hvar_pos⟩ := deriv_spatialVariance_stationaryCovariance_pos_solution
    hD_open hD_compact (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by omega) (by omega) hgrid hW hc hpde_ev hbdry_ev hmem0 hT_deriv hlap_deriv
    hu_cont hu_smooth hcoerc hC_nn' hC_ne' hK'
  exact ⟨MultiWienerSpace (Fin 2), inferInstance, multiWienerMeasure (Fin 2),
    multiWienerFiltration (Fin 2), multiWienerCoord, hW, nontrivial_multiWienerSpace_fin2,
    hD_open, hD_compact, hgrid, fun lam' ↦ by
      dsimp only; rw [equilibriumAnomalySolution_def]
      exact isSemiDiscreteAnomalySolution_semiDiscreteAnomalySolution hW hc (1 / 365) _ _ L1 _ 0,
    htend, hderiv_pos, hvar_pos⟩

/-- **Witness 3**: concrete `[Nontrivial]` `MultiWienerSpace (Fin 2)` witness for the 2D
negative-correlation counterexample constructing `Y^λ'`, proving `Γ_t^λ' → Γ_∞^λ'`, and
verifying `∂_λ Var_sp(Γ_∞^λ) < 0`. -/
theorem exists_negCorr_spatialVariance_decreasing_with_solution :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : Fin 2 → ℝ≥0 → Ω → ℝ) (hW : IsFilteredIndepPreBrownian ℱ W P)
      (s c lam : ℝ) (Y : ℝ → Fin 2 → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ 0 < s ∧ s < 1 ∧ 0 < c ∧ c < 1 ∧ 0 ≤ lam ∧ lam < c * s ∧
      (∀ lam' : ℝ, IsSemiDiscreteAnomalySolution hW 1 (negCorrDriftMatrix s) 0
        (negCorrNoiseFactor c) (negCorrForcing lam') 0 (Y lam')) ∧
      (∀ lam' : ℝ, Tendsto (fun t : ℝ ↦ covarianceMatrix P (Y lam') t.toNNReal) atTop
        (nhds (stationaryCovariance 1 (negCorrDriftMatrix s) 0
          (negCorrCovMatrix c) (negCorrForcing lam')))) ∧
      deriv (fun lam' ↦ spatialVariance (stationaryCovariance 1 (negCorrDriftMatrix s) 0
        (negCorrCovMatrix c) (negCorrForcing lam'))) lam < 0 := by
  let hW := isFilteredIndepPreBrownian_multiWiener (Fin 2)
  have hc := ae_continuous_multiWienerCoord_fin2
  let Y : ℝ → Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun lam' ↦
    semiDiscreteAnomalySolution hW 1 (negCorrDriftMatrix (1 / 2)) 0
      (negCorrNoiseFactor (1 / 2)) (negCorrForcing lam') 0
  exact ⟨MultiWienerSpace (Fin 2), inferInstance, multiWienerMeasure (Fin 2),
    multiWienerFiltration (Fin 2), multiWienerCoord, hW, 1 / 2, 1 / 2, 1 / 8, Y,
    nontrivial_multiWienerSpace_fin2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num,
    fun lam' ↦ isSemiDiscreteAnomalySolution_semiDiscreteAnomalySolution hW hc 1
      (negCorrDriftMatrix (1 / 2)) 0 (negCorrNoiseFactor (1 / 2)) (negCorrForcing lam') 0,
    fun lam' ↦ negCorr_tendsto_stationaryCovariance_solution hW hc
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) lam',
    (deriv_spatialVariance_stationaryCovariance_negCorr_neg
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2⟩

end Witnesses

end Papers.arxiv_2603_01617

end
end
