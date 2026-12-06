module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Hachem, "The SK model with a sparse
   variance profile: free energy and AMP-based magnetization estimation at high temperature",
   arXiv:2604.25535 (v2), https://arxiv.org/abs/2604.25535. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2604_25535.Defs

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# SK Interaction Matrices, Gibbs Observables, Free Energy, and AMP Recursions

Symmetric Gaussian interaction matrices $W^{(n)}$, canonical product-Gaussian realizations,
Ising/SK Hamiltonians, Gibbs measures, free-energy functionals, magnetization and spin covariances,
overlap fixed-point maps, and TAP-based Approximate Message Passing (AMP) recursions for the sparse
variance-profile SK model at high temperature.

All Ising configurations, Boltzmann weights, partition functions, Gibbs expectations, and spin
covariances are built directly on the shared `PaperLib.Probability.StatisticalMechanics`
carriers (`ProbabilityTheory.isingSpin`, `isingPartition`, `isingGibbsMeasure`, `isingExpect`,
and `isingSpinCov`).

## Main declarations

- `Papers.arxiv_2604_25535.IsSKMatrix`, `IsSKMatrixSeq`, `stdUpperGaussianMeasure`,
  `canonicalSKMatrix`: symmetric Gaussian interaction matrices $W^{(n)}$ with independent
  strict-upper-triangular entries $W^{(n)}_{ij} \sim \mathcal{N}(0, t s^{(n)}_{ij})$ and canonical
  product-Gaussian realization via `HasLaw`.
- `Papers.arxiv_2604_25535.skHamiltonian`, `skPartition`, `skGibbsMeasure`, `skFreeEnergy`,
  `skMagnetization`, `skSpinCov`: Hamiltonian $H^{(n)}$, partition function $Z^{(n)}$, Gibbs
  measure $G^{(n)}$, free energy $F_n$, magnetization $m^{(n)} = \langle \sigma \rangle$, and
  spin covariance $m_{ij}$.
- `Papers.arxiv_2604_25535.skOverlapFun`, `qIterStep`, `qIter`, `IsOverlapSolution`,
  `asympFreeEnergy`, `bistoFreeEnergy`: overlap map $g(x)$, fixed-point system
  $q^{(n)} = t S^{(n)} g(q^{(n)})$, asymptotic free energy $\boldsymbol{F}_n$, and doubly
  stochastic free-energy limit.
- `Papers.arxiv_2604_25535.ampXIter`, `ampXIter_succ_succ_eq_onsager_deriv`: TAP-based AMP
  iterates $x^{(n), l}$ and equivalence of the two Onsager representations.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`, Section 1:
  - Model setup (`arxiv.tex`, lines 223--289): `IsSKMatrix`, `IsSKMatrixSeq`, `skHamiltonian`,
    `skPartition`, `skGibbsMeasure`, `skFreeEnergy`, `skMagnetization`, `skSpinCov`.
  - Equation (1), Equation (2) (`arxiv.tex`, lines 318--333): `skOverlapFun`, `qIterStep`,
    `qIter`, `IsOverlapSolution`.
  - Theorem 2, Equation (3) (`arxiv.tex`, lines 344--383): `asympFreeEnergy`,
    `bistoFreeEnergy`.
  - Equation (5) (`arxiv.tex`, lines 467--493): `ampXIter`,
    `ampXIter_succ_succ_eq_onsager_deriv`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-! ### Symmetric Gaussian interaction matrix $W^{(n)}$ and canonical realization -/

/-- Strict upper-triangular index set $\{(i, j) \in [n]^2 : i < j\}$. -/
abbrev UpperTriIdx (n : ℕ) : Type :=
  {ij : Fin n × Fin n // ij.1 < ij.2}

/-- Standard product Gaussian probability measure on `UpperTriIdx n → ℝ`. -/
noncomputable def stdUpperGaussianMeasure (n : ℕ) : Measure (UpperTriIdx n → ℝ) :=
  Measure.pi fun _ : UpperTriIdx n ↦ gaussianReal 0 1

theorem stdUpperGaussianMeasure_def (n : ℕ) :
    stdUpperGaussianMeasure n = Measure.pi fun _ : UpperTriIdx n ↦ gaussianReal 0 1 := by rfl

instance instIsProbabilityMeasureStdUpperGaussianMeasure (n : ℕ) :
    IsProbabilityMeasure (stdUpperGaussianMeasure n) := by
  rw [stdUpperGaussianMeasure_def]
  infer_instance

/-- Canonical symmetric zero-diagonal matrix constructed from upper-triangular standard Gaussian
coordinates $g_{ij}$ with variance profile $t S$. -/
noncomputable def canonicalSKMatrix {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (g : UpperTriIdx n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if hlt : i < j then Real.sqrt (t * S i j) * g ⟨(i, j), hlt⟩
    else if hgt : j < i then Real.sqrt (t * S j i) * g ⟨(j, i), hgt⟩
    else 0

@[simp]
theorem canonicalSKMatrix_apply_of_lt {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (g : UpperTriIdx n → ℝ) {i j : Fin n} (h : i < j) :
    canonicalSKMatrix t S g i j = Real.sqrt (t * S i j) * g ⟨(i, j), h⟩ := by
  simp [canonicalSKMatrix, h]

@[simp]
theorem canonicalSKMatrix_apply_of_gt {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (g : UpperTriIdx n → ℝ) {i j : Fin n} (h : j < i) :
    canonicalSKMatrix t S g i j = Real.sqrt (t * S j i) * g ⟨(j, i), h⟩ := by
  have hnlt : ¬ i < j := lt_asymm h
  simp [canonicalSKMatrix, hnlt, h]

@[simp]
theorem canonicalSKMatrix_apply_self {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (g : UpperTriIdx n → ℝ) (i : Fin n) :
    canonicalSKMatrix t S g i i = 0 := by
  simp [canonicalSKMatrix]

theorem isSymm_canonicalSKMatrix {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (g : UpperTriIdx n → ℝ) :
    (canonicalSKMatrix t S g).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [canonicalSKMatrix_apply_of_gt t S g hlt, canonicalSKMatrix_apply_of_lt t S g hlt]
  · rw [canonicalSKMatrix_apply_self]
  · rw [canonicalSKMatrix_apply_of_lt t S g hgt, canonicalSKMatrix_apply_of_gt t S g hgt]

theorem measurable_canonicalSKMatrix {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (canonicalSKMatrix t S) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp only [canonicalSKMatrix_apply_of_lt t S _ hlt]
    exact measurable_const.mul (measurable_pi_apply (⟨(i, j), hlt⟩ : UpperTriIdx n))
  · simp only [canonicalSKMatrix_apply_self]
    exact measurable_const
  · simp only [canonicalSKMatrix_apply_of_gt t S _ hgt]
    exact measurable_const.mul (measurable_pi_apply (⟨(j, i), hgt⟩ : UpperTriIdx n))

/-- Distributional specification of a single $n \times n$ SK interaction matrix $W$ on a
probability space $(\Omega, P)$: symmetric, independent strict-upper-triangular entries, and
Gaussian marginals $W_{ij} \sim \mathcal{N}(0, t s_{ij})$ for all $i, j \in [n]$. -/
def IsSKMatrix {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Ω → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ ω, (W ω).IsSymm) ∧
    iIndepFun (fun (p : UpperTriIdx n) ω ↦ W ω p.1.1 p.1.2) P ∧
    ∀ i j : Fin n, HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 (t * S i j).toNNReal) P

theorem isSKMatrix_def {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Ω → Matrix (Fin n) (Fin n) ℝ) :
    IsSKMatrix t S P W =
      (IsProbabilityMeasure P ∧
        (∀ ω, (W ω).IsSymm) ∧
        iIndepFun (fun (p : UpperTriIdx n) ω ↦ W ω p.1.1 p.1.2) P ∧
        ∀ i j : Fin n, HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 (t * S i j).toNNReal) P) := by
  rfl

theorem IsSKMatrix.isProbabilityMeasure {n : ℕ} {t : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrix t S P W) : IsProbabilityMeasure P := hW.1

theorem IsSKMatrix.isSymm {n : ℕ} {t : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrix t S P W) (ω : Ω) : (W ω).IsSymm := hW.2.1 ω

theorem IsSKMatrix.iIndepFun {n : ℕ} {t : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrix t S P W) :
    iIndepFun (fun (p : UpperTriIdx n) ω ↦ W ω p.1.1 p.1.2) P := hW.2.2.1

theorem IsSKMatrix.hasLaw_entry {n : ℕ} {t : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrix t S P W) (i j : Fin n) :
    HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 (t * S i j).toNNReal) P := hW.2.2.2 i j

/-- Sequence-level SK interaction matrix specification across all $n > 0$. -/
def IsSKMatrixSeq (t : ℝ) (S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → IsSKMatrix t (S n) (P n) (W n)

theorem isSKMatrixSeq_def (t : ℝ) (S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ) :
    IsSKMatrixSeq t S P W = ∀ n : ℕ, 0 < n → IsSKMatrix t (S n) (P n) (W n) := by rfl

private def reconstructSymm {n : ℕ} (u : UpperTriIdx n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if hlt : i < j then u ⟨(i, j), hlt⟩
    else if hgt : j < i then u ⟨(j, i), hgt⟩
    else 0

private lemma measurable_reconstructSymm {n : ℕ} : Measurable (@reconstructSymm n) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have h : (fun u : UpperTriIdx n → ℝ ↦ reconstructSymm u i j) =
        fun u ↦ u ⟨(i, j), hlt⟩ := by ext u; simp [reconstructSymm, hlt]
    rw [h]; exact measurable_pi_apply (⟨(i, j), hlt⟩ : UpperTriIdx n)
  · have h : (fun u : UpperTriIdx n → ℝ ↦ reconstructSymm u i i) = fun _ ↦ 0 := by
      ext u; simp [reconstructSymm]
    rw [h]; exact measurable_const
  · have hnlt : ¬ i < j := lt_asymm hgt
    have h : (fun u : UpperTriIdx n → ℝ ↦ reconstructSymm u i j) =
        fun u ↦ u ⟨(j, i), hgt⟩ := by ext u; simp [reconstructSymm, hnlt, hgt]
    rw [h]; exact measurable_pi_apply (⟨(j, i), hgt⟩ : UpperTriIdx n)

theorem IsSKMatrix.ae_diag_zero {n : ℕ} {t : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrix t S P W) (hdiag : ∀ i : Fin n, S i i = 0) :
    ∀ᵐ ω ∂P, ∀ i : Fin n, W ω i i = 0 := by
  rw [ae_all_iff]
  intro i
  have hlaw := hW.hasLaw_entry i i
  rw [hdiag i, mul_zero, Real.toNNReal_zero, gaussianReal_zero_var] at hlaw
  have hmeas : P {ω | W ω i i ≠ 0} = 0 := by
    have hpre : ({ω | W ω i i ≠ 0} : Set Ω) = (fun ω ↦ W ω i i) ⁻¹' ({0}ᶜ : Set ℝ) := rfl
    rw [hpre,
      ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0).compl,
      hlaw.map_eq, Measure.dirac_apply' 0 (measurableSet_singleton 0).compl]
    simp
  exact ae_iff.mpr hmeas

theorem IsSKMatrix.aemeasurable {n : ℕ} {t : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t S P W) :
    AEMeasurable W P :=
  (Matrix.measurable_of (Fin n) (Fin n) ℝ).comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun i ↦
      aemeasurable_pi_iff.mpr fun j ↦ (hW.hasLaw_entry i j).aemeasurable)

theorem gaussianReal_map_sqrt_mul {v : ℝ} (hv : 0 ≤ v) :
    Measure.map (fun x : ℝ ↦ Real.sqrt v * x) (gaussianReal 0 1) =
      gaussianReal 0 v.toNNReal := by
  rw [gaussianReal_map_const_mul (Real.sqrt v)]
  simp only [mul_zero, mul_one]
  congr 1
  apply Subtype.ext
  change Real.sqrt v ^ 2 = (v.toNNReal : ℝ)
  rw [Real.sq_sqrt hv, Real.coe_toNNReal v hv]

/-- Every random matrix satisfying `IsSKMatrix t S P W` has the exact same matrix distribution as
`canonicalSKMatrix t S` under `stdUpperGaussianMeasure n`. -/
theorem IsSKMatrix.hasLaw_canonical {n : ℕ} {t : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ}
    (ht : 0 ≤ t) (hS : IsVarianceProfile S) (hW : IsSKMatrix t S P W) :
    HasLaw W ((stdUpperGaussianMeasure n).map (canonicalSKMatrix t S)) P := by
  have hprob : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let U : Ω → UpperTriIdx n → ℝ := fun ω p ↦ W ω p.1.1 p.1.2
  have hU_meas : ∀ p : UpperTriIdx n, AEMeasurable (fun ω ↦ U ω p) P :=
    fun p ↦ (hW.hasLaw_entry p.1.1 p.1.2).aemeasurable
  have hU_joint : Measure.map U P =
      Measure.pi (fun p : UpperTriIdx n ↦ gaussianReal 0 (t * S p.1.1 p.1.2).toNNReal) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hU_meas).mp hW.iIndepFun]
    exact congrArg Measure.pi (funext fun p ↦ (hW.hasLaw_entry p.1.1 p.1.2).map_eq)
  let scale : (UpperTriIdx n → ℝ) → (UpperTriIdx n → ℝ) :=
    fun g p ↦ Real.sqrt (t * S p.1.1 p.1.2) * g p
  have hscale_meas : Measurable scale :=
    Measurable.of_eval fun p ↦ measurable_const.mul (measurable_pi_apply p)
  have hscale_mp : MeasurePreserving scale (stdUpperGaussianMeasure n)
      (Measure.pi fun p : UpperTriIdx n ↦ gaussianReal 0 (t * S p.1.1 p.1.2).toNNReal) := by
    rw [stdUpperGaussianMeasure_def]
    refine measurePreserving_pi _ _ fun p ↦ ?_
    exact ⟨measurable_const.mul measurable_id,
      gaussianReal_map_sqrt_mul (mul_nonneg ht (hS.nonneg _ _))⟩
  have hae_eq : W =ᵐ[P] (reconstructSymm ∘ U) := by
    filter_upwards [hW.ae_diag_zero hS.diag_zero] with ω hdiag
    ext i j
    simp only [Function.comp_apply, reconstructSymm, Matrix.of_apply]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt, U]
    · simp [hdiag i]
    · have hnlt : ¬ i < j := lt_asymm hgt
      simp [hnlt, hgt, U, (hW.isSymm ω).apply j i]
  have hcomp_eq : reconstructSymm ∘ scale = canonicalSKMatrix t S := by
    ext g i j
    simp [Function.comp_apply, reconstructSymm, canonicalSKMatrix, Matrix.of_apply, scale]
  refine { aemeasurable := hW.aemeasurable, map_eq := ?_ }
  have hU_ae : AEMeasurable U P := aemeasurable_pi_iff.mpr hU_meas
  rw [Measure.map_congr hae_eq,
    ← AEMeasurable.map_map_of_aemeasurable measurable_reconstructSymm.aemeasurable hU_ae,
    hU_joint, ← hscale_mp.map_eq,
    Measure.map_map measurable_reconstructSymm hscale_meas, hcomp_eq]

/-- The canonical realization `canonicalSKMatrix t S` satisfies `IsSKMatrix`. -/
theorem isSKMatrix_canonicalSKMatrix {n : ℕ} {t : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (ht : 0 ≤ t) (hS : IsVarianceProfile S) :
    IsSKMatrix t S (stdUpperGaussianMeasure n) (canonicalSKMatrix t S) := by
  refine ⟨inferInstance, isSymm_canonicalSKMatrix t S, ?_, ?_⟩
  · have hind : iIndepFun (fun (p : UpperTriIdx n) (g : UpperTriIdx n → ℝ) ↦ g p)
        (stdUpperGaussianMeasure n) := by
      rw [stdUpperGaussianMeasure_def]
      exact iIndepFun_pi fun _ ↦ aemeasurable_id
    have hcomp := hind.comp
      (fun p : UpperTriIdx n ↦ fun x : ℝ ↦ Real.sqrt (t * S p.1.1 p.1.2) * x)
      (fun _ ↦ measurable_const_mul _)
    have hfun : (fun (p : UpperTriIdx n) (g : UpperTriIdx n → ℝ) ↦
          Real.sqrt (t * S p.1.1 p.1.2) * g p) =
        (fun (p : UpperTriIdx n) (g : UpperTriIdx n → ℝ) ↦
          canonicalSKMatrix t S g p.1.1 p.1.2) := by
      ext p g
      exact (canonicalSKMatrix_apply_of_lt t S g p.2).symm
    simpa only [Function.comp_def, hfun] using hcomp
  · intro i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · let p : UpperTriIdx n := ⟨(i, j), hlt⟩
      have hcoord : HasLaw (fun g : UpperTriIdx n → ℝ ↦ g p)
          (gaussianReal 0 1) (stdUpperGaussianMeasure n) := by
        rw [stdUpperGaussianMeasure_def]
        exact { aemeasurable := (measurable_pi_apply p).aemeasurable
                map_eq := (measurePreserving_eval (fun _ : UpperTriIdx n ↦ gaussianReal 0 1)
                  p).map_eq }
      have hf_eq : (fun g : UpperTriIdx n → ℝ ↦ canonicalSKMatrix t S g i j) =
          (fun x : ℝ ↦ Real.sqrt (t * S i j) * x) ∘ (fun g ↦ g p) := by
        ext g; exact canonicalSKMatrix_apply_of_lt t S g hlt
      refine { aemeasurable := hf_eq ▸ ((measurable_const_mul _).comp
                 (measurable_pi_apply p)).aemeasurable
               map_eq := ?_ }
      calc Measure.map (fun g ↦ canonicalSKMatrix t S g i j) (stdUpperGaussianMeasure n)
          = Measure.map ((fun x : ℝ ↦ Real.sqrt (t * S i j) * x) ∘ fun g ↦ g p)
              (stdUpperGaussianMeasure n) := congrArg (Measure.map · _) hf_eq
        _ = Measure.map (fun x : ℝ ↦ Real.sqrt (t * S i j) * x)
              (Measure.map (fun g : UpperTriIdx n → ℝ ↦ g p) (stdUpperGaussianMeasure n)) :=
              (Measure.map_map (measurable_const_mul _) (measurable_pi_apply p)).symm
        _ = Measure.map (fun x : ℝ ↦ Real.sqrt (t * S i j) * x) (gaussianReal 0 1) := by
              rw [hcoord.map_eq]
        _ = gaussianReal 0 (t * S i j).toNNReal :=
              gaussianReal_map_sqrt_mul (mul_nonneg ht (hS.nonneg i j))
    · simp only [canonicalSKMatrix_apply_self, hS.diag_zero i, mul_zero, Real.toNNReal_zero,
        gaussianReal_zero_var]
      exact { aemeasurable := aemeasurable_const
              map_eq := (Measure.map_const _ 0).trans (by simp) }
    · let p : UpperTriIdx n := ⟨(j, i), hgt⟩
      have hcoord : HasLaw (fun g : UpperTriIdx n → ℝ ↦ g p)
          (gaussianReal 0 1) (stdUpperGaussianMeasure n) := by
        rw [stdUpperGaussianMeasure_def]
        exact { aemeasurable := (measurable_pi_apply p).aemeasurable
                map_eq := (measurePreserving_eval (fun _ : UpperTriIdx n ↦ gaussianReal 0 1)
                  p).map_eq }
      have hf_eq : (fun g : UpperTriIdx n → ℝ ↦ canonicalSKMatrix t S g i j) =
          (fun x : ℝ ↦ Real.sqrt (t * S j i) * x) ∘ (fun g ↦ g p) := by
        ext g; exact canonicalSKMatrix_apply_of_gt t S g hgt
      refine { aemeasurable := hf_eq ▸ ((measurable_const_mul _).comp
                 (measurable_pi_apply p)).aemeasurable
               map_eq := ?_ }
      calc Measure.map (fun g ↦ canonicalSKMatrix t S g i j) (stdUpperGaussianMeasure n)
          = Measure.map ((fun x : ℝ ↦ Real.sqrt (t * S j i) * x) ∘ fun g ↦ g p)
              (stdUpperGaussianMeasure n) := congrArg (Measure.map · _) hf_eq
        _ = Measure.map (fun x : ℝ ↦ Real.sqrt (t * S j i) * x)
              (Measure.map (fun g : UpperTriIdx n → ℝ ↦ g p) (stdUpperGaussianMeasure n)) :=
              (Measure.map_map (measurable_const_mul _) (measurable_pi_apply p)).symm
        _ = Measure.map (fun x : ℝ ↦ Real.sqrt (t * S j i) * x) (gaussianReal 0 1) := by
              rw [hcoord.map_eq]
        _ = gaussianReal 0 (t * S j i).toNNReal :=
              gaussianReal_map_sqrt_mul (mul_nonneg ht (hS.nonneg j i))
        _ = gaussianReal 0 (t * S i j).toNNReal := by
              rw [hS.isSymm.apply j i]

/-! ### SK Hamiltonian, Gibbs measure, free energy, magnetization, and spin covariances -/

/-- The SK Hamiltonian $H^{(n)}(\sigma) = \frac{1}{2} \sigma^\top W \sigma + h (\sigma \cdot 1_n)$
on $\Sigma_n = \{-1, +1\}^n$ (represented via `Fin n → Bool` and `ProbabilityTheory.isingSpin`). -/
noncomputable def skHamiltonian {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (σ : Fin n → Bool) : ℝ :=
  -ProbabilityTheory.isingHamiltonian W (fun _ ↦ h) σ

theorem skHamiltonian_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (σ : Fin n → Bool) :
    skHamiltonian W h σ = -ProbabilityTheory.isingHamiltonian W (fun _ ↦ h) σ := by rfl

@[simp]
theorem skHamiltonian_eq {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (σ : Fin n → Bool) :
    skHamiltonian W h σ =
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, W i j * isingSpin (σ i) * isingSpin (σ j)) +
        h * ∑ i : Fin n, isingSpin (σ i) := by
  rw [skHamiltonian_def, isingHamiltonian_def, ← Finset.mul_sum]
  ring

/-- Partition function $Z^{(n)} = \sum_{\sigma \in \Sigma_n} \exp(H^{(n)}(\sigma))$. -/
noncomputable def skPartition {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) : ℝ :=
  ProbabilityTheory.isingPartition 1 W (fun _ ↦ h)

theorem skPartition_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    skPartition W h = ProbabilityTheory.isingPartition 1 W (fun _ ↦ h) := by rfl

theorem skPartition_eq_sum {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    skPartition W h = ∑ σ : Fin n → Bool, Real.exp (skHamiltonian W h σ) := by
  rw [skPartition_def, isingPartition_def]
  change (∑ σ ∈ (@Finset.univ (Fin n → Bool) (Fintype.ofFinite (Fin n → Bool))),
      isingBoltzmannWeight 1 W (fun _ ↦ h) σ) =
    ∑ σ : Fin n → Bool, Real.exp (skHamiltonian W h σ)
  have huniv : (@Finset.univ (Fin n → Bool) (Fintype.ofFinite (Fin n → Bool))) =
      (Finset.univ : Finset (Fin n → Bool)) := by
    ext σ
    simp [@Finset.mem_univ _ (Fintype.ofFinite (Fin n → Bool))]
  rw [huniv]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [isingBoltzmannWeight_def, skHamiltonian_def]
  ring_nf

theorem skPartition_pos {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    0 < skPartition W h :=
  isingPartition_pos 1 W (fun _ ↦ h)

/-- Random Gibbs probability measure $G^{(n)}(\{\sigma\}) = \exp(H^{(n)}(\sigma)) / Z^{(n)}$ on
$\Sigma_n$. -/
noncomputable def skGibbsMeasure {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    Measure (Fin n → Bool) :=
  ProbabilityTheory.isingGibbsMeasure 1 W (fun _ ↦ h)

theorem skGibbsMeasure_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    skGibbsMeasure W h = ProbabilityTheory.isingGibbsMeasure 1 W (fun _ ↦ h) := by rfl

instance instIsProbabilityMeasureSkGibbsMeasure {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    IsProbabilityMeasure (skGibbsMeasure W h) := by
  rw [skGibbsMeasure_def]
  infer_instance

theorem skGibbsMeasure_real_singleton {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (σ : Fin n → Bool) :
    (skGibbsMeasure W h).real {σ} = Real.exp (skHamiltonian W h σ) / skPartition W h := by
  rw [skGibbsMeasure_def, isingGibbsMeasure_real_singleton, isingBoltzmannWeight_def,
    skHamiltonian_def, skPartition_def]
  ring_nf

/-- Expected free energy $F_n = \frac{1}{n} \mathbb{E} \log Z^{(n)}$. -/
noncomputable def skFreeEnergy {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Ω → Matrix (Fin n) (Fin n) ℝ) (h : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∫ ω, Real.log (skPartition (W ω) h) ∂P

theorem skFreeEnergy_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Ω → Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    skFreeEnergy P W h = (n : ℝ)⁻¹ * ∫ ω, Real.log (skPartition (W ω) h) ∂P := by rfl

/-- Gibbs magnetization vector $m^{(n)} = \langle \sigma \rangle \in [-1, 1]^n$. -/
noncomputable def skMagnetization {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) : Fin n → ℝ :=
  fun i ↦ ProbabilityTheory.isingExpect 1 W (fun _ ↦ h) (fun σ ↦ isingSpin (σ i))

theorem skMagnetization_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    skMagnetization W h =
      fun i ↦ ProbabilityTheory.isingExpect 1 W (fun _ ↦ h) (fun σ ↦ isingSpin (σ i)) := by rfl

@[simp]
theorem skMagnetization_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (i : Fin n) :
    skMagnetization W h i =
      ProbabilityTheory.isingExpect 1 W (fun _ ↦ h) (fun σ ↦ isingSpin (σ i)) := by rfl

theorem abs_skMagnetization_le_one {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (i : Fin n) :
    |skMagnetization W h i| ≤ 1 := by
  rw [skMagnetization_apply, isingExpect_def]
  calc |∫ σ, isingSpin (σ i) ∂isingGibbsMeasure 1 W (fun _ ↦ h)|
      ≤ ∫ σ, |isingSpin (σ i)| ∂isingGibbsMeasure 1 W (fun _ ↦ h) :=
        abs_integral_le_integral_abs
    _ = 1 := by simp [abs_isingSpin]

/-- Gibbs spin covariance $m_{ij} = \langle (\sigma_i - \langle \sigma_i \rangle)(\sigma_j -
\langle \sigma_j \rangle) \rangle$. -/
noncomputable def skSpinCov {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (i j : Fin n) : ℝ :=
  ProbabilityTheory.isingSpinCov 1 W (fun _ ↦ h) {i} {j}

theorem skSpinCov_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (i j : Fin n) :
    skSpinCov W h i j = ProbabilityTheory.isingSpinCov 1 W (fun _ ↦ h) {i} {j} := by rfl

/-! ### Overlap equation, asymptotic free energy, and AMP iterates -/

/-- Scalar overlap map $g(x) = \mathbb{E}[\mathrm{Tanh}(\sqrt{x}\,\xi)^2]$. -/
noncomputable def skOverlapFun (h x : ℝ) : ℝ :=
  ∫ ξ, skTanh h (Real.sqrt x * ξ) ^ 2 ∂gaussianReal 0 1

theorem skOverlapFun_def (h x : ℝ) :
    skOverlapFun h x = ∫ ξ, skTanh h (Real.sqrt x * ξ) ^ 2 ∂gaussianReal 0 1 := by rfl

@[simp]
theorem skOverlapFun_zero (h : ℝ) : skOverlapFun h 0 = skTanh h 0 ^ 2 := by
  simp [skOverlapFun_def]

/-- One fixed-point step $q \mapsto t S^{(n)} g(q)$ of Equation (2). -/
noncomputable def qIterStep {n : ℕ} (t h : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) : Fin n → ℝ :=
  t • (S *ᵥ (skOverlapFun h ∘ q))

theorem qIterStep_def {n : ℕ} (t h : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    qIterStep t h S q = t • (S *ᵥ (skOverlapFun h ∘ q)) := by rfl

@[simp]
theorem qIterStep_apply {n : ℕ} (t h : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) (i : Fin n) :
    qIterStep t h S q i = t * ∑ j : Fin n, S i j * skOverlapFun h (q j) := by
  simp [qIterStep_def, Matrix.mulVec, dotProduct]

/-- Iterative fixed-point sequence $q^{(n), l+1} = t S^{(n)} g(q^{(n), l})$ starting from
$q^{(n), 0} = q_0$. -/
noncomputable def qIter {n : ℕ} (t h : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (q₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => q₀
  | l + 1 => qIterStep t h S (qIter t h S q₀ l)

@[simp]
theorem qIter_zero {n : ℕ} (t h : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (q₀ : Fin n → ℝ) :
    qIter t h S q₀ 0 = q₀ := by rfl

@[simp]
theorem qIter_succ {n : ℕ} (t h : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (q₀ : Fin n → ℝ) (l : ℕ) :
    qIter t h S q₀ (l + 1) = qIterStep t h S (qIter t h S q₀ l) := by rfl

/-- Solution predicate for Equation (2) on $\mathbb{R}_+^n$: $q \in \mathbb{R}_+^n$ and
$q = t S^{(n)} g(q)$. -/
def IsOverlapSolution {n : ℕ} (t h : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ q i) ∧ q = qIterStep t h S q

theorem isOverlapSolution_def {n : ℕ} (t h : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    IsOverlapSolution t h S q = ((∀ i : Fin n, 0 ≤ q i) ∧ q = qIterStep t h S q) := by rfl

@[simp]
theorem isOverlapSolution_iff {n : ℕ} {t h : ℝ} {S : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ} :
    IsOverlapSolution t h S q ↔ (∀ i : Fin n, 0 ≤ q i) ∧ q = qIterStep t h S q := by rfl

theorem IsOverlapSolution.nonneg {n : ℕ} {t h : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n → ℝ} (hq : IsOverlapSolution t h S q) (i : Fin n) : 0 ≤ q i := hq.1 i

theorem IsOverlapSolution.eq_step {n : ℕ} {t h : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n → ℝ} (hq : IsOverlapSolution t h S q) : q = qIterStep t h S q := hq.2

/-- Deterministic asymptotic free-energy functional $\boldsymbol{F}_n$ of Theorem 2:
$\log 2 + \frac{1}{n} \sum_{i=1}^n \mathbb{E} \log\cosh(\sqrt{q_i}\xi + h) +
\frac{t}{4n} (1_n - g(q))^\top S^{(n)} (1_n - g(q))$. -/
noncomputable def asympFreeEnergy {n : ℕ} (t h : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) : ℝ :=
  Real.log 2 +
    (n : ℝ)⁻¹ *
      (∑ i : Fin n, ∫ ξ, Real.log (Real.cosh (Real.sqrt (q i) * ξ + h)) ∂gaussianReal 0 1) +
    (t / (4 * (n : ℝ))) * dotProduct (1 - skOverlapFun h ∘ q) (S *ᵥ (1 - skOverlapFun h ∘ q))

theorem asympFreeEnergy_def {n : ℕ} (t h : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    asympFreeEnergy t h S q =
      Real.log 2 +
        (n : ℝ)⁻¹ * (∑ i : Fin n,
          ∫ ξ, Real.log (Real.cosh (Real.sqrt (q i) * ξ + h)) ∂gaussianReal 0 1) +
        (t / (4 * (n : ℝ))) *
          dotProduct (1 - skOverlapFun h ∘ q) (S *ᵥ (1 - skOverlapFun h ∘ q)) := by rfl

/-- Scalar high-temperature SK free-energy limit of Corollaries 3 and 4:
$\log 2 + \mathbb{E}\log\cosh(\sqrt{q}\xi + h) + \frac{t}{4}(1 - q / t)^2$. -/
noncomputable def bistoFreeEnergy (t h q : ℝ) : ℝ :=
  Real.log 2 +
    (∫ ξ, Real.log (Real.cosh (Real.sqrt q * ξ + h)) ∂gaussianReal 0 1) +
    (t / 4) * (1 - q / t) ^ 2

theorem bistoFreeEnergy_def (t h q : ℝ) :
    bistoFreeEnergy t h q =
      Real.log 2 +
        (∫ ξ, Real.log (Real.cosh (Real.sqrt q * ξ + h)) ∂gaussianReal 0 1) +
        (t / 4) * (1 - q / t) ^ 2 := by rfl

/-- TAP-based Approximate Message Passing (AMP) iterates $x^{(n), l}$ of Theorem 5,
starting with $x^{(n), 0} = 0$ and $x^{(n), 1} = W^{(n)} \mathrm{Tanh}(0)$. -/
noncomputable def ampXIter {n : ℕ} (t h : ℝ) (S W : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Fin n → ℝ
  | 0 => 0
  | 1 => W *ᵥ (fun _ ↦ skTanh h 0)
  | l + 2 =>
      W *ᵥ (skTanh h ∘ ampXIter t h S W (l + 1)) -
        Matrix.diagonal (t • (S *ᵥ 1) - qIter t h S 0 (l + 2)) *ᵥ
          (skTanh h ∘ ampXIter t h S W l)

@[simp]
theorem ampXIter_zero {n : ℕ} (t h : ℝ) (S W : Matrix (Fin n) (Fin n) ℝ) :
    ampXIter t h S W 0 = 0 := by rfl

@[simp]
theorem ampXIter_one {n : ℕ} (t h : ℝ) (S W : Matrix (Fin n) (Fin n) ℝ) :
    ampXIter t h S W 1 = W *ᵥ (fun _ ↦ skTanh h 0) := by rfl

@[simp]
theorem ampXIter_succ_succ {n : ℕ} (t h : ℝ) (S W : Matrix (Fin n) (Fin n) ℝ) (l : ℕ) :
    ampXIter t h S W (l + 2) =
      W *ᵥ (skTanh h ∘ ampXIter t h S W (l + 1)) -
        Matrix.diagonal (t • (S *ᵥ 1) - qIter t h S 0 (l + 2)) *ᵥ
          (skTanh h ∘ ampXIter t h S W l) := by rfl

/-- Equivalence of the two Onsager-term representations in Equation (5)
(`arxiv.tex`, lines 467--475):
$t S^{(n)} 1_n - q^{(n), l+1} = t S^{(n)} \mathbb{E}\mathrm{Tanh}'(X^{(n), l})$ whenever
$q^{(n), l} \in \mathbb{R}_+^n$ and $X^{(n), l}_j \sim \mathcal{N}(0, q^{(n), l}_j)$. -/
theorem ampXIter_succ_succ_eq_onsager_deriv {n : ℕ} (t h : ℝ)
    (S W : Matrix (Fin n) (Fin n) ℝ) {l : ℕ}
    (hq : ∀ j : Fin n, 0 ≤ qIter t h S 0 (l + 1) j) :
    ampXIter t h S W (l + 2) =
      W *ᵥ (skTanh h ∘ ampXIter t h S W (l + 1)) -
        Matrix.diagonal
          (t • (S *ᵥ fun j : Fin n ↦
            ∫ x, skTanhDeriv h x ∂gaussianReal 0 (qIter t h S 0 (l + 1) j).toNNReal)) *ᵥ
          (skTanh h ∘ ampXIter t h S W l) := by
  rw [ampXIter_succ_succ, qIter_succ t h S 0 (l + 1)]
  congr 3
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, qIterStep_apply,
    Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : S i j - S i j * skOverlapFun h (qIter t h S 0 (l + 1) j) =
      S i j * (1 - skOverlapFun h (qIter t h S 0 (l + 1) j)) := by ring
  rw [hsub]
  congr 1
  rw [← gaussianReal_map_sqrt_mul (hq j),
    integral_map (measurable_const_mul _).aemeasurable
      (measurable_skTanhDeriv h).aestronglyMeasurable]
  simp only [skTanhDeriv_eq_one_sub_sq]
  have hint : Integrable (fun ξ : ℝ ↦ skTanh h (Real.sqrt (qIter t h S 0 (l + 1) j) * ξ) ^ 2)
      (gaussianReal 0 1) := by
    refine Integrable.of_bound
      (((measurable_skTanh h).comp
        (measurable_const_mul _)).pow_const 2).aestronglyMeasurable
      1 (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_skTanh_le_one h _)
  rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul,
    skOverlapFun_def]

end Papers.arxiv_2604_25535
