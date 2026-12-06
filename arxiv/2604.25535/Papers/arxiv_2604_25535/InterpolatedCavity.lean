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

public import Papers.arxiv_2604_25535.Algorithms

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Guerra's Interpolated Cavity System and Conditional Covariance Identity

Guerra's interpolated Hamiltonian $H_u$, reduced cavity Hamiltonians $H_{u, (A)}$ and Gibbs
measures $G_{u, (A)}$, conditional Gibbs measures $G_u(\cdot \mid \sigma_A)$ with Hamiltonian
$H^{[A]}_u$, discrete spin-difference operators $\delta_i$ and $\varepsilon_i$, the conditional
covariance identity Equation (7), 1D tilted Boltzmann derivatives, quadratic-time Gronwall
bound, and coordinatewise product-Gaussian integration by parts (used in `PreTapBounds.lean` for
Lemmas 6 and 7 and in `FreeEnergy.lean` for Theorem 2).

## Main declarations

- `Papers.arxiv_2604_25535.IsInterpolatedSKField`, `stdFieldGaussianMeasure`,
  `canonicalSKField`: joint distributional specification and canonical product-Gaussian
  realization of $(W, \eta)$ with $W \sim \mathrm{SK}(t S)$ independent of
  $\eta \sim \mathcal{N}(0, \mathrm{diag}(q))$.
- `Papers.arxiv_2604_25535.interpHamiltonian`, `interpPartition`, `interpGibbsMeasure`,
  `isingExpect_eq_fintype_sum`, `interpCavityMag`, `interpCavitySpinCov`, `interpMag`,
  `interpSpinCov`: Guerra's interpolated Hamiltonians, Gibbs measures, finite-sum Ising
  expectation identity, reduced magnetizations $m_{(A)}$, and spin covariances $m_{(A), ij}$
  (together with decoupling of spins in $A$ and specialization to `cavityMag` at $u = 1$).
- `Papers.arxiv_2604_25535.condMag`, `condSpinCov`, `deltaOp`, `epsOp`,
  `condSpinCov_eq_one_sub_sq_mul_deltaOp`: conditional Gibbs means $m_i^{[A]}$, conditional spin
  covariances $m_{ij}^{[A]}$, discrete operators $\delta_i, \varepsilon_i$, and Identity
  Equation (7).
- `Papers.arxiv_2604_25535.gibbsTiltExpect`, `quad_linear_gronwall_bound`,
  `integral_pi_gaussianReal_mul_coord`, `scaleRowOutside`: tilted Boltzmann 1st/2nd derivatives,
  Gronwall inequality, coordinatewise Gaussian integration by parts, and cavity row-scaling.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`:
  - Section 2 (`arxiv.tex`, lines 505--565, 623--660): interpolated, reduced, and conditional
    Gibbs measures, discrete operators $\delta_i, \varepsilon_i$, and Identity Equation (7).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-! ### Joint law of $(W, \eta)$ and canonical product-Gaussian realization -/

/-- Standard product Gaussian probability measure on `Fin n → ℝ` for the auxiliary external field
coordinates $\xi_i \sim \mathcal{N}(0, 1)$. -/
noncomputable def stdFieldGaussianMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 1

theorem stdFieldGaussianMeasure_def (n : ℕ) :
    stdFieldGaussianMeasure n = Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by rfl

instance instIsProbabilityMeasureStdFieldGaussianMeasure (n : ℕ) :
    IsProbabilityMeasure (stdFieldGaussianMeasure n) := by
  rw [stdFieldGaussianMeasure_def]
  infer_instance

/-- Canonical external field $\eta_i(\xi) = \sqrt{q_i}\,\xi_i$ on `Fin n → ℝ`. -/
noncomputable def canonicalSKField {n : ℕ} (q : Fin n → ℝ) (ξ : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Real.sqrt (q i) * ξ i

@[simp]
theorem canonicalSKField_apply {n : ℕ} (q : Fin n → ℝ) (ξ : Fin n → ℝ) (i : Fin n) :
    canonicalSKField q ξ i = Real.sqrt (q i) * ξ i := by rfl

theorem measurable_canonicalSKField {n : ℕ} (q : Fin n → ℝ) :
    Measurable (canonicalSKField q) :=
  Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i)

/-- Joint distributional specification of $(W, \eta)$ in Guerra's interpolation (`arxiv.tex`,
lines 508--513): $W$ satisfies `IsSKMatrix t S P W`, $\eta$ is independent of $W$, and the
coordinates of $\eta$ are independent with $\eta_i \sim \mathcal{N}(0, q_i)$. -/
def IsInterpolatedSKField {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Ω → Matrix (Fin n) (Fin n) ℝ) (η : Ω → Fin n → ℝ) : Prop :=
  IsSKMatrix t S P W ∧
    IndepFun W η P ∧
    iIndepFun (fun (i : Fin n) ω ↦ η ω i) P ∧
    ∀ i : Fin n, HasLaw (fun ω ↦ η ω i) (gaussianReal 0 (q i).toNNReal) P

theorem isInterpolatedSKField_def {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Ω → Matrix (Fin n) (Fin n) ℝ) (η : Ω → Fin n → ℝ) :
    IsInterpolatedSKField t S q P W η =
      (IsSKMatrix t S P W ∧
        IndepFun W η P ∧
        iIndepFun (fun (i : Fin n) ω ↦ η ω i) P ∧
        ∀ i : Fin n, HasLaw (fun ω ↦ η ω i) (gaussianReal 0 (q i).toNNReal) P) := by rfl

theorem IsInterpolatedSKField.isSKMatrix {n : ℕ} {t : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n → ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
    (hI : IsInterpolatedSKField t S q P W η) : IsSKMatrix t S P W := hI.1

theorem IsInterpolatedSKField.aemeasurable_field {n : ℕ} {t : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n → ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
    (hI : IsInterpolatedSKField t S q P W η) : AEMeasurable η P :=
  aemeasurable_pi_iff.mpr fun i ↦ (hI.2.2.2 i).aemeasurable

theorem IsInterpolatedSKField.hasLaw_field_canonical {n : ℕ} {t : ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
    (hq : ∀ i : Fin n, 0 ≤ q i) (hI : IsInterpolatedSKField t S q P W η) :
    HasLaw η ((stdFieldGaussianMeasure n).map (canonicalSKField q)) P := by
  have hprob : IsProbabilityMeasure P := hI.1.isProbabilityMeasure
  have hcoord : ∀ i : Fin n, AEMeasurable (fun ω ↦ η ω i) P :=
    fun i ↦ (hI.2.2.2 i).aemeasurable
  have hjoint : Measure.map η P =
      Measure.pi (fun i : Fin n ↦ gaussianReal 0 (q i).toNNReal) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hcoord).mp hI.2.2.1]
    exact congrArg Measure.pi (funext fun i ↦ (hI.2.2.2 i).map_eq)
  have hmp : MeasurePreserving (canonicalSKField q) (stdFieldGaussianMeasure n)
      (Measure.pi fun i : Fin n ↦ gaussianReal 0 (q i).toNNReal) := by
    rw [stdFieldGaussianMeasure_def]
    refine measurePreserving_pi _ _ fun i ↦ ?_
    exact ⟨measurable_const.mul measurable_id, gaussianReal_map_sqrt_mul (hq i)⟩
  exact { aemeasurable := hI.aemeasurable_field
          map_eq := hjoint.trans hmp.map_eq.symm }

/-- Every pair `(W, η)` satisfying `IsInterpolatedSKField t S q P W η` has the exact same joint law
as `(canonicalSKMatrix t S, canonicalSKField q)` on the product standard Gaussian space. -/
theorem IsInterpolatedSKField.hasLaw_canonical {n : ℕ} {t : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n → ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
    (ht : 0 ≤ t) (hS : IsVarianceProfile S) (hq : ∀ i : Fin n, 0 ≤ q i)
    (hI : IsInterpolatedSKField t S q P W η) :
    HasLaw (fun ω ↦ (W ω, η ω))
      (((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n)).map
        (Prod.map (canonicalSKMatrix t S) (canonicalSKField q))) P := by
  have hprob : IsProbabilityMeasure P := hI.1.isProbabilityMeasure
  have hW_law := hI.1.hasLaw_canonical ht hS
  have hη_law := hI.hasLaw_field_canonical hq
  refine { aemeasurable := hW_law.aemeasurable.prodMk hη_law.aemeasurable, map_eq := ?_ }
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hW_law.aemeasurable
    hη_law.aemeasurable).mp hI.2.1
  rw [hprod, hW_law.map_eq, hη_law.map_eq,
    Measure.map_prod_map _ _ (measurable_canonicalSKMatrix t S) (measurable_canonicalSKField q)]

/-- The canonical pair `(canonicalSKMatrix t S ∘ Prod.fst, canonicalSKField q ∘ Prod.snd)` on
`(stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n)` satisfies `IsInterpolatedSKField`. -/
theorem isInterpolatedSKField_canonical {n : ℕ} {t : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n → ℝ} (ht : 0 ≤ t) (hS : IsVarianceProfile S) (hq : ∀ i : Fin n, 0 ≤ q i) :
    IsInterpolatedSKField t S q
      ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n))
      (fun p ↦ canonicalSKMatrix t S p.1)
      (fun p ↦ canonicalSKField q p.2) := by
  have hmp₁ : MeasurePreserving Prod.fst
      ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n))
      (stdUpperGaussianMeasure n) := MeasureTheory.measurePreserving_fst
  have hmp₂ : MeasurePreserving Prod.snd
      ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n))
      (stdFieldGaussianMeasure n) := MeasureTheory.measurePreserving_snd
  have hW_base := isSKMatrix_canonicalSKMatrix ht hS
  have hSK : IsSKMatrix t S ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n))
      (fun p ↦ canonicalSKMatrix t S p.1) := by
    rw [isSKMatrix_def]
    refine ⟨inferInstance, fun p ↦ isSymm_canonicalSKMatrix t S p.1, ?_, fun i j ↦ ?_⟩
    · have hm : ∀ r : UpperTriIdx n,
          Measurable (fun g : UpperTriIdx n → ℝ ↦ canonicalSKMatrix t S g r.1.1 r.1.2) :=
        fun r ↦ (measurable_pi_apply r.1.2).comp
          ((measurable_pi_apply r.1.1).comp (measurable_canonicalSKMatrix t S))
      have h_ae : ∀ r : UpperTriIdx n,
          AEMeasurable (fun p : (UpperTriIdx n → ℝ) × (Fin n → ℝ) ↦
            canonicalSKMatrix t S p.1 r.1.1 r.1.2)
          ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n)) :=
        fun r ↦ ((hm r).comp measurable_fst).aemeasurable
      rw [iIndepFun_iff_map_fun_eq_pi_map h_ae]
      have hmap : Measure.map
          (fun p : (UpperTriIdx n → ℝ) × (Fin n → ℝ) ↦
            fun r : UpperTriIdx n ↦ canonicalSKMatrix t S p.1 r.1.1 r.1.2)
          ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n)) =
          Measure.map (fun g : UpperTriIdx n → ℝ ↦
            fun r : UpperTriIdx n ↦ canonicalSKMatrix t S g r.1.1 r.1.2)
          (stdUpperGaussianMeasure n) := by
        calc Measure.map
              ((fun g : UpperTriIdx n → ℝ ↦
                fun r : UpperTriIdx n ↦ canonicalSKMatrix t S g r.1.1 r.1.2) ∘ Prod.fst)
              ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n))
            = Measure.map (fun g ↦ fun r : UpperTriIdx n ↦ canonicalSKMatrix t S g r.1.1 r.1.2)
                (Measure.map Prod.fst
                  ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n))) :=
              (Measure.map_map (measurable_pi_iff.mpr hm) measurable_fst).symm
          _ = _ := by rw [hmp₁.map_eq]
      rw [hmap,
        (iIndepFun_iff_map_fun_eq_pi_map (fun r ↦ (hm r).aemeasurable)).mp hW_base.iIndepFun]
      refine congrArg Measure.pi (funext fun r ↦ ?_)
      symm
      calc Measure.map ((fun g ↦ canonicalSKMatrix t S g r.1.1 r.1.2) ∘ Prod.fst)
            ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n))
          = Measure.map (fun g ↦ canonicalSKMatrix t S g r.1.1 r.1.2)
              (Measure.map Prod.fst
                ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n))) :=
            (Measure.map_map (hm r) measurable_fst).symm
        _ = _ := by rw [hmp₁.map_eq]
    · have hl := hW_base.hasLaw_entry i j
      have hm_ij : Measurable (fun g : UpperTriIdx n → ℝ ↦ canonicalSKMatrix t S g i j) :=
        (measurable_pi_apply j).comp
          ((measurable_pi_apply i).comp (measurable_canonicalSKMatrix t S))
      refine { aemeasurable := (hm_ij.comp measurable_fst).aemeasurable, map_eq := ?_ }
      calc Measure.map ((fun g ↦ canonicalSKMatrix t S g i j) ∘ Prod.fst)
            ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n))
          = Measure.map (fun g ↦ canonicalSKMatrix t S g i j)
              (Measure.map Prod.fst
                ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n))) :=
            (Measure.map_map hm_ij measurable_fst).symm
        _ = gaussianReal 0 (t * S i j).toNNReal := by rw [hmp₁.map_eq, hl.map_eq]
  rw [isInterpolatedSKField_def]
  refine ⟨hSK, ?_, ?_, fun i ↦ ?_⟩
  · have hind_fst_snd : IndepFun
        (Prod.fst : (UpperTriIdx n → ℝ) × (Fin n → ℝ) → UpperTriIdx n → ℝ)
        (Prod.snd : (UpperTriIdx n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
        ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n)) := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable, hmp₁.map_eq, hmp₂.map_eq]
      change Measure.map id _ = _
      exact Measure.map_id
    exact hind_fst_snd.comp (measurable_canonicalSKMatrix t S) (measurable_canonicalSKField q)
  · have hind_base : iIndepFun (fun (i : Fin n) (ξ : Fin n → ℝ) ↦ canonicalSKField q ξ i)
        (stdFieldGaussianMeasure n) := by
      have hind_id : iIndepFun (fun (i : Fin n) (ξ : Fin n → ℝ) ↦ ξ i)
          (stdFieldGaussianMeasure n) := by
        rw [stdFieldGaussianMeasure_def]
        exact iIndepFun_pi fun _ ↦ aemeasurable_id
      simpa only [Function.comp_def, canonicalSKField_apply] using
        hind_id.comp (fun i : Fin n ↦ fun x : ℝ ↦ Real.sqrt (q i) * x)
          (fun _ ↦ measurable_const_mul _)
    have hm : ∀ i : Fin n, Measurable (fun ξ : Fin n → ℝ ↦ canonicalSKField q ξ i) :=
      fun i ↦ (measurable_pi_apply i).comp (measurable_canonicalSKField q)
    have h_ae : ∀ i : Fin n,
        AEMeasurable (fun p : (UpperTriIdx n → ℝ) × (Fin n → ℝ) ↦ canonicalSKField q p.2 i)
        ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n)) :=
      fun i ↦ ((hm i).comp measurable_snd).aemeasurable
    rw [iIndepFun_iff_map_fun_eq_pi_map h_ae]
    have hmap : Measure.map
        (fun p : (UpperTriIdx n → ℝ) × (Fin n → ℝ) ↦
          fun i : Fin n ↦ canonicalSKField q p.2 i)
        ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n)) =
        Measure.map (fun ξ : Fin n → ℝ ↦ fun i : Fin n ↦ canonicalSKField q ξ i)
        (stdFieldGaussianMeasure n) := by
      calc Measure.map ((canonicalSKField q) ∘ Prod.snd)
            ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n))
          = Measure.map (canonicalSKField q)
              (Measure.map Prod.snd
                ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n))) :=
            (Measure.map_map (measurable_canonicalSKField q) measurable_snd).symm
        _ = _ := by rw [hmp₂.map_eq]
    rw [hmap, (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hm i).aemeasurable)).mp hind_base]
    refine congrArg Measure.pi (funext fun i ↦ ?_)
    symm
    calc Measure.map ((fun ξ ↦ canonicalSKField q ξ i) ∘ Prod.snd)
          ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n))
        = Measure.map (fun ξ ↦ canonicalSKField q ξ i)
            (Measure.map Prod.snd
              ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n))) :=
          (Measure.map_map (hm i) measurable_snd).symm
      _ = _ := by rw [hmp₂.map_eq]
  · have hcoord : Measure.map (fun ξ : Fin n → ℝ ↦ ξ i) (stdFieldGaussianMeasure n) =
        gaussianReal 0 1 := by
      rw [stdFieldGaussianMeasure_def]
      exact (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).map_eq
    have hm_i : Measurable (fun ξ : Fin n → ℝ ↦ canonicalSKField q ξ i) :=
      (measurable_const_mul _).comp (measurable_pi_apply i)
    refine { aemeasurable := (hm_i.comp measurable_snd).aemeasurable, map_eq := ?_ }
    calc Measure.map (fun p : (UpperTriIdx n → ℝ) × (Fin n → ℝ) ↦ canonicalSKField q p.2 i)
          ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n))
        = Measure.map (fun ξ : Fin n → ℝ ↦ canonicalSKField q ξ i)
            (Measure.map Prod.snd
              ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n))) :=
            (Measure.map_map hm_i measurable_snd).symm
      _ = Measure.map ((fun x : ℝ ↦ Real.sqrt (q i) * x) ∘ fun ξ : Fin n → ℝ ↦ ξ i)
            (stdFieldGaussianMeasure n) := by
            rw [hmp₂.map_eq]; rfl
      _ = Measure.map (fun x : ℝ ↦ Real.sqrt (q i) * x)
            (Measure.map (fun ξ : Fin n → ℝ ↦ ξ i) (stdFieldGaussianMeasure n)) :=
            (Measure.map_map (measurable_const_mul _) (measurable_pi_apply i)).symm
      _ = gaussianReal 0 (q i).toNNReal := by
            rw [hcoord, gaussianReal_map_sqrt_mul (hq i)]

/-! ### Interpolated, reduced, and conditional Hamiltonians and Gibbs measures -/

/-- Effective external field $b_r = h + \sqrt{1 - u}\,\eta_r$ of Guerra's interpolated Hamiltonian
$H_u$ (`arxiv.tex`, lines 516--518). -/
noncomputable def interpField {n : ℕ} (u h : ℝ) (η : Fin n → ℝ) : Fin n → ℝ :=
  fun r ↦ h + Real.sqrt (1 - u) * η r

theorem interpField_def {n : ℕ} (u h : ℝ) (η : Fin n → ℝ) :
    interpField u h η = fun r ↦ h + Real.sqrt (1 - u) * η r := by rfl

@[simp]
theorem interpField_apply {n : ℕ} (u h : ℝ) (η : Fin n → ℝ) (r : Fin n) :
    interpField u h η r = h + Real.sqrt (1 - u) * η r := by rfl

/-- Guerra's interpolated Hamiltonian
$H_u(\sigma) = \frac{\sqrt{u}}{2} \sigma^\top W \sigma + h \langle \sigma, 1_n \rangle +
\sqrt{1 - u} \langle \sigma, \eta \rangle$ (`arxiv.tex`, lines 516--518). -/
noncomputable def interpHamiltonian {n : ℕ} (u : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (η : Fin n → ℝ) (σ : Fin n → Bool) : ℝ :=
  -ProbabilityTheory.isingHamiltonian (Real.sqrt u • W) (interpField u h η) σ

theorem interpHamiltonian_def {n : ℕ} (u : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (η : Fin n → ℝ) (σ : Fin n → Bool) :
    interpHamiltonian u W h η σ =
      -ProbabilityTheory.isingHamiltonian (Real.sqrt u • W) (interpField u h η) σ := by rfl

theorem interpHamiltonian_eq {n : ℕ} (u : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (η : Fin n → ℝ) (σ : Fin n → Bool) :
    interpHamiltonian u W h η σ =
      (Real.sqrt u / 2) * (∑ i : Fin n, ∑ j : Fin n, W i j * isingSpin (σ i) * isingSpin (σ j)) +
        h * (∑ i : Fin n, isingSpin (σ i)) +
        Real.sqrt (1 - u) * (∑ i : Fin n, η i * isingSpin (σ i)) := by
  rw [interpHamiltonian_def, isingHamiltonian_def]
  simp only [Matrix.smul_apply, smul_eq_mul, interpField_apply]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, Real.sqrt u * W i j * isingSpin (σ i) * isingSpin (σ j) =
      Real.sqrt u * ∑ i : Fin n, ∑ j : Fin n, W i j * isingSpin (σ i) * isingSpin (σ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i : Fin n, (h + Real.sqrt (1 - u) * η i) * isingSpin (σ i) =
      h * (∑ i : Fin n, isingSpin (σ i)) +
        Real.sqrt (1 - u) * (∑ i : Fin n, η i * isingSpin (σ i)) := by
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  rw [h1, h2]
  ring

@[simp]
theorem interpHamiltonian_one {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (η : Fin n → ℝ) (σ : Fin n → Bool) :
    interpHamiltonian 1 W h η σ = skHamiltonian W h σ := by
  rw [interpHamiltonian_def, skHamiltonian_def, interpField_def]
  simp

/-- Partition function $Z_u = \sum_{\sigma \in \Sigma_n} \exp(H_u(\sigma))$. -/
noncomputable def interpPartition {n : ℕ} (u : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (η : Fin n → ℝ) : ℝ :=
  ProbabilityTheory.isingPartition 1 (Real.sqrt u • W) (interpField u h η)

theorem interpPartition_def {n : ℕ} (u : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (η : Fin n → ℝ) :
    interpPartition u W h η =
      ProbabilityTheory.isingPartition 1 (Real.sqrt u • W) (interpField u h η) := by rfl

theorem interpPartition_pos {n : ℕ} (u : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (η : Fin n → ℝ) :
    0 < interpPartition u W h η :=
  isingPartition_pos 1 (Real.sqrt u • W) (interpField u h η)

@[simp]
theorem interpPartition_one {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η : Fin n → ℝ) :
    interpPartition 1 W h η = skPartition W h := by
  rw [interpPartition_def, skPartition_def, interpField_def]
  simp

/-- Interpolated Gibbs probability measure $G_u$ on $\Sigma_n$ (`arxiv.tex`, lines 519--521). -/
noncomputable def interpGibbsMeasure {n : ℕ} (u : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (η : Fin n → ℝ) : Measure (Fin n → Bool) :=
  ProbabilityTheory.isingGibbsMeasure 1 (Real.sqrt u • W) (interpField u h η)

theorem interpGibbsMeasure_def {n : ℕ} (u : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (η : Fin n → ℝ) :
    interpGibbsMeasure u W h η =
      ProbabilityTheory.isingGibbsMeasure 1 (Real.sqrt u • W) (interpField u h η) := by rfl

instance instIsProbabilityMeasureInterpGibbsMeasure {n : ℕ} (u : ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η : Fin n → ℝ) :
    IsProbabilityMeasure (interpGibbsMeasure u W h η) := by
  rw [interpGibbsMeasure_def]
  infer_instance

@[simp]
theorem interpGibbsMeasure_one {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η : Fin n → ℝ) :
    interpGibbsMeasure 1 W h η = skGibbsMeasure W h := by
  rw [interpGibbsMeasure_def, skGibbsMeasure_def, interpField_def]
  simp

/-- Complement index subtype $A^c = \{r \in [n] : r \notin A\}$. -/
abbrev ComplIdx {n : ℕ} (A : Finset (Fin n)) : Type :=
  {r : Fin n // r ∉ A}

/-- Reduced coupling matrix on $A^c$: $(\sqrt{u} W)|_{A^c \times A^c}$. -/
noncomputable def reducedCoupling {n : ℕ} (u : ℝ) (A : Finset (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (ComplIdx A) (ComplIdx A) ℝ :=
  Matrix.of fun r s ↦ Real.sqrt u * W r.1 s.1

@[simp]
theorem reducedCoupling_apply {n : ℕ} (u : ℝ) (A : Finset (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) (r s : ComplIdx A) :
    reducedCoupling u A W r s = Real.sqrt u * W r.1 s.1 := by rfl

/-- Reduced external field on $A^c$: $r \mapsto h + \sqrt{1 - u}\,\eta_r$. -/
noncomputable def reducedField {n : ℕ} (u : ℝ) (A : Finset (Fin n))
    (h : ℝ) (η : Fin n → ℝ) : ComplIdx A → ℝ :=
  fun r ↦ h + Real.sqrt (1 - u) * η r.1

@[simp]
theorem reducedField_apply {n : ℕ} (u : ℝ) (A : Finset (Fin n))
    (h : ℝ) (η : Fin n → ℝ) (r : ComplIdx A) :
    reducedField u A h η r = h + Real.sqrt (1 - u) * η r.1 := by rfl

/-- Reduced Hamiltonian $H_{u, (A)}(\sigma_{A^c})$ on $\{-1, +1\}^{|A^c|}$ (`arxiv.tex`,
lines 532--540). -/
noncomputable def reducedHamiltonian {n : ℕ} (u : ℝ) (A : Finset (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η : Fin n → ℝ)
    (σ : ComplIdx A → Bool) : ℝ :=
  -ProbabilityTheory.isingHamiltonian (reducedCoupling u A W) (reducedField u A h η) σ

/-- Reduced Gibbs probability measure $G_{u, (A)}$ on $\{-1, +1\}^{|A^c|}$ (`arxiv.tex`,
lines 540--545). -/
noncomputable def reducedGibbsMeasure {n : ℕ} (u : ℝ) (A : Finset (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η : Fin n → ℝ) :
    Measure (ComplIdx A → Bool) :=
  ProbabilityTheory.isingGibbsMeasure 1 (reducedCoupling u A W) (reducedField u A h η)

theorem reducedGibbsMeasure_def {n : ℕ} (u : ℝ) (A : Finset (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η : Fin n → ℝ) :
    reducedGibbsMeasure u A W h η =
      ProbabilityTheory.isingGibbsMeasure 1 (reducedCoupling u A W) (reducedField u A h η) := by
  rfl

instance instIsProbabilityMeasureReducedGibbsMeasure {n : ℕ} (u : ℝ) (A : Finset (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η : Fin n → ℝ) :
    IsProbabilityMeasure (reducedGibbsMeasure u A W h η) := by
  rw [reducedGibbsMeasure_def]
  infer_instance

theorem isingExpect_eq_fintype_sum {V : Type*} [Fintype V] [DecidableEq V] (J : Matrix V V ℝ)
    (b : V → ℝ) (f : (V → Bool) → ℝ) :
    isingExpect 1 J b f =
      (∑ σ : V → Bool, isingBoltzmannWeight 1 J b σ * f σ) /
        ∑ σ : V → Bool, isingBoltzmannWeight 1 J b σ := by
  rw [isingExpect_eq_tsum, isingPartition_eq_tsum, tsum_fintype, tsum_fintype]

/-- **Decoupling of spins in $A$**: for any coupling matrix $J$ supported on $A^c \times A^c$
(i.e. `zeroRowsCols A J`) and any field vector $b : \mathrm{Fin}\ n \to \mathbb{R}$, the spins in
$A$ factor out of the partition function and Gibbs expectation of any observable depending only on
$\sigma_{A^c}$. -/
theorem isingExpect_zeroRowsCols_eq_submatrix {n : ℕ} (A : Finset (Fin n))
    (J : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (F : (ComplIdx A → Bool) → ℝ) :
    isingExpect 1 (zeroRowsCols A J) b (fun σ ↦ F (fun r ↦ σ r.1)) =
      isingExpect 1 (Matrix.of fun (r s : ComplIdx A) ↦ J r.1 s.1)
        (fun r : ComplIdx A ↦ b r.1) F := by
  rw [isingExpect_eq_fintype_sum, isingExpect_eq_fintype_sum]
  let e : (Fin n → Bool) ≃ (ComplIdx A → Bool) × ({a : Fin n // ¬ a ∉ A} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun r : Fin n ↦ r ∉ A) (fun _ ↦ Bool)
  let J_red : Matrix (ComplIdx A) (ComplIdx A) ℝ := Matrix.of fun r s ↦ J r.1 s.1
  let b_red : ComplIdx A → ℝ := fun r ↦ b r.1
  let w_A : ({a : Fin n // ¬ a ∉ A} → Bool) → ℝ :=
    fun τ ↦ Real.exp (∑ a : {a : Fin n // ¬ a ∉ A}, b a.1 * isingSpin (τ a))
  have hfactor : ∀ p : (ComplIdx A → Bool) × ({a : Fin n // ¬ a ∉ A} → Bool),
      isingBoltzmannWeight 1 (zeroRowsCols A J) b (e.symm p) =
        isingBoltzmannWeight 1 J_red b_red p.1 * w_A p.2 := by
    intro ⟨σ₁, σ₂⟩
    rw [isingBoltzmannWeight_def, isingBoltzmannWeight_def, isingHamiltonian_def,
      isingHamiltonian_def, ← Real.exp_add]
    congr 1
    have hquad : ∑ i : Fin n, ∑ j : Fin n,
          zeroRowsCols A J i j * isingSpin (e.symm (σ₁, σ₂) i) * isingSpin (e.symm (σ₁, σ₂) j) =
        ∑ r : ComplIdx A, ∑ s : ComplIdx A, J r.1 s.1 * isingSpin (σ₁ r) * isingSpin (σ₁ s) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun i : Fin n ↦ i ∉ A)]
      have hzero_i : ∑ a : {a : Fin n // ¬ a ∉ A}, ∑ j : Fin n,
          zeroRowsCols A J a.1 j * isingSpin (e.symm (σ₁, σ₂) a.1) *
            isingSpin (e.symm (σ₁, σ₂) j) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        have ha : a.1 ∈ A := Decidable.not_not.mp a.2
        simp [zeroRowsCols_apply, ha]
      rw [hzero_i, add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j : Fin n ↦ j ∉ A)]
      have hzero_j : ∑ a : {a : Fin n // ¬ a ∉ A},
          zeroRowsCols A J r.1 a.1 * isingSpin (e.symm (σ₁, σ₂) r.1) *
            isingSpin (e.symm (σ₁, σ₂) a.1) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have ha : a.1 ∈ A := Decidable.not_not.mp a.2
        simp [zeroRowsCols_apply, ha]
      rw [hzero_j, add_zero]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [zeroRowsCols_apply_of_notMem J r.2 s.2]
      simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, r.2, s.2]
    have hlin : ∑ i : Fin n, b i * isingSpin (e.symm (σ₁, σ₂) i) =
        (∑ r : ComplIdx A, b r.1 * isingSpin (σ₁ r)) +
          ∑ a : {a : Fin n // ¬ a ∉ A}, b a.1 * isingSpin (σ₂ a) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun i : Fin n ↦ i ∉ A)]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, r.2]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, a.2]
    dsimp [J_red, b_red, w_A]
    rw [hquad, hlin]
    ring
  have hnum : (∑ σ : Fin n → Bool,
        isingBoltzmannWeight 1 (zeroRowsCols A J) b σ * F (fun r ↦ σ r.1)) =
      (∑ σ₁ : ComplIdx A → Bool, isingBoltzmannWeight 1 J_red b_red σ₁ * F σ₁) *
        ∑ σ₂ : {a : Fin n // ¬ a ∉ A} → Bool, w_A σ₂ := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp_rw [hfactor]
    have hF : ∀ σ₁ σ₂, F (fun r : ComplIdx A ↦ e.symm (σ₁, σ₂) r.1) = F σ₁ := by
      intro σ₁ σ₂
      congr 1
      ext r
      simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, r.2]
    simp_rw [hF]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ by ring
  have hden : (∑ σ : Fin n → Bool, isingBoltzmannWeight 1 (zeroRowsCols A J) b σ) =
      (∑ σ₁ : ComplIdx A → Bool, isingBoltzmannWeight 1 J_red b_red σ₁) *
        ∑ σ₂ : {a : Fin n // ¬ a ∉ A} → Bool, w_A σ₂ := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp_rw [hfactor]
    rw [Finset.sum_mul_sum]
  have hw_pos : 0 < ∑ σ₂ : {a : Fin n // ¬ a ∉ A} → Bool, w_A σ₂ :=
    Finset.sum_pos (fun σ₂ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [hnum, hden, mul_div_mul_right _ _ hw_pos.ne']

/-- Reduced magnetization vector $m_{(A)} \in [-1, 1]^n$ of $G_{u, (A)}$ (`arxiv.tex`,
lines 545--550): `0` on $A$, and $\langle \sigma_i \rangle_{u, (A)}$ for $i \notin A$. -/
noncomputable def interpCavityMag {n : ℕ} (u : ℝ) (A : Finset (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦
    if i ∈ A then 0
    else ProbabilityTheory.isingExpect 1 (Real.sqrt u • zeroRowsCols A W)
      (fun r ↦ h + Real.sqrt (1 - u) * (if r ∈ A then 0 else η r))
      (fun σ ↦ isingSpin (σ i))

theorem interpCavityMag_def {n : ℕ} (u : ℝ) (A : Finset (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η : Fin n → ℝ) (i : Fin n) :
    interpCavityMag u A W h η i =
      if i ∈ A then 0
      else ProbabilityTheory.isingExpect 1 (Real.sqrt u • zeroRowsCols A W)
        (fun r ↦ h + Real.sqrt (1 - u) * (if r ∈ A then 0 else η r))
        (fun σ ↦ isingSpin (σ i)) := by rfl

@[simp]
theorem interpCavityMag_of_mem {n : ℕ} (u : ℝ) {A : Finset (Fin n)}
    (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η : Fin n → ℝ) {i : Fin n} (hi : i ∈ A) :
    interpCavityMag u A W h η i = 0 := by
  simp [interpCavityMag_def, hi]

/-- Agreement of `interpCavityMag` with the reduced Gibbs measure $G_{u, (A)}$ on
$\{-1, +1\}^{|A^c|}$. -/
theorem interpCavityMag_eq_reduced {n : ℕ} (u : ℝ) {A : Finset (Fin n)}
    (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η : Fin n → ℝ) {i : Fin n} (hi : i ∉ A) :
    interpCavityMag u A W h η i =
      ∫ σ, isingSpin (σ ⟨i, hi⟩) ∂reducedGibbsMeasure u A W h η := by
  rw [interpCavityMag_def]
  simp only [hi, ↓reduceIte]
  have hsmul : Real.sqrt u • zeroRowsCols A W = zeroRowsCols A (Real.sqrt u • W) := by
    ext r s
    simp only [Matrix.smul_apply, zeroRowsCols_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hsmul]
  have hdec := isingExpect_zeroRowsCols_eq_submatrix A (Real.sqrt u • W)
    (fun r ↦ h + Real.sqrt (1 - u) * (if r ∈ A then 0 else η r))
    (fun σ : ComplIdx A → Bool ↦ isingSpin (σ ⟨i, hi⟩))
  rw [hdec, isingExpect_def]
  have hJ : (Matrix.of fun (r s : ComplIdx A) ↦ (Real.sqrt u • W) r.1 s.1) =
      reducedCoupling u A W := rfl
  have hb : (fun r : ComplIdx A ↦ h + Real.sqrt (1 - u) * (if r.1 ∈ A then 0 else η r.1)) =
      reducedField u A h η := by
    ext r
    simp [reducedField, r.2]
  rw [hJ, hb]
  rfl

/-- At $u = 1$, `interpCavityMag 1 A W h η` agrees with `cavityMag A W h` (`Algorithms.lean`). -/
@[simp]
theorem interpCavityMag_one {n : ℕ} (A : Finset (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η : Fin n → ℝ) :
    interpCavityMag 1 A W h η = cavityMag A W h := by
  ext i
  by_cases hi : i ∈ A
  · simp [hi]
  · simp [interpCavityMag_def, cavityMag_def, hi, skMagnetization_apply]

theorem abs_interpCavityMag_le_one {n : ℕ} (u : ℝ) (A : Finset (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η : Fin n → ℝ) (i : Fin n) :
    |interpCavityMag u A W h η i| ≤ 1 := by
  rw [interpCavityMag_def]
  split_ifs
  · simp
  · rw [isingExpect_def]
    let μ := isingGibbsMeasure 1 (Real.sqrt u • zeroRowsCols A W)
      (fun r ↦ h + Real.sqrt (1 - u) * (if r ∈ A then 0 else η r))
    calc |∫ σ : Fin n → Bool, isingSpin (σ i) ∂μ|
        ≤ ∫ σ : Fin n → Bool, |isingSpin (σ i)| ∂μ := abs_integral_le_integral_abs
      _ = 1 := by simp [μ, abs_isingSpin]

/-- Reduced spin covariance $m_{(A), ij}$ under $G_{u, (A)}$ (`0` if $i \in A$ or $j \in A$). -/
noncomputable def interpCavitySpinCov {n : ℕ} (u : ℝ) (A : Finset (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i ∈ A ∨ j ∈ A then 0
  else ProbabilityTheory.isingSpinCov 1 (Real.sqrt u • zeroRowsCols A W)
    (fun r ↦ h + Real.sqrt (1 - u) * (if r ∈ A then 0 else η r)) {i} {j}

theorem interpCavitySpinCov_eq_reduced {n : ℕ} (u : ℝ) {A : Finset (Fin n)}
    (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η : Fin n → ℝ)
    {i j : Fin n} (hi : i ∉ A) (hj : j ∉ A) :
    interpCavitySpinCov u A W h η i j =
      ProbabilityTheory.isingSpinCov 1 (reducedCoupling u A W) (reducedField u A h η)
        {⟨i, hi⟩} {⟨j, hj⟩} := by
  have hnot : ¬ (i ∈ A ∨ j ∈ A) := by push Not; exact ⟨hi, hj⟩
  have hsp1 (v : Fin n) : isingSpinProd {v} = fun σ ↦ isingSpin (σ v) :=
    funext (isingSpinProd_singleton v)
  have hsp2 (v : ComplIdx A) : isingSpinProd {v} = fun σ ↦ isingSpin (σ v) :=
    funext (isingSpinProd_singleton v)
  unfold interpCavitySpinCov
  simp only [hnot, ↓reduceIte]
  rw [isingSpinCov_def, isingSpinCov_def, hsp1 i, hsp1 j, hsp2 ⟨i, hi⟩, hsp2 ⟨j, hj⟩]
  let b₀ : Fin n → ℝ := fun r ↦ h + Real.sqrt (1 - u) * (if r ∈ A then 0 else η r)
  have hsmul : Real.sqrt u • zeroRowsCols A W = zeroRowsCols A (Real.sqrt u • W) := by
    ext r s; simp only [Matrix.smul_apply, zeroRowsCols_apply, smul_eq_mul]; split_ifs <;> ring
  have hJ : (Matrix.of fun (r s : ComplIdx A) ↦ (Real.sqrt u • W) r.1 s.1) =
      reducedCoupling u A W := rfl
  have hb : (fun r : ComplIdx A ↦ b₀ r.1) = reducedField u A h η := by
    ext r; simp [b₀, reducedField, r.2]
  rw [hsmul]
  have h1 := isingExpect_zeroRowsCols_eq_submatrix A (Real.sqrt u • W) b₀
    (fun σ : ComplIdx A → Bool ↦ isingSpin (σ ⟨i, hi⟩) * isingSpin (σ ⟨j, hj⟩))
  have h2 := isingExpect_zeroRowsCols_eq_submatrix A (Real.sqrt u • W) b₀
    (fun σ : ComplIdx A → Bool ↦ isingSpin (σ ⟨i, hi⟩))
  have h3 := isingExpect_zeroRowsCols_eq_submatrix A (Real.sqrt u • W) b₀
    (fun σ : ComplIdx A → Bool ↦ isingSpin (σ ⟨j, hj⟩))
  rw [hJ, hb] at h1 h2 h3
  exact congrArg₂ (· - ·) h1 (congrArg₂ (· * ·) h2 h3)

/-- Full interpolated magnetization $m = m_{(\emptyset)}$ under $G_u$. -/
noncomputable def interpMag {n : ℕ} (u : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (η : Fin n → ℝ) : Fin n → ℝ :=
  interpCavityMag u ∅ W h η

@[simp]
theorem interpMag_eq_cavityMag_empty {n : ℕ} (u : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (η : Fin n → ℝ) :
    interpMag u W h η = interpCavityMag u ∅ W h η := by rfl

theorem interpMag_apply {n : ℕ} (u : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (η : Fin n → ℝ) (i : Fin n) :
    interpMag u W h η i =
      ∫ σ, isingSpin (σ i) ∂interpGibbsMeasure u W h η := by
  rw [interpMag, interpCavityMag_def, interpGibbsMeasure_def, interpField_def, isingExpect_def]
  simp

/-- Full interpolated spin covariance $m_{ij} = m_{(\emptyset), ij}$ under $G_u$
(`arxiv.tex`, line 561). -/
noncomputable def interpSpinCov {n : ℕ} (u : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (η : Fin n → ℝ) (i j : Fin n) : ℝ :=
  interpCavitySpinCov u ∅ W h η i j

@[simp]
theorem interpSpinCov_eq_cavitySpinCov_empty {n : ℕ} (u : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (η : Fin n → ℝ) (i j : Fin n) :
    interpSpinCov u W h η i j = interpCavitySpinCov u ∅ W h η i j := by rfl

theorem interpSpinCov_apply {n : ℕ} (u : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (η : Fin n → ℝ) (i j : Fin n) :
    interpSpinCov u W h η i j =
      ProbabilityTheory.isingSpinCov 1 (Real.sqrt u • W) (interpField u h η) {i} {j} := by
  rw [interpSpinCov, interpCavitySpinCov, interpField_def]
  simp

/-! ### Conditional Gibbs measures $G_u(\cdot \mid \sigma_A)$, operators $\delta_i, \varepsilon_i$,
and Identity Equation (7) -/

/-- Effective field on $A^c$ of the conditional Hamiltonian $H^{[A]}_u(\sigma_{A^c})(\sigma_A)$
(`arxiv.tex`, lines 626--632):
$r \mapsto b_r + \sum_{a \in A} J_{ra} \sigma_a$ (evaluated with $J = \sqrt{u} W$ and
$b_r = h + \sqrt{1 - u}\,\eta_r$). -/
noncomputable def condField {n : ℕ} (A : Finset (Fin n)) (J : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (τ : Fin n → Bool) : ComplIdx A → ℝ :=
  fun r ↦ b r.1 + ∑ a ∈ A, J r.1 a * isingSpin (τ a)

@[simp]
theorem condField_apply {n : ℕ} (A : Finset (Fin n)) (J : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (τ : Fin n → Bool) (r : ComplIdx A) :
    condField A J b τ r = b r.1 + ∑ a ∈ A, J r.1 a * isingSpin (τ a) := by rfl

/-- Submatrix $J|_{A^c \times A^c}$ on `ComplIdx A`. -/
def submatrixCompl {n : ℕ} (A : Finset (Fin n)) (J : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (ComplIdx A) (ComplIdx A) ℝ :=
  Matrix.of fun r s ↦ J r.1 s.1

@[simp]
theorem submatrixCompl_apply {n : ℕ} (A : Finset (Fin n)) (J : Matrix (Fin n) (Fin n) ℝ)
    (r s : ComplIdx A) :
    submatrixCompl A J r s = J r.1 s.1 := by rfl

/-- Conditional Hamiltonian $H^{[A]}_u(\sigma_{A^c})(\sigma_A)$ on $\{-1, +1\}^{|A^c|}$
(`arxiv.tex`, lines 626--632). -/
noncomputable def condHamiltonian {n : ℕ} (u : ℝ) (A : Finset (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η : Fin n → ℝ)
    (τ : Fin n → Bool) (σ : ComplIdx A → Bool) : ℝ :=
  -ProbabilityTheory.isingHamiltonian (submatrixCompl A (Real.sqrt u • W))
    (condField A (Real.sqrt u • W) (interpField u h η) τ) σ

/-- Conditional Gibbs probability measure $G_u(\cdot \mid \sigma_A)$ on $\{-1, +1\}^{|A^c|}$
(`arxiv.tex`, lines 623--632). -/
noncomputable def condGibbsMeasure {n : ℕ} (u : ℝ) (A : Finset (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η : Fin n → ℝ)
    (τ : Fin n → Bool) : Measure (ComplIdx A → Bool) :=
  ProbabilityTheory.isingGibbsMeasure 1 (submatrixCompl A (Real.sqrt u • W))
    (condField A (Real.sqrt u • W) (interpField u h η) τ)

/-- Conditional spin mean $m_i^{[A]}(\sigma_A)$ for arbitrary coupling matrix $J$ and baseline
field $b$ (`0` if $i \in A$). -/
noncomputable def condMagGen {n : ℕ} (A : Finset (Fin n)) (J : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (i : Fin n) (τ : Fin n → Bool) : ℝ :=
  if hi : i ∈ A then 0
  else ProbabilityTheory.isingExpect 1 (submatrixCompl A J) (condField A J b τ)
    (fun σ ↦ isingSpin (σ ⟨i, hi⟩))

theorem condMagGen_of_notMem {n : ℕ} {A : Finset (Fin n)} (J : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) {i : Fin n} (hi : i ∉ A) (τ : Fin n → Bool) :
    condMagGen A J b i τ =
      ProbabilityTheory.isingExpect 1 (submatrixCompl A J) (condField A J b τ)
        (fun σ ↦ isingSpin (σ ⟨i, hi⟩)) := by
  simp [condMagGen, hi]

/-- Conditional spin covariance $m_{ij}^{[A]}(\sigma_A)$ for arbitrary coupling matrix $J$ and
baseline field $b$ (`0` if $i \in A$ or $j \in A$). -/
noncomputable def condSpinCovGen {n : ℕ} (A : Finset (Fin n)) (J : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (i j : Fin n) (τ : Fin n → Bool) : ℝ :=
  if hi : i ∈ A then 0
  else if hj : j ∈ A then 0
  else ProbabilityTheory.isingSpinCov 1 (submatrixCompl A J) (condField A J b τ)
    {⟨i, hi⟩} {⟨j, hj⟩}

theorem condSpinCovGen_of_notMem {n : ℕ} {A : Finset (Fin n)} (J : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) {i j : Fin n} (hi : i ∉ A) (hj : j ∉ A) (τ : Fin n → Bool) :
    condSpinCovGen A J b i j τ =
      ProbabilityTheory.isingSpinCov 1 (submatrixCompl A J) (condField A J b τ)
        {⟨i, hi⟩} {⟨j, hj⟩} := by
  simp [condSpinCovGen, hi, hj]

/-- Conditional spin mean $m_i^{[A]}(\sigma_A)$ under $G_u(\cdot \mid \sigma_A)$
(`arxiv.tex`, lines 634--639). -/
noncomputable def condMag {n : ℕ} (u : ℝ) (A : Finset (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η : Fin n → ℝ)
    (i : Fin n) (τ : Fin n → Bool) : ℝ :=
  condMagGen A (Real.sqrt u • W) (interpField u h η) i τ

/-- Conditional spin covariance $m_{ij}^{[A]}(\sigma_A)$ under $G_u(\cdot \mid \sigma_A)$
(`arxiv.tex`, lines 634--639). -/
noncomputable def condSpinCov {n : ℕ} (u : ℝ) (A : Finset (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η : Fin n → ℝ)
    (i j : Fin n) (τ : Fin n → Bool) : ℝ :=
  condSpinCovGen A (Real.sqrt u • W) (interpField u h η) i j τ

theorem condSpinCovGen_eq_reduced {n : ℕ} (u : ℝ) {A : Finset (Fin n)}
    (W : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η : Fin n → ℝ)
    {i j : Fin n} (hi : i ∉ A) (hj : j ∉ A) (τ : Fin n → Bool) :
    condSpinCovGen A (Real.sqrt u • zeroRowsCols A W)
      (fun r ↦ h + Real.sqrt (1 - u) * (if r ∈ A then 0 else η r)) i j τ =
      interpCavitySpinCov u A W h η i j := by
  rw [interpCavitySpinCov_eq_reduced u W h η hi hj]
  simp only [condSpinCovGen, hi, hj, ↓reduceDIte]
  have hJ : submatrixCompl A (Real.sqrt u • zeroRowsCols A W) = reducedCoupling u A W := by
    ext r s
    simp [submatrixCompl, reducedCoupling, zeroRowsCols_apply, r.2, s.2]
  have hb : condField A (Real.sqrt u • zeroRowsCols A W)
      (fun r ↦ h + Real.sqrt (1 - u) * (if r ∈ A then 0 else η r)) τ =
      reducedField u A h η := by
    ext r
    simp only [condField, reducedField, r.2, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
    have hsum : ∑ a ∈ A, Real.sqrt u * zeroRowsCols A W r.1 a * isingSpin (τ a) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by simp [zeroRowsCols_apply, ha]
    rw [hsum, add_zero]
  rw [hJ, hb]

/-- Discrete half-difference operator
$\delta_i f(\sigma_{A \setminus \{i\}}) = \frac{1}{2}(f(\sigma_A|_{\sigma_i = +1}) -
f(\sigma_A|_{\sigma_i = -1}))$ (`arxiv.tex`, lines 644--647). -/
noncomputable def deltaOp {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ)
    (τ : Fin n → Bool) : ℝ :=
  (1 / 2 : ℝ) * (f (Function.update τ i true) - f (Function.update τ i false))

/-- Discrete half-sum operator
$\varepsilon_i f(\sigma_{A \setminus \{i\}}) = \frac{1}{2}(f(\sigma_A|_{\sigma_i = +1}) +
f(\sigma_A|_{\sigma_i = -1}))$ (`arxiv.tex`, lines 650--653). -/
noncomputable def epsOp {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ)
    (τ : Fin n → Bool) : ℝ :=
  (1 / 2 : ℝ) * (f (Function.update τ i true) + f (Function.update τ i false))

theorem deltaOp_def {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) (τ : Fin n → Bool) :
    deltaOp i f τ =
      (1 / 2 : ℝ) * (f (Function.update τ i true) - f (Function.update τ i false)) := by rfl

theorem epsOp_def {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) (τ : Fin n → Bool) :
    epsOp i f τ =
      (1 / 2 : ℝ) * (f (Function.update τ i true) + f (Function.update τ i false)) := by rfl

theorem abs_condMagGen_le_one {n : ℕ} (A : Finset (Fin n)) (J : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (i : Fin n) (τ : Fin n → Bool) :
    |condMagGen A J b i τ| ≤ 1 := by
  simp only [condMagGen]
  split_ifs with hi
  · simp
  · rw [isingExpect_def]
    let μ := isingGibbsMeasure 1 (submatrixCompl A J) (condField A J b τ)
    calc |∫ σ : ComplIdx A → Bool, isingSpin (σ ⟨i, hi⟩) ∂μ|
        ≤ ∫ σ : ComplIdx A → Bool, |isingSpin (σ ⟨i, hi⟩)| ∂μ := abs_integral_le_integral_abs
      _ = 1 := by simp [μ, abs_isingSpin]

theorem abs_deltaOp_le {n : ℕ} (i : Fin n) {f : (Fin n → Bool) → ℝ} {M : ℝ}
    (hf : ∀ τ, |f τ| ≤ M) (τ : Fin n → Bool) :
    |deltaOp i f τ| ≤ M := by
  rw [deltaOp_def, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have h1 := hf (Function.update τ i true)
  have h2 := hf (Function.update τ i false)
  have hsub := (abs_sub (f (Function.update τ i true)) (f (Function.update τ i false))).trans
    (add_le_add h1 h2)
  linarith

theorem abs_epsOp_le {n : ℕ} (i : Fin n) {f : (Fin n → Bool) → ℝ} {M : ℝ}
    (hf : ∀ τ, |f τ| ≤ M) (τ : Fin n → Bool) :
    |epsOp i f τ| ≤ M := by
  rw [epsOp_def, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have h1 := hf (Function.update τ i true)
  have h2 := hf (Function.update τ i false)
  have hadd := (abs_add_le (f (Function.update τ i true)) (f (Function.update τ i false))).trans
    (add_le_add h1 h2)
  linarith

/-- Equivalence splitting configurations on $A^c$ into spin $\sigma_i$ ($i \notin A$) and
configurations on $(A \cup \{i\})^c$. -/
def splitComplIdxEquiv {n : ℕ} {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A) :
    (ComplIdx A → Bool) ≃ Bool × (ComplIdx (insert i A) → Bool) where
  toFun σ := (σ ⟨i, hi⟩, fun r ↦ σ ⟨r.1, fun hr ↦ r.2 (Finset.mem_insert_of_mem hr)⟩)
  invFun p r :=
    if hri : r.1 = i then p.1
    else p.2 ⟨r.1, by simp [Finset.mem_insert, hri, r.2]⟩
  left_inv σ := by
    ext r; dsimp; split_ifs with hri
    · subst hri; rfl
    · rfl
  right_inv := fun ⟨s₀, σ'⟩ ↦ by
    ext
    · simp
    · dsimp; split_ifs with hri
      · exact False.elim (‹ComplIdx (insert i A)›.2 (Finset.mem_insert.mpr (Or.inl hri)))
      · rfl

@[simp]
theorem splitComplIdxEquiv_symm_same {n : ℕ} {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A)
    (s₀ : Bool) (σ' : ComplIdx (insert i A) → Bool) :
    (splitComplIdxEquiv hi).symm (s₀, σ') ⟨i, hi⟩ = s₀ := by
  change (if hri : i = i then s₀ else _) = s₀
  simp

theorem splitComplIdxEquiv_symm_ne {n : ℕ} {A : Finset (Fin n)} {i j : Fin n}
    (hi : i ∉ A) (hj : j ∉ A) (hij : j ≠ i)
    (s₀ : Bool) (σ' : ComplIdx (insert i A) → Bool) :
    (splitComplIdxEquiv hi).symm (s₀, σ') ⟨j, hj⟩ =
      σ' ⟨j, by simp [Finset.mem_insert, hij, hj]⟩ := by
  change (if hri : j = i then s₀ else _) = _
  split_ifs with hri
  · exact False.elim (hij hri)
  · rfl

/-- Single-spin Boltzmann weight factorization along `splitComplIdxEquiv`. -/
theorem boltzmannWeight_split_spin {n : ℕ} {A : Finset (Fin n)} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsSymm) (b : Fin n → ℝ) (τ : Fin n → Bool) {i : Fin n} (hi : i ∉ A)
    (s₀ : Bool) (σ' : ComplIdx (insert i A) → Bool) :
    isingBoltzmannWeight 1 (submatrixCompl A J) (condField A J b τ)
        ((splitComplIdxEquiv hi).symm (s₀, σ')) =
      Real.exp ((1 / 2 : ℝ) * J i i + condField A J b τ ⟨i, hi⟩ * isingSpin s₀) *
        isingBoltzmannWeight 1 (submatrixCompl (insert i A) J)
          (condField (insert i A) J b (Function.update τ i s₀)) σ' := by
  let e := splitComplIdxEquiv hi
  let B := insert i A
  rw [isingBoltzmannWeight_def, isingBoltzmannWeight_def, isingHamiltonian_def,
    isingHamiltonian_def, ← Real.exp_add]
  congr 1
  let eqIdx : Option (ComplIdx B) ≃ ComplIdx A :=
    { toFun := fun
        | none => ⟨i, hi⟩
        | some r => ⟨r.1, fun hr ↦ r.2 (Finset.mem_insert_of_mem hr)⟩
      invFun := fun r ↦
        if hri : r.1 = i then none
        else some ⟨r.1, by simp [B, Finset.mem_insert, hri, r.2]⟩
      left_inv := fun
        | none => by simp
        | some r => by
            have hne : r.1 ≠ i := fun h ↦ r.2 (Finset.mem_insert.mpr (Or.inl h))
            simp [hne]
      right_inv := fun r ↦ by
        dsimp; split_ifs with hri
        · exact Subtype.ext hri.symm
        · rfl }
  have hnone_val : (eqIdx none).1 = i := rfl
  have hsome_val : ∀ r : ComplIdx B, (eqIdx (some r)).1 = r.1 := fun _ ↦ rfl
  have hspin_none : isingSpin (e.symm (s₀, σ') (eqIdx none)) = isingSpin s₀ := by
    change isingSpin (if hri : i = i then s₀ else _) = isingSpin s₀; simp
  have hspin_some : ∀ r : ComplIdx B,
      isingSpin (e.symm (s₀, σ') (eqIdx (some r))) = isingSpin (σ' r) := by
    intro r
    have hne : r.1 ≠ i := fun h ↦ r.2 (Finset.mem_insert.mpr (Or.inl h))
    change isingSpin (if hri : r.1 = i then s₀ else σ' ⟨r.1, _⟩) = isingSpin (σ' r)
    split_ifs with hri
    · exact False.elim (hne hri)
    · rfl
  have hquad : ∑ r : ComplIdx A, ∑ s : ComplIdx A,
        submatrixCompl A J r s *
          isingSpin (e.symm (s₀, σ') r) * isingSpin (e.symm (s₀, σ') s) =
      J i i + 2 * isingSpin s₀ * (∑ r : ComplIdx B, J r.1 i * isingSpin (σ' r)) +
        ∑ r : ComplIdx B, ∑ s : ComplIdx B,
          submatrixCompl B J r s * isingSpin (σ' r) * isingSpin (σ' s) := by
    rw [← Equiv.sum_comp eqIdx]
    simp_rw [← Equiv.sum_comp eqIdx]
    simp only [Fintype.sum_option, hspin_none, hspin_some, Finset.sum_add_distrib]
    have hself : submatrixCompl A J (eqIdx none) (eqIdx none) * isingSpin s₀ * isingSpin s₀ =
        J i i := by
      have hsq : isingSpin s₀ * isingSpin s₀ = 1 := by simpa [sq] using isingSpin_sq s₀
      simp only [submatrixCompl, Matrix.of_apply, hnone_val, mul_assoc, hsq, mul_one]
    have hrow : ∑ s : ComplIdx B,
          submatrixCompl A J (eqIdx none) (eqIdx (some s)) * isingSpin s₀ * isingSpin (σ' s) =
        isingSpin s₀ * ∑ s : ComplIdx B, J s.1 i * isingSpin (σ' s) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [submatrixCompl, Matrix.of_apply, hnone_val, hsome_val, hJ.apply i s.1]; ring
    have hcol : ∑ r : ComplIdx B,
          submatrixCompl A J (eqIdx (some r)) (eqIdx none) * isingSpin (σ' r) * isingSpin s₀ =
        isingSpin s₀ * ∑ r : ComplIdx B, J r.1 i * isingSpin (σ' r) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [submatrixCompl, Matrix.of_apply, hnone_val, hsome_val]; ring
    have hrest : ∑ r : ComplIdx B, ∑ s : ComplIdx B,
          submatrixCompl A J (eqIdx (some r)) (eqIdx (some s)) *
            isingSpin (σ' r) * isingSpin (σ' s) =
        ∑ r : ComplIdx B, ∑ s : ComplIdx B,
          submatrixCompl B J r s * isingSpin (σ' r) * isingSpin (σ' s) := rfl
    rw [hself, hrow, hcol, hrest]; ring
  have hlin : ∑ r : ComplIdx A, condField A J b τ r * isingSpin (e.symm (s₀, σ') r) =
      condField A J b τ ⟨i, hi⟩ * isingSpin s₀ +
        ∑ r : ComplIdx B, condField A J b τ ⟨r.1, fun hr ↦ r.2 (Finset.mem_insert_of_mem hr)⟩ *
          isingSpin (σ' r) := by
    rw [← Equiv.sum_comp eqIdx, Fintype.sum_option, hspin_none]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ by rw [hspin_some]; rfl
  have hfield_B : ∀ r : ComplIdx B,
      condField B J b (Function.update τ i s₀) r =
        condField A J b τ ⟨r.1, fun hr ↦ r.2 (Finset.mem_insert_of_mem hr)⟩ +
          J r.1 i * isingSpin s₀ := by
    intro r; simp only [condField, B, Finset.sum_insert hi, Function.update_self]
    have hsum_A : ∑ a ∈ A, J r.1 a * isingSpin (Function.update τ i s₀ a) =
        ∑ a ∈ A, J r.1 a * isingSpin (τ a) :=
      Finset.sum_congr rfl fun a ha ↦ by rw [Function.update_of_ne (fun h : a = i ↦ hi (h ▸ ha))]
    rw [hsum_A]; ring
  have hlin_B : ∑ r : ComplIdx B,
        condField B J b (Function.update τ i s₀) r * isingSpin (σ' r) =
      (∑ r : ComplIdx B,
        condField A J b τ ⟨r.1, fun hr ↦ r.2 (Finset.mem_insert_of_mem hr)⟩ * isingSpin (σ' r)) +
        isingSpin s₀ * ∑ r : ComplIdx B, J r.1 i * isingSpin (σ' r) := by
    simp_rw [hfield_B, add_mul]; rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hquad, hlin, hlin_B]; ring

/-- **Identity Equation (7)** (general coupling/field form): for any symmetric matrix $J$,
baseline field $b$, subset $A \subseteq [n]$, and distinct $i, j \notin A$,
$m_{ij}^{[A]}(\tau) = (1 - m_i^{[A]}(\tau)^2) \, \delta_i m_j^{[A \cup \{i\}]}(\tau)$. -/
theorem condSpinCovGen_eq_one_sub_sq_mul_deltaOp {n : ℕ} {A : Finset (Fin n)}
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsSymm) (b : Fin n → ℝ)
    {i j : Fin n} (hi : i ∉ A) (hj : j ∉ A) (hij : i ≠ j) (τ : Fin n → Bool) :
    condSpinCovGen A J b i j τ =
      (1 - condMagGen A J b i τ ^ 2) * deltaOp i (condMagGen (insert i A) J b j) τ := by
  have hjB : j ∉ insert i A := by simp [Finset.mem_insert, hij.symm, hj]
  simp only [condSpinCovGen, condMagGen, deltaOp_def, hi, hj, hjB, ↓reduceDIte]
  rw [isingSpinCov_def]
  simp_rw [isingExpect_eq_fintype_sum, isingSpinProd_singleton]
  let e := splitComplIdxEquiv hi
  let B := insert i A
  let c (s₀ : Bool) : ℝ :=
    Real.exp ((1 / 2 : ℝ) * J i i + condField A J b τ ⟨i, hi⟩ * isingSpin s₀)
  let Zs (s₀ : Bool) : ℝ :=
    c s₀ * ∑ σ' : ComplIdx B → Bool,
      isingBoltzmannWeight 1 (submatrixCompl B J) (condField B J b (Function.update τ i s₀)) σ'
  let Ms (s₀ : Bool) : ℝ :=
    (∑ σ' : ComplIdx B → Bool,
      isingBoltzmannWeight 1 (submatrixCompl B J) (condField B J b (Function.update τ i s₀)) σ' *
        isingSpin (σ' ⟨j, hjB⟩)) /
    (∑ σ' : ComplIdx B → Bool,
      isingBoltzmannWeight 1 (submatrixCompl B J) (condField B J b (Function.update τ i s₀)) σ')
  have hpart_pos : ∀ s₀ : Bool,
      0 < ∑ σ' : ComplIdx B → Bool,
        isingBoltzmannWeight 1 (submatrixCompl B J)
          (condField B J b (Function.update τ i s₀)) σ' :=
    fun s₀ ↦ Finset.sum_pos (fun _ _ ↦ isingBoltzmannWeight_pos _ _ _ _) Finset.univ_nonempty
  have hZs_pos : ∀ s₀ : Bool, 0 < Zs s₀ :=
    fun s₀ ↦ mul_pos (Real.exp_pos _) (hpart_pos s₀)
  have hsum_j : ∀ (s₀ : Bool) (σ' : ComplIdx B → Bool),
      e.symm (s₀, σ') ⟨j, hj⟩ = σ' ⟨j, hjB⟩ := by
    intro s₀ σ'
    change (if hri : j = i then s₀ else σ' ⟨j, _⟩) = σ' ⟨j, hjB⟩
    split_ifs with hri
    · exact False.elim (hij hri.symm)
    · rfl
  have hsum_i : ∀ (s₀ : Bool) (σ' : ComplIdx B → Bool),
      e.symm (s₀, σ') ⟨i, hi⟩ = s₀ := by
    intro s₀ σ'
    change (if hri : i = i then s₀ else _) = s₀
    simp
  have hsplit : ∀ g : (ComplIdx A → Bool) → ℝ,
      (∑ σ : ComplIdx A → Bool,
        isingBoltzmannWeight 1 (submatrixCompl A J) (condField A J b τ) σ * g σ) =
      c true * (∑ σ' : ComplIdx B → Bool,
        isingBoltzmannWeight 1 (submatrixCompl B J)
          (condField B J b (Function.update τ i true)) σ' * g (e.symm (true, σ'))) +
      c false * (∑ σ' : ComplIdx B → Bool,
        isingBoltzmannWeight 1 (submatrixCompl B J)
          (condField B J b (Function.update τ i false)) σ' * g (e.symm (false, σ'))) := by
    intro g
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ' _ ↦ ?_
      rw [boltzmannWeight_split_spin hJ b τ hi true σ']
      dsimp [c]; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ' _ ↦ ?_
      rw [boltzmannWeight_split_spin hJ b τ hi false σ']
      dsimp [c]; ring
  have hden : (∑ σ : ComplIdx A → Bool,
        isingBoltzmannWeight 1 (submatrixCompl A J) (condField A J b τ) σ) =
      Zs true + Zs false := by
    simpa [Zs] using hsplit (fun _ ↦ 1)
  have hnum_i : (∑ σ : ComplIdx A → Bool,
        isingBoltzmannWeight 1 (submatrixCompl A J) (condField A J b τ) σ *
          isingSpin (σ ⟨i, hi⟩)) =
      Zs true - Zs false := by
    rw [hsplit (fun σ ↦ isingSpin (σ ⟨i, hi⟩))]
    simp_rw [hsum_i, isingSpin_true, isingSpin_false, mul_one, mul_neg, Finset.sum_neg_distrib]
    dsimp [Zs]
    ring
  have hnum_Ms : ∀ s₀ : Bool,
      c s₀ * (∑ σ' : ComplIdx B → Bool,
        isingBoltzmannWeight 1 (submatrixCompl B J) (condField B J b (Function.update τ i s₀)) σ' *
          isingSpin (σ' ⟨j, hjB⟩)) = Zs s₀ * Ms s₀ := by
    intro s₀
    dsimp [Zs, Ms]
    rw [mul_assoc, mul_div_cancel₀ _ (hpart_pos s₀).ne']
  have hnum_j : (∑ σ : ComplIdx A → Bool,
        isingBoltzmannWeight 1 (submatrixCompl A J) (condField A J b τ) σ *
          isingSpin (σ ⟨j, hj⟩)) =
      Zs true * Ms true + Zs false * Ms false := by
    rw [hsplit (fun σ ↦ isingSpin (σ ⟨j, hj⟩))]
    simp_rw [hsum_j]
    rw [hnum_Ms true, hnum_Ms false]
  have hnum_ij : (∑ σ : ComplIdx A → Bool,
        isingBoltzmannWeight 1 (submatrixCompl A J) (condField A J b τ) σ *
          (isingSpin (σ ⟨i, hi⟩) * isingSpin (σ ⟨j, hj⟩))) =
      Zs true * Ms true - Zs false * Ms false := by
    rw [hsplit (fun σ ↦ isingSpin (σ ⟨i, hi⟩) * isingSpin (σ ⟨j, hj⟩))]
    simp_rw [hsum_i, hsum_j, isingSpin_true, isingSpin_false, one_mul, neg_mul, one_mul, mul_neg,
      Finset.sum_neg_distrib, mul_neg]
    rw [hnum_Ms true, hnum_Ms false]
    ring
  rw [hden, hnum_i, hnum_j, hnum_ij]
  change (Zs true * Ms true - Zs false * Ms false) / (Zs true + Zs false) -
      ((Zs true - Zs false) / (Zs true + Zs false)) *
        ((Zs true * Ms true + Zs false * Ms false) / (Zs true + Zs false)) =
    (1 - ((Zs true - Zs false) / (Zs true + Zs false)) ^ 2) *
      ((1 / 2 : ℝ) * (Ms true - Ms false))
  have hZne : Zs true + Zs false ≠ 0 := (add_pos (hZs_pos true) (hZs_pos false)).ne'
  field_simp [hZne]
  ring

/-- **Identity Equation (7)** (`arxiv.tex`, lines 656--660): for $i, j \notin A$ with
$i \neq j$ and symmetric $W$,
$m_{ij}^{[A]} = (1 - (m_i^{[A]})^2) \, \delta_i m_j^{[A \cup \{i\}]}$. -/
theorem condSpinCov_eq_one_sub_sq_mul_deltaOp {n : ℕ} (u : ℝ) {A : Finset (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (h : ℝ) (η : Fin n → ℝ)
    {i j : Fin n} (hi : i ∉ A) (hj : j ∉ A) (hij : i ≠ j) (τ : Fin n → Bool) :
    condSpinCov u A W h η i j τ =
      (1 - condMag u A W h η i τ ^ 2) * deltaOp i (condMag u (insert i A) W h η j) τ := by
  exact condSpinCovGen_eq_one_sub_sq_mul_deltaOp (hW.smul (Real.sqrt u)) (interpField u h η)
    hi hj hij τ

/-! ### Smoothness and 1st/2nd derivatives of 1D spin-tilted Boltzmann expectations -/

/-- Partition function of a finite Boltzmann family $H_0(\sigma) + x \epsilon(\sigma)$. -/
noncomputable def gibbsTiltPartition {V : Type*} [Fintype V] [DecidableEq V]
    (H₀ ε : (V → Bool) → ℝ) (x : ℝ) : ℝ :=
  ∑ σ : V → Bool, Real.exp (H₀ σ + x * ε σ)

theorem gibbsTiltPartition_def {V : Type*} [Fintype V] [DecidableEq V]
    (H₀ ε : (V → Bool) → ℝ) (x : ℝ) :
    gibbsTiltPartition H₀ ε x = ∑ σ : V → Bool, Real.exp (H₀ σ + x * ε σ) := by rfl

/-- Expectation $\langle g \rangle_x$ under the tilted Boltzmann weights
$\exp(H_0(\sigma) + x \epsilon(\sigma))$. -/
noncomputable def gibbsTiltExpect {V : Type*} [Fintype V] [DecidableEq V]
    (H₀ ε : (V → Bool) → ℝ) (x : ℝ) (g : (V → Bool) → ℝ) : ℝ :=
  (∑ σ : V → Bool, Real.exp (H₀ σ + x * ε σ) * g σ) / gibbsTiltPartition H₀ ε x

theorem gibbsTiltExpect_def {V : Type*} [Fintype V] [DecidableEq V]
    (H₀ ε : (V → Bool) → ℝ) (x : ℝ) (g : (V → Bool) → ℝ) :
    gibbsTiltExpect H₀ ε x g =
      (∑ σ : V → Bool, Real.exp (H₀ σ + x * ε σ) * g σ) / gibbsTiltPartition H₀ ε x := by rfl

theorem gibbsTiltPartition_pos {V : Type*} [Fintype V] [DecidableEq V]
    (H₀ ε : (V → Bool) → ℝ) (x : ℝ) :
    0 < gibbsTiltPartition H₀ ε x :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (Finset.univ_nonempty (α := V → Bool))

theorem abs_gibbsTiltExpect_le {V : Type*} [Fintype V] [DecidableEq V]
    (H₀ ε : (V → Bool) → ℝ) (x : ℝ) {g : (V → Bool) → ℝ} {M : ℝ}
    (hg : ∀ σ, |g σ| ≤ M) :
    |gibbsTiltExpect H₀ ε x g| ≤ M := by
  rw [gibbsTiltExpect, abs_div, abs_of_pos (gibbsTiltPartition_pos H₀ ε x),
    div_le_iff₀ (gibbsTiltPartition_pos H₀ ε x)]
  calc |∑ σ : V → Bool, Real.exp (H₀ σ + x * ε σ) * g σ|
      ≤ ∑ σ : V → Bool, |Real.exp (H₀ σ + x * ε σ) * g σ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ : V → Bool, Real.exp (H₀ σ + x * ε σ) * M := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hg σ) (Real.exp_pos _).le
    _ = M * gibbsTiltPartition H₀ ε x := by
        rw [gibbsTiltPartition, ← Finset.sum_mul, mul_comm]

theorem hasDerivAt_gibbsTiltPartition {V : Type*} [Fintype V] [DecidableEq V]
    (H₀ ε : (V → Bool) → ℝ) (x : ℝ) :
    HasDerivAt (gibbsTiltPartition H₀ ε)
      (∑ σ : V → Bool, Real.exp (H₀ σ + x * ε σ) * ε σ) x := by
  unfold gibbsTiltPartition
  refine HasDerivAt.fun_sum fun σ _ ↦ ?_
  have hlin : HasDerivAt (fun y : ℝ ↦ H₀ σ + y * ε σ) (ε σ) x := by
    simpa using ((hasDerivAt_id x).mul_const (ε σ)).const_add (H₀ σ)
  exact hlin.exp

theorem hasDerivAt_log_gibbsTiltPartition {V : Type*} [Fintype V] [DecidableEq V]
    (H₀ ε : (V → Bool) → ℝ) (x : ℝ) :
    HasDerivAt (fun y ↦ Real.log (gibbsTiltPartition H₀ ε y))
      (gibbsTiltExpect H₀ ε x ε) x := by
  have hd := (hasDerivAt_gibbsTiltPartition H₀ ε x).log (gibbsTiltPartition_pos H₀ ε x).ne'
  simpa only [gibbsTiltExpect, div_eq_mul_inv, mul_comm] using hd

theorem hasDerivAt_gibbsTiltExpect {V : Type*} [Fintype V] [DecidableEq V]
    (H₀ ε : (V → Bool) → ℝ) (g : (V → Bool) → ℝ) (x : ℝ) :
    HasDerivAt (fun y ↦ gibbsTiltExpect H₀ ε y g)
      (gibbsTiltExpect H₀ ε x (fun σ ↦ g σ * ε σ) -
        gibbsTiltExpect H₀ ε x g * gibbsTiltExpect H₀ ε x ε) x := by
  have hnum : HasDerivAt (fun y : ℝ ↦ ∑ σ : V → Bool, Real.exp (H₀ σ + y * ε σ) * g σ)
      (∑ σ : V → Bool, Real.exp (H₀ σ + x * ε σ) * (g σ * ε σ)) x := by
    refine HasDerivAt.fun_sum fun σ _ ↦ ?_
    have hlin : HasDerivAt (fun y : ℝ ↦ H₀ σ + y * ε σ) (ε σ) x := by
      simpa using ((hasDerivAt_id x).mul_const (ε σ)).const_add (H₀ σ)
    convert (hlin.exp).mul_const (g σ) using 1
    ring
  have hden := hasDerivAt_gibbsTiltPartition H₀ ε x
  have hZ := (gibbsTiltPartition_pos H₀ ε x).ne'
  unfold gibbsTiltExpect
  convert hnum.fun_div hden hZ using 1
  field_simp [hZ]

theorem hasDerivAt_gibbsTiltCov_of_sq_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (H₀ ε : (V → Bool) → ℝ) (hε : ∀ σ, ε σ ^ 2 = 1) (g : (V → Bool) → ℝ) (x : ℝ) :
    HasDerivAt (fun y ↦ gibbsTiltExpect H₀ ε y (fun σ ↦ g σ * ε σ) -
        gibbsTiltExpect H₀ ε y g * gibbsTiltExpect H₀ ε y ε)
      (-2 * gibbsTiltExpect H₀ ε x ε *
        (gibbsTiltExpect H₀ ε x (fun σ ↦ g σ * ε σ) -
          gibbsTiltExpect H₀ ε x g * gibbsTiltExpect H₀ ε x ε)) x := by
  have hge := hasDerivAt_gibbsTiltExpect H₀ ε (fun σ ↦ g σ * ε σ) x
  have hg := hasDerivAt_gibbsTiltExpect H₀ ε g x
  have he := hasDerivAt_gibbsTiltExpect H₀ ε ε x
  have hge_sq : (fun σ ↦ g σ * ε σ * ε σ) = g := by
    ext σ; rw [mul_assoc, ← sq, hε σ, mul_one]
  have he_sq : (fun σ ↦ ε σ * ε σ) = fun _ ↦ (1 : ℝ) := by
    ext σ; rw [← sq, hε σ]
  have hexp_one : gibbsTiltExpect H₀ ε x (fun _ ↦ (1 : ℝ)) = 1 := by
    simp only [gibbsTiltExpect, mul_one]
    exact div_self (gibbsTiltPartition_pos H₀ ε x).ne'
  rw [hge_sq] at hge
  rw [he_sq, hexp_one] at he
  convert hge.sub (hg.mul he) using 1
  ring

/-! ### Quadratic-time Gronwall bound and coordinatewise product-Gaussian IBP -/

/-- Elementary MVT Gronwall bound for $\varphi'(s) \le 2 s (\alpha_0 + R M + R \varphi(s))$ on
$[0, 1]$ with $\varphi(0) = 0$: avoids dividing by $R$ (valid for all $R \ge 0$). -/
theorem quad_linear_gronwall_bound {φ φ' : ℝ → ℝ} {α₀ R M : ℝ}
    (hα₀ : 0 ≤ α₀) (hR : 0 ≤ R) (hφ0 : φ 0 = 0)
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hderiv : ∀ s ∈ Set.Ioo 0 1, HasDerivAt φ (φ' s) s)
    (hineq : ∀ s ∈ Set.Ioo 0 1, φ' s ≤ 2 * s * (α₀ + R * M + R * φ s)) :
    φ 1 ≤ Real.exp R * α₀ + (Real.exp R - 1) * M := by
  let G : ℝ → ℝ := fun s ↦ Real.exp (-R * s ^ 2) * (φ s + M) - α₀ * s ^ 2
  let G' : ℝ → ℝ := fun s ↦
    Real.exp (-R * s ^ 2) * (φ' s - 2 * R * s * (φ s + M)) - 2 * α₀ * s
  have hG_cont : ContinuousOn G (Set.Icc 0 1) := by
    refine ContinuousOn.sub ?_ ((continuous_const.mul (continuous_pow 2)).continuousOn)
    exact (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousOn.mul
      (hcont.add continuousOn_const)
  have hG_deriv : ∀ s ∈ Set.Ioo 0 1, HasDerivAt G (G' s) s := by
    intro s hs
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-R * x ^ 2))
        (Real.exp (-R * s ^ 2) * (-R * (2 * s))) s :=
      (hsq.const_mul (-R)).exp
    have hprod := hexp.mul ((hderiv s hs).add (hasDerivAt_const s M))
    have hsub := hprod.sub (hsq.const_mul α₀)
    convert hsub using 1
    dsimp [G']
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G G' zero_lt_one hG_cont hG_deriv
  have hc_pos : 0 < c := hc.1
  have hGc_nonpos : G' c ≤ 0 := by
    dsimp [G']
    have h1 : φ' c - 2 * R * c * (φ c + M) ≤ 2 * α₀ * c := by linarith [hineq c hc]
    have hexp_ge : 1 ≤ Real.exp (R * c ^ 2) :=
      Real.one_le_exp (mul_nonneg hR (sq_nonneg c))
    have h2 : Real.exp (-R * c ^ 2) * (φ' c - 2 * R * c * (φ c + M)) ≤
        Real.exp (-R * c ^ 2) * (2 * α₀ * c * Real.exp (R * c ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact h1.trans (le_mul_of_one_le_right (by positivity) hexp_ge)
    have hcancel : Real.exp (-R * c ^ 2) * (2 * α₀ * c * Real.exp (R * c ^ 2)) = 2 * α₀ * c := by
      calc Real.exp (-R * c ^ 2) * (2 * α₀ * c * Real.exp (R * c ^ 2))
          = 2 * α₀ * c * (Real.exp (-R * c ^ 2) * Real.exp (R * c ^ 2)) := by ring
        _ = 2 * α₀ * c * Real.exp (-R * c ^ 2 + R * c ^ 2) := by rw [← Real.exp_add]
        _ = 2 * α₀ * c := by simp
    linarith
  have hG1_le : G 1 ≤ G 0 := by
    have : G 1 - G 0 = G' c := by linarith [hslope]
    linarith
  have hG0 : G 0 = M := by simp [G, hφ0]
  have hG1 : G 1 = Real.exp (-R) * (φ 1 + M) - α₀ := by simp [G]
  have hmul : Real.exp R * (Real.exp (-R) * (φ 1 + M)) ≤ Real.exp R * (α₀ + M) := by
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos R).le
    linarith
  have hcancel1 : Real.exp R * (Real.exp (-R) * (φ 1 + M)) = φ 1 + M := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  linarith

/-- Coordinate $|g_r|$ is integrable under a finite product of standard Gaussian measures. -/
theorem integrable_pi_gaussianReal_abs_coord {ι : Type*} [Fintype ι] (r : ι) :
    Integrable (fun g : ι → ℝ ↦ |g r|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) r
  have hint : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 1) :=
    TauCeti.Probability.integrable_abs_gaussianReal 0 1
  exact hmp.integrable_comp_of_integrable hint

/-- Coordinatewise Gaussian integration by parts on `Measure.pi (fun _ : ι ↦ gaussianReal 0 1)`. -/
theorem integral_pi_gaussianReal_mul_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι) {F F' : (ι → ℝ) → ℝ} {A B : ℝ}
    (hF_meas : Measurable F) (hF'_meas : Measurable F')
    (hF_bdd : ∀ g, |F g| ≤ A) (hF'_bdd : ∀ g, |F' g| ≤ B)
    (hderiv : ∀ (g : ι → ℝ) (x : ℝ),
      HasDerivAt (fun y ↦ F (Function.update g r y)) (F' (Function.update g r x)) x) :
    ∫ g, g r * F g ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ g, F' g ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨r⟩).ne'
  let f : Fin (m + 1) ≃ ι := (Fintype.equivFinOfCardEq hm).symm
  let i₀ : Fin (m + 1) := f.symm r
  have hfi₀ : f i₀ = r := f.apply_symm_apply r
  let μ_ι : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let μ_fin : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1
  let ν : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let e₁ : (Fin (m + 1) → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) f
  let e₂ : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i₀
  let e : (ι → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) := e₁.symm.trans e₂
  have hmp₁ : MeasurePreserving e₁ μ_fin μ_ι :=
    measurePreserving_piCongrLeft (fun _ : ι ↦ gaussianReal 0 1) f
  have hmp₂ : MeasurePreserving e₂ μ_fin ((gaussianReal 0 1).prod ν) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) i₀
  have hmp : MeasurePreserving e μ_ι ((gaussianReal 0 1).prod ν) :=
    (hmp₁.symm e₁).trans hmp₂
  have he_eval : ∀ x : ℝ, ∀ y : Fin m → ℝ, (e.symm (x, y)) r = x := by
    intro x y
    have h1 : (e₁ (e₂.symm (x, y))) (f i₀) = (e₂.symm (x, y)) i₀ :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι ↦ ℝ) f (e₂.symm (x, y)) i₀
    rw [← hfi₀]
    change (e₁ (e₂.symm (x, y))) (f i₀) = x
    rw [h1, MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
  have he_upd : ∀ x' : ℝ, ∀ y : Fin m → ℝ,
      e.symm (x', y) = Function.update (e.symm (0, y)) r x' := by
    intro x' y
    ext j
    by_cases hj : j = r
    · subst hj
      rw [Function.update_self, he_eval x' y]
    · rw [Function.update_of_ne hj]
      obtain ⟨k, rfl⟩ := f.surjective j
      have hk : k ≠ i₀ := fun h ↦ hj (by rw [h, hfi₀])
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
      change (e₁ (e₂.symm (x', y))) (f (i₀.succAbove l)) =
        (e₁ (e₂.symm (0, y))) (f (i₀.succAbove l))
      rw [MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply,
        MeasurableEquiv.piFinSuccAbove_symm_apply]
      simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]
  have hint_lhs_ι : Integrable (fun g : ι → ℝ ↦ g r * F g) μ_ι := by
    refine ((integrable_pi_gaussianReal_abs_coord r).mul_const (max A 0)).mono'
      ((measurable_pi_apply r).mul hF_meas).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun g ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left ((hF_bdd g).trans (le_max_left A 0)) (abs_nonneg _)
  have hint_rhs_ι : Integrable F' μ_ι :=
    Integrable.of_bound hF'_meas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun g ↦ by simpa [Real.norm_eq_abs] using hF'_bdd g)
  have hint_lhs : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ (e.symm p) r * F (e.symm p))
      ((gaussianReal 0 1).prod ν) :=
    (hmp.symm e).integrable_comp_of_integrable hint_lhs_ι
  have hint_rhs : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ F' (e.symm p))
      ((gaussianReal 0 1).prod ν) :=
    (hmp.symm e).integrable_comp_of_integrable hint_rhs_ι
  rw [← (hmp.symm e).integral_comp' (fun g ↦ g r * F g),
    ← (hmp.symm e).integral_comp' F',
    integral_prod_symm _ hint_lhs, integral_prod_symm _ hint_rhs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  let fy : ℝ → ℝ := fun x ↦ F (e.symm (x, y))
  have hfy_deriv : ∀ x : ℝ, HasDerivAt fy (F' (e.symm (x, y))) x := by
    intro x
    have h0 := hderiv (e.symm (0, y)) x
    have hfn : (fun z ↦ F (Function.update (e.symm (0, y)) r z)) = fy :=
      funext fun z ↦ congrArg F (he_upd z y).symm
    rwa [hfn, ← he_upd x y] at h0
  have hfy_diff : Differentiable ℝ fy := fun x ↦ (hfy_deriv x).differentiableAt
  have hfy_eq_deriv : deriv fy = fun x ↦ F' (e.symm (x, y)) :=
    funext fun x ↦ (hfy_deriv x).deriv
  have hint_1d_lhs : Integrable (fun x : ℝ ↦ x * fy x) (gaussianReal 0 1) := by
    refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).mul_const (max A 0)).mono'
      (measurable_id.mul hfy_diff.continuous.measurable).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left ((hF_bdd (e.symm (x, y))).trans (le_max_left A 0))
      (abs_nonneg _)
  have hint_1d_rhs : Integrable (deriv fy) (gaussianReal 0 1) := by
    refine Integrable.of_bound (measurable_deriv fy).aestronglyMeasurable B ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [hfy_eq_deriv, Real.norm_eq_abs]
    exact hF'_bdd (e.symm (x, y))
  simp_rw [he_eval _ y]
  calc ∫ x : ℝ, x * fy x ∂gaussianReal 0 1
      = ∫ x : ℝ, deriv fy x ∂gaussianReal 0 1 :=
        TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal fy hfy_diff
          hint_1d_lhs hint_1d_rhs
    _ = ∫ x : ℝ, F' (e.symm (x, y)) ∂gaussianReal 0 1 := by simp_rw [hfy_eq_deriv]

/-! ### Off-diagonal upper-triangular coordinate map and cavity row-scaling operator -/

/-- Canonical upper-triangular index unordered-pair `{a, b}` for distinct `a, b : Fin n`. -/
def upperIdxPair {n : ℕ} {a b : Fin n} (hab : a ≠ b) : UpperTriIdx n :=
  if hlt : a < b then ⟨(a, b), hlt⟩
  else ⟨(b, a), lt_of_le_of_ne (not_lt.mp hlt) hab.symm⟩

theorem upperIdxPair_symm {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    upperIdxPair hab.symm = upperIdxPair hab := by
  unfold upperIdxPair
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hn : ¬ b < a := lt_asymm hlt
    simp [hlt, hn]
  · exact False.elim (hab rfl)
  · have hn : ¬ a < b := lt_asymm hgt
    simp [hgt, hn]

theorem upperIdxPair_eq_iff {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    upperIdxPair hab = upperIdxPair hcd ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold upperIdxPair
  split_ifs with h1 h2 h2
  · simp only [Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl⟩
      · exact False.elim (lt_asymm h1 h2)
  · simp only [Subtype.mk.injEq, Prod.mk.injEq]
    have hgt : d < c := lt_of_le_of_ne (not_lt.mp h2) hcd.symm
    constructor
    · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact False.elim (lt_asymm h1 hgt)
      · exact ⟨rfl, rfl⟩
  · simp only [Subtype.mk.injEq, Prod.mk.injEq]
    have hgt : b < a := lt_of_le_of_ne (not_lt.mp h1) hab.symm
    constructor
    · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact False.elim (lt_asymm h2 hgt)
      · exact ⟨rfl, rfl⟩
  · simp only [Subtype.mk.injEq, Prod.mk.injEq]
    have hgt1 : b < a := lt_of_le_of_ne (not_lt.mp h1) hab.symm
    have hgt2 : d < c := lt_of_le_of_ne (not_lt.mp h2) hcd.symm
    constructor
    · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl⟩
      · exact False.elim (lt_asymm hgt1 hgt2)

theorem canonicalSKMatrix_apply_ne {n : ℕ} (t : ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (g : UpperTriIdx n → ℝ) {a b : Fin n} (hab : a ≠ b) :
    canonicalSKMatrix t S g a b = Real.sqrt (t * S a b) * g (upperIdxPair hab) := by
  unfold upperIdxPair
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · simp [hlt]
  · exact False.elim (hab rfl)
  · have hn : ¬ a < b := lt_asymm hgt
    simp [hn, hgt, hS.apply b a]

/-- Scales entries of $M$ in row/column $i$ outside $B$ by $\theta$, leaving all other entries
unchanged. -/
def scaleRowOutside {n : ℕ} (B : Finset (Fin n)) (i : Fin n)
    (θ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a c ↦
    if (a = i ∧ c ∉ B) ∨ (c = i ∧ a ∉ B) then θ * M a c else M a c

@[simp]
theorem scaleRowOutside_apply {n : ℕ} (B : Finset (Fin n)) (i : Fin n)
    (θ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (a c : Fin n) :
    scaleRowOutside B i θ M a c =
      if (a = i ∧ c ∉ B) ∨ (c = i ∧ a ∉ B) then θ * M a c else M a c := by rfl

theorem isSymm_scaleRowOutside {n : ℕ} (B : Finset (Fin n)) (i : Fin n)
    (θ : ℝ) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    (scaleRowOutside B i θ M).IsSymm := by
  ext a c
  simp only [Matrix.transpose_apply, scaleRowOutside_apply, hM.apply c a]
  by_cases h : (c = i ∧ a ∉ B) ∨ (a = i ∧ c ∉ B)
  · have h' : (a = i ∧ c ∉ B) ∨ (c = i ∧ a ∉ B) := h.symm
    simp [h, h']
  · have h' : ¬ ((a = i ∧ c ∉ B) ∨ (c = i ∧ a ∉ B)) := fun hc ↦ h hc.symm
    simp [h, h']

theorem isVarianceProfile_scaleRowOutside {n : ℕ} (B : Finset (Fin n)) (i : Fin n)
    {θ : ℝ} (hθ : 0 ≤ θ) {V : Matrix (Fin n) (Fin n) ℝ} (hV : IsVarianceProfile V) :
    IsVarianceProfile (scaleRowOutside B i θ V) := by
  rw [isVarianceProfile_iff]
  refine ⟨isSymm_scaleRowOutside B i θ hV.isSymm, fun a c ↦ ?_, fun a ↦ ?_⟩
  · rw [scaleRowOutside_apply]
    split_ifs
    · exact mul_nonneg hθ (hV.nonneg a c)
    · exact hV.nonneg a c
  · rw [scaleRowOutside_apply, hV.diag_zero a, mul_zero, ite_self]

theorem scaleRowOutside_le {n : ℕ} (B : Finset (Fin n)) (i : Fin n)
    {θ : ℝ} (hθ₁ : θ ≤ 1) {V : Matrix (Fin n) (Fin n) ℝ} (hV : IsVarianceProfile V)
    (a c : Fin n) :
    scaleRowOutside B i θ V a c ≤ V a c := by
  rw [scaleRowOutside_apply]
  split_ifs
  · exact mul_le_of_le_one_left (hV.nonneg a c) hθ₁
  · exact le_rfl

theorem canonicalSKMatrix_scaleRowOutside_sq {n : ℕ} (B : Finset (Fin n)) (i : Fin n)
    {s : ℝ} (hs : 0 ≤ s) {V : Matrix (Fin n) (Fin n) ℝ} (hV : IsVarianceProfile V)
    (g : UpperTriIdx n → ℝ) :
    canonicalSKMatrix 1 (scaleRowOutside B i (s ^ 2) V) g =
      scaleRowOutside B i s (canonicalSKMatrix 1 V g) := by
  ext a c
  rcases eq_or_ne a c with rfl | hac
  · simp [scaleRowOutside_apply]
  · rw [canonicalSKMatrix_apply_ne 1 (isSymm_scaleRowOutside B i (s ^ 2) hV.isSymm) g hac,
      scaleRowOutside_apply, scaleRowOutside_apply,
      canonicalSKMatrix_apply_ne 1 hV.isSymm g hac]
    split_ifs
    · rw [one_mul, one_mul, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs, mul_assoc]
    · rfl

end Papers.arxiv_2604_25535

