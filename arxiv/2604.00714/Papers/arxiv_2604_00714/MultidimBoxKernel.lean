module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2604_00714.CauchyFunctional

import PaperLib.Analysis.LaplaceTransform.Quadrant.Defs
import PaperLib.Analysis.LaplaceTransform.Quadrant.Monomial
import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Multidimensional Boxes, Causal Convolutions, Polynomial Density, and Orthant Laplace Uniqueness

This module establishes the multidimensional box geometry, causal box convolutions, separable
Riemann–Liouville fractional kernels, Stone–Weierstrass polynomial and normalized monomial density,
multidimensional indefinite-integral injectivity on downward-closed open subsets, and multivariate
orthant Laplace uniqueness for *Characterizations of fractional operators via integral transforms*
(`arXiv:2604.00714v2`) by Daniel Cao Labora and Marc Jornet, proved in Lean with standard axioms:

1. **Multidimensional boxes and product-measure bridges**: open boxes `openBox`, closed boxes
   `closedBox`, boundary-null measure equality `volume_restrict_openBox_eq_closedBox`, canonical
   basis vectors `stdBasisVec`, and the all-ones vector `onesVec`.
2. **Causal box convolution and multivariate Riemann–Liouville kernels**: `boxConv`, symmetry at
   the origin, almost-everywhere associativity, the $\mathrm{L}^1$ Young inequality, the separable
   fractional kernel `multidimRLKernel` with its integrability and Euler Beta semigroup identity,
   and Lebesgue-differentiation injectivity `ae_eq_zero_of_boxConv_onesVec_eq_zero_on` of
   indefinite box integration on downward-closed open subsets.
3. **Multivariate polynomial and monomial density**: Stone–Weierstrass density of multivariate
   polynomials `mvPolyToCont` and normalized monomial kernels `multidimMonomialCont` in
   $C([0, T], \mathbb{R})$.
4. **Multivariate orthant Laplace transform and Lerch uniqueness**: `orthantLaplace`,
   `OrthantLaplaceIntegrableAt`, integer-shift uniqueness `ae_eq_zero_of_orthantLaplace_eq_zero_nat`
   and cone uniqueness `ae_eq_of_orthantLaplace_eq` on `posOrthant n`, together with the orthant
   Laplace transform of `multidimRLKernel` and causal box convolutions.

## Main declarations

- `Papers.arxiv_2604_00714.openBox`, `Papers.arxiv_2604_00714.closedBox`,
  `Papers.arxiv_2604_00714.volume_restrict_openBox_eq_closedBox`,
  `Papers.arxiv_2604_00714.stdBasisVec`, `Papers.arxiv_2604_00714.onesVec`
- `Papers.arxiv_2604_00714.boxConv`, `Papers.arxiv_2604_00714.multidimRLKernel`,
  `Papers.arxiv_2604_00714.ae_eq_zero_of_boxConv_onesVec_eq_zero_on`
- `Papers.arxiv_2604_00714.mvPolyToCont`, `Papers.arxiv_2604_00714.multidimMonomialCont`,
  `Papers.arxiv_2604_00714.multidimMonomialCont_span_topologicalClosure`
- `Papers.arxiv_2604_00714.orthantLaplace`,
  `Papers.arxiv_2604_00714.OrthantLaplaceIntegrableAt`,
  `Papers.arxiv_2604_00714.ae_eq_zero_of_orthantLaplace_eq_zero_nat`,
  `Papers.arxiv_2604_00714.ae_eq_of_orthantLaplace_eq`,
  `Papers.arxiv_2604_00714.orthantLaplace_multidimRLKernel`,
  `Papers.arxiv_2604_00714.orthantLaplace_boxConv_zero`

## Source correspondence

In `main.tex`:
- Section 3 (multidimensional Riemann–Liouville kernels, multivariate polynomial density, and
  injectivity of $I^{\bar{1}}$).
- Section 5 (multidimensional Riemann–Liouville kernels, orthant Laplace transforms, causal box
  convolutions, and Lerch uniqueness on $(0, \infty)^n$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_00714

open Filter MeasureTheory Set
open scoped Convolution ENNReal Topology

/-! ### 1. Multidimensional Boxes and Product Measure Bridge -/

/-- The open axis-aligned hyper-rectangle $(a, T) = \prod_{i=1}^n (a_i, T_i)$. -/
def openBox {n : ℕ} (a T : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Ioo (a i) (T i)

/-- Unfolding equality for `openBox`. -/
lemma openBox_def {n : ℕ} (a T : Fin n → ℝ) :
    openBox a T = Set.pi Set.univ fun i ↦ Set.Ioo (a i) (T i) := rfl

/-- Coordinatewise membership characterization for `openBox`. -/
@[simp, grind =]
lemma mem_openBox_iff {n : ℕ} {a T x : Fin n → ℝ} :
    x ∈ openBox a T ↔ ∀ i, a i < x i ∧ x i < T i := by simp [openBox_def]

/-- `openBox a T` is an open subset of $\mathbb{R}^n$. -/
lemma isOpen_openBox {n : ℕ} (a T : Fin n → ℝ) : IsOpen (openBox a T) :=
  isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo

/-- `openBox a T` is Borel measurable in $\mathbb{R}^n$. -/
lemma measurableSet_openBox {n : ℕ} (a T : Fin n → ℝ) : MeasurableSet (openBox a T) :=
  (isOpen_openBox a T).measurableSet

/-- The closed axis-aligned hyper-rectangle $[a, T] = \prod_{i=1}^n [a_i, T_i]$. -/
def closedBox {n : ℕ} (a T : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Icc (a i) (T i)

/-- Unfolding equality for `closedBox`. -/
lemma closedBox_def {n : ℕ} (a T : Fin n → ℝ) :
    closedBox a T = Set.pi Set.univ fun i ↦ Set.Icc (a i) (T i) := rfl

/-- Coordinatewise membership characterization for `closedBox`. -/
@[simp, grind =]
lemma mem_closedBox_iff {n : ℕ} {a T x : Fin n → ℝ} :
    x ∈ closedBox a T ↔ ∀ i, a i ≤ x i ∧ x i ≤ T i := by
  rw [closedBox_def, Set.mem_univ_pi]; rfl

/-- `closedBox a T` is a compact subset of $\mathbb{R}^n$. -/
lemma isCompact_closedBox {n : ℕ} (a T : Fin n → ℝ) : IsCompact (closedBox a T) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

instance instCompactSpaceClosedBox {n : ℕ} (a T : Fin n → ℝ) : CompactSpace (closedBox a T) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBox a T)

/-- `closedBox a T` is a closed subset of $\mathbb{R}^n$. -/
lemma isClosed_closedBox {n : ℕ} (a T : Fin n → ℝ) : IsClosed (closedBox a T) :=
  (isCompact_closedBox a T).isClosed

/-- `closedBox a T` is Borel measurable in $\mathbb{R}^n$. -/
lemma measurableSet_closedBox {n : ℕ} (a T : Fin n → ℝ) : MeasurableSet (closedBox a T) :=
  (isClosed_closedBox a T).measurableSet

/-- Every open box is contained in the corresponding closed box. -/
lemma openBox_subset_closedBox {n : ℕ} (a T : Fin n → ℝ) : openBox a T ⊆ closedBox a T :=
  fun _ hx ↦ mem_closedBox_iff.mpr fun i ↦ ⟨(mem_openBox_iff.mp hx i).1.le,
    (mem_openBox_iff.mp hx i).2.le⟩

/-- Restricting $n$-dimensional Lebesgue measure to `openBox a T` agrees with restricting to
`closedBox a T`, since the boundary hyperplanes have Lebesgue measure zero. -/
theorem volume_restrict_openBox_eq_closedBox {n : ℕ} (a T : Fin n → ℝ) :
    MeasureTheory.volume.restrict (openBox a T) =
      MeasureTheory.volume.restrict (closedBox a T) := by
  rw [openBox_def, closedBox_def, MeasureTheory.volume_pi]
  exact Measure.restrict_congr_set Measure.pi_Ioo_ae_eq_pi_Icc

instance instIsFiniteMeasureRestrictClosedBox {n : ℕ} (a T : Fin n → ℝ) :
    IsFiniteMeasure (volume.restrict (closedBox a T)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBox a T).measure_lt_top⟩

instance instIsFiniteMeasureRestrictOpenBox {n : ℕ} (a T : Fin n → ℝ) :
    IsFiniteMeasure (volume.restrict (openBox a T)) := by
  rw [volume_restrict_openBox_eq_closedBox]; infer_instance

/-- `posOrthant n` coincides with the product `Set.pi Set.univ fun _ ↦ Set.Ioi 0`. -/
lemma posOrthant_eq_pi_Ioi (n : ℕ) :
    posOrthant n = Set.pi Set.univ fun _ : Fin n ↦ Set.Ioi (0 : ℝ) := by
  ext x; simp [mem_posOrthant_iff]

/-- `posOrthant n` is Borel measurable in $\mathbb{R}^n$. -/
lemma measurableSet_posOrthant (n : ℕ) : MeasurableSet (posOrthant n) :=
  (isOpen_posOrthant n).measurableSet

/-- The $i$-th standard basis vector $e_i \in \mathbb{R}^n$. -/
def stdBasisVec {n : ℕ} (i : Fin n) : Fin n → ℝ := Pi.single i 1

/-- Unfolding equality for `stdBasisVec`. -/
lemma stdBasisVec_def {n : ℕ} (i : Fin n) : stdBasisVec i = Pi.single i (1 : ℝ) := rfl

/-- Coordinate evaluation of `stdBasisVec`. -/
@[simp, grind =]
lemma stdBasisVec_apply {n : ℕ} (i j : Fin n) :
    stdBasisVec i j = if j = i then 1 else 0 := Pi.single_apply i (1 : ℝ) j

/-- The all-ones vector $\bar{1} = (1, \dots, 1) \in \mathbb{R}^n$. -/
def onesVec (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

/-- Unfolding equality for `onesVec`. -/
lemma onesVec_def (n : ℕ) : onesVec n = fun _ ↦ 1 := rfl

/-- Coordinate evaluation of `onesVec`. -/
@[simp, grind =]
lemma onesVec_apply {n : ℕ} (i : Fin n) : onesVec n i = 1 := rfl

/-- `onesVec n` equals the sum of the standard basis vectors `stdBasisVec i`. -/
lemma onesVec_eq_sum_stdBasisVec (n : ℕ) :
    onesVec n = ∑ i : Fin n, stdBasisVec i := by ext j; simp [stdBasisVec_apply]

/-! ### 2. Causal Box Convolution and Multivariate Riemann–Liouville Kernel -/

/-- Causal box convolution $(K *_a g)(t) = \int_{(a, t)} K(t - s)\,g(s)\,\mathrm{d}s$. -/
noncomputable def boxConv {n : ℕ} (a : Fin n → ℝ) (K g : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) : ℝ :=
  ∫ s in openBox a t, K (t - s) * g s

/-- Unfolding equality for `boxConv`. -/
lemma boxConv_def {n : ℕ} (a : Fin n → ℝ) (K g : (Fin n → ℝ) → ℝ) :
    boxConv a K g = fun t ↦ ∫ s in openBox a t, K (t - s) * g s := rfl

/-- Pointwise evaluation of `boxConv`. -/
@[simp, grind =]
lemma boxConv_apply {n : ℕ} (a : Fin n → ℝ) (K g : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) :
    boxConv a K g t = ∫ s in openBox a t, K (t - s) * g s := rfl

/-- Translation reduction of `boxConv a` to `boxConv 0`. -/
lemma boxConv_eq_boxConv_zero {n : ℕ} (a : Fin n → ℝ) (K g : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) :
    boxConv a K g t = boxConv 0 K (fun s ↦ g (s + a)) (t - a) := by
  rw [boxConv_apply, boxConv_apply]
  have hmp : MeasurePreserving (fun s : Fin n → ℝ ↦ s + a) volume volume :=
    measurePreserving_add_right volume a
  have hpre : (fun s : Fin n → ℝ ↦ s + a) ⁻¹' openBox a t = openBox 0 (t - a) := by
    ext s; simp only [mem_preimage, mem_openBox_iff, Pi.add_apply, Pi.zero_apply, Pi.sub_apply]
    exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← hmp.setIntegral_preimage_emb (Homeomorph.addRight a).measurableEmbedding, hpre]
  refine setIntegral_congr_fun (measurableSet_openBox 0 (t - a)) fun s _ ↦ ?_
  rw [show t - (s + a) = t - a - s by ext i; simp; ring]

/-- Change of variables $s \mapsto t - s$ in `boxConv 0`. -/
theorem boxConv_zero_eq_integral_swap {n : ℕ} (K g : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) :
    boxConv 0 K g t = ∫ s in openBox 0 t, K s * g (t - s) := by
  rw [boxConv_apply]
  have hmp : MeasurePreserving (fun s : Fin n → ℝ ↦ t - s) volume volume :=
    volume.measurePreserving_sub_left t
  have hpre : (fun s : Fin n → ℝ ↦ t - s) ⁻¹' openBox 0 t = openBox 0 t := by
    ext s
    simp only [mem_preimage, mem_openBox_iff, Pi.sub_apply, Pi.zero_apply]
    exact forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← hmp.setIntegral_preimage_emb (Homeomorph.subLeft t).measurableEmbedding, hpre]
  refine setIntegral_congr_fun (measurableSet_openBox 0 t) fun s _ ↦ ?_
  rw [sub_sub_cancel]

/-- Commutativity of causal box convolution anchored at the origin. -/
theorem boxConv_zero_comm {n : ℕ} (K g : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) :
    boxConv 0 K g t = boxConv 0 g K t := by
  rw [boxConv_zero_eq_integral_swap, boxConv_apply]
  refine setIntegral_congr_fun (measurableSet_openBox 0 t) fun s _ ↦ mul_comm _ _

private lemma convolution_indicator_eq_zero_of_not_pos {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : ∀ x ∈ S, ∀ i, 0 < x i) (K g : (Fin n → ℝ) → ℝ) {t : Fin n → ℝ}
    (ht : ¬ ∀ i, 0 < t i) :
    ((S.indicator K) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (S.indicator g)) t = 0 := by
  rw [convolution_mul_swap]
  push Not at ht
  rcases ht with ⟨i, hti⟩
  refine integral_eq_zero_of_ae (Eventually.of_forall fun s ↦ ?_)
  rcases le_or_gt (s i) 0 with hsi | hsi
  · have hs : s ∉ S := fun hm ↦ (hS s hm i).not_ge hsi
    simp [indicator_of_notMem hs]
  · have hts : t - s ∉ S := fun hm ↦ (hS (t - s) hm i).not_ge (by simp; linarith)
    simp [indicator_of_notMem hts]

private lemma boxConv_zero_eq_convolution_indicator {n : ℕ} {T : Fin n → ℝ}
    (K g : (Fin n → ℝ) → ℝ) {t : Fin n → ℝ} (ht : t ∈ closedBox 0 T) :
    boxConv 0 K g t =
      (((openBox 0 T).indicator K) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        ((openBox 0 T).indicator g)) t := by
  rw [convolution_mul_swap, boxConv_apply, ← integral_indicator (measurableSet_openBox 0 t)]
  congr 1 with s
  by_cases hs : s ∈ openBox 0 t
  · have hsT : s ∈ openBox 0 T := mem_openBox_iff.mpr fun i ↦
      ⟨(mem_openBox_iff.mp hs i).1,
        (mem_openBox_iff.mp hs i).2.trans_le (mem_closedBox_iff.mp ht i).2⟩
    have htsT : t - s ∈ openBox 0 T := mem_openBox_iff.mpr fun i ↦ by
      have h1 := mem_openBox_iff.mp hs i
      have h2 := mem_closedBox_iff.mp ht i
      simp only [Pi.zero_apply, Pi.sub_apply] at h1 h2 ⊢
      exact ⟨by linarith, by linarith⟩
    simp [indicator_of_mem hs, indicator_of_mem hsT, indicator_of_mem htsT]
  · rw [indicator_of_notMem hs]
    rw [mem_openBox_iff] at hs
    push Not at hs
    rcases hs with ⟨i, hi⟩
    rcases le_or_gt (s i) 0 with hsi | hsi
    · have hsT : s ∉ openBox 0 T := fun hm ↦ (mem_openBox_iff.mp hm i).1.not_ge hsi
      simp [indicator_of_notMem hsT]
    · have htsi : (t - s) i ≤ 0 := by
        have := hi hsi
        simp only [Pi.sub_apply]; linarith
      have htsT : t - s ∉ openBox 0 T := fun hm ↦ (mem_openBox_iff.mp hm i).1.not_ge htsi
      simp [indicator_of_notMem htsT]

/-- Integrability of `boxConv 0 K g` on `openBox 0 T` for $K, g \in \mathrm{L}^1((0, T))$. -/
theorem integrableOn_boxConv_zero {n : ℕ} {T : Fin n → ℝ} {K g : (Fin n → ℝ) → ℝ}
    (hK : IntegrableOn K (openBox 0 T) volume) (hg : IntegrableOn g (openBox 0 T) volume) :
    IntegrableOn (boxConv 0 K g) (openBox 0 T) volume := by
  have hF : Integrable ((openBox 0 T).indicator K) volume :=
    (integrable_indicator_iff (measurableSet_openBox 0 T)).mpr hK
  have hG : Integrable ((openBox 0 T).indicator g) volume :=
    (integrable_indicator_iff (measurableSet_openBox 0 T)).mpr hg
  have hconv := (hF.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hG).integrableOn
    (s := openBox 0 T)
  exact hconv.congr_fun (fun t ht ↦
    (boxConv_zero_eq_convolution_indicator K g (openBox_subset_closedBox 0 T ht)).symm)
    (measurableSet_openBox 0 T)

/-- $\mathrm{L}^1$ Young inequality for causal box convolution on `openBox 0 T`. -/
theorem integral_abs_boxConv_zero_le {n : ℕ} {T : Fin n → ℝ} {K g : (Fin n → ℝ) → ℝ}
    (hK : IntegrableOn K (openBox 0 T) volume) (hg : IntegrableOn g (openBox 0 T) volume) :
    ∫ t in openBox 0 T, |boxConv 0 K g t| ≤
      (∫ s in openBox 0 T, |K s|) * (∫ s in openBox 0 T, |g s|) := by
  let F := (openBox 0 T).indicator fun s ↦ |K s|
  let G := (openBox 0 T).indicator fun s ↦ |g s|
  have hF : Integrable F volume :=
    (integrable_indicator_iff (measurableSet_openBox 0 T)).mpr hK.norm
  have hG : Integrable G volume :=
    (integrable_indicator_iff (measurableSet_openBox 0 T)).mpr hg.norm
  have hFG : Integrable (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) volume :=
    hF.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hG
  have hFG_nonneg : ∀ t, 0 ≤ (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) t := fun t ↦ by
    rw [convolution_def]
    exact integral_nonneg fun s ↦ mul_nonneg
      (indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)
      (indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)
  have hpt : ∀ t ∈ openBox 0 T, |boxConv 0 K g t| ≤
      (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) t := fun t ht ↦ by
    rw [← boxConv_zero_eq_convolution_indicator (fun s ↦ |K s|) (fun s ↦ |g s|)
      (openBox_subset_closedBox 0 T ht), boxConv_apply, boxConv_apply, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun (measurableSet_openBox 0 t) fun s _ ↦ ?_
    simp
  calc ∫ t in openBox 0 T, |boxConv 0 K g t|
      ≤ ∫ t in openBox 0 T, (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) t :=
        setIntegral_mono_on (integrableOn_boxConv_zero hK hg).norm hFG.integrableOn
          (measurableSet_openBox 0 T) hpt
    _ ≤ ∫ t, (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) t :=
        setIntegral_le_integral hFG (Eventually.of_forall hFG_nonneg)
    _ = (∫ s, F s) * (∫ s, G s) := by
        simpa using integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hF hG
    _ = (∫ s in openBox 0 T, |K s|) * (∫ s in openBox 0 T, |g s|) := by
        rw [integral_indicator (measurableSet_openBox 0 T),
          integral_indicator (measurableSet_openBox 0 T)]

/-- Almost-everywhere associativity of `boxConv 0` on `openBox 0 T` for integrable kernels
$K_1, K_2, K_3 \in \mathrm{L}^1((0, T))$. -/
theorem boxConv_zero_assoc_ae {n : ℕ} {T : Fin n → ℝ} {K₁ K₂ K₃ : (Fin n → ℝ) → ℝ}
    (hK₁ : IntegrableOn K₁ (openBox 0 T) volume)
    (hK₂ : IntegrableOn K₂ (openBox 0 T) volume)
    (hK₃ : IntegrableOn K₃ (openBox 0 T) volume) :
    (fun t ↦ boxConv 0 (boxConv 0 K₁ K₂) K₃ t) =ᵐ[volume.restrict (openBox 0 T)]
      fun t ↦ boxConv 0 K₁ (boxConv 0 K₂ K₃) t := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  let F₁ := (openBox 0 T).indicator K₁
  let F₂ := (openBox 0 T).indicator K₂
  let F₃ := (openBox 0 T).indicator K₃
  have hF₁ : Integrable F₁ volume :=
    (integrable_indicator_iff (measurableSet_openBox 0 T)).mpr hK₁
  have hF₂ : Integrable F₂ volume :=
    (integrable_indicator_iff (measurableSet_openBox 0 T)).mpr hK₂
  have hF₃ : Integrable F₃ volume :=
    (integrable_indicator_iff (measurableSet_openBox 0 T)).mpr hK₃
  have h12 : ∀ᵐ y ∂volume, ConvolutionExistsAt F₁ F₂ y L volume :=
    (hF₁.convolution_integrand L hF₂).prod_right_ae
  have h23 : ∀ᵐ x ∂volume, ConvolutionExistsAt (fun u ↦ ‖F₂ u‖) (fun u ↦ ‖F₃ u‖) x L volume :=
    (hF₂.norm.convolution_integrand L hF₃.norm).prod_right_ae
  have h23_int : Integrable ((fun u ↦ ‖F₂ u‖) ⋆[L, volume] fun u ↦ ‖F₃ u‖) volume :=
    hF₂.norm.integrable_convolution L hF₃.norm
  have h123 : ∀ᵐ x₀ ∂volume,
      ConvolutionExistsAt (fun u ↦ ‖F₁ u‖)
        ((fun u ↦ ‖F₂ u‖) ⋆[L, volume] fun u ↦ ‖F₃ u‖) x₀ L volume :=
    (hF₁.norm.convolution_integrand L h23_int).prod_right_ae
  have hassoc : ∀ᵐ t ∂volume, ((F₁ ⋆[L, volume] F₂) ⋆[L, volume] F₃) t =
      (F₁ ⋆[L, volume] (F₂ ⋆[L, volume] F₃)) t := by
    filter_upwards [h123] with t ht
    exact convolution_assoc L L L L (fun x y z ↦ mul_assoc x y z)
      hF₁.aestronglyMeasurable hF₂.aestronglyMeasurable hF₃.aestronglyMeasurable h12 h23 ht
  filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T), ae_restrict_of_ae hassoc]
    with t ht ht_eq
  have hlhs : ((F₁ ⋆[L, volume] F₂) ⋆[L, volume] F₃) t = boxConv 0 (boxConv 0 K₁ K₂) K₃ t := by
    rw [convolution_mul_swap, boxConv_apply, ← integral_indicator (measurableSet_openBox 0 t)]
    congr 1 with s
    by_cases hs : s ∈ openBox 0 t
    · have hsT : s ∈ openBox 0 T := mem_openBox_iff.mpr fun i ↦
        ⟨(mem_openBox_iff.mp hs i).1, (mem_openBox_iff.mp hs i).2.trans (mem_openBox_iff.mp ht i).2⟩
      have hts : t - s ∈ closedBox 0 T := mem_closedBox_iff.mpr fun i ↦ by
        have h1 := mem_openBox_iff.mp hs i
        have h2 := mem_openBox_iff.mp ht i
        simp only [Pi.zero_apply, Pi.sub_apply] at h1 h2 ⊢
        exact ⟨by linarith, by linarith⟩
      dsimp only [F₁, F₂, F₃, L]
      rw [indicator_of_mem hs, indicator_of_mem hsT,
        ← boxConv_zero_eq_convolution_indicator K₁ K₂ hts]
    · rw [indicator_of_notMem hs]; rw [mem_openBox_iff] at hs; push Not at hs
      rcases hs with ⟨i, hi⟩
      rcases le_or_gt (s i) 0 with hsi | hsi
      · simp [F₃, indicator_of_notMem (fun hm : s ∈ openBox 0 T ↦
          (mem_openBox_iff.mp hm i).1.not_ge hsi)]
      · dsimp only [F₁, F₂, L]
        rw [convolution_indicator_eq_zero_of_not_pos (S := openBox 0 T)
          (fun x hx j ↦ (mem_openBox_iff.mp hx j).1) K₁ K₂
          (by push Not; exact ⟨i, sub_nonpos.mpr (hi hsi)⟩), zero_mul]
  have hrhs : (F₁ ⋆[L, volume] (F₂ ⋆[L, volume] F₃)) t = boxConv 0 K₁ (boxConv 0 K₂ K₃) t := by
    rw [convolution_mul_swap, boxConv_apply, ← integral_indicator (measurableSet_openBox 0 t)]
    congr 1 with s
    by_cases hs : s ∈ openBox 0 t
    · have hs_cl : s ∈ closedBox 0 T := mem_closedBox_iff.mpr fun i ↦
        ⟨(mem_openBox_iff.mp hs i).1.le,
          ((mem_openBox_iff.mp hs i).2.trans (mem_openBox_iff.mp ht i).2).le⟩
      have htsT : t - s ∈ openBox 0 T := mem_openBox_iff.mpr fun i ↦ by
        have h1 := mem_openBox_iff.mp hs i
        have h2 := mem_openBox_iff.mp ht i
        simp only [Pi.zero_apply, Pi.sub_apply] at h1 h2 ⊢
        exact ⟨by linarith, by linarith⟩
      dsimp only [F₁, F₂, F₃, L]
      rw [indicator_of_mem hs, indicator_of_mem htsT,
        ← boxConv_zero_eq_convolution_indicator K₂ K₃ hs_cl]
    · rw [indicator_of_notMem hs]; rw [mem_openBox_iff] at hs; push Not at hs
      rcases hs with ⟨i, hi⟩
      rcases le_or_gt (s i) 0 with hsi | hsi
      · dsimp only [F₂, F₃, L]
        rw [convolution_indicator_eq_zero_of_not_pos (S := openBox 0 T)
          (fun x hx j ↦ (mem_openBox_iff.mp hx j).1) K₂ K₃
          (by push Not; exact ⟨i, hsi⟩), mul_zero]
      · simp [F₁, indicator_of_notMem (fun hm : t - s ∈ openBox 0 T ↦
          (mem_openBox_iff.mp hm i).1.not_ge (sub_nonpos.mpr (hi hsi)))]
  rw [← hlhs, ← hrhs]
  exact ht_eq

/-- The separable multivariate Riemann–Liouville fractional kernel
$g_\alpha(t) = \prod_{i=1}^n \frac{t_i^{\alpha_i - 1}}{\Gamma(\alpha_i)}$. -/
noncomputable def multidimRLKernel {n : ℕ} (α : Fin n → ℝ) (t : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, (t i) ^ (α i - 1) / Real.Gamma (α i)

/-- Unfolding equality for `multidimRLKernel`. -/
lemma multidimRLKernel_def {n : ℕ} (α : Fin n → ℝ) :
    multidimRLKernel α = fun t ↦ ∏ i : Fin n, (t i) ^ (α i - 1) / Real.Gamma (α i) := rfl

/-- Pointwise evaluation of `multidimRLKernel`. -/
@[simp, grind =]
lemma multidimRLKernel_apply {n : ℕ} (α : Fin n → ℝ) (t : Fin n → ℝ) :
    multidimRLKernel α t = ∏ i : Fin n, (t i) ^ (α i - 1) / Real.Gamma (α i) := rfl

/-- At `onesVec n`, `multidimRLKernel` is identically `1`. -/
@[grind =]
lemma multidimRLKernel_onesVec {n : ℕ} (t : Fin n → ℝ) :
    multidimRLKernel (onesVec n) t = 1 := by
  simp [multidimRLKernel_apply]

/-- At integer multi-orders $\alpha_i = m_i + 1$, `multidimRLKernel` reduces to the normalized
monomial $\prod_i t_i^{m_i} / m_i!$. -/
lemma multidimRLKernel_nat_add_one {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ) :
    multidimRLKernel (fun i ↦ (m i : ℝ) + 1) t =
      ∏ i : Fin n, (t i) ^ (m i) / ((m i).factorial : ℝ) := by
  rw [multidimRLKernel_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial]

private lemma integrableOn_rpow_div_Gamma_Ioo {β b : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun u : ℝ ↦ u ^ (β - 1) / Real.Gamma β) (Ioo 0 b) volume := by
  rcases le_or_gt b 0 with hb | hb
  · rw [Ioo_eq_empty (not_lt.mpr hb)]
    exact integrableOn_empty
  · have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (β - 1)) volume 0 b :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp h0).div_const _

private lemma integral_rpow_div_Gamma_Ioo {β b : ℝ} (hβ : 0 < β) (hb : 0 ≤ b) :
    (∫ u : ℝ in Ioo 0 b, u ^ (β - 1) / Real.Gamma β) = b ^ β / Real.Gamma (β + 1) := by
  rcases eq_or_lt_of_le hb with rfl | hlt
  · simp [Real.zero_rpow hβ.ne']
  · have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    rw [integral_div, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hβ.ne', sub_zero,
      Real.Gamma_add_one hβ.ne']
    field_simp [hβ.ne', hG]

/-- Integrability of `multidimRLKernel α` on `openBox 0 T` whenever $\alpha_i > 0$ for all $i$. -/
theorem integrableOn_multidimRLKernel {n : ℕ} {α T : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) :
    IntegrableOn (multidimRLKernel α) (openBox 0 T) volume := by
  rw [IntegrableOn, openBox_def, volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod (f := fun i u ↦ u ^ (α i - 1) / Real.Gamma (α i))
    fun i ↦ integrableOn_rpow_div_Gamma_Ioo (hα i)

/-- Exact integral of `multidimRLKernel α` over `openBox 0 t` for nonnegative $t_i \ge 0$. -/
theorem integral_multidimRLKernel_openBox_zero {n : ℕ} {α t : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (ht : ∀ i, 0 ≤ t i) :
    ∫ s in openBox 0 t, multidimRLKernel α s =
      ∏ i : Fin n, (t i) ^ (α i) / Real.Gamma (α i + 1) := by
  rw [openBox_def, volume_pi, Measure.restrict_pi_pi, multidimRLKernel_def]
  have hfub := MeasureTheory.integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (E := fun _ : Fin n ↦ ℝ) (f := fun i u ↦ u ^ (α i - 1) / Real.Gamma (α i))
    (μ := fun i : Fin n ↦ volume.restrict (Ioo 0 (t i)))
  exact hfub.trans (Finset.prod_congr rfl fun i _ ↦ integral_rpow_div_Gamma_Ioo (hα i) (ht i))

/-- Euler Beta convolution semigroup identity for `multidimRLKernel` on $(0, \infty)^n$: for
$\alpha, \beta \in (0, \infty)^n$ and $t \in (0, \infty)^n$,
$(g_\alpha *_0 g_\beta)(t) = g_{\alpha + \beta}(t)$. -/
theorem boxConv_zero_multidimRLKernel {n : ℕ} {α β t : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (ht : ∀ i, 0 < t i) :
    boxConv 0 (multidimRLKernel α) (multidimRLKernel β) t =
      multidimRLKernel (α + β) t := by
  rw [boxConv_apply, openBox_def, volume_pi, Measure.restrict_pi_pi]
  have hprod : (fun s : Fin n → ℝ ↦ multidimRLKernel α (t - s) * multidimRLKernel β s) =
      fun s ↦ ∏ i : Fin n,
        (((t i - s i) ^ (α i - 1) / Real.Gamma (α i)) *
          ((s i) ^ (β i - 1) / Real.Gamma (β i))) := by
    ext s
    rw [multidimRLKernel_apply, multidimRLKernel_apply, ← Finset.prod_mul_distrib]
    rfl
  rw [hprod]
  have hfub := MeasureTheory.integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (E := fun _ : Fin n ↦ ℝ)
    (f := fun i u ↦ ((t i - u) ^ (α i - 1) / Real.Gamma (α i)) *
      (u ^ (β i - 1) / Real.Gamma (β i)))
    (μ := fun i : Fin n ↦ volume.restrict (Ioo ((0 : Fin n → ℝ) i) (t i)))
  rw [hfub, multidimRLKernel_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Pi.zero_apply]
  have hGβ : Real.Gamma (β i) ≠ 0 := (Real.Gamma_pos_of_pos (hβ i)).ne'
  have h1d : (∫ u : ℝ in Ioo 0 (t i),
      ((t i - u) ^ (α i - 1) / Real.Gamma (α i)) * (u ^ (β i - 1) / Real.Gamma (β i))) =
      (Real.Gamma (β i))⁻¹ *
        riemannLiouvilleIntegral (α i) 0 (fun u ↦ (u - 0) ^ (β i - 1)) (t i) := by
    rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [sub_zero, smul_eq_mul]
    ring
  rw [h1d, riemannLiouvilleIntegral_sub_rpow (hα i) (by linarith [hβ i]) (ht i)]
  simp only [Pi.add_apply, sub_zero, sub_add_cancel]
  rw [show α i + (β i - 1) + 1 = α i + β i by ring,
    show α i + (β i - 1) = α i + β i - 1 by ring]
  field_simp [hGβ]

/-! #### Lebesgue Differentiation and Local Injectivity on Downward-Closed Open Sets -/

private lemma volume_hyperplane_eq_zero {n : ℕ} (i : Fin n) (c : ℝ) :
    volume {s : Fin n → ℝ | s i = c} = 0 := by
  have heq : {s : Fin n → ℝ | s i = c} =
      Set.pi Set.univ (Function.update (fun _ : Fin n ↦ (Set.univ : Set ℝ)) i ({c} : Set ℝ)) := by
    ext s
    rw [Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
    · by_cases hji : j = i
      · subst hji; simp [h]
      · simp [hji]
    · simpa using h i
  rw [heq, volume_pi, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private lemma integral_closedBox_eq_inclusion_exclusion {n : ℕ} {a : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ} {c d : Fin n → ℝ}
    (hac : ∀ i, a i ≤ c i) (hcd : ∀ i, c i ≤ d i)
    (hf : IntegrableOn f (openBox a d) volume) :
    ∫ s in openBox c d, f s =
      ∑ J ∈ Finset.univ.powerset, (-1 : ℝ) ^ J.card *
        ∫ s in openBox a (fun i ↦ if i ∈ J then c i else d i), f s := by
  have hsub_all : ∀ J : Finset (Fin n),
      openBox a (fun i ↦ if i ∈ J then c i else d i) ⊆ openBox a d := fun J s hs ↦
    mem_openBox_iff.mpr fun i ↦ by
      have hi := mem_openBox_iff.mp hs i
      split_ifs at hi with hJ
      · exact ⟨hi.1, hi.2.trans_le (hcd i)⟩
      · exact hi
  have hsub_cd : openBox c d ⊆ openBox a d := fun s hs ↦
    mem_openBox_iff.mpr fun i ↦ ⟨(hac i).trans_lt (mem_openBox_iff.mp hs i).1,
      (mem_openBox_iff.mp hs i).2⟩
  have hlhs : ∫ s in openBox c d, f s =
      ∫ s in openBox a d, (openBox c d).indicator f s := by
    rw [integral_indicator (measurableSet_openBox c d),
      Measure.restrict_restrict (measurableSet_openBox c d),
      inter_eq_self_of_subset_left hsub_cd]
  have hrhs : ∀ J : Finset (Fin n),
      ∫ s in openBox a (fun i ↦ if i ∈ J then c i else d i), f s =
        ∫ s in openBox a d,
          (openBox a (fun i ↦ if i ∈ J then c i else d i)).indicator f s := fun J ↦ by
    rw [integral_indicator (measurableSet_openBox a _),
      Measure.restrict_restrict (measurableSet_openBox a _),
      inter_eq_self_of_subset_left (hsub_all J)]
  simp_rw [hlhs, hrhs, ← integral_const_mul]
  rw [← integral_finsetSum _ fun J _ ↦ by
    have h1 : IntegrableOn ((openBox a (fun i ↦ if i ∈ J then c i else d i)).indicator f)
        (openBox a d) volume :=
      (integrableOn_indicator_iff (measurableSet_openBox a _).nullMeasurableSet).mpr
        (hf.mono_set (inter_subset_right.trans Subset.rfl))
    exact h1.const_mul _]
  have hae : ∀ᵐ s ∂(volume.restrict (openBox a d)), ∀ i : Fin n, s i ≠ c i := by
    refine ae_restrict_of_ae (ae_all_iff.mpr fun i ↦ ?_)
    rw [ae_iff]
    simpa [Classical.not_not] using volume_hyperplane_eq_zero i (c i)
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_openBox a d), hae] with s hs hs_ne
  let A : Finset (Fin n) := Finset.univ.filter fun i ↦ s i < c i
  have hmem_J : ∀ J : Finset (Fin n),
      s ∈ openBox a (fun i ↦ if i ∈ J then c i else d i) ↔ J ⊆ A := fun J ↦ by
    rw [mem_openBox_iff]
    refine ⟨fun h i hiJ ↦ ?_, fun h i ↦ ?_⟩
    · have hi := h i
      simp only [hiJ, ↓reduceIte] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.2⟩
    · refine ⟨(mem_openBox_iff.mp hs i).1, ?_⟩
      split_ifs with hiJ
      · exact (Finset.mem_filter.mp (h hiJ)).2
      · exact (mem_openBox_iff.mp hs i).2
  have hsum_eq : (∑ J ∈ Finset.univ.powerset, (-1 : ℝ) ^ J.card *
      (openBox a (fun i ↦ if i ∈ J then c i else d i)).indicator f s) =
      (∑ J ∈ A.powerset, (-1 : ℝ) ^ J.card) * f s := by
    rw [Finset.sum_mul, ← Finset.sum_subset (Finset.powerset_mono.mpr (Finset.subset_univ A))]
    · refine Finset.sum_congr rfl fun J hJA ↦ ?_
      rw [indicator_of_mem ((hmem_J J).mpr (Finset.mem_powerset.mp hJA))]
    · intro J _ hJA
      rw [indicator_of_notMem (fun hm ↦ hJA (Finset.mem_powerset.mpr ((hmem_J J).mp hm))),
        mul_zero]
  rw [hsum_eq]
  by_cases hA : A = ∅
  · have hmem_cd : s ∈ openBox c d := mem_openBox_iff.mpr fun i ↦ by
      have hi_not : i ∉ A := by simp [hA]
      have hge : c i ≤ s i := not_lt.mp fun hlt ↦
        hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
      exact ⟨lt_of_le_of_ne hge (hs_ne i).symm, (mem_openBox_iff.mp hs i).2⟩
    simp [hA, indicator_of_mem hmem_cd]
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    have hnot_cd : s ∉ openBox c d := fun hm ↦
      (mem_openBox_iff.mp hm i₀).1.not_gt (Finset.mem_filter.mp hi₀).2
    have halt : (∑ J ∈ A.powerset, (-1 : ℝ) ^ J.card) = 0 := by
      have hprod : ∏ _ ∈ A, ((1 : ℝ) + (-1 : ℝ)) = ∑ J ∈ A.powerset, (-1 : ℝ) ^ J.card := by
        simpa using Finset.prod_one_add (f := fun _ ↦ (-1 : ℝ)) (s := A)
      rw [← hprod, add_neg_cancel]
      exact Finset.prod_eq_zero hi₀ rfl
    simp [indicator_of_notMem hnot_cd, halt]

/-- **Local injectivity of the multidimensional indefinite box integral $I^{\bar{1}}$ on
downward-closed open subsets**: if $U \subseteq (a, T)$ is open and downward-closed in $(a, T)$
(whenever $t \in U$, $s \in (a, T)$, and $s \le t$ coordinatewise, we have $s \in U$), and
$\int_{(a, t)} f(s)\,\mathrm{d}s = 0$ for almost every $t \in U$, then $f = 0$ almost everywhere
on $U$. -/
theorem ae_eq_zero_of_boxConv_onesVec_eq_zero_on {n : ℕ} {a T : Fin n → ℝ}
    {U : Set (Fin n → ℝ)} (hU_open : IsOpen U) (hU_sub : U ⊆ openBox a T)
    (hU_down : ∀ t ∈ U, ∀ s ∈ openBox a T, (∀ i, s i ≤ t i) → s ∈ U)
    {f : (Fin n → ℝ) → ℝ} (hf : IntegrableOn f (openBox a T) volume)
    (hzero : ∀ᵐ t ∂(volume.restrict U), boxConv a (multidimRLKernel (onesVec n)) f t = 0) :
    f =ᵐ[volume.restrict U] 0 := by
  by_cases hn : n = 0
  · subst hn
    rcases U.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · change ∀ᵐ x ∂(volume.restrict (∅ : Set (Fin 0 → ℝ))), f x = 0
      simp
    · have hU_univ : U = Set.univ := Set.eq_univ_of_forall fun s ↦ by
        rw [Subsingleton.elim s t₀]; exact ht₀
      rw [hU_univ, Measure.restrict_univ, MeasureTheory.Measure.volume_pi_eq_dirac 0] at hzero ⊢
      have hmeas_zero : MeasurableSet
          {t : Fin 0 → ℝ | boxConv a (multidimRLKernel (onesVec 0)) f t = 0} :=
        Set.Subsingleton.measurableSet (Set.subsingleton_of_subsingleton)
      have hz0 : boxConv a (multidimRLKernel (onesVec 0)) f 0 = 0 :=
        (ae_dirac_iff hmeas_zero).mp hzero
      have hbox0 : boxConv a (multidimRLKernel (onesVec 0)) f 0 = f 0 := by
        rw [boxConv_apply]
        have huniv : openBox a (0 : Fin 0 → ℝ) = Set.univ := by ext s; simp
        rw [huniv, Measure.restrict_univ, MeasureTheory.Measure.volume_pi_eq_dirac 0]
        simp
      refine Eventually.of_forall fun s ↦ ?_
      rw [Subsingleton.elim s 0, ← hbox0]
      exact hz0
  · let F : (Fin n → ℝ) → ℝ := (openBox a T).indicator f
    have hF_int : Integrable F volume :=
      (integrable_indicator_iff (measurableSet_openBox a T)).mpr hf
    have hbox_eq_ind : ∀ t ∈ openBox a T,
        boxConv a (multidimRLKernel (onesVec n)) f t =
          ∫ s, (openBox a t).indicator F s := fun t ht ↦ by
      rw [boxConv_apply, integral_indicator (measurableSet_openBox a t)]
      have hsub_at : openBox a t ⊆ openBox a T := fun s hs ↦
        mem_openBox_iff.mpr fun i ↦
          ⟨(mem_openBox_iff.mp hs i).1,
            (mem_openBox_iff.mp hs i).2.trans (mem_openBox_iff.mp ht i).2⟩
      refine setIntegral_congr_fun (measurableSet_openBox a t) fun s hs ↦ ?_
      simp [F, indicator_of_mem (hsub_at hs)]
    have hcont_ind : Continuous (fun t : Fin n → ℝ ↦ ∫ s, (openBox a t).indicator F s) := by
      rw [continuous_iff_continuousAt]
      intro t₀
      refine continuousAt_of_dominated ?_ ?_ hF_int.norm ?_
      · exact Eventually.of_forall fun t ↦
          hF_int.aestronglyMeasurable.indicator (measurableSet_openBox a t)
      · exact Eventually.of_forall fun t ↦ Eventually.of_forall fun s ↦ by
          by_cases hs : s ∈ openBox a t
          · simp [indicator_of_mem hs]
          · simp [indicator_of_notMem hs]
      · have hae : ∀ᵐ s : Fin n → ℝ ∂volume, ∀ i : Fin n, s i ≠ t₀ i := by
          refine ae_all_iff.mpr fun i ↦ ?_
          rw [ae_iff]
          simpa [Classical.not_not] using volume_hyperplane_eq_zero i (t₀ i)
        filter_upwards [hae] with s hs_ne
        by_cases hs : s ∈ openBox a t₀
        · refine (continuousAt_const (y := F s)).congr ?_
          filter_upwards [(isOpen_openCone s).mem_nhds
            (fun i ↦ (mem_openBox_iff.mp hs i).2)] with t ht
          have hst : s ∈ openBox a t := mem_openBox_iff.mpr fun i ↦
            ⟨(mem_openBox_iff.mp hs i).1, ht i⟩
          simp [indicator_of_mem hst]
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          rw [mem_openBox_iff] at hs
          push Not at hs
          rcases hs with ⟨i, hi⟩
          rcases le_or_gt (s i) (a i) with hsi | hsi
          · exact Eventually.of_forall fun t ↦ (indicator_of_notMem
              (fun hm ↦ (mem_openBox_iff.mp hm i).1.not_ge hsi) F).symm
          · have hlt : t₀ i < s i := lt_of_le_of_ne (hi hsi) (hs_ne i).symm
            have hopen : IsOpen {t : Fin n → ℝ | t i < s i} :=
              isOpen_lt (continuous_apply i) continuous_const
            filter_upwards [hopen.mem_nhds hlt] with t ht
            exact (indicator_of_notMem (fun hm ↦ (mem_openBox_iff.mp hm i).2.not_gt ht) F).symm
    have hcont_U : ContinuousOn (fun t ↦ boxConv a (multidimRLKernel (onesVec n)) f t) U :=
      hcont_ind.continuousOn.congr fun t ht ↦ hbox_eq_ind t (hU_sub ht)
    have hzero_everywhere : ∀ t ∈ U,
        boxConv a (multidimRLKernel (onesVec n)) f t = 0 :=
      Measure.eqOn_open_of_ae_eq hzero hU_open hcont_U continuousOn_const
    have hbox_zero_le : ∀ {t : Fin n → ℝ}, t ∈ U → ∀ {z : Fin n → ℝ},
        (∀ i, a i ≤ z i) → (∀ i, z i ≤ t i) → ∫ s in openBox a z, f s = 0 := by
      intro t htU z haz hzt
      by_cases hz_gt : ∀ i, a i < z i
      · have hz_box : z ∈ openBox a T := mem_openBox_iff.mpr fun i ↦
          ⟨hz_gt i, (hzt i).trans_lt (mem_openBox_iff.mp (hU_sub htU) i).2⟩
        have hzU : z ∈ U := hU_down t htU z hz_box hzt
        have h := hzero_everywhere z hzU
        simpa [boxConv_apply, multidimRLKernel_onesVec] using h
      · push Not at hz_gt
        rcases hz_gt with ⟨i₀, hzi₀⟩
        have hempty : openBox a z = ∅ := by
          ext s
          simp only [mem_openBox_iff, mem_empty_iff_false, iff_false]
          push Not
          exact ⟨i₀, fun hlt ↦ hzi₀.trans hlt.le⟩
        simp [hempty]
    have hldt := IsUnifLocDoublingMeasure.ae_tendsto_average volume hF_int.locallyIntegrable 1
    filter_upwards [ae_restrict_mem hU_open.measurableSet, ae_restrict_of_ae hldt] with x hxU hx_ldt
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU_open x hxU
    have hx_mem_ball : ∀ᶠ r in 𝓝[>] (0 : ℝ), x ∈ Metric.closedBall x (1 * r) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact Metric.mem_closedBall_self (by linarith [mem_Ioi.mp hr])
    have htend := hx_ldt (fun _ : ℝ ↦ x) id tendsto_id hx_mem_ball
    have havg_zero : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        (⨍ y in Metric.closedBall x r, F y ∂volume) = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with r ⟨hr_pos, hr_lt⟩
      have hcb_eq : Metric.closedBall x r =
          closedBox (fun i ↦ x i - r) (fun i ↦ x i + r) := by
        rw [closedBall_pi x hr_pos.le, closedBox_def]
        ext y
        simp only [mem_univ_pi, Real.closedBall_eq_Icc]
      have hcb_sub_U : closedBox (fun i ↦ x i - r) (fun i ↦ x i + r) ⊆ U := by
        rw [← hcb_eq]
        exact (Metric.closedBall_subset_ball hr_lt).trans hball_sub
      have hup_mem_U : (fun i ↦ x i + r) ∈ U :=
        hcb_sub_U (mem_closedBox_iff.mpr fun i ↦ ⟨by linarith, le_rfl⟩)
      have hlow_mem_U : (fun i ↦ x i - r) ∈ U :=
        hcb_sub_U (mem_closedBox_iff.mpr fun i ↦ ⟨le_rfl, by linarith⟩)
      have hac : ∀ i, a i ≤ x i - r := fun i ↦
        (mem_openBox_iff.mp (hU_sub hlow_mem_U) i).1.le
      have hcd : ∀ i, x i - r ≤ x i + r := fun i ↦ by linarith
      have hdT : openBox a (fun i ↦ x i + r) ⊆ openBox a T := fun s hs ↦
        mem_openBox_iff.mpr fun i ↦
          ⟨(mem_openBox_iff.mp hs i).1,
            (mem_openBox_iff.mp hs i).2.trans (mem_openBox_iff.mp (hU_sub hup_mem_U) i).2⟩
      have hint_cb : ∫ y in Metric.closedBall x r, F y = 0 := by
        rw [hcb_eq, ← volume_restrict_openBox_eq_closedBox]
        have heq_f : ∫ y in openBox (fun i ↦ x i - r) (fun i ↦ x i + r), F y =
            ∫ y in openBox (fun i ↦ x i - r) (fun i ↦ x i + r), f y := by
          refine setIntegral_congr_fun (measurableSet_openBox _ _) fun y hy ↦ ?_
          have hy_box : y ∈ openBox a T := hU_sub (hcb_sub_U (openBox_subset_closedBox _ _ hy))
          simp [F, indicator_of_mem hy_box]
        rw [heq_f, integral_closedBox_eq_inclusion_exclusion hac hcd (hf.mono_set hdT)]
        refine Finset.sum_eq_zero fun J _ ↦ ?_
        have hzeroJ : ∫ s in openBox a (fun i ↦ if i ∈ J then x i - r else x i + r), f s = 0 :=
          hbox_zero_le hup_mem_U
            (fun i ↦ by split_ifs <;> linarith [hac i])
            (fun i ↦ by split_ifs <;> linarith)
        rw [hzeroJ, mul_zero]
      rw [setAverage_eq, hint_cb, smul_zero]
    have hlim0 : Tendsto (fun r : ℝ ↦ ⨍ y in Metric.closedBall x r, F y ∂volume)
        (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.congr' (havg_zero.mono fun _ h ↦ h.symm)
    have hFx0 : F x = 0 := tendsto_nhds_unique htend hlim0
    simpa [F, indicator_of_mem (hU_sub hxU)] using hFx0

/-- **Global injectivity of the multidimensional indefinite box integral $I^{\bar{1}}$ on
`openBox a T`**: if $f \in \mathrm{L}^1((a, T))$ and $\int_{(a, t)} f(s)\,\mathrm{d}s = 0$ for
almost every $t \in (a, T)$, then $f = 0$ almost everywhere on $(a, T)$. -/
theorem ae_eq_zero_of_boxConv_onesVec_eq_zero {n : ℕ} {a T : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ} (hf : IntegrableOn f (openBox a T) volume)
    (hzero : ∀ᵐ t ∂(volume.restrict (openBox a T)),
      boxConv a (multidimRLKernel (onesVec n)) f t = 0) :
    f =ᵐ[volume.restrict (openBox a T)] 0 :=
  ae_eq_zero_of_boxConv_onesVec_eq_zero_on (isOpen_openBox a T) Subset.rfl
    (fun _ _ _ hs _ ↦ hs) hf hzero

/-! ### 3. Multivariate Polynomial Density on `closedBox` -/

/-- Evaluation algebra homomorphism mapping multivariate polynomials
$P \in \mathbb{R}[X_1,\dots,X_n]$ to continuous functions on `closedBox a T`. -/
noncomputable def mvPolyToCont {n : ℕ} (a T : Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(closedBox a T, ℝ) :=
  MvPolynomial.aeval fun i ↦
    { toFun := fun x ↦ x.1 i
      continuous_toFun := (continuous_apply i).comp continuous_subtype_val }

/-- Pointwise evaluation of `mvPolyToCont`. -/
@[simp, grind =]
lemma mvPolyToCont_apply {n : ℕ} (a T : Fin n → ℝ) (P : MvPolynomial (Fin n) ℝ)
    (x : closedBox a T) :
    mvPolyToCont a T P x = MvPolynomial.eval x.1 P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [mvPolyToCont, MvPolynomial.aeval_C, MvPolynomial.eval_C]; rfl
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
    rw [map_mul, ContinuousMap.mul_apply, ih, mvPolyToCont, MvPolynomial.aeval_X,
      MvPolynomial.eval_mul, MvPolynomial.eval_X]; rfl

/-- Stone–Weierstrass theorem on `closedBox a T`: multivariate polynomials form a dense
subalgebra of $C([a, T], \mathbb{R})$. -/
theorem mvPolyToCont_range_topologicalClosure {n : ℕ} (a T : Fin n → ℝ) :
    (mvPolyToCont a T).range.topologicalClosure = ⊤ := by
  refine ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ fun x y hxy ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (Subtype.coe_ne_coe.mpr hxy)
  exact ⟨mvPolyToCont a T (MvPolynomial.X i),
    ⟨mvPolyToCont a T (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩,
    by simpa [mvPolyToCont_apply] using hi⟩

/-- The map `mvPolyToCont a T` has dense range in $C([a, T], \mathbb{R})$. -/
theorem denseRange_mvPolyToCont {n : ℕ} (a T : Fin n → ℝ) : DenseRange (mvPolyToCont a T) := by
  intro f
  have hmem : f ∈ (mvPolyToCont a T).range.topologicalClosure := by
    rw [mvPolyToCont_range_topologicalClosure]; exact Algebra.mem_top
  rwa [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe, AlgHom.coe_range] at hmem

/-- Normalized multivariate monomial continuous function
$t \mapsto \prod_{i=1}^n \frac{t_i^{m_i}}{m_i!}$ on `closedBox 0 T`. -/
noncomputable def multidimMonomialCont {n : ℕ} (T : Fin n → ℝ) (m : Fin n → ℕ) :
    C(closedBox 0 T, ℝ) :=
  ∏ i : Fin n,
    { toFun := fun x ↦ (x.1 i) ^ (m i) / ((m i).factorial : ℝ)
      continuous_toFun :=
        (((continuous_apply i).comp continuous_subtype_val).pow (m i)).div_const _ }

/-- Pointwise evaluation of `multidimMonomialCont`, matching `multidimRLKernel (m + 1)`. -/
@[simp, grind =]
lemma multidimMonomialCont_apply {n : ℕ} (T : Fin n → ℝ) (m : Fin n → ℕ) (x : closedBox 0 T) :
    multidimMonomialCont T m x = multidimRLKernel (fun i ↦ (m i : ℝ) + 1) x.1 := by
  rw [multidimMonomialCont, ContinuousMap.coe_prod, Finset.prod_apply,
    multidimRLKernel_nat_add_one]; rfl

/-- Linear combinations of normalized monomial kernels `multidimMonomialCont T m` are dense in
$C([0, T], \mathbb{R})$. -/
theorem multidimMonomialCont_span_topologicalClosure {n : ℕ} (T : Fin n → ℝ) :
    (Submodule.span ℝ (Set.range (multidimMonomialCont T))).topologicalClosure = ⊤ := by
  have hsub : (mvPolyToCont 0 T).range.toSubmodule ≤
      Submodule.span ℝ (Set.range (multidimMonomialCont T)) := by
    rintro _ ⟨P, rfl⟩
    induction P using MvPolynomial.induction_on' with
    | monomial d c =>
      let m : Fin n → ℕ := fun i ↦ d i
      have heq : mvPolyToCont 0 T (MvPolynomial.monomial d c) =
          (c * ∏ i : Fin n, ((m i).factorial : ℝ)) • multidimMonomialCont T m := by
        ext x
        rw [mvPolyToCont_apply, MvPolynomial.eval_monomial, ContinuousMap.smul_apply,
          smul_eq_mul, multidimMonomialCont_apply, multidimRLKernel_nat_add_one,
          Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
          mul_assoc, ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hfi : ((m i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        dsimp only [m]; field_simp [hfi]
      change mvPolyToCont 0 T (MvPolynomial.monomial d c) ∈ _
      exact heq ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    | add p q ihp ihq =>
      change mvPolyToCont 0 T (p + q) ∈ _; rw [map_add]; exact Submodule.add_mem _ ihp ihq
  rw [eq_top_iff]
  have hcl : (mvPolyToCont 0 T).range.toSubmodule.topologicalClosure = ⊤ := by
    ext f; simp only [Submodule.mem_top, iff_true]
    have hmem : f ∈ (mvPolyToCont 0 T).range.topologicalClosure := by
      rw [mvPolyToCont_range_topologicalClosure]; exact Algebra.mem_top
    rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Subalgebra.coe_toSubmodule,
      ← Subalgebra.topologicalClosure_coe, SetLike.mem_coe]
  exact hcl ▸ Submodule.topologicalClosure_mono hsub

/-! ### 4. Multivariate Orthant Laplace Transform and Lerch Uniqueness -/

/-- Multivariate Laplace transform on the positive orthant `posOrthant n`:
$\widehat{f}(x) = \int_{(0, \infty)^n} \mathrm{e}^{-\sum_i x_i s_i} f(s)\,\mathrm{d}s$. -/
noncomputable def orthantLaplace {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ s in posOrthant n, Real.exp (- ∑ i, x i * s i) * f s

/-- Unfolding equality for `orthantLaplace`. -/
lemma orthantLaplace_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    orthantLaplace f = fun x ↦ ∫ s in posOrthant n, Real.exp (- ∑ i, x i * s i) * f s := rfl

/-- Pointwise evaluation of `orthantLaplace`. -/
@[simp, grind =]
lemma orthantLaplace_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    orthantLaplace f x = ∫ s in posOrthant n, Real.exp (- ∑ i, x i * s i) * f s := rfl

/-- Integrability predicate for the multivariate Laplace transform on `posOrthant n` at $x$. -/
def OrthantLaplaceIntegrableAt {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Prop :=
  IntegrableOn (fun s ↦ Real.exp (- ∑ i, x i * s i) * f s) (posOrthant n) volume

/-- Definitional equivalence for `OrthantLaplaceIntegrableAt`. -/
@[simp, grind =]
lemma orthantLaplaceIntegrableAt_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} :
    OrthantLaplaceIntegrableAt f x ↔
      IntegrableOn (fun s ↦ Real.exp (- ∑ i, x i * s i) * f s) (posOrthant n) volume := Iff.rfl

/-- Monotonicity of `OrthantLaplaceIntegrableAt` on positive frequency cones. -/
theorem OrthantLaplaceIntegrableAt.mono {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x₀ x : Fin n → ℝ}
    (hf : OrthantLaplaceIntegrableAt f x₀) (hx : ∀ i, x₀ i ≤ x i) :
    OrthantLaplaceIntegrableAt f x := by
  rw [orthantLaplaceIntegrableAt_iff] at hf ⊢
  have hmeas : AEStronglyMeasurable (fun s : Fin n → ℝ ↦ Real.exp (- ∑ i, x i * s i) * f s)
      (volume.restrict (posOrthant n)) := by
    rw [show (fun s : Fin n → ℝ ↦ Real.exp (- ∑ i, x i * s i) * f s) =
        fun s ↦ Real.exp (- ∑ i, (x i - x₀ i) * s i) * (Real.exp (- ∑ i, x₀ i * s i) * f s) by
      ext s; rw [← mul_assoc, ← Real.exp_add]; congr 2
      rw [← neg_add, ← Finset.sum_add_distrib]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ by ring)]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable
  refine hf.norm.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_posOrthant n)] with s hs
  rw [norm_mul, norm_mul, Real.norm_eq_abs (Real.exp _), Real.norm_eq_abs (Real.exp _),
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ?_)) (norm_nonneg _)
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hx i) (mem_posOrthant_iff.mp hs i).le

/-- Almost-everywhere congruence for `OrthantLaplaceIntegrableAt`. -/
lemma OrthantLaplaceIntegrableAt.congr_ae {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : OrthantLaplaceIntegrableAt f x) (hfg : f =ᵐ[volume.restrict (posOrthant n)] g) :
    OrthantLaplaceIntegrableAt g x :=
  hf.congr (hfg.mono fun _ hs ↦ by dsimp only; rw [hs])

/-- Subtraction closure for `OrthantLaplaceIntegrableAt`. -/
lemma OrthantLaplaceIntegrableAt.sub {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : OrthantLaplaceIntegrableAt f x) (hg : OrthantLaplaceIntegrableAt g x) :
    OrthantLaplaceIntegrableAt (f - g) x :=
  (IntegrableOn.sub hf hg).congr_fun (fun _ _ ↦ by simp [mul_sub]) (measurableSet_posOrthant n)

/-- Almost-everywhere congruence for `orthantLaplace`. -/
lemma orthantLaplace_congr_ae {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hfg : f =ᵐ[volume.restrict (posOrthant n)] g) :
    orthantLaplace f x = orthantLaplace g x :=
  integral_congr_ae (hfg.mono fun _ hs ↦ by dsimp only; rw [hs])

/-- Linearity of `orthantLaplace` under subtraction. -/
lemma orthantLaplace_sub {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : OrthantLaplaceIntegrableAt f x) (hg : OrthantLaplaceIntegrableAt g x) :
    orthantLaplace (f - g) x = orthantLaplace f x - orthantLaplace g x := by
  rw [orthantLaplace_apply, orthantLaplace_apply, orthantLaplace_apply, ← integral_sub hf hg]
  exact setIntegral_congr_fun (measurableSet_posOrthant n) fun _ _ ↦ by simp [mul_sub]

private lemma ae_eq_zero_of_orthantLaplace_eq_zero_stronglyMeasurable :
    ∀ {n : ℕ} {h : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ},
      StronglyMeasurable h → OrthantLaplaceIntegrableAt h x₀ →
      (∀ m : Fin n → ℕ, orthantLaplace h (fun i ↦ x₀ i + m i) = 0) →
      h =ᵐ[volume.restrict (posOrthant n)] 0
  | 0, h, _, _, _, hlap => by
      have h0 := hlap 0
      rw [orthantLaplace_apply, show posOrthant 0 = Set.univ by ext; simp, Measure.restrict_univ,
        MeasureTheory.Measure.volume_pi_eq_dirac 0] at h0
      simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero, Real.exp_zero, one_mul,
        integral_dirac] at h0
      exact Eventually.of_forall fun s ↦ Subsingleton.elim s 0 ▸ h0
  | k + 1, h, x₀, hsm, hint, hlap => by
      let μ₁ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
      let μk : Measure (Fin k → ℝ) := volume.restrict (posOrthant k)
      let e : ℝ × (Fin k → ℝ) ≃ᵐ (Fin (k + 1) → ℝ) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
      have hmp : MeasurePreserving e (μ₁.prod μk) (volume.restrict (posOrthant (k + 1))) := by
        rw [show volume.restrict (posOrthant (k + 1)) = Measure.pi (fun _ : Fin (k + 1) ↦ μ₁) by
              rw [posOrthant_eq_pi_Ioi, volume_pi, Measure.restrict_pi_pi],
          show μk = Measure.pi (fun _ : Fin k ↦ μ₁) by
              dsimp only [μk]; rw [posOrthant_eq_pi_Ioi, volume_pi, Measure.restrict_pi_pi]]
        exact (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ₁) 0).symm
      have he0 : ∀ p : ℝ × (Fin k → ℝ), e p 0 = p.1 := fun p ↦ by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hes : ∀ (p : ℝ × (Fin k → ℝ)) (j : Fin k), e p (Fin.succ j) = p.2 j := fun p j ↦ by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hexp_split : ∀ (z0 : ℝ) (z' : Fin k → ℝ) (u : ℝ) (y : Fin k → ℝ),
          Real.exp (- ∑ i : Fin (k + 1),
              @Fin.cons k (fun _ ↦ ℝ) z0 z' i * e (u, y) i) * h (e (u, y)) =
            Real.exp (-(z0 * u)) * (Real.exp (- ∑ j : Fin k, z' j * y j) * h (e (u, y))) := by
        intro z0 z' u y
        rw [← mul_assoc, ← Real.exp_add, Fin.sum_univ_succ, he0, Fin.cons_zero]
        congr 2; simp only [Fin.cons_succ, hes]; ring
      let H : (Fin k → ℕ) → ℝ → ℝ := fun m' u ↦
        ∫ y, Real.exp (- ∑ j : Fin k, (x₀ (Fin.succ j) + m' j) * y j) * h (e (u, y)) ∂μk
      have hH_ae : ∀ m' : Fin k → ℕ, H m' =ᵐ[μ₁] 0 := fun m' ↦ by
        let xm' : Fin (k + 1) → ℝ := Fin.cons (x₀ 0) (fun j ↦ x₀ (Fin.succ j) + m' j)
        have hxm'_le : ∀ i, x₀ i ≤ xm' i :=
          Fin.cases le_rfl fun j ↦ by simp only [xm', Fin.cons_succ]; linarith
        have h_int_m' : Integrable
            (fun p ↦ Real.exp (- ∑ i, xm' i * e p i) * h (e p)) (μ₁.prod μk) :=
          (hmp.integrable_comp_emb e.measurableEmbedding
            (g := fun s ↦ Real.exp (- ∑ i, xm' i * s i) * h s)).mpr (hint.mono hxm'_le)
        have hslice_int : IntegrableOn (fun u ↦ Real.exp (-(x₀ 0 * u)) • H m' u) (Ioi 0) :=
          h_int_m'.integral_prod_left.congr (Eventually.of_forall fun u ↦ by
            dsimp only [H, smul_eq_mul]; rw [← integral_const_mul]
            exact integral_congr_ae (Eventually.of_forall fun y ↦ hexp_split _ _ u y))
        refine ae_eq_zero_of_laplace_eq_zero_nat hslice_int fun m₀ ↦ ?_
        let m : Fin (k + 1) → ℕ := Fin.cons m₀ m'
        have hm_le : ∀ i, x₀ i ≤ x₀ i + m i := fun i ↦ by linarith [Nat.cast_nonneg (α := ℝ) (m i)]
        have h_int_m : Integrable
            (fun p ↦ Real.exp (- ∑ i, (x₀ i + m i) * e p i) * h (e p)) (μ₁.prod μk) :=
          (hmp.integrable_comp_emb e.measurableEmbedding
            (g := fun s ↦ Real.exp (- ∑ i, (x₀ i + m i) * s i) * h s)).mpr (hint.mono hm_le)
        have hpull : orthantLaplace h (fun i ↦ x₀ i + m i) =
            ∫ p, Real.exp (- ∑ i, (x₀ i + m i) * e p i) * h (e p) ∂(μ₁.prod μk) := by
          rw [orthantLaplace_apply, ← hmp.integral_comp e.measurableEmbedding]
        have hfub : ∫ p, Real.exp (- ∑ i, (x₀ i + m i) * e p i) * h (e p) ∂(μ₁.prod μk) =
            ∫ u in Ioi 0, Real.exp (-((x₀ 0 + m₀) * u)) • H m' u := by
          rw [integral_prod _ h_int_m]
          refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
          dsimp only [H, smul_eq_mul]; rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only [m]
          rw [← mul_assoc, ← Real.exp_add, Fin.sum_univ_succ, he0, Fin.cons_zero]
          congr 2; simp only [Fin.cons_succ, hes]; ring
        rw [← hfub, ← hpull, hlap m]
      have h_base : Integrable (fun p ↦ Real.exp (- ∑ i, x₀ i * e p i) * h (e p)) (μ₁.prod μk) :=
        (hmp.integrable_comp_emb e.measurableEmbedding
          (g := fun s ↦ Real.exp (- ∑ i, x₀ i * s i) * h s)).mpr hint
      have hae_ae : ∀ᵐ u ∂μ₁, ∀ᵐ y ∂μk, h (e (u, y)) = 0 := by
        refine ((ae_all_iff.mpr hH_ae).and h_base.prod_right_ae).mono fun u ⟨hHu, huy_int⟩ ↦ ?_
        have hy_sm : StronglyMeasurable fun y : Fin k → ℝ ↦ h (e (u, y)) :=
          hsm.comp_measurable (e.measurable.comp (measurable_const.prodMk measurable_id))
        have hy_int : OrthantLaplaceIntegrableAt (fun y ↦ h (e (u, y)))
            (fun j ↦ x₀ (Fin.succ j)) := by
          rw [orthantLaplaceIntegrableAt_iff]
          refine (huy_int.const_mul (Real.exp (x₀ 0 * u))).congr (Eventually.of_forall fun y ↦ ?_)
          dsimp only; rw [← mul_assoc, ← Real.exp_add, Fin.sum_univ_succ, he0]
          congr 2; simp only [hes]; ring
        exact ae_eq_zero_of_orthantLaplace_eq_zero_stronglyMeasurable hy_sm hy_int hHu
      have h_prod_ae : (fun p ↦ h (e p)) =ᵐ[μ₁.prod μk] 0 :=
        (Measure.ae_prod_iff_ae_ae
          ((hsm.comp_measurable e.measurable).measurableSet_eq_fun stronglyMeasurable_zero)).mpr
          hae_ae
      have h_map : ∀ᵐ s ∂(Measure.map e (μ₁.prod μk)), h s = 0 :=
        (ae_map_iff e.measurable.aemeasurable
          (hsm.measurableSet_eq_fun stronglyMeasurable_zero)).mpr h_prod_ae
      rwa [hmp.map_eq] at h_map

/-- **Multivariate Lerch Laplace uniqueness at integer shifts** on `posOrthant n`: if $h$ is
orthant-Laplace integrable at $x_0 \in \mathbb{R}^n$ and $\widehat{h}(x_0 + m) = 0$ for all
$m \in \mathbb{N}^n$, then $h = 0$ almost everywhere on `posOrthant n`. -/
theorem ae_eq_zero_of_orthantLaplace_eq_zero_nat {n : ℕ} {h : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (hint : OrthantLaplaceIntegrableAt h x₀)
    (hlap : ∀ m : Fin n → ℕ, orthantLaplace h (fun i ↦ x₀ i + m i) = 0) :
    h =ᵐ[MeasureTheory.volume.restrict (posOrthant n)] 0 := by
  let μ := volume.restrict (posOrthant n)
  have hh_meas : AEStronglyMeasurable h μ := by
    have heq : h = fun s : Fin n → ℝ ↦
        Real.exp (∑ i, x₀ i * s i) * (Real.exp (- ∑ i, x₀ i * s i) * h s) := by
      ext s
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [heq]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hint.aestronglyMeasurable
  let h_mk := hh_meas.mk h
  have h_ae : h =ᵐ[μ] h_mk := hh_meas.ae_eq_mk
  have hmk_int : OrthantLaplaceIntegrableAt h_mk x₀ := hint.congr_ae h_ae
  have hmk_lap : ∀ m : Fin n → ℕ, orthantLaplace h_mk (fun i ↦ x₀ i + m i) = 0 := fun m ↦ by
    rw [← orthantLaplace_congr_ae h_ae, hlap m]
  exact h_ae.trans (ae_eq_zero_of_orthantLaplace_eq_zero_stronglyMeasurable
    hh_meas.stronglyMeasurable_mk hmk_int hmk_lap)

/-- **Multivariate Lerch Laplace uniqueness on positive frequency cones**: if $f, g$ are
orthant-Laplace integrable at $x_0 \in \mathbb{R}^n$ and $\widehat{f}(x) = \widehat{g}(x)$ for all
$x \in \text{openCone } x_0$, then $f = g$ almost everywhere on `posOrthant n`. -/
theorem ae_eq_of_orthantLaplace_eq {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (hf : OrthantLaplaceIntegrableAt f x₀)
    (hg : OrthantLaplaceIntegrableAt g x₀)
    (hlap : ∀ x : Fin n → ℝ, (∀ i, x₀ i < x i) → orthantLaplace f x = orthantLaplace g x) :
    f =ᵐ[MeasureTheory.volume.restrict (posOrthant n)] g := by
  let x₁ : Fin n → ℝ := fun i ↦ x₀ i + 1
  have hx₁ : ∀ i, x₀ i ≤ x₁ i := fun i ↦ by dsimp [x₁]; linarith
  have hsub_int : OrthantLaplaceIntegrableAt (f - g) x₁ := (hf.mono hx₁).sub (hg.mono hx₁)
  have hzero := ae_eq_zero_of_orthantLaplace_eq_zero_nat hsub_int fun m ↦ by
    have hm : ∀ i, x₁ i ≤ x₁ i + m i := fun i ↦ by linarith [Nat.cast_nonneg (α := ℝ) (m i)]
    rw [orthantLaplace_sub ((hf.mono hx₁).mono hm) ((hg.mono hx₁).mono hm),
      hlap _ (fun i ↦ by dsimp [x₁]; linarith [Nat.cast_nonneg (α := ℝ) (m i)]), sub_self]
  rwa [sub_ae_eq_zero] at hzero

/-- Orthant-Laplace integrability of `multidimRLKernel α` at positive frequencies
$x \in \text{posOrthant } n$ for $\alpha \in \text{posOrthant } n$. -/
theorem orthantLaplaceIntegrableAt_multidimRLKernel {n : ℕ} {α x : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (hx : ∀ i, 0 < x i) :
    OrthantLaplaceIntegrableAt (multidimRLKernel α) x := by
  rw [orthantLaplaceIntegrableAt_iff, IntegrableOn, posOrthant_eq_pi_Ioi, volume_pi,
    Measure.restrict_pi_pi]
  have hprod : Integrable
      (fun s : Fin n → ℝ ↦
        ∏ i : Fin n, Real.exp (-(x i * s i)) * ((s i) ^ (α i - 1) / Real.Gamma (α i)))
      (Measure.pi fun _ : Fin n ↦ volume.restrict (Ioi (0 : ℝ))) := by
    refine Integrable.fintype_prod
      (f := fun i u ↦ Real.exp (-(x i * u)) * (u ^ (α i - 1) / Real.Gamma (α i)))
      (μ := fun _ : Fin n ↦ volume.restrict (Ioi (0 : ℝ))) fun i ↦ ?_
    have h1 := integrableOn_exp_neg_mul_rpow_Ioi (by linarith [hα i] : -1 < α i - 1) (hx i)
    exact (h1.div_const (Real.Gamma (α i))).congr (Eventually.of_forall fun u ↦ by dsimp; ring)
  refine hprod.congr (Eventually.of_forall fun s ↦ ?_)
  dsimp only [multidimRLKernel_apply]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_neg_distrib]

/-- Exact orthant Laplace transform of `multidimRLKernel α`: for $\alpha, x \in (0, \infty)^n$,
$\widehat{g_\alpha}(x) = \prod_{i=1}^n x_i^{-\alpha_i}$. -/
theorem orthantLaplace_multidimRLKernel {n : ℕ} {α x : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (hx : ∀ i, 0 < x i) :
    orthantLaplace (multidimRLKernel α) x = ∏ i : Fin n, (x i) ^ (- α i) := by
  rw [orthantLaplace_apply, posOrthant_eq_pi_Ioi, volume_pi, Measure.restrict_pi_pi]
  have hprod : (fun s : Fin n → ℝ ↦ Real.exp (- ∑ i, x i * s i) * multidimRLKernel α s) =
      fun s ↦ ∏ i : Fin n,
        (Real.exp (-(x i * s i)) * (s i) ^ (α i - 1)) / Real.Gamma (α i) := by
    ext s
    rw [multidimRLKernel_apply, ← Finset.sum_neg_distrib, Real.exp_sum,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (mul_div_assoc _ _ _).symm
  rw [hprod]
  have hfub := MeasureTheory.integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (E := fun _ : Fin n ↦ ℝ)
    (f := fun i u ↦ (Real.exp (-(x i * u)) * u ^ (α i - 1)) / Real.Gamma (α i))
    (μ := fun _ : Fin n ↦ volume.restrict (Ioi (0 : ℝ)))
  rw [hfub]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hG : Real.Gamma (α i) ≠ 0 := (Real.Gamma_pos_of_pos (hα i)).ne'
  have hxi : (x i) ^ (α i) ≠ 0 := (Real.rpow_pos_of_pos (hx i) _).ne'
  rw [integral_div, integral_exp_neg_mul_rpow_Ioi (by linarith [hα i]) (hx i),
    sub_add_cancel, Real.rpow_neg (hx i).le]
  field_simp [hG, hxi]

private lemma orthantLaplace_boxConv_zero_integrand_eq {n : ℕ} (K f : (Fin n → ℝ) → ℝ)
    (x t : Fin n → ℝ) :
    Real.exp (- ∑ i, x i * t i) * boxConv 0 K f t =
      (((posOrthant n).indicator fun s ↦ Real.exp (- ∑ i, x i * s i) * K s)
        ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      ((posOrthant n).indicator fun s ↦ Real.exp (- ∑ i, x i * s i) * f s)) t := by
  rw [convolution_mul_swap, boxConv_apply, ← integral_const_mul,
    ← integral_indicator (measurableSet_openBox 0 t)]
  congr 1 with s
  by_cases hs : s ∈ openBox 0 t
  · have hsS : s ∈ posOrthant n := mem_posOrthant_iff.mpr fun i ↦ (mem_openBox_iff.mp hs i).1
    have htsS : t - s ∈ posOrthant n := mem_posOrthant_iff.mpr fun i ↦
      sub_pos.mpr (mem_openBox_iff.mp hs i).2
    simp only [indicator_of_mem hs, indicator_of_mem hsS, indicator_of_mem htsS]
    calc Real.exp (- ∑ i, x i * t i) * (K (t - s) * f s)
        = (Real.exp (- ∑ i, x i * (t - s) i) * Real.exp (- ∑ i, x i * s i)) *
            (K (t - s) * f s) := by
          congr 1; rw [← Real.exp_add, ← neg_add, ← Finset.sum_add_distrib]
          exact congrArg Real.exp (congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ by simp; ring))
      _ = (Real.exp (- ∑ i, x i * (t - s) i) * K (t - s)) *
            (Real.exp (- ∑ i, x i * s i) * f s) := by ring
  · rw [indicator_of_notMem hs]; rw [mem_openBox_iff] at hs; push Not at hs
    rcases hs with ⟨i, hi⟩
    rcases le_or_gt (s i) 0 with hsi | hsi
    · simp [indicator_of_notMem (fun hm : s ∈ posOrthant n ↦
        (mem_posOrthant_iff.mp hm i).not_ge hsi)]
    · simp [indicator_of_notMem (fun hm : t - s ∈ posOrthant n ↦ by
        have h1 := hi hsi; have h2 := mem_posOrthant_iff.mp hm i
        simp only [Pi.sub_apply] at h2; linarith)]

/-- Orthant-Laplace integrability of causal box convolution `boxConv 0 K f` on `posOrthant n`. -/
theorem orthantLaplaceIntegrableAt_boxConv_zero {n : ℕ} {K f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hK : OrthantLaplaceIntegrableAt K x) (hf : OrthantLaplaceIntegrableAt f x) :
    OrthantLaplaceIntegrableAt (boxConv 0 K f) x := by
  have hFK := (integrable_indicator_iff (measurableSet_posOrthant n)).mpr hK
  have hFf := (integrable_indicator_iff (measurableSet_posOrthant n)).mpr hf
  exact ((hFK.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hFf).integrableOn).congr_fun
    (fun t _ ↦ (orthantLaplace_boxConv_zero_integrand_eq K f x t).symm) (measurableSet_posOrthant n)

/-- Orthant Laplace convolution theorem: for $K, f$ orthant-Laplace integrable at $x$,
$\widehat{K *_0 f}(x) = \widehat{K}(x)\,\widehat{f}(x)$. -/
theorem orthantLaplace_boxConv_zero {n : ℕ} {K f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hK : OrthantLaplaceIntegrableAt K x) (hf : OrthantLaplaceIntegrableAt f x) :
    orthantLaplace (boxConv 0 K f) x = orthantLaplace K x * orthantLaplace f x := by
  let FK := (posOrthant n).indicator fun s ↦ Real.exp (- ∑ i, x i * s i) * K s
  let Ff := (posOrthant n).indicator fun s ↦ Real.exp (- ∑ i, x i * s i) * f s
  have hFK : Integrable FK volume := (integrable_indicator_iff (measurableSet_posOrthant n)).mpr hK
  have hFf : Integrable Ff volume := (integrable_indicator_iff (measurableSet_posOrthant n)).mpr hf
  have hout : ∀ t ∉ posOrthant n, (FK ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] Ff) t = 0 :=
    fun t ht ↦ convolution_indicator_eq_zero_of_not_pos (fun _ hy ↦ mem_posOrthant_iff.mp hy)
      _ _ (by rwa [mem_posOrthant_iff] at ht)
  calc orthantLaplace (boxConv 0 K f) x
      = ∫ t in posOrthant n, (FK ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] Ff) t :=
        setIntegral_congr_fun (measurableSet_posOrthant n) fun t _ ↦
          orthantLaplace_boxConv_zero_integrand_eq K f x t
    _ = ∫ t, (FK ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] Ff) t := by
        rw [← integral_indicator (measurableSet_posOrthant n)]
        congr 1 with t; by_cases ht : t ∈ posOrthant n <;> simp [ht, hout]
    _ = (∫ s, FK s) * (∫ s, Ff s) := by
        simpa using integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hFK hFf
    _ = orthantLaplace K x * orthantLaplace f x := by
        dsimp only [FK, Ff]
        simp only [integral_indicator (measurableSet_posOrthant n), orthantLaplace_apply]

end Papers.arxiv_2604_00714
