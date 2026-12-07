module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Boutoille, Gilles Pagès, "Zador
   Theorem for optimal quantization with respect to Bregman divergences", arXiv:2604.02354,
   https://arxiv.org/abs/2604.02354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.VectorQuantization.Defs
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2604_02354.BregmanDefs
public import Papers.arxiv_2604_02354.VoronoiHessian

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Sequences

/-!
# Existence and Characterization of Optimal `r = 2` Bregman Quantizers

Formalizes Theorem `thm:Existence-bis` of Boutoille and Pagès (*Zador Theorem for optimal
quantization with respect to Bregman divergences*, `arXiv:2604.02354`), establishing existence,
Bregman-Voronoi partition properties, and error decay for `r = 2` optimal quantization over a
nonempty open convex domain `U ⊆ EuclideanSpace ℝ (Fin d)`:

1. **Cell barycenter and Bregman barycenter identity**: `cellBarycenter P A`, membership
   `cellBarycenter_mem_open_convex` via Hahn–Banach separation, the Bregman parallel-axis
   identity `setIntegral_bregmanDiv_eq_add_barycenter`, and the quantitative Lloyd update step
   `bregmanTupleDistortion_barycenter_le`.
2. **Stationarity and zero-mass Voronoi boundaries**: for any `r = 2` optimal `n`-tuple `x`, the
   master equation `bregmanQuantizer_r2_masterEq` and zero boundary mass
   `measure_iUnion_frontier_bregmanVoronoiCell_eq_zero_r2`.
3. **Existence and separation on support**: `exists_optimal_bregmanQuantizer_r2`, proved
   unconditionally via barycenter compactness and uniform integrability without needing the
   boundary/infinity coercivity condition, together with component injectivity and strict
   positivity of open Voronoi cell masses whenever `(n : ℕ∞) ≤ (P.support ∩ U).encard`.
4. **Monotonicity and convergence to zero**: `strictAntiOn_realBregmanOptQuantDistortion_r2` and
   `tendsto_realBregmanOptQuantDistortion_r2_zero`.

## Main declarations

- `Papers.arxiv_2604_02354.cellBarycenter`,
  `Papers.arxiv_2604_02354.cellBarycenter_mem_open_convex`,
  `Papers.arxiv_2604_02354.setIntegral_bregmanDiv_eq_add_barycenter`,
  `Papers.arxiv_2604_02354.bregmanTupleDistortion_barycenter_le`
- `Papers.arxiv_2604_02354.bregmanQuantizer_r2_masterEq`,
  `Papers.arxiv_2604_02354.measure_iUnion_frontier_bregmanVoronoiCell_eq_zero_r2`
- `Papers.arxiv_2604_02354.exists_optimal_bregmanQuantizer_r2`
- `Papers.arxiv_2604_02354.strictAntiOn_realBregmanOptQuantDistortion_r2`,
  `Papers.arxiv_2604_02354.tendsto_realBregmanOptQuantDistortion_r2_zero`

## Source correspondence

- `thm:Existence-bis(a),(d)`: `exists_optimal_bregmanQuantizer_r2`.
- `thm:Existence-bis(b)`: `measure_iUnion_frontier_bregmanVoronoiCell_eq_zero_r2` and
  `bregmanQuantizer_r2_masterEq`.
- `thm:Existence-bis(c)`: `strictAntiOn_realBregmanOptQuantDistortion_r2` and
  `tendsto_realBregmanOptQuantDistortion_r2_zero`.

## Formalization notes

None for this module; note that for `r = 2` the barycenter compactness argument establishes
existence of optimal `n`-tuples without needing the asymptotic boundary condition
`liminf_{|x|→∞} φ_F(ξ, x) = sup_{x ∈ U} φ_F(ξ, x)`, automatically covering both `d ≥ 2` and
`d = 1`.
-/

public section

open Filter Function InformationTheory MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

noncomputable section

namespace Papers.arxiv_2604_02354

/-! ### 1. Cell Barycenter, Hahn–Banach Separation, and Tuple Distortion Identity -/

section BarycenterAndDistortion

variable {d : ℕ}

private lemma tendsto_finset_sum_seq {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simpa [ha] using (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- The barycenter `(P.real A)⁻¹ • ∫ ξ in A, ξ ∂P` of a set `A` with respect to `P`. -/
def cellBarycenter (P : Measure (EuclideanSpace ℝ (Fin d)))
    (A : Set (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) :=
  (P.real A)⁻¹ • ∫ ξ in A, ξ ∂P

/-- Definitional expansion of `cellBarycenter`. -/
theorem cellBarycenter_def (P : Measure (EuclideanSpace ℝ (Fin d)))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    cellBarycenter P A = (P.real A)⁻¹ • ∫ ξ in A, ξ ∂P := by rfl

/-- Clearing the measure factor in `cellBarycenter` when `0 < P A`. -/
theorem measureReal_smul_cellBarycenter {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure P] {A : Set (EuclideanSpace ℝ (Fin d))} (hPA : 0 < P A) :
    P.real A • cellBarycenter P A = ∫ ξ in A, ξ ∂P := by
  have hreal : P.real A ≠ 0 := (ENNReal.toReal_pos hPA.ne' (measure_ne_top P A)).ne'
  rw [cellBarycenter_def, smul_smul, mul_inv_cancel₀ hreal, one_smul]

/-- The barycenter of any measurable subset `A ⊆ U` of positive `P`-measure lies in an open
convex set `U`. -/
theorem cellBarycenter_mem_open_convex {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUconv : Convex ℝ U) {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure P] {A : Set (EuclideanSpace ℝ (Fin d))}
    (hAm : MeasurableSet A) (hAU : A ⊆ U) (hPA : 0 < P A) (hint : Integrable id P) :
    cellBarycenter P A ∈ U := by
  by_contra hy
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hUconv hU hy
  set y : EuclideanSpace ℝ (Fin d) := cellBarycenter P A
  have hf_int : ∫ ξ in A, f ξ ∂P = P.real A * f y := by
    have hcomm := f.integral_comp_comm (hint.integrableOn (s := A))
    change ∫ ξ in A, f ξ ∂P = f (∫ ξ in A, ξ ∂P) at hcomm
    rw [hcomm, ← measureReal_smul_cellBarycenter hPA, map_smul, smul_eq_mul]
  have hint_sub : IntegrableOn (fun ξ ↦ f y - f ξ) A P :=
    (integrableOn_const (measure_ne_top P A)).sub (f.integrable_comp (hint.integrableOn (s := A)))
  have hzero : ∫ ξ in A, (f y - f ξ) ∂P = 0 := by
    rw [integral_sub (f := fun _ ↦ f y) (g := fun ξ ↦ f ξ)
      (integrableOn_const (measure_ne_top P A)) (f.integrable_comp (hint.integrableOn (s := A))),
      setIntegral_const, smul_eq_mul, hf_int, sub_self]
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (by
    filter_upwards [ae_restrict_mem hAm] with ξ hξ; exact sub_nonneg.mpr (hf ξ (hAU hξ)).le)
    hint_sub).mp hzero
  have hfalse : ∀ᵐ ξ ∂(P.restrict A), False := by
    filter_upwards [ae_restrict_mem hAm, hae0] with ξ hξ h0
    linarith [sub_pos.mpr (hf ξ (hAU hξ)), show f y - f ξ = 0 from h0]
  have hP0 : (P.restrict A) Set.univ = 0 := by simpa [ae_iff] using hfalse
  rw [Measure.restrict_apply_univ] at hP0
  exact hPA.ne' hP0

private lemma limit_cellBarycenter_mem_open_convex {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUconv : Convex ℝ U) {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure P] {A : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hAm : ∀ k, MeasurableSet (A k)) (hAU : ∀ k, A k ⊆ U) {c : ℝ} (hc : 0 < c)
    (hPA : ∀ k, c ≤ P.real (A k)) (hint : Integrable id P)
    {z : EuclideanSpace ℝ (Fin d)}
    (htend : Tendsto (fun k ↦ cellBarycenter P (A k)) atTop (𝓝 z)) : z ∈ U := by
  by_contra hz
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hUconv hU hz
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ f z - f ξ
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun m ↦ {ξ ∈ U | g ξ < 1 / ((m : ℝ) + 1)}
  have hS_inter : (⋂ m : ℕ, S m) = ∅ := by
    ext ξ
    simp only [Set.mem_iInter, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_forall]
    by_cases hξU : ξ ∈ U
    · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr (hf ξ hξU))
      exact ⟨m, fun h ↦ absurd h.2 (not_lt_of_ge hm.le)⟩
    · exact ⟨0, fun h ↦ hξU h.1⟩
  have hP_tend : Tendsto (fun m ↦ P (S m)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (s := S) (fun m ↦ (hU.measurableSet.inter (isOpen_lt
      (by fun_prop : Continuous g) continuous_const).measurableSet).nullMeasurableSet)
      (fun _ _ hm _ hξ ↦ ⟨hξ.1, hξ.2.trans_le (by gcongr)⟩) ⟨0, measure_ne_top P (S 0)⟩
    simpa [Function.comp_def, hS_inter] using h
  obtain ⟨m, hm⟩ :=
    (hP_tend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hc)))).exists
  set δ : ℝ := 1 / ((m : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hP_real_Sm : P.real (S m) ≤ c / 2 := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm.le
    rwa [ENNReal.toReal_ofReal (half_pos hc).le] at hle
  have hlower : ∀ k, δ * (c / 2) ≤ ∫ ξ in A k, g ξ ∂P := fun k ↦ by
    let G_k : Set (EuclideanSpace ℝ (Fin d)) := A k ∩ {ξ ∈ U | δ ≤ g ξ}
    have hG_meas : MeasurableSet G_k := (hAm k).inter (hU.measurableSet.inter
      (isClosed_le continuous_const (by fun_prop : Continuous g)).measurableSet)
    have hA_sub : A k ⊆ G_k ∪ S m := fun ξ hξ ↦ by
      by_cases hle : δ ≤ g ξ
      · exact Or.inl ⟨hξ, hAU k hξ, hle⟩
      · exact Or.inr ⟨hAU k hξ, lt_of_not_ge hle⟩
    have hc_le_G : c / 2 ≤ P.real G_k := by
      linarith [hPA k, (measureReal_mono hA_sub).trans (measureReal_union_le G_k (S m))]
    have hg_int_A : IntegrableOn g (A k) P :=
      (integrable_const (f z)).integrableOn.sub
        (f.integrable_comp (hint.integrableOn (s := A k)))
    have hg_nonneg_A : 0 ≤ᵐ[P.restrict (A k)] g := by
      filter_upwards [ae_restrict_mem (hAm k)] with ξ hξ
      exact (sub_pos.mpr (hf ξ (hAU k hξ))).le
    have hmono1 : ∫ ξ in G_k, g ξ ∂P ≤ ∫ ξ in A k, g ξ ∂P :=
      setIntegral_mono_set hg_int_A hg_nonneg_A (Eventually.of_forall fun _ h ↦ h.1)
    have hmono2 : ∫ _ in G_k, δ ∂P ≤ ∫ ξ in G_k, g ξ ∂P := by
      refine setIntegral_mono_ae_restrict (integrable_const δ).integrableOn
        (hg_int_A.mono_set Set.inter_subset_left) ?_
      filter_upwards [ae_restrict_mem hG_meas] with ξ hξ; exact hξ.2.2
    calc δ * (c / 2) ≤ δ * P.real G_k := by gcongr
      _ = ∫ _ in G_k, δ ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ξ in A k, g ξ ∂P := hmono2.trans hmono1
  have hRHS_eq : ∀ k, ∫ ξ in A k, g ξ ∂P = P.real (A k) * (f z - f (cellBarycenter P (A k))) := by
    intro k
    have hPA_pos : 0 < P (A k) := by
      by_contra h0
      have heq0 : P (A k) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
      linarith [hPA k, show P.real (A k) = 0 by simp [Measure.real, heq0]]
    have hcomm := f.integral_comp_comm (hint.integrableOn (s := A k))
    change ∫ ξ in A k, f ξ ∂P = f (∫ ξ in A k, ξ ∂P) at hcomm
    rw [integral_sub (f := fun _ ↦ f z) (g := fun ξ ↦ f ξ)
      (integrable_const (f z)).integrableOn
      (f.integrable_comp (hint.integrableOn (s := A k))),
      setIntegral_const, smul_eq_mul, hcomm, ← measureReal_smul_cellBarycenter hPA_pos,
      map_smul, smul_eq_mul]
    ring
  have hRHS_tend : Tendsto (fun k ↦ ∫ ξ in A k, g ξ ∂P) atTop (𝓝 0) := by
    simp_rw [hRHS_eq]
    have hdiff : Tendsto (fun k ↦ |f z - f (cellBarycenter P (A k))|) atTop (𝓝 0) := by
      simpa [sub_self] using
        ((tendsto_const_nhds (x := f z)).sub (f.continuous.continuousAt.tendsto.comp htend)).abs
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (by simpa using (tendsto_const_nhds (x := P.real Set.univ)).mul hdiff))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_right (measureReal_mono (Set.subset_univ _)) (abs_nonneg _)
  linarith [ge_of_tendsto hRHS_tend (Eventually.of_forall hlower), mul_pos hδ (half_pos hc)]

/-- **Bregman barycenter identity** (parallel-axis theorem): for any measurable `A ⊆ U` of
positive `P`-measure on which `F` and `id` are integrable, the integral of `bregmanDiv F · a` over
`A` splits into the integral centered at `cellBarycenter P A` plus `P.real A` times the divergence
from `cellBarycenter P A` to `a`. -/
theorem setIntegral_bregmanDiv_eq_add_barycenter {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFd : DifferentiableOn ℝ F U)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P]
    {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A) (hAU : A ⊆ U) (hPA : 0 < P A)
    (hint_id : Integrable id P) (hint_F : Integrable (fun ξ ↦ |F ξ|) P)
    (a : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ in A, bregmanDiv F ξ a ∂P =
      ∫ ξ in A, bregmanDiv F ξ (cellBarycenter P A) ∂P +
        P.real A * bregmanDiv F (cellBarycenter P A) a := by
  set y : EuclideanSpace ℝ (Fin d) := cellBarycenter P A
  set v : EuclideanSpace ℝ (Fin d) := gradient F y - gradient F a
  have hint_FA : IntegrableOn F A P :=
    ⟨(hFd.continuousOn.mono hAU).aestronglyMeasurable hAm, by
      simpa [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs, abs_abs] using
        (hint_F.integrableOn (s := A)).hasFiniteIntegral⟩
  have hint_idA : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ) A P := hint_id.integrableOn
  have hint_div : ∀ b, IntegrableOn (fun ξ ↦ bregmanDiv F ξ b) A P := fun b ↦ by
    simpa [bregmanDiv_def] using
      (hint_FA.fun_sub (integrable_const (F b)).integrableOn).fun_sub
        ((innerSL ℝ (gradient F b)).integrable_comp
          (hint_idA.fun_sub (integrable_const b).integrableOn))
  have hint_v : IntegrableOn (fun ξ ↦ ⟪v, ξ - y⟫_ℝ) A P :=
    (innerSL ℝ v).integrable_comp (hint_idA.fun_sub (integrable_const y).integrableOn)
  have hzero : ∫ ξ in A, ⟪v, ξ - y⟫_ℝ ∂P = 0 := by
    have hcomm := (innerSL ℝ v).integral_comp_comm
      (hint_idA.fun_sub (integrable_const y).integrableOn)
    change ∫ ξ in A, ⟪v, ξ - y⟫_ℝ ∂P = ⟪v, ∫ ξ in A, (ξ - y) ∂P⟫_ℝ at hcomm
    have hxy : ∫ ξ in A, (ξ - y) ∂P = 0 := by
      rw [integral_sub hint_idA (integrable_const y).integrableOn,
        setIntegral_const, ← measureReal_smul_cellBarycenter hPA, sub_self]
    rw [hcomm, hxy, inner_zero_right]
  calc ∫ ξ in A, bregmanDiv F ξ a ∂P
    _ = ∫ ξ in A, (bregmanDiv F ξ y + (bregmanDiv F y a + ⟪v, ξ - y⟫_ℝ)) ∂P :=
      setIntegral_congr_fun hAm fun ξ _ ↦ by
        simp only [bregmanDiv_def, v, inner_sub_left, inner_sub_right]; ring
    _ = ∫ ξ in A, bregmanDiv F ξ y ∂P + ∫ ξ in A, (bregmanDiv F y a + ⟪v, ξ - y⟫_ℝ) ∂P :=
      integral_add (hint_div y) ((integrable_const (bregmanDiv F y a)).integrableOn.add hint_v)
    _ = ∫ ξ in A, bregmanDiv F ξ y ∂P +
        ((∫ _ in A, bregmanDiv F y a ∂P) + ∫ ξ in A, ⟪v, ξ - y⟫_ℝ ∂P) := by
      rw [integral_add (integrable_const (bregmanDiv F y a)).integrableOn hint_v]
    _ = ∫ ξ in A, bregmanDiv F ξ y ∂P + P.real A * bregmanDiv F y a := by
      rw [setIntegral_const, smul_eq_mul, hzero, add_zero]

private lemma integrable_id_of_lintegral_max_lt_top {P : Measure (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ∂P < ⊤) : Integrable id P := by
  refine ⟨aestronglyMeasurable_id, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine (lintegral_mono fun ξ ↦ ?_).trans_lt hmom
  rw [id_eq, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

private lemma integrable_F_of_lintegral_max_lt_top {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hFd : DifferentiableOn ℝ F U)
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ∂P < ⊤) : Integrable F P := by
  have hae : AEStronglyMeasurable F P := by
    have haeU := hFd.continuousOn.aestronglyMeasurable (μ := P) hU.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hP)] at haeU
  refine ⟨hae, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine (lintegral_mono fun ξ ↦ ?_).trans_lt hmom
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

private lemma integrable_bregmanDiv_r2 {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hFd : DifferentiableOn ℝ F U)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ∂P < ⊤) (a : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ξ ↦ bregmanDiv F ξ a) P := by
  have hint_F := integrable_F_of_lintegral_max_lt_top hU hFd hP hmom
  have hint_id := integrable_id_of_lintegral_max_lt_top hmom
  have hlin : Integrable (fun ξ ↦ ⟪gradient F a, ξ - a⟫_ℝ) P :=
    (innerSL ℝ (gradient F a)).integrable_comp (hint_id.sub (integrable_const a))
  rw [show (fun ξ ↦ bregmanDiv F ξ a) =
      (F - fun _ ↦ F a) - fun ξ ↦ ⟪gradient F a, ξ - a⟫_ℝ from
    funext fun ξ ↦ bregmanDiv_def F ξ a]
  exact (hint_F.sub (integrable_const (F a))).sub hlin

private lemma continuousOn_bregmanDiv {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFd : DifferentiableOn ℝ F U)
    (a : EuclideanSpace ℝ (Fin d)) : ContinuousOn (fun ξ ↦ bregmanDiv F ξ a) U := by
  have hlin : ContinuousOn (fun ξ ↦ ⟪gradient F a, ξ - a⟫_ℝ) U :=
    ((innerSL ℝ (gradient F a)).continuous.comp (continuous_id.sub continuous_const)).continuousOn
  simpa [bregmanDiv_def] using (hFd.continuousOn.fun_sub continuousOn_const).fun_sub hlin

private lemma continuousOn_finset_inf' {U : Set (EuclideanSpace ℝ (Fin d))}
    {Γ : Finset (EuclideanSpace ℝ (Fin d))} (hΓ : Γ.Nonempty)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ a ∈ Γ, ContinuousOn (fun ξ ↦ g ξ a) U) :
    ContinuousOn (fun ξ ↦ Γ.inf' hΓ fun a ↦ g ξ a) U := by
  induction hΓ using Finset.Nonempty.cons_induction with
  | singleton a => simpa [Finset.inf'_singleton] using hg a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have heq : (fun ξ ↦ (Finset.cons a t ha).inf' (Finset.cons_nonempty ha) fun b ↦ g ξ b) =
        fun ξ ↦ g ξ a ⊓ t.inf' ht fun b ↦ g ξ b := by
      ext ξ; exact Finset.inf'_cons ht (fun b ↦ g ξ b) (hb := ha)
    rw [heq]
    exact (hg a (Finset.mem_cons_self a t)).inf (ih fun b hb ↦ hg b (Finset.mem_cons_of_mem hb))

private lemma integrable_finset_inf'_bregmanDiv {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFconv : ConvexOn ℝ U F) (hU : IsOpen U)
    (hFd : DifferentiableOn ℝ F U) {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ∂P < ⊤)
    {Γ : Finset (EuclideanSpace ℝ (Fin d))} (hΓne : Γ.Nonempty) (hΓU : (Γ : Set _) ⊆ U) :
    Integrable (fun ξ ↦ Γ.inf' hΓne fun a ↦ bregmanDiv F ξ a) P := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ Γ.inf' hΓne fun a ↦ bregmanDiv F ξ a
  have hcont_f : ContinuousOn f U :=
    continuousOn_finset_inf' hΓne fun a _ ↦ continuousOn_bregmanDiv hFd a
  have hf_aesm : AEStronglyMeasurable f P := by
    have haeU := hcont_f.aestronglyMeasurable (μ := P) hU.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hP)] at haeU
  let a₀ := hΓne.choose
  have ha₀ : a₀ ∈ Γ := hΓne.choose_spec
  refine (integrable_bregmanDiv_r2 hU hFd hP hmom a₀).mono' hf_aesm ?_
  filter_upwards [ae_iff.mpr hP] with ξ hξ
  have hnn : 0 ≤ f ξ := (Finset.le_inf' hΓne _) fun a ha ↦
    bregmanDiv_nonneg_of_convexOn hFconv hU hFd hξ (hΓU ha)
  have hle : f ξ ≤ bregmanDiv F ξ a₀ := Finset.inf'_le (fun a ↦ bregmanDiv F ξ a) ha₀
  rw [Real.norm_of_nonneg hnn]
  exact hle

private lemma bregmanQuantDistortion_lt_top_r2 {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFconv : ConvexOn ℝ U F) (hU : IsOpen U)
    (hFd : DifferentiableOn ℝ F U) (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ∂P < ⊤)
    {Γ : Finset (EuclideanSpace ℝ (Fin d))} (hΓne : Γ.Nonempty) (hΓU : (Γ : Set _) ⊆ U) :
    bregmanQuantDistortion F P 2 Γ < ⊤ := by
  obtain ⟨a, ha⟩ := hΓne
  have h1 : bregmanQuantDistortion F P 2 Γ ≤ bregmanQuantDistortion F P 2 {a} :=
    quantizationDistortion_mono_finset (bregmanSqrtDist F) P (by norm_num)
      (Finset.singleton_nonempty a) (Finset.singleton_subset_iff.mpr ha)
  have hmom' : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ ((2 : ℝ) / 2) ∂P < ⊤ := by
    simpa [show (2 : ℝ) / 2 = 1 by norm_num] using hmom
  exact h1.trans_lt (bregmanQuantDistortion_singleton_lt_top hFconv hU hFd P hP (by norm_num)
    (hΓU ha) hmom')

private lemma bregmanTupleDistortion_lt_top_r2 {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFconv : ConvexOn ℝ U F) (hU : IsOpen U)
    (hFd : DifferentiableOn ℝ F U) (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hxU : ∀ i, x i ∈ U) :
    bregmanTupleDistortion F P 2 x < ⊤ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [bregmanTupleDistortion_def]
  exact bregmanQuantDistortion_lt_top_r2 hFconv hU hFd P hP hmom
    (Finset.univ_nonempty.image x) (by simp [Set.range_subset_iff, hxU])

private lemma realBregmanQuantDistortion_eq_integral {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFconv : ConvexOn ℝ U F) (hU : IsOpen U)
    (hFd : DifferentiableOn ℝ F U) (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ∂P < ⊤)
    {Γ : Finset (EuclideanSpace ℝ (Fin d))} (hΓne : Γ.Nonempty) (hΓU : (Γ : Set _) ⊆ U) :
    realBregmanQuantDistortion F P 2 Γ =
      ∫ ξ, Γ.inf' hΓne (fun a ↦ bregmanDiv F ξ a) ∂P := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ Γ.inf' hΓne fun a ↦ bregmanDiv F ξ a
  have hf_int := integrable_finset_inf'_bregmanDiv hFconv hU hFd hP hmom hΓne hΓU
  have hf_nn : ∀ᵐ ξ ∂P, 0 ≤ f ξ := by
    filter_upwards [ae_iff.mpr hP] with ξ hξ
    exact (Finset.le_inf' hΓne _) fun a ha ↦
      bregmanDiv_nonneg_of_convexOn hFconv hU hFd hξ (hΓU ha)
  rw [realBregmanQuantDistortion_def,
    bregmanQuantDistortion_eq_lintegral_rpow_div_two hFconv hU hFd P hP (by norm_num) hΓU hΓne]
  have hrpow : (fun ξ ↦ ENNReal.ofReal (f ξ ^ ((2 : ℝ) / 2))) = fun ξ ↦ ENNReal.ofReal (f ξ) := by
    ext ξ; norm_num
  change (∫⁻ ξ, ENNReal.ofReal (f ξ ^ ((2 : ℝ) / 2)) ∂P).toReal = _
  rw [hrpow, ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hf_nn)]

private lemma realBregmanTupleDistortion_eq_sum_setIntegral {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFconv : ConvexOn ℝ U F) (hU : IsOpen U)
    (hFd : DifferentiableOn ℝ F U) {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hxU : ∀ i, x i ∈ U) :
    realBregmanTupleDistortion F P 2 x =
      ∑ i : Fin n, ∫ ξ in bregmanVoronoiCell F U x i, bregmanDiv F ξ (x i) ∂P := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let Γ := Finset.univ.image x
  have hΓne : Γ.Nonempty := Finset.univ_nonempty.image x
  have hΓU : (Γ : Set _) ⊆ U := by simp [Γ, Set.range_subset_iff, hxU]
  have hf_int := integrable_finset_inf'_bregmanDiv hFconv hU hFd hP hmom hΓne hΓU
  have hU_eq : U = ⋃ i ∈ (Finset.univ : Finset (Fin n)), bregmanVoronoiCell F U x i := by
    simp only [Finset.mem_univ, Set.iUnion_true, iUnion_bregmanVoronoiCell_eq F U hn x]
  rw [realBregmanTupleDistortion_def, bregmanTupleDistortion_def,
    ← realBregmanQuantDistortion_def,
    realBregmanQuantDistortion_eq_integral hFconv hU hFd P hP hmom hΓne hΓU,
    integral_eq_setIntegral (ae_iff.mpr hP)]
  conv_lhs => rw [hU_eq]
  rw [integral_biUnion_finset Finset.univ
    (fun i _ ↦ measurableSet_bregmanVoronoiCell F hU.measurableSet x i)
    ((pairwiseDisjoint_bregmanVoronoiCell F U x).set_pairwise _) (fun _ _ ↦ hf_int.integrableOn)]
  refine Finset.sum_congr rfl fun i _ ↦
    setIntegral_congr_fun (measurableSet_bregmanVoronoiCell F hU.measurableSet x i) fun ξ hξ ↦ ?_
  have hW := (mem_bregmanVoronoiClosed_iff.mp (bregmanVoronoiCell_subset_closed F U x i hξ)).2
  refine le_antisymm
    (Finset.inf'_le (fun a ↦ bregmanDiv F ξ a) (Finset.mem_image_of_mem x (Finset.mem_univ i)))
    ((Finset.le_inf' hΓne _) fun a ha ↦ ?_)
  rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
  exact hW j

private lemma realBregmanTupleDistortion_le_sum_setIntegral_partition
    {U : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hFconv : ConvexOn ℝ U F) (hU : IsOpen U) (hFd : DifferentiableOn ℝ F U)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ∂P < ⊤) {n : ℕ} (hn : 1 ≤ n)
    {y : Fin n → EuclideanSpace ℝ (Fin d)} (hyU : ∀ i, y i ∈ U)
    {A : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hAm : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (Disjoint on A)) (hUnion : (⋃ i, A i) = U) :
    realBregmanTupleDistortion F P 2 y ≤ ∑ i : Fin n, ∫ ξ in A i, bregmanDiv F ξ (y i) ∂P := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let Γ := Finset.univ.image y
  have hΓne : Γ.Nonempty := Finset.univ_nonempty.image y
  have hΓU : (Γ : Set _) ⊆ U := by simp [Γ, Set.range_subset_iff, hyU]
  have hf_int := integrable_finset_inf'_bregmanDiv hFconv hU hFd hP hmom hΓne hΓU
  have hU_eq : U = ⋃ i ∈ (Finset.univ : Finset (Fin n)), A i := by
    simp only [Finset.mem_univ, Set.iUnion_true, hUnion]
  rw [realBregmanTupleDistortion_def, bregmanTupleDistortion_def,
    ← realBregmanQuantDistortion_def,
    realBregmanQuantDistortion_eq_integral hFconv hU hFd P hP hmom hΓne hΓU,
    integral_eq_setIntegral (ae_iff.mpr hP)]
  conv_lhs => rw [hU_eq]
  rw [integral_biUnion_finset Finset.univ (fun i _ ↦ hAm i) (hdisj.set_pairwise _)
    (fun _ _ ↦ hf_int.integrableOn)]
  refine Finset.sum_le_sum fun i _ ↦ setIntegral_mono_on hf_int.integrableOn
    (integrable_bregmanDiv_r2 hU hFd hP hmom (y i)).integrableOn (hAm i) fun ξ _ ↦ ?_
  exact Finset.inf'_le (fun a ↦ bregmanDiv F ξ a) (Finset.mem_image_of_mem y (Finset.mem_univ i))

/-- Quantitative Lloyd / barycenter optimality step for `r = 2`: replacing each codeword `x i`
with positive Voronoi mass by its cell barycenter `y i` lowers the distortion by at least
`∑ i, P.real (C_i) * bregmanDiv F (y i) (x i)`. -/
theorem bregmanTupleDistortion_barycenter_le {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFconv : ConvexOn ℝ U F) (hU : IsOpen U)
    (hFd : DifferentiableOn ℝ F U) {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hxU : ∀ i, x i ∈ U) :
    let y : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦
      if 0 < P (bregmanVoronoiCell F U x i) then
        cellBarycenter P (bregmanVoronoiCell F U x i)
      else x i
    (∀ i, y i ∈ U) ∧
      realBregmanTupleDistortion F P 2 y +
        ∑ i : Fin n, P.real (bregmanVoronoiCell F U x i) * bregmanDiv F (y i) (x i) ≤
        realBregmanTupleDistortion F P 2 x := by
  intro y
  have hint_id := integrable_id_of_lintegral_max_lt_top hmom
  have hint_F_abs := (integrable_F_of_lintegral_max_lt_top hU hFd hP hmom).abs
  have hyU : ∀ i, y i ∈ U := fun i ↦ by
    dsimp only [y]; split_ifs with hpos
    · exact cellBarycenter_mem_open_convex hU hFconv.1
        (measurableSet_bregmanVoronoiCell F hU.measurableSet x i)
        ((bregmanVoronoiCell_subset_closed F U x i).trans (bregmanVoronoiClosed_subset F U x i))
        hpos hint_id
    · exact hxU i
  refine ⟨hyU, ?_⟩
  have hle_y := realBregmanTupleDistortion_le_sum_setIntegral_partition hFconv hU hFd hP hmom hn
    hyU (measurableSet_bregmanVoronoiCell F hU.measurableSet x)
    (pairwiseDisjoint_bregmanVoronoiCell F U x) (iUnion_bregmanVoronoiCell_eq F U hn x)
  have heq_x := realBregmanTupleDistortion_eq_sum_setIntegral hFconv hU hFd hP hmom hn hxU
  have hterm : ∀ i : Fin n,
      ∫ ξ in bregmanVoronoiCell F U x i, bregmanDiv F ξ (y i) ∂P +
        P.real (bregmanVoronoiCell F U x i) * bregmanDiv F (y i) (x i) =
      ∫ ξ in bregmanVoronoiCell F U x i, bregmanDiv F ξ (x i) ∂P := fun i ↦ by
    dsimp only [y]
    by_cases hpos : 0 < P (bregmanVoronoiCell F U x i)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
      exact (setIntegral_bregmanDiv_eq_add_barycenter hFd
        (measurableSet_bregmanVoronoiCell F hU.measurableSet x i)
        ((bregmanVoronoiCell_subset_closed F U x i).trans (bregmanVoronoiClosed_subset F U x i))
        hpos hint_id hint_F_abs (x i)).symm
    · have h0 : P (bregmanVoronoiCell F U x i) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hpos)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos,
        show P.real (bregmanVoronoiCell F U x i) = 0 by simp [Measure.real, h0],
        zero_mul, add_zero]
  refine (add_le_add hle_y le_rfl).trans_eq ?_
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ hterm i, ← heq_x]

end BarycenterAndDistortion

/-! ### 2. Stationarity (Master Equation) and Voronoi Boundary Zero-Mass -/

section MasterEquationAndBoundary

variable {d : ℕ}

/-- **Master equation** (`thm:Existence-bis(b)`): every `r = 2` optimal `n`-tuple `x` over `U`
satisfies `P.real (C_i(x)) • x_i - ∫_{C_i(x)} ξ dP = 0` for all `i`. -/
theorem bregmanQuantizer_r2_masterEq {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFstrict : StrictConvexOn ℝ U F) (hU : IsOpen U)
    (hFd : DifferentiableOn ℝ F U) {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hxU : ∀ i, x i ∈ U)
    (hopt : ∀ y : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ U) →
      realBregmanTupleDistortion F P 2 x ≤ realBregmanTupleDistortion F P 2 y)
    (i : Fin n) :
    P.real (bregmanVoronoiCell F U x i) • x i -
      ∫ ξ in bregmanVoronoiCell F U x i, ξ ∂P = 0 := by
  let y : Fin n → EuclideanSpace ℝ (Fin d) := fun j ↦
    if 0 < P (bregmanVoronoiCell F U x j) then
      cellBarycenter P (bregmanVoronoiCell F U x j)
    else x j
  obtain ⟨hyU, hle⟩ :=
    bregmanTupleDistortion_barycenter_le hFstrict.convexOn hU hFd hP hmom hn hxU
  have hsum_nn : ∀ j ∈ Finset.univ,
      0 ≤ P.real (bregmanVoronoiCell F U x j) * bregmanDiv F (y j) (x j) := fun j _ ↦
    mul_nonneg measureReal_nonneg
      (bregmanDiv_nonneg_of_convexOn hFstrict.convexOn hU hFd (hyU j) (hxU j))
  have hopt_y := hopt y hyU
  have hsum0 : ∑ j : Fin n, P.real (bregmanVoronoiCell F U x j) * bregmanDiv F (y j) (x j) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg hsum_nn)
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hsum_nn).mp hsum0 i (Finset.mem_univ i)
  by_cases hpos : 0 < P (bregmanVoronoiCell F U x i)
  · have hr_pos := ENNReal.toReal_pos hpos.ne' (measure_ne_top P _)
    have hyi_bary : y i = cellBarycenter P (bregmanVoronoiCell F U x i) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hpos h
    have hyi_eq : x i = cellBarycenter P (bregmanVoronoiCell F U x i) := by
      rw [← hyi_bary]
      exact ((bregmanDiv_eq_zero_iff hFstrict hU hFd (hyU i) (hxU i)).mp
        ((mul_eq_zero.mp hi0).resolve_left hr_pos.ne')).symm
    rw [hyi_eq, measureReal_smul_cellBarycenter hpos, sub_self]
  · have h0 : P (bregmanVoronoiCell F U x i) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hpos)
    have hr0 : P.real (bregmanVoronoiCell F U x i) = 0 := by simp [Measure.real, h0]
    simp [hr0, Measure.restrict_eq_zero.mpr h0]

/-- On any cell of positive measure, an `r = 2` optimal quantizer component equals the cell
barycenter. -/
theorem bregmanQuantizer_r2_eq_cellBarycenter {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFstrict : StrictConvexOn ℝ U F) (hU : IsOpen U)
    (hFd : DifferentiableOn ℝ F U) {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hxU : ∀ i, x i ∈ U)
    (hopt : ∀ y : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ U) →
      realBregmanTupleDistortion F P 2 x ≤ realBregmanTupleDistortion F P 2 y)
    {i : Fin n} (hpos : 0 < P (bregmanVoronoiCell F U x i)) :
    x i = cellBarycenter P (bregmanVoronoiCell F U x i) := by
  have heq : P.real (bregmanVoronoiCell F U x i) • x i =
      P.real (bregmanVoronoiCell F U x i) • cellBarycenter P (bregmanVoronoiCell F U x i) := by
    rw [measureReal_smul_cellBarycenter hpos]
    exact sub_eq_zero.mp (bregmanQuantizer_r2_masterEq hFstrict hU hFd hP hmom hn hxU hopt i)
  exact smul_right_injective (EuclideanSpace ℝ (Fin d))
    (ENNReal.toReal_pos hpos.ne' (measure_ne_top P _)).ne' heq

private lemma bregmanQuantizer_r2_cell_inter_closed_null
    {U : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hFstrict : StrictConvexOn ℝ U F) (hU : IsOpen U) (hFd : DifferentiableOn ℝ F U)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hxU : ∀ i, x i ∈ U)
    (hopt : ∀ y : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ U) →
      realBregmanTupleDistortion F P 2 x ≤ realBregmanTupleDistortion F P 2 y)
    {k m : Fin n} (hkm_ne : x k ≠ x m) :
    P (bregmanVoronoiCell F U x k ∩ bregmanVoronoiClosed F U x m) = 0 := by
  classical
  have hkm : k ≠ m := fun h ↦ hkm_ne (congrArg x h)
  by_contra hA_ne
  have hA_pos : 0 < P (bregmanVoronoiCell F U x k ∩ bregmanVoronoiClosed F U x m) :=
    pos_iff_ne_zero.mpr hA_ne
  let Ck := bregmanVoronoiCell F U x k
  let Cm := bregmanVoronoiCell F U x m
  let A := Ck ∩ bregmanVoronoiClosed F U x m
  let B := Ck \ A
  let D := Cm ∪ A
  have hCk_m := measurableSet_bregmanVoronoiCell F hU.measurableSet x k
  have hCm_m := measurableSet_bregmanVoronoiCell F hU.measurableSet x m
  have hA_m := hCk_m.inter (measurableSet_bregmanVoronoiClosed F hU.measurableSet x m)
  have hB_m := hCk_m.diff hA_m
  have hD_m := hCm_m.union hA_m
  have hCk_sub_U : Ck ⊆ U :=
    (bregmanVoronoiCell_subset_closed F U x k).trans (bregmanVoronoiClosed_subset F U x k)
  have hB_sub_U : B ⊆ U := Set.sdiff_subset.trans hCk_sub_U
  have hD_sub_U : D ⊆ U := Set.union_subset
    ((bregmanVoronoiCell_subset_closed F U x m).trans (bregmanVoronoiClosed_subset F U x m))
    (Set.inter_subset_left.trans hCk_sub_U)
  have hD_pos : 0 < P D := hA_pos.trans_le (measure_mono Set.subset_union_right)
  have hint_id : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ) P :=
    integrable_id_of_lintegral_max_lt_top hmom
  have hint_F_abs := (integrable_F_of_lintegral_max_lt_top hU hFd hP hmom).abs
  let ym := cellBarycenter P D
  let yk := if 0 < P B then cellBarycenter P B else x k
  have hymU : ym ∈ U := cellBarycenter_mem_open_convex hU hFstrict.1 hD_m hD_sub_U hD_pos hint_id
  have hykU : yk ∈ U := by
    dsimp only [yk]; split_ifs with hBp
    · exact cellBarycenter_mem_open_convex hU hFstrict.1 hB_m hB_sub_U hBp hint_id
    · exact hxU k
  let x' : Fin n → EuclideanSpace ℝ (Fin d) := fun l ↦
    if l = k then yk else if l = m then ym else x l
  have hx'U : ∀ l, x' l ∈ U := fun l ↦ by
    dsimp only [x']; split_ifs <;> [exact hykU; exact hymU; exact hxU l]
  have hx'k : x' k = yk := by simp [x']
  have hx'm : x' m = ym := by simp [x', hkm.symm]
  have hx'l : ∀ l, l ≠ k → l ≠ m → x' l = x l := fun l h1 h2 ↦ by simp [x', h1, h2]
  let Pset : Fin n → Set (EuclideanSpace ℝ (Fin d)) := fun l ↦
    if l = k then B else if l = m then D else bregmanVoronoiCell F U x l
  have hPk : Pset k = B := by simp [Pset]
  have hPm : Pset m = D := by simp [Pset, hkm.symm]
  have hPl : ∀ l, l ≠ k → l ≠ m → Pset l = bregmanVoronoiCell F U x l := fun l h1 h2 ↦ by
    simp [Pset, h1, h2]
  have hPset_m : ∀ l, MeasurableSet (Pset l) := fun l ↦ by
    dsimp only [Pset]; split_ifs
    · exact hB_m
    · exact hD_m
    · exact measurableSet_bregmanVoronoiCell F hU.measurableSet x l
  have hdisj_km : Disjoint Ck Cm := pairwiseDisjoint_bregmanVoronoiCell F U x hkm
  have hPset_disj : Pairwise (Disjoint on Pset) := by
    have hdisj := fun {a b} (hab : a ≠ b) ↦
      Set.disjoint_left.mp (pairwiseDisjoint_bregmanVoronoiCell F U x hab)
    have hmem : ∀ l ξ, ξ ∈ Pset l →
        (ξ ∈ bregmanVoronoiCell F U x l ∧ (l = k → ξ ∉ A)) ∨ (l = m ∧ ξ ∈ A) := by
      intro l ξ hξ; dsimp only [Pset] at hξ
      split_ifs at hξ with hlk hlm
      · rcases hlk with rfl; exact Or.inl ⟨hξ.1, fun _ ↦ hξ.2⟩
      · rcases hlm with rfl
        rcases hξ with h | h <;> [exact Or.inl ⟨h, fun h' ↦ absurd h'.symm hkm⟩;
          exact Or.inr ⟨rfl, h⟩]
      · exact Or.inl ⟨hξ, fun h' ↦ absurd h' hlk⟩
    refine fun l₁ l₂ hne ↦ Set.disjoint_left.mpr fun ξ h1 h2 ↦ ?_
    rcases hmem l₁ ξ h1 with ⟨h1C, h1nA⟩ | ⟨rfl, h1A⟩ <;>
      rcases hmem l₂ ξ h2 with ⟨h2C, h2nA⟩ | ⟨rfl, h2A⟩
    · exact hdisj hne h1C h2C
    · by_cases h1k : l₁ = k
      · exact h1nA h1k h2A
      · exact hdisj h1k h1C h2A.1
    · by_cases h2k : l₂ = k
      · exact h2nA h2k h1A
      · exact hdisj (fun h ↦ h2k h.symm) h1A.1 h2C
    · exact hne rfl
  have hPset_union : (⋃ l, Pset l) = U := by
    rw [← iUnion_bregmanVoronoiCell_eq F U hn x]
    refine Set.Subset.antisymm (Set.iUnion_subset fun l ↦ ?_) (Set.iUnion_subset fun l ξ hξ ↦ ?_)
    · by_cases hlk : l = k
      · rw [hlk, hPk]; exact Set.sdiff_subset.trans (Set.subset_iUnion _ k)
      · by_cases hlm : l = m
        · rw [hlm, hPm]; exact Set.union_subset (Set.subset_iUnion _ m)
            (Set.inter_subset_left.trans (Set.subset_iUnion _ k))
        · rw [hPl l hlk hlm]; exact Set.subset_iUnion _ l
    · by_cases hlk : l = k
      · rw [hlk] at hξ
        by_cases hA : ξ ∈ A
        · exact Set.mem_iUnion.mpr ⟨m, hPm ▸ Or.inr hA⟩
        · exact Set.mem_iUnion.mpr ⟨k, hPk ▸ ⟨hξ, hA⟩⟩
      · by_cases hlm : l = m
        · rw [hlm] at hξ; exact Set.mem_iUnion.mpr ⟨m, hPm ▸ Or.inl hξ⟩
        · exact Set.mem_iUnion.mpr ⟨l, hPl l hlk hlm ▸ hξ⟩
  have hle_x' := realBregmanTupleDistortion_le_sum_setIntegral_partition hFstrict.convexOn hU hFd
    hP hmom hn hx'U hPset_m hPset_disj hPset_union
  have heq_x := realBregmanTupleDistortion_eq_sum_setIntegral hFstrict.convexOn hU hFd hP hmom
    hn hxU
  have hint_div := integrable_bregmanDiv_r2 hU hFd hP hmom
  have hint_Ck_split : ∫ ξ in Ck, bregmanDiv F ξ (x k) ∂P =
      ∫ ξ in B, bregmanDiv F ξ (x k) ∂P + ∫ ξ in A, bregmanDiv F ξ (x k) ∂P := by
    rw [show Ck = B ∪ A from (Set.sdiff_union_of_subset Set.inter_subset_left).symm]
    exact setIntegral_union disjoint_sdiff_self_left hA_m (hint_div _).integrableOn
      (hint_div _).integrableOn
  have hint_D_eq : ∫ ξ in Cm, bregmanDiv F ξ (x m) ∂P + ∫ ξ in A, bregmanDiv F ξ (x k) ∂P =
      ∫ ξ in D, bregmanDiv F ξ (x m) ∂P := by
    rw [setIntegral_congr_fun hA_m fun ξ hξ ↦ le_antisymm
      ((mem_bregmanVoronoiClosed_iff.mp (bregmanVoronoiCell_subset_closed F U x k hξ.1)).2 m)
      ((mem_bregmanVoronoiClosed_iff.mp hξ.2).2 k)]
    exact (setIntegral_union (hdisj_km.symm.mono_right Set.inter_subset_left) hA_m
      (hint_div _).integrableOn (hint_div _).integrableOn).symm
  have hterm_m : ∫ ξ in D, bregmanDiv F ξ (x' m) ∂P + P.real D * bregmanDiv F ym (x m) =
      ∫ ξ in D, bregmanDiv F ξ (x m) ∂P := by
    rw [hx'm]
    exact (setIntegral_bregmanDiv_eq_add_barycenter hFd hD_m hD_sub_U hD_pos hint_id
      hint_F_abs (x m)).symm
  have hterm_k : ∫ ξ in B, bregmanDiv F ξ (x' k) ∂P + P.real B * bregmanDiv F yk (x k) =
      ∫ ξ in B, bregmanDiv F ξ (x k) ∂P := by
    rw [hx'k]; dsimp only [yk]
    by_cases hBp : 0 < P B
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hBp h]
      exact (setIntegral_bregmanDiv_eq_add_barycenter hFd hB_m hB_sub_U hBp hint_id
        hint_F_abs (x k)).symm
    · have hB0 : P B = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hBp)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hBp,
        show P.real B = 0 by simp [Measure.real, hB0], zero_mul, add_zero]
  have hsum_Pset : ∑ l : Fin n, ∫ ξ in Pset l, bregmanDiv F ξ (x' l) ∂P +
      (P.real D * bregmanDiv F ym (x m) + P.real B * bregmanDiv F yk (x k)) =
      ∑ l : Fin n, ∫ ξ in bregmanVoronoiCell F U x l, bregmanDiv F ξ (x l) ∂P := by
    have hsplit (f₁ : Fin n → ℝ) : ∑ l : Fin n, f₁ l =
        f₁ k + f₁ m + ∑ l ∈ (Finset.univ.erase m).erase k, f₁ l := by
      rw [← Finset.add_sum_erase Finset.univ f₁ (Finset.mem_univ k),
        ← Finset.add_sum_erase (Finset.univ.erase k) f₁
          (Finset.mem_erase.mpr ⟨hkm.symm, Finset.mem_univ m⟩), Finset.erase_right_comm]; ring
    have hrest : ∑ l ∈ (Finset.univ.erase m).erase k, ∫ ξ in Pset l, bregmanDiv F ξ (x' l) ∂P =
        ∑ l ∈ (Finset.univ.erase m).erase k,
          ∫ ξ in bregmanVoronoiCell F U x l, bregmanDiv F ξ (x l) ∂P :=
      Finset.sum_congr rfl fun l hl ↦ by
        obtain ⟨hlk, hl'⟩ := Finset.mem_erase.mp hl
        rw [hPl l hlk (Finset.mem_erase.mp hl').1, hx'l l hlk (Finset.mem_erase.mp hl').1]
    rw [hsplit (fun l ↦ ∫ ξ in Pset l, bregmanDiv F ξ (x' l) ∂P),
      hsplit (fun l ↦ ∫ ξ in bregmanVoronoiCell F U x l, bregmanDiv F ξ (x l) ∂P),
      hrest, hPk, hPm]
    change (∫ ξ in B, bregmanDiv F ξ (x' k) ∂P + ∫ ξ in D, bregmanDiv F ξ (x' m) ∂P + _) +
        (P.real D * bregmanDiv F ym (x m) + P.real B * bregmanDiv F yk (x k)) =
      ∫ ξ in Ck, bregmanDiv F ξ (x k) ∂P + ∫ ξ in Cm, bregmanDiv F ξ (x m) ∂P + _
    linarith [hterm_m, hterm_k, hint_Ck_split, hint_D_eq]
  have hopt_x' := hopt x' hx'U
  have hm_nn : 0 ≤ P.real D * bregmanDiv F ym (x m) := mul_nonneg measureReal_nonneg
    (bregmanDiv_nonneg_of_convexOn hFstrict.convexOn hU hFd hymU (hxU m))
  have hk_nn : 0 ≤ P.real B * bregmanDiv F yk (x k) := mul_nonneg measureReal_nonneg
    (bregmanDiv_nonneg_of_convexOn hFstrict.convexOn hU hFd hykU (hxU k))
  have hm_0 : P.real D * bregmanDiv F ym (x m) = 0 := by linarith
  have hk_0 : P.real B * bregmanDiv F yk (x k) = 0 := by linarith
  have hym_eq := (bregmanDiv_eq_zero_iff hFstrict hU hFd hymU (hxU m)).mp
    ((mul_eq_zero.mp hm_0).resolve_left (ENNReal.toReal_pos hD_pos.ne' (measure_ne_top P _)).ne')
  have hD_int : P.real D • x m = ∫ ξ in D, ξ ∂P :=
    hym_eq ▸ measureReal_smul_cellBarycenter hD_pos
  have hB_int : P.real B • x k = ∫ ξ in B, ξ ∂P := by
    by_cases hBp : 0 < P B
    · have hyk_eq := (bregmanDiv_eq_zero_iff hFstrict hU hFd hykU (hxU k)).mp
        ((mul_eq_zero.mp hk_0).resolve_left
          (ENNReal.toReal_pos hBp.ne' (measure_ne_top P _)).ne')
      rw [← hyk_eq]; dsimp only [yk]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hBp h, measureReal_smul_cellBarycenter hBp]
    · have hB0 : P B = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hBp)
      simp [show P.real B = 0 by simp [Measure.real, hB0], Measure.restrict_eq_zero.mpr hB0]
  have hCk_eq : P.real Ck • x k = ∫ ξ in Ck, ξ ∂P :=
    sub_eq_zero.mp (bregmanQuantizer_r2_masterEq hFstrict hU hFd hP hmom hn hxU hopt k)
  have hCm_eq : P.real Cm • x m = ∫ ξ in Cm, ξ ∂P :=
    sub_eq_zero.mp (bregmanQuantizer_r2_masterEq hFstrict hU hFd hP hmom hn hxU hopt m)
  have hA_int_k : P.real A • x k = ∫ ξ in A, ξ ∂P := by
    rw [show Ck = B ∪ A from (Set.sdiff_union_of_subset Set.inter_subset_left).symm,
      measureReal_union disjoint_sdiff_self_left hA_m, add_smul,
      setIntegral_union disjoint_sdiff_self_left hA_m hint_id.integrableOn hint_id.integrableOn,
      hB_int] at hCk_eq
    exact add_left_cancel hCk_eq
  have hA_int_m : P.real A • x m = ∫ ξ in A, ξ ∂P := by
    have hdisj : Disjoint Cm A := hdisj_km.symm.mono_right Set.inter_subset_left
    change P.real (Cm ∪ A) • x m = ∫ ξ in Cm ∪ A, ξ ∂P at hD_int
    rw [measureReal_union hdisj hA_m, add_smul,
      setIntegral_union hdisj hA_m hint_id.integrableOn hint_id.integrableOn, hCm_eq] at hD_int
    exact add_left_cancel hD_int
  exact hkm_ne (smul_right_injective (EuclideanSpace ℝ (Fin d))
    (ENNReal.toReal_pos hA_pos.ne' (measure_ne_top P _)).ne' (hA_int_k.trans hA_int_m.symm))

/-- **Zero boundary mass** (`thm:Existence-bis(b)`): for any `r = 2` optimal `n`-tuple `x` over
`U`, `P` assigns zero mass to the union of the topological boundaries of its Voronoi cells. -/
theorem measure_iUnion_frontier_bregmanVoronoiCell_eq_zero_r2
    {U : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hFstrict : StrictConvexOn ℝ U F) (hU : IsOpen U) (hFd : DifferentiableOn ℝ F U)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hxU : ∀ i, x i ∈ U)
    (hopt : ∀ y : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ U) →
      realBregmanTupleDistortion F P 2 x ≤ realBregmanTupleDistortion F P 2 y) :
    P (⋃ i : Fin n, frontier (bregmanVoronoiCell F U x i)) = 0 := by
  rw [measure_iUnion_null_iff]
  intro i
  have hsub_fr : frontier (bregmanVoronoiCell F U x i) ⊆
      (frontier (bregmanVoronoiCell F U x i) ∩ U) ∪ Uᶜ := fun ξ hξ ↦ by
    by_cases h : ξ ∈ U <;> [exact Or.inl ⟨hξ, h⟩; exact Or.inr h]
  refine measure_mono_null hsub_fr (measure_union_null ?_ hP)
  refine measure_mono_null (frontier_bregmanVoronoiCell_inter_subset hFstrict hU hFd hxU i) ?_
  simp only [measure_iUnion_null_iff]
  intro j hne
  have hpart : bregmanVoronoiClosed F U x i ∩ bregmanVoronoiClosed F U x j ⊆
      ⋃ k : Fin n, bregmanVoronoiCell F U x k ∩ bregmanVoronoiClosed F U x j ∩
        bregmanVoronoiClosed F U x i := fun ξ ⟨hWi, hWj⟩ ↦ by
    have hξU := bregmanVoronoiClosed_subset F U x i hWi
    rw [← iUnion_bregmanVoronoiCell_eq F U hn x, Set.mem_iUnion] at hξU
    rcases hξU with ⟨k, hk⟩
    exact Set.mem_iUnion.mpr ⟨k, ⟨hk, hWj⟩, hWi⟩
  refine measure_mono_null hpart (measure_iUnion_null fun k ↦ ?_)
  by_cases hki : x k = x i
  · exact measure_mono_null Set.inter_subset_left
      (bregmanQuantizer_r2_cell_inter_closed_null hFstrict hU hFd hP hmom hn hxU hopt
        fun h ↦ hne (h.symm.trans hki))
  · exact measure_mono_null (Set.inter_subset_inter_left _ Set.inter_subset_left)
      (bregmanQuantizer_r2_cell_inter_closed_null hFstrict hU hFd hP hmom hn hxU hopt hki)

end MasterEquationAndBoundary

/-! ### 3. Existence and Support Separation for Optimal `r = 2` Quantizers -/

section ExistenceAndSupport

variable {d : ℕ}

/-- Adding a point `z₀ ∈ P.support ∩ U` outside a nonempty finite codebook `Γ ⊆ U` strictly
decreases `r = 2` Bregman quantization distortion. -/
theorem realBregmanQuantDistortion_insert_lt_of_mem_support
    {U : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hFstrict : StrictConvexOn ℝ U F) (hU : IsOpen U) (hFd : DifferentiableOn ℝ F U)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ∂P < ⊤)
    {Γ : Finset (EuclideanSpace ℝ (Fin d))} (hΓne : Γ.Nonempty) (hΓU : (Γ : Set _) ⊆ U)
    {z₀ : EuclideanSpace ℝ (Fin d)} (hz₀_supp : z₀ ∈ P.support) (hz₀U : z₀ ∈ U)
    (hz₀_not : z₀ ∉ Γ) :
    realBregmanQuantDistortion F P 2 (insert z₀ Γ) < realBregmanQuantDistortion F P 2 Γ := by
  let Γ' := insert z₀ Γ
  have hΓ'ne : Γ'.Nonempty := Finset.insert_nonempty z₀ Γ
  have hΓ'U : (Γ' : Set _) ⊆ U := by
    intro a ha; rw [Finset.mem_coe, Finset.mem_insert] at ha
    rcases ha with rfl | ha <;> [exact hz₀U; exact hΓU ha]
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ Γ.inf' hΓne fun a ↦ bregmanDiv F ξ a
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ Γ'.inf' hΓ'ne fun a ↦ bregmanDiv F ξ a
  have hcont_f : ContinuousOn f U :=
    continuousOn_finset_inf' hΓne fun a _ ↦ continuousOn_bregmanDiv hFd a
  have hf_z₀_pos : 0 < f z₀ := (Finset.lt_inf'_iff hΓne).mpr fun a ha ↦
    bregmanDiv_pos_of_strictConvexOn hFstrict hU hFd hz₀U (hΓU ha) (fun h ↦ hz₀_not (h ▸ ha))
  set δ : ℝ := f z₀ / 3
  have hδ : 0 < δ := by positivity
  have hev_U : ∀ᶠ ξ in 𝓝 z₀, ξ ∈ U := hU.mem_nhds hz₀U
  have hev_div : ∀ᶠ ξ in 𝓝 z₀, bregmanDiv F ξ z₀ < δ :=
    ((continuousOn_bregmanDiv hFd z₀).continuousAt (hU.mem_nhds hz₀U)).tendsto
      (Iio_mem_nhds (by simpa [bregmanDiv_self] using hδ))
  have hev_f : ∀ᶠ ξ in 𝓝 z₀, 2 * δ < f ξ :=
    (hcont_f.continuousAt (hU.mem_nhds hz₀U)).tendsto (Ioi_mem_nhds (by dsimp [δ]; linarith))
  obtain ⟨V, hV_sub, hV_open, hz₀V⟩ :=
    _root_.eventually_nhds_iff.mp (hev_U.and (hev_div.and hev_f))
  have hPV_pos : 0 < P V :=
    (Measure.mem_support_iff_forall z₀).mp hz₀_supp V (hV_open.mem_nhds hz₀V)
  have hPV_real_pos : 0 < P.real V := ENNReal.toReal_pos hPV_pos.ne' (measure_ne_top P V)
  have hf_eq := realBregmanQuantDistortion_eq_integral hFstrict.convexOn hU hFd P hP hmom hΓne hΓU
  have hg_eq :=
    realBregmanQuantDistortion_eq_integral hFstrict.convexOn hU hFd P hP hmom hΓ'ne hΓ'U
  have hf_int := integrable_finset_inf'_bregmanDiv hFstrict.convexOn hU hFd hP hmom hΓne hΓU
  have hg_int := integrable_finset_inf'_bregmanDiv hFstrict.convexOn hU hFd hP hmom hΓ'ne hΓ'U
  have hbound : ∫ ξ, (g ξ + V.indicator (fun _ ↦ δ) ξ) ∂P ≤ ∫ ξ, f ξ ∂P := by
    refine integral_mono (hg_int.add ((integrable_const δ).indicator hV_open.measurableSet))
      hf_int fun ξ ↦ ?_
    by_cases hξV : ξ ∈ V
    · simp only [Set.indicator_of_mem hξV]
      have hg_le_z₀ : g ξ ≤ bregmanDiv F ξ z₀ :=
        Finset.inf'_le (fun a ↦ bregmanDiv F ξ a) (Finset.mem_insert_self z₀ Γ)
      linarith [(hV_sub ξ hξV).2.1, (hV_sub ξ hξV).2.2]
    · simp only [Set.indicator_of_notMem hξV, add_zero]
      exact Finset.inf'_mono (fun a ↦ bregmanDiv F ξ a) (Finset.subset_insert z₀ Γ) hΓne
  have hind : ∫ ξ, V.indicator (fun _ ↦ δ) ξ ∂P = δ * P.real V := by
    rw [integral_indicator hV_open.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
  have hadd : realBregmanQuantDistortion F P 2 Γ' + δ * P.real V ≤
      realBregmanQuantDistortion F P 2 Γ := by
    rw [hg_eq, hf_eq, ← hind, ← integral_add hg_int
      ((integrable_const δ).indicator hV_open.measurableSet)]
    exact hbound
  change realBregmanQuantDistortion F P 2 Γ' < realBregmanQuantDistortion F P 2 Γ
  linarith [mul_pos hδ hPV_real_pos]

private lemma exists_optimal_bregmanQuantizer_r2_min
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUne : U.Nonempty) (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFstrict : StrictConvexOn ℝ U F)
    (hFd : DifferentiableOn ℝ F U) {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] (hP : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ∂P < ⊤) {n : ℕ} (hn : 1 ≤ n) :
    ∃ x : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, x i ∈ U) ∧
      ∀ y : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ U) →
        realBregmanTupleDistortion F P 2 x ≤ realBregmanTupleDistortion F P 2 y := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let α : ℝ := realBregmanOptQuantDistortion F P U 2 n
  have hα_nn : 0 ≤ α := realBregmanOptQuantDistortion_nonneg F P U 2 n
  have hopt_lt_top : bregmanOptQuantDistortion F P U 2 n < ⊤ := by
    obtain ⟨a₀, ha₀U⟩ := hUne
    have hsub : (({a₀} : Finset _) : Set _) ⊆ U := by simpa using ha₀U
    exact (bregmanOptQuantDistortion_le_of_subset F P U 2 hsub (Finset.singleton_nonempty a₀)
      (by simpa using hn)).trans_lt (bregmanQuantDistortion_lt_top_r2 hFstrict.convexOn hU hFd
        P hP hmom (Finset.singleton_nonempty a₀) hsub)
  have hα_eq : ENNReal.ofReal α = bregmanOptQuantDistortion F P U 2 n := by
    rw [show α = realBregmanOptQuantDistortion F P U 2 n from rfl,
      realBregmanOptQuantDistortion_def, ENNReal.ofReal_toReal hopt_lt_top.ne]
  have hex_seq : ∀ k : ℕ, ∃ x_k : Fin n → EuclideanSpace ℝ (Fin d),
      (∀ i, x_k i ∈ U) ∧ realBregmanTupleDistortion F P 2 x_k ≤ α + 1 / ((k : ℝ) + 1) := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hlt_top : bregmanOptQuantDistortion F P U 2 n <
        ENNReal.ofReal (α + 1 / ((k : ℝ) + 1)) := by
      rw [← hα_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hα_nn hk_pos)).mpr
        (by linarith)
    rw [← iInf_bregmanTupleDistortion_eq_bregmanOptQuantDistortion F P U 2 hn] at hlt_top
    obtain ⟨x_k, hx_k⟩ := iInf_lt_iff.mp hlt_top
    obtain ⟨hx_kU, hx_klt⟩ := iInf_lt_iff.mp hx_k
    refine ⟨x_k, hx_kU, ?_⟩
    rw [realBregmanTupleDistortion_def, ← ENNReal.toReal_ofReal (add_nonneg hα_nn hk_pos.le)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hx_klt.le
  choose x hxU hxtend using hex_seq
  have hopt_le : ∀ y : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ U) →
      α ≤ realBregmanTupleDistortion F P 2 y := fun y hyU ↦ by
    have hle : bregmanOptQuantDistortion F P U 2 n ≤ bregmanTupleDistortion F P 2 y := by
      rw [← iInf_bregmanTupleDistortion_eq_bregmanOptQuantDistortion F P U 2 hn]
      exact iInf₂_le y hyU
    rw [show α = realBregmanOptQuantDistortion F P U 2 n from rfl,
      realBregmanOptQuantDistortion_def, realBregmanTupleDistortion_def]
    exact ENNReal.toReal_mono
      (bregmanTupleDistortion_lt_top_r2 hFstrict.convexOn hU hFd P hP hmom hn hyU).ne hle
  have hlim_x : Tendsto (fun k ↦ realBregmanTupleDistortion F P 2 (x k)) atTop (𝓝 α) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k ↦ hopt_le (x k) (hxU k)) hxtend
    simpa [one_div] using
      (tendsto_const_nhds (x := α)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let C : ℕ → Fin n → Set (EuclideanSpace ℝ (Fin d)) := fun k i ↦ bregmanVoronoiCell F U (x k) i
  let p : ℕ → Fin n → ℝ := fun k i ↦ P.real (C k i)
  obtain ⟨p_lim, hp_lim_mem, φ₀, hφ₀_mono, hp_tend⟩ := (isCompact_univ_pi fun _ ↦
    isCompact_Icc).tendsto_subseq (x := p) fun _ _ _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
  have hp_sum : ∀ k, ∑ i : Fin n, p k i = 1 := fun k ↦ by
    have hU_meas : P U = 1 := by
      simpa [hP] using measure_add_measure_compl hU.measurableSet (μ := P)
    have hU_eq : U = ⋃ i ∈ (Finset.univ : Finset (Fin n)), C k i := by
      rw [← iUnion_bregmanVoronoiCell_eq F U hn (x k)]; simp [C]
    rw [← show P.real U = 1 by simp [Measure.real, hU_meas], hU_eq]
    exact (measureReal_biUnion_finset
      ((pairwiseDisjoint_bregmanVoronoiCell F U (x k)).set_pairwise _)
      (fun i _ ↦ measurableSet_bregmanVoronoiCell F hU.measurableSet (x k) i)
      (fun _ _ ↦ measure_ne_top P _)).symm
  have hp_lim_sum : ∑ i : Fin n, p_lim i = 1 := by
    have hlim := tendsto_finset_sum_seq Finset.univ fun i _ ↦
      (continuous_apply i).continuousAt.tendsto.comp hp_tend
    change Tendsto (fun k ↦ ∑ i : Fin n, p (φ₀ k) i) atTop (𝓝 (∑ i : Fin n, p_lim i)) at hlim
    simp_rw [hp_sum] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  let Ipos : Finset (Fin n) := Finset.univ.filter (fun i ↦ 0 < p_lim i)
  have hIpos_ne : Ipos.Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have hsum_le : ∑ i : Fin n, p_lim i ≤ 0 := Finset.sum_nonpos fun i _ ↦
      not_lt.mp fun hgt ↦ Finset.notMem_empty i
        (by rw [← hEmp]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
    linarith
  let m₀ : ℝ := (Ipos.inf' hIpos_ne p_lim) / 2
  have hm₀_pos : 0 < m₀ :=
    half_pos ((Finset.lt_inf'_iff hIpos_ne).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2)
  have hev_p : ∀ᶠ k in atTop, ∀ i ∈ Ipos, m₀ ≤ p (φ₀ k) i :=
    Filter.eventually_all.mpr fun i ↦ if hi : i ∈ Ipos then
      (((continuous_apply i).continuousAt.tendsto.comp hp_tend).eventually (Ioi_mem_nhds (by
        have h1 := Finset.inf'_le p_lim hi; have h2 := (Finset.mem_filter.mp hi).2
        dsimp only [m₀]; linarith))).mono fun _ h _ ↦ h.le
    else Filter.Eventually.of_forall fun _ hi' ↦ absurd hi' hi
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev_p
  have hint_id := integrable_id_of_lintegral_max_lt_top hmom
  have hint_F_abs := (integrable_F_of_lintegral_max_lt_top hU hFd hP hmom).abs
  let R : ℝ := m₀⁻¹ * ∫ ξ, ‖ξ‖ ∂P
  have hR_nn : 0 ≤ R :=
    mul_nonneg (inv_nonneg.mpr hm₀_pos.le) (integral_nonneg fun _ ↦ norm_nonneg _)
  let w : ℕ → Fin n → EuclideanSpace ℝ (Fin d) := fun k i ↦
    if i ∈ Ipos then cellBarycenter P (C (φ₀ (k + K₀)) i) else 0
  have hw_mem : ∀ k, w k ∈ Set.pi Set.univ
      (fun _ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := fun k i _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [w]
    split_ifs with hi
    · have hp_ge := hK₀ (k + K₀) (Nat.le_add_left K₀ k) i hi
      rw [cellBarycenter_def, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg measureReal_nonneg]
      have hnorm_int : ‖∫ ξ in C (φ₀ (k + K₀)) i, ξ ∂P‖ ≤ ∫ ξ, ‖ξ‖ ∂P :=
        (norm_integral_le_integral_norm _).trans (setIntegral_univ (μ := P)
          (f := fun ξ ↦ ‖ξ‖) ▸ setIntegral_mono_set
          ((show Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ) P from
            hint_id).norm.integrableOn (s := Set.univ))
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ _ ↦ trivial))
      exact mul_le_mul (by gcongr) hnorm_int (norm_nonneg _) (inv_nonneg.mpr hm₀_pos.le)
    · simpa using hR_nn
  obtain ⟨z₀, _, φ₁, hφ₁_mono, hz₀_tend⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R).tendsto_subseq hw_mem
  let ψ : ℕ → ℕ := fun k ↦ φ₀ (φ₁ k + K₀)
  have hψ_top : Tendsto ψ atTop atTop :=
    hφ₀_mono.tendsto_atTop.comp ((tendsto_add_atTop_nat K₀).comp hφ₁_mono.tendsto_atTop)
  have hct_bary :
      ∀ i ∈ Ipos, Tendsto (fun k ↦ cellBarycenter P (C (ψ k) i)) atTop (𝓝 (z₀ i)) :=
    fun i hi ↦ ((continuous_apply i).continuousAt.tendsto.comp hz₀_tend).congr
      fun k ↦ by simp [w, hi, ψ]
  have hz₀_mem : ∀ i ∈ Ipos, z₀ i ∈ U := fun i hi ↦
    limit_cellBarycenter_mem_open_convex hU hFstrict.1
      (fun k ↦ measurableSet_bregmanVoronoiCell F hU.measurableSet (x (ψ k)) i)
      (fun k ↦ (bregmanVoronoiCell_subset_closed F U (x (ψ k)) i).trans
        (bregmanVoronoiClosed_subset F U _ i))
      hm₀_pos (fun k ↦ hK₀ (φ₁ k + K₀) (Nat.le_add_left K₀ (φ₁ k)) i hi) hint_id (hct_bary i hi)
  obtain ⟨i₀, hi₀⟩ := hIpos_ne
  let z : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ if i ∈ Ipos then z₀ i else z₀ i₀
  have hzU : ∀ i, z i ∈ U := fun i ↦ by
    dsimp only [z]; split_ifs with hi <;> [exact hz₀_mem i hi; exact hz₀_mem i₀ hi₀]
  refine ⟨z, hzU, fun y hyU ↦ le_trans ?_ (hopt_le y hyU)⟩
  let Izero : Finset (Fin n) := Finset.univ.filter (fun i ↦ i ∉ Ipos)
  let E : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦ ⋃ i ∈ Izero, C (ψ k) i
  have hE_real_tend : Tendsto (fun k ↦ P.real (E k)) atTop (𝓝 0) := by
    simp_rw [show ∀ k, P.real (E k) = ∑ i ∈ Izero, p (ψ k) i from fun k ↦
      measureReal_biUnion_finset
        ((pairwiseDisjoint_bregmanVoronoiCell F U (x (ψ k))).set_pairwise _)
        (fun i _ ↦ measurableSet_bregmanVoronoiCell F hU.measurableSet (x (ψ k)) i)]
    have hsum0 : ∑ i ∈ Izero, p_lim i = 0 := Finset.sum_eq_zero fun i hi ↦
      le_antisymm (not_lt.mp fun hpos ↦ (Finset.mem_filter.mp hi).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)) (hp_lim_mem i (Set.mem_univ i)).1
    rw [← hsum0]
    exact tendsto_finset_sum_seq Izero fun i _ ↦ ((continuous_apply i).continuousAt.tendsto.comp
      hp_tend).comp ((tendsto_add_atTop_nat K₀).comp hφ₁_mono.tendsto_atTop)
  have hE_tend : Tendsto (fun k ↦ P (E k)) atTop (𝓝 0) := by
    rw [show (fun k ↦ P (E k)) = fun k ↦ ENNReal.ofReal (P.real (E k)) from
      funext fun k ↦ (ofReal_measureReal (measure_ne_top P (E k))).symm]
    simpa [Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hE_real_tend
  have hE_int_tend := (integrable_bregmanDiv_r2 hU hFd hP hmom
    (z i₀)).hasFiniteIntegral.tendsto_setIntegral_nhds_zero hE_tend
  have hpos_term_tend : ∀ i ∈ Ipos,
      Tendsto (fun k ↦ p (ψ k) i * bregmanDiv F (cellBarycenter P (C (ψ k) i)) (z i))
        atTop (𝓝 0) := fun i hi ↦ by
    have hzi : z i = z₀ i := ite_eq_left_iff.mpr fun h ↦ absurd hi h
    have hdiv_tend : Tendsto (fun k ↦ bregmanDiv F (cellBarycenter P (C (ψ k) i)) (z i))
        atTop (𝓝 0) := by
      simpa [Function.comp_def, bregmanDiv_self] using
        ((continuousOn_bregmanDiv hFd (z i)).continuousAt (hU.mem_nhds (hzU i))).tendsto.comp
          (hzi ▸ hct_bary i hi)
    have hp_k_tend : Tendsto (fun k ↦ p (ψ k) i) atTop (𝓝 (p_lim i)) :=
      ((continuous_apply i).continuousAt.tendsto.comp hp_tend).comp
        ((tendsto_add_atTop_nat K₀).comp hφ₁_mono.tendsto_atTop)
    simpa using hp_k_tend.mul hdiv_tend
  have hIzero_eq : Izero = Finset.univ \ Ipos := by ext i; simp [Izero]
  have hbound : ∀ k, realBregmanTupleDistortion F P 2 z ≤
      realBregmanTupleDistortion F P 2 (x (ψ k)) +
        (∑ i ∈ Ipos, p (ψ k) i * bregmanDiv F (cellBarycenter P (C (ψ k) i)) (z i)) +
        ∫ ξ in E k, bregmanDiv F ξ (z i₀) ∂P := fun k ↦ by
    have hle_z := realBregmanTupleDistortion_le_sum_setIntegral_partition hFstrict.convexOn hU hFd
      hP hmom hn hzU (fun i ↦ measurableSet_bregmanVoronoiCell F hU.measurableSet (x (ψ k)) i)
      (pairwiseDisjoint_bregmanVoronoiCell F U (x (ψ k)))
      (iUnion_bregmanVoronoiCell_eq F U hn (x (ψ k)))
    have heq_xk := realBregmanTupleDistortion_eq_sum_setIntegral hFstrict.convexOn hU hFd hP hmom
      hn (fun i ↦ hxU (ψ k) i)
    have hsplit_z : (∑ i : Fin n, ∫ ξ in C (ψ k) i, bregmanDiv F ξ (z i) ∂P) =
        (∑ i ∈ Ipos, ∫ ξ in C (ψ k) i, bregmanDiv F ξ (z i) ∂P) +
          ∑ i ∈ Izero, ∫ ξ in C (ψ k) i, bregmanDiv F ξ (z i) ∂P := by
      rw [← Finset.sum_sdiff (Finset.subset_univ Ipos), ← hIzero_eq, add_comm]
    have hE_sum : ∑ i ∈ Izero, ∫ ξ in C (ψ k) i, bregmanDiv F ξ (z i) ∂P =
        ∫ ξ in E k, bregmanDiv F ξ (z i₀) ∂P := by
      have hcongr : ∀ i ∈ Izero, ∫ ξ in C (ψ k) i, bregmanDiv F ξ (z i) ∂P =
          ∫ ξ in C (ψ k) i, bregmanDiv F ξ (z i₀) ∂P := fun i hi ↦ by
        dsimp only [z]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hi).2,
          ite_eq_left_iff.mpr fun h ↦ absurd hi₀ h]
      rw [Finset.sum_congr rfl hcongr]
      exact (integral_biUnion_finset Izero
        (fun i _ ↦ measurableSet_bregmanVoronoiCell F hU.measurableSet (x (ψ k)) i)
        ((pairwiseDisjoint_bregmanVoronoiCell F U (x (ψ k))).set_pairwise _)
        (fun _ _ ↦ (integrable_bregmanDiv_r2 hU hFd hP hmom (z i₀)).integrableOn)).symm
    have hIpos_le : ∀ i ∈ Ipos, ∫ ξ in C (ψ k) i, bregmanDiv F ξ (z i) ∂P ≤
        ∫ ξ in C (ψ k) i, bregmanDiv F ξ (x (ψ k) i) ∂P +
          p (ψ k) i * bregmanDiv F (cellBarycenter P (C (ψ k) i)) (z i) := fun i hi ↦ by
      have hPA_pos : 0 < P (C (ψ k) i) := by
        have hm := hK₀ (φ₁ k + K₀) (Nat.le_add_left K₀ (φ₁ k)) i hi
        by_contra h0
        have heq0 : P (C (ψ k) i) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
        linarith [hm, show p (ψ k) i = 0 by simp [p, Measure.real, heq0]]
      have hCm := measurableSet_bregmanVoronoiCell F hU.measurableSet (x (ψ k)) i
      have hCU : C (ψ k) i ⊆ U := (bregmanVoronoiCell_subset_closed F U (x (ψ k)) i).trans
        (bregmanVoronoiClosed_subset F U _ i)
      have hbaryU := cellBarycenter_mem_open_convex hU hFstrict.1 hCm hCU hPA_pos hint_id
      have hz_split := setIntegral_bregmanDiv_eq_add_barycenter hFd hCm hCU hPA_pos hint_id
        hint_F_abs (z i)
      have hx_split := setIntegral_bregmanDiv_eq_add_barycenter hFd hCm hCU hPA_pos hint_id
        hint_F_abs (x (ψ k) i)
      dsimp only [C, p] at hz_split hx_split ⊢
      have hnn : 0 ≤ P.real (bregmanVoronoiCell F U (x (ψ k)) i) *
          bregmanDiv F (cellBarycenter P (bregmanVoronoiCell F U (x (ψ k)) i)) (x (ψ k) i) :=
        mul_nonneg measureReal_nonneg
          (bregmanDiv_nonneg_of_convexOn hFstrict.convexOn hU hFd hbaryU (hxU (ψ k) i))
      linarith [hz_split, hx_split, hnn]
    have hIpos_sum_le : ∑ i ∈ Ipos, ∫ ξ in C (ψ k) i, bregmanDiv F ξ (x (ψ k) i) ∂P ≤
        realBregmanTupleDistortion F P 2 (x (ψ k)) := by
      rw [heq_xk]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ipos) fun i _ _ ↦
        setIntegral_nonneg (measurableSet_bregmanVoronoiCell F hU.measurableSet (x (ψ k)) i)
          fun ξ hξ ↦ bregmanDiv_nonneg_of_convexOn hFstrict.convexOn hU hFd
            (bregmanVoronoiClosed_subset F U (x (ψ k)) i
              (bregmanVoronoiCell_subset_closed F U (x (ψ k)) i hξ)) (hxU (ψ k) i)
    have hsum_Ipos := Finset.sum_le_sum hIpos_le
    rw [Finset.sum_add_distrib] at hsum_Ipos
    linarith [hle_z, hsplit_z, hE_sum, hsum_Ipos, hIpos_sum_le]
  have hsum_tend : Tendsto (fun k ↦ ∑ i ∈ Ipos,
      p (ψ k) i * bregmanDiv F (cellBarycenter P (C (ψ k) i)) (z i)) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum_seq Ipos hpos_term_tend
  have hrhs_tend : Tendsto (fun k ↦ realBregmanTupleDistortion F P 2 (x (ψ k)) +
      (∑ i ∈ Ipos, p (ψ k) i * bregmanDiv F (cellBarycenter P (C (ψ k) i)) (z i)) +
      ∫ ξ in E k, bregmanDiv F ξ (z i₀) ∂P) atTop (𝓝 α) := by
    simpa using ((hlim_x.comp hψ_top).add hsum_tend).add hE_int_tend
  exact ge_of_tendsto hrhs_tend (Eventually.of_forall hbound)

/-- Equivalence between `(n : ℕ∞) ≤ s.encard` and existence of an `n`-element `Finset` inside
`s`. -/
theorem le_encard_iff_exists_finset_card_eq {α : Type*} (s : Set α) (n : ℕ) :
    (n : ℕ∞) ≤ s.encard ↔ ∃ S : Finset α, S.card = n ∧ (S : Set α) ⊆ s := by
  classical
  rw [Set.le_encard_iff_exists_fin_injective]
  constructor
  · rintro ⟨f, hfs, hinj⟩
    refine ⟨Finset.univ.image f, ?_, fun a ha ↦ ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨i, _, rfl⟩; exact hfs i
  · rintro ⟨S, hcard, hSs⟩
    let e := S.equivFin
    refine ⟨fun i ↦ (e.symm (i.cast hcard.symm) : α), fun i ↦ hSs (e.symm _).2, fun i j hij ↦ ?_⟩
    exact Fin.ext (by simpa using congrArg Fin.val (e.symm.injective (Subtype.ext hij)))

private lemma support_inter_subset_range_of_cell_null
    {U : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hFstrict : StrictConvexOn ℝ U F) (hU : IsOpen U) (hFd : DifferentiableOn ℝ F U)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hxU : ∀ i, x i ∈ U)
    (hopt : ∀ y : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ U) →
      realBregmanTupleDistortion F P 2 x ≤ realBregmanTupleDistortion F P 2 y)
    {i : Fin n} (hCi_zero : P (bregmanVoronoiCell F U x i) = 0) :
    P.support ∩ U ⊆ Set.range x := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  by_contra hsub
  obtain ⟨z₀, hz₀_mem, hz₀_not⟩ := Set.not_subset.mp hsub
  let Γ := Finset.univ.image x
  have hΓne : Γ.Nonempty := Finset.univ_nonempty.image x
  have hΓU : (Γ : Set _) ⊆ U := by simp [Γ, Set.range_subset_iff, hxU]
  have hlt := realBregmanQuantDistortion_insert_lt_of_mem_support hFstrict hU hFd hP hmom hΓne hΓU
    hz₀_mem.1 hz₀_mem.2 fun hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩; exact hz₀_not ⟨k, rfl⟩
  let x' := Function.update x i z₀
  have hx'U : ∀ l, x' l ∈ U := fun l ↦ by by_cases h : l = i <;> simp [x', h, hz₀_mem.2, hxU]
  let Γ' := Finset.univ.image x'
  have hΓ'ne : Γ'.Nonempty := Finset.univ_nonempty.image x'
  have hΓ'U : (Γ' : Set _) ⊆ U := by simp [Γ', Set.range_subset_iff, hx'U]
  have hΓ''U : ((insert z₀ Γ : Finset _) : Set _) ⊆ U := by
    simpa [Set.insert_subset_iff, hz₀_mem.2] using hΓU
  have hle_ins :
      realBregmanTupleDistortion F P 2 x' ≤ realBregmanQuantDistortion F P 2 (insert z₀ Γ) := by
    rw [realBregmanTupleDistortion_def, bregmanTupleDistortion_def,
      ← realBregmanQuantDistortion_def,
      realBregmanQuantDistortion_eq_integral hFstrict.convexOn hU hFd P hP hmom hΓ'ne hΓ'U,
      realBregmanQuantDistortion_eq_integral hFstrict.convexOn hU hFd P hP hmom
        (Finset.insert_nonempty z₀ Γ) hΓ''U]
    refine integral_mono_ae
      (integrable_finset_inf'_bregmanDiv hFstrict.convexOn hU hFd hP hmom hΓ'ne hΓ'U)
      (integrable_finset_inf'_bregmanDiv hFstrict.convexOn hU hFd hP hmom
        (Finset.insert_nonempty z₀ Γ) hΓ''U) ?_
    filter_upwards [ae_iff.mpr hP, ae_iff.mpr (by
      simp only [not_not, Set.ofPred_mem_eq, hCi_zero] :
      P {ξ | ¬ξ ∉ bregmanVoronoiCell F U x i} = 0)] with ξ hξU hξnCi
    rw [← iUnion_bregmanVoronoiCell_eq F U hn x, Set.mem_iUnion] at hξU
    rcases hξU with ⟨j, hξCj⟩
    have hji : j ≠ i := fun h ↦ hξnCi (h ▸ hξCj)
    have hW := (mem_bregmanVoronoiClosed_iff.mp (bregmanVoronoiCell_subset_closed F U x j hξCj)).2
    refine (Finset.le_inf' (Finset.insert_nonempty z₀ Γ) _) fun a ha ↦ ?_
    rw [Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · exact Finset.inf'_le (fun b ↦ bregmanDiv F ξ b)
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [x']⟩)
    · rcases Finset.mem_image.mp ha with ⟨l, _, rfl⟩
      exact (Finset.inf'_le (fun b ↦ bregmanDiv F ξ b)
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)).trans (by simpa [x', hji] using hW l)
  have hopt_x' := hopt x' hx'U
  rw [realBregmanTupleDistortion_def, bregmanTupleDistortion_def,
    ← realBregmanQuantDistortion_def] at hopt_x'
  linarith

/-- If `(n : ℕ∞) ≤ (P.support ∩ U).encard`, any `r = 2` optimal `n`-tuple `x` over `U` is
injective and gives positive `P`-measure to every open Voronoi cell interior. -/
theorem injective_and_pos_interior_of_optimal_bregmanQuantizer_r2
    {U : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hFstrict : StrictConvexOn ℝ U F) (hU : IsOpen U) (hFd : DifferentiableOn ℝ F U)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] (hP : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hxU : ∀ i, x i ∈ U)
    (hopt : ∀ y : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ U) →
      realBregmanTupleDistortion F P 2 x ≤ realBregmanTupleDistortion F P 2 y)
    (hsupp : (n : ℕ∞) ≤ (P.support ∩ U).encard) :
    Function.Injective x ∧ ∀ i, 0 < P (interior (bregmanVoronoiCell F U x i)) := by
  classical
  obtain ⟨f, hfsupp, hfinj⟩ := (Set.le_encard_iff_exists_fin_injective (P.support ∩ U) n).mp hsupp
  have hinj : Function.Injective x := by
    by_contra hnot_inj
    obtain ⟨a, b, hEq, hab⟩ := Function.not_injective_iff.mp hnot_inj
    have hex_null : ∃ i : Fin n, P (bregmanVoronoiCell F U x i) = 0 := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨b, by rw [bregmanVoronoiCell_eq_empty_of_eq_lt F U x hlt hEq, measure_empty]⟩
      · exact ⟨a, by rw [bregmanVoronoiCell_eq_empty_of_eq_lt F U x hgt hEq.symm, measure_empty]⟩
    obtain ⟨i₀, hCi₀⟩ := hex_null
    have hsub_range :=
      support_inter_subset_range_of_cell_null hFstrict hU hFd hP hmom hn hxU hopt hCi₀
    let Γ := Finset.univ.image x
    have hΓ_sub : Γ ⊆ (Finset.univ.erase a).image x := fun c hc ↦ by
      rcases Finset.mem_image.mp hc with ⟨k, _, rfl⟩
      by_cases hka : k = a
      · exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩,
          (hka ▸ hEq).symm⟩
      · exact Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hka, Finset.mem_univ k⟩, rfl⟩
    have hΓ_card : Γ.card < n :=
      ((Finset.card_le_card hΓ_sub).trans Finset.card_image_le).trans_lt
        (by simpa [Finset.card_erase_of_mem] using Nat.sub_lt hn zero_lt_one)
    have hf_mem : ∀ k, f k ∈ Γ := fun k ↦ by
      rcases hsub_range (hfsupp k) with ⟨l, hl⟩
      exact Finset.mem_image.mpr ⟨l, Finset.mem_univ l, hl⟩
    have hcard_le := Fintype.card_le_of_injective (fun k ↦ (⟨f k, hf_mem k⟩ : Γ))
      fun u v huv ↦ hfinj (congrArg Subtype.val huv)
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard_le
    omega
  refine ⟨hinj, fun i ↦ ?_⟩
  by_contra h0
  have hint_zero : P (interior (bregmanVoronoiCell F U x i)) = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp h0)
  have hCi_zero : P (bregmanVoronoiCell F U x i) = 0 :=
    measure_mono_null (fun ξ hξ ↦ Classical.em (ξ ∈ interior (bregmanVoronoiCell F U x i))
      |>.imp_right fun hn ↦ ⟨subset_closure hξ, hn⟩) (measure_union_null hint_zero
      (measure_mono_null (Set.subset_iUnion (fun j ↦ frontier (bregmanVoronoiCell F U x j)) i)
        (measure_iUnion_frontier_bregmanVoronoiCell_eq_zero_r2 hFstrict hU hFd hP hmom hn
          hxU hopt)))
  have hsub_range :=
    support_inter_subset_range_of_cell_null hFstrict hU hFd hP hmom hn hxU hopt hCi_zero
  let g : Fin n → Fin n := fun k ↦ Classical.choose (hsub_range (hfsupp k))
  have hg_spec : ∀ k, x (g k) = f k := fun k ↦ Classical.choose_spec (hsub_range (hfsupp k))
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨fun k₁ k₂ hEq ↦ hfinj (by rw [← hg_spec k₁, ← hg_spec k₂, hEq]), rfl⟩
  obtain ⟨k, hk⟩ := hbij.2 i
  have hxi_supp : x i ∈ P.support ∩ U := by rw [← hk, hg_spec k]; exact hfsupp k
  have hopen_isOpen : IsOpen (bregmanVoronoiOpen F U x i) := by
    rw [← interior_bregmanVoronoiClosed_eq hFstrict hU hFd hxU i]; exact isOpen_interior
  have hopen_sub : bregmanVoronoiOpen F U x i ⊆ interior (bregmanVoronoiCell F U x i) :=
    interior_maximal (bregmanVoronoiOpen_subset_cell_of_ne_lt F U x fun j hji hEq ↦
      hji.ne (hinj hEq)) hopen_isOpen
  have hxi_open : x i ∈ bregmanVoronoiOpen F U x i := by
    rw [mem_bregmanVoronoiOpen_iff]
    refine ⟨hxU i, fun j hne ↦ ?_⟩
    rw [bregmanDiv_self]
    exact bregmanDiv_pos_of_strictConvexOn hFstrict hU hFd (hxU i) (hxU j) hne.symm
  exact ((Measure.mem_support_iff_forall (x i)).mp hxi_supp.1 _
    (hopen_isOpen.mem_nhds hxi_open)).trans_le (measure_mono hopen_sub) |>.ne' hint_zero

/-- **Existence of optimal `n`-quantizers for `r = 2`** (`thm:Existence-bis(a),(d)`): for every
`n ≥ 1`, there exists an `n`-tuple `x ∈ U^n` minimizing `realBregmanTupleDistortion F P 2 ·` over
`U^n`, unconditionally for any dimension `d` without boundary coercivity assumptions; moreover, if
`P.support ∩ U` has at least `n` points, `x` is injective and every open Voronoi cell has positive
`P`-measure. -/
theorem exists_optimal_bregmanQuantizer_r2 {U : Set (EuclideanSpace ℝ (Fin d))}
    (hUne : U.Nonempty) (hU : IsOpen U) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hFstrict : StrictConvexOn ℝ U F) (hFd : DifferentiableOn ℝ F U)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] (hP : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ∂P < ⊤) {n : ℕ} (hn : 1 ≤ n) :
    ∃ x : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, x i ∈ U) ∧
      (∀ y : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ U) →
        realBregmanTupleDistortion F P 2 x ≤ realBregmanTupleDistortion F P 2 y) ∧
      ((n : ℕ∞) ≤ (P.support ∩ U).encard →
        Function.Injective x ∧ ∀ i, 0 < P (interior (bregmanVoronoiCell F U x i))) := by
  obtain ⟨x, hxU, hopt⟩ := exists_optimal_bregmanQuantizer_r2_min hUne hU hFstrict hFd hP hmom hn
  refine ⟨x, hxU, hopt, fun hsupp ↦
    injective_and_pos_interior_of_optimal_bregmanQuantizer_r2 hFstrict hU hFd hP hmom hn hxU
      hopt hsupp⟩

end ExistenceAndSupport

/-! ### 4. Monotonicity, Strict Decrease, and Convergence to Zero -/

section MonotonicityAndConvergence

variable {d : ℕ}

/-- Optimal `r = 2` distortion is antitone in `n ≥ 1`. -/
theorem antitoneOn_realBregmanOptQuantDistortion_r2 {U : Set (EuclideanSpace ℝ (Fin d))}
    (hUne : U.Nonempty) (hU : IsOpen U) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hFconv : ConvexOn ℝ U F) (hFd : DifferentiableOn ℝ F U)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ∂P < ⊤)
    {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    realBregmanOptQuantDistortion F P U 2 m ≤ realBregmanOptQuantDistortion F P U 2 n := by
  obtain ⟨a₀, ha₀U⟩ := hUne
  have hsub : (({a₀} : Finset _) : Set _) ⊆ U := by simpa using ha₀U
  have hfin_n : bregmanOptQuantDistortion F P U 2 n < ⊤ :=
    (bregmanOptQuantDistortion_le_of_subset F P U 2 hsub (Finset.singleton_nonempty a₀)
      (by simpa using hn)).trans_lt
      (bregmanQuantDistortion_lt_top_r2 hFconv hU hFd P hP hmom
        (Finset.singleton_nonempty a₀) hsub)
  rw [realBregmanOptQuantDistortion_def, realBregmanOptQuantDistortion_def]
  exact ENNReal.toReal_mono hfin_n.ne (bregmanOptQuantDistortion_antitone_card F P U 2 hnm)

/-- **Strict decrease** (`thm:Existence-bis(c)`): as long as
`realBregmanOptQuantDistortion F P U 2 n` is strictly positive (`1 ≤ n`), passing from `n` to
`n + 1` strictly decreases the optimal `r = 2` distortion. -/
theorem strictAntiOn_realBregmanOptQuantDistortion_r2 {U : Set (EuclideanSpace ℝ (Fin d))}
    (hUne : U.Nonempty) (hU : IsOpen U) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hFstrict : StrictConvexOn ℝ U F) (hFd : DifferentiableOn ℝ F U)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] (hP : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) (hpos : 0 < realBregmanOptQuantDistortion F P U 2 n) :
    realBregmanOptQuantDistortion F P U 2 (n + 1) <
      realBregmanOptQuantDistortion F P U 2 n := by
  obtain ⟨x, hxU, hopt, _⟩ :=
    exists_optimal_bregmanQuantizer_r2 hUne hU hFstrict hFd hP hmom hn
  have hfin_x := bregmanTupleDistortion_lt_top_r2 hFstrict.convexOn hU hFd P hP hmom hn hxU
  have hopt_eq :
      realBregmanTupleDistortion F P 2 x = realBregmanOptQuantDistortion F P U 2 n := by
    have hbot : bregmanOptQuantDistortion F P U 2 n = bregmanTupleDistortion F P 2 x := by
      rw [← iInf_bregmanTupleDistortion_eq_bregmanOptQuantDistortion F P U 2 hn]
      refine le_antisymm (iInf₂_le x hxU) (le_iInf fun y ↦ le_iInf fun hyU ↦ ?_)
      have hfin_y := bregmanTupleDistortion_lt_top_r2 hFstrict.convexOn hU hFd P hP hmom hn hyU
      rw [← ENNReal.ofReal_toReal hfin_x.ne, ← ENNReal.ofReal_toReal hfin_y.ne]
      exact ENNReal.ofReal_le_ofReal (by simpa [realBregmanTupleDistortion_def] using hopt y hyU)
    rw [realBregmanTupleDistortion_def, realBregmanOptQuantDistortion_def, hbot]
  let Γ := Finset.univ.image x
  have hΓne : Γ.Nonempty := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn; exact Finset.univ_nonempty.image x
  have hΓU : (Γ : Set _) ⊆ U := by simp [Γ, Set.range_subset_iff, hxU]
  have hex_z₀ : ∃ z₀ ∈ P.support ∩ U, z₀ ∉ Γ := by
    by_contra hsub; push Not at hsub
    have hP_Γc : P (Γ : Set _)ᶜ = 0 :=
      measure_mono_null (fun ξ hξ ↦ by_contra fun h ↦ by
        simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at h
        exact hξ (hsub ξ ⟨h.1, h.2⟩))
        (measure_union_null (Measure.measure_compl_support (μ := P)) hP)
    have h0 : realBregmanTupleDistortion F P 2 x = 0 := by
      rw [realBregmanTupleDistortion_def, bregmanTupleDistortion_def,
        ← realBregmanQuantDistortion_def,
        realBregmanQuantDistortion_eq_integral hFstrict.convexOn hU hFd P hP hmom hΓne hΓU]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_iff.mpr hP_Γc] with ξ hξΓ
      refine le_antisymm ((Finset.inf'_le (fun a ↦ bregmanDiv F ξ a) hξΓ).trans_eq
        (bregmanDiv_self F ξ)) ((Finset.le_inf' hΓne _) fun a ha ↦
          bregmanDiv_nonneg_of_convexOn hFstrict.convexOn hU hFd (hΓU hξΓ) (hΓU ha))
    linarith [hopt_eq, hpos]
  obtain ⟨z₀, hz₀_mem, hz₀_not⟩ := hex_z₀
  have hlt := realBregmanQuantDistortion_insert_lt_of_mem_support hFstrict hU hFd hP hmom hΓne hΓU
    hz₀_mem.1 hz₀_mem.2 hz₀_not
  let Γ' := insert z₀ Γ
  have hΓ'U : (Γ' : Set _) ⊆ U := by
    simpa [Γ', Set.insert_subset_iff, hz₀_mem.2] using hΓU
  have hΓ'card : Γ'.card ≤ n + 1 := (Finset.card_insert_le z₀ Γ).trans
    (Nat.add_le_add_right ((Finset.card_image_le).trans_eq (by simp)) 1)
  have hle_n1 : realBregmanOptQuantDistortion F P U 2 (n + 1) ≤
      realBregmanQuantDistortion F P 2 Γ' := by
    rw [realBregmanOptQuantDistortion_def, realBregmanQuantDistortion_def]
    exact ENNReal.toReal_mono (bregmanQuantDistortion_lt_top_r2 hFstrict.convexOn hU hFd P hP hmom
      (Finset.insert_nonempty z₀ Γ) hΓ'U).ne
      (bregmanOptQuantDistortion_le_of_subset F P U 2 hΓ'U (Finset.insert_nonempty z₀ Γ) hΓ'card)
  rw [← hopt_eq, realBregmanTupleDistortion_def, bregmanTupleDistortion_def,
    ← realBregmanQuantDistortion_def]
  exact hle_n1.trans_lt hlt

/-- **Convergence to zero** (`thm:Existence-bis(c)`): optimal `r = 2` Bregman quantization
distortion converges to `0` as the quantization level `n → ∞`. -/
theorem tendsto_realBregmanOptQuantDistortion_r2_zero {U : Set (EuclideanSpace ℝ (Fin d))}
    (hUne : U.Nonempty) (hU : IsOpen U) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hFconv : ConvexOn ℝ U F) (hFd : DifferentiableOn ℝ F U)
    {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] (hP : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ∂P < ⊤) :
    Tendsto (fun n ↦ realBregmanOptQuantDistortion F P U 2 n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨x₀, hx₀U⟩ := hUne
  have hP_tend : Tendsto (fun k ↦ P ((compactExhaustion U k)ᶜ)) atTop (𝓝 0) := by
    have h_inter : (⋂ k : ℕ, (compactExhaustion U k)ᶜ) = Uᶜ := by
      rw [← Set.compl_iUnion, iUnion_compactExhaustion_eq hU]
    simpa [Function.comp_def, h_inter, hP] using tendsto_measure_iInter_atTop
      (fun k ↦ (isCompact_compactExhaustion U k).isClosed.measurableSet.compl.nullMeasurableSet)
      (fun _ _ hjk ↦ Set.compl_subset_compl.mpr (monotone_compactExhaustion U hjk))
      ⟨0, measure_ne_top P _⟩
  have hint_x₀ := integrable_bregmanDiv_r2 hU hFd hP hmom x₀
  have hKc_tend := hint_x₀.hasFiniteIntegral.tendsto_setIntegral_nhds_zero hP_tend
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, x₀ ∈ compactExhaustion U k₁ :=
    Set.mem_iUnion.mp ((iUnion_compactExhaustion_eq hU).symm ▸ hx₀U)
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp (hKc_tend (Iio_mem_nhds (half_pos hε)))
  let k₀ := max k₁ k₂; let K := compactExhaustion U k₀
  have hK_comp := isCompact_compactExhaustion U k₀; have hK_U := compactExhaustion_subset U k₀
  have hx₀K : x₀ ∈ K := monotone_compactExhaustion U (le_max_left k₁ k₂) hk₁
  have hKc_lt : ∫ ξ in Kᶜ, bregmanDiv F ξ x₀ ∂P < ε / 2 := hk₂ k₀ (le_max_right k₁ k₂)
  let ρ : ℝ := 1 / (4 * ((k₀ : ℝ) + 1)); have hρ_pos : 0 < ρ := by positivity
  let K_thick := symmBox d ((k₀ : ℝ) + ρ) ∩ closure (epsInterior U (ρ / 2))
  have hKthick_U : K_thick ⊆ U := fun _ hy ↦
    epsInterior_subset U 0 (closure_epsInterior_subset_of_lt (half_pos hρ_pos)
      (half_pos hρ_pos) hy.2)
  have hKthick_comp : IsCompact K_thick :=
    (symmBox_eq_boxClosed d ((k₀ : ℝ) + ρ) ▸ isCompact_boxClosed _ _).inter_right
      isClosed_closure
  have hK_thick : K ⊆ K_thick := fun a ha ↦ by
    rw [show K = compactExhaustion U k₀ from rfl, compactExhaustion_def] at ha
    have hle : ρ / 2 ≤ 1 / ((k₀ : ℝ) + 1) := by
      rw [show ρ / 2 = 1 / (8 * ((k₀ : ℝ) + 1)) by dsimp only [ρ]; field_simp; ring]
      gcongr; linarith
    exact ⟨fun i ↦ ⟨by linarith [(ha.1 i).1], by linarith [(ha.1 i).2]⟩,
      closure_mono (epsInterior_anti hle) ha.2⟩
  obtain ⟨z_max, _, hz_max⟩ :=
    hKthick_comp.exists_isMaxOn ⟨x₀, hK_thick hx₀K⟩ (hFd.continuousOn.mono hKthick_U)
  obtain ⟨z_min, _, hz_min⟩ :=
    hKthick_comp.exists_isMinOn ⟨x₀, hK_thick hx₀K⟩ (hFd.continuousOn.mono hKthick_U)
  let M₀ : ℝ := max ((F z_max - F z_min) / ρ) 0
  have hM_le : ∀ a ∈ K, ‖gradient F a‖ ≤ M₀ := fun a ha ↦ by
    by_cases hg : gradient F a = 0
    · simp [hg, M₀]
    · have hgn : 0 < ‖gradient F a‖ := norm_pos_iff.mpr hg
      let y := a + (ρ / ‖gradient F a‖) • gradient F a
      have hy_dist : ‖y - a‖ = ρ := by
        simp only [y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hρ_pos hgn)]
        field_simp [hgn.ne']
      have hy_thick : y ∈ K_thick := by
        have ha' := ha; rw [show K = compactExhaustion U k₀ from rfl, compactExhaustion_def] at ha'
        have hlt2ρ : 2 * ρ < 1 / ((k₀ : ℝ) + 1) := by
          rw [show 2 * ρ = 1 / (2 * ((k₀ : ℝ) + 1)) by dsimp only [ρ]; field_simp; ring]
          gcongr; linarith
        obtain ⟨r, hr, hball⟩ := ball_subset_of_mem_epsInterior
          (closure_epsInterior_subset_of_lt hlt2ρ (by positivity) ha'.2)
        refine ⟨fun i ↦ ?_, subset_closure (mem_epsInterior_iff.mpr ⟨hball ?_, ?_⟩)⟩
        · have hya : |y i - a i| ≤ ρ :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (y - a) i).trans_eq hy_dist
          exact ⟨by linarith [(abs_le.mp hya).1, (ha'.1 i).1],
            by linarith [(abs_le.mp hya).2, (ha'.1 i).2]⟩
        · rw [Metric.mem_ball, dist_eq_norm]; linarith
        · refine ((ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr (by linarith)).trans_le
            (Metric.le_infEDist.mpr fun w hw ↦ ?_)
          have hnw : r ≤ dist a w :=
            not_lt.mp fun h ↦ hw (hball (Metric.mem_ball.mpr (dist_comm a w ▸ h)))
          have hay : dist a y = ρ := by rw [dist_comm, dist_eq_norm, hy_dist]
          rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (by linarith [dist_triangle a y w])
      have hdiv_nn := bregmanDiv_nonneg_of_convexOn hFconv hU hFd (hKthick_U hy_thick) (hK_U ha)
      rw [bregmanDiv_def, show ⟪gradient F a, y - a⟫_ℝ = ρ * ‖gradient F a‖ by
        simp only [y, add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hgn.ne']] at hdiv_nn
      have hyF : F y ≤ F z_max := hz_max hy_thick
      have haF : F z_min ≤ F a := hz_min (hK_thick ha)
      exact ((le_div_iff₀' hρ_pos).mpr (by linarith)).trans (le_max_left _ _)
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous (hFd.continuousOn.mono hK_U)) (ε / 4) (by linarith)
  let δ : ℝ := min δ₁ (ε / (4 * (M₀ + 1)))
  have hδ : 0 < δ := lt_min hδ₁ (div_pos hε (by positivity))
  obtain ⟨T, hTK, hTfin, hTcover⟩ := finite_cover_balls_of_compact hK_comp hδ
  let Γ := insert x₀ hTfin.toFinset; have hΓne : Γ.Nonempty := Finset.insert_nonempty x₀ _
  have hΓU : (Γ : Set _) ⊆ U := by simpa [Γ, Set.insert_subset_iff, hx₀U] using hTK.trans hK_U
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ Γ.inf' hΓne fun a ↦ bregmanDiv F ξ a
  have hf_int := integrable_finset_inf'_bregmanDiv hFconv hU hFd hP hmom hΓne hΓU
  have hf_K : ∀ ξ ∈ K, f ξ < ε / 2 := fun ξ hξK ↦ by
    obtain ⟨a, haT, hball⟩ := Set.mem_iUnion₂.mp (hTcover hξK)
    have hdist : dist ξ a < δ := by simpa [Metric.mem_ball, dist_comm] using hball
    have hF_diff : |F ξ - F a| < ε / 4 := by
      simpa [Real.dist_eq] using hδ₁_prop ξ hξK a (hTK haT) (hdist.trans_le (min_le_left _ _))
    have hnorm_diff : ‖ξ - a‖ < ε / (4 * (M₀ + 1)) :=
      (dist_eq_norm ξ a ▸ hdist).trans_le (min_le_right _ _)
    have hgrad_lt : |⟪gradient F a, ξ - a⟫_ℝ| < ε / 4 := by
      have hM_lt : M₀ * ‖ξ - a‖ < ε / 4 :=
        ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : M₀ ≤ M₀ + 1)
          (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left hnorm_diff (by positivity))).trans_eq
            (by field_simp [(by positivity : M₀ + 1 ≠ 0)])
      exact ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hM_le a (hTK haT)) (norm_nonneg _))).trans_lt hM_lt
    have hdiv_lt : bregmanDiv F ξ a < ε / 2 := by
      rw [bregmanDiv_def]; linarith [le_abs_self (F ξ - F a), neg_le_abs ⟪gradient F a, ξ - a⟫_ℝ]
    exact (Finset.inf'_le (fun b ↦ bregmanDiv F ξ b)
      (Finset.mem_insert_of_mem (hTfin.mem_toFinset.mpr haT))).trans_lt hdiv_lt
  have hK_meas := hK_comp.isClosed.measurableSet
  have hdist_Γ : realBregmanQuantDistortion F P 2 Γ < ε := by
    rw [realBregmanQuantDistortion_eq_integral hFconv hU hFd P hP hmom hΓne hΓU]
    have hK_int : ∫ ξ in K, f ξ ∂P ≤ ε / 2 := by
      have hle := setIntegral_mono_on hf_int.integrableOn (integrable_const (ε / 2)).integrableOn
        hK_meas fun ξ hξK ↦ (hf_K ξ hξK).le
      rw [setIntegral_const, smul_eq_mul] at hle
      exact hle.trans ((mul_le_mul_of_nonneg_right measureReal_le_one (half_pos hε).le).trans_eq
        (one_mul _))
    have hKc_int : ∫ ξ in Kᶜ, f ξ ∂P ≤ ∫ ξ in Kᶜ, bregmanDiv F ξ x₀ ∂P :=
      setIntegral_mono_on hf_int.integrableOn hint_x₀.integrableOn hK_meas.compl fun ξ _ ↦
        Finset.inf'_le (fun a ↦ bregmanDiv F ξ a) (Finset.mem_insert_self x₀ _)
    linarith [(integral_add_compl hK_meas hf_int).symm]
  refine ⟨max Γ.card 1, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (realBregmanOptQuantDistortion_nonneg F P U 2 n),
    realBregmanOptQuantDistortion_def]
  refine lt_of_le_of_lt (ENNReal.toReal_mono
    (bregmanQuantDistortion_lt_top_r2 hFconv hU hFd P hP hmom hΓne hΓU).ne
    (bregmanOptQuantDistortion_le_of_subset F P U 2 hΓU hΓne ((le_max_left _ _).trans hn)))
    (realBregmanQuantDistortion_def F P 2 Γ ▸ hdist_Γ)
end MonotonicityAndConvergence
end Papers.arxiv_2604_02354
end
