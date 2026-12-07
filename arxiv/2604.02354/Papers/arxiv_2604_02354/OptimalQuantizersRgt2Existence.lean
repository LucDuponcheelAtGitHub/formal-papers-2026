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
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Papers.arxiv_2604_02354.BregmanDefs
public import Papers.arxiv_2604_02354.OptimalQuantizersRgt2
public import Papers.arxiv_2604_02354.VoronoiHessian

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences

/-!
# Existence, Master Equations, and Error Decay for Optimal `r > 2` Bregman Quantizers

Completes Theorem `thm:Existence-r-bis` from Section 3.1 of Boutoille and Pagès (*Zador Theorem
for optimal quantization with respect to Bregman divergences*, `arXiv:2604.02354`):

1. **Stationarity and zero-mass Voronoi boundaries** (`thm:Existence-r-bis(b)`):
   unconditional cleared-denominator master equation (`bregmanQuantizer_r_gt_two_masterEq_cleared`),
   quotient master equation (`bregmanQuantizer_r_gt_two_masterEq`, `eq:rMastereqbis`) when the cell
   weight integral is nonzero (in particular when `0 < P (C_i(x) \ {x_i})` or under
   `[NullSingletonClass P]`), and zero Voronoi boundary mass
   (`measure_iUnion_frontier_bregmanVoronoiCell_eq_zero_r_gt_two`).
2. **Existence and support separation** (`thm:Existence-r-bis(a)`):
   `exists_optimal_bregmanQuantizer_r_gt_two` and
   `exists_optimal_bregmanQuantizer_r_gt_two_on_subset`.
3. **Monotonicity, strict decrease, and convergence to zero** (`thm:Existence-r-bis(c)`):
   `antitoneOn_realBregmanOptQuantDistortion_r_gt_two`,
   `strictAntiOn_realBregmanOptQuantDistortion_r_gt_two`, and
   `tendsto_realBregmanOptQuantDistortion_r_gt_two_zero`.

## Formalization notes

In Theorem `thm:Existence-r-bis(b)` (`eq:rMastereqbis`), the denominator
`∫_{C_i(x)} φ_F(ξ, x_i)^{r/2 - 1} P(dξ)` vanishes when `r > 2` and `C_i(x)` is concentrated at
`{x_i}`. The cleared-denominator equation holds unconditionally, and the quotient formula holds
whenever the denominator is nonzero; see `Papers.arxiv_2604_02354.ErrataCounterexamples`.
-/

public section

open Filter Function InformationTheory MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

noncomputable section

namespace Papers.arxiv_2604_02354

/-! ### 1. Variational Stationarity, Master Equations, and Boundary Nullity -/

section MasterEquationsAndBoundary

variable {d : ℕ}

private lemma bregmanQuantDistortion_lt_top_rpow
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 0 < r) (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {Γ : Finset (EuclideanSpace ℝ (Fin d))} (hΓ : Γ.Nonempty) (hΓU : (Γ : Set _) ⊆ U) :
    bregmanQuantDistortion F P r Γ < ⊤ := by
  obtain ⟨a₀, ha₀⟩ := hΓ
  have hstrict := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
  refine (?_ : bregmanQuantDistortion F P r Γ ≤ bregmanQuantDistortion F P r {a₀}).trans_lt
    (bregmanQuantDistortion_singleton_lt_top hstrict.convexOn hU
      (hF.differentiableOn two_ne_zero) P hP hr (hΓU ha₀) hmom)
  rw [bregmanQuantDistortion_def, bregmanQuantDistortion_def]
  exact quantizationDistortion_mono_finset (bregmanSqrtDist F) P hr.le
    (Finset.singleton_nonempty a₀) (Finset.singleton_subset_iff.mpr ha₀)

private lemma integrable_tuple_inf'_bregmanDiv_rpow
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 0 < r) (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {n : ℕ} (hne : (Finset.univ : Finset (Fin n)).Nonempty)
    {y : Fin n → EuclideanSpace ℝ (Fin d)} (hy : ∀ i, y i ∈ U) :
    Integrable (fun ξ ↦ (Finset.univ.inf' hne fun i ↦ bregmanDiv F ξ (y i)) ^ (r / 2)) P := by
  have : Nonempty (Fin n) := Finset.univ_nonempty_iff.mp hne
  have h := integrable_finset_inf'_bregmanDiv_rpow hU hUconv hF hPos P hP hr hmom
    (Finset.univ_nonempty.image y) (by simp [Set.range_subset_iff, hy])
  exact h.congr (Eventually.of_forall fun ξ ↦ by simp [Finset.inf'_image])

private lemma realBregmanTupleDistortion_le_sum_partition_rpow
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 0 < r) (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) {y : Fin n → EuclideanSpace ℝ (Fin d)} (hy : ∀ i, y i ∈ U)
    {A : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hAm : ∀ i, MeasurableSet (A i))
    (hAdisj : Pairwise (Disjoint on A)) (hAunion : (⋃ i, A i) = U) :
    realBregmanTupleDistortion F P r y ≤
      ∑ i : Fin n, ∫ ξ in A i, bregmanDiv F ξ (y i) ^ (r / 2) ∂P := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have hf_int := integrable_tuple_inf'_bregmanDiv_rpow hU hUconv hF hPos P hP hr hmom hne hy
  have hFd : DifferentiableOn ℝ F U := hF.differentiableOn two_ne_zero
  have hstrict := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
  have hy_int : ∀ i, Integrable (fun ξ ↦ bregmanDiv F ξ (y i) ^ (r / 2)) P := fun i ↦
    (integrable_bregmanDiv_rpow hU hFd P hP hr (y i) hmom).congr
      ((ae_iff.mpr hP).mono fun ξ hξ ↦ by
        dsimp only
        rw [abs_of_nonneg (bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd hξ (hy i))])
  have hU_eq : U = ⋃ i ∈ (Finset.univ : Finset (Fin n)), A i := by
    simp only [Finset.mem_univ, Set.iUnion_true, hAunion]
  rw [realBregmanTupleDistortion_eq_integral hU hUconv hF hPos P hP hr hmom hn hy,
    ← setIntegral_eq_integral_of_ae_compl_eq_zero ((ae_iff.mpr hP).mono fun _ h ↦ absurd h)]
  conv_lhs => rw [hU_eq]
  rw [integral_biUnion_finset Finset.univ (fun i _ ↦ hAm i) (hAdisj.set_pairwise _)
    (fun _ _ ↦ hf_int.integrableOn)]
  refine Finset.sum_le_sum fun i _ ↦ setIntegral_mono_on hf_int.integrableOn
    (hy_int i).integrableOn (hAm i) fun ξ hξ ↦ ?_
  have hξU : ξ ∈ U := hAunion ▸ Set.mem_iUnion.mpr ⟨i, hξ⟩
  exact Real.rpow_le_rpow (Finset.le_inf' hne _ fun j _ ↦
    bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd hξU (hy j))
    (Finset.inf'_le (fun j ↦ bregmanDiv F ξ (y j)) (Finset.mem_univ i)) (by positivity)

private lemma realBregmanTupleDistortion_eq_sum_voronoi_partition
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 0 < r) (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ U)
    {A : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hAm : ∀ i, MeasurableSet (A i))
    (hAdisj : Pairwise (Disjoint on A)) (hAunion : (⋃ i, A i) = U)
    (hAW : ∀ i, A i ⊆ bregmanVoronoiClosed F U x i) :
    realBregmanTupleDistortion F P r x =
      ∑ i : Fin n, ∫ ξ in A i, bregmanDiv F ξ (x i) ^ (r / 2) ∂P := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have hf_int := integrable_tuple_inf'_bregmanDiv_rpow hU hUconv hF hPos P hP hr hmom hne hx
  have hU_eq : U = ⋃ i ∈ (Finset.univ : Finset (Fin n)), A i := by
    simp only [Finset.mem_univ, Set.iUnion_true, hAunion]
  rw [realBregmanTupleDistortion_eq_integral hU hUconv hF hPos P hP hr hmom hn hx,
    ← setIntegral_eq_integral_of_ae_compl_eq_zero ((ae_iff.mpr hP).mono fun _ h ↦ absurd h)]
  conv_lhs => rw [hU_eq]
  rw [integral_biUnion_finset Finset.univ (fun i _ ↦ hAm i) (hAdisj.set_pairwise _)
    (fun _ _ ↦ hf_int.integrableOn)]
  refine Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun (hAm i) fun ξ hξ ↦ ?_
  exact congrArg (· ^ (r / 2)) (le_antisymm
    (Finset.inf'_le (fun j ↦ bregmanDiv F ξ (x j)) (Finset.mem_univ i))
    (Finset.le_inf' hne _ fun j _ ↦ (mem_bregmanVoronoiClosed_iff.mp (hAW i hξ)).2 j))

private lemma setIntegral_rpow_sub_one_smul_sub_eq_zero_of_partition
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 2 < r) (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hxU : ∀ i, x i ∈ U)
    (hopt : ∀ y : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ U) →
      realBregmanTupleDistortion F P r x ≤ realBregmanTupleDistortion F P r y)
    {A : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hAm : ∀ i, MeasurableSet (A i))
    (hAdisj : Pairwise (Disjoint on A)) (hAunion : (⋃ i, A i) = U)
    (hAW : ∀ i, A i ⊆ bregmanVoronoiClosed F U x i) (i : Fin n) :
    ∫ ξ in A i, bregmanDiv F ξ (x i) ^ (r / 2 - 1) • (ξ - x i) ∂P = 0 := by
  classical
  have hr0 : 0 < r := by linarith
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := P.restrict (A i)
  have hAU : A i ⊆ U := (hAW i).trans (bregmanVoronoiClosed_subset F U x i)
  have hμ_null : μ Uᶜ = 0 := by
    rw [Measure.restrict_apply hU.measurableSet.compl,
      (Set.disjoint_compl_left_iff_subset.mpr hAU).inter_eq, measure_empty]
  have hmom_μ : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂μ < ⊤ :=
    (MeasureTheory.lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hmom
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun a ↦ ∫ ξ, bregmanDiv F ξ a ^ (r / 2) ∂μ
  have hloc : IsLocalMin φ (x i) := by
    filter_upwards [hU.mem_nhds (hxU i)] with a haU
    let y : Fin n → EuclideanSpace ℝ (Fin d) := Function.update x i a
    have hyU : ∀ j, y j ∈ U := fun j ↦ by by_cases hj : j = i <;> simp [y, hj, haU, hxU]
    have h1 := hopt y hyU
    have h2 := realBregmanTupleDistortion_le_sum_partition_rpow hU hUconv hF hPos P hP hr0
      hmom hn hyU hAm hAdisj hAunion
    have h3 := realBregmanTupleDistortion_eq_sum_voronoi_partition hU hUconv hF hPos P hP hr0
      hmom hn hxU hAm hAdisj hAunion hAW
    have hsplit_x : (∑ j : Fin n, ∫ ξ in A j, bregmanDiv F ξ (x j) ^ (r / 2) ∂P) =
        φ (x i) + ∑ j ∈ Finset.univ.erase i, ∫ ξ in A j, bregmanDiv F ξ (x j) ^ (r / 2) ∂P :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
    have hsplit_y : (∑ j : Fin n, ∫ ξ in A j, bregmanDiv F ξ (y j) ^ (r / 2) ∂P) =
        φ a + ∑ j ∈ Finset.univ.erase i, ∫ ξ in A j, bregmanDiv F ξ (x j) ^ (r / 2) ∂P := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      exact congrArg₂ (· + ·) (by simp [φ, μ, y])
        (Finset.sum_congr rfl fun j hj ↦ by simp [y, (Finset.mem_erase.mp hj).1])
    linarith [h1.trans h2]
  have hfderiv := hasFDerivAt_integral_bregmanDiv_rpow hU hUconv hF hPos μ hμ_null hr hmom_μ (hxU i)
  have hzero_clm := hloc.fderiv_eq_zero
  rw [hfderiv.fderiv] at hzero_clm
  let v₀ : EuclideanSpace ℝ (Fin d) := ∫ ξ, bregmanDiv F ξ (x i) ^ (r / 2 - 1) • (ξ - x i) ∂μ
  have happ := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L v₀) hzero_clm
  simp [innerSL_apply_apply] at happ
  by_contra hv₀
  have hpos_v₀ : 0 < ⟪hessianOp F (x i) v₀, v₀⟫_ℝ :=
    (posDef_hessianMatrix_iff hU (hF.differentiableOn two_ne_zero) (hxU i)
      (differentiableAt_gradient_of_contDiffOn hU hF (hxU i))).mp
      (hPos (x i) (hxU i)) v₀ hv₀
  rw [real_inner_comm] at hpos_v₀
  exact hpos_v₀.ne' (happ.resolve_left hr0.ne')

private lemma integrable_bregmanDiv_moments_interior
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 2 < r) (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {b : EuclideanSpace ℝ (Fin d)} (hb : b ∈ U) :
    Integrable (fun ξ ↦ bregmanDiv F ξ b ^ (r / 2 - 1)) P ∧
    Integrable (fun ξ ↦ bregmanDiv F ξ b ^ (r / 2 - 1) • (ξ - b)) P ∧
    Integrable (fun ξ ↦ bregmanDiv F ξ b ^ (r / 2 - 1) • ξ) P := by
  have h := integrable_bregmanDivExt_moments hU hUconv hF hPos P hP hr hmom (Or.inl hb)
  exact ⟨h.2.1.congr (Eventually.of_forall fun ξ ↦ by
      dsimp only; rw [bregmanDivExt_eq_bregmanDiv hU hF hb]),
    h.2.2.1.congr (Eventually.of_forall fun ξ ↦ by
      dsimp only; rw [bregmanDivExt_eq_bregmanDiv hU hF hb]),
    h.2.2.2.congr (Eventually.of_forall fun ξ ↦ by
      dsimp only; rw [bregmanDivExt_eq_bregmanDiv hU hF hb])⟩

/-- **Cleared-denominator `(r, φ_F)`-master equation** (`thm:Existence-r-bis(b)`): for `r > 2`,
every optimal `n`-tuple `x` over `U` satisfies
`(∫ ξ in C_i(x), φ_F(ξ, x_i)^(r/2 - 1) ∂P) • x_i = ∫ ξ in C_i(x), φ_F(ξ, x_i)^(r/2 - 1) • ξ ∂P`
unconditionally for every `i : Fin n` (even when `C_i(x)` is concentrated at `{x_i}`). -/
theorem bregmanQuantizer_r_gt_two_masterEq_cleared
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 2 < r) (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hxU : ∀ i, x i ∈ U)
    (hopt : ∀ y : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ U) →
      realBregmanTupleDistortion F P r x ≤ realBregmanTupleDistortion F P r y)
    (i : Fin n) :
    (∫ ξ in bregmanVoronoiCell F U x i, bregmanDiv F ξ (x i) ^ (r / 2 - 1) ∂P) • x i =
      ∫ ξ in bregmanVoronoiCell F U x i, bregmanDiv F ξ (x i) ^ (r / 2 - 1) • ξ ∂P := by
  have hzero := setIntegral_rpow_sub_one_smul_sub_eq_zero_of_partition hU hUconv hF hPos P hP hr
    hmom hn hxU hopt (measurableSet_bregmanVoronoiCell F hU.measurableSet x)
    (pairwiseDisjoint_bregmanVoronoiCell F U x) (iUnion_bregmanVoronoiCell_eq F U hn x)
    (bregmanVoronoiCell_subset_closed F U x) i
  obtain ⟨hint_w, _, hint_wξ⟩ := integrable_bregmanDiv_moments_interior hU hUconv hF hPos P hP
    hr hmom (hxU i)
  have hsub_eq : (fun ξ ↦ bregmanDiv F ξ (x i) ^ (r / 2 - 1) • (ξ - x i)) =
      fun ξ ↦ bregmanDiv F ξ (x i) ^ (r / 2 - 1) • ξ -
        bregmanDiv F ξ (x i) ^ (r / 2 - 1) • x i := funext fun ξ ↦ smul_sub _ _ _
  rw [hsub_eq, integral_sub hint_wξ.integrableOn (hint_w.smul_const (x i)).integrableOn,
    integral_smul_const] at hzero
  exact (sub_eq_zero.mp hzero).symm

/-- **Quotient `(r, φ_F)`-master equation** (`thm:Existence-r-bis(b)`, `eq:rMastereqbis`):
for `r > 2`, whenever `∫ ξ in C_i(x), φ_F(ξ, x_i)^(r/2 - 1) ∂P ≠ 0`, an optimal `n`-tuple `x`
satisfies `x_i = (∫_{C_i} φ_F(ξ, x_i)^(r/2 - 1) ∂P)⁻¹ • ∫_{C_i} φ_F(ξ, x_i)^(r/2 - 1) • ξ ∂P`. -/
theorem bregmanQuantizer_r_gt_two_masterEq
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 2 < r) (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hxU : ∀ i, x i ∈ U)
    (hopt : ∀ y : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ U) →
      realBregmanTupleDistortion F P r x ≤ realBregmanTupleDistortion F P r y)
    {i : Fin n}
    (hden : ∫ ξ in bregmanVoronoiCell F U x i, bregmanDiv F ξ (x i) ^ (r / 2 - 1) ∂P ≠ 0) :
    x i = (∫ ξ in bregmanVoronoiCell F U x i, bregmanDiv F ξ (x i) ^ (r / 2 - 1) ∂P)⁻¹ •
      ∫ ξ in bregmanVoronoiCell F U x i, bregmanDiv F ξ (x i) ^ (r / 2 - 1) • ξ ∂P := by
  have hcl := bregmanQuantizer_r_gt_two_masterEq_cleared hU hUconv hF hPos hP hr hmom hn hxU hopt i
  rw [← hcl, smul_smul, inv_mul_cancel₀ hden, one_smul]

/-- When `0 < P (bregmanVoronoiCell F U x i \ {x i})` (in particular under `[NullSingletonClass P]`
when `0 < P (bregmanVoronoiCell F U x i)`), the denominator in `eq:rMastereqbis` is strictly
positive and the quotient master equation holds unconditionally. -/
theorem bregmanQuantizer_r_gt_two_masterEq_of_diff_singleton_pos
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 2 < r) (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hxU : ∀ i, x i ∈ U)
    (hopt : ∀ y : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ U) →
      realBregmanTupleDistortion F P r x ≤ realBregmanTupleDistortion F P r y)
    {i : Fin n} (hpos : 0 < P (bregmanVoronoiCell F U x i \ {x i})) :
    x i = (∫ ξ in bregmanVoronoiCell F U x i, bregmanDiv F ξ (x i) ^ (r / 2 - 1) ∂P)⁻¹ •
      ∫ ξ in bregmanVoronoiCell F U x i, bregmanDiv F ξ (x i) ^ (r / 2 - 1) • ξ ∂P := by
  refine bregmanQuantizer_r_gt_two_masterEq hU hUconv hF hPos hP hr hmom hn hxU hopt ?_
  let C := bregmanVoronoiCell F U x i
  have hCU : C ⊆ U := (bregmanVoronoiCell_subset_closed F U x i).trans
    (bregmanVoronoiClosed_subset F U x i)
  obtain ⟨hint_w, _, _⟩ := integrable_bregmanDiv_moments_interior hU hUconv hF hPos P hP hr
    hmom (hxU i)
  have hstrict := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
  have hFd := hF.differentiableOn two_ne_zero
  have hCM := measurableSet_bregmanVoronoiCell F hU.measurableSet x i
  have hpos_int : 0 < ∫ ξ in C, bregmanDiv F ξ (x i) ^ (r / 2 - 1) ∂P := by
    rw [integral_pos_iff_support_of_nonneg_ae ((ae_restrict_mem hCM).mono fun ξ hξ ↦
      Real.rpow_nonneg (bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd (hCU hξ) (hxU i)) _)
      hint_w.integrableOn, Measure.restrict_apply' hCM]
    refine hpos.trans_le (measure_mono fun ξ ⟨hξC, hξne⟩ ↦ ⟨ne_of_gt ?_, hξC⟩)
    exact Real.rpow_pos_of_pos (bregmanDiv_pos_of_strictConvexOn hstrict hU hFd (hCU hξC)
      (hxU i) hξne) _
  exact hpos_int.ne'

/-- Atomless specialization of `bregmanQuantizer_r_gt_two_masterEq`. -/
theorem bregmanQuantizer_r_gt_two_masterEq_of_nullSingleton
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P] [NullSingletonClass P]
    (hP : P Uᶜ = 0) {r : ℝ} (hr : 2 < r)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hxU : ∀ i, x i ∈ U)
    (hopt : ∀ y : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ U) →
      realBregmanTupleDistortion F P r x ≤ realBregmanTupleDistortion F P r y)
    {i : Fin n} (hpos : 0 < P (bregmanVoronoiCell F U x i)) :
    x i = (∫ ξ in bregmanVoronoiCell F U x i, bregmanDiv F ξ (x i) ^ (r / 2 - 1) ∂P)⁻¹ •
      ∫ ξ in bregmanVoronoiCell F U x i, bregmanDiv F ξ (x i) ^ (r / 2 - 1) • ξ ∂P := by
  refine bregmanQuantizer_r_gt_two_masterEq_of_diff_singleton_pos hU hUconv hF hPos hP hr hmom
    hn hxU hopt ?_
  rwa [measure_sdiff_null (measure_singleton (x i))]

private lemma bregmanQuantizer_r_gt_two_cell_inter_closed_null
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 2 < r) (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hxU : ∀ i, x i ∈ U)
    (hopt : ∀ y : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ U) →
      realBregmanTupleDistortion F P r x ≤ realBregmanTupleDistortion F P r y)
    {k m : Fin n} (hkm_ne : x k ≠ x m) :
    P (bregmanVoronoiCell F U x k ∩ bregmanVoronoiClosed F U x m) = 0 := by
  classical
  have hkm : k ≠ m := fun h ↦ hkm_ne (congrArg x h)
  let Ck := bregmanVoronoiCell F U x k
  let Cm := bregmanVoronoiCell F U x m
  let A := Ck ∩ bregmanVoronoiClosed F U x m
  let B := Ck \ A
  let D := Cm ∪ A
  have hCk_m := measurableSet_bregmanVoronoiCell F hU.measurableSet x k
  have hCm_m := measurableSet_bregmanVoronoiCell F hU.measurableSet x m
  have hA_m := hCk_m.inter (measurableSet_bregmanVoronoiClosed F hU.measurableSet x m)
  let Pset : Fin n → Set (EuclideanSpace ℝ (Fin d)) := fun l ↦
    if l = k then B else if l = m then D else bregmanVoronoiCell F U x l
  have hPk : Pset k = B := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hPm : Pset m = D := by
    dsimp only [Pset]; split_ifs with h1 h2 <;> [exact absurd h1.symm hkm; rfl; exact absurd rfl h2]
  have hPl : ∀ l, l ≠ k → l ≠ m → Pset l = bregmanVoronoiCell F U x l := fun l hlk hlm ↦ by
    dsimp only [Pset]; split_ifs <;> first | contradiction | rfl
  have hPset_m : ∀ l, MeasurableSet (Pset l) := fun l ↦ by
    dsimp only [Pset]; split_ifs <;>
      [exact hCk_m.diff hA_m; exact hCm_m.union hA_m;
       exact measurableSet_bregmanVoronoiCell F hU.measurableSet x l]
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
    · by_cases h1k : l₁ = k <;> [exact h1nA h1k h2A; exact hdisj h1k h1C h2A.1]
    · by_cases h2k : l₂ = k <;> [exact h2nA h2k h1A; exact hdisj (fun h ↦ h2k h.symm) h1A.1 h2C]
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
        · exact Set.mem_iUnion.mpr ⟨m, by rw [hPm]; exact Or.inr hA⟩
        · exact Set.mem_iUnion.mpr ⟨k, by rw [hPk]; exact ⟨hξ, hA⟩⟩
      · by_cases hlm : l = m
        · rw [hlm] at hξ; exact Set.mem_iUnion.mpr ⟨m, by rw [hPm]; exact Or.inl hξ⟩
        · exact Set.mem_iUnion.mpr ⟨l, by rw [hPl l hlk hlm]; exact hξ⟩
  have hPset_W : ∀ l, Pset l ⊆ bregmanVoronoiClosed F U x l := fun l ↦ by
    by_cases hlk : l = k
    · rw [hlk, hPk]; exact Set.sdiff_subset.trans (bregmanVoronoiCell_subset_closed F U x k)
    · by_cases hlm : l = m
      · rw [hlm, hPm]
        exact Set.union_subset (bregmanVoronoiCell_subset_closed F U x m) Set.inter_subset_right
      · rw [hPl l hlk hlm]; exact bregmanVoronoiCell_subset_closed F U x l
  have hC_0 := fun j ↦ setIntegral_rpow_sub_one_smul_sub_eq_zero_of_partition hU hUconv hF hPos
    P hP hr hmom hn hxU hopt (measurableSet_bregmanVoronoiCell F hU.measurableSet x)
    (pairwiseDisjoint_bregmanVoronoiCell F U x) (iUnion_bregmanVoronoiCell_eq F U hn x)
    (bregmanVoronoiCell_subset_closed F U x) j
  have hP_0 := fun j ↦ setIntegral_rpow_sub_one_smul_sub_eq_zero_of_partition hU hUconv hF hPos
    P hP hr hmom hn hxU hopt hPset_m hPset_disj hPset_union hPset_W j
  have hint_all : ∀ j, Integrable (fun ξ ↦ bregmanDiv F ξ (x j) ^ (r / 2 - 1) • (ξ - x j)) P :=
    fun j ↦ (integrable_bregmanDiv_moments_interior hU hUconv hF hPos P hP hr hmom (hxU j)).2.1
  have hA_k0 : ∫ ξ in A, bregmanDiv F ξ (x k) ^ (r / 2 - 1) • (ξ - x k) ∂P = 0 := by
    have hCk_eq : Ck = B ∪ A := (Set.sdiff_union_of_subset Set.inter_subset_left).symm
    have h1 := hC_0 k; change ∫ ξ in Ck, _ ∂P = 0 at h1
    have h2 := hP_0 k; rw [hPk] at h2
    rw [hCk_eq, setIntegral_union disjoint_sdiff_self_left hA_m (hint_all k).integrableOn
      (hint_all k).integrableOn, h2, zero_add] at h1
    exact h1
  have hA_m0 : ∫ ξ in A, bregmanDiv F ξ (x m) ^ (r / 2 - 1) • (ξ - x m) ∂P = 0 := by
    have hdisj_CmA : Disjoint Cm A :=
      (pairwiseDisjoint_bregmanVoronoiCell F U x hkm).symm.mono_right Set.inter_subset_left
    have h1 := hP_0 m; rw [hPm] at h1
    rw [setIntegral_union hdisj_CmA hA_m (hint_all m).integrableOn (hint_all m).integrableOn,
      hC_0 m, zero_add] at h1
    exact h1
  have hA_eq_w : ∀ ξ ∈ A, bregmanDiv F ξ (x m) ^ (r / 2 - 1) =
      bregmanDiv F ξ (x k) ^ (r / 2 - 1) := fun ξ hξ ↦ by
    have h1 := (mem_bregmanVoronoiClosed_iff.mp (bregmanVoronoiCell_subset_closed F U x k hξ.1)).2 m
    have h2 := (mem_bregmanVoronoiClosed_iff.mp hξ.2).2 k
    rw [le_antisymm h2 h1]
  have hA_m0' : ∫ ξ in A, bregmanDiv F ξ (x k) ^ (r / 2 - 1) • (ξ - x m) ∂P = 0 := by
    rw [← hA_m0]
    exact setIntegral_congr_fun hA_m fun ξ hξ ↦ congrArg (· • (ξ - x m)) (hA_eq_w ξ hξ).symm
  have hdiff : ∫ ξ in A, bregmanDiv F ξ (x k) ^ (r / 2 - 1) • (x m - x k) ∂P = 0 := by
    have hcongr : ∀ ξ, bregmanDiv F ξ (x k) ^ (r / 2 - 1) • (x m - x k) =
        bregmanDiv F ξ (x k) ^ (r / 2 - 1) • (ξ - x k) -
          bregmanDiv F ξ (x k) ^ (r / 2 - 1) • (ξ - x m) := fun _ ↦ by module
    have hint_m' : IntegrableOn (fun ξ ↦ bregmanDiv F ξ (x k) ^ (r / 2 - 1) • (ξ - x m)) A P :=
      (hint_all m).integrableOn.congr_fun
        (fun ξ hξ ↦ congrArg (· • (ξ - x m)) (hA_eq_w ξ hξ)) hA_m
    simp_rw [hcongr]
    rw [integral_sub (hint_all k).integrableOn hint_m', hA_k0, hA_m0', sub_self]
  rw [integral_smul_const] at hdiff
  have hw_int0 : ∫ ξ in A, bregmanDiv F ξ (x k) ^ (r / 2 - 1) ∂P = 0 :=
    (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hkm_ne.symm)
  have hint_w : IntegrableOn (fun ξ ↦ bregmanDiv F ξ (x k) ^ (r / 2 - 1)) A P :=
    (integrable_bregmanDiv_moments_interior hU hUconv hF hPos P hP hr hmom (hxU k)).1.integrableOn
  have hstrict := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
  have hFd := hF.differentiableOn two_ne_zero
  have hw_pos : ∀ ξ ∈ A, 0 < bregmanDiv F ξ (x k) ^ (r / 2 - 1) := fun ξ hξ ↦ by
    refine Real.rpow_pos_of_pos (bregmanDiv_pos_of_strictConvexOn hstrict hU hFd
      (bregmanVoronoiClosed_subset F U x m hξ.2) (hxU k) ?_) _
    rintro rfl
    have hle := (mem_bregmanVoronoiClosed_iff.mp hξ.2).2 k
    rw [bregmanDiv_self] at hle
    exact not_lt_of_ge hle (bregmanDiv_pos_of_strictConvexOn hstrict hU hFd (hxU k) (hxU m) hkm_ne)
  by_contra hPA
  have hpos_int : 0 < ∫ ξ in A, bregmanDiv F ξ (x k) ^ (r / 2 - 1) ∂P := by
    rw [integral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem hA_m).mono fun ξ hξ ↦ (hw_pos ξ hξ).le) hint_w,
      Measure.restrict_apply' hA_m]
    exact (pos_iff_ne_zero.mpr hPA).trans_le (measure_mono fun ξ hξ ↦ ⟨ne_of_gt (hw_pos ξ hξ), hξ⟩)
  exact hpos_int.ne' hw_int0

/-- **Zero boundary mass** (`thm:Existence-r-bis(b)`): for `r > 2` and any optimal `n`-tuple `x`
over `U`, `P` assigns zero mass to `⋃ i, frontier (bregmanVoronoiCell F U x i)`. -/
theorem measure_iUnion_frontier_bregmanVoronoiCell_eq_zero_r_gt_two
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 2 < r) (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hxU : ∀ i, x i ∈ U)
    (hopt : ∀ y : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ U) →
      realBregmanTupleDistortion F P r x ≤ realBregmanTupleDistortion F P r y) :
    P (⋃ i : Fin n, frontier (bregmanVoronoiCell F U x i)) = 0 := by
  have hstrict := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
  have hFd := hF.differentiableOn two_ne_zero
  rw [measure_iUnion_null_iff]
  intro i
  have hsub_fr : frontier (bregmanVoronoiCell F U x i) ⊆
      (frontier (bregmanVoronoiCell F U x i) ∩ U) ∪ Uᶜ := fun ξ hξ ↦ by
    by_cases h : ξ ∈ U <;> [exact Or.inl ⟨hξ, h⟩; exact Or.inr h]
  refine measure_mono_null hsub_fr (measure_union_null ?_ hP)
  refine measure_mono_null (frontier_bregmanVoronoiCell_inter_subset hstrict hU hFd hxU i) ?_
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
      (bregmanQuantizer_r_gt_two_cell_inter_closed_null hU hUconv hF hPos hP hr hmom hn hxU hopt
        fun h ↦ hne (h.symm.trans hki))
  · exact measure_mono_null (Set.inter_subset_inter_left _ Set.inter_subset_left)
      (bregmanQuantizer_r_gt_two_cell_inter_closed_null hU hUconv hF hPos hP hr hmom hn hxU hopt
        hki)

end MasterEquationsAndBoundary

/-! ### 2. Sequential Compactness, Existence, and Support Separation (`thm:Existence-r-bis(a)`) -/

section ExistenceAndSupport

variable {d : ℕ}

private lemma continuousOn_finset_inf'_rpow {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {U : Set (EuclideanSpace ℝ (Fin d))} {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun ξ ↦ s.inf' hs (f · ξ)) U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl (Finset.nonempty_iff_ne_empty.mp hs)
  | @insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have heq : (fun ξ ↦ (insert a t).inf' hs (f · ξ)) =
          fun ξ ↦ min (f a ξ) (t.inf' ht (f · ξ)) := funext fun ξ ↦ Finset.inf'_insert ht _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).inf
        (ih ht fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Inserting a point `z₀ ∈ P.support ∩ U` outside a nonempty finite codebook `Γ ⊆ U` strictly
decreases `realBregmanQuantDistortion F P r` for every `r > 0`. -/
theorem realBregmanQuantDistortion_insert_lt_of_mem_support_rpow
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 0 < r) (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {Γ : Finset (EuclideanSpace ℝ (Fin d))} (hΓne : Γ.Nonempty) (hΓU : (Γ : Set _) ⊆ U)
    {z₀ : EuclideanSpace ℝ (Fin d)} (hz₀_supp : z₀ ∈ P.support) (hz₀U : z₀ ∈ U)
    (hz₀_not : z₀ ∉ Γ) :
    realBregmanQuantDistortion F P r (insert z₀ Γ) < realBregmanQuantDistortion F P r Γ := by
  have hstrict := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
  have hFd := hF.differentiableOn two_ne_zero
  let Γ' := insert z₀ Γ
  have hΓ'ne : Γ'.Nonempty := Finset.insert_nonempty z₀ Γ
  have hΓ'U : (Γ' : Set _) ⊆ U := by
    intro a ha; rw [Finset.mem_coe, Finset.mem_insert] at ha
    rcases ha with rfl | ha <;> [exact hz₀U; exact hΓU ha]
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ (Γ.inf' hΓne fun a ↦ bregmanDiv F ξ a) ^ (r / 2)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ (Γ'.inf' hΓ'ne fun a ↦ bregmanDiv F ξ a) ^ (r / 2)
  have hcont_div : ∀ a, ContinuousOn (fun ξ ↦ bregmanDiv F ξ a) U := fun a ↦ by
    simp_rw [bregmanDiv_def]
    exact (hF.continuousOn.sub continuousOn_const).sub
      ((innerSL ℝ (gradient F a)).continuous.comp (continuous_id.sub continuous_const)).continuousOn
  have hcont_inf : ContinuousOn (fun ξ ↦ Γ.inf' hΓne fun a ↦ bregmanDiv F ξ a) U :=
    continuousOn_finset_inf'_rpow hΓne fun a _ ↦ hcont_div a
  have hf_z₀_pos : 0 < f z₀ := Real.rpow_pos_of_pos
    ((Finset.lt_inf'_iff hΓne).mpr fun a ha ↦
      bregmanDiv_pos_of_strictConvexOn hstrict hU hFd hz₀U (hΓU ha) (fun h ↦ hz₀_not (h ▸ ha))) _
  set δ : ℝ := f z₀ / 3
  have hδ : 0 < δ := by positivity
  have hcont_f : ContinuousOn f U :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp_continuousOn hcont_inf
  have hcont_z₀ : ContinuousOn (fun ξ ↦ bregmanDiv F ξ z₀ ^ (r / 2)) U :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp_continuousOn (hcont_div z₀)
  have hev_U : ∀ᶠ ξ in 𝓝 z₀, ξ ∈ U := hU.mem_nhds hz₀U
  have hev_div : ∀ᶠ ξ in 𝓝 z₀, bregmanDiv F ξ z₀ ^ (r / 2) < δ :=
    (hcont_z₀.continuousAt (hU.mem_nhds hz₀U)).tendsto
      (Iio_mem_nhds (by
        simpa [bregmanDiv_self, Real.zero_rpow (by positivity : r / 2 ≠ 0)] using hδ))
  have hev_f : ∀ᶠ ξ in 𝓝 z₀, 2 * δ < f ξ :=
    (hcont_f.continuousAt (hU.mem_nhds hz₀U)).tendsto (Ioi_mem_nhds (by dsimp [δ]; linarith))
  obtain ⟨V, hV_sub, hV_open, hz₀V⟩ := _root_.mem_nhds_iff.mp ((hev_U.and hev_div).and hev_f)
  have hPV : 0 < P V := (Measure.mem_support_iff_forall z₀).mp hz₀_supp V (hV_open.mem_nhds hz₀V)
  have hf_int := integrable_finset_inf'_bregmanDiv_rpow hU hUconv hF hPos P hP hr hmom hΓne hΓU
  have hg_int := integrable_finset_inf'_bregmanDiv_rpow hU hUconv hF hPos P hP hr hmom hΓ'ne hΓ'U
  rw [realBregmanQuantDistortion_eq_integral_rpow hU hUconv hF hPos P hP hr hmom hΓ'ne hΓ'U,
    realBregmanQuantDistortion_eq_integral_rpow hU hUconv hF hPos P hP hr hmom hΓne hΓU]
  change ∫ ξ, g ξ ∂P < ∫ ξ, f ξ ∂P
  have hle_ae : ∀ᵐ ξ ∂P, g ξ ≤ f ξ := (ae_iff.mpr hP).mono fun ξ hξ ↦
    Real.rpow_le_rpow (Finset.le_inf' hΓ'ne _ fun a ha ↦
      bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd hξ (hΓ'U ha))
      (Finset.inf'_mono (fun a ↦ bregmanDiv F ξ a) (Finset.subset_insert z₀ Γ) hΓne) (by positivity)
  have hpos_diff : 0 < ∫ ξ, (f ξ - g ξ) ∂P := by
    rw [integral_pos_iff_support_of_nonneg_ae (hle_ae.mono fun ξ hξ ↦ sub_nonneg.mpr hξ)
      (hf_int.sub hg_int)]
    refine hPV.trans_le (measure_mono fun ξ hξV ↦ ?_)
    obtain ⟨⟨hξU, hlt1⟩, hgt2⟩ := hV_sub hξV
    have hg_le : g ξ ≤ bregmanDiv F ξ z₀ ^ (r / 2) :=
      Real.rpow_le_rpow (Finset.le_inf' hΓ'ne _ fun a ha ↦
        bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd hξU (hΓ'U ha))
        (Finset.inf'_le (fun a ↦ bregmanDiv F ξ a) (Finset.mem_insert_self z₀ Γ)) (by positivity)
    exact ne_of_gt (by linarith)
  linarith [integral_sub hf_int hg_int]

private lemma extract_subseq_coord {U : Set (EuclideanSpace ℝ (Fin d))}
    (u : ℕ → EuclideanSpace ℝ (Fin d)) (hu : ∀ m, u m ∈ U) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ z ∈ closure U, Tendsto (u ∘ φ) atTop (𝓝[U] z)) ∨
        (¬ Bornology.IsBounded U ∧ Tendsto (u ∘ φ) atTop (Filter.cocompact _ ⊓ 𝓟 U))) := by
  by_cases hfreq : ∃ R : ℝ, ∃ᶠ m in atTop, ‖u m‖ ≤ R
  · obtain ⟨R, hR⟩ := hfreq
    have hfreq_ball : ∃ᶠ m in atTop, u m ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR
    obtain ⟨φ₁, hφ₁_mono, hφ₁_mem⟩ := Filter.extraction_of_frequently_atTop hfreq_ball
    obtain ⟨z, _, φ₂, hφ₂_mono, hφ₂_tend⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).tendsto_subseq hφ₁_mem
    have hz_cl : z ∈ closure U :=
      mem_closure_of_tendsto hφ₂_tend (Eventually.of_forall fun k ↦ hu (φ₁ (φ₂ k)))
    refine ⟨φ₁ ∘ φ₂, hφ₁_mono.comp hφ₂_mono, Or.inl ⟨z, hz_cl, ?_⟩⟩
    exact tendsto_nhdsWithin_iff.mpr ⟨hφ₂_tend, Eventually.of_forall fun k ↦ hu (φ₁ (φ₂ k))⟩
  · push Not at hfreq
    refine ⟨id, strictMono_id, Or.inr ⟨fun hbdd ↦ ?_, ?_⟩⟩
    · obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
      obtain ⟨m, hm⟩ := (hfreq R).exists
      have hle : ‖u m‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR (hu m)
      linarith
    · change Tendsto u atTop (Filter.cocompact _ ⊓ 𝓟 U)
      refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr (Eventually.of_forall hu)⟩
      rw [hasBasis_cocompact.tendsto_right_iff]
      intro K hK
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      filter_upwards [hfreq R] with m hm hmem
      have hle : ‖u m‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      linarith

private lemma extract_subseq_tuple {U : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    (x : ℕ → Fin n → EuclideanSpace ℝ (Fin d)) (hx : ∀ m i, x m i ∈ U) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i : Fin n,
      (∃ z ∈ closure U, Tendsto (fun m ↦ x (φ m) i) atTop (𝓝[U] z)) ∨
      (¬ Bornology.IsBounded U ∧
        Tendsto (fun m ↦ x (φ m) i) atTop (Filter.cocompact _ ⊓ 𝓟 U)) := by
  suffices ∀ k ≤ n, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i : Fin n, (i : ℕ) < k →
      (∃ z ∈ closure U, Tendsto (fun m ↦ x (φ m) i) atTop (𝓝[U] z)) ∨
      (¬ Bornology.IsBounded U ∧
        Tendsto (fun m ↦ x (φ m) i) atTop (Filter.cocompact _ ⊓ 𝓟 U)) by
    obtain ⟨φ, hφ, hall⟩ := this n le_rfl; exact ⟨φ, hφ, fun i ↦ hall i i.isLt⟩
  intro k hk
  induction k with
  | zero => exact ⟨id, strictMono_id, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨φ₁, hφ₁, hall₁⟩ := ih (Nat.le_of_succ_le hk)
    let i₀ : Fin n := ⟨k, hk⟩
    obtain ⟨φ₂, hφ₂, hi₀⟩ := extract_subseq_coord (fun m ↦ x (φ₁ m) i₀) (fun m ↦ hx (φ₁ m) i₀)
    refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · rcases hall₁ i hlt with ⟨z, hz, ht⟩ | ⟨hunb, ht⟩
      · exact Or.inl ⟨z, hz, ht.comp hφ₂.tendsto_atTop⟩
      · exact Or.inr ⟨hunb, ht.comp hφ₂.tendsto_atTop⟩
    · have hi_eq : i = i₀ := Fin.ext heq; subst hi_eq; exact hi₀

private lemma liminf_comp_ge_of_tendsto {α : Type*} (f : α → ℝ≥0∞) {l : Filter α}
    {v : ℕ → α} (hv : Tendsto v atTop l) :
    Filter.liminf f l ≤ Filter.liminf (fun m ↦ f (v m)) atTop :=
  (Filter.liminf_le_liminf_of_le hv).trans_eq (Filter.liminf_comp f v atTop).symm

private lemma rpow_le_liminf_finset_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (g : ι → ℕ → ℝ≥0∞) {a : ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (h : ∀ i ∈ s, a ≤ Filter.liminf (g i) atTop) :
    a ^ p ≤ Filter.liminf (fun m ↦ (s.inf' hs fun i ↦ g i m) ^ p) atTop := by
  classical
  let u : ℕ → ℝ≥0∞ := fun m ↦ s.inf' hs fun i ↦ g i m
  have ha_le : a ≤ Filter.liminf u atTop := by
    by_contra hlt
    obtain ⟨b, hlim_lt_b, hb_lt_a⟩ := exists_between (not_le.mp hlt)
    have hev : ∀ i ∈ s, ∀ᶠ m in atTop, b ≤ g i m := fun i hi ↦ by
      have hlt_i : b < Filter.liminf (g i) atTop := hb_lt_a.trans_le (h i hi)
      rw [Filter.liminf_eq] at hlt_i
      obtain ⟨c, hc_ev, hbc⟩ := lt_sSup_iff.mp hlt_i
      exact hc_ev.mono fun m hm ↦ hbc.le.trans hm
    have hall_s : ∀ (t : Finset ι),
        (∀ i ∈ t, ∀ᶠ m in atTop, b ≤ g i m) → ∀ᶠ m in atTop, ∀ i ∈ t, b ≤ g i m := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => exact fun _ ↦ Eventually.of_forall fun _ _ hi ↦ absurd hi (Finset.notMem_empty _)
      | @insert j t _ ih =>
        exact fun ht ↦ ((ht j (Finset.mem_insert_self j t)).and
          (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))).mono fun m ⟨hj, htm⟩ i hi ↦ by
            rcases Finset.mem_insert.mp hi with rfl | hit <;> [exact hj; exact htm i hit]
    rw [Filter.liminf_eq] at hlim_lt_b
    exact not_le_of_gt hlim_lt_b (le_sSup ((hall_s s hev).mono fun m hm ↦ Finset.le_inf' hs _ hm))
  by_contra hlt
  obtain ⟨c, hlim_lt_c, hc_lt⟩ := exists_between (not_le.mp hlt)
  let b : ℝ≥0∞ := c ^ p⁻¹
  have hbp : b ^ p = c := by
    dsimp only [b]; rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  have hb_lt_a : b < a := by
    by_contra hge
    exact not_lt_of_ge (ENNReal.rpow_le_rpow (not_lt.mp hge) hp.le) (hbp ▸ hc_lt)
  have hb_lt_lim : b < Filter.liminf u atTop := hb_lt_a.trans_le ha_le
  rw [Filter.liminf_eq] at hb_lt_lim hlim_lt_c
  obtain ⟨v, hv_ev, hbv⟩ := lt_sSup_iff.mp hb_lt_lim
  have hcv : c ≤ v ^ p := hbp ▸ ENNReal.rpow_le_rpow hbv.le hp.le
  exact not_le_of_gt hlim_lt_c (hcv.trans (le_sSup (hv_ev.mono fun m hm ↦
    ENNReal.rpow_le_rpow hm hp.le)))

private lemma ofReal_finset_inf'_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    ENNReal.ofReal (s.inf' hs f) = s.inf' hs (fun i ↦ ENNReal.ofReal (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl (Finset.nonempty_iff_ne_empty.mp hs)
  | @insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp
    · simp [Finset.inf'_insert ht, ih ht, ENNReal.ofReal_min]

private lemma exists_optimal_bregmanQuantizer_r_gt_two_min
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUne : U.Nonempty) (hU : IsOpen U)
    (hUconv : Convex ℝ U) {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (hBdry : ∀ xbar ∈ frontier U,
      HasPosDefHessianLimitAt F U xbar ∨ HasBregmanSupAt F U (𝓝[U] xbar))
    (hInfty : ¬ Bornology.IsBounded U → HasBregmanSupAt F U (Filter.cocompact _ ⊓ 𝓟 U))
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 2 < r) (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ x : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, x i ∈ U) ∧
      ∀ y : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ U) →
        realBregmanTupleDistortion F P r x ≤ realBregmanTupleDistortion F P r y := by
  classical
  have hr0 : 0 < r := by linarith
  have hstrict := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
  have hFd := hF.differentiableOn two_ne_zero
  obtain ⟨y₀, hy₀U⟩ := hUne
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun _ ↦ y₀, fun _ ↦ hy₀U, fun y _ ↦ ?_⟩
    rw [show (fun _ : Fin n ↦ y₀) = y from funext fun _ ↦ Subsingleton.elim _ _]
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let I_opt := bregmanOptQuantDistortion F P U r n
  have hI_fin : I_opt < ⊤ :=
    (bregmanOptQuantDistortion_le_of_subset F P U r (by simpa using hy₀U)
      (Finset.singleton_nonempty y₀) (by simpa using hn)).trans_lt
      (bregmanQuantDistortion_singleton_lt_top hstrict.convexOn hU hFd P hP hr0 hy₀U hmom)
  have hseq : ∀ m : ℕ, ∃ x : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, x i ∈ U) ∧
      bregmanTupleDistortion F P r x < I_opt + ENNReal.ofReal (1 / ((m : ℝ) + 1)) := fun m ↦ by
    have hlt : I_opt < I_opt + ENNReal.ofReal (1 / ((m : ℝ) + 1)) :=
      ENNReal.lt_add_right hI_fin.ne (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    by_contra hnone; push Not at hnone
    have hge : I_opt + ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ I_opt := by
      conv_rhs =>
        dsimp only [I_opt]
        rw [← iInf_bregmanTupleDistortion_eq_bregmanOptQuantDistortion F P U r hn]
      exact le_iInf fun x ↦ le_iInf fun hxU ↦ hnone x hxU
    exact not_lt_of_ge hge hlt
  choose x₀_seq hx₀_U hx₀_lt using hseq
  obtain ⟨φ, hφ_mono, hφ_class⟩ := extract_subseq_tuple x₀_seq hx₀_U
  let x : ℕ → Fin n → EuclideanSpace ℝ (Fin d) := fun m ↦ x₀_seq (φ m)
  have hxU : ∀ m i, x m i ∈ U := fun m i ↦ hx₀_U (φ m) i
  have hI_tend : Tendsto (fun m ↦ bregmanTupleDistortion F P r (x m)) atTop (𝓝 I_opt) := by
    have hup : Tendsto (fun m : ℕ ↦ I_opt + ENNReal.ofReal (1 / ((φ m : ℝ) + 1)))
        atTop (𝓝 I_opt) := by
      simpa using tendsto_const_nhds.add ((ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun m ↦ ?_) (fun m ↦ (hx₀_lt (φ m)).le)
    dsimp only [I_opt]
    rw [← iInf_bregmanTupleDistortion_eq_bregmanOptQuantDistortion F P U r hn]
    exact iInf₂_le (x m) (hxU m)
  have hclass_clean : ∀ i : Fin n,
      (∃ z ∈ U, Tendsto (fun m ↦ x m i) atTop (𝓝[U] z)) ∨
      (∃ z ∈ frontier U, HasPosDefHessianLimitAt F U z ∧
        Tendsto (fun m ↦ x m i) atTop (𝓝[U] z)) ∨
      HasBregmanSupAt F U (Filter.map (fun m ↦ x m i) atTop) := fun i ↦ by
    rcases hφ_class i with ⟨z, hz_cl, ht⟩ | ⟨hunb, ht⟩
    · by_cases hzU : z ∈ U
      · exact Or.inl ⟨z, hzU, ht⟩
      · have hz_fr : z ∈ frontier U := ⟨hz_cl, fun h ↦ hzU (interior_subset h)⟩
        rcases hBdry z hz_fr with hpos_z | hsup_z
        · exact Or.inr (Or.inl ⟨z, hz_fr, hpos_z, ht⟩)
        · exact Or.inr (Or.inr ((hasBregmanSupAt_iff _ _ _).mpr fun ξ hξ y hy ↦
            (((hasBregmanSupAt_iff _ _ _).mp hsup_z ξ hξ y hy).trans
              (liminf_comp_ge_of_tendsto _ ht)).trans_eq (Filter.liminf_comp _ _ _)))
    · have hsup_inf := hInfty hunb
      exact Or.inr (Or.inr ((hasBregmanSupAt_iff _ _ _).mpr fun ξ hξ y hy ↦
        (((hasBregmanSupAt_iff _ _ _).mp hsup_inf ξ hξ y hy).trans
          (liminf_comp_ge_of_tendsto _ ht)).trans_eq (Filter.liminf_comp _ _ _)))
  let S_fin : Finset (Fin n) := Finset.univ.filter fun i ↦
    (∃ z ∈ U, Tendsto (fun m ↦ x m i) atTop (𝓝[U] z)) ∨
    (∃ z ∈ frontier U, HasPosDefHessianLimitAt F U z ∧ Tendsto (fun m ↦ x m i) atTop (𝓝[U] z))
  let g : Fin n → EuclideanSpace ℝ (Fin d) → ℕ → ℝ≥0∞ :=
    fun i ξ m ↦ ENNReal.ofReal (bregmanDiv F ξ (x m i))
  have hlhs_eq : ∀ m, bregmanTupleDistortion F P r (x m) =
      ∫⁻ ξ, (Finset.univ.inf' hne_fin fun i ↦ g i ξ m) ^ (r / 2) ∂P := fun m ↦ by
    have hΓne : (Finset.univ.image (x m)).Nonempty := Finset.univ_nonempty.image (x m)
    have hΓU : ((Finset.univ.image (x m) : Finset _) : Set _) ⊆ U := by
      simp [Set.range_subset_iff, hxU m]
    rw [bregmanTupleDistortion_def,
      bregmanQuantDistortion_eq_lintegral_rpow_div_two hstrict.convexOn hU hFd P hP hr0 hΓU hΓne]
    refine lintegral_congr_ae ((ae_iff.mpr hP).mono fun ξ hξ ↦ ?_)
    have hinf_eq : (Finset.univ.image (x m)).inf' hΓne (fun a ↦ bregmanDiv F ξ a) =
        Finset.univ.inf' hne_fin (fun i ↦ bregmanDiv F ξ (x m i)) := by simp [Finset.inf'_image]
    have hnn : 0 ≤ Finset.univ.inf' hne_fin fun i ↦ bregmanDiv F ξ (x m i) :=
      Finset.le_inf' hne_fin _ fun i _ ↦
        bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd hξ (hxU m i)
    dsimp only [g]; rw [hinf_eq, ← ENNReal.ofReal_rpow_of_nonneg hnn (by positivity),
      ofReal_finset_inf'_eq]
  have hmeas_g : ∀ m, AEMeasurable (fun ξ ↦
      (Finset.univ.inf' hne_fin fun i ↦ g i ξ m) ^ (r / 2)) P := fun m ↦
    (ENNReal.measurable_ofReal.comp_aemeasurable (integrable_tuple_inf'_bregmanDiv_rpow hU hUconv
      hF hPos P hP hr0 hmom hne_fin (hxU m)).aestronglyMeasurable.aemeasurable).congr
      ((ae_iff.mpr hP).mono fun ξ hξ ↦ by
        have hnn : 0 ≤ Finset.univ.inf' hne_fin fun i ↦ bregmanDiv F ξ (x m i) :=
          Finset.le_inf' hne_fin _ fun i _ ↦
            bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd hξ (hxU m i)
        dsimp only [Function.comp_apply, g]
        rw [← ENNReal.ofReal_rpow_of_nonneg hnn (by positivity), ofReal_finset_inf'_eq])
  have hfatou : (∫⁻ ξ, Filter.liminf (fun m ↦
      (Finset.univ.inf' hne_fin fun i ↦ g i ξ m) ^ (r / 2)) atTop ∂P) ≤ I_opt := by
    have h := (lintegral_liminf_le' hmeas_g :
      (∫⁻ ξ, Filter.liminf (fun m ↦
        (Finset.univ.inf' hne_fin fun i ↦ g i ξ m) ^ (r / 2)) atTop ∂P) ≤ _)
    simp_rw [← hlhs_eq] at h; rwa [hI_tend.liminf_eq] at h
  have hSfin_ne : S_fin.Nonempty := by
    by_contra hS_emp; rw [Finset.not_nonempty_iff_eq_empty] at hS_emp
    have hall_sup : ∀ i : Fin n,
        HasBregmanSupAt F U (Filter.map (fun m ↦ x m i) atTop) := fun i ↦ by
      rcases hclass_clean i with h1 | h2 | h3
      · exfalso; have : i ∈ S_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl h1⟩
        simp [hS_emp] at this
      · exfalso; have : i ∈ S_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr h2⟩
        simp [hS_emp] at this
      · exact h3
    have hstrict_lt : ∀ ξ ∈ U, ENNReal.ofReal (bregmanDiv F ξ y₀) ^ (r / 2) <
        Filter.liminf (fun m ↦ (Finset.univ.inf' hne_fin fun i ↦ g i ξ m) ^ (r / 2)) atTop := by
      intro ξ hξ
      have h_each : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          ENNReal.ofReal (bregmanDiv F ξ y₀) < Filter.liminf (g i ξ) atTop := fun i _ ↦
        (bregmanDiv_lt_liminf_of_hasBregmanSupAt hd hU hUconv hF hPos (hall_sup i) hξ
          hy₀U).trans_eq (Filter.liminf_comp _ _ _).symm
      choose c_i hc_gt hc_ev using fun i ↦ exists_between (h_each i (Finset.mem_univ i))
      let c_min := Finset.univ.inf' hne_fin c_i
      have hc_min_gt : ENNReal.ofReal (bregmanDiv F ξ y₀) < c_min :=
        (Finset.lt_inf'_iff hne_fin).mpr fun i _ ↦ hc_gt i
      exact (ENNReal.rpow_lt_rpow hc_min_gt (by positivity)).trans_le
        (rpow_le_liminf_finset_inf' hne_fin (fun i ↦ g i ξ) (by positivity)
          fun i _ ↦ (Finset.inf'_le c_i (Finset.mem_univ i)).trans (hc_ev i).le)
    have hy₀_le : I_opt ≤ bregmanQuantDistortion F P r {y₀} :=
      bregmanOptQuantDistortion_le_of_subset F P U r (by simpa using hy₀U)
        (Finset.singleton_nonempty y₀) (by simpa using hn)
    have hy₀_eq : bregmanQuantDistortion F P r {y₀} =
        ∫⁻ ξ, ENNReal.ofReal (bregmanDiv F ξ y₀) ^ (r / 2) ∂P := by
      rw [bregmanQuantDistortion_eq_lintegral_rpow_div_two hstrict.convexOn hU hFd P hP hr0
        (by simpa using hy₀U) (Finset.singleton_nonempty y₀)]
      refine lintegral_congr_ae ((ae_iff.mpr hP).mono fun ξ hξ ↦ ?_)
      simp only [Finset.inf'_singleton]
      rw [← ENNReal.ofReal_rpow_of_nonneg
        (bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd hξ hy₀U) (by positivity)]
    have hy₀_fin : ∫⁻ ξ, ENNReal.ofReal (bregmanDiv F ξ y₀) ^ (r / 2) ∂P ≠ ⊤ := by
      rw [← hy₀_eq]
      exact (bregmanQuantDistortion_singleton_lt_top hstrict.convexOn hU hFd P hP hr0 hy₀U hmom).ne
    let f₀ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (bregmanDiv F ξ y₀) ^ (r / 2)
    let f₁ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun ξ ↦ Filter.liminf (fun m ↦ (Finset.univ.inf' hne_fin fun i ↦ g i ξ m) ^ (r / 2)) atTop
    have hf₀_meas : AEMeasurable f₀ P := by
      have hint := integrable_bregmanDiv_rpow hU hFd P hP hr0 y₀ hmom
      refine (ENNReal.measurable_ofReal.comp_aemeasurable
        hint.aestronglyMeasurable.aemeasurable).congr ((ae_iff.mpr hP).mono fun ξ hξ ↦ ?_)
      dsimp only [Function.comp_apply, f₀]
      rw [abs_of_nonneg (bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd hξ hy₀U),
        ENNReal.ofReal_rpow_of_nonneg
          (bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd hξ hy₀U) (by positivity)]
    have hadd_le : (∫⁻ ξ, f₀ ξ ∂P) + (∫⁻ ξ, (f₁ ξ - f₀ ξ) ∂P) ≤ (∫⁻ ξ, f₀ ξ ∂P) + 0 := by
      rw [add_zero, ← lintegral_add_left' hf₀_meas, lintegral_congr_ae ((ae_iff.mpr hP).mono
        fun ξ hξ ↦ add_tsub_cancel_of_le (hstrict_lt ξ hξ).le)]
      exact hfatou.trans (hy₀_le.trans_eq hy₀_eq)
    have hdiff_zero : ∫⁻ ξ, (f₁ ξ - f₀ ξ) ∂P = 0 :=
      nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left hy₀_fin).mp hadd_le)
    have hae_sub0 := (lintegral_eq_zero_iff'
      ((AEMeasurable.liminf hmeas_g).sub hf₀_meas)).mp hdiff_zero
    have hae_false : ∀ᵐ ξ ∂P, False := by
      filter_upwards [ae_iff.mpr hP, hae_sub0] with ξ hξ hsub0
      have h := add_tsub_cancel_of_le (hstrict_lt ξ hξ).le
      rw [Pi.zero_apply, Pi.sub_apply] at hsub0; dsimp only [f₀] at hsub0
      rw [hsub0, add_zero] at h; exact (hstrict_lt ξ hξ).ne h
    have hp0 := ae_iff.mp hae_false; simp at hp0
  have hz_ex : ∀ i ∈ S_fin, ∃ z : EuclideanSpace ℝ (Fin d),
      (z ∈ U ∨ (z ∈ frontier U ∧ HasPosDefHessianLimitAt F U z)) ∧
      Tendsto (fun m ↦ x m i) atTop (𝓝[U] z) := fun i hi ↦ by
    rcases (Finset.mem_filter.mp hi).2 with ⟨z, hzU, ht⟩ | ⟨z, hz_fr, hpos_z, ht⟩
    · exact ⟨z, Or.inl hzU, ht⟩
    · exact ⟨z, Or.inr ⟨hz_fr, hpos_z⟩, ht⟩
  choose z_lim hz_prop hz_tend using fun (i : S_fin) ↦ hz_ex i.1 i.2
  have hz_div_tend : ∀ (i : S_fin) (ξ : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun m ↦ bregmanDiv F ξ (x m i.1)) atTop (𝓝 (bregmanDivExt F U (z_lim i) ξ)) := by
    intro i ξ
    rcases hz_prop i with hzU | ⟨hz_fr, hpos_z⟩
    · have hcont : ContinuousAt (fun w ↦ bregmanDiv F ξ w) (z_lim i) := by
        have hG : ContinuousAt (gradient F) (z_lim i) :=
          ((hF.contDiffAt (hU.mem_nhds hzU)).gradient_right (m := 1) le_rfl).continuousAt
        have hFc : ContinuousAt F (z_lim i) := hF.continuousOn.continuousAt (hU.mem_nhds hzU)
        simp_rw [bregmanDiv_def]
        exact (continuousAt_const.sub hFc).sub (hG.inner (continuousAt_const.sub continuousAt_id))
      rw [bregmanDivExt_eq_bregmanDiv hU hF hzU ξ]
      exact hcont.tendsto.comp ((hz_tend i).mono_right nhdsWithin_le_nhds)
    · exact ((tendsto_bregmanDiv_of_hasPosDefHessianLimitAt hU hUconv hF hz_fr.1
        hpos_z).2.2 ξ).comp (hz_tend i)
  have hS_attach_ne : S_fin.attach.Nonempty := S_fin.attach_nonempty_iff.mpr hSfin_ne
  have hpt_liminf : ∀ ξ ∈ U,
      (S_fin.attach.inf' hS_attach_ne fun i ↦
        ENNReal.ofReal (bregmanDivExt F U (z_lim i) ξ)) ^ (r / 2) ≤
      Filter.liminf (fun m ↦ (Finset.univ.inf' hne_fin fun j ↦ g j ξ m) ^ (r / 2)) atTop := by
    intro ξ hξ
    refine rpow_le_liminf_finset_inf' hne_fin (fun j ↦ g j ξ) (by positivity) fun j _ ↦ ?_
    by_cases hj : j ∈ S_fin
    · let j' : S_fin := ⟨j, hj⟩
      have ht : Tendsto (g j ξ) atTop (𝓝 (ENNReal.ofReal (bregmanDivExt F U (z_lim j') ξ))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp (hz_div_tend j' ξ)
      rw [ht.liminf_eq]
      exact Finset.inf'_le _ (Finset.mem_attach S_fin j')
    · have hsup_j : HasBregmanSupAt F U (Filter.map (fun m ↦ x m j) atTop) := by
        rcases hclass_clean j with h1 | h2 | h3
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inl h1⟩) hj
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr h2⟩) hj
        · exact h3
      obtain ⟨i₀, hi₀⟩ := hS_attach_ne
      refine (Finset.inf'_le _ hi₀).trans ?_
      rcases hz_prop i₀ with hzU | ⟨hz_fr, hpos_z⟩
      · rw [bregmanDivExt_eq_bregmanDiv hU hF hzU]
        exact (bregmanDiv_lt_liminf_of_hasBregmanSupAt hd hU hUconv hF hPos hsup_j hξ
          hzU).le.trans_eq (Filter.liminf_comp _ _ _).symm
      · exact (bregmanDivExt_le_liminf_of_hasBregmanSupAt hU hUconv hF hz_fr.1 hpos_z hsup_j
          hξ).trans_eq (Filter.liminf_comp _ _ _).symm
  let k_fin : ℕ := S_fin.card
  have hk_pos : 1 ≤ k_fin := S_fin.card_pos.mpr hSfin_ne
  let e_fin : S_fin ≃ Fin k_fin := S_fin.equivFin
  let E : Fin k_fin → Set (EuclideanSpace ℝ (Fin d)) := fun idx ↦
    {ξ ∈ U | (∀ j < idx, bregmanDivExt F U (z_lim (e_fin.symm idx)) ξ <
        bregmanDivExt F U (z_lim (e_fin.symm j)) ξ) ∧
      (∀ j, idx ≤ j → bregmanDivExt F U (z_lim (e_fin.symm idx)) ξ ≤
        bregmanDivExt F U (z_lim (e_fin.symm j)) ξ)}
  have hE_m : ∀ idx, MeasurableSet (E idx) := fun idx ↦ by
    have hdiff_cont : ∀ j : Fin k_fin, Continuous fun ξ ↦
        bregmanDivExt F U (z_lim (e_fin.symm idx)) ξ -
          bregmanDivExt F U (z_lim (e_fin.symm j)) ξ := fun j ↦ by
      have haff : ∀ ξ, bregmanDivExt F U (z_lim (e_fin.symm idx)) ξ -
          bregmanDivExt F U (z_lim (e_fin.symm j)) ξ =
          extendFrom U F (z_lim (e_fin.symm j)) - extendFrom U F (z_lim (e_fin.symm idx)) +
            ⟪extendFrom U (gradient F) (z_lim (e_fin.symm idx)), z_lim (e_fin.symm idx)⟫_ℝ -
            ⟪extendFrom U (gradient F) (z_lim (e_fin.symm j)), z_lim (e_fin.symm j)⟫_ℝ +
            ⟪extendFrom U (gradient F) (z_lim (e_fin.symm j)) -
              extendFrom U (gradient F) (z_lim (e_fin.symm idx)), ξ⟫_ℝ := fun ξ ↦ by
        simp only [bregmanDivExt_def, inner_sub_left, inner_sub_right]; ring
      simp_rw [haff]; fun_prop
    have heq : E idx = U ∩
        (⋂ (j : Fin k_fin) (_ : j < idx),
          {ξ | bregmanDivExt F U (z_lim (e_fin.symm idx)) ξ -
            bregmanDivExt F U (z_lim (e_fin.symm j)) ξ < 0}) ∩
        (⋂ (j : Fin k_fin) (_ : idx ≤ j),
          {ξ | bregmanDivExt F U (z_lim (e_fin.symm idx)) ξ -
            bregmanDivExt F U (z_lim (e_fin.symm j)) ξ ≤ 0}) := by
      ext ξ; simp only [E, Set.mem_inter_iff, Set.mem_iInter, mem_ofPred_eq, sub_neg, sub_nonpos]
      tauto
    rw [heq]
    exact (hU.measurableSet.inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      (isOpen_lt (hdiff_cont j) continuous_const).measurableSet)).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        (isClosed_le (hdiff_cont j) continuous_const).measurableSet)
  have hE_disj : Pairwise (Disjoint on E) := fun idx₁ idx₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro ξ h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_lt_of_ge (h1.2.2 idx₂ hlt.le) (h2.2.1 idx₁ hlt)
    · exact not_lt_of_ge (h2.2.2 idx₁ hgt.le) (h1.2.1 idx₂ hgt)
  have hE_union : (⋃ idx, E idx) = U := by
    have : Nonempty (Fin k_fin) := Fin.pos_iff_nonempty.mp hk_pos
    ext ξ; simp only [Set.mem_iUnion]
    refine ⟨fun ⟨_, hidx⟩ ↦ hidx.1, fun hξ ↦ ?_⟩
    let m_val := Finset.univ.inf' Finset.univ_nonempty
      fun j : Fin k_fin ↦ bregmanDivExt F U (z_lim (e_fin.symm j)) ξ
    let T := Finset.univ.filter fun j : Fin k_fin ↦
      bregmanDivExt F U (z_lim (e_fin.symm j)) ξ = m_val
    have hTne : T.Nonempty := by
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        fun j : Fin k_fin ↦ bregmanDivExt F U (z_lim (e_fin.symm j)) ξ
      exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀.symm⟩⟩
    let idx₀ := T.min' hTne
    have hidx₀_eq : bregmanDivExt F U (z_lim (e_fin.symm idx₀)) ξ = m_val :=
      (Finset.mem_filter.mp (T.min'_mem hTne)).2
    refine ⟨idx₀, hξ, fun j hj ↦ lt_of_le_of_ne (hidx₀_eq ▸ Finset.inf'_le _ (Finset.mem_univ j))
      fun hEq ↦ not_le_of_gt hj (T.min'_le j (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hidx₀_eq.symm.trans hEq).symm⟩)),
      fun j _ ↦ hidx₀_eq ▸ Finset.inf'_le _ (Finset.mem_univ j)⟩
  have hdivExt_nn : ∀ (idx : Fin k_fin) {ξ : EuclideanSpace ℝ (Fin d)}, ξ ∈ U →
      0 ≤ bregmanDivExt F U (z_lim (e_fin.symm idx)) ξ := fun idx {ξ} hξU ↦ by
    rcases hz_prop (e_fin.symm idx) with hzU | ⟨hz_fr, hpos_z⟩
    · rw [bregmanDivExt_eq_bregmanDiv hU hF hzU]
      exact bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd hξU hzU
    · exact (bregmanDivExt_pos_and_bound_of_hasPosDefHessianLimitAt hU hUconv hF hPos
        hz_fr hpos_z).1 ξ hξU |>.le
  have hfatou_sum : ∑ idx : Fin k_fin,
      ∫ ξ in E idx, bregmanDivExt F U (z_lim (e_fin.symm idx)) ξ ^ (r / 2) ∂P ≤ I_opt.toReal := by
    have hsum_lint : ∑ idx : Fin k_fin, ∫⁻ ξ in E idx,
        ENNReal.ofReal (bregmanDivExt F U (z_lim (e_fin.symm idx)) ξ ^ (r / 2)) ∂P ≤ I_opt := by
      have hU_lint : ∑ idx : Fin k_fin, ∫⁻ ξ in E idx,
          (S_fin.attach.inf' hS_attach_ne fun i ↦
            ENNReal.ofReal (bregmanDivExt F U (z_lim i) ξ)) ^ (r / 2) ∂P ≤ I_opt := by
        rw [← lintegral_biUnion_finset (hE_disj.set_pairwise _) (fun idx _ ↦ hE_m idx),
          show (⋃ idx ∈ (Finset.univ : Finset (Fin k_fin)), E idx) = U by simp [hE_union]]
        exact ((setLIntegral_mono' hU.measurableSet hpt_liminf).trans
          ((lintegral_mono_set (Set.subset_univ U)).trans_eq (setLIntegral_univ _))).trans hfatou
      refine (Finset.sum_le_sum fun idx _ ↦ setLIntegral_mono' (hE_m idx) fun ξ hξ ↦ ?_).trans
        hU_lint
      rw [← ENNReal.ofReal_rpow_of_nonneg (hdivExt_nn idx hξ.1) (by positivity)]
      refine ENNReal.rpow_le_rpow (Finset.le_inf' hS_attach_ne _ fun i _ ↦ ?_) (by positivity)
      rw [← e_fin.symm_apply_apply i]
      rcases lt_or_ge (e_fin i) idx with hlt | hge
      · exact ENNReal.ofReal_le_ofReal (hξ.2.1 (e_fin i) hlt).le
      · exact ENNReal.ofReal_le_ofReal (hξ.2.2 (e_fin i) hge)
    have hterm_eq : ∀ idx : Fin k_fin, ENNReal.ofReal
        (∫ ξ in E idx, bregmanDivExt F U (z_lim (e_fin.symm idx)) ξ ^ (r / 2) ∂P) =
        ∫⁻ ξ in E idx,
          ENNReal.ofReal (bregmanDivExt F U (z_lim (e_fin.symm idx)) ξ ^ (r / 2)) ∂P := fun idx ↦
      ofReal_integral_eq_lintegral_ofReal
        ((integrable_bregmanDivExt_moments hU hUconv hF hPos P hP hr hmom
          (hz_prop (e_fin.symm idx))).1.integrableOn (s := E idx))
        ((ae_restrict_mem (hE_m idx)).mono fun _ hξ ↦ Real.rpow_nonneg (hdivExt_nn idx hξ.1) _)
    have hof_le : ENNReal.ofReal (∑ idx : Fin k_fin,
        ∫ ξ in E idx, bregmanDivExt F U (z_lim (e_fin.symm idx)) ξ ^ (r / 2) ∂P) ≤ I_opt := by
      rw [ENNReal.ofReal_sum_of_nonneg fun idx _ ↦ setIntegral_nonneg (hE_m idx)
        fun _ hξ ↦ Real.rpow_nonneg (hdivExt_nn idx hξ.1) _]
      simpa only [hterm_eq] using hsum_lint
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      (hof_le.trans_eq (ENNReal.ofReal_toReal hI_fin.ne).symm)
  have hw_ex : ∀ idx : Fin k_fin, ∃ w ∈ U,
      ∫ ξ in E idx, bregmanDiv F ξ w ^ (r / 2) ∂P ≤
        ∫ ξ in E idx, bregmanDivExt F U (z_lim (e_fin.symm idx)) ξ ^ (r / 2) ∂P := fun idx ↦ by
    rcases hz_prop (e_fin.symm idx) with hzU | ⟨hz_fr, hpos_z⟩
    · exact ⟨z_lim (e_fin.symm idx), hzU, le_of_eq (setIntegral_congr_fun (hE_m idx) fun ξ _ ↦
        congrArg (· ^ (r / 2)) (bregmanDivExt_eq_bregmanDiv hU hF hzU ξ).symm)⟩
    · by_cases hPE : 0 < P (E idx)
      · obtain ⟨w, hwU, hlt⟩ := boundary_perturbation_lt_of_hasPosDefHessianLimitAt hU hUconv hF
          hPos P hr hmom hz_fr hpos_z (show E idx ⊆ U from fun _ hξ ↦ hξ.1) hPE
        exact ⟨w, hwU, hlt.le⟩
      · exact ⟨y₀, hy₀U, by simp [Measure.restrict_eq_zero.mpr
          (nonpos_iff_eq_zero.mp (not_lt.mp hPE))]⟩
  choose w hwU hw_le using hw_ex
  have hk_le_n : k_fin ≤ n :=
    (Finset.card_le_card (Finset.subset_univ S_fin)).trans_eq (Fintype.card_fin n)
  let x_star : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦
    if hi : (i : ℕ) < k_fin then w ⟨i, hi⟩ else y₀
  have hx_star_U : ∀ i, x_star i ∈ U := fun i ↦ by
    dsimp only [x_star]; split_ifs with hi <;> [exact hwU ⟨i, hi⟩; exact hy₀U]
  have hstar_le : realBregmanTupleDistortion F P r x_star ≤ I_opt.toReal := by
    have hf_int := integrable_tuple_inf'_bregmanDiv_rpow hU hUconv hF hPos P hP hr0 hmom
      hne_fin hx_star_U
    have hw_int : ∀ idx, Integrable (fun ξ ↦ bregmanDiv F ξ (w idx) ^ (r / 2)) P := fun idx ↦
      (integrable_bregmanDiv_rpow hU hFd P hP hr0 (w idx) hmom).congr
        ((ae_iff.mpr hP).mono fun ξ hξ ↦ by
          dsimp only
          rw [abs_of_nonneg (bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd hξ (hwU idx))])
    have hU_eq : U = ⋃ idx ∈ (Finset.univ : Finset (Fin k_fin)), E idx := by
      simp only [Finset.mem_univ, Set.iUnion_true, hE_union]
    refine (?_ : realBregmanTupleDistortion F P r x_star ≤
      ∑ idx : Fin k_fin, ∫ ξ in E idx, bregmanDiv F ξ (w idx) ^ (r / 2) ∂P).trans
      ((Finset.sum_le_sum fun idx _ ↦ hw_le idx).trans hfatou_sum)
    rw [realBregmanTupleDistortion_eq_integral hU hUconv hF hPos P hP hr0 hmom hn hx_star_U,
      ← setIntegral_eq_integral_of_ae_compl_eq_zero ((ae_iff.mpr hP).mono fun _ h ↦ absurd h)]
    conv_lhs => rw [hU_eq]
    rw [integral_biUnion_finset Finset.univ (fun idx _ ↦ hE_m idx) (hE_disj.set_pairwise _)
      (fun _ _ ↦ hf_int.integrableOn)]
    refine Finset.sum_le_sum fun idx _ ↦ setIntegral_mono_on hf_int.integrableOn
      (hw_int idx).integrableOn (hE_m idx) fun ξ hξ ↦ ?_
    let i_idx : Fin n := ⟨idx.1, idx.2.trans_le hk_le_n⟩
    have hx_eq : x_star i_idx = w idx := by
      dsimp only [x_star, i_idx]; split_ifs with hi <;> [rfl; exact absurd idx.2 hi]
    refine Real.rpow_le_rpow (Finset.le_inf' hne_fin _ fun j _ ↦
      bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd hξ.1 (hx_star_U j))
      (hx_eq ▸ Finset.inf'_le (fun j ↦ bregmanDiv F ξ (x_star j)) (Finset.mem_univ i_idx))
      (by positivity)
  refine ⟨x_star, hx_star_U, fun y hyU ↦ hstar_le.trans ?_⟩
  have hy_fin : bregmanTupleDistortion F P r y < ⊤ :=
    bregmanTupleDistortion_def F P r y ▸ bregmanQuantDistortion_lt_top_rpow hU hUconv hF hPos P hP
      hr0 hmom (Finset.univ_nonempty.image y) (by simp [Set.range_subset_iff, hyU])
  rw [realBregmanTupleDistortion_def]; refine ENNReal.toReal_mono hy_fin.ne ?_
  dsimp only [I_opt]; rw [← iInf_bregmanTupleDistortion_eq_bregmanOptQuantDistortion F P U r hn]
  exact iInf₂_le y hyU

private lemma support_inter_subset_range_of_cell_null_r_gt_two
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 0 < r) (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hxU : ∀ i, x i ∈ U)
    (hopt : ∀ y : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ U) →
      realBregmanTupleDistortion F P r x ≤ realBregmanTupleDistortion F P r y)
    {i : Fin n} (hCi_zero : P (bregmanVoronoiCell F U x i) = 0) :
    P.support ∩ U ⊆ Set.range x := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hstrict := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
  have hFd := hF.differentiableOn two_ne_zero
  by_contra hsub
  obtain ⟨z₀, hz₀_mem, hz₀_not⟩ := Set.not_subset.mp hsub
  let Γ := Finset.univ.image x
  have hΓne : Γ.Nonempty := Finset.univ_nonempty.image x
  have hΓU : (Γ : Set _) ⊆ U := by simp [Γ, Set.range_subset_iff, hxU]
  have hz₀_not_Γ : z₀ ∉ Γ := fun hmem ↦ by
    rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩; exact hz₀_not ⟨k, rfl⟩
  have hlt := realBregmanQuantDistortion_insert_lt_of_mem_support_rpow hU hUconv hF hPos hP hr
    hmom hΓne hΓU hz₀_mem.1 hz₀_mem.2 hz₀_not_Γ
  let x' := Function.update x i z₀
  have hx'U : ∀ l, x' l ∈ U := fun l ↦ by by_cases h : l = i <;> simp [x', h, hz₀_mem.2, hxU]
  let Γ' := Finset.univ.image x'
  have hΓ'ne : Γ'.Nonempty := Finset.univ_nonempty.image x'
  have hΓ'U : (Γ' : Set _) ⊆ U := by simp [Γ', Set.range_subset_iff, hx'U]
  have hΓ''U : ((insert z₀ Γ : Finset _) : Set _) ⊆ U := by
    simpa [Set.insert_subset_iff, hz₀_mem.2] using hΓU
  have hle_ins :
      realBregmanTupleDistortion F P r x' ≤ realBregmanQuantDistortion F P r (insert z₀ Γ) := by
    rw [realBregmanTupleDistortion_def, bregmanTupleDistortion_def,
      ← realBregmanQuantDistortion_def,
      realBregmanQuantDistortion_eq_integral_rpow hU hUconv hF hPos P hP hr hmom hΓ'ne hΓ'U,
      realBregmanQuantDistortion_eq_integral_rpow hU hUconv hF hPos P hP hr hmom
        (Finset.insert_nonempty z₀ Γ) hΓ''U]
    refine integral_mono_ae
      (integrable_finset_inf'_bregmanDiv_rpow hU hUconv hF hPos P hP hr hmom hΓ'ne hΓ'U)
      (integrable_finset_inf'_bregmanDiv_rpow hU hUconv hF hPos P hP hr hmom
        (Finset.insert_nonempty z₀ Γ) hΓ''U) ?_
    have hae_nCi : ∀ᵐ ξ ∂P, ξ ∉ bregmanVoronoiCell F U x i := by
      rw [ae_iff]; simp only [not_not]; exact hCi_zero
    filter_upwards [ae_iff.mpr hP, hae_nCi] with ξ hξU hξnCi
    rw [← iUnion_bregmanVoronoiCell_eq F U hn x, Set.mem_iUnion] at hξU
    rcases hξU with ⟨j, hξCj⟩
    have hji : j ≠ i := fun h ↦ hξnCi (h ▸ hξCj)
    have hW := (mem_bregmanVoronoiClosed_iff.mp (bregmanVoronoiCell_subset_closed F U x j hξCj)).2
    refine Real.rpow_le_rpow (Finset.le_inf' hΓ'ne _ fun a ha ↦
      bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd (bregmanVoronoiClosed_subset F U x j
        (bregmanVoronoiCell_subset_closed F U x j hξCj)) (hΓ'U ha)) ?_ (by positivity)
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

/-- If `(n : ℕ∞) ≤ (P.support ∩ U).encard`, any `r > 2` optimal `n`-tuple `x` over `U` has
pairwise distinct components and strictly positive open Voronoi cell masses. -/
theorem injective_and_pos_interior_of_optimal_bregmanQuantizer_r_gt_two
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 2 < r) (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hxU : ∀ i, x i ∈ U)
    (hopt : ∀ y : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ U) →
      realBregmanTupleDistortion F P r x ≤ realBregmanTupleDistortion F P r y)
    (hsupp : (n : ℕ∞) ≤ (P.support ∩ U).encard) :
    Function.Injective x ∧ ∀ i, 0 < P (interior (bregmanVoronoiCell F U x i)) := by
  classical
  have hr0 : 0 < r := by linarith
  have hstrict := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
  have hFd := hF.differentiableOn two_ne_zero
  obtain ⟨f, hfsupp, hfinj⟩ := (Set.le_encard_iff_exists_fin_injective (P.support ∩ U) n).mp hsupp
  have hinj : Function.Injective x := by
    by_contra hnot_inj
    obtain ⟨a, b, hEq, hab⟩ := Function.not_injective_iff.mp hnot_inj
    have hex_null : ∃ i : Fin n, P (bregmanVoronoiCell F U x i) = 0 := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨b, by rw [bregmanVoronoiCell_eq_empty_of_eq_lt F U x hlt hEq, measure_empty]⟩
      · exact ⟨a, by rw [bregmanVoronoiCell_eq_empty_of_eq_lt F U x hgt hEq.symm, measure_empty]⟩
    obtain ⟨i₀, hCi₀⟩ := hex_null
    have hsub_range := support_inter_subset_range_of_cell_null_r_gt_two hU hUconv hF hPos hP hr0
      hmom hn hxU hopt hCi₀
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
  have hfr_zero : P (frontier (bregmanVoronoiCell F U x i)) = 0 :=
    measure_mono_null (Set.subset_iUnion (fun j ↦ frontier (bregmanVoronoiCell F U x j)) i)
      (measure_iUnion_frontier_bregmanVoronoiCell_eq_zero_r_gt_two hU hUconv hF hPos hP hr hmom
        hn hxU hopt)
  have hCi_zero : P (bregmanVoronoiCell F U x i) = 0 :=
    measure_mono_null (fun ξ hξ ↦ by
      by_cases h : ξ ∈ interior (bregmanVoronoiCell F U x i)
      · exact Or.inl h
      · exact Or.inr ⟨subset_closure hξ, h⟩) (measure_union_null hint_zero hfr_zero)
  have hsub_range := support_inter_subset_range_of_cell_null_r_gt_two hU hUconv hF hPos hP hr0
    hmom hn hxU hopt hCi_zero
  let g : Fin n → Fin n := fun k ↦ Classical.choose (hsub_range (hfsupp k))
  have hg_spec : ∀ k, x (g k) = f k := fun k ↦ Classical.choose_spec (hsub_range (hfsupp k))
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨fun k₁ k₂ hEq ↦ hfinj (by rw [← hg_spec k₁, ← hg_spec k₂, hEq]), rfl⟩
  obtain ⟨k, hk⟩ := hbij.2 i
  have hxi_supp : x i ∈ P.support ∩ U := by rw [← hk, hg_spec k]; exact hfsupp k
  have hopen_isOpen : IsOpen (bregmanVoronoiOpen F U x i) := by
    rw [← interior_bregmanVoronoiClosed_eq hstrict hU hFd hxU i]; exact isOpen_interior
  have hopen_sub : bregmanVoronoiOpen F U x i ⊆ interior (bregmanVoronoiCell F U x i) :=
    interior_maximal (bregmanVoronoiOpen_subset_cell_of_ne_lt F U x fun j hji hEq ↦
      hji.ne (hinj hEq)) hopen_isOpen
  have hxi_open : x i ∈ bregmanVoronoiOpen F U x i := by
    rw [mem_bregmanVoronoiOpen_iff]
    refine ⟨hxU i, fun j hne ↦ ?_⟩
    rw [bregmanDiv_self]
    exact bregmanDiv_pos_of_strictConvexOn hstrict hU hFd (hxU i) (hxU j) hne.symm
  exact ((Measure.mem_support_iff_forall (x i)).mp hxi_supp.1 _
    (hopen_isOpen.mem_nhds hxi_open)).trans_le (measure_mono hopen_sub) |>.ne' hint_zero

/-- **Existence of optimal `n`-quantizers for `r > 2`** (`thm:Existence-r-bis(a)`): under finite
`(r / 2)`-th moment of `max |F ξ| ‖ξ‖`, positive-definite `C²` Hessian on open convex `U`,
condition `(i) ∨ (ii)` at every `xbar ∈ frontier U`, and condition `(ii)` at `∞` when `U` is
unbounded, for every `n ≥ 1` there exists an optimal `n`-tuple `x ∈ U^n`, which has pairwise
distinct components and positive open Voronoi cell masses whenever
`(n : ℕ∞) ≤ (P.support ∩ U).encard`. -/
theorem exists_optimal_bregmanQuantizer_r_gt_two
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUne : U.Nonempty) (hU : IsOpen U)
    (hUconv : Convex ℝ U) {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (hBdry : ∀ xbar ∈ frontier U,
      HasPosDefHessianLimitAt F U xbar ∨ HasBregmanSupAt F U (𝓝[U] xbar))
    (hInfty : ¬ Bornology.IsBounded U → HasBregmanSupAt F U (Filter.cocompact _ ⊓ 𝓟 U))
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 2 < r) (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ x : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, x i ∈ U) ∧
      (∀ y : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ U) →
        realBregmanTupleDistortion F P r x ≤ realBregmanTupleDistortion F P r y) ∧
      ((n : ℕ∞) ≤ (P.support ∩ U).encard →
        Function.Injective x ∧ ∀ i, 0 < P (interior (bregmanVoronoiCell F U x i))) := by
  obtain ⟨x, hxU, hopt⟩ := exists_optimal_bregmanQuantizer_r_gt_two_min hUne hU hUconv hF hPos
    hBdry hInfty hP hr hmom hn
  exact ⟨x, hxU, hopt, injective_and_pos_interior_of_optimal_bregmanQuantizer_r_gt_two hU hUconv
    hF hPos hP hr hmom hn hxU hopt⟩

/-- **Shrinking-domain remark** (`Zador_Article.tex:609`): if `V ⊆ U` is a nonempty open convex
subset with `P Vᶜ = 0` on which `F` satisfies the boundary/infinity hypotheses of
`thm:Existence-r-bis`, there exists a `V^n`-valued optimal `n`-quantizer over `V`. -/
theorem exists_optimal_bregmanQuantizer_r_gt_two_on_subset
    {U V : Set (EuclideanSpace ℝ (Fin d))} (hVne : V.Nonempty) (hV : IsOpen V)
    (hVconv : Convex ℝ V) (hVU : V ⊆ U) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiffOn ℝ 2 F U) (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (hBdry : ∀ xbar ∈ frontier V,
      HasPosDefHessianLimitAt F V xbar ∨ HasBregmanSupAt F V (𝓝[V] xbar))
    (hInfty : ¬ Bornology.IsBounded V → HasBregmanSupAt F V (Filter.cocompact _ ⊓ 𝓟 V))
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] (hPV : P Vᶜ = 0)
    {r : ℝ} (hr : 2 < r) (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ x : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, x i ∈ V) ∧ (∀ i, x i ∈ U) ∧
      (∀ y : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ V) →
        realBregmanTupleDistortion F P r x ≤ realBregmanTupleDistortion F P r y) ∧
      ((n : ℕ∞) ≤ (P.support ∩ V).encard →
        Function.Injective x ∧ ∀ i, 0 < P (interior (bregmanVoronoiCell F V x i))) := by
  obtain ⟨x, hxV, hopt, hsupp⟩ := exists_optimal_bregmanQuantizer_r_gt_two hVne hV hVconv
    (hF.mono hVU) (fun y hy ↦ hPos y (hVU hy)) hBdry hInfty hPV hr hmom hn
  exact ⟨x, hxV, fun i ↦ hVU (hxV i), hopt, hsupp⟩

end ExistenceAndSupport

/-! ### 3. Monotonicity, Strict Decrease, and Convergence to Zero (`thm:Existence-r-bis(c)`) -/

section MonotonicityAndConvergence

variable {d : ℕ}

/-- Optimal `r`-th power Bregman quantization distortion (`r > 0`) is antitone in `n ≥ 1`. -/
theorem antitoneOn_realBregmanOptQuantDistortion_r_gt_two
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUne : U.Nonempty) (hU : IsOpen U)
    (hUconv : Convex ℝ U) {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 0 < r) (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    realBregmanOptQuantDistortion F P U r m ≤ realBregmanOptQuantDistortion F P U r n := by
  obtain ⟨a₀, ha₀U⟩ := hUne
  have hstrict := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
  have hsub : (({a₀} : Finset _) : Set _) ⊆ U := by simpa using ha₀U
  have hfin_n : bregmanOptQuantDistortion F P U r n < ⊤ :=
    (bregmanOptQuantDistortion_le_of_subset F P U r hsub (Finset.singleton_nonempty a₀)
      (by simpa using hn)).trans_lt
      (bregmanQuantDistortion_singleton_lt_top hstrict.convexOn hU
        (hF.differentiableOn two_ne_zero) P hP hr ha₀U hmom)
  rw [realBregmanOptQuantDistortion_def, realBregmanOptQuantDistortion_def]
  exact ENNReal.toReal_mono hfin_n.ne (bregmanOptQuantDistortion_antitone_card F P U r hnm)

/-- **Strict decrease** (`thm:Existence-r-bis(c)`): under the hypotheses of
`exists_optimal_bregmanQuantizer_r_gt_two`, whenever `0 < realBregmanOptQuantDistortion F P U r n`
(`1 ≤ n`), passing from `n` to `n + 1` strictly decreases `realBregmanOptQuantDistortion`. -/
theorem strictAntiOn_realBregmanOptQuantDistortion_r_gt_two
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUne : U.Nonempty) (hU : IsOpen U)
    (hUconv : Convex ℝ U) {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (hBdry : ∀ xbar ∈ frontier U,
      HasPosDefHessianLimitAt F U xbar ∨ HasBregmanSupAt F U (𝓝[U] xbar))
    (hInfty : ¬ Bornology.IsBounded U → HasBregmanSupAt F U (Filter.cocompact _ ⊓ 𝓟 U))
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 2 < r) (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) (hpos : 0 < realBregmanOptQuantDistortion F P U r n) :
    realBregmanOptQuantDistortion F P U r (n + 1) <
      realBregmanOptQuantDistortion F P U r n := by
  have hr0 : 0 < r := by linarith
  have hstrict := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
  have hFd := hF.differentiableOn two_ne_zero
  obtain ⟨x, hxU, hopt, _⟩ := exists_optimal_bregmanQuantizer_r_gt_two hUne hU hUconv hF hPos
    hBdry hInfty hP hr hmom hn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let Γ := Finset.univ.image x
  have hΓne : Γ.Nonempty := Finset.univ_nonempty.image x
  have hΓU : (Γ : Set _) ⊆ U := by simp [Γ, Set.range_subset_iff, hxU]
  have hfin_x : bregmanTupleDistortion F P r x < ⊤ := by
    rw [bregmanTupleDistortion_def]
    exact bregmanQuantDistortion_lt_top_rpow hU hUconv hF hPos P hP hr0 hmom hΓne hΓU
  have hopt_eq : realBregmanTupleDistortion F P r x =
      realBregmanOptQuantDistortion F P U r n := by
    have hbot : bregmanOptQuantDistortion F P U r n = bregmanTupleDistortion F P r x := by
      rw [← iInf_bregmanTupleDistortion_eq_bregmanOptQuantDistortion F P U r hn]
      refine le_antisymm (iInf₂_le x hxU) (le_iInf fun y ↦ le_iInf fun hyU ↦ ?_)
      have hfin_y : bregmanTupleDistortion F P r y < ⊤ := by
        rw [bregmanTupleDistortion_def]
        exact bregmanQuantDistortion_lt_top_rpow hU hUconv hF hPos P hP hr0 hmom
          (Finset.univ_nonempty.image y) (by simp [Set.range_subset_iff, hyU])
      rw [← ENNReal.ofReal_toReal hfin_x.ne, ← ENNReal.ofReal_toReal hfin_y.ne]
      exact ENNReal.ofReal_le_ofReal (by simpa [realBregmanTupleDistortion_def] using hopt y hyU)
    rw [realBregmanTupleDistortion_def, realBregmanOptQuantDistortion_def, hbot]
  have hex_z₀ : ∃ z₀ ∈ P.support ∩ U, z₀ ∉ Γ := by
    by_contra hsub; push Not at hsub
    have hP_Γc : P (Γ : Set _)ᶜ = 0 :=
      measure_mono_null (fun ξ hξ ↦ by_contra fun h ↦ by
        simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at h
        exact hξ (hsub ξ ⟨h.1, h.2⟩))
        (measure_union_null (Measure.measure_compl_support (μ := P)) hP)
    have h0 : realBregmanTupleDistortion F P r x = 0 := by
      rw [realBregmanTupleDistortion_def, bregmanTupleDistortion_def,
        ← realBregmanQuantDistortion_def,
        realBregmanQuantDistortion_eq_integral_rpow hU hUconv hF hPos P hP hr0 hmom hΓne hΓU]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_iff.mpr hP_Γc] with ξ hξΓ
      have hval0 : (Γ.inf' hΓne fun a ↦ bregmanDiv F ξ a) = 0 :=
        le_antisymm ((Finset.inf'_le (fun a ↦ bregmanDiv F ξ a) hξΓ).trans_eq
          (bregmanDiv_self F ξ)) ((Finset.le_inf' hΓne _) fun a ha ↦
            bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd (hΓU hξΓ) (hΓU ha))
      simp [hval0, Real.zero_rpow (by positivity : r / 2 ≠ 0)]
    linarith [hopt_eq, hpos]
  obtain ⟨z₀, hz₀_mem, hz₀_not⟩ := hex_z₀
  have hlt := realBregmanQuantDistortion_insert_lt_of_mem_support_rpow hU hUconv hF hPos hP hr0
    hmom hΓne hΓU hz₀_mem.1 hz₀_mem.2 hz₀_not
  let Γ' := insert z₀ Γ
  have hΓ'U : (Γ' : Set _) ⊆ U := by simpa [Γ', Set.insert_subset_iff, hz₀_mem.2] using hΓU
  have hΓ'card : Γ'.card ≤ n + 1 := (Finset.card_insert_le z₀ Γ).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans_eq (by simp)) 1)
  have hle_n1 : realBregmanOptQuantDistortion F P U r (n + 1) ≤
      realBregmanQuantDistortion F P r Γ' := by
    rw [realBregmanOptQuantDistortion_def, realBregmanQuantDistortion_def]
    exact ENNReal.toReal_mono
      (bregmanQuantDistortion_lt_top_rpow hU hUconv hF hPos P hP hr0 hmom
        (Finset.insert_nonempty z₀ Γ) hΓ'U).ne
      (bregmanOptQuantDistortion_le_of_subset F P U r hΓ'U (Finset.insert_nonempty z₀ Γ) hΓ'card)
  rw [← hopt_eq, realBregmanTupleDistortion_def, bregmanTupleDistortion_def,
    ← realBregmanQuantDistortion_def]
  exact hle_n1.trans_lt hlt

/-- **Convergence to zero** (`thm:Existence-r-bis(c)`): for any `r > 0`, optimal Bregman
quantization distortion `realBregmanOptQuantDistortion F P U r n` converges to `0` as `n → ∞`. -/
theorem tendsto_realBregmanOptQuantDistortion_r_gt_two_zero
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUne : U.Nonempty) (hU : IsOpen U)
    (hUconv : Convex ℝ U) {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 0 < r) (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤) :
    Tendsto (fun n ↦ realBregmanOptQuantDistortion F P U r n) atTop (𝓝 0) := by
  have hstrict := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
  have hFd := hF.differentiableOn two_ne_zero
  have hGcont : ContinuousOn (gradient F) U := fun y hy ↦
    ((hF.contDiffAt (hU.mem_nhds hy)).gradient_right (m := 1) le_rfl).continuousAt
      |>.continuousWithinAt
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
  have hint_x₀ : Integrable (fun ξ ↦ bregmanDiv F ξ x₀ ^ (r / 2)) P :=
    (integrable_bregmanDiv_rpow hU hFd P hP hr x₀ hmom).congr
      ((ae_iff.mpr hP).mono fun ξ hξ ↦ by
        dsimp only
        rw [abs_of_nonneg (bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd hξ hx₀U)])
  have hKc_tend := hint_x₀.hasFiniteIntegral.tendsto_setIntegral_nhds_zero hP_tend
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, x₀ ∈ compactExhaustion U k₁ := by
    have h := hx₀U; rw [← iUnion_compactExhaustion_eq hU, Set.mem_iUnion] at h; exact h
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp (hKc_tend (Iio_mem_nhds (half_pos hε)))
  let k₀ := max k₁ k₂; let K := compactExhaustion U k₀
  have hK_comp := isCompact_compactExhaustion U k₀; have hK_U := compactExhaustion_subset U k₀
  have hx₀K : x₀ ∈ K := monotone_compactExhaustion U (le_max_left k₁ k₂) hk₁
  have hKc_lt : ∫ ξ in Kᶜ, bregmanDiv F ξ x₀ ^ (r / 2) ∂P < ε / 2 := hk₂ k₀ (le_max_right k₁ k₂)
  obtain ⟨m_pt, _, hm_max⟩ := hK_comp.exists_isMaxOn ⟨x₀, hx₀K⟩ (hGcont.mono hK_U).norm
  let M₀ := max ‖gradient F m_pt‖ 0
  have hM_le : ∀ a ∈ K, ‖gradient F a‖ ≤ M₀ := fun a ha ↦ (hm_max ha).trans (le_max_left _ _)
  let η : ℝ := (ε / 2) ^ (2 / r); have hη_pos : 0 < η := Real.rpow_pos_of_pos (half_pos hε) _
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous (hF.continuousOn.mono hK_U)) (η / 2)
    (half_pos hη_pos)
  let δ : ℝ := min δ₁ (η / (2 * (M₀ + 1)))
  obtain ⟨T, hTK, hTcover⟩ := hK_comp.elim_nhds_subcover (fun a ↦ Metric.ball a δ)
    (fun a _ ↦ Metric.ball_mem_nhds a (lt_min hδ₁ (div_pos hη_pos (by positivity))))
  let Γ : Finset (EuclideanSpace ℝ (Fin d)) := insert x₀ T
  have hΓne : Γ.Nonempty := Finset.insert_nonempty x₀ T
  have hΓU : (Γ : Set _) ⊆ U := fun a ha ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha
    · exact hx₀U
    · exact hK_U (hTK a ha)
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ξ ↦ (Γ.inf' hΓne fun a ↦ bregmanDiv F ξ a) ^ (r / 2)
  have hf_int := integrable_finset_inf'_bregmanDiv_rpow hU hUconv hF hPos P hP hr hmom hΓne hΓU
  have hf_K : ∀ ξ ∈ K, f ξ < ε / 2 := fun ξ hξK ↦ by
    obtain ⟨a, haT, hball⟩ := Set.mem_iUnion₂.mp (hTcover hξK)
    have hdist : dist ξ a < δ := by simpa [Metric.mem_ball] using hball
    have hF_diff : |F ξ - F a| < η / 2 := by
      simpa [Real.dist_eq] using hδ₁_prop ξ hξK a (hTK a haT) (hdist.trans_le (min_le_left _ _))
    have hnorm_diff : ‖ξ - a‖ < η / (2 * (M₀ + 1)) := by
      rw [← dist_eq_norm]; exact hdist.trans_le (min_le_right _ _)
    have hgrad_bd : |⟪gradient F a, ξ - a⟫_ℝ| ≤ M₀ * ‖ξ - a‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hM_le a (hTK a haT)) (norm_nonneg _))
    have hM_lt : M₀ * ‖ξ - a‖ < (M₀ + 1) * (η / (2 * (M₀ + 1))) :=
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hnorm_diff (by positivity))
    have heq : (M₀ + 1) * (η / (2 * (M₀ + 1))) = η / 2 := by
      field_simp [(by positivity : M₀ + 1 ≠ 0)]
    have hdiv_lt : bregmanDiv F ξ a < η := by
      rw [bregmanDiv_def]; linarith [le_abs_self (F ξ - F a), neg_le_abs ⟪gradient F a, ξ - a⟫_ℝ]
    have hinf_nn : 0 ≤ Γ.inf' hΓne fun b ↦ bregmanDiv F ξ b := Finset.le_inf' hΓne _ fun b hb ↦
      bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd (hK_U hξK) (hΓU hb)
    have hinf_lt : (Γ.inf' hΓne fun b ↦ bregmanDiv F ξ b) < η :=
      (Finset.inf'_le (fun b ↦ bregmanDiv F ξ b) (Finset.mem_insert_of_mem haT)).trans_lt hdiv_lt
    exact (Real.rpow_lt_rpow hinf_nn hinf_lt (by positivity)).trans_eq (by
      dsimp only [η]; rw [← Real.rpow_mul (half_pos hε).le,
        show (2 / r) * (r / 2) = 1 by field_simp [hr.ne'], Real.rpow_one])
  have hK_meas := hK_comp.isClosed.measurableSet
  have hdist_Γ : realBregmanQuantDistortion F P r Γ < ε := by
    rw [realBregmanQuantDistortion_eq_integral_rpow hU hUconv hF hPos P hP hr hmom hΓne hΓU]
    have hK_int : ∫ ξ in K, f ξ ∂P ≤ ε / 2 := by
      have hle := setIntegral_mono_on hf_int.integrableOn (integrable_const (ε / 2)).integrableOn
        hK_meas fun ξ hξK ↦ (hf_K ξ hξK).le
      rw [setIntegral_const, smul_eq_mul] at hle
      exact hle.trans ((mul_le_mul_of_nonneg_right measureReal_le_one (half_pos hε).le).trans_eq
        (one_mul _))
    have hKc_int : ∫ ξ in Kᶜ, f ξ ∂P ≤ ∫ ξ in Kᶜ, bregmanDiv F ξ x₀ ^ (r / 2) ∂P := by
      refine setIntegral_mono_ae hf_int.integrableOn hint_x₀.integrableOn ?_
      filter_upwards [ae_iff.mpr hP] with ξ hξU
      exact Real.rpow_le_rpow
        (Finset.le_inf' hΓne _ fun b hb ↦
          bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd hξU (hΓU hb))
        (Finset.inf'_le (fun a ↦ bregmanDiv F ξ a) (Finset.mem_insert_self x₀ T)) (by positivity)
    linarith [(integral_add_compl hK_meas hf_int).symm]
  refine ⟨max Γ.card 1, fun n hn ↦ ?_⟩
  have hopt_le : realBregmanOptQuantDistortion F P U r n ≤ realBregmanQuantDistortion F P r Γ := by
    rw [realBregmanOptQuantDistortion_def, realBregmanQuantDistortion_def]
    exact ENNReal.toReal_mono
      (bregmanQuantDistortion_lt_top_rpow hU hUconv hF hPos P hP hr hmom hΓne hΓU).ne
      (bregmanOptQuantDistortion_le_of_subset F P U r hΓU hΓne ((le_max_left _ _).trans hn))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (realBregmanOptQuantDistortion_nonneg F P U r n)]
  exact hopt_le.trans_lt hdist_Γ

end MonotonicityAndConvergence

end Papers.arxiv_2604_02354

end
