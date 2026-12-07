module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Flimmel, "Void probabilities for
   perturbed lattices under mixing", arXiv:2610.24650, https://arxiv.org/abs/2610.24650.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2610_24650.GeneralBound

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar


/-!
# Void Probabilities for Growing Observation Sets under Mixing

Formalizes Theorem 2, Corollary 1, and the
finite-range Remark 1 from Section 3 and Section 4 of Daniela Flimmel, *Void probabilities for
perturbed lattices under mixing* (`arXiv:2610.24650v1`):

- **Growing observation sets with nonempty interior**: `innerCubeThreshold`,
  `innerCubeThreshold_pos`, `growingSetVoidConst`, `growingSetVoidConst_pos`,
  `voidProb_smul_le_of_nonempty_interior_const`, and `voidProb_smul_le_of_nonempty_interior`.
- **Mixing rates for growing observation sets**: `voidProb_smul_le_of_exp_mixing`,
  `voidProb_smul_isBigO_of_poly_mixing`, and `voidProb_smul_isBigO_rpow_of_poly_mixing`.
- **Finite-range (`m`-dependent) perturbation fields**: `voidProb_smul_le_of_finite_range` and
  `voidProb_biUnion_latticeCube_le_of_finite_range`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `void_probabilities_v3__1_.tex` (`arXiv:2610.24650v1`):
  - Section 3 & Section 4: `innerCubeThreshold`, `growingSetVoidConst`,
    `voidProb_smul_le_of_nonempty_interior_const`, `voidProb_smul_le_of_nonempty_interior`.
  - Section 3 & Section 4: `voidProb_smul_le_of_exp_mixing`,
    `voidProb_smul_isBigO_of_poly_mixing`, `voidProb_smul_isBigO_rpow_of_poly_mixing`.
  - Section 3 (Remark 1): `voidProb_smul_le_of_finite_range`,
    `voidProb_biUnion_latticeCube_le_of_finite_range`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2610_24650

/-! ### 1. Growing Observation Sets with Nonempty Interior -/

section GrowingObservationSets

private lemma exists_closedCube_subset_of_nonempty_interior {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKi : (interior K).Nonempty) :
    ∃ x₀ : EuclideanSpace ℝ (Fin d), ∃ ρ : ℝ,
      0 < ρ ∧ {x | ∀ m, x₀ m - ρ ≤ x m ∧ x m ≤ x₀ m + ρ} ⊆ K := by
  obtain ⟨x₀, hx₀⟩ := hKi
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let ρ : ℝ := δ / (2 * Real.sqrt ((d : ℝ) + 1))
  have hρ : 0 < ρ := by positivity
  refine ⟨x₀, ρ, hρ, fun x hx ↦ interior_subset (hball (Metric.mem_ball.mpr ?_))⟩
  rw [dist_eq_norm]
  have hsq : ‖x - x₀‖ ^ 2 ≤ (d : ℝ) * ρ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ m : Fin d, ‖(x - x₀) m‖ ^ 2
        ≤ ∑ _m : Fin d, ρ ^ 2 := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hm := hx m
          have habs : |x m - x₀ m| ≤ ρ := abs_le.mpr ⟨by linarith, by linarith⟩
          simpa [Real.norm_eq_abs] using sq_le_sq' (by linarith [abs_nonneg (x m - x₀ m)]) habs
      _ = (d : ℝ) * ρ ^ 2 := by simp
  have hsq_lt : (d : ℝ) * ρ ^ 2 < δ ^ 2 := by
    have hsqrt_sq : (Real.sqrt ((d : ℝ) + 1)) ^ 2 = (d : ℝ) + 1 :=
      Real.sq_sqrt (by positivity)
    have hρ_sq : ρ ^ 2 = δ ^ 2 / (4 * ((d : ℝ) + 1)) := by
      dsimp only [ρ]
      rw [div_pow, mul_pow, hsqrt_sq]
      ring
    rw [hρ_sq]
    have hden_pos : (0 : ℝ) < 4 * ((d : ℝ) + 1) := by positivity
    have hd_le : (d : ℝ) ≤ (d : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    calc (d : ℝ) * (δ ^ 2 / (4 * ((d : ℝ) + 1)))
        ≤ ((d : ℝ) + 1) * (δ ^ 2 / (4 * ((d : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hd_le (by positivity)
      _ = δ ^ 2 / 4 := by
          have hne : (d : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]
      _ < δ ^ 2 := by linarith [sq_pos_of_pos hδ]
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le (hsq.trans_lt hsq_lt)

/-- Scale threshold `t₀ > 0` depending only on `K` above which `t • K` contains a unit lattice
cube. -/
def innerCubeThreshold (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) : ℝ := by
  classical
  exact if h : ∃ x₀ : EuclideanSpace ℝ (Fin d), ∃ ρ : ℝ,
      0 < ρ ∧ {x | ∀ m, x₀ m - ρ ≤ x m ∧ x m ≤ x₀ m + ρ} ⊆ K then
    (h.choose_spec.choose)⁻¹
  else 1

/-- Defining equation for `innerCubeThreshold`. -/
theorem innerCubeThreshold_def (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) :
    innerCubeThreshold d K = by
      classical
      exact if h : ∃ x₀ : EuclideanSpace ℝ (Fin d), ∃ ρ : ℝ,
          0 < ρ ∧ {x | ∀ m, x₀ m - ρ ≤ x m ∧ x m ≤ x₀ m + ρ} ⊆ K then
        (h.choose_spec.choose)⁻¹
      else 1 := (rfl)

/-- Positivity of `innerCubeThreshold d K` for every set `K`. -/
theorem innerCubeThreshold_pos (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) :
    0 < innerCubeThreshold d K := by
  classical
  rw [innerCubeThreshold_def]
  split_ifs with h
  · exact inv_pos.mpr h.choose_spec.choose_spec.1
  · exact zero_lt_one

/-- Positive constant depending only on `d`, `K`, and the marginal law `μ` of `p_0` in the
void-probability bound for growing observation sets `t • K`. -/
def growingSetVoidConst (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  cubeVoidConst d μ * ((innerCubeThreshold d K)⁻¹ / 2) ^ d

/-- Defining equation for `growingSetVoidConst`. -/
theorem growingSetVoidConst_def (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    growingSetVoidConst d K μ =
      cubeVoidConst d μ * ((innerCubeThreshold d K)⁻¹ / 2) ^ d := (rfl)

/-- Positivity of `growingSetVoidConst d K μ` for every `d`, `K`, and `μ`. -/
theorem growingSetVoidConst_pos (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    0 < growingSetVoidConst d K μ := by
  rw [growingSetVoidConst_def]
  have hc := cubeVoidConst_pos d μ
  have ht := innerCubeThreshold_pos d K
  positivity

private lemma smul_eq_vadd_smul_neg_vadd {d : ℕ} (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (K : Set (EuclideanSpace ℝ (Fin d))) :
    t • K = (t • x₀) +ᵥ (t • ((-x₀) +ᵥ K)) := by
  ext y
  simp only [Set.mem_smul_set, Set.mem_vadd_set, vadd_eq_add]
  refine ⟨fun ⟨k, hk, hky⟩ ↦ ⟨t • (-x₀ + k), ⟨-x₀ + k, ⟨k, hk, rfl⟩, rfl⟩, ?_⟩,
    fun ⟨z, ⟨w, ⟨k, hk, hwk⟩, hwz⟩, hzy⟩ ↦ ⟨k, hk, ?_⟩⟩
  · rw [← smul_add, add_neg_cancel_left, hky]
  · rw [← hzy, ← hwz, ← hwk, ← smul_add, add_neg_cancel_left]

private lemma measurableSet_smul_of_pos {d : ℕ} {t : ℝ} (ht : 0 < t)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    MeasurableSet (t • s) := by
  have heq : t • s = (fun y : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • y) ⁻¹' s := by
    ext y
    simp only [Set.mem_smul_set, Set.mem_preimage]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ by rwa [← hzy, inv_smul_smul₀ ht.ne'],
      fun hy ↦ ⟨t⁻¹ • y, hy, smul_inv_smul₀ ht.ne' y⟩⟩
  rw [heq]
  exact hs.preimage (continuous_const_smul t⁻¹).measurable

/-- Explicit-constant void-probability bound for growing observation sets with nonempty interior:
for any perturbed lattice `(p, U)` on `(Ω, P)` and bounded measurable set `K ⊆ ℝ^d` with nonempty
interior, `ℙ(Ξ(tK) = 0) ≤ exp(-growingSetVoidConst d K (P.map (p 0)) * t^d / r^d) +
|K| (t^d / r^d) α_{1, ∞}(r)` for all `t ≥ innerCubeThreshold d K` and `r ≥ 1`. -/
theorem voidProb_smul_le_of_nonempty_interior_const {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hΞ : IsPerturbedLattice d P p U)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKb : Bornology.IsBounded K) (hKm : MeasurableSet K) (hKi : (interior K).Nonempty)
    {t : ℝ} (ht : innerCubeThreshold d K ≤ t) {r : ℝ} (hr : 1 ≤ r) :
    voidProbField d P p U (t • K) ≤
      Real.exp (-growingSetVoidConst d K (P.map (p 0)) * t ^ d / r ^ d) +
        (volume K).toReal * (t ^ d / r ^ d) * fieldAlpha d P p 1 ⊤ r := by
  classical
  have hprob : IsProbabilityMeasure P := hΞ.isProbabilityMeasure
  have hex : ∃ x₀ : EuclideanSpace ℝ (Fin d), ∃ ρ : ℝ,
      0 < ρ ∧ {x | ∀ m, x₀ m - ρ ≤ x m ∧ x m ≤ x₀ m + ρ} ⊆ K :=
    exists_closedCube_subset_of_nonempty_interior hKi
  let x₀ : EuclideanSpace ℝ (Fin d) := hex.choose
  let ρ : ℝ := hex.choose_spec.choose
  have hρ : 0 < ρ := hex.choose_spec.choose_spec.1
  have hcube_sub : {x | ∀ m, x₀ m - ρ ≤ x m ∧ x m ≤ x₀ m + ρ} ⊆ K :=
    hex.choose_spec.choose_spec.2
  have hthresh : innerCubeThreshold d K = ρ⁻¹ := by
    rw [innerCubeThreshold_def]
    split_ifs
    rfl
  have hρ_eq : (innerCubeThreshold d K)⁻¹ = ρ := by
    rw [hthresh, inv_inv]
  have ht_inv : ρ⁻¹ ≤ t := hthresh ▸ ht
  have ht_pos : 0 < t := (inv_pos.mpr hρ).trans_le ht_inv
  have hρt_ge : 1 ≤ ρ * t := ((inv_le_iff_one_le_mul₀ hρ).mp ht_inv).trans_eq (mul_comm t ρ)
  let K' : Set (EuclideanSpace ℝ (Fin d)) := (-x₀) +ᵥ K
  have hKb' : Bornology.IsBounded K' := ProbabilityTheory.isBounded_vadd (-x₀) hKb
  have hKm' : MeasurableSet K' := hKm.const_vadd (-x₀)
  have hK'_sub : {z : EuclideanSpace ℝ (Fin d) | ∀ m, -ρ ≤ z m ∧ z m ≤ ρ} ⊆ K' := by
    intro z hz
    refine ⟨x₀ + z, hcube_sub fun m ↦ ?_, by simp⟩
    have hzm := hz m
    simp only [PiLp.add_apply]
    exact ⟨by linarith, by linarith⟩
  have htKm' : MeasurableSet (t • K') := measurableSet_smul_of_pos ht_pos hKm'
  have hvoid_eq : voidProbField d P p U (t • K) = voidProbField d P p U (t • K') := by
    rw [smul_eq_vadd_smul_neg_vadd t x₀ K]
    exact hΞ.voidProbField_vadd (t • x₀) htKm'
  let N : ℕ := Nat.floor (ρ * t)
  have hN_pos : 1 ≤ N := Nat.floor_pos.mpr hρt_ge
  have hN_real_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
  have hρt_le_N : ρ * t ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one (ρ * t)).le
  have hhalf_le_N : (ρ * t) / 2 ≤ (N : ℝ) := by linarith
  have hN_le_ρt : (N : ℝ) ≤ ρ * t := Nat.floor_le (by positivity)
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _m : Fin d ↦ Finset.Ico (0 : ℤ) (N : ℤ)
  have hbox_card : box.card = N ^ d := by
    rw [Fintype.card_piFinset]
    simp [Int.card_Ico, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbox_sub : ∀ k ∈ box, ProbabilityTheory.latticeCube d k ⊆ t • K' := by
    intro k hk y hy
    rw [Fintype.mem_piFinset] at hk
    rw [ProbabilityTheory.mem_latticeCube] at hy
    refine ⟨t⁻¹ • y, hK'_sub fun m ↦ ?_, smul_inv_smul₀ ht_pos.ne' y⟩
    have hkm := Finset.mem_Ico.mp (hk m)
    have hym := hy m
    have hk0 : (0 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast hkm.1
    have hkN : (k m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hkm.2
    have hy0 : 0 ≤ y m := hk0.trans hym.1
    have hyρt : y m ≤ ρ * t := hym.2.le.trans (hkN.trans hN_le_ρt)
    simp only [PiLp.smul_apply, smul_eq_mul]
    have ht_inv_nonneg : 0 ≤ t⁻¹ := inv_nonneg.mpr ht_pos.le
    refine ⟨by nlinarith, ?_⟩
    calc t⁻¹ * y m ≤ t⁻¹ * (ρ * t) := mul_le_mul_of_nonneg_left hyρt ht_inv_nonneg
      _ = ρ := by field_simp [ht_pos.ne']
  have hKb_smul : Bornology.IsBounded (t • K') := by
    obtain ⟨R_K, hR_K⟩ := hKb'.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d)))
      (r := t * max R_K 0)).subset ?_
    rintro y ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hz_norm : ‖z‖ ≤ max R_K 0 := by
      have hz0 := Metric.mem_closedBall.mp (hR_K hz)
      rw [dist_zero_right] at hz0
      exact hz0.trans (le_max_left R_K 0)
    exact mul_le_mul_of_nonneg_left hz_norm ht_pos.le
  obtain ⟨M, hM_sub⟩ := ProbabilityTheory.exists_subset_halfOpenCube_of_isBounded hKb_smul
  let I_t : Finset (Fin d → ℤ) :=
    (ProbabilityTheory.latticeIndexFinset d M).filter
      (fun k ↦ ProbabilityTheory.latticeCube d k ⊆ t • K')
  have hbox_sub_It : box ⊆ I_t := by
    intro k hk
    have hk_sub := hbox_sub k hk
    refine Finset.mem_filter.mpr ⟨ProbabilityTheory.mem_latticeIndexFinset.mpr fun m ↦ ?_, hk_sub⟩
    have hlp_mem : TauCeti.latticePoint k ∈ ProbabilityTheory.latticeCube d k := by
      rw [ProbabilityTheory.mem_latticeCube]
      intro i
      simp only [TauCeti.latticePoint_apply]
      exact ⟨le_rfl, lt_add_one _⟩
    have hlp_cube := ProbabilityTheory.mem_halfOpenCube.mp (hM_sub (hk_sub hlp_mem)) m
    simp only [TauCeti.latticePoint_apply] at hlp_cube
    exact ⟨by exact_mod_cast hlp_cube.1, by exact_mod_cast hlp_cube.2⟩
  let B_t : Set (EuclideanSpace ℝ (Fin d)) := ⋃ k ∈ I_t, ProbabilityTheory.latticeCube d k
  have hBt_sub : B_t ⊆ t • K' := by
    refine Set.iUnion₂_subset fun k hk ↦ ?_
    exact (Finset.mem_filter.mp hk).2
  have hvol_Bt_eq : (volume B_t).toReal = (I_t.card : ℝ) :=
    volume_biUnion_latticeCube d I_t
  have hvol_lower : (ρ / 2) ^ d * t ^ d ≤ (volume B_t).toReal := by
    have hcard_le : (box.card : ℝ) ≤ (I_t.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hbox_sub_It
    calc (ρ / 2) ^ d * t ^ d
        = ((ρ * t) / 2) ^ d := by ring
      _ ≤ (N : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hhalf_le_N d
      _ = (box.card : ℝ) := by rw [hbox_card, Nat.cast_pow]
      _ ≤ (I_t.card : ℝ) := hcard_le
      _ = (volume B_t).toReal := hvol_Bt_eq.symm
  have hvol_smul_K' : volume (t • K') = ENNReal.ofReal (t ^ d) * volume K := by
    rw [Measure.addHaar_smul_of_nonneg volume ht_pos.le K', finrank_euclideanSpace_fin]
    congr 1
    exact measure_vadd volume (-x₀) K
  have hvol_smul_ne_top : volume (t • K') ≠ ⊤ := by
    rw [hvol_smul_K']
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKb.measure_lt_top.ne
  have hvol_upper : (volume B_t).toReal ≤ t ^ d * (volume K).toReal := by
    have hle := ENNReal.toReal_mono hvol_smul_ne_top (measure_mono hBt_sub)
    rw [hvol_smul_K', ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht_pos.le d)] at hle
    exact hle
  have hvoid_le_Bt : voidProbField d P p U (t • K') ≤ voidProbField d P p U B_t :=
    voidProbField_antitone d P p U hBt_sub
  have hBt_bound := voidProb_biUnion_latticeCube_le_of_marginal hΞ I_t hr
  change voidProbField d P p U B_t ≤
    Real.exp (-cubeVoidConst d (P.map (p 0)) * (volume B_t).toReal / r ^ d) +
      ((volume B_t).toReal / r ^ d) * fieldAlpha d P p 1 ⊤ r at hBt_bound
  have hrd_pos : 0 < r ^ d := by positivity
  have hc0_pos : 0 < cubeVoidConst d (P.map (p 0)) := cubeVoidConst_pos d (P.map (p 0))
  have hexp_le : Real.exp (-cubeVoidConst d (P.map (p 0)) * (volume B_t).toReal / r ^ d) ≤
      Real.exp (-growingSetVoidConst d K (P.map (p 0)) * t ^ d / r ^ d) := by
    refine Real.exp_le_exp.mpr ?_
    have hconst_eq : growingSetVoidConst d K (P.map (p 0)) =
        cubeVoidConst d (P.map (p 0)) * (ρ / 2) ^ d := by
      rw [growingSetVoidConst_def, hρ_eq]
    rw [hconst_eq]
    have hmul : cubeVoidConst d (P.map (p 0)) * ((ρ / 2) ^ d * t ^ d) ≤
        cubeVoidConst d (P.map (p 0)) * (volume B_t).toReal :=
      mul_le_mul_of_nonneg_left hvol_lower hc0_pos.le
    have hdiv : cubeVoidConst d (P.map (p 0)) * ((ρ / 2) ^ d * t ^ d) / r ^ d ≤
        cubeVoidConst d (P.map (p 0)) * (volume B_t).toReal / r ^ d :=
      div_le_div_of_nonneg_right hmul hrd_pos.le
    have hneg := neg_le_neg hdiv
    have h1 : -(cubeVoidConst d (P.map (p 0)) * (volume B_t).toReal / r ^ d) =
        -cubeVoidConst d (P.map (p 0)) * (volume B_t).toReal / r ^ d := by ring
    have h2 : -(cubeVoidConst d (P.map (p 0)) * ((ρ / 2) ^ d * t ^ d) / r ^ d) =
        -(cubeVoidConst d (P.map (p 0)) * (ρ / 2) ^ d) * t ^ d / r ^ d := by ring
    rwa [h1, h2] at hneg
  have hmix_le : ((volume B_t).toReal / r ^ d) * fieldAlpha d P p 1 ⊤ r ≤
      (volume K).toReal * (t ^ d / r ^ d) * fieldAlpha d P p 1 ⊤ r := by
    have hdiv : (volume B_t).toReal / r ^ d ≤ (t ^ d * (volume K).toReal) / r ^ d :=
      div_le_div_of_nonneg_right hvol_upper hrd_pos.le
    have hmul := mul_le_mul_of_nonneg_right hdiv (fieldAlpha_nonneg d P p 1 ⊤ r)
    calc ((volume B_t).toReal / r ^ d) * fieldAlpha d P p 1 ⊤ r
        ≤ ((t ^ d * (volume K).toReal) / r ^ d) * fieldAlpha d P p 1 ⊤ r := hmul
      _ = (volume K).toReal * (t ^ d / r ^ d) * fieldAlpha d P p 1 ⊤ r := by ring
  linarith

/-- Void-probability bound for growing observation sets with nonempty interior: for any perturbed
lattice `(p, U)` on `(Ω, P)` and bounded measurable set `K ⊆ ℝ^d` with nonempty interior, there
exist `t₀ > 0` (depending only on `K`) and `cK > 0` (depending on `K`, `d`, and the marginal law
of `p_0`) such that `ℙ(Ξ(tK) = 0) ≤ exp(-cK t^d / r^d) + |K| (t^d / r^d) α_{1, ∞}(r)` for all
`t ≥ t₀` and `r ≥ 1`. -/
theorem voidProb_smul_le_of_nonempty_interior {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hΞ : IsPerturbedLattice d P p U)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKb : Bornology.IsBounded K) (hKm : MeasurableSet K) (hKi : (interior K).Nonempty) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ cK > 0, ∀ t : ℝ, t₀ ≤ t → ∀ r : ℝ, 1 ≤ r →
      voidProbField d P p U (t • K) ≤
        Real.exp (-cK * t ^ d / r ^ d) +
          (volume K).toReal * (t ^ d / r ^ d) * fieldAlpha d P p 1 ⊤ r :=
  ⟨innerCubeThreshold d K, innerCubeThreshold_pos d K,
    growingSetVoidConst d K (P.map (p 0)), growingSetVoidConst_pos d K (P.map (p 0)),
    fun _ ht _ hr ↦ voidProb_smul_le_of_nonempty_interior_const hΞ hKb hKm hKi ht hr⟩

end GrowingObservationSets

/-! ### 2. Mixing Rates and Finite-Range Bounds for Growing Observation Sets -/

section MixingRates

/-- Stretched-exponential void-probability decay for growing observation sets under exponential
`α`-mixing: if `α_{1, ∞}(r) ≤ C_α exp(-a r)` for all `r ≥ 1`, then
`ℙ(Ξ(tK) = 0) ≤ c₁ exp(-c₂ t^{d / (d + 1)})` for all sufficiently large `t`. -/
theorem voidProb_smul_le_of_exp_mixing {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hΞ : IsPerturbedLattice d P p U)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKb : Bornology.IsBounded K) (hKm : MeasurableSet K) (hKi : (interior K).Nonempty)
    {Cα a : ℝ} (hCα : 0 < Cα) (ha : 0 < a)
    (hmix : ∀ r : ℝ, 1 ≤ r → fieldAlpha d P p 1 ⊤ r ≤ Cα * Real.exp (-a * r)) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      voidProbField d P p U (t • K) ≤
        c₁ * Real.exp (-c₂ * t ^ ((d : ℝ) / ((d : ℝ) + 1))) := by
  obtain ⟨t₀', _, cK, hcK, hbound⟩ :=
    voidProb_smul_le_of_nonempty_interior hΞ hKb hKm hKi
  let t₀ : ℝ := max t₀' 1
  let c₂ : ℝ := min cK (a / 2)
  let c₁ : ℝ := 1 + 2 * Cα * (volume K).toReal / a
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := lt_min hcK (by positivity)
  have ht₀ : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_right t₀' 1)
  refine ⟨c₁, hc₁, c₂, hc₂, t₀, ht₀, fun t ht ↦ ?_⟩
  have ht_t₀' : t₀' ≤ t := (le_max_left t₀' 1).trans ht
  have ht_one : 1 ≤ t := (le_max_right t₀' 1).trans ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_one
  let q : ℝ := (d : ℝ) / ((d : ℝ) + 1)
  have hq_nonneg : 0 ≤ q := by positivity
  let r : ℝ := t ^ q
  have hr_one : 1 ≤ r := Real.one_le_rpow ht_one hq_nonneg
  have hr_nonneg : 0 ≤ r := zero_le_one.trans hr_one
  have hratio : t ^ d / r ^ d = r := by
    have hden_pos : (d : ℝ) + 1 ≠ 0 := by positivity
    have hexp_eq : (d : ℝ) - q * (d : ℝ) = q := by
      dsimp only [q]
      field_simp [hden_pos]
      ring
    rw [← Real.rpow_natCast t d, ← Real.rpow_natCast r d]
    dsimp only [r]
    rw [← Real.rpow_mul ht_pos.le, ← Real.rpow_sub ht_pos, hexp_eq]
  have hmain := hbound t ht_t₀' r hr_one
  have hexp1 : Real.exp (-cK * t ^ d / r ^ d) ≤ Real.exp (-c₂ * r) := by
    rw [show -cK * t ^ d / r ^ d = -cK * (t ^ d / r ^ d) by ring, hratio]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hr_nonneg)
  have hr_exp_le : r * Real.exp (-a * r) ≤ (2 / a) * Real.exp (-c₂ * r) := by
    have hlin : (a / 2) * r ≤ Real.exp ((a / 2) * r) := by
      linarith [Real.add_one_le_exp ((a / 2) * r)]
    have hmul : (a / 2) * r * Real.exp (-a * r) ≤ Real.exp ((a / 2) * r) * Real.exp (-a * r) :=
      mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
    rw [← Real.exp_add, show (a / 2) * r + -a * r = -(a / 2) * r by ring] at hmul
    have hexp2 : Real.exp (-(a / 2) * r) ≤ Real.exp (-c₂ * r) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hr_nonneg)
    have ha2_pos : 0 < a / 2 := by positivity
    have hdiv := (div_le_div_of_nonneg_right (hmul.trans hexp2) ha2_pos.le)
    calc r * Real.exp (-a * r)
        = (a / 2) * r * Real.exp (-a * r) / (a / 2) := by field_simp [ha.ne']
      _ ≤ Real.exp (-c₂ * r) / (a / 2) := hdiv
      _ = (2 / a) * Real.exp (-c₂ * r) := by ring
  have hterm2 : (volume K).toReal * (t ^ d / r ^ d) * fieldAlpha d P p 1 ⊤ r ≤
      (2 * Cα * (volume K).toReal / a) * Real.exp (-c₂ * r) := by
    rw [hratio]
    have hcoef : 0 ≤ (volume K).toReal * r := mul_nonneg ENNReal.toReal_nonneg hr_nonneg
    calc (volume K).toReal * r * fieldAlpha d P p 1 ⊤ r
        ≤ (volume K).toReal * r * (Cα * Real.exp (-a * r)) :=
          mul_le_mul_of_nonneg_left (hmix r hr_one) hcoef
      _ = Cα * (volume K).toReal * (r * Real.exp (-a * r)) := by ring
      _ ≤ Cα * (volume K).toReal * ((2 / a) * Real.exp (-c₂ * r)) :=
          mul_le_mul_of_nonneg_left hr_exp_le (mul_nonneg hCα.le ENNReal.toReal_nonneg)
      _ = (2 * Cα * (volume K).toReal / a) * Real.exp (-c₂ * r) := by ring
  calc voidProbField d P p U (t • K)
      ≤ Real.exp (-cK * t ^ d / r ^ d) +
          (volume K).toReal * (t ^ d / r ^ d) * fieldAlpha d P p 1 ⊤ r := hmain
    _ ≤ Real.exp (-c₂ * r) + (2 * Cα * (volume K).toReal / a) * Real.exp (-c₂ * r) :=
        add_le_add hexp1 hterm2
    _ = c₁ * Real.exp (-c₂ * r) := by dsimp only [c₁]; ring

private lemma voidProb_smul_eq_zero_of_dim_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : (Fin 0 → ℤ) → Ω → EuclideanSpace ℝ (Fin 0)}
    {U : Ω → EuclideanSpace ℝ (Fin 0)}
    {K : Set (EuclideanSpace ℝ (Fin 0))} (hKi : (interior K).Nonempty) (t : ℝ) :
    voidProbField 0 P p U (t • K) = 0 := by
  obtain ⟨x₀, hx₀⟩ := hKi
  have huniv : t • K = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun y ↦ ⟨x₀, interior_subset hx₀, ?_⟩
    exact Subsingleton.elim (t • x₀) y
  have hempty : {ω | perturbedLattice 0 p U ω (t • K) = 0} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, perturbedLattice_apply_eq_zero_iff, huniv, Set.mem_univ,
      not_true_eq_false, forall_const, Set.mem_empty_iff_false]
  rw [voidProbField_def, hempty, Measure.real_def, measure_empty, ENNReal.toReal_zero]

/-- Logarithmic-corrected polynomial void-probability rate for growing observation sets under
polynomial `α`-mixing: if `α_{1, ∞}(r) ≤ C_α r^{-p}` for all `r ≥ 1` with `p > 0`, then
`ℙ(Ξ(tK) = 0) = O(t^{-p} (log t)^{1 + p / d})` as `t → ∞`. -/
theorem voidProb_smul_isBigO_of_poly_mixing {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hΞ : IsPerturbedLattice d P p U)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKb : Bornology.IsBounded K) (hKm : MeasurableSet K) (hKi : (interior K).Nonempty)
    {Cα pExp : ℝ} (hCα : 0 < Cα) (hpExp : 0 < pExp)
    (hmix : ∀ r : ℝ, 1 ≤ r → fieldAlpha d P p 1 ⊤ r ≤ Cα * r ^ (-pExp)) :
    (fun t : ℝ ↦ voidProbField d P p U (t • K)) =O[Filter.atTop]
      (fun t : ℝ ↦ t ^ (-pExp) * (Real.log t) ^ (1 + pExp / (d : ℝ))) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _ht
    rw [voidProb_smul_eq_zero_of_dim_zero hKi t]
    simp
  · have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    obtain ⟨t₀, _, cK, hcK, hbound⟩ :=
      voidProb_smul_le_of_nonempty_interior hΞ hKb hKm hKi
    let A : ℝ := (pExp + 1) / cK
    have hA : 0 < A := div_pos (by linarith) hcK
    let C : ℝ := 1 + Cα * (volume K).toReal * A ^ (1 + pExp / (d : ℝ))
    refine Asymptotics.IsBigO.of_bound C ?_
    have hlog_pow : ∀ᶠ t : ℝ in Filter.atTop, A * Real.log t ≤ t ^ d := by
      have hlo := (isLittleO_log_rpow_atTop hd_real).const_mul_left A
      filter_upwards [hlo.bound zero_lt_one, eventually_ge_atTop (1 : ℝ),
        Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with t ht_bound ht1 hlog1
      have hnonneg1 : 0 ≤ A * Real.log t := mul_nonneg hA.le (zero_le_one.trans hlog1)
      have hnonneg2 : 0 ≤ t ^ (d : ℝ) := Real.rpow_nonneg (zero_le_one.trans ht1) _
      rw [Real.norm_of_nonneg hnonneg1, Real.norm_of_nonneg hnonneg2, one_mul,
        Real.rpow_natCast] at ht_bound
      exact ht_bound
    filter_upwards [eventually_ge_atTop t₀, eventually_ge_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ), hlog_pow]
      with t ht_t₀ ht1 hlog1 hx_le
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    let x : ℝ := A * Real.log t
    have hx_pos : 0 < x := mul_pos hA (lt_of_lt_of_le zero_lt_one hlog1)
    let q : ℝ := 1 / (d : ℝ)
    have hq_nonneg : 0 ≤ q := by positivity
    have hxq_pos : 0 < x ^ q := Real.rpow_pos_of_pos hx_pos q
    let r : ℝ := t / x ^ q
    have hr_one : 1 ≤ r := by
      rw [one_le_div hxq_pos]
      have hpow_le := Real.rpow_le_rpow hx_pos.le hx_le hq_nonneg
      have htd_eq : (t ^ d) ^ q = t := by
        rw [← Real.rpow_natCast t d, ← Real.rpow_mul ht_pos.le]
        dsimp only [q]
        rw [mul_one_div_cancel hd_real.ne', Real.rpow_one]
      exact hpow_le.trans_eq htd_eq
    have hrd_eq : r ^ d = t ^ d / x := by
      dsimp only [r]
      rw [div_pow]
      congr 1
      rw [← Real.rpow_natCast (x ^ q) d, ← Real.rpow_mul hx_pos.le]
      dsimp only [q]
      rw [one_div_mul_cancel hd_real.ne', Real.rpow_one]
    have htr_eq : t ^ d / r ^ d = x := by
      rw [hrd_eq]
      have htd_ne : t ^ d ≠ 0 := pow_ne_zero d ht_pos.ne'
      field_simp [htd_ne, hx_pos.ne']
    have hr_neg_p : r ^ (-pExp) = t ^ (-pExp) * x ^ (pExp / (d : ℝ)) := by
      dsimp only [r]
      rw [Real.div_rpow ht_pos.le hxq_pos.le (-pExp), div_eq_mul_inv,
        ← Real.rpow_neg hxq_pos.le, neg_neg, ← Real.rpow_mul hx_pos.le]
      dsimp only [q]
      rw [one_div_mul_eq_div]
    have hexp_term : Real.exp (-cK * t ^ d / r ^ d) ≤
        t ^ (-pExp) * (Real.log t) ^ (1 + pExp / (d : ℝ)) := by
      have hexp_arg : -cK * t ^ d / r ^ d = Real.log t * -(pExp + 1) := by
        rw [show -cK * t ^ d / r ^ d = -cK * (t ^ d / r ^ d) by ring, htr_eq]
        dsimp only [x, A]
        field_simp [hcK.ne']
      rw [hexp_arg, ← Real.rpow_def_of_pos ht_pos]
      have hrpow_le : t ^ (-(pExp + 1)) ≤ t ^ (-pExp) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
      have hlog_ge : 1 ≤ (Real.log t) ^ (1 + pExp / (d : ℝ)) :=
        Real.one_le_rpow hlog1 (by positivity)
      calc t ^ (-(pExp + 1))
          ≤ t ^ (-pExp) := hrpow_le
        _ = t ^ (-pExp) * 1 := (mul_one _).symm
        _ ≤ t ^ (-pExp) * (Real.log t) ^ (1 + pExp / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_ge (Real.rpow_nonneg ht_pos.le _)
    have hmix_term : (volume K).toReal * (t ^ d / r ^ d) * fieldAlpha d P p 1 ⊤ r ≤
        (Cα * (volume K).toReal * A ^ (1 + pExp / (d : ℝ))) *
          (t ^ (-pExp) * (Real.log t) ^ (1 + pExp / (d : ℝ))) := by
      rw [htr_eq]
      have hcoef : 0 ≤ (volume K).toReal * x := mul_nonneg ENNReal.toReal_nonneg hx_pos.le
      have hCα_vol : 0 ≤ Cα * (volume K).toReal := mul_nonneg hCα.le ENNReal.toReal_nonneg
      calc (volume K).toReal * x * fieldAlpha d P p 1 ⊤ r
          ≤ (volume K).toReal * x * (Cα * r ^ (-pExp)) :=
            mul_le_mul_of_nonneg_left (hmix r hr_one) hcoef
        _ = (Cα * (volume K).toReal) * (t ^ (-pExp) * (x ^ (1 : ℝ) * x ^ (pExp / (d : ℝ)))) := by
            rw [hr_neg_p, Real.rpow_one]
            ring
        _ = (Cα * (volume K).toReal) * (t ^ (-pExp) * x ^ (1 + pExp / (d : ℝ))) := by
            rw [← Real.rpow_add hx_pos]
        _ ≤ (Cα * (volume K).toReal) * (t ^ (-pExp) * (A ^ (1 + pExp / (d : ℝ)) *
              (Real.log t) ^ (1 + pExp / (d : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left ?_ hCα_vol
            dsimp only [x]
            rw [Real.mul_rpow hA.le (zero_le_one.trans hlog1)]
        _ = (Cα * (volume K).toReal * A ^ (1 + pExp / (d : ℝ))) *
              (t ^ (-pExp) * (Real.log t) ^ (1 + pExp / (d : ℝ))) := by
            ring
    have hvoid_le : voidProbField d P p U (t • K) ≤
        C * (t ^ (-pExp) * (Real.log t) ^ (1 + pExp / (d : ℝ))) := by
      have hmain := hbound t ht_t₀ r hr_one
      calc voidProbField d P p U (t • K)
          ≤ Real.exp (-cK * t ^ d / r ^ d) +
              (volume K).toReal * (t ^ d / r ^ d) * fieldAlpha d P p 1 ⊤ r := hmain
        _ ≤ t ^ (-pExp) * (Real.log t) ^ (1 + pExp / (d : ℝ)) +
              (Cα * (volume K).toReal * A ^ (1 + pExp / (d : ℝ))) *
                (t ^ (-pExp) * (Real.log t) ^ (1 + pExp / (d : ℝ))) :=
            add_le_add hexp_term hmix_term
        _ = C * (t ^ (-pExp) * (Real.log t) ^ (1 + pExp / (d : ℝ))) := by
            dsimp only [C]
            ring
    have hrhs_nonneg : 0 ≤ t ^ (-pExp) * (Real.log t) ^ (1 + pExp / (d : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.rpow_nonneg (zero_le_one.trans hlog1) _)
    rw [Real.norm_of_nonneg (voidProbField_nonneg d P p U (t • K)),
      Real.norm_of_nonneg hrhs_nonneg]
    exact hvoid_le

/-- Polynomial void-probability decay `ℙ(Ξ(tK) = 0) = O(t^{-η})` for every `η < p` under
polynomial `α`-mixing `α_{1, ∞}(r) ≤ C_α r^{-p}` (`p > 0`). -/
theorem voidProb_smul_isBigO_rpow_of_poly_mixing {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hΞ : IsPerturbedLattice d P p U)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKb : Bornology.IsBounded K) (hKm : MeasurableSet K) (hKi : (interior K).Nonempty)
    {Cα pExp : ℝ} (hCα : 0 < Cα) (hpExp : 0 < pExp)
    (hmix : ∀ r : ℝ, 1 ≤ r → fieldAlpha d P p 1 ⊤ r ≤ Cα * r ^ (-pExp))
    {η : ℝ} (hη : η < pExp) :
    (fun t : ℝ ↦ voidProbField d P p U (t • K)) =O[Filter.atTop] (fun t : ℝ ↦ t ^ (-η)) := by
  have h1 := voidProb_smul_isBigO_of_poly_mixing hΞ hKb hKm hKi hCα hpExp hmix
  have hlog : (fun t : ℝ ↦ (Real.log t) ^ (1 + pExp / (d : ℝ))) =o[Filter.atTop]
      (fun t : ℝ ↦ t ^ (pExp - η)) :=
    isLittleO_log_rpow_rpow_atTop (1 + pExp / (d : ℝ)) (sub_pos.mpr hη)
  have hmul : (fun t : ℝ ↦ t ^ (-pExp) * (Real.log t) ^ (1 + pExp / (d : ℝ))) =o[Filter.atTop]
      (fun t : ℝ ↦ t ^ (-pExp) * t ^ (pExp - η)) :=
    (isBigO_refl (fun t : ℝ ↦ t ^ (-pExp)) Filter.atTop).mul_isLittleO hlog
  have hpow : (fun t : ℝ ↦ t ^ (-pExp) * (Real.log t) ^ (1 + pExp / (d : ℝ))) =o[Filter.atTop]
      (fun t : ℝ ↦ t ^ (-η)) := by
    refine hmul.trans_eventuallyEq ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_add ht]
    ring_nf
  exact h1.trans hpow.isBigO

/-- Purely exponential void-probability decay `ℙ(Ξ(tK) = 0) ≤ exp(-cK t^d)` for growing
observation sets with nonempty interior under finite-range (`m`-dependent) perturbation fields. -/
theorem voidProb_smul_le_of_finite_range {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hΞ : IsPerturbedLattice d P p U)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKb : Bornology.IsBounded K) (hKm : MeasurableSet K) (hKi : (interior K).Nonempty)
    (hmix : ∃ m : ℝ, ∀ r : ℝ, m < r → fieldAlpha d P p 1 ⊤ r = 0) :
    ∃ cK > 0, ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      voidProbField d P p U (t • K) ≤ Real.exp (-cK * t ^ d) := by
  obtain ⟨m, hm⟩ := hmix
  obtain ⟨t₀, ht₀, cK', hcK', hbound⟩ :=
    voidProb_smul_le_of_nonempty_interior hΞ hKb hKm hKi
  let r₀ : ℝ := max 1 (m + 1)
  have hr₀_ge : 1 ≤ r₀ := le_max_left 1 (m + 1)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one hr₀_ge
  have hm_lt : m < r₀ := lt_of_lt_of_le (lt_add_one m) (le_max_right 1 (m + 1))
  have hα0 : fieldAlpha d P p 1 ⊤ r₀ = 0 := hm r₀ hm_lt
  let cK : ℝ := cK' / r₀ ^ d
  have hcK : 0 < cK := by positivity
  refine ⟨cK, hcK, t₀, ht₀, fun t ht ↦ ?_⟩
  have hmain := hbound t ht r₀ hr₀_ge
  rw [hα0, mul_zero, add_zero] at hmain
  have harg : -cK' * t ^ d / r₀ ^ d = -cK * t ^ d := by
    dsimp only [cK]
    ring
  rwa [harg] at hmain

/-- Purely exponential-in-volume void-probability decay `ℙ(Ξ(B) = 0) ≤ exp(-c |B|)` for finite
unions of lattice cubes under finite-range (`m`-dependent) perturbation fields. -/
theorem voidProb_biUnion_latticeCube_le_of_finite_range {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hΞ : IsPerturbedLattice d P p U)
    (hmix : ∃ m : ℝ, ∀ r : ℝ, m < r → fieldAlpha d P p 1 ⊤ r = 0) :
    ∃ c > 0, ∀ (I : Finset (Fin d → ℤ)), I.Nonempty →
      let B := ⋃ k ∈ I, ProbabilityTheory.latticeCube d k
      voidProbField d P p U B ≤ Real.exp (-c * (volume B).toReal) := by
  obtain ⟨m, hm⟩ := hmix
  obtain ⟨c', hc', hbound⟩ := voidProb_biUnion_latticeCube_le hΞ
  let r₀ : ℝ := max 1 (m + 1)
  have hr₀_ge : 1 ≤ r₀ := le_max_left 1 (m + 1)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one hr₀_ge
  have hm_lt : m < r₀ := lt_of_lt_of_le (lt_add_one m) (le_max_right 1 (m + 1))
  have hα0 : fieldAlpha d P p 1 ⊤ r₀ = 0 := hm r₀ hm_lt
  let c : ℝ := c' / r₀ ^ d
  have hc : 0 < c := by positivity
  refine ⟨c, hc, fun I hI ↦ ?_⟩
  dsimp only
  set B := ⋃ k ∈ I, ProbabilityTheory.latticeCube d k
  have hmain := hbound I hI r₀ hr₀_ge
  rw [hα0, mul_zero, add_zero] at hmain
  have harg : -c' * (volume B).toReal / r₀ ^ d = -c * (volume B).toReal := by
    dsimp only [c]
    ring
  rwa [harg] at hmain

end MixingRates

end Papers.arxiv_2610_24650
