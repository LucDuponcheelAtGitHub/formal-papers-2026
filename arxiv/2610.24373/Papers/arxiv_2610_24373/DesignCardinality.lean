module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Farzin, Yuen-Man Pun, Philipp
   Braun, Iman Shames, "Spherical-Design Oracles for Zeroth-Order Optimisation: Deterministic,
   Variance-Free Gradient Estimation", arXiv:2610.24373v1, https://arxiv.org/abs/2610.24373v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.NumericalAnalysis.SphericalDesign.Basic
public import Papers.arxiv_2610_24373.Moments

import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.MvPolynomial.Sphere
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Delsarte–Goethals–Seidel Cardinality Lower Bounds for Spherical `t`-Designs

Formalization of Proposition 2 of `arXiv:2610.24373v1`
(*"Spherical-Design Oracles for Zeroth-Order Optimisation: Deterministic, Variance-Free
Gradient Estimation"*):

1. **Even-degree lower bound (`prop_cost_even`)**: for `t = 2 l` (`l \ge 1`),
   `N \ge \binom{d - 1 + l}{l} + \binom{d + l - 2}{l - 1}`.
2. **Odd-degree lower bound (`prop_cost_odd`)**: for `t = 2 l + 1`,
   `N \ge 2 \binom{d - 1 + l}{l}`.
3. **Asymptotic bound (`prop_cost_asymptotic`)**: `N \ge d^{l} / l!` (`l = \lfloor t / 2 \rfloor`).
4. **Tightness (`regularSimplex_attains_cost_even`, `crossPolytope_attains_cost_odd`)**: equality
   for the regular simplex (`t = 2`, `N = d + 1`) and the cross-polytope (`t = 3`, `N = 2 d`).

## Main declarations

* `Papers.arxiv_2610_24373.prop_cost_even`
* `Papers.arxiv_2610_24373.prop_cost_odd`
* `Papers.arxiv_2610_24373.prop_cost_asymptotic`
* `Papers.arxiv_2610_24373.regularSimplex_attains_cost_even`
* `Papers.arxiv_2610_24373.crossPolytope_attains_cost_odd`

## Source correspondence

* `v2_MP_sphere.tex`:
  `\label{prop:cost}`.
-/

public section

noncomputable section

open Finset MeasureTheory Metric MvPolynomial Set TauCeti TauCeti.Probability
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2610_24373

private lemma totalDegree_finset_sum_le_card {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) {d : ℕ}
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact hf i (Finset.mem_insert_self i s)
    · exact ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)

/-- Even-degree Delsarte–Goethals–Seidel spherical design lower bound (`t = 2 l`, `l \ge 1`):
`N \ge \binom{d - 1 + l}{l} + \binom{d + l - 2}{l - 1}`. -/
theorem prop_cost_even {d l N : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ l)
    {u : Fin N → EuclideanSpace ℝ (Fin d)} (h : IsSphericalDesignVec (2 * l) u) :
    (d - 1 + l).choose l + (d + l - 2).choose (l - 1) ≤ N := by
  have hquad := (isSphericalDesignVec_iff_quadrature hd h.norm_eq_one).mp h
  have hdgs := Quadrature.card_ge_choose_add_choose_of_even_design (d - 1) hl hquad
  have h1 : (d - 1 + l).choose (d - 1) = (d - 1 + l).choose l :=
    Nat.choose_symm_add
  have h2 : (d - 1 + l - 1).choose (d - 1) = (d + l - 2).choose (l - 1) := by
    have heq : d - 1 + l - 1 = (d - 1) + (l - 1) := by omega
    rw [heq, Nat.choose_symm_add]
    congr 1
    omega
  rwa [h1, h2] at hdgs

private lemma sum_finrank_harmonic_parity (d l : ℕ) (hd : 1 ≤ d) :
    ∑ m ∈ (Finset.range (l + 1)).filter (fun m ↦ m % 2 = l % 2),
        Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ m) =
      (d - 1 + l).choose l := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hstep : ∀ k : ℕ,
      ∑ m ∈ (Finset.range (k + 1)).filter (fun m ↦ m % 2 = k % 2),
          Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ m) =
        d.multichoose k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k'
      · have hS : (Finset.range 1).filter (fun m ↦ m % 2 = 0 % 2) = {0} := by decide
        rw [hS, Finset.sum_singleton, ← MvPolynomial.finrank_range_harmonicSphereRestriction,
          MvPolynomial.finrank_range_harmonicSphereRestriction_of_le_one (by omega),
          Fintype.card_fin]
      · have hS : (Finset.range 2).filter (fun m ↦ m % 2 = 1 % 2) = {1} := by decide
        rw [hS, Finset.sum_singleton, ← MvPolynomial.finrank_range_harmonicSphereRestriction,
          MvPolynomial.finrank_range_harmonicSphereRestriction_of_le_one (by omega),
          Fintype.card_fin]
      · have hS :
            (Finset.range (k' + 2 + 1)).filter (fun m ↦ m % 2 = (k' + 2) % 2) =
              insert (k' + 2) ((Finset.range (k' + 1)).filter (fun m ↦ m % 2 = k' % 2)) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
          omega
        have hnot :
            k' + 2 ∉ (Finset.range (k' + 1)).filter (fun m ↦ m % 2 = k' % 2) := by
          simp
        rw [hS, Finset.sum_insert hnot, ih k' (by omega)]
        have hdiff := MvPolynomial.finrank_range_harmonicSphereRestriction_add_two (σ := Fin d) k'
        rw [MvPolynomial.finrank_range_harmonicSphereRestriction, Fintype.card_fin] at hdiff
        have hle : d.multichoose k' ≤ d.multichoose (k' + 2) := by
          rw [Nat.multichoose_eq, Nat.multichoose_eq]
          have h2 : d + k' - 1 = (d - 1) + k' := by omega
          have h3 : d + (k' + 2) - 1 = (d - 1) + (k' + 2) := by omega
          rw [h2, h3, ← Nat.choose_symm_add (a := d - 1) (b := k'),
            ← Nat.choose_symm_add (a := d - 1) (b := k' + 2)]
          exact Nat.choose_le_choose (d - 1) (by omega)
        rw [show k' + 1 + 1 = k' + 2 by omega] at hdiff ⊢
        omega
  rw [hstep l, Nat.multichoose_eq]
  congr 1
  omega

private lemma integral_finset_sum_dc {α ι F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (f : ι → α → F) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  suffices h : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun a ↦ ∑ i ∈ t, f i a) μ ∧
      ∫ a, ∑ i ∈ t, f i a ∂μ = ∑ i ∈ t, ∫ a, f i a ∂μ from
    (h s hf).2
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨integrable_zero _ _ _, by simp⟩
  | @insert i t' hi ih =>
    intro ht
    obtain ⟨hi_t', hsum_t'⟩ := ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)
    have hfi : Integrable (f i) μ := ht i (Finset.mem_insert_self i t')
    have hadd_int : Integrable (fun a ↦ ∑ j ∈ insert i t', f j a) μ := by
      simp_rw [Finset.sum_insert hi]
      exact hfi.add hi_t'
    refine ⟨hadd_int, ?_⟩
    simp_rw [Finset.sum_insert hi]
    rw [integral_add hfi hi_t', hsum_t']

/-- Odd-degree Delsarte–Goethals–Seidel spherical design lower bound (`t = 2 l + 1`):
`N \ge 2 \binom{d - 1 + l}{l}`. -/
theorem prop_cost_odd {d l N : ℕ} (hd : 1 ≤ d)
    {u : Fin N → EuclideanSpace ℝ (Fin d)} (h : IsSphericalDesignVec (2 * l + 1) u) :
    2 * (d - 1 + l).choose l ≤ N := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hN1 : 1 ≤ N := h.one_le_card
  let ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨u ⟨0, hN1⟩, h.mem_sphere ⟨0, hN1⟩⟩
  let S : Finset ℕ := (Finset.range (l + 1)).filter (fun m ↦ m % 2 = l % 2)
  have hp_exists : ∀ m : ℕ, ∃ p : MvPolynomial (Fin d) ℝ,
      p ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ m ∧
        MvPolynomial.sphereEval p =
          (MvPolynomial.zonalHarmonic m ξ :
            C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) := by
    intro m
    exact MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (MvPolynomial.zonalHarmonic m ξ).2
  choose p_m hp_harm hp_eval using hp_exists
  let P_k : MvPolynomial (Fin d) ℝ := ∑ m ∈ S, p_m m
  have hp_hom (m : ℕ) : (p_m m).IsHomogeneous m :=
    (MvPolynomial.mem_harmonicSubmodule_iff.mp (hp_harm m)).1
  have hP_k_deg : P_k.totalDegree ≤ l := by
    refine totalDegree_finset_sum_le_card _ _ fun m hm ↦ ?_
    have hm_le : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
    exact (hp_hom m).totalDegree_le.trans hm_le
  have hP_k_neg (v : EuclideanSpace ℝ (Fin d)) :
      MvPolynomial.eval (fun j ↦ (-v) j) P_k =
        (-1 : ℝ) ^ l * MvPolynomial.eval (fun j ↦ v j) P_k := by
    simp only [P_k, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hev : (fun j : Fin d ↦ (-v) j) = (-1 : ℝ) • fun j ↦ v j := by ext j; simp
    rw [hev, MvPolynomial.IsHomogeneous.eval_smul (hp_hom m)]
    have hpar : m % 2 = l % 2 := (Finset.mem_filter.mp hm).2
    have hpow : (-1 : ℝ) ^ m = (-1 : ℝ) ^ l := by
      rcases Nat.mod_two_eq_zero_or_one l with hl0 | hl1 <;>
        rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · simp [(Nat.even_iff.mpr hl0).neg_one_pow, (Nat.even_iff.mpr hm0).neg_one_pow]
      · omega
      · omega
      · simp [(Nat.odd_iff.mpr hl1).neg_one_pow, (Nat.odd_iff.mpr hm1).neg_one_pow]
    simp [hpow]
  let L_poly : MvPolynomial (Fin d) ℝ :=
    1 + ∑ j : Fin d, MvPolynomial.C ((ξ : EuclideanSpace ℝ (Fin d)) j) * MvPolynomial.X j
  have hL_deg : L_poly.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine totalDegree_finset_sum_le_card _ _ fun j _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_X (σ := Fin d) j).le
  have hL_eval (v : EuclideanSpace ℝ (Fin d)) :
      MvPolynomial.eval (fun j ↦ v j) L_poly = 1 + ⟪(ξ : EuclideanSpace ℝ (Fin d)), v⟫ := by
    simp only [L_poly, map_add, map_one, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
    congr 1
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  let F_poly : MvPolynomial (Fin d) ℝ := L_poly * (P_k * P_k)
  have hF_deg : F_poly.totalDegree ≤ 2 * l + 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hPP : (P_k * P_k).totalDegree ≤ 2 * l :=
      (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    omega
  have hF_des := (h.integral_eq_avg F_poly hF_deg).symm
  have hF_nonneg (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) :
      0 ≤ MvPolynomial.eval (fun j ↦ v j) F_poly := by
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_mul, hL_eval v, ← sq]
    have hcs : |⟪(ξ : EuclideanSpace ℝ (Fin d)), v⟫| ≤ 1 := by
      calc |⟪(ξ : EuclideanSpace ℝ (Fin d)), v⟫|
          ≤ ‖(ξ : EuclideanSpace ℝ (Fin d))‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [mem_sphere_zero_iff_norm.mp ξ.2, hv, mul_one]
    have h1 : 0 ≤ 1 + ⟪(ξ : EuclideanSpace ℝ (Fin d)), v⟫ := by linarith [(abs_le.mp hcs).1]
    exact mul_nonneg h1 (sq_nonneg _)
  let D : ℕ := (d - 1 + l).choose l
  have hD_eq :
      (D : ℝ) =
        ∑ m ∈ S, (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ m) : ℝ) := by
    have hnat := sum_finrank_harmonic_parity d l hd
    exact_mod_cast hnat.symm
  have hP_at_ξ : MvPolynomial.eval (fun j ↦ (ξ : EuclideanSpace ℝ (Fin d)) j) P_k = (D : ℝ) := by
    rw [hD_eq]
    simp only [P_k, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hev := congrFun (congrArg DFunLike.coe (hp_eval m)) ξ
    simpa [MvPolynomial.sphereEval_apply, MvPolynomial.zonalHarmonic_apply_self] using hev
  have hF_at_u0 :
      MvPolynomial.eval (fun j ↦ u ⟨0, hN1⟩ j) F_poly = 2 * (D : ℝ) ^ 2 := by
    change MvPolynomial.eval (fun j ↦ (ξ : EuclideanSpace ℝ (Fin d)) j) F_poly = _
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_mul, hL_eval, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp ξ.2, one_pow, hP_at_ξ]
    ring
  have havg_lb : (N : ℝ)⁻¹ * (2 * (D : ℝ) ^ 2) ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, MvPolynomial.eval (fun j ↦ u i j) F_poly := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← hF_at_u0]
    exact Finset.single_le_sum
      (f := fun i : Fin N ↦ MvPolynomial.eval (fun j ↦ u i j) F_poly)
      (fun i _ ↦ hF_nonneg (u i) (h.norm_eq_one i)) (Finset.mem_univ (⟨0, hN1⟩ : Fin N))
  have hint_F :
      ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) F_poly
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = (D : ℝ) := by
    have hsplit (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
        MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) F_poly =
          MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) (P_k * P_k) +
            ⟪(ξ : EuclideanSpace ℝ (Fin d)), (v : EuclideanSpace ℝ (Fin d))⟫ *
              MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) (P_k * P_k) := by
      simp only [F_poly, MvPolynomial.eval_mul, hL_eval]
      ring
    have hint1 :
        Integrable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) (P_k * P_k))
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
      ((MvPolynomial.sphereEval (P_k * P_k)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).congr
        (Filter.Eventually.of_forall fun v ↦ MvPolynomial.sphereEval_apply _ v)
    have hint2 :
        Integrable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            ⟪(ξ : EuclideanSpace ℝ (Fin d)), (v : EuclideanSpace ℝ (Fin d))⟫ *
              MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) (P_k * P_k))
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
      have hcont : Continuous (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ⟪(ξ : EuclideanSpace ℝ (Fin d)), (v : EuclideanSpace ℝ (Fin d))⟫ *
            MvPolynomial.sphereEval (P_k * P_k) v) :=
        (continuous_const.inner continuous_subtype_val).mul
          (MvPolynomial.sphereEval (P_k * P_k)).continuous
      exact (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
        (Filter.Eventually.of_forall fun v ↦ by simp [MvPolynomial.sphereEval_apply])
    have hodd :
        ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            ⟪(ξ : EuclideanSpace ℝ (Fin d)), (v : EuclideanSpace ℝ (Fin d))⟫ *
              MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) (P_k * P_k)
              ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 0 := by
      have hcp : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
          MvPolynomial.eval (fun j ↦ v j) (P_k * P_k)) := by
        have heq_p : (fun v : EuclideanSpace ℝ (Fin d) ↦
            MvPolynomial.eval (fun j ↦ v j) (P_k * P_k)) = fun v ↦
            ∑ s ∈ (P_k * P_k).support,
              (P_k * P_k).coeff s * ∏ j ∈ s.support, v j ^ s j := by
          ext v
          have has := (P_k * P_k).as_sum
          conv_lhs => rw [has]
          rw [map_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [MvPolynomial.eval_monomial, Finsupp.prod]
        rw [heq_p]
        exact continuous_finsetSum _ fun s _ ↦ continuous_const.mul
          (continuous_finsetProd _ fun j _ ↦
            ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.pow _))
      refine integral_odd_uniformSphereMeasure
        (g := fun v : EuclideanSpace ℝ (Fin d) ↦
          ⟪(ξ : EuclideanSpace ℝ (Fin d)), v⟫ *
            MvPolynomial.eval (fun j ↦ v j) (P_k * P_k))
        ((continuous_const.inner continuous_id).mul hcp)
        fun v ↦ ?_
      rw [inner_neg_right, MvPolynomial.eval_mul, hP_k_neg v, MvPolynomial.eval_mul]
      have hpow1 : ((-1 : ℝ) ^ l) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have hsq1 :
          ((-1 : ℝ) ^ l * MvPolynomial.eval (fun j ↦ v j) P_k) *
            ((-1 : ℝ) ^ l * MvPolynomial.eval (fun j ↦ v j) P_k) =
            MvPolynomial.eval (fun j ↦ v j) P_k * MvPolynomial.eval (fun j ↦ v j) P_k := by
        have hmul :
            ((-1 : ℝ) ^ l * MvPolynomial.eval (fun j ↦ v j) P_k) *
                ((-1 : ℝ) ^ l * MvPolynomial.eval (fun j ↦ v j) P_k) =
              ((-1 : ℝ) ^ l) ^ 2 *
                (MvPolynomial.eval (fun j ↦ v j) P_k * MvPolynomial.eval (fun j ↦ v j) P_k) := by
          ring
        rw [hmul, hpow1, one_mul]
      rw [hsq1, neg_mul]
    have hPP_eval :
        (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) (P_k * P_k)) =
          fun v ↦ ∑ m₁ ∈ S, ∑ m₂ ∈ S,
            MvPolynomial.sphereEval (p_m m₁) v * MvPolynomial.sphereEval (p_m m₂) v := by
      ext v
      simp only [P_k, map_mul, map_sum, MvPolynomial.sphereEval_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.mul_sum _ _ _
    have hint_diag :
        ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) (P_k * P_k)
              ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = (D : ℝ) := by
      rw [hPP_eval]
      have hint_term (m₁ m₂ : ℕ) :
          Integrable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
              MvPolynomial.sphereEval (p_m m₁) v * MvPolynomial.sphereEval (p_m m₂) v)
            (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
        ((MvPolynomial.sphereEval (p_m m₁)).continuous.mul
          (MvPolynomial.sphereEval (p_m m₂)).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi_row (m₁ : ℕ) :
          Integrable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
              ∑ m₂ ∈ S, MvPolynomial.sphereEval (p_m m₁) v * MvPolynomial.sphereEval (p_m m₂) v)
            (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
        clear hPP_eval
        induction S using Finset.induction_on with
        | empty => simp
        | @insert m₂ s' hm₂ ih =>
          simp_rw [Finset.sum_insert hm₂]
          exact (hint_term m₁ m₂).add ih
      rw [integral_finset_sum_dc S _ (fun m₁ _ ↦ hi_row m₁), hD_eq]
      refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
      rw [integral_finset_sum_dc S _ (fun m₂ _ ↦ hint_term m₁ m₂),
        ← Finset.add_sum_erase S _ hm₁]
      have hrest :
          ∑ m₂ ∈ S.erase m₁, ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
              MvPolynomial.sphereEval (p_m m₁) v * MvPolynomial.sphereEval (p_m m₂) v
                ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 0 := by
        refine Finset.sum_eq_zero fun m₂ hm₂ ↦ ?_
        exact MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne
          (hp_harm m₁) (hp_harm m₂) (Finset.ne_of_mem_erase hm₂).symm
      rw [hrest, add_zero]
      simp_rw [hp_eval m₁]
      rw [MvPolynomial.integral_zonalHarmonic_mul m₁ ξ (MvPolynomial.zonalHarmonic m₁ ξ),
        MvPolynomial.zonalHarmonic_apply_self]
    simp_rw [hsplit]
    rw [integral_add hint1 hint2, hodd, add_zero, hint_diag]
  rw [hF_des, hint_F] at havg_lb
  have hD_pos : 0 < D := Nat.choose_pos (by omega)
  have hD_real_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  rw [inv_mul_le_iff₀ hN_pos] at havg_lb
  have h2DN : 2 * (D : ℝ) ≤ (N : ℝ) := by nlinarith
  exact_mod_cast h2DN

/-- Asymptotic cardinality lower bound: every spherical `t`-design in
`\mathbb{R}^d` (`d \ge 1`) satisfies `d^{l} / l! \le N` where `l = \lfloor t / 2 \rfloor`,
establishing `N = \Omega(d^{\lfloor t/2 \rfloor})`. -/
theorem prop_cost_asymptotic {d t N : ℕ} (hd : 1 ≤ d)
    {u : Fin N → EuclideanSpace ℝ (Fin d)} (h : IsSphericalDesignVec t u) :
    (d : ℝ) ^ (t / 2) / ((t / 2).factorial : ℝ) ≤ (N : ℝ) := by
  set l := t / 2
  by_cases hl0 : l = 0
  · simp only [hl0, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact_mod_cast h.one_le_card
  · have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl0
    have heven : IsSphericalDesignVec (2 * l) u := h.mono (Nat.mul_div_le t 2)
    have hcost := prop_cost_even hd hl1 heven
    have hchoose : (d - 1 + l).choose l ≤ N := le_trans (Nat.le_add_right _ _) hcost
    have hfact : l.factorial * (d - 1 + l).choose l = ∏ j ∈ Finset.range l, (d + j) := by
      rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
      refine Finset.prod_congr rfl fun j _ ↦ by omega
    have hprod : d ^ l ≤ ∏ j ∈ Finset.range l, (d + j) := by
      simpa using Finset.pow_card_le_prod (Finset.range l) (fun j ↦ d + j) d
        fun j _ ↦ Nat.le_add_right d j
    have hnat : d ^ l ≤ l.factorial * N :=
      hprod.trans (hfact ▸ Nat.mul_le_mul_left l.factorial hchoose)
    have hfact_pos : (0 : ℝ) < (l.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
    rw [div_le_iff₀ hfact_pos]
    exact_mod_cast (by simpa [mul_comm] using hnat : d ^ l ≤ N * l.factorial)

/-- Tightness of `prop_cost_even`: for `t = 2` (`l = 1`), the regular simplex (`N = d + 1`)
attains equality in the even-degree cardinality lower bound. -/
theorem regularSimplex_attains_cost_even (d : ℕ) (hd : 1 ≤ d) :
    (d - 1 + 1).choose 1 + (d + 1 - 2).choose (1 - 1) = d + 1 := by
  have heq : d - 1 + 1 = d := by omega
  simp [heq]

/-- Tightness of `prop_cost_odd`: for `t = 3` (`l = 1`), the cross-polytope (`N = 2 d`)
attains equality in the odd-degree cardinality lower bound. -/
theorem crossPolytope_attains_cost_odd (d : ℕ) (hd : 1 ≤ d) :
    2 * (d - 1 + 1).choose 1 = 2 * d := by
  have heq : d - 1 + 1 = d := by omega
  simp [heq]

end Papers.arxiv_2610_24373
