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

public import Papers.arxiv_2610_24373.Moments

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.MvPolynomial.Sphere
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Spherical `t`-Designs: Orthogonal Invariance, 2-Design Equivalences, and Explicit Constructions

Formalization of the definitions, invariance property, `2`-design characterization, and explicit
simplex and cross-polytope spherical designs from Section 3.1 of
`arXiv:2610.24373v1` (*"Spherical-Design Oracles for Zeroth-Order Optimisation: Deterministic,
Variance-Free Gradient Estimation"*):

1. **Rotation invariance and `2`-design equivalence (`def:design`, `ex:simplex`)**:
   orthogonal invariance `IsSphericalDesignVec.comp_linearIsometryEquiv` and exact
   characterizations of `IsSphericalDesignVec 2 u` via zero mean and isotropic second moment
   (`\sum u_i = 0` and `\frac{1}{N} \sum u_i u_i^\top = \frac{1}{d} I_d`).
2. **Regular simplex (`ex:simplex`, `t = 2`, `N = d + 1`) and cross-polytope (`ex:cross`,
   `t = 3`, `N = 2d`)**: explicit constructions and design verification, plus constructive
   existence `exists_simplex_design` for every `d \ge 1`.

## Main declarations

* `Papers.arxiv_2610_24373.IsSphericalDesignVec.comp_linearIsometryEquiv`
* `Papers.arxiv_2610_24373.isSphericalDesignVec_two_iff_coords`
* `Papers.arxiv_2610_24373.isSphericalDesignVec_two_iff`
* `Papers.arxiv_2610_24373.isSphericalDesignVec_two_iff_matrix`
* `Papers.arxiv_2610_24373.regularSimplexVec`,
  `Papers.arxiv_2610_24373.isSphericalDesignVec_regularSimplexVec`,
  `Papers.arxiv_2610_24373.exists_simplex_design`
* `Papers.arxiv_2610_24373.crossPolytopeVec`,
  `Papers.arxiv_2610_24373.isSphericalDesignVec_crossPolytopeVec`

## Source correspondence

* `v2_MP_sphere.tex`:
  `\label{sec:prelim-design}`, `\label{ex:cross}`.
-/

public section

noncomputable section

open Finset MeasureTheory Metric MvPolynomial Set TauCeti TauCeti.Probability
open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2610_24373

/-! ### 1. Orthogonal Invariance and `2`-Design Equivalences -/

section InvarianceAndTwoDesign

private lemma totalDegree_finset_sum_le {ι σ R : Type*} [CommSemiring R]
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

private lemma totalDegree_linearSubst_le {σ R : Type*} [Fintype σ] [CommSemiring R] [Nontrivial R]
    (M : Matrix σ σ R) (P : MvPolynomial σ R) :
    (MvPolynomial.linearSubst M P).totalDegree ≤ P.totalDegree := by
  classical
  have hdegX (i : σ) : (MvPolynomial.linearSubst M (MvPolynomial.X i)).totalDegree ≤ 1 := by
    rw [MvPolynomial.linearSubst_X]
    refine totalDegree_finset_sum_le _ _ fun j _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_X (σ := σ) j).le
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine totalDegree_finset_sum_le _ _ fun s hs ↦ ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hC : (MvPolynomial.linearSubst M (MvPolynomial.C (P.coeff s))).totalDegree = 0 := by
    have heq : MvPolynomial.C (P.coeff s) = algebraMap R (MvPolynomial σ R) (P.coeff s) := rfl
    rw [heq, AlgHom.commutes]
    exact MvPolynomial.totalDegree_C (P.coeff s)
  have hprod : ∀ t : Finset σ,
      (∏ j ∈ t, MvPolynomial.linearSubst M (MvPolynomial.X j ^ s j)).totalDegree ≤
        ∑ j ∈ t, s j := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t' hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ?_ ih)
      rw [map_pow]
      calc (MvPolynomial.linearSubst M (MvPolynomial.X j) ^ s j).totalDegree
          ≤ s j * (MvPolynomial.linearSubst M (MvPolynomial.X j)).totalDegree :=
            MvPolynomial.totalDegree_pow _ _
        _ ≤ s j * 1 := Nat.mul_le_mul_left _ (hdegX j)
        _ = s j := Nat.mul_one _
  rw [hC, zero_add]
  exact (hprod s.support).trans (MvPolynomial.le_totalDegree hs)

/-- Orthogonal / isometric invariance of spherical `t`-designs:
if `u` is a spherical `t`-design and `Q` is a linear isometry equivalence, then `i ↦ Q (u i)`
is also a spherical `t`-design. -/
theorem IsSphericalDesignVec.comp_linearIsometryEquiv {d N t : ℕ}
    {u : Fin N → EuclideanSpace ℝ (Fin d)} (h : IsSphericalDesignVec t u)
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsSphericalDesignVec t (fun i ↦ Q (u i)) := by
  rw [isSphericalDesignVec_iff]
  refine ⟨h.one_le_dim, h.one_le_card, fun i ↦ by simpa using h.norm_eq_one i, fun P hP ↦ ?_⟩
  let M : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j ↦ (Q (EuclideanSpace.single j 1)) i
  have hQ_vec (x : EuclideanSpace ℝ (Fin d)) :
      (fun i : Fin d ↦ (Q x) i) = M *ᵥ fun j ↦ x j := by
    ext i
    have hx : x = ∑ j : Fin d, x j • EuclideanSpace.single j (1 : ℝ) := by
      ext k
      have hsum : ∑ j : Fin d, (x j • EuclideanSpace.single j (1 : ℝ)).ofLp k = x k := by
        rw [Fintype.sum_eq_single k (fun j hj ↦ by simp [hj])]
        simp
      rw [WithLp.ofLp_sum, Finset.sum_apply, hsum]
    conv_lhs => rw [hx, map_sum]
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, M, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  let PQ : MvPolynomial (Fin d) ℝ := MvPolynomial.linearSubst M P
  have hPQ_deg : PQ.totalDegree ≤ t := (totalDegree_linearSubst_le M P).trans hP
  have hPQ_eval (x : EuclideanSpace ℝ (Fin d)) :
      MvPolynomial.eval (fun j ↦ (Q x) j) P = MvPolynomial.eval (fun j ↦ x j) PQ := by
    rw [hQ_vec x]
    exact (MvPolynomial.eval_linearSubst M (fun j ↦ x j) P).symm
  let QS : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Subtype.map Q fun x hx ↦ by simpa using hx
  have hQS_meas : Measurable QS :=
    (Q.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable
  have hmap : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map QS =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
    Q.map_uniformSphereMeasure
  have hint_sphere :
      ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) P
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
        ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) PQ
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
    have hcontP : Integrable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          MvPolynomial.sphereEval P v)
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
      (MvPolynomial.sphereEval P).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintP :
        Integrable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) P)
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
      hcontP.congr (Filter.Eventually.of_forall fun v ↦ MvPolynomial.sphereEval_apply P v)
    have hm := integral_map hQS_meas.aemeasurable
      (by rw [hmap]; exact hintP.aestronglyMeasurable)
    rw [hmap] at hm
    have hq_sub :
        (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            MvPolynomial.eval (fun j ↦ ((QS v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
              EuclideanSpace ℝ (Fin d)) j) P) =
          fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) PQ := by
      ext v
      exact hPQ_eval (v : EuclideanSpace ℝ (Fin d))
    rw [hq_sub] at hm
    exact hm
  simp_rw [hPQ_eval]
  rw [hint_sphere]
  exact (h.integral_eq_avg PQ hPQ_deg).symm

private lemma integral_X_uniformSphereMeasure {d : ℕ} (a : Fin d) :
    ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) (MvPolynomial.X a)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 0 := by
  have heq :
      (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) (MvPolynomial.X a)) =
        fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ∏ _ : Fin (2 * 0 + 1), (v : EuclideanSpace ℝ (Fin d)) a := by
    ext v; simp
  rw [heq]
  exact integral_prod_odd_uniformSphereMeasure (k := 0) (fun _ ↦ a)

private lemma monomial_le_two_cases {d : ℕ} (s : Fin d →₀ ℕ)
    (hs : ∑ j : Fin d, s j ≤ 2) :
    (s = 0) ∨ (∃ a : Fin d, s = Finsupp.single a 1) ∨
      (∃ a b : Fin d, MvPolynomial.monomial s (1 : ℝ) = MvPolynomial.X a * MvPolynomial.X b) := by
  rcases Nat.le_or_eq_of_le_succ hs with hs1 | hs2
  · rcases Nat.le_or_eq_of_le_succ hs1 with hs0 | hs1'
    · have h0 : ∑ j : Fin d, s j = 0 := Nat.eq_zero_of_le_zero hs0
      left
      ext j
      exact Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_univ j)
    · right; left
      have hne : ∃ a : Fin d, s a ≠ 0 := by
        by_contra h
        push Not at h
        have : ∑ j : Fin d, s j = 0 := Finset.sum_eq_zero fun j _ ↦ h j
        omega
      obtain ⟨a, ha⟩ := hne
      have ha_le : s a ≤ ∑ j : Fin d, s j :=
        Finset.single_le_sum (f := s) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
      have ha1 : s a = 1 := by omega
      refine ⟨a, Finsupp.ext fun j ↦ ?_⟩
      by_cases hja : j = a
      · subst hja; simp [ha1]
      · have hsum_pair : s a + s j ≤ ∑ k : Fin d, s k := by
          have := Finset.add_sum_erase (Finset.univ : Finset (Fin d)) (fun k ↦ s k)
            (Finset.mem_univ a)
          have hj_le : s j ≤ ∑ k ∈ Finset.univ.erase a, s k :=
            Finset.single_le_sum (f := s) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩)
          omega
        simp [hja]; omega
  · right; right
    have hne : ∃ a : Fin d, s a ≠ 0 := by
      by_contra h
      push Not at h
      have : ∑ j : Fin d, s j = 0 := Finset.sum_eq_zero fun j _ ↦ h j
      omega
    obtain ⟨a, ha⟩ := hne
    have ha_le : s a ≤ 2 := by
      have := Finset.single_le_sum (f := s) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
      omega
    rcases Nat.lt_or_eq_of_le ha_le with ha_lt | ha2
    · have ha1 : s a = 1 := by omega
      have hrest : ∑ j ∈ Finset.univ.erase a, s j = 1 := by
        have := Finset.add_sum_erase (Finset.univ : Finset (Fin d)) (fun k ↦ s k)
          (Finset.mem_univ a)
        omega
      have hneb : ∃ b ∈ Finset.univ.erase a, s b ≠ 0 := by
        by_contra h
        push Not at h
        have : ∑ j ∈ Finset.univ.erase a, s j = 0 := Finset.sum_eq_zero h
        omega
      obtain ⟨b, hb_mem, hb⟩ := hneb
      have hb_le : s b ≤ 1 := by
        have := Finset.single_le_sum (f := s) (fun _ _ ↦ Nat.zero_le _) hb_mem
        omega
      have hb1 : s b = 1 := by omega
      have hba : b ≠ a := (Finset.mem_erase.mp hb_mem).1
      have hs_eq : s = Finsupp.single a 1 + Finsupp.single b 1 := by
        ext j
        by_cases hja : j = a
        · subst hja; simp [hba.symm, ha1]
        · by_cases hjb : j = b
          · subst hjb; simp [hba, hb1]
          · have hj_le : s j ≤ ∑ k ∈ (Finset.univ.erase a).erase b, s k :=
              Finset.single_le_sum (f := s) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_erase.mpr ⟨hjb, Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩⟩)
            have herase := Finset.add_sum_erase (Finset.univ.erase a) (fun k ↦ s k) hb_mem
            simp [hja, hjb]; omega
      refine ⟨a, b, ?_⟩
      rw [hs_eq]
      simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
    · have hs_eq : s = Finsupp.single a 2 := by
        ext j
        by_cases hja : j = a
        · subst hja; simp [ha2]
        · have herase := Finset.add_sum_erase (Finset.univ : Finset (Fin d)) (fun k ↦ s k)
            (Finset.mem_univ a)
          have hj_le : s j ≤ ∑ k ∈ Finset.univ.erase a, s k :=
            Finset.single_le_sum (f := s) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩)
          simp [hja]; omega
      refine ⟨a, a, ?_⟩
      rw [hs_eq, ← MvPolynomial.X_pow_eq_monomial, sq]

private lemma integral_finset_sum_aux {α ι F : Type*} [MeasurableSpace α] {μ : Measure α}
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
  | empty =>
    intro _
    exact ⟨integrable_zero _ _ _, by simp⟩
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

/-- Coordinate characterization of spherical `2`-designs:
a nonempty finite set `u : Fin N → \mathbb{R}^d` (`d \ge 1`) of unit vectors is a `2`-design if
and only if `\sum_i u_i = 0` and `\frac{1}{N}\sum_i (u_i)_a (u_i)_b = \delta_{ab} / d`. -/
theorem isSphericalDesignVec_two_iff_coords {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : ∀ i : Fin N, ‖u i‖ = 1) :
    IsSphericalDesignVec 2 u ↔
      (∑ i : Fin N, u i = 0) ∧
      (∀ a b : Fin d,
        (N : ℝ)⁻¹ * ∑ i : Fin N, u i a * u i b =
          (if a = b then (1 : ℝ) else 0) / (d : ℝ)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  constructor
  · intro hdes
    refine ⟨?_, ?_⟩
    · ext a
      have h1 := (hdes.integral_eq_avg (MvPolynomial.X a)
        ((MvPolynomial.totalDegree_X (σ := Fin d) a).le.trans (by norm_num))).symm
      rw [integral_X_uniformSphereMeasure a] at h1
      have hsum : ∑ i : Fin N, MvPolynomial.eval (fun j ↦ u i j) (MvPolynomial.X a) = 0 :=
        (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hN_ne)
      simpa [WithLp.ofLp_sum, Finset.sum_apply] using hsum
    · intro a b
      have hdeg : (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin d) ℝ).totalDegree ≤ 2 :=
        (MvPolynomial.totalDegree_mul _ _).trans
          (add_le_add (MvPolynomial.totalDegree_X (σ := Fin d) a).le
            (MvPolynomial.totalDegree_X (σ := Fin d) b).le)
      have h2 := (hdes.integral_eq_avg (MvPolynomial.X a * MvPolynomial.X b) hdeg).symm
      simpa [MvPolynomial.eval_mul, MvPolynomial.eval_X,
        integral_mul_uniformSphereMeasure_eq a b] using h2
  · rintro ⟨hzero, hcov⟩
    rw [isSphericalDesignVec_iff]
    refine ⟨hd, hN, hu, fun P hP ↦ ?_⟩
    have hm_eq : ∀ s ∈ P.support,
        (N : ℝ)⁻¹ * ∑ i : Fin N, MvPolynomial.eval (fun j ↦ u i j) (MvPolynomial.monomial s 1) =
          ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j)
              (MvPolynomial.monomial s 1)
              ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
      intro s hs
      have hs_le : ∑ j : Fin d, s j ≤ 2 := by
        have hlt := (MvPolynomial.le_totalDegree hs).trans hP
        simpa [Finsupp.sum_fintype] using hlt
      rcases monomial_le_two_cases s hs_le with rfl | ⟨a, rfl⟩ | ⟨a, b, hmon⟩
      · have hone : (MvPolynomial.monomial 0 (1 : ℝ) : MvPolynomial (Fin d) ℝ) = 1 := rfl
        rw [hone]
        simp only [map_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, inv_mul_cancel₀ hN_ne, integral_const, smul_eq_mul]
        rw [measureReal_def, measure_univ, ENNReal.toReal_one]
      · rw [← MvPolynomial.X_pow_eq_monomial, pow_one, integral_X_uniformSphereMeasure a]
        have hsum0 : ∑ i : Fin N, u i a = 0 := by
          simpa [WithLp.ofLp_sum, Finset.sum_apply] using
            congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z a) hzero
        simp [hsum0]
      · rw [hmon]
        simpa [MvPolynomial.eval_mul, MvPolynomial.eval_X,
          integral_mul_uniformSphereMeasure_eq a b] using hcov a b
    conv_lhs => rw [P.as_sum]
    conv_rhs => rw [P.as_sum]
    have hcoeff (s : Fin d →₀ ℕ) :
        MvPolynomial.monomial s (P.coeff s) =
          MvPolynomial.C (P.coeff s) * MvPolynomial.monomial s 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    have hL :
        (N : ℝ)⁻¹ * ∑ i : Fin N, MvPolynomial.eval (fun j ↦ u i j)
            (∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s)) =
          ∑ s ∈ P.support, P.coeff s *
            ((N : ℝ)⁻¹ * ∑ i : Fin N,
              MvPolynomial.eval (fun j ↦ u i j) (MvPolynomial.monomial s 1)) := by
      simp_rw [map_sum, hcoeff, MvPolynomial.eval_mul, MvPolynomial.eval_C]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.mul_sum]
      ring
    have hR :
        (∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j)
              (∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s))
              ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
          ∑ s ∈ P.support, P.coeff s *
            ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
              MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j)
                (MvPolynomial.monomial s 1)
                ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
      have hint_term (s : Fin d →₀ ℕ) :
          Integrable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
              MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j)
                (MvPolynomial.monomial s (P.coeff s)))
            (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
        ((MvPolynomial.sphereEval (MvPolynomial.monomial s (P.coeff s))).continuous
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
          (Filter.Eventually.of_forall fun v ↦ MvPolynomial.sphereEval_apply _ v)
      simp_rw [map_sum]
      rw [integral_finset_sum_aux _ _ fun s _ ↦ hint_term s]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp_rw [hcoeff s, MvPolynomial.eval_mul, MvPolynomial.eval_C, integral_const_mul]
    rw [hL, hR]
    refine Finset.sum_congr rfl fun s hs ↦ by rw [hm_eq s hs]

/-- Inner-product characterization of spherical `2`-designs. -/
theorem isSphericalDesignVec_two_iff {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : ∀ i : Fin N, ‖u i‖ = 1) :
    IsSphericalDesignVec 2 u ↔
      (∑ i : Fin N, u i = 0) ∧
      (∀ a b : EuclideanSpace ℝ (Fin d),
        (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪a, u i⟫ * ⟪b, u i⟫ = ⟪a, b⟫ / (d : ℝ)) := by
  rw [isSphericalDesignVec_two_iff_coords hd hN hu]
  refine and_congr_right fun _ ↦ ⟨fun hcov a b ↦ ?_, fun hinn a b ↦ ?_⟩
  · have hinner_sum (x y : EuclideanSpace ℝ (Fin d)) :
        ⟪x, y⟫ = ∑ j : Fin d, x j * y j := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    simp_rw [hinner_sum]
    calc (N : ℝ)⁻¹ * ∑ i : Fin N, (∑ j : Fin d, a j * u i j) * (∑ k : Fin d, b k * u i k)
        = ∑ j : Fin d, ∑ k : Fin d,
            (a j * b k) * ((N : ℝ)⁻¹ * ∑ i : Fin N, u i j * u i k) := by
          have hexp :
              ∑ i : Fin N, (∑ j : Fin d, a j * u i j) * (∑ k : Fin d, b k * u i k) =
                ∑ j : Fin d, ∑ k : Fin d, (a j * b k) * ∑ i : Fin N, u i j * u i k := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hexp, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ j : Fin d, ∑ k : Fin d,
            (a j * b k) * ((if j = k then (1 : ℝ) else 0) / (d : ℝ)) := by
            refine Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun k _ ↦ by rw [hcov j k]
      _ = (∑ j : Fin d, a j * b j) / (d : ℝ) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hsing :
                ∑ k : Fin d, a j * b k * ((if j = k then (1 : ℝ) else 0) / (d : ℝ)) =
                  a j * b j * ((if j = j then (1 : ℝ) else 0) / (d : ℝ)) :=
              Fintype.sum_eq_single j fun k hk ↦ by simp [hk.symm]
            rw [hsing]
            simp only [↓reduceIte, one_div]
            ring
  · have hsingle := hinn (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
    simpa [EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm] using hsingle

/-- Matrix outer-product characterization of spherical `2`-designs:
`\sum_i u_i = 0` and `\frac{1}{N} \sum_i u_i u_i^\top = \frac{1}{d} I_d`. -/
theorem isSphericalDesignVec_two_iff_matrix {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : ∀ i : Fin N, ‖u i‖ = 1) :
    IsSphericalDesignVec 2 u ↔
      (∑ i : Fin N, u i = 0) ∧
      ((N : ℝ)⁻¹ • ∑ i : Fin N, Matrix.of (fun a b : Fin d ↦ u i a * u i b) =
        (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [isSphericalDesignVec_two_iff_coords hd hN hu]
  refine and_congr_right fun _ ↦ ⟨fun hcov ↦ ?_, fun hmat a b ↦ ?_⟩
  · ext a b
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, div_eq_mul_inv]
      using hcov a b
  · have h := congrFun (congrFun hmat a) b
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, div_eq_mul_inv]
      using h

end InvarianceAndTwoDesign

/-! ### 2. Regular Simplex (`ex:simplex`) and Cross-Polytope (`ex:cross`) -/

section ExplicitDesigns

/-- Regular simplex spherical `2`-design with `N = d + 1` directions constructed
from a `(d + 1) × d` matrix `Q` with orthonormal columns spanning `\mathbf{1}^\perp`. -/
def regularSimplexVec {d : ℕ} (Q : Matrix (Fin (d + 1)) (Fin d) ℝ) (i : Fin (d + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm
    (Real.sqrt (((d : ℝ) + 1) / (d : ℝ)) •
      (Qᵀ *ᵥ (Pi.single i (1 : ℝ) - ((d : ℝ) + 1)⁻¹ • fun _ ↦ (1 : ℝ))))

theorem regularSimplexVec_def {d : ℕ} (Q : Matrix (Fin (d + 1)) (Fin d) ℝ) (i : Fin (d + 1)) :
    regularSimplexVec Q i =
      (EuclideanSpace.equiv (Fin d) ℝ).symm
        (Real.sqrt (((d : ℝ) + 1) / (d : ℝ)) •
          (Qᵀ *ᵥ (Pi.single i (1 : ℝ) - ((d : ℝ) + 1)⁻¹ • fun _ ↦ (1 : ℝ)))) := by
  rfl

theorem regularSimplexVec_apply_of_perp {d : ℕ} {Q : Matrix (Fin (d + 1)) (Fin d) ℝ}
    (hQ_perp : Qᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0) (i : Fin (d + 1)) (a : Fin d) :
    regularSimplexVec Q i a = Real.sqrt (((d : ℝ) + 1) / (d : ℝ)) * Q i a := by
  rw [regularSimplexVec_def]
  change (Real.sqrt (((d : ℝ) + 1) / (d : ℝ)) •
      (Qᵀ *ᵥ (Pi.single i (1 : ℝ) - ((d : ℝ) + 1)⁻¹ • fun _ ↦ (1 : ℝ)))) a = _
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hQ_perp, smul_zero, sub_zero, Pi.smul_apply,
    smul_eq_mul]
  congr 1
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem sum_regularSimplexVec_eq_zero {d : ℕ} (Q : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    ∑ i : Fin (d + 1), regularSimplexVec Q i = 0 := by
  ext a
  rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply]
  have hcoord (i : Fin (d + 1)) :
      (regularSimplexVec Q i).ofLp a =
        Real.sqrt (((d : ℝ) + 1) / (d : ℝ)) *
          (Qᵀ *ᵥ (Pi.single i (1 : ℝ) - ((d : ℝ) + 1)⁻¹ • fun _ ↦ (1 : ℝ))) a := rfl
  simp_rw [hcoord, ← Finset.mul_sum]
  have hsum_vec :
      ∑ i : Fin (d + 1), (Pi.single i (1 : ℝ) - ((d : ℝ) + 1)⁻¹ • fun _ ↦ (1 : ℝ)) = 0 := by
    ext k
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Pi.zero_apply]
    have hsum_eq : (∑ i : Fin (d + 1), if k = i then (1 : ℝ) else 0) = 1 := by simp
    rw [hsum_eq]
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hd1]
    ring
  have hsum_mv :
      (∑ i : Fin (d + 1),
          (Qᵀ *ᵥ (Pi.single i (1 : ℝ) - ((d : ℝ) + 1)⁻¹ • fun _ ↦ (1 : ℝ))) a) =
        (Qᵀ *ᵥ ∑ i : Fin (d + 1),
          (Pi.single i (1 : ℝ) - ((d : ℝ) + 1)⁻¹ • fun _ ↦ (1 : ℝ))) a := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsum_mv, hsum_vec, Matrix.mulVec_zero, Pi.zero_apply, mul_zero]

private lemma transpose_mul_eq_one_imp_row_sq {d : ℕ} {Q : Matrix (Fin (d + 1)) (Fin d) ℝ}
    (hQ_orth : Qᵀ * Q = 1) (hQ_perp : Qᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0) (i : Fin (d + 1)) :
    ∑ a : Fin d, Q i a ^ 2 = (d : ℝ) / ((d : ℝ) + 1) := by
  let U : Matrix (Fin (d + 1)) (Option (Fin d)) ℝ := Matrix.of fun k j ↦
    match j with
    | none => (Real.sqrt ((d : ℝ) + 1))⁻¹
    | some a => Q k a
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hU_left : Uᵀ * U = 1 := by
    ext j₁ j₂
    rcases j₁ with _ | a₁ <;> rcases j₂ with _ | a₂
    · rw [Matrix.mul_apply, Matrix.one_apply_eq]
      simp only [Matrix.transpose_apply, Matrix.of_apply, U]
      have hterm : (Real.sqrt ((d : ℝ) + 1))⁻¹ * (Real.sqrt ((d : ℝ) + 1))⁻¹ =
          ((d : ℝ) + 1)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hd1_pos.le]
      simp_rw [hterm]
      simp [hd1_pos.ne']
    · have h0 := congrFun hQ_perp a₂
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, mul_one] at h0
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.transpose_apply, Matrix.of_apply, reduceCtorEq, ↓reduceIte, U]
      rw [← Finset.mul_sum, h0, mul_zero]
    · have h0 := congrFun hQ_perp a₁
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, mul_one] at h0
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.transpose_apply, Matrix.of_apply, reduceCtorEq, ↓reduceIte, U]
      rw [← Finset.sum_mul, h0, zero_mul]
    · have hq := congrFun (congrFun hQ_orth a₁) a₂
      simpa [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.one_apply] using hq
  have hcard : Fintype.card (Fin (d + 1)) = Fintype.card (Option (Fin d)) := by simp
  have hU_right : U * Uᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq (Fin (d + 1)) (Option (Fin d)) ℝ hcard).mpr hU_left
  have hii := congrFun (congrFun hU_right i) i
  rw [Matrix.mul_apply, Fintype.sum_option, Matrix.one_apply_eq] at hii
  simp only [Matrix.transpose_apply, Matrix.of_apply, U] at hii
  have hsq : (Real.sqrt ((d : ℝ) + 1))⁻¹ * (Real.sqrt ((d : ℝ) + 1))⁻¹ = ((d : ℝ) + 1)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hd1_pos.le]
  rw [hsq] at hii
  have hsum : ∑ a : Fin d, Q i a ^ 2 = ∑ a : Fin d, Q i a * Q i a :=
    Finset.sum_congr rfl fun a _ ↦ sq _
  rw [hsum]
  have hsub : ∑ a : Fin d, Q i a * Q i a = 1 - ((d : ℝ) + 1)⁻¹ := by linarith
  rw [hsub]
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := hd1_pos.ne'
  field_simp [hd1_ne]
  ring

theorem regularSimplexVec_norm_eq_one {d : ℕ} (hd : 1 ≤ d)
    {Q : Matrix (Fin (d + 1)) (Fin d) ℝ} (hQ_orth : Qᵀ * Q = 1)
    (hQ_perp : Qᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0) (i : Fin (d + 1)) :
    ‖regularSimplexVec Q i‖ = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsq : ‖regularSimplexVec Q i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (a : Fin d) :
        ‖(regularSimplexVec Q i) a‖ ^ 2 = (((d : ℝ) + 1) / (d : ℝ)) * Q i a ^ 2 := by
      rw [regularSimplexVec_apply_of_perp hQ_perp, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (by positivity)]
    simp_rw [hterm, ← Finset.mul_sum, transpose_mul_eq_one_imp_row_sq hQ_orth hQ_perp i]
    field_simp [hd_pos.ne']
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (regularSimplexVec Q i)])

theorem regularSimplexVec_cov_eq {d : ℕ} (hd : 1 ≤ d)
    {Q : Matrix (Fin (d + 1)) (Fin d) ℝ} (hQ_orth : Qᵀ * Q = 1)
    (hQ_perp : Qᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0) (a b : Fin d) :
    ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (d + 1),
        regularSimplexVec Q i a * regularSimplexVec Q i b =
      (if a = b then (1 : ℝ) else 0) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  simp_rw [regularSimplexVec_apply_of_perp hQ_perp]
  have hterm (i : Fin (d + 1)) :
      (Real.sqrt (((d : ℝ) + 1) / (d : ℝ)) * Q i a) *
          (Real.sqrt (((d : ℝ) + 1) / (d : ℝ)) * Q i b) =
        (((d : ℝ) + 1) / (d : ℝ)) * (Q i a * Q i b) := by
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by positivity)]
  simp_rw [hterm, ← Finset.mul_sum]
  have hQ_ab : ∑ i : Fin (d + 1), Q i a * Q i b = if a = b then 1 else 0 := by
    have h := congrFun (congrFun hQ_orth a) b
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  rw [hQ_ab]
  push_cast
  field_simp [hd_pos.ne']

/-- For any `d \ge 1` and any `(d + 1) × d` matrix `Q` with
orthonormal columns orthogonal to `\mathbf{1}`, `regularSimplexVec Q` is a spherical `2`-design
with `N = d + 1` directions. -/
theorem isSphericalDesignVec_regularSimplexVec {d : ℕ} (hd : 1 ≤ d)
    {Q : Matrix (Fin (d + 1)) (Fin d) ℝ} (hQ_orth : Qᵀ * Q = 1)
    (hQ_perp : Qᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0) :
    IsSphericalDesignVec 2 (regularSimplexVec Q) := by
  rw [isSphericalDesignVec_two_iff_coords hd (by omega)
    (regularSimplexVec_norm_eq_one hd hQ_orth hQ_perp)]
  exact ⟨sum_regularSimplexVec_eq_zero Q, regularSimplexVec_cov_eq hd hQ_orth hQ_perp⟩

/-- Constructive existence of the `(d + 1)`-point regular simplex `2`-design for every `d \ge 1`
via an orthonormal basis of `\mathbf{1}^\perp \subset \mathbb{R}^{d+1}`. -/
theorem exists_simplex_design (d : ℕ) (hd : 1 ≤ d) :
    ∃ u : Fin (d + 1) → EuclideanSpace ℝ (Fin d), IsSphericalDesignVec 2 u := by
  let oneVec : EuclideanSpace ℝ (Fin (d + 1)) :=
    (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm fun _ ↦ (1 : ℝ)
  have hone_ne : oneVec ≠ 0 := by
    intro h0
    have hval := congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ z 0) h0
    simp [oneVec] at hval
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hfin : Module.finrank ℝ (ℝ ∙ oneVec)ᗮ = d :=
    Submodule.finrank_orthogonal_span_singleton hone_ne
  let b := stdOrthonormalBasis ℝ (ℝ ∙ oneVec)ᗮ
  let e : Fin d ≃ Fin (Module.finrank ℝ (ℝ ∙ oneVec)ᗮ) := finCongr hfin.symm
  let Q : Matrix (Fin (d + 1)) (Fin d) ℝ :=
    Matrix.of fun i j ↦ (b (e j) : EuclideanSpace ℝ (Fin (d + 1))) i
  have hQ_orth : Qᵀ * Q = 1 := by
    ext a c
    have hinner :
        ⟪(b (e a) : EuclideanSpace ℝ (Fin (d + 1))),
          (b (e c) : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
          if a = c then (1 : ℝ) else 0 := by
      have horth := orthonormal_iff_ite.mp b.orthonormal (e a) (e c)
      simpa only [Submodule.coe_inner, e.apply_eq_iff_eq] using horth
    rw [PiLp.inner_apply] at hinner
    rw [Matrix.mul_apply, Matrix.one_apply, ← hinner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.transpose_apply, Q, Matrix.of_apply, Real.inner_apply]
  have hQ_perp : Qᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    ext a
    have hmem : (b (e a) : EuclideanSpace ℝ (Fin (d + 1))) ∈ (ℝ ∙ oneVec)ᗮ := (b (e a)).2
    have h0 : ⟪oneVec, (b (e a) : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hmem
    rw [PiLp.inner_apply] at h0
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← h0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.transpose_apply, Q, oneVec]
  exact ⟨regularSimplexVec Q, isSphericalDesignVec_regularSimplexVec hd hQ_orth hQ_perp⟩

/-- Cross-polytope spherical `3`-design consisting of the `2 d` signed standard
basis vectors `\{\pm e_i\}_{i=1}^d`. -/
def crossPolytopeVec (d : ℕ) : Fin (2 * d) → EuclideanSpace ℝ (Fin d) :=
  fun k ↦
    match (finSumFinEquiv (m := d) (n := d)).symm (Fin.cast (two_mul d) k) with
    | Sum.inl i => EuclideanSpace.single i 1
    | Sum.inr i => -EuclideanSpace.single i 1

theorem crossPolytopeVec_def (d : ℕ) (k : Fin (2 * d)) :
    crossPolytopeVec d k =
      match (finSumFinEquiv (m := d) (n := d)).symm (Fin.cast (two_mul d) k) with
      | Sum.inl i => EuclideanSpace.single i 1
      | Sum.inr i => -EuclideanSpace.single i 1 := by
  rfl

theorem crossPolytopeVec_norm_eq_one (d : ℕ) (k : Fin (2 * d)) :
    ‖crossPolytopeVec d k‖ = 1 := by
  rw [crossPolytopeVec_def]
  cases (finSumFinEquiv (m := d) (n := d)).symm (Fin.cast (two_mul d) k) <;> simp

/-- For every `d \ge 1`, the cross-polytope `\{\pm e_i\}_{i=1}^d` of
`N = 2 d` directions is a spherical `3`-design. -/
theorem isSphericalDesignVec_crossPolytopeVec {d : ℕ} (hd : 1 ≤ d) :
    IsSphericalDesignVec 3 (crossPolytopeVec d) := by
  have h2d_pos : 1 ≤ 2 * d := by omega
  have hequiv :
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
        ∑ k : Fin (2 * d), g (crossPolytopeVec d k) =
          ∑ i : Fin d, (g (EuclideanSpace.single i 1) + g (-EuclideanSpace.single i 1)) := by
    intro g
    let equiv : Fin (2 * d) ≃ Fin d ⊕ Fin d :=
      (finCongr (two_mul d)).trans finSumFinEquiv.symm
    have hsplit :
        ∑ k : Fin (2 * d), g (crossPolytopeVec d k) =
          ∑ s : Fin d ⊕ Fin d,
            g (Sum.elim (fun i ↦ EuclideanSpace.single i 1)
              (fun i ↦ -EuclideanSpace.single i 1) s) := by
      refine Fintype.sum_equiv equiv _ _ fun k ↦ ?_
      simp only [equiv, Equiv.trans_apply, finCongr_apply, crossPolytopeVec_def]
      cases (finSumFinEquiv (m := d) (n := d)).symm (Fin.cast (two_mul d) k) <;> rfl
    rw [hsplit, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    rfl
  have h2 : IsSphericalDesignVec 2 (crossPolytopeVec d) := by
    rw [isSphericalDesignVec_two_iff_coords hd h2d_pos (crossPolytopeVec_norm_eq_one d)]
    refine ⟨?_, ?_⟩
    · ext a
      rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply, hequiv (fun v ↦ v a)]
      simp
    · intro a b
      rw [hequiv (fun v ↦ v a * v b)]
      have hsingle :
          ∑ i : Fin d,
              (EuclideanSpace.single i (1 : ℝ) a * EuclideanSpace.single i (1 : ℝ) b +
                (-EuclideanSpace.single i (1 : ℝ)) a *
                  (-EuclideanSpace.single i (1 : ℝ)) b) =
            if a = b then (2 : ℝ) else 0 := by
        have hterm (i : Fin d) :
            EuclideanSpace.single i (1 : ℝ) a * EuclideanSpace.single i (1 : ℝ) b +
              (-EuclideanSpace.single i (1 : ℝ)) a * (-EuclideanSpace.single i (1 : ℝ)) b =
              2 * ((if i = a then (1 : ℝ) else 0) * (if i = b then (1 : ℝ) else 0)) := by
          simp only [PiLp.neg_apply, PiLp.single_apply, eq_comm]
          ring
        simp_rw [hterm, ← Finset.mul_sum]
        by_cases hab : a = b
        · subst hab
          have hs :
              ∑ i : Fin d, (if i = a then (1 : ℝ) else 0) * (if i = a then (1 : ℝ) else 0) = 1 := by
            have hsing :
                ∑ i : Fin d, (if i = a then (1 : ℝ) else 0) * (if i = a then (1 : ℝ) else 0) =
                  (if a = a then (1 : ℝ) else 0) * (if a = a then (1 : ℝ) else 0) :=
              Fintype.sum_eq_single a fun i hi ↦ by simp [hi]
            rw [hsing]
            simp
          rw [hs]
          norm_num
        · have h0 :
              ∑ i : Fin d, (if i = a then (1 : ℝ) else 0) * (if i = b then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              by_cases hia : i = a
              · subst hia
                simp [hab]
              · simp [hia]
          rw [h0, mul_zero, ite_eq_right_iff.mpr (fun h ↦ False.elim (hab h))]
      rw [hsingle]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
  rw [isSphericalDesignVec_iff]
  refine ⟨hd, h2d_pos, crossPolytopeVec_norm_eq_one d, fun P hP ↦ ?_⟩
  let P_even : MvPolynomial (Fin d) ℝ :=
    ∑ k ∈ Finset.filter (fun m : Fin d →₀ ℕ ↦ (∑ j : Fin d, m j) ≤ 2) P.support,
      MvPolynomial.monomial k (P.coeff k)
  let P_three : MvPolynomial (Fin d) ℝ :=
    ∑ k ∈ Finset.filter (fun m : Fin d →₀ ℕ ↦ ∑ j : Fin d, m j = 3) P.support,
      MvPolynomial.monomial k (P.coeff k)
  have hP_split : P = P_even + P_three := by
    conv_lhs => rw [P.as_sum]
    have hdisj :
        Disjoint
          (Finset.filter (fun m : Fin d →₀ ℕ ↦ (∑ j : Fin d, m j) ≤ 2) P.support)
          (Finset.filter (fun m : Fin d →₀ ℕ ↦ ∑ j : Fin d, m j = 3) P.support) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_filter] at hm1 hm2
      omega
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr (Finset.ext fun m ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hm
      have hdeg : ∑ j : Fin d, m j ≤ 3 := by
        simpa [Finsupp.sum_fintype] using (MvPolynomial.le_totalDegree hm).trans hP
      rcases Nat.lt_or_eq_of_le hdeg with hlt | heq
      · exact Or.inl ⟨hm, Nat.lt_succ_iff.mp hlt⟩
      · exact Or.inr ⟨hm, heq⟩
    · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
  have hP_even_deg : P_even.totalDegree ≤ 2 := by
    refine totalDegree_finset_sum_le _ _ fun k hk ↦ ?_
    have hk_le : (∑ j : Fin d, k j) ≤ 2 := (Finset.mem_filter.mp hk).2
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    simpa [Finsupp.sum_fintype] using hk_le
  have hP_even_eq := (h2.integral_eq_avg P_even hP_even_deg).symm
  have hP_three_odd : ∀ v : EuclideanSpace ℝ (Fin d),
      MvPolynomial.eval (fun j ↦ (-v) j) P_three =
        -MvPolynomial.eval (fun j ↦ v j) P_three := by
    intro v
    simp only [P_three, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk3 : ∑ j : Fin d, k j = 3 := (Finset.mem_filter.mp hk).2
    have hhom : (MvPolynomial.monomial k (P.coeff k)).IsHomogeneous 3 :=
      MvPolynomial.isHomogeneous_monomial (P.coeff k) (by
        change ∑ i ∈ k.support, k i = 3
        rw [← hk3]
        exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
          Finsupp.notMem_support_iff.mp hi)
    have hev : (fun j : Fin d ↦ (-v) j) = (-1 : ℝ) • fun j ↦ v j := by ext j; simp
    rw [hev, MvPolynomial.IsHomogeneous.eval_smul hhom]
    norm_num
  have hsum_three_zero :
      ∑ k : Fin (2 * d), MvPolynomial.eval (fun j ↦ crossPolytopeVec d k j) P_three = 0 := by
    rw [hequiv fun v ↦ MvPolynomial.eval (fun j ↦ v j) P_three]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hP_three_odd, add_neg_cancel]
  have hint_three_zero :
      ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) P_three
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 0 := by
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ MvPolynomial.eval (fun j ↦ v j) P_three
    have hg_cont : Continuous g := by
      have heq_g : g = fun v : EuclideanSpace ℝ (Fin d) ↦
          ∑ k ∈ Finset.filter (fun m : Fin d →₀ ℕ ↦ ∑ j : Fin d, m j = 3) P.support,
            P.coeff k * ∏ j ∈ k.support, v j ^ k j := by
        ext v
        simp only [g, P_three, map_sum, MvPolynomial.eval_monomial, Finsupp.prod]
      rw [heq_g]
      refine continuous_finsetSum _ fun k _ ↦ continuous_const.mul
        (continuous_finsetProd _ fun j _ ↦
          ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.pow _))
    exact integral_odd_uniformSphereMeasure hg_cont hP_three_odd
  have hint_split :
      ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) P
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
        ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) P_even
              ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) +
          ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
              MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) P_three
                ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
    have hi1 :
        Integrable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) P_even)
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
      ((MvPolynomial.sphereEval P_even).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).congr
        (Filter.Eventually.of_forall fun v ↦ MvPolynomial.sphereEval_apply P_even v)
    have hi2 :
        Integrable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) P_three)
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
      ((MvPolynomial.sphereEval P_three).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).congr
        (Filter.Eventually.of_forall fun v ↦ MvPolynomial.sphereEval_apply P_three v)
    simp_rw [hP_split, map_add]
    exact integral_add hi1 hi2
  rw [hint_split, hint_three_zero, add_zero, ← hP_even_eq]
  simp_rw [hP_split, map_add, Finset.sum_add_distrib, hsum_three_zero, add_zero]

end ExplicitDesigns

end Papers.arxiv_2610_24373
