module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Tom Needham, Nathan
   Willey, "Certifiably Correct Fréchet Means in Orbit Spaces", arXiv:2610.24191 (v2),
   https://arxiv.org/abs/2610.24191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24191.CaseStudy

import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.RandomMatrix.GaussianComparison
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Distributions.MatrixNormal.Basic

/-!
# Tightness of the Sign-Invariant Fréchet Mean SDP: Claim II

This file proves Claim II of Section 5 (`CaseStudy.tex`) of Mixon, Needham, and Willey,
*Certifiably Correct Fréchet Means in Orbit Spaces* (`arXiv:2610.24191v2`), under standard Lean
axioms:

* **Claim II (`claimII_not_aligned_prob_gt`)**: curse of dimensionality for alignment via
  sign-reversal symmetry, exact 2nd/4th moments, Paley–Zygmund, and `⌊n / 2⌋` disjoint pairs.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2610_24191

open Filter MeasureTheory ProbabilityTheory
open TauCeti.Probability (stdGaussianMatrix)
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology

section ClaimII

private lemma integral_pow_odd_gaussianReal_zero_one (m : ℕ) :
    ∫ t : ℝ, t ^ (2 * m + 1) ∂gaussianReal 0 1 = 0 := by
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 m
  simpa [centralMoment] using h

private lemma integral_pow_le_four_gaussianReal_zero_one {k : ℕ} (hk : k ≤ 4) :
    ∫ t : ℝ, t ^ k ∂gaussianReal 0 1 =
      if k = 0 then 1 else if k = 2 then 1 else if k = 4 then 3 else 0 := by
  rcases k with _ | _ | _ | _ | _ | k
  · simp
  · simp
  · simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  · simpa using integral_pow_odd_gaussianReal_zero_one 1
  · simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  · omega

private lemma integral_prod_pow_pi_gaussianReal (d : ℕ) (p : Fin d → ℕ) :
    ∫ z : Fin d → ℝ, (∏ k : Fin d, z k ^ (p k)) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      ∏ k : Fin d, ∫ t : ℝ, t ^ (p k) ∂gaussianReal 0 1 := by
  let γd := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hindep : iIndepFun (fun k (z : Fin d → ℝ) ↦ z k) γd :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hcomp := ProbabilityTheory.iIndepFun.integral_fun_prod_comp hindep
    (f := fun k (t : ℝ) ↦ t ^ (p k))
    (fun k ↦ (measurable_pi_apply k).aemeasurable)
    (fun k ↦ (continuous_pow (p k)).measurable.aestronglyMeasurable)
  rw [hcomp]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) k
  exact (integral_map hmp.measurable.aemeasurable
    (continuous_pow (p k)).aestronglyMeasurable).symm.trans (by rw [hmp.map_eq])

private lemma prod_pow_ite_one {d : ℕ} (z : Fin d → ℝ) (q : Fin d) :
    (∏ k : Fin d, z k ^ (if q = k then 1 else 0)) = z q := by
  rw [Finset.prod_eq_single q (fun k _ hk ↦ by simp [hk.symm])
    (fun h ↦ absurd (Finset.mem_univ q) h)]
  simp

private lemma integral_mul_two_pi_gaussianReal (d : ℕ) (a b : Fin d) :
    ∫ z : Fin d → ℝ, z a * z b ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      if a = b then 1 else 0 := by
  let p : Fin d → ℕ := fun k ↦ (if a = k then 1 else 0) + (if b = k then 1 else 0)
  have hprod : ∀ z : Fin d → ℝ, z a * z b = ∏ k : Fin d, z k ^ (p k) := fun z ↦ by
    simp only [p, pow_add, Finset.prod_mul_distrib, prod_pow_ite_one]
  simp_rw [hprod, integral_prod_pow_pi_gaussianReal]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), Finset.prod_eq_single a]
    · have hp : p a = 2 := by simp [p]
      rw [hp, integral_pow_le_four_gaussianReal_zero_one (by omega)]; simp
    · intro k _ hk
      have hp : p k = 0 := by simp [p, hk.symm]
      rw [hp]; simp
    · intro h; exact absurd (Finset.mem_univ a) h
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hab h))]
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    have hp : p a = 1 := by simp [p, Ne.symm hab]
    rw [hp, integral_pow_le_four_gaussianReal_zero_one (by omega)]; simp

private lemma integral_mul_sq_sq_pi_gaussianReal (d : ℕ) (u v : Fin d) :
    ∫ z : Fin d → ℝ, z u ^ 2 * z v ^ 2 ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      if u = v then 3 else 1 := by
  let p : Fin d → ℕ := fun k ↦ (if u = k then 2 else 0) + (if v = k then 2 else 0)
  have hprod : ∀ z : Fin d → ℝ, z u ^ 2 * z v ^ 2 = ∏ k : Fin d, z k ^ (p k) := fun z ↦ by
    simp only [p, pow_add, Finset.prod_mul_distrib]
    have hsq (q : Fin d) : (∏ k : Fin d, z k ^ (if q = k then 2 else 0)) = z q ^ 2 := by
      rw [Finset.prod_eq_single q (fun k _ hk ↦ by simp [hk.symm])
        (fun h ↦ absurd (Finset.mem_univ q) h)]
      simp
    rw [hsq u, hsq v]
  simp_rw [hprod, integral_prod_pow_pi_gaussianReal]
  by_cases huv : u = v
  · subst huv
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), Finset.prod_eq_single u]
    · have hp : p u = 4 := by simp [p]
      rw [hp, integral_pow_le_four_gaussianReal_zero_one (by omega)]; simp
    · intro k _ hk
      have hp : p k = 0 := by simp [p, hk.symm]
      rw [hp]; simp
    · intro h; exact absurd (Finset.mem_univ u) h
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (huv h))]
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ∫ t : ℝ, t ^ (p k) ∂gaussianReal 0 1)
      (Finset.mem_univ u)]
    have hrest : (∏ k ∈ Finset.univ.erase u, ∫ t : ℝ, t ^ (p k) ∂gaussianReal 0 1) =
        ∫ t : ℝ, t ^ (p v) ∂gaussianReal 0 1 := by
      rw [Finset.prod_eq_single v]
      · intro k hk hkv
        have hku : k ≠ u := (Finset.mem_erase.mp hk).1
        have hp : p k = 0 := by simp [p, hku.symm, hkv.symm]
        rw [hp]; simp
      · intro hv_not
        exact False.elim (hv_not (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩))
    have hpu : p u = 2 := by simp [p, Ne.symm huv]
    have hpv : p v = 2 := by simp [p, huv]
    rw [hrest, hpu, hpv, integral_pow_le_four_gaussianReal_zero_one (by omega)]; simp

private lemma integral_mul_four_pi_gaussianReal (d : ℕ) (a b c e : Fin d) :
    ∫ z : Fin d → ℝ, z a * z b * z c * z e
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      (if a = b ∧ c = e then (1 : ℝ) else 0) + (if a = c ∧ b = e then 1 else 0) +
        (if a = e ∧ b = c then 1 else 0) := by
  by_cases hP : (a = b ∧ c = e) ∨ (a = c ∧ b = e) ∨ (a = e ∧ b = c)
  · rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hfn : (fun z : Fin d → ℝ ↦ z a * z a * z c * z c) = fun z ↦ z a ^ 2 * z c ^ 2 := by
        funext z; ring
      rw [hfn, integral_mul_sq_sq_pi_gaussianReal]
      by_cases hac : a = c
      · subst hac; norm_num
      · simp [hac]
    · have hfn : (fun z : Fin d → ℝ ↦ z a * z b * z a * z b) = fun z ↦ z a ^ 2 * z b ^ 2 := by
        funext z; ring
      rw [hfn, integral_mul_sq_sq_pi_gaussianReal]
      by_cases hab : a = b
      · subst hab; norm_num
      · simp [hab, Ne.symm hab]
    · have hfn : (fun z : Fin d → ℝ ↦ z a * z b * z b * z a) = fun z ↦ z a ^ 2 * z b ^ 2 := by
        funext z; ring
      rw [hfn, integral_mul_sq_sq_pi_gaussianReal]
      by_cases hab : a = b
      · subst hab; norm_num
      · simp [hab, Ne.symm hab]
  · have hnot1 : ¬(a = b ∧ c = e) := fun h ↦ hP (Or.inl h)
    have hnot2 : ¬(a = c ∧ b = e) := fun h ↦ hP (Or.inr (Or.inl h))
    have hnot3 : ¬(a = e ∧ b = c) := fun h ↦ hP (Or.inr (Or.inr h))
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot1 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot2 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot3 h))]
    let p : Fin d → ℕ := fun k ↦
      (if a = k then 1 else 0) + (if b = k then 1 else 0) +
        (if c = k then 1 else 0) + (if e = k then 1 else 0)
    have hprod : ∀ z : Fin d → ℝ, z a * z b * z c * z e = ∏ k : Fin d, z k ^ (p k) := fun z ↦ by
      simp only [p, pow_add, Finset.prod_mul_distrib, prod_pow_ite_one]
    simp_rw [hprod, integral_prod_pow_pi_gaussianReal]
    have hex : ∃ k : Fin d, p k = 1 := by
      by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hae : a = e
      · exact False.elim (hnot1 ⟨hab, hac.symm.trans hae⟩)
      · subst hab hac; exact ⟨e, by simp [p, hae]⟩
      · subst hab hae; exact ⟨c, by simp [p, hac]⟩
      · subst hab; exact ⟨c, by simp [p, hac, Ne.symm (fun h ↦ hnot1 ⟨rfl, h⟩)]⟩
      · subst hac hae; exact ⟨b, by simp [p, hab]⟩
      · subst hac; exact ⟨b, by simp [p, hab, Ne.symm (fun h ↦ hnot2 ⟨rfl, h⟩)]⟩
      · subst hae; exact ⟨b, by simp [p, hab, Ne.symm (fun h ↦ hnot3 ⟨rfl, h⟩)]⟩
      · exact ⟨a, by simp [p, Ne.symm hab, Ne.symm hac, Ne.symm hae]⟩
    obtain ⟨k, hk⟩ := hex
    have hz : (∏ j : Fin d, ∫ t : ℝ, t ^ (p j) ∂gaussianReal 0 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k)
        (by rw [hk, integral_pow_le_four_gaussianReal_zero_one (by omega)]; simp)
    linarith

private noncomputable def pairLeftVec (d : ℕ) (u : Fin (d + d) → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun a : Fin d ↦ u (Fin.castAdd d a))

private noncomputable def pairRightVec (d : ℕ) (u : Fin (d + d) → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun a : Fin d ↦ u (Fin.natAdd d a))

private noncomputable def pairSampleVec (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (u : Fin (d + d) → ℝ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (x + σ • pairLeftVec d u, x + σ • pairRightVec d u)

private lemma pairInner_eq_sum (d : ℕ) (u : Fin (d + d) → ℝ) :
    ⟪pairLeftVec d u, pairRightVec d u⟫_ℝ =
      ∑ k : Fin d, u (Fin.castAdd d k) * u (Fin.natAdd d k) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, pairLeftVec, pairRightVec, WithLp.ofLp_toLp]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma measurePreserving_singleGaussianSample (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    MeasurePreserving (fun g : Fin d → ℝ ↦ x + σ • WithLp.toLp 2 g)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
      (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  let ν := multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
  let γd := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hmap : γd.map (fun g : Fin d → ℝ ↦ x + σ • WithLp.toLp 2 g) = ν := by
    have h1 : γd.map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin d)) :=
      map_pi_eq_stdGaussian
    have h2 : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ x + σ • z) = ν := by
      simpa [ν, multivariateGaussian_zero_one] using
        TauCeti.Probability.map_add_smul_multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one x σ
    rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  exact ⟨by fun_prop, hmap⟩

private lemma measurePreserving_splitPair (d : ℕ) :
    MeasurePreserving
      (fun u : Fin (d + d) → ℝ ↦
        (fun a : Fin d ↦ u (Fin.castAdd d a), fun a : Fin d ↦ u (Fin.natAdd d a)))
      (Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1)
      ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) := by
  have hcomp := (measurePreserving_sumPiEquivProdPi
    (fun _ : Fin d ⊕ Fin d ↦ gaussianReal 0 1)).comp
    (((measurePreserving_piCongrLeft (fun _ : Fin (d + d) ↦ gaussianReal 0 1)
      finSumFinEquiv).symm
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv)).comp
      (MeasurePreserving.id (Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1)))
  convert hcomp using 1
  funext u
  ext a <;> simp [MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
    MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]

private lemma measurePreserving_pairSampleVec (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    MeasurePreserving (pairSampleVec d x σ)
      (Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1)
      ((multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).prod
        (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))) := by
  have hsingle := measurePreserving_singleGaussianSample d x σ
  exact (hsingle.prod hsingle).comp (measurePreserving_splitPair d)

private lemma inner_pairSampleVec (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1)
    (σ : ℝ) (u : Fin (d + d) → ℝ) :
    ⟪(pairSampleVec d x σ u).1, (pairSampleVec d x σ u).2⟫_ℝ =
      1 + σ * (⟪pairLeftVec d u, x⟫_ℝ + ⟪x, pairRightVec d u⟫_ℝ) +
        σ ^ 2 * ⟪pairLeftVec d u, pairRightVec d u⟫_ℝ := by
  dsimp only [pairSampleVec]
  have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  rw [inner_add_left, inner_add_right, inner_add_right, hxx,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
  ring

private lemma measurePreserving_constMul_gaussianReal (c : ℝ) (hc : c ^ 2 = 1) :
    MeasurePreserving (fun t : ℝ ↦ c * t) (gaussianReal 0 1) (gaussianReal 0 1) := by
  refine ⟨measurable_const.mul measurable_id, ?_⟩
  have h := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 0 c
  have h0 : (fun x : ℝ ↦ 0 + c * x) = fun x ↦ c * x := by funext x; ring
  have h1 : NNReal.mk (c ^ 2) (sq_nonneg c) * 1 = 1 := by ext; simp [hc]
  have h2 : 0 + c * 0 = (0 : ℝ) := by ring
  rwa [h0, h2, h1] at h

private lemma measurePreserving_neg_pi (m : ℕ) :
    MeasurePreserving (fun u : Fin m → ℝ ↦ fun k ↦ -u k)
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
  refine ⟨by fun_prop, ?_⟩
  have hneg := measurePreserving_constMul_gaussianReal (-1) (by norm_num)
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin m ↦ gaussianReal 0 1)
    (f := fun _ (t : ℝ) ↦ (-1 : ℝ) * t) (fun _ ↦ hneg.aemeasurable)
  simp_rw [hneg.map_eq, neg_one_mul] at hpi
  exact hpi

private noncomputable def negLeftFin (d : ℕ) (u : Fin (d + d) → ℝ) : Fin (d + d) → ℝ :=
  fun k ↦ (if (finSumFinEquiv.symm k).isLeft then (-1 : ℝ) else 1) * u k

private lemma measurePreserving_negLeftFin (d : ℕ) :
    MeasurePreserving (negLeftFin d)
      (Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1) := by
  refine ⟨measurable_pi_iff.mpr fun k ↦ measurable_const.mul (measurable_pi_apply k), ?_⟩
  let c : Fin (d + d) → ℝ := fun k ↦ if (finSumFinEquiv.symm k).isLeft then -1 else 1
  have hc : ∀ k, c k ^ 2 = 1 := fun k ↦ by
    by_cases hk : (finSumFinEquiv.symm k).isLeft <;> simp [c, hk]
  have hmp : ∀ k, MeasurePreserving (fun t : ℝ ↦ c k * t) (gaussianReal 0 1) (gaussianReal 0 1) :=
    fun k ↦ measurePreserving_constMul_gaussianReal (c k) (hc k)
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin (d + d) ↦ gaussianReal 0 1)
    (f := fun k (t : ℝ) ↦ c k * t) (fun k ↦ (hmp k).aemeasurable)
  simp_rw [fun k ↦ (hmp k).map_eq] at hpi
  exact hpi

private lemma continuous_withLp_reindex {d : ℕ} {ι : Type*} (f : Fin d → ι) :
    Continuous (fun u : ι → ℝ ↦ WithLp.toLp 2 (fun a : Fin d ↦ u (f a))) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
    (continuous_pi fun a ↦ continuous_apply (f a))

private lemma pair_quadrant_prob_ge (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1)
    (σ : ℝ) :
    (1 / 4 : ℝ) * (Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1).real
        {u | 1 < (σ ^ 2 * ⟪pairLeftVec d u, pairRightVec d u⟫_ℝ) ^ 2} ≤
      ((multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).prod
        (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))).real
        {p | ⟪p.1, p.2⟫_ℝ < 0} := by
  let γ₂d := Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1
  let W : (Fin (d + d) → ℝ) → ℝ :=
    fun u ↦ σ * (⟪pairLeftVec d u, x⟫_ℝ + ⟪x, pairRightVec d u⟫_ℝ)
  let Z : (Fin (d + d) → ℝ) → ℝ :=
    fun u ↦ σ ^ 2 * ⟪pairLeftVec d u, pairRightVec d u⟫_ℝ
  have hcontL : Continuous (pairLeftVec d) := continuous_withLp_reindex (Fin.castAdd d)
  have hcontR : Continuous (pairRightVec d) := continuous_withLp_reindex (Fin.natAdd d)
  have hcontW : Continuous W := continuous_const.mul
    ((hcontL.inner continuous_const).add (continuous_const.inner hcontR))
  have hcontZ : Continuous Z := continuous_const.mul (hcontL.inner hcontR)
  have hS : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      ⟪p.1, p.2⟫_ℝ < 0} :=
    isOpen_lt (continuous_fst.inner continuous_snd) continuous_const |>.measurableSet
  have hmp_pair := measurePreserving_pairSampleVec d x σ
  simp_rw [Measure.real]
  rw [← hmp_pair.measure_preimage hS.nullMeasurableSet]
  change (1 / 4 : ℝ) * γ₂d.real {u | 1 < Z u ^ 2} ≤
    γ₂d.real {u | ⟪(pairSampleVec d x σ u).1, (pairSampleVec d x σ u).2⟫_ℝ < 0}
  have hsub1 : {u | W u ≤ 0 ∧ Z u < -1} ⊆
      {u | ⟪(pairSampleVec d x σ u).1, (pairSampleVec d x σ u).2⟫_ℝ < 0} := by
    intro u ⟨hW, hZ⟩
    rw [Set.mem_ofPred_eq, inner_pairSampleVec d x hx σ u]
    change 1 + W u + Z u < 0
    linarith
  have hsymW : γ₂d.real {u | 0 ≤ W u ∧ Z u < -1} = γ₂d.real {u | W u ≤ 0 ∧ Z u < -1} := by
    have hmeasA : MeasurableSet {u | W u ≤ 0 ∧ Z u < -1} :=
      (isClosed_le hcontW continuous_const).measurableSet.inter
        (isOpen_lt hcontZ continuous_const).measurableSet
    have hpre : (fun u : Fin (d + d) → ℝ ↦ fun k ↦ -u k) ⁻¹' {u | W u ≤ 0 ∧ Z u < -1} =
        {u | 0 ≤ W u ∧ Z u < -1} := by
      ext u
      have hWu : W (fun k ↦ -u k) = -W u := by
        simp only [W, show pairLeftVec d (fun k ↦ -u k) = -pairLeftVec d u from rfl,
          show pairRightVec d (fun k ↦ -u k) = -pairRightVec d u from rfl,
          inner_neg_left, inner_neg_right]; ring
      have hZu : Z (fun k ↦ -u k) = Z u := by
        simp only [Z, show pairLeftVec d (fun k ↦ -u k) = -pairLeftVec d u from rfl,
          show pairRightVec d (fun k ↦ -u k) = -pairRightVec d u from rfl,
          inner_neg_left, inner_neg_right, neg_neg]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hWu, hZu, neg_nonpos]
    exact congrArg ENNReal.toReal (by
      change (Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1) {u | 0 ≤ W u ∧ Z u < -1} =
        (Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1) {u | W u ≤ 0 ∧ Z u < -1}
      rw [← hpre]; exact (measurePreserving_neg_pi (d +
        d)).measure_preimage hmeasA.nullMeasurableSet)
  have hZ_lt : γ₂d.real {u | Z u < -1} ≤ 2 * γ₂d.real {u | W u ≤ 0 ∧ Z u < -1} := by
    have hsub : {u | Z u < -1} ⊆ {u | W u ≤ 0 ∧ Z u < -1} ∪ {u | 0 ≤ W u ∧ Z u < -1} := by
      intro u hu
      rcases le_total (W u) 0 with hW | hW
      · exact Or.inl ⟨hW, hu⟩
      · exact Or.inr ⟨hW, hu⟩
    calc γ₂d.real {u | Z u < -1}
        ≤ γ₂d.real ({u | W u ≤ 0 ∧ Z u < -1} ∪ {u | 0 ≤ W u ∧ Z u < -1}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ γ₂d.real {u | W u ≤ 0 ∧ Z u < -1} + γ₂d.real {u | 0 ≤ W u ∧ Z u < -1} :=
          measureReal_union_le _ _
      _ = 2 * γ₂d.real {u | W u ≤ 0 ∧ Z u < -1} := by rw [hsymW]; ring
  have hsymZ : γ₂d.real {u | 1 < Z u} = γ₂d.real {u | Z u < -1} := by
    have hmeasB : MeasurableSet {u | Z u < -1} :=
      (isOpen_lt hcontZ continuous_const).measurableSet
    have hpre : negLeftFin d ⁻¹' {u | Z u < -1} = {u | 1 < Z u} := by
      ext u
      have hL : pairLeftVec d (negLeftFin d u) = -pairLeftVec d u := by
        ext a; simp only [pairLeftVec, negLeftFin, WithLp.ofLp_toLp]
        rw [finSumFinEquiv_symm_apply_castAdd]; simp
      have hR : pairRightVec d (negLeftFin d u) = pairRightVec d u := by
        ext a; simp only [pairRightVec, negLeftFin, WithLp.ofLp_toLp]
        rw [finSumFinEquiv_symm_apply_natAdd]; simp
      have hZu : Z (negLeftFin d u) = -Z u := by
        simp only [Z, hL, hR, inner_neg_left]; ring
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hZu]
      constructor <;> intro h <;> linarith
    exact congrArg ENNReal.toReal (by
      change (Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1) {u | 1 < Z u} =
        (Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1) {u | Z u < -1}
      rw [← hpre]; exact (measurePreserving_negLeftFin d).measure_preimage hmeasB.nullMeasurableSet)
  have hZ_sq : γ₂d.real {u | 1 < Z u ^ 2} ≤ 2 * γ₂d.real {u | Z u < -1} := by
    have hsub : {u | 1 < Z u ^ 2} ⊆ {u | Z u < -1} ∪ {u | 1 < Z u} := by
      intro u hu
      dsimp only [Set.mem_ofPred_eq] at hu
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
      have hsq : Z u ^ 2 ≤ 1 := by nlinarith
      linarith
    calc γ₂d.real {u | 1 < Z u ^ 2}
        ≤ γ₂d.real ({u | Z u < -1} ∪ {u | 1 < Z u}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ γ₂d.real {u | Z u < -1} + γ₂d.real {u | 1 < Z u} := measureReal_union_le _ _
      _ = 2 * γ₂d.real {u | Z u < -1} := by rw [hsymZ]; ring
  have hmono := measureReal_mono hsub1 (measure_ne_top γ₂d _)
  linarith

private lemma holderTriple_coe_884 :
    ENNReal.HolderTriple ((8 : ℝ≥0) : ℝ≥0∞) ((8 : ℝ≥0) : ℝ≥0∞) ((4 : ℝ≥0) : ℝ≥0∞) := by
  refine ⟨?_⟩
  simp only [← ENNReal.coe_inv (by norm_num : (8 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
  congr 1; norm_num

private lemma holderTriple_coe_442 :
    ENNReal.HolderTriple ((4 : ℝ≥0) : ℝ≥0∞) ((4 : ℝ≥0) : ℝ≥0∞) ((2 : ℝ≥0) : ℝ≥0∞) := by
  refine ⟨?_⟩
  simp only [← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
  congr 1; norm_num

private lemma memLp_coord_pi_gaussianReal {ι : Type*} [Fintype ι] (k : ι) (p : ℝ≥0) :
    MemLp (fun u : ι → ℝ ↦ u k) p (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let γ := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hlaw : HasLaw (fun u : ι → ℝ ↦ u k) (gaussianReal 0 1) γ :=
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k).hasLaw
  have hsubG : HasSubgaussianMGF (fun u : ι → ℝ ↦ u k) 1 γ := by
    refine (HasSubgaussianMGF.id_map_iff hlaw.aemeasurable).mp ?_
    rw [hlaw.map_eq]
    exact ⟨fun t ↦ by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t,
      fun t ↦ by simp [mgf_id_gaussianReal]⟩
  exact hsubG.memLp p

private lemma memLp_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} {p : ℝ≥0∞} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert has
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma memLp_pairInner_sq (d : ℕ) :
    MemLp (fun u : Fin (d + d) → ℝ ↦ ⟪pairLeftVec d u, pairRightVec d u⟫_ℝ ^ 2)
      2 (Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1) := by
  let γ₂d := Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1
  have hinner : MemLp (fun u : Fin (d + d) → ℝ ↦ ⟪pairLeftVec d u, pairRightVec d u⟫_ℝ)
      ((4 : ℝ≥0) : ℝ≥0∞) γ₂d := by
    simp_rw [pairInner_eq_sum]
    refine memLp_finset_sum' Finset.univ fun k _ ↦ ?_
    exact MemLp.fun_mul (hpqr := holderTriple_coe_884)
      (memLp_coord_pi_gaussianReal (Fin.castAdd d k) 8)
      (memLp_coord_pi_gaussianReal (Fin.natAdd d k) 8)
  have hsq : (fun u : Fin (d + d) → ℝ ↦ ⟪pairLeftVec d u, pairRightVec d u⟫_ℝ ^ 2) =
      fun u ↦ ⟪pairLeftVec d u, pairRightVec d u⟫_ℝ *
        ⟪pairLeftVec d u, pairRightVec d u⟫_ℝ := by funext u; ring
  rw [hsq]
  exact MemLp.fun_mul (hpqr := holderTriple_coe_442) hinner hinner

private lemma integral_pairInner_sq (d : ℕ) :
    ∫ u : Fin (d + d) → ℝ, ⟪pairLeftVec d u, pairRightVec d u⟫_ℝ ^ 2
        ∂(Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1) = (d : ℝ) := by
  let γ₂d := Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1
  let γd := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hsplit := measurePreserving_splitPair d
  have hdot : ∀ u : Fin (d + d) → ℝ,
      ⟪pairLeftVec d u, pairRightVec d u⟫_ℝ ^ 2 =
        (∑ k : Fin d, u (Fin.castAdd d k) * u (Fin.natAdd d k)) ^ 2 := fun u ↦ by
    rw [pairInner_eq_sum]
  have hint_prod : Integrable
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ (∑ k : Fin d, p.1 k * p.2 k) ^ 2) (γd.prod γd) := by
    rw [← hsplit.map_eq, integrable_map_measure (by fun_prop) hsplit.aemeasurable]
    exact ((memLp_pairInner_sq d).integrable one_le_two).congr (ae_of_all _ hdot)
  have hmap_eq : ∫ u : Fin (d + d) → ℝ, ⟪pairLeftVec d u, pairRightVec d u⟫_ℝ ^ 2 ∂γ₂d =
      ∫ p : (Fin d → ℝ) × (Fin d → ℝ), (∑ k : Fin d, p.1 k * p.2 k) ^ 2 ∂(γd.prod γd) := by
    rw [← hsplit.map_eq, integral_map hsplit.aemeasurable (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ hdot)
  rw [hmap_eq, integral_prod _ hint_prod]
  have hint2 : ∀ k l : Fin d, Integrable (fun u₂ : Fin d → ℝ ↦ u₂ k * u₂ l) γd := fun k l ↦
    (MemLp.fun_mul (hpqr := holderTriple_coe_442)
      (memLp_coord_pi_gaussianReal k 4) (memLp_coord_pi_gaussianReal l 4)).integrable one_le_two
  have hinner : ∀ u₁ : Fin d → ℝ,
      ∫ u₂ : Fin d → ℝ, (∑ k : Fin d, u₁ k * u₂ k) ^ 2 ∂γd = ∑ k : Fin d, u₁ k ^ 2 := by
    intro u₁
    have hexp : (fun u₂ : Fin d → ℝ ↦ (∑ k : Fin d, u₁ k * u₂ k) ^ 2) =
        fun u₂ ↦ ∑ k : Fin d, ∑ l : Fin d, (u₁ k * u₁ l) * (u₂ k * u₂ l) := by
      funext u₂; rw [sq]; simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hexp, integral_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l _ ↦ (hint2 k l).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ (hint2 k l).const_mul _]
    dsimp only [γd]
    simp_rw [integral_const_mul, integral_mul_two_pi_gaussianReal]
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk.symm])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp [sq]
  simp_rw [hinner]
  rw [integral_finsetSum _ fun k _ ↦
    (by simpa using memLp_coord_pi_gaussianReal k (2 : ℝ≥0) :
      MemLp (fun u₁ : Fin d → ℝ ↦ u₁ k) 2 γd).integrable_sq]
  have hsq : ∀ k : Fin d, ∫ u₁ : Fin d → ℝ, u₁ k ^ 2 ∂γd = 1 := fun k ↦ by
    dsimp only [γd]
    rw [show (fun u₁ : Fin d → ℝ ↦ u₁ k ^ 2) = fun u₁ ↦ u₁ k * u₁ k by funext u₁; ring,
      integral_mul_two_pi_gaussianReal]
    simp
  simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma sum_pair_eq_filter {d : ℕ} (g : Fin d → Fin d → ℝ) :
    (∑ a : Fin d, ∑ b : Fin d, g a b * (if a = b then (1 : ℝ) else 0)) = ∑ a : Fin d, g a a :=
  Finset.sum_congr rfl fun a _ ↦ by
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb.symm])
      (fun h ↦ absurd (Finset.mem_univ a) h)]
    simp

private lemma integral_pairInner_pow_four (d : ℕ) :
    ∫ u : Fin (d + d) → ℝ, ⟪pairLeftVec d u, pairRightVec d u⟫_ℝ ^ 4
        ∂(Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1) =
      3 * (d : ℝ) * ((d : ℝ) + 2) := by
  let γ₂d := Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1
  let γd := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hsplit := measurePreserving_splitPair d
  have hdot : ∀ u : Fin (d + d) → ℝ,
      ⟪pairLeftVec d u, pairRightVec d u⟫_ℝ ^ 4 =
        (∑ k : Fin d, u (Fin.castAdd d k) * u (Fin.natAdd d k)) ^ 4 := fun u ↦ by
    rw [pairInner_eq_sum]
  have hint_prod : Integrable
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ (∑ k : Fin d, p.1 k * p.2 k) ^ 4) (γd.prod γd) := by
    rw [← hsplit.map_eq, integrable_map_measure (by fun_prop) hsplit.aemeasurable]
    exact ((memLp_pairInner_sq d).integrable_sq.congr
      (ae_of_all _ fun u ↦ by ring)).congr (ae_of_all _ hdot)
  have hmap_eq : ∫ u : Fin (d + d) → ℝ, ⟪pairLeftVec d u, pairRightVec d u⟫_ℝ ^ 4 ∂γ₂d =
      ∫ p : (Fin d → ℝ) × (Fin d → ℝ), (∑ k : Fin d, p.1 k * p.2 k) ^ 4 ∂(γd.prod γd) := by
    rw [← hsplit.map_eq, integral_map hsplit.aemeasurable (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ hdot)
  rw [hmap_eq, integral_prod _ hint_prod]
  have hint4 : ∀ k₁ k₂ k₃ k₄ : Fin d,
      Integrable (fun u₂ : Fin d → ℝ ↦ u₂ k₁ * u₂ k₂ * u₂ k₃ * u₂ k₄) γd := fun k₁ k₂ k₃ k₄ ↦
    (MemLp.fun_mul (hpqr := holderTriple_coe_442)
      (MemLp.fun_mul (hpqr := holderTriple_coe_884)
        (memLp_coord_pi_gaussianReal k₁ 8) (memLp_coord_pi_gaussianReal k₂ 8))
      (MemLp.fun_mul (hpqr := holderTriple_coe_884)
        (memLp_coord_pi_gaussianReal k₃ 8) (memLp_coord_pi_gaussianReal k₄ 8))).integrable
      one_le_two |>.congr (ae_of_all _ fun u₂ ↦ by ring)
  have hinner : ∀ u₁ : Fin d → ℝ,
      ∫ u₂ : Fin d → ℝ, (∑ k : Fin d, u₁ k * u₂ k) ^ 4 ∂γd =
        3 * ∑ k : Fin d, ∑ l : Fin d, u₁ k ^ 2 * u₁ l ^ 2 := by
    intro u₁
    have hexp : (fun u₂ : Fin d → ℝ ↦ (∑ k : Fin d, u₁ k * u₂ k) ^ 4) =
        fun u₂ ↦ ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d, ∑ k₄ : Fin d,
          (u₁ k₁ * u₁ k₂ * u₁ k₃ * u₁ k₄) * (u₂ k₁ * u₂ k₂ * u₂ k₃ * u₂ k₄) := by
      funext u₂
      have h2 : (∑ k : Fin d, u₁ k * u₂ k) ^ 2 =
          ∑ a : Fin d, ∑ b : Fin d, (u₁ a * u₂ a) * (u₁ b * u₂ b) := by
        rw [sq]; simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [show (∑ k : Fin d, u₁ k * u₂ k) ^ 4 =
          (∑ k : Fin d, u₁ k * u₂ k) ^ 2 * (∑ k : Fin d, u₁ k * u₂ k) ^ 2 by ring, h2]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
        Finset.sum_congr rfl fun k₃ _ ↦ Finset.sum_congr rfl fun k₄ _ ↦ by ring
    rw [hexp, integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦
      integrable_finsetSum _ fun k₃ _ ↦ integrable_finsetSum _ fun k₄ _ ↦
        (hint4 k₁ k₂ k₃ k₄).const_mul _]
    have hsum : (∑ k₁ : Fin d, ∫ u₂ : Fin d → ℝ,
          ∑ k₂ : Fin d, ∑ k₃ : Fin d, ∑ k₄ : Fin d,
            (u₁ k₁ * u₁ k₂ * u₁ k₃ * u₁ k₄) * (u₂ k₁ * u₂ k₂ * u₂ k₃ * u₂ k₄) ∂γd) =
        ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d, ∑ k₄ : Fin d,
          (u₁ k₁ * u₁ k₂ * u₁ k₃ * u₁ k₄) *
            ((if k₁ = k₂ ∧ k₃ = k₄ then (1 : ℝ) else 0) +
              (if k₁ = k₃ ∧ k₂ = k₄ then 1 else 0) +
              (if k₁ = k₄ ∧ k₂ = k₃ then 1 else 0)) := by
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [integral_finsetSum _ fun k₂ _ ↦ integrable_finsetSum _ fun k₃ _ ↦
        integrable_finsetSum _ fun k₄ _ ↦ (hint4 k₁ k₂ k₃ k₄).const_mul _]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [integral_finsetSum _ fun k₃ _ ↦ integrable_finsetSum _ fun k₄ _ ↦
        (hint4 k₁ k₂ k₃ k₄).const_mul _]
      refine Finset.sum_congr rfl fun k₃ _ ↦ ?_
      rw [integral_finsetSum _ fun k₄ _ ↦ (hint4 k₁ k₂ k₃ k₄).const_mul _]
      exact Finset.sum_congr rfl fun k₄ _ ↦ by
        rw [integral_const_mul, integral_mul_four_pi_gaussianReal]
    rw [hsum]
    have hite : ∀ a b c e : Fin d,
        (if a = b ∧ c = e then (1 : ℝ) else 0) =
          (if a = b then (1 : ℝ) else 0) * (if c = e then 1 else 0) := fun a b c e ↦ by
      by_cases hab : a = b <;> by_cases hce : c = e <;> simp [hab, hce]
    simp_rw [mul_add, Finset.sum_add_distrib, hite]
    have hdiag : (∑ a : Fin d, ∑ b : Fin d, (u₁ a * u₁ b) * (if a = b then (1 : ℝ) else 0)) =
        ∑ a : Fin d, u₁ a ^ 2 := by
      rw [sum_pair_eq_filter]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    have ht1 : (∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d, ∑ k₄ : Fin d,
          (u₁ k₁ * u₁ k₂ * u₁ k₃ * u₁ k₄) *
            ((if k₁ = k₂ then (1 : ℝ) else 0) * (if k₃ = k₄ then 1 else 0))) =
        ∑ k : Fin d, ∑ l : Fin d, u₁ k ^ 2 * u₁ l ^ 2 := by
      have hrew : ∀ k₁ k₂ k₃ k₄ : Fin d,
          (u₁ k₁ * u₁ k₂ * u₁ k₃ * u₁ k₄) *
            ((if k₁ = k₂ then (1 : ℝ) else 0) * (if k₃ = k₄ then 1 else 0)) =
          ((u₁ k₁ * u₁ k₂) * (if k₁ = k₂ then (1 : ℝ) else 0)) *
            ((u₁ k₃ * u₁ k₄) * (if k₃ = k₄ then 1 else 0)) := fun _ _ _ _ ↦ by ring
      rw [← Finset.sum_mul_sum]
      simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul, hdiag]
    have ht2 : (∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d, ∑ k₄ : Fin d,
          (u₁ k₁ * u₁ k₂ * u₁ k₃ * u₁ k₄) *
            ((if k₁ = k₃ then (1 : ℝ) else 0) * (if k₂ = k₄ then 1 else 0))) =
        ∑ k : Fin d, ∑ l : Fin d, u₁ k ^ 2 * u₁ l ^ 2 := by
      have hrew : ∀ k₁ k₂ k₃ k₄ : Fin d,
          (u₁ k₁ * u₁ k₂ * u₁ k₃ * u₁ k₄) *
            ((if k₁ = k₃ then (1 : ℝ) else 0) * (if k₂ = k₄ then 1 else 0)) =
          ((u₁ k₁ * u₁ k₃) * (if k₁ = k₃ then (1 : ℝ) else 0)) *
            ((u₁ k₂ * u₁ k₄) * (if k₂ = k₄ then 1 else 0)) := fun _ _ _ _ ↦ by ring
      simp_rw [hrew]
      rw [← Finset.sum_mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      have hswap : ∀ k₂ : Fin d,
          (∑ k₁ : Fin d, ∑ k₃ : Fin d, ∑ k₄ : Fin d,
            ((u₁ k₁ * u₁ k₃) * (if k₁ = k₃ then (1 : ℝ) else 0)) *
              ((u₁ k₂ * u₁ k₄) * (if k₂ = k₄ then 1 else 0))) =
          (∑ k₁ : Fin d, ∑ k₃ : Fin d, (u₁ k₁ * u₁ k₃) * (if k₁ = k₃ then (1 : ℝ) else 0)) *
            (∑ k₄ : Fin d, (u₁ k₂ * u₁ k₄) * (if k₂ = k₄ then 1 else 0)) := fun k₂ ↦ by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      simp_rw [hswap, ← Finset.mul_sum, hdiag]
    have ht3 : (∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d, ∑ k₄ : Fin d,
          (u₁ k₁ * u₁ k₂ * u₁ k₃ * u₁ k₄) *
            ((if k₁ = k₄ then (1 : ℝ) else 0) * (if k₂ = k₃ then 1 else 0))) =
        ∑ k : Fin d, ∑ l : Fin d, u₁ k ^ 2 * u₁ l ^ 2 := by
      have hrew : ∀ k₁ k₂ k₃ k₄ : Fin d,
          (u₁ k₁ * u₁ k₂ * u₁ k₃ * u₁ k₄) *
            ((if k₁ = k₄ then (1 : ℝ) else 0) * (if k₂ = k₃ then 1 else 0)) =
          ((u₁ k₁ * u₁ k₄) * (if k₁ = k₄ then (1 : ℝ) else 0)) *
            ((u₁ k₂ * u₁ k₃) * (if k₂ = k₃ then 1 else 0)) := fun _ _ _ _ ↦ by ring
      simp_rw [hrew]
      rw [← Finset.sum_mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      have hswap : ∀ k₂ : Fin d,
          (∑ k₁ : Fin d, ∑ k₃ : Fin d, ∑ k₄ : Fin d,
            ((u₁ k₁ * u₁ k₄) * (if k₁ = k₄ then (1 : ℝ) else 0)) *
              ((u₁ k₂ * u₁ k₃) * (if k₂ = k₃ then 1 else 0))) =
          (∑ k₁ : Fin d, ∑ k₄ : Fin d, (u₁ k₁ * u₁ k₄) * (if k₁ = k₄ then (1 : ℝ) else 0)) *
            (∑ k₃ : Fin d, (u₁ k₂ * u₁ k₃) * (if k₂ = k₃ then 1 else 0)) := fun k₂ ↦ by
        calc ∑ k₁ : Fin d, ∑ k₃ : Fin d, ∑ k₄ : Fin d,
              ((u₁ k₁ * u₁ k₄) * (if k₁ = k₄ then (1 : ℝ) else 0)) *
                ((u₁ k₂ * u₁ k₃) * (if k₂ = k₃ then 1 else 0))
            = ∑ k₁ : Fin d, ∑ k₄ : Fin d, ∑ k₃ : Fin d,
              ((u₁ k₁ * u₁ k₄) * (if k₁ = k₄ then (1 : ℝ) else 0)) *
                ((u₁ k₂ * u₁ k₃) * (if k₂ = k₃ then 1 else 0)) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = _ := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      simp_rw [hswap, ← Finset.mul_sum, hdiag]
    rw [ht1, ht2, ht3]
    ring
  simp_rw [hinner, integral_const_mul]
  have hint_sq2 : ∀ k l : Fin d, Integrable (fun u₁ : Fin d → ℝ ↦ u₁ k ^ 2 * u₁ l ^ 2) γd :=
    fun k l ↦ (MemLp.fun_mul (hpqr := holderTriple_coe_442)
      (MemLp.fun_mul (hpqr := holderTriple_coe_884)
        (memLp_coord_pi_gaussianReal k 8) (memLp_coord_pi_gaussianReal k 8))
      (MemLp.fun_mul (hpqr := holderTriple_coe_884)
        (memLp_coord_pi_gaussianReal l 8) (memLp_coord_pi_gaussianReal l 8))).integrable
      one_le_two |>.congr (ae_of_all _ fun u₁ ↦ by ring)
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_sq2 k l]
  have hout : (∑ k : Fin d, ∫ u₁ : Fin d → ℝ, ∑ l : Fin d, u₁ k ^ 2 * u₁ l ^ 2 ∂γd) =
      ∑ k : Fin d, ∑ l : Fin d, (if k = l then (3 : ℝ) else 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hint_sq2 k l]
    exact Finset.sum_congr rfl fun l _ ↦ integral_mul_sq_sq_pi_gaussianReal d k l
  rw [hout]
  have hgrid : (∑ k : Fin d, ∑ l : Fin d, (if k = l then (3 : ℝ) else 1)) =
      (d : ℝ) * ((d : ℝ) + 2) := by
    have hrew : ∀ k l : Fin d,
        (if k = l then (3 : ℝ) else 1) = (1 : ℝ) + (if k = l then 2 else 0) := fun k l ↦ by
      by_cases hkl : k = l
      · simp [hkl]; norm_num
      · simp [hkl]
    simp_rw [hrew, Finset.sum_add_distrib]
    have h1 : (∑ _k : Fin d, ∑ _l : Fin d, (1 : ℝ)) = (d : ℝ) * (d : ℝ) := by simp
    have h2 : (∑ k : Fin d, ∑ l : Fin d, (if k = l then (2 : ℝ) else 0)) = 2 * (d : ℝ) := by
      have hi : ∀ k : Fin d, (∑ l : Fin d, (if k = l then (2 : ℝ) else 0)) = 2 := fun k ↦ by
        rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk.symm])
          (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp
      simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [h1, h2]; ring
  rw [hgrid]; ring

private lemma pair_not_aligned_prob_ge (d : ℕ) (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1) {σ : ℝ} (hσ : 2 / √(d : ℝ) ≤ σ ^ 2) :
    (1 / 144 : ℝ) ≤
      ((multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).prod
        (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))).real
        {p | ⟪p.1, p.2⟫_ℝ < 0} := by
  let γ₂d := Measure.pi fun _ : Fin (d + d) ↦ gaussianReal 0 1
  let Y : (Fin (d + d) → ℝ) → ℝ :=
    fun u ↦ (σ ^ 2 * ⟪pairLeftVec d u, pairRightVec d u⟫_ℝ) ^ 2
  have hY_meas : Measurable Y :=
    (continuous_const.mul ((continuous_withLp_reindex (Fin.castAdd d)).inner
      (continuous_withLp_reindex (Fin.natAdd d)))).pow 2 |>.measurable
  have hY_eq : Y = fun u ↦ σ ^ 4 * ⟪pairLeftVec d u, pairRightVec d u⟫_ℝ ^ 2 := by
    funext u; simp only [Y]; ring
  have hY_memLp : MemLp Y 2 γ₂d := by
    rw [hY_eq]; exact (memLp_pairInner_sq d).const_smul (σ ^ 4)
  have hm1 : ∫ u, Y u ∂γ₂d = (d : ℝ) * σ ^ 4 := by
    rw [hY_eq, integral_const_mul, integral_pairInner_sq]; ring
  have hm2 : ∫ u, Y u ^ 2 ∂γ₂d = 3 * (d : ℝ) * ((d : ℝ) + 2) * σ ^ 8 := by
    have hY2 : (fun u ↦ Y u ^ 2) =
        fun u ↦ σ ^ 8 * ⟪pairLeftVec d u, pairRightVec d u⟫_ℝ ^ 4 := by
      funext u; simp only [Y]; ring
    rw [hY2, integral_const_mul, integral_pairInner_pow_four]; ring
  have hpz := paley_zygmund_measureReal (fun u ↦ sq_nonneg _) hY_meas hY_memLp
    (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  rw [hm1, hm2] at hpz
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq : 4 / (d : ℝ) ≤ σ ^ 4 := by
    calc (4 : ℝ) / (d : ℝ)
        = (2 / √(d : ℝ)) ^ 2 := by rw [div_pow, Real.sq_sqrt hdpos.le]; norm_num
      _ ≤ (σ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hσ 2
      _ = σ ^ 4 := by ring
  have hσ4_pos : 0 < σ ^ 4 := lt_of_lt_of_le (by positivity) hsq
  have hσ8_pos : 0 < σ ^ 8 := by
    rw [show σ ^ 8 = (σ ^ 4) ^ 2 by ring]; exact sq_pos_of_pos hσ4_pos
  have hhalf_ge : (1 : ℝ) ≤ (1 / 2 : ℝ) * ((d : ℝ) * σ ^ 4) := by
    have hmul : 4 ≤ (d : ℝ) * σ ^ 4 := (div_le_iff₀' hdpos).mp hsq
    linarith
  have hpz_ge : (1 / 36 : ℝ) ≤ γ₂d.real {u | (1 / 2 : ℝ) * ((d : ℝ) * σ ^ 4) < Y u} := by
    have hnum : ((1 - (1 / 2 : ℝ)) * ((d : ℝ) * σ ^ 4)) ^ 2 =
        (1 / 4 : ℝ) * ((d : ℝ) * σ ^ 4) ^ 2 := by ring
    have hden : 0 < 3 * (d : ℝ) * ((d : ℝ) + 2) * σ ^ 8 := by positivity
    have hle1 : (1 / 36 : ℝ) ≤
        ((1 - (1 / 2 : ℝ)) * ((d : ℝ) * σ ^ 4)) ^ 2 / (3 * (d : ℝ) * ((d : ℝ) + 2) * σ ^ 8) := by
      rw [hnum, le_div_iff₀ hden]
      have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have h12 : 3 * (d : ℝ) * ((d : ℝ) + 2) ≤ 9 * (d : ℝ) ^ 2 := by nlinarith
      calc (1 / 36 : ℝ) * (3 * (d : ℝ) * ((d : ℝ) + 2) * σ ^ 8)
          = (3 * (d : ℝ) * ((d : ℝ) + 2)) * σ ^ 8 / 36 := by ring
        _ ≤ (9 * (d : ℝ) ^ 2) * σ ^ 8 / 36 := by gcongr
        _ = (1 / 4 : ℝ) * ((d : ℝ) * σ ^ 4) ^ 2 := by ring
    exact hle1.trans ((div_le_iff₀ hden).mpr hpz)
  have hY_gt1 : (1 / 36 : ℝ) ≤ γ₂d.real {u | 1 < Y u} :=
    hpz_ge.trans (measureReal_mono (fun u hu ↦ hhalf_ge.trans_lt hu) (measure_ne_top γ₂d _))
  have hquad := pair_quadrant_prob_ge d x hx σ
  change (1 / 4 : ℝ) * γ₂d.real {u | 1 < Y u} ≤ _ at hquad
  linarith

private lemma aligned_prob_le_pow (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    {p : ℝ} (hp : p ≤ ((multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).prod
        (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))).real
        {q | ⟪q.1, q.2⟫_ℝ < 0}) :
    (gaussianSignSampleMeasure d n x σ).real
        {ω | IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω} ≤
      (1 - p) ^ (n / 2) := by
  let ν := multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
  let m := n / 2
  let e : (Σ _ : Fin m, Fin 2) ↪ Fin n :=
    { toFun := fun ⟨k, a⟩ ↦ ⟨2 * k.1 + a.1, by omega⟩
      inj' := by
        rintro ⟨k₁, a₁⟩ ⟨k₂, a₂⟩ h
        have hval : 2 * k₁.1 + a₁.1 = 2 * k₂.1 + a₂.1 := Fin.ext_iff.mp h
        have hk : k₁ = k₂ := Fin.ext (by omega)
        have ha : a₁ = a₂ := Fin.ext (by omega)
        subst hk ha; rfl }
  have hmp1 := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ ν) e
  have hmp2 := TauCeti.measurePreserving_piCurry (fun (_ : Fin m) (_ : Fin 2) ↦ ν)
  have hpair_map : (Measure.pi fun _ : Fin 2 ↦ ν).map
      (fun f : Fin 2 → EuclideanSpace ℝ (Fin d) ↦ (f 0, f 1)) = ν.prod ν := by
    have hsplit := measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ ν) (0 : Fin 2)
    have huniq := measurePreserving_piUnique (fun _ : Fin 1 ↦ ν)
    have hmp := ((MeasurePreserving.id ν).prod huniq).comp hsplit
    convert hmp.map_eq using 2
    ext f <;> rfl
  let Φ : (Fin n → EuclideanSpace ℝ (Fin d)) →
      (Fin m → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    fun ω k ↦ (ω ⟨2 * k.1, by omega⟩, ω ⟨2 * k.1 + 1, by omega⟩)
  have hΦ_map : (gaussianSignSampleMeasure d n x σ).map Φ =
      Measure.pi (fun _ : Fin m ↦ ν.prod ν) := by
    have h1 : (Measure.pi fun _ : Fin n ↦ ν).map
        (fun ω ↦ fun k : Fin m ↦ fun a : Fin 2 ↦ ω (e ⟨k, a⟩)) =
        Measure.pi (fun _ : Fin m ↦ Measure.pi fun _ : Fin 2 ↦ ν) := by
      rw [← hmp2.map_eq, ← hmp1.map_eq, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    have h2 : (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin 2 ↦ ν).map
        (fun g : Fin m → Fin 2 → EuclideanSpace ℝ (Fin d) ↦ fun k ↦ (g k 0, g k 1)) =
        Measure.pi (fun _ : Fin m ↦ ν.prod ν) := by
      have hpi := Measure.pi_map_pi (μ := fun _ : Fin m ↦ Measure.pi fun _ : Fin 2 ↦ ν)
        (f := fun (_ : Fin m) (g : Fin 2 → EuclideanSpace ℝ (Fin d)) ↦ (g 0, g 1))
        (fun _ ↦ by fun_prop)
      simp_rw [hpair_map] at hpi; exact hpi
    rw [gaussianSignSampleMeasure_def, ← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := {q | 0 ≤ ⟪q.1, q.2⟫_ℝ}
  have hS : MeasurableSet S :=
    (isClosed_le continuous_const (continuous_fst.inner continuous_snd)).measurableSet
  have hsub : {ω : Fin n → EuclideanSpace ℝ (Fin d) |
        IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω} ⊆
      Φ ⁻¹' (Set.univ.pi fun _ : Fin m ↦ S) := by
    intro ω hω k _
    rw [Set.mem_ofPred_eq, isAlignedFamily_signGroup_iff] at hω
    exact hω ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩
  have hpi_meas : (gaussianSignSampleMeasure d n x σ)
      (Φ ⁻¹' (Set.univ.pi fun _ : Fin m ↦ S)) = ((ν.prod ν) S) ^ m := by
    rw [← Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi fun _ ↦ hS), hΦ_map,
      Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hreal_le : (gaussianSignSampleMeasure d n x σ).real
        {ω | IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω} ≤
      ((ν.prod ν).real S) ^ m := by
    calc (gaussianSignSampleMeasure d n x σ).real
          {ω | IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω}
        ≤ (gaussianSignSampleMeasure d n x σ).real
            (Φ ⁻¹' (Set.univ.pi fun _ : Fin m ↦ S)) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ = (((ν.prod ν) S) ^ m).toReal := by rw [Measure.real, hpi_meas]
      _ = ((ν.prod ν).real S) ^ m := ENNReal.toReal_pow _ m
  have hS_le : (ν.prod ν).real S ≤ 1 - p := by
    have hcomp := measureReal_add_measureReal_compl (μ := ν.prod ν) hS
    have hS_compl : Sᶜ = {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        ⟪q.1, q.2⟫_ℝ < 0} := by ext q; simp [S]
    rw [probReal_univ, hS_compl] at hcomp; linarith
  exact hreal_le.trans (pow_le_pow_left₀ measureReal_nonneg hS_le m)

private lemma one_le_dim_of_norm_eq_one' {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ = 1) : 1 ≤ d := by
  by_contra hlt
  push Not at hlt
  have hd0 : d = 0 := by omega
  subst hd0
  have hx0 : x = 0 := Subsingleton.elim x 0
  rw [hx0, norm_zero] at hx
  norm_num at hx

private lemma log_two_gt_half' : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- **Claim II** (`CaseStudy.tex:144-195`): when `1024 * log (n ^ 2 / ε) ≤ d ≤ n`, `ε ∈ (0, 1/2)`,
`‖x‖ = 1`, and `σ ^ 2 ≥ 1024 / √d`, the sample fails to be sign-aligned with probability
strictly greater than `1 - ε`. -/
theorem claimII_not_aligned_prob_gt {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) {d n : ℕ}
    (hd : 1024 * Real.log ((n : ℝ) ^ 2 / ε) ≤ (d : ℝ)) (hdn : d ≤ n)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) {σ : ℝ}
    (hσ : 1024 / √(d : ℝ) ≤ σ ^ 2) :
    1 - ε < (gaussianSignSampleMeasure d n x σ).real
      {ω | ¬ IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω} := by
  have hd1 : 1 ≤ d := one_le_dim_of_norm_eq_one' hx
  have hn1 : 1 ≤ n := hd1.trans hdn
  have hε0 : 0 < ε := hε.1
  have hε12 : ε < 1 / 2 := hε.2
  have hσ2 : 2 / √(d : ℝ) ≤ σ ^ 2 :=
    (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 1024) (Real.sqrt_nonneg _)).trans hσ
  have hp := pair_not_aligned_prob_ge d hd1 x hx hσ2
  have hal := aligned_prob_le_pow d n x σ hp
  rw [show (1 - (1 / 144 : ℝ)) = 143 / 144 by norm_num] at hal
  have hratio : 2 < (n : ℝ) ^ 2 / ε := by
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1]
    calc (2 : ℝ) = 1 / (1 / 2) := by norm_num
      _ < 1 / ε := div_lt_div_of_pos_left (by norm_num) hε0 hε12
      _ ≤ (n : ℝ) ^ 2 / ε := div_le_div_of_nonneg_right hn2 hε0.le
  have hL : (1 / 2 : ℝ) < Real.log ((n : ℝ) ^ 2 / ε) :=
    log_two_gt_half'.trans (Real.log_lt_log (by norm_num) hratio)
  have hn512 : 512 ≤ n := by
    have hn_ge : (512 : ℝ) ≤ n := by
      calc (512 : ℝ) = 1024 * (1 / 2) := by norm_num
        _ ≤ 1024 * Real.log ((n : ℝ) ^ 2 / ε) := by linarith
        _ ≤ d := hd
        _ ≤ n := by exact_mod_cast hdn
    exact_mod_cast hn_ge
  have hm_ge : (n : ℝ) / 3 ≤ ((n / 2 : ℕ) : ℝ) := by
    have hnat : n ≤ 3 * (n / 2) := by omega
    have hreal : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hlog_inv : Real.log (1 / ε) < Real.log ((n : ℝ) ^ 2 / ε) := by
    refine Real.log_lt_log (by positivity) ?_
    have hn2_gt : (1 : ℝ) < (n : ℝ) ^ 2 := by
      have hn2_real : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      nlinarith
    exact div_lt_div_of_pos_right hn2_gt hε0
  have hlog_inv_pos : 0 < Real.log (1 / ε) :=
    Real.log_pos (by exact (one_lt_div hε0).mpr (by linarith))
  have hexp_lt : -((n / 2 : ℕ) : ℝ) / 144 < Real.log ε := by
    have h1 : Real.log (1 / ε) < ((n / 2 : ℕ) : ℝ) / 144 := by
      calc Real.log (1 / ε)
          < (1024 / 432 : ℝ) * Real.log (1 / ε) := by
            have hcoef : (1 : ℝ) < 1024 / 432 := by norm_num
            nlinarith
        _ ≤ (1024 / 432 : ℝ) * Real.log ((n : ℝ) ^ 2 / ε) := by gcongr
        _ = (1024 * Real.log ((n : ℝ) ^ 2 / ε)) / 432 := by ring
        _ ≤ (n : ℝ) / 432 := by
            have hdn_real : (d : ℝ) ≤ n := by exact_mod_cast hdn
            linarith
        _ ≤ ((n / 2 : ℕ) : ℝ) / 144 := by linarith
    rw [one_div, Real.log_inv] at h1
    linarith
  have hlog_143 : Real.log (143 / 144 : ℝ) ≤ -1 / 144 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 143 / 144)
    linarith
  have hpow_lt : (143 / 144 : ℝ) ^ (n / 2) < ε := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 143 / 144), ← Real.exp_nat_mul,
      ← Real.exp_log hε0, Real.exp_lt_exp]
    have hm_nn : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul : ((n / 2 : ℕ) : ℝ) * Real.log (143 / 144 : ℝ) ≤
        ((n / 2 : ℕ) : ℝ) * (-1 / 144) := mul_le_mul_of_nonneg_left hlog_143 hm_nn
    linarith
  have hal_lt : (gaussianSignSampleMeasure d n x σ).real
      {ω | IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω} < ε :=
    hal.trans_lt hpow_lt
  have hcomp : (gaussianSignSampleMeasure d n x σ).real
        {ω | IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω} +
      (gaussianSignSampleMeasure d n x σ).real
        {ω | ¬ IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω} = 1 := by
    have hcompl : {ω : Fin n → EuclideanSpace ℝ (Fin d) |
          ¬ IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω} =
        {ω : Fin n → EuclideanSpace ℝ (Fin d) |
          IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin d))) ω}ᶜ := rfl
    rw [hcompl, measureReal_add_measureReal_compl
      (measurableSet_isAlignedFamily_signGroup d n), probReal_univ]
  linarith

end ClaimII

end Papers.arxiv_2610_24191
