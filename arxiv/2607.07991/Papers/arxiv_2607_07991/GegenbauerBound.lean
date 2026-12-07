module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhab Ghosal, Dmitry Tsarev, "On the
   largest size of sum-free sets in symmetric regions", arXiv:2607.07991v1,
   https://arxiv.org/abs/2607.07991v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity
public import PaperLib.Geometry.Convex.OrthogonalGroup
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerLaplace

/-!
# Orthogonal Haar Orbit Law and Exponential Lower Bounds for Spherical Gegenbauer Polynomials

This module formalizes the orthogonal Haar orbit pushforward, stabilizer subgroups, explicit
Gamma-sum formula, and exponential lower bound for normalized spherical Gegenbauer polynomials used
in Section 2.5 of Ghosal–Tsarev (`arXiv:2607.07991`):

1. **Haar orbit law and point stabilizers on $\mathbb{S}^{d-1}$**: pushing forward the normalized
   orthogonal Haar measure `Convex.orthogonalHaarMeasure` under evaluation at any unit vector
   $u_0 \in \mathbb{S}^{d-1}$ yields `TauCeti.Probability.uniformSphereMeasure`
   (`map_toHomeomorphSphere_orthogonalHaarMeasure`), and the orthogonal stabilizer
   `sphereStabilizer u₀` is a closed subgroup (`isClosedOrthogonalSubgroup_sphereStabilizer`).
2. **Explicit Gamma-sum formula and exponential lower bound at $1/2$**: the power-basis Gamma
   expansion of `Polynomial.sphericalGegenbauerPoly` for $d \ge 3$
   (`sphericalGegenbauerPoly_eval_eq_gamma_sum`), together with an unconditional proof under
   standard Lean axioms of the Castro-Silva–de Oliveira Filho–Slot–Vallentin exponential lower bound
   $P_{d, i}(1/2) \ge -\exp(-c d)$ for all $i > 0$ and $d \ge d_0$
   (`sphericalGegenbauerPoly_eval_half_ge_neg_exp`,
   `exists_pos_sphericalGegenbauerPoly_eval_half_ge_neg_exp`).

## Main declarations

* `map_toHomeomorphSphere_orthogonalHaarMeasure`
* `sphereStabilizer`, `sphereStabilizer_def`, `mem_sphereStabilizer_iff`,
  `isClosedOrthogonalSubgroup_sphereStabilizer`
* `sphericalGegenbauerPoly_eval_eq_gamma_sum`
* `sphericalGegenbauerPoly_eval_half_ge_neg_exp`
* `exists_pos_sphericalGegenbauerPoly_eval_half_ge_neg_exp`

## Source correspondence

* `main.tex` (`arXiv:2607.07991`), Subsection 2.5 ("Harmonic
  analysis on the sphere", lines 381–410):
  - Haar orbit averaging on $\mathbb{S}^{d-1}$:
    `map_toHomeomorphSphere_orthogonalHaarMeasure`, `sphereStabilizer`,
    `isClosedOrthogonalSubgroup_sphereStabilizer`.
  - Power-basis Gamma formula for $P_{d, i}(t)$ (line 401):
    `sphericalGegenbauerPoly_eval_eq_gamma_sum`.
  - Exponential lower bound $P_{d, i}(1/2) \ge -\exp(-cd)$ for $i > 0$ and $d \ge d_0$
    (lines 403–405, citing Castro-Silva et al., 2022):
    `sphericalGegenbauerPoly_eval_half_ge_neg_exp`,
    `exists_pos_sphericalGegenbauerPoly_eval_half_ge_neg_exp`.

-/

public section

noncomputable section

namespace Papers.arxiv_2607_07991

open MeasureTheory ProbabilityTheory Metric Set Finset Polynomial TauCeti.Probability
open scoped Convex Convex.IsClosedOrthogonalSubgroup ENNReal InnerProductSpace Matrix
  Polynomial RealInnerProductSpace Topology

/-! ### Section 1: Haar orbit pushforward and orthogonal stabilizers on $\mathbb{S}^{d-1}$ -/

/-- Evaluating a Haar-random orthogonal transformation $\rho \in O(\mathbb{R}^d)$ ($d \ge 1$) at any
fixed unit vector $u_0 \in \mathbb{S}^{d-1}$ pushes `Convex.orthogonalHaarMeasure` forward to the
uniform probability measure `TauCeti.Probability.uniformSphereMeasure` on $\mathbb{S}^{d-1}$. -/
theorem map_toHomeomorphSphere_orthogonalHaarMeasure {d : ℕ} (hd : 1 ≤ d)
    (u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d))).map
      (fun ρ ↦ Convex.toHomeomorphSphere ρ u₀) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  let φ : (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun ρ ↦ Convex.toHomeomorphSphere ρ u₀
  have hφ_cont : Continuous φ :=
    Convex.continuous_toHomeomorphSphere_prod.comp (continuous_id.prodMk continuous_const)
  have hφ : Measurable φ := hφ_cont.measurable
  let μ₁ := (Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d))).map φ
  have hprob₁ : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.map_apply hφ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hμ₁ : Convex.IsGroupInvariantMeasure ⊤ μ₁ := by
    intro g _
    rw [Measure.map_map (Convex.measurable_toHomeomorphSphere g) hφ]
    have hcomp : Convex.toHomeomorphSphere g ∘ φ = φ ∘ (g * ·) :=
      funext fun ρ ↦ by ext; simp [φ]
    rw [hcomp, ← Measure.map_map hφ (measurable_const_mul g), map_mul_left_eq_self]
  have hμ₂ : Convex.IsGroupInvariantMeasure ⊤
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
    intro g _
    exact g.map_uniformSphereMeasure
  refine ((Convex.isClosedOrthogonalSubgroup_top (E := EuclideanSpace ℝ (Fin d)))
    |>.measure_eq_iff_forall_isGroupInvariantSphereFun hμ₁ hμ₂).mpr fun f hf ↦ ?_
  have hconst (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : f u = f u₀ := by
    let R := (ℝ ∙ (u.1 - u₀.1))ᗮ.reflection
    have hRu : Convex.toHomeomorphSphere R u = u₀ := Subtype.ext <| by
      simpa [R] using Submodule.reflection_sub
        ((norm_eq_of_mem_sphere u).trans (norm_eq_of_mem_sphere u₀).symm)
    rw [← hf.apply_eq (Subgroup.mem_top R) u, hRu]
  simp_rw [hconst, integral_const, probReal_univ]

/-- The orthogonal stabilizer subgroup $\{g \in O(\mathbb{R}^d) : g u_0 = u_0\}$ of a unit vector
$u_0 \in \mathbb{S}^{d-1}$. -/
def sphereStabilizer {d : ℕ} (u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) where
  carrier := {g | g u₀.1 = u₀.1}
  one_mem' := rfl
  mul_mem' {g h} hg hh := by change g (h u₀.1) = u₀.1; rw [hh, hg]
  inv_mem' {g} hg := by
    have h := congrArg g.symm (hg : g u₀.1 = u₀.1)
    rw [g.symm_apply_apply] at h
    exact h.symm

/-- Definitional carrier characterization of `sphereStabilizer`. -/
theorem sphereStabilizer_def {d : ℕ} (u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (sphereStabilizer u₀ : Set (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))) =
      {g | g u₀.1 = u₀.1} := by
  rfl

/-- Membership in `sphereStabilizer u₀`. -/
@[simp, grind =]
theorem mem_sphereStabilizer_iff {d : ℕ} (u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)} :
    g ∈ sphereStabilizer u₀ ↔ g u₀.1 = u₀.1 := by
  rfl

/-- The orthogonal stabilizer `sphereStabilizer u₀` is a closed subgroup of $O(\mathbb{R}^d)$. -/
theorem isClosedOrthogonalSubgroup_sphereStabilizer {d : ℕ}
    (u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Convex.IsClosedOrthogonalSubgroup (sphereStabilizer u₀) :=
  Convex.isClosedOrthogonalSubgroup_iff.mpr <|
    isClosed_eq
      (Convex.continuous_linearIsometryEquiv_apply_prod.comp
        (continuous_id.prodMk continuous_const))
      continuous_const

/-! ### Section 2: Power-basis Gamma formula and exponential lower bound at `1 / 2` -/

private lemma gegenbauerPoly_eval_eq_gamma_sum {lam : ℝ} (hlam : 0 < lam) (i : ℕ) (t : ℝ) :
    (gegenbauerPoly ℝ lam i).eval t =
      ∑ l ∈ Finset.range (i / 2 + 1),
        (-1 : ℝ) ^ l *
          (Real.Gamma ((i : ℝ) - (l : ℝ) + lam) /
            (Real.Gamma lam * (Nat.factorial l : ℝ) * (Nat.factorial (i - 2 * l) : ℝ))) *
          (2 * t) ^ (i - 2 * l) := by
  let term (n l : ℕ) : ℝ :=
    (-1 : ℝ) ^ l *
      (Real.Gamma ((n : ℝ) - (l : ℝ) + lam) /
        (Real.Gamma lam * (Nat.factorial l : ℝ) * (Nat.factorial (n - 2 * l) : ℝ))) *
      (2 * t) ^ (n - 2 * l)
  let S (n : ℕ) : ℝ := ∑ l ∈ Finset.range (n / 2 + 1), term n l
  change (gegenbauerPoly ℝ lam i).eval t = S i
  have hΓlam : Real.Gamma lam ≠ 0 := (Real.Gamma_pos_of_pos hlam).ne'
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 =>
      simp [S, term, hΓlam]
    | 1 =>
      simp only [gegenbauerPoly_one, eval_mul, eval_C, eval_X, S,
        Nat.div_eq_of_lt (by omega : 1 < 2), zero_add, range_one, sum_singleton, term, pow_zero,
        one_mul, Nat.cast_one, Nat.cast_zero, sub_zero, Nat.factorial_zero, mul_zero, Nat.sub_zero,
        Nat.factorial_one, mul_one, pow_one]
      rw [show (1 : ℝ) + lam = lam + 1 by ring, Real.Gamma_add_one hlam.ne']
      field_simp [hΓlam]
    | k + 2 =>
      have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
      have hrec := eval_gegenbauerPoly_recurrence ℝ lam k t
      rw [ih (k + 1) (by omega), ih k (by omega)] at hrec
      apply mul_left_cancel₀ hk2
      let A (l : ℕ) : ℝ :=
        (-1 : ℝ) ^ l *
          ((((k : ℝ) + 1 + lam) * ((k + 2 - 2 * l : ℕ) : ℝ) *
              Real.Gamma ((k : ℝ) + 1 - (l : ℝ) + lam)) /
            (Real.Gamma lam * (Nat.factorial l : ℝ) * (Nat.factorial (k + 2 - 2 * l) : ℝ))) *
          (2 * t) ^ (k + 2 - 2 * l)
      let B (l : ℕ) : ℝ :=
        (-1 : ℝ) ^ l *
          ((((k : ℝ) + 2 * lam) * (l : ℝ) *
              Real.Gamma ((k : ℝ) + 1 - (l : ℝ) + lam)) /
            (Real.Gamma lam * (Nat.factorial l : ℝ) * (Nat.factorial (k + 2 - 2 * l) : ℝ))) *
          (2 * t) ^ (k + 2 - 2 * l)
      have hA_term (l : ℕ) (hl : 2 * l ≤ k + 1) :
          2 * ((k : ℝ) + 1 + lam) * t * term (k + 1) l = A l := by
        have hsub : k + 2 - 2 * l = (k + 1 - 2 * l) + 1 := by omega
        have hnz : ((k + 1 - 2 * l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        dsimp only [term, A]
        rw [hsub, Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.cast_add, Nat.cast_one]
        field_simp [hnz]
      have hsumA : 2 * ((k : ℝ) + 1 + lam) * t * S (k + 1) =
          ∑ l ∈ Finset.range ((k + 2) / 2 + 1), A l := by
        dsimp only [S]
        rw [Finset.mul_sum]
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · rw [show (m + m + 1) / 2 + 1 = m + 1 by omega,
            show (m + m + 2) / 2 + 1 = (m + 1) + 1 by omega]
          symm
          rw [Finset.sum_range_succ, show A (m + 1) = 0 by
            dsimp only [A]
            rw [show m + m + 2 - 2 * (m + 1) = 0 by omega, Nat.cast_zero, mul_zero, zero_mul,
              zero_div, mul_zero, zero_mul], add_zero]
          exact Finset.sum_congr rfl fun l hl ↦
            (hA_term l (by have := Finset.mem_range.mp hl; omega)).symm
        · rw [show (2 * m + 1 + 1) / 2 + 1 = m + 2 by omega,
            show (2 * m + 1 + 2) / 2 + 1 = m + 2 by omega]
          exact Finset.sum_congr rfl fun l hl ↦
            hA_term l (by have := Finset.mem_range.mp hl; omega)
      have hsumB : -(((k : ℝ) + 2 * lam) * S k) =
          ∑ l ∈ Finset.range ((k + 2) / 2 + 1), B l := by
        dsimp only [S]
        rw [show (k + 2) / 2 + 1 = (k / 2 + 1) + 1 by omega, Finset.mul_sum,
          ← Finset.sum_neg_distrib]
        symm
        rw [Finset.sum_range_succ', show B 0 = 0 by simp [B], add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        dsimp only [term, B]
        rw [show k + 2 - 2 * (j + 1) = k - 2 * j by omega,
          show (k : ℝ) + 1 - ((j + 1 : ℕ) : ℝ) + lam = (k : ℝ) - (j : ℝ) + lam by push_cast; ring,
          pow_succ (-1 : ℝ), Nat.factorial_succ, Nat.cast_mul]
        field_simp [hj1]
      have hLHS : ((k : ℝ) + 2) * (gegenbauerPoly ℝ lam (k + 2)).eval t =
          2 * ((k : ℝ) + 1 + lam) * t * S (k + 1) + -(((k : ℝ) + 2 * lam) * S k) := by
        linarith
      rw [hLHS, hsumA, hsumB, ← Finset.sum_add_distrib]
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have h2l : 2 * l ≤ k + 2 := by have := Finset.mem_range.mp hl; omega
      have hlk : (l : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : l ≤ k + 1)
      have harg_pos : 0 < (k : ℝ) + 1 - (l : ℝ) + lam := by linarith
      have hΓstep : Real.Gamma (((k + 2 : ℕ) : ℝ) - (l : ℝ) + lam) =
          ((k : ℝ) + 1 - (l : ℝ) + lam) * Real.Gamma ((k : ℝ) + 1 - (l : ℝ) + lam) := by
        rw [show ((k + 2 : ℕ) : ℝ) - (l : ℝ) + lam = ((k : ℝ) + 1 - (l : ℝ) + lam) + 1 by
          push_cast; ring, Real.Gamma_add_one harg_pos.ne']
      dsimp only [A, B, term]
      rw [hΓstep, Nat.cast_sub h2l]
      push_cast
      ring

/-- Explicit power-basis Gamma expansion of the normalized ultraspherical polynomial
`Polynomial.sphericalGegenbauerPoly` in ambient dimension `d ≥ 3`:
$$P_{d, i}(t) = \frac{1}{\binom{d + i - 3}{i}} \sum_{\ell = 0}^{\lfloor i / 2 \rfloor}
  (-1)^\ell \frac{\Gamma(i - \ell + \frac{d - 2}{2})}{\Gamma(\frac{d - 2}{2})\,\ell!\,(i - 2\ell)!}
  (2t)^{i - 2\ell}.$$ -/
theorem sphericalGegenbauerPoly_eval_eq_gamma_sum {d : ℕ} (hd : 3 ≤ d) (i : ℕ) (t : ℝ) :
    (sphericalGegenbauerPoly ℝ d i).eval t =
      (1 / (Nat.choose (d + i - 3) i : ℝ)) *
        ∑ l ∈ Finset.range (i / 2 + 1),
          (-1 : ℝ) ^ l *
            (Real.Gamma ((i : ℝ) - (l : ℝ) + ((d : ℝ) - 2) / 2) /
              (Real.Gamma (((d : ℝ) - 2) / 2) *
                (Nat.factorial l : ℝ) * (Nat.factorial (i - 2 * l) : ℝ))) *
            (2 * t) ^ (i - 2 * l) := by
  set lam : ℝ := ((d : ℝ) - 2) / 2
  have hlam : 0 < lam := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [lam]; linarith
  have heval1 : (gegenbauerPoly ℝ lam i).eval 1 = (Nat.choose (d + i - 3) i : ℝ) := by
    rw [eval_one_gegenbauerPoly,
      show (i : ℝ) + 2 * lam - 1 = ((d + i - 3 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_add]; dsimp only [lam]; ring,
      Ring.choose_natCast]
  rw [sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ hd i, eval_mul, eval_C, heval1, one_div,
    gegenbauerPoly_eval_eq_gamma_sum hlam i t]

private lemma sphericalGegenbauerPoly_eval_half_pos_of_small_deg {d k : ℕ}
    (hdk : 13 * (k + 1) ≤ d + 11) :
    0 < (sphericalGegenbauerPoly ℝ d k).eval (1 / 2) ∧
      0 < (sphericalGegenbauerPoly ℝ d (k + 1)).eval (1 / 2) ∧
      (sphericalGegenbauerPoly ℝ d k).eval (1 / 2) ≤
        4 * (sphericalGegenbauerPoly ℝ d (k + 1)).eval (1 / 2) := by
  induction k with
  | zero =>
    simp only [zero_add, sphericalGegenbauerPoly_zero, sphericalGegenbauerPoly_one, eval_one,
      eval_X]
    norm_num
  | succ k ih =>
    obtain ⟨_, hP1_pos, hP01⟩ := ih (by omega)
    set P0 := (sphericalGegenbauerPoly ℝ d k).eval (1 / 2)
    set P1 := (sphericalGegenbauerPoly ℝ d (k + 1)).eval (1 / 2)
    set P2 := (sphericalGegenbauerPoly ℝ d (k + 2)).eval (1 / 2)
    have hden_pos : 0 < (k : ℝ) + (d : ℝ) - 1 := by
      have : (15 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 15 ≤ d)
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hrec : ((k : ℝ) + (d : ℝ) - 1) * P2 =
        ((2 * (k : ℝ) + (d : ℝ)) / 2) * P1 - ((k : ℝ) + 1) * P0 := by
      dsimp only [P2]
      rw [sphericalGegenbauerPoly_add_two, eval_sub, eval_mul, eval_mul, eval_C, eval_X,
        eval_mul, eval_C]
      change ((k : ℝ) + (d : ℝ) - 1) *
          (((2 * (k : ℝ) + (d : ℝ)) / ((k : ℝ) + (d : ℝ) - 1)) * (1 / 2) * P1 -
            (((k : ℝ) + 1) / ((k : ℝ) + (d : ℝ) - 1)) * P0) = _
      field_simp [hden_pos.ne']
    have h13 : 13 * (k : ℝ) + 15 ≤ (d : ℝ) := by
      exact_mod_cast (by omega : 13 * k + 15 ≤ d)
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h4 : ((k : ℝ) + (d : ℝ) - 1) * (4 * P2 - P1) ≥ 0 := by
      have hstep : ((k : ℝ) + (d : ℝ) - 1) * (4 * P2 - P1) =
          (2 * (d : ℝ) - 12 * (k : ℝ) - 16 - ((k : ℝ) + (d : ℝ) - 1)) * P1 +
            4 * ((k : ℝ) + 1) * (4 * P1 - P0) := by
        linear_combination 4 * hrec
      rw [hstep]
      have hcoef : 0 ≤ 2 * (d : ℝ) - 12 * (k : ℝ) - 16 - ((k : ℝ) + (d : ℝ) - 1) := by linarith
      nlinarith
    have hP12 : P1 ≤ 4 * P2 := by
      have := nonneg_of_mul_nonneg_right h4 hden_pos
      linarith
    exact ⟨hP1_pos, by linarith, hP12⟩

private lemma split_three_intervals {f : ℝ → ℝ} (hf : Continuous f) (a b c d : ℝ) :
    ∫ s in a..d, f s =
      (∫ s in a..b, f s) + (∫ s in b..c, f s) + (∫ s in c..d, f s) := by
  symm
  rw [add_assoc,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable b c)
      (hf.intervalIntegrable c d),
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable a b)
      (hf.intervalIntegrable b d)]

private lemma pow_add_rpow_le_exp {d i : ℕ} (hd : 200 ≤ d) (hi : d + 11 < 13 * i) :
    (3 / 4 : ℝ) ^ i + 2 * (4 / 5 : ℝ) ^ (((d : ℝ) - 2) / 2 - 1) ≤
      Real.exp (-(1 / 100 : ℝ) * (d : ℝ)) := by
  have hd_real : (200 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set lam : ℝ := ((d : ℝ) - 2) / 2
  have hlam1 : 0 ≤ lam - 1 := by dsimp only [lam]; linarith
  have hexp1_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num), inv_div, div_one]; exact hexp1_ge
  have hexp_neg2 : 2 * Real.exp (-2) ≤ 1 / 2 := by
    have hexp2_ge : (4 : ℝ) ≤ Real.exp 2 := by
      have hsq : (2 : ℝ) * 2 ≤ Real.exp 1 * Real.exp 1 :=
        mul_le_mul hexp1_ge hexp1_ge (by norm_num) (Real.exp_pos 1).le
      rw [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at hsq; linarith
    have hinv : Real.exp (-2) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num), inv_div, div_one]
      exact hexp2_ge
    linarith
  have hterm1 : (3 / 4 : ℝ) ^ i ≤ (1 / 2 : ℝ) * Real.exp (-(1 / 100 : ℝ) * (d : ℝ)) := by
    have hpow : (3 / 4 : ℝ) ^ i ≤ Real.exp ((i : ℝ) * (-1 / 4)) := by
      simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (show (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) by linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]) i
    have hi_real : (d : ℝ) + 11 < 13 * (i : ℝ) := by exact_mod_cast hi
    have h1 := hpow.trans
      (Real.exp_le_exp.mpr (by linarith : (i : ℝ) * (-1 / 4) ≤ -(1 / 100 : ℝ) * d - 1))
    rw [sub_eq_add_neg, Real.exp_add, mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hexp_neg1 (Real.exp_pos _).le)
  have hterm2 : 2 * (4 / 5 : ℝ) ^ (lam - 1) ≤
      (1 / 2 : ℝ) * Real.exp (-(1 / 100 : ℝ) * (d : ℝ)) := by
    have hrpow : (4 / 5 : ℝ) ^ (lam - 1) ≤ Real.exp ((-1 / 5 : ℝ) * (lam - 1)) := by
      simpa [← Real.exp_mul] using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 4 / 5)
        (show (4 / 5 : ℝ) ≤ Real.exp (-1 / 5) by linarith [Real.add_one_le_exp (-1 / 5 : ℝ)]) hlam1
    have hlex : (-1 / 5 : ℝ) * (lam - 1) ≤ -(1 / 100 : ℝ) * (d : ℝ) + (-2) := by
      dsimp only [lam]; linarith
    have h2 : (4 / 5 : ℝ) ^ (lam - 1) ≤ Real.exp (-(1 / 100 : ℝ) * (d : ℝ) + (-2)) :=
      hrpow.trans (Real.exp_le_exp.mpr hlex)
    rw [Real.exp_add] at h2
    nlinarith [Real.exp_pos (-(1 / 100 : ℝ) * (d : ℝ))]
  linarith

private lemma abs_sphericalGegenbauerPoly_eval_half_le_of_large_deg {d i : ℕ}
    (hd : 200 ≤ d) (hi : d + 11 < 13 * i) :
    |(sphericalGegenbauerPoly ℝ d i).eval (1 / 2)| ≤ Real.exp (-(1 / 100 : ℝ) * (d : ℝ)) := by
  have hd3 : 3 ≤ d := by omega
  have hd_real : (200 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set lam : ℝ := ((d : ℝ) - 2) / 2
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  have hlam1 : 0 ≤ lam - 1 := by dsimp only [lam]; linarith
  let x : ℝ := 1 / 2
  have hx : x ∈ Set.Icc (-1 : ℝ) 1 := by dsimp only [x]; constructor <;> norm_num
  let z : ℝ → ℂ := fun s ↦ (x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)
  let w : ℝ → ℝ := fun s ↦ (1 - s ^ 2) ^ (lam - 1)
  let g : ℝ → ℝ := fun s ↦ |(z s ^ i).re| * w s
  let c_lam : ℝ := Real.Gamma (lam + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma lam)
  have hc_pos : 0 < c_lam :=
    div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos hlam))
  have hw_cont : Continuous w :=
    (continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr hlam1
  have hg_cont : Continuous g := by
    have hz_cont : Continuous fun s : ℝ ↦ |(z s ^ i).re| := by dsimp only [z]; fun_prop
    exact hz_cont.mul hw_cont
  have hw_nonneg : ∀ {s : ℝ}, s ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ w s := fun {s} hs ↦
    Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _
  have hlap (n : ℕ) : (sphericalGegenbauerPoly ℝ d n).eval x =
      c_lam * ∫ s in (-1 : ℝ)..1, (z s ^ n).re * w s := by
    rw [sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ hd3 n, eval_mul, eval_C, inv_mul_eq_div,
      show ((d : ℝ) - 2) / 2 = lam from rfl,
      eval_gegenbauerPoly_div_eval_one_eq_re_laplace_integral hlam n hx]
  have hnorm_w : c_lam * ∫ s in (-1 : ℝ)..1, w s = 1 := by
    have h0 := hlap 0
    simp only [sphericalGegenbauerPoly_zero, eval_one, pow_zero, Complex.one_re, one_mul] at h0
    exact h0.symm
  have hz_sq (s : ℝ) : ‖z s‖ ^ 2 = 1 / 4 + (3 / 4) * s ^ 2 := by
    have hx2 : 0 ≤ 1 - x ^ 2 := by dsimp only [x]; norm_num
    have hnsq : Complex.normSq (z s) = x ^ 2 + (s * Real.sqrt (1 - x ^ 2)) ^ 2 := by
      rw [show z s = (x : ℂ) + ((s * Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * Complex.I by
        dsimp only [z]; push_cast; ring]
      exact Complex.normSq_add_mul_I x (s * Real.sqrt (1 - x ^ 2))
    rw [← Complex.normSq_eq_norm_sq, hnsq, mul_pow, Real.sq_sqrt hx2]
    dsimp only [x]; ring
  have habs_P : |(sphericalGegenbauerPoly ℝ d i).eval x| ≤ c_lam * ∫ s in (-1 : ℝ)..1, g s := by
    rw [hlap i, abs_mul, abs_of_pos hc_pos]
    refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-1 : ℝ) ≤ 1)).trans ?_
    refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) ?_
      (hg_cont.intervalIntegrable _ _) fun s hs ↦ ?_
    · have hc : Continuous fun s : ℝ ↦ |(z s ^ i).re * w s| := by
        dsimp only [z, w]
        exact Continuous.abs ((by fun_prop : Continuous fun s : ℝ ↦ (z s ^ i).re).mul hw_cont)
      exact hc.intervalIntegrable _ _
    · rw [abs_mul, abs_of_nonneg (hw_nonneg hs)]
  have hsplit_g := split_three_intervals hg_cont (-1) (-1 / 2) (1 / 2) 1
  have hmid : ∫ s in (-1 / 2 : ℝ)..(1 / 2), g s ≤
      (3 / 4 : ℝ) ^ i * ∫ s in (-1 : ℝ)..1, w s := by
    have hmid1 : ∫ s in (-1 / 2 : ℝ)..(1 / 2), g s ≤
        ∫ s in (-1 / 2 : ℝ)..(1 / 2), (3 / 4 : ℝ) ^ i * w s := by
      refine intervalIntegral.integral_mono_on (by norm_num) (hg_cont.intervalIntegrable _ _)
        ((hw_cont.const_mul _).intervalIntegrable _ _) fun s hs ↦ ?_
      have hsIcc : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hznorm : ‖z s‖ ≤ 3 / 4 := by
        have hsq : ‖z s‖ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [hz_sq s]; nlinarith [hs.1, hs.2]
        nlinarith [norm_nonneg (z s)]
      have hzre : |(z s ^ i).re| ≤ (3 / 4 : ℝ) ^ i :=
        (Complex.abs_re_le_norm _).trans
          ((norm_pow _ _).le.trans (pow_le_pow_left₀ (norm_nonneg _) hznorm i))
      exact mul_le_mul_of_nonneg_right hzre (hw_nonneg hsIcc)
    have hw_sub : ∫ s in (-1 / 2 : ℝ)..(1 / 2), w s ≤ ∫ s in (-1 : ℝ)..1, w s := by
      have hsp := split_three_intervals hw_cont (-1) (-1 / 2) (1 / 2) 1
      have hL : 0 ≤ ∫ s in (-1 : ℝ)..(-1 / 2), w s :=
        intervalIntegral.integral_nonneg (by norm_num) fun s hs ↦
          hw_nonneg ⟨hs.1, by linarith [hs.2]⟩
      have hR : 0 ≤ ∫ s in (1 / 2 : ℝ)..1, w s :=
        intervalIntegral.integral_nonneg (by norm_num) fun s hs ↦
          hw_nonneg ⟨by linarith [hs.1], hs.2⟩
      linarith
    rw [intervalIntegral.integral_const_mul] at hmid1
    exact hmid1.trans (mul_le_mul_of_nonneg_left hw_sub (by positivity))
  have htail_bound (a b : ℝ) (hab : a ≤ b)
      (hs_cond : ∀ s ∈ Set.Icc a b, s ∈ Set.Icc (-1 : ℝ) 1 ∧ (1 / 4 : ℝ) ≤ s ^ 2) :
      ∫ s in a..b, g s ≤ (b - a) * (3 / 4 : ℝ) ^ (lam - 1) := by
    calc ∫ s in a..b, g s
      _ ≤ ∫ _ in a..b, (3 / 4 : ℝ) ^ (lam - 1) := by
          refine intervalIntegral.integral_mono_on hab (hg_cont.intervalIntegrable _ _)
            intervalIntegrable_const fun s hs ↦ ?_
          obtain ⟨hs1, hs4⟩ := hs_cond s hs
          have hznorm : ‖z s‖ ≤ 1 := by
            have hsq : ‖z s‖ ^ 2 ≤ 1 := by rw [hz_sq s]; nlinarith [hs1.1, hs1.2]
            nlinarith [norm_nonneg (z s)]
          have hzre : |(z s ^ i).re| ≤ 1 :=
            (Complex.abs_re_le_norm _).trans
              ((norm_pow _ _).le.trans (pow_le_one₀ (norm_nonneg _) hznorm))
          have hw_le : w s ≤ (3 / 4 : ℝ) ^ (lam - 1) :=
            Real.rpow_le_rpow (by nlinarith [hs1.1, hs1.2]) (by linarith) hlam1
          exact (mul_le_of_le_one_left (hw_nonneg hs1) hzre).trans hw_le
      _ = (b - a) * (3 / 4 : ℝ) ^ (lam - 1) := by simp
  have htailL : ∫ s in (-1 : ℝ)..(-1 / 2), g s ≤ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ (lam - 1) := by
    simpa only [show (-1 / 2 : ℝ) - (-1) = 1 / 2 by norm_num] using
      htail_bound (-1) (-1 / 2) (by norm_num)
        fun s hs ↦ ⟨⟨hs.1, by linarith [hs.2]⟩, by nlinarith [hs.1, hs.2]⟩
  have htailR : ∫ s in (1 / 2 : ℝ)..1, g s ≤ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ (lam - 1) := by
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      htail_bound (1 / 2) 1 (by norm_num)
        fun s hs ↦ ⟨⟨by linarith [hs.1], hs.2⟩, by nlinarith [hs.1, hs.2]⟩
  have hw_lower : (1 / 2 : ℝ) * (15 / 16 : ℝ) ^ (lam - 1) ≤ ∫ s in (-1 : ℝ)..1, w s := by
    have hsp := split_three_intervals hw_cont (-1) (-1 / 4) (1 / 4) 1
    have hL : 0 ≤ ∫ s in (-1 : ℝ)..(-1 / 4), w s :=
      intervalIntegral.integral_nonneg (by norm_num) fun s hs ↦
        hw_nonneg ⟨hs.1, by linarith [hs.2]⟩
    have hR : 0 ≤ ∫ s in (1 / 4 : ℝ)..1, w s :=
      intervalIntegral.integral_nonneg (by norm_num) fun s hs ↦
        hw_nonneg ⟨by linarith [hs.1], hs.2⟩
    have hC : (1 / 2 : ℝ) * (15 / 16 : ℝ) ^ (lam - 1) ≤ ∫ s in (-1 / 4 : ℝ)..(1 / 4), w s := by
      have hc_int : IntervalIntegrable (fun _ : ℝ ↦ (15 / 16 : ℝ) ^ (lam - 1)) volume
          (-1 / 4) (1 / 4) := continuous_const.intervalIntegrable _ _
      have hw_int : IntervalIntegrable w volume (-1 / 4) (1 / 4) :=
        hw_cont.intervalIntegrable _ _
      have h1 := intervalIntegral.integral_mono_on (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)
        hc_int hw_int fun s hs ↦
          Real.rpow_le_rpow (show (0 : ℝ) ≤ 15 / 16 by norm_num) (by nlinarith [hs.1, hs.2]) hlam1
      simpa only [intervalIntegral.integral_const, smul_eq_mul,
        show (1 / 4 : ℝ) - (-1 / 4) = 1 / 2 by norm_num] using h1
    linarith
  have hc_le : c_lam * (3 / 4 : ℝ) ^ (lam - 1) ≤ 2 * (4 / 5 : ℝ) ^ (lam - 1) := by
    have hpos15 : 0 < (15 / 16 : ℝ) ^ (lam - 1) := Real.rpow_pos_of_pos (by norm_num) _
    have hc_bound : c_lam * ((1 / 2 : ℝ) * (15 / 16 : ℝ) ^ (lam - 1)) ≤ 1 := by
      calc c_lam * ((1 / 2 : ℝ) * (15 / 16 : ℝ) ^ (lam - 1))
        _ ≤ c_lam * ∫ s in (-1 : ℝ)..1, w s := mul_le_mul_of_nonneg_left hw_lower hc_pos.le
        _ = 1 := hnorm_w
    have hdiv : (3 / 4 : ℝ) ^ (lam - 1) / (15 / 16 : ℝ) ^ (lam - 1) = (4 / 5 : ℝ) ^ (lam - 1) := by
      rw [← Real.div_rpow (by norm_num) (by norm_num)]
      norm_num
    rw [← hdiv, mul_div_assoc', le_div_iff₀ hpos15]
    calc c_lam * (3 / 4 : ℝ) ^ (lam - 1) * (15 / 16 : ℝ) ^ (lam - 1)
      _ = 2 * (3 / 4 : ℝ) ^ (lam - 1) * (c_lam * ((1 / 2 : ℝ) * (15 / 16 : ℝ) ^ (lam - 1))) := by
          ring
      _ ≤ 2 * (3 / 4 : ℝ) ^ (lam - 1) * 1 :=
          mul_le_mul_of_nonneg_left hc_bound (by positivity)
      _ = 2 * (3 / 4 : ℝ) ^ (lam - 1) := mul_one _
  have htotal : |(sphericalGegenbauerPoly ℝ d i).eval x| ≤
      (3 / 4 : ℝ) ^ i + 2 * (4 / 5 : ℝ) ^ (lam - 1) := by
    have hsum_g : c_lam * ∫ s in (-1 : ℝ)..1, g s ≤
        (3 / 4 : ℝ) ^ i + c_lam * (3 / 4 : ℝ) ^ (lam - 1) := by
      have hg_sum : ∫ s in (-1 : ℝ)..1, g s ≤
          (3 / 4 : ℝ) ^ i * (∫ s in (-1 : ℝ)..1, w s) + (3 / 4 : ℝ) ^ (lam - 1) := by
        linarith [hsplit_g, hmid, htailL, htailR]
      calc c_lam * ∫ s in (-1 : ℝ)..1, g s
        _ ≤ c_lam * ((3 / 4 : ℝ) ^ i * (∫ s in (-1 : ℝ)..1, w s) + (3 / 4 : ℝ) ^ (lam - 1)) :=
            mul_le_mul_of_nonneg_left hg_sum hc_pos.le
        _ = (3 / 4 : ℝ) ^ i * (c_lam * ∫ s in (-1 : ℝ)..1, w s) +
              c_lam * (3 / 4 : ℝ) ^ (lam - 1) := by ring
        _ = (3 / 4 : ℝ) ^ i + c_lam * (3 / 4 : ℝ) ^ (lam - 1) := by rw [hnorm_w, mul_one]
    exact habs_P.trans (hsum_g.trans (by linarith))
  exact htotal.trans (pow_add_rpow_le_exp hd hi)


/-- Explicit exponential lower bound at `1 / 2` for normalized spherical Gegenbauer polynomials:
for every `d ≥ 200` and every `i > 0`,
`P_{d, i}(1 / 2) ≥ -exp (-(1 / 100) * d)`. -/
theorem sphericalGegenbauerPoly_eval_half_ge_neg_exp {d : ℕ} (hd : 200 ≤ d) {i : ℕ} (hi : 0 < i) :
    -Real.exp (-(1 / 100 : ℝ) * (d : ℝ)) ≤ (sphericalGegenbauerPoly ℝ d i).eval (1 / 2) := by
  by_cases hdeg : 13 * i ≤ d + 11
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have hpos := (sphericalGegenbauerPoly_eval_half_pos_of_small_deg hdeg).2.1
    linarith [Real.exp_pos (-(1 / 100 : ℝ) * (d : ℝ))]
  · exact neg_le_of_abs_le (abs_sphericalGegenbauerPoly_eval_half_le_of_large_deg hd (by omega))

/-- Exponential lower bound at `1 / 2` for normalized spherical Gegenbauer polynomials
(Castro-Silva–de Oliveira Filho–Slot–Vallentin, 2022): there exist absolute constants `c > 0` and
`d₀ ≥ 3` such that `(sphericalGegenbauerPoly ℝ d i).eval (1 / 2) ≥ -exp (-c * d)` for all `d ≥ d₀`
and `i > 0`. -/
theorem exists_pos_sphericalGegenbauerPoly_eval_half_ge_neg_exp :
    ∃ c > 0, ∃ d₀ : ℕ, 3 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ i : ℕ, 0 < i →
        -Real.exp (-c * (d : ℝ)) ≤ (sphericalGegenbauerPoly ℝ d i).eval (1 / 2) :=
  ⟨1 / 100, by norm_num, 200, by omega,
    fun _ hd _ hi ↦ sphericalGegenbauerPoly_eval_half_ge_neg_exp hd hi⟩

end Papers.arxiv_2607_07991
