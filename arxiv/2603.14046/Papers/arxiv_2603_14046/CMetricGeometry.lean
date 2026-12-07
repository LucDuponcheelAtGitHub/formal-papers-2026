module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind Menon, Rakshak Adhikari, "Further
   Results on Null and Force-free Electromagnetic Fields", arXiv:2603.14046 (v1),
   https://arxiv.org/abs/2603.14046. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14046.MinkowskiWaveExample

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Appendix 5.2 (Geometry): Hong--Teo C-Metric, Principal Null Tetrad, and Shear-Free Congruence

This module formalizes the geometric setup of Appendix 5.2 of Govind Menon and Rakshak Adhikari,
*Further Results on Null and Force-free Electromagnetic Fields*, `arXiv:2603.14046v1`
(lines 801--820):

* The Hong--Teo C-metric `cMetric` on `cMetricDomain A M` in coordinates
  $(t, x, y, \varphi) = (p^0, p^1, p^2, p^3)$ with metric polynomials
  $G(x) = 1 - x^2 - 2AMx^3$ and $H(y) = y^2 - 1 - 2AMy^3$ (`cMetricG`, `cMetricH`).
* The principal null tetrad `(cMetricS, cMetricL, cMetricAlpha, cMetricN)`, proving
  `cMetric_isNullTetrad`, `cMetric_isNullGeodesicField`, `cMetric_admitsUniformEquipartition`,
  `cMetric_isShearFree`, `cMetric_isShearFreeNullCongruence`, and
  `cMetric_isNullFieldSheetFoliation`.
-/

public section

open Bundle Filter Lorentzian Module Set TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2603_14046

local notation "ℝ4" => EuclideanSpace ℝ (Fin 4)
local notation "I4" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

section CMetricGeometry

/-- Hong--Teo C-metric structure polynomial $G(x) = 1 - x^2 - 2 A M x^3$. -/
def cMetricG (A M x : ℝ) : ℝ :=
  1 - x ^ 2 - 2 * A * M * x ^ 3

/-- Definition lemma for `cMetricG`. -/
theorem cMetricG_def (A M x : ℝ) : cMetricG A M x = 1 - x ^ 2 - 2 * A * M * x ^ 3 := by rfl

/-- Hong--Teo C-metric structure polynomial $H(y) = y^2 - 1 - 2 A M y^3$. -/
def cMetricH (A M y : ℝ) : ℝ :=
  y ^ 2 - 1 - 2 * A * M * y ^ 3

/-- Definition lemma for `cMetricH`. -/
theorem cMetricH_def (A M y : ℝ) : cMetricH A M y = y ^ 2 - 1 - 2 * A * M * y ^ 3 := by rfl

/-- Smoothness of `cMetricG A M`. -/
theorem cMetricG_contDiff (A M : ℝ) : ContDiff ℝ ∞ (cMetricG A M) := by
  unfold cMetricG; fun_prop

/-- Smoothness of `cMetricH A M`. -/
theorem cMetricH_contDiff (A M : ℝ) : ContDiff ℝ ∞ (cMetricH A M) := by
  unfold cMetricH; fun_prop

/-- Derivative of `cMetricG A M`: $G'(x) = -2x - 6AMx^2$. -/
theorem hasDerivAt_cMetricG (A M x : ℝ) :
    HasDerivAt (cMetricG A M) (-2 * x - 6 * A * M * x ^ 2) x := by
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  exact (((hasDerivAt_const x 1).sub h2).sub (h3.const_mul (2 * A * M))).congr_deriv (by ring)

/-- Derivative of `cMetricH A M`: $H'(y) = 2y - 6AMy^2$. -/
theorem hasDerivAt_cMetricH (A M y : ℝ) :
    HasDerivAt (cMetricH A M) (2 * y - 6 * A * M * y ^ 2) y := by
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * y ^ 2) y := by simpa using hasDerivAt_pow 3 y
  exact ((h2.sub (hasDerivAt_const y 1)).sub (h3.const_mul (2 * A * M))).congr_deriv (by ring)

/-- Open coordinate chart domain $\{p = (t, x, y, \varphi) \mid x + y > 0,\; G(x) > 0,\;
H(y) > 0\}$ for the Hong--Teo C-metric. -/
def cMetricDomain (A M : ℝ) : Opens ℝ4 where
  carrier := {p | 0 < p 1 + p 2 ∧ 0 < cMetricG A M (p 1) ∧ 0 < cMetricH A M (p 2)}
  is_open' :=
    (isOpen_lt continuous_const ((EuclideanSpace.proj 1 : ℝ4 →L[ℝ] ℝ).continuous.add
      (EuclideanSpace.proj 2 : ℝ4 →L[ℝ] ℝ).continuous)).inter
      ((isOpen_lt continuous_const ((cMetricG_contDiff A M).continuous.comp
        (EuclideanSpace.proj 1 : ℝ4 →L[ℝ] ℝ).continuous)).inter
        (isOpen_lt continuous_const ((cMetricH_contDiff A M).continuous.comp
          (EuclideanSpace.proj 2 : ℝ4 →L[ℝ] ℝ).continuous)))

private def cVec4 (t x y φ : ℝ) : ℝ4 := WithLp.toLp 2 ![t, x, y, φ]

/-- Concrete witness point `(0, 0, 2, 0)` lying in `cMetricDomain A M` whenever `16 * A * M < 3`
(in particular for $A = 1$, $M = 1/10$). -/
theorem cMetricDomain_mem_witness (A M : ℝ) (hAM : 16 * A * M < 3) :
    WithLp.toLp 2 ![0, 0, 2, 0] ∈ cMetricDomain A M := by
  refine ⟨by simp, by simp [cMetricG], ?_⟩
  simp [cMetricH]; linarith

/-- Diagonal metric entries $(g_{tt}, g_{xx}, g_{yy}, g_{\varphi\varphi})$ of the C-metric in
coordinates $(t, x, y, \varphi)$. -/
def cMetricDiag (A M : ℝ) (p : ℝ4) : Fin 4 → ℝ :=
  ![-cMetricH A M (p 2) / (A ^ 2 * (p 1 + p 2) ^ 2),
    1 / (A ^ 2 * (p 1 + p 2) ^ 2 * cMetricG A M (p 1)),
    1 / (A ^ 2 * (p 1 + p 2) ^ 2 * cMetricH A M (p 2)),
    cMetricG A M (p 1) / (A ^ 2 * (p 1 + p 2) ^ 2)]

/-- Definition lemma for `cMetricDiag`. -/
theorem cMetricDiag_def (A M : ℝ) (p : ℝ4) :
    cMetricDiag A M p =
      ![-cMetricH A M (p 2) / (A ^ 2 * (p 1 + p 2) ^ 2),
        1 / (A ^ 2 * (p 1 + p 2) ^ 2 * cMetricG A M (p 1)),
        1 / (A ^ 2 * (p 1 + p 2) ^ 2 * cMetricH A M (p 2)),
        cMetricG A M (p 1) / (A ^ 2 * (p 1 + p 2) ^ 2)] := by
  rfl

private theorem cMetricDiag_contDiffOn (U : Opens ℝ4) (A M : ℝ) (hA : A ≠ 0)
    (hU : (U : Set ℝ4) ⊆ cMetricDomain A M) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun p ↦ cMetricDiag A M p i) U := by
  have hp1 : ContDiff ℝ ∞ (fun p : ℝ4 ↦ p 1) := (EuclideanSpace.proj 1 : ℝ4 →L[ℝ] ℝ).contDiff
  have hp2 : ContDiff ℝ ∞ (fun p : ℝ4 ↦ p 2) := (EuclideanSpace.proj 2 : ℝ4 →L[ℝ] ℝ).contDiff
  have hxy : ContDiff ℝ ∞ (fun p : ℝ4 ↦ A ^ 2 * (p 1 + p 2) ^ 2) :=
    contDiff_const.mul ((hp1.add hp2).pow 2)
  have hxy_nz : ∀ p ∈ U, A ^ 2 * (p 1 + p 2) ^ 2 ≠ 0 := fun p hp ↦
    mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 2 (hU hp).1.ne')
  have hG : ContDiff ℝ ∞ (fun p : ℝ4 ↦ cMetricG A M (p 1)) := (cMetricG_contDiff A M).comp hp1
  have hH : ContDiff ℝ ∞ (fun p : ℝ4 ↦ cMetricH A M (p 2)) := (cMetricH_contDiff A M).comp hp2
  fin_cases i
  · exact hH.neg.contDiffOn.div hxy.contDiffOn hxy_nz
  · exact contDiffOn_const.div (hxy.mul hG).contDiffOn fun p hp ↦
      mul_ne_zero (hxy_nz p hp) (hU hp).2.1.ne'
  · exact contDiffOn_const.div (hxy.mul hH).contDiffOn fun p hp ↦
      mul_ne_zero (hxy_nz p hp) (hU hp).2.2.ne'
  · exact hG.contDiffOn.div hxy.contDiffOn hxy_nz

/-- Smooth Lorentzian Hong--Teo C-metric on any open subdomain $U \subseteq \mathrm{cMetricDomain}$.
-/
def cMetricOn (U : Opens ℝ4) (A M : ℝ) (hA : A ≠ 0)
    (hU : (U : Set ℝ4) ⊆ cMetricDomain A M) :
    ContMDiffNondegenerateMetric (I := I4) (M := U) :=
  mkCoordMetric U (fun p ↦ Matrix.diagonal (cMetricDiag A M p))
    (fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simpa [Matrix.diagonal_apply] using cMetricDiag_contDiffOn U A M hA hU i
      · simpa [Matrix.diagonal_apply, hij] using
          (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ ↦ (0 : ℝ)) (U : Set ℝ4)))
    (fun _ _ ↦ Matrix.isSymm_diagonal _)
    (fun p hp ↦ by
      rw [Matrix.det_diagonal, Fin.prod_univ_four]
      have hxy : p 1 + p 2 ≠ 0 := (hU hp).1.ne'
      have hG : cMetricG A M (p 1) ≠ 0 := (hU hp).2.1.ne'
      have hH : cMetricH A M (p 2) ≠ 0 := (hU hp).2.2.ne'
      have hdet : cMetricDiag A M p 0 * cMetricDiag A M p 1 * cMetricDiag A M p 2 *
          cMetricDiag A M p 3 = -((A ^ 2 * (p 1 + p 2) ^ 2) ^ 4)⁻¹ := by
        simp [cMetricDiag]; field_simp [hA, hxy, hG, hH]
      rw [hdet]; simp [hA, hxy])

/-- Smooth Hong--Teo C-metric on `cMetricDomain A M`. -/
def cMetric (A M : ℝ) (hA : A ≠ 0) :
    ContMDiffNondegenerateMetric (I := I4) (M := cMetricDomain A M) :=
  cMetricOn (cMetricDomain A M) A M hA Subset.rfl

/-- Definition lemma for `cMetric`. -/
theorem cMetric_def (A M : ℝ) (hA : A ≠ 0) :
    cMetric A M hA = cMetricOn (cMetricDomain A M) A M hA Subset.rfl := by
  rfl

/-- Canonical coordinate orientation on an open subdomain of `cMetricDomain A M`. -/
def cMetricOrientationOn (U : Opens ℝ4) : Orientation I4 U (Fin 4) :=
  coordOrientation U

/-- Canonical coordinate orientation on `cMetricDomain A M`. -/
def cMetricOrientation (A M : ℝ) : Orientation I4 (cMetricDomain A M) (Fin 4) :=
  cMetricOrientationOn (cMetricDomain A M)

/-- Definition lemma for `cMetricOrientation`. -/
theorem cMetricOrientation_def (A M : ℝ) :
    cMetricOrientation A M = cMetricOrientationOn (cMetricDomain A M) := by
  rfl

/-- Pointwise coordinate evaluation of `cMetricOn U A M hA hU`. -/
theorem cMetricOn_apply (U : Opens ℝ4) (A M : ℝ) (hA : A ≠ 0)
    (hU : (U : Set ℝ4) ⊆ cMetricDomain A M) (p : U) (v w : TangentSpace I4 p) :
    cMetricOn U A M hA hU p v w =
      ∑ i : Fin 4, cMetricDiag A M p.1 i *
        tangentCoordEquiv U p v i * tangentCoordEquiv U p w i := by
  rw [cMetricOn, mkCoordMetric_apply]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-- Expanded diagonal coordinate formula for `cMetricOn U A M hA hU`. -/
theorem cMetricOn_diag_apply (U : Opens ℝ4) (A M : ℝ) (hA : A ≠ 0)
    (hU : (U : Set ℝ4) ⊆ cMetricDomain A M) (p : U) (v w : TangentSpace I4 p) :
    cMetricOn U A M hA hU p v w =
      (-cMetricH A M (p.1 2) / (A ^ 2 * (p.1 1 + p.1 2) ^ 2)) *
          tangentCoordEquiv U p v 0 * tangentCoordEquiv U p w 0 +
        (1 / (A ^ 2 * (p.1 1 + p.1 2) ^ 2 * cMetricG A M (p.1 1))) *
          tangentCoordEquiv U p v 1 * tangentCoordEquiv U p w 1 +
        (1 / (A ^ 2 * (p.1 1 + p.1 2) ^ 2 * cMetricH A M (p.1 2))) *
          tangentCoordEquiv U p v 2 * tangentCoordEquiv U p w 2 +
        (cMetricG A M (p.1 1) / (A ^ 2 * (p.1 1 + p.1 2) ^ 2)) *
          tangentCoordEquiv U p v 3 * tangentCoordEquiv U p w 3 := by
  rw [cMetricOn_apply, Fin.sum_univ_four]; simp [cMetricDiag]

private theorem two_apply_leviCivita_cMetric_l_coordVec (U : Opens ℝ4) (A M : ℝ) (hA : A ≠ 0)
    (hU : (U : Set ℝ4) ⊆ cMetricDomain A M)
    (l : Cₛ^∞⟮I4; ℝ4, fun p : U ↦ TangentSpace I4 p⟯)
    {p : U} {L₀ : ℝ4 → ℝ4}
    (hL₀ : ∀ q : U, tangentCoordEquiv U q (l q) = L₀ q.1)
    (hLdiff : ∀ j, DifferentiableAt ℝ (fun y ↦ L₀ y j) p.1)
    (hll : ∀ q : U, cMetricOn U A M hA hU q (l q) (l q) = 0)
    (k : Fin 4) {gLk : ℝ4 → ℝ}
    (hgLk : ∀ q : U, cMetricOn U A M hA hU q (l q) (coordVec U k q) = gLk q.1)
    (hgLk_diff : DifferentiableAt ℝ gLk p.1) {dgLk : Fin 4 → ℝ}
    (hdgLk : ∀ i, HasDerivAt (fun τ : ℝ ↦ gLk (p.1 + τ • EuclideanSpace.single i (1 : ℝ)))
      (dgLk i) 0)
    {dDiag : Fin 4 → ℝ}
    (hdDiag : ∀ i, HasDerivAt
      (fun τ : ℝ ↦ cMetricDiag A M (p.1 + τ • EuclideanSpace.single k (1 : ℝ)) i)
      (dDiag i) 0) :
    2 * cMetricOn U A M hA hU p ((cMetricOn U A M hA hU).leviCivitaConnection l p (l p))
        (coordVec U k p) =
      2 * (∑ i : Fin 4, L₀ p.1 i * dgLk i) -
        ∑ i : Fin 4, dDiag i * L₀ p.1 i ^ 2 := by
  let g := cMetricOn U A M hA hU
  have hkos := two_apply_leviCivitaConnection_eq U g l l (coordVec U k) p
  have h12 : mvfderiv I4 (fun q ↦ g q (l q) (coordVec U k q)) p (l p) =
      ∑ i : Fin 4, L₀ p.1 i * dgLk i := by
    rw [mvfderiv_coord_eq_sum_partial U hgLk hgLk_diff hdgLk (l p), hL₀ p]
  have h3 : mvfderiv I4 (fun q ↦ g q (l q) (l q)) p (coordVec U k p) = 0 := by
    rw [show (fun q : U ↦ g q (l q) (l q)) = fun _ ↦ (0 : ℝ) from funext hll, mvfderiv_const]
    simp
  have hL_deriv : ∀ j i, HasDerivAt
      (fun τ : ℝ ↦ L₀ (p.1 + τ • EuclideanSpace.single i (1 : ℝ)) j)
      (fderiv ℝ (fun y ↦ L₀ y j) p.1 (EuclideanSpace.single i (1 : ℝ))) 0 :=
    fun j i ↦ hasDerivAt_coord_add (hLdiff j) i
  have hbr_k : ∀ i : Fin 4,
      tangentCoordEquiv U p (mlieBracket I4 l (coordVec U k) p) i =
        -fderiv ℝ (fun y ↦ L₀ y i) p.1 (EuclideanSpace.single k (1 : ℝ)) := fun i ↦ by
    rw [mlieBracket_coord_component U l (coordVec U k) hL₀
      (fun q ↦ coordVec_eq_single U k q) hLdiff (fun _ ↦ differentiableAt_const _) hL_deriv
      (fun _ _ ↦ hasDerivAt_const _ _) i]; simp
  have h45 : g p (l p) (mlieBracket I4 l (coordVec U k) p) =
      -∑ i : Fin 4, cMetricDiag A M p.1 i * L₀ p.1 i *
        fderiv ℝ (fun y ↦ L₀ y i) p.1 (EuclideanSpace.single k (1 : ℝ)) := by
    rw [cMetricOn_apply, hL₀ p]; simp only [hbr_k, mul_neg, Finset.sum_neg_distrib]
  have hll_zero : (fun τ : ℝ ↦
      ∑ i : Fin 4, cMetricDiag A M (p.1 + τ • EuclideanSpace.single k (1 : ℝ)) i *
        L₀ (p.1 + τ • EuclideanSpace.single k (1 : ℝ)) i ^ 2) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
    have hcont : ContinuousAt (fun τ : ℝ ↦ p.1 + τ • EuclideanSpace.single k (1 : ℝ)) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hnh : p.1 + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ) ∈ (U : Set ℝ4) := by simp
    filter_upwards [hcont.preimage_mem_nhds (U.isOpen.mem_nhds hnh)] with τ hτ
    have hq := hll ⟨p.1 + τ • EuclideanSpace.single k (1 : ℝ), hτ⟩
    rw [cMetricOn_apply, hL₀] at hq
    simpa [sq, mul_assoc] using hq
  have hll_deriv : HasDerivAt (fun τ : ℝ ↦
      ∑ i : Fin 4, cMetricDiag A M (p.1 + τ • EuclideanSpace.single k (1 : ℝ)) i *
        L₀ (p.1 + τ • EuclideanSpace.single k (1 : ℝ)) i ^ 2) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hll_zero
  have hll_prod : HasDerivAt (fun τ : ℝ ↦
      ∑ i : Fin 4, cMetricDiag A M (p.1 + τ • EuclideanSpace.single k (1 : ℝ)) i *
        L₀ (p.1 + τ • EuclideanSpace.single k (1 : ℝ)) i ^ 2)
      (∑ i : Fin 4, (dDiag i * L₀ p.1 i ^ 2 +
        cMetricDiag A M p.1 i * (2 * L₀ p.1 i *
          fderiv ℝ (fun y ↦ L₀ y i) p.1 (EuclideanSpace.single k (1 : ℝ))))) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hLsq : HasDerivAt
        (fun τ : ℝ ↦ L₀ (p.1 + τ • EuclideanSpace.single k (1 : ℝ)) i ^ 2)
        (2 * L₀ p.1 i * fderiv ℝ (fun y ↦ L₀ y i) p.1 (EuclideanSpace.single k (1 : ℝ))) 0 :=
      ((hL_deriv i k).pow 2).congr_deriv (by simp)
    exact ((hdDiag i).fun_mul hLsq).congr_deriv (by simp)
  have hsum_id := hll_prod.unique hll_deriv
  have h6 : g p (coordVec U k p) (mlieBracket I4 l l p) = 0 := by
    have hz : mlieBracket I4 l l p = 0 := by rw [mlieBracket_self]; rfl
    rw [hz, (g p _).map_zero]
  change 2 * g p (g.leviCivitaConnection l p (l p)) (coordVec U k p) = _
  rw [hkos, h12, h3, h45, h6]
  have hs : (∑ i : Fin 4, (dDiag i * L₀ p.1 i ^ 2 +
      cMetricDiag A M p.1 i * (2 * L₀ p.1 i *
        fderiv ℝ (fun y ↦ L₀ y i) p.1 (EuclideanSpace.single k (1 : ℝ))))) =
      (∑ i : Fin 4, dDiag i * L₀ p.1 i ^ 2) +
        2 * ∑ i : Fin 4, cMetricDiag A M p.1 i * L₀ p.1 i *
          fderiv ℝ (fun y ↦ L₀ y i) p.1 (EuclideanSpace.single k (1 : ℝ)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [hsum_id, hs]

end CMetricGeometry

section CMetricTetradAndShear

/-- Principal null vector field $l$ restricted to an open subdomain $U \subseteq
\mathrm{cMetricDomain}$. -/
def cMetricLOn (U : Opens ℝ4) (A M : ℝ) (hU : (U : Set ℝ4) ⊆ cMetricDomain A M) :
    Cₛ^∞⟮I4; ℝ4, fun p : U ↦ TangentSpace I4 p⟯ :=
  mkCoordVecField U
    ![fun p ↦ (p 1 + p 2) ^ 2 / cMetricH A M (p 2), fun _ ↦ 0, fun p ↦ (p 1 + p 2) ^ 2, fun _ ↦ 0]
    (fun i ↦ by
      have hp1 : ContDiff ℝ ∞ (fun p : ℝ4 ↦ p 1) := (EuclideanSpace.proj 1 : ℝ4 →L[ℝ] ℝ).contDiff
      have hp2 : ContDiff ℝ ∞ (fun p : ℝ4 ↦ p 2) := (EuclideanSpace.proj 2 : ℝ4 →L[ℝ] ℝ).contDiff
      have hH := (cMetricH_contDiff A M).comp hp2
      fin_cases i
      · exact ((hp1.add hp2).pow 2).contDiffOn.div hH.contDiffOn fun p hp ↦ (hU hp).2.2.ne'
      · exact contDiffOn_const
      · exact ((hp1.add hp2).pow 2).contDiffOn
      · exact contDiffOn_const)

/-- Orthogonal spacelike vector field $s = (x + y) A \sqrt{G(x)}\,\partial_x$ on an open
subdomain $U \subseteq \mathrm{cMetricDomain}$. -/
def cMetricSOn (U : Opens ℝ4) (A M : ℝ) (hU : (U : Set ℝ4) ⊆ cMetricDomain A M) :
    Cₛ^∞⟮I4; ℝ4, fun p : U ↦ TangentSpace I4 p⟯ :=
  mkCoordVecField U
    ![fun _ ↦ 0, fun p ↦ (p 1 + p 2) * A * Real.sqrt (cMetricG A M (p 1)), fun _ ↦ 0, fun _ ↦ 0]
    (fun i ↦ by
      have hp1 : ContDiff ℝ ∞ (fun p : ℝ4 ↦ p 1) := (EuclideanSpace.proj 1 : ℝ4 →L[ℝ] ℝ).contDiff
      have hp2 : ContDiff ℝ ∞ (fun p : ℝ4 ↦ p 2) := (EuclideanSpace.proj 2 : ℝ4 →L[ℝ] ℝ).contDiff
      have hsq : ContDiffOn ℝ ∞ (fun p : ℝ4 ↦ Real.sqrt (cMetricG A M (p 1))) U := fun p hp ↦
        ((Real.contDiffAt_sqrt (hU hp).2.1.ne').comp p
          ((cMetricG_contDiff A M).comp hp1).contDiffAt).contDiffWithinAt
      fin_cases i
      · exact contDiffOn_const
      · exact (((hp1.add hp2).mul contDiff_const).contDiffOn).mul hsq
      · exact contDiffOn_const
      · exact contDiffOn_const)

/-- Transverse spacelike vector field $\alpha = -\frac{(x + y) A}{\sqrt{G(x)}}\,\partial_\varphi$ on
an open subdomain $U \subseteq \mathrm{cMetricDomain}$. -/
def cMetricAlphaOn (U : Opens ℝ4) (A M : ℝ) (hU : (U : Set ℝ4) ⊆ cMetricDomain A M) :
    Cₛ^∞⟮I4; ℝ4, fun p : U ↦ TangentSpace I4 p⟯ :=
  mkCoordVecField U
    ![fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
      fun p ↦ -((p 1 + p 2) * A / Real.sqrt (cMetricG A M (p 1)))]
    (fun i ↦ by
      have hp1 : ContDiff ℝ ∞ (fun p : ℝ4 ↦ p 1) := (EuclideanSpace.proj 1 : ℝ4 →L[ℝ] ℝ).contDiff
      have hp2 : ContDiff ℝ ∞ (fun p : ℝ4 ↦ p 2) := (EuclideanSpace.proj 2 : ℝ4 →L[ℝ] ℝ).contDiff
      have hsq : ContDiffOn ℝ ∞ (fun p : ℝ4 ↦ Real.sqrt (cMetricG A M (p 1))) U := fun p hp ↦
        ((Real.contDiffAt_sqrt (hU hp).2.1.ne').comp p
          ((cMetricG_contDiff A M).comp hp1).contDiffAt).contDiffWithinAt
      fin_cases i
      · exact contDiffOn_const
      · exact contDiffOn_const
      · exact contDiffOn_const
      · exact (((hp1.add hp2).mul contDiff_const).contDiffOn.div hsq fun p hp ↦
          Real.sqrt_ne_zero'.mpr (hU hp).2.1).neg)

/-- Auxiliary null vector field $n = \frac{A^2}{2}(\partial_t - H(y)\,\partial_y)$ on an open
subdomain $U \subseteq \mathrm{cMetricDomain}$. -/
def cMetricNOn (U : Opens ℝ4) (A M : ℝ) :
    Cₛ^∞⟮I4; ℝ4, fun p : U ↦ TangentSpace I4 p⟯ :=
  mkCoordVecField U
    ![fun _ ↦ A ^ 2 / 2, fun _ ↦ 0, fun p ↦ -(A ^ 2 * cMetricH A M (p 2) / 2), fun _ ↦ 0]
    (fun i ↦ by
      have hH := (cMetricH_contDiff A M).comp (EuclideanSpace.proj 2 : ℝ4 →L[ℝ] ℝ).contDiff
      fin_cases i
      · exact contDiffOn_const
      · exact contDiffOn_const
      · exact ((contDiff_const.mul hH).div_const 2).neg.contDiffOn
      · exact contDiffOn_const)

/-- Principal null geodesic congruence $l = (x + y)^2 (H(y)^{-1} \partial_t + \partial_y)$ on
`cMetricDomain A M`. -/
def cMetricL (A M : ℝ) :
    Cₛ^∞⟮I4; ℝ4, fun p : cMetricDomain A M ↦ TangentSpace I4 p⟯ :=
  cMetricLOn (cMetricDomain A M) A M Subset.rfl

/-- Definition lemma for `cMetricL`. -/
theorem cMetricL_def (A M : ℝ) :
    cMetricL A M = cMetricLOn (cMetricDomain A M) A M Subset.rfl := by
  rfl

/-- Unit spacelike vector field $s = (x + y) A \sqrt{G(x)}\,\partial_x$ on `cMetricDomain A M`. -/
def cMetricS (A M : ℝ) :
    Cₛ^∞⟮I4; ℝ4, fun p : cMetricDomain A M ↦ TangentSpace I4 p⟯ :=
  cMetricSOn (cMetricDomain A M) A M Subset.rfl

/-- Definition lemma for `cMetricS`. -/
theorem cMetricS_def (A M : ℝ) :
    cMetricS A M = cMetricSOn (cMetricDomain A M) A M Subset.rfl := by
  rfl

/-- Unit spacelike vector field $\alpha = -\frac{(x + y) A}{\sqrt{G(x)}}\,\partial_\varphi$ on
`cMetricDomain A M`. -/
def cMetricAlpha (A M : ℝ) :
    Cₛ^∞⟮I4; ℝ4, fun p : cMetricDomain A M ↦ TangentSpace I4 p⟯ :=
  cMetricAlphaOn (cMetricDomain A M) A M Subset.rfl

/-- Definition lemma for `cMetricAlpha`. -/
theorem cMetricAlpha_def (A M : ℝ) :
    cMetricAlpha A M = cMetricAlphaOn (cMetricDomain A M) A M Subset.rfl := by
  rfl

/-- Auxiliary null vector field $n = \frac{A^2}{2}(\partial_t - H(y)\,\partial_y)$ on
`cMetricDomain A M`. -/
def cMetricN (A M : ℝ) :
    Cₛ^∞⟮I4; ℝ4, fun p : cMetricDomain A M ↦ TangentSpace I4 p⟯ :=
  cMetricNOn (cMetricDomain A M) A M

/-- Definition lemma for `cMetricN`. -/
theorem cMetricN_def (A M : ℝ) :
    cMetricN A M = cMetricNOn (cMetricDomain A M) A M := by
  rfl

/-- Coordinate representation of `cMetricLOn`. -/
theorem cMetricLOn_coord (U : Opens ℝ4) (A M : ℝ) (hU : (U : Set ℝ4) ⊆ cMetricDomain A M)
    (p : U) :
    tangentCoordEquiv U p (cMetricLOn U A M hU p) =
      WithLp.toLp 2 ![(p.1 1 + p.1 2) ^ 2 / cMetricH A M (p.1 2), 0, (p.1 1 + p.1 2) ^ 2, 0] := by
  ext j; fin_cases j <;> simp [cMetricLOn]

/-- Coordinate component evaluation of `cMetricLOn`. -/
@[simp]
theorem cMetricLOn_coord_apply (U : Opens ℝ4) (A M : ℝ) (hU : (U : Set ℝ4) ⊆ cMetricDomain A M)
    (p : U) (j : Fin 4) :
    tangentCoordEquiv U p (cMetricLOn U A M hU p) j =
      ![((p.1 1 + p.1 2) ^ 2 / cMetricH A M (p.1 2)), 0, (p.1 1 + p.1 2) ^ 2, 0] j := by
  fin_cases j <;> simp [cMetricLOn]

/-- Coordinate component evaluation of `cMetricSOn`. -/
@[simp]
theorem cMetricSOn_coord_apply (U : Opens ℝ4) (A M : ℝ) (hU : (U : Set ℝ4) ⊆ cMetricDomain A M)
    (p : U) (j : Fin 4) :
    tangentCoordEquiv U p (cMetricSOn U A M hU p) j =
      ![0, (p.1 1 + p.1 2) * A * Real.sqrt (cMetricG A M (p.1 1)), 0, 0] j := by
  fin_cases j <;> simp [cMetricSOn]

/-- Coordinate component evaluation of `cMetricAlphaOn`. -/
@[simp]
theorem cMetricAlphaOn_coord_apply (U : Opens ℝ4) (A M : ℝ) (hU : (U : Set ℝ4) ⊆ cMetricDomain A M)
    (p : U) (j : Fin 4) :
    tangentCoordEquiv U p (cMetricAlphaOn U A M hU p) j =
      ![0, 0, 0, -((p.1 1 + p.1 2) * A / Real.sqrt (cMetricG A M (p.1 1)))] j := by
  fin_cases j <;> simp [cMetricAlphaOn]

private theorem cMetricLOn_coord_cVec4 (U : Opens ℝ4) (A M : ℝ)
    (hU : (U : Set ℝ4) ⊆ cMetricDomain A M) (p : U) :
    tangentCoordEquiv U p (cMetricLOn U A M hU p) =
      cVec4 ((p.1 1 + p.1 2) ^ 2 / cMetricH A M (p.1 2)) 0 ((p.1 1 + p.1 2) ^ 2) 0 :=
  cMetricLOn_coord U A M hU p

private theorem cMetricSOn_coord (U : Opens ℝ4) (A M : ℝ) (hU : (U : Set ℝ4) ⊆ cMetricDomain A M)
    (p : U) :
    tangentCoordEquiv U p (cMetricSOn U A M hU p) =
      cVec4 0 ((p.1 1 + p.1 2) * A * Real.sqrt (cMetricG A M (p.1 1))) 0 0 := by
  ext j; fin_cases j <;> simp [cMetricSOn, cVec4]

private theorem cMetricAlphaOn_coord (U : Opens ℝ4) (A M : ℝ)
    (hU : (U : Set ℝ4) ⊆ cMetricDomain A M) (p : U) :
    tangentCoordEquiv U p (cMetricAlphaOn U A M hU p) =
      cVec4 0 0 0 (-((p.1 1 + p.1 2) * A / Real.sqrt (cMetricG A M (p.1 1)))) := by
  ext j; fin_cases j <;> simp [cMetricAlphaOn, cVec4]

/-- Smooth null-tetrad verification on any open subdomain $U \subseteq \mathrm{cMetricDomain}$. -/
theorem cMetricOn_isNullTetrad (U : Opens ℝ4) (A M : ℝ) (hA : A ≠ 0)
    (hU : (U : Set ℝ4) ⊆ cMetricDomain A M) :
    IsNullTetrad (cMetricOn U A M hA hU) (cMetricSOn U A M hU) (cMetricLOn U A M hU)
      (cMetricAlphaOn U A M hU) (cMetricNOn U A M) := by
  rw [isNullTetrad_iff]; intro p
  have hr : p.1 1 + p.1 2 ≠ 0 := (hU p.2).1.ne'
  have hG : 0 < cMetricG A M (p.1 1) := (hU p.2).2.1
  have hH : cMetricH A M (p.1 2) ≠ 0 := (hU p.2).2.2.ne'
  have hsG : Real.sqrt (cMetricG A M (p.1 1)) ≠ 0 := Real.sqrt_ne_zero'.mpr hG
  have hsq : Real.sqrt (cMetricG A M (p.1 1)) ^ 2 = cMetricG A M (p.1 1) := Real.sq_sqrt hG.le
  simp only [cMetricOn_diag_apply, cMetricSOn, cMetricLOn, cMetricAlphaOn, cMetricNOn,
    mkCoordVecField_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  generalize Real.sqrt (cMetricG A M (p.1 1)) = sG at hsG hsq ⊢
  rw [← hsq]
  generalize cMetricH A M (p.1 2) = H0 at hH ⊢
  generalize p.1 1 + p.1 2 = r0 at hr ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (field_simp [hA, hr, hH, hsG]; ring)

private theorem differentiableAt_fun_div {f g : ℝ4 → ℝ} {p : ℝ4}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hg0 : g p ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ f y / g y) p :=
  (hf.fun_mul (hg.fun_inv hg0)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)

private theorem cMetric_hasDerivAt_L₀ (A M : ℝ) {p : ℝ4} (hH : cMetricH A M (p 2) ≠ 0) :
    let L₀ : ℝ4 → ℝ4 := fun y ↦
      cVec4 ((y 1 + y 2) ^ 2 / cMetricH A M (y 2)) 0 ((y 1 + y 2) ^ 2) 0
    (∀ j, DifferentiableAt ℝ (fun y ↦ L₀ y j) p) ∧
    (∀ i, HasDerivAt (fun τ : ℝ ↦ L₀ (p + τ • EuclideanSpace.single i (1 : ℝ)) 0)
      (![0, 2 * (p 1 + p 2) / cMetricH A M (p 2),
        (2 * (p 1 + p 2) * cMetricH A M (p 2) -
          (p 1 + p 2) ^ 2 * (2 * p 2 - 6 * A * M * p 2 ^ 2)) / cMetricH A M (p 2) ^ 2, 0] i) 0) ∧
    (∀ i, HasDerivAt (fun τ : ℝ ↦ L₀ (p + τ • EuclideanSpace.single i (1 : ℝ)) 2)
      (![0, 2 * (p 1 + p 2), 2 * (p 1 + p 2), 0] i) 0) := by
  intro L₀
  have hp1 : DifferentiableAt ℝ (fun y : ℝ4 ↦ y 1) p :=
    (EuclideanSpace.proj 1 : ℝ4 →L[ℝ] ℝ).differentiableAt
  have hp2 : DifferentiableAt ℝ (fun y : ℝ4 ↦ y 2) p :=
    (EuclideanSpace.proj 2 : ℝ4 →L[ℝ] ℝ).differentiableAt
  have hHd : DifferentiableAt ℝ (fun y : ℝ4 ↦ cMetricH A M (y 2)) p :=
    ((cMetricH_contDiff A M).comp (EuclideanSpace.proj 2 : ℝ4 →L[ℝ] ℝ).contDiff).differentiable
      (by simp) p
  have hdiff : ∀ j, DifferentiableAt ℝ (fun y ↦ L₀ y j) p := fun j ↦ by
    fin_cases j
    · have h0 : DifferentiableAt ℝ (fun y : ℝ4 ↦ (y 1 + y 2) ^ 2 / cMetricH A M (y 2)) p :=
        differentiableAt_fun_div ((hp1.fun_add hp2).fun_pow 2) hHd hH
      exact h0.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [L₀, cVec4])
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [L₀, cVec4])
    · have h2 : DifferentiableAt ℝ (fun y : ℝ4 ↦ (y 1 + y 2) ^ 2) p :=
        (hp1.fun_add hp2).fun_pow 2
      exact h2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [L₀, cVec4])
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [L₀, cVec4])
  refine ⟨hdiff, fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
  · exact (hasDerivAt_const (0 : ℝ) (L₀ p 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp [L₀, cVec4])
  · have hsum : HasDerivAt (fun τ : ℝ ↦ (p 1 + τ + p 2) ^ 2) (2 * (p 1 + p 2)) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ p 1 + τ + p 2) 1 0 :=
        (((hasDerivAt_const (0 : ℝ) (p 1)).add (hasDerivAt_id (0 : ℝ))).add_const
          (p 2)).congr_deriv (by ring)
      exact ((hasDerivAt_pow 2 (p 1 + p 2)).comp_of_eq (0 : ℝ) h1 (by ring)).congr_deriv (by simp)
    have hq : HasDerivAt (fun τ : ℝ ↦ L₀ (p + τ • EuclideanSpace.single 1 (1 : ℝ)) 0)
        ((2 * (p 1 + p 2)) / cMetricH A M (p 2)) 0 :=
      (hsum.div_const (cMetricH A M (p 2))).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by simp [L₀, cVec4])
    simpa using hq
  · have hsum : HasDerivAt (fun τ : ℝ ↦ (p 1 + (p 2 + τ)) ^ 2) (2 * (p 1 + p 2)) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ p 1 + (p 2 + τ)) 1 0 :=
        ((hasDerivAt_const (0 : ℝ) (p 1)).add ((hasDerivAt_const (0 : ℝ) (p 2)).add
          (hasDerivAt_id (0 : ℝ)))).congr_deriv (by ring)
      exact ((hasDerivAt_pow 2 (p 1 + p 2)).comp_of_eq (0 : ℝ) h1 (by ring)).congr_deriv (by simp)
    have hH' : HasDerivAt (fun τ : ℝ ↦ cMetricH A M (p 2 + τ))
        (2 * p 2 - 6 * A * M * p 2 ^ 2) 0 :=
      ((hasDerivAt_cMetricH A M (p 2)).comp_of_eq (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) (p 2)).add (hasDerivAt_id (0 : ℝ)))
        (add_zero _).symm).congr_deriv (by simp)
    have hq : HasDerivAt (fun τ : ℝ ↦ L₀ (p + τ • EuclideanSpace.single 2 (1 : ℝ)) 0)
        ((2 * (p 1 + p 2) * cMetricH A M (p 2) -
          (p 1 + p 2) ^ 2 * (2 * p 2 - 6 * A * M * p 2 ^ 2)) / cMetricH A M (p 2) ^ 2) 0 :=
      ((hsum.div hH' (by simpa using hH)).congr_deriv
        (by simp only [add_zero])).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by simp [L₀, cVec4])
    simpa using hq
  · exact (hasDerivAt_const (0 : ℝ) (L₀ p 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp [L₀, cVec4])
  · exact (hasDerivAt_const (0 : ℝ) (L₀ p 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp [L₀, cVec4])
  · have hsum : HasDerivAt (fun τ : ℝ ↦ (p 1 + τ + p 2) ^ 2) (2 * (p 1 + p 2)) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ p 1 + τ + p 2) 1 0 :=
        (((hasDerivAt_const (0 : ℝ) (p 1)).add (hasDerivAt_id (0 : ℝ))).add_const
          (p 2)).congr_deriv (by ring)
      exact ((hasDerivAt_pow 2 (p 1 + p 2)).comp_of_eq (0 : ℝ) h1 (by ring)).congr_deriv (by simp)
    have hq : HasDerivAt (fun τ : ℝ ↦ L₀ (p + τ • EuclideanSpace.single 1 (1 : ℝ)) 2)
        (2 * (p 1 + p 2)) 0 :=
      hsum.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp [L₀, cVec4])
    simpa using hq
  · have hsum : HasDerivAt (fun τ : ℝ ↦ (p 1 + (p 2 + τ)) ^ 2) (2 * (p 1 + p 2)) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ p 1 + (p 2 + τ)) 1 0 :=
        ((hasDerivAt_const (0 : ℝ) (p 1)).add ((hasDerivAt_const (0 : ℝ) (p 2)).add
          (hasDerivAt_id (0 : ℝ)))).congr_deriv (by ring)
      exact ((hasDerivAt_pow 2 (p 1 + p 2)).comp_of_eq (0 : ℝ) h1 (by ring)).congr_deriv (by simp)
    have hq : HasDerivAt (fun τ : ℝ ↦ L₀ (p + τ • EuclideanSpace.single 2 (1 : ℝ)) 2)
        (2 * (p 1 + p 2)) 0 :=
      hsum.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp [L₀, cVec4])
    simpa using hq
  · exact (hasDerivAt_const (0 : ℝ) (L₀ p 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp [L₀, cVec4])

/-- Affinely parameterized null geodesic verification on any open subdomain $U \subseteq
\mathrm{cMetricDomain}$. -/
theorem cMetricOn_isNullGeodesicField (U : Opens ℝ4) (A M : ℝ) (hA : A ≠ 0)
    (hU : (U : Set ℝ4) ⊆ cMetricDomain A M) :
    IsNullGeodesicField (cMetricOn U A M hA hU) (cMetricLOn U A M hU) := by
  rw [isNullGeodesicField_iff]; intro p
  refine ⟨((isNullTetrad_iff _ _ _ _ _).mp
    (cMetricOn_isNullTetrad U A M hA hU) p).2.2.2.1, ?_, ?_⟩
  · intro h0
    have h := congrArg (fun v : ℝ4 ↦ v 2) (congrArg (tangentCoordEquiv U p) h0)
    rw [cMetricLOn_coord, map_zero] at h
    have hr : p.1 1 + p.1 2 ≠ 0 := (hU p.2).1.ne'
    have h2 : (p.1 1 + p.1 2) ^ 2 = 0 := by simpa using h
    exact hr (sq_eq_zero_iff.mp h2)
  · refine leviCivitaConnection_self_eq_zero_of_coordVec U (cMetricOn U A M hA hU)
      (cMetricLOn U A M hU) p fun k ↦ ?_
    have hr : p.1 1 + p.1 2 ≠ 0 := (hU p.2).1.ne'
    have hH : cMetricH A M (p.1 2) ≠ 0 := (hU p.2).2.2.ne'
    obtain ⟨hLdiff, _, _⟩ := cMetric_hasDerivAt_L₀ A M hH (p := p.1)
    let g := cMetricOn U A M hA hU
    have hll : ∀ q : U, g q (cMetricLOn U A M hU q) (cMetricLOn U A M hU q) = 0 :=
      fun q ↦ ((isNullTetrad_iff _ _ _ _ _).mp (cMetricOn_isNullTetrad U A M hA hU) q).2.2.2.1
    have hdiag_diff : ∀ i j : Fin 4, DifferentiableAt ℝ
        (fun τ : ℝ ↦ cMetricDiag A M (p.1 + τ • EuclideanSpace.single j (1 : ℝ)) i) 0 :=
      fun i j ↦ by
        have hd := (cMetricDiag_contDiffOn U A M hA hU i).differentiableOn (by simp) p.1 p.2
        have hdAt := hd.differentiableAt (U.isOpen.mem_nhds p.2)
        have hl : HasDerivAt (fun τ : ℝ ↦ p.1 + τ • EuclideanSpace.single j (1 : ℝ))
            (EuclideanSpace.single j (1 : ℝ)) 0 :=
          ((hasDerivAt_const (0 : ℝ) p.1).add
            ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ)))).congr_deriv
            (by simp)
        have hp0 : p.1 + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ) = p.1 := by simp
        exact (by rwa [hp0] : DifferentiableAt ℝ (fun y ↦ cMetricDiag A M y i) _).comp (0 : ℝ)
          hl.differentiableAt
    fin_cases k
    · change 2 * g p (g.leviCivitaConnection (cMetricLOn U A M hU) p (cMetricLOn U A M hU p))
        (coordVec U 0 p) = 0
      have hg0 : ∀ q : U, g q (cMetricLOn U A M hU q) (coordVec U 0 q) = -(1 / A ^ 2) := fun q ↦ by
        rw [cMetricOn_diag_apply, cMetricLOn_coord]; simp [coordVec_apply]
        field_simp [hA, (hU q.2).1.ne', (hU q.2).2.2.ne']
      rw [two_apply_leviCivita_cMetric_l_coordVec U A M hA hU (cMetricLOn U A M hU)
        (cMetricLOn_coord U A M hU) hLdiff hll 0 hg0 (differentiableAt_const _)
        (fun _ ↦ hasDerivAt_const _ _) (dDiag := fun _ ↦ 0)
        (fun i ↦ (hasDerivAt_const (0 : ℝ) (cMetricDiag A M p.1 i)).congr_of_eventuallyEq
          (Eventually.of_forall fun τ ↦ by fin_cases i <;> simp [cMetricDiag]))]
      simp
    · change 2 * g p (g.leviCivitaConnection (cMetricLOn U A M hU) p (cMetricLOn U A M hU p))
        (coordVec U 1 p) = 0
      have hg1 : ∀ q : U, g q (cMetricLOn U A M hU q) (coordVec U 1 q) = 0 := fun q ↦ by
        rw [cMetricOn_diag_apply, cMetricLOn_coord]; simp [coordVec_apply]
      let H0 : ℝ := cMetricH A M (p.1 2)
      let r0 : ℝ := p.1 1 + p.1 2
      have hr0 : r0 ≠ 0 := hr
      have hH0 : H0 ≠ 0 := hH
      have hd0 : HasDerivAt
          (fun τ : ℝ ↦ cMetricDiag A M (p.1 + τ • EuclideanSpace.single 1 (1 : ℝ)) 0)
          (2 * H0 / (A ^ 2 * r0 ^ 3)) 0 := by
        have hm : HasDerivAt (fun τ : ℝ ↦ A ^ 2 * (r0 + τ) ^ 2) (2 * A ^ 2 * r0) 0 := by
          have h1 : HasDerivAt (fun τ : ℝ ↦ r0 + τ) 1 0 :=
            ((hasDerivAt_const (0 : ℝ) r0).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
          exact (((hasDerivAt_pow 2 r0).comp_of_eq (0 : ℝ) h1 (by ring)).const_mul
            (A ^ 2)).congr_deriv (by simp; ring)
        rw [show (fun τ : ℝ ↦ cMetricDiag A M (p.1 + τ • EuclideanSpace.single 1 (1 : ℝ)) 0) =
            fun τ : ℝ ↦ (-H0) / (A ^ 2 * (r0 + τ) ^ 2) from funext fun τ ↦ by
          have h1c : (p.1 + τ • (EuclideanSpace.single 1 1 : ℝ4)) 1 = p.1 1 + τ := by simp
          have h2c : (p.1 + τ • (EuclideanSpace.single 1 1 : ℝ4)) 2 = p.1 2 := by simp
          simp only [cMetricDiag, Matrix.cons_val_zero, h1c, h2c, H0, r0]
          congr 1; ring]
        exact ((hasDerivAt_const (0 : ℝ) (-H0)).fun_div hm (by
          simp only [add_zero]
          exact mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 2 hr0))).congr_deriv
          (by dsimp only [H0, r0]; simp only [add_zero]; field_simp [hA, hr, hH]; ring)
      have hd2 : HasDerivAt
          (fun τ : ℝ ↦ cMetricDiag A M (p.1 + τ • EuclideanSpace.single 1 (1 : ℝ)) 2)
          (-(2 / (A ^ 2 * r0 ^ 3 * H0))) 0 := by
        have hm : HasDerivAt (fun τ : ℝ ↦ A ^ 2 * (r0 + τ) ^ 2 * H0) (2 * A ^ 2 * r0 * H0) 0 := by
          have h1 : HasDerivAt (fun τ : ℝ ↦ r0 + τ) 1 0 :=
            ((hasDerivAt_const (0 : ℝ) r0).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
          exact ((((hasDerivAt_pow 2 r0).comp_of_eq (0 : ℝ) h1 (by ring)).const_mul
            (A ^ 2)).mul_const H0).congr_deriv
            (by simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl]; ring)
        rw [show (fun τ : ℝ ↦ cMetricDiag A M (p.1 + τ • EuclideanSpace.single 1 (1 : ℝ)) 2) =
            fun τ : ℝ ↦ 1 / (A ^ 2 * (r0 + τ) ^ 2 * H0) from funext fun τ ↦ by
          have h1c : (p.1 + τ • (EuclideanSpace.single 1 1 : ℝ4)) 1 = p.1 1 + τ := by simp
          have h2c : (p.1 + τ • (EuclideanSpace.single 1 1 : ℝ4)) 2 = p.1 2 := by simp
          simp only [cMetricDiag, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
            h1c, h2c, H0, r0]
          congr 1; ring]
        exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div hm (by
          simp only [add_zero]
          exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 2 hr0))
            hH0)).congr_deriv
          (by dsimp only [H0, r0]; simp only [add_zero]; field_simp [hA, hr, hH]; ring)
      let dD : Fin 4 → ℝ := ![2 * H0 / (A ^ 2 * r0 ^ 3),
        deriv (fun τ : ℝ ↦ cMetricDiag A M (p.1 + τ • EuclideanSpace.single 1 (1 : ℝ)) 1) 0,
        -(2 / (A ^ 2 * r0 ^ 3 * H0)),
        deriv (fun τ : ℝ ↦ cMetricDiag A M (p.1 + τ • EuclideanSpace.single 1 (1 : ℝ)) 3) 0]
      rw [two_apply_leviCivita_cMetric_l_coordVec U A M hA hU (cMetricLOn U A M hU)
        (cMetricLOn_coord U A M hU) hLdiff hll 1 hg1 (differentiableAt_const _)
        (fun _ ↦ hasDerivAt_const _ _) (dDiag := dD) (fun i ↦ by
          fin_cases i
          · exact hd0
          · exact (hdiag_diff 1 1).hasDerivAt
          · exact hd2
          · exact (hdiag_diff 3 1).hasDerivAt)]
      simp only [Fin.sum_univ_four, cVec4, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, dD, H0, r0]
      field_simp [hA, hr, hH]; ring
    · change 2 * g p (g.leviCivitaConnection (cMetricLOn U A M hU) p (cMetricLOn U A M hU p))
        (coordVec U 2 p) = 0
      have hg2 : ∀ q : U, g q (cMetricLOn U A M hU q) (coordVec U 2 q) =
          1 / (A ^ 2 * cMetricH A M (q.1 2)) := fun q ↦ by
        rw [cMetricOn_diag_apply, cMetricLOn_coord]; simp [coordVec_apply]
        field_simp [hA, (hU q.2).1.ne', (hU q.2).2.2.ne']
      let r0 : ℝ := p.1 1 + p.1 2
      let H0 : ℝ := cMetricH A M (p.1 2)
      let dH0 : ℝ := 2 * p.1 2 - 6 * A * M * p.1 2 ^ 2
      have hr0 : r0 ≠ 0 := hr
      have hH0 : H0 ≠ 0 := hH
      have hH_τ : HasDerivAt (fun τ : ℝ ↦ cMetricH A M (p.1 2 + τ)) dH0 0 :=
        ((hasDerivAt_cMetricH A M (p.1 2)).comp_of_eq (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) (p.1 2)).add (hasDerivAt_id (0 : ℝ)))
          (add_zero _).symm).congr_deriv (by simp [dH0])
      have hHp2 : DifferentiableAt ℝ (fun y : ℝ4 ↦ cMetricH A M (y 2)) p.1 :=
        ((cMetricH_contDiff A M).comp (EuclideanSpace.proj 2 : ℝ4 →L[ℝ] ℝ).contDiff).differentiable
          (by simp) p.1
      have hg2_diff : DifferentiableAt ℝ (fun y : ℝ4 ↦ 1 / (A ^ 2 * cMetricH A M (y 2))) p.1 :=
        differentiableAt_fun_div (differentiableAt_const (1 : ℝ))
          ((differentiableAt_const (A ^ 2)).fun_mul hHp2) (mul_ne_zero (pow_ne_zero 2 hA) hH)
      have hdg2 : ∀ i : Fin 4, HasDerivAt
          (fun τ : ℝ ↦ 1 / (A ^ 2 * cMetricH A M ((p.1 + τ • EuclideanSpace.single i (1 : ℝ)) 2)))
          (![0, 0, -(dH0 / (A ^ 2 * H0 ^ 2)), 0] i) 0 := fun i ↦ by
        fin_cases i
        · exact (hasDerivAt_const (0 : ℝ) (1 / (A ^ 2 * H0))).congr_of_eventuallyEq
            (Eventually.of_forall fun τ ↦ by simp [H0])
        · exact (hasDerivAt_const (0 : ℝ) (1 / (A ^ 2 * H0))).congr_of_eventuallyEq
            (Eventually.of_forall fun τ ↦ by simp [H0])
        · have hden := hH_τ.const_mul (A ^ 2)
          have hq : HasDerivAt
              (fun τ : ℝ ↦
                1 / (A ^ 2 * cMetricH A M ((p.1 + τ • (EuclideanSpace.single 2 1 : ℝ4)) 2)))
              (-(dH0 / (A ^ 2 * H0 ^ 2))) 0 :=
            (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div hden (by
              simp only [add_zero]
              exact mul_ne_zero (pow_ne_zero 2 hA) hH0)).congr_of_eventuallyEq
              (Eventually.of_forall fun τ ↦ by simp)).congr_deriv (by
                dsimp only [H0, dH0]; simp only [add_zero]; field_simp [hA, hH]; ring)
          exact hq
        · exact (hasDerivAt_const (0 : ℝ) (1 / (A ^ 2 * H0))).congr_of_eventuallyEq
            (Eventually.of_forall fun τ ↦ by simp [H0])
      have hr_τ : HasDerivAt (fun τ : ℝ ↦ A ^ 2 * (r0 + τ) ^ 2) (2 * A ^ 2 * r0) 0 := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ r0 + τ) 1 0 :=
          ((hasDerivAt_const (0 : ℝ) r0).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
        exact (((hasDerivAt_pow 2 r0).comp_of_eq (0 : ℝ) h1 (by ring)).const_mul
          (A ^ 2)).congr_deriv (by simp; ring)
      have hd0 : HasDerivAt
          (fun τ : ℝ ↦ cMetricDiag A M (p.1 + τ • EuclideanSpace.single 2 (1 : ℝ)) 0)
          ((2 * H0 - dH0 * r0) / (A ^ 2 * r0 ^ 3)) 0 := by
        rw [show (fun τ : ℝ ↦ cMetricDiag A M (p.1 + τ • EuclideanSpace.single 2 (1 : ℝ)) 0) =
            fun τ : ℝ ↦ (-cMetricH A M (p.1 2 + τ)) / (A ^ 2 * (r0 + τ) ^ 2) from
          funext fun τ ↦ by
            have h1c : (p.1 + τ • (EuclideanSpace.single 2 1 : ℝ4)) 1 = p.1 1 := by simp
            have h2c : (p.1 + τ • (EuclideanSpace.single 2 1 : ℝ4)) 2 = p.1 2 + τ := by simp
            simp only [cMetricDiag, Matrix.cons_val_zero, h1c, h2c, r0]
            congr 1; ring]
        exact (hH_τ.fun_neg.fun_div hr_τ (by
          simp only [add_zero]
          exact mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 2 hr0))).congr_deriv
          (by dsimp only [H0, r0, dH0]; simp only [add_zero]; field_simp [hA, hr]; ring)
      have hd2 : HasDerivAt
          (fun τ : ℝ ↦ cMetricDiag A M (p.1 + τ • EuclideanSpace.single 2 (1 : ℝ)) 2)
          (-(2 * H0 + r0 * dH0) / (A ^ 2 * r0 ^ 3 * H0 ^ 2)) 0 := by
        rw [show (fun τ : ℝ ↦ cMetricDiag A M (p.1 + τ • EuclideanSpace.single 2 (1 : ℝ)) 2) =
            fun τ : ℝ ↦ 1 / (A ^ 2 * (r0 + τ) ^ 2 * cMetricH A M (p.1 2 + τ)) from
          funext fun τ ↦ by
            have h1c : (p.1 + τ • (EuclideanSpace.single 2 1 : ℝ4)) 1 = p.1 1 := by simp
            have h2c : (p.1 + τ • (EuclideanSpace.single 2 1 : ℝ4)) 2 = p.1 2 + τ := by simp
            simp only [cMetricDiag, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
              h1c, h2c, r0]
            congr 1; ring]
        exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div (hr_τ.fun_mul hH_τ) (by
          simp only [add_zero]
          exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 2 hr0))
            hH)).congr_deriv
          (by dsimp only [H0, r0, dH0]; simp only [add_zero]; field_simp [hA, hr, hH]; ring)
      let dD : Fin 4 → ℝ := ![(2 * H0 - dH0 * r0) / (A ^ 2 * r0 ^ 3),
        deriv (fun τ : ℝ ↦ cMetricDiag A M (p.1 + τ • EuclideanSpace.single 2 (1 : ℝ)) 1) 0,
        -(2 * H0 + r0 * dH0) / (A ^ 2 * r0 ^ 3 * H0 ^ 2),
        deriv (fun τ : ℝ ↦ cMetricDiag A M (p.1 + τ • EuclideanSpace.single 2 (1 : ℝ)) 3) 0]
      rw [two_apply_leviCivita_cMetric_l_coordVec U A M hA hU (cMetricLOn U A M hU)
        (cMetricLOn_coord U A M hU) hLdiff hll 2 hg2 hg2_diff hdg2 (dDiag := dD) (fun i ↦ by
          fin_cases i
          · exact hd0
          · exact (hdiag_diff 1 2).hasDerivAt
          · exact hd2
          · exact (hdiag_diff 3 2).hasDerivAt)]
      simp only [Fin.sum_univ_four, cVec4, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, dD, H0, r0]
      field_simp [hA, hr, hH]; ring
    · change 2 * g p (g.leviCivitaConnection (cMetricLOn U A M hU) p (cMetricLOn U A M hU p))
        (coordVec U 3 p) = 0
      have hg3 : ∀ q : U, g q (cMetricLOn U A M hU q) (coordVec U 3 q) = 0 := fun q ↦ by
        rw [cMetricOn_diag_apply, cMetricLOn_coord]; simp [coordVec_apply]
      rw [two_apply_leviCivita_cMetric_l_coordVec U A M hA hU (cMetricLOn U A M hU)
        (cMetricLOn_coord U A M hU) hLdiff hll 3 hg3 (differentiableAt_const _)
        (fun _ ↦ hasDerivAt_const _ _) (dDiag := fun _ ↦ 0)
        (fun i ↦ (hasDerivAt_const (0 : ℝ) (cMetricDiag A M p.1 i)).congr_of_eventuallyEq
          (Eventually.of_forall fun τ ↦ by fin_cases i <;> simp [cMetricDiag]))]
      simp

private theorem cMetricOn_brackets (U : Opens ℝ4) (A M : ℝ) (hU : (U : Set ℝ4) ⊆ cMetricDomain A M)
    (p : U) :
    let l := cMetricLOn U A M hU
    let s := cMetricSOn U A M hU
    let α := cMetricAlphaOn U A M hU
    mlieBracket I4 l s p = (-2 * A * Real.sqrt (cMetricG A M (p.1 1))) • l p +
        (p.1 1 + p.1 2) • s p ∧
      mlieBracket I4 l α p = (p.1 1 + p.1 2) • α p ∧
      (∀ k : Fin 4, k ≠ 3 → tangentCoordEquiv U p (mlieBracket I4 s α p) k = 0) := by
  intro l s α
  have hG : 0 < cMetricG A M (p.1 1) := (hU p.2).2.1
  have hH : cMetricH A M (p.1 2) ≠ 0 := (hU p.2).2.2.ne'
  have hsG : Real.sqrt (cMetricG A M (p.1 1)) ≠ 0 := Real.sqrt_ne_zero'.mpr hG
  have hp1 : DifferentiableAt ℝ (fun y : ℝ4 ↦ y 1) p.1 :=
    (EuclideanSpace.proj 1 : ℝ4 →L[ℝ] ℝ).differentiableAt
  have hp2 : DifferentiableAt ℝ (fun y : ℝ4 ↦ y 2) p.1 :=
    (EuclideanSpace.proj 2 : ℝ4 →L[ℝ] ℝ).differentiableAt
  have hG_at : DifferentiableAt ℝ (fun y : ℝ4 ↦ Real.sqrt (cMetricG A M (y 1))) p.1 :=
    ((Real.contDiffAt_sqrt (n := ∞) hG.ne').comp p.1
      (((cMetricG_contDiff A M).comp
        (EuclideanSpace.proj 1 : ℝ4 →L[ℝ] ℝ).contDiff).contDiffAt)).differentiableAt (by simp)
  obtain ⟨hLdiff, hdL0, hdL2⟩ := cMetric_hasDerivAt_L₀ A M hH (p := p.1)
  let S₀ : ℝ4 → ℝ4 := fun y ↦ cVec4 0 ((y 1 + y 2) * A * Real.sqrt (cMetricG A M (y 1))) 0 0
  let A₀ : ℝ4 → ℝ4 := fun y ↦ cVec4 0 0 0 (-((y 1 + y 2) * A / Real.sqrt (cMetricG A M (y 1))))
  have hSdiff : ∀ j, DifferentiableAt ℝ (fun y ↦ S₀ y j) p.1 := fun j ↦ by
    fin_cases j
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [S₀, cVec4])
    · have h1 : DifferentiableAt ℝ
          (fun y : ℝ4 ↦ (y 1 + y 2) * A * Real.sqrt (cMetricG A M (y 1))) p.1 :=
        ((hp1.fun_add hp2).fun_mul (differentiableAt_const A)).fun_mul hG_at
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [S₀, cVec4])
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [S₀, cVec4])
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [S₀, cVec4])
  have hAdiff : ∀ j, DifferentiableAt ℝ (fun y ↦ A₀ y j) p.1 := fun j ↦ by
    fin_cases j
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [A₀, cVec4])
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [A₀, cVec4])
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [A₀, cVec4])
    · have h3 : DifferentiableAt ℝ
          (fun y : ℝ4 ↦ -((y 1 + y 2) * A / Real.sqrt (cMetricG A M (y 1)))) p.1 :=
        (differentiableAt_fun_div ((hp1.fun_add hp2).fun_mul (differentiableAt_const A))
          hG_at hsG).fun_neg
      exact h3.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [A₀, cVec4])
  have hdSy1 : HasDerivAt (fun τ : ℝ ↦ S₀ (p.1 + τ • EuclideanSpace.single 2 (1 : ℝ)) 1)
      (A * Real.sqrt (cMetricG A M (p.1 1))) 0 := by
    have h1 : HasDerivAt
        (fun τ : ℝ ↦ (p.1 1 + (p.1 2 + τ)) * A * Real.sqrt (cMetricG A M (p.1 1)))
        (1 * A * Real.sqrt (cMetricG A M (p.1 1))) 0 :=
      ((((hasDerivAt_const (0 : ℝ) (p.1 1)).fun_add
        ((hasDerivAt_const (0 : ℝ) (p.1 2)).fun_add (hasDerivAt_id (0 : ℝ)))).mul_const
          A).mul_const (Real.sqrt (cMetricG A M (p.1 1)))).congr_deriv (by ring)
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp [S₀, cVec4])).congr_deriv
      (by ring)
  have hdAy3 : HasDerivAt (fun τ : ℝ ↦ A₀ (p.1 + τ • EuclideanSpace.single 2 (1 : ℝ)) 3)
      (-(A / Real.sqrt (cMetricG A M (p.1 1)))) 0 := by
    have h1 : HasDerivAt
        (fun τ : ℝ ↦ -((p.1 1 + (p.1 2 + τ)) * A / Real.sqrt (cMetricG A M (p.1 1))))
        (-(1 * A / Real.sqrt (cMetricG A M (p.1 1)))) 0 :=
      (((((hasDerivAt_const (0 : ℝ) (p.1 1)).fun_add
        ((hasDerivAt_const (0 : ℝ) (p.1 2)).fun_add (hasDerivAt_id (0 : ℝ)))).mul_const
          A).div_const (Real.sqrt (cMetricG A M (p.1 1)))).fun_neg).congr_deriv (by ring)
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp [A₀, cVec4])).congr_deriv
      (by ring)
  have hS03 : ∀ j : Fin 4, ∀ i ∈ ({0, 3} : Finset (Fin 4)),
      HasDerivAt (fun τ : ℝ ↦ S₀ (p.1 + τ • EuclideanSpace.single i (1 : ℝ)) j) 0 0 :=
    fun j i hi ↦ by
      have hci : i = 0 ∨ i = 3 := by simpa using hi
      exact (hasDerivAt_const (0 : ℝ) (S₀ p.1 j)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by
          rcases hci with rfl | rfl <;> fin_cases j <;> simp [S₀, cVec4])
  have hA03 : ∀ j : Fin 4, ∀ i ∈ ({0, 3} : Finset (Fin 4)),
      HasDerivAt (fun τ : ℝ ↦ A₀ (p.1 + τ • EuclideanSpace.single i (1 : ℝ)) j) 0 0 :=
    fun j i hi ↦ by
      have hci : i = 0 ∨ i = 3 := by simpa using hi
      exact (hasDerivAt_const (0 : ℝ) (A₀ p.1 j)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by
          rcases hci with rfl | rfl <;> fin_cases j <;> simp [A₀, cVec4])
  have hLzero : ∀ k : Fin 4, k = 1 ∨ k = 3 → ∀ i : Fin 4,
      fderiv ℝ (fun y : ℝ4 ↦ cVec4 ((y 1 + y 2) ^ 2 / cMetricH A M (y 2)) 0
        ((y 1 + y 2) ^ 2) 0 k) p.1 (EuclideanSpace.single i (1 : ℝ)) = 0 :=
    fun k hk i ↦ by
      have hc : (fun τ : ℝ ↦ cVec4
          (((p.1 + τ • EuclideanSpace.single i (1 : ℝ)) 1 +
            (p.1 + τ • EuclideanSpace.single i (1 : ℝ)) 2) ^ 2 /
              cMetricH A M ((p.1 + τ • EuclideanSpace.single i (1 : ℝ)) 2))
          0 (((p.1 + τ • EuclideanSpace.single i (1 : ℝ)) 1 +
            (p.1 + τ • EuclideanSpace.single i (1 : ℝ)) 2) ^ 2) 0 k) = fun _ ↦ 0 :=
        funext fun τ ↦ by rcases hk with rfl | rfl <;> simp [cVec4]
      exact (hasDerivAt_coord_add (hLdiff k) i).unique (hc ▸ hasDerivAt_const (0 : ℝ) 0)
  have hSzero : ∀ k : Fin 4, k ≠ 1 → ∀ i : Fin 4,
      fderiv ℝ (fun y ↦ S₀ y k) p.1 (EuclideanSpace.single i (1 : ℝ)) = 0 :=
    fun k hk i ↦ by
      have hc : (fun τ : ℝ ↦ S₀ (p.1 + τ • EuclideanSpace.single i (1 : ℝ)) k) = fun _ ↦ 0 :=
        funext fun τ ↦ by fin_cases k <;> simp_all [S₀, cVec4]
      exact (hasDerivAt_coord_add (hSdiff k) i).unique (hc ▸ hasDerivAt_const (0 : ℝ) 0)
  have hAzero : ∀ k : Fin 4, k ≠ 3 → ∀ i : Fin 4,
      fderiv ℝ (fun y ↦ A₀ y k) p.1 (EuclideanSpace.single i (1 : ℝ)) = 0 :=
    fun k hk i ↦ by
      have hc : (fun τ : ℝ ↦ A₀ (p.1 + τ • EuclideanSpace.single i (1 : ℝ)) k) = fun _ ↦ 0 :=
        funext fun τ ↦ by fin_cases k <;> simp_all [A₀, cVec4]
      exact (hasDerivAt_coord_add (hAdiff k) i).unique (hc ▸ hasDerivAt_const (0 : ℝ) 0)
  refine ⟨?_, ?_, ?_⟩
  · apply (tangentCoordEquiv U p).injective; ext j
    dsimp only [l, s]
    rw [mlieBracket_coord_component U (cMetricLOn U A M hU) (cMetricSOn U A M hU)
      (cMetricLOn_coord_cVec4 U A M hU) (cMetricSOn_coord U A M hU) hLdiff hSdiff
      (fun a i ↦ hasDerivAt_coord_add (hLdiff a) i)
      (fun a i ↦ hasDerivAt_coord_add (hSdiff a) i) j]
    simp only [map_add, map_smul, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, cMetricLOn_coord_cVec4, cMetricSOn_coord, Fin.sum_univ_four]
    have eL0 := (hasDerivAt_coord_add (hLdiff 0) 1).unique (hdL0 1)
    have eL2 := (hasDerivAt_coord_add (hLdiff 2) 1).unique (hdL2 1)
    have eS10 := (hasDerivAt_coord_add (hSdiff 1) 0).unique (hS03 1 0 (by simp))
    have eS12 := (hasDerivAt_coord_add (hSdiff 1) 2).unique hdSy1
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · rw [hSzero 0 (by decide) 0, hSzero 0 (by decide) 2, eL0]
      simp [cVec4, S₀]; ring
    · rw [eS10, eS12, hLzero 1 (Or.inl rfl) 1]
      simp [cVec4, S₀]; ring
    · rw [hSzero 2 (by decide) 0, hSzero 2 (by decide) 2, eL2]
      simp [cVec4, S₀]; ring
    · rw [hSzero 3 (by decide) 0, hSzero 3 (by decide) 2, hLzero 3 (Or.inr rfl) 1]
      simp [cVec4, S₀]
  · apply (tangentCoordEquiv U p).injective; ext j
    dsimp only [l, α]
    rw [mlieBracket_coord_component U (cMetricLOn U A M hU) (cMetricAlphaOn U A M hU)
      (cMetricLOn_coord_cVec4 U A M hU) (cMetricAlphaOn_coord U A M hU) hLdiff hAdiff
      (fun a i ↦ hasDerivAt_coord_add (hLdiff a) i)
      (fun a i ↦ hasDerivAt_coord_add (hAdiff a) i) j]
    simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, cMetricAlphaOn_coord,
      Fin.sum_univ_four]
    have eL03 := (hasDerivAt_coord_add (hLdiff 0) 3).unique (hdL0 3)
    have eL23 := (hasDerivAt_coord_add (hLdiff 2) 3).unique (hdL2 3)
    have eA30 := (hasDerivAt_coord_add (hAdiff 3) 0).unique (hA03 3 0 (by simp))
    have eA32 := (hasDerivAt_coord_add (hAdiff 3) 2).unique hdAy3
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · rw [hAzero 0 (by decide) 0, hAzero 0 (by decide) 2, eL03]
      simp [cVec4, A₀]
    · rw [hAzero 1 (by decide) 0, hAzero 1 (by decide) 2, hLzero 1 (Or.inl rfl) 3]
      simp [cVec4, A₀]
    · rw [hAzero 2 (by decide) 0, hAzero 2 (by decide) 2, eL23]
      simp [cVec4, A₀]
    · rw [eA30, eA32, hLzero 3 (Or.inr rfl) 3]
      simp [cVec4, A₀]; ring
  · intro k hk
    dsimp only [s, α]
    rw [mlieBracket_coord_component U (cMetricSOn U A M hU) (cMetricAlphaOn U A M hU)
      (cMetricSOn_coord U A M hU) (cMetricAlphaOn_coord U A M hU) hSdiff hAdiff
      (fun a i ↦ hasDerivAt_coord_add (hSdiff a) i)
      (fun a i ↦ hasDerivAt_coord_add (hAdiff a) i) k, Fin.sum_univ_four]
    have eSk3 := (hasDerivAt_coord_add (hSdiff k) 3).unique (hS03 k 3 (by simp))
    rw [hAzero k hk 0, hAzero k hk 1, hAzero k hk 2, hAzero k hk 3, eSk3]
    simp [cVec4, S₀, A₀]

private theorem two_apply_leviCivita_of_const_inner {U : Opens ℝ4}
    (g : ContMDiffNondegenerateMetric (I := I4) (M := U))
    (X Y Z : Cₛ^∞⟮I4; ℝ4, fun q : U ↦ TangentSpace I4 q⟯) (p : U) {c₁ c₂ c₃ : ℝ}
    (h1 : ∀ q, g q (Y q) (Z q) = c₁) (h2 : ∀ q, g q (X q) (Z q) = c₂)
    (h3 : ∀ q, g q (X q) (Y q) = c₃) :
    2 * g p (g.leviCivitaConnection Y p (X p)) (Z p) =
      -g p (X p) (mlieBracket I4 Y Z p) - g p (Y p) (mlieBracket I4 X Z p) +
        g p (Z p) (mlieBracket I4 X Y p) := by
  have hk := two_apply_leviCivitaConnection_eq U g X Y Z p
  rw [show (fun q : U ↦ g q (Y q) (Z q)) = fun _ ↦ c₁ from funext h1,
    show (fun q : U ↦ g q (X q) (Z q)) = fun _ ↦ c₂ from funext h2,
    show (fun q : U ↦ g q (X q) (Y q)) = fun _ ↦ c₃ from funext h3] at hk
  simp only [mvfderiv_const, zero_apply, add_zero, sub_zero, zero_sub] at hk
  exact hk

private theorem cMetricOn_g_bracket_s_alpha (U : Opens ℝ4) (A M : ℝ) (hA : A ≠ 0)
    (hU : (U : Set ℝ4) ⊆ cMetricDomain A M) (p : U) :
    let g := cMetricOn U A M hA hU
    let l := cMetricLOn U A M hU
    let s := cMetricSOn U A M hU
    let α := cMetricAlphaOn U A M hU
    g p (l p) (mlieBracket I4 s α p) = 0 ∧ g p (l p) (mlieBracket I4 α s p) = 0 := by
  intro g l s α
  have hsα := (cMetricOn_brackets U A M hU p).2.2
  have hgl_sα : g p (l p) (mlieBracket I4 s α p) = 0 := by
    dsimp only [l]
    rw [cMetricOn_diag_apply, cMetricLOn_coord, hsα 0 (by decide), hsα 2 (by decide)]
    simp
  have hgl_αs : g p (l p) (mlieBracket I4 α s p) = 0 := by
    rw [← leviCivita_torsionFree g α s p,
      ← neg_sub (g.leviCivitaConnection α p (s p)) (g.leviCivitaConnection s p (α p)),
      (g p _).map_neg, leviCivita_torsionFree g s α p, hgl_sα, neg_zero]
  exact ⟨hgl_sα, hgl_αs⟩

private theorem cMetricOn_g_nabla_l_diag (U : Opens ℝ4) (A M : ℝ) (hA : A ≠ 0)
    (hU : (U : Set ℝ4) ⊆ cMetricDomain A M) (p : U) :
    let g := cMetricOn U A M hA hU
    let l := cMetricLOn U A M hU
    let s := cMetricSOn U A M hU
    let α := cMetricAlphaOn U A M hU
    g p (g.leviCivitaConnection l p (s p)) (s p) = -(p.1 1 + p.1 2) ∧
    g p (g.leviCivitaConnection l p (α p)) (α p) = -(p.1 1 + p.1 2) := by
  intro g l s α
  have htet := (isNullTetrad_iff _ _ _ _ _).mp (cMetricOn_isNullTetrad U A M hA hU)
  obtain ⟨hls, hlα, _⟩ := cMetricOn_brackets U A M hU p
  change mlieBracket I4 l s p = (-2 * A * Real.sqrt (cMetricG A M (p.1 1))) • l p +
    (p.1 1 + p.1 2) • s p at hls
  change mlieBracket I4 l α p = (p.1 1 + p.1 2) • α p at hlα
  have hswap : ∀ {X Y : Cₛ^∞⟮I4; ℝ4, fun q : U ↦ TangentSpace I4 q⟯},
      mlieBracket I4 X Y p = -mlieBracket I4 Y X p := fun {X Y} ↦ by
    rw [← leviCivita_torsionFree g X Y p, ← leviCivita_torsionFree g Y X p, neg_sub]
  have hss : ∀ q, g q (s q) (s q) = 1 := fun q ↦ (htet q).1
  have hαα : ∀ q, g q (α q) (α q) = 1 := fun q ↦ (htet q).2.1
  have hsl : ∀ q, g q (s q) (l q) = 0 := fun q ↦ (htet q).2.2.2.2.2.1
  have hls_g : ∀ q, g q (l q) (s q) = 0 := fun q ↦ (g.apply_comm q _ _).trans (hsl q)
  have hlα_g : ∀ q, g q (l q) (α q) = 0 := fun q ↦ (htet q).2.2.2.2.2.2.2.2.1
  have hαl_g : ∀ q, g q (α q) (l q) = 0 := fun q ↦ (g.apply_comm q _ _).trans (hlα_g q)
  have h1 : 2 * g p (g.leviCivitaConnection l p (s p)) (s p) = -2 * (p.1 1 + p.1 2) := by
    rw [two_apply_leviCivita_of_const_inner g s l s p hls_g hss hsl,
      mlieBracket_self, Pi.zero_apply, (g p _).map_zero, hswap (X := s) (Y := l),
      (g p _).map_neg, hls]
    simp only [map_add, map_smul, smul_eq_mul, hsl p, hss p]
    ring
  have h2 : 2 * g p (g.leviCivitaConnection l p (α p)) (α p) = -2 * (p.1 1 + p.1 2) := by
    rw [two_apply_leviCivita_of_const_inner g α l α p hlα_g hαα hαl_g,
      mlieBracket_self, Pi.zero_apply, (g p _).map_zero, hswap (X := α) (Y := l),
      (g p _).map_neg, hlα]
    simp only [map_smul, smul_eq_mul, hαα p]
    ring
  exact ⟨mul_left_cancel₀ two_ne_zero (by rw [h1]; ring),
    mul_left_cancel₀ two_ne_zero (by rw [h2]; ring)⟩

private theorem cMetricOn_g_nabla_l_off1 (U : Opens ℝ4) (A M : ℝ) (hA : A ≠ 0)
    (hU : (U : Set ℝ4) ⊆ cMetricDomain A M) (p : U) :
    let g := cMetricOn U A M hA hU
    let l := cMetricLOn U A M hU
    let s := cMetricSOn U A M hU
    let α := cMetricAlphaOn U A M hU
    g p (g.leviCivitaConnection l p (s p)) (α p) = 0 ∧
    g p (g.leviCivitaConnection l p (α p)) (s p) = 0 := by
  intro g l s α
  have htet := (isNullTetrad_iff _ _ _ _ _).mp (cMetricOn_isNullTetrad U A M hA hU)
  obtain ⟨hls, hlα, _⟩ := cMetricOn_brackets U A M hU p
  obtain ⟨hgl_sα, hgl_αs⟩ := cMetricOn_g_bracket_s_alpha U A M hA hU p
  change mlieBracket I4 l s p = (-2 * A * Real.sqrt (cMetricG A M (p.1 1))) • l p +
    (p.1 1 + p.1 2) • s p at hls
  change mlieBracket I4 l α p = (p.1 1 + p.1 2) • α p at hlα
  have hswap : ∀ {X Y : Cₛ^∞⟮I4; ℝ4, fun q : U ↦ TangentSpace I4 q⟯},
      mlieBracket I4 X Y p = -mlieBracket I4 Y X p := fun {X Y} ↦ by
    rw [← leviCivita_torsionFree g X Y p, ← leviCivita_torsionFree g Y X p, neg_sub]
  have hsl : ∀ q, g q (s q) (l q) = 0 := fun q ↦ (htet q).2.2.2.2.2.1
  have hls_g : ∀ q, g q (l q) (s q) = 0 := fun q ↦ (g.apply_comm q _ _).trans (hsl q)
  have hsα_g : ∀ q, g q (s q) (α q) = 0 := fun q ↦ (htet q).2.2.2.2.2.2.1
  have hαs_g : ∀ q, g q (α q) (s q) = 0 := fun q ↦ (g.apply_comm q _ _).trans (hsα_g q)
  have hlα_g : ∀ q, g q (l q) (α q) = 0 := fun q ↦ (htet q).2.2.2.2.2.2.2.2.1
  have hαl_g : ∀ q, g q (α q) (l q) = 0 := fun q ↦ (g.apply_comm q _ _).trans (hlα_g q)
  have h3 : 2 * g p (g.leviCivitaConnection l p (s p)) (α p) = 0 := by
    rw [two_apply_leviCivita_of_const_inner g s l α p hlα_g hsα_g hsl,
      hlα, hgl_sα, hswap (X := s) (Y := l), (g p _).map_neg, hls]
    simp only [map_add, map_smul, smul_eq_mul, hsα_g p, hαl_g p, hαs_g p]
    ring
  have h4 : 2 * g p (g.leviCivitaConnection l p (α p)) (s p) = 0 := by
    rw [two_apply_leviCivita_of_const_inner g α l s p hls_g hαs_g hαl_g,
      hls, hgl_αs, hswap (X := α) (Y := l), (g p _).map_neg, hlα]
    simp only [map_add, map_smul, smul_eq_mul, hαl_g p, hαs_g p, hsα_g p]
    ring
  exact ⟨mul_left_cancel₀ two_ne_zero (by rw [h3, mul_zero]),
    mul_left_cancel₀ two_ne_zero (by rw [h4, mul_zero])⟩

private theorem cMetricOn_g_nabla_l_off2 (U : Opens ℝ4) (A M : ℝ) (hA : A ≠ 0)
    (hU : (U : Set ℝ4) ⊆ cMetricDomain A M) (p : U) :
    let g := cMetricOn U A M hA hU
    let l := cMetricLOn U A M hU
    let s := cMetricSOn U A M hU
    let α := cMetricAlphaOn U A M hU
    g p (g.leviCivitaConnection s p (l p)) (α p) = 0 ∧
    g p (g.leviCivitaConnection α p (l p)) (s p) = 0 := by
  intro g l s α
  have htet := (isNullTetrad_iff _ _ _ _ _).mp (cMetricOn_isNullTetrad U A M hA hU)
  obtain ⟨hls, hlα, _⟩ := cMetricOn_brackets U A M hU p
  obtain ⟨hgl_sα, hgl_αs⟩ := cMetricOn_g_bracket_s_alpha U A M hA hU p
  change mlieBracket I4 l s p = (-2 * A * Real.sqrt (cMetricG A M (p.1 1))) • l p +
    (p.1 1 + p.1 2) • s p at hls
  change mlieBracket I4 l α p = (p.1 1 + p.1 2) • α p at hlα
  have hsl : ∀ q, g q (s q) (l q) = 0 := fun q ↦ (htet q).2.2.2.2.2.1
  have hls_g : ∀ q, g q (l q) (s q) = 0 := fun q ↦ (g.apply_comm q _ _).trans (hsl q)
  have hsα_g : ∀ q, g q (s q) (α q) = 0 := fun q ↦ (htet q).2.2.2.2.2.2.1
  have hαs_g : ∀ q, g q (α q) (s q) = 0 := fun q ↦ (g.apply_comm q _ _).trans (hsα_g q)
  have hlα_g : ∀ q, g q (l q) (α q) = 0 := fun q ↦ (htet q).2.2.2.2.2.2.2.2.1
  have hαl_g : ∀ q, g q (α q) (l q) = 0 := fun q ↦ (g.apply_comm q _ _).trans (hlα_g q)
  have h5 : 2 * g p (g.leviCivitaConnection s p (l p)) (α p) = 0 := by
    rw [two_apply_leviCivita_of_const_inner g l s α p hsα_g hlα_g hls_g,
      hgl_sα, hlα, hls]
    simp only [map_add, map_smul, smul_eq_mul, hsα_g p, hαl_g p, hαs_g p]
    ring
  have h6 : 2 * g p (g.leviCivitaConnection α p (l p)) (s p) = 0 := by
    rw [two_apply_leviCivita_of_const_inner g l α s p hαs_g hls_g hlα_g,
      hgl_αs, hls, hlα]
    simp only [map_add, map_smul, smul_eq_mul, hαl_g p, hαs_g p, hsα_g p]
    ring
  exact ⟨mul_left_cancel₀ two_ne_zero (by rw [h5, mul_zero]),
    mul_left_cancel₀ two_ne_zero (by rw [h6, mul_zero])⟩

/-- Optical Levi-Civita pairings of `(cMetricSOn, cMetricLOn, cMetricAlphaOn)` on $U$. -/
theorem cMetricOn_g_nabla_l (U : Opens ℝ4) (A M : ℝ) (hA : A ≠ 0)
    (hU : (U : Set ℝ4) ⊆ cMetricDomain A M) (p : U) :
    let g := cMetricOn U A M hA hU
    let l := cMetricLOn U A M hU
    let s := cMetricSOn U A M hU
    let α := cMetricAlphaOn U A M hU
    g p (g.leviCivitaConnection l p (s p)) (s p) = -(p.1 1 + p.1 2) ∧
    g p (g.leviCivitaConnection l p (α p)) (α p) = -(p.1 1 + p.1 2) ∧
    g p (g.leviCivitaConnection l p (s p)) (α p) = 0 ∧
    g p (g.leviCivitaConnection l p (α p)) (s p) = 0 ∧
    g p (g.leviCivitaConnection s p (l p)) (α p) = 0 ∧
    g p (g.leviCivitaConnection α p (l p)) (s p) = 0 := by
  obtain ⟨h1, h2⟩ := cMetricOn_g_nabla_l_diag U A M hA hU p
  obtain ⟨h3, h4⟩ := cMetricOn_g_nabla_l_off1 U A M hA hU p
  obtain ⟨h5, h6⟩ := cMetricOn_g_nabla_l_off2 U A M hA hU p
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- `(cMetricS, cMetricL, cMetricAlpha, cMetricN)` is a smooth null tetrad on `cMetricDomain A M`.
-/
theorem cMetric_isNullTetrad (A M : ℝ) (hA : A ≠ 0) :
    IsNullTetrad (cMetric A M hA) (cMetricS A M) (cMetricL A M) (cMetricAlpha A M)
      (cMetricN A M) :=
  cMetricOn_isNullTetrad (cMetricDomain A M) A M hA Subset.rfl

/-- `cMetricL` is an affinely parameterized null geodesic vector field on `cMetricDomain A M`. -/
theorem cMetric_isNullGeodesicField (A M : ℝ) (hA : A ≠ 0) :
    IsNullGeodesicField (cMetric A M hA) (cMetricL A M) :=
  cMetricOn_isNullGeodesicField (cMetricDomain A M) A M hA Subset.rfl

/-- The triple `(cMetricL, cMetricS, cMetricAlpha)` admits uniform equipartition of null mean
curvature on `cMetricDomain A M`. -/
theorem cMetric_admitsUniformEquipartition (A M : ℝ) (hA : A ≠ 0) :
    AdmitsUniformEquipartition (cMetric A M hA) (cMetricL A M) (cMetricS A M)
      (cMetricAlpha A M) := by
  rw [admitsUniformEquipartition_iff, admitsEquipartition_iff]
  refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩ <;>
    have hcov := cMetricOn_g_nabla_l (cMetricDomain A M) A M hA Subset.rfl p
  · rw [cMetric_def, cMetricL_def, cMetricS_def, cMetricAlpha_def, hcov.1, hcov.2.1]
  · rw [cMetric_def, cMetricL_def, cMetricS_def, cMetricAlpha_def, hcov.2.2.1, hcov.2.2.2.1,
      add_zero]

/-- `cMetricL` is shear-free with respect to `(cMetricS, cMetricAlpha)` on `cMetricDomain A M`. -/
theorem cMetric_isShearFree (A M : ℝ) (hA : A ≠ 0) :
    IsShearFree (cMetric A M hA) (cMetricL A M) (cMetricS A M) (cMetricAlpha A M) :=
  (admitsUniformEquipartition_iff_isShearFree (cMetric A M hA)
    (cMetric_isNullTetrad A M hA)).mp (cMetric_admitsUniformEquipartition A M hA)

/-- `cMetricL` is a shear-free null congruence on `cMetricDomain A M`. -/
theorem cMetric_isShearFreeNullCongruence (A M : ℝ) (hA : A ≠ 0) :
    IsShearFreeNullCongruence (cMetric A M hA) (cMetricL A M) :=
  isShearFreeNullCongruence_of_global_tetrad (cMetric A M hA)
    (cMetric_isNullTetrad A M hA) (cMetric_isShearFree A M hA)

/-- `(cMetricS, cMetricL, cMetricAlpha, cMetricN)` generates a null field sheet foliation on
`cMetricDomain A M`. -/
theorem cMetric_isNullFieldSheetFoliation (A M : ℝ) (hA : A ≠ 0) :
    IsNullFieldSheetFoliation (cMetric A M hA)
      (fun p ↦ Submodule.span ℝ {cMetricL A M p, cMetricS A M p})
      (cMetricS A M) (cMetricL A M) (cMetricAlpha A M) (cMetricN A M) := by
  have htet := cMetric_isNullTetrad A M hA
  refine (isNullFieldSheetFoliation_iff _ _ _ _ _ _).mpr
    ⟨(isFoliationAdaptedFrame_iff _ _ _ _ _ _).mpr
      ⟨htet, cMetric_isNullGeodesicField A M hA, fun _ ↦ rfl, ?_⟩,
      ((admitsUniformEquipartition_iff _ _ _ _).mp (cMetric_admitsUniformEquipartition A M hA)).1⟩
  rw [isInvolutiveDistribution_of_isNullTetrad_iff (cMetric A M hA) htet fun _ ↦ rfl]
  intro p
  obtain ⟨hbr, _⟩ := cMetricOn_brackets (cMetricDomain A M) A M Subset.rfl p
  change mlieBracket I4 (cMetricL A M) (cMetricS A M) p ∈ _
  rw [show cMetricL A M = cMetricLOn (cMetricDomain A M) A M Subset.rfl from rfl,
    show cMetricS A M = cMetricSOn (cMetricDomain A M) A M Subset.rfl from rfl, hbr]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

end CMetricTetradAndShear

end Papers.arxiv_2603_14046
end
