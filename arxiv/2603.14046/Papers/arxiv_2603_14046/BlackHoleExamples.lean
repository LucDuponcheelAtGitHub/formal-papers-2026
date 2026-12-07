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

public import PaperLib.Geometry.Lorentzian.CoordSpacetime
public import PaperLib.Geometry.Lorentzian.NullTetrad

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Schwarzschild and Kerr Null Geodesic Congruence Examples

Explicit black-hole null geodesic congruence examples from Section 3 of Govind Menon and
Rakshak Adhikari, *Further Results on Null and Force-free Electromagnetic Fields*
(`arXiv:2603.14046v1`, lines 359--430): Schwarzschild ingoing Eddington--Finkelstein (Example 1)
and Kerr Boyer--Lindquist (Example 2). All results hold under standard Lean axioms.
-/

public section

open Bundle Filter Lorentzian Module Set TopologicalSpace TauCeti TauCeti.Manifold VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2603_14046

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "CoordVF(" U ")" => Cₛ^∞⟮𝓘(ℝ, E4); E4, fun x : U ↦ TangentSpace 𝓘(ℝ, E4) x⟯

/-! ### Private Coordinate Koszul, Bracket, and Equipartition Helpers -/

private theorem forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by fin_cases i <;> assumption

/-- Construct a point $(t, r, \theta, \varphi)$ in `EuclideanSpace ℝ (Fin 4)`. -/
def mkCoordPt (t r θ φ : ℝ) : E4 :=
  WithLp.toLp 2 fun i ↦ match i with | 0 => t | 1 => r | 2 => θ | 3 => φ

@[simp, grind =] theorem mkCoordPt_zero (t r θ φ : ℝ) : mkCoordPt t r θ φ 0 = t := by rfl
@[simp, grind =] theorem mkCoordPt_one (t r θ φ : ℝ) : mkCoordPt t r θ φ 1 = r := by rfl
@[simp, grind =] theorem mkCoordPt_two (t r θ φ : ℝ) : mkCoordPt t r θ φ 2 = θ := by rfl
@[simp, grind =] theorem mkCoordPt_three (t r θ φ : ℝ) : mkCoordPt t r θ φ 3 = φ := by rfl

private theorem rpow_three_halves {u : ℝ} (hu : 0 ≤ u) : u ^ ((3 : ℝ) / 2) = u * Real.sqrt u := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hu (by norm_num)]; norm_num

private theorem cd_coord (i : Fin 4) {s : Set E4} : ContDiffOn ℝ ∞ (fun y : E4 ↦ y i) s :=
  (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).contDiff.contDiffOn

private theorem cd_sin2 {s : Set E4} : ContDiffOn ℝ ∞ (fun y : E4 ↦ Real.sin (y 2)) s :=
  (Real.contDiff_sin (n := ∞)).contDiffOn.comp (cd_coord 2) (mapsTo_univ _ _)

private theorem cd_cos2 {s : Set E4} : ContDiffOn ℝ ∞ (fun y : E4 ↦ Real.cos (y 2)) s :=
  (Real.contDiff_cos (n := ∞)).contDiffOn.comp (cd_coord 2) (mapsTo_univ _ _)

private theorem hd_indep {F : E4 → ℝ} {y : E4} {p : Fin 4}
    (h : ∀ t : ℝ, F (y + t • EuclideanSpace.single p (1 : ℝ)) = F y) :
    HasDerivAt (fun t : ℝ ↦ F (y + t • EuclideanSpace.single p (1 : ℝ))) 0 0 :=
  (hasDerivAt_const (0 : ℝ) (F y)).congr_of_eventuallyEq (Filter.Eventually.of_forall h)

private theorem hd_line {U : Opens E4} {F : E4 → ℝ} (hF : ContDiffOn ℝ ∞ F U) (x : U) (p : Fin 4) :
    ∃ d : ℝ, HasDerivAt (fun t : ℝ ↦ F (x.1 + t • EuclideanSpace.single p (1 : ℝ))) d 0 ∧
      DifferentiableAt ℝ F x.1 := by
  have hdiff := (hF.contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ ↦ x.1 + t • EuclideanSpace.single p (1 : ℝ))
      (EuclideanSpace.single p (1 : ℝ)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const _ |>.const_add x.1).congr_deriv (one_smul ℝ _)
  have hx0 : x.1 + (0 : ℝ) • EuclideanSpace.single p (1 : ℝ) = x.1 := by simp
  exact ⟨_, (hx0.symm ▸ hdiff).hasFDerivAt.comp_hasDerivAt 0 hline, hdiff⟩

private theorem hd_coord (p : Fin 4) {F : E4 → ℝ} {φ : ℝ → ℝ} (d : ℝ) {x : E4}
    (hEq : ∀ t : ℝ, F (x + t • EuclideanSpace.single p (1 : ℝ)) = φ (x p + t))
    (hφ : HasDerivAt φ d (x p)) :
    HasDerivAt (fun t : ℝ ↦ F (x + t • EuclideanSpace.single p (1 : ℝ))) d 0 :=
  (((show x p + 0 = x p by ring) ▸ hφ).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (x p))
    |>.congr_deriv (mul_one d)).congr_of_eventuallyEq (Filter.Eventually.of_forall hEq)

private theorem deriv_two_dot_eq_const {U : Opens E4} {u₁ u₂ v₁ v₂ : E4 → ℝ} {c : ℝ} {x : U}
    {p : Fin 4} {du₁ du₂ dv₁ dv₂ : ℝ}
    (hu₁ : HasDerivAt (fun t : ℝ ↦ u₁ (x.1 + t • EuclideanSpace.single p (1 : ℝ))) du₁ 0)
    (hu₂ : HasDerivAt (fun t : ℝ ↦ u₂ (x.1 + t • EuclideanSpace.single p (1 : ℝ))) du₂ 0)
    (hv₁ : HasDerivAt (fun t : ℝ ↦ v₁ (x.1 + t • EuclideanSpace.single p (1 : ℝ))) dv₁ 0)
    (hv₂ : HasDerivAt (fun t : ℝ ↦ v₂ (x.1 + t • EuclideanSpace.single p (1 : ℝ))) dv₂ 0)
    (hsum : ∀ y ∈ U, u₁ y * v₁ y + u₂ y * v₂ y = c) :
    du₁ * v₁ x.1 + du₂ * v₂ x.1 = -(u₁ x.1 * dv₁ + u₂ x.1 * dv₂) := by
  have hct : Continuous (fun t : ℝ ↦ x.1 + t • EuclideanSpace.single p (1 : ℝ)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hd := ((hu₁.mul hv₁).add (hu₂.mul hv₂)).unique ((hasDerivAt_const 0 c).congr_of_eventuallyEq
    <| by filter_upwards [hct.continuousAt.preimage_mem_nhds (by simpa using U.isOpen.mem_nhds x.2)]
      with t ht using hsum _ ht)
  simp only [zero_smul, add_zero] at hd; linarith

private theorem lc_self_zero_of_orthCurl {U : Opens E4}
    {G : E4 → Matrix (Fin 4) (Fin 4) ℝ} (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ G y i j) U)
    (hsymm : ∀ y ∈ U, (G y).IsSymm) (hnond : ∀ y ∈ U, (G y).det ≠ 0)
    {lv : Fin 4 → E4 → ℝ} (hlv : ∀ i, ContDiffOn ℝ ∞ (lv i) U)
    {lc : Fin 4 → E4 → ℝ} (hlc : ∀ y ∈ U, ∀ k, (∑ m, G y k m * lv m y) = lc k y)
    (hnull : ∀ y ∈ U, (∑ k, lv k y * lc k y) = 0) (x : U) {dlc : Fin 4 → Fin 4 → ℝ}
    (hdlc : ∀ k p,
      HasDerivAt (fun t : ℝ ↦ lc k (x.1 + t • EuclideanSpace.single p (1 : ℝ))) (dlc k p) 0)
    (hcurl : ∀ k, (∑ i, lv i x.1 * (dlc k i - dlc i k)) = 0) :
    (mkCoordMetric U G hG hsymm hnond).leviCivitaConnection (mkCoordVecField U lv hlv) x
      (mkCoordVecField U lv hlv x) = 0 := by
  set g := mkCoordMetric U G hG hsymm hnond; set l := mkCoordVecField U lv hlv
  refine leviCivitaConnection_self_eq_zero_of_coordVec U g l x fun k ↦ ?_
  rw [two_apply_leviCivitaConnection_eq]
  have hll : ∀ y : U, g y (l y) (l y) = 0 := fun y ↦ by
    rw [mkCoordMetric_apply]; simp only [l, mkCoordVecField_apply]
    exact (Finset.sum_congr rfl fun i _ ↦ by
      rw [← hlc y.1 y.2 i, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring).trans
      (hnull y.1 y.2)
  have hmv_ll : mvfderiv 𝓘(ℝ, E4) (fun y ↦ g y (l y) (l y)) x (coordVec U k x) = 0 := by
    rw [show (fun y ↦ g y (l y) (l y)) = fun _ ↦ (0 : ℝ) from funext hll, mvfderiv_const]; simp
  have hbr_ll : mlieBracket 𝓘(ℝ, E4) l l x = 0 := by
    rw [← leviCivita_torsionFree g l l x, sub_self]
  have hlk : ∀ y : U, g y (l y) (coordVec U k y) = lc k y.1 := fun y ↦ by
    rw [mkCoordMetric_apply]; simp only [l, mkCoordVecField_apply, coordVec_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [(hsymm y.1 y.2).apply i k]).trans (hlc y.1 y.2 k)
  have hdiff_lc : DifferentiableAt ℝ (lc k) x.1 :=
    (((ContDiffOn.sum fun m _ ↦ (hG k m).mul (hlv m)).contDiffAt
      (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (U.isOpen.mem_nhds x.2) fun y hy ↦ (hlc y hy k).symm)
  have hmv_lk : mvfderiv 𝓘(ℝ, E4) (fun y ↦ g y (l y) (coordVec U k y)) x (l x) =
      ∑ i, lv i x.1 * dlc k i := by
    rw [mvfderiv_coord_eq_sum_partial U hlk hdiff_lc (hdlc k) (l x)]
    simp [l, mkCoordVecField_apply]
  choose dlv hdlv hdiff_lv using fun m p ↦ hd_line (hlv m) x p
  let L₀ : E4 → E4 := fun p ↦ ∑ a, lv a p • EuclideanSpace.single a (1 : ℝ)
  have hL₀ : ∀ a p, L₀ p a = lv a p := fun a p ↦ by
    simp [L₀, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
  have hbr_lk : ∀ m, tangentCoordEquiv U x (mlieBracket 𝓘(ℝ, E4) l (coordVec U k) x) m =
      -dlv m k := fun m ↦ by
    simpa [hL₀, PiLp.single_apply] using mlieBracket_coord_component U l (coordVec U k)
      (X₀ := L₀) (Y₀ := fun _ ↦ EuclideanSpace.single k (1 : ℝ))
      (fun y ↦ tangentCoordEquiv_mkCoordVecField U lv hlv y) (fun y ↦ coordVec_eq_single U k y)
      (fun a ↦ (hdiff_lv a k).congr_of_eventuallyEq (Filter.Eventually.of_forall (hL₀ a)))
      (fun _ ↦ differentiableAt_const _) (fun a p ↦ by simp_rw [hL₀]; exact hdlv a p)
      (fun _ _ ↦ hasDerivAt_const _ _) m
  have hg_br : g x (l x) (mlieBracket 𝓘(ℝ, E4) l (coordVec U k) x) = -∑ j, lc j x.1 * dlv j k := by
    rw [mkCoordMetric_apply]; simp only [l, mkCoordVecField_apply, hbr_lk]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hlc x.1 x.2 j, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(hsymm x.1 x.2).apply i j]; ring
  have hprod : (∑ j, lv j x.1 * dlc j k) + ∑ j, lc j x.1 * dlv j k = 0 := by
    have hct : Continuous (fun t : ℝ ↦ x.1 + t • EuclideanSpace.single k (1 : ℝ)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hu := (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ (hdlv j k).mul (hdlc j k)).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq <| by
        filter_upwards [hct.continuousAt.preimage_mem_nhds (by simpa using U.isOpen.mem_nhds x.2)]
          with t ht using hnull _ ht)
    simp only [mul_comm (dlv _ k)] at hu; simpa [Finset.sum_add_distrib, add_comm] using hu
  rw [hmv_lk, hmv_ll, hbr_ll, map_zero, hg_br]
  have hsub : 2 * (∑ i, lv i x.1 * dlc k i) - 2 * (∑ i, lv i x.1 * dlc i k) =
      2 * ∑ i, lv i x.1 * (dlc k i - dlc i k) := by simp only [mul_sub, Finset.sum_sub_distrib]
  linarith [hcurl k]

private theorem g_lc_diag_neg_br {U : Opens E4}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E4)) (M := U)) (l u : CoordVF(U))
    (huu : ∀ y : U, g y (u y) (u y) = 1) (x : U) :
    g x (g.leviCivitaConnection l x (u x)) (u x) = -g x (mlieBracket 𝓘(ℝ, E4) l u x) (u x) := by
  have htf := congrArg (fun v ↦ g x v (u x)) (leviCivita_torsionFree g l u x)
  rw [map_sub, sub_apply, g_leviCivita_self_eq_zero_of_const g u huu x (l x), zero_sub] at htf
  linarith

private theorem g_lc_cross_neg_br {U : Opens E4}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E4)) (M := U)) (l u v : CoordVF(U))
    (huv : ∀ y : U, g y (u y) (v y) = 0) (x : U) :
    g x (g.leviCivitaConnection l x (u x)) (v x) + g x (g.leviCivitaConnection l x (v x)) (u x) =
      -(g x (mlieBracket 𝓘(ℝ, E4) l u x) (v x) + g x (mlieBracket 𝓘(ℝ, E4) l v x) (u x)) := by
  have h1 := congrArg (fun w ↦ g x w (v x)) (leviCivita_torsionFree g l u x)
  have h2 := congrArg (fun w ↦ g x w (u x)) (leviCivita_torsionFree g l v x)
  have hsum := g_leviCivita_add_symm_eq_zero_of_ortho g u v huv x (l x)
  rw [map_sub, sub_apply] at h1 h2; rw [g.apply_comm x (u x)] at hsum; linarith

private theorem g_coord_pairing {U : Opens E4} {G : E4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ G y i j) U) (hsymm : ∀ y ∈ U, (G y).IsSymm)
    (hnond : ∀ y ∈ U, (G y).det ≠ 0) {uv wv : Fin 4 → E4 → ℝ}
    (huv : ∀ i, ContDiffOn ℝ ∞ (uv i) U) (hwv : ∀ i, ContDiffOn ℝ ∞ (wv i) U)
    {wc : Fin 4 → E4 → ℝ} (hwc : ∀ y ∈ U, ∀ k, (∑ m, G y k m * wv m y) = wc k y) (y : U) :
    mkCoordMetric U G hG hsymm hnond y (mkCoordVecField U uv huv y) (mkCoordVecField U wv hwv y) =
      ∑ k : Fin 4, uv k y.1 * wc k y.1 := by
  rw [mkCoordMetric_apply]; simp only [mkCoordVecField_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hwc y.1 y.2 k, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem br_coord_vecs {U : Opens E4} {xv yv : Fin 4 → E4 → ℝ}
    (hxv : ∀ i, ContDiffOn ℝ ∞ (xv i) U) (hyv : ∀ i, ContDiffOn ℝ ∞ (yv i) U) (x : U)
    {dx dy : Fin 4 → Fin 4 → ℝ}
    (hdx : ∀ j i,
      HasDerivAt (fun t : ℝ ↦ xv j (x.1 + t • EuclideanSpace.single i (1 : ℝ))) (dx j i) 0)
    (hdy : ∀ j i,
      HasDerivAt (fun t : ℝ ↦ yv j (x.1 + t • EuclideanSpace.single i (1 : ℝ))) (dy j i) 0)
    (j : Fin 4) :
    tangentCoordEquiv U x
      (mlieBracket 𝓘(ℝ, E4) (mkCoordVecField U xv hxv) (mkCoordVecField U yv hyv) x) j =
      ∑ i : Fin 4, (xv i x.1 * dy j i - yv i x.1 * dx j i) := by
  let X₀ : E4 → E4 := fun p ↦ ∑ a, xv a p • EuclideanSpace.single a (1 : ℝ)
  let Y₀ : E4 → E4 := fun p ↦ ∑ a, yv a p • EuclideanSpace.single a (1 : ℝ)
  have hXp : ∀ a p, X₀ p a = xv a p := fun a p ↦ by
    simp [X₀, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
  have hYp : ∀ a p, Y₀ p a = yv a p := fun a p ↦ by
    simp [Y₀, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
  simpa [hXp, hYp] using mlieBracket_coord_component U
    (mkCoordVecField U xv hxv) (mkCoordVecField U yv hyv) (X₀ := X₀) (Y₀ := Y₀)
    (fun y ↦ tangentCoordEquiv_mkCoordVecField U xv hxv y)
    (fun y ↦ tangentCoordEquiv_mkCoordVecField U yv hyv y)
    (fun a ↦ (((hxv a).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt
      (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall (hXp a)))
    (fun a ↦ (((hyv a).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt
      (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall (hYp a)))
    (fun a b ↦ by simp_rw [hXp]; exact hdx a b) (fun a b ↦ by simp_rw [hYp]; exact hdy a b) j

private theorem g_br_coord_pairing {U : Opens E4} {G : E4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ G y i j) U) (hsymm : ∀ y ∈ U, (G y).IsSymm)
    (hnond : ∀ y ∈ U, (G y).det ≠ 0) {xv yv wv : Fin 4 → E4 → ℝ}
    (hxv : ∀ i, ContDiffOn ℝ ∞ (xv i) U) (hyv : ∀ i, ContDiffOn ℝ ∞ (yv i) U)
    (hwv : ∀ i, ContDiffOn ℝ ∞ (wv i) U) {wc : Fin 4 → E4 → ℝ}
    (hwc : ∀ y ∈ U, ∀ k, (∑ m, G y k m * wv m y) = wc k y) (x : U) {dx dy : Fin 4 → Fin 4 → ℝ}
    (hdx : ∀ j i,
      HasDerivAt (fun t : ℝ ↦ xv j (x.1 + t • EuclideanSpace.single i (1 : ℝ))) (dx j i) 0)
    (hdy : ∀ j i,
      HasDerivAt (fun t : ℝ ↦ yv j (x.1 + t • EuclideanSpace.single i (1 : ℝ))) (dy j i) 0) :
    mkCoordMetric U G hG hsymm hnond x
        (mlieBracket 𝓘(ℝ, E4) (mkCoordVecField U xv hxv) (mkCoordVecField U yv hyv) x)
        (mkCoordVecField U wv hwv x) =
      ∑ k : Fin 4, (∑ i : Fin 4, (xv i x.1 * dy k i - yv i x.1 * dx k i)) * wc k x.1 := by
  rw [mkCoordMetric_apply]; simp only [mkCoordVecField_apply]
  have hbr := br_coord_vecs hxv hyv x hdx hdy
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hbr k, ← hwc x.1 x.2 k, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem mvfderiv_comp_real {U : Opens E4} {φ : ℝ → ℝ} {Θ : U → ℝ} {d : ℝ} {x : U}
    (hφ : HasDerivAt φ d (Θ x)) (hΘ : MDiffAt Θ x) (v : TangentSpace 𝓘(ℝ, E4) x) :
    mvfderiv 𝓘(ℝ, E4) (fun y ↦ φ (Θ y)) x v = d * mvfderiv 𝓘(ℝ, E4) Θ x v := by
  change mvfderiv 𝓘(ℝ, E4) (φ ∘ Θ) x v = _
  rw [TauCeti.mvfderiv_scalar_comp hΘ hφ.differentiableAt, hφ.deriv]; rfl

private theorem g_br_rot_pairing {U : Opens E4}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E4)) (M := U)) (l s α : CoordVF(U))
    (Θ : U → ℝ) (hΘ : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) ∞ Θ) (x : U)
    (hss : g x (s x) (s x) = 1) (hαα : g x (α x) (α x) = 1) (hsα : g x (s x) (α x) = 0) :
    let sh := rotatedS s α Θ hΘ; let ah := rotatedAlpha s α Θ hΘ
    let dΘ := mvfderiv 𝓘(ℝ, E4) Θ x (l x)
    g x (mlieBracket 𝓘(ℝ, E4) l sh x) (ah x) = dΘ +
      Real.cos (Θ x) * Real.sin (Θ x) *
        (g x (mlieBracket 𝓘(ℝ, E4) l α x) (α x) - g x (mlieBracket 𝓘(ℝ, E4) l s x) (s x)) +
      Real.cos (Θ x) ^ 2 * g x (mlieBracket 𝓘(ℝ, E4) l s x) (α x) -
      Real.sin (Θ x) ^ 2 * g x (mlieBracket 𝓘(ℝ, E4) l α x) (s x) ∧
    g x (mlieBracket 𝓘(ℝ, E4) l ah x) (sh x) = -dΘ +
      Real.cos (Θ x) * Real.sin (Θ x) *
        (g x (mlieBracket 𝓘(ℝ, E4) l α x) (α x) - g x (mlieBracket 𝓘(ℝ, E4) l s x) (s x)) -
      Real.sin (Θ x) ^ 2 * g x (mlieBracket 𝓘(ℝ, E4) l s x) (α x) +
      Real.cos (Θ x) ^ 2 * g x (mlieBracket 𝓘(ℝ, E4) l α x) (s x) := by
  have hαs : g x (α x) (s x) = 0 := (g.apply_comm x _ _).trans hsα
  have hΘ_m := (hΘ.mdifferentiable (by simp)).mdifferentiableAt (x := x)
  let cF : U → ℝ := fun y ↦ Real.cos (Θ y); let sF : U → ℝ := fun y ↦ Real.sin (Θ y)
  have hc_m : MDiffAt cF x :=
    ((Real.contDiff_cos (n := ∞)).contMDiff.mdifferentiable (by simp)).mdifferentiableAt.comp x hΘ_m
  have hs_m : MDiffAt sF x :=
    ((Real.contDiff_sin (n := ∞)).contMDiff.mdifferentiable (by simp)).mdifferentiableAt.comp x hΘ_m
  have hs_s := (s.contMDiff.mdifferentiable (by simp)).mdifferentiableAt (x := x)
  have ha_s := (α.contMDiff.mdifferentiable (by simp)).mdifferentiableAt (x := x)
  have hdc := mvfderiv_comp_real (Real.hasDerivAt_cos (Θ x)) hΘ_m (l x)
  have hds := mvfderiv_comp_real (Real.hasDerivAt_sin (Θ x)) hΘ_m (l x)
  have hdn : mvfderiv 𝓘(ℝ, E4) (-sF) x (l x) = -(Real.cos (Θ x) * mvfderiv 𝓘(ℝ, E4) Θ x (l x)) := by
    rw [mvfderiv_neg, neg_apply, hds]
  have hbr_lin : ∀ {f₁ f₂ : U → ℝ}, MDiffAt f₁ x → MDiffAt f₂ x →
      mlieBracket 𝓘(ℝ, E4) l (f₁ • ⇑s + f₂ • ⇑α) x =
        (mvfderiv 𝓘(ℝ, E4) f₁ x (l x) • s x + f₁ x • mlieBracket 𝓘(ℝ, E4) l s x) +
        (mvfderiv 𝓘(ℝ, E4) f₂ x (l x) • α x + f₂ x • mlieBracket 𝓘(ℝ, E4) l α x) := fun hf₁ hf₂ ↦ by
    rw [mlieBracket_add_right (hf₁.smul_section hs_s) (hf₂.smul_section ha_s),
      mlieBracket_smul_right hf₁ hs_s, mlieBracket_smul_right hf₂ ha_s]
  refine ⟨?_, ?_⟩
  · rw [show (rotatedS s α Θ hΘ : Π y : U, TangentSpace 𝓘(ℝ, E4) y) = cF • ⇑s + sF • ⇑α from
        funext fun y ↦ by rw [rotatedS_apply]; rfl,
      hbr_lin hc_m hs_m, hdc, hds, rotatedAlpha_apply]
    simp only [cF, sF, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hss, hαα, hsα, hαs]
    linear_combination mvfderiv 𝓘(ℝ, E4) Θ x (l x) * Real.sin_sq_add_cos_sq (Θ x)
  · rw [show (rotatedAlpha s α Θ hΘ : Π y : U, TangentSpace 𝓘(ℝ, E4) y) = (-sF) • ⇑s + cF • ⇑α from
        funext fun y ↦ by rw [rotatedAlpha_apply]; rfl,
      hbr_lin hs_m.neg hc_m, hdn, hdc, rotatedS_apply]
    simp only [Pi.neg_apply, cF, sF, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hss, hαα, hsα, hαs]
    linear_combination -mvfderiv 𝓘(ℝ, E4) Θ x (l x) * Real.sin_sq_add_cos_sq (Θ x)

private theorem br_const_rot_eq {U : Opens E4} (l s α sh : CoordVF(U)) (x : U) {k a b : ℝ}
    (hsh : ∀ y, sh y = a • s y + b • α y) (hbs : mlieBracket 𝓘(ℝ, E4) l s x = k • s x)
    (hba : mlieBracket 𝓘(ℝ, E4) l α x = k • α x) : mlieBracket 𝓘(ℝ, E4) l sh x = k • sh x := by
  let f₁ : U → ℝ := fun _ ↦ a; let f₂ : U → ℝ := fun _ ↦ b
  have hs := (s.contMDiff.mdifferentiable (by simp)).mdifferentiableAt (x := x)
  have ha := (α.contMDiff.mdifferentiable (by simp)).mdifferentiableAt (x := x)
  rw [show (sh : Π y : U, TangentSpace 𝓘(ℝ, E4) y) = f₁ • ⇑s + f₂ • ⇑α from funext hsh,
    mlieBracket_add_right (mdifferentiableAt_const.smul_section hs)
      (mdifferentiableAt_const.smul_section ha),
    mlieBracket_smul_right mdifferentiableAt_const hs,
    mlieBracket_smul_right mdifferentiableAt_const ha, mvfderiv_const, mvfderiv_const, hbs, hba]
  simp only [zero_apply, zero_smul, zero_add, Pi.add_apply, f₁, f₂]
  change a • k • s x + b • k • α x = k • (a • s x + b • α x); module

private theorem not_mem_span_pair_ortho {U : Opens E4}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E4)) (M := U)) {x : U}
    {v u₁ u₂ n : TangentSpace 𝓘(ℝ, E4) x}
    (h1 : g x u₁ n = 0) (h2 : g x u₂ n = 0) (hne : g x v n ≠ 0) :
    v ∉ Submodule.span ℝ ({u₁, u₂} : Set (TangentSpace 𝓘(ℝ, E4) x)) := by
  intro hm; rw [Submodule.mem_span_pair] at hm; obtain ⟨c₁, c₂, hc⟩ := hm
  apply hne; rw [← hc, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, h1, h2]; ring

/-! ### Section 1: Example 1 — Schwarzschild Ingoing Eddington–Finkelstein -/

/-- Radial discriminant $c_2^2 r^3 + 2 M c_1^2 - c_1^2 r$ for the Schwarzschild congruence. -/
def schwarzschildEFDiscr (M c₁ c₂ : ℝ) (y : E4) : ℝ :=
  c₂ ^ 2 * (y 1) ^ 3 + 2 * M * c₁ ^ 2 - c₁ ^ 2 * y 1

/-- Auxiliary radial denominator $c_2 r^2 + \sqrt{r}\,\sqrt{c_2^2 r^3 + 2 M c_1^2 - c_1^2 r}$. -/
def schwarzschildEFDenom (M c₁ c₂ : ℝ) (y : E4) : ℝ :=
  c₂ * (y 1) ^ 2 + Real.sqrt (y 1) * Real.sqrt (schwarzschildEFDiscr M c₁ c₂ y)

/-- Open exterior domain for the Schwarzschild ingoing Eddington--Finkelstein congruence. -/
def schwarzschildEFDomain (M c₁ c₂ : ℝ) : Opens E4 where
  carrier := {y | 2 * M < y 1 ∧ 0 < y 1 ∧ y 2 ∈ Set.Ioo 0 Real.pi ∧
    0 < schwarzschildEFDiscr M c₁ c₂ y ∧ 0 < schwarzschildEFDenom M c₁ c₂ y}
  is_open' := by
    have hc1 := (EuclideanSpace.proj 1 : E4 →L[ℝ] ℝ).continuous
    have hc2 := (EuclideanSpace.proj 2 : E4 →L[ℝ] ℝ).continuous
    have hd : Continuous (schwarzschildEFDiscr M c₁ c₂) :=
      ((continuous_const.mul (hc1.pow 3)).add continuous_const).sub (continuous_const.mul hc1)
    have hden : Continuous (schwarzschildEFDenom M c₁ c₂) := (continuous_const.mul (hc1.pow 2)).add
      ((Real.continuous_sqrt.comp hc1).mul (Real.continuous_sqrt.comp hd))
    exact (isOpen_lt continuous_const hc1).inter <| (isOpen_lt continuous_const hc1).inter <|
      (isOpen_Ioo.preimage hc2).inter <|
      (isOpen_lt continuous_const hd).inter (isOpen_lt continuous_const hden)

private theorem mem_schwarzschildEFDomain_ray {M c₁ c₂ : ℝ} (hM : 0 < M) (hc₂ : 0 < c₂)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    mkCoordPt 0 (max (3 * M) (|c₁| / c₂ + 1)) θ 0 ∈ schwarzschildEFDomain M c₁ c₂ := by
  set r : ℝ := max (3 * M) (|c₁| / c₂ + 1)
  have hr3 : 3 * M ≤ r := le_max_left _ _; have hrc : |c₁| / c₂ + 1 ≤ r := le_max_right _ _
  have hr_pos : 0 < r := by linarith
  have hsq : c₁ ^ 2 < c₂ ^ 2 * r ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hrc hc₂.le
    rw [mul_add, mul_div_cancel₀ _ hc₂.ne', mul_one] at h1
    have h2 : |c₁| ^ 2 < (c₂ * r) ^ 2 := pow_lt_pow_left₀ (by linarith) (abs_nonneg c₁) two_ne_zero
    rwa [sq_abs, mul_pow] at h2
  refine ⟨by simp only [mkCoordPt_one]; linarith,
    by simp only [mkCoordPt_one]; exact hr_pos, hθ, ?_, ?_⟩
  · simp only [schwarzschildEFDiscr, mkCoordPt_one]
    nlinarith [mul_lt_mul_of_pos_left hsq hr_pos, sq_nonneg c₁]
  · simp only [schwarzschildEFDenom, mkCoordPt_one, schwarzschildEFDiscr]; positivity

/-- The Schwarzschild Eddington--Finkelstein domain is nonempty whenever $0 < M$ and $0 < c_2$. -/
theorem schwarzschildEFDomain_nonempty (M c₁ c₂ : ℝ) (hM : 0 < M) (hc₂ : 0 < c₂) :
    (schwarzschildEFDomain M c₁ c₂ : Set E4).Nonempty :=
  ⟨_, mem_schwarzschildEFDomain_ray hM hc₂
    ⟨half_pos Real.pi_pos, div_lt_self Real.pi_pos one_lt_two⟩⟩

/-- Coordinate matrix of the Schwarzschild metric in ingoing Eddington--Finkelstein coords. -/
def schwarzschildEFMatrix (M : ℝ) (y : E4) : Matrix (Fin 4) (Fin 4) ℝ := fun i j ↦
  match i, j with
  | 0, 0 => (-y 1 + 2 * M) / y 1 | 0, 1 | 1, 0 => 1 | 2, 2 => (y 1) ^ 2
  | 3, 3 => (y 1) ^ 2 * Real.sin (y 2) ^ 2 | _, _ => 0

private theorem schwarzschildEFMatrix_contDiffOn (M c₁ c₂ : ℝ) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun y ↦ schwarzschildEFMatrix M y i j) (schwarzschildEFDomain M c₁ c₂) := by
  revert i j; refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    dsimp only [schwarzschildEFMatrix]
  · exact ((cd_coord 1).neg.add contDiffOn_const).div (cd_coord 1) fun _ hy ↦ hy.2.1.ne'
  all_goals first | exact contDiffOn_const | exact (cd_coord 1).pow 2 |
    exact ((cd_coord 1).pow 2).mul (cd_sin2.pow 2)

private theorem schwarzschildEFMatrix_isSymm (M c₁ c₂ : ℝ) :
    ∀ y ∈ schwarzschildEFDomain M c₁ c₂, (schwarzschildEFMatrix M y).IsSymm := fun _ _ ↦ by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem schwarzschildEFMatrix_det_ne_zero (M c₁ c₂ : ℝ) :
    ∀ y ∈ schwarzschildEFDomain M c₁ c₂, (schwarzschildEFMatrix M y).det ≠ 0 := fun y hy ↦ by
  rw [Matrix.det_fin_four]; simp only [schwarzschildEFMatrix]
  have hr : 0 < y 1 := hy.2.1; have hs : 0 < Real.sin (y 2) := Real.sin_pos_of_mem_Ioo hy.2.2.1
  have hdet : -(y 1 ^ 4 * Real.sin (y 2) ^ 2) < 0 := neg_neg_of_pos (by positivity)
  ring_nf at hdet ⊢; linarith

/-- Smooth Schwarzschild metric in ingoing Eddington--Finkelstein coordinates. -/
def schwarzschildEFMetric (M c₁ c₂ : ℝ) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E4)) (M := schwarzschildEFDomain M c₁ c₂) :=
  mkCoordMetric (schwarzschildEFDomain M c₁ c₂) (schwarzschildEFMatrix M)
    (schwarzschildEFMatrix_contDiffOn M c₁ c₂) (schwarzschildEFMatrix_isSymm M c₁ c₂)
    (schwarzschildEFMatrix_det_ne_zero M c₁ c₂)

private theorem contDiffOn_schwarzschildEFDenom (M c₁ c₂ : ℝ) :
    ContDiffOn ℝ ∞ (schwarzschildEFDenom M c₁ c₂) (schwarzschildEFDomain M c₁ c₂) :=
  have hd : ContDiffOn ℝ ∞ (schwarzschildEFDiscr M c₁ c₂) (schwarzschildEFDomain M c₁ c₂) :=
    ((contDiffOn_const.mul ((cd_coord 1).pow 3)).add contDiffOn_const).sub
      (contDiffOn_const.mul (cd_coord 1))
  (contDiffOn_const.mul ((cd_coord 1).pow 2)).add
    (((cd_coord 1 (s := schwarzschildEFDomain M c₁ c₂)).sqrt fun _ hy ↦ hy.2.1.ne').mul
      (ContDiffOn.sqrt hd fun _ hy ↦ hy.2.2.2.1.ne'))

private def schwarzschildEFLVec (M c₁ c₂ : ℝ) : Fin 4 → E4 → ℝ
  | 0, y => schwarzschildEFDenom M c₁ c₂ y / (y 1 * (-y 1 + 2 * M))
  | 1, y => -Real.sqrt (schwarzschildEFDiscr M c₁ c₂ y) / (y 1) ^ ((3 : ℝ) / 2)
  | 2, y => c₁ / (y 1) ^ 2 | 3, _ => 0

private def schwarzschildEFSVec : Fin 4 → E4 → ℝ | 3, y => 1 / (y 1 * Real.sin (y 2)) | _, _ => 0

private def schwarzschildEFAlphaVec (M c₁ c₂ : ℝ) : Fin 4 → E4 → ℝ
  | 1, y => c₁ * (y 1 - 2 * M) / schwarzschildEFDenom M c₁ c₂ y | 2, y => 1 / y 1 | _, _ => 0

private theorem schwarzschildEFLVec_contDiffOn (M c₁ c₂ : ℝ) (i : Fin 4) :
    ContDiffOn ℝ ∞ (schwarzschildEFLVec M c₁ c₂ i) (schwarzschildEFDomain M c₁ c₂) := by
  have hd : ContDiffOn ℝ ∞ (schwarzschildEFDiscr M c₁ c₂) (schwarzschildEFDomain M c₁ c₂) :=
    ((contDiffOn_const.mul ((cd_coord 1).pow 3)).add contDiffOn_const).sub
      (contDiffOn_const.mul (cd_coord 1))
  fin_cases i
  · exact (contDiffOn_schwarzschildEFDenom M c₁ c₂).div
      ((cd_coord 1).mul ((cd_coord 1).neg.add contDiffOn_const))
      fun _ hy ↦ mul_ne_zero hy.2.1.ne' (by linarith [hy.1])
  · refine (((hd.sqrt fun _ hy ↦ hy.2.2.2.1.ne').neg.div
      ((cd_coord 1).mul ((cd_coord 1).sqrt fun _ hy ↦ hy.2.1.ne'))
      fun _ hy ↦ mul_ne_zero hy.2.1.ne' (Real.sqrt_ne_zero'.mpr hy.2.1)).congr fun y hy ↦ ?_)
    change _ = -Real.sqrt (schwarzschildEFDiscr M c₁ c₂ y) / (y 1 * Real.sqrt (y 1))
    rw [← rpow_three_halves hy.2.1.le]; rfl
  · exact contDiffOn_const.div ((cd_coord 1).pow 2) fun _ hy ↦ pow_ne_zero 2 hy.2.1.ne'
  · exact contDiffOn_const

private theorem schwarzschildEFSVec_contDiffOn (M c₁ c₂ : ℝ) (i : Fin 4) :
    ContDiffOn ℝ ∞ (schwarzschildEFSVec i) (schwarzschildEFDomain M c₁ c₂) := by
  fin_cases i; exacts [contDiffOn_const, contDiffOn_const, contDiffOn_const,
    contDiffOn_const.div ((cd_coord 1).mul cd_sin2)
      fun _ hy ↦ mul_ne_zero hy.2.1.ne' (Real.sin_pos_of_mem_Ioo hy.2.2.1).ne']

private theorem schwarzschildEFAlphaVec_contDiffOn (M c₁ c₂ : ℝ) (i : Fin 4) :
    ContDiffOn ℝ ∞ (schwarzschildEFAlphaVec M c₁ c₂ i) (schwarzschildEFDomain M c₁ c₂) := by
  fin_cases i; exacts [contDiffOn_const,
    (contDiffOn_const.mul ((cd_coord 1).sub contDiffOn_const)).div
      (contDiffOn_schwarzschildEFDenom M c₁ c₂) fun _ hy ↦ hy.2.2.2.2.ne',
    contDiffOn_const.div (cd_coord 1) fun _ hy ↦ hy.2.1.ne', contDiffOn_const]

/-- Null geodesic vector field $l$ on Schwarzschild ingoing Eddington--Finkelstein spacetime. -/
def schwarzschildEFL (M c₁ c₂ : ℝ) : CoordVF(schwarzschildEFDomain M c₁ c₂) :=
  mkCoordVecField (schwarzschildEFDomain M c₁ c₂) (schwarzschildEFLVec M c₁ c₂)
    (schwarzschildEFLVec_contDiffOn M c₁ c₂)

/-- Transverse unit azimuthal vector field $s = \frac{1}{r \sin\theta}\,\partial_\varphi$. -/
def schwarzschildEFS (M c₁ c₂ : ℝ) : CoordVF(schwarzschildEFDomain M c₁ c₂) :=
  mkCoordVecField (schwarzschildEFDomain M c₁ c₂) schwarzschildEFSVec
    (schwarzschildEFSVec_contDiffOn M c₁ c₂)

/-- Second transverse unit spacelike vector field $\alpha$ orthogonal to $l$ and $s$. -/
def schwarzschildEFAlpha (M c₁ c₂ : ℝ) : CoordVF(schwarzschildEFDomain M c₁ c₂) :=
  mkCoordVecField (schwarzschildEFDomain M c₁ c₂) (schwarzschildEFAlphaVec M c₁ c₂)
    (schwarzschildEFAlphaVec_contDiffOn M c₁ c₂)

private def schwarzschildEFLCov (M c₁ c₂ : ℝ) : Fin 4 → E4 → ℝ
  | 0, _ => c₂ | 1, y => schwarzschildEFDenom M c₁ c₂ y / (y 1 * (-y 1 + 2 * M))
  | 2, _ => c₁ | 3, _ => 0

private def schwarzschildEFSCov : Fin 4 → E4 → ℝ | 3, y => y 1 * Real.sin (y 2) | _, _ => 0

private def schwarzschildEFAlphaCov (M c₁ c₂ : ℝ) : Fin 4 → E4 → ℝ
  | 0, y => c₁ * (y 1 - 2 * M) / schwarzschildEFDenom M c₁ c₂ y | 2, y => y 1 | _, _ => 0

private theorem schwarzschildEFL_cov (M c₁ c₂ : ℝ)
    {y : E4} (hy : y ∈ schwarzschildEFDomain M c₁ c₂) (k : Fin 4) :
    (∑ m : Fin 4, schwarzschildEFMatrix M y k m * schwarzschildEFLVec M c₁ c₂ m y) =
      schwarzschildEFLCov M c₁ c₂ k y := by
  have hr : 0 < y 1 := hy.2.1; have hrm : -y 1 + 2 * M ≠ 0 := by linarith [hy.1]
  have hrs : Real.sqrt (y 1) ≠ 0 := Real.sqrt_ne_zero'.mpr hr
  revert k; refine forall_fin4 ?_ (by simp [Fin.sum_univ_four, schwarzschildEFMatrix,
    schwarzschildEFLVec, schwarzschildEFLCov]) ?_ (by simp [Fin.sum_univ_four,
      schwarzschildEFMatrix, schwarzschildEFLVec, schwarzschildEFLCov])
  · simp only [Fin.sum_univ_four, schwarzschildEFMatrix, schwarzschildEFLVec, schwarzschildEFLCov,
      schwarzschildEFDenom, rpow_three_halves hr.le]; field_simp [hr.ne', hrm, hrs]
    linear_combination (Real.sqrt (schwarzschildEFDiscr M c₁ c₂ y)) * Real.sq_sqrt hr.le
  · simp only [Fin.sum_univ_four, schwarzschildEFMatrix, schwarzschildEFLVec, schwarzschildEFLCov]
    field_simp [hr.ne']; ring

private theorem schwarzschildEFS_cov (M c₁ c₂ : ℝ)
    {y : E4} (hy : y ∈ schwarzschildEFDomain M c₁ c₂) (k : Fin 4) :
    (∑ m : Fin 4, schwarzschildEFMatrix M y k m * schwarzschildEFSVec m y) =
      schwarzschildEFSCov k y := by
  have hr := hy.2.1.ne'; have hs := (Real.sin_pos_of_mem_Ioo hy.2.2.1).ne'
  revert k; refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp [Fin.sum_univ_four, schwarzschildEFMatrix, schwarzschildEFSVec, schwarzschildEFSCov]
  field_simp [hr, hs]

private theorem schwarzschildEFAlpha_cov (M c₁ c₂ : ℝ)
    {y : E4} (hy : y ∈ schwarzschildEFDomain M c₁ c₂) (k : Fin 4) :
    (∑ m : Fin 4, schwarzschildEFMatrix M y k m * schwarzschildEFAlphaVec M c₁ c₂ m y) =
      schwarzschildEFAlphaCov M c₁ c₂ k y := by
  have hr := hy.2.1.ne'
  revert k; refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp [Fin.sum_univ_four, schwarzschildEFMatrix, schwarzschildEFAlphaVec,
      schwarzschildEFAlphaCov]
  field_simp [hr]

private theorem schwarzschildEFL_null_sum (M c₁ c₂ : ℝ)
    {y : E4} (hy : y ∈ schwarzschildEFDomain M c₁ c₂) :
    (∑ k : Fin 4, schwarzschildEFLVec M c₁ c₂ k y * schwarzschildEFLCov M c₁ c₂ k y) = 0 := by
  have hr : 0 < y 1 := hy.2.1; have hrm : -y 1 + 2 * M ≠ 0 := by linarith [hy.1]
  simp only [Fin.sum_univ_four, schwarzschildEFLVec, schwarzschildEFLCov, schwarzschildEFDenom,
    rpow_three_halves hr.le]
  field_simp [hr.ne', hrm, Real.sqrt_ne_zero'.mpr hr]; ring_nf
  rw [Real.sq_sqrt hr.le, Real.sq_sqrt hy.2.2.2.1.le, schwarzschildEFDiscr]; ring

/-- Orthonormality and null-orthogonality of $(l, s, \alpha)$ in Schwarzschild
Eddington--Finkelstein spacetime. -/
theorem schwarzschildEF_orthonormal (M c₁ c₂ : ℝ) (x : schwarzschildEFDomain M c₁ c₂) :
    let g := schwarzschildEFMetric M c₁ c₂; let l := schwarzschildEFL M c₁ c₂
    let s := schwarzschildEFS M c₁ c₂; let α := schwarzschildEFAlpha M c₁ c₂
    g x (l x) (l x) = 0 ∧ g x (s x) (s x) = 1 ∧ g x (α x) (α x) = 1 ∧
      g x (l x) (s x) = 0 ∧ g x (l x) (α x) = 0 ∧ g x (s x) (α x) = 0 := by
  have hr : 0 < x.1 1 := x.2.2.1; have hrm : -x.1 1 + 2 * M ≠ 0 := by linarith [x.2.1]
  have hs_pos : 0 < Real.sin (x.1 2) := Real.sin_pos_of_mem_Ioo x.2.2.2.1
  have hden : schwarzschildEFDenom M c₁ c₂ x.1 ≠ 0 := x.2.2.2.2.2.ne'
  refine ⟨(g_coord_pairing _ _ _ _ _ (fun _ ↦ schwarzschildEFL_cov M c₁ c₂) x).trans
    (schwarzschildEFL_null_sum M c₁ c₂ x.2), ?_, ?_, ?_, ?_, ?_⟩
  · rw [schwarzschildEFMetric, schwarzschildEFS,
      g_coord_pairing _ _ _ _ _ (fun _ ↦ schwarzschildEFS_cov M c₁ c₂) x]
    simp only [Fin.sum_univ_four, schwarzschildEFSVec, schwarzschildEFSCov]
    field_simp [hr.ne', hs_pos.ne']; ring
  · rw [schwarzschildEFMetric, schwarzschildEFAlpha,
      g_coord_pairing _ _ _ _ _ (fun _ ↦ schwarzschildEFAlpha_cov M c₁ c₂) x]
    simp only [Fin.sum_univ_four, schwarzschildEFAlphaVec, schwarzschildEFAlphaCov]
    field_simp [hr.ne']; ring
  · rw [schwarzschildEFMetric, schwarzschildEFL, schwarzschildEFS,
      g_coord_pairing _ _ _ _ _ (fun _ ↦ schwarzschildEFS_cov M c₁ c₂) x]
    simp [Fin.sum_univ_four, schwarzschildEFLVec, schwarzschildEFSCov]
  · rw [schwarzschildEFMetric, schwarzschildEFL, schwarzschildEFAlpha,
      g_coord_pairing _ _ _ _ _ (fun _ ↦ schwarzschildEFAlpha_cov M c₁ c₂) x]
    simp only [Fin.sum_univ_four, schwarzschildEFLVec, schwarzschildEFAlphaCov,
      rpow_three_halves hr.le]; field_simp [hr.ne', hrm, hden]; ring
  · rw [schwarzschildEFMetric, schwarzschildEFS, schwarzschildEFAlpha,
      g_coord_pairing _ _ _ _ _ (fun _ ↦ schwarzschildEFAlpha_cov M c₁ c₂) x]
    simp [Fin.sum_univ_four, schwarzschildEFSVec, schwarzschildEFAlphaCov]

/-- The vector field `schwarzschildEFL` is an affinely parameterized null geodesic congruence. -/
theorem isNullGeodesicField_schwarzschildEFL (M c₁ c₂ : ℝ) :
    IsNullGeodesicField (schwarzschildEFMetric M c₁ c₂) (schwarzschildEFL M c₁ c₂) := by
  rw [isNullGeodesicField_iff]; intro x
  refine ⟨(schwarzschildEF_orthonormal M c₁ c₂ x).1, fun h0 ↦ ?_, ?_⟩
  · have hcomp : tangentCoordEquiv _ x (schwarzschildEFL M c₁ c₂ x) 0 = 0 := by
      rw [h0, map_zero]; rfl
    rw [schwarzschildEFL, mkCoordVecField_apply] at hcomp
    exact div_ne_zero x.2.2.2.2.2.ne' (mul_ne_zero x.2.2.1.ne' (by linarith [x.2.1])) hcomp
  · have hc_f1 : ContDiffOn ℝ ∞ (schwarzschildEFLCov M c₁ c₂ 1) (schwarzschildEFDomain M c₁ c₂) :=
      (contDiffOn_schwarzschildEFDenom M c₁ c₂).div
        ((cd_coord 1).mul ((cd_coord 1).neg.add contDiffOn_const))
        fun _ hy ↦ mul_ne_zero hy.2.1.ne' (by linarith [hy.1])
    obtain ⟨df1, hdf1, -⟩ := hd_line hc_f1 x 1
    refine lc_self_zero_of_orthCurl _ _ _ _
      (fun _ ↦ schwarzschildEFL_cov M c₁ c₂) (fun _ ↦ schwarzschildEFL_null_sum M c₁ c₂) x
      (dlc := fun k p ↦ if k = 1 ∧ p = 1 then df1 else 0) (fun k p ↦ ?_)
      (by refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp)
    revert k; refine forall_fin4 (by simpa [schwarzschildEFLCov] using hasDerivAt_const 0 c₂) ?_
      (by simpa [schwarzschildEFLCov] using hasDerivAt_const 0 c₁)
      (by simpa [schwarzschildEFLCov] using hasDerivAt_const 0 (0 : ℝ))
    revert p; refine forall_fin4 ?_ (by simpa using hdf1) ?_ ?_ <;>
      exact (hd_indep fun t ↦ by
        simp [schwarzschildEFLCov, schwarzschildEFDenom, schwarzschildEFDiscr]).congr_deriv
        (by simp)

private def schwarzschildEFDs (y : E4) : Fin 4 → Fin 4 → ℝ
  | 3, 1 => -1 / (y 1 ^ 2 * Real.sin (y 2))
  | 3, 2 => -Real.cos (y 2) / (y 1 * Real.sin (y 2) ^ 2) | _, _ => 0

private theorem schwarzschildEF_ds {M c₁ c₂ : ℝ} (x : schwarzschildEFDomain M c₁ c₂) :
    ∀ j i, HasDerivAt
      (fun t : ℝ ↦ schwarzschildEFSVec j (x.1 + t • EuclideanSpace.single i (1 : ℝ)))
      (schwarzschildEFDs x.1 j i) 0 := by
  have hr := x.2.2.1.ne'; have hs := (Real.sin_pos_of_mem_Ioo x.2.2.2.1).ne'
  refine forall_fin4
    (fun _ ↦ by simpa [schwarzschildEFSVec, schwarzschildEFDs] using hasDerivAt_const 0 (0 : ℝ))
    (fun _ ↦ by simpa [schwarzschildEFSVec, schwarzschildEFDs] using hasDerivAt_const 0 (0 : ℝ))
    (fun _ ↦ by simpa [schwarzschildEFSVec, schwarzschildEFDs] using hasDerivAt_const 0 (0 : ℝ))
    (forall_fin4 (hd_indep fun t ↦ by simp [schwarzschildEFSVec]) ?_ ?_
      (hd_indep fun t ↦ by simp [schwarzschildEFSVec]))
  · exact hd_coord 1 (-1 / (x.1 1 ^ 2 * Real.sin (x.1 2)))
      (φ := fun q ↦ 1 / (q * Real.sin (x.1 2))) (fun t ↦ by simp [schwarzschildEFSVec, mul_comm])
      (((hasDerivAt_const _ (1 : ℝ)).div ((hasDerivAt_id (x.1 1)).mul_const _)
        (mul_ne_zero hr hs)).congr_deriv (by dsimp only [id]; field_simp [hr, hs]; ring))
  · exact hd_coord 2 (-Real.cos (x.1 2) / (x.1 1 * Real.sin (x.1 2) ^ 2))
      (φ := fun q ↦ 1 / (x.1 1 * Real.sin q)) (fun t ↦ by simp [schwarzschildEFSVec, mul_comm])
      (((hasDerivAt_const _ (1 : ℝ)).div ((Real.hasDerivAt_sin (x.1 2)).const_mul (x.1 1))
        (mul_ne_zero hr hs)).congr_deriv (by field_simp [hr, hs]; ring))

private def schwarzschildEFDa (d11 : ℝ) (y : E4) : Fin 4 → Fin 4 → ℝ
  | 2, 1 => -1 / y 1 ^ 2 | 1, 1 => d11 | _, _ => 0

private theorem schwarzschildEF_da {M c₁ c₂ : ℝ} (x : schwarzschildEFDomain M c₁ c₂) :
    ∃ d11, ∀ j i, HasDerivAt
      (fun t : ℝ ↦ schwarzschildEFAlphaVec M c₁ c₂ j (x.1 + t • EuclideanSpace.single i (1 : ℝ)))
      (schwarzschildEFDa d11 x.1 j i) 0 := by
  have hr := x.2.2.1.ne'
  obtain ⟨d11, hd11, -⟩ := hd_line (schwarzschildEFAlphaVec_contDiffOn M c₁ c₂ 1) x 1
  refine ⟨d11, forall_fin4 (fun _ ↦ by
      simpa [schwarzschildEFAlphaVec, schwarzschildEFDa] using hasDerivAt_const 0 (0 : ℝ)) ?_ ?_
    (fun _ ↦ by
      simpa [schwarzschildEFAlphaVec, schwarzschildEFDa] using hasDerivAt_const 0 (0 : ℝ))⟩
  · exact forall_fin4 (hd_indep fun t ↦ by
      simp [schwarzschildEFAlphaVec, schwarzschildEFDenom, schwarzschildEFDiscr]) hd11
      (hd_indep fun t ↦ by
        simp [schwarzschildEFAlphaVec, schwarzschildEFDenom, schwarzschildEFDiscr])
      (hd_indep fun t ↦ by
        simp [schwarzschildEFAlphaVec, schwarzschildEFDenom, schwarzschildEFDiscr])
  · exact forall_fin4 (hd_indep fun t ↦ by simp [schwarzschildEFAlphaVec])
      (hd_coord 1 (-1 / x.1 1 ^ 2) (φ := fun q ↦ 1 / q) (fun t ↦ by simp [schwarzschildEFAlphaVec])
        (((hasDerivAt_const _ (1 : ℝ)).div (hasDerivAt_id (x.1 1)) hr).congr_deriv
          (by dsimp only [id]; field_simp [hr]; ring)))
      (hd_indep fun t ↦ by simp [schwarzschildEFAlphaVec])
      (hd_indep fun t ↦ by simp [schwarzschildEFAlphaVec])

private theorem schwarzschildEF_bracket_offdiag_zero (M c₁ c₂ : ℝ)
    (x : schwarzschildEFDomain M c₁ c₂) :
    schwarzschildEFMetric M c₁ c₂ x
      (mlieBracket 𝓘(ℝ, E4) (schwarzschildEFL M c₁ c₂) (schwarzschildEFS M c₁ c₂) x)
      (schwarzschildEFAlpha M c₁ c₂ x) = 0 ∧
    schwarzschildEFMetric M c₁ c₂ x
      (mlieBracket 𝓘(ℝ, E4) (schwarzschildEFL M c₁ c₂) (schwarzschildEFAlpha M c₁ c₂) x)
      (schwarzschildEFS M c₁ c₂ x) = 0 := by
  choose dl hdl _ using fun j i ↦ hd_line (schwarzschildEFLVec_contDiffOn M c₁ c₂ j) x i
  obtain ⟨d11, hda⟩ := schwarzschildEF_da x
  have hdl3 : ∀ i, dl 3 i = 0 := fun i ↦
    (hdl 3 i).unique (by simpa [schwarzschildEFLVec] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hdl_3 : ∀ j : Fin 4, dl j 3 = 0 := fun j ↦ (hdl j 3).unique <| hd_indep fun t ↦ by
    fin_cases j <;> simp [schwarzschildEFLVec, schwarzschildEFDenom, schwarzschildEFDiscr]
  refine ⟨?_, ?_⟩
  · rw [schwarzschildEFMetric, schwarzschildEFL, schwarzschildEFS, schwarzschildEFAlpha,
      g_br_coord_pairing _ _ _ _ _ _ (fun _ ↦ schwarzschildEFAlpha_cov M c₁ c₂)
        x hdl (schwarzschildEF_ds x)]
    simp [Fin.sum_univ_four, schwarzschildEFLVec, schwarzschildEFSVec, schwarzschildEFAlphaCov,
      schwarzschildEFDs, hdl_3]
  · rw [schwarzschildEFMetric, schwarzschildEFL, schwarzschildEFAlpha, schwarzschildEFS,
      g_br_coord_pairing _ _ _ _ _ _ (fun _ ↦ schwarzschildEFS_cov M c₁ c₂) x hdl hda]
    simp [Fin.sum_univ_four, schwarzschildEFLVec, schwarzschildEFAlphaVec, schwarzschildEFSCov,
      schwarzschildEFDa, hdl3]

/-- Vanishing of $g(\nabla_s l, \alpha) + g(\nabla_\alpha l, s) = 0$ in Schwarzschild
Eddington--Finkelstein spacetime. -/
theorem schwarzschildEF_cross_eq_zero (M c₁ c₂ : ℝ) (x : schwarzschildEFDomain M c₁ c₂) :
    schwarzschildEFMetric M c₁ c₂ x
        ((schwarzschildEFMetric M c₁ c₂).leviCivitaConnection (schwarzschildEFL M c₁ c₂) x
          (schwarzschildEFS M c₁ c₂ x)) (schwarzschildEFAlpha M c₁ c₂ x) +
      schwarzschildEFMetric M c₁ c₂ x
        ((schwarzschildEFMetric M c₁ c₂).leviCivitaConnection (schwarzschildEFL M c₁ c₂) x
          (schwarzschildEFAlpha M c₁ c₂ x)) (schwarzschildEFS M c₁ c₂ x) = 0 := by
  rw [g_lc_cross_neg_br (schwarzschildEFMetric M c₁ c₂) (schwarzschildEFL M c₁ c₂)
    (schwarzschildEFS M c₁ c₂) (schwarzschildEFAlpha M c₁ c₂)
    (fun y ↦ (schwarzschildEF_orthonormal M c₁ c₂ y).2.2.2.2.2) x]
  obtain ⟨h1, h2⟩ := schwarzschildEF_bracket_offdiag_zero M c₁ c₂ x; linarith

/-- First $\Theta = \pi / 4$ rotated screen vector field $\hat s = (s + \alpha) / \sqrt{2}$. -/
def schwarzschildEFRotatedS (M c₁ c₂ : ℝ) : CoordVF(schwarzschildEFDomain M c₁ c₂) :=
  rotatedS (schwarzschildEFS M c₁ c₂) (schwarzschildEFAlpha M c₁ c₂)
    (fun _ ↦ Real.pi / 4) contMDiff_const

/-- Second $\Theta = \pi / 4$ rotated screen vector field
$\hat\alpha = (-s + \alpha) / \sqrt{2}$. -/
def schwarzschildEFRotatedAlpha (M c₁ c₂ : ℝ) : CoordVF(schwarzschildEFDomain M c₁ c₂) :=
  rotatedAlpha (schwarzschildEFS M c₁ c₂) (schwarzschildEFAlpha M c₁ c₂)
    (fun _ ↦ Real.pi / 4) contMDiff_const

/-- The $\Theta = \pi / 4$ rotated screen fields $(\hat s, \hat\alpha)$ are unit, mutually
orthogonal, orthogonal to $l$, and satisfy equipartition of null mean curvature. -/
theorem schwarzschildEF_rotated_equipartition (M c₁ c₂ : ℝ) (x : schwarzschildEFDomain M c₁ c₂) :
    let g := schwarzschildEFMetric M c₁ c₂; let l := schwarzschildEFL M c₁ c₂
    let sh := schwarzschildEFRotatedS M c₁ c₂; let ah := schwarzschildEFRotatedAlpha M c₁ c₂
    g x (sh x) (sh x) = 1 ∧ g x (ah x) (ah x) = 1 ∧ g x (sh x) (ah x) = 0 ∧
      g x (l x) (sh x) = 0 ∧ g x (l x) (ah x) = 0 ∧
      g x (g.leviCivitaConnection l x (sh x)) (sh x) -
        g x (g.leviCivitaConnection l x (ah x)) (ah x) = 0 := by
  obtain ⟨_, hss, hαα, hls, hlα, hsα⟩ := schwarzschildEF_orthonormal M c₁ c₂ x
  have hαs := ((schwarzschildEFMetric M c₁ c₂).apply_comm x _ _).trans hsα
  have hcs := Real.cos_sq_add_sin_sq (Real.pi / 4)
  have hcross := schwarzschildEF_cross_eq_zero M c₁ c₂ x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [schwarzschildEFRotatedS, rotatedS_apply]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hss, hαα, hsα, hαs]
    linear_combination hcs
  · rw [schwarzschildEFRotatedAlpha, rotatedAlpha_apply]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hss, hαα, hsα, hαs]
    linear_combination hcs
  · rw [schwarzschildEFRotatedS, schwarzschildEFRotatedAlpha, rotatedS_apply, rotatedAlpha_apply]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hss, hαα, hsα, hαs]; ring
  · rw [schwarzschildEFRotatedS, rotatedS_apply]; simp [hls, hlα]
  · rw [schwarzschildEFRotatedAlpha, rotatedAlpha_apply]; simp [hls, hlα]
  · rw [schwarzschildEFRotatedS, schwarzschildEFRotatedAlpha, rotatedS_apply, rotatedAlpha_apply,
      rotated_cov_diag_diff_eq, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; linear_combination hcross

private theorem schwarzschildEF_bracket_s_diag (M c₁ c₂ : ℝ) (x : schwarzschildEFDomain M c₁ c₂) :
    schwarzschildEFMetric M c₁ c₂ x
      (mlieBracket 𝓘(ℝ, E4) (schwarzschildEFL M c₁ c₂) (schwarzschildEFS M c₁ c₂) x)
      (schwarzschildEFS M c₁ c₂ x) =
      -(schwarzschildEFLVec M c₁ c₂ 1 x.1 / x.1 1) -
        (c₁ / x.1 1 ^ 2) * (Real.cos (x.1 2) / Real.sin (x.1 2)) := by
  have hr : 0 < x.1 1 := x.2.2.1
  have hs_pos : 0 < Real.sin (x.1 2) := Real.sin_pos_of_mem_Ioo x.2.2.2.1
  choose dl hdl _ using fun j i ↦ hd_line (schwarzschildEFLVec_contDiffOn M c₁ c₂ j) x i
  have hdl3 : dl 3 3 = 0 := (hdl 3 3).unique <|
    by simpa [schwarzschildEFLVec] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  rw [schwarzschildEFMetric, schwarzschildEFL, schwarzschildEFS,
    g_br_coord_pairing _ _ _ _ _ _ (fun _ ↦ schwarzschildEFS_cov M c₁ c₂)
      x hdl (schwarzschildEF_ds x)]
  simp only [Fin.sum_univ_four, schwarzschildEFLVec, schwarzschildEFSVec, schwarzschildEFSCov,
    schwarzschildEFDs, hdl3]; field_simp [hr.ne', hs_pos.ne']; ring

private theorem schwarzschildEF_exists_bracket_diff_ne {M c₁ c₂ : ℝ} (hM : 0 < M) (hc₂ : 0 < c₂)
    (hc₁ : c₁ ≠ 0) :
    ∃ x : schwarzschildEFDomain M c₁ c₂,
      (x.1 = mkCoordPt 0 (max (3 * M) (|c₁| / c₂ + 1)) (Real.pi / 2) 0 ∨
        x.1 = mkCoordPt 0 (max (3 * M) (|c₁| / c₂ + 1)) (Real.pi / 4) 0) ∧
      schwarzschildEFMetric M c₁ c₂ x
        (mlieBracket 𝓘(ℝ, E4) (schwarzschildEFL M c₁ c₂) (schwarzschildEFS M c₁ c₂) x)
        (schwarzschildEFS M c₁ c₂ x) -
      schwarzschildEFMetric M c₁ c₂ x
        (mlieBracket 𝓘(ℝ, E4) (schwarzschildEFL M c₁ c₂) (schwarzschildEFAlpha M c₁ c₂) x)
        (schwarzschildEFAlpha M c₁ c₂ x) ≠ 0 := by
  set r : ℝ := max (3 * M) (|c₁| / c₂ + 1); have hr_pos : 0 < r := by positivity
  let xA : schwarzschildEFDomain M c₁ c₂ := ⟨mkCoordPt 0 r (Real.pi / 2) 0,
    mem_schwarzschildEFDomain_ray hM hc₂ ⟨half_pos Real.pi_pos, div_lt_self Real.pi_pos one_lt_two⟩⟩
  let xB : schwarzschildEFDomain M c₁ c₂ := ⟨mkCoordPt 0 r (Real.pi / 4) 0,
    mem_schwarzschildEFDomain_ray hM hc₂
      ⟨div_pos Real.pi_pos (by norm_num), div_lt_self Real.pi_pos (by norm_num)⟩⟩
  by_cases hA : schwarzschildEFMetric M c₁ c₂ xA
      (mlieBracket 𝓘(ℝ, E4) (schwarzschildEFL M c₁ c₂) (schwarzschildEFS M c₁ c₂) xA)
      (schwarzschildEFS M c₁ c₂ xA) -
    schwarzschildEFMetric M c₁ c₂ xA
      (mlieBracket 𝓘(ℝ, E4) (schwarzschildEFL M c₁ c₂) (schwarzschildEFAlpha M c₁ c₂) xA)
      (schwarzschildEFAlpha M c₁ c₂ xA) ≠ 0
  · exact ⟨xA, Or.inl rfl, hA⟩
  · push Not at hA; refine ⟨xB, Or.inr rfl, fun hB ↦ ?_⟩
    choose dlA hdlA _ using fun j i ↦ hd_line (schwarzschildEFLVec_contDiffOn M c₁ c₂ j) xA i
    choose daA hdaA _ using fun j i ↦ hd_line (schwarzschildEFAlphaVec_contDiffOn M c₁ c₂ j) xA i
    choose dlB hdlB _ using fun j i ↦ hd_line (schwarzschildEFLVec_contDiffOn M c₁ c₂ j) xB i
    choose daB hdaB _ using fun j i ↦ hd_line (schwarzschildEFAlphaVec_contDiffOn M c₁ c₂ j) xB i
    have h1x : ∀ (p : Fin 4) (t : ℝ),
        (xA.1 + t • EuclideanSpace.single p (1 : ℝ)) 1 =
          (xB.1 + t • EuclideanSpace.single p (1 : ℝ)) 1 := fun p t ↦ by
      simp [xA, xB, PiLp.add_apply, PiLp.smul_apply]
    have hl_eq : ∀ (j p : Fin 4) (t : ℝ),
        schwarzschildEFLVec M c₁ c₂ j (xA.1 + t • EuclideanSpace.single p (1 : ℝ)) =
        schwarzschildEFLVec M c₁ c₂ j (xB.1 + t • EuclideanSpace.single p (1 : ℝ)) := by
      intro j p t; fin_cases j <;>
        simp only [schwarzschildEFLVec, schwarzschildEFDenom, schwarzschildEFDiscr] <;>
        rw [h1x p t]
    have ha_eq : ∀ (j p : Fin 4) (t : ℝ),
        schwarzschildEFAlphaVec M c₁ c₂ j (xA.1 + t • EuclideanSpace.single p (1 : ℝ)) =
        schwarzschildEFAlphaVec M c₁ c₂ j (xB.1 + t • EuclideanSpace.single p (1 : ℝ)) := by
      intro j p t; fin_cases j
      · rfl
      · change c₁ * ((xA.1 + t • EuclideanSpace.single p (1 : ℝ)) 1 - 2 * M) /
            schwarzschildEFDenom M c₁ c₂ (xA.1 + t • EuclideanSpace.single p (1 : ℝ)) =
          c₁ * ((xB.1 + t • EuclideanSpace.single p (1 : ℝ)) 1 - 2 * M) /
            schwarzschildEFDenom M c₁ c₂ (xB.1 + t • EuclideanSpace.single p (1 : ℝ))
        simp only [schwarzschildEFDenom, schwarzschildEFDiscr, h1x p t]
      · change 1 / (xA.1 + t • EuclideanSpace.single p (1 : ℝ)) 1 =
          1 / (xB.1 + t • EuclideanSpace.single p (1 : ℝ)) 1
        rw [h1x p t]
      · rfl
    have hdl_eq : dlA = dlB := funext₂ fun j i ↦
      (hdlA j i).unique ((hdlB j i).congr_of_eventuallyEq (Filter.Eventually.of_forall (hl_eq j i)))
    have hda_eq : daA = daB := funext₂ fun j i ↦
      (hdaA j i).unique ((hdaB j i).congr_of_eventuallyEq (Filter.Eventually.of_forall (ha_eq j i)))
    have hdiag_a : schwarzschildEFMetric M c₁ c₂ xA
        (mlieBracket 𝓘(ℝ, E4) (schwarzschildEFL M c₁ c₂) (schwarzschildEFAlpha M c₁ c₂) xA)
        (schwarzschildEFAlpha M c₁ c₂ xA) =
      schwarzschildEFMetric M c₁ c₂ xB
        (mlieBracket 𝓘(ℝ, E4) (schwarzschildEFL M c₁ c₂) (schwarzschildEFAlpha M c₁ c₂) xB)
        (schwarzschildEFAlpha M c₁ c₂ xB) := by
      simp only [schwarzschildEFMetric, schwarzschildEFL, schwarzschildEFAlpha,
        g_br_coord_pairing _ _ _ _ _ _ (fun _ ↦ schwarzschildEFAlpha_cov M c₁ c₂) xA hdlA hdaA,
        g_br_coord_pairing _ _ _ _ _ _ (fun _ ↦ schwarzschildEFAlpha_cov M c₁ c₂) xB hdlB hdaB,
        hdl_eq, hda_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : ∀ j, schwarzschildEFLVec M c₁ c₂ j xA.1 = schwarzschildEFLVec M c₁ c₂ j xB.1 :=
        fun j ↦ by simpa using hl_eq j 0 0
      have h2 : ∀ j, schwarzschildEFAlphaVec M c₁ c₂ j xA.1 =
          schwarzschildEFAlphaVec M c₁ c₂ j xB.1 := fun j ↦ by simpa using ha_eq j 0 0
      have h3 : schwarzschildEFAlphaCov M c₁ c₂ k xA.1 =
          schwarzschildEFAlphaCov M c₁ c₂ k xB.1 := by
        fin_cases k <;>
          simp [xA, xB, schwarzschildEFAlphaCov, schwarzschildEFDenom, schwarzschildEFDiscr]
      simp only [h1, h2, h3]
    have hs_diff : schwarzschildEFMetric M c₁ c₂ xA
        (mlieBracket 𝓘(ℝ, E4) (schwarzschildEFL M c₁ c₂) (schwarzschildEFS M c₁ c₂) xA)
        (schwarzschildEFS M c₁ c₂ xA) -
      schwarzschildEFMetric M c₁ c₂ xB
        (mlieBracket 𝓘(ℝ, E4) (schwarzschildEFL M c₁ c₂) (schwarzschildEFS M c₁ c₂) xB)
        (schwarzschildEFS M c₁ c₂ xB) = c₁ / r ^ 2 := by
      rw [schwarzschildEF_bracket_s_diag M c₁ c₂ xA, schwarzschildEF_bracket_s_diag M c₁ c₂ xB]
      simp only [xA, xB, mkCoordPt_one, mkCoordPt_two, schwarzschildEFLVec, schwarzschildEFDiscr,
        Real.cos_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four]
      field_simp [Real.sqrt_ne_zero'.mpr (show (0 : ℝ) < 2 by norm_num)]; ring
    exact hc₁ ((div_eq_zero_iff.mp (show c₁ / r ^ 2 = 0 by linarith)).resolve_right
      (pow_ne_zero 2 hr_pos.ne'))

/-- Prior to rotation, $(s, \alpha)$ fails equipartition of null mean curvature when $c_1 \neq 0$
(for instance at $M = 1, c_1 = 1, c_2 = 1$). -/
theorem schwarzschildEF_not_equipartition_before_rotation :
    ∃ x₀ : schwarzschildEFDomain 1 1 1,
      (x₀.1 = mkCoordPt 0 3 (Real.pi / 2) 0 ∨ x₀.1 = mkCoordPt 0 3 (Real.pi / 4) 0) ∧
      schwarzschildEFMetric 1 1 1 x₀
        ((schwarzschildEFMetric 1 1 1).leviCivitaConnection (schwarzschildEFL 1 1 1) x₀
          (schwarzschildEFS 1 1 1 x₀)) (schwarzschildEFS 1 1 1 x₀) -
      schwarzschildEFMetric 1 1 1 x₀
        ((schwarzschildEFMetric 1 1 1).leviCivitaConnection (schwarzschildEFL 1 1 1) x₀
          (schwarzschildEFAlpha 1 1 1 x₀)) (schwarzschildEFAlpha 1 1 1 x₀) ≠ 0 := by
  obtain ⟨x, hx, hne⟩ :=
    schwarzschildEF_exists_bracket_diff_ne (M := 1) (c₁ := 1) (c₂ := 1) one_pos one_pos one_ne_zero
  norm_num at hx; refine ⟨x, hx, fun h0 ↦ hne ?_⟩
  rw [g_lc_diag_neg_br (schwarzschildEFMetric 1 1 1) (schwarzschildEFL 1 1 1)
    (schwarzschildEFS 1 1 1) (fun z ↦ (schwarzschildEF_orthonormal 1 1 1 z).2.1) x,
    g_lc_diag_neg_br (schwarzschildEFMetric 1 1 1) (schwarzschildEFL 1 1 1)
    (schwarzschildEFAlpha 1 1 1) (fun z ↦ (schwarzschildEF_orthonormal 1 1 1 z).2.2.1) x] at h0
  linarith

/-- When $c_1 = 0$, the rotated screen fields $\hat s, \hat\alpha$ form involutive pairs with
$l$: $[l, \hat s] = (c_2 / r)\,\hat s$ and $[l, \hat\alpha] = (c_2 / r)\,\hat\alpha$. -/
theorem schwarzschildEF_involutive_c1_zero (M c₂ : ℝ) (x : schwarzschildEFDomain M 0 c₂) :
    let l := schwarzschildEFL M 0 c₂
    let sh := schwarzschildEFRotatedS M 0 c₂; let ah := schwarzschildEFRotatedAlpha M 0 c₂
    mlieBracket 𝓘(ℝ, E4) l sh x = (c₂ / x.1 1) • sh x ∧
      mlieBracket 𝓘(ℝ, E4) l ah x = (c₂ / x.1 1) • ah x := by
  have hr : 0 < x.1 1 := x.2.2.1
  have hs_pos : 0 < Real.sin (x.1 2) := Real.sin_pos_of_mem_Ioo x.2.2.2.1
  have hc₂ : 0 < c₂ := by
    by_contra hle; push Not at hle
    have hsq : Real.sqrt (schwarzschildEFDiscr M 0 c₂ x.1) = (-c₂) * x.1 1 * Real.sqrt (x.1 1) := by
      dsimp only [schwarzschildEFDiscr]
      rw [show c₂ ^ 2 * x.1 1 ^ 3 + 2 * M * 0 ^ 2 - 0 ^ 2 * x.1 1 =
        ((-c₂) * x.1 1) ^ 2 * x.1 1 by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (mul_nonneg (neg_nonneg.mpr hle) hr.le)]
    have hden := x.2.2.2.2.2; dsimp only [schwarzschildEFDenom] at hden; rw [hsq] at hden
    linarith [show c₂ * x.1 1 ^ 2 + Real.sqrt (x.1 1) * (-c₂ * x.1 1 * Real.sqrt (x.1 1)) = 0 by
      linear_combination (-c₂ * x.1 1) * Real.sq_sqrt hr.le]
  have hl1 : schwarzschildEFLVec M 0 c₂ 1 x.1 = -c₂ := by
    rw [schwarzschildEFLVec, schwarzschildEFDiscr, rpow_three_halves hr.le,
      show c₂ ^ 2 * x.1 1 ^ 3 + 2 * M * 0 ^ 2 - 0 ^ 2 * x.1 1 = (c₂ * x.1 1) ^ 2 * x.1 1 by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hc₂.le hr.le)]
    field_simp [hr.ne', Real.sqrt_ne_zero'.mpr hr]
  choose dl hdl _ using fun j i ↦ hd_line (schwarzschildEFLVec_contDiffOn M 0 c₂ j) x i
  have hdl_23 : ∀ j, dl j 2 = 0 ∧ dl j 3 = 0 := fun j ↦ ⟨(hdl j 2).unique <| hd_indep fun t ↦ by
    fin_cases j <;> simp [schwarzschildEFLVec, schwarzschildEFDenom, schwarzschildEFDiscr],
    (hdl j 3).unique <| hd_indep fun t ↦ by
      fin_cases j <;> simp [schwarzschildEFLVec, schwarzschildEFDenom, schwarzschildEFDiscr]⟩
  have hl2 : schwarzschildEFLVec M 0 c₂ 2 x.1 = 0 := by simp [schwarzschildEFLVec]
  obtain ⟨d11, hda⟩ := schwarzschildEF_da x
  have hd11 : d11 = 0 := (hda 1 1).unique
    (by simpa [schwarzschildEFAlphaVec] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hbr_ls : mlieBracket 𝓘(ℝ, E4) (schwarzschildEFL M 0 c₂) (schwarzschildEFS M 0 c₂) x =
      (c₂ / x.1 1) • schwarzschildEFS M 0 c₂ x := by
    apply (tangentCoordEquiv _ x).injective; ext j
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, schwarzschildEFL, schwarzschildEFS,
      br_coord_vecs _ _ x hdl (schwarzschildEF_ds x) j, mkCoordVecField_apply]
    fin_cases j
    · simp [Fin.sum_univ_four, (hdl_23 _).1, (hdl_23 _).2, schwarzschildEFSVec, schwarzschildEFDs]
    · simp [Fin.sum_univ_four, (hdl_23 _).1, (hdl_23 _).2, schwarzschildEFSVec, schwarzschildEFDs]
    · simp [Fin.sum_univ_four, (hdl_23 _).1, (hdl_23 _).2, schwarzschildEFSVec, schwarzschildEFDs]
    · simp only [Fin.sum_univ_four, (hdl_23 _).1, (hdl_23 _).2, sub_zero, mul_zero]
      rw [hl1, hl2]; simp [schwarzschildEFSVec, schwarzschildEFDs]
      field_simp [hr.ne', hs_pos.ne']
  have hbr_la : mlieBracket 𝓘(ℝ, E4) (schwarzschildEFL M 0 c₂) (schwarzschildEFAlpha M 0 c₂) x =
      (c₂ / x.1 1) • schwarzschildEFAlpha M 0 c₂ x := by
    apply (tangentCoordEquiv _ x).injective; ext j
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, schwarzschildEFL, schwarzschildEFAlpha,
      br_coord_vecs _ _ x hdl hda j, mkCoordVecField_apply]
    fin_cases j
    · simp [Fin.sum_univ_four, (hdl_23 _).1, (hdl_23 _).2, schwarzschildEFAlphaVec,
        schwarzschildEFDa]
    · simp [Fin.sum_univ_four, (hdl_23 _).1, (hdl_23 _).2, schwarzschildEFAlphaVec,
        schwarzschildEFDa, hd11]
    · simp only [Fin.sum_univ_four, (hdl_23 _).1, (hdl_23 _).2, sub_zero, mul_zero]
      rw [hl1]; simp [schwarzschildEFAlphaVec, schwarzschildEFDa]; field_simp [hr.ne']
    · simp [Fin.sum_univ_four, (hdl_23 _).1, (hdl_23 _).2, schwarzschildEFAlphaVec,
        schwarzschildEFDa]
  exact ⟨br_const_rot_eq (schwarzschildEFL M 0 c₂) (schwarzschildEFS M 0 c₂)
      (schwarzschildEFAlpha M 0 c₂) (schwarzschildEFRotatedS M 0 c₂) x
      (fun y ↦ by rw [schwarzschildEFRotatedS, rotatedS_apply]) hbr_ls hbr_la,
    br_const_rot_eq (schwarzschildEFL M 0 c₂) (schwarzschildEFS M 0 c₂)
      (schwarzschildEFAlpha M 0 c₂) (schwarzschildEFRotatedAlpha M 0 c₂) x
      (fun y ↦ by rw [schwarzschildEFRotatedAlpha, rotatedAlpha_apply]) hbr_ls hbr_la⟩

/-- When $c_1 \neq 0$, neither $(l, \hat s)$ nor $(l, \hat\alpha)$ is involutive. -/
theorem schwarzschildEF_not_involutive_c1_nonzero {M c₁ c₂ : ℝ} (hM : 0 < M) (hc₂ : 0 < c₂)
    (hc₁ : c₁ ≠ 0) :
    (∃ x : schwarzschildEFDomain M c₁ c₂,
      mlieBracket 𝓘(ℝ, E4) (schwarzschildEFL M c₁ c₂) (schwarzschildEFRotatedS M c₁ c₂) x ∉
        Submodule.span ℝ ({schwarzschildEFL M c₁ c₂ x, schwarzschildEFRotatedS M c₁ c₂ x} :
          Set (TangentSpace 𝓘(ℝ, E4) x))) ∧
    (∃ x : schwarzschildEFDomain M c₁ c₂,
      mlieBracket 𝓘(ℝ, E4) (schwarzschildEFL M c₁ c₂) (schwarzschildEFRotatedAlpha M c₁ c₂) x ∉
        Submodule.span ℝ ({schwarzschildEFL M c₁ c₂ x, schwarzschildEFRotatedAlpha M c₁ c₂ x} :
          Set (TangentSpace 𝓘(ℝ, E4) x))) := by
  obtain ⟨x, -, hx⟩ := schwarzschildEF_exists_bracket_diff_ne hM hc₂ hc₁
  have h_ort := schwarzschildEF_orthonormal M c₁ c₂ x
  have heq_x := schwarzschildEF_rotated_equipartition M c₁ c₂ x
  obtain ⟨h_ls_a, h_la_s⟩ := schwarzschildEF_bracket_offdiag_zero M c₁ c₂ x
  have hrot := g_br_rot_pairing (schwarzschildEFMetric M c₁ c₂) (schwarzschildEFL M c₁ c₂)
    (schwarzschildEFS M c₁ c₂) (schwarzschildEFAlpha M c₁ c₂) (fun _ ↦ Real.pi / 4)
    contMDiff_const x h_ort.2.1 h_ort.2.2.1 h_ort.2.2.2.2.2
  rw [mvfderiv_const, zero_apply, h_ls_a, h_la_s,
    Real.cos_pi_div_four, Real.sin_pi_div_four] at hrot
  have hhalf : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hnz1 : schwarzschildEFMetric M c₁ c₂ x
      (mlieBracket 𝓘(ℝ, E4) (schwarzschildEFL M c₁ c₂) (schwarzschildEFRotatedS M c₁ c₂) x)
      (schwarzschildEFRotatedAlpha M c₁ c₂ x) ≠ 0 := by
    rw [schwarzschildEFRotatedS, schwarzschildEFRotatedAlpha, hrot.1]
    simp only [mul_zero, add_zero, sub_zero, zero_add, hhalf]; intro h0; exact hx (by linarith)
  have hnz2 : schwarzschildEFMetric M c₁ c₂ x
      (mlieBracket 𝓘(ℝ, E4) (schwarzschildEFL M c₁ c₂) (schwarzschildEFRotatedAlpha M c₁ c₂) x)
      (schwarzschildEFRotatedS M c₁ c₂ x) ≠ 0 := by
    rw [schwarzschildEFRotatedS, schwarzschildEFRotatedAlpha, hrot.2]
    simp only [mul_zero, neg_zero, zero_add, sub_zero, add_zero, hhalf]
    intro h0; exact hx (by linarith)
  exact ⟨⟨x, not_mem_span_pair_ortho (schwarzschildEFMetric M c₁ c₂)
      heq_x.2.2.2.2.1 heq_x.2.2.1 hnz1⟩,
    ⟨x, not_mem_span_pair_ortho (schwarzschildEFMetric M c₁ c₂)
      heq_x.2.2.2.1 ((schwarzschildEFMetric M c₁ c₂).apply_comm x _ _ |>.trans heq_x.2.2.1) hnz2⟩⟩

/-- On the Schwarzschild Eddington--Finkelstein exterior ($0 < M$, $0 < c_2$), $(l, \hat s)$
and $(l, \hat\alpha)$ are both involutive everywhere if and only if $c_1 = 0$. -/
theorem schwarzschildEF_involutive_iff_c1_zero {M c₁ c₂ : ℝ} (hM : 0 < M) (hc₂ : 0 < c₂) :
    ((∀ x : schwarzschildEFDomain M c₁ c₂,
      mlieBracket 𝓘(ℝ, E4) (schwarzschildEFL M c₁ c₂) (schwarzschildEFRotatedS M c₁ c₂) x ∈
        Submodule.span ℝ ({schwarzschildEFL M c₁ c₂ x, schwarzschildEFRotatedS M c₁ c₂ x} :
          Set (TangentSpace 𝓘(ℝ, E4) x))) ∧
    (∀ x : schwarzschildEFDomain M c₁ c₂,
      mlieBracket 𝓘(ℝ, E4) (schwarzschildEFL M c₁ c₂) (schwarzschildEFRotatedAlpha M c₁ c₂) x ∈
        Submodule.span ℝ ({schwarzschildEFL M c₁ c₂ x, schwarzschildEFRotatedAlpha M c₁ c₂ x} :
          Set (TangentSpace 𝓘(ℝ, E4) x)))) ↔ c₁ = 0 := by
  refine ⟨fun ⟨hs, _⟩ ↦ ?_, fun hc₁ ↦ ?_⟩
  · by_contra hc₁; obtain ⟨⟨x, hx⟩, _⟩ := schwarzschildEF_not_involutive_c1_nonzero hM hc₂ hc₁
    exact hx (hs x)
  · subst hc₁; refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [(schwarzschildEF_involutive_c1_zero M c₂ x).1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [(schwarzschildEF_involutive_c1_zero M c₂ x).2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

end Papers.arxiv_2603_14046
end
