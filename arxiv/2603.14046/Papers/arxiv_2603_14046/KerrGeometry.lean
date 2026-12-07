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
public import Papers.arxiv_2603_14046.Equipartition

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Kerr Spacetime in Boyer--Lindquist Coordinates and Null Tetrad (Example 2 Geometry)

Coordinate metric, Lorentzian signature `(3, 1)`, affinely parameterized null geodesic congruence
$l$, completed smooth null tetrad $(s, l, \alpha, n)$, and counterexample to the printed $\alpha$
formula for Example 2 of Govind Menon and Rakshak Adhikari, *Further Results on Null and Force-free
Electromagnetic Fields* (`arXiv:2603.14046v1`, `Arxiv_macro.tex` lines 392--417). All results
hold under standard Lean axioms.
-/

public section

open Bundle Filter Lorentzian Module Set TopologicalSpace TauCeti TauCeti.Manifold VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology
noncomputable section
namespace Papers.arxiv_2603_14046

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "CoordVF(" U ")" => Cₛ^∞⟮𝓘(ℝ, E4); E4, fun x : U ↦ TangentSpace 𝓘(ℝ, E4) x⟯

/-! ### 1. Private Coordinate Calculus and Metric-Completion Helpers -/

private theorem kerr_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by fin_cases i <;> assumption
private theorem kerr_cd_coord (i : Fin 4) {s : Set E4} : ContDiffOn ℝ ∞ (fun y : E4 ↦ y i) s :=
  (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).contDiff.contDiffOn
private theorem kerr_cd_sin2 {s : Set E4} : ContDiffOn ℝ ∞ (fun y : E4 ↦ Real.sin (y 2)) s :=
  (Real.contDiff_sin (n := ∞)).contDiffOn.comp (kerr_cd_coord 2) (mapsTo_univ _ _)
private theorem kerr_cd_cos2 {s : Set E4} : ContDiffOn ℝ ∞ (fun y : E4 ↦ Real.cos (y 2)) s :=
  (Real.contDiff_cos (n := ∞)).contDiffOn.comp (kerr_cd_coord 2) (mapsTo_univ _ _)
private theorem kerr_hd_const {g : ℝ → ℝ} (h : ∀ t : ℝ, g t = g 0) : HasDerivAt g 0 0 :=
  (hasDerivAt_const (0 : ℝ) (g 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall h)
private theorem kerr_hd_coord (p : Fin 4) {F : E4 → ℝ} {φ : ℝ → ℝ} (d : ℝ) {x : E4}
    (hEq : ∀ t : ℝ, F (x + t • EuclideanSpace.single p (1 : ℝ)) = φ (x p + t))
    (hφ : HasDerivAt φ d (x p)) :
    HasDerivAt (fun t : ℝ ↦ F (x + t • EuclideanSpace.single p (1 : ℝ))) d 0 :=
  (((show x p + 0 = x p by ring) ▸ hφ).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (x p))
    |>.congr_deriv (mul_one d)).congr_of_eventuallyEq (Filter.Eventually.of_forall hEq)
private theorem kerr_hd_line {U : Opens E4} {F : E4 → ℝ} (hF : ContDiffOn ℝ ∞ F U) (x : U)
    (p : Fin 4) : ∃ d : ℝ,
      HasDerivAt (fun t : ℝ ↦ F (x.1 + t • EuclideanSpace.single p (1 : ℝ))) d 0 ∧
        DifferentiableAt ℝ F x.1 := by
  have hd := (hF.contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have hl := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single p (1 : ℝ)) |>.const_add
    x.1).congr_deriv (one_smul ℝ _)
  exact ⟨_, ((show x.1 + (0 : ℝ) • EuclideanSpace.single p (1 : ℝ) = x.1 by simp).symm ▸
    hd).hasFDerivAt.comp_hasDerivAt 0 hl, hd⟩

private theorem kerr_lc_self_zero_of_orthCurl (U : Opens E4)
    (G : E4 → Matrix (Fin 4) (Fin 4) ℝ) (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ G y i j) U)
    (hsymm : ∀ y ∈ U, (G y).IsSymm) (hnond : ∀ y ∈ U, (G y).det ≠ 0)
    {lv : Fin 4 → E4 → ℝ} (hlv : ∀ i, ContDiffOn ℝ ∞ (lv i) U) (lc : Fin 4 → E4 → ℝ)
    (hlc : ∀ y ∈ U, ∀ k, (∑ m, G y k m * lv m y) = lc k y)
    (hnull : ∀ y ∈ U, (∑ k, lv k y * lc k y) = 0) (x : U) {dlc : Fin 4 → Fin 4 → ℝ}
    (hdlc : ∀ k p, HasDerivAt (fun t : ℝ ↦ lc k (x.1 + t • EuclideanSpace.single p (1 : ℝ)))
      (dlc k p) 0) (hcurl : ∀ k, (∑ i, lv i x.1 * (dlc k i - dlc i k)) = 0) :
    (mkCoordMetric U G hG hsymm hnond).leviCivitaConnection (mkCoordVecField U lv hlv) x
      (mkCoordVecField U lv hlv x) = 0 := by
  set g := mkCoordMetric U G hG hsymm hnond; set l := mkCoordVecField U lv hlv
  refine leviCivitaConnection_self_eq_zero_of_coordVec U g l x fun k ↦ ?_
  rw [two_apply_leviCivitaConnection_eq]
  have hll (y : U) : g y (l y) (l y) = 0 := by
    rw [mkCoordMetric_apply]; simp only [l, mkCoordVecField_apply]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (hnull y.1 y.2)
    rw [← hlc y.1 y.2 i, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlk (y : U) : g y (l y) (coordVec U k y) = lc k y.1 := by
    rw [mkCoordMetric_apply]; simp only [l, mkCoordVecField_apply, coordVec_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [(hsymm y.1 y.2).apply i k]).trans (hlc y.1 y.2 k)
  have hdiff_lc : DifferentiableAt ℝ (lc k) x.1 :=
    (((ContDiffOn.sum fun m _ ↦ (hG k m).mul (hlv m)).contDiffAt
      (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (U.isOpen.mem_nhds x.2) fun y hy ↦ (hlc y hy k).symm)
  choose dlv hdlv hdiff_lv using fun m p ↦ kerr_hd_line (hlv m) x p
  let L₀ : E4 → E4 := fun p ↦ ∑ a, lv a p • EuclideanSpace.single a (1 : ℝ)
  have hL₀ (a p) : L₀ p a = lv a p := by
    simp [L₀, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
  have hbr_lk (m) : tangentCoordEquiv U x (mlieBracket 𝓘(ℝ, E4) l (coordVec U k) x) m =
      -dlv m k := by
    simpa [hL₀, PiLp.single_apply] using mlieBracket_coord_component U l (coordVec U k)
      (X₀ := L₀) (Y₀ := fun _ ↦ EuclideanSpace.single k (1 : ℝ))
      (fun y ↦ tangentCoordEquiv_mkCoordVecField U lv hlv y) (fun y ↦ coordVec_eq_single U k y)
      (fun a ↦ (hdiff_lv a k).congr_of_eventuallyEq (Filter.Eventually.of_forall (hL₀ a)))
      (fun _ ↦ differentiableAt_const _) (fun a p ↦ by simp_rw [hL₀]; exact hdlv a p)
      (fun _ _ ↦ hasDerivAt_const _ _) m
  have hg_br : g x (l x) (mlieBracket 𝓘(ℝ, E4) l (coordVec U k) x) =
      -∑ j, lc j x.1 * dlv j k := by
    rw [mkCoordMetric_apply]; simp only [l, mkCoordVecField_apply, hbr_lk]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hlc x.1 x.2 j, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(hsymm x.1 x.2).apply i j]; ring
  have hprod : (∑ j, lv j x.1 * dlc j k) + ∑ j, lc j x.1 * dlv j k = 0 := by
    have hct : Continuous (fun t : ℝ ↦ x.1 + t • EuclideanSpace.single k (1 : ℝ)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hu := (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hdlv j k).mul (hdlc j k)).unique ((hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq <| by
        filter_upwards [hct.continuousAt.preimage_mem_nhds (by simpa using U.isOpen.mem_nhds x.2)]
          with t ht using hnull _ ht)
    simp only [mul_comm (dlv _ k)] at hu; simpa [Finset.sum_add_distrib, add_comm] using hu
  rw [mvfderiv_coord_eq_sum_partial U hlk hdiff_lc (hdlc k) (l x),
    show (fun y ↦ g y (l y) (l y)) = fun _ ↦ (0 : ℝ) from funext hll, mvfderiv_const,
    show mlieBracket 𝓘(ℝ, E4) l l x = 0 from by rw [← leviCivita_torsionFree g l l x, sub_self],
    map_zero, hg_br]
  have hcur := hcurl k; simp only [l, mkCoordVecField_apply, mul_sub, Finset.sum_sub_distrib,
    zero_apply] at hcur ⊢; linarith

private theorem kerr_g_vec_cov {U : Opens E4} {G : E4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ G y i j) U) (hsymm : ∀ y ∈ U, (G y).IsSymm)
    (hnond : ∀ y ∈ U, (G y).det ≠ 0) {wv : Fin 4 → E4 → ℝ} (hwv : ∀ i, ContDiffOn ℝ ∞ (wv i) U)
    {wc : Fin 4 → E4 → ℝ} (hwc : ∀ y ∈ U, ∀ k, (∑ m, G y k m * wv m y) = wc k y)
    (x : U) (v : TangentSpace 𝓘(ℝ, E4) x) :
    mkCoordMetric U G hG hsymm hnond x v (mkCoordVecField U wv hwv x) =
      ∑ k : Fin 4, tangentCoordEquiv U x v k * wc k x.1 := by
  rw [mkCoordMetric_apply]; simp only [mkCoordVecField_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hwc x.1 x.2 k, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem kerr_tetrad_complete {U : Opens E4}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E4)) (M := U)) {x : U}
    {s l α n e₀ : TangentSpace 𝓘(ℝ, E4) x} {fval g00 : ℝ} (hf : fval ≠ 0)
    (hn : n = (-fval⁻¹) • e₀ + (g00 / (2 * fval ^ 2)) • l) (hll : g x l l = 0)
    (hss : g x s s = 1) (hαα : g x α α = 1) (hls : g x l s = 0) (hlα : g x l α = 0)
    (hsα : g x s α = 0) (h00 : g x e₀ e₀ = g00) (h0l : g x e₀ l = fval) (h0s : g x e₀ s = 0)
    (h0α : g x e₀ α = 0) : g x s s = 1 ∧ g x α α = 1 ∧ g x n l = -1 ∧ g x l l = 0 ∧
      g x n n = 0 ∧ g x s l = 0 ∧ g x s α = 0 ∧ g x s n = 0 ∧ g x l α = 0 ∧ g x α n = 0 := by
  have hl0 := (g.apply_comm x l e₀).trans h0l
  refine ⟨hss, hαα, by rw [hn]; simp [h0l, hll, hf], hll, ?_, (g.apply_comm x s l).trans hls,
    hsα, by rw [g.apply_comm x s n, hn]; simp [h0s, hls], hlα,
    by rw [g.apply_comm x α n, hn]; simp [h0α, hlα]⟩
  rw [hn]; simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h00, h0l, hl0, hll]
  field_simp [hf]; ring

/-! ### 2. Boyer--Lindquist Coordinate Functions, Domain, and Kerr Metric -/

/-- Boyer--Lindquist coordinate point `(t, r, θ, φ)` in `EuclideanSpace ℝ (Fin 4)`. -/
def kerrPt (t r θ φ : ℝ) : E4 :=
  WithLp.toLp 2 fun i ↦ match i with | 0 => t | 1 => r | 2 => θ | 3 => φ
@[simp, grind =] theorem kerrPt_zero (t r θ φ : ℝ) : kerrPt t r θ φ 0 = t := by rfl
@[simp, grind =] theorem kerrPt_one (t r θ φ : ℝ) : kerrPt t r θ φ 1 = r := by rfl
@[simp, grind =] theorem kerrPt_two (t r θ φ : ℝ) : kerrPt t r θ φ 2 = θ := by rfl
@[simp, grind =] theorem kerrPt_three (t r θ φ : ℝ) : kerrPt t r θ φ 3 = φ := by rfl
/-- Kerr Boyer--Lindquist metric function $\rho^2 = r^2 + a^2\cos^2\theta$. -/
def kerrRhoSq (a : ℝ) (y : E4) : ℝ := (y 1) ^ 2 + a ^ 2 * Real.cos (y 2) ^ 2
@[simp, grind =] theorem kerrRhoSq_apply (a : ℝ) (y : E4) :
    kerrRhoSq a y = (y 1) ^ 2 + a ^ 2 * Real.cos (y 2) ^ 2 := by rfl
/-- Kerr Boyer--Lindquist horizon function $\Delta = r^2 - 2Mr + a^2$. -/
def kerrDelta (M a : ℝ) (y : E4) : ℝ := (y 1) ^ 2 - 2 * M * y 1 + a ^ 2
@[simp, grind =] theorem kerrDelta_apply (M a : ℝ) (y : E4) :
    kerrDelta M a y = (y 1) ^ 2 - 2 * M * y 1 + a ^ 2 := by rfl
/-- Kerr Boyer--Lindquist auxiliary function $\Sigma^2 = (r^2+a^2)^2 - a^2\Delta\sin^2\theta$. -/
def kerrSigmaSq (M a : ℝ) (y : E4) : ℝ :=
  ((y 1) ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a y * Real.sin (y 2) ^ 2
@[simp, grind =] theorem kerrSigmaSq_apply (M a : ℝ) (y : E4) : kerrSigmaSq M a y =
    ((y 1) ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a y * Real.sin (y 2) ^ 2 := by rfl
theorem kerrSigmaSq_eq (M a : ℝ) (y : E4) : kerrSigmaSq M a y =
    ((y 1) ^ 2 + a ^ 2) * kerrRhoSq a y + 2 * M * a ^ 2 * y 1 * Real.sin (y 2) ^ 2 := by
  rw [kerrSigmaSq_apply, kerrDelta_apply, kerrRhoSq_apply, Real.cos_sq']; ring
/-- Radicand $(\rho^2)^2 + 8Ma^2r\sin^2\theta$ of $X_l$. -/
def kerrXlDiscr (M a : ℝ) (y : E4) : ℝ :=
  kerrRhoSq a y ^ 2 + 8 * M * a ^ 2 * y 1 * Real.sin (y 2) ^ 2
@[simp, grind =] theorem kerrXlDiscr_apply (M a : ℝ) (y : E4) : kerrXlDiscr M a y =
    kerrRhoSq a y ^ 2 + 8 * M * a ^ 2 * y 1 * Real.sin (y 2) ^ 2 := by rfl
/-- Radicand $(\rho^2)^2 + 4Ma^2r\sin^2\theta$ appearing in the printed $\alpha$. -/
def kerrXaDiscr (M a : ℝ) (y : E4) : ℝ :=
  kerrRhoSq a y ^ 2 + 4 * M * a ^ 2 * y 1 * Real.sin (y 2) ^ 2
@[simp, grind =] theorem kerrXaDiscr_apply (M a : ℝ) (y : E4) : kerrXaDiscr M a y =
    kerrRhoSq a y ^ 2 + 4 * M * a ^ 2 * y 1 * Real.sin (y 2) ^ 2 := by rfl
/-- Square root $X_l = \sqrt{(\rho^2)^2 + 8Ma^2r\sin^2\theta}$. -/
def kerrXl (M a : ℝ) (y : E4) : ℝ := Real.sqrt (kerrXlDiscr M a y)
@[simp, grind =] theorem kerrXl_apply (M a : ℝ) (y : E4) :
    kerrXl M a y = Real.sqrt (kerrXlDiscr M a y) := by rfl
/-- Square root $X_a = \sqrt{(\rho^2)^2 + 4Ma^2r\sin^2\theta}$ from the printed $\alpha$. -/
def kerrXa (M a : ℝ) (y : E4) : ℝ := Real.sqrt (kerrXaDiscr M a y)
@[simp, grind =] theorem kerrXa_apply (M a : ℝ) (y : E4) :
    kerrXa M a y = Real.sqrt (kerrXaDiscr M a y) := by rfl

/-- Open Boyer--Lindquist exterior domain with $r > 0$, $\theta \in (0, \pi)$, $\Delta > 0$, and
positive radicands for $X_l$ and $X_a$. -/
def kerrBLDomain (M a : ℝ) : Opens E4 where
  carrier := {y | 0 < y 1 ∧ y 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < kerrDelta M a y ∧
    0 < kerrXlDiscr M a y ∧ 0 < kerrXaDiscr M a y}
  is_open' := by
    have hc1 := (EuclideanSpace.proj 1 : E4 →L[ℝ] ℝ).continuous
    have hc2 := (EuclideanSpace.proj 2 : E4 →L[ℝ] ℝ).continuous
    have hd (c : ℝ) : Continuous (fun y ↦ kerrRhoSq a y ^ 2 + c * y 1 * Real.sin (y 2) ^ 2) :=
      (((hc1.pow 2).add (continuous_const.mul ((Real.continuous_cos.comp hc2).pow 2))).pow 2).add
        ((continuous_const.mul hc1).mul ((Real.continuous_sin.comp hc2).pow 2))
    exact (isOpen_lt continuous_const hc1).inter <| (isOpen_Ioo.preimage hc2).inter <|
      (isOpen_lt continuous_const (((hc1.pow 2).sub (continuous_const.mul hc1)).add
        continuous_const)).inter <| (isOpen_lt continuous_const (hd _)).inter
        (isOpen_lt continuous_const (hd _))
@[grind =] theorem mem_kerrBLDomain_iff (M a : ℝ) (y : E4) :
    y ∈ kerrBLDomain M a ↔ 0 < y 1 ∧ y 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < kerrDelta M a y ∧
      0 < kerrXlDiscr M a y ∧ 0 < kerrXaDiscr M a y := Iff.rfl
theorem kerrRhoSq_pos_of_mem {M a : ℝ} {y : E4} (hy : y ∈ kerrBLDomain M a) :
    0 < kerrRhoSq a y := by rw [kerrRhoSq_apply]; have := hy.1; positivity
theorem sin_pos_of_mem_kerrBLDomain {M a : ℝ} {y : E4} (hy : y ∈ kerrBLDomain M a) :
    0 < Real.sin (y 2) := Real.sin_pos_of_mem_Ioo hy.2.1
theorem kerrXl_pos_of_mem {M a : ℝ} {y : E4} (hy : y ∈ kerrBLDomain M a) :
    0 < kerrXl M a y := Real.sqrt_pos.mpr hy.2.2.2.1
theorem mem_kerrBLDomain_ray {M a : ℝ} (hM : 0 ≤ M) {r θ : ℝ} (hr1 : 2 * M < r) (hr2 : 0 < r)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) : kerrPt 0 r θ 0 ∈ kerrBLDomain M a :=
  ⟨hr2, hθ, by simp only [kerrDelta_apply, kerrPt_one]; nlinarith [sq_nonneg a],
    by simp only [kerrXlDiscr_apply, kerrRhoSq_apply, kerrPt_one, kerrPt_two]; positivity,
    by simp only [kerrXaDiscr_apply, kerrRhoSq_apply, kerrPt_one, kerrPt_two]; positivity⟩
theorem kerrBLDomain_nonempty_of_pos {M : ℝ} (hM : 0 < M) (a : ℝ) :
    (kerrBLDomain M a : Set E4).Nonempty :=
  ⟨kerrPt 0 (max (3 * M) (|a| + 1)) (Real.pi / 4) 0, mem_kerrBLDomain_ray hM.le
    (by linarith [le_max_left (3 * M) (|a| + 1), le_max_right (3 * M) (|a| + 1), abs_nonneg a])
    (by linarith [le_max_right (3 * M) (|a| + 1), abs_nonneg a])
    ⟨div_pos Real.pi_pos (by norm_num), div_lt_self Real.pi_pos (by norm_num)⟩⟩

/-- Boyer--Lindquist matrix of the Kerr metric in coordinates `(t, r, θ, φ)`. -/
def kerrBLMatrix (M a : ℝ) (y : E4) : Matrix (Fin 4) (Fin 4) ℝ := fun i j ↦ match i, j with
  | 0, 0 => -(1 - 2 * M * y 1 / kerrRhoSq a y)
  | 0, 3 | 3, 0 => -2 * M * y 1 * a * Real.sin (y 2) ^ 2 / kerrRhoSq a y
  | 1, 1 => kerrRhoSq a y / kerrDelta M a y | 2, 2 => kerrRhoSq a y
  | 3, 3 => kerrSigmaSq M a y * Real.sin (y 2) ^ 2 / kerrRhoSq a y | _, _ => 0
@[simp, grind =] theorem kerrBLMatrix_apply (M a : ℝ) (y : E4) (i j : Fin 4) :
    kerrBLMatrix M a y i j = match i, j with
      | 0, 0 => -(1 - 2 * M * y 1 / kerrRhoSq a y)
      | 0, 3 | 3, 0 => -2 * M * y 1 * a * Real.sin (y 2) ^ 2 / kerrRhoSq a y
      | 1, 1 => kerrRhoSq a y / kerrDelta M a y | 2, 2 => kerrRhoSq a y
      | 3, 3 => kerrSigmaSq M a y * Real.sin (y 2) ^ 2 / kerrRhoSq a y | _, _ => 0 := by rfl
theorem kerrBLMatrix_isSymm (M a : ℝ) (y : E4) : (kerrBLMatrix M a y).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem kerrBLMatrix_tphi_minor (M a : ℝ) {y : E4} (hy : kerrRhoSq a y ≠ 0) :
    kerrBLMatrix M a y 0 0 * kerrBLMatrix M a y 3 3 - kerrBLMatrix M a y 0 3 ^ 2 =
      -kerrDelta M a y * Real.sin (y 2) ^ 2 := by
  simp only [kerrBLMatrix_apply]; rw [kerrSigmaSq_eq M a y]
  have hcos := Real.cos_sq' (y 2); field_simp [hy]
  rw [kerrRhoSq_apply, kerrDelta_apply, hcos]; ring
theorem kerrBLMatrix_det (M a : ℝ) {y : E4} (hy : y ∈ kerrBLDomain M a) :
    (kerrBLMatrix M a y).det = -(kerrRhoSq a y ^ 2 * Real.sin (y 2) ^ 2) := by
  have hr := (kerrRhoSq_pos_of_mem hy).ne'; have hd := hy.2.2.1.ne'
  have hmin := kerrBLMatrix_tphi_minor M a hr; rw [Matrix.det_fin_four]
  simp only [kerrBLMatrix_apply] at hmin ⊢; field_simp [hr, hd] at hmin ⊢
  linear_combination kerrRhoSq a y ^ 2 * hmin
theorem kerrBLMatrix_det_ne_zero (M a : ℝ) {y : E4} (hy : y ∈ kerrBLDomain M a) :
    (kerrBLMatrix M a y).det ≠ 0 := by
  rw [kerrBLMatrix_det M a hy]
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 (kerrRhoSq_pos_of_mem hy).ne')
    (pow_ne_zero 2 (sin_pos_of_mem_kerrBLDomain hy).ne'))

/-- Smoothness of $\rho^2$, $\Delta$, $X_l$, and `kerrBLMatrix` on `U ⊆ kerrBLDomain M a`. -/
theorem kerrRhoSq_contDiffOn (a : ℝ) {s : Set E4} : ContDiffOn ℝ ∞ (kerrRhoSq a) s :=
  ((kerr_cd_coord 1).pow 2).add (contDiffOn_const.mul (kerr_cd_cos2.pow 2))
theorem kerrDelta_contDiffOn (M a : ℝ) {s : Set E4} : ContDiffOn ℝ ∞ (kerrDelta M a) s :=
  (((kerr_cd_coord 1).pow 2).sub (contDiffOn_const.mul (kerr_cd_coord 1))).add contDiffOn_const
theorem kerrXl_contDiffOn {U : Opens E4} (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a) :
    ContDiffOn ℝ ∞ (kerrXl M a) U :=
  ContDiffOn.sqrt ((kerrRhoSq_contDiffOn a).pow 2 |>.add
    ((contDiffOn_const.mul (kerr_cd_coord 1)).mul (kerr_cd_sin2.pow 2)))
    fun _ hy ↦ (hU hy).2.2.2.1.ne'
theorem kerrBLMatrix_contDiffOn (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    (i j : Fin 4) : ContDiffOn ℝ ∞ (fun y ↦ kerrBLMatrix M a y i j) U := by
  have hr := kerrRhoSq_contDiffOn a (s := U); have hd := kerrDelta_contDiffOn M a (s := U)
  have hsig : ContDiffOn ℝ ∞ (kerrSigmaSq M a) U := (((kerr_cd_coord 1).pow 2).add
    contDiffOn_const |>.pow 2).sub ((contDiffOn_const.mul hd).mul (kerr_cd_sin2.pow 2))
  have hr0 : ∀ y ∈ (U : Set E4), kerrRhoSq a y ≠ 0 := fun _ hy ↦ (kerrRhoSq_pos_of_mem (hU hy)).ne'
  fin_cases i <;> fin_cases j <;> dsimp only [kerrBLMatrix]
  all_goals first | exact contDiffOn_const | exact hr |
    exact hr.div hd (fun _ hy ↦ (hU hy).2.2.1.ne') |
    exact (contDiffOn_const.sub ((contDiffOn_const.mul (kerr_cd_coord 1)).div hr hr0)).neg |
    exact (((contDiffOn_const.mul (kerr_cd_coord 1)).mul contDiffOn_const).mul
      (kerr_cd_sin2.pow 2)).div hr hr0 | exact (hsig.mul (kerr_cd_sin2.pow 2)).div hr hr0

/-- Smooth Boyer--Lindquist Kerr metric on an open `U ⊆ kerrBLDomain M a`. -/
def kerrBLMetricOn (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E4)) (M := U) :=
  mkCoordMetric U (kerrBLMatrix M a) (kerrBLMatrix_contDiffOn U M a hU)
    (fun y _ ↦ kerrBLMatrix_isSymm M a y) (fun _ hy ↦ kerrBLMatrix_det_ne_zero M a (hU hy))
theorem kerrBLMetricOn_def (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a) :
    kerrBLMetricOn U M a hU = mkCoordMetric U (kerrBLMatrix M a) (kerrBLMatrix_contDiffOn U M a hU)
      (fun y _ ↦ kerrBLMatrix_isSymm M a y) (fun _ hy ↦ kerrBLMatrix_det_ne_zero M a (hU hy)) :=
  by rfl
theorem kerrBLMetricOn_apply (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    (x : U) (v w : TangentSpace 𝓘(ℝ, E4) x) : kerrBLMetricOn U M a hU x v w = ∑ i : Fin 4,
      ∑ j : Fin 4, kerrBLMatrix M a x.1 i j * tangentCoordEquiv U x v i *
      tangentCoordEquiv U x w j := by rw [kerrBLMetricOn_def, mkCoordMetric_apply]
/-- Smooth Boyer--Lindquist Kerr metric on `kerrBLDomain M a`. -/
def kerrBLMetric (M a : ℝ) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E4)) (M := kerrBLDomain M a) :=
  kerrBLMetricOn (kerrBLDomain M a) M a Subset.rfl
theorem kerrBLMetric_def (M a : ℝ) :
    kerrBLMetric M a = kerrBLMetricOn (kerrBLDomain M a) M a Subset.rfl := by rfl
@[simp, grind =] theorem kerrBLMetric_apply (M a : ℝ) (x : kerrBLDomain M a)
    (v w : TangentSpace 𝓘(ℝ, E4) x) : kerrBLMetric M a x v w = ∑ i : Fin 4, ∑ j : Fin 4,
      kerrBLMatrix M a x.1 i j * tangentCoordEquiv (kerrBLDomain M a) x v i *
      tangentCoordEquiv (kerrBLDomain M a) x w j :=
  kerrBLMetricOn_apply (kerrBLDomain M a) M a Subset.rfl x v w

/-! ### 3. Null Congruence $l$, Screen Basis $(s, \alpha)$, Printed $\alpha_{\mathrm{prt}}$, $n$ -/

/-- Boyer--Lindquist coordinate components of the null geodesic vector field $l$. -/
def kerrBLLComp (M a : ℝ) (f : ℝ → ℝ) : Fin 4 → E4 → ℝ := fun i y ↦ match i with
  | 0 => -(f (y 2) / kerrRhoSq a y) * ((kerrRhoSq a y * ((y 1) ^ 2 + a ^ 2) +
      4 * M * a ^ 2 * y 1 * Real.sin (y 2) ^ 2) / kerrDelta M a y)
  | 1 => -(f (y 2) / kerrRhoSq a y) * kerrXl M a y | 2 => 0
  | 3 => (f (y 2) / kerrRhoSq a y) * (a * (kerrRhoSq a y - 4 * M * y 1) / kerrDelta M a y)
@[simp, grind =] theorem kerrBLLComp_apply (M a : ℝ) (f : ℝ → ℝ) (i : Fin 4) (y : E4) :
    kerrBLLComp M a f i y = match i with
      | 0 => -(f (y 2) / kerrRhoSq a y) * ((kerrRhoSq a y * ((y 1) ^ 2 + a ^ 2) +
          4 * M * a ^ 2 * y 1 * Real.sin (y 2) ^ 2) / kerrDelta M a y)
      | 1 => -(f (y 2) / kerrRhoSq a y) * kerrXl M a y | 2 => 0
      | 3 => (f (y 2) / kerrRhoSq a y) * (a * (kerrRhoSq a y - 4 * M * y 1) / kerrDelta M a y) :=
  by rfl
/-- Boyer--Lindquist coordinate components of $s = (\rho^2)^{-1/2}\,\partial_\theta$. -/
def kerrBLSComp (a : ℝ) (i : Fin 4) (y : E4) : ℝ :=
  if i = 2 then 1 / Real.sqrt (kerrRhoSq a y) else 0
@[simp, grind =] theorem kerrBLSComp_apply (a : ℝ) (i : Fin 4) (y : E4) :
    kerrBLSComp a i y = if i = 2 then 1 / Real.sqrt (kerrRhoSq a y) else 0 := by rfl
/-- Boyer--Lindquist coordinate components of the orthonormal transverse vector field $\alpha$. -/
def kerrBLAlphaComp (M a : ℝ) : Fin 4 → E4 → ℝ := fun i y ↦ match i with
  | 0 => (2 * a * M * y 1 * Real.sin (y 2) * kerrXl M a y / kerrDelta M a y) /
      (kerrRhoSq a y * Real.sqrt (kerrRhoSq a y))
  | 1 => -(a * Real.sin (y 2) * (kerrRhoSq a y - 4 * M * y 1)) /
      (kerrRhoSq a y * Real.sqrt (kerrRhoSq a y)) | 2 => 0
  | 3 => -((kerrRhoSq a y - 2 * M * y 1) / (kerrDelta M a y * Real.sin (y 2)) * kerrXl M a y) /
      (kerrRhoSq a y * Real.sqrt (kerrRhoSq a y))
@[simp, grind =] theorem kerrBLAlphaComp_apply (M a : ℝ) (i : Fin 4) (y : E4) :
    kerrBLAlphaComp M a i y = match i with
      | 0 => (2 * a * M * y 1 * Real.sin (y 2) * kerrXl M a y / kerrDelta M a y) /
          (kerrRhoSq a y * Real.sqrt (kerrRhoSq a y))
      | 1 => -(a * Real.sin (y 2) * (kerrRhoSq a y - 4 * M * y 1)) /
          (kerrRhoSq a y * Real.sqrt (kerrRhoSq a y)) | 2 => 0
      | 3 => -((kerrRhoSq a y - 2 * M * y 1) / (kerrDelta M a y * Real.sin (y 2)) * kerrXl M a y) /
          (kerrRhoSq a y * Real.sqrt (kerrRhoSq a y)) := by rfl
private def kerrBLAlphaPrintedComp (M a : ℝ) : Fin 4 → E4 → ℝ := fun i y ↦ match i with
  | 0 => (2 * a * M * y 1 * kerrXa M a y / kerrDelta M a y) /
      (kerrRhoSq a y * Real.sqrt (kerrRhoSq a y))
  | 1 => -(a * Real.sin (y 2) * (kerrRhoSq a y - 4 * M * y 1)) /
      (kerrRhoSq a y * Real.sqrt (kerrRhoSq a y)) | 2 => 0
  | 3 => -((kerrRhoSq a y - 2 * M * y 1) / (kerrDelta M a y * Real.sin (y 2)) * kerrXa M a y) /
      (kerrRhoSq a y * Real.sqrt (kerrRhoSq a y))
/-- Boyer--Lindquist coordinate components of the completing null vector field $n$. -/
def kerrBLNComp (M a : ℝ) (f : ℝ → ℝ) (i : Fin 4) (y : E4) : ℝ :=
  (if i = 0 then -(f (y 2))⁻¹ else 0) +
    (kerrBLMatrix M a y 0 0 / (2 * f (y 2) ^ 2)) * kerrBLLComp M a f i y
@[simp, grind =] theorem kerrBLNComp_apply (M a : ℝ) (f : ℝ → ℝ) (i : Fin 4) (y : E4) :
    kerrBLNComp M a f i y = (if i = 0 then -(f (y 2))⁻¹ else 0) +
      (kerrBLMatrix M a y 0 0 / (2 * f (y 2) ^ 2)) * kerrBLLComp M a f i y := by rfl

theorem kerrBLLComp_contDiffOn {U : Opens E4} (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) : ContDiffOn ℝ ∞ (kerrBLLComp M a f i) U := by
  have hr := kerrRhoSq_contDiffOn a (s := U)
  have hd : ∀ y ∈ (U : Set E4), kerrDelta M a y ≠ 0 := fun _ hy ↦ (hU hy).2.2.1.ne'
  have hfr := (hf.contDiffOn.comp (kerr_cd_coord 2) (mapsTo_univ _ _)).div hr fun _ hy ↦
    (kerrRhoSq_pos_of_mem (hU hy)).ne'
  revert i; refine kerr_fin4 (hfr.neg.mul (((hr.mul (((kerr_cd_coord 1).pow 2).add
    contDiffOn_const)).add ((contDiffOn_const.mul (kerr_cd_coord 1)).mul (kerr_cd_sin2.pow 2))).div
    (kerrDelta_contDiffOn M a) hd)) (hfr.neg.mul (kerrXl_contDiffOn M a hU)) contDiffOn_const
    (hfr.mul ((contDiffOn_const.mul (hr.sub (contDiffOn_const.mul (kerr_cd_coord 1)))).div
      (kerrDelta_contDiffOn M a) hd))
theorem kerrBLSComp_contDiffOn {U : Opens E4} (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    (i : Fin 4) : ContDiffOn ℝ ∞ (kerrBLSComp a i) U := by
  have hrs := (kerrRhoSq_contDiffOn a (s := U)).sqrt fun _ hy ↦ (kerrRhoSq_pos_of_mem (hU hy)).ne'
  by_cases hi : i = 2
  · subst hi; exact contDiffOn_const.div hrs fun _ hy ↦
      (Real.sqrt_pos.mpr (kerrRhoSq_pos_of_mem (hU hy))).ne'
  · exact contDiffOn_const.congr fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
private theorem kerr_alphaLike_cd {U : Opens E4} (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    {s0 X : E4 → ℝ} (hs0 : ContDiffOn ℝ ∞ s0 U) (hX : ContDiffOn ℝ ∞ X U) :
    ContDiffOn ℝ ∞ (fun y ↦ (s0 y * X y / kerrDelta M a y) /
      (kerrRhoSq a y * Real.sqrt (kerrRhoSq a y))) U ∧
    ContDiffOn ℝ ∞ (fun y ↦ -(a * Real.sin (y 2) * (kerrRhoSq a y - 4 * M * y 1)) /
      (kerrRhoSq a y * Real.sqrt (kerrRhoSq a y))) U ∧
    ContDiffOn ℝ ∞ (fun y ↦ -((kerrRhoSq a y - 2 * M * y 1) /
      (kerrDelta M a y * Real.sin (y 2)) * X y) /
      (kerrRhoSq a y * Real.sqrt (kerrRhoSq a y))) U := by
  have hr := kerrRhoSq_contDiffOn a (s := U); have hd := kerrDelta_contDiffOn M a (s := U)
  have hden := hr.mul (hr.sqrt fun _ hy ↦ (kerrRhoSq_pos_of_mem (hU hy)).ne')
  have hden0 : ∀ y ∈ (U : Set E4), kerrRhoSq a y * Real.sqrt (kerrRhoSq a y) ≠ 0 := fun y hy ↦
    mul_ne_zero (kerrRhoSq_pos_of_mem (hU hy)).ne'
      (Real.sqrt_pos.mpr (kerrRhoSq_pos_of_mem (hU hy))).ne'
  have hd0 : ∀ y ∈ (U : Set E4), kerrDelta M a y ≠ 0 := fun _ hy ↦ (hU hy).2.2.1.ne'
  refine ⟨((hs0.mul hX).div hd hd0).div hden hden0, ((contDiffOn_const.mul kerr_cd_sin2).mul
    (hr.sub (contDiffOn_const.mul (kerr_cd_coord 1)))).neg.div hden hden0,
    (((hr.sub (contDiffOn_const.mul (kerr_cd_coord 1))).div (hd.mul kerr_cd_sin2) fun y hy ↦
      mul_ne_zero (hd0 y hy) (sin_pos_of_mem_kerrBLDomain (hU hy)).ne').mul hX).neg.div hden hden0⟩
theorem kerrBLAlphaComp_contDiffOn {U : Opens E4} (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    (i : Fin 4) : ContDiffOn ℝ ∞ (kerrBLAlphaComp M a i) U := by
  have h := kerr_alphaLike_cd M a hU (((contDiffOn_const (c := 2 * a * M)).mul
    (kerr_cd_coord 1)).mul kerr_cd_sin2) (kerrXl_contDiffOn M a hU)
  revert i; exact kerr_fin4 h.1 h.2.1 contDiffOn_const h.2.2
private theorem kerrBLNComp_contDiffOn {U : Opens E4} (M a : ℝ)
    (hU : (U : Set E4) ⊆ kerrBLDomain M a) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ y ∈ U, f (y 2) ≠ 0) (i : Fin 4) : ContDiffOn ℝ ∞ (kerrBLNComp M a f i) U := by
  have hf2 := hf.contDiffOn.comp (kerr_cd_coord 2) (mapsTo_univ _ _ : Set.MapsTo _ U _)
  have hc := (kerrBLMatrix_contDiffOn U M a hU 0 0).div (contDiffOn_const.mul (hf2.pow 2))
    fun y hy ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hf0 y hy))
  have h1 : ContDiffOn ℝ ∞ (fun y : E4 ↦ if i = 0 then -(f (y 2))⁻¹ else 0) U := by
    by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte]
    exacts [(hf2.inv hf0).neg, contDiffOn_const]
  exact h1.add (hc.mul (kerrBLLComp_contDiffOn M a hU hf i))

/-- Smooth Kerr null geodesic congruence $l$ on an open `U ⊆ kerrBLDomain M a`. -/
def kerrBLLOn (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : CoordVF(U) :=
  mkCoordVecField U (kerrBLLComp M a f) (kerrBLLComp_contDiffOn M a hU hf)
theorem kerrBLLOn_def (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : kerrBLLOn U M a hU f hf =
    mkCoordVecField U (kerrBLLComp M a f) (kerrBLLComp_contDiffOn M a hU hf) := by rfl
@[simp, grind =] theorem kerrBLLOn_coord (U : Opens E4) (M a : ℝ)
    (hU : (U : Set E4) ⊆ kerrBLDomain M a) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : U) (j : Fin 4) :
    tangentCoordEquiv U x (kerrBLLOn U M a hU f hf x) j = kerrBLLComp M a f j x.1 :=
  mkCoordVecField_apply U _ _ x j
/-- Smooth Kerr null geodesic congruence $l$ on `kerrBLDomain M a`. -/
def kerrBLL (M a : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : CoordVF(kerrBLDomain M a) :=
  kerrBLLOn (kerrBLDomain M a) M a Subset.rfl f hf
theorem kerrBLL_def (M a : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    kerrBLL M a f hf = kerrBLLOn (kerrBLDomain M a) M a Subset.rfl f hf := by rfl
/-- Smooth unit screen vector field $s = (\rho^2)^{-1/2}\,\partial_\theta$ on `U`. -/
def kerrBLSOn (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a) : CoordVF(U) :=
  mkCoordVecField U (kerrBLSComp a) (kerrBLSComp_contDiffOn M a hU)
theorem kerrBLSOn_def (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a) :
    kerrBLSOn U M a hU =
      mkCoordVecField U (kerrBLSComp a) (kerrBLSComp_contDiffOn M a hU) := by rfl
@[simp, grind =] theorem kerrBLSOn_coord (U : Opens E4) (M a : ℝ)
    (hU : (U : Set E4) ⊆ kerrBLDomain M a) (x : U) (j : Fin 4) :
    tangentCoordEquiv U x (kerrBLSOn U M a hU x) j = kerrBLSComp a j x.1 :=
  mkCoordVecField_apply U _ _ x j
/-- Smooth unit screen vector field $s$ on `kerrBLDomain M a`. -/
def kerrBLS (M a : ℝ) : CoordVF(kerrBLDomain M a) := kerrBLSOn (kerrBLDomain M a) M a Subset.rfl
theorem kerrBLS_def (M a : ℝ) :
    kerrBLS M a = kerrBLSOn (kerrBLDomain M a) M a Subset.rfl := by rfl
/-- Smooth unit transverse vector field $\alpha$ on `U ⊆ kerrBLDomain M a`. -/
def kerrBLAlphaOn (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a) : CoordVF(U) :=
  mkCoordVecField U (kerrBLAlphaComp M a) (kerrBLAlphaComp_contDiffOn M a hU)
theorem kerrBLAlphaOn_def (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a) :
    kerrBLAlphaOn U M a hU =
      mkCoordVecField U (kerrBLAlphaComp M a) (kerrBLAlphaComp_contDiffOn M a hU) := by rfl
@[simp, grind =] theorem kerrBLAlphaOn_coord (U : Opens E4) (M a : ℝ)
    (hU : (U : Set E4) ⊆ kerrBLDomain M a) (x : U) (j : Fin 4) :
    tangentCoordEquiv U x (kerrBLAlphaOn U M a hU x) j = kerrBLAlphaComp M a j x.1 :=
  mkCoordVecField_apply U _ _ x j
/-- Smooth unit transverse vector field $\alpha$ on `kerrBLDomain M a`. -/
def kerrBLAlpha (M a : ℝ) : CoordVF(kerrBLDomain M a) :=
  kerrBLAlphaOn (kerrBLDomain M a) M a Subset.rfl
theorem kerrBLAlpha_def (M a : ℝ) :
    kerrBLAlpha M a = kerrBLAlphaOn (kerrBLDomain M a) M a Subset.rfl := by rfl
/-- Printed $\alpha$ formula from Example 2 (`Arxiv_macro.tex` lines 415--416). -/
def kerrBLAlphaPrinted (M a : ℝ) : CoordVF(kerrBLDomain M a) :=
  mkCoordVecField (kerrBLDomain M a) (kerrBLAlphaPrintedComp M a) fun i ↦ by
    have h := kerr_alphaLike_cd M a Subset.rfl ((contDiffOn_const (c := 2 * a * M)).mul
      (kerr_cd_coord 1)) (ContDiffOn.sqrt ((kerrRhoSq_contDiffOn a).pow 2 |>.add
      ((contDiffOn_const.mul (kerr_cd_coord 1)).mul (kerr_cd_sin2.pow 2))) fun _ hy ↦
      hy.2.2.2.2.ne')
    revert i; exact kerr_fin4 h.1 h.2.1 contDiffOn_const h.2.2
/-- Smooth completing null vector field $n$ on `U ⊆ kerrBLDomain M a`. -/
def kerrBLNOn (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hf0 : ∀ y ∈ U, f (y 2) ≠ 0) : CoordVF(U) :=
  mkCoordVecField U (kerrBLNComp M a f) (kerrBLNComp_contDiffOn M a hU hf hf0)
/-- Smooth completing null vector field $n$ on `kerrBLDomain M a`. -/
def kerrBLN (M a : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ y ∈ kerrBLDomain M a, f (y 2) ≠ 0) : CoordVF(kerrBLDomain M a) :=
  kerrBLNOn (kerrBLDomain M a) M a Subset.rfl f hf hf0

/-! ### 4. Covectors, Orthonormality, Lorentzian Signature, Geodesicity, Counterexample -/

/-- Covariant 1-form components $l^\flat$ in Boyer--Lindquist coordinates. -/
def kerrBLLCov (M a : ℝ) (f : ℝ → ℝ) : Fin 4 → E4 → ℝ := fun i y ↦ match i with
  | 0 => f (y 2) | 1 => -kerrXl M a y * f (y 2) / kerrDelta M a y
  | 2 => 0 | 3 => a * f (y 2) * Real.sin (y 2) ^ 2
@[simp, grind =] theorem kerrBLLCov_apply (M a : ℝ) (f : ℝ → ℝ) (i : Fin 4) (y : E4) :
    kerrBLLCov M a f i y = match i with
      | 0 => f (y 2) | 1 => -kerrXl M a y * f (y 2) / kerrDelta M a y
      | 2 => 0 | 3 => a * f (y 2) * Real.sin (y 2) ^ 2 := by rfl
/-- Covariant 1-form components $s^\flat$ in Boyer--Lindquist coordinates. -/
def kerrBLSCov (a : ℝ) (i : Fin 4) (y : E4) : ℝ :=
  if i = 2 then Real.sqrt (kerrRhoSq a y) else 0
@[simp, grind =] theorem kerrBLSCov_apply (a : ℝ) (i : Fin 4) (y : E4) :
    kerrBLSCov a i y = if i = 2 then Real.sqrt (kerrRhoSq a y) else 0 := by rfl
/-- Covariant 1-form components $\alpha^\flat$ in Boyer--Lindquist coordinates. -/
def kerrBLAlphaCov (M a : ℝ) : Fin 4 → E4 → ℝ := fun i y ↦ match i with
  | 0 => 0 | 1 => -(a * Real.sin (y 2) * (kerrRhoSq a y - 4 * M * y 1)) /
      (Real.sqrt (kerrRhoSq a y) * kerrDelta M a y)
  | 2 => 0 | 3 => -(kerrXl M a y * Real.sin (y 2)) / Real.sqrt (kerrRhoSq a y)
@[simp, grind =] theorem kerrBLAlphaCov_apply (M a : ℝ) (i : Fin 4) (y : E4) :
    kerrBLAlphaCov M a i y = match i with
      | 0 => 0 | 1 => -(a * Real.sin (y 2) * (kerrRhoSq a y - 4 * M * y 1)) /
          (Real.sqrt (kerrRhoSq a y) * kerrDelta M a y)
      | 2 => 0 | 3 => -(kerrXl M a y * Real.sin (y 2)) / Real.sqrt (kerrRhoSq a y) := by rfl

theorem kerrBLL_cov (M a : ℝ) (f : ℝ → ℝ) {y : E4} (hy : y ∈ kerrBLDomain M a) (k : Fin 4) :
    (∑ m : Fin 4, kerrBLMatrix M a y k m * kerrBLLComp M a f m y) = kerrBLLCov M a f k y := by
  have hr := (kerrRhoSq_pos_of_mem hy).ne'; have hd := hy.2.2.1.ne'
  have hc := Real.cos_sq' (y 2); revert k; refine kerr_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [Fin.sum_univ_four, kerrBLMatrix_apply, kerrBLLComp_apply, kerrBLLCov_apply,
      mul_zero, zero_mul, add_zero, zero_add]
  · field_simp [hr, hd]; rw [kerrRhoSq_apply, kerrDelta_apply, hc]; ring
  · field_simp [hr]
  · rw [kerrSigmaSq_eq]; field_simp [hr, hd]; rw [kerrRhoSq_apply, kerrDelta_apply, hc]; ring
theorem kerrBLS_cov (M a : ℝ) {y : E4} (hy : y ∈ kerrBLDomain M a) (k : Fin 4) :
    (∑ m : Fin 4, kerrBLMatrix M a y k m * kerrBLSComp a m y) = kerrBLSCov a k y := by
  have hr := kerrRhoSq_pos_of_mem hy; revert k; refine kerr_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [Fin.sum_univ_four, kerrBLMatrix_apply, kerrBLSComp_apply, kerrBLSCov_apply,
      Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
  field_simp [Real.sqrt_ne_zero'.mpr hr]; exact (Real.sq_sqrt hr.le).symm
theorem kerrBLAlpha_cov (M a : ℝ) {y : E4} (hy : y ∈ kerrBLDomain M a) (k : Fin 4) :
    (∑ m : Fin 4, kerrBLMatrix M a y k m * kerrBLAlphaComp M a m y) = kerrBLAlphaCov M a k y := by
  have hr := kerrRhoSq_pos_of_mem hy; have hrs := Real.sqrt_ne_zero'.mpr hr
  have hd := hy.2.2.1.ne'; have hs := (sin_pos_of_mem_kerrBLDomain hy).ne'
  have hc := Real.cos_sq' (y 2); revert k; refine kerr_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [Fin.sum_univ_four, kerrBLMatrix_apply, kerrBLAlphaComp_apply, kerrBLAlphaCov_apply,
      mul_zero, zero_mul, add_zero, zero_add]
  · field_simp [hr.ne', hrs, hd]; rw [kerrRhoSq_apply, kerrDelta_apply, hc]; ring
  · field_simp [hr.ne']
  · rw [kerrSigmaSq_eq]; field_simp [hr.ne', hrs, hd, hs]
    rw [kerrRhoSq_apply, kerrDelta_apply, hc]; ring

/-- Inner product pairings with $l$, $s$, and $\alpha$ in coordinates. -/
theorem kerrBL_g_coord_l (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : U) (v : TangentSpace 𝓘(ℝ, E4) x) :
    kerrBLMetricOn U M a hU x (kerrBLLOn U M a hU f hf x) v =
      ∑ k : Fin 4, tangentCoordEquiv U x v k * kerrBLLCov M a f k x.1 := by
  rw [(kerrBLMetricOn U M a hU).apply_comm, kerrBLMetricOn_def, kerrBLLOn_def,
    kerr_g_vec_cov _ _ _ _ fun _ hy' k ↦ kerrBLL_cov M a f (hU hy') k]
theorem kerrBL_g_coord_s (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    (x : U) (v : TangentSpace 𝓘(ℝ, E4) x) : kerrBLMetricOn U M a hU x v (kerrBLSOn U M a hU x) =
    tangentCoordEquiv U x v 2 * Real.sqrt (kerrRhoSq a x.1) := by
  rw [kerrBLMetricOn_def, kerrBLSOn_def,
    kerr_g_vec_cov _ _ _ _ fun _ hy' k ↦ kerrBLS_cov M a (hU hy') k]; simp
theorem kerrBL_g_coord_alpha (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    (x : U) (v : TangentSpace 𝓘(ℝ, E4) x) :
    kerrBLMetricOn U M a hU x v (kerrBLAlphaOn U M a hU x) =
      tangentCoordEquiv U x v 1 * kerrBLAlphaCov M a 1 x.1 +
        tangentCoordEquiv U x v 3 * kerrBLAlphaCov M a 3 x.1 := by
  rw [kerrBLMetricOn_def, kerrBLAlphaOn_def,
    kerr_g_vec_cov _ _ _ _ fun _ hy' k ↦ kerrBLAlpha_cov M a (hU hy') k]; simp [Fin.sum_univ_four]

private theorem kerrBLL_null_sum (M a : ℝ) (f : ℝ → ℝ) {y : E4} (hy : y ∈ kerrBLDomain M a) :
    (∑ k : Fin 4, kerrBLLComp M a f k y * kerrBLLCov M a f k y) = 0 := by
  have hr := (kerrRhoSq_pos_of_mem hy).ne'; have hd := hy.2.2.1.ne'
  simp only [Fin.sum_univ_four, kerrBLLComp_apply, kerrBLLCov_apply]; field_simp [hr, hd]
  rw [kerrXl_apply, Real.sq_sqrt hy.2.2.2.1.le, kerrXlDiscr_apply, kerrRhoSq_apply,
    kerrDelta_apply, Real.cos_sq' (y 2)]; ring

/-- Screen orthonormality and null-orthogonality of $(l, s, \alpha)$ for any smooth $f$. -/
theorem kerrBL_screen_orthonormal (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : U) :
    let g := kerrBLMetricOn U M a hU; let l := kerrBLLOn U M a hU f hf
    let s := kerrBLSOn U M a hU; let α := kerrBLAlphaOn U M a hU
    g x (l x) (l x) = 0 ∧ g x (s x) (s x) = 1 ∧ g x (α x) (α x) = 1 ∧
      g x (l x) (s x) = 0 ∧ g x (l x) (α x) = 0 ∧ g x (s x) (α x) = 0 := by
  have hy := hU x.2; have hr := kerrRhoSq_pos_of_mem hy; have hrs := Real.sqrt_ne_zero'.mpr hr
  have hd := hy.2.2.1.ne'; have hs := (sin_pos_of_mem_kerrBLDomain hy).ne'
  refine ⟨by rw [kerrBL_g_coord_l]; simp only [kerrBLLOn_coord]; exact kerrBLL_null_sum M a f hy,
    by rw [kerrBL_g_coord_s, kerrBLSOn_coord, kerrBLSComp_apply]; simp only [↓reduceIte]
       field_simp [hrs],
    ?_, by rw [kerrBL_g_coord_s, kerrBLLOn_coord, kerrBLLComp_apply, zero_mul],
    by rw [kerrBL_g_coord_alpha, kerrBLLOn_coord, kerrBLLOn_coord]; simp only [kerrBLLComp_apply,
      kerrBLAlphaCov_apply]; field_simp [hr.ne', hrs, hd]; ring,
    by rw [kerrBL_g_coord_alpha, kerrBLSOn_coord, kerrBLSOn_coord, kerrBLSComp_apply]; simp⟩
  rw [kerrBL_g_coord_alpha, kerrBLAlphaOn_coord, kerrBLAlphaOn_coord]
  simp only [kerrBLAlphaComp_apply, kerrBLAlphaCov_apply]; field_simp [hr.ne', hrs, hd, hs]
  rw [kerrXl_apply, Real.sq_sqrt hy.2.2.2.1.le, kerrXlDiscr_apply, Real.sq_sqrt hr.le,
    kerrRhoSq_apply, kerrDelta_apply, Real.cos_sq' (x.1 2)]; ring

/-- Complete smooth null tetrad `(s, l, α, n)` in Kerr Boyer--Lindquist coordinates on `U`. -/
theorem kerrBL_orthonormal (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hf0 : ∀ y ∈ U, f (y 2) ≠ 0) :
    IsNullTetrad (kerrBLMetricOn U M a hU) (kerrBLSOn U M a hU) (kerrBLLOn U M a hU f hf)
      (kerrBLAlphaOn U M a hU) (kerrBLNOn U M a hU f hf hf0) := by
  rw [isNullTetrad_iff]; intro x
  obtain ⟨hll, hss, hαα, hls, hlα, hsα⟩ := kerrBL_screen_orthonormal U M a hU f hf x
  have hn_eq : kerrBLNOn U M a hU f hf hf0 x = (-(f (x.1 2))⁻¹) • coordVec U 0 x +
      (kerrBLMatrix M a x.1 0 0 / (2 * f (x.1 2) ^ 2)) • kerrBLLOn U M a hU f hf x := by
    apply (tangentCoordEquiv U x).injective; ext j
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, kerrBLNOn,
      mkCoordVecField_apply, kerrBLNComp_apply, coordVec_apply, kerrBLLOn_coord]
    fin_cases j <;> simp
  exact kerr_tetrad_complete (kerrBLMetricOn U M a hU) (hf0 x.1 x.2) hn_eq hll hss hαα hls hlα
    hsα (by rw [kerrBLMetricOn_apply]; simp [coordVec_apply])
    (by rw [(kerrBLMetricOn U M a hU).apply_comm, kerrBL_g_coord_l]; simp [coordVec_apply])
    (by rw [kerrBL_g_coord_s]; simp [coordVec_apply])
    (by rw [kerrBL_g_coord_alpha]; simp [coordVec_apply])
theorem kerrBL_isNullTetrad (M a : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ y ∈ kerrBLDomain M a, f (y 2) ≠ 0) : IsNullTetrad (kerrBLMetric M a) (kerrBLS M a)
      (kerrBLL M a f hf) (kerrBLAlpha M a) (kerrBLN M a f hf hf0) :=
  kerrBL_orthonormal (kerrBLDomain M a) M a Subset.rfl f hf hf0

/-- Kerr Boyer--Lindquist metric has Lorentzian signature `(3, 1)` on `U` and `kerrBLDomain`. -/
theorem kerrBLMetricOn_isLorentzianMetric (U : Opens E4) (M a : ℝ)
    (hU : (U : Set E4) ⊆ kerrBLDomain M a) : IsLorentzianMetric 3 (kerrBLMetricOn U M a hU) := by
  set g := kerrBLMetricOn U M a hU; rw [isLorentzianMetric_iff]; intro x
  obtain ⟨hss, hαα, hnl, hll, hnn, hsl, hsα, hsn, hlα, hαn⟩ := (isNullTetrad_iff g _ _ _ _).mp
    (kerrBL_orthonormal U M a hU (fun _ ↦ 1) contDiff_const fun _ _ ↦ one_ne_zero) x
  set s := kerrBLSOn U M a hU x; set α := kerrBLAlphaOn U M a hU x
  set l := kerrBLLOn U M a hU (fun _ ↦ 1) contDiff_const x
  set n := kerrBLNOn U M a hU (fun _ ↦ 1) contDiff_const (fun _ _ ↦ one_ne_zero) x
  have hαs := (g.apply_comm x α s).trans hsα; have hns := (g.apply_comm x n s).trans hsn
  have hls := (g.apply_comm x l s).trans hsl; have hαl := (g.apply_comm x α l).trans hlα
  have hnα := (g.apply_comm x n α).trans hαn; have hln := (g.apply_comm x l n).trans hnl
  let B := (g x).toBilinForm
  have hle3 : 3 ≤ sigPos B.toQuadraticMap := by
    simpa using B.card_le_sigPos_toQuadraticMap_of_iIsOrtho (v := ![s, α, n - l])
      (fun i j hij ↦ by change B _ _ = 0; fin_cases i <;> fin_cases j <;> dsimp [B] <;>
        first | exact (hij rfl).elim | exact hsα | exact hαs |
          { simp only [map_sub, sub_apply]; linarith })
      (fun i ↦ by change 0 < g x _ _; fin_cases i <;> dsimp <;>
        first | linarith | { simp only [map_sub, sub_apply]; linarith })
  have hle1 : 1 ≤ sigNeg B.toQuadraticMap := by
    simpa using B.card_le_sigNeg_toQuadraticMap_of_iIsOrtho (v := ![n + l])
      (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim) fun i ↦ by
        fin_cases i; change g x (n + l) (n + l) < 0; simp only [map_add, add_apply]; linarith
  have hndQ : B.toQuadraticMap.Nondegenerate :=
    QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr <|
      (Submodule.eq_bot_iff _).mpr fun v hv ↦ (g.nondegenerate x).1 v fun w ↦ by
        have hw : B.toQuadraticMap.polarBilin v w = 0 := by rw [hv.2]; rfl
        rw [QuadraticMap.polarBilin_apply_apply] at hw
        simp only [QuadraticMap.polar, LinearMap.BilinMap.toQuadraticMap_apply, map_add,
          LinearMap.add_apply] at hw
        have hsym : B w v = B v w := g.apply_comm x w v; linarith
  have hsum : sigPos B.toQuadraticMap + sigNeg B.toQuadraticMap = 4 := by
    rw [QuadraticForm.sigPos_add_sigNeg_of_nondegenerate B.toQuadraticMap hndQ,
      TauCeti.finrank_tangentSpace, finrank_euclideanSpace, Fintype.card_fin]
  exact Prod.ext (by rw [g.signature_fst]; change sigPos B.toQuadraticMap = 3; omega)
    (by rw [g.signature_snd]; change sigNeg B.toQuadraticMap = 1; omega)
theorem kerrBLMetric_isLorentzianMetric (M a : ℝ) : IsLorentzianMetric 3 (kerrBLMetric M a) :=
  kerrBLMetricOn_isLorentzianMetric (kerrBLDomain M a) M a Subset.rfl

/-- Coordinate partial derivatives of $\rho^2$, $\Delta$, and $X_l$. -/
theorem kerrRhoSq_hasDerivAt_r (a : ℝ) (x : E4) :
    HasDerivAt (fun t : ℝ ↦ kerrRhoSq a (x + t • EuclideanSpace.single 1 (1 : ℝ))) (2 * x 1) 0 :=
  kerr_hd_coord 1 (φ := fun r ↦ r ^ 2 + a ^ 2 * Real.cos (x 2) ^ 2) _ (fun _ ↦ by simp)
    ((((hasDerivAt_id' (x 1)).pow 2).add_const _).congr_deriv (by ring))
theorem kerrRhoSq_hasDerivAt_theta (a : ℝ) (x : E4) :
    HasDerivAt (fun t : ℝ ↦ kerrRhoSq a (x + t • EuclideanSpace.single 2 (1 : ℝ)))
      (-2 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)) 0 :=
  kerr_hd_coord 2 (φ := fun θ ↦ (x 1) ^ 2 + a ^ 2 * Real.cos θ ^ 2) _ (fun _ ↦ by simp)
    ((((((Real.hasDerivAt_cos (x 2)).pow 2).const_mul (a ^ 2)).const_add _)).congr_deriv (by ring))
theorem kerrDelta_hasDerivAt_r (M a : ℝ) (x : E4) :
    HasDerivAt (fun t : ℝ ↦ kerrDelta M a (x + t • EuclideanSpace.single 1 (1 : ℝ)))
      (2 * x 1 - 2 * M) 0 :=
  kerr_hd_coord 1 (φ := fun r ↦ r ^ 2 - 2 * M * r + a ^ 2) _ (fun _ ↦ by simp)
    ((((((hasDerivAt_id' (x 1)).pow 2).sub ((hasDerivAt_id' (x 1)).const_mul _)).add_const
      _)).congr_deriv (by ring))
theorem kerrXl_hasDerivAt_r {M a : ℝ} {x : E4} (hx : x ∈ kerrBLDomain M a) :
    HasDerivAt (fun t : ℝ ↦ kerrXl M a (x + t • EuclideanSpace.single 1 (1 : ℝ)))
      ((2 * x 1 * kerrRhoSq a x + 4 * M * a ^ 2 * Real.sin (x 2) ^ 2) / kerrXl M a x) 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ kerrXlDiscr M a (x + t • EuclideanSpace.single 1 (1 : ℝ)))
      (4 * x 1 * kerrRhoSq a x + 8 * M * a ^ 2 * Real.sin (x 2) ^ 2) 0 :=
    ((((kerrRhoSq_hasDerivAt_r a x).pow 2).add ((((hasDerivAt_id' (0 : ℝ)).const_add
      (x 1)).const_mul (8 * M * a ^ 2)).mul_const (Real.sin (x 2) ^ 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [kerrXlDiscr_apply])).congr_deriv
      (by simp only [zero_smul, add_zero]; ring)
  exact ((Real.hasDerivAt_sqrt hx.2.2.2.1.ne').comp_of_eq 0 hd (by simp)).congr_deriv
    (by rw [kerrXl_apply]; ring)
theorem kerrXl_hasDerivAt_theta {M a : ℝ} {x : E4} (hx : x ∈ kerrBLDomain M a) :
    HasDerivAt (fun t : ℝ ↦ kerrXl M a (x + t • EuclideanSpace.single 2 (1 : ℝ)))
      (-2 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2) *
        (kerrRhoSq a x - 4 * M * x 1) / kerrXl M a x) 0 := by
  have hs := kerr_hd_coord 2 (F := fun y : E4 ↦ Real.sin (y 2)) (Real.cos (x 2))
    (fun _ ↦ by simp) (Real.hasDerivAt_sin (x 2))
  have hd : HasDerivAt (fun t : ℝ ↦ kerrXlDiscr M a (x + t • EuclideanSpace.single 2 (1 : ℝ)))
      (-4 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2) * (kerrRhoSq a x - 4 * M * x 1)) 0 :=
    ((((kerrRhoSq_hasDerivAt_theta a x).pow 2).add
      ((hs.pow 2).const_mul (8 * M * a ^ 2 * x 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [kerrXlDiscr_apply])).congr_deriv
      (by simp only [zero_smul, add_zero]; ring)
  exact ((Real.hasDerivAt_sqrt hx.2.2.2.1.ne').comp_of_eq 0 hd (by simp)).congr_deriv
    (by rw [kerrXl_apply]; ring)

/-- On any `U ⊆ kerrBLDomain M a`, `kerrBLLOn U M a hU f hf` is an affinely parameterized null
geodesic congruence for any smooth nonvanishing `f : ℝ → ℝ`. -/
theorem kerrBLLOn_isNullGeodesicField (U : Opens E4) (M a : ℝ)
    (hU : (U : Set E4) ⊆ kerrBLDomain M a) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ y ∈ U, f (y 2) ≠ 0) :
    IsNullGeodesicField (kerrBLMetricOn U M a hU) (kerrBLLOn U M a hU f hf) := by
  rw [isNullGeodesicField_iff]; intro x; have hy := hU x.2
  have hr := kerrRhoSq_pos_of_mem hy; have hd := hy.2.2.1; have hxl := kerrXl_pos_of_mem hy
  refine ⟨(kerrBL_screen_orthonormal U M a hU f hf x).1, fun h0 ↦ ?_, ?_⟩
  · have h1 : tangentCoordEquiv U x (kerrBLLOn U M a hU f hf x) 1 = 0 := by rw [h0, map_zero]; rfl
    rw [kerrBLLOn_coord, kerrBLLComp_apply] at h1
    exact (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (hf0 x.1 x.2) hr.ne')) hxl.ne') h1
  · have hcov1 : ContDiffOn ℝ ∞ (kerrBLLCov M a f 1) U :=
      ((kerrXl_contDiffOn M a hU).neg.mul (hf.contDiffOn.comp (kerr_cd_coord 2)
        (mapsTo_univ _ _))).div (kerrDelta_contDiffOn M a) fun _ hy' ↦ (hU hy').2.2.1.ne'
    obtain ⟨dlc11, hdlc11, -⟩ := kerr_hd_line hcov1 x 1
    have hf_d := kerr_hd_coord 2 (F := fun y : E4 ↦ f (y 2)) (deriv f (x.1 2))
      (fun _ ↦ by simp) (hf.contDiffAt.differentiableAt (by simp)).hasDerivAt
    have hs2 := kerr_hd_coord 2 (F := fun y : E4 ↦ Real.sin (y 2) ^ 2)
      (2 * Real.sin (x.1 2) * Real.cos (x.1 2)) (fun _ ↦ by simp)
      (((Real.hasDerivAt_sin (x.1 2)).pow 2).congr_deriv (by ring))
    let df2 := deriv f (x.1 2)
    let dXl2 := -2 * a ^ 2 * Real.sin (x.1 2) * Real.cos (x.1 2) *
      (kerrRhoSq a x.1 - 4 * M * x.1 1) / kerrXl M a x.1
    let dlc12 := -(dXl2 * f (x.1 2) + kerrXl M a x.1 * df2) / kerrDelta M a x.1
    let dlc32 :=
      a * (df2 * Real.sin (x.1 2) ^ 2 + 2 * f (x.1 2) * Real.sin (x.1 2) * Real.cos (x.1 2))
    let dlc : Fin 4 → Fin 4 → ℝ := fun k p ↦ match k, p with
      | 0, 2 => df2 | 1, 1 => dlc11 | 1, 2 => dlc12 | 3, 2 => dlc32 | _, _ => 0
    have hdl12 : HasDerivAt (fun t : ℝ ↦
        kerrBLLCov M a f 1 (x.1 + t • EuclideanSpace.single 2 (1 : ℝ))) dlc12 0 :=
      (((kerrXl_hasDerivAt_theta hy).mul hf_d).neg.div_const (kerrDelta M a x.1)
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
          simp [kerrBLLCov_apply, kerrDelta_apply])).congr_deriv
        (by simp only [zero_smul, add_zero, dlc12, dXl2, df2])
    have hdl32 : HasDerivAt (fun t : ℝ ↦
        kerrBLLCov M a f 3 (x.1 + t • EuclideanSpace.single 2 (1 : ℝ))) dlc32 0 :=
      (((hf_d.mul hs2).const_mul a).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        simp [kerrBLLCov_apply, mul_assoc])).congr_deriv
        (by simp only [dlc32, df2, zero_smul, add_zero]; ring)
    refine kerr_lc_self_zero_of_orthCurl U (kerrBLMatrix M a) (kerrBLMatrix_contDiffOn U M a hU)
      (fun y _ ↦ kerrBLMatrix_isSymm M a y) (fun _ hy' ↦ kerrBLMatrix_det_ne_zero M a (hU hy'))
      (kerrBLLComp_contDiffOn M a hU hf) (kerrBLLCov M a f)
      (fun _ hy' k ↦ kerrBLL_cov M a f (hU hy') k) (fun _ hy' ↦ kerrBLL_null_sum M a f (hU hy'))
      x (dlc := dlc) ?_ ?_
    · intro k p; fin_cases k <;> fin_cases p <;> dsimp only [dlc]
      all_goals first | exact hf_d | exact hdlc11 | exact hdl12 | exact hdl32 |
        exact kerr_hd_const fun _ ↦ by
          simp [kerrBLLCov_apply, kerrXl, kerrXlDiscr, kerrRhoSq, kerrDelta]
    · intro k; revert k; refine kerr_fin4 ?_ ?_ ?_ ?_ <;> simp only [Fin.sum_univ_four, dlc,
        kerrBLLComp_apply, zero_mul, add_zero, sub_self, mul_zero]
      simp only [dlc12, dlc32, dXl2]; field_simp [hr.ne', hd.ne', hxl.ne']
      rw [kerrXl_apply, Real.sq_sqrt hy.2.2.2.1.le, kerrXlDiscr_apply, kerrRhoSq_apply,
        kerrDelta_apply, Real.cos_sq' (x.1 2)]; ring
theorem kerrBLL_isNullGeodesicField (M a : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ y ∈ kerrBLDomain M a, f (y 2) ≠ 0) :
    IsNullGeodesicField (kerrBLMetric M a) (kerrBLL M a f hf) :=
  kerrBLLOn_isNullGeodesicField (kerrBLDomain M a) M a Subset.rfl f hf hf0

/-- Genuine counterexample to the printed $\alpha$ formula at
$M = 1, a = 1, (t, r, \theta, \varphi) = (0, 3, \pi/6, 0), f \equiv 1$: `kerrBLAlphaPrinted`
fails both `g(l, α_prt) = 0` and `g(α_prt, α_prt) = 1`. -/
theorem errata_kerr_printed_alpha_not_orthonormal :
    ∃ x₀ : kerrBLDomain 1 1, x₀.1 = kerrPt 0 3 (Real.pi / 6) 0 ∧
      kerrBLMetric 1 1 x₀ (kerrBLL 1 1 (fun _ ↦ 1) contDiff_const x₀)
        (kerrBLAlphaPrinted 1 1 x₀) ≠ 0 ∧
      kerrBLMetric 1 1 x₀ (kerrBLAlphaPrinted 1 1 x₀) (kerrBLAlphaPrinted 1 1 x₀) ≠ 1 := by
  let x₀ : kerrBLDomain 1 1 := ⟨kerrPt 0 3 (Real.pi / 6) 0, mem_kerrBLDomain_ray zero_le_one
    (by norm_num) (by norm_num) ⟨by positivity, by linarith [Real.pi_pos]⟩⟩
  have hx1 : x₀.1 1 = 3 := rfl; have hx2 : x₀.1 2 = Real.pi / 6 := rfl
  have hsv : Real.sin (x₀.1 2) = 1 / 2 := by rw [hx2, Real.sin_pi_div_six]
  have hs2 : Real.sin (x₀.1 2) ^ 2 = 1 / 4 := by rw [hsv]; norm_num
  have hrho : kerrRhoSq 1 x₀.1 = 39 / 4 := by
    rw [kerrRhoSq_apply, hx1, Real.cos_sq', hs2]; norm_num
  have hdel : kerrDelta 1 1 x₀.1 = 4 := by rw [kerrDelta_apply, hx1]; norm_num
  have hsig : kerrSigmaSq 1 1 x₀.1 = 99 := by rw [kerrSigmaSq_apply, hx1, hdel, hs2]; norm_num
  have hxa_sq : kerrXa 1 1 x₀.1 ^ 2 = 1569 / 16 := by
    rw [kerrXa_apply, Real.sq_sqrt x₀.2.2.2.2.2.le, kerrXaDiscr_apply, hrho, hx1, hs2]; norm_num
  have hsr : 0 < Real.sqrt (kerrRhoSq 1 x₀.1) := Real.sqrt_pos.mpr (by rw [hrho]; norm_num)
  have hprt : ∀ j, tangentCoordEquiv (kerrBLDomain 1 1) x₀ (kerrBLAlphaPrinted 1 1 x₀) j =
      kerrBLAlphaPrintedComp 1 1 j x₀.1 := fun j ↦ mkCoordVecField_apply _ _ _ x₀ j
  refine ⟨x₀, rfl, ?_, ?_⟩
  · have h_pair : kerrBLMetric 1 1 x₀ (kerrBLL 1 1 (fun _ ↦ 1) contDiff_const x₀)
        (kerrBLAlphaPrinted 1 1 x₀) = ((33 / 32) * kerrXa 1 1 x₀.1 - (9 / 32) * kerrXl 1 1 x₀.1) /
          ((39 / 4) * Real.sqrt (kerrRhoSq 1 x₀.1)) := by
      rw [kerrBLMetric_def, kerrBLL_def, kerrBL_g_coord_l]; simp only [hprt, Fin.sum_univ_four,
        kerrBLAlphaPrintedComp, kerrBLLCov_apply, hx1, hrho, hdel, hsv]; field_simp [hsr.ne']; ring
    rw [h_pair]; refine ne_of_gt (div_pos ?_ (by positivity))
    have hxa_lo : (9 : ℝ) < kerrXa 1 1 x₀.1 :=
      Real.lt_sqrt_of_sq_lt (by rw [kerrXaDiscr_apply, hrho, hx1, hs2]; norm_num)
    have hxl_hi : kerrXl 1 1 x₀.1 < 11 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by rw [kerrXlDiscr_apply, hrho, hx1, hs2]; norm_num)
    nlinarith
  · have h_norm : kerrBLMetric 1 1 x₀ (kerrBLAlphaPrinted 1 1 x₀) (kerrBLAlphaPrinted 1 1 x₀) =
        2922723 / 3084588 := by
      rw [kerrBLMetric_apply]; simp only [hprt, Fin.sum_univ_four, kerrBLMatrix_apply,
        kerrBLAlphaPrintedComp, hx1, hrho, hdel, hsig, hsv]
      field_simp [hsr.ne']; ring_nf; rw [hxa_sq, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h_norm]; norm_num

end Papers.arxiv_2603_14046
end
