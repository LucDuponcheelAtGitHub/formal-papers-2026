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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2603_14046.KerrGeometry
public import Papers.arxiv_2603_14046.ShearAndCurrent

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Kerr Boyer--Lindquist Congruence, Equipartition, and Non-Involutivity (Example 2)

Formalization of Example 2 of Govind Menon and Rakshak Adhikari, *Further Results on Null and
Force-free Electromagnetic Fields* (`arXiv:2603.14046v1`, `Arxiv_macro.tex` lines 417--430):
* Pre-rotation involutivity of `(l, α)` (`kerrBL_g_br_alpha_l_s_eq_zero`,
  `kerrBL_l_alpha_involutive`).
* Exact covariant derivative projections `kerrBL_cov_s_s`, `kerrBL_cov_alpha_alpha`,
  `kerrBL_cov_diag_diff`, `kerrBL_cov_cross_sum`, and non-shear-freeness `kerrBL_not_shearFree`.
* Equipartition rotation domain `kerrBLRotDomain`, angle `kerrBLRotAngle`, equipartition theorem
  `kerrBL_rotated_equipartition`, and counterexample to the printed sign in Eq. (7) / line 423
  (`errata_kerr_printed_rotangle_not_equipartition`).
* Post-rotation non-vanishing shear (`kerrBL_rotated_shear_nonzero`), general non-involutivity
  (`kerrBL_rotated_not_both_involutive`), and explicit connected witness showing neither `(l, ŝ)`
  nor `(l, α̂)` is involutive (`kerrBL_neither_rotated_involutive_witness`).

All results hold under standard Lean axioms.
-/

public section

open Bundle Filter Lorentzian Module Set TopologicalSpace TauCeti TauCeti.Manifold VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology
noncomputable section

namespace Papers.arxiv_2603_14046

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "CoordVF(" U ")" => Cₛ^∞⟮𝓘(ℝ, E4); E4, fun x : U ↦ TangentSpace 𝓘(ℝ, E4) x⟯

/-! ### 1. Private Coordinate Bracket and Rotation Calculus Helpers -/

private theorem kerrEx_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by fin_cases i <;> assumption

private theorem kerrEx_dom {U : Opens E4} {M a : ℝ} (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    {y : E4} (hy : y ∈ (U : Set E4)) :
    0 < y 1 ∧ y 2 ∈ Set.Ioo 0 Real.pi ∧ 0 < kerrDelta M a y ∧
      0 < kerrXlDiscr M a y ∧ 0 < kerrXaDiscr M a y :=
  (mem_kerrBLDomain_iff M a y).mp (hU hy)

private theorem kerrEx_cd_coord (i : Fin 4) {s : Set E4} : ContDiffOn ℝ ∞ (fun y : E4 ↦ y i) s :=
  (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).contDiff.contDiffOn
private theorem kerrEx_cd_cos2 {s : Set E4} : ContDiffOn ℝ ∞ (fun y : E4 ↦ Real.cos (y 2)) s :=
  (Real.contDiff_cos (n := ∞)).contDiffOn.comp (kerrEx_cd_coord 2) (mapsTo_univ _ _)
private theorem kerrEx_cd_sin2 {s : Set E4} : ContDiffOn ℝ ∞ (fun y : E4 ↦ Real.sin (y 2)) s :=
  (Real.contDiff_sin (n := ∞)).contDiffOn.comp (kerrEx_cd_coord 2) (mapsTo_univ _ _)

private theorem kerrEx_hd_indep {F : E4 → ℝ} {y : E4} {p : Fin 4}
    (h : ∀ t : ℝ, F (y + t • EuclideanSpace.single p (1 : ℝ)) = F y) :
    HasDerivAt (fun t : ℝ ↦ F (y + t • EuclideanSpace.single p (1 : ℝ))) 0 0 :=
  (hasDerivAt_const (0 : ℝ) (F y)).congr_of_eventuallyEq (Filter.Eventually.of_forall h)

private theorem kerrEx_hd_coord (p : Fin 4) {F : E4 → ℝ} {φ : ℝ → ℝ} (d : ℝ) {x : E4}
    (hEq : ∀ t : ℝ, F (x + t • EuclideanSpace.single p (1 : ℝ)) = φ (x p + t))
    (hφ : HasDerivAt φ d (x p)) :
    HasDerivAt (fun t : ℝ ↦ F (x + t • EuclideanSpace.single p (1 : ℝ))) d 0 :=
  (((show x p + 0 = x p by ring) ▸ hφ).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (x p))
    |>.congr_deriv (mul_one d)).congr_of_eventuallyEq (Filter.Eventually.of_forall hEq)

private theorem kerrEx_hd_line {U : Opens E4} {F : E4 → ℝ} (hF : ContDiffOn ℝ ∞ F U) (x : U)
    (p : Fin 4) : ∃ d : ℝ,
      HasDerivAt (fun t : ℝ ↦ F (x.1 + t • EuclideanSpace.single p (1 : ℝ))) d 0 ∧
        DifferentiableAt ℝ F x.1 := by
  have hd := (hF.contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have hl := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single p (1 : ℝ)) |>.const_add
    x.1).congr_deriv (one_smul ℝ _)
  exact ⟨_, ((show x.1 + (0 : ℝ) • EuclideanSpace.single p (1 : ℝ) = x.1 by simp).symm ▸
    hd).hasFDerivAt.comp_hasDerivAt 0 hl, hd⟩

private theorem kerrEx_partials {U : Opens E4} {C : Fin 4 → E4 → ℝ}
    (hC : ∀ j, ContDiffOn ℝ ∞ (C j) U) (h2 : ∀ y, C 2 y = 0)
    (h0 : ∀ j (y : E4) (t : ℝ), C j (y + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = C j y)
    (h3 : ∀ j (y : E4) (t : ℝ), C j (y + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = C j y)
    (x : U) :
    ∃ d : Fin 4 → Fin 4 → ℝ,
      (∀ j i, HasDerivAt (fun t : ℝ ↦ C j (x.1 + t • EuclideanSpace.single i (1 : ℝ)))
        (d j i) 0) ∧ (∀ i, d 2 i = 0) ∧ (∀ j, d j 0 = 0 ∧ d j 3 = 0) := by
  choose d hd _ using fun j i ↦ kerrEx_hd_line (hC j) x i
  exact ⟨d, hd, fun i ↦ (hd 2 i).unique <| kerrEx_hd_indep fun t ↦ by simp [h2],
    fun j ↦ ⟨(hd j 0).unique <| kerrEx_hd_indep (h0 j x.1),
      (hd j 3).unique <| kerrEx_hd_indep (h3 j x.1)⟩⟩

private theorem kerrEx_deriv_two_dot {U : Opens E4} {u₁ u₂ v₁ v₂ : E4 → ℝ} {c : ℝ} {x : U}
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

private theorem kerrEx_g_lc_diag {U : Opens E4}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E4)) (M := U)) (l u : CoordVF(U))
    (huu : ∀ y : U, g y (u y) (u y) = 1) (x : U) :
    g x (g.leviCivitaConnection l x (u x)) (u x) = -g x (mlieBracket 𝓘(ℝ, E4) l u x) (u x) := by
  have htf := congrArg (fun v ↦ g x v (u x)) (leviCivita_torsionFree g l u x)
  rw [map_sub, sub_apply, g_leviCivita_self_eq_zero_of_const g u huu x (l x), zero_sub] at htf
  linarith

private theorem kerrEx_g_lc_cross {U : Opens E4}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E4)) (M := U)) (l u v : CoordVF(U))
    (huv : ∀ y : U, g y (u y) (v y) = 0) (x : U) :
    g x (g.leviCivitaConnection l x (u x)) (v x) + g x (g.leviCivitaConnection l x (v x)) (u x) =
      -(g x (mlieBracket 𝓘(ℝ, E4) l u x) (v x) + g x (mlieBracket 𝓘(ℝ, E4) l v x) (u x)) := by
  have h1 := congrArg (fun w ↦ g x w (v x)) (leviCivita_torsionFree g l u x)
  have h2 := congrArg (fun w ↦ g x w (u x)) (leviCivita_torsionFree g l v x)
  have hsum := g_leviCivita_add_symm_eq_zero_of_ortho g u v huv x (l x)
  rw [map_sub, sub_apply] at h1 h2; rw [g.apply_comm x (u x)] at hsum; linarith

private theorem kerrEx_br_coord_vecs {U : Opens E4} {xv yv : Fin 4 → E4 → ℝ}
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
  have hXp (a p) : X₀ p a = xv a p := by
    simp [X₀, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
  have hYp (a p) : Y₀ p a = yv a p := by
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

private theorem kerrEx_g_br_rotS_rotAlpha {U : Opens E4}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E4)) (M := U)) {s l α n : CoordVF(U)}
    (htet : IsNullTetrad g s l α n) (Θ : U → ℝ) (hΘ : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) ∞ Θ) (x : U) :
    g x (mlieBracket 𝓘(ℝ, E4) l (rotatedS s α Θ hΘ) x) (rotatedAlpha s α Θ hΘ x) =
      mvfderiv 𝓘(ℝ, E4) Θ x (l x) +
        Real.cos (Θ x) * Real.sin (Θ x) *
          (g x (mlieBracket 𝓘(ℝ, E4) l α x) (α x) - g x (mlieBracket 𝓘(ℝ, E4) l s x) (s x)) +
        Real.cos (Θ x) ^ 2 * g x (mlieBracket 𝓘(ℝ, E4) l s x) (α x) -
        Real.sin (Θ x) ^ 2 * g x (mlieBracket 𝓘(ℝ, E4) l α x) (s x) := by
  have hΘd := (hΘ.mdifferentiable (by simp)).mdifferentiableAt (x := x)
  have hdc : mvfderiv 𝓘(ℝ, E4) (fun y ↦ Real.cos (Θ y)) x (l x) =
      -Real.sin (Θ x) * mvfderiv 𝓘(ℝ, E4) Θ x (l x) := by
    change mvfderiv 𝓘(ℝ, E4) (Real.cos ∘ Θ) x (l x) = _
    rw [mvfderiv_scalar_comp hΘd Real.differentiableAt_cos, smul_apply, Real.deriv_cos, smul_eq_mul]
  have hdsn : mvfderiv 𝓘(ℝ, E4) (fun y ↦ Real.sin (Θ y)) x (l x) =
      Real.cos (Θ x) * mvfderiv 𝓘(ℝ, E4) Θ x (l x) := by
    change mvfderiv 𝓘(ℝ, E4) (Real.sin ∘ Θ) x (l x) = _
    rw [mvfderiv_scalar_comp hΘd Real.differentiableAt_sin, smul_apply, Real.deriv_sin, smul_eq_mul]
  rw [g_mlieBracket_rotated_alpha_raw g htet Θ hΘ x, hdc, hdsn]
  linear_combination mvfderiv 𝓘(ℝ, E4) Θ x (l x) * Real.sin_sq_add_cos_sq (Θ x)

private theorem kerrEx_g_br_rotAlpha_rotS {U : Opens E4}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E4)) (M := U)) {s l α n : CoordVF(U)}
    (htet : IsNullTetrad g s l α n) (Θ : U → ℝ) (hΘ : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) ∞ Θ) (x : U) :
    g x (mlieBracket 𝓘(ℝ, E4) l (rotatedAlpha s α Θ hΘ) x) (rotatedS s α Θ hΘ x) =
      -mvfderiv 𝓘(ℝ, E4) Θ x (l x) +
        Real.cos (Θ x) * Real.sin (Θ x) *
          (g x (mlieBracket 𝓘(ℝ, E4) l α x) (α x) - g x (mlieBracket 𝓘(ℝ, E4) l s x) (s x)) -
        Real.sin (Θ x) ^ 2 * g x (mlieBracket 𝓘(ℝ, E4) l s x) (α x) +
        Real.cos (Θ x) ^ 2 * g x (mlieBracket 𝓘(ℝ, E4) l α x) (s x) := by
  let Θ' : U → ℝ := fun y ↦ Θ y + Real.pi / 2
  have hΘ' : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) ∞ Θ' := hΘ.add contMDiff_const
  have hs' : rotatedS s α Θ' hΘ' = rotatedAlpha s α Θ hΘ := ContMDiffSection.ext fun y ↦ by
    simp only [rotatedS_apply, rotatedAlpha_apply, Θ', Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two]
  have ha' : rotatedAlpha s α Θ' hΘ' x = -rotatedS s α Θ hΘ x := by
    simp only [rotatedAlpha_apply, rotatedS_apply, Θ', Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two]; module
  have hd' : mvfderiv 𝓘(ℝ, E4) Θ' x (l x) = mvfderiv 𝓘(ℝ, E4) Θ x (l x) := by
    have hφ : DifferentiableAt ℝ (fun t : ℝ ↦ t + Real.pi / 2) (Θ x) :=
      differentiableAt_id.add_const _
    change mvfderiv 𝓘(ℝ, E4) ((fun t : ℝ ↦ t + Real.pi / 2) ∘ Θ) x (l x) = _
    rw [mvfderiv_scalar_comp ((hΘ.mdifferentiable (by simp)).mdifferentiableAt) hφ, smul_apply,
      ((hasDerivAt_id' (Θ x)).add_const (Real.pi / 2)).deriv, one_smul]
  have hraw := kerrEx_g_br_rotS_rotAlpha g htet Θ' hΘ' x
  rw [hs', ha', map_neg, hd'] at hraw
  dsimp only [Θ'] at hraw
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at hraw
  linear_combination -hraw

private theorem kerrEx_not_mem_span_pair_ortho {U : Opens E4}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E4)) (M := U)) {x : U}
    {v u₁ u₂ n : TangentSpace 𝓘(ℝ, E4) x}
    (h1 : g x u₁ n = 0) (h2 : g x u₂ n = 0) (hne : g x v n ≠ 0) :
    v ∉ Submodule.span ℝ ({u₁, u₂} : Set (TangentSpace 𝓘(ℝ, E4) x)) := by
  intro hm; obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hm
  apply hne; rw [← hc, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, h1, h2]; ring

private theorem kerrEx_halfArctan_cd {U : Opens E4} (a c₁ c₂ : ℝ)
    (hden : ∀ y ∈ (U : Set E4), 4 * a * y 1 * Real.cos (y 2) ≠ 0) :
    ContDiffOn ℝ ∞ (fun y : E4 ↦ (1 / 2 : ℝ) * Real.arctan
      ((c₁ * (y 1) ^ 2 + c₂ * Real.cos (y 2) ^ 2) / (4 * a * y 1 * Real.cos (y 2)))) U :=
  contDiffOn_const.mul <| (Real.contDiff_arctan (n := ∞)).contDiffOn.comp
    (((contDiffOn_const.mul ((kerrEx_cd_coord 1).pow 2)).add
      (contDiffOn_const.mul (kerrEx_cd_cos2.pow 2))).div
      ((contDiffOn_const.mul (kerrEx_cd_coord 1)).mul kerrEx_cd_cos2)
      fun y hy ↦ by simpa [mul_assoc] using hden y hy)
    (mapsTo_univ _ _)

/-! ### 2. Exact Covariant Derivatives, Pre-Rotation Involutivity, and Non-Shear-Free Kerr -/

private theorem kerrBL_l_partials {U : Opens E4} (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : U) :
    ∃ dl : Fin 4 → Fin 4 → ℝ,
      (∀ j i, HasDerivAt
        (fun t : ℝ ↦ kerrBLLComp M a f j (x.1 + t • EuclideanSpace.single i (1 : ℝ)))
        (dl j i) 0) ∧ (∀ i, dl 2 i = 0) ∧ (∀ j, dl j 0 = 0 ∧ dl j 3 = 0) :=
  kerrEx_partials (kerrBLLComp_contDiffOn M a hU hf) (fun _ ↦ by simp [kerrBLLComp_apply])
    (fun j y t ↦ by fin_cases j <;> simp [kerrBLLComp_apply])
    (fun j y t ↦ by fin_cases j <;> simp [kerrBLLComp_apply]) x

private theorem kerrBL_alpha_partials {U : Opens E4} (M a : ℝ)
    (hU : (U : Set E4) ⊆ kerrBLDomain M a) (x : U) :
    ∃ da : Fin 4 → Fin 4 → ℝ,
      (∀ j i, HasDerivAt
        (fun t : ℝ ↦ kerrBLAlphaComp M a j (x.1 + t • EuclideanSpace.single i (1 : ℝ)))
        (da j i) 0) ∧ (∀ i, da 2 i = 0) ∧ (∀ j, da j 0 = 0 ∧ da j 3 = 0) :=
  kerrEx_partials (kerrBLAlphaComp_contDiffOn M a hU) (fun _ ↦ by simp [kerrBLAlphaComp_apply])
    (fun j y t ↦ by fin_cases j <;> simp [kerrBLAlphaComp_apply])
    (fun j y t ↦ by fin_cases j <;> simp [kerrBLAlphaComp_apply]) x

private theorem kerrBL_alphaCov_contDiffOn {U : Opens E4} (M a : ℝ)
    (hU : (U : Set E4) ⊆ kerrBLDomain M a) (k : Fin 4) :
    ContDiffOn ℝ ∞ (kerrBLAlphaCov M a k) U := by
  have hr := kerrRhoSq_contDiffOn a (s := U); have hd := kerrDelta_contDiffOn M a (s := U)
  have hrs := hr.sqrt fun _ hy ↦ (kerrRhoSq_pos_of_mem (hU hy)).ne'
  have h1 : ContDiffOn ℝ ∞ (kerrBLAlphaCov M a 1) U :=
    (((((contDiffOn_const (c := a)).mul kerrEx_cd_sin2).mul
        (hr.sub ((contDiffOn_const (c := 4 * M)).mul (kerrEx_cd_coord 1)))).neg.div (hrs.mul hd)
      fun _ hy ↦ mul_ne_zero (Real.sqrt_pos.mpr (kerrRhoSq_pos_of_mem (hU hy))).ne'
        (kerrEx_dom hU hy).2.2.1.ne').congr fun _ _ ↦ by simp [kerrBLAlphaCov_apply])
  have h3 : ContDiffOn ℝ ∞ (kerrBLAlphaCov M a 3) U :=
    ((((kerrXl_contDiffOn M a hU).mul kerrEx_cd_sin2).neg.div hrs fun _ hy ↦
      (Real.sqrt_pos.mpr (kerrRhoSq_pos_of_mem (hU hy))).ne').congr fun _ _ ↦ by
        simp [kerrBLAlphaCov_apply])
  revert k; refine kerrEx_fin4 ?_ h1 ?_ h3 <;>
    exact (contDiffOn_const (c := (0 : ℝ))).congr fun _ _ ↦ by simp [kerrBLAlphaCov_apply]

/-- Orthogonal bracket vanishing $g([l, \alpha], s) = 0$ prior to screen rotation. -/
theorem kerrBL_g_br_alpha_l_s_eq_zero (U : Opens E4) (M a : ℝ)
    (hU : (U : Set E4) ⊆ kerrBLDomain M a) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : U) :
    kerrBLMetricOn U M a hU x
      (mlieBracket 𝓘(ℝ, E4) (kerrBLLOn U M a hU f hf) (kerrBLAlphaOn U M a hU) x)
      (kerrBLSOn U M a hU x) = 0 := by
  obtain ⟨dl, hdl, hdl2, _⟩ := kerrBL_l_partials M a hU f hf x
  obtain ⟨da, hda, hda2, _⟩ := kerrBL_alpha_partials M a hU x
  rw [kerrBL_g_coord_s, kerrBLLOn_def, kerrBLAlphaOn_def,
    kerrEx_br_coord_vecs (kerrBLLComp_contDiffOn M a hU hf) (kerrBLAlphaComp_contDiffOn M a hU)
      x hdl hda 2]
  simp [kerrBLLComp_apply, kerrBLAlphaComp_apply, hdl2, hda2]

/-- Pre-rotation involutivity of $\mathrm{span}_{\mathbb{R}}\{l, \alpha\}$ on any
`U ⊆ kerrBLDomain`. -/
theorem kerrBL_l_alpha_involutive (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hf0 : ∀ y ∈ U, f (y 2) ≠ 0) :
    IsInvolutiveDistribution 𝓘(ℝ, E4)
      (fun x : U ↦ Submodule.span ℝ {kerrBLLOn U M a hU f hf x, kerrBLAlphaOn U M a hU x}) := by
  let g := kerrBLMetricOn U M a hU; let l := kerrBLLOn U M a hU f hf
  let s := kerrBLSOn U M a hU; let α := kerrBLAlphaOn U M a hU
  let n := kerrBLNOn U M a hU f hf hf0
  change IsInvolutiveDistribution 𝓘(ℝ, E4) (fun x : U ↦ Submodule.span ℝ {l x, α x})
  have htet : IsNullTetrad g s l α n := kerrBL_orthonormal U M a hU f hf hf0
  have hgeod : IsNullGeodesicField g l := kerrBLLOn_isNullGeodesicField U M a hU f hf hf0
  have htet' := (isNullTetrad_iff g s l α n).mp htet
  have htet_alt : IsNullTetrad g α l (-s) n := (isNullTetrad_iff g α l (-s) n).mpr fun x ↦ by
    obtain ⟨hss, hαα, hnl, hll, hnn, hsl, hsα, hsn, hlα, hαn⟩ := htet' x
    refine ⟨hαα, ?_, hnl, hll, hnn, (g.apply_comm x (α x) (l x)).trans hlα, ?_, hαn, ?_, ?_⟩ <;>
      simp [g.apply_comm x (α x) (s x), g.apply_comm x (l x) (s x), hsα, hsl, hsn, hss]
  rw [isInvolutiveDistribution_of_isNullTetrad_iff g htet_alt (fun x ↦ by rw [Set.pair_comm])]
  intro x; have hexp := tetrad_expand g
    (by rw [finrank_euclideanSpace, Fintype.card_fin]) htet x (mlieBracket 𝓘(ℝ, E4) l α x)
  have hl0 : g x (mlieBracket 𝓘(ℝ, E4) l α x) (l x) = 0 :=
    g_mlieBracket_null_eq_zero g l α (fun y ↦ (htet' y).2.2.2.1)
      (fun y ↦ ((isNullGeodesicField_iff g l).mp hgeod y).2.2)
      (fun y ↦ (htet' y).2.2.2.2.2.2.2.2.1) x
  have hs0 : g x (mlieBracket 𝓘(ℝ, E4) l α x) (s x) = 0 :=
    kerrBL_g_br_alpha_l_s_eq_zero U M a hU f hf x
  simp only [hs0, hl0, zero_smul, zero_sub, sub_zero] at hexp; rw [hexp]
  exact Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.smul_mem _ _
    (Submodule.subset_span (by simp)))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Exact diagonal covariant derivative $g(\nabla_s l, s) = -f(\theta) r X_l / (\rho^2)^2$. -/
theorem kerrBL_cov_s_s (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : U) :
    let g := kerrBLMetricOn U M a hU; let l := kerrBLLOn U M a hU f hf
    let s := kerrBLSOn U M a hU
    g x (g.leviCivitaConnection l x (s x)) (s x) =
      -f (x.1 2) * x.1 1 * kerrXl M a x.1 / kerrRhoSq a x.1 ^ 2 := by
  dsimp only; have hr := kerrRhoSq_pos_of_mem (hU x.2); have hrs := Real.sqrt_ne_zero'.mpr hr
  have hr0 : kerrRhoSq a (x.1 + (0 : ℝ) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) ≠ 0 := by
    rw [zero_smul, add_zero]; exact hr.ne'
  have hrs0 : Real.sqrt (kerrRhoSq a (x.1 + (0 : ℝ) •
      EuclideanSpace.single (1 : Fin 4) (1 : ℝ))) ≠ 0 := by
    rw [zero_smul, add_zero]; exact hrs
  obtain ⟨dl, hdl, hdl2, _⟩ := kerrBL_l_partials M a hU f hf x
  choose ds hds _ using fun j i ↦ kerrEx_hd_line (kerrBLSComp_contDiffOn M a hU j) x i
  have hds20 : ds 2 0 = 0 := (hds 2 0).unique <| kerrEx_hd_indep fun t ↦ by simp [kerrBLSComp_apply]
  have hds23 : ds 2 3 = 0 := (hds 2 3).unique <| kerrEx_hd_indep fun t ↦ by simp [kerrBLSComp_apply]
  have hds21 : ds 2 1 = -(x.1 1) / (kerrRhoSq a x.1 * Real.sqrt (kerrRhoSq a x.1)) := by
    refine (hds 2 1).unique
      (((((kerrRhoSq_hasDerivAt_r a x.1).sqrt hr0).inv hrs0).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp [kerrBLSComp_apply])).congr_deriv ?_)
    simp only [zero_smul, add_zero]; field_simp [hrs, hr.ne']; rw [Real.sq_sqrt hr.le]
  rw [kerrEx_g_lc_diag _ _ _ (fun y ↦ (kerrBL_screen_orthonormal U M a hU f hf y).2.1) x,
    kerrBL_g_coord_s, kerrBLLOn_def, kerrBLSOn_def,
    kerrEx_br_coord_vecs (kerrBLLComp_contDiffOn M a hU hf) (kerrBLSComp_contDiffOn M a hU) x
      hdl hds 2]
  simp only [Fin.sum_univ_four, kerrBLLComp_apply, kerrBLSComp_apply, hdl2, hds20, hds23, hds21,
    zero_mul, mul_zero, sub_self, add_zero]
  field_simp [hr.ne', hrs]; ring

/-- Exact diagonal covariant derivative $g(\nabla_\alpha l, \alpha)$. -/
theorem kerrBL_cov_alpha_alpha (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : U) :
    let g := kerrBLMetricOn U M a hU; let l := kerrBLLOn U M a hU f hf
    let α := kerrBLAlphaOn U M a hU
    g x (g.leviCivitaConnection l x (α x)) (α x) =
      -f (x.1 2) * (x.1 1 * kerrRhoSq a x.1 ^ 2 +
        4 * M * a ^ 2 * Real.sin (x.1 2) ^ 2 * (a ^ 2 * Real.cos (x.1 2) ^ 2 - x.1 1 ^ 2)) /
        (kerrXl M a x.1 * kerrRhoSq a x.1 ^ 2) := by
  dsimp only; have hy := kerrEx_dom hU x.2; have hy' := hU x.2
  have hr := kerrRhoSq_pos_of_mem hy'; have hrs := Real.sqrt_ne_zero'.mpr hr
  have hr0 : kerrRhoSq a (x.1 + (0 : ℝ) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) ≠ 0 := by
    rw [zero_smul, add_zero]; exact hr.ne'
  have hrs0 : Real.sqrt (kerrRhoSq a (x.1 + (0 : ℝ) •
      EuclideanSpace.single (1 : Fin 4) (1 : ℝ))) ≠ 0 := by
    rw [zero_smul, add_zero]; exact hrs
  have hd := hy.2.2.1.ne'; have hs := (sin_pos_of_mem_kerrBLDomain hy').ne'
  have hxl := (kerrXl_pos_of_mem hy').ne'
  obtain ⟨dl, hdl, hdl2, hdl03⟩ := kerrBL_l_partials M a hU f hf x
  obtain ⟨da, hda, hda2, hda03⟩ := kerrBL_alpha_partials M a hU x
  obtain ⟨dac11, hdac11, _⟩ := kerrEx_hd_line (kerrBL_alphaCov_contDiffOn M a hU 1) x 1
  let dac31 := -Real.sin (x.1 2) *
    (x.1 1 * kerrRhoSq a x.1 ^ 2 +
      4 * M * a ^ 2 * Real.sin (x.1 2) ^ 2 * (a ^ 2 * Real.cos (x.1 2) ^ 2 - x.1 1 ^ 2)) /
    (kerrRhoSq a x.1 * Real.sqrt (kerrRhoSq a x.1) * kerrXl M a x.1)
  have hdac31 : HasDerivAt
      (fun t : ℝ ↦ kerrBLAlphaCov M a 3 (x.1 + t • EuclideanSpace.single 1 (1 : ℝ))) dac31 0 := by
    have hq := (kerrXl_hasDerivAt_r hy').div ((kerrRhoSq_hasDerivAt_r a x.1).sqrt hr0) hrs0
    refine ((hq.const_mul (-Real.sin (x.1 2))).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun t ↦ by simp [kerrBLAlphaCov_apply]; ring)).congr_deriv ?_
    simp only [zero_smul, add_zero, dac31]; field_simp [hr.ne', hrs, hxl]
    rw [Real.sq_sqrt hr.le, kerrXl_apply, Real.sq_sqrt hy.2.2.2.1.le, kerrXlDiscr_apply,
      kerrRhoSq_apply]; ring
  have ha_dot : da 1 1 * kerrBLAlphaCov M a 1 x.1 + da 3 1 * kerrBLAlphaCov M a 3 x.1 =
      -(kerrBLAlphaComp M a 1 x.1 * dac11 + kerrBLAlphaComp M a 3 x.1 * dac31) :=
    kerrEx_deriv_two_dot (hda 1 1) (hda 3 1) hdac11 hdac31 fun y hyU ↦ by
      have h1 := (kerrBL_screen_orthonormal U M a hU f hf ⟨y, hyU⟩).2.2.1
      rw [kerrBL_g_coord_alpha] at h1; simpa [kerrBLAlphaOn_coord] using h1
  have hl_dot : dl 1 1 * kerrBLAlphaCov M a 1 x.1 + dl 3 1 * kerrBLAlphaCov M a 3 x.1 =
      -(kerrBLLComp M a f 1 x.1 * dac11 + kerrBLLComp M a f 3 x.1 * dac31) :=
    kerrEx_deriv_two_dot (hdl 1 1) (hdl 3 1) hdac11 hdac31 fun y hyU ↦ by
      have h0 := (kerrBL_screen_orthonormal U M a hU f hf ⟨y, hyU⟩).2.2.2.2.1
      rw [kerrBL_g_coord_alpha] at h0; simpa [kerrBLLOn_coord] using h0
  rw [kerrEx_g_lc_diag _ _ _ (fun y ↦ (kerrBL_screen_orthonormal U M a hU f hf y).2.2.1) x,
    kerrBL_g_coord_alpha, kerrBLLOn_def, kerrBLAlphaOn_def,
    kerrEx_br_coord_vecs (kerrBLLComp_contDiffOn M a hU hf) (kerrBLAlphaComp_contDiffOn M a hU)
      x hdl hda 1,
    kerrEx_br_coord_vecs (kerrBLLComp_contDiffOn M a hU hf) (kerrBLAlphaComp_contDiffOn M a hU)
      x hdl hda 3]
  have hl2 : kerrBLLComp M a f 2 x.1 = 0 := by simp [kerrBLLComp_apply]
  have ha2 : kerrBLAlphaComp M a 2 x.1 = 0 := by simp [kerrBLAlphaComp_apply]
  simp only [Fin.sum_univ_four, hl2, ha2, (hda03 _).1, (hda03 _).2, (hdl03 _).1,
    (hdl03 _).2, zero_mul, mul_zero, sub_self, add_zero, zero_add]
  rw [show -((kerrBLLComp M a f 1 x.1 * da 1 1 - kerrBLAlphaComp M a 1 x.1 * dl 1 1) *
        kerrBLAlphaCov M a 1 x.1 +
      (kerrBLLComp M a f 1 x.1 * da 3 1 - kerrBLAlphaComp M a 1 x.1 * dl 3 1) *
        kerrBLAlphaCov M a 3 x.1) =
      -(kerrBLLComp M a f 1 x.1 * (da 1 1 * kerrBLAlphaCov M a 1 x.1 +
          da 3 1 * kerrBLAlphaCov M a 3 x.1) -
        kerrBLAlphaComp M a 1 x.1 * (dl 1 1 * kerrBLAlphaCov M a 1 x.1 +
          dl 3 1 * kerrBLAlphaCov M a 3 x.1)) by ring, ha_dot, hl_dot]
  simp only [kerrBLLComp_apply, kerrBLAlphaComp_apply, dac31]; field_simp [hr.ne', hrs, hd, hs, hxl]
  rw [Real.sq_sqrt hr.le, kerrXl_apply, Real.sq_sqrt hy.2.2.2.1.le, kerrXlDiscr_apply,
    kerrRhoSq_apply, kerrDelta_apply, Real.cos_sq' (x.1 2)]; ring

/-- Exact diagonal shear difference $g(\nabla_s l, s) - g(\nabla_\alpha l, \alpha)$. -/
theorem kerrBL_cov_diag_diff (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : U) :
    let g := kerrBLMetricOn U M a hU; let l := kerrBLLOn U M a hU f hf
    let s := kerrBLSOn U M a hU; let α := kerrBLAlphaOn U M a hU
    g x (g.leviCivitaConnection l x (s x)) (s x) -
      g x (g.leviCivitaConnection l x (α x)) (α x) =
      4 * M * a ^ 2 * f (x.1 2) * Real.sin (x.1 2) ^ 2 *
        (a ^ 2 * Real.cos (x.1 2) ^ 2 - 3 * x.1 1 ^ 2) /
        (kerrXl M a x.1 * kerrRhoSq a x.1 ^ 2) := by
  dsimp only; have hy := kerrEx_dom hU x.2; have hy' := hU x.2
  rw [kerrBL_cov_s_s, kerrBL_cov_alpha_alpha]
  field_simp [(kerrRhoSq_pos_of_mem hy').ne', (kerrXl_pos_of_mem hy').ne']
  rw [kerrXl_apply, Real.sq_sqrt hy.2.2.2.1.le, kerrXlDiscr_apply]; ring

/-- Exact symmetric cross-shear $g(\nabla_s l, \alpha) + g(\nabla_\alpha l, s)$. -/
theorem kerrBL_cov_cross_sum (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : U) :
    let g := kerrBLMetricOn U M a hU; let l := kerrBLLOn U M a hU f hf
    let s := kerrBLSOn U M a hU; let α := kerrBLAlphaOn U M a hU
    g x (g.leviCivitaConnection l x (s x)) (α x) +
      g x (g.leviCivitaConnection l x (α x)) (s x) =
      16 * M * a ^ 3 * x.1 1 * Real.cos (x.1 2) * Real.sin (x.1 2) ^ 2 * f (x.1 2) /
        (kerrXl M a x.1 * kerrRhoSq a x.1 ^ 2) := by
  dsimp only; have hy := kerrEx_dom hU x.2; have hy' := hU x.2
  have hr := kerrRhoSq_pos_of_mem hy'; have hrs := Real.sqrt_ne_zero'.mpr hr
  have hd := hy.2.2.1.ne'; have hxl := (kerrXl_pos_of_mem hy').ne'
  obtain ⟨dl, hdl, _, _⟩ := kerrBL_l_partials M a hU f hf x
  choose ds hds _ using fun j i ↦ kerrEx_hd_line (kerrBLSComp_contDiffOn M a hU j) x i
  have hds1 (i : Fin 4) : ds 1 i = 0 :=
    (hds 1 i).unique <| kerrEx_hd_indep fun t ↦ by simp [kerrBLSComp_apply]
  have hds3 (i : Fin 4) : ds 3 i = 0 :=
    (hds 3 i).unique <| kerrEx_hd_indep fun t ↦ by simp [kerrBLSComp_apply]
  let w : E4 → ℝ := fun y ↦ -Real.sin (y 2) / Real.sqrt (kerrRhoSq a y)
  let A₁ : E4 → ℝ := fun y ↦ a * (kerrRhoSq a y - 4 * M * y 1) / kerrDelta M a y
  obtain ⟨dw2, hdw2, _⟩ := kerrEx_hd_line (kerrEx_cd_sin2.neg.div
    ((kerrRhoSq_contDiffOn a).sqrt fun _ hy0 ↦ (kerrRhoSq_pos_of_mem (hU hy0)).ne')
    fun _ hy0 ↦ (Real.sqrt_pos.mpr (kerrRhoSq_pos_of_mem (hU hy0))).ne') x 2
  have hA12 : HasDerivAt (fun t : ℝ ↦ A₁ (x.1 + t • EuclideanSpace.single 2 (1 : ℝ)))
      (-2 * a ^ 3 * Real.sin (x.1 2) * Real.cos (x.1 2) / kerrDelta M a x.1) 0 :=
    ((((kerrRhoSq_hasDerivAt_theta a x.1).sub_const (4 * M * x.1 1)).const_mul a).div_const
      (kerrDelta M a x.1) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        simp [A₁])).congr_deriv (by ring)
  have hdac12 : HasDerivAt (fun t : ℝ ↦ kerrBLAlphaCov M a 1 (x.1 + t • EuclideanSpace.single 2 1))
      (dw2 * A₁ x.1 + w x.1 * (-2 * a ^ 3 * Real.sin (x.1 2) * Real.cos (x.1 2) /
        kerrDelta M a x.1)) 0 :=
    ((hdw2.mul hA12).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      simp only [kerrBLAlphaCov_apply, A₁, Pi.mul_apply, Pi.div_apply, div_eq_mul_inv, mul_inv_rev]
      ring)).congr_deriv (by simp [w, A₁])
  have hdac32 : HasDerivAt (fun t : ℝ ↦ kerrBLAlphaCov M a 3 (x.1 + t • EuclideanSpace.single 2 1))
      (dw2 * kerrXl M a x.1 + w x.1 * (-2 * a ^ 2 * Real.sin (x.1 2) * Real.cos (x.1 2) *
        (kerrRhoSq a x.1 - 4 * M * x.1 1) / kerrXl M a x.1)) 0 :=
    ((hdw2.mul (kerrXl_hasDerivAt_theta hy')).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun t ↦ by simp [kerrBLAlphaCov_apply]; ring)).congr_deriv (by simp [w])
  have hl_dot : dl 1 2 * kerrBLAlphaCov M a 1 x.1 + dl 3 2 * kerrBLAlphaCov M a 3 x.1 =
      -(kerrBLLComp M a f 1 x.1 * (dw2 * A₁ x.1 + w x.1 * (-2 * a ^ 3 * Real.sin (x.1 2) *
          Real.cos (x.1 2) / kerrDelta M a x.1)) +
        kerrBLLComp M a f 3 x.1 * (dw2 * kerrXl M a x.1 + w x.1 * (-2 * a ^ 2 * Real.sin (x.1 2) *
          Real.cos (x.1 2) * (kerrRhoSq a x.1 - 4 * M * x.1 1) / kerrXl M a x.1))) :=
    kerrEx_deriv_two_dot (hdl 1 2) (hdl 3 2) hdac12 hdac32 fun y hyU ↦ by
      have h0 := (kerrBL_screen_orthonormal U M a hU f hf ⟨y, hyU⟩).2.2.2.2.1
      rw [kerrBL_g_coord_alpha] at h0; simpa [kerrBLLOn_coord] using h0
  rw [kerrEx_g_lc_cross _ _ _ _ (fun y ↦ (kerrBL_screen_orthonormal U M a hU f hf y).2.2.2.2.2) x,
    kerrBL_g_br_alpha_l_s_eq_zero, add_zero, kerrBL_g_coord_alpha, kerrBLLOn_def, kerrBLSOn_def,
    kerrEx_br_coord_vecs (kerrBLLComp_contDiffOn M a hU hf) (kerrBLSComp_contDiffOn M a hU) x
      hdl hds 1,
    kerrEx_br_coord_vecs (kerrBLLComp_contDiffOn M a hU hf) (kerrBLSComp_contDiffOn M a hU) x
      hdl hds 3]
  simp only [Fin.sum_univ_four, kerrBLSComp_apply, Fin.reduceEq, ↓reduceIte, hds1, hds3,
    zero_mul, mul_zero, zero_sub, neg_zero, add_zero, zero_add]
  rw [show -((-(1 / Real.sqrt (kerrRhoSq a x.1) * dl 1 2)) * kerrBLAlphaCov M a 1 x.1 +
        (-(1 / Real.sqrt (kerrRhoSq a x.1) * dl 3 2)) * kerrBLAlphaCov M a 3 x.1) =
      1 / Real.sqrt (kerrRhoSq a x.1) *
        (dl 1 2 * kerrBLAlphaCov M a 1 x.1 + dl 3 2 * kerrBLAlphaCov M a 3 x.1) by ring, hl_dot]
  simp only [kerrBLLComp_apply, w, A₁]; field_simp [hr.ne', hrs, hd, hxl]
  rw [Real.sq_sqrt hr.le, kerrXl_apply, Real.sq_sqrt hy.2.2.2.1.le, kerrXlDiscr_apply,
    kerrRhoSq_apply, kerrDelta_apply, Real.cos_sq' (x.1 2)]; ring

/-- Non-vanishing of diagonal shear difference away from the axis/equator/special locus. -/
theorem kerrBL_cov_diff_ne_zero (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : U) (hM : M ≠ 0) (ha : a ≠ 0) (hf0 : f (x.1 2) ≠ 0)
    (hloc : a ^ 2 * Real.cos (x.1 2) ^ 2 - 3 * x.1 1 ^ 2 ≠ 0) :
    let g := kerrBLMetricOn U M a hU; let l := kerrBLLOn U M a hU f hf
    let s := kerrBLSOn U M a hU; let α := kerrBLAlphaOn U M a hU
    g x (g.leviCivitaConnection l x (s x)) (s x) -
      g x (g.leviCivitaConnection l x (α x)) (α x) ≠ 0 := by
  dsimp only; have hy := hU x.2; rw [kerrBL_cov_diag_diff]
  refine div_ne_zero ?_
    (mul_ne_zero (kerrXl_pos_of_mem hy).ne' (pow_ne_zero 2 (kerrRhoSq_pos_of_mem hy).ne'))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hM)
    (pow_ne_zero 2 ha)) hf0) (pow_ne_zero 2 (sin_pos_of_mem_kerrBLDomain hy).ne')) hloc

/-- Non-vanishing of symmetric cross-shear away from the axis and equatorial plane. -/
theorem kerrBL_cov_cross_ne_zero (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : U) (hM : M ≠ 0) (ha : a ≠ 0) (hf0 : f (x.1 2) ≠ 0)
    (hcos : Real.cos (x.1 2) ≠ 0) :
    let g := kerrBLMetricOn U M a hU; let l := kerrBLLOn U M a hU f hf
    let s := kerrBLSOn U M a hU; let α := kerrBLAlphaOn U M a hU
    g x (g.leviCivitaConnection l x (s x)) (α x) +
      g x (g.leviCivitaConnection l x (α x)) (s x) ≠ 0 := by
  dsimp only; have hy := hU x.2; have hyd := kerrEx_dom hU x.2; rw [kerrBL_cov_cross_sum]
  refine div_ne_zero ?_
    (mul_ne_zero (kerrXl_pos_of_mem hy).ne' (pow_ne_zero 2 (kerrRhoSq_pos_of_mem hy).ne'))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (by norm_num) hM) (pow_ne_zero 3 ha)) hyd.1.ne') hcos)
    (pow_ne_zero 2 (sin_pos_of_mem_kerrBLDomain hy).ne')) hf0

/-- Non-vanishing Kerr congruence `kerrBLLOn` is never shear-free when $M \ne 0, a \ne 0$. -/
theorem kerrBL_not_shearFree (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLDomain M a)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hf0 : ∀ y ∈ U, f (y 2) ≠ 0)
    (hM : M ≠ 0) (ha : a ≠ 0) (x : U) :
    ¬ IsShearFree (kerrBLMetricOn U M a hU) (kerrBLLOn U M a hU f hf)
      (kerrBLSOn U M a hU) (kerrBLAlphaOn U M a hU) := by
  intro hsh
  obtain ⟨heq, hcross⟩ := (isShearFree_iff_tetrad_eq _
    (kerrBL_orthonormal U M a hU f hf hf0)).mp hsh
  by_cases hcos : Real.cos (x.1 2) = 0
  · exact kerrBL_cov_diff_ne_zero U M a hU f hf x hM ha (hf0 x.1 x.2)
      (by rw [hcos]; have hr := (kerrEx_dom hU x.2).1; nlinarith [sq_pos_of_pos hr])
      (sub_eq_zero.mpr (heq x))
  · exact kerrBL_cov_cross_ne_zero U M a hU f hf x hM ha (hf0 x.1 x.2) hcos (hcross x)

/-! ### 3. Equipartition Rotation Angle, Line 423 Sign Discrepancy, Non-Involutivity -/

/-- Open Kerr Boyer--Lindquist rotation domain avoiding $\cos\theta = 0$ and $a = 0$. -/
def kerrBLRotDomain (M a : ℝ) : Opens E4 where
  carrier := {y | y ∈ kerrBLDomain M a ∧ 4 * a * y 1 * Real.cos (y 2) ≠ 0}
  is_open' := (kerrBLDomain M a).isOpen.inter <| isOpen_ne.preimage <|
    ((continuous_const.mul (EuclideanSpace.proj 1 : E4 →L[ℝ] ℝ).continuous).mul
      (Real.continuous_cos.comp (EuclideanSpace.proj 2 : E4 →L[ℝ] ℝ).continuous))

@[grind =] theorem mem_kerrBLRotDomain_iff (M a : ℝ) (y : E4) :
    y ∈ kerrBLRotDomain M a ↔ y ∈ kerrBLDomain M a ∧ 4 * a * y 1 * Real.cos (y 2) ≠ 0 := Iff.rfl
theorem kerrBLRotDomain_subset (M a : ℝ) : (kerrBLRotDomain M a : Set E4) ⊆ kerrBLDomain M a :=
  fun _ hy ↦ hy.1
theorem kerrBLRotDomain_nonempty_of_pos {M : ℝ} (hM : 0 < M) {a : ℝ} (ha : a ≠ 0) :
    (kerrBLRotDomain M a : Set E4).Nonempty := by
  refine ⟨kerrPt 0 (max (3 * M) (|a| + 1)) (Real.pi / 4) 0, mem_kerrBLDomain_ray hM.le
    (by linarith [le_max_left (3 * M) (|a| + 1), le_max_right (3 * M) (|a| + 1), abs_nonneg a])
    (by linarith [le_max_right (3 * M) (|a| + 1), abs_nonneg a])
    ⟨div_pos Real.pi_pos (by norm_num), div_lt_self Real.pi_pos (by norm_num)⟩, ?_⟩
  simp only [kerrPt_one, kerrPt_two, Real.cos_pi_div_four]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) (by
    linarith [le_max_right (3 * M) (|a| + 1), abs_nonneg a]))
    (div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (by norm_num))

/-- True equipartition rotation angle
$\Theta = \frac{1}{2}\arctan\bigl((3r^2 - a^2\cos^2\theta)/(4ar\cos\theta)\bigr)$ for Kerr. -/
def kerrBLRotAngle (a : ℝ) (y : E4) : ℝ :=
  (1 / 2 : ℝ) * Real.arctan ((3 * (y 1) ^ 2 - a ^ 2 * Real.cos (y 2) ^ 2) /
    (4 * a * y 1 * Real.cos (y 2)))
@[simp, grind =] theorem kerrBLRotAngle_apply (a : ℝ) (y : E4) :
    kerrBLRotAngle a y = (1 / 2 : ℝ) * Real.arctan ((3 * (y 1) ^ 2 - a ^ 2 * Real.cos (y 2) ^ 2) /
      (4 * a * y 1 * Real.cos (y 2))) := by rfl

/-- Printed Example 2 rotation angle (`Arxiv_macro.tex` line 423) with opposite numerator sign. -/
def kerrBLPrintedAngle (a : ℝ) (y : E4) : ℝ :=
  (1 / 2 : ℝ) * Real.arctan ((a ^ 2 * Real.cos (y 2) ^ 2 - 3 * (y 1) ^ 2) /
    (4 * a * y 1 * Real.cos (y 2)))
@[simp, grind =] theorem kerrBLPrintedAngle_apply (a : ℝ) (y : E4) :
    kerrBLPrintedAngle a y = (1 / 2 : ℝ) * Real.arctan
      ((a ^ 2 * Real.cos (y 2) ^ 2 - 3 * (y 1) ^ 2) / (4 * a * y 1 * Real.cos (y 2))) := by rfl

theorem kerrBLRotAngle_contDiffOn {U : Opens E4} (M a : ℝ)
    (hU : (U : Set E4) ⊆ kerrBLRotDomain M a) : ContDiffOn ℝ ∞ (kerrBLRotAngle a) U :=
  (kerrEx_halfArctan_cd a 3 (-(a ^ 2)) fun _ hy ↦ (hU hy).2).congr fun y _ ↦ by
    simp [kerrBLRotAngle_apply, sub_eq_add_neg, neg_mul]

theorem kerrBLRotAngle_contMDiff (U : Opens E4) (M a : ℝ)
    (hU : (U : Set E4) ⊆ kerrBLRotDomain M a) :
    ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) ∞ (fun y : U ↦ kerrBLRotAngle a y.1) := fun y₀ ↦
  ((kerrBLRotAngle_contDiffOn M a hU).contDiffAt (U.isOpen.mem_nhds y₀.2)).contMDiffAt.comp y₀
    contMDiff_subtype_val.contMDiffAt

theorem kerrBLPrintedAngle_contMDiff (U : Opens E4) (M a : ℝ)
    (hU : (U : Set E4) ⊆ kerrBLRotDomain M a) :
    ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) ∞ (fun y : U ↦ kerrBLPrintedAngle a y.1) := by
  have hcd : ContDiffOn ℝ ∞ (kerrBLPrintedAngle a) U :=
    (kerrEx_halfArctan_cd a (-3) (a ^ 2) fun _ hy ↦ (hU hy).2).congr fun y _ ↦ by
      simp only [kerrBLPrintedAngle_apply]; ring_nf
  exact fun y₀ ↦ (hcd.contDiffAt (U.isOpen.mem_nhds y₀.2)).contMDiffAt.comp y₀
    contMDiff_subtype_val.contMDiffAt

theorem kerrBL_tan_two_rotAngle (a : ℝ) (y : E4) :
    Real.tan (2 * kerrBLRotAngle a y) =
      (3 * (y 1) ^ 2 - a ^ 2 * Real.cos (y 2) ^ 2) / (4 * a * y 1 * Real.cos (y 2)) := by
  rw [kerrBLRotAngle_apply, show 2 * ((1 / 2 : ℝ) *
    Real.arctan ((3 * y 1 ^ 2 - a ^ 2 * Real.cos (y 2) ^ 2) /
      (4 * a * y 1 * Real.cos (y 2)))) =
    Real.arctan ((3 * y 1 ^ 2 - a ^ 2 * Real.cos (y 2) ^ 2) /
      (4 * a * y 1 * Real.cos (y 2))) by ring, Real.tan_arctan]

/-- Rotating `(s, α)` by `kerrBLRotAngle a` achieves equipartition on `U ⊆ kerrBLRotDomain M a`. -/
theorem kerrBL_rotated_equipartition (U : Opens E4) (M a : ℝ)
    (hU : (U : Set E4) ⊆ kerrBLRotDomain M a) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    let hU0 := hU.trans (kerrBLRotDomain_subset M a)
    let hΘ := kerrBLRotAngle_contMDiff U M a hU
    AdmitsEquipartition (kerrBLMetricOn U M a hU0) (kerrBLLOn U M a hU0 f hf)
      (rotatedS (kerrBLSOn U M a hU0) (kerrBLAlphaOn U M a hU0) _ hΘ)
      (rotatedAlpha (kerrBLSOn U M a hU0) (kerrBLAlphaOn U M a hU0) _ hΘ) := by
  rw [admitsEquipartition_iff]; intro x; have hx := hU x.2; have hy := hx.1
  have ha : a ≠ 0 := fun h ↦ hx.2 (by simp [h])
  have hr1 : x.1 1 ≠ 0 := (kerrEx_dom (hU.trans (kerrBLRotDomain_subset M a)) x.2).1.ne'
  have hcos : Real.cos (x.1 2) ≠ 0 := fun h ↦ hx.2 (by simp [h])
  rw [rotatedS_apply, rotatedAlpha_apply, rotated_equipartition_iff, kerrBL_cov_diag_diff,
    kerrBL_cov_cross_sum, kerrBLRotAngle_apply,
    show 2 * ((1 / 2 : ℝ) * Real.arctan ((3 * x.1 1 ^ 2 - a ^ 2 * Real.cos (x.1 2) ^ 2) /
      (4 * a * x.1 1 * Real.cos (x.1 2)))) =
      Real.arctan ((3 * x.1 1 ^ 2 - a ^ 2 * Real.cos (x.1 2) ^ 2) /
        (4 * a * x.1 1 * Real.cos (x.1 2))) by ring,
    Real.cos_arctan, Real.sin_arctan]
  field_simp [ha, hr1, hcos, (kerrXl_pos_of_mem hy).ne', (kerrRhoSq_pos_of_mem hy).ne']; ring

/-- Counterexample to the printed sign in Example 2's $\tan 2\Theta$ formula at
$M = 1, a = 1/2, (t, r, \theta, \varphi) = (0, 3, \pi/4, 0), f \equiv 1$. -/
theorem errata_kerr_printed_rotangle_not_equipartition :
    ∃ x₀ : kerrBLRotDomain 1 (1 / 2), x₀.1 = kerrPt 0 3 (Real.pi / 4) 0 ∧
      Real.tan (2 * kerrBLPrintedAngle (1 / 2) x₀.1) =
        ((1 / 2 : ℝ) ^ 2 * Real.cos (x₀.1 2) ^ 2 - 3 * x₀.1 1 ^ 2) /
          (4 * (1 / 2) * x₀.1 1 * Real.cos (x₀.1 2)) ∧
      let g := kerrBLMetricOn (kerrBLRotDomain 1 (1 / 2)) 1 (1 / 2)
        (kerrBLRotDomain_subset 1 (1 / 2))
      let l := kerrBLLOn (kerrBLRotDomain 1 (1 / 2)) 1 (1 / 2) (kerrBLRotDomain_subset 1 (1 / 2))
        (fun _ ↦ 1) contDiff_const
      let s := kerrBLSOn (kerrBLRotDomain 1 (1 / 2)) 1 (1 / 2) (kerrBLRotDomain_subset 1 (1 / 2))
      let α := kerrBLAlphaOn (kerrBLRotDomain 1 (1 / 2)) 1 (1 / 2)
        (kerrBLRotDomain_subset 1 (1 / 2))
      let hΘ := kerrBLPrintedAngle_contMDiff (kerrBLRotDomain 1 (1 / 2)) 1 (1 / 2) Subset.rfl
      let sh := rotatedS s α _ hΘ; let ah := rotatedAlpha s α _ hΘ
      g x₀ (g.leviCivitaConnection l x₀ (sh x₀)) (sh x₀) ≠
        g x₀ (g.leviCivitaConnection l x₀ (ah x₀)) (ah x₀) := by
  let x₀ : kerrBLRotDomain 1 (1 / 2) := ⟨kerrPt 0 3 (Real.pi / 4) 0, mem_kerrBLDomain_ray
    zero_le_one (by norm_num) (by norm_num) ⟨by positivity, by linarith [Real.pi_pos]⟩, by
      simp only [kerrPt_one, kerrPt_two, Real.cos_pi_div_four]
      exact mul_ne_zero (by norm_num) (div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
        (by norm_num))⟩
  refine ⟨x₀, rfl,
    by rw [kerrBLPrintedAngle_apply, show 2 * ((1 / 2 : ℝ) * _) = _ by ring, Real.tan_arctan], ?_⟩
  dsimp only
  let U := kerrBLRotDomain 1 (1 / 2); let hU0 := kerrBLRotDomain_subset 1 (1 / 2)
  let g := kerrBLMetricOn U 1 (1 / 2) hU0
  let l := kerrBLLOn U 1 (1 / 2) hU0 (fun _ ↦ 1) contDiff_const
  let s := kerrBLSOn U 1 (1 / 2) hU0; let α := kerrBLAlphaOn U 1 (1 / 2) hU0
  let u := ((1 / 2 : ℝ) ^ 2 * Real.cos (x₀.1 2) ^ 2 - 3 * x₀.1 1 ^ 2) /
    (4 * (1 / 2) * x₀.1 1 * Real.cos (x₀.1 2))
  have hx := x₀.2; have hy := (mem_kerrBLDomain_iff 1 (1 / 2) x₀.1).mp hx.1
  have hcos : Real.cos (x₀.1 2) ≠ 0 := fun h ↦ hx.2 (by simp [h])
  have hBne := kerrBL_cov_cross_ne_zero U 1 (1 / 2) hU0 (fun _ ↦ 1) contDiff_const x₀
    one_ne_zero (by norm_num) one_ne_zero hcos
  have hAeq : g x₀ (g.leviCivitaConnection l x₀ (s x₀)) (s x₀) -
      g x₀ (g.leviCivitaConnection l x₀ (α x₀)) (α x₀) =
      u * (g x₀ (g.leviCivitaConnection l x₀ (s x₀)) (α x₀) +
        g x₀ (g.leviCivitaConnection l x₀ (α x₀)) (s x₀)) := by
    rw [kerrBL_cov_diag_diff, kerrBL_cov_cross_sum]; dsimp only [u]
    field_simp [hcos, hy.1.ne', (kerrXl_pos_of_mem hx.1).ne', (kerrRhoSq_pos_of_mem hx.1).ne']
    ring
  have hx01 : x₀.1 1 = 3 := kerrPt_one 0 3 (Real.pi / 4) 0
  have hx02 : x₀.1 2 = Real.pi / 4 := kerrPt_two 0 3 (Real.pi / 4) 0
  have hune : u ≠ 0 := div_ne_zero (by
    rw [hx01, hx02, Real.cos_pi_div_four]
    simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num) hx.2
  dsimp only [g, l, s, α, U, hU0] at hAeq hBne
  rw [← sub_ne_zero, rotatedS_apply, rotatedAlpha_apply, rotated_cov_diag_diff_eq,
    kerrBLPrintedAngle_apply,
    show (1 / 2 : ℝ) * Real.arctan (((1 / 2 : ℝ) ^ 2 * Real.cos (x₀.1 2) ^ 2 - 3 * x₀.1 1 ^ 2) /
      (4 * (1 / 2 : ℝ) * x₀.1 1 * Real.cos (x₀.1 2))) = (1 / 2 : ℝ) * Real.arctan u from rfl,
    show 2 * ((1 / 2 : ℝ) * Real.arctan u) = Real.arctan u by ring,
    Real.cos_arctan, Real.sin_arctan, hAeq]
  intro h0
  have hden : Real.sqrt (1 + u ^ 2) ≠ 0 := by positivity
  apply mul_ne_zero (mul_ne_zero two_ne_zero hune) hBne
  field_simp [hden] at h0; linear_combination h0

/-- Even after `kerrBLRotAngle`, the cross-shear and Sachs shear remain nonzero when
$M a f \ne 0$. -/
theorem kerrBL_rotated_shear_nonzero (U : Opens E4) (M a : ℝ)
    (hU : (U : Set E4) ⊆ kerrBLRotDomain M a) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hM : M ≠ 0) (ha : a ≠ 0) (x : U) (hf0 : f (x.1 2) ≠ 0) :
    let hU0 := hU.trans (kerrBLRotDomain_subset M a)
    let g := kerrBLMetricOn U M a hU0; let l := kerrBLLOn U M a hU0 f hf
    let s := kerrBLSOn U M a hU0; let α := kerrBLAlphaOn U M a hU0
    let hΘ := kerrBLRotAngle_contMDiff U M a hU
    let sh := rotatedS s α _ hΘ; let ah := rotatedAlpha s α _ hΘ
    g x (g.leviCivitaConnection l x (sh x)) (ah x) +
      g x (g.leviCivitaConnection l x (ah x)) (sh x) ≠ 0 ∧
      ∃ w₁ w₂ : TangentSpace 𝓘(ℝ, E4) x, nullShearTensor g l sh ah x w₁ w₂ ≠ 0 := by
  dsimp only
  let hU0 := hU.trans (kerrBLRotDomain_subset M a)
  let g := kerrBLMetricOn U M a hU0; let l := kerrBLLOn U M a hU0 f hf
  let s := kerrBLSOn U M a hU0; let α := kerrBLAlphaOn U M a hU0
  let hΘ := kerrBLRotAngle_contMDiff U M a hU
  let sh := rotatedS s α _ hΘ; let ah := rotatedAlpha s α _ hΘ
  let Θx := kerrBLRotAngle a x.1
  let A := g x (g.leviCivitaConnection l x (s x)) (s x) -
    g x (g.leviCivitaConnection l x (α x)) (α x)
  let B := g x (g.leviCivitaConnection l x (s x)) (α x) +
    g x (g.leviCivitaConnection l x (α x)) (s x)
  let A_hat := g x (g.leviCivitaConnection l x (sh x)) (sh x) -
    g x (g.leviCivitaConnection l x (ah x)) (ah x)
  let B_hat := g x (g.leviCivitaConnection l x (sh x)) (ah x) +
    g x (g.leviCivitaConnection l x (ah x)) (sh x)
  have hA0 : A_hat = 0 := sub_eq_zero.mpr
    ((admitsEquipartition_iff _ _ _ _).mp (kerrBL_rotated_equipartition U M a hU f hf) x)
  have hB_exp : B_hat = -Real.sin (2 * Θx) * A + Real.cos (2 * Θx) * B := by
    simp only [B_hat, sh, ah, rotatedS_apply, rotatedAlpha_apply, map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul, Real.sin_two_mul, Real.cos_two_mul']; ring
  have hA_exp : A_hat = Real.cos (2 * Θx) * A + Real.sin (2 * Θx) * B := by
    dsimp only [A_hat, A, B, sh, ah]; rw [rotatedS_apply, rotatedAlpha_apply]
    exact rotated_cov_diag_diff_eq g l s α x Θx
  have hinv : A_hat ^ 2 + B_hat ^ 2 = A ^ 2 + B ^ 2 := by
    rw [hA_exp, hB_exp]; linear_combination (A ^ 2 + B ^ 2) * Real.sin_sq_add_cos_sq (2 * Θx)
  have hBne := kerrBL_cov_cross_ne_zero U M a hU0 f hf x hM ha hf0
    fun hc ↦ (hU x.2).2 (by simp [hc])
  have hBhat : B_hat ≠ 0 := fun h0 ↦ by
    have : A ^ 2 + B ^ 2 = 0 := by rw [← hinv, hA0, h0]; norm_num
    exact hBne (by nlinarith [sq_nonneg A, sq_nonneg B])
  refine ⟨hBhat, sh x, ah x, fun hns ↦ hBhat ?_⟩
  obtain ⟨_, hss, hαα, _, _, hsα⟩ := kerrBL_screen_orthonormal U M a hU0 f hf x
  have hss' : g x (s x) (s x) = 1 := hss
  have hαα' : g x (α x) (α x) = 1 := hαα
  have hsα' : g x (s x) (α x) = 0 := hsα
  have hαs : g x (α x) (s x) = 0 := (g.apply_comm x (α x) (s x)).trans hsα'
  have hsh : g x (sh x) (sh x) = 1 := by
    dsimp only [sh]; rw [rotatedS_apply]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hss', hαα', hsα', hαs]
    linear_combination Real.cos_sq_add_sin_sq Θx
  have hah : g x (ah x) (ah x) = 1 := by
    dsimp only [ah]; rw [rotatedAlpha_apply]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hss', hαα', hsα', hαs]
    linear_combination Real.sin_sq_add_cos_sq Θx
  have hsah : g x (sh x) (ah x) = 0 := by
    dsimp only [sh, ah]; rw [rotatedS_apply, rotatedAlpha_apply]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hss', hαα', hsα', hαs]; ring
  have hns' : nullShearTensor g l sh ah x (sh x) (ah x) = 0 := hns
  have hexp := nullShearTensor_eq_tetrad g l sh ah x (sh x) (ah x)
  simp only [hns', mul_zero, hsh, hah, hsah, (g.apply_comm x (ah x) (sh x)).trans hsah] at hexp
  linarith

/-- Because the rotated Kerr frame satisfies equipartition yet retains nonzero shear, `(l, ŝ)` and
`(l, α̂)` cannot both be involutive. -/
theorem kerrBL_rotated_not_both_involutive (U : Opens E4) (M a : ℝ)
    (hU : (U : Set E4) ⊆ kerrBLRotDomain M a) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ y ∈ U, f (y 2) ≠ 0) (hM : M ≠ 0) (ha : a ≠ 0) (x₀ : U) :
    let hU0 := hU.trans (kerrBLRotDomain_subset M a)
    let l := kerrBLLOn U M a hU0 f hf
    let hΘ := kerrBLRotAngle_contMDiff U M a hU
    let sh := rotatedS (kerrBLSOn U M a hU0) (kerrBLAlphaOn U M a hU0) _ hΘ
    let ah := rotatedAlpha (kerrBLSOn U M a hU0) (kerrBLAlphaOn U M a hU0) _ hΘ
    ¬ (IsInvolutiveDistribution 𝓘(ℝ, E4) (fun x ↦ Submodule.span ℝ {l x, sh x}) ∧
        IsInvolutiveDistribution 𝓘(ℝ, E4) (fun x ↦ Submodule.span ℝ {l x, ah x})) := by
  dsimp only; rintro ⟨hinv_s, hinv_a⟩
  let hU0 := hU.trans (kerrBLRotDomain_subset M a)
  let g := kerrBLMetricOn U M a hU0; let l := kerrBLLOn U M a hU0 f hf
  let hΘ := kerrBLRotAngle_contMDiff U M a hU
  let sh := rotatedS (kerrBLSOn U M a hU0) (kerrBLAlphaOn U M a hU0) _ hΘ
  let ah := rotatedAlpha (kerrBLSOn U M a hU0) (kerrBLAlphaOn U M a hU0) _ hΘ
  have hfs : IsNullFieldSheetFoliation g (fun x ↦ Submodule.span ℝ {l x, sh x}) sh l ah
      (kerrBLNOn U M a hU0 f hf hf0) :=
    (isNullFieldSheetFoliation_iff _ _ _ _ _ _).mpr
      ⟨(isFoliationAdaptedFrame_iff _ _ _ _ _ _).mpr
        ⟨isNullTetrad_rotatedFrame g (kerrBL_orthonormal U M a hU0 f hf hf0) _ hΘ,
         kerrBLLOn_isNullGeodesicField U M a hU0 f hf hf0, fun _ ↦ rfl, hinv_s⟩,
       kerrBL_rotated_equipartition U M a hU f hf⟩
  have hshear := (theorem6_shearFree_iff_l_alpha_involutive g
    (by rw [finrank_euclideanSpace, Fintype.card_fin]) hfs).mpr hinv_a
  rw [isShearFree_iff] at hshear
  obtain ⟨_, w₁, w₂, hne⟩ := kerrBL_rotated_shear_nonzero U M a hU f hf hM ha x₀ (hf0 x₀.1 x₀.2)
  exact hne (hshear x₀ w₁ w₂)

private theorem kerrBLRotAngle_hasDerivAt_r {a : ℝ} {y : E4}
    (hy : 4 * a * y 1 * Real.cos (y 2) ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ kerrBLRotAngle a (y + t • EuclideanSpace.single 1 (1 : ℝ)))
      (2 * a * Real.cos (y 2) * (3 * y 1 ^ 2 + a ^ 2 * Real.cos (y 2) ^ 2) /
        (kerrRhoSq a y * (9 * y 1 ^ 2 + a ^ 2 * Real.cos (y 2) ^ 2))) 0 := by
  let C := Real.cos (y 2)
  have hy1 : y 1 ≠ 0 := fun h ↦ hy (by simp [h])
  have ha : a ≠ 0 := fun h ↦ hy (by simp [h])
  have hC : C ≠ 0 := fun h ↦ hy (by simp [C, h])
  have hnum : HasDerivAt (fun r : ℝ ↦ 3 * r ^ 2 - a ^ 2 * C ^ 2) (6 * y 1) (y 1) :=
    ((((hasDerivAt_id' (y 1)).pow 2).const_mul 3).sub_const _).congr_deriv (by ring)
  have hden : HasDerivAt (fun r : ℝ ↦ 4 * a * r * C) (4 * a * C) (y 1) :=
    (((hasDerivAt_id' (y 1)).const_mul (4 * a)).mul_const C).congr_deriv (by ring)
  have hat : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) *
      Real.arctan ((3 * r ^ 2 - a ^ 2 * C ^ 2) / (4 * a * r * C))) _ (y 1) :=
    ((Real.hasDerivAt_arctan _).comp (y 1) (hnum.fun_div hden hy)).const_mul (1 / 2 : ℝ)
  refine kerrEx_hd_coord 1 _ (fun t ↦ by simp [kerrBLRotAngle_apply, C]) (hat.congr_deriv ?_)
  have hrho : kerrRhoSq a y ≠ 0 := by rw [kerrRhoSq_apply]; positivity
  have h9 : 9 * y 1 ^ 2 + a ^ 2 * C ^ 2 ≠ 0 := by positivity
  have h1u : 1 + ((3 * y 1 ^ 2 - a ^ 2 * C ^ 2) / (4 * a * y 1 * C)) ^ 2 ≠ 0 := by positivity
  dsimp only [C] at *; field_simp [hy, hy1, ha, hC, hrho, h9, h1u]; rw [kerrRhoSq_apply]; ring

/-- Exact directional derivative $l(\Theta)$ for `kerrBLRotAngle`. -/
theorem kerrBL_l_rotAngle (U : Opens E4) (M a : ℝ) (hU : (U : Set E4) ⊆ kerrBLRotDomain M a)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : U) :
    mvfderiv 𝓘(ℝ, E4) (fun y : U ↦ kerrBLRotAngle a y.1) x
        (kerrBLLOn U M a (hU.trans (kerrBLRotDomain_subset M a)) f hf x) =
      kerrBLLComp M a f 1 x.1 *
        (2 * a * Real.cos (x.1 2) * (3 * x.1 1 ^ 2 + a ^ 2 * Real.cos (x.1 2) ^ 2) /
          (kerrRhoSq a x.1 * (9 * x.1 1 ^ 2 + a ^ 2 * Real.cos (x.1 2) ^ 2))) := by
  have hcd := kerrBLRotAngle_contDiffOn M a hU
  have hdiff := (hcd.contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  obtain ⟨d2, hd2, _⟩ := kerrEx_hd_line hcd x 2
  have hpart : ∀ p : Fin 4, HasDerivAt
      (fun t : ℝ ↦ kerrBLRotAngle a (x.1 + t • EuclideanSpace.single p (1 : ℝ)))
      (if p = 1 then 2 * a * Real.cos (x.1 2) * (3 * x.1 1 ^ 2 + a ^ 2 * Real.cos (x.1 2) ^ 2) /
        (kerrRhoSq a x.1 * (9 * x.1 1 ^ 2 + a ^ 2 * Real.cos (x.1 2) ^ 2))
       else if p = 2 then d2 else 0) 0 := kerrEx_fin4
    (kerrEx_hd_indep fun t ↦ by simp [kerrBLRotAngle_apply])
    (by simpa using kerrBLRotAngle_hasDerivAt_r (hU x.2).2)
    (by simpa using hd2)
    (kerrEx_hd_indep fun t ↦ by simp [kerrBLRotAngle_apply])
  rw [mvfderiv_coord_eq_sum_partial U (F := kerrBLRotAngle a) (fun _ ↦ rfl) hdiff hpart,
    Fin.sum_univ_four, kerrBLLOn_coord, kerrBLLOn_coord, kerrBLLOn_coord, kerrBLLOn_coord]
  simp [kerrBLLComp_apply]

/-- Connected open region $r > 2, \theta \in (0, \pi/2)$ inside `kerrBLRotDomain 1 1`. -/
def kerrBLRotPosDomain : Opens E4 where
  carrier := {y | 2 < y 1 ∧ y 2 ∈ Set.Ioo 0 (Real.pi / 2)}
  is_open' := (isOpen_lt continuous_const (EuclideanSpace.proj 1 : E4 →L[ℝ] ℝ).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 2 : E4 →L[ℝ] ℝ).continuous)

@[grind =] theorem mem_kerrBLRotPosDomain_iff (y : E4) :
    y ∈ kerrBLRotPosDomain ↔ 2 < y 1 ∧ y 2 ∈ Set.Ioo 0 (Real.pi / 2) := Iff.rfl

theorem kerrBLRotPosDomain_subset : (kerrBLRotPosDomain : Set E4) ⊆ kerrBLRotDomain 1 1 := by
  intro y hy; obtain ⟨hr, hθ0, hθp⟩ := (mem_kerrBLRotPosDomain_iff y).mp hy
  have hθ : y 2 ∈ Set.Ioo 0 Real.pi := ⟨hθ0, by linarith⟩
  have hs := Real.sin_pos_of_mem_Ioo hθ
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθp⟩
  refine ⟨(mem_kerrBLDomain_iff 1 1 y).mpr ⟨by linarith, hθ, ?_, ?_, ?_⟩, by positivity⟩
  · rw [kerrDelta_apply]; nlinarith
  · rw [kerrXlDiscr_apply, kerrRhoSq_apply]; positivity
  · rw [kerrXaDiscr_apply, kerrRhoSq_apply]; positivity

private theorem kerrEx_rotPosDomain_preconnected : PreconnectedSpace kerrBLRotPosDomain :=
  Subtype.preconnectedSpace
    ((convex_halfSpace_gt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).toLinearMap.isLinear 2).inter
      ((convex_halfSpace_gt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).toLinearMap.isLinear 0).inter
        (convex_halfSpace_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).toLinearMap.isLinear
          (Real.pi / 2)))).isPreconnected

/-- Explicit witness at $M = 1, a = 1, (t, r, \theta, \varphi) = (0, 3, \pi/3, 0), f \equiv 1$
showing neither $(l, \hat s)$ nor $(l, \hat\alpha)$ is involutive after equipartition rotation,
and hence no smooth transverse rotation yields a null field sheet foliation. -/
theorem kerrBL_neither_rotated_involutive_witness :
    let U := kerrBLRotPosDomain
    let hU := kerrBLRotPosDomain_subset; let hU0 := hU.trans (kerrBLRotDomain_subset 1 1)
    let g := kerrBLMetricOn U 1 1 hU0
    let l := kerrBLLOn U 1 1 hU0 (fun _ ↦ 1) contDiff_const
    let s := kerrBLSOn U 1 1 hU0; let α := kerrBLAlphaOn U 1 1 hU0
    let n := kerrBLNOn U 1 1 hU0 (fun _ ↦ 1) contDiff_const (fun _ _ ↦ one_ne_zero)
    let hΘ := kerrBLRotAngle_contMDiff U 1 1 hU
    let sh := rotatedS s α _ hΘ; let ah := rotatedAlpha s α _ hΘ
    ∃ x₀ : U, x₀.1 = kerrPt 0 3 (Real.pi / 3) 0 ∧
      mlieBracket 𝓘(ℝ, E4) l sh x₀ ∉
        Submodule.span ℝ ({l x₀, sh x₀} : Set (TangentSpace 𝓘(ℝ, E4) x₀)) ∧
      mlieBracket 𝓘(ℝ, E4) l ah x₀ ∉
        Submodule.span ℝ ({l x₀, ah x₀} : Set (TangentSpace 𝓘(ℝ, E4) x₀)) ∧
      ¬ IsInvolutiveDistribution 𝓘(ℝ, E4) (fun x ↦ Submodule.span ℝ {l x, sh x}) ∧
      ¬ IsInvolutiveDistribution 𝓘(ℝ, E4) (fun x ↦ Submodule.span ℝ {l x, ah x}) ∧
      ∀ (c₁ c₂ : U → ℝ), Continuous c₁ → Continuous c₂ → (∀ x : U, c₁ x ^ 2 + c₂ x ^ 2 = 1) →
        ∀ {u v : CoordVF(U)}, (∀ x, u x = c₁ x • sh x + c₂ x • ah x) →
          (∀ x, v x = (-c₂ x) • sh x + c₁ x • ah x) →
          ¬ IsNullFieldSheetFoliation g (fun x ↦ Submodule.span ℝ {l x, u x}) u l v n := by
  dsimp only
  let U := kerrBLRotPosDomain; let hU := kerrBLRotPosDomain_subset
  let hU0 := hU.trans (kerrBLRotDomain_subset 1 1)
  let g := kerrBLMetricOn U 1 1 hU0; let l := kerrBLLOn U 1 1 hU0 (fun _ ↦ 1) contDiff_const
  let s := kerrBLSOn U 1 1 hU0; let α := kerrBLAlphaOn U 1 1 hU0
  let n := kerrBLNOn U 1 1 hU0 (fun _ ↦ 1) contDiff_const (fun _ _ ↦ one_ne_zero)
  let hΘ := kerrBLRotAngle_contMDiff U 1 1 hU
  let sh := rotatedS s α _ hΘ; let ah := rotatedAlpha s α _ hΘ
  let x₀ : U := ⟨kerrPt 0 3 (Real.pi / 3) 0, (mem_kerrBLRotPosDomain_iff _).mpr
    ⟨by simp [kerrPt_one]; norm_num, by simp only [kerrPt_two, Set.mem_Ioo]; constructor <;>
      linarith [Real.pi_pos]⟩⟩
  have htet : IsNullTetrad g s l α n :=
    kerrBL_orthonormal U 1 1 hU0 (fun _ ↦ 1) contDiff_const (fun _ _ ↦ one_ne_zero)
  have htet' : IsNullTetrad g sh l ah n := isNullTetrad_rotatedFrame g htet _ hΘ
  have htet'' := (isNullTetrad_iff g sh l ah n).mp htet' x₀
  have hbr_sh_eq := kerrEx_g_br_rotS_rotAlpha g htet (fun y : U ↦ kerrBLRotAngle 1 y.1) hΘ x₀
  have hbr_ah_eq := kerrEx_g_br_rotAlpha_rotS g htet (fun y : U ↦ kerrBLRotAngle 1 y.1) hΘ x₀
  have hdiag_s : g x₀ (mlieBracket 𝓘(ℝ, E4) l s x₀) (s x₀) =
      x₀.1 1 * kerrXl 1 1 x₀.1 / kerrRhoSq 1 x₀.1 ^ 2 := by
    rw [← neg_neg (g x₀ _ _), ← kerrEx_g_lc_diag g l s (fun y ↦
      (kerrBL_screen_orthonormal U 1 1 hU0 (fun _ ↦ 1) contDiff_const y).2.1) x₀,
      kerrBL_cov_s_s]; ring
  have hdiag_a : g x₀ (mlieBracket 𝓘(ℝ, E4) l α x₀) (α x₀) =
      (x₀.1 1 * kerrRhoSq 1 x₀.1 ^ 2 + 4 * 1 * 1 ^ 2 * Real.sin (x₀.1 2) ^ 2 *
        (1 ^ 2 * Real.cos (x₀.1 2) ^ 2 - x₀.1 1 ^ 2)) /
        (kerrXl 1 1 x₀.1 * kerrRhoSq 1 x₀.1 ^ 2) := by
    rw [← neg_neg (g x₀ _ _), ← kerrEx_g_lc_diag g l α (fun y ↦
      (kerrBL_screen_orthonormal U 1 1 hU0 (fun _ ↦ 1) contDiff_const y).2.2.1) x₀,
      kerrBL_cov_alpha_alpha]; ring
  have hls_a : g x₀ (mlieBracket 𝓘(ℝ, E4) l s x₀) (α x₀) =
      -(16 * 1 * 1 ^ 3 * x₀.1 1 * Real.cos (x₀.1 2) * Real.sin (x₀.1 2) ^ 2 * 1 /
        (kerrXl 1 1 x₀.1 * kerrRhoSq 1 x₀.1 ^ 2)) := by
    have hcr := kerrBL_cov_cross_sum U 1 1 hU0 (fun _ ↦ 1) contDiff_const x₀
    dsimp only at hcr
    rw [kerrEx_g_lc_cross g l s α (fun y ↦
      (kerrBL_screen_orthonormal U 1 1 hU0 (fun _ ↦ 1) contDiff_const y).2.2.2.2.2) x₀,
      kerrBL_g_br_alpha_l_s_eq_zero, add_zero] at hcr; linarith
  have h1 : x₀.1 1 = 3 := kerrPt_one 0 3 (Real.pi / 3) 0
  have h2 : x₀.1 2 = Real.pi / 3 := kerrPt_two 0 3 (Real.pi / 3) 0
  have hc : Real.cos (x₀.1 2) = 1 / 2 := by rw [h2, Real.cos_pi_div_three]
  have hs2 : Real.sin (x₀.1 2) ^ 2 = 3 / 4 := by
    rw [h2, Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hrho : kerrRhoSq 1 x₀.1 = 37 / 4 := by rw [kerrRhoSq_apply, h1, hc]; norm_num
  have hxl_pos : 0 < kerrXl 1 1 x₀.1 := kerrXl_pos_of_mem (hU0 x₀.2)
  have hxl_sq : kerrXl 1 1 x₀.1 ^ 2 = 1657 / 16 := by
    rw [kerrXl_apply, Real.sq_sqrt (kerrEx_dom hU0 x₀.2).2.2.2.1.le, kerrXlDiscr_apply,
      hrho, h1, hs2]; norm_num
  have hlT : mvfderiv 𝓘(ℝ, E4) (fun y : U ↦ kerrBLRotAngle 1 y.1) x₀ (l x₀) =
      -(1744 / 444925) * kerrXl 1 1 x₀.1 := by
    rw [kerrBL_l_rotAngle U 1 1 hU (fun _ ↦ 1) contDiff_const x₀, kerrBLLComp_apply, h1, hc, hrho]
    ring
  let u := (107 / 24 : ℝ); let R := Real.sqrt (1 + u ^ 2)
  have hR_pos : 0 < R := by positivity
  have hR_sq : R ^ 2 = 12025 / 576 := by rw [Real.sq_sqrt (by positivity)]; norm_num [u]
  have hΘ_eq : 2 * kerrBLRotAngle 1 x₀.1 = Real.arctan u := by
    rw [kerrBLRotAngle_apply, h1, hc]; norm_num [u]; ring
  have hcs_s : Real.cos (kerrBLRotAngle 1 x₀.1) * Real.sin (kerrBLRotAngle 1 x₀.1) =
      (1 / 2) * (u / R) := by
    rw [show Real.cos (kerrBLRotAngle 1 x₀.1) * Real.sin (kerrBLRotAngle 1 x₀.1) =
      (1 / 2) * Real.sin (2 * kerrBLRotAngle 1 x₀.1) by rw [Real.sin_two_mul]; ring,
      hΘ_eq, Real.sin_arctan]
  have hc2 : Real.cos (kerrBLRotAngle 1 x₀.1) ^ 2 = (1 + 1 / R) / 2 := by
    rw [Real.cos_sq, hΘ_eq, Real.cos_arctan]; ring
  have hs2t : Real.sin (kerrBLRotAngle 1 x₀.1) ^ 2 = (1 - 1 / R) / 2 := by
    rw [Real.sin_sq, hc2]; ring
  have hbr1 : kerrXl 1 1 x₀.1 * g x₀ (mlieBracket 𝓘(ℝ, E4) l sh x₀) (ah x₀) =
      -(180613 / 444925 + (144 / 1369) * (1 + R)) := by
    rw [hbr_sh_eq, kerrBL_g_br_alpha_l_s_eq_zero, hdiag_s, hdiag_a, hls_a, hlT, hcs_s, hc2]
    simp only [h1, hc, hs2, hrho]; dsimp only [u]; field_simp [hxl_pos.ne', hR_pos.ne']
    ring_nf; rw [hxl_sq, hR_sq]; ring
  have hbr2 : kerrXl 1 1 x₀.1 * g x₀ (mlieBracket 𝓘(ℝ, E4) l ah x₀) (sh x₀) =
      227413 / 444925 - (144 / 1369) * R := by
    rw [hbr_ah_eq, kerrBL_g_br_alpha_l_s_eq_zero, hdiag_s, hdiag_a, hls_a, hlT, hcs_s, hs2t]
    simp only [h1, hc, hs2, hrho]; dsimp only [u]; field_simp [hxl_pos.ne', hR_pos.ne']
    ring_nf; rw [hxl_sq, hR_sq]; ring
  have hne1 : g x₀ (mlieBracket 𝓘(ℝ, E4) l sh x₀) (ah x₀) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hbr1; linarith only [hbr1, hR_pos]
  have hne2 : g x₀ (mlieBracket 𝓘(ℝ, E4) l ah x₀) (sh x₀) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hbr2
    have hR_lt : (144 / 1369 : ℝ) * R < 227413 / 444925 :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [mul_pow, hR_sq]; norm_num)
    linarith only [hbr2, hR_lt]
  have hm1 := kerrEx_not_mem_span_pair_ortho g htet''.2.2.2.2.2.2.2.2.1 htet''.2.2.2.2.2.2.1 hne1
  have hm2 := kerrEx_not_mem_span_pair_ortho g ((g.apply_comm x₀ _ _).trans htet''.2.2.2.2.2.1)
    ((g.apply_comm x₀ _ _).trans htet''.2.2.2.2.2.2.1) hne2
  have hni1 : ¬ IsInvolutiveDistribution 𝓘(ℝ, E4) (fun x ↦ Submodule.span ℝ {l x, sh x}) :=
    fun hinv ↦ hm1 ((isInvolutiveDistribution_of_isNullTetrad_iff g htet' (fun _ ↦ rfl)).mp hinv x₀)
  have hni2 : ¬ IsInvolutiveDistribution 𝓘(ℝ, E4) (fun x ↦ Submodule.span ℝ {l x, ah x}) :=
    fun hinv ↦ hm2 ((isInvolutiveDistribution_of_isNullTetrad_iff g
      ((isNullTetrad_iff g ah l (-sh) n).mpr fun x ↦ by
        obtain ⟨hss, hαα, hnl, hll, hnn, hsl, hsα, hsn, hlα, hαn⟩ :=
          (isNullTetrad_iff g sh l ah n).mp htet' x
        refine ⟨hαα, ?_, hnl, hll, hnn, (g.apply_comm x _ _).trans hlα, ?_, hαn, ?_, ?_⟩ <;>
          simp [g.apply_comm x (ah x) (sh x), g.apply_comm x (l x) (sh x), hsα, hsl, hsn, hss])
      (fun x ↦ by rw [Set.pair_comm])).mp hinv x₀)
  refine ⟨x₀, rfl, hm1, hm2, hni1, hni2, fun c₁ c₂ hc₁ hc₂ hunit {u v} hu hv ↦ ?_⟩
  let _ : PreconnectedSpace U := kerrEx_rotPosDomain_preconnected
  exact flowchart_no_nullFieldSheetFoliation_of_neither_involutive g
    (kerrBL_rotated_equipartition U 1 1 hU (fun _ ↦ 1) contDiff_const)
    (fun x ↦ (kerrBL_rotated_shear_nonzero U 1 1 hU (fun _ ↦ 1) contDiff_const
      one_ne_zero one_ne_zero x one_ne_zero).2)
    hni1 hni2 c₁ c₂ hc₁ hc₂ hunit hu hv

end Papers.arxiv_2603_14046
end
