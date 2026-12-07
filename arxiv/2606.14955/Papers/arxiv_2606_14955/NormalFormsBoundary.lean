module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julie C. Blackwood, Katerina Nik, Simon
   Nik, "Dynamics of Coral-Macroalgae Interactions under Crowding", arXiv:2606.14955,
   https://arxiv.org/abs/2606.14955. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.InvariantSubmanifold
public import Papers.arxiv_2606_14955.Bifurcation

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Center-Manifold Normal-Form Reductions at Boundary Equilibria

This module formalizes the general center-manifold implicit-function and jet lemmas together with
Appendix A(i)--A(ii) of Blackwood, Nik, and Nik (`arXiv:2606.14955`):

- Local center-manifold implicit graph construction `implicitCenterGraph` and second-order reduced
  flow jet theorems (`reducedFlow_jet_and_saddleNode`, `reducedFlow_jet_and_saddleNode_order`).
- **Appendix A(i)**: Linear diagonalization, time rescaling, center-manifold reduction, quadratic
  reduced-flow coefficient `c_{2,0} + c_{\delta+1,0} \mathbf{1}_{\{\delta = 1\}}`, equivalence
  with Eq. (5.4), and saddle-node classification at `B = (x_B, 0)` at `g = g₁`
  (`appendixA_eqB`).
- **Appendix A(ii)**: Translated and diagonalized normal form Eqs. (A.5)--(A.6), quadratic
  center-manifold reduction, equivalence of `A_{2,0} \neq 0` with Eq. (5.5), and saddle-node
  classification at `C = (0, y_C)` at `g = g₀` (`appendixA_eqC`).

Appendix A(iii) and **Proposition 5.6** are completed in
`Papers.arxiv_2606_14955.NormalFormsInterior`.
-/

public section

open Filter Matrix Set Topology
open scoped ContDiff

namespace Papers.arxiv_2606_14955

noncomputable section

/-! ### 1. Local Center-Manifold Implicit Function and Jet Helpers -/

theorem hasFDerivAt_div_const_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x) (c : ℝ) :
    HasFDerivAt (fun q ↦ f q / c) ((1 / c) • f') x := by
  have hfun : (fun q ↦ f q / c) = fun q ↦ (1 / c) * f q := by
    ext q; ring
  rw [hfun]
  exact hf.const_mul (1 / c)

/-- Graph-lifting map `(x, y) ↦ (x, H(x, y))` used to solve `H(x, φ(x)) = 0` via the inverse
function theorem around `(0, 0)`. -/
def implicitCenterMap (H : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1, H q)

theorem implicitCenterMap_contDiffAt {H : ℝ × ℝ → ℝ} {n : ℕ}
    (hH_smooth : ContDiffAt ℝ n H (0, 0)) :
    ContDiffAt ℝ n (implicitCenterMap H) (0, 0) :=
  contDiffAt_fst.prodMk hH_smooth

theorem implicitCenterMap_hasFDerivAt {H : ℝ × ℝ → ℝ}
    (hH_fderiv : HasFDerivAt H (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0)) :
    HasFDerivAt (implicitCenterMap H)
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) :
        ℝ × ℝ →L[ℝ] ℝ × ℝ) (0, 0) := by
  refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk hH_fderiv).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun q ↦ Prod.ext (by simp) (by simp)

/-- Local `Cⁿ` implicit graph `x ↦ φ(x)` solving `H(x, φ(x)) = 0` near `0` when
`fderiv ℝ H (0, 0) = ContinuousLinearMap.snd ℝ ℝ ℝ`. -/
def implicitCenterGraph (H : ℝ × ℝ → ℝ) (n : ℕ)
    (hH_fderiv : HasFDerivAt H (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0))
    (hH_smooth : ContDiffAt ℝ n H (0, 0)) (hn : (n : WithTop ℕ∞) ≠ 0) : ℝ → ℝ :=
  fun x ↦
    ((implicitCenterMap_contDiffAt hH_smooth).localInverse
      (implicitCenterMap_hasFDerivAt hH_fderiv) hn (x, 0)).2

theorem implicitCenterGraph_props (H : ℝ × ℝ → ℝ) (n : ℕ) (hH0 : H (0, 0) = 0)
    (hH_fderiv : HasFDerivAt H (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0))
    (hH_smooth : ContDiffAt ℝ n H (0, 0)) (hn : (n : WithTop ℕ∞) ≠ 0) :
    let φ := implicitCenterGraph H n hH_fderiv hH_smooth hn
    ContDiffAt ℝ n φ 0 ∧ φ 0 = 0 ∧ ∀ᶠ x in 𝓝 (0 : ℝ), H (x, φ x) = 0 := by
  intro φ
  set hf := implicitCenterMap_contDiffAt hH_smooth
  set hf' := implicitCenterMap_hasFDerivAt hH_fderiv
  have hF0 : implicitCenterMap H (0, 0) = (0, 0) := by simp [implicitCenterMap, hH0]
  refine ⟨?_, ?_, ?_⟩
  · have hinv := hf.to_localInverse hf' hn
    rw [hF0] at hinv
    have hline : ContDiffAt ℝ n (fun x : ℝ ↦ (x, (0 : ℝ))) 0 :=
      (contDiff_id.prodMk contDiff_const).contDiffAt
    exact contDiffAt_snd.comp (0 : ℝ) (ContDiffAt.comp (0 : ℝ) hinv hline)
  · have happly := hf.localInverse_apply_image hf' hn
    rw [hF0] at happly
    dsimp only [φ, implicitCenterGraph]
    rw [happly]
  · have hrinv := (hf.hasStrictFDerivAt hf' hn).eventually_right_inverse
    rw [hF0] at hrinv
    have hline : Continuous (fun x : ℝ ↦ (x, (0 : ℝ))) := continuous_id.prodMk continuous_const
    have hev :
        ∀ᶠ x in 𝓝 (0 : ℝ), implicitCenterMap H (hf.localInverse hf' hn (x, 0)) = (x, 0) :=
      hline.continuousAt.tendsto.eventually (by simpa using hrinv)
    filter_upwards [hev] with x hx
    have h1 : (hf.localInverse hf' hn (x, 0)).1 = x := congrArg Prod.fst hx
    have h2 : H (hf.localInverse hf' hn (x, 0)) = 0 := congrArg Prod.snd hx
    dsimp only [φ, implicitCenterGraph]
    have hpair : hf.localInverse hf' hn (x, 0) = (x, (hf.localInverse hf' hn (x, 0)).2) := by
      ext <;> simp [h1]
    rwa [← hpair]

theorem deriv_eq_zero_of_comp_hasFDerivAt_snd {H : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}
    (hH_fderiv : HasFDerivAt H (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0))
    (hφ0 : φ 0 = 0) (hφ_diff : DifferentiableAt ℝ φ 0)
    (heq : ∀ᶠ x in 𝓝 (0 : ℝ), H (x, φ x) = 0) :
    deriv φ 0 = 0 := by
  have hcurve : HasDerivAt (fun x : ℝ ↦ (x, φ x)) (1, deriv φ 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk hφ_diff.hasDerivAt
  have hH_fderiv' : HasFDerivAt H (ContinuousLinearMap.snd ℝ ℝ ℝ) ((0 : ℝ), φ 0) := by
    simpa [hφ0] using hH_fderiv
  have hcomp : HasDerivAt (fun x : ℝ ↦ H (x, φ x)) (deriv φ 0) 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_snd'] using
      hH_fderiv'.comp_hasDerivAt (0 : ℝ) hcurve
  have hzero : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 := hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hcongr : HasDerivAt (fun x : ℝ ↦ H (x, φ x)) 0 0 := hzero.congr_of_eventuallyEq heq
  exact hcomp.unique hcongr

private lemma iteratedDeriv_two_eq_deriv_deriv (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 f x = deriv (deriv f) x := by
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]

theorem differentiableAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (deriv f) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x h1

theorem iteratedDeriv_two_comp_zero {F : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}
    (hF_smooth : ContDiffAt ℝ 2 F (0, 0)) (hφ_smooth : ContDiffAt ℝ 2 φ 0)
    (hφ0 : φ 0 = 0) (hφ1 : deriv φ 0 = 0) :
    iteratedDeriv 2 (fun x : ℝ ↦ F (x, φ x)) 0 =
      iteratedDeriv 2 (fun x : ℝ ↦ F (x, 0)) 0 +
        (fderiv ℝ F (0, 0)) (0, iteratedDeriv 2 φ 0) := by
  have hcurve_smooth : ContDiffAt ℝ 2 (fun x : ℝ ↦ (x, φ x)) 0 :=
    contDiffAt_id.prodMk hφ_smooth
  have hφ_c1 : ContDiffAt ℝ 1 φ 0 := hφ_smooth.of_le (by norm_num)
  have hφ'_diff : DifferentiableAt ℝ (deriv φ) 0 :=
    differentiableAt_deriv_of_contDiffAt_two hφ_smooth
  have hF_ev : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), ContDiffAt ℝ 2 F q :=
    hF_smooth.eventually (by norm_num)
  have hcurve_cont : ContinuousAt (fun x : ℝ ↦ (x, φ x)) 0 :=
    hcurve_smooth.continuousAt
  have hφ_ev : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 φ x :=
    hφ_smooth.eventually (by norm_num)
  have hd1 : (fun x : ℝ ↦ deriv (fun t : ℝ ↦ F (t, φ t)) x) =ᶠ[𝓝 (0 : ℝ)]
      fun x : ℝ ↦ (fderiv ℝ F (x, φ x)) (1, deriv φ x) := by
    have hF_ev' : ∀ᶠ q in 𝓝 ((0 : ℝ), φ 0), ContDiffAt ℝ 2 F q := by simpa [hφ0] using hF_ev
    filter_upwards [hcurve_cont.tendsto.eventually hF_ev', hφ_ev] with x hFx hφx
    have hFx1 : DifferentiableAt ℝ F (x, φ x) :=
      (hFx.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
    have hφx1 : DifferentiableAt ℝ φ x :=
      (hφx.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
    have hc : HasDerivAt (fun t : ℝ ↦ (t, φ t)) (1, deriv φ x) x :=
      (hasDerivAt_id x).prodMk hφx1.hasDerivAt
    exact (hFx1.hasFDerivAt.comp_hasDerivAt x hc).deriv
  have hd1_line : (fun x : ℝ ↦ deriv (fun t : ℝ ↦ F (t, 0)) x) =ᶠ[𝓝 (0 : ℝ)]
      fun x : ℝ ↦ (fderiv ℝ F (x, 0)) (1, 0) := by
    have hcont0 : ContinuousAt (fun x : ℝ ↦ (x, (0 : ℝ))) 0 :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont0.tendsto.eventually hF_ev] with x hFx
    have hFx1 : DifferentiableAt ℝ F (x, 0) :=
      (hFx.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
    have hc : HasDerivAt (fun t : ℝ ↦ (t, (0 : ℝ))) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ))
    exact (hFx1.hasFDerivAt.comp_hasDerivAt x hc).deriv
  have hdf : DifferentiableAt ℝ (fderiv ℝ F) (0, 0) :=
    (hF_smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcurve_d : HasDerivAt (fun x : ℝ ↦ (x, φ x)) (1, 0) 0 := by
    have h0' : ((1 : ℝ), deriv φ 0) = ((1 : ℝ), (0 : ℝ)) := by simp [hφ1]
    rw [← h0']
    exact (hasDerivAt_id (0 : ℝ)).prodMk ((hφ_c1.differentiableAt one_ne_zero).hasDerivAt)
  have hdf' : DifferentiableAt ℝ (fderiv ℝ F) ((0 : ℝ), φ 0) := by
    simpa [hφ0] using hdf
  have hdf_comp : HasDerivAt (fun x : ℝ ↦ fderiv ℝ F (x, φ x))
      ((fderiv ℝ (fderiv ℝ F) (0, 0)) (1, 0)) 0 := by
    have h1 := hdf'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcurve_d
    simpa only [Function.comp_def, hφ0] using h1
  have hvec_d : HasDerivAt (fun x : ℝ ↦ ((1 : ℝ), deriv φ x)) (0, iteratedDeriv 2 φ 0) 0 := by
    rw [iteratedDeriv_two_eq_deriv_deriv]
    exact (hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk hφ'_diff.hasDerivAt
  have hprod_d : HasDerivAt (fun x : ℝ ↦ (fderiv ℝ F (x, φ x)) (1, deriv φ x))
      ((fderiv ℝ (fderiv ℝ F) (0, 0)) (1, 0) (1, 0) +
        (fderiv ℝ F (0, 0)) (0, iteratedDeriv 2 φ 0)) 0 := by
    have h1 := hdf_comp.clm_apply hvec_d
    simpa only [hφ0, hφ1, add_comm] using h1
  have hline_d : HasDerivAt (fun x : ℝ ↦ (x, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) (0 : ℝ) :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hdf_at : HasFDerivAt (fderiv ℝ F)
      (fderiv ℝ (fderiv ℝ F) ((0 : ℝ), (0 : ℝ))) ((0 : ℝ), (0 : ℝ)) :=
    hdf.hasFDerivAt
  have hdf_line : HasDerivAt (fun x : ℝ ↦ (fderiv ℝ F (x, 0)) (1, 0))
      ((fderiv ℝ (fderiv ℝ F) (0, 0)) (1, 0) (1, 0)) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ fderiv ℝ F (x, (0 : ℝ)))
        ((fderiv ℝ (fderiv ℝ F) (0, 0)) (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hdf_at hline_d
    have h2 := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) h1
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using h2
  rw [iteratedDeriv_two_eq_deriv_deriv, iteratedDeriv_two_eq_deriv_deriv,
    hd1.deriv_eq, hd1_line.deriv_eq, hprod_d.deriv, hdf_line.deriv]

theorem iteratedDeriv_two_sq_zero :
    iteratedDeriv 2 (fun x : ℝ ↦ x ^ 2) 0 = 2 := by
  rw [iteratedDeriv_two_eq_deriv_deriv]
  have hd : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
    ext x
    simp
  rw [hd]
  have hd2 : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) * x) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
  exact hd2.deriv

theorem iteratedDeriv_two_pow_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    iteratedDeriv 2 (fun x : ℝ ↦ x ^ m) 0 = 0 := by
  rw [iteratedDeriv_two_eq_deriv_deriv]
  have hd : deriv (fun x : ℝ ↦ x ^ m) = fun x : ℝ ↦ (m : ℝ) * x ^ (m - 1) := by
    ext x
    exact (hasDerivAt_pow m x).deriv
  rw [hd]
  have hd2 : HasDerivAt (fun x : ℝ ↦ (m : ℝ) * x ^ (m - 1))
      ((m : ℝ) * ((m - 1 : ℕ) * (0 : ℝ) ^ (m - 1 - 1))) 0 :=
    (hasDerivAt_pow (m - 1) (0 : ℝ)).const_mul (m : ℝ)
  rw [hd2.deriv, zero_pow (by omega), mul_zero, mul_zero]

theorem iteratedDeriv_two_pow_succ {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv 2 (fun x : ℝ ↦ x ^ (k + 1)) 0 = if k = 1 then 2 else 0 := by
  rcases eq_or_ne k 1 with rfl | hk1
  · exact iteratedDeriv_two_sq_zero
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk1]
    exact iteratedDeriv_two_pow_of_three_le (by omega)

theorem iteratedDeriv_two_mul_of_eq_zero {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (hg0 : g 0 = 0) (hg1 : deriv g 0 = 0) :
    iteratedDeriv 2 (fun x : ℝ ↦ f x * g x) 0 = f 0 * iteratedDeriv 2 g 0 := by
  have hf_c1 : ContDiffAt ℝ 1 f 0 := hf.of_le (by norm_num)
  have hg_c1 : ContDiffAt ℝ 1 g 0 := hg.of_le (by norm_num)
  have hd1 : deriv (fun x : ℝ ↦ f x * g x) =ᶠ[𝓝 (0 : ℝ)]
      fun x : ℝ ↦ deriv f x * g x + f x * deriv g x := by
    filter_upwards [hf_c1.eventually (by norm_num), hg_c1.eventually (by norm_num)] with x hfx hgx
    have hfx' : DifferentiableAt ℝ f x := hfx.differentiableAt one_ne_zero
    have hgx' : DifferentiableAt ℝ g x := hgx.differentiableAt one_ne_zero
    exact (hfx'.hasDerivAt.mul hgx'.hasDerivAt).deriv
  have hf0_diff : DifferentiableAt ℝ f 0 := hf_c1.differentiableAt one_ne_zero
  have hg0_diff : DifferentiableAt ℝ g 0 := hg_c1.differentiableAt one_ne_zero
  have hf1_diff : DifferentiableAt ℝ (deriv f) 0 :=
    differentiableAt_deriv_of_contDiffAt_two hf
  have hg1_diff : DifferentiableAt ℝ (deriv g) 0 :=
    differentiableAt_deriv_of_contDiffAt_two hg
  have hd2 : HasDerivAt (fun x : ℝ ↦ deriv f x * g x + f x * deriv g x)
      ((deriv (deriv f) 0 * g 0 + deriv f 0 * deriv g 0) +
        (deriv f 0 * deriv g 0 + f 0 * deriv (deriv g) 0)) 0 :=
    (hf1_diff.hasDerivAt.mul hg0_diff.hasDerivAt).add
      (hf0_diff.hasDerivAt.mul hg1_diff.hasDerivAt)
  rw [iteratedDeriv_two_eq_deriv_deriv, iteratedDeriv_two_eq_deriv_deriv,
    hd1.deriv_eq, hd2.deriv, hg0, hg1]
  ring

theorem iteratedDeriv_two_cube_mul_eq_zero {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0) :
    iteratedDeriv 2 (fun x : ℝ ↦ x ^ 3 * g x) 0 = 0 := by
  have hfun : (fun x : ℝ ↦ x ^ 3 * g x) = fun x : ℝ ↦ x * (x ^ 2 * g x) := by
    ext x; ring
  rw [hfun]
  have hxg : ContDiffAt ℝ 2 (fun x : ℝ ↦ x ^ 2 * g x) 0 :=
    (contDiff_id.pow 2).contDiffAt.mul hg
  have hxg0 : (0 : ℝ) ^ 2 * g 0 = 0 := by ring
  have hxg1 : deriv (fun x : ℝ ↦ x ^ 2 * g x) 0 = 0 := by
    have hg0_diff : DifferentiableAt ℝ g 0 :=
      (hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * (0 : ℝ)) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    have hmul : HasDerivAt (fun x : ℝ ↦ x ^ 2 * g x)
        ((2 * (0 : ℝ)) * g 0 + (0 : ℝ) ^ 2 * deriv g 0) 0 :=
      hsq.mul hg0_diff.hasDerivAt
    rw [hmul.deriv]
    ring
  have h2 := iteratedDeriv_two_mul_of_eq_zero contDiffAt_id hxg hxg0 hxg1
  simpa using h2

theorem iteratedDeriv_two_quad_add_cube_mul (c₂₀ : ℝ) {g : ℝ → ℝ}
    (hg : ContDiffAt ℝ 2 g 0) :
    iteratedDeriv 2 (fun x : ℝ ↦ c₂₀ * x ^ 2 + x ^ 3 * g x) 0 = 2 * c₂₀ := by
  have h1 : ContDiffAt ℝ 2 (fun x : ℝ ↦ c₂₀ * x ^ 2) 0 :=
    (contDiff_const.mul (contDiff_id.pow 2)).contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun x : ℝ ↦ x ^ 3 * g x) 0 :=
    ((contDiff_id.pow 3).contDiffAt).mul hg
  rw [iteratedDeriv_fun_add h1 h2, iteratedDeriv_const_mul_field,
    iteratedDeriv_two_sq_zero, iteratedDeriv_two_cube_mul_eq_zero hg]
  ring

theorem hasFDerivAt_snd_add {Q : ℝ × ℝ → ℝ}
    (hQ_fderiv : HasFDerivAt Q (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0)) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 + Q q) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hadd := hsnd.fun_add hQ_fderiv
  rw [add_zero] at hadd
  exact hadd

theorem centerGraph_jet_props {Q : ℝ × ℝ → ℝ}
    (hQ0 : Q (0, 0) = 0) (hQ_fderiv : HasFDerivAt Q (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0))
    (hQ_smooth : ContDiffAt ℝ 2 Q (0, 0)) :
    let φ := implicitCenterGraph (fun q ↦ q.2 + Q q) 2
      (hasFDerivAt_snd_add hQ_fderiv) (contDiffAt_snd.add hQ_smooth) (by norm_num)
    ContDiffAt ℝ 2 φ 0 ∧
      φ 0 = 0 ∧
      deriv φ 0 = 0 ∧
      iteratedDeriv 2 φ 0 = -iteratedDeriv 2 (fun x : ℝ ↦ Q (x, 0)) 0 := by
  intro φ
  have hH0 : (fun q : ℝ × ℝ ↦ q.2 + Q q) (0, 0) = 0 := by simp [hQ0]
  have hH_fderiv := hasFDerivAt_snd_add hQ_fderiv
  have hH_smooth : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ q.2 + Q q) (0, 0) :=
    contDiffAt_snd.add hQ_smooth
  obtain ⟨hφ_smooth, hφ0, hev⟩ :=
    implicitCenterGraph_props (fun q ↦ q.2 + Q q) 2 hH0 hH_fderiv hH_smooth (by norm_num)
  have hφ_diff : DifferentiableAt ℝ φ 0 :=
    (hφ_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  have hφ1 : deriv φ 0 = 0 :=
    deriv_eq_zero_of_comp_hasFDerivAt_snd hH_fderiv hφ0 hφ_diff hev
  have hH_d2_zero : iteratedDeriv 2 (fun x : ℝ ↦ (fun q : ℝ × ℝ ↦ q.2 + Q q) (x, φ x)) 0 = 0 := by
    rw [Filter.EventuallyEq.iteratedDeriv_eq 2 hev]
    simp
  have hcomp := iteratedDeriv_two_comp_zero hH_smooth hφ_smooth hφ0 hφ1
  rw [hH_d2_zero, hH_fderiv.fderiv] at hcomp
  have hH_line : (fun x : ℝ ↦ (fun q : ℝ × ℝ ↦ q.2 + Q q) (x, 0)) = fun x : ℝ ↦ Q (x, 0) := by
    ext x; simp
  rw [hH_line] at hcomp
  simp only [ContinuousLinearMap.coe_snd'] at hcomp
  exact ⟨hφ_smooth, hφ0, hφ1, by linarith⟩

theorem reducedFlow_jet_and_saddleNode {P Q : ℝ × ℝ → ℝ}
    (hP0 : P (0, 0) = 0) (hP_fderiv : HasFDerivAt P (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0))
    (hP_smooth : ContDiffAt ℝ 2 P (0, 0))
    (hQ0 : Q (0, 0) = 0) (hQ_fderiv : HasFDerivAt Q (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0))
    (hQ_smooth : ContDiffAt ℝ 2 Q (0, 0)) :
    let φ := implicitCenterGraph (fun q ↦ q.2 + Q q) 2
      (hasFDerivAt_snd_add hQ_fderiv) (contDiffAt_snd.add hQ_smooth) (by norm_num)
    let ψ : ℝ → ℝ := fun x ↦ P (x, φ x)
    ContDiffAt ℝ 2 ψ 0 ∧
      ψ 0 = 0 ∧
      deriv ψ 0 = 0 ∧
      iteratedDeriv 2 ψ 0 = iteratedDeriv 2 (fun x : ℝ ↦ P (x, 0)) 0 ∧
      (iteratedDeriv 2 (fun x : ℝ ↦ P (x, 0)) 0 ≠ 0 →
        Dynamics.IsSaddleNodeAtZero (LinearMap.range (LinearMap.inl ℝ ℝ ℝ)) ψ) := by
  intro φ ψ
  obtain ⟨hφ_smooth, hφ0, hφ1, _⟩ := centerGraph_jet_props hQ0 hQ_fderiv hQ_smooth
  have hψ_smooth : ContDiffAt ℝ 2 ψ 0 := by
    have hP_smooth' : ContDiffAt ℝ 2 P ((0 : ℝ), φ 0) := by
      rwa [show φ 0 = 0 from hφ0]
    exact ContDiffAt.comp (0 : ℝ) hP_smooth' (contDiffAt_id.prodMk hφ_smooth)
  have hψ0 : ψ 0 = 0 := by
    change P (0, φ 0) = 0
    rw [show φ 0 = 0 from hφ0, hP0]
  have hψ1 : deriv ψ 0 = 0 := by
    have hφ_diff : DifferentiableAt ℝ φ 0 :=
      (hφ_smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
    have hcurve : HasDerivAt (fun x : ℝ ↦ (x, φ x)) (1, 0) 0 := by
      have h0' : ((1 : ℝ), deriv φ 0) = ((1 : ℝ), (0 : ℝ)) := by
        rw [show deriv φ 0 = 0 from hφ1]
      rw [← h0']
      exact (hasDerivAt_id (0 : ℝ)).prodMk hφ_diff.hasDerivAt
    have hP_fderiv' : HasFDerivAt P (0 : ℝ × ℝ →L[ℝ] ℝ) ((0 : ℝ), φ 0) := by
      rwa [show φ 0 = 0 from hφ0]
    have h1 := hP_fderiv'.comp_hasDerivAt (0 : ℝ) hcurve
    simpa only [ψ, Function.comp_def, zero_apply] using h1.deriv
  have hψ2 : iteratedDeriv 2 ψ 0 = iteratedDeriv 2 (fun x : ℝ ↦ P (x, 0)) 0 := by
    change iteratedDeriv 2 (fun x ↦ P (x, φ x)) 0 = iteratedDeriv 2 (fun x ↦ P (x, 0)) 0
    rw [iteratedDeriv_two_comp_zero hP_smooth hφ_smooth hφ0 hφ1, hP_fderiv.fderiv]
    simp
  refine ⟨hψ_smooth, hψ0, hψ1, hψ2, fun hne ↦ ?_⟩
  have hfinrank : Module.finrank ℝ (LinearMap.range (LinearMap.inl ℝ ℝ ℝ)) = 1 :=
    (LinearEquiv.ofInjective (LinearMap.inl ℝ ℝ ℝ) LinearMap.inl_injective).finrank_eq.symm.trans
      (Module.finrank_self ℝ)
  refine ⟨hfinrank, hψ_smooth, hψ0, hψ1, ?_⟩
  rw [hψ2]
  exact hne


theorem reducedFlow_jet_and_saddleNode_order (n : ℕ) (hn2 : 2 ≤ n)
    (hn : (n : WithTop ℕ∞) ≠ 0) {P Q : ℝ × ℝ → ℝ}
    (hP0 : P (0, 0) = 0) (hP_fderiv : HasFDerivAt P (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0))
    (hP_smooth : ContDiffAt ℝ n P (0, 0))
    (hQ0 : Q (0, 0) = 0) (hQ_fderiv : HasFDerivAt Q (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0))
    (hQ_smooth : ContDiffAt ℝ n Q (0, 0)) :
    let φ := implicitCenterGraph (fun q ↦ q.2 + Q q) n
      (hasFDerivAt_snd_add hQ_fderiv) (contDiffAt_snd.add hQ_smooth) hn
    let ψ : ℝ → ℝ := fun x ↦ P (x, φ x)
    ContDiffAt ℝ n φ 0 ∧
      φ 0 = 0 ∧
      deriv φ 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), φ x + Q (x, φ x) = 0) ∧
      ContDiffAt ℝ n ψ 0 ∧
      ψ 0 = 0 ∧
      deriv ψ 0 = 0 ∧
      iteratedDeriv 2 ψ 0 = iteratedDeriv 2 (fun x : ℝ ↦ P (x, 0)) 0 ∧
      (iteratedDeriv 2 (fun x : ℝ ↦ P (x, 0)) 0 ≠ 0 →
        Dynamics.IsSaddleNodeAtZero (LinearMap.range (LinearMap.inl ℝ ℝ ℝ)) ψ) := by
  intro φ ψ
  have hH0 : (fun q : ℝ × ℝ ↦ q.2 + Q q) (0, 0) = 0 := by simp [hQ0]
  have hH_fderiv := hasFDerivAt_snd_add hQ_fderiv
  have hH_smooth : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ q.2 + Q q) (0, 0) :=
    contDiffAt_snd.add hQ_smooth
  obtain ⟨hφ_smooth, hφ0, hev⟩ :=
    implicitCenterGraph_props (fun q ↦ q.2 + Q q) n hH0 hH_fderiv hH_smooth hn
  have hle2 : (2 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hn2
  have hφ_c2 : ContDiffAt ℝ 2 φ 0 := hφ_smooth.of_le hle2
  have hP_c2 : ContDiffAt ℝ 2 P (0, 0) := hP_smooth.of_le hle2
  have hφ_diff : DifferentiableAt ℝ φ 0 :=
    (hφ_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  have hφ1 : deriv φ 0 = 0 :=
    deriv_eq_zero_of_comp_hasFDerivAt_snd hH_fderiv hφ0 hφ_diff hev
  have hψ_smooth : ContDiffAt ℝ n ψ 0 := by
    have hP_smooth' : ContDiffAt ℝ n P ((0 : ℝ), φ 0) := by
      rwa [show φ 0 = 0 from hφ0]
    exact ContDiffAt.comp (0 : ℝ) hP_smooth' (contDiffAt_id.prodMk hφ_smooth)
  have hψ_c2 : ContDiffAt ℝ 2 ψ 0 := hψ_smooth.of_le hle2
  have hψ0 : ψ 0 = 0 := by
    change P (0, φ 0) = 0
    rw [show φ 0 = 0 from hφ0, hP0]
  have hψ1 : deriv ψ 0 = 0 := by
    have hcurve : HasDerivAt (fun x : ℝ ↦ (x, φ x)) (1, 0) 0 := by
      have h0' : ((1 : ℝ), deriv φ 0) = ((1 : ℝ), (0 : ℝ)) := by
        rw [show deriv φ 0 = 0 from hφ1]
      rw [← h0']
      exact (hasDerivAt_id (0 : ℝ)).prodMk hφ_diff.hasDerivAt
    have hP_fderiv' : HasFDerivAt P (0 : ℝ × ℝ →L[ℝ] ℝ) ((0 : ℝ), φ 0) := by
      rwa [show φ 0 = 0 from hφ0]
    have h1 := hP_fderiv'.comp_hasDerivAt (0 : ℝ) hcurve
    simpa only [ψ, Function.comp_def, zero_apply] using h1.deriv
  have hψ2 : iteratedDeriv 2 ψ 0 = iteratedDeriv 2 (fun x : ℝ ↦ P (x, 0)) 0 := by
    change iteratedDeriv 2 (fun x ↦ P (x, φ x)) 0 = iteratedDeriv 2 (fun x ↦ P (x, 0)) 0
    rw [iteratedDeriv_two_comp_zero hP_c2 hφ_c2 hφ0 hφ1, hP_fderiv.fderiv]
    simp
  refine ⟨hφ_smooth, hφ0, hφ1, hev, hψ_smooth, hψ0, hψ1, hψ2, fun hne ↦ ?_⟩
  have hfinrank : Module.finrank ℝ (LinearMap.range (LinearMap.inl ℝ ℝ ℝ)) = 1 :=
    (LinearEquiv.ofInjective (LinearMap.inl ℝ ℝ ℝ) LinearMap.inl_injective).finrank_eq.symm.trans
      (Module.finrank_self ℝ)
  refine ⟨hfinrank, hψ_c2, hψ0, hψ1, ?_⟩
  rw [hψ2]
  exact hne


theorem contDiffAt_deriv_of_succ {k : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) f x) :
    ContDiffAt ℝ k (deriv f) x := by
  have h1 : ContDiffAt ℝ k (fderiv ℝ f) x :=
    hf.fderiv_right (m := k) (by exact_mod_cast Nat.le_refl (k + 1))
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp x h1

theorem iteratedDeriv_four_mul_of_vanish {W g : ℝ → ℝ}
    (hW : ContDiffAt ℝ 4 W 0) (hg : ContDiffAt ℝ 4 g 0)
    (hg0 : g 0 = 0) (hg1 : deriv g 0 = 0)
    (hg2 : iteratedDeriv 2 g 0 = 0) (hg3 : iteratedDeriv 3 g 0 = 0) :
    iteratedDeriv 0 (fun x ↦ W x * g x) 0 = 0 ∧
      iteratedDeriv 1 (fun x ↦ W x * g x) 0 = 0 ∧
      iteratedDeriv 2 (fun x ↦ W x * g x) 0 = 0 ∧
      iteratedDeriv 3 (fun x ↦ W x * g x) 0 = 0 ∧
      iteratedDeriv 4 (fun x ↦ W x * g x) 0 = W 0 * iteratedDeriv 4 g 0 := by
  set W₁ := deriv W; set W₂ := deriv W₁; set W₃ := deriv W₂
  set g₁ := deriv g; set g₂ := deriv g₁; set g₃ := deriv g₂
  have hW₁_c3 : ContDiffAt ℝ 3 W₁ 0 := contDiffAt_deriv_of_succ (k := 3) hW
  have hW₂_c2 : ContDiffAt ℝ 2 W₂ 0 := contDiffAt_deriv_of_succ (k := 2) hW₁_c3
  have hW₃_c1 : ContDiffAt ℝ 1 W₃ 0 := contDiffAt_deriv_of_succ (k := 1) hW₂_c2
  have hg₁_c3 : ContDiffAt ℝ 3 g₁ 0 := contDiffAt_deriv_of_succ (k := 3) hg
  have hg₂_c2 : ContDiffAt ℝ 2 g₂ 0 := contDiffAt_deriv_of_succ (k := 2) hg₁_c3
  have hg₃_c1 : ContDiffAt ℝ 1 g₃ 0 := contDiffAt_deriv_of_succ (k := 1) hg₂_c2
  have hg₁_0 : g₁ 0 = 0 := hg1
  have hg₂_0 : g₂ 0 = 0 := by simpa [g₂, g₁, iteratedDeriv_succ, iteratedDeriv_zero] using hg2
  have hg₃_0 : g₃ 0 = 0 := by simpa [g₃, g₂, g₁, iteratedDeriv_succ, iteratedDeriv_zero] using hg3
  have hW_ev : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ W x :=
    (hW.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).eventually (by norm_num) |>.mono
      fun _ hx ↦ hx.differentiableAt one_ne_zero
  have hW₁_ev : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ W₁ x :=
    (hW₁_c3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).eventually (by norm_num) |>.mono
      fun _ hx ↦ hx.differentiableAt one_ne_zero
  have hW₂_ev : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ W₂ x :=
    (hW₂_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by norm_num) |>.mono
      fun _ hx ↦ hx.differentiableAt one_ne_zero
  have hg_ev : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ g x :=
    (hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).eventually (by norm_num) |>.mono
      fun _ hx ↦ hx.differentiableAt one_ne_zero
  have hg₁_ev : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ g₁ x :=
    (hg₁_c3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).eventually (by norm_num) |>.mono
      fun _ hx ↦ hx.differentiableAt one_ne_zero
  have hg₂_ev : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ g₂ x :=
    (hg₂_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by norm_num) |>.mono
      fun _ hx ↦ hx.differentiableAt one_ne_zero
  let p₁ : ℝ → ℝ := fun x ↦ W₁ x * g x + W x * g₁ x
  let p₂ : ℝ → ℝ := fun x ↦ W₂ x * g x + 2 * W₁ x * g₁ x + W x * g₂ x
  let p₃ : ℝ → ℝ := fun x ↦ W₃ x * g x + 3 * W₂ x * g₁ x + 3 * W₁ x * g₂ x + W x * g₃ x
  have hd1 : deriv (fun x ↦ W x * g x) =ᶠ[𝓝 (0 : ℝ)] p₁ := by
    filter_upwards [hW_ev, hg_ev] with x hWx hgx
    exact (hWx.hasDerivAt.mul hgx.hasDerivAt).deriv
  have hd2 : deriv p₁ =ᶠ[𝓝 (0 : ℝ)] p₂ := by
    filter_upwards [hW_ev, hW₁_ev, hg_ev, hg₁_ev] with x hWx hW1x hgx hg1x
    have hsum := (hW1x.hasDerivAt.mul hgx.hasDerivAt).add (hWx.hasDerivAt.mul hg1x.hasDerivAt)
    exact (hsum.congr_deriv (by dsimp [p₂]; ring)).deriv
  have hd3 : deriv p₂ =ᶠ[𝓝 (0 : ℝ)] p₃ := by
    filter_upwards [hW_ev, hW₁_ev, hW₂_ev, hg_ev, hg₁_ev, hg₂_ev] with
      x hWx hW1x hW2x hgx hg1x hg2x
    have ha := hW2x.hasDerivAt.mul hgx.hasDerivAt
    have hb := (hW1x.hasDerivAt.const_mul 2).mul hg1x.hasDerivAt
    have hc := hWx.hasDerivAt.mul hg2x.hasDerivAt
    exact (((ha.add hb).add hc).congr_deriv (by dsimp [p₃]; ring)).deriv
  have h0_val : iteratedDeriv 0 (fun x ↦ W x * g x) 0 = 0 := by simp [hg0]
  have h1_val : iteratedDeriv 1 (fun x ↦ W x * g x) 0 = 0 := by
    rw [iteratedDeriv_one, hd1.self_of_nhds]; simp [p₁, hg0, hg₁_0]
  have h2_val : iteratedDeriv 2 (fun x ↦ W x * g x) 0 = 0 := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hd1.deriv_eq, hd2.self_of_nhds]; simp [p₂, hg0, hg₁_0, hg₂_0]
  have h3_val : iteratedDeriv 3 (fun x ↦ W x * g x) 0 = 0 := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hd1.deriv.deriv_eq, hd2.deriv_eq, hd3.self_of_nhds]
    simp [p₃, hg0, hg₁_0, hg₂_0, hg₃_0]
  have hW_d0 : DifferentiableAt ℝ W 0 :=
    (hW.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).differentiableAt one_ne_zero
  have hW₁_d0 : DifferentiableAt ℝ W₁ 0 :=
    (hW₁_c3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableAt one_ne_zero
  have hW₂_d0 : DifferentiableAt ℝ W₂ 0 :=
    (hW₂_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  have hW₃_d0 : DifferentiableAt ℝ W₃ 0 := hW₃_c1.differentiableAt one_ne_zero
  have hg_d0 : DifferentiableAt ℝ g 0 :=
    (hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).differentiableAt one_ne_zero
  have hg₁_d0 : DifferentiableAt ℝ g₁ 0 :=
    (hg₁_c3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableAt one_ne_zero
  have hg₂_d0 : DifferentiableAt ℝ g₂ 0 :=
    (hg₂_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  have hg₃_d0 : DifferentiableAt ℝ g₃ 0 := hg₃_c1.differentiableAt one_ne_zero
  have hp₃_d0 : HasDerivAt p₃ (W 0 * deriv g₃ 0) 0 := by
    have ht1 := hW₃_d0.hasDerivAt.mul hg_d0.hasDerivAt
    have ht2 := (hW₂_d0.hasDerivAt.const_mul 3).mul hg₁_d0.hasDerivAt
    have ht3 := (hW₁_d0.hasDerivAt.const_mul 3).mul hg₂_d0.hasDerivAt
    have ht4 := hW_d0.hasDerivAt.mul hg₃_d0.hasDerivAt
    refine (((ht1.add ht2).add ht3).add ht4).congr_deriv ?_
    have hd_g0 : deriv g 0 = 0 := hg₁_0
    have hd_g1 : deriv g₁ 0 = 0 := hg₂_0
    have hd_g2 : deriv g₂ 0 = 0 := hg₃_0
    rw [hg0, hd_g0, hg₁_0, hd_g1, hg₂_0, hd_g2, hg₃_0]
    ring
  have h4_val : iteratedDeriv 4 (fun x ↦ W x * g x) 0 = W 0 * iteratedDeriv 4 g 0 := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hd1.deriv.deriv.deriv_eq, hd2.deriv.deriv_eq, hd3.deriv_eq, hp₃_d0.deriv]
  exact ⟨h0_val, h1_val, h2_val, h3_val, h4_val⟩

/-! ### 2. Appendix A(i): Normal Form at `B = (x_B, 0)` at `g = g₁` -/

/-- Nonzero stable eigenvalue `λ₁ = -(γ - g₁ - n) < 0` of `J(B)` at `g = g₁`. -/
@[expose] def eigenvalueB1 (p : ModelParams) : ℝ :=
  -(p.γ - g1 p - p.n)

theorem eigenvalueB1_def (p : ModelParams) :
    eigenvalueB1 p = -(p.γ - g1 p - p.n) :=
  rfl

theorem eigenvalueB1_apply (p : ModelParams) :
    eigenvalueB1 p = -(p.γ - g1 p - p.n) :=
  rfl

theorem eigenvalueB1_neg {p : ModelParams} (h : GeneralAssumptions p) :
    eigenvalueB1 p < 0 := by
  rw [eigenvalueB1_apply]
  linarith [(g1_mem_Ioo h).2]

/-- Linear change of variables `T_B(x̄, ȳ) = ((-x_B(a - γ - g₁) x̄ + ȳ) / λ₁, x̄)`
diagonalizing `J(B)` at `g = g₁` (Eqs. (A.1)--(A.2)). -/
@[expose] def normalCoordsInvB (p : ModelParams) (q : ℝ × ℝ) : ℝ × ℝ :=
  let xb := xB (p.withGrazing (g1 p))
  ((-xb * (p.a - p.γ - g1 p) * q.1 + q.2) / eigenvalueB1 p, q.1)

theorem normalCoordsInvB_def (p : ModelParams) (q : ℝ × ℝ) :
    normalCoordsInvB p q =
      ((-xB (p.withGrazing (g1 p)) * (p.a - p.γ - g1 p) * q.1 + q.2) / eigenvalueB1 p, q.1) :=
  rfl

theorem normalCoordsInvB_apply (p : ModelParams) (x y : ℝ) :
    normalCoordsInvB p (x, y) =
      ((-xB (p.withGrazing (g1 p)) * (p.a - p.γ - g1 p) * x + y) / eigenvalueB1 p, x) :=
  rfl

/-- Inverse linear transformation `T_B⁻¹(X, Y) = (Y, λ₁ X + x_B(a - γ - g₁) Y)` at `B`. -/
@[expose] def normalCoordsFwdB (p : ModelParams) (X : ℝ × ℝ) : ℝ × ℝ :=
  let xb := xB (p.withGrazing (g1 p))
  (X.2, eigenvalueB1 p * X.1 + xb * (p.a - p.γ - g1 p) * X.2)

theorem normalCoordsFwdB_def (p : ModelParams) (X : ℝ × ℝ) :
    normalCoordsFwdB p X =
      (X.2, eigenvalueB1 p * X.1 + xB (p.withGrazing (g1 p)) * (p.a - p.γ - g1 p) * X.2) :=
  rfl

theorem normalCoordsFwdB_apply (p : ModelParams) (X Y : ℝ) :
    normalCoordsFwdB p (X, Y) =
      (Y, eigenvalueB1 p * X + xB (p.withGrazing (g1 p)) * (p.a - p.γ - g1 p) * Y) :=
  rfl

theorem normalCoordsFwdB_normalCoordsInvB {p : ModelParams} (h : GeneralAssumptions p)
    (q : ℝ × ℝ) :
    normalCoordsFwdB p (normalCoordsInvB p q) = q := by
  have hlam : eigenvalueB1 p ≠ 0 := (eigenvalueB1_neg h).ne
  rcases q with ⟨x, y⟩
  simp only [normalCoordsInvB_apply, normalCoordsFwdB_apply, Prod.mk.injEq, true_and]
  field_simp [hlam]
  ring

/-- Center component `P_B(x̄, ȳ)` of the time-rescaled normal form Eq. (A.3)
at `B` (`τ = λ₁ t`). -/
@[expose] def normalFieldPB (p : ModelParams) (q : ℝ × ℝ) : ℝ :=
  let p₁ := p.withGrazing (g1 p)
  let X := normalCoordsInvB p q
  (normalCoordsFwdB p (planarField p₁ (X.1 + xB p₁, X.2))).1 / eigenvalueB1 p

theorem normalFieldPB_def (p : ModelParams) (q : ℝ × ℝ) :
    normalFieldPB p q =
      (normalCoordsFwdB p
        (planarField (p.withGrazing (g1 p))
          ((normalCoordsInvB p q).1 + xB (p.withGrazing (g1 p)), (normalCoordsInvB p q).2))).1 /
        eigenvalueB1 p :=
  rfl

theorem normalFieldPB_apply (p : ModelParams) (x y : ℝ) :
    normalFieldPB p (x, y) =
      (normalCoordsFwdB p
        (planarField (p.withGrazing (g1 p))
          ((normalCoordsInvB p (x, y)).1 + xB (p.withGrazing (g1 p)),
            (normalCoordsInvB p (x, y)).2))).1 /
        eigenvalueB1 p :=
  rfl

/-- Hyperbolic component `Q_B(x̄, ȳ) = ȳ_τ - ȳ` of the time-rescaled normal form
Eq. (A.3) at `B` (`τ = λ₁ t`). -/
@[expose] def normalFieldQB (p : ModelParams) (q : ℝ × ℝ) : ℝ :=
  let p₁ := p.withGrazing (g1 p)
  let X := normalCoordsInvB p q
  (normalCoordsFwdB p (planarField p₁ (X.1 + xB p₁, X.2))).2 / eigenvalueB1 p - q.2

theorem normalFieldQB_def (p : ModelParams) (q : ℝ × ℝ) :
    normalFieldQB p q =
      (normalCoordsFwdB p
        (planarField (p.withGrazing (g1 p))
          ((normalCoordsInvB p q).1 + xB (p.withGrazing (g1 p)), (normalCoordsInvB p q).2))).2 /
        eigenvalueB1 p - q.2 :=
  rfl

theorem normalFieldQB_apply (p : ModelParams) (x y : ℝ) :
    normalFieldQB p (x, y) =
      (normalCoordsFwdB p
        (planarField (p.withGrazing (g1 p))
          ((normalCoordsInvB p (x, y)).1 + xB (p.withGrazing (g1 p)),
            (normalCoordsInvB p (x, y)).2))).2 /
        eigenvalueB1 p - y :=
  rfl

/-- Quadratic coefficient `c_{2,0} = (x_B(a - γ - g₁)(a + b)/λ₁ - b)/λ₁` in
Eq. (A.2). -/
@[expose] def normalCoeffBC20 (p : ModelParams) : ℝ :=
  (xB (p.withGrazing (g1 p)) * (p.a - p.γ - g1 p) * (p.a + p.b) / eigenvalueB1 p - p.b) /
    eigenvalueB1 p

theorem normalCoeffBC20_def (p : ModelParams) :
    normalCoeffBC20 p =
      (xB (p.withGrazing (g1 p)) * (p.a - p.γ - g1 p) * (p.a + p.b) / eigenvalueB1 p - p.b) /
        eigenvalueB1 p :=
  rfl

theorem normalCoeffBC20_apply (p : ModelParams) :
    normalCoeffBC20 p =
      (xB (p.withGrazing (g1 p)) * (p.a - p.γ - g1 p) * (p.a + p.b) / eigenvalueB1 p - p.b) /
        eigenvalueB1 p :=
  rfl

/-- Crowding coefficient `c_{δ+1,0} = -d / λ₁` in Eq. (A.2). -/
@[expose] def normalCoeffBCk10 (p : ModelParams) : ℝ :=
  -p.d / eigenvalueB1 p

theorem normalCoeffBCk10_def (p : ModelParams) :
    normalCoeffBCk10 p = -p.d / eigenvalueB1 p :=
  rfl

theorem normalCoeffBCk10_apply (p : ModelParams) :
    normalCoeffBCk10 p = -p.d / eigenvalueB1 p :=
  rfl

private lemma hasFDerivAt_normalCoordsInvB (p : ModelParams) :
    HasFDerivAt (normalCoordsInvB p)
      (((-xB (p.withGrazing (g1 p)) * (p.a - p.γ - g1 p) / eigenvalueB1 p) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / eigenvalueB1 p) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) (0, 0) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦
      (-xB (p.withGrazing (g1 p)) * (p.a - p.γ - g1 p) * q.1 + q.2) / eigenvalueB1 p)
      ((-xB (p.withGrazing (g1 p)) * (p.a - p.γ - g1 p) / eigenvalueB1 p) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / eigenvalueB1 p) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
    have ha := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).const_mul
      (-xB (p.withGrazing (g1 p)) * (p.a - p.γ - g1 p))
    have hb := hasFDerivAt_div_const_real
      (ha.fun_add ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0)))) (eigenvalueB1 p)
    refine hb.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    ring
  exact h1.prodMk ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0)))

private lemma hasFDerivAt_normalCoordsFwdB (p : ModelParams) :
    HasFDerivAt (normalCoordsFwdB p)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((eigenvalueB1 p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (xB (p.withGrazing (g1 p)) * (p.a - p.γ - g1 p)) •
            ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) := by
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦
      eigenvalueB1 p * q.1 + xB (p.withGrazing (g1 p)) * (p.a - p.γ - g1 p) * q.2)
      ((eigenvalueB1 p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (xB (p.withGrazing (g1 p)) * (p.a - p.γ - g1 p)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
    have ha := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).const_mul
      (eigenvalueB1 p)
    have hb := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).const_mul
      (xB (p.withGrazing (g1 p)) * (p.a - p.γ - g1 p))
    exact ha.fun_add hb
  exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).prodMk h2

private lemma contDiff_normalCoordsInvB (p : ModelParams) :
    ContDiff ℝ 2 (normalCoordsInvB p) := by
  have h1 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦
      (-xB (p.withGrazing (g1 p)) * (p.a - p.γ - g1 p) * q.1 + q.2) / eigenvalueB1 p) :=
    ((contDiff_const.mul contDiff_fst).add contDiff_snd).div_const _
  exact h1.prodMk contDiff_fst

private lemma contDiff_normalCoordsFwdB (p : ModelParams) :
    ContDiff ℝ 2 (normalCoordsFwdB p) := by
  have h2 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦
      eigenvalueB1 p * q.1 + xB (p.withGrazing (g1 p)) * (p.a - p.γ - g1 p) * q.2) :=
    (contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)
  exact contDiff_snd.prodMk h2

/-- Origin vanishing, zero Jacobian, and `C²` regularity of `(P_B, Q_B)` at `(0, 0)`
(Eq. (A.3)). -/
theorem normalFieldB_jet_props {p : ModelParams} (h : GeneralAssumptions p)
    {k : ℕ} (hδ : p.δ = (k : ℝ)) :
    normalFieldPB p (0, 0) = 0 ∧
      HasFDerivAt (normalFieldPB p) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) ∧
      ContDiffAt ℝ 2 (normalFieldPB p) (0, 0) ∧
      normalFieldQB p (0, 0) = 0 ∧
      HasFDerivAt (normalFieldQB p) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) ∧
      ContDiffAt ℝ 2 (normalFieldQB p) (0, 0) := by
  have hg1 := g1_mem_Ioo h
  set p₁ := p.withGrazing (g1 p)
  have hp₁ : GeneralAssumptions p₁ := h.withGrazing hg1.1 (by linarith [hg1.2])
  have hlam_ne : eigenvalueB1 p ≠ 0 := (eigenvalueB1_neg h).ne
  have heqB0 : planarField p₁ (xB p₁, 0) = (0, 0) :=
    isEquilibrium_eqB hp₁
  have hP0 : normalFieldPB p (0, 0) = 0 := by
    rw [normalFieldPB_apply, normalCoordsInvB_apply]
    simp only [mul_zero, zero_add, zero_div]
    change (normalCoordsFwdB p (planarField p₁ (xB p₁, 0))).1 / eigenvalueB1 p = 0
    rw [heqB0]
    simp [normalCoordsFwdB_apply]
  have hQ0 : normalFieldQB p (0, 0) = 0 := by
    rw [normalFieldQB_apply, normalCoordsInvB_apply]
    simp only [mul_zero, zero_add, zero_div, sub_zero]
    change (normalCoordsFwdB p (planarField p₁ (xB p₁, 0))).2 / eigenvalueB1 p = 0
    rw [heqB0]
    simp [normalCoordsFwdB_apply]
  let g : ℝ × ℝ → ℝ × ℝ := fun q ↦
    normalCoordsFwdB p (planarField p₁ ((normalCoordsInvB p q).1 + xB p₁, (normalCoordsInvB p q).2))
  have hg0 : g (0, 0) = (0, 0) := by
    dsimp only [g]
    have h0 : ((normalCoordsInvB p (0, 0)).1 + xB p₁, (normalCoordsInvB p (0, 0)).2) =
        (xB p₁, 0) := by
      simp [normalCoordsInvB_apply]
    rw [h0, heqB0]
    simp [normalCoordsFwdB_apply]
  have hinner_at0 :
      ((normalCoordsInvB p (0, 0)).1 + xB p₁, (normalCoordsInvB p (0, 0)).2) = (xB p₁, 0) := by
    simp [normalCoordsInvB_apply]
  have hinner_fd : HasFDerivAt
      (fun q : ℝ × ℝ ↦ ((normalCoordsInvB p q).1 + xB p₁, (normalCoordsInvB p q).2))
      (((-xB p₁ * (p.a - p.γ - g1 p) / eigenvalueB1 p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 / eigenvalueB1 p) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) (0, 0) := by
    have h1 := hasFDerivAt_normalCoordsInvB p
    have hshift : HasFDerivAt (fun X : ℝ × ℝ ↦ (X.1 + xB p₁, X.2))
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (normalCoordsInvB p (0, 0)) := by
      have ha := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
        (x := normalCoordsInvB p (0, 0))).add_const (xB p₁)
      have hb := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := normalCoordsInvB p (0, 0))
      refine (ha.prodMk hb).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
      simp
    have hc := hshift.comp (0, 0) h1
    refine hc.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp [p₁]
  have hpf_fd : HasFDerivAt (planarField p₁)
      (ODE.prodMatrixCLM (planarJacobian p₁ (xB p₁) 0))
      ((normalCoordsInvB p (0, 0)).1 + xB p₁, (normalCoordsInvB p (0, 0)).2) := by
    rw [hinner_at0]
    exact hasFDerivAt_planarField hp₁.δ_pos (zero_ne_one : (0 : ℝ) ≠ 1)
  have hfwd_at0 :
      planarField p₁ ((normalCoordsInvB p (0, 0)).1 + xB p₁, (normalCoordsInvB p (0, 0)).2) =
        (0, 0) := by
    rw [hinner_at0, heqB0]
  have hfwd_fd : HasFDerivAt (normalCoordsFwdB p)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((eigenvalueB1 p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (xB p₁ * (p.a - p.γ - g1 p)) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (planarField p₁ ((normalCoordsInvB p (0, 0)).1 + xB p₁, (normalCoordsInvB p (0, 0)).2)) := by
    rw [hfwd_at0]
    exact hasFDerivAt_normalCoordsFwdB p
  have hg_fd := hfwd_fd.comp (0, 0) (hpf_fd.comp (0, 0) hinner_fd)
  have hg_fd_simp : HasFDerivAt g
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((eigenvalueB1 p) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) := by
    refine hg_fd.congr_fderiv ?_
    have hJ : planarJacobian p₁ (xB p₁) 0 =
        !![-(p.γ - g1 p - p.n), xB p₁ * (p.a - p.γ - g1 p);
           0, (p.a + p.b) / p.γ * (g1 p - g1 p)] := planarJacobian_eqB hp₁
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    ext
    · simp [ODE.prodMatrixCLM_apply, hJ]
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, ODE.prodMatrixCLM_apply, hJ, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_self, mul_zero, add_zero, zero_mul]
      have hlam_def : -(p.γ - g1 p - p.n) = eigenvalueB1 p := rfl
      rw [hlam_def]
      field_simp [hlam_ne]
      ring
  have hfst_g : HasFDerivAt (fun q : ℝ × ℝ ↦ (g q).1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((eigenvalueB1 p) • ContinuousLinearMap.snd ℝ ℝ ℝ))) (0, 0) := by
    have hfst0 : HasFDerivAt (ContinuousLinearMap.fst ℝ ℝ ℝ)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (g (0, 0)) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    exact hfst0.comp (0, 0) hg_fd_simp
  have hsnd_g : HasFDerivAt (fun q : ℝ × ℝ ↦ (g q).2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((eigenvalueB1 p) • ContinuousLinearMap.snd ℝ ℝ ℝ))) (0, 0) := by
    have hsnd0 : HasFDerivAt (ContinuousLinearMap.snd ℝ ℝ ℝ)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) (g (0, 0)) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    exact hsnd0.comp (0, 0) hg_fd_simp
  have hP_fd : HasFDerivAt (normalFieldPB p) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
    refine (hasFDerivAt_div_const_real hfst_g (eigenvalueB1 p)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp
  have hQ_fd : HasFDerivAt (normalFieldQB p) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
    have h2 := (hasFDerivAt_div_const_real hsnd_g (eigenvalueB1 p)).fun_sub
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0)))
    refine h2.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, zero_apply]
    field_simp [hlam_ne]
    ring
  have hg_c2 : ContDiffAt ℝ 2 g (0, 0) := by
    have hinner_c2 : ContDiff ℝ 2
        (fun q : ℝ × ℝ ↦ ((normalCoordsInvB p q).1 + xB p₁, (normalCoordsInvB p q).2)) :=
      ((contDiff_fst.comp (contDiff_normalCoordsInvB p)).add contDiff_const).prodMk
        (contDiff_snd.comp (contDiff_normalCoordsInvB p))
    have hpf_c2 : ContDiffAt ℝ 2 (planarField p₁)
        ((normalCoordsInvB p (0, 0)).1 + xB p₁, (normalCoordsInvB p (0, 0)).2) := by
      rw [hinner_at0]
      exact contDiffAt_planarField_of_nat p₁ hδ (zero_ne_one : (0 : ℝ) ≠ 1)
    have hcomp1 : ContDiffAt ℝ 2
        (fun q : ℝ × ℝ ↦
          planarField p₁ ((normalCoordsInvB p q).1 + xB p₁, (normalCoordsInvB p q).2)) (0, 0) :=
      ContDiffAt.comp (f := fun q : ℝ × ℝ ↦
        ((normalCoordsInvB p q).1 + xB p₁, (normalCoordsInvB p q).2))
        (0, 0) hpf_c2 hinner_c2.contDiffAt
    have hfwd_c2 : ContDiffAt ℝ 2 (normalCoordsFwdB p)
        (planarField p₁ ((normalCoordsInvB p (0, 0)).1 + xB p₁, (normalCoordsInvB p (0, 0)).2)) :=
      (contDiff_normalCoordsFwdB p).contDiffAt
    exact hfwd_c2.comp (0, 0) hcomp1
  have hP_c2 : ContDiffAt ℝ 2 (normalFieldPB p) (0, 0) :=
    (contDiffAt_fst.comp (0, 0) hg_c2).div_const (eigenvalueB1 p)
  have hQ_c2 : ContDiffAt ℝ 2 (normalFieldQB p) (0, 0) :=
    ((contDiffAt_snd.comp (0, 0) hg_c2).div_const (eigenvalueB1 p)).sub contDiffAt_snd
  exact ⟨hP0, hP_fd, hP_c2, hQ0, hQ_fd, hQ_c2⟩

/-- Exact quadratic jet of `P_B(x̄, 0)` at `0` (Eq. (A.2a)):
`iteratedDeriv 2 (fun x ↦ P_B(x, 0)) 0 = 2 * (c_{2,0} + if k = 1 then c_{k+1,0} else 0)`. -/
theorem iteratedDeriv_two_normalFieldPB_zero {p : ModelParams} (h : GeneralAssumptions p)
    {k : ℕ} (hδ : p.δ = (k : ℝ)) :
    iteratedDeriv 2 (fun x : ℝ ↦ normalFieldPB p (x, 0)) 0 =
      2 * (normalCoeffBC20 p + if k = 1 then normalCoeffBCk10 p else 0) := by
  have hk_pos : 1 ≤ k := by
    have : (0 : ℝ) < (k : ℝ) := hδ ▸ h.δ_pos
    exact_mod_cast this
  have hlam_ne : eigenvalueB1 p ≠ 0 := (eigenvalueB1_neg h).ne
  have hab_ne : p.a + p.b ≠ 0 := h.a_add_b_pos.ne'
  have hγ_ne : p.γ ≠ 0 := h.γ_pos.ne'
  have hfun : (fun x : ℝ ↦ normalFieldPB p (x, 0)) =
      fun x : ℝ ↦ normalCoeffBC20 p * x ^ 2 + normalCoeffBCk10 p * x ^ (k + 1) := by
    ext x
    simp only [normalFieldPB_apply, normalCoordsInvB_apply, normalCoordsFwdB_apply,
      planarField_apply, coralFactor_apply, normalCoeffBC20_apply, normalCoeffBCk10_apply,
      xB_def, ModelParams.withGrazing_g, g1_apply, ModelParams.withGrazing_γ,
      ModelParams.withGrazing_n, ModelParams.withGrazing_a, ModelParams.withGrazing_b,
      ModelParams.withGrazing_m₀, ModelParams.withGrazing_d, ModelParams.withGrazing_δ, hδ,
      Real.rpow_natCast, add_zero]
    field_simp [hlam_ne, hab_ne, hγ_ne]
    ring
  rw [hfun]
  have h1 : ContDiffAt ℝ 2 (fun x : ℝ ↦ normalCoeffBC20 p * x ^ 2) 0 :=
    (contDiff_const.mul (contDiff_id.pow 2)).contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun x : ℝ ↦ normalCoeffBCk10 p * x ^ (k + 1)) 0 :=
    (contDiff_const.mul (contDiff_id.pow (k + 1))).contDiffAt
  rw [iteratedDeriv_fun_add h1 h2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_two_sq_zero, iteratedDeriv_two_pow_succ hk_pos]
  split_ifs <;> ring

/-- Equivalence between nonvanishing of the quadratic coefficient of `ψ_B` and Eq. (5.4)
(`june.tex`, lines 1134--1138). -/
theorem iteratedDeriv_two_normalFieldPB_ne_zero_iff {p : ModelParams} (h : GeneralAssumptions p)
    {k : ℕ} (hδ : p.δ = (k : ℝ)) :
    iteratedDeriv 2 (fun x : ℝ ↦ normalFieldPB p (x, 0)) 0 ≠ 0 ↔ nondegTranscritB p k := by
  rw [iteratedDeriv_two_normalFieldPB_zero h hδ, nondegTranscritB_iff]
  have hlam_ne : eigenvalueB1 p ≠ 0 := (eigenvalueB1_neg h).ne
  have hab_ne : p.a + p.b ≠ 0 := h.a_add_b_pos.ne'
  have hγ_ne : p.γ ≠ 0 := h.γ_pos.ne'
  have hid :
      2 * (normalCoeffBC20 p + if k = 1 then normalCoeffBCk10 p else 0) =
        2 * (p.a + p.b) / (p.γ * eigenvalueB1 p) *
          (g1 p - (p.a - p.γ + p.γ / (p.a + p.b) * (p.b + if k = 1 then p.d else 0))) := by
    have hxb_eq : xB (p.withGrazing (g1 p)) = -eigenvalueB1 p / p.γ := by
      rw [xB_def, eigenvalueB1_apply]
      simp only [ModelParams.withGrazing_g, ModelParams.withGrazing_n, ModelParams.withGrazing_γ]
      field_simp [hγ_ne]
      ring
    simp only [normalCoeffBC20_apply, normalCoeffBCk10_apply, hxb_eq]
    split_ifs <;>
      · field_simp [hlam_ne, hab_ne, hγ_ne]
        ring
  rw [hid]
  have hpref_ne : 2 * (p.a + p.b) / (p.γ * eigenvalueB1 p) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hab_ne) (mul_ne_zero hγ_ne hlam_ne)
  rw [ne_eq, mul_eq_zero, not_or, sub_eq_zero]
  exact ⟨fun h2 ↦ h2.2, fun hnd ↦ ⟨hpref_ne, hnd⟩⟩

/-- **Appendix A(i)**: Under `(GA)`, `δ = k ∈ ℕ`, and Eq. (5.4), the
center-manifold reduced flow `ψ_B(x̄) = P_B(x̄, φ_B(x̄))` at `B = (x_B, 0)` at `g = g₁` has
nonvanishing quadratic jet `2(c_{2,0} + c_{k+1,0} 1_{k=1})` and defines a saddle-node point
at `0`. -/
theorem appendixA_eqB {p : ModelParams} (h : GeneralAssumptions p)
    {k : ℕ} (hδ : p.δ = (k : ℝ)) (hnd : nondegTranscritB p k) :
    let hjet := normalFieldB_jet_props h hδ
    let φ_B := implicitCenterGraph (fun q ↦ q.2 + normalFieldQB p q) 2
      (hasFDerivAt_snd_add hjet.2.2.2.2.1) (contDiffAt_snd.add hjet.2.2.2.2.2) (by norm_num)
    let ψ_B : ℝ → ℝ := fun x ↦ normalFieldPB p (x, φ_B x)
    ContDiffAt ℝ 2 ψ_B 0 ∧
      ψ_B 0 = 0 ∧
      deriv ψ_B 0 = 0 ∧
      iteratedDeriv 2 ψ_B 0 = 2 * (normalCoeffBC20 p + if k = 1 then normalCoeffBCk10 p else 0) ∧
      iteratedDeriv 2 ψ_B 0 ≠ 0 ∧
      Dynamics.IsSaddleNodeAtZero (LinearMap.range (LinearMap.inl ℝ ℝ ℝ)) ψ_B := by
  intro hjet φ_B ψ_B
  obtain ⟨hψ_c2, hψ0, hψ1, hψ2, hsn⟩ :=
    reducedFlow_jet_and_saddleNode hjet.1 hjet.2.1 hjet.2.2.1
      hjet.2.2.2.1 hjet.2.2.2.2.1 hjet.2.2.2.2.2
  have hP2 := iteratedDeriv_two_normalFieldPB_zero h hδ
  have hne := (iteratedDeriv_two_normalFieldPB_ne_zero_iff h hδ).mpr hnd
  refine ⟨hψ_c2, hψ0, hψ1, hψ2.trans hP2, ?_, hsn hne⟩
  rw [hψ2]
  exact hne

/-! ### 3. Appendix A(ii): Normal Form at `C = (0, y_C)` at `g = g₀` -/

/-- Nonzero stable eigenvalue `μ₂ = -(b y_C + δ d y_C^δ) < 0` of `J(C)` at `g = g₀`. -/
@[expose] def eigenvalueC2 (p : ModelParams) : ℝ :=
  -(p.b * yC p + p.δ * p.d * (yC p) ^ p.δ)

theorem eigenvalueC2_def (p : ModelParams) :
    eigenvalueC2 p = -(p.b * yC p + p.δ * p.d * (yC p) ^ p.δ) :=
  rfl

theorem eigenvalueC2_apply (p : ModelParams) :
    eigenvalueC2 p = -(p.b * yC p + p.δ * p.d * (yC p) ^ p.δ) :=
  rfl

theorem eigenvalueC2_neg {p : ModelParams} (h : GeneralAssumptions p) :
    eigenvalueC2 p < 0 := by
  rw [eigenvalueC2_apply]
  have hyC := yC_pos h
  have hpow : 0 < (yC p) ^ p.δ := Real.rpow_pos_of_pos hyC _
  have h1 : 0 < p.b * yC p := mul_pos h.b_pos hyC
  have h2 : 0 < p.δ * p.d * (yC p) ^ p.δ := mul_pos (mul_pos h.δ_pos h.d_pos) hpow
  linarith

/-- Forward linear diagonalizing map `(x̄, ȳ) = (X, -(a + b) y_C X + μ₂ Y)` at `C`
(`june.tex`, line 1159). -/
@[expose] def normalCoordsFwdC (p : ModelParams) (X : ℝ × ℝ) : ℝ × ℝ :=
  (X.1, -(p.a + p.b) * yC p * X.1 + eigenvalueC2 p * X.2)

theorem normalCoordsFwdC_def (p : ModelParams) (X : ℝ × ℝ) :
    normalCoordsFwdC p X = (X.1, -(p.a + p.b) * yC p * X.1 + eigenvalueC2 p * X.2) :=
  rfl

theorem normalCoordsFwdC_apply (p : ModelParams) (X Y : ℝ) :
    normalCoordsFwdC p (X, Y) = (X, -(p.a + p.b) * yC p * X + eigenvalueC2 p * Y) :=
  rfl

/-- Inverse linear diagonalizing map `(X, Y) = (x̄, (ȳ + (a + b) y_C x̄) / μ₂)` at `C`. -/
@[expose] def normalCoordsInvC (p : ModelParams) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1, (q.2 + (p.a + p.b) * yC p * q.1) / eigenvalueC2 p)

theorem normalCoordsInvC_def (p : ModelParams) (q : ℝ × ℝ) :
    normalCoordsInvC p q = (q.1, (q.2 + (p.a + p.b) * yC p * q.1) / eigenvalueC2 p) :=
  rfl

theorem normalCoordsInvC_apply (p : ModelParams) (x y : ℝ) :
    normalCoordsInvC p (x, y) = (x, (y + (p.a + p.b) * yC p * x) / eigenvalueC2 p) :=
  rfl

theorem normalCoordsFwdC_normalCoordsInvC {p : ModelParams} (h : GeneralAssumptions p)
    (q : ℝ × ℝ) :
    normalCoordsFwdC p (normalCoordsInvC p q) = q := by
  have hmu : eigenvalueC2 p ≠ 0 := (eigenvalueC2_neg h).ne
  rcases q with ⟨x, y⟩
  simp only [normalCoordsInvC_apply, normalCoordsFwdC_apply, Prod.mk.injEq, true_and]
  field_simp [hmu]
  ring

/-- Center component `P_C(x̄, ȳ)` of the time-rescaled normal form Eqs. (A.5)--(A.6a) at `C`
(`τ = μ₂ t`). -/
@[expose] def normalFieldPC (p : ModelParams) (q : ℝ × ℝ) : ℝ :=
  let p₀ := p.withGrazing (g0 p)
  let X := normalCoordsInvC p q
  (normalCoordsFwdC p (planarField p₀ (X.1, yC p + X.2))).1 / eigenvalueC2 p

theorem normalFieldPC_def (p : ModelParams) (q : ℝ × ℝ) :
    normalFieldPC p q =
      (normalCoordsFwdC p
        (planarField (p.withGrazing (g0 p))
          ((normalCoordsInvC p q).1, yC p + (normalCoordsInvC p q).2))).1 /
        eigenvalueC2 p :=
  rfl

theorem normalFieldPC_apply (p : ModelParams) (x y : ℝ) :
    normalFieldPC p (x, y) =
      (normalCoordsFwdC p
        (planarField (p.withGrazing (g0 p))
          ((normalCoordsInvC p (x, y)).1, yC p + (normalCoordsInvC p (x, y)).2))).1 /
        eigenvalueC2 p :=
  rfl

/-- Hyperbolic component `Q_C(x̄, ȳ) = ȳ_τ - ȳ` of the time-rescaled normal form
Eqs. (A.5)--(A.6b) at `C` (`τ = μ₂ t`). -/
@[expose] def normalFieldQC (p : ModelParams) (q : ℝ × ℝ) : ℝ :=
  let p₀ := p.withGrazing (g0 p)
  let X := normalCoordsInvC p q
  (normalCoordsFwdC p (planarField p₀ (X.1, yC p + X.2))).2 / eigenvalueC2 p - q.2

theorem normalFieldQC_def (p : ModelParams) (q : ℝ × ℝ) :
    normalFieldQC p q =
      (normalCoordsFwdC p
        (planarField (p.withGrazing (g0 p))
          ((normalCoordsInvC p q).1, yC p + (normalCoordsInvC p q).2))).2 /
        eigenvalueC2 p - q.2 :=
  rfl

theorem normalFieldQC_apply (p : ModelParams) (x y : ℝ) :
    normalFieldQC p (x, y) =
      (normalCoordsFwdC p
        (planarField (p.withGrazing (g0 p))
          ((normalCoordsInvC p (x, y)).1, yC p + (normalCoordsInvC p (x, y)).2))).2 /
        eigenvalueC2 p - y :=
  rfl

/-- Quadratic coefficient `A_{2,0} = ((a + b) y_C / μ₂²) ((a - γ) - g₀/(1 - y_C)²) - γ / μ₂`
in Eq. (A.6a). -/
@[expose] def normalCoeffCA20 (p : ModelParams) : ℝ :=
  ((p.a + p.b) * yC p / (eigenvalueC2 p) ^ 2) *
    ((p.a - p.γ) - g0 p / (1 - yC p) ^ 2) - p.γ / eigenvalueC2 p

theorem normalCoeffCA20_def (p : ModelParams) :
    normalCoeffCA20 p =
      ((p.a + p.b) * yC p / (eigenvalueC2 p) ^ 2) *
        ((p.a - p.γ) - g0 p / (1 - yC p) ^ 2) - p.γ / eigenvalueC2 p :=
  rfl

theorem normalCoeffCA20_apply (p : ModelParams) :
    normalCoeffCA20 p =
      ((p.a + p.b) * yC p / (eigenvalueC2 p) ^ 2) *
        ((p.a - p.γ) - g0 p / (1 - yC p) ^ 2) - p.γ / eigenvalueC2 p :=
  rfl

private lemma hasFDerivAt_normalCoordsInvC (p : ModelParams) :
    HasFDerivAt (normalCoordsInvC p)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((p.a + p.b) * yC p / eigenvalueC2 p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 / eigenvalueC2 p) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) := by
  have h2 : HasFDerivAt
      (fun q : ℝ × ℝ ↦ (q.2 + (p.a + p.b) * yC p * q.1) / eigenvalueC2 p)
      (((p.a + p.b) * yC p / eigenvalueC2 p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / eigenvalueC2 p) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
    have ha := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).fun_add
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).const_mul
        ((p.a + p.b) * yC p))
    refine (hasFDerivAt_div_const_real ha (eigenvalueC2 p)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    ring
  exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).prodMk h2

private lemma hasFDerivAt_normalCoordsFwdC (p : ModelParams) :
    HasFDerivAt (normalCoordsFwdC p)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((-(p.a + p.b) * yC p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (eigenvalueC2 p) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) := by
  have h2 : HasFDerivAt
      (fun q : ℝ × ℝ ↦ -(p.a + p.b) * yC p * q.1 + eigenvalueC2 p * q.2)
      ((-(p.a + p.b) * yC p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (eigenvalueC2 p) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).const_mul
      (-(p.a + p.b) * yC p)).fun_add
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).const_mul (eigenvalueC2 p))
  exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).prodMk h2

private lemma contDiff_normalCoordsInvC (p : ModelParams) :
    ContDiff ℝ 2 (normalCoordsInvC p) :=
  contDiff_fst.prodMk ((contDiff_snd.add (contDiff_const.mul contDiff_fst)).div_const _)

private lemma contDiff_normalCoordsFwdC (p : ModelParams) :
    ContDiff ℝ 2 (normalCoordsFwdC p) :=
  contDiff_fst.prodMk ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd))

/-- Origin vanishing, zero Jacobian, and `C²` regularity of `(P_C, Q_C)` at `(0, 0)` for every
`δ > 0` (Eq. (A.5)). -/
theorem normalFieldC_jet_props {p : ModelParams} (h : GeneralAssumptions p) :
    normalFieldPC p (0, 0) = 0 ∧
      HasFDerivAt (normalFieldPC p) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) ∧
      ContDiffAt ℝ 2 (normalFieldPC p) (0, 0) ∧
      normalFieldQC p (0, 0) = 0 ∧
      HasFDerivAt (normalFieldQC p) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) ∧
      ContDiffAt ℝ 2 (normalFieldQC p) (0, 0) := by
  have hord := thresholds_ordering h
  have hyC := yC_mem_Ioo h
  set p₀ := p.withGrazing (g0 p)
  have hp₀ : GeneralAssumptions p₀ := h.withGrazing hord.1 (by linarith [hord.2.1, hord.2.2])
  have hyC_eq : yC p₀ = yC p := yC_withGrazing h hord.1 (by linarith [hord.2.1, hord.2.2])
  have hg0_eq : g0 p₀ = g0 p := g0_withGrazing h hord.1 (by linarith [hord.2.1, hord.2.2])
  have hmu_ne : eigenvalueC2 p ≠ 0 := (eigenvalueC2_neg h).ne
  have heqC0 : planarField p₀ (0, yC p) = (0, 0) := by
    rw [← hyC_eq]
    exact isEquilibrium_eqC hp₀
  have hP0 : normalFieldPC p (0, 0) = 0 := by
    rw [normalFieldPC_apply, normalCoordsInvC_apply]
    simp only [mul_zero, add_zero, zero_div]
    change (normalCoordsFwdC p (planarField p₀ (0, yC p))).1 / eigenvalueC2 p = 0
    rw [heqC0]
    simp [normalCoordsFwdC_apply]
  have hQ0 : normalFieldQC p (0, 0) = 0 := by
    rw [normalFieldQC_apply, normalCoordsInvC_apply]
    simp only [mul_zero, add_zero, zero_div, sub_zero]
    change (normalCoordsFwdC p (planarField p₀ (0, yC p))).2 / eigenvalueC2 p = 0
    rw [heqC0]
    simp [normalCoordsFwdC_apply]
  let g : ℝ × ℝ → ℝ × ℝ := fun q ↦
    normalCoordsFwdC p
      (planarField p₀ ((normalCoordsInvC p q).1, yC p + (normalCoordsInvC p q).2))
  have hg0 : g (0, 0) = (0, 0) := by
    dsimp only [g]
    have h0 : ((normalCoordsInvC p (0, 0)).1, yC p + (normalCoordsInvC p (0, 0)).2) =
        (0, yC p) := by
      simp [normalCoordsInvC_apply]
    rw [h0, heqC0]
    simp [normalCoordsFwdC_apply]
  have hinner_at0 :
      ((normalCoordsInvC p (0, 0)).1, yC p + (normalCoordsInvC p (0, 0)).2) = (0, yC p) := by
    simp [normalCoordsInvC_apply]
  have hinner_fd : HasFDerivAt
      (fun q : ℝ × ℝ ↦ ((normalCoordsInvC p q).1, yC p + (normalCoordsInvC p q).2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((p.a + p.b) * yC p / eigenvalueC2 p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 / eigenvalueC2 p) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) := by
    have h1 := hasFDerivAt_normalCoordsInvC p
    have hshift : HasFDerivAt (fun X : ℝ × ℝ ↦ (X.1, yC p + X.2))
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (normalCoordsInvC p (0, 0)) := by
      have ha := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := normalCoordsInvC p (0, 0))
      have hb := (hasFDerivAt_const (yC p) (normalCoordsInvC p (0, 0))).fun_add
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := normalCoordsInvC p (0, 0)))
      refine (ha.prodMk hb).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
      simp
    have hc := hshift.comp (0, 0) h1
    refine hc.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp
  have hpf_fd : HasFDerivAt (planarField p₀)
      (ODE.prodMatrixCLM (planarJacobian p₀ 0 (yC p)))
      ((normalCoordsInvC p (0, 0)).1, yC p + (normalCoordsInvC p (0, 0)).2) := by
    rw [hinner_at0]
    exact hasFDerivAt_planarField hp₀.δ_pos hyC.2.ne
  have hfwd_at0 :
      planarField p₀ ((normalCoordsInvC p (0, 0)).1, yC p + (normalCoordsInvC p (0, 0)).2) =
        (0, 0) := by
    rw [hinner_at0, heqC0]
  have hfwd_fd : HasFDerivAt (normalCoordsFwdC p)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((-(p.a + p.b) * yC p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (eigenvalueC2 p) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (planarField p₀ ((normalCoordsInvC p (0, 0)).1, yC p + (normalCoordsInvC p (0, 0)).2)) := by
    rw [hfwd_at0]
    exact hasFDerivAt_normalCoordsFwdC p
  have hg_fd := hfwd_fd.comp (0, 0) (hpf_fd.comp (0, 0) hinner_fd)
  have hg_fd_simp : HasFDerivAt g
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((eigenvalueC2 p) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) := by
    refine hg_fd.congr_fderiv ?_
    have hJ := planarJacobian_eqC hp₀
    rw [hyC_eq, hg0_eq] at hJ
    change planarJacobian p₀ 0 (yC p) =
      !![(g0 p - g0 p) / (1 - yC p), 0;
         -(p.a + p.b) * yC p, -(p.b * yC p + p.δ * p.d * yC p ^ p.δ)] at hJ
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    ext
    · simp [ODE.prodMatrixCLM_apply, hJ]
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, ODE.prodMatrixCLM_apply, hJ, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_self, zero_div, zero_mul, add_zero]
      have hmu_def : -(p.b * yC p + p.δ * p.d * yC p ^ p.δ) = eigenvalueC2 p := rfl
      rw [hmu_def]
      field_simp [hmu_ne]
      ring
  have hfst_g : HasFDerivAt (fun q : ℝ × ℝ ↦ (g q).1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((eigenvalueC2 p) • ContinuousLinearMap.snd ℝ ℝ ℝ))) (0, 0) := by
    have hfst0 : HasFDerivAt (ContinuousLinearMap.fst ℝ ℝ ℝ)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (g (0, 0)) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    exact hfst0.comp (0, 0) hg_fd_simp
  have hsnd_g : HasFDerivAt (fun q : ℝ × ℝ ↦ (g q).2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((eigenvalueC2 p) • ContinuousLinearMap.snd ℝ ℝ ℝ))) (0, 0) := by
    have hsnd0 : HasFDerivAt (ContinuousLinearMap.snd ℝ ℝ ℝ)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) (g (0, 0)) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    exact hsnd0.comp (0, 0) hg_fd_simp
  have hP_fd : HasFDerivAt (normalFieldPC p) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
    refine (hasFDerivAt_div_const_real hfst_g (eigenvalueC2 p)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp
  have hQ_fd : HasFDerivAt (normalFieldQC p) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
    have h2 := (hasFDerivAt_div_const_real hsnd_g (eigenvalueC2 p)).fun_sub
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0)))
    refine h2.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, zero_apply]
    field_simp [hmu_ne]
    ring
  have hg_c2 : ContDiffAt ℝ 2 g (0, 0) := by
    have hinner_c2 : ContDiff ℝ 2
        (fun q : ℝ × ℝ ↦ ((normalCoordsInvC p q).1, yC p + (normalCoordsInvC p q).2)) :=
      (contDiff_fst.comp (contDiff_normalCoordsInvC p)).prodMk
        (contDiff_const.add (contDiff_snd.comp (contDiff_normalCoordsInvC p)))
    have hpf_c2 : ContDiffAt ℝ 2 (planarField p₀)
        ((normalCoordsInvC p (0, 0)).1, yC p + (normalCoordsInvC p (0, 0)).2) := by
      rw [hinner_at0]
      exact contDiffAt_planarField_of_pos p₀ hyC.1.ne' hyC.2.ne
    have hcomp1 : ContDiffAt ℝ 2
        (fun q : ℝ × ℝ ↦
          planarField p₀ ((normalCoordsInvC p q).1, yC p + (normalCoordsInvC p q).2)) (0, 0) :=
      ContDiffAt.comp (f := fun q : ℝ × ℝ ↦
        ((normalCoordsInvC p q).1, yC p + (normalCoordsInvC p q).2))
        (0, 0) hpf_c2 hinner_c2.contDiffAt
    have hfwd_c2 : ContDiffAt ℝ 2 (normalCoordsFwdC p)
        (planarField p₀ ((normalCoordsInvC p (0, 0)).1, yC p + (normalCoordsInvC p (0, 0)).2)) :=
      (contDiff_normalCoordsFwdC p).contDiffAt
    exact hfwd_c2.comp (0, 0) hcomp1
  have hP_c2 : ContDiffAt ℝ 2 (normalFieldPC p) (0, 0) :=
    (contDiffAt_fst.comp (0, 0) hg_c2).div_const (eigenvalueC2 p)
  have hQ_c2 : ContDiffAt ℝ 2 (normalFieldQC p) (0, 0) :=
    ((contDiffAt_snd.comp (0, 0) hg_c2).div_const (eigenvalueC2 p)).sub contDiffAt_snd
  exact ⟨hP0, hP_fd, hP_c2, hQ0, hQ_fd, hQ_c2⟩

/-- Exact quadratic jet of `P_C(x̄, 0)` at `0` (Eq. (A.6a)):
`iteratedDeriv 2 (fun x ↦ P_C(x, 0)) 0 = 2 * A_{2,0}`. -/
theorem iteratedDeriv_two_normalFieldPC_zero {p : ModelParams} (h : GeneralAssumptions p) :
    iteratedDeriv 2 (fun x : ℝ ↦ normalFieldPC p (x, 0)) 0 = 2 * normalCoeffCA20 p := by
  have hyC := yC_mem_Ioo h
  have h1y_pos : 0 < 1 - yC p := sub_pos.mpr hyC.2
  have h1y_ne : 1 - yC p ≠ 0 := h1y_pos.ne'
  have hmu_ne : eigenvalueC2 p ≠ 0 := (eigenvalueC2_neg h).ne
  set kC : ℝ := (p.a + p.b) * yC p / eigenvalueC2 p
  let gC : ℝ → ℝ := fun x ↦
    -g0 p * kC ^ 2 / (eigenvalueC2 p * (1 - yC p) ^ 2 * (1 - yC p - kC * x))
  have hgC_c2 : ContDiffAt ℝ 2 gC 0 := by
    have hden0 : eigenvalueC2 p * (1 - yC p) ^ 2 * (1 - yC p - kC * 0) ≠ 0 := by
      simp only [mul_zero, sub_zero]
      exact mul_ne_zero (mul_ne_zero hmu_ne (pow_ne_zero 2 h1y_ne)) h1y_ne
    have hden : ContDiff ℝ 2
        (fun x : ℝ ↦ eigenvalueC2 p * (1 - yC p) ^ 2 * (1 - yC p - kC * x)) :=
      contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_id))
    exact contDiffAt_const.div hden.contDiffAt hden0
  have hev : (fun x : ℝ ↦ normalFieldPC p (x, 0)) =ᶠ[𝓝 (0 : ℝ)]
      fun x : ℝ ↦ normalCoeffCA20 p * x ^ 2 + x ^ 3 * gC x := by
    have hcont : Continuous (fun x : ℝ ↦ 1 - yC p - kC * x) :=
      continuous_const.sub (continuous_const.mul continuous_id)
    have hnhds : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < 1 - yC p - kC * x :=
      hcont.continuousAt.tendsto.eventually (lt_mem_nhds (by simpa using h1y_pos))
    filter_upwards [hnhds] with x hx
    set d : ℝ := 1 - yC p - kC * x
    have hd_ne : d ≠ 0 := hx.ne'
    have hden_eq : 1 - (yC p + (0 + (p.a + p.b) * yC p * x) / eigenvalueC2 p) = d := by
      dsimp [d, kC]; ring
    simp only [normalFieldPC_apply, normalCoordsInvC_apply, normalCoordsFwdC_apply,
      planarField_apply, macroFactor_apply,
      ModelParams.withGrazing_γ, ModelParams.withGrazing_n, ModelParams.withGrazing_a,
      ModelParams.withGrazing_g]
    rw [hden_eq, show (0 + (p.a + p.b) * yC p * x) / eigenvalueC2 p = kC * x by dsimp [kC]; ring]
    have hg0_def : g0 p = (1 - yC p) * (p.γ - p.n + (p.a - p.γ) * yC p) := g0_apply p
    have hca_def : normalCoeffCA20 p =
        (kC / eigenvalueC2 p) * ((p.a - p.γ) - g0 p / (1 - yC p) ^ 2) - p.γ / eigenvalueC2 p := by
      rw [normalCoeffCA20_apply]
      dsimp [kC]
      field_simp [hmu_ne]
    have hgC_eq : gC x = -g0 p * kC ^ 2 / (eigenvalueC2 p * (1 - yC p) ^ 2 * d) := rfl
    rw [hca_def, hgC_eq, hg0_def]
    field_simp [hmu_ne, h1y_ne, hd_ne]
    dsimp only [d]
    ring
  rw [Filter.EventuallyEq.iteratedDeriv_eq 2 hev,
    iteratedDeriv_two_quad_add_cube_mul (normalCoeffCA20 p) hgC_c2]

/-- Equivalence between nonvanishing of the quadratic coefficient `A_{2,0}` of `ψ_C` and
Eq. (5.5) (`june.tex`, line 1212). -/
theorem iteratedDeriv_two_normalFieldPC_ne_zero_iff {p : ModelParams} (h : GeneralAssumptions p) :
    iteratedDeriv 2 (fun x : ℝ ↦ normalFieldPC p (x, 0)) 0 ≠ 0 ↔ nondegTranscritC p := by
  rw [iteratedDeriv_two_normalFieldPC_zero h, nondegTranscritC_iff]
  have hyC := yC_mem_Ioo h
  have hyC_ne : yC p ≠ 0 := hyC.1.ne'
  have h1y_ne : 1 - yC p ≠ 0 := (sub_pos.mpr hyC.2).ne'
  have hab_ne : p.a + p.b ≠ 0 := h.a_add_b_pos.ne'
  have hmu_ne : eigenvalueC2 p ≠ 0 := (eigenvalueC2_neg h).ne
  have hrpow : yC p * (yC p) ^ (p.δ - 1) = (yC p) ^ p.δ := by
    rw [Real.rpow_sub_one hyC_ne p.δ]
    field_simp [hyC_ne]
  have hid :
      2 * normalCoeffCA20 p =
        2 * (p.a + p.b) * yC p / ((eigenvalueC2 p) ^ 2 * (1 - yC p) ^ 2) *
          ((1 - yC p) ^ 2 *
            (p.a - p.γ + p.γ * (p.b + p.δ * p.d * (yC p) ^ (p.δ - 1)) / (p.a + p.b)) - g0 p) := by
    simp only [normalCoeffCA20_apply, eigenvalueC2_apply]
    have hmu_eq : -(p.b * yC p + p.δ * p.d * (yC p) ^ p.δ) =
        -yC p * (p.b + p.δ * p.d * (yC p) ^ (p.δ - 1)) := by
      calc -(p.b * yC p + p.δ * p.d * (yC p) ^ p.δ)
          = -(p.b * yC p + p.δ * p.d * (yC p * (yC p) ^ (p.δ - 1))) := by rw [hrpow]
        _ = -yC p * (p.b + p.δ * p.d * (yC p) ^ (p.δ - 1)) := by ring
    rw [hmu_eq]
    field_simp [hyC_ne, h1y_ne, hab_ne, hmu_ne]
    ring
  rw [hid]
  have hpref_ne :
      2 * (p.a + p.b) * yC p / ((eigenvalueC2 p) ^ 2 * (1 - yC p) ^ 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hab_ne) hyC_ne)
      (mul_ne_zero (pow_ne_zero 2 hmu_ne) (pow_ne_zero 2 h1y_ne))
  rw [ne_eq, mul_eq_zero, not_or, sub_eq_zero]
  exact ⟨fun h2 ↦ Ne.symm h2.2, fun hnd ↦ ⟨hpref_ne, Ne.symm hnd⟩⟩

/-- **Appendix A(ii)**: Under `(GA)` and Eq. (5.5), for every `δ > 0`,
the center-manifold reduced flow `ψ_C(x̄) = P_C(x̄, φ_C(x̄))` at `C = (0, y_C)` at `g = g₀` has
nonvanishing quadratic jet `2 A_{2,0}` and defines a saddle-node point at `0`. -/
theorem appendixA_eqC {p : ModelParams} (h : GeneralAssumptions p)
    (hnd : nondegTranscritC p) :
    let hjet := normalFieldC_jet_props h
    let φ_C := implicitCenterGraph (fun q ↦ q.2 + normalFieldQC p q) 2
      (hasFDerivAt_snd_add hjet.2.2.2.2.1) (contDiffAt_snd.add hjet.2.2.2.2.2) (by norm_num)
    let ψ_C : ℝ → ℝ := fun x ↦ normalFieldPC p (x, φ_C x)
    ContDiffAt ℝ 2 ψ_C 0 ∧
      ψ_C 0 = 0 ∧
      deriv ψ_C 0 = 0 ∧
      iteratedDeriv 2 ψ_C 0 = 2 * normalCoeffCA20 p ∧
      iteratedDeriv 2 ψ_C 0 ≠ 0 ∧
      Dynamics.IsSaddleNodeAtZero (LinearMap.range (LinearMap.inl ℝ ℝ ℝ)) ψ_C := by
  intro hjet φ_C ψ_C
  obtain ⟨hψ_c2, hψ0, hψ1, hψ2, hsn⟩ :=
    reducedFlow_jet_and_saddleNode hjet.1 hjet.2.1 hjet.2.2.1
      hjet.2.2.2.1 hjet.2.2.2.2.1 hjet.2.2.2.2.2
  have hP2 := iteratedDeriv_two_normalFieldPC_zero h
  have hne := (iteratedDeriv_two_normalFieldPC_ne_zero_iff h).mpr hnd
  refine ⟨hψ_c2, hψ0, hψ1, hψ2.trans hP2, ?_, hsn hne⟩
  rw [hψ2]
  exact hne


end

end Papers.arxiv_2606_14955
