module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Saxton, Katarzyna Saxton, "Some
   remarks on structured Keyfitz-Kranzer systems", arXiv:2607.28860,
   https://arxiv.org/abs/2607.28860, DOI: https://doi.org/10.1007/s10659-026-10220-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2607_28860.CharacteristicScaling
public import Papers.arxiv_2607_28860.HypersphericalCoordinates
public import Papers.arxiv_2607_28860.LinearHyperbolic
public import Papers.arxiv_2607_28860.NonlinearityAndRadial
public import Papers.arxiv_2607_28860.PolarDecomposition
public import Papers.arxiv_2607_28860.ReducedSystems

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Breakdown of Smooth Solutions: Characteristic Riccati ODEs and the Off-$\Sigma$ Case

Formalization of Sections 3.1 and 3.2 of Ralph Saxton and Katarzyna Saxton, *Some remarks on
structured Keyfitz-Kranzer systems* (`arXiv:2607.28860`,
`Ohio-finref4.tex`, lines 471–524). Section 3.3
($\sigma$-characteristics and Subcases 1, 2i, 2ii, and 3) is formalized in
`Papers.arxiv_2607_28860.SigmaCharacteristics`. All results are proved under standard Lean axioms.

## Main declarations

- **Characteristic Riccati ODEs (Section 3.1, lines 479–506)**:
  `dirDerivVec_deriv_space_eq_neg_smul`, `dirDeriv_deriv_space_eq_neg_mul`,
  `dirDeriv_inv_deriv_space_eq_one`, `riccati_and_transport_ode_within`, `riccati_char_solution`,
  `dirDeriv_kkMu_deriv_lambda_eq_neg_mul`, `deriv_space_kkMu_radialWeighted_eq`,
  `dirDeriv_kkMu_deriv_z_eq_neg_mul`, `dirDeriv_kkMu_inv_deriv_z_eq_repaired`,
  `radialWeighted_characteristic_formulas`, `radialWeighted_lambda_deriv_formulas`.
- **Off-$\Sigma$ case $\lambda \neq \mu$ (Section 3.2, lines 510–524)**:
  `z_deriv_space_eq`, `z_deriv_space_polar_eq`, `inv_rad_smul_deriv_space_const_along_lambda`,
  `inv_rad_smul_deriv_angles_const_along_lambda`, `offSigma_nonEntry_along_mu`,
  `offSigma_rad_and_angles_bounded`, `offSigma_breakdown_iff_rad_deriv_blowup`.

## Formalization Notes

- **Line 501 of `Ohio-finref4.tex` (`arXiv:2607.28860`)**: Differentiating $D_\mu z = 0$ yields
  $D_\mu z_x = -\mu_x z_x$, so when $z_x \neq 0$,
  $D_\mu(z_x^{-1}) = \mu_x / z_x = \mu_z(z_0(\beta)) = \mu_0'(\beta) / z_0'(\beta)$ rather than
  $\mu_0'(\beta)$ (matching `\re{z11}` on line 502). Formalized in
  `dirDeriv_kkMu_inv_deriv_z_eq_repaired` and `radialWeighted_characteristic_formulas`, with
  counterexample `erratum_zx_nontrivialblow_counterexample` in `SigmaCharacteristics`.
-/

public section

noncomputable section

open Filter Metric Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2607_28860

section Helpers

private lemma slice_diffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {t x : ℝ} (hF : ContDiffAt ℝ 2 F (t, x)) :
    DifferentiableAt ℝ (fun s ↦ F (s, x)) t ∧ DifferentiableAt ℝ (fun y ↦ F (t, y)) x :=
  have h := hF.differentiableAt two_ne_zero
  ⟨h.comp t ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const x)),
   h.comp x ((differentiableAt_const t).prodMk (differentiableAt_id (𝕜 := ℝ)))⟩

private lemma nhds_slice_mem {U : Set (ℝ × ℝ)} (hU : IsOpen U) {t x : ℝ} (htx : (t, x) ∈ U) :
    ∀ᶠ y in 𝓝 x, (t, y) ∈ U :=
  (continuousAt_const.prodMk (continuousAt_id : ContinuousAt (id : ℝ → ℝ) x)).preimage_mem_nhds
    (hU.mem_nhds htx)

private lemma deriv_space_diffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {p : ℝ × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    DifferentiableAt ℝ (fun q ↦ deriv (fun y ↦ F (q.1, y)) q.2) p :=
  (((hF.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq
    ((hF.eventually (by norm_num)).mono fun _ hq ↦
      (TauCeti.hasDerivAt_slice_right (hq.differentiableAt two_ne_zero)).deriv)).differentiableAt
    one_ne_zero

private lemma contDiffAt_rad {n : ℕ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hne : u p ≠ 0) : ContDiffAt ℝ 2 (rad u) p :=
  (contDiffAt_id.norm ℝ hne).comp p hu

private lemma contDiffAt_unitTheta {n : ℕ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hne : u p ≠ 0) : ContDiffAt ℝ 2 (unitTheta u) p :=
  ((contDiffAt_rad hu hne).inv (norm_ne_zero_iff.mpr hne)).smul hu

private lemma contDiffAt_z {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {p : ℝ × ℝ} (hu : ContDiffAt ℝ 2 u p) (hne : u p ≠ 0)
    (hK : ContDiffAt ℝ 2 K (unitTheta u p)) :
    ContDiffAt ℝ 2 (fun q ↦ rad u q * K (unitTheta u q)) p :=
  (contDiffAt_rad hu hne).mul (hK.comp p (contDiffAt_unitTheta hu hne))

private lemma contDiffAt_rw_on {n : ℕ} {f : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)} (hne : ∀ p ∈ U, u p ≠ 0)
    (hK : ∀ p ∈ U, ContDiffAt ℝ 2 K (unitTheta u p))
    (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f (rad u p * K (unitTheta u p))) :
    ∀ p ∈ U, ContDiffAt ℝ 2 (fun w ↦ f (‖w‖ * K (‖w‖⁻¹ • w))) (u p) := fun p hp ↦
  ContDiffAt.comp (g := f) (f := fun w ↦ ‖w‖ * K (‖w‖⁻¹ • w)) (u p)
    (by simpa [rad_apply, unitTheta_apply] using hf p hp) <|
    (contDiffAt_id.norm ℝ (hne p hp)).mul <| ContDiffAt.comp (g := K) (f := fun w ↦ ‖w‖⁻¹ • w)
      (u p) (by simpa [unitTheta_apply] using hK p hp) <|
      ((contDiffAt_id.norm ℝ (hne p hp)).inv (norm_ne_zero_iff.mpr (hne p hp))).smul contDiffAt_id

private lemma hasDerivAt_muZ {f : ℝ → ℝ} {w : ℝ} (hf : ContDiffAt ℝ 2 f w) :
    HasDerivAt (fun s ↦ f s + s * deriv f s) (2 * deriv f w + w * deriv (deriv f) w) w := by
  have hd : DifferentiableAt ℝ (deriv f) w := by
    rw [show deriv f = fun y ↦ fderiv ℝ f y 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp w
      ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt).differentiableAt
  have h1 := (hf.differentiableAt two_ne_zero).hasDerivAt.fun_add
    ((hasDerivAt_id w).fun_mul hd.hasDerivAt)
  dsimp only [id_eq] at h1
  convert h1 using 1; ring

private lemma hasDerivAt_comp_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {F : E → ℝ} {γ : ℝ → E} {τ : ℝ} (hF : DifferentiableAt ℝ F (γ τ))
    (hγ : DifferentiableAt ℝ γ τ) :
    HasDerivAt (fun s ↦ F (γ s)) ⟪gradient F (γ τ), deriv γ τ⟫_ℝ τ := by
  have h := hF.hasGradientAt.hasFDerivAt.comp_hasDerivAt τ hγ.hasDerivAt
  rwa [InnerProductSpace.toDual_apply_apply] at h

private lemma const_within_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {I : Set ℝ} (hI : Convex ℝ I) (hf : ∀ t ∈ I, HasDerivWithinAt f 0 I t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : f t₁ = f t₂ := by
  have h := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hf (fun _ _ ↦ by simp) ht₂ ht₁
  simpa [sub_eq_zero] using norm_le_zero_iff.mp (h.trans_eq (zero_mul _))

private lemma inv_eq_of_mul_one_add {m m₀ a t : ℝ} (hm₀ : m₀ ≠ 0)
    (hprod : m * (1 + a * t) = m₀) : m ≠ 0 ∧ m⁻¹ = m₀⁻¹ * (1 + a * t) := by
  have hm : m ≠ 0 := fun h0 ↦ hm₀ (by simpa [h0] using hprod.symm)
  refine ⟨hm, ?_⟩
  have h1 := congrArg (fun v ↦ m⁻¹ * m₀⁻¹ * v) hprod
  have hL : m⁻¹ * m₀⁻¹ * (m * (1 + a * t)) = m₀⁻¹ * (1 + a * t) := by field_simp [hm, hm₀]
  have hR : m⁻¹ * m₀⁻¹ * m₀ = m⁻¹ := by field_simp [hm, hm₀]
  linarith

private lemma lt_neg_inv_of_pos_one_add {a t : ℝ} (ha : a < 0) (hpos : 0 < 1 + a * t) :
    t < -a⁻¹ := by
  have h := mul_lt_mul_of_pos_left (show -a * t < 1 by linarith) (inv_pos.mpr (neg_pos.mpr ha))
  rw [mul_one, ← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr ha.ne), one_mul] at h
  simpa [inv_neg] using h

private lemma tendsto_one_add_nhdsLT {a : ℝ} (ha : a < 0) :
    Tendsto (fun t : ℝ ↦ 1 + a * t) (𝓝[<] (-a⁻¹)) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    have h : Tendsto (fun t : ℝ ↦ 1 + a * t) (𝓝 (-a⁻¹)) (𝓝 (1 + a * (-a⁻¹))) :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.tendsto
    rw [show (1 + a * (-a⁻¹) : ℝ) = 0 by field_simp [ha.ne]; ring] at h
    exact h.mono_left nhdsWithin_le_nhds,
    eventually_of_mem self_mem_nhdsWithin fun t (ht : t < -a⁻¹) ↦
      calc (0 : ℝ) = 1 + a * (-a⁻¹) := by field_simp [ha.ne]; ring
        _ < 1 + a * t := add_lt_add_right (mul_lt_mul_of_neg_left ht ha) 1⟩

private lemma tendsto_div_one_add_atBot {a c : ℝ} (ha : a < 0) (hc : c < 0) :
    Tendsto (fun t : ℝ ↦ c / (1 + a * t)) (𝓝[<] (-a⁻¹)) atBot := by
  simpa [div_eq_mul_inv] using
    Tendsto.const_mul_atTop_of_neg hc (tendsto_inv_nhdsGT_zero.comp (tendsto_one_add_nhdsLT ha))

private lemma tendsto_div_one_add_atTop {a c : ℝ} (ha : a < 0) (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ c / (1 + a * t)) (𝓝[<] (-a⁻¹)) atTop := by
  simpa [div_eq_mul_inv] using
    (tendsto_inv_nhdsGT_zero.comp (tendsto_one_add_nhdsLT ha)).const_mul_atTop hc

private lemma kkMu_rw_eventuallyEq {n : ℕ} {f : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {p : ℝ × ℝ} (hu : ContinuousAt u p) (hne : u p ≠ 0)
    (hK : ContDiffAt ℝ 2 K (unitTheta u p))
    (hf : ContDiffAt ℝ 2 f (rad u p * K (unitTheta u p))) :
    (fun q ↦ kkMu (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) (u q)) =ᶠ[𝓝 p]
      fun q ↦ f (rad u q * K (unitTheta u q)) +
        rad u q * K (unitTheta u q) * deriv f (rad u q * K (unitTheta u q)) := by
  have hθ : ContinuousAt (unitTheta u) p := (hu.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul hu
  have hz : ContinuousAt (fun q ↦ rad u q * K (unitTheta u q)) p :=
    hu.norm.mul (hK.continuousAt.comp hθ)
  filter_upwards [hu.eventually_ne hne,
    hθ.eventually ((hK.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt two_ne_zero),
    hz.eventually ((hf.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt two_ne_zero)]
    with q hq hKq hfq
  rw [kkMu_def, inner_self_gradient_comp_radialWeighted hq hKq hfq]
  simp only [rad_apply, unitTheta_apply]; ring

private lemma angles_dirDeriv_zero_sol {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {ϑ : ℝ × ℝ → (Fin (n - 1) → ℝ)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hne : ∀ p ∈ U, u p ≠ 0)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 φ (u p)) (hsol : IsClassicalKKSol φ u U)
    (hΘ : ∀ p, unitTheta u p = polarSphere n (ϑ p)) (hϑ : ContDiffOn ℝ 2 ϑ U)
    (hnonsing : ∀ p ∈ U, ∀ k : Fin (n - 1), k.1 + 1 < n - 1 → Real.sin (ϑ p k) ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ U) (i : Fin (n - 1)) :
    dirDeriv (fun q ↦ φ (u q)) (fun q ↦ ϑ q i) p.1 p.2 = 0 := by
  have hux := (slice_diffAt (hu.contDiffAt (hU.mem_nhds hp))).2
  obtain ⟨hϑt, hϑx⟩ := slice_diffAt (hϑ.contDiffAt (hU.mem_nhds hp))
  exact dirDeriv_angles_eq_zero_of_dirDerivVec_polarSphere hΘ hϑt hϑx
    (hsol.dirDerivVec_unitTheta_eq_zero hp hux
      (((hφ p hp).differentiableAt two_ne_zero).comp p.2 hux) (hne p hp)) (hnonsing p hp) i

end Helpers

section TransportRiccatiODEs

/-- Differentiating $D_c F = 0$ in $x$ yields $D_c (F_x) = - c_x \cdot F_x$ (`lines 481–501`). -/
theorem dirDerivVec_deriv_space_eq_neg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ × ℝ → ℝ} {F : ℝ × ℝ → E} {t x : ℝ} (hF : ContDiffAt ℝ 2 F (t, x))
    (hc : DifferentiableAt ℝ (fun y ↦ c (t, y)) x)
    (hDF : ∀ᶠ y in 𝓝 x, dirDerivVec c F t y = 0) :
    dirDerivVec c (fun p ↦ deriv (fun y ↦ F (p.1, y)) p.2) t x =
      -(deriv (fun y ↦ c (t, y)) x • deriv (fun y ↦ F (t, y)) x) := by
  have hd2 := (hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hev := (hF.eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt two_ne_zero
  have hds := (continuousAt_id.prodMk continuousAt_const).eventually hev
  have hdy := (continuousAt_const.prodMk continuousAt_id).eventually hev
  have hFtx := (TauCeti.hasDerivAt_fderiv_apply_snd hd2 (1, 0)).congr_of_eventuallyEq
    (hdy.mono fun _ hy ↦ (TauCeti.fderiv_apply_mk_one_zero hy).symm)
  have hFxt := (TauCeti.hasDerivAt_fderiv_apply_fst hd2 (0, 1)).congr_of_eventuallyEq
    (hds.mono fun _ hs ↦ (TauCeti.hasDerivAt_slice_right hs).deriv)
  have hFxx := (TauCeti.hasDerivAt_fderiv_apply_snd hd2 (0, 1)).congr_of_eventuallyEq
    (hdy.mono fun _ hy ↦ (TauCeti.hasDerivAt_slice_right hy).deriv)
  dsimp only [id_eq] at hFtx hFxt hFxx
  have hsymm := (hF.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hdiff_y : HasDerivAt
      (fun y ↦ deriv (fun s ↦ F (s, y)) t + c (t, y) • deriv (fun z ↦ F (t, z)) y)
      (fderiv ℝ (fderiv ℝ F) (t, x) (0, 1) (1, 0) +
        (deriv (fun y ↦ c (t, y)) x • deriv (fun z ↦ F (t, z)) x +
          c (t, x) • fderiv ℝ (fderiv ℝ F) (t, x) (0, 1) (0, 1))) x := by
    have h1 := hFtx.fun_add (hc.hasDerivAt.fun_smul hFxx)
    rwa [add_comm (c (t, x) • _)] at h1
  have h0_eq := hdiff_y.unique ((hasDerivAt_const x 0).congr_of_eventuallyEq
    (hDF.mono fun y hy ↦ by simpa [dirDerivVec_apply] using hy))
  rw [dirDerivVec_apply]; dsimp only
  rw [hFxt.deriv, hFxx.deriv, ← hsymm]
  rw [add_comm (deriv (fun y ↦ c (t, y)) x • deriv (fun z ↦ F (t, z)) x), ← add_assoc] at h0_eq
  exact eq_neg_of_add_eq_zero_left h0_eq

/-- Scalar version: $D_c f = 0 \implies D_c (f_x) = - c_x f_x$. -/
theorem dirDeriv_deriv_space_eq_neg_mul {c f : ℝ × ℝ → ℝ} {t x : ℝ}
    (hf : ContDiffAt ℝ 2 f (t, x)) (hc : DifferentiableAt ℝ (fun y ↦ c (t, y)) x)
    (hDf : ∀ᶠ y in 𝓝 x, dirDeriv c f t y = 0) :
    dirDeriv c (fun p ↦ deriv (fun y ↦ f (p.1, y)) p.2) t x =
      -(deriv (fun y ↦ c (t, y)) x * deriv (fun y ↦ f (t, y)) x) :=
  dirDerivVec_deriv_space_eq_neg_smul (E := ℝ) hf hc hDf

private lemma dirDeriv_inv_deriv_space_eq {c g : ℝ × ℝ → ℝ} {t x : ℝ}
    (hg : ContDiffAt ℝ 2 g (t, x)) (hc : DifferentiableAt ℝ (fun y ↦ c (t, y)) x)
    (hDg : ∀ᶠ y in 𝓝 x, dirDeriv c g t y = 0) (hne : deriv (fun y ↦ g (t, y)) x ≠ 0) :
    dirDeriv c (fun p ↦ (deriv (fun y ↦ g (p.1, y)) p.2)⁻¹) t x =
      deriv (fun y ↦ c (t, y)) x / deriv (fun y ↦ g (t, y)) x := by
  have hgx := deriv_space_diffAt hg
  have ht0 := (hgx.comp t ((differentiableAt_id (𝕜 := ℝ)).prodMk
    (differentiableAt_const x))).hasDerivAt
  have hx0 := (hgx.comp x ((differentiableAt_const t).prodMk
    (differentiableAt_id (𝕜 := ℝ)))).hasDerivAt
  dsimp only [Function.comp_def, id_eq] at ht0 hx0
  have ht := ht0.fun_inv hne; have hx := hx0.fun_inv hne
  have hDgx := dirDeriv_deriv_space_eq_neg_mul hg hc hDg
  rw [dirDeriv_apply] at hDgx ⊢; dsimp only; rw [ht.deriv, hx.deriv]
  calc _ = -(deriv (fun y ↦ g (t, y)) x ^ 2)⁻¹ * (deriv (fun s ↦ deriv (fun y ↦ g (s, y)) x) t +
        c (t, x) * deriv (fun y ↦ deriv (fun w ↦ g (t, w)) y) x) := by ring
    _ = -(deriv (fun y ↦ g (t, y)) x ^ 2)⁻¹ *
        -(deriv (fun y ↦ c (t, y)) x * deriv (fun y ↦ g (t, y)) x) := by rw [hDgx]
    _ = deriv (fun y ↦ c (t, y)) x / deriv (fun y ↦ g (t, y)) x := by field_simp [hne]

/-- If `D_c c = 0` near `(t, x)` with `c` `C²` and `c_x (t, x) ≠ 0`, then `D_c (c_x⁻¹) = 1`. -/
theorem dirDeriv_inv_deriv_space_eq_one {c : ℝ × ℝ → ℝ} {t x : ℝ}
    (hc : ContDiffAt ℝ 2 c (t, x)) (hDc : ∀ᶠ y in 𝓝 x, dirDeriv c c t y = 0)
    (hne : deriv (fun y ↦ c (t, y)) x ≠ 0) :
    dirDeriv c (fun p ↦ (deriv (fun y ↦ c (p.1, y)) p.2)⁻¹) t x = 1 :=
  (dirDeriv_inv_deriv_space_eq hc (slice_diffAt hc).2 hDc hne).trans (div_self hne)

/-- Integrated Riccati and transport ODEs on convex `I ∋ 0`: `m' = -m²`, `q' = -m • q`. -/
theorem riccati_and_transport_ode_within {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℝ → ℝ} {q : ℝ → E} {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hm : ∀ t ∈ I, HasDerivWithinAt m (-(m t ^ 2)) I t)
    (hq : ∀ t ∈ I, HasDerivWithinAt q (-(m t) • q t) I t) {t : ℝ} (ht : t ∈ I) :
    0 < 1 + m 0 * t ∧ m t * (1 + m 0 * t) = m 0 ∧ (1 + m 0 * t) • q t = q 0 := by
  let a := min 0 t; let b := max 0 t; let J := Set.Icc a b
  have hJI : J ⊆ I := hI.ordConnected.uIcc_subset h0 ht
  have h0J : (0 : ℝ) ∈ J := ⟨min_le_left _ _, le_max_left _ _⟩
  have htJ : t ∈ J := ⟨min_le_right _ _, le_max_right _ _⟩
  let clamp : ℝ → ℝ := fun s ↦ max a (min b s)
  have hm_c : ContinuousOn m J := fun s hs ↦ (hm s (hJI hs)).continuousWithinAt.mono hJI
  have hm'_c : Continuous (m ∘ clamp) := hm_c.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    (fun _ ↦ ⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩)
  let M : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, (m ∘ clamp) τ
  have hE_d : ∀ s ∈ J, HasDerivWithinAt (fun τ ↦ Real.exp (M τ)) (m s * Real.exp (M s)) J s :=
    fun s hs ↦ by
      have hd := intervalIntegral.integral_hasDerivAt_right (hm'_c.intervalIntegrable 0 s)
        (hm'_c.stronglyMeasurableAtFilter _ _) hm'_c.continuousAt
      rw [Function.comp_apply, show clamp s = s by
        dsimp only [clamp]; rw [min_eq_right hs.2, max_eq_right hs.1]] at hd
      simpa only [Function.comp_def, mul_comm] using
        ((Real.hasDerivAt_exp (M s)).comp s hd).hasDerivWithinAt
  have hEq_c : ∀ s ∈ J, Real.exp (M s) • q s = q 0 := fun s hs ↦ by
    have hc := const_within_zero (convex_Icc a b) (fun τ hτ ↦ by
      convert (hE_d τ hτ).smul ((hq τ (hJI hτ)).mono hJI) using 1
      rw [neg_smul, smul_neg, ← smul_assoc, smul_eq_mul, mul_comm (Real.exp (M τ)), neg_add_cancel])
      hs h0J
    simpa [M] using hc
  have hEm_c : ∀ s ∈ J, Real.exp (M s) * m s = m 0 := fun s hs ↦ by
    have hc := const_within_zero (convex_Icc a b) (fun τ hτ ↦ by
      convert (hE_d τ hτ).mul ((hm τ (hJI hτ)).mono hJI) using 1; ring) hs h0J
    simpa [M] using hc
  by_cases hm0 : m 0 = 0
  · have hm_z : ∀ s ∈ J, m s = 0 := fun s hs ↦
      (mul_eq_zero.mp ((hEm_c s hs).trans hm0)).resolve_left (Real.exp_pos (M s)).ne'
    have hq_c : q t = q 0 := const_within_zero (convex_Icc a b) (fun τ hτ ↦ by
      have hd := (hq τ (hJI hτ)).mono hJI; rwa [hm_z τ hτ, neg_zero, zero_smul] at hd) htJ h0J
    exact ⟨by rw [hm0, zero_mul, add_zero]; exact one_pos, by rw [hm0, hm_z t htJ, zero_mul],
      by rw [hm0, zero_mul, add_zero, one_smul, hq_c]⟩
  · have hm_ne : ∀ s ∈ J, m s ≠ 0 := fun s hs h0s ↦ hm0 (by simpa [h0s] using (hEm_c s hs).symm)
    have hminv := const_within_zero (convex_Icc a b) (fun s hs ↦ by
      have h1 : HasDerivWithinAt (fun u ↦ (m u)⁻¹) 1 J s := by
        convert ((hm s (hJI hs)).mono hJI).inv (hm_ne s hs) using 1; field_simp [hm_ne s hs]
      simpa using h1.fun_sub (hasDerivWithinAt_id s J)) htJ h0J
    have hinv_t : (m t)⁻¹ = (m 0)⁻¹ + t := by linarith
    have hm_t_ne := hm_ne t htJ
    have hprod : m t * (1 + m 0 * t) = m 0 := by
      have h := congrArg (fun x : ℝ ↦ m t * m 0 * x) hinv_t
      have hL : m t * m 0 * (m t)⁻¹ = m 0 := by field_simp [hm_t_ne]
      have hR : m t * m 0 * ((m 0)⁻¹ + t) = m t * (1 + m 0 * t) := by field_simp [hm0]
      linarith
    have hEt : Real.exp (M t) = 1 + m 0 * t := mul_left_cancel₀ hm_t_ne
      ((mul_comm (m t) _).trans ((hEm_c t htJ).trans hprod.symm))
    exact ⟨hEt ▸ Real.exp_pos (M t), hprod, hEt ▸ hEq_c t htJ⟩

/-- Explicit characteristic Riccati and transport solution (`lines 481–504`). -/
theorem riccati_char_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {c : ℝ × ℝ → ℝ} {F : ℝ × ℝ → E}
    (hc : ContDiffOn ℝ 2 c U) (hF : ContDiffOn ℝ 2 F U)
    (hDc : ∀ p ∈ U, dirDeriv c c p.1 p.2 = 0) (hDF : ∀ p ∈ U, dirDerivVec c F p.1 p.2 = 0)
    {γ : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hmem : ∀ t ∈ I, (t, γ t) ∈ U) (hγ : ∀ t ∈ I, HasDerivWithinAt γ (c (t, γ t)) I t) :
    let cx₀ : ℝ := deriv (fun y ↦ c (0, y)) (γ 0)
    let Fx₀ : E := deriv (fun y ↦ F (0, y)) (γ 0)
    (∀ t ∈ I, 0 < 1 + cx₀ * t ∧ deriv (fun y ↦ c (t, y)) (γ t) * (1 + cx₀ * t) = cx₀ ∧
      (1 + cx₀ * t) • deriv (fun y ↦ F (t, y)) (γ t) = Fx₀) ∧
    (cx₀ = 0 → ∀ t ∈ I, deriv (fun y ↦ c (t, y)) (γ t) = 0) ∧
    (cx₀ ≠ 0 → ∀ t ∈ I, deriv (fun y ↦ c (t, y)) (γ t) ≠ 0 ∧
      (deriv (fun y ↦ c (t, y)) (γ t))⁻¹ = cx₀⁻¹ * (1 + cx₀ * t)) ∧
    (cx₀ < 0 → (∀ t ∈ I, t < -cx₀⁻¹) ∧ (Set.Ico 0 (-cx₀⁻¹) ⊆ I →
      Tendsto (fun t ↦ deriv (fun y ↦ c (t, y)) (γ t)) (𝓝[<] (-cx₀⁻¹)) atBot)) := by
  intro cx₀ Fx₀
  let m : ℝ → ℝ := fun t ↦ deriv (fun y ↦ c (t, y)) (γ t)
  let q : ℝ → E := fun t ↦ deriv (fun y ↦ F (t, y)) (γ t)
  have hm_ode : ∀ t ∈ I, HasDerivWithinAt m (-(m t ^ 2)) I t := fun t ht ↦ by
    have hc2 := hc.contDiffAt (hU.mem_nhds (hmem t ht))
    have hDcx := dirDeriv_deriv_space_eq_neg_mul hc2 (slice_diffAt hc2).2
      ((nhds_slice_mem hU (hmem t ht)).mono fun y hy ↦ hDc (t, y) hy)
    have h1 := hasDerivWithinAt_along_characteristic (deriv_space_diffAt hc2) (hγ t ht)
    rwa [hDcx, ← sq] at h1
  have hq_ode : ∀ t ∈ I, HasDerivWithinAt q (-(m t) • q t) I t := fun t ht ↦ by
    have hc2 := hc.contDiffAt (hU.mem_nhds (hmem t ht))
    have hF2 := hF.contDiffAt (hU.mem_nhds (hmem t ht))
    have hDFx := dirDerivVec_deriv_space_eq_neg_smul hF2 (slice_diffAt hc2).2
      ((nhds_slice_mem hU (hmem t ht)).mono fun y hy ↦ hDF (t, y) hy)
    have h1 := hasDerivWithinAtVec_along_characteristic (deriv_space_diffAt hF2) (hγ t ht)
    change HasDerivWithinAt q _ I t at h1; rw [hDFx] at h1; rwa [neg_smul]
  have hmain := fun (t : ℝ) (ht : t ∈ I) ↦ riccati_and_transport_ode_within hI h0 hm_ode hq_ode ht
  refine ⟨hmain, fun h0cx t ht ↦ by
      have h := (hmain t ht).2.1; change m t * (1 + cx₀ * t) = cx₀ at h
      simpa [m, h0cx] using h,
    fun hne t ht ↦ inv_eq_of_mul_one_add hne (hmain t ht).2.1,
    fun hneg ↦ ⟨fun t ht ↦ lt_neg_inv_of_pos_one_add hneg (hmain t ht).1, fun hsub ↦
      (tendsto_div_one_add_atBot hneg hneg).congr' (eventually_of_mem
        (Ioo_mem_nhdsLT (neg_pos.mpr (inv_neg''.mpr hneg))) fun t ht ↦ by
          obtain ⟨hpos, hprod, _⟩ := hmain t (hsub ⟨ht.1.le, ht.2⟩)
          exact (eq_div_of_mul_eq hpos.ne' hprod).symm)⟩⟩

/-- Pointwise transport identity $D_\mu(\lambda_x) = -\mu_x \lambda_x$ (`line 484`). -/
theorem dirDeriv_kkMu_deriv_lambda_eq_neg_mul {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 φ (u p))
    (hsol : IsClassicalKKSol φ u U) {t x : ℝ} (htx : (t, x) ∈ U)
    (hμx : DifferentiableAt ℝ (fun y ↦ kkMu φ (u (t, y))) x) :
    dirDeriv (fun p ↦ kkMu φ (u p)) (fun p ↦ deriv (fun y ↦ kkLambda φ (u (p.1, y))) p.2) t x =
      -(deriv (fun y ↦ kkMu φ (u (t, y))) x * deriv (fun y ↦ kkLambda φ (u (t, y))) x) :=
  dirDeriv_deriv_space_eq_neg_mul ((hφ (t, x) htx).comp (t, x) (hu.contDiffAt (hU.mem_nhds htx)))
    hμx ((nhds_slice_mem hU htx).mono fun y hy ↦ hsol.dirDeriv_eigenvalueMu_eq_zero hy
      ((hφ (t, y) hy).differentiableAt two_ne_zero)
      (slice_diffAt (hu.contDiffAt (hU.mem_nhds hy))).2)

/-- Spatial derivative of $\mu(u)$ for Case 2 fluxes: $\mu_x = (2 f'(z) + z f''(z)) z_x$. -/
theorem deriv_space_kkMu_radialWeighted_eq {n : ℕ} {f : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {t x : ℝ}
    (hu : DifferentiableAt ℝ (fun y ↦ u (t, y)) x) (hne : u (t, x) ≠ 0)
    (hK : ContDiffAt ℝ 2 K (unitTheta u (t, x)))
    (hf : ContDiffAt ℝ 2 f (rad u (t, x) * K (unitTheta u (t, x)))) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))
    let z : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)
    DifferentiableAt ℝ (fun y ↦ kkMu φ (u (t, y))) x ∧
      deriv (fun y ↦ kkMu φ (u (t, y))) x =
        (2 * deriv f (z (u (t, x))) + z (u (t, x)) * deriv (deriv f) (z (u (t, x)))) *
          deriv (fun y ↦ z (u (t, y))) x := by
  intro φ z
  have hθx := differentiableAt_unitTheta_space hu hne
  have hzx : DifferentiableAt ℝ (fun y ↦ z (u (t, y))) x :=
    (differentiableAt_rad_space hu hne).mul ((hK.differentiableAt two_ne_zero).comp x hθx)
  have hev : (fun y ↦ kkMu φ (u (t, y))) =ᶠ[𝓝 x]
      fun y ↦ f (z (u (t, y))) + z (u (t, y)) * deriv f (z (u (t, y))) := by
    filter_upwards [hu.continuousAt.eventually_ne hne,
      hθx.continuousAt.eventually ((hK.eventually (by norm_num)).mono fun _ h ↦
        h.differentiableAt two_ne_zero),
      hzx.continuousAt.eventually ((hf.eventually (by norm_num)).mono fun _ h ↦
        h.differentiableAt two_ne_zero)] with y hy hKy hfy
    rw [kkMu_def, inner_self_gradient_comp_radialWeighted hy hKy hfy]; simp only [φ, z]; ring
  have hμz : HasDerivAt (fun w ↦ f w + w * deriv f w)
      (2 * deriv f (z (u (t, x))) + z (u (t, x)) * deriv (deriv f) (z (u (t, x))))
      (z (u (t, x))) := by simpa [z, rad_apply, unitTheta_apply] using hasDerivAt_muZ hf
  have hd := (hμz.comp x hzx.hasDerivAt).congr_of_eventuallyEq hev
  exact ⟨hd.differentiableAt, hd.deriv⟩

/-- Transport identity $D_\mu(z_x) = -\mu_x z_x$ for Case 2 fluxes (`line 501`). -/
theorem dirDeriv_kkMu_deriv_z_eq_neg_mul {n : ℕ} {f : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hne : ∀ p ∈ U, u p ≠ 0)
    (hK : ∀ p ∈ U, ContDiffAt ℝ 2 K (unitTheta u p))
    (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f (rad u p * K (unitTheta u p)))
    (hsol : IsClassicalKKSol (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) u U) {t x : ℝ} (htx : (t, x) ∈ U) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))
    let z : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)
    dirDeriv (fun p ↦ kkMu φ (u p)) (fun p ↦ deriv (fun y ↦ z (u (p.1, y))) p.2) t x =
      -(deriv (fun y ↦ kkMu φ (u (t, y))) x * deriv (fun y ↦ z (u (t, y))) x) := by
  intro φ z
  have hz2 : ContDiffAt ℝ 2 (fun q ↦ z (u q)) (t, x) := by
    simpa [z, rad_apply, unitTheta_apply] using
      contDiffAt_z (hu.contDiffAt (hU.mem_nhds htx)) (hne _ htx) (hK _ htx)
  refine dirDeriv_deriv_space_eq_neg_mul hz2
    (deriv_space_kkMu_radialWeighted_eq (slice_diffAt (hu.contDiffAt (hU.mem_nhds htx))).2
      (hne _ htx) (hK _ htx) (hf _ htx)).1 ((nhds_slice_mem hU htx).mono fun y hy ↦ ?_)
  obtain ⟨hut_y, hux_y⟩ := slice_diffAt (hu.contDiffAt (hU.mem_nhds hy))
  exact dirDeriv_kkMu_radialWeighted_z_eq_zero (hne _ hy)
    ((hK _ hy).differentiableAt two_ne_zero) ((hf _ hy).differentiableAt two_ne_zero)
    hut_y hux_y (hsol.pde_eq_zero hy)

/-- **Repaired `\re{zx}`** (`lines 501, 566`): when `z_x(t, x) ≠ 0`,
$D_\mu(z_x^{-1}) = \mu_x / z_x = 2 f'(z) + z f''(z)$. -/
theorem dirDeriv_kkMu_inv_deriv_z_eq_repaired {n : ℕ} {f : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hne : ∀ p ∈ U, u p ≠ 0)
    (hK : ∀ p ∈ U, ContDiffAt ℝ 2 K (unitTheta u p))
    (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f (rad u p * K (unitTheta u p)))
    (hsol : IsClassicalKKSol (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) u U) {t x : ℝ} (htx : (t, x) ∈ U)
    (hzx_ne : deriv (fun y ↦ ‖u (t, y)‖ * K (‖u (t, y)‖⁻¹ • u (t, y))) x ≠ 0) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))
    let z : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)
    dirDeriv (fun p ↦ kkMu φ (u p)) (fun p ↦ (deriv (fun y ↦ z (u (p.1, y))) p.2)⁻¹) t x =
      deriv (fun y ↦ kkMu φ (u (t, y))) x / deriv (fun y ↦ z (u (t, y))) x ∧
      dirDeriv (fun p ↦ kkMu φ (u p)) (fun p ↦ (deriv (fun y ↦ z (u (p.1, y))) p.2)⁻¹) t x =
      2 * deriv f (z (u (t, x))) + z (u (t, x)) * deriv (deriv f) (z (u (t, x))) := by
  intro φ z
  have hz2 : ContDiffAt ℝ 2 (fun q ↦ z (u q)) (t, x) := by
    simpa [z, rad_apply, unitTheta_apply] using
      contDiffAt_z (hu.contDiffAt (hU.mem_nhds htx)) (hne _ htx) (hK _ htx)
  obtain ⟨hμx_d, hμ_eq⟩ := deriv_space_kkMu_radialWeighted_eq
    (slice_diffAt (hu.contDiffAt (hU.mem_nhds htx))).2 (hne _ htx) (hK _ htx) (hf _ htx)
  have h1 := dirDeriv_inv_deriv_space_eq hz2 hμx_d ((nhds_slice_mem hU htx).mono fun y hy ↦ by
    obtain ⟨hut_y, hux_y⟩ := slice_diffAt (hu.contDiffAt (hU.mem_nhds hy))
    exact dirDeriv_kkMu_radialWeighted_z_eq_zero (hne _ hy)
      ((hK _ hy).differentiableAt two_ne_zero) ((hf _ hy).differentiableAt two_ne_zero)
      hut_y hux_y (hsol.pde_eq_zero hy)) hzx_ne
  exact ⟨h1, h1.trans (by rw [hμ_eq, mul_div_cancel_right₀ _ hzx_ne])⟩

/-- **Case 2 characteristic formulas (`lines 481–505`)** along a `μ`-characteristic `γ`. -/
theorem radialWeighted_characteristic_formulas {n : ℕ} {f : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hne : ∀ p ∈ U, u p ≠ 0)
    (hK : ∀ p ∈ U, ContDiffAt ℝ 2 K (unitTheta u p))
    (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f (rad u p * K (unitTheta u p)))
    (hsol : IsClassicalKKSol (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) u U) {γ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hmem : ∀ t ∈ I, (t, γ t) ∈ U)
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (kkMu (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) (u (t, γ t))) I t) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))
    let z : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)
    let z₀ : ℝ := z (u (0, γ 0))
    let zx₀ : ℝ := deriv (fun y ↦ z (u (0, y))) (γ 0)
    let μz₀ : ℝ := 2 * deriv f z₀ + z₀ * deriv (deriv f) z₀
    let μx₀ : ℝ := deriv (fun y ↦ kkMu φ (u (0, y))) (γ 0)
    let lamx₀ : ℝ := deriv (fun y ↦ kkLambda φ (u (0, y))) (γ 0)
    μx₀ = μz₀ * zx₀ ∧ lamx₀ = deriv f z₀ * zx₀ ∧
    (∀ t ∈ I, z (u (t, γ t)) = z₀ ∧ kkMu φ (u (t, γ t)) = kkMu φ (u (0, γ 0)) ∧
      kkLambda φ (u (t, γ t)) = kkLambda φ (u (0, γ 0)) ∧ 0 < 1 + μx₀ * t ∧
      deriv (fun y ↦ z (u (t, y))) (γ t) * (1 + μx₀ * t) = zx₀ ∧
      deriv (fun y ↦ kkMu φ (u (t, y))) (γ t) * (1 + μx₀ * t) = μx₀ ∧
      deriv (fun y ↦ kkLambda φ (u (t, y))) (γ t) * (1 + μx₀ * t) = lamx₀) ∧
    (zx₀ = 0 → ∀ t ∈ I, deriv (fun y ↦ z (u (t, y))) (γ t) = 0) ∧
    (zx₀ ≠ 0 → ∀ t ∈ I, deriv (fun y ↦ z (u (t, y))) (γ t) ≠ 0 ∧
      (deriv (fun y ↦ z (u (t, y))) (γ t))⁻¹ = zx₀⁻¹ * (1 + μx₀ * t)) ∧
    (μz₀ = 0 → ∀ t ∈ I, deriv (fun y ↦ kkMu φ (u (t, y))) (γ t) = 0 ∧
      deriv (fun y ↦ z (u (t, y))) (γ t) = zx₀) ∧
    (μx₀ < 0 → (∀ t ∈ I, t < -μx₀⁻¹) ∧ (Set.Ico 0 (-μx₀⁻¹) ⊆ I →
      Tendsto (fun t ↦ deriv (fun y ↦ kkMu φ (u (t, y))) (γ t)) (𝓝[<] (-μx₀⁻¹)) atBot ∧
      Tendsto (fun t ↦ |deriv (fun y ↦ z (u (t, y))) (γ t)|) (𝓝[<] (-μx₀⁻¹)) atTop)) := by
  intro φ z z₀ zx₀ μz₀ μx₀ lamx₀
  have hmem0 := hmem 0 h0
  have hμx₀_eq : μx₀ = μz₀ * zx₀ := (deriv_space_kkMu_radialWeighted_eq
    (slice_diffAt (hu.contDiffAt (hU.mem_nhds hmem0))).2 (hne _ hmem0) (hK _ hmem0) (hf _ hmem0)).2
  have hz2_on : ∀ p ∈ U, ContDiffAt ℝ 2 (fun q ↦ z (u q)) p := fun p hp ↦ by
    simpa [z, rad_apply, unitTheta_apply] using
      contDiffAt_z (hu.contDiffAt (hU.mem_nhds hp)) (hne p hp) (hK p hp)
  have hφ_on := contDiffAt_rw_on hne hK hf
  have hz_const : ∀ t ∈ I, z (u (t, γ t)) = z₀ := fun t ht ↦ const_along_characteristic_within hI
    (fun s hs ↦ (hz2_on _ (hmem s hs)).differentiableAt two_ne_zero) hγ (fun s hs ↦ by
      obtain ⟨hut_s, hux_s⟩ := slice_diffAt (hu.contDiffAt (hU.mem_nhds (hmem s hs)))
      exact dirDeriv_kkMu_radialWeighted_z_eq_zero (hne _ (hmem s hs))
        ((hK _ (hmem s hs)).differentiableAt two_ne_zero)
        ((hf _ (hmem s hs)).differentiableAt two_ne_zero) hut_s hux_s
        (hsol.pde_eq_zero (hmem s hs))) ht h0
  let m : ℝ → ℝ := fun t ↦ deriv (fun y ↦ kkMu φ (u (t, y))) (γ t)
  let qz : ℝ → ℝ := fun t ↦ deriv (fun y ↦ z (u (t, y))) (γ t)
  let qlam : ℝ → ℝ := fun t ↦ deriv (fun y ↦ kkLambda φ (u (t, y))) (γ t)
  have hm_eq_mul : ∀ t ∈ I, m t = μz₀ * qz t := fun t ht ↦ by
    have h1 := (deriv_space_kkMu_radialWeighted_eq
      (slice_diffAt (hu.contDiffAt (hU.mem_nhds (hmem t ht)))).2
      (hne _ (hmem t ht)) (hK _ (hmem t ht)) (hf _ (hmem t ht))).2
    dsimp only at h1
    rwa [show ‖u (t, γ t)‖ * K (‖u (t, γ t)‖⁻¹ • u (t, γ t)) = z₀ from hz_const t ht] at h1
  have hqz_ode : ∀ t ∈ I, HasDerivWithinAt qz (-(m t) * qz t) I t := fun t ht ↦ by
    have hc := hasDerivWithinAt_along_characteristic (c := fun p ↦ kkMu φ (u p))
      (deriv_space_diffAt (hz2_on _ (hmem t ht))) (hγ t ht)
    change HasDerivWithinAt qz _ I t at hc
    rw [dirDeriv_kkMu_deriv_z_eq_neg_mul hU hu hne hK hf hsol (hmem t ht)] at hc
    rwa [neg_mul_eq_neg_mul] at hc
  have hm_ode : ∀ t ∈ I, HasDerivWithinAt m (-(m t ^ 2)) I t := fun t ht ↦ by
    convert ((hqz_ode t ht).const_mul μz₀).congr (fun s hs ↦ hm_eq_mul s hs) (hm_eq_mul t ht)
      using 1; rw [hm_eq_mul t ht]; ring
  have hqlam_ode : ∀ t ∈ I, HasDerivWithinAt qlam (-(m t) * qlam t) I t := fun t ht ↦ by
    have hDlam := dirDeriv_kkMu_deriv_lambda_eq_neg_mul hU hu hφ_on hsol (hmem t ht)
      (deriv_space_kkMu_radialWeighted_eq
        (slice_diffAt (hu.contDiffAt (hU.mem_nhds (hmem t ht)))).2
        (hne _ (hmem t ht)) (hK _ (hmem t ht)) (hf _ (hmem t ht))).1
    simp only [kkLambda_def] at hDlam
    have hfz : ContDiffAt ℝ 2 (fun q ↦ f (z (u q))) (t, γ t) :=
      ContDiffAt.comp (g := f) (f := fun q ↦ z (u q)) (t, γ t)
        (by simpa [z, rad_apply, unitTheta_apply] using hf _ (hmem t ht)) (hz2_on _ (hmem t ht))
    have hc := hasDerivWithinAt_along_characteristic (c := fun p ↦ kkMu φ (u p))
      (deriv_space_diffAt hfz) (hγ t ht)
    change HasDerivWithinAt qlam _ I t at hc; rwa [hDlam, neg_mul_eq_neg_mul] at hc
  have hode_z := fun (t : ℝ) (ht : t ∈ I) ↦
    riccati_and_transport_ode_within hI h0 hm_ode hqz_ode ht
  have hode_lam := fun (t : ℝ) (ht : t ∈ I) ↦
    riccati_and_transport_ode_within hI h0 hm_ode hqlam_ode ht
  have hμ_c : ∀ t ∈ I, kkMu φ (u (t, γ t)) = kkMu φ (u (0, γ 0)) := fun t ht ↦ by
    have h1 := (kkMu_rw_eventuallyEq (u := u) (hu.contDiffAt (hU.mem_nhds (hmem t ht))).continuousAt
      (hne _ (hmem t ht)) (hK _ (hmem t ht)) (hf _ (hmem t ht))).self_of_nhds
    have h0' := (kkMu_rw_eventuallyEq (u := u) (hu.contDiffAt (hU.mem_nhds hmem0)).continuousAt
      (hne _ hmem0) (hK _ hmem0) (hf _ hmem0)).self_of_nhds
    dsimp only at h1 h0'
    rw [h1, h0', show rad u (t, γ t) * K (unitTheta u (t, γ t)) =
      rad u (0, γ 0) * K (unitTheta u (0, γ 0)) by
        simpa only [rad_apply, unitTheta_apply] using hz_const t ht]
  refine ⟨hμx₀_eq, (((hf _ hmem0).differentiableAt two_ne_zero).hasDerivAt.comp (γ 0)
    (slice_diffAt (hz2_on _ hmem0)).2.hasDerivAt).deriv, fun t ht ↦ ?_, fun h0z t ht ↦ ?_,
    fun hnez t ht ↦ ?_, fun h0μ t ht ↦ ?_, fun hneg ↦
      ⟨fun t ht ↦ lt_neg_inv_of_pos_one_add hneg (hode_z t ht).1, fun hsub ↦ ⟨?_, ?_⟩⟩⟩
  · obtain ⟨hpos, hm_p, hz_p⟩ := hode_z t ht; obtain ⟨_, _, hlam_p⟩ := hode_lam t ht
    dsimp only [m, qz, qlam] at hpos hm_p hz_p hlam_p
    exact ⟨hz_const t ht, hμ_c t ht,
      by rw [kkLambda_def, kkLambda_def]; exact congrArg f (hz_const t ht), hpos,
      by simpa [smul_eq_mul, mul_comm] using hz_p, hm_p,
      by simpa [smul_eq_mul, mul_comm] using hlam_p⟩
  · obtain ⟨hpos, _, hz_p⟩ := hode_z t ht; dsimp only [m, qz] at hpos hz_p
    rw [smul_eq_mul, mul_comm] at hz_p
    exact (mul_eq_zero.mp (hz_p.trans h0z)).resolve_right hpos.ne'
  · have hz_p := (hode_z t ht).2.2; dsimp only [m, qz] at hz_p
    rw [smul_eq_mul, mul_comm] at hz_p; exact inv_eq_of_mul_one_add hnez hz_p
  · obtain ⟨_, hm_p, hz_p⟩ := hode_z t ht; dsimp only [m, qz] at hm_p hz_p
    have hm0z : deriv (fun y ↦ kkMu φ (u (0, y))) (γ 0) = 0 := by
      change μx₀ = 0; rw [hμx₀_eq, h0μ, zero_mul]
    rw [hm0z, zero_mul, add_zero, mul_one] at hm_p
    rw [hm0z, zero_mul, add_zero, one_smul] at hz_p; exact ⟨hm_p, hz_p⟩
  · refine (tendsto_div_one_add_atBot hneg hneg).congr' (eventually_of_mem
      (Ioo_mem_nhdsLT (neg_pos.mpr (inv_neg''.mpr hneg))) fun t ht ↦ ?_)
    obtain ⟨hpos, hm_p, _⟩ := hode_z t (hsub ⟨ht.1.le, ht.2⟩)
    exact (eq_div_of_mul_eq hpos.ne' hm_p).symm
  · have hzx0_ne : zx₀ ≠ 0 := fun h0z ↦ hneg.ne (by rw [hμx₀_eq, h0z, mul_zero])
    have habs : Tendsto (fun t : ℝ ↦ |zx₀ / (1 + μx₀ * t)|) (𝓝[<] (-μx₀⁻¹)) atTop := by
      rcases lt_or_gt_of_ne hzx0_ne with h | h
      · exact tendsto_atTop_mono (fun _ ↦ neg_le_abs _)
          (tendsto_neg_atBot_atTop.comp (tendsto_div_one_add_atBot hneg h))
      · exact tendsto_atTop_mono (fun _ ↦ le_abs_self _) (tendsto_div_one_add_atTop hneg h)
    refine habs.congr' (eventually_of_mem (Ioo_mem_nhdsLT (neg_pos.mpr (inv_neg''.mpr hneg)))
      fun t ht ↦ ?_)
    obtain ⟨hpos, _, hz_p⟩ := hode_z t (hsub ⟨ht.1.le, ht.2⟩)
    rw [smul_eq_mul, mul_comm] at hz_p; exact (congrArg abs (eq_div_of_mul_eq hpos.ne' hz_p)).symm

/-- **Explicit $\lambda_x$ evolution and blowup dichotomy (`lines 484–485`)**: along a
`μ`-characteristic `γ`, $\lambda_x^{-1}(t, \gamma(t)) = (\lambda_0')^{-1}(1 + \mu_0' t)$ when
$\lambda_0' \neq 0$; if $f'(z_0) = 0$ then $u_0 \in \Sigma$ and $\lambda_x \equiv 0$; otherwise
$\mu_0' < 0$ implies $|\lambda_x(t, \gamma(t))| \to +\infty$ at $t^* = -(\mu_0')^{-1}$. -/
theorem radialWeighted_lambda_deriv_formulas {n : ℕ} {f : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hne : ∀ p ∈ U, u p ≠ 0)
    (hK : ∀ p ∈ U, ContDiffAt ℝ 2 K (unitTheta u p))
    (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f (rad u p * K (unitTheta u p)))
    (hsol : IsClassicalKKSol (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) u U) {γ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hmem : ∀ t ∈ I, (t, γ t) ∈ U)
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (kkMu (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) (u (t, γ t))) I t) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))
    let z : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)
    let z₀ : ℝ := z (u (0, γ 0))
    let μx₀ : ℝ := deriv (fun y ↦ kkMu φ (u (0, y))) (γ 0)
    let lamx₀ : ℝ := deriv (fun y ↦ kkLambda φ (u (0, y))) (γ 0)
    (lamx₀ ≠ 0 → ∀ t ∈ I, deriv (fun y ↦ kkLambda φ (u (t, y))) (γ t) ≠ 0 ∧
      (deriv (fun y ↦ kkLambda φ (u (t, y))) (γ t))⁻¹ = lamx₀⁻¹ * (1 + μx₀ * t)) ∧
    (deriv f z₀ = 0 → u (0, γ 0) ∈ kkSigma φ ∧
      ∀ t ∈ I, deriv (fun y ↦ kkLambda φ (u (t, y))) (γ t) = 0) ∧
    (deriv f z₀ ≠ 0 → μx₀ < 0 → Set.Ico 0 (-μx₀⁻¹) ⊆ I →
      Tendsto (fun t ↦ |deriv (fun y ↦ kkLambda φ (u (t, y))) (γ t)|) (𝓝[<] (-μx₀⁻¹)) atTop) := by
  intro φ z z₀ μx₀ lamx₀
  have hchar := radialWeighted_characteristic_formulas hU hu hne hK hf hsol hI h0 hmem hγ
  have hμx₀_eq := hchar.1
  have hlamx₀_eq : lamx₀ = deriv f z₀ * deriv (fun y ↦ z (u (0, y))) (γ 0) := hchar.2.1
  refine ⟨fun hne_l t ht ↦ inv_eq_of_mul_one_add hne_l (hchar.2.2.1 t ht).2.2.2.2.2.2,
    fun hf'0 ↦ ⟨?_, fun t ht ↦ ?_⟩, fun hf'ne hneg hsub ↦ ?_⟩
  · rw [mem_kkSigma_radialWeighted_iff (hne _ (hmem 0 h0))
      ((hK _ (hmem 0 h0)).differentiableAt two_ne_zero)
      ((hf _ (hmem 0 h0)).differentiableAt two_ne_zero)]
    exact mul_eq_zero_of_right _ (by simpa [z, z₀, rad_apply, unitTheta_apply] using hf'0)
  · have hpos := (hchar.2.2.1 t ht).2.2.2.1
    have hlam_p := (hchar.2.2.1 t ht).2.2.2.2.2.2
    have hlam0 : lamx₀ = 0 := by rw [hlamx₀_eq, hf'0, zero_mul]
    exact (mul_eq_zero.mp (hlam_p.trans hlam0)).resolve_right hpos.ne'
  · have hzx0_ne : deriv (fun y ↦ z (u (0, y))) (γ 0) ≠ 0 := fun h0z ↦
      hneg.ne (by dsimp only [μx₀, φ]; dsimp only [z] at h0z; rw [hμx₀_eq, h0z, mul_zero])
    have hlam_ne : lamx₀ ≠ 0 := by rw [hlamx₀_eq]; exact mul_ne_zero hf'ne hzx0_ne
    have habs : Tendsto (fun t : ℝ ↦ |lamx₀ / (1 + μx₀ * t)|) (𝓝[<] (-μx₀⁻¹)) atTop := by
      rcases lt_or_gt_of_ne hlam_ne with h | h
      · exact tendsto_atTop_mono (fun _ ↦ neg_le_abs _)
          (tendsto_neg_atBot_atTop.comp (tendsto_div_one_add_atBot hneg h))
      · exact tendsto_atTop_mono (fun _ ↦ le_abs_self _) (tendsto_div_one_add_atTop hneg h)
    refine habs.congr' (eventually_of_mem (Ioo_mem_nhdsLT (neg_pos.mpr (inv_neg''.mpr hneg)))
      fun t ht ↦ ?_)
    have hmain := hchar.2.2.1 t (hsub ⟨ht.1.le, ht.2⟩)
    exact (congrArg abs (eq_div_of_mul_eq hmain.2.2.2.1.ne' hmain.2.2.2.2.2.2)).symm

end TransportRiccatiODEs

section OffSigmaCase

/-- Spatial chain rule for $z = r K(\Theta)$ (`line 516`). -/
theorem z_deriv_space_eq {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {t x : ℝ} (hne : u (t, x) ≠ 0)
    (hux : DifferentiableAt ℝ (fun y ↦ u (t, y)) x)
    (hK : DifferentiableAt ℝ K (unitTheta u (t, x))) :
    deriv (fun y ↦ rad u (t, y) * K (unitTheta u (t, y))) x =
      deriv (fun y ↦ rad u (t, y)) x * K (unitTheta u (t, x)) +
        rad u (t, x) *
          ⟪gradient K (unitTheta u (t, x)), deriv (fun y ↦ unitTheta u (t, y)) x⟫_ℝ :=
  ((differentiableAt_rad_space hux hne).hasDerivAt.mul
    (hasDerivAt_comp_gradient hK (differentiableAt_unitTheta_space hux hne))).deriv

/-- Hyperspherical chain rule for $z = r \mathcal{K}(\vartheta)$ (`line 516`). -/
theorem z_deriv_space_polar_eq {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {ϑ : ℝ × ℝ → (Fin (n - 1) → ℝ)}
    (hΘ : ∀ p, unitTheta u p = polarSphere n (ϑ p)) {t x : ℝ} (hne : u (t, x) ≠ 0)
    (hux : DifferentiableAt ℝ (fun y ↦ u (t, y)) x)
    (hϑx : DifferentiableAt ℝ (fun y ↦ ϑ (t, y)) x)
    (hK : DifferentiableAt ℝ K (polarSphere n (ϑ (t, x)))) :
    let 𝒦 : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun θ ↦ K (polarSphere n θ.ofLp)
    deriv (fun y ↦ rad u (t, y) * K (unitTheta u (t, y))) x =
      deriv (fun y ↦ rad u (t, y)) x * K (polarSphere n (ϑ (t, x))) +
        rad u (t, x) * ⟪gradient 𝒦 (WithLp.toLp 2 (ϑ (t, x))),
          WithLp.toLp 2 (deriv (fun y ↦ ϑ (t, y)) x)⟫_ℝ := by
  intro 𝒦
  let eOfLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n - 1) ↦ ℝ)).toContinuousLinearMap
  have hps_pi : DifferentiableAt ℝ (polarSphere n ∘ eOfLp) (WithLp.toLp 2 (ϑ (t, x))) :=
    (differentiable_polarSphere n (ϑ (t, x))).comp (WithLp.toLp 2 (ϑ (t, x))) eOfLp.differentiableAt
  have hK_E : DifferentiableAt ℝ 𝒦 (WithLp.toLp 2 (ϑ (t, x))) :=
    hK.comp (WithLp.toLp 2 (ϑ (t, x))) hps_pi
  have hγ : HasDerivAt (fun y ↦ WithLp.toLp 2 (ϑ (t, y)))
      (WithLp.toLp 2 (deriv (fun y ↦ ϑ (t, y)) x)) x :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n - 1) ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt x
      hϑx.hasDerivAt
  have hKx := hasDerivAt_comp_gradient hK_E hγ.differentiableAt; rw [hγ.deriv] at hKx
  simpa only [hΘ, 𝒦] using ((differentiableAt_rad_space hux hne).hasDerivAt.fun_mul hKx).deriv

/-- Along any `λ`-characteristic `γ` on convex `I ∋ 0`, `r⁻¹ • Θ_x` is constant (`\re{link}`). -/
theorem inv_rad_smul_deriv_space_const_along_lambda {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hne : ∀ p ∈ U, u p ≠ 0) (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 φ (u p))
    (hsol : IsClassicalKKSol φ u U) {γ : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hmem : ∀ t ∈ I, (t, γ t) ∈ U) (hγ : ∀ t ∈ I, HasDerivWithinAt γ (φ (u (t, γ t))) I t)
    {t : ℝ} (ht : t ∈ I) :
    (rad u (t, γ t))⁻¹ • deriv (fun y ↦ unitTheta u (t, y)) (γ t) =
      (rad u (0, γ 0))⁻¹ • deriv (fun y ↦ unitTheta u (0, y)) (γ 0) ∧
    (rad u (t, γ t))⁻¹ * ‖deriv (fun y ↦ unitTheta u (t, y)) (γ t)‖ =
      (rad u (0, γ 0))⁻¹ * ‖deriv (fun y ↦ unitTheta u (0, y)) (γ 0)‖ := by
  have hr2 : ContDiffOn ℝ 2 (rad u) U := fun p hp ↦
    (contDiffAt_rad (hu.contDiffAt (hU.mem_nhds hp)) (hne p hp)).contDiffWithinAt
  have hΘ2 : ContDiffOn ℝ 2 (unitTheta u) U := fun p hp ↦
    (contDiffAt_unitTheta (hu.contDiffAt (hU.mem_nhds hp)) (hne p hp)).contDiffWithinAt
  have hφ2 : ContDiffOn ℝ 2 (fun p ↦ φ (u p)) U := fun p hp ↦
    ((hφ p hp).comp p (hu.contDiffAt (hU.mem_nhds hp))).contDiffWithinAt
  have hvec : (rad u (t, γ t))⁻¹ • deriv (fun y ↦ unitTheta u (t, y)) (γ t) =
      (rad u (0, γ 0))⁻¹ • deriv (fun y ↦ unitTheta u (0, y)) (γ 0) :=
    const_along_characteristicVec_within hI (fun s hs ↦
      ((hr2.contDiffAt (hU.mem_nhds (hmem s hs))).differentiableAt two_ne_zero |>.inv
        (rad_pos_of_ne_zero (hne _ (hmem s hs))).ne').smul
        (deriv_space_diffAt (hΘ2.contDiffAt (hU.mem_nhds (hmem s hs))))) hγ
      (fun s hs ↦ dirDerivVec_inv_smul_deriv_space_eq_zero hU (hmem s hs)
        (fun p hp ↦ rad_pos_of_ne_zero (hne p hp)) hr2 hφ2 hΘ2
        (fun p hp ↦ have hux := (slice_diffAt (hu.contDiffAt (hU.mem_nhds hp))).2
          hsol.rad_eq_zero hp hux (((hφ p hp).differentiableAt two_ne_zero).comp p.2 hux)
            (hne p hp))
        (fun p hp ↦ have hux := (slice_diffAt (hu.contDiffAt (hU.mem_nhds hp))).2
          hsol.unitTheta_eq_zero hp hux (((hφ p hp).differentiableAt two_ne_zero).comp p.2 hux)
            (hne p hp))) ht h0
  refine ⟨hvec, ?_⟩
  have hn := congrArg norm hvec
  rwa [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (rad_nonneg _ _)),
    Real.norm_of_nonneg (inv_nonneg.mpr (rad_nonneg _ _))] at hn

/-- Along any `λ`-characteristic `γ` away from polar singularities, `r⁻¹ • ϑ_x` is constant. -/
theorem inv_rad_smul_deriv_angles_const_along_lambda {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {ϑ : ℝ × ℝ → (Fin (n - 1) → ℝ)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hne : ∀ p ∈ U, u p ≠ 0)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 φ (u p)) (hsol : IsClassicalKKSol φ u U)
    (hΘ : ∀ p, unitTheta u p = polarSphere n (ϑ p)) (hϑ : ContDiffOn ℝ 2 ϑ U)
    (hnonsing : ∀ p ∈ U, ∀ k : Fin (n - 1), k.1 + 1 < n - 1 → Real.sin (ϑ p k) ≠ 0)
    {γ : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hmem : ∀ t ∈ I, (t, γ t) ∈ U)
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (φ (u (t, γ t))) I t) {t : ℝ} (ht : t ∈ I) :
    (rad u (t, γ t))⁻¹ • deriv (fun y ↦ ϑ (t, y)) (γ t) =
      (rad u (0, γ 0))⁻¹ • deriv (fun y ↦ ϑ (0, y)) (γ 0) ∧
    (rad u (t, γ t))⁻¹ * ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (t, y)) (γ t))‖ =
      (rad u (0, γ 0))⁻¹ * ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (0, y)) (γ 0))‖ := by
  have hr2 : ContDiffOn ℝ 2 (rad u) U := fun p hp ↦
    (contDiffAt_rad (hu.contDiffAt (hU.mem_nhds hp)) (hne p hp)).contDiffWithinAt
  have hφ2 : ContDiffOn ℝ 2 (fun p ↦ φ (u p)) U := fun p hp ↦
    ((hφ p hp).comp p (hu.contDiffAt (hU.mem_nhds hp))).contDiffWithinAt
  have hvec : (rad u (t, γ t))⁻¹ • deriv (fun y ↦ ϑ (t, y)) (γ t) =
      (rad u (0, γ 0))⁻¹ • deriv (fun y ↦ ϑ (0, y)) (γ 0) :=
    const_along_characteristicVec_within hI (fun s hs ↦
      ((hr2.contDiffAt (hU.mem_nhds (hmem s hs))).differentiableAt two_ne_zero |>.inv
        (rad_pos_of_ne_zero (hne _ (hmem s hs))).ne').smul
        (deriv_space_diffAt (hϑ.contDiffAt (hU.mem_nhds (hmem s hs))))) hγ
      (fun s hs ↦ dirDerivVec_inv_smul_deriv_angles_eq_zero hU (hmem s hs)
        (fun p hp ↦ rad_pos_of_ne_zero (hne p hp)) hr2 hφ2 hϑ
        (fun p hp ↦ have hux := (slice_diffAt (hu.contDiffAt (hU.mem_nhds hp))).2
          hsol.rad_eq_zero hp hux (((hφ p hp).differentiableAt two_ne_zero).comp p.2 hux)
            (hne p hp))
        (fun _ hp i ↦ angles_dirDeriv_zero_sol hU hu hne hφ hsol hΘ hϑ hnonsing hp i)) ht h0
  refine ⟨hvec, ?_⟩
  have hn := congrArg (fun v : Fin (n - 1) → ℝ ↦ ‖WithLp.toLp 2 v‖) hvec
  rwa [WithLp.toLp_smul, WithLp.toLp_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (rad_nonneg _ _)),
    Real.norm_of_nonneg (inv_nonneg.mpr (rad_nonneg _ _))] at hn

/-- Non-entry into `Σ` along a `μ`-characteristic when `z₀ ≠ 0` and `f'(z₀) ≠ 0` (`line 513`). -/
theorem offSigma_nonEntry_along_mu {n : ℕ} {f : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hne : ∀ p ∈ U, u p ≠ 0)
    (hK : ∀ p ∈ U, ContDiffAt ℝ 2 K (unitTheta u p))
    (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f (rad u p * K (unitTheta u p)))
    (hsol : IsClassicalKKSol (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) u U) {γ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hmem : ∀ t ∈ I, (t, γ t) ∈ U)
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (kkMu (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) (u (t, γ t))) I t)
    (hz0 : rad u (0, γ 0) * K (unitTheta u (0, γ 0)) ≠ 0)
    (hf'0 : deriv f (rad u (0, γ 0) * K (unitTheta u (0, γ 0))) ≠ 0) {t : ℝ} (ht : t ∈ I) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))
    u (t, γ t) ∉ kkSigma φ ∧ kkMu φ (u (t, γ t)) ≠ kkLambda φ (u (t, γ t)) := by
  intro φ
  have hz_eq := ((radialWeighted_characteristic_formulas hU hu hne hK hf hsol hI h0 hmem hγ).2.2.1
    t ht).1
  have hnot : u (t, γ t) ∉ kkSigma φ := by
    rw [mem_kkSigma_radialWeighted_iff (hne _ (hmem t ht))
      ((hK _ (hmem t ht)).differentiableAt two_ne_zero)
      ((hf _ (hmem t ht)).differentiableAt two_ne_zero)]
    simpa [rad_apply, unitTheta_apply, hz_eq] using mul_ne_zero hz0 hf'0
  exact ⟨hnot, mt (kkMu_eq_kkLambda_iff φ (u (t, γ t))).mp hnot⟩

/-- **Section 3.2 Proposition (uniform amplitude and angular-gradient bounds, lines 513–524)**. -/
theorem offSigma_rad_and_angles_bounded {n : ℕ} {f : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)}
    {ϑ : ℝ × ℝ → (Fin (n - 1) → ℝ)} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hne : ∀ p ∈ U, u p ≠ 0) (hK : ∀ p ∈ U, ContDiffAt ℝ 2 K (unitTheta u p))
    (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f (rad u p * K (unitTheta u p)))
    (hsol : IsClassicalKKSol (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) u U)
    (hΘ : ∀ p, unitTheta u p = polarSphere n (ϑ p)) (hϑ : ContDiffOn ℝ 2 ϑ U)
    (hnonsing : ∀ p ∈ U, ∀ k : Fin (n - 1), k.1 + 1 < n - 1 → Real.sin (ϑ p k) ≠ 0)
    {t x : ℝ} {γμ γlam : ℝ → ℝ} {Iμ Ilam : Set ℝ} (hIμ : Convex ℝ Iμ) (h0μ : (0 : ℝ) ∈ Iμ)
    (htμ : t ∈ Iμ) (hxμ : γμ t = x) (hmemμ : ∀ s ∈ Iμ, (s, γμ s) ∈ U)
    (hγμ : ∀ s ∈ Iμ, HasDerivWithinAt γμ (kkMu (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) (u (s, γμ s)))
      Iμ s)
    (hIlam : Convex ℝ Ilam) (h0lam : (0 : ℝ) ∈ Ilam) (htlam : t ∈ Ilam) (hxlam : γlam t = x)
    (hmemlam : ∀ s ∈ Ilam, (s, γlam s) ∈ U)
    (hγlam : ∀ s ∈ Ilam,
      HasDerivWithinAt γlam (f (rad u (s, γlam s) * K (unitTheta u (s, γlam s)))) Ilam s)
    {m_z M_z k₀ M_K r_min M_ϑ' : ℝ} (hm_z : 0 < m_z) (hk₀ : 0 < k₀) (hr_min : 0 < r_min)
    (hM_K : 0 < M_K)
    (hz_bd : m_z ≤ |rad u (0, γμ 0) * K (unitTheta u (0, γμ 0))| ∧
      |rad u (0, γμ 0) * K (unitTheta u (0, γμ 0))| ≤ M_z)
    (hK_bd : k₀ ≤ |K (unitTheta u (0, γlam 0))| ∧ |K (unitTheta u (0, γlam 0))| ≤ M_K)
    (hr₀_bd : r_min ≤ rad u (0, γlam 0))
    (hϑ₀_bd : ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (0, y)) (γlam 0))‖ ≤ M_ϑ') :
    m_z / M_K ≤ rad u (t, x) ∧ rad u (t, x) ≤ M_z / k₀ ∧
      ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (t, y)) x)‖ ≤ (M_z / (k₀ * r_min)) * M_ϑ' := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))
  have hφ_on := contDiffAt_rw_on hne hK hf
  have hz_eq : rad u (t, x) * K (unitTheta u (t, x)) =
      rad u (0, γμ 0) * K (unitTheta u (0, γμ 0)) := by
    simpa [hxμ, rad_apply, unitTheta_apply] using
      ((radialWeighted_characteristic_formulas hU hu hne hK hf hsol hIμ h0μ hmemμ hγμ).2.2.1
        t htμ).1
  have hγlam' : ∀ s ∈ Ilam, HasDerivWithinAt γlam (φ (u (s, γlam s))) Ilam s := fun s hs ↦ by
    simpa [φ, rad_apply, unitTheta_apply] using hγlam s hs
  have hΘ_c : unitTheta u (t, x) = unitTheta u (0, γlam 0) := by
    simpa [hxlam] using const_along_characteristicVec_within (c := fun p ↦ φ (u p)) hIlam
      (fun s hs ↦ (contDiffAt_unitTheta (hu.contDiffAt (hU.mem_nhds (hmemlam s hs)))
        (hne _ (hmemlam s hs))).differentiableAt two_ne_zero) hγlam' (fun s hs ↦ by
          have hux := (slice_diffAt (hu.contDiffAt (hU.mem_nhds (hmemlam s hs)))).2
          exact hsol.dirDerivVec_unitTheta_eq_zero (hmemlam s hs) hux
            (DifferentiableAt.comp (g := φ) (f := fun y ↦ u (s, y)) (γlam s)
              ((hφ_on _ (hmemlam s hs)).differentiableAt two_ne_zero) hux)
            (hne _ (hmemlam s hs))) htlam h0lam
  have hr_pos : 0 < rad u (t, x) := rad_pos_of_ne_zero (hne _ (hxμ ▸ hmemμ t htμ))
  have hK_eq : |K (unitTheta u (t, x))| = |K (unitTheta u (0, γlam 0))| := by rw [hΘ_c]
  have habs_z : rad u (t, x) * |K (unitTheta u (t, x))| =
      |rad u (0, γμ 0) * K (unitTheta u (0, γμ 0))| := by rw [← hz_eq, abs_mul, abs_of_pos hr_pos]
  have hr_low : m_z / M_K ≤ rad u (t, x) := (div_le_iff₀ hM_K).mpr <|
    (habs_z ▸ hz_bd.1).trans (mul_le_mul_of_nonneg_left (hK_eq ▸ hK_bd.2) hr_pos.le)
  have hr_high : rad u (t, x) ≤ M_z / k₀ := (le_div_iff₀ hk₀).mpr <|
    (mul_le_mul_of_nonneg_left (hK_eq ▸ hK_bd.1) hr_pos.le).trans (habs_z ▸ hz_bd.2)
  have hlink := (inv_rad_smul_deriv_angles_const_along_lambda hU hu hne hφ_on hsol hΘ hϑ
    hnonsing hIlam h0lam hmemlam hγlam' htlam).2
  rw [hxlam] at hlink
  have hϑ_eq : ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (t, y)) x)‖ =
      (rad u (t, x) / rad u (0, γlam 0)) *
        ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (0, y)) (γlam 0))‖ := by
    have h := congrArg (rad u (t, x) * ·) hlink
    rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at h
    simpa [div_eq_mul_inv, mul_assoc] using h
  refine ⟨hr_low, hr_high, ?_⟩
  rw [hϑ_eq]
  have hMz_nn : 0 ≤ M_z := hm_z.le.trans (hz_bd.1.trans hz_bd.2)
  exact mul_le_mul ((div_le_div₀ (div_nonneg hMz_nn hk₀.le) hr_high hr_min hr₀_bd).trans_eq
    (div_div _ _ _)) hϑ₀_bd (norm_nonneg _) (div_nonneg hMz_nn (mul_pos hk₀ hr_min).le)

/-- **Section 3.2 Proposition (blowup equivalence & finite-time `r_x` blowup, lines 516–524)**. -/
theorem offSigma_breakdown_iff_rad_deriv_blowup {n : ℕ} {f : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hne : ∀ p ∈ U, u p ≠ 0)
    (hK : ∀ p ∈ U, ContDiffAt ℝ 2 K (unitTheta u p))
    (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f (rad u p * K (unitTheta u p)))
    (hsol : IsClassicalKKSol (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) u U) {γ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hmem : ∀ t ∈ I, (t, γ t) ∈ U)
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (kkMu (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) (u (t, γ t))) I t)
    {tStar : ℝ} (htStar : 0 < tStar) (ht_mem : Set.Ico 0 tStar ⊆ I) {k₀ M_K M_ang : ℝ}
    (hk₀ : 0 < k₀) (hM_K : 0 < M_K)
    (hK_bd : ∀ t ∈ Set.Ico 0 tStar,
      k₀ ≤ |K (unitTheta u (t, γ t))| ∧ |K (unitTheta u (t, γ t))| ≤ M_K)
    (hAng_bd : ∀ t ∈ Set.Ico 0 tStar, |rad u (t, γ t) * ⟪gradient K (unitTheta u (t, γ t)),
      deriv (fun y ↦ unitTheta u (t, y)) (γ t)⟫_ℝ| ≤ M_ang) :
    let z : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)
    let μx₀ : ℝ := deriv (fun y ↦ kkMu (fun w ↦ f (z w)) (u (0, y))) (γ 0)
    (Tendsto (fun t ↦ |deriv (fun y ↦ z (u (t, y))) (γ t)|) (𝓝[<] tStar) atTop ↔
      Tendsto (fun t ↦ |deriv (fun y ↦ rad u (t, y)) (γ t)|) (𝓝[<] tStar) atTop) ∧
    (μx₀ < 0 → tStar = -μx₀⁻¹ →
      Tendsto (fun t ↦ |deriv (fun y ↦ rad u (t, y)) (γ t)|) (𝓝[<] tStar) atTop) := by
  intro z μx₀
  have hIco : Set.Ico 0 tStar ∈ 𝓝[<] tStar := Ico_mem_nhdsLT htStar
  have hiff : ∀ t ∈ Set.Ico 0 tStar,
      k₀ * |deriv (fun y ↦ rad u (t, y)) (γ t)| - M_ang ≤ |deriv (fun y ↦ z (u (t, y))) (γ t)| ∧
      |deriv (fun y ↦ z (u (t, y))) (γ t)| ≤ M_K * |deriv (fun y ↦ rad u (t, y)) (γ t)| + M_ang :=
    fun t ht ↦ by
      have hzx' : deriv (fun y ↦ z (u (t, y))) (γ t) =
          deriv (fun y ↦ rad u (t, y)) (γ t) * K (unitTheta u (t, γ t)) +
            rad u (t, γ t) * ⟪gradient K (unitTheta u (t, γ t)),
              deriv (fun y ↦ unitTheta u (t, y)) (γ t)⟫_ℝ := by
        simpa [z, rad_apply, unitTheta_apply] using z_deriv_space_eq (hne _ (hmem t (ht_mem ht)))
          (slice_diffAt (hu.contDiffAt (hU.mem_nhds (hmem t (ht_mem ht))))).2
          ((hK _ (hmem t (ht_mem ht))).differentiableAt two_ne_zero)
      rw [hzx']; refine ⟨?_, ?_⟩
      · have h1 := abs_sub_abs_le_abs_add
          (deriv (fun y ↦ rad u (t, y)) (γ t) * K (unitTheta u (t, γ t)))
          (rad u (t, γ t) * ⟪gradient K (unitTheta u (t, γ t)),
            deriv (fun y ↦ unitTheta u (t, y)) (γ t)⟫_ℝ)
        rw [abs_mul] at h1
        have hk := mul_le_mul_of_nonneg_right (hK_bd t ht).1
          (abs_nonneg (deriv (fun y ↦ rad u (t, y)) (γ t)))
        linarith [hAng_bd t ht]
      · have hk := mul_le_mul_of_nonneg_right (hK_bd t ht).2
          (abs_nonneg (deriv (fun y ↦ rad u (t, y)) (γ t)))
        exact (abs_add_le _ _).trans
          (add_le_add (by rw [abs_mul, mul_comm]; exact hk) (hAng_bd t ht))
  have h_zx_to_rx : Tendsto (fun t ↦ |deriv (fun y ↦ z (u (t, y))) (γ t)|) (𝓝[<] tStar) atTop →
      Tendsto (fun t ↦ |deriv (fun y ↦ rad u (t, y)) (γ t)|) (𝓝[<] tStar) atTop := fun hzx ↦ by
    refine tendsto_atTop_mono' (𝓝[<] tStar) (eventually_of_mem hIco fun t ht ↦ ?_)
      ((tendsto_atTop_add_const_right (𝓝[<] tStar) (-M_ang) hzx).const_mul_atTop
        (inv_pos.mpr hM_K))
    have hm := mul_le_mul_of_nonneg_left
      (show |deriv (fun y ↦ z (u (t, y))) (γ t)| + (-M_ang) ≤
        M_K * |deriv (fun y ↦ rad u (t, y)) (γ t)| by linarith [(hiff t ht).2])
      (inv_nonneg.mpr hM_K.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hM_K.ne', one_mul] at hm
  refine ⟨⟨h_zx_to_rx, fun hrx ↦ tendsto_atTop_mono' (𝓝[<] tStar)
    (eventually_of_mem hIco fun t ht ↦ by linarith [(hiff t ht).1])
    (tendsto_atTop_add_const_right (𝓝[<] tStar) (-M_ang) (hrx.const_mul_atTop hk₀))⟩,
    fun hneg hts ↦ h_zx_to_rx <| by
      have hblow := (((radialWeighted_characteristic_formulas hU hu hne hK hf hsol hI h0 hmem
        hγ).2.2.2.2.2.2 hneg).2 (hts ▸ ht_mem)).2
      rwa [← hts] at hblow⟩

end OffSigmaCase

end Papers.arxiv_2607_28860
