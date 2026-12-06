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
public import Papers.arxiv_2607_28860.SmoothBreakdown

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Breakdown of Smooth Solutions Along $\sigma$-Characteristics

Formalization of Section 3.3 (The Case $\lambda = \mu$, $\mathbf{u} \in \Sigma$, lines 527–675) of
Ralph Saxton and Katarzyna Saxton, *Some remarks on structured Keyfitz-Kranzer systems*
(`arXiv:2607.28860`, `Ohio-finref4.tex`). All results are proved
under standard Lean axioms.

## Main declarations

- **$\sigma$-characteristics and Subcases 1 & 2ii (Section 3.3.1, lines 527–587)**:
  `sigma_char_mem_kkSigma`, `sigma_char_hasDerivWithinAt_kkLambda`,
  `mem_kkSigma_radial_pos_iff`, `mem_kkSigma_inter_kkUpsilon_radial_pos_iff`,
  `mem_kkSigma_radialWeighted_pos_iff`, `mem_kkSigma_inter_kkUpsilon_radialWeighted_iff`,
  `subcase2ii_along_sigma`, `subcase2ii_sigma_inter_upsilon_const`.
- **Subcase 2i: $K(\vartheta_0) = 0$ (Section 3.3.2, lines 589–625)**:
  `subcase2i_along_sigma`, `subcase2i_zx_le`, `subcase2i_blowup`, `subcase2i_dirDerivVec_u_eq`,
  `subcase2i_explicit_sol`, `subcase2i_flat_angular_weight`.
- **Subcase 3 and eigenvector deficiency (Section 3.3.3, lines 626–658)**:
  `subcase3_along_sigma`, `subcase3_blowup`, `subcase2i_eigenvector_deficiency`,
  `subcase3_eigenvector_deficiency`, `grad_polarSphere_eq_zero_iff_mem_span`.
- **Interplay of Subcases 2i and 2ii (Section 3.3.4, lines 660–675)**:
  `sigmaSetC`, `sigmaSetD`, `kkSigmaC`, `kkSigmaD`, `kkSigma_diff_zero_eq_union`,
  `disjoint_kkSigmaC_kkSigmaD`, `not_isBounded_kkSigmaD`, `tendsto_norm_rad_atTop_of_mul_eq`,
  `not_isBounded_kkSigmaC_of_tendsto_zero`, `unbounded_init_on_Ico_of_mem_sigmaSetC`.
- **Concrete witnesses and erratum counterexample**:
  `subcase2i_witnessSol`, `subcase2i_with_2ii_witness`, `erratum_zx_nontrivialblow_counterexample`.
-/

@[expose] public section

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

private lemma deriv_fun_smul_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ} {F : ℝ → E} {x : ℝ} (hg : DifferentiableAt ℝ g x) (hF : DifferentiableAt ℝ F x) :
    deriv (fun t ↦ g t • F t) x = deriv g x • F x + g x • deriv F x := by
  have hd := (hg.hasDerivAt.fun_smul hF.hasDerivAt).deriv; rwa [add_comm] at hd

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

private lemma line_char_eq {γ : ℝ → ℝ} {c : ℝ} {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hγ : ∀ s ∈ I, HasDerivWithinAt γ c I s) {t : ℝ} (ht : t ∈ I) : γ t = γ 0 + c * t := by
  have hc := const_within_zero hI (fun s hs ↦ by
    simpa using (hγ s hs).fun_sub (((hasDerivWithinAt_id s I).const_mul c).const_add (γ 0))) ht h0
  change γ t - (γ 0 + c * t) = γ 0 - (γ 0 + c * 0) at hc; linarith

private lemma inv_eq_of_mul_one_add {m m₀ a t : ℝ} (hm₀ : m₀ ≠ 0)
    (hprod : m * (1 + a * t) = m₀) : m ≠ 0 ∧ m⁻¹ = m₀⁻¹ * (1 + a * t) := by
  have hm : m ≠ 0 := fun h0 ↦ hm₀ (by simpa [h0] using hprod.symm)
  refine ⟨hm, ?_⟩
  have h1 := congrArg (fun v ↦ m⁻¹ * m₀⁻¹ * v) hprod
  have hL : m⁻¹ * m₀⁻¹ * (m * (1 + a * t)) = m₀⁻¹ * (1 + a * t) := by field_simp [hm, hm₀]
  have hR : m⁻¹ * m₀⁻¹ * m₀ = m⁻¹ := by field_simp [hm, hm₀]
  linarith

private lemma rad_eq_of_inv_rad_mul {r r₀ a a₀ : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀)
    (ha₀ : a₀ ≠ 0) (heq : r⁻¹ * a = r₀⁻¹ * a₀) : r = (r₀ * a₀⁻¹) * a := by
  have h1 := congrArg (fun v : ℝ ↦ r * r₀ * a₀⁻¹ * v) heq
  have hL : r * r₀ * a₀⁻¹ * (r⁻¹ * a) = (r₀ * a₀⁻¹) * a := by field_simp [hr.ne']
  have hR : r * r₀ * a₀⁻¹ * (r₀⁻¹ * a₀) = r := by field_simp [hr₀.ne', ha₀]
  linarith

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

private lemma deriv_space_rw_phi {n : ℕ} {f : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {t x : ℝ}
    (hux : DifferentiableAt ℝ (fun y ↦ u (t, y)) x) (hne : u (t, x) ≠ 0)
    (hK : DifferentiableAt ℝ K (unitTheta u (t, x)))
    (hf : DifferentiableAt ℝ f (rad u (t, x) * K (unitTheta u (t, x)))) :
    deriv (fun y ↦ f (‖u (t, y)‖ * K (‖u (t, y)‖⁻¹ • u (t, y)))) x =
      deriv f (rad u (t, x) * K (unitTheta u (t, x))) *
        deriv (fun y ↦ rad u (t, y) * K (unitTheta u (t, y))) x := by
  have hzt := (differentiableAt_rad_space hux hne).fun_mul
    (DifferentiableAt.comp (g := K) (f := fun y ↦ unitTheta u (t, y)) x hK
      (differentiableAt_unitTheta_space hux hne))
  simpa only [Function.comp_def, rad_apply, unitTheta_apply] using
    (HasDerivAt.comp (h₂ := f) (h := fun y ↦ rad u (t, y) * K (unitTheta u (t, y)))
      x hf.hasDerivAt hzt.hasDerivAt).deriv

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

private lemma angles_const_lambda {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {ϑ : ℝ × ℝ → (Fin (n - 1) → ℝ)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hne : ∀ p ∈ U, u p ≠ 0)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 φ (u p)) (hsol : IsClassicalKKSol φ u U)
    (hΘ : ∀ p, unitTheta u p = polarSphere n (ϑ p)) (hϑ : ContDiffOn ℝ 2 ϑ U)
    (hnonsing : ∀ p ∈ U, ∀ k : Fin (n - 1), k.1 + 1 < n - 1 → Real.sin (ϑ p k) ≠ 0)
    {γ : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hmem : ∀ t ∈ I, (t, γ t) ∈ U) (hγ : ∀ t ∈ I, HasDerivWithinAt γ (φ (u (t, γ t))) I t)
    {t : ℝ} (ht : t ∈ I) : ϑ (t, γ t) = ϑ (0, γ 0) := funext fun i ↦
  const_along_characteristic_within hI
    (fun s hs ↦ ((contDiffAt_pi.mp (hϑ.contDiffAt (hU.mem_nhds (hmem s hs)))) i).differentiableAt
      two_ne_zero) hγ
    (fun s hs ↦ angles_dirDeriv_zero_sol hU hu hne hφ hsol hΘ hϑ hnonsing (hmem s hs) i) ht h0

end Helpers

section SigmaCharacteristicsAndSubcases1And2ii

/-- **$\sigma$-characteristic persistence (`lines 529–531`)**: for reduced flux `φ`,
`u(0, α) ∈ Σ` implies `u(t, γ t) ∈ Σ` and `μ = λ = λ(u(0, α))` along the `μ`-characteristic. -/
theorem sigma_char_mem_kkSigma {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hred : IsReducedFlux φ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} (hu : ContDiffOn ℝ 2 u U)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 φ (u p)) (hsol : IsClassicalKKSol φ u U)
    {γ : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hmem : ∀ t ∈ I, (t, γ t) ∈ U)
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (kkMu φ (u (t, γ t))) I t)
    (hinit : u (0, γ 0) ∈ kkSigma φ) {t : ℝ} (ht : t ∈ I) :
    u (t, γ t) ∈ kkSigma φ ∧ kkMu φ (u (t, γ t)) = kkLambda φ (u (t, γ t)) ∧
      kkLambda φ (u (t, γ t)) = kkLambda φ (u (0, γ 0)) := by
  have hdiff_c := const_along_characteristic_within hI (fun τ hτ ↦ by
    have hu_at := (hu.contDiffAt (hU.mem_nhds (hmem τ hτ))).differentiableAt two_ne_zero
    have hφ_at := hφ _ (hmem τ hτ)
    have hμ_d : DifferentiableAt ℝ (kkMu φ) (u (τ, γ τ)) :=
      (hφ_at.differentiableAt two_ne_zero).add (differentiableAt_id.inner ℝ
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.contDiffAt.comp
          (u (τ, γ τ)) (hφ_at.fderiv_right (m := 1) le_rfl)).differentiableAt one_ne_zero))
    exact (hμ_d.comp _ hu_at).sub ((hφ_at.differentiableAt two_ne_zero).comp _ hu_at)) hγ
    (fun τ hτ ↦ hred.dirDeriv_kkMu_sub_kkLambda_eq_zero hU hu hφ hsol (hmem τ hτ)) ht h0
  have hteq : kkMu φ (u (t, γ t)) = kkLambda φ (u (t, γ t)) :=
    sub_eq_zero.mp (hdiff_c.trans (sub_eq_zero.mpr ((kkMu_eq_kkLambda_iff φ _).mpr hinit)))
  have hlam := const_along_characteristic_within hI
    (fun τ hτ ↦ ((hφ _ (hmem τ hτ)).differentiableAt two_ne_zero).comp _
      ((hu.contDiffAt (hU.mem_nhds (hmem τ hτ))).differentiableAt two_ne_zero)) hγ
    (fun τ hτ ↦ hsol.dirDeriv_eigenvalueMu_eq_zero (hmem τ hτ)
      ((hφ _ (hmem τ hτ)).differentiableAt two_ne_zero)
      (slice_diffAt (hu.contDiffAt (hU.mem_nhds (hmem τ hτ)))).2) ht h0
  exact ⟨(kkMu_eq_kkLambda_iff φ _).mp hteq, hteq, hlam⟩

/-- Along a `σ`-characteristic (`λ = μ`), `γ` is simultaneously a `λ`-characteristic. -/
theorem sigma_char_hasDerivWithinAt_kkLambda {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {γ : ℝ → ℝ} {I : Set ℝ}
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (kkMu φ (u (t, γ t))) I t)
    (hSig : ∀ t ∈ I, u (t, γ t) ∈ kkSigma φ) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt γ (kkLambda φ (u (t, γ t))) I t := by
  have h := hγ t ht; rwa [(kkMu_eq_kkLambda_iff φ (u (t, γ t))).mpr (hSig t ht)] at h

/-- Case 1 initial-data classification in `Σ` for `u ≠ 0` (`line 537`). -/
theorem mem_kkSigma_radial_pos_iff {n : ℕ} {f : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ≠ 0) (hf : DifferentiableAt ℝ f ‖u‖) :
    u ∈ kkSigma (fun y ↦ f ‖y‖) ↔ deriv f ‖u‖ = 0 := by
  rw [mem_kkSigma_radial_iff hu hf, mul_eq_zero, or_iff_right (norm_ne_zero_iff.mpr hu)]

/-- Case 1 initial-data classification in `Σ ∩ Υ` for `u ≠ 0` (`line 547`). -/
theorem mem_kkSigma_inter_kkUpsilon_radial_pos_iff {n : ℕ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (hf : ContDiffAt ℝ 2 f ‖u‖) :
    (u ∈ kkSigma (fun y ↦ f ‖y‖) ∧ u ∈ kkUpsilon (fun y ↦ f ‖y‖)) ↔
      deriv f ‖u‖ = 0 ∧ deriv (deriv f) ‖u‖ = 0 := by
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h2 : deriv (deriv (fun s ↦ s * f s)) ‖u‖ =
      2 * deriv f ‖u‖ + ‖u‖ * deriv (deriv f) ‖u‖ := by
    have hev : (fun s ↦ deriv (fun τ ↦ τ * f τ) s) =ᶠ[𝓝 ‖u‖] fun s ↦ f s + s * deriv f s :=
      (hf.eventually (by norm_num)).mono fun s hs ↦ by
        simpa [one_mul] using
          ((hasDerivAt_id s).fun_mul (hs.differentiableAt two_ne_zero).hasDerivAt).deriv
    rw [hev.deriv_eq, (hasDerivAt_muZ hf).deriv]
  rw [mem_kkSigma_radial_pos_iff hu (hf.differentiableAt two_ne_zero),
    mem_kkUpsilon_radial_iff hu hf, mul_eq_zero, or_iff_right hpos.ne', h2]
  refine ⟨fun ⟨hf1, h⟩ ↦ ?_, fun ⟨hf1, hf2⟩ ↦ ⟨hf1, by rw [hf1, hf2]; ring⟩⟩
  rw [hf1, mul_zero, zero_add, mul_eq_zero, or_iff_right hpos.ne'] at h; exact ⟨hf1, h⟩

/-- Case 2 initial-data classification in `Σ` for `u ≠ 0` (`lines 538–539`). -/
theorem mem_kkSigma_radialWeighted_pos_iff {n : ℕ} {f : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (hK : DifferentiableAt ℝ K (‖u‖⁻¹ • u))
    (hf : DifferentiableAt ℝ f (‖u‖ * K (‖u‖⁻¹ • u))) :
    u ∈ kkSigma (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) ↔
      K (‖u‖⁻¹ • u) = 0 ∨ deriv f (‖u‖ * K (‖u‖⁻¹ • u)) = 0 :=
  mem_kkSigma_comp_radialWeighted_iff hu hK hf

/-- Case 2 initial-data classification in `Σ ∩ Υ` for `u ≠ 0` (`lines 548–549`). -/
theorem mem_kkSigma_inter_kkUpsilon_radialWeighted_iff {n : ℕ} {f : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (hK : ContDiffAt ℝ 2 K (‖u‖⁻¹ • u)) (hf : ContDiffAt ℝ 2 f (‖u‖ * K (‖u‖⁻¹ • u))) :
    (u ∈ kkSigma (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) ∧
      u ∈ kkUpsilon (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y)))) ↔
      K (‖u‖⁻¹ • u) = 0 ∨
        (deriv f (‖u‖ * K (‖u‖⁻¹ • u)) = 0 ∧ deriv (deriv f) (‖u‖ * K (‖u‖⁻¹ • u)) = 0) := by
  have hSig := mem_kkSigma_comp_radialWeighted_iff hu (hK.differentiableAt two_ne_zero)
    (hf.differentiableAt two_ne_zero)
  refine ⟨fun ⟨hS, hU⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_kkUpsilon_radialWeighted_iff_of_mem_kkSigma hu hK hf hS] at hU
    rcases hSig.mp hS with hK0 | hf1
    · exact Or.inl hK0
    · by_cases hK0 : K (‖u‖⁻¹ • u) = 0
      · exact Or.inl hK0
      · exact Or.inr ⟨hf1, (mul_eq_zero.mp hU).resolve_left
          (pow_ne_zero 2 (mul_ne_zero (norm_ne_zero_iff.mpr hu) hK0))⟩
  · rcases h with hK0 | ⟨hf1, hf2⟩
    · have hS := hSig.mpr (Or.inl hK0)
      rw [mem_kkUpsilon_radialWeighted_iff_of_mem_kkSigma hu hK hf hS]; exact ⟨hS, by simp [hK0]⟩
    · have hS := hSig.mpr (Or.inr hf1)
      rw [mem_kkUpsilon_radialWeighted_iff_of_mem_kkSigma hu hK hf hS]
      exact ⟨hS, by rw [hf2, mul_zero]⟩

/-- **Subcases 1 & 2ii Lemma (`lines 572–580`)**: when `f'(z₀(α)) = 0` and `K(Θ₀(α)) ≠ 0`,
`r`, `Θ`, `‖Θ_x‖`, and `‖ϑ_x‖` stay constant on `σ`, while `|z_x|` and `|r_x|` blow up if
`μ₀'(α) < 0`. -/
theorem subcase2ii_along_sigma {n : ℕ} {f : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {ϑ : ℝ × ℝ → (Fin (n - 1) → ℝ)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hne : ∀ p ∈ U, u p ≠ 0)
    (hK : ∀ p ∈ U, ContDiffAt ℝ 2 K (unitTheta u p))
    (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f (rad u p * K (unitTheta u p)))
    (hsol : IsClassicalKKSol (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) u U)
    (hΘ : ∀ p, unitTheta u p = polarSphere n (ϑ p)) (hϑ : ContDiffOn ℝ 2 ϑ U)
    (hnonsing : ∀ p ∈ U, ∀ k : Fin (n - 1), k.1 + 1 < n - 1 → Real.sin (ϑ p k) ≠ 0)
    {γ : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hmem : ∀ t ∈ I, (t, γ t) ∈ U)
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (kkMu (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) (u (t, γ t))) I t)
    (hf'0 : deriv f (rad u (0, γ 0) * K (unitTheta u (0, γ 0))) = 0)
    (hK0 : K (unitTheta u (0, γ 0)) ≠ 0) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))
    let z : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)
    let z₀ : ℝ := z (u (0, γ 0))
    let zx₀ : ℝ := deriv (fun y ↦ z (u (0, y))) (γ 0)
    let μx₀ : ℝ := deriv (fun y ↦ kkMu φ (u (0, y))) (γ 0)
    μx₀ = z₀ * deriv (deriv f) z₀ * zx₀ ∧
    (∀ t ∈ I, u (t, γ t) ∈ kkSigma φ ∧ deriv f (z (u (t, γ t))) = 0 ∧
      deriv (fun y ↦ φ (u (t, y))) (γ t) = 0 ∧ rad u (t, γ t) = rad u (0, γ 0) ∧
      unitTheta u (t, γ t) = unitTheta u (0, γ 0) ∧
      deriv (fun y ↦ unitTheta u (t, y)) (γ t) = deriv (fun y ↦ unitTheta u (0, y)) (γ 0) ∧
      ‖deriv (fun y ↦ unitTheta u (t, y)) (γ t)‖ = ‖deriv (fun y ↦ unitTheta u (0, y)) (γ 0)‖ ∧
      deriv (fun y ↦ ϑ (t, y)) (γ t) = deriv (fun y ↦ ϑ (0, y)) (γ 0) ∧
      ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (t, y)) (γ t))‖ =
        ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (0, y)) (γ 0))‖ ∧
      deriv (fun y ↦ z (u (t, y))) (γ t) * (1 + μx₀ * t) = zx₀) ∧
    (μx₀ < 0 → Set.Ico 0 (-μx₀⁻¹) ⊆ I →
      Tendsto (fun t ↦ |deriv (fun y ↦ z (u (t, y))) (γ t)|) (𝓝[<] (-μx₀⁻¹)) atTop ∧
      Tendsto (fun t ↦ |deriv (fun y ↦ rad u (t, y)) (γ t)|) (𝓝[<] (-μx₀⁻¹)) atTop) := by
  intro φ z z₀ zx₀ μx₀
  have hchar := radialWeighted_characteristic_formulas hU hu hne hK hf hsol hI h0 hmem hγ
  have hμx₀_eq : μx₀ = z₀ * deriv (deriv f) z₀ * zx₀ := by
    have h1 := hchar.1; dsimp only at h1
    rw [show deriv f (‖u (0, γ 0)‖ * K (‖u (0, γ 0)‖⁻¹ • u (0, γ 0))) = 0 by
      simpa [rad_apply, unitTheta_apply] using hf'0] at h1
    linear_combination h1
  have hz_const : ∀ t ∈ I, z (u (t, γ t)) = z₀ := fun t ht ↦ (hchar.2.2.1 t ht).1
  have hf'_all : ∀ t ∈ I, deriv f (z (u (t, γ t))) = 0 := fun t ht ↦ by
    rw [hz_const t ht]; exact hf'0
  have hSig : ∀ t ∈ I, u (t, γ t) ∈ kkSigma φ := fun t ht ↦ by
    rw [mem_kkSigma_radialWeighted_iff (hne _ (hmem t ht))
      ((hK _ (hmem t ht)).differentiableAt two_ne_zero)
      ((hf _ (hmem t ht)).differentiableAt two_ne_zero)]
    exact mul_eq_zero_of_right _ (by simpa [z, rad_apply, unitTheta_apply] using hf'_all t ht)
  have hγ_lam : ∀ t ∈ I, HasDerivWithinAt γ (φ (u (t, γ t))) I t := fun t ht ↦
    sigma_char_hasDerivWithinAt_kkLambda hγ hSig ht
  have hφ_on := contDiffAt_rw_on hne hK hf
  have hφx_zero : ∀ t ∈ I, deriv (fun y ↦ φ (u (t, y))) (γ t) = 0 := fun t ht ↦ by
    rw [deriv_space_rw_phi (slice_diffAt (hu.contDiffAt (hU.mem_nhds (hmem t ht)))).2
      (hne _ (hmem t ht)) ((hK _ (hmem t ht)).differentiableAt two_ne_zero)
      ((hf _ (hmem t ht)).differentiableAt two_ne_zero),
      show deriv f (rad u (t, γ t) * K (unitTheta u (t, γ t))) = 0 from hf'_all t ht, zero_mul]
  have hr_c : ∀ t ∈ I, rad u (t, γ t) = rad u (0, γ 0) := fun t ht ↦
    const_along_characteristic_within (c := fun p ↦ φ (u p)) hI
      (fun s hs ↦ (contDiffAt_rad (hu.contDiffAt (hU.mem_nhds (hmem s hs)))
        (hne _ (hmem s hs))).differentiableAt two_ne_zero) hγ_lam (fun s hs ↦ by
          have hux := (slice_diffAt (hu.contDiffAt (hU.mem_nhds (hmem s hs)))).2
          have h1 := hsol.rad_dirDeriv_eq_zero (hmem s hs) hux
            (DifferentiableAt.comp (g := φ) (f := fun y ↦ u (s, y)) (γ s)
              ((hφ_on _ (hmem s hs)).differentiableAt two_ne_zero) hux) (hne _ (hmem s hs))
          simpa [φ, rad_apply, unitTheta_apply, hφx_zero s hs] using h1) ht h0
  have hΘ_c : ∀ t ∈ I, unitTheta u (t, γ t) = unitTheta u (0, γ 0) := fun t ht ↦
    const_along_characteristicVec_within (c := fun p ↦ φ (u p)) hI
      (fun s hs ↦ (contDiffAt_unitTheta (hu.contDiffAt (hU.mem_nhds (hmem s hs)))
        (hne _ (hmem s hs))).differentiableAt two_ne_zero) hγ_lam (fun s hs ↦ by
          have hux := (slice_diffAt (hu.contDiffAt (hU.mem_nhds (hmem s hs)))).2
          exact hsol.dirDerivVec_unitTheta_eq_zero (hmem s hs) hux
            (DifferentiableAt.comp (g := φ) (f := fun y ↦ u (s, y)) (γ s)
              ((hφ_on _ (hmem s hs)).differentiableAt two_ne_zero) hux) (hne _ (hmem s hs))) ht h0
  have hΘx_all : ∀ t ∈ I, deriv (fun y ↦ unitTheta u (t, y)) (γ t) =
      deriv (fun y ↦ unitTheta u (0, y)) (γ 0) := fun t ht ↦ by
    have h1 := (inv_rad_smul_deriv_space_const_along_lambda hU hu hne hφ_on hsol hI h0 hmem
      hγ_lam ht).1
    rw [hr_c t ht] at h1
    exact smul_right_injective (EuclideanSpace ℝ (Fin n))
      (inv_ne_zero (rad_pos_of_ne_zero (hne _ (hmem 0 h0))).ne') h1
  refine ⟨hμx₀_eq, fun t ht ↦ ?_, fun hneg hsub ↦ ?_⟩
  · have h1 := (inv_rad_smul_deriv_angles_const_along_lambda hU hu hne hφ_on hsol hΘ hϑ
      hnonsing hI h0 hmem hγ_lam ht).1
    rw [hr_c t ht] at h1
    have hϑx := smul_right_injective (Fin (n - 1) → ℝ)
      (inv_ne_zero (rad_pos_of_ne_zero (hne _ (hmem 0 h0))).ne') h1
    exact ⟨hSig t ht, hf'_all t ht, hφx_zero t ht, hr_c t ht, hΘ_c t ht, hΘx_all t ht,
      congrArg norm (hΘx_all t ht), hϑx, congrArg (fun v ↦ ‖WithLp.toLp 2 v‖) hϑx,
      (hchar.2.2.1 t ht).2.2.2.2.1⟩
  · have hblow := ((hchar.2.2.2.2.2.2 hneg).2 hsub).2
    exact ⟨hblow, (offSigma_breakdown_iff_rad_deriv_blowup hU hu hne hK hf hsol hI h0 hmem hγ
      (neg_pos.mpr (inv_neg''.mpr hneg)) hsub (abs_pos.mpr hK0) (abs_pos.mpr hK0)
      (fun t ht ↦ by rw [hΘ_c t (hsub ht)]; exact ⟨le_rfl, le_rfl⟩)
      (fun t ht ↦ by rw [hr_c t (hsub ht), hΘ_c t (hsub ht), hΘx_all t (hsub ht)])).1.mp hblow⟩

/-- **Subcases 1 & 2ii Corollary (`lines 583–586`)**: if `u₀(α) ∈ Σ ∩ Υ` with `K(Θ₀(α)) ≠ 0`,
then `f''(z₀(α)) = 0`, `μ₀'(α) = 0`, and both `z_x` and `r_x` stay constant on `σ`. -/
theorem subcase2ii_sigma_inter_upsilon_const {n : ℕ} {f : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)}
    {ϑ : ℝ × ℝ → (Fin (n - 1) → ℝ)} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hne : ∀ p ∈ U, u p ≠ 0) (hK : ∀ p ∈ U, ContDiffAt ℝ 2 K (unitTheta u p))
    (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f (rad u p * K (unitTheta u p)))
    (hsol : IsClassicalKKSol (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) u U)
    (hΘ : ∀ p, unitTheta u p = polarSphere n (ϑ p)) (hϑ : ContDiffOn ℝ 2 ϑ U)
    (hnonsing : ∀ p ∈ U, ∀ k : Fin (n - 1), k.1 + 1 < n - 1 → Real.sin (ϑ p k) ≠ 0)
    {γ : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hmem : ∀ t ∈ I, (t, γ t) ∈ U)
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (kkMu (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) (u (t, γ t))) I t)
    (hinit : u (0, γ 0) ∈ kkSigma (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) ∧
      u (0, γ 0) ∈ kkUpsilon (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))))
    (hK0 : K (unitTheta u (0, γ 0)) ≠ 0) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))
    let z : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)
    let z₀ : ℝ := z (u (0, γ 0))
    deriv f z₀ = 0 ∧ deriv (deriv f) z₀ = 0 ∧ deriv (fun y ↦ kkMu φ (u (0, y))) (γ 0) = 0 ∧
    ∀ t ∈ I, deriv (fun y ↦ z (u (t, y))) (γ t) = deriv (fun y ↦ z (u (0, y))) (γ 0) ∧
      deriv (fun y ↦ rad u (t, y)) (γ t) = deriv (fun y ↦ rad u (0, y)) (γ 0) := by
  intro φ z z₀
  have hmem0 := hmem 0 h0
  obtain ⟨hf'0, hf''0⟩ := ((mem_kkSigma_inter_kkUpsilon_radialWeighted_iff (hne _ hmem0)
    (by simpa [unitTheta_apply] using hK _ hmem0)
    (by simpa [rad_apply, unitTheta_apply] using hf _ hmem0)).mp hinit).resolve_left
    (by simpa [unitTheta_apply] using hK0)
  have h2ii := subcase2ii_along_sigma hU hu hne hK hf hsol hΘ hϑ hnonsing hI h0 hmem hγ
    (by simpa [rad_apply, unitTheta_apply] using hf'0) hK0
  have hμx0 : deriv (fun y ↦ kkMu φ (u (0, y))) (γ 0) = 0 := by rw [h2ii.1]; simp [hf''0]
  refine ⟨by simpa [z, z₀, rad_apply, unitTheta_apply] using hf'0,
    by simpa [z, z₀, rad_apply, unitTheta_apply] using hf''0, hμx0, fun t ht ↦ ?_⟩
  obtain ⟨_, _, _, hr_eq, hΘ_eq, hΘx_eq, _, _, _, hzx_eq⟩ := h2ii.2.1 t ht
  rw [hμx0, zero_mul, add_zero, mul_one] at hzx_eq
  refine ⟨hzx_eq, ?_⟩
  have hzt : deriv (fun y ↦ z (u (t, y))) (γ t) =
      deriv (fun y ↦ rad u (t, y)) (γ t) * K (unitTheta u (t, γ t)) +
        rad u (t, γ t) * ⟪gradient K (unitTheta u (t, γ t)),
          deriv (fun y ↦ unitTheta u (t, y)) (γ t)⟫_ℝ := by
    simpa [z, rad_apply, unitTheta_apply] using z_deriv_space_eq (hne _ (hmem t ht))
      (slice_diffAt (hu.contDiffAt (hU.mem_nhds (hmem t ht)))).2
      ((hK _ (hmem t ht)).differentiableAt two_ne_zero)
  have hz0 : deriv (fun y ↦ z (u (0, y))) (γ 0) =
      deriv (fun y ↦ rad u (0, y)) (γ 0) * K (unitTheta u (0, γ 0)) +
        rad u (0, γ 0) * ⟪gradient K (unitTheta u (0, γ 0)),
          deriv (fun y ↦ unitTheta u (0, y)) (γ 0)⟫_ℝ := by
    simpa [z, rad_apply, unitTheta_apply] using z_deriv_space_eq (hne _ hmem0)
      (slice_diffAt (hu.contDiffAt (hU.mem_nhds hmem0))).2
      ((hK _ hmem0).differentiableAt two_ne_zero)
  rw [hzt, hz0, hr_eq, hΘ_eq, hΘx_eq] at hzx_eq
  exact mul_right_cancel₀ hK0 (by linarith)

end SigmaCharacteristicsAndSubcases1And2ii

section Subcase2i

/-- **Subcase 2i (`lines 598–608`, repaired `\re{nontrivialblow}`)**: when `K(Θ₀(α)) = 0`,
along `σ`, `z ≡ 0`, `μ = λ = f 0`, `γ t = α + f 0 * t`, `μ₀'(α) = 2 f'(0) z₀'(α)`, and
$D_\lambda(z_x^{-1}) = 2 f'(0)$. -/
theorem subcase2i_along_sigma {n : ℕ} {f : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hne : ∀ p ∈ U, u p ≠ 0)
    (hK : ∀ p ∈ U, ContDiffAt ℝ 2 K (unitTheta u p))
    (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f (rad u p * K (unitTheta u p)))
    (hsol : IsClassicalKKSol (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) u U) {γ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hmem : ∀ t ∈ I, (t, γ t) ∈ U)
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (kkMu (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) (u (t, γ t))) I t)
    (hK0 : K (unitTheta u (0, γ 0)) = 0) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))
    let z : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)
    let zx₀ : ℝ := deriv (fun y ↦ z (u (0, y))) (γ 0)
    let μx₀ : ℝ := deriv (fun y ↦ kkMu φ (u (0, y))) (γ 0)
    u (0, γ 0) ∈ kkSigma φ ∧ u (0, γ 0) ∈ kkUpsilon φ ∧ μx₀ = 2 * deriv f 0 * zx₀ ∧
    (∀ t ∈ I, z (u (t, γ t)) = 0 ∧ u (t, γ t) ∈ kkSigma φ ∧
      kkMu φ (u (t, γ t)) = f 0 ∧ kkLambda φ (u (t, γ t)) = f 0 ∧
      γ t = γ 0 + f 0 * t ∧ deriv (fun y ↦ z (u (t, y))) (γ t) * (1 + μx₀ * t) = zx₀ ∧
      (deriv (fun y ↦ z (u (t, y))) (γ t) ≠ 0 →
        dirDeriv (fun p ↦ kkLambda φ (u p))
          (fun p ↦ (deriv (fun y ↦ z (u (p.1, y))) p.2)⁻¹) t (γ t) = 2 * deriv f 0)) := by
  intro φ z zx₀ μx₀
  have hmem0 := hmem 0 h0
  have hchar := radialWeighted_characteristic_formulas hU hu hne hK hf hsol hI h0 hmem hγ
  have hK0' : K (‖u (0, γ 0)‖⁻¹ • u (0, γ 0)) = 0 := by simpa [unitTheta_apply] using hK0
  have hz0_zero : z (u (0, γ 0)) = 0 := by dsimp only [z]; rw [hK0', mul_zero]
  have hSigUps0 := (mem_kkSigma_inter_kkUpsilon_radialWeighted_iff (hne _ hmem0)
    (by simpa [unitTheta_apply] using hK _ hmem0)
    (by simpa [rad_apply, unitTheta_apply] using hf _ hmem0)).mpr (Or.inl hK0')
  have hμx₀_eq : μx₀ = 2 * deriv f 0 * zx₀ := by
    have h1 := hchar.1; dsimp only at h1
    rw [show ‖u (0, γ 0)‖ * K (‖u (0, γ 0)‖⁻¹ • u (0, γ 0)) = 0 from hz0_zero] at h1
    simpa using h1
  have hz_z : ∀ t ∈ I, z (u (t, γ t)) = 0 := fun t ht ↦ (hchar.2.2.1 t ht).1.trans hz0_zero
  have h0val := (kkMu_rw_eventuallyEq (u := u) (hu.contDiffAt (hU.mem_nhds hmem0)).continuousAt
    (hne _ hmem0) (hK _ hmem0) (hf _ hmem0)).self_of_nhds
  dsimp only at h0val
  have hμ_f0 : ∀ t ∈ I, kkMu φ (u (t, γ t)) = f 0 := fun t ht ↦ by
    have h1 := (hchar.2.2.1 t ht).2.1; dsimp only [φ] at h1 ⊢; rw [h0val] at h1
    simpa [show ‖u (0, γ 0)‖ * K (‖u (0, γ 0)‖⁻¹ • u (0, γ 0)) = 0 from hz0_zero,
      rad_apply, unitTheta_apply] using h1
  have hlam_f0 : ∀ t ∈ I, kkLambda φ (u (t, γ t)) = f 0 := fun t ht ↦
    ((hchar.2.2.1 t ht).2.2.1).trans (by simp [kkLambda_def, hK0'])
  have hSig_all : ∀ t ∈ I, u (t, γ t) ∈ kkSigma φ := fun t ht ↦
    (kkMu_eq_kkLambda_iff φ _).mp ((hμ_f0 t ht).trans (hlam_f0 t ht).symm)
  refine ⟨hSigUps0.1, hSigUps0.2, hμx₀_eq, fun t ht ↦ ⟨hz_z t ht, hSig_all t ht, hμ_f0 t ht,
    hlam_f0 t ht, line_char_eq hI h0 (fun s hs ↦ by have h := hγ s hs; rwa [hμ_f0 s hs] at h) ht,
    (hchar.2.2.1 t ht).2.2.2.2.1, fun hzx_ne ↦ ?_⟩⟩
  have hrep := (dirDeriv_kkMu_inv_deriv_z_eq_repaired hU hu hne hK hf hsol (hmem t ht)
    (by simpa [z] using hzx_ne)).2
  rw [show (fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)) (u (t, γ t)) = 0 from hz_z t ht, zero_mul, add_zero]
    at hrep
  simpa [dirDeriv_apply, (kkMu_eq_kkLambda_iff φ _).mpr (hSig_all t ht), φ, z] using hrep

/-- **Equation `\re{zxbelow}` (`line 611`)**: on `σ` in Subcase 2i (`K(Θ₀(α)) = 0`),
$|z_x| \le r_0 \|\vartheta_0'\|^{-1} \|\nabla_\vartheta \mathcal{K}(\vartheta_0)\|
\|\vartheta_x\|^2$. -/
theorem subcase2i_zx_le {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)}
    {ϑ : ℝ × ℝ → (Fin (n - 1) → ℝ)} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hne : ∀ p ∈ U, u p ≠ 0) (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 φ (u p)) (hsol : IsClassicalKKSol φ u U)
    (hΘ : ∀ p, unitTheta u p = polarSphere n (ϑ p)) (hϑ : ContDiffOn ℝ 2 ϑ U)
    (hnonsing : ∀ p ∈ U, ∀ k : Fin (n - 1), k.1 + 1 < n - 1 → Real.sin (ϑ p k) ≠ 0)
    (hK : ∀ p ∈ U, DifferentiableAt ℝ K (polarSphere n (ϑ p))) {γ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hmem : ∀ t ∈ I, (t, γ t) ∈ U)
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (φ (u (t, γ t))) I t)
    (hK0 : K (polarSphere n (ϑ (0, γ 0))) = 0)
    (hϑ₀_ne : deriv (fun y ↦ ϑ (0, y)) (γ 0) ≠ 0) {t : ℝ} (ht : t ∈ I) :
    let z : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)
    let 𝒦 : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun θ ↦ K (polarSphere n θ.ofLp)
    ϑ (t, γ t) = ϑ (0, γ 0) ∧
    |deriv (fun y ↦ z (u (t, y))) (γ t)| ≤
      rad u (0, γ 0) * ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (0, y)) (γ 0))‖⁻¹ *
        ‖gradient 𝒦 (WithLp.toLp 2 (ϑ (0, γ 0)))‖ *
        ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (t, y)) (γ t))‖ ^ 2 := by
  intro z 𝒦
  have hϑ_c := angles_const_lambda hU hu hne hφ hsol hΘ hϑ hnonsing hI h0 hmem hγ ht
  have hzx := z_deriv_space_polar_eq hΘ (hne _ (hmem t ht))
    (slice_diffAt (hu.contDiffAt (hU.mem_nhds (hmem t ht)))).2
    (slice_diffAt (hϑ.contDiffAt (hU.mem_nhds (hmem t ht)))).2 (hK _ (hmem t ht))
  dsimp only at hzx; rw [hϑ_c, hK0, mul_zero, zero_add] at hzx
  have hr₀_pos : 0 < rad u (0, γ 0) := rad_pos_of_ne_zero (hne _ (hmem 0 h0))
  have hr_pos : 0 < rad u (t, γ t) := rad_pos_of_ne_zero (hne _ (hmem t ht))
  have hr_eq := rad_eq_of_inv_rad_mul hr_pos hr₀_pos
    (norm_ne_zero_iff.mpr fun h0' ↦ hϑ₀_ne (congrArg WithLp.ofLp h0'))
    (inv_rad_smul_deriv_angles_const_along_lambda hU hu hne hφ hsol hΘ hϑ hnonsing
      hI h0 hmem hγ ht).2
  refine ⟨hϑ_c, ?_⟩
  have hzx' : deriv (fun y ↦ z (u (t, y))) (γ t) =
      rad u (t, γ t) * ⟪gradient 𝒦 (WithLp.toLp 2 (ϑ (0, γ 0))),
        WithLp.toLp 2 (deriv (fun y ↦ ϑ (t, y)) (γ t))⟫_ℝ := by
    simpa [z, 𝒦, rad_apply, unitTheta_apply] using hzx
  rw [hzx', abs_mul, abs_of_pos hr_pos, hr_eq]
  have hcs := abs_real_inner_le_norm (gradient 𝒦 (WithLp.toLp 2 (ϑ (0, γ 0))))
    (WithLp.toLp 2 (deriv (fun y ↦ ϑ (t, y)) (γ t)))
  calc _ ≤ rad u (0, γ 0) * ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (0, y)) (γ 0))‖⁻¹ *
        ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (t, y)) (γ t))‖ *
        (‖gradient 𝒦 (WithLp.toLp 2 (ϑ (0, γ 0)))‖ *
          ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (t, y)) (γ t))‖) :=
      mul_le_mul_of_nonneg_left hcs
        (mul_nonneg (mul_nonneg hr₀_pos.le (inv_nonneg.mpr (norm_nonneg _))) (norm_nonneg _))
    _ = _ := by ring

/-- **Subcase 2i Lemma (finite-time blowup of `|z_x|`, `‖ϑ_x‖`, and `r`, lines 598–615)**. -/
theorem subcase2i_blowup {n : ℕ} {f : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {ϑ : ℝ × ℝ → (Fin (n - 1) → ℝ)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hne : ∀ p ∈ U, u p ≠ 0)
    (hK : ∀ p ∈ U, ContDiffAt ℝ 2 K (unitTheta u p))
    (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f (rad u p * K (unitTheta u p)))
    (hsol : IsClassicalKKSol (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) u U)
    (hΘ : ∀ p, unitTheta u p = polarSphere n (ϑ p)) (hϑ : ContDiffOn ℝ 2 ϑ U)
    (hnonsing : ∀ p ∈ U, ∀ k : Fin (n - 1), k.1 + 1 < n - 1 → Real.sin (ϑ p k) ≠ 0)
    {γ : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hmem : ∀ t ∈ I, (t, γ t) ∈ U)
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (kkMu (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) (u (t, γ t))) I t)
    (hK0 : K (polarSphere n (ϑ (0, γ 0))) = 0)
    (hneg : deriv f 0 * deriv (fun y ↦ ‖u (0, y)‖ * K (‖u (0, y)‖⁻¹ • u (0, y))) (γ 0) < 0)
    (hgrad_ne : gradient (fun θ : EuclideanSpace ℝ (Fin (n - 1)) ↦ K (polarSphere n θ.ofLp))
      (WithLp.toLp 2 (ϑ (0, γ 0))) ≠ 0)
    (hsub : Set.Ico 0 (-(2 * deriv f 0 *
      deriv (fun y ↦ ‖u (0, y)‖ * K (‖u (0, y)‖⁻¹ • u (0, y))) (γ 0))⁻¹) ⊆ I) :
    let z : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)
    let tStar : ℝ := -(2 * deriv f 0 * deriv (fun y ↦ z (u (0, y))) (γ 0))⁻¹
    Tendsto (fun t ↦ |deriv (fun y ↦ z (u (t, y))) (γ t)|) (𝓝[<] tStar) atTop ∧
    Tendsto (fun t ↦ ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (t, y)) (γ t))‖) (𝓝[<] tStar) atTop ∧
    Tendsto (fun t ↦ rad u (t, γ t)) (𝓝[<] tStar) atTop := by
  intro z tStar
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))
  let 𝒦 : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun θ ↦ K (polarSphere n θ.ofLp)
  have h2i := subcase2i_along_sigma hU hu hne hK hf hsol hI h0 hmem hγ (by rw [hΘ]; exact hK0)
  have hchar := radialWeighted_characteristic_formulas hU hu hne hK hf hsol hI h0 hmem hγ
  have hμx₀_neg : deriv (fun y ↦ kkMu φ (u (0, y))) (γ 0) < 0 := by
    have h1 := h2i.2.2.1; dsimp only at h1; rw [h1]; linarith
  have htStar_eq : -(deriv (fun y ↦ kkMu φ (u (0, y))) (γ 0))⁻¹ = tStar := by
    have h1 := h2i.2.2.1; dsimp only at h1; rw [h1]
  have hblow_z : Tendsto (fun t ↦ |deriv (fun y ↦ z (u (t, y))) (γ t)|) (𝓝[<] tStar) atTop := by
    rw [← htStar_eq]; exact ((hchar.2.2.2.2.2.2 hμx₀_neg).2 (htStar_eq ▸ hsub)).2
  have hϑ₀_ne : deriv (fun y ↦ ϑ (0, y)) (γ 0) ≠ 0 := fun h0ϑ ↦ by
    have hzx0 := z_deriv_space_polar_eq hΘ (hne _ (hmem 0 h0))
      (slice_diffAt (hu.contDiffAt (hU.mem_nhds (hmem 0 h0)))).2
      (slice_diffAt (hϑ.contDiffAt (hU.mem_nhds (hmem 0 h0)))).2
      (by rw [← hΘ]; exact (hK _ (hmem 0 h0)).differentiableAt two_ne_zero)
    dsimp only at hzx0; rw [hK0, mul_zero, zero_add, h0ϑ] at hzx0
    simp only [WithLp.toLp_zero, inner_zero_right, mul_zero] at hzx0
    rw [show deriv (fun y ↦ z (u (0, y))) (γ 0) = 0 by
      simpa [z, rad_apply, unitTheta_apply] using hzx0, mul_zero] at hneg
    exact lt_irrefl 0 hneg
  have hφ_on := contDiffAt_rw_on hne hK hf
  have hγ_lam : ∀ t ∈ I, HasDerivWithinAt γ (φ (u (t, γ t))) I t := fun t ht ↦
    sigma_char_hasDerivWithinAt_kkLambda hγ (fun s hs ↦ (h2i.2.2.2 s hs).2.1) ht
  have hIco : Set.Ico 0 tStar ∈ 𝓝[<] tStar :=
    Ico_mem_nhdsLT (by dsimp only [tStar]; rw [neg_pos, inv_neg'']; linarith)
  have hϑ₀_nn : ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (0, y)) (γ 0))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h0' ↦ hϑ₀_ne (congrArg WithLp.ofLp h0')
  let c₀ : ℝ := rad u (0, γ 0) * ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (0, y)) (γ 0))‖⁻¹
  have hc₀_pos : 0 < c₀ := mul_pos (rad_pos_of_ne_zero (hne _ (hmem 0 h0)))
    (inv_pos.mpr (norm_pos_iff.mpr fun h0' ↦ hϑ₀_ne (congrArg WithLp.ofLp h0')))
  let C : ℝ := c₀ * ‖gradient 𝒦 (WithLp.toLp 2 (ϑ (0, γ 0)))‖
  have hC_pos : 0 < C := mul_pos hc₀_pos (norm_pos_iff.mpr hgrad_ne)
  have hblow_sq : Tendsto (fun t ↦ ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (t, y)) (γ t))‖ ^ 2)
      (𝓝[<] tStar) atTop := by
    refine tendsto_atTop_mono' (𝓝[<] tStar) (eventually_of_mem hIco fun t ht ↦ ?_)
      (hblow_z.const_mul_atTop (inv_pos.mpr hC_pos))
    have hle := (subcase2i_zx_le hU hu hne hφ_on hsol hΘ hϑ hnonsing
      (fun p hp ↦ by rw [← hΘ]; exact (hK p hp).differentiableAt two_ne_zero)
      hI h0 hmem hγ_lam hK0 hϑ₀_ne (hsub ht)).2
    have hm := mul_le_mul_of_nonneg_left (show |deriv (fun y ↦ z (u (t, y))) (γ t)| ≤
      C * ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (t, y)) (γ t))‖ ^ 2 by
        simpa [C, c₀, z, 𝒦, rad_apply, unitTheta_apply] using hle) (inv_nonneg.mpr hC_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul] at hm
  have hblow_ϑ : Tendsto (fun t ↦ ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (t, y)) (γ t))‖)
      (𝓝[<] tStar) atTop := tendsto_atTop.mpr fun B ↦ by
    filter_upwards [tendsto_atTop.mp hblow_sq (max B 1 ^ 2)] with t ht
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ (hlt.trans_le (le_max_left B 1)) (norm_nonneg _) two_ne_zero; linarith
  exact ⟨hblow_z, hblow_ϑ, (hblow_ϑ.const_mul_atTop hc₀_pos).congr'
    (eventually_of_mem hIco fun t ht ↦
      (rad_eq_of_inv_rad_mul (rad_pos_of_ne_zero (hne _ (hmem t (hsub ht))))
        (rad_pos_of_ne_zero (hne _ (hmem 0 h0))) hϑ₀_nn
        (inv_rad_smul_deriv_angles_const_along_lambda hU hu hne hφ_on hsol hΘ hϑ hnonsing
          hI h0 hmem hγ_lam (hsub ht)).2).symm)⟩

/-- **Subcase 2i Remark 1 (`line 617`)**: on `σ` in Subcase 2i, $D_\lambda u = -\phi_z(0) z_x u$. -/
theorem subcase2i_dirDerivVec_u_eq {n : ℕ} {f : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {t x : ℝ}
    (hu_x : DifferentiableAt ℝ (fun y ↦ u (t, y)) x) (hne : u (t, x) ≠ 0)
    (hK : DifferentiableAt ℝ K (unitTheta u (t, x)))
    (hf : DifferentiableAt ℝ f (rad u (t, x) * K (unitTheta u (t, x))))
    (hKK : deriv (fun s ↦ u (s, x)) t +
      deriv (fun y ↦ f (‖u (t, y)‖ * K (‖u (t, y)‖⁻¹ • u (t, y))) • u (t, y)) x = 0)
    (hK0 : K (unitTheta u (t, x)) = 0) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))
    let z : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)
    dirDerivVec (fun p ↦ φ (u p)) u t x =
      -(deriv f 0 * deriv (fun y ↦ z (u (t, y))) x) • u (t, x) := by
  intro φ z
  have hzx : DifferentiableAt ℝ (fun y ↦ z (u (t, y))) x :=
    (differentiableAt_rad_space hu_x hne).mul
      (hK.comp x (differentiableAt_unitTheta_space hu_x hne))
  have hz_v : z (u (t, x)) = 0 := by dsimp only [z]; rw [← unitTheta_apply, hK0, mul_zero]
  have hf_at : DifferentiableAt ℝ f (z (u (t, x))) := by
    simpa [z, rad_apply, unitTheta_apply] using hf
  have hf0 : HasDerivAt f (deriv f 0) (z (u (t, x))) := by
    rw [hz_v]; rw [hz_v] at hf_at; exact hf_at.hasDerivAt
  have hφx : HasDerivAt (fun y ↦ φ (u (t, y))) (deriv f 0 * deriv (fun y ↦ z (u (t, y))) x) x :=
    hf0.comp x hzx.hasDerivAt
  rw [deriv_fun_smul_vec hφx.differentiableAt hu_x, hφx.deriv,
    add_comm ((deriv f 0 * deriv (fun y ↦ z (u (t, y))) x) • u (t, x)), ← add_assoc] at hKK
  rw [dirDerivVec_apply, eq_neg_of_add_eq_zero_left hKK, neg_smul]

/-- **Subcase 2i Remark 1 explicit formula (`line 618`)**:
$u(t, \alpha + \phi(0) t) = (1 + 2\phi_z(0) z_0'(\alpha) t)^{-1/2} u_0(\alpha)$. -/
theorem subcase2i_explicit_sol {n : ℕ} {f : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hne : ∀ p ∈ U, u p ≠ 0)
    (hK : ∀ p ∈ U, ContDiffAt ℝ 2 K (unitTheta u p))
    (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f (rad u p * K (unitTheta u p)))
    (hsol : IsClassicalKKSol (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) u U) {γ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hmem : ∀ t ∈ I, (t, γ t) ∈ U)
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (kkMu (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) (u (t, γ t))) I t)
    (hK0 : K (unitTheta u (0, γ 0)) = 0) {t : ℝ} (ht : t ∈ I) :
    let z : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)
    let a : ℝ := 2 * deriv f 0 * deriv (fun y ↦ z (u (0, y))) (γ 0)
    0 < 1 + a * t ∧
    u (t, γ 0 + f 0 * t) = (1 + a * t) ^ (-(1 / 2 : ℝ)) • u (0, γ 0) ∧
    (a ≠ 0 → u (t, γ 0 + f 0 * t) = (1 - t / (-a⁻¹)) ^ (-(1 / 2 : ℝ)) • u (0, γ 0)) := by
  intro z a
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))
  have h2i := subcase2i_along_sigma hU hu hne hK hf hsol hI h0 hmem hγ hK0
  have hchar := radialWeighted_characteristic_formulas hU hu hne hK hf hsol hI h0 hmem hγ
  have hμx₀ : deriv (fun y ↦ kkMu φ (u (0, y))) (γ 0) = a := h2i.2.2.1
  have hpos_all : ∀ s ∈ I, 0 < 1 + a * s := fun s hs ↦ by
    have h1 := (hchar.2.2.1 s hs).2.2.2.1; simp only [z, a] at h1 ⊢; rwa [hμx₀] at h1
  have hzx_all : ∀ s ∈ I, deriv (fun y ↦ z (u (s, y))) (γ s) * (1 + a * s) =
      deriv (fun y ↦ z (u (0, y))) (γ 0) := fun s hs ↦ by
    have h1 := (h2i.2.2.2 s hs).2.2.2.2.2.1; simp only [z, a] at h1 ⊢; rwa [hμx₀] at h1
  let v : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ u (s, γ s)
  have hv_ode : ∀ s ∈ I,
      HasDerivWithinAt v (-(deriv f 0 * deriv (fun y ↦ z (u (s, y))) (γ s)) • v s) I s := by
    intro s hs
    have hKs : K (unitTheta u (s, γ s)) = 0 := (mul_eq_zero.mp
      ((h2i.2.2.2 s hs).1 : rad u (s, γ s) * K (unitTheta u (s, γ s)) = 0)).resolve_left
      (rad_pos_of_ne_zero (hne _ (hmem s hs))).ne'
    have hDu := subcase2i_dirDerivVec_u_eq
      (slice_diffAt (hu.contDiffAt (hU.mem_nhds (hmem s hs)))).2 (hne _ (hmem s hs))
      ((hK _ (hmem s hs)).differentiableAt two_ne_zero)
      ((hf _ (hmem s hs)).differentiableAt two_ne_zero) (hsol.pde_eq_zero (hmem s hs)) hKs
    have hc := hasDerivWithinAtVec_along_characteristic (c := fun p ↦ φ (u p))
      ((hu.contDiffAt (hU.mem_nhds (hmem s hs))).differentiableAt two_ne_zero)
      (sigma_char_hasDerivWithinAt_kkLambda hγ (fun τ hτ ↦ (h2i.2.2.2 τ hτ).2.1) hs)
    change HasDerivWithinAt v _ I s at hc; rwa [hDu] at hc
  let J := Set.Icc (min 0 t) (max 0 t)
  have hJI : J ⊆ I := hI.ordConnected.uIcc_subset h0 ht
  have hw_eq := const_within_zero (f := fun s ↦ (1 + a * s) ^ (1 / 2 : ℝ) • v s) (convex_Icc _ _)
    (fun s hs ↦ by
      have hs_pos := hpos_all s (hJI hs)
      have hlin : HasDerivAt (fun τ : ℝ ↦ 1 + a * τ) a s := by
        simpa using ((hasDerivAt_id s).const_mul a).const_add (1 : ℝ)
      have hpow : HasDerivWithinAt (fun τ : ℝ ↦ (1 + a * τ) ^ (1 / 2 : ℝ))
          ((1 / 2 : ℝ) * (1 + a * s) ^ ((1 / 2 : ℝ) - 1) * a) J s := by
        simpa only [Function.comp_def] using
          ((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hs_pos.ne')).comp s
            hlin).hasDerivWithinAt
      have hrel : (1 + a * s) ^ (1 / 2 : ℝ) = (1 + a * s) * (1 + a * s) ^ ((1 / 2 : ℝ) - 1) := by
        have h1 := (Real.rpow_add hs_pos 1 ((1 / 2 : ℝ) - 1)).symm
        rw [Real.rpow_one] at h1; convert h1.symm using 2; ring
      have hm1 : (1 + a * s) * (deriv f 0 * deriv (fun y ↦ z (u (s, y))) (γ s)) =
          (1 / 2 : ℝ) * a := by
        have := hzx_all s (hJI hs); dsimp only [a]; linear_combination deriv f 0 * this
      have hprod := hpow.fun_smul ((hv_ode s (hJI hs)).mono hJI)
      convert hprod using 1
      rw [neg_smul, smul_neg, ← smul_assoc, smul_eq_mul, hrel,
        show (1 + a * s) * (1 + a * s) ^ ((1 / 2 : ℝ) - 1) *
            (deriv f 0 * deriv (fun y ↦ z (u (s, y))) (γ s)) =
          (1 / 2 : ℝ) * (1 + a * s) ^ ((1 / 2 : ℝ) - 1) * a by
          calc _ = (1 + a * s) ^ ((1 / 2 : ℝ) - 1) *
                ((1 + a * s) * (deriv f 0 * deriv (fun y ↦ z (u (s, y))) (γ s))) := by ring
            _ = (1 + a * s) ^ ((1 / 2 : ℝ) - 1) * ((1 / 2 : ℝ) * a) := by rw [hm1]
            _ = _ := by ring,
        neg_add_cancel])
    ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
  dsimp only [v] at hw_eq; rw [mul_zero, add_zero, Real.one_rpow, one_smul] at hw_eq
  have hpos_t := hpos_all t ht
  have hu_eq : u (t, γ 0 + f 0 * t) = (1 + a * t) ^ (-(1 / 2 : ℝ)) • u (0, γ 0) := by
    rw [← (h2i.2.2.2 t ht).2.2.2.2.1]
    have h1 := congrArg ((1 + a * t) ^ (-(1 / 2 : ℝ)) • ·) hw_eq
    rw [← smul_assoc, smul_eq_mul, ← Real.rpow_add hpos_t] at h1; simpa using h1
  exact ⟨hpos_t, hu_eq, fun ha_ne ↦ by rw [hu_eq]; congr 2; field_simp [ha_ne]; ring⟩

/-- **Subcase 2i Remark 2 (`lines 620–625`)**: when `K(Θ₀(α)) = 0` and `∇_ϑ 𝒦(ϑ₀(α)) = 0`,
`z_x = 0` and `ϑ_x(t, γ t) = ϑ₀'(α)` on `σ`. -/
theorem subcase2i_flat_angular_weight {n : ℕ} {f : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {ϑ : ℝ × ℝ → (Fin (n - 1) → ℝ)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hne : ∀ p ∈ U, u p ≠ 0)
    (hK : ∀ p ∈ U, ContDiffAt ℝ 2 K (unitTheta u p))
    (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f (rad u p * K (unitTheta u p)))
    (hsol : IsClassicalKKSol (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) u U)
    (hΘ : ∀ p, unitTheta u p = polarSphere n (ϑ p)) (hϑ : ContDiffOn ℝ 2 ϑ U)
    (hnonsing : ∀ p ∈ U, ∀ k : Fin (n - 1), k.1 + 1 < n - 1 → Real.sin (ϑ p k) ≠ 0)
    {γ : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hmem : ∀ t ∈ I, (t, γ t) ∈ U)
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (kkMu (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) (u (t, γ t))) I t)
    (hK0 : K (polarSphere n (ϑ (0, γ 0))) = 0)
    (hgrad0 : gradient (fun θ : EuclideanSpace ℝ (Fin (n - 1)) ↦ K (polarSphere n θ.ofLp))
      (WithLp.toLp 2 (ϑ (0, γ 0))) = 0) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))
    let z : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)
    u (0, γ 0) ∈ kkSigma φ ∧ u (0, γ 0) ∈ kkUpsilon φ ∧
    ∀ t ∈ I, deriv (fun y ↦ z (u (t, y))) (γ t) = 0 ∧
      deriv (fun y ↦ ϑ (t, y)) (γ t) = deriv (fun y ↦ ϑ (0, y)) (γ 0) := by
  intro φ z
  have h2i := subcase2i_along_sigma hU hu hne hK hf hsol hI h0 hmem hγ (by rw [hΘ]; exact hK0)
  have hφ_on := contDiffAt_rw_on hne hK hf
  have hγ_lam : ∀ t ∈ I, HasDerivWithinAt γ (φ (u (t, γ t))) I t := fun t ht ↦
    sigma_char_hasDerivWithinAt_kkLambda hγ (fun s hs ↦ (h2i.2.2.2 s hs).2.1) ht
  have hϑ_c : ∀ t ∈ I, ϑ (t, γ t) = ϑ (0, γ 0) := fun t ht ↦
    angles_const_lambda hU hu hne hφ_on hsol hΘ hϑ hnonsing hI h0 hmem hγ_lam ht
  have hzx_all : ∀ s ∈ I, deriv (fun y ↦ rad u (s, y) * K (unitTheta u (s, y))) (γ s) = 0 :=
    fun s hs ↦ by
      have hzx_s := z_deriv_space_polar_eq hΘ (hne _ (hmem s hs))
        (slice_diffAt (hu.contDiffAt (hU.mem_nhds (hmem s hs)))).2
        (slice_diffAt (hϑ.contDiffAt (hU.mem_nhds (hmem s hs)))).2
        (by rw [← hΘ]; exact (hK _ (hmem s hs)).differentiableAt two_ne_zero)
      dsimp only at hzx_s
      rw [hϑ_c s hs, hK0, hgrad0, inner_zero_left, mul_zero, zero_add, mul_zero] at hzx_s
      exact hzx_s
  refine ⟨h2i.1, h2i.2.1, fun t ht ↦ ⟨by simpa [z, rad_apply, unitTheta_apply] using hzx_all t ht,
    funext fun i ↦ ?_⟩⟩
  have hdp : ∀ r ∈ I, deriv (fun y ↦ ϑ (r, y)) (γ r) i = deriv (fun y ↦ ϑ (r, y) i) (γ r) :=
    fun r hr ↦ (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - 1) ↦ ℝ) i).hasFDerivAt
      |>.comp_hasDerivAt (γ r)
        (slice_diffAt (hϑ.contDiffAt (hU.mem_nhds (hmem r hr)))).2.hasDerivAt).deriv).symm
  rw [hdp t ht, hdp 0 h0]
  refine const_within_zero (f := fun r ↦ deriv (fun y ↦ ϑ (r, y) i) (γ r)) hI (fun s hs ↦ ?_) ht h0
  have hux_s := (slice_diffAt (hu.contDiffAt (hU.mem_nhds (hmem s hs)))).2
  have hφx_s : deriv (fun y ↦ φ (u (s, y))) (γ s) = 0 := by
    rw [deriv_space_rw_phi hux_s (hne _ (hmem s hs))
      ((hK _ (hmem s hs)).differentiableAt two_ne_zero)
      ((hf _ (hmem s hs)).differentiableAt two_ne_zero), hzx_all s hs, mul_zero]
  have hϑi := (contDiffAt_pi.mp (hϑ.contDiffAt (hU.mem_nhds (hmem s hs)))) i
  have hDϑix := dirDeriv_deriv_space_eq_neg_mul hϑi
    (DifferentiableAt.comp (g := φ) (f := fun y ↦ u (s, y)) (γ s)
      ((hφ_on _ (hmem s hs)).differentiableAt two_ne_zero) hux_s)
    ((nhds_slice_mem hU (hmem s hs)).mono fun y hy ↦
      angles_dirDeriv_zero_sol hU hu hne hφ_on hsol hΘ hϑ hnonsing hy i)
  rw [hφx_s, zero_mul, neg_zero] at hDϑix
  have hc := hasDerivWithinAt_along_characteristic (c := fun q ↦ φ (u q))
    (deriv_space_diffAt hϑi) (hγ_lam s hs)
  rwa [hDϑix] at hc

end Subcase2i

section Subcase3AndDeficiency

private lemma kk_transport_along_self_char {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {c : ℝ × ℝ → ℝ} {u : ℝ × ℝ → E}
    (hc : ∀ p ∈ U, ContDiffAt ℝ 2 c p) (hu : ContDiffOn ℝ 2 u U)
    (hDc : ∀ p ∈ U, dirDeriv c c p.1 p.2 = 0)
    (hpde : ∀ p ∈ U,
      deriv (fun s ↦ u (s, p.2)) p.1 + deriv (fun y ↦ c (p.1, y) • u (p.1, y)) p.2 = 0)
    {γ : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hmem : ∀ t ∈ I, (t, γ t) ∈ U)
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (c (t, γ t)) I t) :
    let cx₀ : ℝ := deriv (fun y ↦ c (0, y)) (γ 0)
    (∀ t ∈ I, c (t, γ t) = c (0, γ 0) ∧ γ t = γ 0 + c (0, γ 0) * t ∧ 0 < 1 + cx₀ * t ∧
      deriv (fun y ↦ c (t, y)) (γ t) * (1 + cx₀ * t) = cx₀ ∧
      u (t, γ 0 + c (0, γ 0) * t) = (1 + cx₀ * t)⁻¹ • u (0, γ 0)) ∧
    (cx₀ ≠ 0 → ∀ t ∈ I, dirDeriv c (fun p ↦ (deriv (fun y ↦ c (p.1, y)) p.2)⁻¹) t (γ t) = 1) := by
  intro cx₀
  let m : ℝ → ℝ := fun t ↦ deriv (fun y ↦ c (t, y)) (γ t)
  let q : ℝ → E := fun t ↦ u (t, γ t)
  have hm_ode : ∀ t ∈ I, HasDerivWithinAt m (-(m t ^ 2)) I t := fun t ht ↦ by
    have hc2 := hc _ (hmem t ht)
    have hDcx := dirDeriv_deriv_space_eq_neg_mul hc2 (slice_diffAt hc2).2
      ((nhds_slice_mem hU (hmem t ht)).mono fun y hy ↦ hDc (t, y) hy)
    have h1 := hasDerivWithinAt_along_characteristic (deriv_space_diffAt hc2) (hγ t ht)
    rwa [hDcx, ← sq] at h1
  have hq_ode : ∀ t ∈ I, HasDerivWithinAt q (-(m t) • q t) I t := fun t ht ↦ by
    have hKK := hpde _ (hmem t ht)
    rw [deriv_fun_smul_vec (slice_diffAt (hc _ (hmem t ht))).2
      (slice_diffAt (hu.contDiffAt (hU.mem_nhds (hmem t ht)))).2,
      add_comm (m t • q t), ← add_assoc] at hKK
    have h1 : HasDerivWithinAt q (dirDerivVec c u t (γ t)) I t :=
      hasDerivWithinAtVec_along_characteristic
        ((hu.contDiffAt (hU.mem_nhds (hmem t ht))).differentiableAt two_ne_zero) (hγ t ht)
    rw [dirDerivVec_apply, eq_neg_of_add_eq_zero_left hKK] at h1; rwa [← neg_smul] at h1
  have hode := fun (t : ℝ) (ht : t ∈ I) ↦ riccati_and_transport_ode_within hI h0 hm_ode hq_ode ht
  have hc_c : ∀ t ∈ I, c (t, γ t) = c (0, γ 0) := fun t ht ↦
    const_along_characteristic_within hI
      (fun s hs ↦ (hc _ (hmem s hs)).differentiableAt two_ne_zero) hγ
      (fun s hs ↦ hDc _ (hmem s hs)) ht h0
  have hγ_line : ∀ t ∈ I, γ t = γ 0 + c (0, γ 0) * t := fun t ht ↦
    line_char_eq hI h0 (fun s hs ↦ by have h := hγ s hs; rwa [hc_c s hs] at h) ht
  refine ⟨fun t ht ↦ ?_, fun hne_cx t ht ↦ dirDeriv_inv_deriv_space_eq_one (hc _ (hmem t ht))
    ((nhds_slice_mem hU (hmem t ht)).mono fun y hy ↦ hDc (t, y) hy)
    (inv_eq_of_mul_one_add hne_cx (hode t ht).2.1).1⟩
  obtain ⟨hpos, hm_p, hq_p⟩ := hode t ht
  dsimp only [m, q] at hpos hm_p hq_p
  have hu_eq : u (t, γ 0 + c (0, γ 0) * t) = (1 + cx₀ * t)⁻¹ • u (0, γ 0) := by
    rw [← hγ_line t ht]
    have h1 := congrArg ((1 + cx₀ * t)⁻¹ • ·) hq_p
    rwa [← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hpos.ne', one_smul] at h1
  exact ⟨hc_c t ht, hγ_line t ht, hpos, hm_p, hu_eq⟩

/-- **Subcase 3 (`lines 628–634`)**: for purely angular fluxes $\phi(u) = K(\|u\|^{-1} u)$,
every point lies in $\Sigma \cap \Upsilon$, $D_\phi(\phi_x^{-1}) = 1$, and
$u(t, \alpha + \phi(u_0(\alpha)) t) = (1 + \phi_0'(\alpha) t)^{-1} u_0(\alpha)$. -/
theorem subcase3_along_sigma {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hne : ∀ p ∈ U, u p ≠ 0)
    (hK : ∀ p ∈ U, ContDiffAt ℝ 2 K (unitTheta u p))
    (hsol : IsClassicalKKSol (fun y ↦ K (‖y‖⁻¹ • y)) u U) {γ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hmem : ∀ t ∈ I, (t, γ t) ∈ U)
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (K (‖u (t, γ t)‖⁻¹ • u (t, γ t))) I t) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ K (‖y‖⁻¹ • y)
    let φx₀ : ℝ := deriv (fun y ↦ φ (u (0, y))) (γ 0)
    (∀ p ∈ U, u p ∈ kkSigma φ ∧ u p ∈ kkUpsilon φ) ∧
    (∀ t ∈ I, φ (u (t, γ t)) = φ (u (0, γ 0)) ∧ γ t = γ 0 + φ (u (0, γ 0)) * t ∧
      0 < 1 + φx₀ * t ∧ deriv (fun y ↦ φ (u (t, y))) (γ t) * (1 + φx₀ * t) = φx₀ ∧
      u (t, γ 0 + φ (u (0, γ 0)) * t) = (1 + φx₀ * t)⁻¹ • u (0, γ 0)) ∧
    (φx₀ ≠ 0 → ∀ t ∈ I, dirDeriv (fun p ↦ φ (u p))
      (fun p ↦ (deriv (fun y ↦ φ (u (p.1, y))) p.2)⁻¹) t (γ t) = 1) := by
  intro φ φx₀
  have htr := kk_transport_along_self_char (c := fun q ↦ K (‖u q‖⁻¹ • u q)) hU
    (fun p hp ↦ ContDiffAt.comp (g := K) (f := unitTheta u) p (hK p hp)
      (contDiffAt_unitTheta (hu.contDiffAt (hU.mem_nhds hp)) (hne p hp))) hu
    (fun p hp ↦ by
      have hux_p := (slice_diffAt (hu.contDiffAt (hU.mem_nhds hp))).2
      have hK_d := (hK p hp).differentiableAt two_ne_zero
      obtain ⟨hΘt, hΘx⟩ := slice_diffAt
        (contDiffAt_unitTheta (hu.contDiffAt (hU.mem_nhds hp)) (hne p hp))
      have hKt : HasDerivAt (fun y ↦ K (‖u (p.1, y)‖⁻¹ • u (p.1, y)))
          ⟪gradient K (unitTheta u p), deriv (fun y ↦ unitTheta u (p.1, y)) p.2⟫_ℝ p.2 :=
        hasDerivAt_comp_gradient hK_d hΘx
      have hKs : HasDerivAt (fun s ↦ K (‖u (s, p.2)‖⁻¹ • u (s, p.2)))
          ⟪gradient K (unitTheta u p), deriv (fun s ↦ unitTheta u (s, p.2)) p.1⟫_ℝ p.1 :=
        hasDerivAt_comp_gradient hK_d hΘt
      have hDΘ := hsol.dirDerivVec_unitTheta_eq_zero hp hux_p hKt.differentiableAt (hne p hp)
      rw [dirDeriv_apply, hKs.deriv, hKt.deriv, ← real_inner_smul_right, ← inner_add_right]
      rw [dirDerivVec_apply] at hDΘ
      have h1 := congrArg (inner ℝ (gradient K (unitTheta u p))) hDΘ
      rw [inner_zero_right] at h1; convert h1 using 2)
    (fun _ hp ↦ hsol.pde_eq_zero hp) hI h0 hmem hγ
  exact ⟨fun p _ ↦ ⟨mem_kkSigma_angular K (u p), mem_kkUpsilon_angular K (u p)⟩, htr.1, htr.2⟩

/-- **Subcase 3 finite-time blowup (`lines 629–630`)**: when $\phi_0'(\alpha) < 0$ and
$\vartheta_0'(\alpha) \neq 0$, as $t \to t_*^-$, $\phi_x \to -\infty$, $r \to +\infty$, and
$\|\vartheta_x\| \to +\infty$. -/
theorem subcase3_blowup {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {ϑ : ℝ × ℝ → (Fin (n - 1) → ℝ)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hne : ∀ p ∈ U, u p ≠ 0)
    (hK : ∀ p ∈ U, ContDiffAt ℝ 2 K (unitTheta u p))
    (hsol : IsClassicalKKSol (fun y ↦ K (‖y‖⁻¹ • y)) u U)
    (hΘ : ∀ p, unitTheta u p = polarSphere n (ϑ p)) (hϑ : ContDiffOn ℝ 2 ϑ U)
    (hnonsing : ∀ p ∈ U, ∀ k : Fin (n - 1), k.1 + 1 < n - 1 → Real.sin (ϑ p k) ≠ 0)
    {γ : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hmem : ∀ t ∈ I, (t, γ t) ∈ U)
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (K (‖u (t, γ t)‖⁻¹ • u (t, γ t))) I t)
    (hneg : deriv (fun y ↦ K (‖u (0, y)‖⁻¹ • u (0, y))) (γ 0) < 0)
    (hϑ₀_ne : deriv (fun y ↦ ϑ (0, y)) (γ 0) ≠ 0)
    (hsub : Set.Ico 0 (-(deriv (fun y ↦ K (‖u (0, y)‖⁻¹ • u (0, y))) (γ 0))⁻¹) ⊆ I) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ K (‖y‖⁻¹ • y)
    let tStar : ℝ := -(deriv (fun y ↦ φ (u (0, y))) (γ 0))⁻¹
    Tendsto (fun t ↦ deriv (fun y ↦ φ (u (t, y))) (γ t)) (𝓝[<] tStar) atBot ∧
    Tendsto (fun t ↦ rad u (t, γ t)) (𝓝[<] tStar) atTop ∧
    Tendsto (fun t ↦ ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (t, y)) (γ t))‖) (𝓝[<] tStar) atTop := by
  intro φ tStar
  have h3 := subcase3_along_sigma hU hu hne hK hsol hI h0 hmem hγ
  have hIco : Set.Ico 0 tStar ∈ 𝓝[<] tStar := Ico_mem_nhdsLT (neg_pos.mpr (inv_neg''.mpr hneg))
  have hblow_φx : Tendsto (fun t ↦ deriv (fun y ↦ φ (u (t, y))) (γ t)) (𝓝[<] tStar) atBot :=
    (tendsto_div_one_add_atBot hneg hneg).congr' (eventually_of_mem hIco fun t ht ↦ by
      obtain ⟨_, _, hpos, hprod, _⟩ := h3.2.1 t (hsub ht)
      exact (eq_div_of_mul_eq hpos.ne' hprod).symm)
  have hblow_r : Tendsto (fun t ↦ rad u (t, γ t)) (𝓝[<] tStar) atTop :=
    (tendsto_div_one_add_atTop hneg (rad_pos_of_ne_zero (hne _ (hmem 0 h0)))).congr'
      (eventually_of_mem hIco fun t ht ↦ by
        obtain ⟨_, hγt, hpos, _, hu_eq⟩ := h3.2.1 t (hsub ht)
        have hn := congrArg norm
          (show u (t, γ t) = (1 + deriv (fun y ↦ φ (u (0, y))) (γ 0) * t)⁻¹ • u (0, γ 0) by
            simpa [hγt] using hu_eq)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← div_eq_inv_mul] at hn
        exact hn.symm)
  let c₀ : ℝ := ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (0, y)) (γ 0))‖ * (rad u (0, γ 0))⁻¹
  have hc₀_pos : 0 < c₀ := mul_pos (norm_pos_iff.mpr fun h0' ↦ hϑ₀_ne (congrArg WithLp.ofLp h0'))
    (inv_pos.mpr (rad_pos_of_ne_zero (hne _ (hmem 0 h0))))
  exact ⟨hblow_φx, hblow_r, (hblow_r.const_mul_atTop hc₀_pos).congr'
    (eventually_of_mem hIco fun t ht ↦ by
      have hK_on : ∀ p ∈ U, ContDiffAt ℝ 2 (fun y ↦ K (‖y‖⁻¹ • y)) (u p) := fun p hp ↦
        ContDiffAt.comp (u p) (by simpa [unitTheta_apply] using hK p hp)
          (((contDiffAt_id.norm ℝ (hne p hp)).inv (norm_ne_zero_iff.mpr (hne p hp))).smul
            contDiffAt_id)
      have h1 := congrArg (rad u (t, γ t) * ·) (inv_rad_smul_deriv_angles_const_along_lambda hU hu
        hne hK_on hsol hΘ hϑ hnonsing hI h0 hmem hγ (hsub ht)).2
      rw [← mul_assoc, mul_inv_cancel₀ (rad_pos_of_ne_zero (hne _ (hmem t (hsub ht)))).ne',
        one_mul] at h1
      dsimp only [c₀]; linarith)⟩

/-- **Subcase 2i Remark 3 (`lines 637–658`)**: eigenvector deficiency at `K(Θ) = 0`, `f'(0) ≠ 0`,
`∇K(Θ) ∉ ℝ ∙ Θ`. -/
theorem subcase2i_eigenvector_deficiency {n : ℕ} {f : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (hK : DifferentiableAt ℝ K (‖u‖⁻¹ • u)) (hf : DifferentiableAt ℝ f 0)
    (hK0 : K (‖u‖⁻¹ • u) = 0) (hf'0 : deriv f 0 ≠ 0)
    (hnot_par : gradient K (‖u‖⁻¹ • u) ∉ ℝ ∙ (‖u‖⁻¹ • u)) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))
    u ∈ kkSigma φ ∧ gradient φ u ≠ 0 ∧
      (¬ ∃ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
        ∀ i, ∃ c : ℝ, kkJacobianLin φ u (b i) = c • b i) ∧
      (¬ ∃ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
        ∀ i, ∃ c : ℝ, (kkJacobianLin φ u).adjoint (b i) = c • b i) := by
  intro φ
  have hz0 : ‖u‖ * K (‖u‖⁻¹ • u) = 0 := by rw [hK0, mul_zero]
  have hSig : u ∈ kkSigma φ :=
    (mem_kkSigma_comp_radialWeighted_iff hu hK (hz0.symm ▸ hf)).mpr (Or.inl hK0)
  have hf_hd : HasDerivAt f (deriv f 0) (‖u‖ * K (‖u‖⁻¹ • u)) := by rw [hz0]; exact hf.hasDerivAt
  have hgrad_φ : gradient φ u ≠ 0 := by
    rw [(hasGradientAt_comp_radialWeighted hu hK hf_hd).gradient,
      ← gradient_radialWeighted hu hK, smul_ne_zero_iff]
    exact ⟨hf'0, mt (gradient_radialWeighted_eq_zero_iff_of_eq_zero hu hK hK0).mp hnot_par⟩
  exact ⟨hSig, hgrad_φ, not_exists_rightEigenvector_basis_on_kkSigma hSig hu hgrad_φ,
    not_exists_leftEigenvector_basis_on_kkSigma hSig hu hgrad_φ⟩

/-- **Subcase 3 Remark 3 (`lines 637–658`)**: eigenvector deficiency for purely angular flux
when `∇K(Θ) ∉ ℝ ∙ Θ`. -/
theorem subcase3_eigenvector_deficiency {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (hK : DifferentiableAt ℝ K (‖u‖⁻¹ • u))
    (hnot_par : gradient K (‖u‖⁻¹ • u) ∉ ℝ ∙ (‖u‖⁻¹ • u)) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ K (‖y‖⁻¹ • y)
    u ∈ kkSigma φ ∧ gradient φ u ≠ 0 ∧
      (¬ ∃ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
        ∀ i, ∃ c : ℝ, kkJacobianLin φ u (b i) = c • b i) ∧
      (¬ ∃ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
        ∀ i, ∃ c : ℝ, (kkJacobianLin φ u).adjoint (b i) = c • b i) := by
  intro φ
  have hSig := mem_kkSigma_angular K u
  have hgrad_φ : gradient φ u ≠ 0 := mt (gradient_angular_eq_zero_iff hu hK).mp hnot_par
  exact ⟨hSig, hgrad_φ, not_exists_rightEigenvector_basis_on_kkSigma hSig hu hgrad_φ,
    not_exists_leftEigenvector_basis_on_kkSigma hSig hu hgrad_φ⟩

/-- Coordinate criterion (`line 657`): away from polar singularities, `∇K(Θ) ∈ ℝ ∙ Θ` iff
`∇_ϑ (K ∘ polarSphere n)(ϑ) = 0`. -/
theorem grad_polarSphere_eq_zero_iff_mem_span {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {ϑ : Fin (n - 1) → ℝ} (hn : 2 ≤ n) (hK : DifferentiableAt ℝ K (polarSphere n ϑ))
    (hnonsing : ∀ k : Fin (n - 1), k.1 + 1 < n - 1 → Real.sin (ϑ k) ≠ 0) :
    gradient (fun θ : EuclideanSpace ℝ (Fin (n - 1)) ↦ K (polarSphere n θ.ofLp))
        (WithLp.toLp 2 ϑ) = 0 ↔
      gradient K (polarSphere n ϑ) ∈ ℝ ∙ polarSphere n ϑ := by
  let 𝒦 : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun θ ↦ K (polarSphere n θ.ofLp)
  let V : Fin (n - 1) → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ deriv (fun θ ↦ polarSphere n (Function.update ϑ i θ)) (ϑ i)
  have hu_d : ∀ i : Fin (n - 1),
      HasDerivAt (Function.update ϑ i) (Pi.single i (1 : ℝ)) (ϑ i) := fun i ↦ by
    rw [show Function.update ϑ i =
      (fun _ : ℝ ↦ ϑ) + fun θ : ℝ ↦ (θ - ϑ i) • Pi.single i (1 : ℝ) by
      funext θ; ext q; by_cases h : q = i <;> simp [Function.update, h]]
    simpa using (hasDerivAt_const (ϑ i) ϑ).add
      (((hasDerivAt_id (ϑ i)).sub_const (ϑ i)).smul_const (Pi.single i (1 : ℝ)))
  have hV_inner : ∀ i : Fin (n - 1),
      (gradient 𝒦 (WithLp.toLp 2 ϑ)).ofLp i = ⟪gradient K (polarSphere n ϑ), V i⟫_ℝ := fun i ↦ by
    have hline : HasDerivAt (fun θ ↦ polarSphere n (Function.update ϑ i θ)) (V i) (ϑ i) := by
      have hps := (differentiable_polarSphere n ϑ).hasFDerivAt
      rw [← Function.update_eq_self i ϑ] at hps
      have hc := hps.comp_hasDerivAt (ϑ i) (hu_d i); rw [Function.update_eq_self] at hc
      have hV_eq : V i = (fderiv ℝ (polarSphere n) ϑ) (Pi.single i 1) := hc.deriv
      rw [hV_eq]; exact hc
    have hcomp := hasDerivAt_comp_gradient
      (show DifferentiableAt ℝ K (polarSphere n (Function.update ϑ i (ϑ i))) by
        rwa [Function.update_eq_self]) hline.differentiableAt
    rw [hline.deriv, Function.update_eq_self] at hcomp
    let eOfLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n - 1) ↦ ℝ)).toContinuousLinearMap
    have hps_pi : DifferentiableAt ℝ (polarSphere n ∘ eOfLp) (WithLp.toLp 2 ϑ) :=
      (differentiable_polarSphere n ϑ).comp (WithLp.toLp 2 ϑ) eOfLp.differentiableAt
    have hK_E : DifferentiableAt ℝ 𝒦 (WithLp.toLp 2 ϑ) := hK.comp (WithLp.toLp 2 ϑ) hps_pi
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n - 1) ↦ ℝ)).symm.toContinuousLinearMap
    have hγ : HasDerivAt (fun θ ↦ WithLp.toLp 2 (Function.update ϑ i θ))
        (EuclideanSpace.single i (1 : ℝ)) (ϑ i) := by
      have hd := e.hasFDerivAt.comp_hasDerivAt (ϑ i) (hu_d i)
      rwa [show e (Pi.single i (1 : ℝ)) = EuclideanSpace.single i (1 : ℝ) by
        ext q; by_cases h : q = i <;> simp [e, EuclideanSpace.single, h]] at hd
    have hc := hasDerivAt_comp_gradient (show DifferentiableAt ℝ 𝒦
      (WithLp.toLp 2 (Function.update ϑ i (ϑ i))) by rwa [Function.update_eq_self])
      hγ.differentiableAt
    rw [hγ.deriv, PiLp.inner_apply, Finset.sum_eq_single i] at hc
    · exact (by simpa [EuclideanSpace.single, PiLp.single_apply] using hc :
        HasDerivAt _ ((gradient 𝒦 (WithLp.toLp 2 ϑ)).ofLp i) (ϑ i)).unique hcomp
    · intro j _ hji; simp [EuclideanSpace.single, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  refine ⟨fun h0 ↦ ?_, fun hspan ↦ ?_⟩
  · have hnorm1 : ‖polarSphere n ϑ‖ = 1 := norm_polarSphere (by omega) ϑ
    let g := gradient K (polarSphere n ϑ)
    let w : EuclideanSpace ℝ (Fin n) := g - ⟪polarSphere n ϑ, g⟫_ℝ • polarSphere n ϑ
    suffices hw0 : w = 0 by
      rw [sub_eq_zero] at hw0; change g ∈ ℝ ∙ polarSphere n ϑ
      rw [hw0]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hw_Θ : ⟪polarSphere n ϑ, w⟫_ℝ = 0 := by
      simp only [w, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hnorm1,
        one_pow, mul_one, sub_self]
    have hw_V : ∀ i : Fin (n - 1), ⟪V i, w⟫_ℝ = 0 := fun i ↦ by
      have h1 := inner_polarSphere_deriv_eq_zero (by omega) ϑ i; rw [real_inner_comm] at h1
      dsimp only [w]
      rw [inner_sub_right, inner_smul_right, h1, mul_zero, sub_zero, real_inner_comm, ← hV_inner i,
        h0]; rfl
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    let bVec : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 2)) := Fin.cases (polarSphere (k + 2) ϑ) V
    have hb_ind : LinearIndependent ℝ bVec := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
      rw [Fin.sum_univ_succ] at hc; simp only [bVec, Fin.cases_zero, Fin.cases_succ] at hc
      refine Fin.forall_fin_succ.mpr ⟨?_, fun i ↦ ?_⟩
      · have h := congrArg (inner ℝ (polarSphere (k + 2) ϑ)) hc
        rw [inner_zero_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          hnorm1, one_pow, mul_one, inner_sum, Finset.sum_eq_zero fun i _ ↦ by
            rw [real_inner_smul_right, inner_polarSphere_deriv_eq_zero (by omega) ϑ i, mul_zero]]
          at h
        linarith
      · have h := congrArg (inner ℝ (V i)) hc
        rw [inner_zero_right, inner_add_right, real_inner_smul_right, real_inner_comm,
          inner_polarSphere_deriv_eq_zero (by omega) ϑ i, mul_zero, zero_add, inner_sum,
          Finset.sum_eq_single i] at h
        · rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h
          have hVi : ‖V i‖ ^ 2 ≠ 0 := by
            rw [norm_sq_deriv_polarSphere_update, Finset.prod_ne_zero_iff]
            intro m _; split_ifs with hmi
            · exact pow_ne_zero 2 (hnonsing m (by omega))
            · exact one_ne_zero
          exact (mul_eq_zero.mp h).resolve_right hVi
        · intro j _ hji
          rw [real_inner_smul_right, inner_deriv_polarSphere_update_eq_zero ϑ hji.symm, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    let B := basisOfLinearIndependentOfCardEqFinrank' bVec hb_ind (by simp)
    refine ext_inner_left ℝ fun v ↦ ?_
    rw [inner_zero_right, ← B.sum_repr v, real_inner_comm, inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ by
      rw [real_inner_smul_right, real_inner_comm, coe_basisOfLinearIndependentOfCardEqFinrank']
      exact mul_eq_zero_of_right _ (Fin.cases hw_Θ hw_V j)
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
    ext i; rw [hV_inner i, PiLp.zero_apply, ← hc, real_inner_smul_left,
      inner_polarSphere_deriv_eq_zero (by omega) ϑ i, mul_zero]

end Subcase3AndDeficiency

section Subcase2iWith2ii

/-- Nonzero critical set $C = \{c \in \mathbb{R} \setminus \{0\} : f'(c) = 0\}$ (`line 664`). -/
def sigmaSetC (f : ℝ → ℝ) : Set ℝ := {c : ℝ | c ≠ 0 ∧ deriv f c = 0}

theorem sigmaSetC_def (f : ℝ → ℝ) : sigmaSetC f = {c : ℝ | c ≠ 0 ∧ deriv f c = 0} := rfl

@[simp, grind =]
theorem mem_sigmaSetC_iff (f : ℝ → ℝ) (c : ℝ) :
    c ∈ sigmaSetC f ↔ c ≠ 0 ∧ deriv f c = 0 := Iff.rfl

/-- Angular zero set $D = \{\Theta \in \mathbb{R}^n : K(\Theta) = 0\}$ (`line 664`). -/
def sigmaSetD {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {Θ | K Θ = 0}

theorem sigmaSetD_def {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ) :
    sigmaSetD K = {Θ | K Θ = 0} := rfl

@[simp, grind =]
theorem mem_sigmaSetD_iff {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ)
    (Θ : EuclideanSpace ℝ (Fin n)) : Θ ∈ sigmaSetD K ↔ K Θ = 0 := Iff.rfl

/-- Component $\Sigma_C = \{u \neq 0 : \|u\| K(\|u\|^{-1} u) \in C\}$ (`line 666`). -/
def kkSigmaC {n : ℕ} (f : ℝ → ℝ) (K : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {u | u ≠ 0 ∧ ‖u‖ * K (‖u‖⁻¹ • u) ∈ sigmaSetC f}

theorem kkSigmaC_def {n : ℕ} (f : ℝ → ℝ) (K : EuclideanSpace ℝ (Fin n) → ℝ) :
    kkSigmaC f K = {u | u ≠ 0 ∧ ‖u‖ * K (‖u‖⁻¹ • u) ∈ sigmaSetC f} := rfl

@[simp, grind =]
theorem mem_kkSigmaC_iff {n : ℕ} (f : ℝ → ℝ) (K : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ kkSigmaC f K ↔ u ≠ 0 ∧ ‖u‖ * K (‖u‖⁻¹ • u) ∈ sigmaSetC f := Iff.rfl

/-- Component $\Sigma_D = \{u \neq 0 : \|u\|^{-1} u \in D\}$ (`line 665`). -/
def kkSigmaD {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | u ≠ 0 ∧ ‖u‖⁻¹ • u ∈ sigmaSetD K}

theorem kkSigmaD_def {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ) :
    kkSigmaD K = {u | u ≠ 0 ∧ ‖u‖⁻¹ • u ∈ sigmaSetD K} := rfl

@[simp, grind =]
theorem mem_kkSigmaD_iff {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ kkSigmaD K ↔ u ≠ 0 ∧ ‖u‖⁻¹ • u ∈ sigmaSetD K := Iff.rfl

/-- **Decomposition $\Sigma \setminus \{0\} = \Sigma_C \cup \Sigma_D$ (`line 666`)**. -/
theorem kkSigma_diff_zero_eq_union {n : ℕ} {f : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : ∀ u ≠ 0, DifferentiableAt ℝ K (‖u‖⁻¹ • u))
    (hf : ∀ u ≠ 0, DifferentiableAt ℝ f (‖u‖ * K (‖u‖⁻¹ • u))) :
    kkSigma (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) \ {0} = kkSigmaC f K ∪ kkSigmaD K := by
  ext u
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union, mem_kkSigmaC_iff,
    mem_kkSigmaD_iff, mem_sigmaSetC_iff, mem_sigmaSetD_iff]
  refine ⟨fun ⟨hSig, hu⟩ ↦ ?_, ?_⟩
  · rcases (mem_kkSigma_comp_radialWeighted_iff hu (hK u hu) (hf u hu)).mp hSig with hK0 | hf0
    · exact Or.inr ⟨hu, hK0⟩
    · by_cases hK0 : K (‖u‖⁻¹ • u) = 0
      · exact Or.inr ⟨hu, hK0⟩
      · exact Or.inl ⟨hu, ⟨mul_ne_zero (norm_ne_zero_iff.mpr hu) hK0, hf0⟩⟩
  · rintro (⟨hu, ⟨_, hf0⟩⟩ | ⟨hu, hK0⟩)
    · exact ⟨(mem_kkSigma_comp_radialWeighted_iff hu (hK u hu) (hf u hu)).mpr (Or.inr hf0), hu⟩
    · exact ⟨(mem_kkSigma_comp_radialWeighted_iff hu (hK u hu) (hf u hu)).mpr (Or.inl hK0), hu⟩

/-- **Disjointness $\Sigma_C \cap \Sigma_D = \emptyset$ (`line 666`)**. -/
theorem disjoint_kkSigmaC_kkSigmaD {n : ℕ} (f : ℝ → ℝ) (K : EuclideanSpace ℝ (Fin n) → ℝ) :
    Disjoint (kkSigmaC f K) (kkSigmaD K) :=
  Set.disjoint_left.mpr fun _ ⟨_, hzc, _⟩ ⟨_, hK0⟩ ↦
    hzc (by rw [(mem_sigmaSetD_iff K _).mp hK0, mul_zero])

/-- **Unboundedness of $\Sigma_D$ (`line 665`)**: if $K(\Theta_d) = 0$ with $\|\Theta_d\| = 1$,
then $\Sigma_D$ is unbounded. -/
theorem not_isBounded_kkSigmaD {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ_d : EuclideanSpace ℝ (Fin n)} (hΘ : ‖Θ_d‖ = 1) (hK0 : K Θ_d = 0) :
    ¬ Bornology.IsBounded (kkSigmaD K) := fun hb ↦ by
  obtain ⟨C, hC⟩ := hb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let r : ℝ := max C 0 + 1
  have hr_pos : 0 < r := by linarith [le_max_right C 0]
  have hunit : ‖r • Θ_d‖⁻¹ • (r • Θ_d) = Θ_d := by
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hΘ, mul_one, smul_smul,
      inv_mul_cancel₀ hr_pos.ne', one_smul]
  have hle := hC (⟨smul_ne_zero hr_pos.ne' (norm_ne_zero_iff.mp (by linarith)),
    by simp [hunit, hK0]⟩ : r • Θ_d ∈ kkSigmaD K)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le, hΘ,
    mul_one] at hle
  linarith [le_max_left C 0]

/-- **Divergence of $r$ along $r K(\Theta) = c \neq 0$ as $K(\Theta) \to 0$ (`line 667`)**. -/
theorem tendsto_norm_rad_atTop_of_mul_eq {ι : Type*} {l : Filter ι} {r k : ι → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hr_pos : ∀ i, 0 < r i) (heq : ∀ i, r i * k i = c) (hk0 : Tendsto k l (𝓝 0)) :
    Tendsto r l atTop := by
  have hk_abs : Tendsto (fun i ↦ |k i|) l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using hk0.abs, Eventually.of_forall fun i ↦ abs_pos.mpr fun h0 ↦
      hc (by have h := heq i; rw [h0, mul_zero] at h; exact h.symm)⟩
  refine ((tendsto_inv_nhdsGT_zero.comp hk_abs).const_mul_atTop (abs_pos.mpr hc)).congr fun i ↦ ?_
  have habs := congrArg abs (heq i); rw [abs_mul, abs_of_pos (hr_pos i)] at habs
  have hki_ne : |k i| ≠ 0 := fun h0 ↦ hc (by simpa [h0] using habs.symm)
  change |c| * |k i|⁻¹ = r i; rw [← habs, mul_assoc, mul_inv_cancel₀ hki_ne, mul_one]

/-- **Unboundedness of $\Sigma_C$ (`line 667`)**. -/
theorem not_isBounded_kkSigmaC_of_tendsto_zero {n : ℕ} {f : ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {uSeq : ℕ → EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hc : c ∈ sigmaSetC f) (hmem : ∀ m, uSeq m ∈ kkSigmaC f K)
    (hz_eq : ∀ m, ‖uSeq m‖ * K (‖uSeq m‖⁻¹ • uSeq m) = c)
    (hk0 : Tendsto (fun m ↦ K (‖uSeq m‖⁻¹ • uSeq m)) atTop (𝓝 0)) :
    ¬ Bornology.IsBounded (kkSigmaC f K) := fun hb ↦ by
  have htop := tendsto_norm_rad_atTop_of_mul_eq hc.1 (fun m ↦ norm_pos_iff.mpr (hmem m).1) hz_eq hk0
  obtain ⟨C, hC⟩ := hb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp htop (max C 0 + 1))
  have hm := hN N le_rfl; have hle := hC (hmem N)
  rw [Metric.mem_closedBall, dist_zero_right] at hle; linarith [le_max_left C 0]

/-- **Unboundedness of initial data on $[\alpha_c, \alpha_d)$ (`lines 669–674`)**. -/
theorem unbounded_init_on_Ico_of_mem_sigmaSetC {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : ℝ → EuclideanSpace ℝ (Fin n)} {α_c α_d z_min : ℝ} (hα : α_c < α_d) (hz_min : 0 < z_min)
    (hu_ne : ∀ α ∈ Set.Ico α_c α_d, u₀ α ≠ 0)
    (hz_low : ∀ α ∈ Set.Ico α_c α_d, z_min ≤ |‖u₀ α‖ * K (‖u₀ α‖⁻¹ • u₀ α)|)
    (hK_tendsto : Tendsto (fun α ↦ K (‖u₀ α‖⁻¹ • u₀ α)) (𝓝[<] α_d) (𝓝 0)) :
    Tendsto (fun α ↦ ‖u₀ α‖) (𝓝[<] α_d) atTop ∧
      ¬ Bornology.IsBounded (u₀ '' Set.Ico α_c α_d) := by
  have hIco : Set.Ico α_c α_d ∈ 𝓝[<] α_d := Ico_mem_nhdsLT hα
  have htop : Tendsto (fun α ↦ ‖u₀ α‖) (𝓝[<] α_d) atTop := tendsto_atTop.mpr fun B ↦ by
    let M : ℝ := max B 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    filter_upwards [hIco, Metric.tendsto_nhds.mp hK_tendsto (z_min / M) (div_pos hz_min hM_pos)]
      with α hα_mem hK_lt
    rw [Real.dist_eq, sub_zero] at hK_lt
    have hlow := hz_low α hα_mem
    rw [abs_mul, abs_of_pos (norm_pos_iff.mpr (hu_ne α hα_mem))] at hlow
    have h1 := hlow.trans_lt (mul_lt_mul_of_pos_left hK_lt (norm_pos_iff.mpr (hu_ne α hα_mem)))
    have h2 : 1 < ‖u₀ α‖ / M := by
      have : z_min < (‖u₀ α‖ / M) * z_min := by
        linarith [show ‖u₀ α‖ * (z_min / M) = (‖u₀ α‖ / M) * z_min by ring]
      nlinarith
    exact (le_max_left B 1).trans ((one_lt_div hM_pos).mp h2).le
  refine ⟨htop, fun hb ↦ ?_⟩
  obtain ⟨C, hC⟩ := hb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨α, hα1, hα2⟩ := ((tendsto_atTop.mp htop (max C 0 + 1)).and hIco).exists
  have hle := hC ⟨α, hα2, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hle; linarith [le_max_left C 0]

end Subcase2iWith2ii

section Witnesses

/-- **Concrete Subcase 2i blowup witness (`CharacteristicScaling.witnessSol`)**:
for $n = 2$, $f(z) = z$, $K(\Theta) = \Theta_0$, `witnessSol (t, 0) = (1 - 4 t)^{-1/2} !₂[0, 1]`
blows up at $t^* = 1/4$. -/
theorem subcase2i_witnessSol :
    let K : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ v 0
    let z : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)
    K (unitTheta witnessSol (0, 0)) = 0 ∧ deriv (fun y ↦ z (witnessSol (0, y))) 0 = -2 ∧
      (∀ t : ℝ, t < 1 / 4 → witnessSol (t, 0) = (1 - 4 * t) ^ (-(1 / 2 : ℝ)) • witnessSol (0, 0)) ∧
      Tendsto (fun t ↦ rad witnessSol (t, 0)) (𝓝[<] (1 / 4 : ℝ)) atTop := by
  intro K z
  have hz_eq : ∀ p : ℝ × ℝ, z (witnessSol p) = witnessSol p 0 := fun p ↦ by
    dsimp only [z, K]
    by_cases hp : witnessSol p = 0
    · rw [hp]; simp
    · rw [PiLp.smul_apply, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp), one_mul]
  have hpos : ∀ t : ℝ, t < 1 / 4 → 0 < 1 - 4 * t := fun t ht ↦ by linarith
  have h1 : Tendsto (fun t : ℝ ↦ 1 - 4 * t) (𝓝[<] (1 / 4 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hc : Tendsto (fun t : ℝ ↦ 1 - 4 * t) (𝓝 (1 / 4 : ℝ)) (𝓝 (1 - 4 * (1 / 4 : ℝ))) :=
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.tendsto
      rw [show (1 - 4 * (1 / 4 : ℝ) : ℝ) = 0 by norm_num] at hc
      exact hc.mono_left nhdsWithin_le_nhds,
      eventually_of_mem self_mem_nhdsWithin fun t ht ↦ hpos t ht⟩
  have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨(Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq
      (by rw [Real.sqrt_zero]),
     eventually_of_mem self_mem_nhdsWithin fun _ (hs : 0 < _) ↦ Real.sqrt_pos.mpr hs⟩
  have h2 : Tendsto (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hsqrt).congr' (eventually_of_mem self_mem_nhdsWithin
      fun s (hs : 0 < s) ↦ by
        change (Real.sqrt s)⁻¹ = s ^ (-(1 / 2 : ℝ)); rw [Real.sqrt_eq_rpow, Real.rpow_neg hs.le])
  refine ⟨by simp [K, unitTheta_apply, witnessSol_apply],
    by rw [show (fun y ↦ z (witnessSol (0, y))) = fun y ↦ -2 * y from
      funext fun y ↦ by rw [hz_eq]; simp [witnessSol_apply]]; simp,
    fun t _ ↦ by ext j; fin_cases j <;> simp [witnessSol_apply],
    (h2.comp h1).congr' (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
      change (1 - 4 * t) ^ (-(1 / 2 : ℝ)) = rad witnessSol (t, 0)
      rw [rad_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [witnessSol_apply, Real.sqrt_sq (Real.rpow_pos_of_pos (hpos t ht) _).le])⟩

/-- **Concrete Subcase 2i with 2ii witness (`lines 664–674`)**: for $n = 2$, $f(z) = (z - 1)^2$,
$K(\Theta) = \Theta_0$: $1 \in C$, $!₂[0, 1] \in D$, $\Sigma_C$ and $\Sigma_D$ are disjoint and
unbounded. -/
theorem subcase2i_with_2ii_witness :
    let f : ℝ → ℝ := fun z ↦ (z - 1) ^ 2
    let K : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ v 0
    (1 : ℝ) ∈ sigmaSetC f ∧ (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ sigmaSetD K ∧
      Disjoint (kkSigmaC f K) (kkSigmaD K) ∧ ¬ Bornology.IsBounded (kkSigmaD K) ∧
      ¬ Bornology.IsBounded (kkSigmaC f K) := by
  intro f K
  have hf1 : (1 : ℝ) ∈ sigmaSetC f := ⟨one_ne_zero, by
    have hd : HasDerivAt f (2 * (1 - 1) ^ (2 - 1) * 1) 1 :=
      ((hasDerivAt_id (1 : ℝ)).sub_const 1).pow 2
    rw [hd.deriv]; norm_num⟩
  have hD0 : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ sigmaSetD K := by simp [K]
  have hnorm_e1 : ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
  let uSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun m ↦ !₂[1, (m : ℝ) + 1]
  have hu_ne : ∀ m : ℕ, uSeq m ≠ 0 := fun m h0 ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [uSeq] at h
  have hz_eq : ∀ m : ℕ, ‖uSeq m‖ * K (‖uSeq m‖⁻¹ • uSeq m) = 1 := fun m ↦ by
    dsimp only [K]; rw [PiLp.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hu_ne m)), one_mul]; simp [uSeq]
  have hk0 : Tendsto (fun m : ℕ ↦ K (‖uSeq m‖⁻¹ • uSeq m)) atTop (𝓝 0) := by
    rw [show (fun m : ℕ ↦ K (‖uSeq m‖⁻¹ • uSeq m)) = fun m : ℕ ↦ ‖uSeq m‖⁻¹ from
      funext fun m ↦ by simp [K, uSeq]]
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun m : ℕ ↦ ?_)
      tendsto_natCast_atTop_atTop)
    have hsq : ((m : ℝ) + 1) ^ 2 ≤ ‖uSeq m‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [uSeq]
    nlinarith [norm_nonneg (uSeq m), Nat.cast_nonneg (α := ℝ) m]
  exact ⟨hf1, hD0, disjoint_kkSigmaC_kkSigmaD f K, not_isBounded_kkSigmaD hnorm_e1 hD0,
    not_isBounded_kkSigmaC_of_tendsto_zero hf1 (fun m ↦ ⟨hu_ne m, by rw [hz_eq m]; exact hf1⟩)
      hz_eq hk0⟩

/-- **Classical-solution counterexample for `lines 501, 566 (\re{zx}), 606 (\re{nontrivialblow})`**:
on the `C²` classical solution `witnessSol` (`n = 2`, $f(z) = z$, $K(\Theta) = \Theta_0$) at the
$\sigma$-characteristic point `(0, 0)` where $K(\Theta_0(0)) = 0$ and $z_0'(0) = -2 \neq 0$,
$D_\mu(z_x^{-1}) = D_\lambda(z_x^{-1}) = 2$, whereas the printed formulas $\mu_0'(0)$ and
$2 f'(0) z_0'(0)$ evaluate to $-4 \neq 2$. -/
theorem erratum_zx_nontrivialblow_counterexample :
    let f : ℝ → ℝ := id
    let K : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ v 0
    let z : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ * K (‖y‖⁻¹ • y)
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ f (z y)
    IsClassicalKKSol φ witnessSol witnessDomain ∧
      ContDiffOn ℝ 2 witnessSol witnessDomain ∧
      (∀ p ∈ witnessDomain, witnessSol p ≠ 0) ∧
      (0, 0) ∈ witnessDomain ∧ K (unitTheta witnessSol (0, 0)) = 0 ∧
      deriv (fun y ↦ z (witnessSol (0, y))) 0 = -2 ∧
      deriv (fun y ↦ kkMu φ (witnessSol (0, y))) 0 = -4 ∧
      2 * deriv f 0 * deriv (fun y ↦ z (witnessSol (0, y))) 0 = -4 ∧
      dirDeriv (fun p ↦ kkMu φ (witnessSol p))
        (fun p ↦ (deriv (fun y ↦ z (witnessSol (p.1, y))) p.2)⁻¹) 0 0 = 2 ∧
      dirDeriv (fun p ↦ kkLambda φ (witnessSol p))
        (fun p ↦ (deriv (fun y ↦ z (witnessSol (p.1, y))) p.2)⁻¹) 0 0 = 2 ∧
      dirDeriv (fun p ↦ kkMu φ (witnessSol p))
        (fun p ↦ (deriv (fun y ↦ z (witnessSol (p.1, y))) p.2)⁻¹) 0 0 ≠
        deriv (fun y ↦ kkMu φ (witnessSol (0, y))) 0 ∧
      dirDeriv (fun p ↦ kkLambda φ (witnessSol p))
        (fun p ↦ (deriv (fun y ↦ z (witnessSol (p.1, y))) p.2)⁻¹) 0 0 ≠
        2 * deriv f 0 * deriv (fun y ↦ z (witnessSol (0, y))) 0 := by
  intro f K z φ
  have hz_eq : ∀ y : EuclideanSpace ℝ (Fin 2), z y = y 0 := fun y ↦ by
    dsimp only [z, K]
    by_cases hy : y = 0
    · simp [hy]
    · rw [PiLp.smul_apply, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_mul]
  have hφ_eq : φ = witnessFlux := funext fun y ↦ by
    dsimp only [φ, f, id_eq]; rw [hz_eq, witnessFlux_apply]
  have hsol : IsClassicalKKSol φ witnessSol witnessDomain := hφ_eq ▸ isClassicalKKSol_witnessSol
  have hK_c : ∀ p ∈ witnessDomain, ContDiffAt ℝ 2 K (unitTheta witnessSol p) := fun _ _ ↦
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).contDiff.contDiffAt
  have hf_c : ∀ p ∈ witnessDomain,
      ContDiffAt ℝ 2 f (rad witnessSol p * K (unitTheta witnessSol p)) := fun _ _ ↦ contDiffAt_id
  have hK0 : K (unitTheta witnessSol (0, 0)) = 0 := by simp [K, unitTheta_apply, witnessSol_apply]
  have hzx_fn : ∀ t x : ℝ, deriv (fun y ↦ z (witnessSol (t, y))) x = -2 / (1 - 4 * t) :=
    fun t x ↦ by
      rw [show (fun y ↦ z (witnessSol (t, y))) = fun y ↦ -2 * y / (1 - 4 * t) from
        funext fun y ↦ by rw [hz_eq]; simp [witnessSol_apply]]
      exact (((hasDerivAt_id x).const_mul (-2)).div_const (1 - 4 * t) |>.deriv).trans (by ring)
  have hzx0 : deriv (fun y ↦ z (witnessSol (0, y))) 0 = -2 := by rw [hzx_fn]; norm_num
  have hμ_fn : ∀ p ∈ witnessDomain, kkMu φ (witnessSol p) = -4 * p.2 / (1 - 4 * p.1) :=
    fun p hp ↦ by
      have hin := inner_self_gradient_comp_radialWeighted (f := f) (K := K) (witnessSol_ne_zero hp)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.differentiableAt
        differentiableAt_id
      dsimp only [φ] at *; rw [kkMu_def, hin]
      rw [show deriv f (‖witnessSol p‖ * K (‖witnessSol p‖⁻¹ • witnessSol p)) = 1 from deriv_id _,
        one_mul, show ‖witnessSol p‖ * K (‖witnessSol p‖⁻¹ • witnessSol p) = z (witnessSol p)
          from rfl, show f (z (witnessSol p)) = z (witnessSol p) from rfl, hz_eq, witnessSol_apply]
      simp only [Matrix.cons_val_zero]; ring
  have hmem_t : ∀ t : ℝ, t ≤ 0 → (t, (0 : ℝ)) ∈ witnessDomain := fun t ht ↦ by
    rw [mem_witnessDomain_iff]; dsimp only; linarith [ht]
  have h2i := subcase2i_along_sigma isOpen_witnessDomain contDiffOn_witnessSol
    (fun _ hp ↦ witnessSol_ne_zero hp) hK_c hf_c hsol (convex_Iic (0 : ℝ))
    (Set.mem_Iic.mpr le_rfl) hmem_t
    (fun t (ht : t ≤ 0) ↦ by
      have h0μ : kkMu (fun y ↦ f (‖y‖ * K (‖y‖⁻¹ • y))) (witnessSol (t, 0)) = 0 := by
        change kkMu φ (witnessSol (t, 0)) = 0; rw [hμ_fn (t, 0) (hmem_t t ht)]; norm_num
      rw [h0μ]; exact hasDerivWithinAt_const t (Set.Iic 0) 0) hK0
  have h2f0 : 2 * deriv f 0 * deriv (fun y ↦ z (witnessSol (0, y))) 0 = -4 := by
    rw [hzx0, show deriv f 0 = 1 from deriv_id 0]; norm_num
  have hμx0 : deriv (fun y ↦ kkMu φ (witnessSol (0, y))) 0 = -4 := by
    have h1 := h2i.2.2.1; dsimp only at h1 ⊢; exact h1.trans h2f0
  have hDlam : dirDeriv (fun p ↦ kkLambda φ (witnessSol p))
      (fun p ↦ (deriv (fun y ↦ z (witnessSol (p.1, y))) p.2)⁻¹) 0 0 = 2 := by
    have h := (h2i.2.2.2 0 (Set.mem_Iic.mpr le_rfl)).2.2.2.2.2.2
      (by dsimp only [z]; rw [hzx0]; norm_num)
    dsimp only at h; rwa [show deriv f 0 = 1 from deriv_id 0, mul_one] at h
  have hDmu : dirDeriv (fun p ↦ kkMu φ (witnessSol p))
      (fun p ↦ (deriv (fun y ↦ z (witnessSol (p.1, y))) p.2)⁻¹) 0 0 = 2 := by
    have hrep := (dirDeriv_kkMu_inv_deriv_z_eq_repaired isOpen_witnessDomain contDiffOn_witnessSol
      (fun _ hp ↦ witnessSol_ne_zero hp) hK_c hf_c hsol (by simp : (0, 0) ∈ witnessDomain)
      (by change deriv (fun y ↦ z (witnessSol (0, y))) 0 ≠ 0; rw [hzx0]; norm_num)).2
    dsimp only at hrep
    rw [show ‖witnessSol (0, 0)‖ * K (‖witnessSol (0, 0)‖⁻¹ • witnessSol (0, 0)) = 0 by
      change z (witnessSol (0, 0)) = 0; rw [hz_eq]; simp [witnessSol_apply]] at hrep
    rwa [zero_mul, add_zero, show deriv f 0 = 1 from deriv_id 0, mul_one] at hrep
  exact ⟨hsol, contDiffOn_witnessSol, fun _ hp ↦ witnessSol_ne_zero hp, by simp, hK0, hzx0, hμx0,
    h2f0, hDmu, hDlam, by rw [hDmu, hμx0]; norm_num, by rw [hDlam, h2f0]; norm_num⟩

end Witnesses

end Papers.arxiv_2607_28860
