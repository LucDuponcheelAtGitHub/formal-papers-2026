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
public import Papers.arxiv_2607_28860.PolarDecomposition

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Characteristic Scaling Laws and Invariance Along Characteristics

Formalization of Lemma `\re{link}`
($D_\lambda(r^{-1}|\Theta_x|) = 0 = D_\lambda(r^{-1}|\vartheta_x|)$),
constancy of invariants along $C^1$ characteristic curves, and a concrete non-degenerate
$n = 2$ classical Keyfitz–Kranzer solution witness from Section 2 of Ralph Saxton and Katarzyna
Saxton, *Some remarks on structured Keyfitz-Kranzer systems* (`arXiv:2607.28860`,
`Ohio-finref4.tex`, lines 281–293).

## Main declarations

- `dirDerivVec_inv_smul_deriv_space_eq_zero`, `dirDeriv_inv_mul_norm_deriv_space_eq_zero`,
  `dirDerivVec_inv_smul_deriv_angles_eq_zero`,
  `dirDeriv_inv_mul_norm_deriv_angles_eq_zero`: characteristic conservation laws for
  $r^{-1} \Theta_x$, $r^{-1} \|\Theta_x\|$, $r^{-1} \vartheta_x$, and $r^{-1} \|\vartheta_x\|$
  (Lemma `\re{link}`).
- `hasDerivWithinAtVec_along_characteristic`, `hasDerivWithinAt_along_characteristic`,
  `const_along_characteristicVec_within`, `const_along_characteristic_within`,
  `const_along_characteristic`, `const_along_characteristicVec`: constancy along $C^1$
  characteristic curves.
- `witnessFlux`, `witnessSol`, `witnessDomain`, `isClassicalKKSol_witnessSol`,
  `dirDerivVec_unitTheta_witnessSol`, `dirDeriv_eigenvalueMu_witnessSol`,
  `dirDerivVec_link_witnessSol`, `dirDeriv_link_witnessSol`: concrete $n = 2$ witness verifying
  all Section 2 invariants.

## Source correspondence

- `Ohio-finref4.tex`, Section 2 (lines 281–293, Lemma `\re{link}`).

## Formalization Notes

None for this module. Routine regularity hypotheses made explicit in Lean: $\Theta_x \neq 0$
(respectively $\vartheta_x \neq 0$) for differentiability of the norm in Lemma `\re{link}`.
-/

@[expose] public section

noncomputable section

open Filter Metric Topology RealInnerProductSpace

namespace Papers.arxiv_2607_28860

section Helpers

private lemma hasDerivAt_euclidean_iff' {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {τ : ℝ} :
    HasDerivAt γ v τ ↔ ∀ j : Fin n, HasDerivAt (fun s ↦ γ s j) (v j) τ :=
  ⟨fun h j ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt τ h,
    fun h ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
      τ (hasDerivAt_pi.mpr h)⟩

private lemma deriv_pi_apply' {m : ℕ} {f : ℝ → (Fin m → ℝ)} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin m) : deriv f x i = deriv (fun t ↦ f t i) x :=
  ((hasDerivAt_pi.mp hf.hasDerivAt) i).deriv.symm

private lemma slice_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    {t x : ℝ} (htx : (t, x) ∈ U) :
    DifferentiableAt ℝ (fun s ↦ F (s, x)) t ∧ DifferentiableAt ℝ (fun y ↦ F (t, y)) x := by
  have hF_at := (hF.contDiffAt (hU.mem_nhds htx)).differentiableAt two_ne_zero
  exact ⟨hF_at.comp t ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const x)),
    hF_at.comp x ((differentiableAt_const t).prodMk (differentiableAt_id (𝕜 := ℝ)))⟩

private lemma nhds_slice_mem {U : Set (ℝ × ℝ)} (hU : IsOpen U) {t x : ℝ} (htx : (t, x) ∈ U) :
    (∀ᶠ s in 𝓝 t, (s, x) ∈ U) ∧ (∀ᶠ y in 𝓝 x, (t, y) ∈ U) :=
  ⟨((continuousAt_id : ContinuousAt (id : ℝ → ℝ) t).prodMk
      continuousAt_const).preimage_mem_nhds (hU.mem_nhds htx),
    (continuousAt_const.prodMk
      (continuousAt_id : ContinuousAt (id : ℝ → ℝ) x)).preimage_mem_nhds (hU.mem_nhds htx)⟩

private lemma hasDerivAt_fderiv_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    {t x : ℝ} (htx : (t, x) ∈ U) :
    HasDerivAt (fun y ↦ deriv (fun s ↦ F (s, y)) t)
        (fderiv ℝ (fderiv ℝ F) (t, x) (0, 1) (1, 0)) x ∧
      HasDerivAt (fun s ↦ deriv (fun y ↦ F (s, y)) x)
        (fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (0, 1)) t ∧
      HasDerivAt (fun y ↦ deriv (fun z ↦ F (t, z)) y)
        (fderiv ℝ (fderiv ℝ F) (t, x) (0, 1) (0, 1)) x := by
  have hF2 : ContDiffAt ℝ 2 F (t, x) := hF.contDiffAt (hU.mem_nhds htx)
  have hdiff_F2 : DifferentiableAt ℝ (fderiv ℝ F) (t, x) :=
    (hF2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  obtain ⟨hs_U, hy_U⟩ := nhds_slice_mem hU htx
  have hdy := hy_U.mono fun _ hy ↦ (hF.contDiffAt (hU.mem_nhds hy)).differentiableAt two_ne_zero
  have hds := hs_U.mono fun _ hs ↦ (hF.contDiffAt (hU.mem_nhds hs)).differentiableAt two_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · exact (TauCeti.hasDerivAt_fderiv_apply_snd hdiff_F2 (1, 0)).congr_of_eventuallyEq
      (hdy.mono fun _ hy ↦ (TauCeti.fderiv_apply_mk_one_zero hy).symm)
  · exact (TauCeti.hasDerivAt_fderiv_apply_fst hdiff_F2 (0, 1)).congr_of_eventuallyEq
      (hds.mono fun _ hs ↦ (TauCeti.hasDerivAt_slice_right hs).deriv)
  · exact (TauCeti.hasDerivAt_fderiv_apply_snd hdiff_F2 (0, 1)).congr_of_eventuallyEq
      (hdy.mono fun _ hy ↦ (TauCeti.hasDerivAt_slice_right hy).deriv)

private lemma deriv_fun_smul'' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ} {F : ℝ → E} {x : ℝ} (hg : DifferentiableAt ℝ g x) (hF : DifferentiableAt ℝ F x) :
    deriv (fun t ↦ g t • F t) x = deriv g x • F x + g x • deriv F x := by
  have hd := (hg.hasDerivAt.fun_smul hF.hasDerivAt).deriv; rwa [add_comm] at hd

end Helpers

section CharacteristicScalingAndInvariance

/-- **Vector characteristic scaling law** (Lemma `\re{link}` left): on open `U ∋ (t, x)`, if
`r > 0`, `r, φ, Θ` are `C²` on `U`, $r_t + (\phi r)_x = 0$, and $\Theta_t + \phi \Theta_x = 0$,
then $D_\phi (r^{-1} \Theta_x) = 0$ at `(t, x)`. -/
theorem dirDerivVec_inv_smul_deriv_space_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set (ℝ × ℝ)} (hU : IsOpen U) {t x : ℝ} (htx : (t, x) ∈ U)
    {r φ : ℝ × ℝ → ℝ} {Θ : ℝ × ℝ → E}
    (hr_pos : ∀ p ∈ U, 0 < r p) (hr : ContDiffOn ℝ 2 r U)
    (hφ : ContDiffOn ℝ 2 φ U) (hΘ : ContDiffOn ℝ 2 Θ U)
    (hKKa : ∀ p ∈ U,
      deriv (fun s ↦ r (s, p.2)) p.1 + deriv (fun y ↦ φ (p.1, y) * r (p.1, y)) p.2 = 0)
    (hKKb : ∀ p ∈ U,
      deriv (fun s ↦ Θ (s, p.2)) p.1 + φ p • deriv (fun y ↦ Θ (p.1, y)) p.2 = 0) :
    dirDerivVec φ (fun p ↦ (r p)⁻¹ • deriv (fun y ↦ Θ (p.1, y)) p.2) t x = 0 := by
  obtain ⟨hrt, hrx⟩ := slice_differentiableAt hU hr htx
  obtain ⟨_, hφx⟩ := slice_differentiableAt hU hφ htx
  obtain ⟨hΘtx, hΘxt, hΘxx⟩ := hasDerivAt_fderiv_slice hU hΘ htx
  have hsymm :
      fderiv ℝ (fderiv ℝ Θ) (t, x) (0, 1) (1, 0) = fderiv ℝ (fderiv ℝ Θ) (t, x) (1, 0) (0, 1) :=
    ((hΘ.contDiffAt (hU.mem_nhds htx)).isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hdiff_y : HasDerivAt
      (fun y ↦ deriv (fun s ↦ Θ (s, y)) t + φ (t, y) • deriv (fun z ↦ Θ (t, z)) y)
      (fderiv ℝ (fderiv ℝ Θ) (t, x) (0, 1) (1, 0) +
        (deriv (fun y ↦ φ (t, y)) x • deriv (fun z ↦ Θ (t, z)) x +
          φ (t, x) • fderiv ℝ (fderiv ℝ Θ) (t, x) (0, 1) (0, 1))) x := by
    convert hΘtx.fun_add (hφx.hasDerivAt.fun_smul hΘxx) using 1
    rw [add_comm (φ (t, x) • _)]
  have h0_eq :
      fderiv ℝ (fderiv ℝ Θ) (t, x) (0, 1) (1, 0) +
        (deriv (fun y ↦ φ (t, y)) x • deriv (fun z ↦ Θ (t, z)) x +
          φ (t, x) • fderiv ℝ (fderiv ℝ Θ) (t, x) (0, 1) (0, 1)) = 0 :=
    hdiff_y.unique ((hasDerivAt_const x 0).congr_of_eventuallyEq
      ((nhds_slice_mem hU htx).2.mono fun y hy ↦ hKKb (t, y) hy))
  have hDΘx : dirDerivVec φ (fun p ↦ deriv (fun y ↦ Θ (p.1, y)) p.2) t x =
      -(deriv (fun y ↦ φ (t, y)) x • deriv (fun z ↦ Θ (t, z)) x) := by
    rw [dirDerivVec_apply, hΘxt.deriv, hΘxx.deriv, ← hsymm]
    rw [add_comm (deriv (fun y ↦ φ (t, y)) x • deriv (fun z ↦ Θ (t, z)) x), ← add_assoc] at h0_eq
    exact eq_neg_of_add_eq_zero_left h0_eq
  have hDr : dirDeriv φ r t x = -r (t, x) * deriv (fun y ↦ φ (t, y)) x := by
    have h1 := hKKa (t, x) htx; rw [deriv_fun_mul hφx hrx] at h1; rw [dirDeriv_apply]; linarith
  have hDinv : dirDeriv φ (fun p ↦ (r p)⁻¹) t x =
      (r (t, x))⁻¹ * deriv (fun y ↦ φ (t, y)) x := by
    have h1 : deriv (fun s ↦ (r (s, x))⁻¹) t = -(r (t, x) ^ 2)⁻¹ * deriv (fun s ↦ r (s, x)) t := by
      rw [(hrt.hasDerivAt.fun_inv (hr_pos _ htx).ne').deriv]; ring
    have h2 : deriv (fun y ↦ (r (t, y))⁻¹) x = -(r (t, x) ^ 2)⁻¹ * deriv (fun y ↦ r (t, y)) x := by
      rw [(hrx.hasDerivAt.fun_inv (hr_pos _ htx).ne').deriv]; ring
    rw [dirDeriv_apply, h1, h2,
      show -(r (t, x) ^ 2)⁻¹ * deriv (fun s ↦ r (s, x)) t +
        φ (t, x) * (-(r (t, x) ^ 2)⁻¹ * deriv (fun y ↦ r (t, y)) x) =
        -(r (t, x) ^ 2)⁻¹ * dirDeriv φ r t x by rw [dirDeriv_apply]; ring, hDr]
    have hrne : r (t, x) ≠ 0 := (hr_pos _ htx).ne'
    field_simp
  rw [dirDerivVec_smul (hrt.inv (hr_pos _ htx).ne') (hrx.inv (hr_pos _ htx).ne')
    hΘxt.differentiableAt hΘxx.differentiableAt, hDinv, hDΘx]
  simp only [smul_neg, smul_smul, mul_comm (r (t, x))⁻¹ (deriv (fun y ↦ φ (t, y)) x),
    add_neg_cancel]

/-- **Norm characteristic scaling law** (Lemma `\re{link}` left): under the hypotheses of
`dirDerivVec_inv_smul_deriv_space_eq_zero`, if `Θ_x (t, x) ≠ 0`, then
$D_\phi (r^{-1} \|\Theta_x\|) = 0$ at `(t, x)`. -/
theorem dirDeriv_inv_mul_norm_deriv_space_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : Set (ℝ × ℝ)} (hU : IsOpen U) {t x : ℝ} (htx : (t, x) ∈ U)
    {r φ : ℝ × ℝ → ℝ} {Θ : ℝ × ℝ → E}
    (hr_pos : ∀ p ∈ U, 0 < r p) (hr : ContDiffOn ℝ 2 r U)
    (hφ : ContDiffOn ℝ 2 φ U) (hΘ : ContDiffOn ℝ 2 Θ U)
    (hKKa : ∀ p ∈ U,
      deriv (fun s ↦ r (s, p.2)) p.1 + deriv (fun y ↦ φ (p.1, y) * r (p.1, y)) p.2 = 0)
    (hKKb : ∀ p ∈ U,
      deriv (fun s ↦ Θ (s, p.2)) p.1 + φ p • deriv (fun y ↦ Θ (p.1, y)) p.2 = 0)
    (hΘx_ne : deriv (fun y ↦ Θ (t, y)) x ≠ 0) :
    dirDeriv φ (fun p ↦ (r p)⁻¹ * ‖deriv (fun y ↦ Θ (p.1, y)) p.2‖) t x = 0 := by
  let W : ℝ × ℝ → E := fun p ↦ (r p)⁻¹ • deriv (fun y ↦ Θ (p.1, y)) p.2
  obtain ⟨hrt, hrx⟩ := slice_differentiableAt hU hr htx
  obtain ⟨_, hΘxt, hΘxx⟩ := hasDerivAt_fderiv_slice hU hΘ htx
  have hnorm_dir := dirDeriv_norm_eq_zero_of_dirDerivVec_eq_zero (W := W)
    ((hrt.inv (hr_pos _ htx).ne').fun_smul hΘxt.differentiableAt)
    ((hrx.inv (hr_pos _ htx).ne').fun_smul hΘxx.differentiableAt)
    (smul_ne_zero (inv_ne_zero (hr_pos _ htx).ne') hΘx_ne)
    (dirDerivVec_inv_smul_deriv_space_eq_zero hU htx hr_pos hr hφ hΘ hKKa hKKb)
  have hev_t : (fun s ↦ (r (s, x))⁻¹ * ‖deriv (fun y ↦ Θ (s, y)) x‖) =ᶠ[𝓝 t]
      fun s ↦ ‖W (s, x)‖ :=
    (hrt.continuousAt.eventually (lt_mem_nhds (hr_pos _ htx))).mono fun s hs ↦ by
      dsimp only [W]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  have hev_x : (fun y ↦ (r (t, y))⁻¹ * ‖deriv (fun z ↦ Θ (t, z)) y‖) =ᶠ[𝓝 x]
      fun y ↦ ‖W (t, y)‖ :=
    (hrx.continuousAt.eventually (lt_mem_nhds (hr_pos _ htx))).mono fun y hy ↦ by
      dsimp only [W]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy.le)]
  rw [dirDeriv_apply]
  change deriv (fun s ↦ (r (s, x))⁻¹ * ‖deriv (fun y ↦ Θ (s, y)) x‖) t +
      φ (t, x) * deriv (fun y ↦ (r (t, y))⁻¹ * ‖deriv (fun z ↦ Θ (t, z)) y‖) x = 0
  rw [Filter.EventuallyEq.deriv_eq hev_t, Filter.EventuallyEq.deriv_eq hev_x]
  simpa [dirDeriv_apply] using hnorm_dir

/-- **Angular vector scaling law** (Lemma `\re{link}` right): for `C²` angular coordinates
`ϑ : ℝ × ℝ → (Fin (n - 1) → ℝ)` with $D_\phi \vartheta = 0$ and $r_t + (\phi r)_x = 0$ on `U`,
we have $D_\phi (r^{-1} \vartheta_x) = 0$ at `(t, x)`. -/
theorem dirDerivVec_inv_smul_deriv_angles_eq_zero {n : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {t x : ℝ} (htx : (t, x) ∈ U) {r φ : ℝ × ℝ → ℝ} {ϑ : ℝ × ℝ → (Fin (n - 1) → ℝ)}
    (hr_pos : ∀ p ∈ U, 0 < r p) (hr : ContDiffOn ℝ 2 r U)
    (hφ : ContDiffOn ℝ 2 φ U) (hϑ : ContDiffOn ℝ 2 ϑ U)
    (hKKa : ∀ p ∈ U,
      deriv (fun s ↦ r (s, p.2)) p.1 + deriv (fun y ↦ φ (p.1, y) * r (p.1, y)) p.2 = 0)
    (hDϑ : ∀ p ∈ U, ∀ i : Fin (n - 1), dirDeriv φ (fun q ↦ ϑ q i) p.1 p.2 = 0) :
    dirDerivVec φ (fun p ↦ (r p)⁻¹ • deriv (fun y ↦ ϑ (p.1, y)) p.2) t x = 0 := by
  have hKKb : ∀ p ∈ U,
      deriv (fun s ↦ ϑ (s, p.2)) p.1 + φ p • deriv (fun y ↦ ϑ (p.1, y)) p.2 = 0 := fun p hp ↦ by
    obtain ⟨hpt, hpx⟩ := slice_differentiableAt hU hϑ hp
    ext i; simpa [deriv_pi_apply' hpt, deriv_pi_apply' hpx, dirDeriv_apply] using hDϑ p hp i
  exact dirDerivVec_inv_smul_deriv_space_eq_zero hU htx hr_pos hr hφ hϑ hKKa hKKb

/-- **Angular norm scaling law** (Lemma `\re{link}` right): under the hypotheses of
`dirDerivVec_inv_smul_deriv_angles_eq_zero`, if `ϑ_x (t, x) ≠ 0`, then
$D_\phi (r^{-1} \|\vartheta_x\|) = 0$ at `(t, x)` in the Euclidean norm on $\mathbb{R}^{n-1}$. -/
theorem dirDeriv_inv_mul_norm_deriv_angles_eq_zero {n : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {t x : ℝ} (htx : (t, x) ∈ U) {r φ : ℝ × ℝ → ℝ} {ϑ : ℝ × ℝ → (Fin (n - 1) → ℝ)}
    (hr_pos : ∀ p ∈ U, 0 < r p) (hr : ContDiffOn ℝ 2 r U)
    (hφ : ContDiffOn ℝ 2 φ U) (hϑ : ContDiffOn ℝ 2 ϑ U)
    (hKKa : ∀ p ∈ U,
      deriv (fun s ↦ r (s, p.2)) p.1 + deriv (fun y ↦ φ (p.1, y) * r (p.1, y)) p.2 = 0)
    (hDϑ : ∀ p ∈ U, ∀ i : Fin (n - 1), dirDeriv φ (fun q ↦ ϑ q i) p.1 p.2 = 0)
    (hϑx_ne : deriv (fun y ↦ ϑ (t, y)) x ≠ 0) :
    dirDeriv φ
      (fun p ↦ (r p)⁻¹ * ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (p.1, y)) p.2)‖) t x = 0 := by
  let Θ : ℝ × ℝ → EuclideanSpace ℝ (Fin (n - 1)) := fun p ↦ WithLp.toLp 2 (ϑ p)
  have hE : ContDiffOn ℝ 2 Θ U :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n - 1) ↦ ℝ)).symm.contDiff.comp_contDiffOn hϑ
  have hΘx_deriv : ∀ a b : ℝ, (a, b) ∈ U →
      deriv (fun y ↦ Θ (a, y)) b = WithLp.toLp 2 (deriv (fun y ↦ ϑ (a, y)) b) := by
    intro a b hab
    exact ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (ϑ (a, b))).comp_hasDerivAt b
      (slice_differentiableAt hU hϑ hab).2.hasDerivAt).deriv
  have hKKb : ∀ p ∈ U,
      deriv (fun s ↦ Θ (s, p.2)) p.1 + φ p • deriv (fun y ↦ Θ (p.1, y)) p.2 = 0 := fun p hp ↦ by
    obtain ⟨hpt, hpx⟩ := slice_differentiableAt hU hϑ hp
    have hptE :=
      ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (ϑ p)).comp_hasDerivAt p.1 hpt.hasDerivAt).deriv
    rw [Function.comp_def] at hptE
    rw [hΘx_deriv p.1 p.2 hp]; ext i
    have hpt_i : deriv (fun s ↦ Θ (s, p.2)) p.1 i = deriv (fun s ↦ ϑ (s, p.2) i) p.1 := by
      rw [hptE]; simp [deriv_pi_apply' hpt]
    simpa [PiLp.add_apply, PiLp.smul_apply, hpt_i, deriv_pi_apply' hpx, dirDeriv_apply]
      using hDϑ p hp i
  have hΘx_ne : deriv (fun y ↦ Θ (t, y)) x ≠ 0 := by
    rw [hΘx_deriv t x htx]
    exact fun h0 ↦ hϑx_ne (congrArg WithLp.ofLp h0)
  have hres := dirDeriv_inv_mul_norm_deriv_space_eq_zero hU htx hr_pos hr hφ hE hKKa hKKb hΘx_ne
  obtain ⟨hs_U, hy_U⟩ := nhds_slice_mem hU htx
  have hev_t : (fun s ↦ (r (s, x))⁻¹ * ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (s, y)) x)‖) =ᶠ[𝓝 t]
      fun s ↦ (r (s, x))⁻¹ * ‖deriv (fun y ↦ Θ (s, y)) x‖ :=
    hs_U.mono fun s hs ↦ by simp only; rw [hΘx_deriv s x hs]
  have hev_x : (fun y ↦ (r (t, y))⁻¹ * ‖WithLp.toLp 2 (deriv (fun z ↦ ϑ (t, z)) y)‖) =ᶠ[𝓝 x]
      fun y ↦ (r (t, y))⁻¹ * ‖deriv (fun z ↦ Θ (t, z)) y‖ :=
    hy_U.mono fun y hy ↦ by simp only; rw [hΘx_deriv t y hy]
  rw [dirDeriv_apply]
  change deriv (fun s ↦ (r (s, x))⁻¹ * ‖WithLp.toLp 2 (deriv (fun y ↦ ϑ (s, y)) x)‖) t +
      φ (t, x) *
        deriv (fun y ↦ (r (t, y))⁻¹ * ‖WithLp.toLp 2 (deriv (fun z ↦ ϑ (t, z)) y)‖) x = 0
  rw [Filter.EventuallyEq.deriv_eq hev_t, Filter.EventuallyEq.deriv_eq hev_x]
  simpa [dirDeriv_apply] using hres

/-- Derivative of a `C¹` vector field `F` along a characteristic curve `γ` with
`γ'(t) = c(t, γ t)` equals `dirDerivVec c F t (γ t)`. -/
theorem hasDerivWithinAtVec_along_characteristic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ × ℝ → ℝ} {F : ℝ × ℝ → E} {γ : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (t, γ t)) (hγ : HasDerivWithinAt γ (c (t, γ t)) I t) :
    HasDerivWithinAt (fun s ↦ F (s, γ s)) (dirDerivVec c F t (γ t)) I t := by
  have hcomp := hF.hasFDerivAt.comp_hasDerivWithinAt t ((hasDerivWithinAt_id t I).prodMk hγ)
  have h1 := (TauCeti.hasDerivAt_slice_left hF).deriv
  have h2 := (TauCeti.hasDerivAt_slice_right hF).deriv
  have hdecomp : (1, c (t, γ t)) = (1, (0 : ℝ)) + c (t, γ t) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hval : fderiv ℝ F (t, γ t) (1, c (t, γ t)) = dirDerivVec c F t (γ t) := by
    rw [hdecomp, map_add, map_smul, ← h1, ← h2, dirDerivVec_apply]
  rwa [hval] at hcomp

/-- Derivative of a `C¹` scalar function `f` along a characteristic curve `γ` with
`γ'(t) = c(t, γ t)` equals `dirDeriv c f t (γ t)`. -/
theorem hasDerivWithinAt_along_characteristic {c f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (t, γ t)) (hγ : HasDerivWithinAt γ (c (t, γ t)) I t) :
    HasDerivWithinAt (fun s ↦ f (s, γ s)) (dirDeriv c f t (γ t)) I t :=
  hasDerivWithinAtVec_along_characteristic (E := ℝ) hf hγ

/-- Constancy of a `C¹` vector field `F` along `γ` with `γ'(t) = c(t, γ t)` on convex `I` when
`dirDerivVec c F t (γ t) = 0` on `I`. -/
theorem const_along_characteristicVec_within {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ × ℝ → ℝ} {F : ℝ × ℝ → E} {γ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hF : ∀ t ∈ I, DifferentiableAt ℝ F (t, γ t))
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (c (t, γ t)) I t)
    (hdir : ∀ t ∈ I, dirDerivVec c F t (γ t) = 0) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    F (t₁, γ t₁) = F (t₂, γ t₂) := by
  have hg : ∀ t ∈ I, HasDerivWithinAt (fun s ↦ F (s, γ s)) 0 I t := fun t ht ↦ by
    have hd := hasDerivWithinAtVec_along_characteristic (hF t ht) (hγ t ht)
    rwa [hdir t ht] at hd
  have hle := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hg
    (fun _ _ ↦ by simp) ht₂ ht₁
  simpa [sub_eq_zero] using norm_le_zero_iff.mp (hle.trans_eq (zero_mul _))

/-- Constancy of a `C¹` scalar function `f` along `γ` with `γ'(t) = c(t, γ t)` on convex `I` when
`dirDeriv c f t (γ t) = 0` on `I`. -/
theorem const_along_characteristic_within {c f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hf : ∀ t ∈ I, DifferentiableAt ℝ f (t, γ t))
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (c (t, γ t)) I t)
    (hdir : ∀ t ∈ I, dirDeriv c f t (γ t) = 0) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    f (t₁, γ t₁) = f (t₂, γ t₂) :=
  const_along_characteristicVec_within (E := ℝ) hI hf hγ hdir ht₁ ht₂

/-- Constancy along a `C¹` characteristic curve `γ` (`HasDerivAt γ (c (t, γ t)) t`) on convex
`I` for a scalar function `f` with `dirDeriv c f t (γ t) = 0`. -/
theorem const_along_characteristic {c f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hf : ∀ t ∈ I, DifferentiableAt ℝ f (t, γ t))
    (hγ : ∀ t ∈ I, HasDerivAt γ (c (t, γ t)) t)
    (hdir : ∀ t ∈ I, dirDeriv c f t (γ t) = 0) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    f (t₁, γ t₁) = f (t₂, γ t₂) :=
  const_along_characteristic_within hI hf (fun t ht ↦ (hγ t ht).hasDerivWithinAt) hdir ht₁ ht₂

/-- Constancy along a `C¹` characteristic curve `γ` (`HasDerivAt γ (c (t, γ t)) t`) on convex
`I` for a vector field `F` with `dirDerivVec c F t (γ t) = 0`. -/
theorem const_along_characteristicVec {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ × ℝ → ℝ} {F : ℝ × ℝ → E} {γ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hF : ∀ t ∈ I, DifferentiableAt ℝ F (t, γ t))
    (hγ : ∀ t ∈ I, HasDerivAt γ (c (t, γ t)) t)
    (hdir : ∀ t ∈ I, dirDerivVec c F t (γ t) = 0) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    F (t₁, γ t₁) = F (t₂, γ t₂) :=
  const_along_characteristicVec_within hI hF (fun t ht ↦ (hγ t ht).hasDerivWithinAt) hdir ht₁ ht₂

end CharacteristicScalingAndInvariance

section Witness

/-- Linear coordinate flux $\phi(v) = v_0$ on $\mathbb{R}^2$. -/
def witnessFlux (v : EuclideanSpace ℝ (Fin 2)) : ℝ := v 0

theorem witnessFlux_def : witnessFlux = fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 := rfl

@[simp, grind =]
theorem witnessFlux_apply (v : EuclideanSpace ℝ (Fin 2)) : witnessFlux v = v 0 := rfl

/-- Explicit classical solution $u(t, x) = (-2 x / (1 - 4 t),\, (1 - 4 t)^{-1/2})$ on $t < 1/4$
for $\phi(v) = v_0$. -/
def witnessSol (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-2 * p.2 / (1 - 4 * p.1), (1 - 4 * p.1) ^ (-(1 / 2 : ℝ))]

theorem witnessSol_def :
    witnessSol = fun p : ℝ × ℝ ↦ !₂[-2 * p.2 / (1 - 4 * p.1), (1 - 4 * p.1) ^ (-(1 / 2 : ℝ))] :=
  rfl

@[simp, grind =]
theorem witnessSol_apply (p : ℝ × ℝ) :
    witnessSol p = !₂[-2 * p.2 / (1 - 4 * p.1), (1 - 4 * p.1) ^ (-(1 / 2 : ℝ))] := rfl

/-- Space-time half-plane domain $\{ (t, x) \in \mathbb{R}^2 \mid t < 1/4 \}$. -/
def witnessDomain : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < 1 / 4}

theorem witnessDomain_def : witnessDomain = {p : ℝ × ℝ | p.1 < 1 / 4} := rfl

@[simp, grind =]
theorem mem_witnessDomain_iff (p : ℝ × ℝ) : p ∈ witnessDomain ↔ p.1 < 1 / 4 := Iff.rfl

/-- The domain `witnessDomain` is open in `ℝ × ℝ`. -/
theorem isOpen_witnessDomain : IsOpen witnessDomain := isOpen_lt continuous_fst continuous_const

/-- The witness solution `witnessSol` is nowhere zero on `witnessDomain`. -/
theorem witnessSol_ne_zero {p : ℝ × ℝ} (hp : p ∈ witnessDomain) : witnessSol p ≠ 0 := by
  have hpos : 0 < 1 - 4 * p.1 := by rw [mem_witnessDomain_iff] at hp; linarith
  intro h0
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
  simp only [witnessSol_apply, PiLp.zero_apply] at h1
  exact (Real.rpow_pos_of_pos hpos (-(1 / 2 : ℝ))).ne' (by simpa using h1)

/-- The witness solution `witnessSol` is `C²` on `witnessDomain`. -/
theorem contDiffOn_witnessSol : ContDiffOn ℝ 2 witnessSol witnessDomain := by
  rw [witnessSol_def, contDiffOn_euclidean]; intro j; fin_cases j
  · refine (contDiffOn_const.mul contDiffOn_snd).div
      (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_fst)) fun p hp ↦ ?_
    rw [mem_witnessDomain_iff] at hp; linarith
  · refine (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_fst)).rpow_const_of_ne ?_
    intro p hp; rw [mem_witnessDomain_iff] at hp; linarith

private lemma hasDerivAt_witnessSol_time {t x : ℝ} (ht : t < 1 / 4) :
    HasDerivAt (fun s ↦ witnessSol (s, x))
      !₂[-8 * x / (1 - 4 * t) ^ 2, 2 * (1 - 4 * t) ^ (-(3 / 2 : ℝ))] t := by
  have hne : 1 - 4 * t ≠ 0 := by linarith
  have hs : HasDerivAt (fun s : ℝ ↦ 1 - 4 * s) (-4) t := by
    have h := ((hasDerivAt_id t).const_mul (4 : ℝ)).const_sub (1 : ℝ)
    simp only [id_eq, mul_one] at h
    simpa only [show (-(4 : ℝ)) = -4 from rfl] using h
  rw [hasDerivAt_euclidean_iff']; intro j; fin_cases j
  · have h0 : HasDerivAt (fun s ↦ -2 * x / (1 - 4 * s))
        (-((-2 * x) * (-4)) / (1 - 4 * t) ^ 2) t := by
      simpa using (hasDerivAt_const t (-2 * x)).fun_div hs hne
    convert h0 using 1
    · funext s; simp [witnessSol_apply]
    · simp; ring
  · have h1 :=
      (Real.hasDerivAt_rpow_const (x := 1 - 4 * t) (p := -(1 / 2 : ℝ)) (Or.inl hne)).comp t hs
    rw [Function.comp_def] at h1
    convert h1 using 1
    · funext s; simp [witnessSol_apply]
    · simp; norm_num; ring

private lemma hasDerivAt_witnessSol_space {t x : ℝ} :
    HasDerivAt (fun y ↦ witnessSol (t, y)) !₂[-2 / (1 - 4 * t), 0] x := by
  rw [hasDerivAt_euclidean_iff']; intro j; fin_cases j <;> dsimp
  · have h0 := ((hasDerivAt_id x).const_mul (-2)).div_const (1 - 4 * t)
    simp only [id_eq, mul_one] at h0
    exact h0
  · exact hasDerivAt_const x _

/-- `witnessSol` is a classical Keyfitz–Kranzer solution for `witnessFlux` on `witnessDomain`. -/
theorem isClassicalKKSol_witnessSol :
    IsClassicalKKSol witnessFlux witnessSol witnessDomain := by
  intro t x htx
  rw [mem_witnessDomain_iff] at htx
  have hpos : 0 < 1 - 4 * t := by linarith
  have hut := hasDerivAt_witnessSol_time (x := x) htx
  have hy : HasDerivAt (fun y : ℝ ↦ -2 * y / (1 - 4 * t)) (-2 / (1 - 4 * t)) x := by
    simpa using ((hasDerivAt_id x).const_mul (-2)).div_const (1 - 4 * t)
  have hflux_0 : HasDerivAt (fun y ↦ witnessFlux (witnessSol (t, y)) * witnessSol (t, y) 0)
      (8 * x / (1 - 4 * t) ^ 2) x := by
    convert hy.fun_mul hy using 1
    · funext y; simp [witnessFlux_apply, witnessSol_apply]
    · field_simp; ring
  have hflux_1 : HasDerivAt (fun y ↦ witnessFlux (witnessSol (t, y)) * witnessSol (t, y) 1)
      (-2 * (1 - 4 * t) ^ (-(3 / 2 : ℝ))) x := by
    have hpow : (-2 / (1 - 4 * t)) * (1 - 4 * t) ^ (-(1 / 2 : ℝ)) =
        -2 * (1 - 4 * t) ^ (-(3 / 2 : ℝ)) := by
      have h1 : (1 - 4 * t)⁻¹ * (1 - 4 * t) ^ (-(1 / 2 : ℝ)) =
          (1 - 4 * t) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hpos]; norm_num
      rw [div_eq_mul_inv, mul_assoc, h1]
    rw [← hpow]
    exact hy.mul_const ((1 - 4 * t) ^ (-(1 / 2 : ℝ)))
  have hflux : HasDerivAt (fun y ↦ witnessFlux (witnessSol (t, y)) • witnessSol (t, y))
      !₂[8 * x / (1 - 4 * t) ^ 2, -2 * (1 - 4 * t) ^ (-(3 / 2 : ℝ))] x := by
    rw [hasDerivAt_euclidean_iff']; intro j; fin_cases j
    · simpa using hflux_0
    · simpa using hflux_1
  refine ⟨hut.differentiableAt, hflux.differentiableAt, ?_⟩
  rw [hut.deriv, hflux.deriv]
  ext j; fin_cases j <;> simp; ring

/-- Verification of $D_\lambda \Theta = 0$ (`\re{Riemann2}`) for `witnessSol` on `witnessDomain`. -/
theorem dirDerivVec_unitTheta_witnessSol {p : ℝ × ℝ} (hp : p ∈ witnessDomain) :
    dirDerivVec (fun q ↦ witnessFlux (witnessSol q)) (unitTheta witnessSol) p.1 p.2 = 0 := by
  have hux := (hasDerivAt_witnessSol_space (t := p.1) (x := p.2)).differentiableAt
  have hφx : DifferentiableAt ℝ (fun y ↦ witnessFlux (witnessSol (p.1, y))) p.2 :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.differentiableAt.comp p.2 hux
  exact isClassicalKKSol_witnessSol.dirDerivVec_unitTheta_eq_zero hp hux hφx
    (witnessSol_ne_zero hp)

/-- Verification of $D_\mu \lambda = 0$ (`\re{Riemann}`) for `witnessSol` on `witnessDomain`. -/
theorem dirDeriv_eigenvalueMu_witnessSol {p : ℝ × ℝ} (hp : p ∈ witnessDomain) :
    dirDeriv (fun q ↦ kkMu witnessFlux (witnessSol q))
      (fun q ↦ kkLambda witnessFlux (witnessSol q)) p.1 p.2 = 0 := by
  have hφ : DifferentiableAt ℝ witnessFlux (witnessSol p) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.differentiableAt
  exact isClassicalKKSol_witnessSol.dirDeriv_eigenvalueMu_eq_zero hp hφ
    (hasDerivAt_witnessSol_space (t := p.1) (x := p.2)).differentiableAt

/-- Non-degeneracy `∂ₓ Θ ≠ 0` for `witnessSol` on `witnessDomain`. -/
theorem deriv_space_unitTheta_witnessSol_ne_zero {p : ℝ × ℝ} (hp : p ∈ witnessDomain) :
    deriv (fun y ↦ unitTheta witnessSol (p.1, y)) p.2 ≠ 0 := by
  have hpos : 0 < 1 - 4 * p.1 := by rw [mem_witnessDomain_iff] at hp; linarith
  have hne := witnessSol_ne_zero hp
  have hux := hasDerivAt_witnessSol_space (t := p.1) (x := p.2)
  have hprod : deriv (fun y ↦ witnessSol (p.1, y)) p.2 =
      deriv (fun y ↦ rad witnessSol (p.1, y)) p.2 • unitTheta witnessSol p +
        rad witnessSol p • deriv (fun y ↦ unitTheta witnessSol (p.1, y)) p.2 := by
    have hfun : (fun y ↦ witnessSol (p.1, y)) =
        (fun y ↦ rad witnessSol (p.1, y) • unitTheta witnessSol (p.1, y)) :=
      funext fun y ↦ (rad_smul_unitTheta witnessSol (p.1, y)).symm
    rw [hfun, deriv_fun_smul'' (differentiableAt_rad_space hux.differentiableAt hne)
      (differentiableAt_unitTheta_space hux.differentiableAt hne)]
  intro h0
  rw [h0, smul_zero, add_zero, hux.deriv] at hprod
  have hcomp1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hprod
  simp only [PiLp.smul_apply, smul_eq_mul, unitTheta_apply, witnessSol_apply] at hcomp1
  have hr_deriv_zero : deriv (fun y ↦ rad witnessSol (p.1, y)) p.2 = 0 := by
    rcases mul_eq_zero.mp hcomp1.symm with h | h
    · exact h
    · have hmul_pos := mul_pos (inv_pos.mpr (norm_pos_iff.mpr hne))
        (Real.rpow_pos_of_pos hpos (-(1 / 2 : ℝ)))
      exact False.elim (hmul_pos.ne' (by simpa using h))
  have hcomp0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hprod
  rw [hr_deriv_zero] at hcomp0
  simp only [zero_smul, PiLp.zero_apply] at hcomp0
  have hval : (-2 : ℝ) / (1 - 4 * p.1) = 0 := by simpa using hcomp0
  exact div_ne_zero (by norm_num) hpos.ne' hval

private lemma witness_link_hyps :
    ContDiffOn ℝ 2 (rad witnessSol) witnessDomain ∧
      ContDiffOn ℝ 2 (fun q ↦ witnessFlux (witnessSol q)) witnessDomain ∧
      ContDiffOn ℝ 2 (unitTheta witnessSol) witnessDomain ∧
      (∀ q ∈ witnessDomain,
        deriv (fun s ↦ rad witnessSol (s, q.2)) q.1 +
          deriv (fun y ↦ witnessFlux (witnessSol (q.1, y)) * rad witnessSol (q.1, y)) q.2 = 0) ∧
      (∀ q ∈ witnessDomain,
        deriv (fun s ↦ unitTheta witnessSol (s, q.2)) q.1 +
          witnessFlux (witnessSol q) • deriv (fun y ↦ unitTheta witnessSol (q.1, y)) q.2 = 0) := by
  have hr : ContDiffOn ℝ 2 (rad witnessSol) witnessDomain := by
    simpa [rad_def] using contDiffOn_witnessSol.norm ℝ fun q hq ↦ witnessSol_ne_zero hq
  have hφ : ContDiffOn ℝ 2 (fun q ↦ witnessFlux (witnessSol q)) witnessDomain :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp_contDiffOn contDiffOn_witnessSol
  have hΘ : ContDiffOn ℝ 2 (unitTheta witnessSol) witnessDomain := by
    convert (hr.inv fun q hq ↦ (rad_pos_of_ne_zero (witnessSol_ne_zero hq)).ne').smul
      contDiffOn_witnessSol using 1
    funext q; simp [unitTheta_apply, rad_apply]
  have hKKa : ∀ q ∈ witnessDomain,
      deriv (fun s ↦ rad witnessSol (s, q.2)) q.1 +
        deriv (fun y ↦ witnessFlux (witnessSol (q.1, y)) * rad witnessSol (q.1, y)) q.2 = 0 :=
    fun q hq ↦ isClassicalKKSol_witnessSol.rad_eq_zero hq
      (hasDerivAt_witnessSol_space (t := q.1) (x := q.2)).differentiableAt
      (slice_differentiableAt isOpen_witnessDomain hφ hq).2 (witnessSol_ne_zero hq)
  exact ⟨hr, hφ, hΘ, hKKa, fun q hq ↦ dirDerivVec_unitTheta_witnessSol hq⟩

/-- Verification of $D_\lambda (r^{-1} \Theta_x) = 0$ for `witnessSol` on `witnessDomain`. -/
theorem dirDerivVec_link_witnessSol {p : ℝ × ℝ} (hp : p ∈ witnessDomain) :
    dirDerivVec (fun q ↦ witnessFlux (witnessSol q))
      (fun q ↦ (rad witnessSol q)⁻¹ • deriv (fun y ↦ unitTheta witnessSol (q.1, y)) q.2)
      p.1 p.2 = 0 := by
  obtain ⟨hr, hφ, hΘ, hKKa, hKKb⟩ := witness_link_hyps
  exact dirDerivVec_inv_smul_deriv_space_eq_zero isOpen_witnessDomain hp
    (fun q hq ↦ rad_pos_of_ne_zero (witnessSol_ne_zero hq)) hr hφ hΘ hKKa hKKb

/-- Verification of $D_\lambda (r^{-1} \|\Theta_x\|) = 0$ for `witnessSol` on `witnessDomain`. -/
theorem dirDeriv_link_witnessSol {p : ℝ × ℝ} (hp : p ∈ witnessDomain) :
    dirDeriv (fun q ↦ witnessFlux (witnessSol q))
      (fun q ↦ (rad witnessSol q)⁻¹ * ‖deriv (fun y ↦ unitTheta witnessSol (q.1, y)) q.2‖)
      p.1 p.2 = 0 := by
  obtain ⟨hr, hφ, hΘ, hKKa, hKKb⟩ := witness_link_hyps
  exact dirDeriv_inv_mul_norm_deriv_space_eq_zero isOpen_witnessDomain hp
    (fun q hq ↦ rad_pos_of_ne_zero (witnessSol_ne_zero hq)) hr hφ hΘ hKKa hKKb
    (deriv_space_unitTheta_witnessSol_ne_zero hp)

end Witness

end Papers.arxiv_2607_28860
