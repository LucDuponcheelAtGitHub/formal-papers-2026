module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anıl Zenginoğlu, Sebastiano Bernuzzi,
   Andrea Nützi, "Semilinear wave equations in homothetic hyperboloidal coordinates and tail
   decay", arXiv:2608.08863 (v1), https://arxiv.org/abs/2608.08863. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08863.Defs
public import Papers.arxiv_2608_08863.HomotheticHyperboloidal
public import Papers.arxiv_2608_08863.StationaryHyperboloidal
import PaperLib.Geometry.Riemannian.SphereLaplacian
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Poincaré-Ball Pullback, Regular-Ball Evolution Systems, and Stationary Erratum

Formalization of the Poincaré-ball PDE pullback (Eq. (26), Section III.D)
and Appendix A ("Numerical method") regular-ball first-order evolution systems of
`arXiv:2608.08863v1` (`paper.tex`), proved under standard Lean
axioms:

- `minkowskiWaveOp_poincare_pullback`,
  `poincareWaveLHS_eq_poincareL_sq_mul_zpow_minkowskiWaveOp`, and
  `minkowskiWaveOp_add_pow_eq_zero_iff_poincareWaveLHS_eq_zero`: pullback of the focusing
  semilinear wave operator `□_η ϕ + ϕ^p` under Poincaré-ball hyperboloidal coordinates.
- `radialEulerOp_apply_sphere`, `differentiableAt_radialEulerOp`, `radialEulerOp_twice_sphere`,
  and `laplacian_eq_spherical_radial`: equivalence between Cartesian regular-ball operators
  (`radialEulerOp`, `laplacian`) and spherical-coordinate radial/angular derivatives.
- `homotheticRegularBallRHS_sub_deriv_eq_homotheticWaveLHS` and
  `stationaryRepairedBallRHS_sub_deriv_eq_poincareWaveLHS` (with smooth coefficient cancellations
  and `stationaryDisplayedBallRHS_sub_repaired`): equivalence between the first-order regular-ball
  systems and the second-order homothetic/Poincaré conformal wave equations.
- Explicit cubic (`p = 3`, `R = 1`) witness (`erratumPhysicalWave`, `erratumConformalU`,
  `erratumConformalPi`, `erratumConformalW`) proving `erratum_satisfies_repaired_ball_system`,
  `erratum_satisfies_repaired_ball_system_at_zero`, and `erratum_violates_displayed_ball_system`
  with exact discrepancy `2 √2 ‖χ‖²` due to the omitted `-(2/R) 𝒟_ρ Π` term in the displayed
  stationary regular-ball evolution equation in Appendix A (Section A.1, "Regularity at the
  origin").
-/

public section
noncomputable section
namespace Papers.arxiv_2608_08863
open Bundle FiberBundle InnerProductSpace Laplacian Manifold MeasureTheory Metric Real Set TauCeti
open TauCeti.Manifold
open scoped ContDiff Gradient InnerProductSpace Manifold Topology

private local instance instFactFinrankSpace3_rbs : Fact (Module.finrank ℝ Space3 = 2 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 2
local notation "SphField" => ℝ → ℝ → UnitSphere2 → ℝ
local notation "Sp4" => ℝ × Space3

private lemma hasDerivAt_fderiv_slice_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × E → ℝ} {τ : ℝ} {x : E} (hg : DifferentiableAt ℝ g (τ, x)) :
    HasDerivAt (fun s ↦ g (s, x)) (fderiv ℝ g (τ, x) (1, 0)) τ := by
  have hmk : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) τ := hasDerivAt_iff_hasFDerivAt.2
    (((hasFDerivAt_id τ).prodMk (hasFDerivAt_const x τ)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by ext <;> simp))
  simpa [Function.comp_def] using hg.hasFDerivAt.comp_hasDerivAt τ hmk

private lemma hasDerivAt_fderiv_slice_snd {g : ℝ × ℝ → ℝ} {τ ρ : ℝ}
    (hg : DifferentiableAt ℝ g (τ, ρ)) :
    HasDerivAt (fun r ↦ g (τ, r)) (fderiv ℝ g (τ, ρ) (0, 1)) ρ := by
  have hmk : HasDerivAt (fun r : ℝ ↦ (τ, r)) (0, 1) ρ := hasDerivAt_iff_hasFDerivAt.2
    (((hasFDerivAt_const τ ρ).prodMk (hasFDerivAt_id ρ)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by ext <;> simp))
  simpa [Function.comp_def] using hg.hasFDerivAt.comp_hasDerivAt ρ hmk

private lemma hasFDerivAt_div_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y)
      ((g x)⁻¹ • f' - (f x / (g x) ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) ((-(g x ^ 2)⁻¹) • g') x :=
    ((hasFDerivAt_inv hg0).comp x hg).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp; ring)
  refine ((hf.fun_mul hinv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [add_apply, sub_apply, smul_apply, smul_eq_mul, div_eq_mul_inv]; ring

private lemma differentiableAt_fderiv_slice {u : ℝ × ℝ → ℝ} {τ ρ : ℝ}
    (hu : ContDiffAt ℝ 2 u (τ, ρ)) (v : ℝ × ℝ) :
    DifferentiableAt ℝ (fun z ↦ fderiv ℝ u z v) (τ, ρ) :=
  ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero

private lemma hasDerivAt_deriv_slice_fst_fst {u : ℝ → ℝ → ℝ} {τ ρ : ℝ}
    (hu : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ u q.1 q.2) (τ, ρ)) :
    HasDerivAt (fun s ↦ deriv (fun t ↦ u t ρ) s)
      (fderiv ℝ (fun z ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2) z (1, 0)) (τ, ρ) (1, 0)) τ :=
  (hasDerivAt_fderiv_slice_fst (differentiableAt_fderiv_slice hu (1, 0))).congr_of_eventuallyEq
    (((continuous_id.prodMk continuous_const).continuousAt.eventually
      ((hu.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))).mono
      fun _ hs ↦ (hasDerivAt_fderiv_slice_fst hs).deriv)

private lemma hasDerivAt_deriv_slice_fst_snd {u : ℝ → ℝ → ℝ} {τ ρ : ℝ}
    (hu : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ u q.1 q.2) (τ, ρ)) :
    HasDerivAt (fun r ↦ deriv (fun s ↦ u s r) τ)
      (fderiv ℝ (fun z ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2) z (1, 0)) (τ, ρ) (0, 1)) ρ :=
  (hasDerivAt_fderiv_slice_snd (differentiableAt_fderiv_slice hu (1, 0))).congr_of_eventuallyEq
    (((continuous_const.prodMk continuous_id).continuousAt.eventually
      ((hu.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))).mono
      fun _ hr ↦ (hasDerivAt_fderiv_slice_fst hr).deriv)

private lemma hasDerivAt_deriv_slice_snd_snd {u : ℝ → ℝ → ℝ} {τ ρ : ℝ}
    (hu : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ u q.1 q.2) (τ, ρ)) :
    HasDerivAt (fun r ↦ deriv (fun y ↦ u τ y) r)
      (fderiv ℝ (fun z ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2) z (0, 1)) (τ, ρ) (0, 1)) ρ :=
  (hasDerivAt_fderiv_slice_snd (differentiableAt_fderiv_slice hu (0, 1))).congr_of_eventuallyEq
    (((continuous_const.prodMk continuous_id).continuousAt.eventually
      ((hu.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))).mono
      fun _ hr ↦ (hasDerivAt_fderiv_slice_snd hr).deriv)

private lemma hasDerivAt_comp_smul_ray {F : Space3 → ℝ} {x : Space3} {r : ℝ}
    (hF : DifferentiableAt ℝ F (r • x)) :
    HasDerivAt (fun s : ℝ ↦ F (s • x)) (fderiv ℝ F (r • x) x) r := by
  have hsmul : HasDerivAt (fun s : ℝ ↦ s • x) x r := by
    simpa using (hasDerivAt_id r).smul_const x
  exact hF.hasFDerivAt.comp_hasDerivAt r hsmul

private lemma deriv_deriv_comp_smul_ray {F : Space3 → ℝ} {x : Space3} {r : ℝ}
    (hF : ContDiffAt ℝ 2 F (r • x)) :
    deriv (deriv (fun s : ℝ ↦ F (s • x))) r = fderiv ℝ (fderiv ℝ F) (r • x) x x := by
  have hsmul_cont : ContinuousAt (fun s : ℝ ↦ s • x) r :=
    (continuous_id.smul continuous_const).continuousAt
  have hF_ev : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ F (s • x) :=
    hsmul_cont.eventually ((hF.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp))
  have hd_ev : deriv (fun s : ℝ ↦ F (s • x)) =ᶠ[𝓝 r] fun s ↦ fderiv ℝ F (s • x) x :=
    hF_ev.mono fun _ hs ↦ (hasDerivAt_comp_smul_ray hs).deriv
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) (r • x) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsmul : HasDerivAt (fun s : ℝ ↦ s • x) x r := by
    simpa using (hasDerivAt_id r).smul_const x
  have hcomp : HasDerivAt (fun s : ℝ ↦ fderiv ℝ F (s • x) x)
      (fderiv ℝ (fderiv ℝ F) (r • x) x x) r :=
    (ContinuousLinearMap.apply ℝ ℝ x).hasFDerivAt.comp_hasDerivAt r
      (hDF.hasFDerivAt.comp_hasDerivAt r hsmul)
  rw [hd_ev.deriv_eq, hcomp.deriv]

/-! ### 1. Poincaré-Ball PDE Pullback (Sec. III.D, `eq:poincare_equation`) -/

section PoincarePullback

private lemma poincare_pullback_alg (R ρ ft fr ftt ftr frr fv ang : ℝ)
    (hR : R ≠ 0) (hρ : ρ ≠ 0) (hs : 1 - ρ ^ 2 ≠ 0) :
    let W := 2 * R / (1 - ρ ^ 2)
    let A := 4 * R * ρ / (1 - ρ ^ 2) ^ 2
    let B := 2 * R * (1 + ρ ^ 2) / (1 - ρ ^ 2) ^ 2
    let dA := 4 * R * (1 + 3 * ρ ^ 2) / (1 - ρ ^ 2) ^ 3
    let dB := 4 * R * ρ * (3 + ρ ^ 2) / (1 - ρ ^ 2) ^ 3
    let Om := (1 - ρ ^ 2) / (2 * R)
    let L := (1 + ρ ^ 2) / (2 * R)
    let r := 2 * R * ρ / (1 - ρ ^ 2)
    let uτ := W * ft
    let uρ := W * (A * ft + B * fr) + fv * A
    let uττ := W * ftt
    let uτρ := A * ft + W * (A * ftt + B * ftr)
    let uρρ := W * (A ^ 2 * ftt + 2 * A * B * ftr + B ^ 2 * frr + dA * ft + dB * fr) +
      2 * A * (A * ft + B * fr) + fv * dA
    Om ^ 3 * (-uττ - (2 * ρ / R) * uτρ + Om ^ 2 * uρρ +
        ((1 + ρ ^ 2) ^ 2 / (4 * R ^ 2 * ρ ^ 2)) * (Om⁻¹ * ang) -
        ((3 + ρ ^ 2) / (R * (1 + ρ ^ 2))) * uτ -
        (Om * (2 * ρ ^ 4 + 3 * ρ ^ 2 - 1) / (R * ρ * (1 + ρ ^ 2))) * uρ -
        (Om * (3 + ρ ^ 2) / (R * (1 + ρ ^ 2))) * (Om⁻¹ * fv)) =
      L ^ 2 * (-ftt + (frr + (2 / r) * fr + (1 / r ^ 2) * ang)) := by
  intro W A B dA dB Om L r uτ uρ uττ uτρ uρρ
  have h1p : 1 + ρ ^ 2 ≠ 0 := by positivity
  dsimp only [uρρ, uτρ, uττ, uρ, uτ, r, L, Om, dB, dA, B, A, W]
  field_simp [hR, hρ, hs, h1p]; ring

/-- Pullback of the focusing semilinear wave operator under Poincaré-ball time-translated
hyperboloidal coordinates (`eq:poincare_equation`): for `3 ≤ p`,
`Ω(R, ρ)³ · poincareWaveLHS p R ψ τ ρ σ = L(R, ρ)² · (□_η ϕ + ϕ^p)`. -/
theorem minkowskiWaveOp_poincare_pullback {p : ℕ} (hp : 3 ≤ p) {R τ ρ : ℝ}
    (hR : 0 < R) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (σ : UnitSphere2) {ϕ : Sp4 → ℝ} {ψ : SphField}
    (hϕ : ContDiffAt ℝ 2 ϕ
      (τ + poincareHeightRho R ρ, poincareRadius R ρ • (σ : Space3)))
    (hψ : ∀ s y (η : UnitSphere2), 0 < y → y < 1 → ψ s y η = (poincareOmega R y)⁻¹ *
      ϕ (s + poincareHeightRho R y, poincareRadius R y • (η : Space3))) :
    let t := τ + poincareHeightRho R ρ
    let r := poincareRadius R ρ
    poincareOmega R ρ ^ 3 * poincareWaveLHS p R ψ τ ρ σ =
      (poincareL R ρ) ^ 2 *
        (minkowskiWaveOp ϕ (t, r • (σ : Space3)) + (ϕ (t, r • (σ : Space3))) ^ p) := by
  intro t r
  have hs0 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hOm_pos : 0 < poincareOmega R ρ := by rw [poincareOmega_apply]; positivity
  have hr_pos : 0 < r := by dsimp [r]; rw [poincareRadius_apply]; positivity
  let W : ℝ × ℝ → ℝ := fun q ↦ 2 * R / (1 - q.2 ^ 2)
  let A : ℝ × ℝ → ℝ := fun q ↦ 4 * R * q.2 / (1 - q.2 ^ 2) ^ 2
  let B : ℝ × ℝ → ℝ := fun q ↦ 2 * R * (1 + q.2 ^ 2) / (1 - q.2 ^ 2) ^ 2
  let T : ℝ × ℝ → ℝ := fun q ↦ q.1 + R * (1 + q.2 ^ 2) / (1 - q.2 ^ 2)
  let X : ℝ × ℝ → ℝ := fun q ↦ 2 * R * q.2 / (1 - q.2 ^ 2)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (T q, X q)
  let f : ℝ × ℝ → ℝ := fun z ↦ ϕ (z.1, z.2 • (σ : Space3))
  have hT_eq : T (τ, ρ) = t := by dsimp [T, t]; rw [poincareHeightRho_apply]
  have hΦ_eq : Φ (τ, ρ) = (t, r) := by
    dsimp [Φ, T, X, t, r]; rw [poincareHeightRho_apply, poincareRadius_apply]
  have hf : ContDiffAt ℝ 2 f (t, r) :=
    hϕ.comp (t, r) (contDiff_fst.prodMk (contDiff_snd.smul contDiff_const)).contDiffAt
  have hf_diff : DifferentiableAt ℝ f (t, r) := hf.differentiableAt (by norm_num)
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ f) (t, r) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hW_cd : ∀ q : ℝ × ℝ, 1 - q.2 ^ 2 ≠ 0 → ContDiffAt ℝ 2 W q := fun _ hq ↦
    contDiff_const.contDiffAt.div (contDiff_const.sub (contDiff_snd.pow 2)).contDiffAt hq
  have hT_cd : ∀ q : ℝ × ℝ, 1 - q.2 ^ 2 ≠ 0 → ContDiffAt ℝ 2 T q := fun _ hq ↦
    contDiff_fst.contDiffAt.add
      ((contDiff_const.mul (contDiff_const.add (contDiff_snd.pow 2))).contDiffAt.div
        (contDiff_const.sub (contDiff_snd.pow 2)).contDiffAt hq)
  have hX_cd : ∀ q : ℝ × ℝ, 1 - q.2 ^ 2 ≠ 0 → ContDiffAt ℝ 2 X q := fun _ hq ↦
    (contDiff_const.mul contDiff_snd).contDiffAt.div
      (contDiff_const.sub (contDiff_snd.pow 2)).contDiffAt hq
  have hinv_at {q : ℝ × ℝ} (hq : 1 - q.2 ^ 2 ≠ 0) :
      HasFDerivAt (fun x : ℝ × ℝ ↦ (1 - x.2 ^ 2)⁻¹)
        ((2 * q.2 / (1 - q.2 ^ 2) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have h2 : HasFDerivAt (fun x : ℝ × ℝ ↦ 1 - x.2 ^ 2)
        ((-2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      ((hasFDerivAt_const (1 : ℝ) q).fun_sub (hasFDerivAt_snd.pow 2)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
    refine ((hasFDerivAt_inv hq).comp q h2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ ?_)
    simp [smul_eq_mul]; ring
  have hinv2_at {q : ℝ × ℝ} (hq : 1 - q.2 ^ 2 ≠ 0) :
      HasFDerivAt (fun x : ℝ × ℝ ↦ (1 - x.2 ^ 2)⁻¹ ^ 2)
        ((4 * q.2 / (1 - q.2 ^ 2) ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    refine ((hinv_at hq).pow 2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ ?_)
    simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow]; ring
  have hW_at {q : ℝ × ℝ} (hq : 1 - q.2 ^ 2 ≠ 0) :
      HasFDerivAt W (A q • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    refine (((hinv_at hq).const_mul (2 * R)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ ?_)
    simp only [A, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
  have hT_at {q : ℝ × ℝ} (hq : 1 - q.2 ^ 2 ≠ 0) :
      HasFDerivAt T (ContinuousLinearMap.fst ℝ ℝ ℝ + A q • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have hnear : ∀ᶠ x : ℝ × ℝ in 𝓝 q, 1 - x.2 ^ 2 ≠ 0 :=
      (continuous_const.sub (continuous_snd.pow 2)).continuousAt.eventually_ne hq
    refine ((hasFDerivAt_fst.fun_sub (hasFDerivAt_const R q)).fun_add
      (hW_at hq)).congr_of_eventuallyEq (hnear.mono fun x hx ↦ ?_) |>.congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
    dsimp [T, W]; field_simp [hx]; ring
  have hX_at {q : ℝ × ℝ} (hq : 1 - q.2 ^ 2 ≠ 0) :
      HasFDerivAt X (B q • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    refine (((hasFDerivAt_snd.const_mul (2 * R)).fun_mul (hinv_at hq)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ ?_)
    simp only [B, add_apply, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
    field_simp [hq]; ring
  have hA_at {q : ℝ × ℝ} (hq : 1 - q.2 ^ 2 ≠ 0) :
      HasFDerivAt A
        ((4 * R * (1 + 3 * q.2 ^ 2) / (1 - q.2 ^ 2) ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    refine (((hasFDerivAt_snd.const_mul (4 * R)).fun_mul (hinv2_at hq)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp [A]; rw [div_eq_mul_inv, inv_pow])).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
    field_simp [hq]; ring
  have hB_at {q : ℝ × ℝ} (hq : 1 - q.2 ^ 2 ≠ 0) :
      HasFDerivAt B
        ((4 * R * q.2 * (3 + q.2 ^ 2) / (1 - q.2 ^ 2) ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have hnum : HasFDerivAt (fun x : ℝ × ℝ ↦ 2 * R * (1 + x.2 ^ 2))
        ((4 * R * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      (((hasFDerivAt_const (1 : ℝ) q).fun_add (hasFDerivAt_snd.pow 2)).const_mul
        (2 * R)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by
          simp [smul_eq_mul]; ring)
    refine ((hnum.fun_mul (hinv2_at hq)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp [B]; rw [div_eq_mul_inv, inv_pow])).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
    field_simp [hq]; ring
  let u : ℝ × ℝ → ℝ := fun q ↦ ψ q.1 q.2 σ
  have hg_cd : ContDiffAt ℝ 2 (f ∘ Φ) (τ, ρ) :=
    (by simpa only [hΦ_eq] using hf : ContDiffAt ℝ 2 f (Φ (τ, ρ))).comp (τ, ρ)
      ((hT_cd (τ, ρ) hs0.ne').prodMk (hX_cd (τ, ρ) hs0.ne'))
  have hρ_nhds : ∀ᶠ q : ℝ × ℝ in 𝓝 (τ, ρ), 0 < q.2 ∧ q.2 < 1 :=
    continuousAt_snd.preimage_mem_nhds (Ioo_mem_nhds hρ0 hρ1)
  have hu_ev : u =ᶠ[𝓝 (τ, ρ)] fun q ↦ W q * f (Φ q) := by
    filter_upwards [hρ_nhds] with q hq
    simp only [u, Φ, T, X, W, f]
    rw [hψ q.1 q.2 σ hq.1 hq.2, poincareOmega_apply, poincareHeightRho_apply,
      poincareRadius_apply]
    have hqd : 1 - q.2 ^ 2 ≠ 0 := by nlinarith [hq.1, hq.2]
    field_simp [hR.ne', hqd]
  have hu_cd : ContDiffAt ℝ 2 u (τ, ρ) :=
    ((hW_cd (τ, ρ) hs0.ne').mul hg_cd).congr_of_eventuallyEq hu_ev
  let dΦ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ + A (τ, ρ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (B (τ, ρ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hW0 := hW_at (q := (τ, ρ)) hs0.ne'
  have hT0 := hT_at (q := (τ, ρ)) hs0.ne'
  have hX0 := hX_at (q := (τ, ρ)) hs0.ne'
  have hA0 := hA_at (q := (τ, ρ)) hs0.ne'
  have hB0 := hB_at (q := (τ, ρ)) hs0.ne'
  have hΦ_at0 : HasFDerivAt Φ dΦ (τ, ρ) := hT0.prodMk hX0
  have hg_near : ∀ᶠ q in 𝓝 (τ, ρ), (0 < q.2 ∧ q.2 < 1) ∧ ContDiffAt ℝ 2 f (Φ q) :=
    hρ_nhds.and (hΦ_at0.continuousAt.tendsto.eventually
      (by rw [hΦ_eq]; exact hf.eventually (by simp)))
  have hu_fderiv_ev : ∀ᶠ q in 𝓝 (τ, ρ),
      fderiv ℝ u q (1, 0) = W q * fderiv ℝ f (Φ q) (1, 0) ∧
      fderiv ℝ u q (0, 1) = W q * (A q * fderiv ℝ f (Φ q) (1, 0) +
        B q * fderiv ℝ f (Φ q) (0, 1)) + f (Φ q) * A q := by
    filter_upwards [hg_near, Filter.EventuallyEq.fderiv (𝕜 := ℝ) hu_ev] with q hq hdu
    have hqd : 1 - q.2 ^ 2 ≠ 0 := by nlinarith [hq.1.1, hq.1.2]
    have hgq := (hq.2.differentiableAt (by norm_num)).hasFDerivAt.comp q
      ((hT_at hqd).prodMk (hX_at hqd))
    have hprod : fderiv ℝ (fun z ↦ W z * f (Φ z)) q = _ := ((hW_at hqd).fun_mul hgq).fderiv
    rw [hdu, hprod]
    refine ⟨?_, ?_⟩ <;> simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    rw [show (A q, B q) = A q • ((1 : ℝ), (0 : ℝ)) + B q • (0, 1) by ext <;> simp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
  have hf_φ : HasFDerivAt (fun q ↦ f (Φ q)) ((fderiv ℝ f (t, r)).comp dΦ) (τ, ρ) := by
    rw [← hΦ_eq]
    exact (by rw [hΦ_eq]; exact hf_diff :
      DifferentiableAt ℝ f (Φ (τ, ρ))).hasFDerivAt.comp (τ, ρ) hΦ_at0
  have hd_φ (v : ℝ × ℝ) : HasFDerivAt (fun q ↦ fderiv ℝ f (Φ q) v)
      (((fderiv ℝ (fderiv ℝ f) (t, r)).flip v).comp dΦ) (τ, ρ) := by
    have hdf_at : DifferentiableAt ℝ (fderiv ℝ f) (Φ (τ, ρ)) := by rw [hΦ_eq]; exact hdf_diff
    have h1 : HasFDerivAt (fun z ↦ fderiv ℝ f z v)
        ((fderiv ℝ (fderiv ℝ f) (Φ (τ, ρ))).flip v) (Φ (τ, ρ)) :=
      (hdf_at.hasFDerivAt.clm_apply (hasFDerivAt_const v (Φ (τ, ρ)))).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
    rw [← hΦ_eq]; exact h1.comp (τ, ρ) hΦ_at0
  have hdu_fst : HasFDerivAt (fun q ↦ fderiv ℝ u q (1, 0)) _ (τ, ρ) :=
    (hW0.mul (hd_φ (1, 0))).congr_of_eventuallyEq (hu_fderiv_ev.mono fun _ h ↦ h.1)
  have hdu_snd : HasFDerivAt (fun q ↦ fderiv ℝ u q (0, 1)) _ (τ, ρ) :=
    ((hW0.mul ((hA0.mul (hd_φ (1, 0))).fun_add (hB0.mul (hd_φ (0, 1))))).fun_add
      (hf_φ.mul hA0)).congr_of_eventuallyEq (hu_fderiv_ev.mono fun _ h ↦ h.2)
  have hu_τ : deriv (fun s ↦ ψ s ρ σ) τ = W (τ, ρ) * fderiv ℝ f (t, r) (1, 0) := by
    rw [show deriv (fun s ↦ ψ s ρ σ) τ = deriv (fun s ↦ u (s, ρ)) τ from rfl,
      (hasDerivAt_fderiv_slice_fst (hu_cd.differentiableAt (by norm_num))).deriv]
    simpa only [hΦ_eq] using hu_fderiv_ev.self_of_nhds.1
  have hu_ρ : deriv (fun y ↦ ψ τ y σ) ρ =
      W (τ, ρ) * (A (τ, ρ) * fderiv ℝ f (t, r) (1, 0) + B (τ, ρ) * fderiv ℝ f (t, r) (0, 1)) +
        f (t, r) * A (τ, ρ) := by
    rw [show deriv (fun y ↦ ψ τ y σ) ρ = deriv (fun y ↦ u (τ, y)) ρ from rfl,
      (hasDerivAt_fderiv_slice_snd (hu_cd.differentiableAt (by norm_num))).deriv]
    simpa only [hΦ_eq] using hu_fderiv_ev.self_of_nhds.2
  have hf_tt : deriv (deriv (fun s ↦ ϕ (s, r • (σ : Space3)))) t =
      fderiv ℝ (fderiv ℝ f) (t, r) (1, 0) (1, 0) := by
    have hclm := hdf_diff.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (t, r))
    rw [show (fun s ↦ ϕ (s, r • (σ : Space3))) = fun s ↦ f (s, r) from rfl,
      (hasDerivAt_deriv_slice_fst_fst (u := fun s y ↦ f (s, y)) hf).deriv, hclm.fderiv]; simp
  have hf_rr : deriv (deriv (fun y ↦ ϕ (t, y • (σ : Space3)))) r =
      fderiv ℝ (fderiv ℝ f) (t, r) (0, 1) (0, 1) := by
    have hclm := hdf_diff.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (t, r))
    rw [show (fun y ↦ ϕ (t, y • (σ : Space3))) = fun y ↦ f (t, y) from rfl,
      (hasDerivAt_deriv_slice_snd_snd (u := fun s y ↦ f (s, y)) hf).deriv, hclm.fderiv]; simp
  have hϕx : ContDiffAt ℝ 2 (fun x : Space3 ↦ ϕ (t, x)) (r • (σ : Space3)) :=
    hϕ.comp (r • (σ : Space3)) (contDiff_const.prodMk contDiff_id).contDiffAt
  have hpol := TauCeti.laplacian_polar_decomp (n := 2) hr_pos hϕx
  let ϕ_sph : UnitSphere2 → ℝ := fun η ↦ ϕ (t, r • (η : Space3))
  have hLB_smul : laplaceBeltrami (𝓡 2) (ψ τ ρ) σ =
      (poincareOmega R ρ)⁻¹ * laplaceBeltrami (𝓡 2) ϕ_sph σ := by
    let _ : IsManifold (𝓡 2) ((1 : ℕ∞ω) + 1) UnitSphere2 := by
      simpa only [one_add_one_eq_two] using (inferInstance : IsManifold (𝓡 2) 2 UnitSphere2)
    have hϕ_sph_cd : ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 ϕ_sph σ := by
      have h1 : ContDiffAt ℝ 2 (fun x : Space3 ↦ ϕ (t, r • x)) (σ : Space3) :=
        hϕ.comp (σ : Space3)
          ((contDiff_const (c := t)).prodMk ((contDiff_const (c := r)).smul contDiff_id)).contDiffAt
      exact h1.contMDiffAt.comp σ (contMDiff_coe_sphere (E := Space3) (n := 2) (m := 2) σ)
    have hgr : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
        (fun η ↦ (⟨η, mgradient (𝓡 2) ϕ_sph η⟩ : TangentBundle (𝓡 2) UnitSphere2)) σ :=
      (contMDiffAt_mgradient (n := 1)
        (by simpa only [one_add_one_eq_two] using hϕ_sph_cd)).mdifferentiableAt one_ne_zero
    rw [show ψ τ ρ = (poincareOmega R ρ)⁻¹ • ϕ_sph from funext fun η ↦ hψ τ ρ η hρ0 hρ1,
      laplaceBeltrami_def, mgradient_smul,
      TauCeti.Manifold.divergence_smul (𝓡 2) (poincareOmega R ρ)⁻¹ (mgradient (𝓡 2) ϕ_sph) σ hgr,
      ← laplaceBeltrami_def]
  have hψ_val : ψ τ ρ σ = (poincareOmega R ρ)⁻¹ * ϕ (t, r • (σ : Space3)) :=
    hψ τ ρ σ hρ0 hρ1
  have hnonlin : poincareOmega R ρ ^ 3 *
      (((1 + ρ ^ 2) ^ 2 / (4 * R ^ 2)) * poincareOmega R ρ ^ (p - 3) * (ψ τ ρ σ) ^ p) =
      (poincareL R ρ) ^ 2 * (ϕ (t, r • (σ : Space3))) ^ p := by
    have hp_eq : poincareOmega R ρ ^ 3 * poincareOmega R ρ ^ (p - 3) = poincareOmega R ρ ^ p := by
      rw [← pow_add, Nat.add_sub_cancel' hp]
    rw [hψ_val, mul_pow, inv_pow, poincareL_apply]
    calc poincareOmega R ρ ^ 3 *
          (((1 + ρ ^ 2) ^ 2 / (4 * R ^ 2)) * poincareOmega R ρ ^ (p - 3) *
            ((poincareOmega R ρ ^ p)⁻¹ * ϕ (t, r • (σ : Space3)) ^ p))
        = ((1 + ρ ^ 2) ^ 2 / (4 * R ^ 2)) *
            (poincareOmega R ρ ^ 3 * poincareOmega R ρ ^ (p - 3) * (poincareOmega R ρ ^ p)⁻¹) *
            ϕ (t, r • (σ : Space3)) ^ p := by ring
      _ = ((1 + ρ ^ 2) / (2 * R)) ^ 2 * ϕ (t, r • (σ : Space3)) ^ p := by
            rw [hp_eq, mul_inv_cancel₀ (pow_ne_zero p hOm_pos.ne'), mul_one]; ring
  have hsymm : fderiv ℝ (fderiv ℝ f) (t, r) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ f) (t, r) (1, 0) (0, 1) := by
    have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1))
      (hdf_diff.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (t, r))).fderiv
    have h2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, 0))
      (hdf_diff.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (t, r))).fderiv
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add] at h1 h2
    rw [← h1, ← h2]; exact (TauCeti.fderiv_fderiv_apply_comm hf (by simp) (0, 1) (1, 0)).symm
  have hlin' (a b : ℝ) : fderiv ℝ f (t, r) (a, b) =
      a * fderiv ℝ f (t, r) (1, 0) + b * fderiv ℝ f (t, r) (0, 1) := by
    rw [show (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hbilin' (a b c d : ℝ) : fderiv ℝ (fderiv ℝ f) (t, r) (a, b) (c, d) =
      a * c * fderiv ℝ (fderiv ℝ f) (t, r) (1, 0) (1, 0) +
        (a * d + b * c) * fderiv ℝ (fderiv ℝ f) (t, r) (1, 0) (0, 1) +
        b * d * fderiv ℝ (fderiv ℝ f) (t, r) (0, 1) (0, 1) := by
    have hL : ∀ w : ℝ × ℝ, fderiv ℝ (fderiv ℝ f) (t, r) (a, b) w =
        a * fderiv ℝ (fderiv ℝ f) (t, r) (1, 0) w +
          b * fderiv ℝ (fderiv ℝ f) (t, r) (0, 1) w := fun w ↦ by
      rw [show (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
        map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    rw [hL (c, d),
      show (c, d) = c • ((1 : ℝ), (0 : ℝ)) + d • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_add, map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hsymm]; ring
  have hu_ττ : deriv (deriv (fun s ↦ ψ s ρ σ)) τ =
      W (τ, ρ) * fderiv ℝ (fderiv ℝ f) (t, r) (1, 0) (1, 0) := by
    rw [show (fun s ↦ ψ s ρ σ) = fun s ↦ u (s, ρ) from rfl,
      (hasDerivAt_deriv_slice_fst_fst (u := fun s y ↦ u (s, y)) hu_cd).deriv, hdu_fst.fderiv]
    simp only [dΦ, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      mul_zero, add_zero, hΦ_eq]
  have hu_τρ : deriv (fun y ↦ deriv (fun s ↦ ψ s y σ) τ) ρ =
      A (τ, ρ) * fderiv ℝ f (t, r) (1, 0) +
        W (τ, ρ) * (A (τ, ρ) * fderiv ℝ (fderiv ℝ f) (t, r) (1, 0) (1, 0) +
          B (τ, ρ) * fderiv ℝ (fderiv ℝ f) (t, r) (1, 0) (0, 1)) := by
    rw [show (fun y ↦ deriv (fun s ↦ ψ s y σ) τ) = fun y ↦ deriv (fun s ↦ u (s, y)) τ from rfl,
      (hasDerivAt_deriv_slice_fst_snd (u := fun s y ↦ u (s, y)) hu_cd).deriv, hdu_fst.fderiv]
    simp only [dΦ, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      mul_one, zero_add, hΦ_eq]
    rw [hbilin' (A (τ, ρ)) (B (τ, ρ)) 1 0]; ring
  have hu_ρρ : deriv (deriv (fun y ↦ ψ τ y σ)) ρ =
      W (τ, ρ) * (A (τ, ρ) ^ 2 * fderiv ℝ (fderiv ℝ f) (t, r) (1, 0) (1, 0) +
          2 * A (τ, ρ) * B (τ, ρ) * fderiv ℝ (fderiv ℝ f) (t, r) (1, 0) (0, 1) +
          B (τ, ρ) ^ 2 * fderiv ℝ (fderiv ℝ f) (t, r) (0, 1) (0, 1) +
          (4 * R * (1 + 3 * ρ ^ 2) / (1 - ρ ^ 2) ^ 3) * fderiv ℝ f (t, r) (1, 0) +
          (4 * R * ρ * (3 + ρ ^ 2) / (1 - ρ ^ 2) ^ 3) * fderiv ℝ f (t, r) (0, 1)) +
        2 * A (τ, ρ) * (A (τ, ρ) * fderiv ℝ f (t, r) (1, 0) + B (τ, ρ) * fderiv ℝ f (t, r) (0, 1)) +
        f (t, r) * (4 * R * (1 + 3 * ρ ^ 2) / (1 - ρ ^ 2) ^ 3) := by
    rw [show (fun y ↦ ψ τ y σ) = fun y ↦ u (τ, y) from rfl,
      (hasDerivAt_deriv_slice_snd_snd (u := fun s y ↦ u (s, y)) hu_cd).deriv, hdu_snd.fderiv]
    simp only [dΦ, Pi.mul_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      mul_one, zero_add, hΦ_eq]
    rw [hbilin' (A (τ, ρ)) (B (τ, ρ)) 1 0, hbilin' (A (τ, ρ)) (B (τ, ρ)) 0 1,
      hlin' (A (τ, ρ)) (B (τ, ρ))]; ring
  have hfr_eq : deriv (fun y ↦ ϕ (t, y • (σ : Space3))) r = fderiv ℝ f (t, r) (0, 1) :=
    (hasDerivAt_fderiv_slice_snd hf_diff).deriv
  have hlin_alg := poincare_pullback_alg R ρ (fderiv ℝ f (t, r) (1, 0))
    (fderiv ℝ f (t, r) (0, 1)) (fderiv ℝ (fderiv ℝ f) (t, r) (1, 0) (1, 0))
    (fderiv ℝ (fderiv ℝ f) (t, r) (1, 0) (0, 1)) (fderiv ℝ (fderiv ℝ f) (t, r) (0, 1) (0, 1))
    (ϕ (t, (2 * R * ρ / (1 - ρ ^ 2)) • (σ : Space3)))
    (laplaceBeltrami (𝓡 2) (fun η : UnitSphere2 ↦
      ϕ (t, (2 * R * ρ / (1 - ρ ^ 2)) • (η : Space3))) σ)
    hR.ne' hρ0.ne' hs0.ne'
  dsimp only [f, r] at hlin_alg
  rw [poincareRadius_apply] at hlin_alg
  rw [Nat.cast_ofNat] at hpol
  rw [poincareWaveLHS_apply, mul_add, hnonlin, minkowskiWaveOp_apply,
    mul_add ((poincareL R ρ) ^ 2),
    show (t, r • (σ : Space3)).1 = t from rfl,
    show (t, r • (σ : Space3)).2 = r • (σ : Space3) from rfl,
    hpol, hf_tt, hf_rr, hfr_eq, hu_ττ, hu_τρ, hu_ρρ, hu_τ, hu_ρ, hLB_smul, hψ_val,
    poincareOmega_apply, poincareL_apply]
  dsimp only [ϕ_sph, r, W, A, B, f]; rw [poincareRadius_apply]
  rw [hlin_alg]

/-- Rescaled Poincaré-ball pullback: `poincareWaveLHS = L² Ω⁻³ (□_η ϕ + ϕ^p)` for `3 ≤ p`. -/
theorem poincareWaveLHS_eq_poincareL_sq_mul_zpow_minkowskiWaveOp {p : ℕ} (hp : 3 ≤ p)
    {R τ ρ : ℝ} (hR : 0 < R) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (σ : UnitSphere2)
    {ϕ : Sp4 → ℝ} {ψ : SphField}
    (hϕ : ContDiffAt ℝ 2 ϕ
      (τ + poincareHeightRho R ρ, poincareRadius R ρ • (σ : Space3)))
    (hψ : ∀ s y (η : UnitSphere2), 0 < y → y < 1 → ψ s y η = (poincareOmega R y)⁻¹ *
      ϕ (s + poincareHeightRho R y, poincareRadius R y • (η : Space3))) :
    let t := τ + poincareHeightRho R ρ
    let r := poincareRadius R ρ
    poincareWaveLHS p R ψ τ ρ σ = (poincareL R ρ) ^ 2 * (poincareOmega R ρ) ^ (-3 : ℤ) *
      (minkowskiWaveOp ϕ (t, r • (σ : Space3)) + (ϕ (t, r • (σ : Space3))) ^ p) := by
  intro t r
  have hs0 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hOm_ne : poincareOmega R ρ ≠ 0 := by rw [poincareOmega_apply]; positivity
  have hpb := minkowskiWaveOp_poincare_pullback hp hR hρ0 hρ1 σ hϕ hψ
  rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
  rw [eq_comm, mul_assoc, mul_left_comm, ← hpb]
  field_simp [hOm_ne]

/-- Equivalence between the Minkowski focusing wave equation `□_η ϕ + ϕ^p = 0` and the
Poincaré-ball conformal wave equation `poincareWaveLHS p R ψ = 0` (`eq:poincare_equation`). -/
theorem minkowskiWaveOp_add_pow_eq_zero_iff_poincareWaveLHS_eq_zero {p : ℕ} (hp : 3 ≤ p)
    {R τ ρ : ℝ} (hR : 0 < R) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (σ : UnitSphere2)
    {ϕ : Sp4 → ℝ} {ψ : SphField}
    (hϕ : ContDiffAt ℝ 2 ϕ
      (τ + poincareHeightRho R ρ, poincareRadius R ρ • (σ : Space3)))
    (hψ : ∀ s y (η : UnitSphere2), 0 < y → y < 1 → ψ s y η = (poincareOmega R y)⁻¹ *
      ϕ (s + poincareHeightRho R y, poincareRadius R y • (η : Space3))) :
    let t := τ + poincareHeightRho R ρ
    let r := poincareRadius R ρ
    minkowskiWaveOp ϕ (t, r • (σ : Space3)) + (ϕ (t, r • (σ : Space3))) ^ p = 0 ↔
      poincareWaveLHS p R ψ τ ρ σ = 0 := by
  intro t r
  have hs0 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hOm_pos : 0 < poincareOmega R ρ := by rw [poincareOmega_apply]; positivity
  have hL_pos : 0 < poincareL R ρ := by rw [poincareL_apply]; positivity
  have hpb := minkowskiWaveOp_poincare_pullback hp hR hρ0 hρ1 σ hϕ hψ
  dsimp only at hpb
  constructor
  · intro h
    rw [h, mul_zero] at hpb
    exact (mul_eq_zero.mp hpb).resolve_left (pow_ne_zero 3 hOm_pos.ne')
  · intro h
    rw [h, mul_zero, eq_comm, mul_eq_zero] at hpb
    exact hpb.resolve_left (pow_ne_zero 2 hL_pos.ne')

end PoincarePullback

/-! ### 2. Appendix A: Spherical vs. Cartesian Regular-Ball Operators (`app:numerics`) -/

section SphericalCartesianOperators

/-- On a ray `ρ • (σ : Space3)`, the Cartesian Euler operator `radialEulerOp` equals the
one-dimensional radial Euler operator `radialEuler1D` (`app:numerics`). -/
theorem radialEulerOp_apply_sphere {U : Space3 → ℝ} {ρ : ℝ} {σ : UnitSphere2}
    (hU : DifferentiableAt ℝ U (ρ • (σ : Space3))) :
    radialEulerOp U (ρ • (σ : Space3)) = radialEuler1D (fun r ↦ U (r • (σ : Space3))) ρ := by
  rw [radialEulerOp_apply, radialEuler1D_apply, map_smul, smul_eq_mul,
    (hasDerivAt_comp_smul_ray hU).deriv]

private lemma hasFDerivAt_radialEulerOp {U : Space3 → ℝ} {χ : Space3}
    (hU : ContDiffAt ℝ 2 U χ) :
    HasFDerivAt (radialEulerOp U)
      (((fderiv ℝ (fderiv ℝ U) χ).flip χ) + fderiv ℝ U χ) χ := by
  have hDF : DifferentiableAt ℝ (fderiv ℝ U) χ :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine ((hDF.hasFDerivAt.clm_apply (hasFDerivAt_id χ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ radialEulerOp_apply U y)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [add_comm]

/-- If `U` is `C²` at `χ`, then `radialEulerOp U` is differentiable at `χ`. -/
theorem differentiableAt_radialEulerOp {U : Space3 → ℝ} {χ : Space3}
    (hU : ContDiffAt ℝ 2 U χ) : DifferentiableAt ℝ (radialEulerOp U) χ :=
  (hasFDerivAt_radialEulerOp hU).differentiableAt

/-- Iterated Cartesian radial Euler operator `𝒟_ρ (𝒟_ρ U)` along a sphere ray:
`𝒟_ρ² U (ρ σ) = ρ² ∂_ρ² U(ρ σ) + ρ ∂_ρ U(ρ σ)` (`app:numerics`). -/
theorem radialEulerOp_twice_sphere {U : Space3 → ℝ} {ρ : ℝ} {σ : UnitSphere2}
    (hU : ContDiffAt ℝ 2 U (ρ • (σ : Space3))) :
    radialEulerOp (radialEulerOp U) (ρ • (σ : Space3)) =
      ρ ^ 2 * deriv (deriv (fun r ↦ U (r • (σ : Space3)))) ρ +
        ρ * deriv (fun r ↦ U (r • (σ : Space3))) ρ := by
  have hU_diff : DifferentiableAt ℝ U (ρ • (σ : Space3)) := hU.differentiableAt (by norm_num)
  rw [radialEulerOp_apply, (hasFDerivAt_radialEulerOp hU).fderiv]
  simp only [add_apply, ContinuousLinearMap.flip_apply, deriv_deriv_comp_smul_ray hU,
    (hasDerivAt_comp_smul_ray hU_diff).deriv, map_smul, smul_apply, smul_eq_mul]
  ring

/-- Polar decomposition of the Euclidean Laplacian on `Space3` (`app:numerics`):
`Δ U (ρ σ) = U_{ρρ} + (2/ρ) U_ρ + (1/ρ²) Δ_{S²} U`. -/
theorem laplacian_eq_spherical_radial {U : Space3 → ℝ} {ρ : ℝ} {σ : UnitSphere2}
    (hρ : 0 < ρ) (hU : ContDiffAt ℝ 2 U (ρ • (σ : Space3))) :
    laplacian U (ρ • (σ : Space3)) =
      deriv (deriv (fun r ↦ U (r • (σ : Space3)))) ρ +
        (2 / ρ) * deriv (fun r ↦ U (r • (σ : Space3))) ρ +
        (1 / ρ ^ 2) * laplaceBeltrami (𝓡 2) (fun η : UnitSphere2 ↦ U (ρ • (η : Space3))) σ := by
  simpa only [Nat.cast_ofNat] using TauCeti.laplacian_polar_decomp (n := 2) hρ hU

end SphericalCartesianOperators

/-! ### 3. Appendix A: Regular-Ball First-Order System Equivalences -/

section RegularBallSystemEquiv

/-- Smooth Laplacian coefficient identity `D(R, ρ) = L(R, ρ)²` (`app:numerics`). -/
theorem poincareBallD_eq_poincareL_sq (R ρ : ℝ) :
    poincareBallD R ρ = (poincareL R ρ) ^ 2 := by
  rw [poincareBallD_apply, poincareL_apply]; ring

/-- Smooth second-radial-derivative cancellation `D(R, ρ) - ρ²/R² = Ω(R, ρ)²` (`app:numerics`). -/
theorem poincareBallD_sub_sq_div_sq (R ρ : ℝ) :
    poincareBallD R ρ - ρ ^ 2 / R ^ 2 = poincareOmega R ρ ^ 2 := by
  rw [poincareBallD_apply, poincareOmega_apply]
  by_cases hR : R = 0
  · simp [hR]
  · field_simp [hR]; ring

/-- Smooth first-radial-derivative coefficient identity matching `poincareWaveLHS`
(`app:numerics`). -/
theorem poincareBallCW_radial_coeff_eq {R ρ : ℝ} (hR : R ≠ 0) (hρ : ρ ≠ 0) :
    poincareBallD R ρ * (2 / ρ) - ρ / R ^ 2 + ρ * poincareBallCW R ρ =
      -(poincareOmega R ρ * (2 * ρ ^ 4 + 3 * ρ ^ 2 - 1) / (R * ρ * (1 + ρ ^ 2))) := by
  have h1p : 1 + ρ ^ 2 ≠ 0 := by positivity
  rw [poincareBallD_apply, poincareBallCW_apply, poincareOmega_apply]
  field_simp [hR, hρ, h1p]; ring

/-- Smooth `U`-potential coefficient identity matching `poincareWaveLHS` (`app:numerics`). -/
theorem poincareBallCU_eq_coeff (R ρ : ℝ) :
    poincareBallCU R ρ = -(poincareOmega R ρ * (3 + ρ ^ 2) / (R * (1 + ρ ^ 2))) := by
  rw [poincareBallCU_apply, poincareOmega_apply]
  by_cases hR : R = 0
  · simp [hR]
  · have h1p : 1 + ρ ^ 2 ≠ 0 := by positivity
    field_simp [hR, h1p]

/-- Smooth `Π`-damping coefficient identity matching `poincareWaveLHS` (`app:numerics`). -/
theorem poincareBallCPi_eq_coeff (R ρ : ℝ) :
    poincareBallCPi R ρ = -((3 + ρ ^ 2) / (R * (1 + ρ ^ 2))) := by
  rw [poincareBallCPi_apply]

private lemma regularBall_slice_relations {U P W : ℝ → Space3 → ℝ} {τ ρ : ℝ} {σ : UnitSphere2}
    (hρ : 0 < ρ)
    (hU : ContDiffAt ℝ 2 (fun z : Sp4 ↦ U z.1 z.2) (τ, ρ • (σ : Space3)))
    (hP : ∀ᶠ z : Sp4 in 𝓝 (τ, ρ • (σ : Space3)), P z.1 z.2 = deriv (fun s ↦ U s z.2) z.1)
    (hW : ∀ᶠ χ : Space3 in 𝓝 (ρ • (σ : Space3)), W τ χ = radialEulerOp (U τ) χ) :
    let ψ : SphField := fun s r η ↦ U s (r • (η : Space3))
    ‖ρ • (σ : Space3)‖ = ρ ∧
      P τ (ρ • (σ : Space3)) = deriv (fun s ↦ ψ s ρ σ) τ ∧
      deriv (fun s ↦ P s (ρ • (σ : Space3))) τ = deriv (deriv (fun s ↦ ψ s ρ σ)) τ ∧
      radialEulerOp (P τ) (ρ • (σ : Space3)) =
        ρ * deriv (fun r ↦ deriv (fun s ↦ ψ s r σ) τ) ρ ∧
      W τ (ρ • (σ : Space3)) = ρ * deriv (fun r ↦ ψ τ r σ) ρ ∧
      radialEulerOp (W τ) (ρ • (σ : Space3)) =
        ρ ^ 2 * deriv (deriv (fun r ↦ ψ τ r σ)) ρ + ρ * deriv (fun r ↦ ψ τ r σ) ρ ∧
      laplacian (U τ) (ρ • (σ : Space3)) =
        deriv (deriv (fun r ↦ ψ τ r σ)) ρ + (2 / ρ) * deriv (fun r ↦ ψ τ r σ) ρ +
          (1 / ρ ^ 2) * laplaceBeltrami (𝓡 2) (ψ τ ρ) σ := by
  intro ψ
  have hnorm : ‖ρ • (σ : Space3)‖ = ρ := by
    rw [norm_smul, Real.norm_of_nonneg hρ.le, norm_eq_of_mem_sphere σ, mul_one]
  have hUτ : ContDiffAt ℝ 2 (U τ) (ρ • (σ : Space3)) :=
    hU.comp (ρ • (σ : Space3)) (contDiff_const.prodMk contDiff_id).contDiffAt
  have hUτ_diff : DifferentiableAt ℝ (U τ) (ρ • (σ : Space3)) :=
    hUτ.differentiableAt (by norm_num)
  have hPτ_ev : P τ =ᶠ[𝓝 (ρ • (σ : Space3))] fun χ ↦ deriv (fun s ↦ U s χ) τ :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hP
  have hU_near : ∀ᶠ χ in 𝓝 (ρ • (σ : Space3)),
      DifferentiableAt ℝ (fun z : Sp4 ↦ U z.1 z.2) (τ, χ) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually
      ((hU.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))
  have hP_fderiv_ev : P τ =ᶠ[𝓝 (ρ • (σ : Space3))]
      fun χ ↦ fderiv ℝ (fun z : Sp4 ↦ U z.1 z.2) (τ, χ) (1, 0) := by
    filter_upwards [hPτ_ev, hU_near] with χ hPχ hUχ
    rw [hPχ, (hasDerivAt_fderiv_slice_fst hUχ).deriv]
  have hPτ_diff : DifferentiableAt ℝ (P τ) (ρ • (σ : Space3)) := by
    have hDF : ContDiffAt ℝ 1 (fun χ ↦ fderiv ℝ (fun z : Sp4 ↦ U z.1 z.2) (τ, χ) (1, 0))
        (ρ • (σ : Space3)) :=
      ((hU.fderiv_right (m := 1) (by norm_num)).comp (ρ • (σ : Space3))
        (contDiff_const.prodMk contDiff_id).contDiffAt).clm_apply contDiffAt_const
    exact (hDF.differentiableAt one_ne_zero).congr_of_eventuallyEq hP_fderiv_ev
  have hP_val : P τ (ρ • (σ : Space3)) = deriv (fun s ↦ ψ s ρ σ) τ := hP.self_of_nhds
  have hdP_val : deriv (fun s ↦ P s (ρ • (σ : Space3))) τ = deriv (deriv (fun s ↦ ψ s ρ σ)) τ :=
    Filter.EventuallyEq.deriv_eq
      ((continuous_id.prodMk continuous_const).continuousAt.eventually hP)
  have hEP_val : radialEulerOp (P τ) (ρ • (σ : Space3)) =
      ρ * deriv (fun r ↦ deriv (fun s ↦ ψ s r σ) τ) ρ := by
    rw [radialEulerOp_apply_sphere hPτ_diff, radialEuler1D_apply]
    have hPr : (fun r ↦ P τ (r • (σ : Space3))) =ᶠ[𝓝 ρ] fun r ↦ deriv (fun s ↦ ψ s r σ) τ :=
      (Continuous.prodMk continuous_const (continuous_id.smul continuous_const) :
        Continuous fun r : ℝ ↦ (τ, r • (σ : Space3))).continuousAt.eventually hP
    rw [hPr.deriv_eq]
  have hW_val : W τ (ρ • (σ : Space3)) = ρ * deriv (fun r ↦ ψ τ r σ) ρ := by
    rw [hW.self_of_nhds, radialEulerOp_apply_sphere hUτ_diff, radialEuler1D_apply]
  have hEW_val : radialEulerOp (W τ) (ρ • (σ : Space3)) =
      ρ ^ 2 * deriv (deriv (fun r ↦ ψ τ r σ)) ρ + ρ * deriv (fun r ↦ ψ τ r σ) ρ := by
    rw [radialEulerOp_apply, Filter.EventuallyEq.fderiv_eq hW, ← radialEulerOp_apply,
      radialEulerOp_twice_sphere hUτ]
  have hΔU_val := laplacian_eq_spherical_radial hρ hUτ
  exact ⟨hnorm, hP_val, hdP_val, hEP_val, hW_val, hEW_val, hΔU_val⟩

/-- Exact algebraic equivalence between the homothetic first-order regular-ball evolution
operator and `homotheticWaveLHS` (`app:numerics`, Section A.1, "Regularity at the origin"). -/
theorem homotheticRegularBallRHS_sub_deriv_eq_homotheticWaveLHS
    {p : ℕ} (hp : 3 ≤ p) (R : ℝ) {U P W : ℝ → Space3 → ℝ} {τ ρ : ℝ} {σ : UnitSphere2}
    (hρ : 0 < ρ)
    (hU : ContDiffAt ℝ 2 (fun z : Sp4 ↦ U z.1 z.2) (τ, ρ • (σ : Space3)))
    (hP : ∀ᶠ z : Sp4 in 𝓝 (τ, ρ • (σ : Space3)), P z.1 z.2 = deriv (fun s ↦ U s z.2) z.1)
    (hW : ∀ᶠ χ : Space3 in 𝓝 (ρ • (σ : Space3)), W τ χ = radialEulerOp (U τ) χ) :
    let ψ : SphField := fun s r η ↦ U s (r • (η : Space3))
    homotheticRegularBallRHS p R τ (U τ) (P τ) (W τ) (ρ • (σ : Space3)) -
        deriv (fun s ↦ P s (ρ • (σ : Space3))) τ =
      homotheticWaveLHS p R ψ τ ρ σ := by
  intro ψ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  obtain ⟨hnorm, hP_val, hdP_val, hEP_val, hW_val, hEW_val, hΔU_val⟩ :=
    regularBall_slice_relations hρ hU hP hW
  rw [homotheticRegularBallRHS_apply, homotheticWaveLHS_apply, hnorm, hP_val, hdP_val, hEP_val,
    hW_val, hEW_val, hΔU_val]
  dsimp only [ψ]
  ring

/-- The homothetic regular-ball evolution equation `∂_τ Π = homotheticRegularBallRHS` holds
at `(τ, ρ σ)` if and only if `homotheticWaveLHS p R ψ τ ρ σ = 0` (`app:numerics`). -/
theorem deriv_eq_homotheticRegularBallRHS_iff_homotheticWaveLHS_eq_zero
    {p : ℕ} (hp : 3 ≤ p) (R : ℝ) {U P W : ℝ → Space3 → ℝ} {τ ρ : ℝ} {σ : UnitSphere2}
    (hρ : 0 < ρ)
    (hU : ContDiffAt ℝ 2 (fun z : Sp4 ↦ U z.1 z.2) (τ, ρ • (σ : Space3)))
    (hP : ∀ᶠ z : Sp4 in 𝓝 (τ, ρ • (σ : Space3)), P z.1 z.2 = deriv (fun s ↦ U s z.2) z.1)
    (hW : ∀ᶠ χ : Space3 in 𝓝 (ρ • (σ : Space3)), W τ χ = radialEulerOp (U τ) χ) :
    let ψ : SphField := fun s r η ↦ U s (r • (η : Space3))
    deriv (fun s ↦ P s (ρ • (σ : Space3))) τ =
        homotheticRegularBallRHS p R τ (U τ) (P τ) (W τ) (ρ • (σ : Space3)) ↔
      homotheticWaveLHS p R ψ τ ρ σ = 0 := by
  intro ψ
  rw [← homotheticRegularBallRHS_sub_deriv_eq_homotheticWaveLHS hp R hρ hU hP hW, sub_eq_zero,
    eq_comm]

/-- Exact algebraic equivalence between the repaired stationary regular-ball evolution
operator (including `-(2/R) 𝒟_ρ Π`) and `poincareWaveLHS` (`app:numerics`). -/
theorem stationaryRepairedBallRHS_sub_deriv_eq_poincareWaveLHS
    {p : ℕ} (hp : 3 ≤ p) {R : ℝ} (hR : R ≠ 0) {U P W : ℝ → Space3 → ℝ} {τ ρ : ℝ}
    {σ : UnitSphere2} (hρ : 0 < ρ)
    (hU : ContDiffAt ℝ 2 (fun z : Sp4 ↦ U z.1 z.2) (τ, ρ • (σ : Space3)))
    (hP : ∀ᶠ z : Sp4 in 𝓝 (τ, ρ • (σ : Space3)), P z.1 z.2 = deriv (fun s ↦ U s z.2) z.1)
    (hW : ∀ᶠ χ : Space3 in 𝓝 (ρ • (σ : Space3)), W τ χ = radialEulerOp (U τ) χ) :
    let ψ : SphField := fun s r η ↦ U s (r • (η : Space3))
    stationaryRepairedBallRHS p R (U τ) (P τ) (W τ) (ρ • (σ : Space3)) -
        deriv (fun s ↦ P s (ρ • (σ : Space3))) τ =
      poincareWaveLHS p R ψ τ ρ σ := by
  intro ψ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  obtain ⟨hnorm, hP_val, hdP_val, hEP_val, hW_val, hEW_val, hΔU_val⟩ :=
    regularBall_slice_relations hρ hU hP hW
  have hD_L := poincareBallD_eq_poincareL_sq R ρ
  have hD_Om := poincareBallD_sub_sq_div_sq R ρ
  have hCW := poincareBallCW_radial_coeff_eq hR hρ.ne'
  have hCU := poincareBallCU_eq_coeff R ρ
  have hCPi := poincareBallCPi_eq_coeff R ρ
  rw [stationaryRepairedBallRHS_apply, poincareWaveLHS_apply, hnorm, hP_val, hdP_val, hEP_val,
    hW_val, hEW_val, hΔU_val]
  dsimp only [ψ]
  have h1p : 1 + ρ ^ 2 ≠ 0 := by positivity
  rw [poincareBallD_apply, poincareBallCPi_apply, poincareBallCW_apply, poincareBallCU_apply,
    poincareOmega_apply]
  field_simp [hR, hρ.ne', h1p]; ring

/-- The repaired stationary regular-ball evolution equation `∂_τ Π = stationaryRepairedBallRHS`
holds at `(τ, ρ σ)` if and only if `poincareWaveLHS p R ψ τ ρ σ = 0` (`app:numerics`). -/
theorem deriv_eq_stationaryRepairedBallRHS_iff_poincareWaveLHS_eq_zero
    {p : ℕ} (hp : 3 ≤ p) {R : ℝ} (hR : R ≠ 0) {U P W : ℝ → Space3 → ℝ} {τ ρ : ℝ}
    {σ : UnitSphere2} (hρ : 0 < ρ)
    (hU : ContDiffAt ℝ 2 (fun z : Sp4 ↦ U z.1 z.2) (τ, ρ • (σ : Space3)))
    (hP : ∀ᶠ z : Sp4 in 𝓝 (τ, ρ • (σ : Space3)), P z.1 z.2 = deriv (fun s ↦ U s z.2) z.1)
    (hW : ∀ᶠ χ : Space3 in 𝓝 (ρ • (σ : Space3)), W τ χ = radialEulerOp (U τ) χ) :
    let ψ : SphField := fun s r η ↦ U s (r • (η : Space3))
    deriv (fun s ↦ P s (ρ • (σ : Space3))) τ =
        stationaryRepairedBallRHS p R (U τ) (P τ) (W τ) (ρ • (σ : Space3)) ↔
      poincareWaveLHS p R ψ τ ρ σ = 0 := by
  intro ψ
  rw [← stationaryRepairedBallRHS_sub_deriv_eq_poincareWaveLHS hp hR hρ hU hP hW, sub_eq_zero,
    eq_comm]

/-- Exact difference between the paper's displayed stationary regular-ball evolution RHS
(Appendix A, Section A.1, "Regularity at the origin") and the repaired RHS:
`(2 / R) * radialEulerOp P χ`. -/
theorem stationaryDisplayedBallRHS_sub_repaired (p : ℕ) (R : ℝ) (U P W : Space3 → ℝ)
    (χ : Space3) :
    stationaryDisplayedBallRHS p R U P W χ - stationaryRepairedBallRHS p R U P W χ =
      (2 / R) * radialEulerOp P χ := by
  rw [stationaryDisplayedBallRHS_apply, stationaryRepairedBallRHS_apply]; ring

end RegularBallSystemEquiv

/-! ### 4. Appendix A Erratum Witness and Repaired Solution (`app:numerics`) -/

section StationaryBallErratum

/-- Explicit cubic (`p = 3`) ODE-type focusing wave solution `ϕ(t, x) = √2 / (t + 1)` on
`{z : Sp4 | -1 < z.1}`. -/
def erratumPhysicalWave : Sp4 → ℝ := fun z ↦ sqrt 2 / (z.1 + 1)

@[simp, grind =] theorem erratumPhysicalWave_apply (z : Sp4) :
    erratumPhysicalWave z = sqrt 2 / (z.1 + 1) := by rfl

/-- Explicit function-level definition of `erratumPhysicalWave`. -/
theorem erratumPhysicalWave_def : erratumPhysicalWave = fun z : Sp4 ↦ sqrt 2 / (z.1 + 1) := by rfl

/-- `erratumPhysicalWave` is a classical cubic focusing wave solution on `{(t, x) | -1 < t}`. -/
theorem erratumPhysicalWave_isFocusingWaveSolutionOn :
    IsFocusingWaveSolutionOn 3 {z : Sp4 | -1 < z.1} erratumPhysicalWave := by
  refine (isFocusingWaveSolutionOn_iff 3 {z : Sp4 | -1 < z.1} erratumPhysicalWave).mpr
    ⟨⟨1, rfl⟩, le_rfl, ?_, fun z (hz : -1 < z.1) ↦ ?_⟩
  · exact contDiffOn_const.div (contDiffOn_fst.add contDiffOn_const) fun z (hz : -1 < z.1) ↦
      by linarith
  · obtain ⟨t, x⟩ := z
    have ht : -1 < t := hz
    have ht1 : t + 1 ≠ 0 := by linarith
    have hd1 : ∀ᶠ s in 𝓝 t, deriv (fun u ↦ erratumPhysicalWave (u, x)) s =
        -(sqrt 2) / (s + 1) ^ 2 := by
      filter_upwards [(isOpen_Ioi.preimage (continuous_id.add continuous_const)).mem_nhds
        (show (0 : ℝ) < t + 1 by linarith)] with s (hs : 0 < s + 1)
      have h1 : HasDerivAt (fun u ↦ u + 1) 1 s := by simpa using (hasDerivAt_id s).add_const 1
      have h2 : HasDerivAt (fun u ↦ erratumPhysicalWave (u, x)) (-(sqrt 2) / (s + 1) ^ 2) s := by
        refine ((hasDerivAt_const s (sqrt 2)).fun_div h1 hs.ne').congr_deriv ?_
        ring
      exact h2.deriv
    have hd2 : deriv (deriv (fun s ↦ erratumPhysicalWave (s, x))) t =
        2 * sqrt 2 / (t + 1) ^ 3 := by
      rw [Filter.EventuallyEq.deriv_eq hd1]
      have h1 : HasDerivAt (fun s : ℝ ↦ (s + 1) ^ 2) (2 * (t + 1)) t :=
        (((hasDerivAt_id t).add_const (1 : ℝ)).fun_pow 2).congr_deriv (by simp)
      have h2 : HasDerivAt (fun s : ℝ ↦ -(sqrt 2) / (s + 1) ^ 2)
          (2 * sqrt 2 / (t + 1) ^ 3) t := by
        refine ((hasDerivAt_const t (-(sqrt 2))).fun_div h1 (pow_ne_zero 2 ht1)).congr_deriv ?_
        field_simp [ht1]; ring
      exact h2.deriv
    have hΔ : laplacian (fun y : Space3 ↦ erratumPhysicalWave (t, y)) x = 0 := by
      change laplacian (fun _ : Space3 ↦ sqrt 2 / (t + 1)) x = 0
      rw [laplacian_const]; rfl
    have hsq3 : sqrt 2 ^ 3 = 2 * sqrt 2 := by
      rw [pow_succ, sq_sqrt (by norm_num)]
    rw [minkowskiWaveOp_apply, show (t, x).1 = t from rfl, show (t, x).2 = x from rfl, hd2, hΔ,
      erratumPhysicalWave_apply]
    change -(2 * sqrt 2 / (t + 1) ^ 3) + 0 + (sqrt 2 / (t + 1)) ^ 3 = 0
    rw [div_pow, hsq3]; ring

/-- Conformal Poincaré-ball field `U(τ, χ) = 2 √2 / (τ (1 - ‖χ‖²) + 2)` pulled back from
`erratumPhysicalWave` at curvature radius `R = 1`. -/
def erratumConformalU (τ : ℝ) (χ : Space3) : ℝ := 2 * sqrt 2 / (τ * (1 - ‖χ‖ ^ 2) + 2)

@[simp, grind =] theorem erratumConformalU_apply (τ : ℝ) (χ : Space3) :
    erratumConformalU τ χ = 2 * sqrt 2 / (τ * (1 - ‖χ‖ ^ 2) + 2) := by rfl

/-- Explicit function-level definition of `erratumConformalU`. -/
theorem erratumConformalU_def (τ : ℝ) :
    erratumConformalU τ = fun χ ↦ 2 * sqrt 2 / (τ * (1 - ‖χ‖ ^ 2) + 2) := by rfl

/-- Time-derivative field `Π(τ, χ) = ∂_τ U(τ, χ)` for the erratum witness. -/
def erratumConformalPi (τ : ℝ) (χ : Space3) : ℝ := deriv (fun s ↦ erratumConformalU s χ) τ

@[simp, grind =] theorem erratumConformalPi_apply (τ : ℝ) (χ : Space3) :
    erratumConformalPi τ χ = deriv (fun s ↦ erratumConformalU s χ) τ := by rfl

/-- Explicit function-level definition of `erratumConformalPi`. -/
theorem erratumConformalPi_def (τ : ℝ) :
    erratumConformalPi τ = fun χ ↦ deriv (fun s ↦ erratumConformalU s χ) τ := by rfl

/-- Radial Euler field `W(τ, χ) = 𝒟_ρ U(τ, χ)` for the erratum witness. -/
def erratumConformalW (τ : ℝ) (χ : Space3) : ℝ := radialEulerOp (erratumConformalU τ) χ

@[simp, grind =] theorem erratumConformalW_apply (τ : ℝ) (χ : Space3) :
    erratumConformalW τ χ = radialEulerOp (erratumConformalU τ) χ := by rfl

/-- Explicit function-level definition of `erratumConformalW`. -/
theorem erratumConformalW_def (τ : ℝ) :
    erratumConformalW τ = fun χ ↦ radialEulerOp (erratumConformalU τ) χ := by rfl

/-- On the open unit ball `‖χ‖ < 1` (for `0 ≤ τ`), `erratumConformalU` equals the conformal
Poincaré-ball pullback `Ω(1, ‖χ‖)⁻¹ · erratumPhysicalWave(poincareToMinkowski 1 (τ, χ))`. -/
theorem erratumConformalU_eq_pullback {τ : ℝ} {χ : Space3} (hτ : 0 ≤ τ) (hχ : ‖χ‖ < 1) :
    erratumConformalU τ χ =
      (poincareOmega 1 ‖χ‖)⁻¹ * erratumPhysicalWave (poincareToMinkowski 1 (τ, χ)) := by
  have h1c_pos : 0 < 1 - ‖χ‖ ^ 2 := by nlinarith [norm_nonneg χ, hχ]
  have h1c : 1 - ‖χ‖ ^ 2 ≠ 0 := h1c_pos.ne'
  have hden_pos : 0 < τ * (1 - ‖χ‖ ^ 2) + 2 := by nlinarith
  have hden : τ * (1 - ‖χ‖ ^ 2) + 2 ≠ 0 := hden_pos.ne'
  rw [erratumConformalU_apply, poincareOmega_apply, poincareToMinkowski_apply,
    erratumPhysicalWave_apply]
  change 2 * sqrt 2 / (τ * (1 - ‖χ‖ ^ 2) + 2) =
    ((1 - ‖χ‖ ^ 2) / (2 * 1))⁻¹ * (sqrt 2 / (τ + poincareHeightRho 1 ‖χ‖ + 1))
  rw [poincareHeightRho_apply, show τ + 1 * (1 + ‖χ‖ ^ 2) / (1 - ‖χ‖ ^ 2) + 1 =
    (τ * (1 - ‖χ‖ ^ 2) + 2) / (1 - ‖χ‖ ^ 2) by field_simp [h1c]; ring]
  field_simp [h1c, hden]

private lemma erratumConformalPi_eq_of_ne {τ : ℝ} {χ : Space3}
    (hD : τ * (1 - ‖χ‖ ^ 2) + 2 ≠ 0) :
    erratumConformalPi τ χ = -(2 * sqrt 2 * (1 - ‖χ‖ ^ 2) / (τ * (1 - ‖χ‖ ^ 2) + 2) ^ 2) := by
  have hd : HasDerivAt (fun s : ℝ ↦ s * (1 - ‖χ‖ ^ 2) + 2) (1 - ‖χ‖ ^ 2) τ := by
    simpa using ((hasDerivAt_id τ).mul_const (1 - ‖χ‖ ^ 2)).add_const 2
  have hq : HasDerivAt (fun s : ℝ ↦ 2 * sqrt 2 / (s * (1 - ‖χ‖ ^ 2) + 2))
      (-(2 * sqrt 2 * (1 - ‖χ‖ ^ 2) / (τ * (1 - ‖χ‖ ^ 2) + 2) ^ 2)) τ := by
    refine ((hasDerivAt_const τ (2 * sqrt 2)).div hd hD).congr_deriv ?_
    ring
  simpa [erratumConformalPi_apply, erratumConformalU_apply] using hq.deriv

private lemma deriv_erratumConformalPi_eq_of_ne {τ : ℝ} {χ : Space3}
    (hD : τ * (1 - ‖χ‖ ^ 2) + 2 ≠ 0) :
    deriv (fun s ↦ erratumConformalPi s χ) τ =
      4 * sqrt 2 * (1 - ‖χ‖ ^ 2) ^ 2 / (τ * (1 - ‖χ‖ ^ 2) + 2) ^ 3 := by
  have hnear : ∀ᶠ s in 𝓝 τ, s * (1 - ‖χ‖ ^ 2) + 2 ≠ 0 :=
    ((continuous_id.mul continuous_const).add continuous_const).continuousAt.eventually_ne hD
  have hev : (fun s ↦ erratumConformalPi s χ) =ᶠ[𝓝 τ]
      fun s ↦ -(2 * sqrt 2 * (1 - ‖χ‖ ^ 2)) / (s * (1 - ‖χ‖ ^ 2) + 2) ^ 2 :=
    hnear.mono fun s hs ↦ by dsimp only; rw [erratumConformalPi_eq_of_ne hs]; ring
  rw [hev.deriv_eq]
  have hd1 : HasDerivAt (fun s : ℝ ↦ s * (1 - ‖χ‖ ^ 2) + 2) (1 - ‖χ‖ ^ 2) τ := by
    simpa using ((hasDerivAt_id τ).mul_const (1 - ‖χ‖ ^ 2)).add_const 2
  have hd2 : HasDerivAt (fun s : ℝ ↦ (s * (1 - ‖χ‖ ^ 2) + 2) ^ 2)
      (2 * (τ * (1 - ‖χ‖ ^ 2) + 2) * (1 - ‖χ‖ ^ 2)) τ :=
    (hd1.fun_pow 2).congr_deriv (by simp)
  have hq : HasDerivAt (fun s : ℝ ↦ -(2 * sqrt 2 * (1 - ‖χ‖ ^ 2)) / (s * (1 - ‖χ‖ ^ 2) + 2) ^ 2)
      (4 * sqrt 2 * (1 - ‖χ‖ ^ 2) ^ 2 / (τ * (1 - ‖χ‖ ^ 2) + 2) ^ 3) τ := by
    refine ((hasDerivAt_const τ (-(2 * sqrt 2 * (1 - ‖χ‖ ^ 2)))).div hd2
      (pow_ne_zero 2 hD)).congr_deriv ?_
    field_simp [hD]; ring
  exact hq.deriv

private lemma hasFDerivAt_erratumDenom (τ : ℝ) (χ : Space3) :
    HasFDerivAt (fun y : Space3 ↦ τ * (1 - ‖y‖ ^ 2) + 2)
      ((-2 * τ) • innerSL ℝ χ) χ := by
  have h1 : HasFDerivAt (fun y : Space3 ↦ 1 - ‖y‖ ^ 2) ((-2 : ℝ) • innerSL ℝ χ) χ := by
    simpa [two_smul, neg_smul] using
      (hasFDerivAt_const (1 : ℝ) χ).fun_sub (hasStrictFDerivAt_norm_sq χ).hasFDerivAt
  refine ((h1.const_mul τ).add_const 2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring

private lemma erratumConformalW_eq_of_ne {τ : ℝ} {χ : Space3}
    (hD : τ * (1 - ‖χ‖ ^ 2) + 2 ≠ 0) :
    erratumConformalW τ χ = 4 * sqrt 2 * τ * ‖χ‖ ^ 2 / (τ * (1 - ‖χ‖ ^ 2) + 2) ^ 2 := by
  have hU : HasFDerivAt (erratumConformalU τ)
      (((4 * sqrt 2 * τ) / (τ * (1 - ‖χ‖ ^ 2) + 2) ^ 2) • innerSL ℝ χ) χ := by
    have hdiv := hasFDerivAt_div_fun (hasFDerivAt_const (2 * sqrt 2) χ)
      (hasFDerivAt_erratumDenom τ χ) hD
    refine hdiv.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, smul_zero, zero_sub]
    ring
  rw [erratumConformalW_apply, radialEulerOp_apply, hU.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
  ring

private lemma radialEulerOp_erratumConformalW_eq_of_ne {τ : ℝ} {χ : Space3}
    (hD : τ * (1 - ‖χ‖ ^ 2) + 2 ≠ 0) :
    radialEulerOp (erratumConformalW τ) χ =
      8 * sqrt 2 * τ * ‖χ‖ ^ 2 * (τ * (1 + ‖χ‖ ^ 2) + 2) /
        (τ * (1 - ‖χ‖ ^ 2) + 2) ^ 3 := by
  have hnear : ∀ᶠ y : Space3 in 𝓝 χ, τ * (1 - ‖y‖ ^ 2) + 2 ≠ 0 :=
    ((continuous_const.mul (continuous_const.sub (continuous_norm.pow 2))).add
      continuous_const).continuousAt.eventually_ne hD
  have hev : erratumConformalW τ =ᶠ[𝓝 χ]
      fun y ↦ (4 * sqrt 2 * τ * ‖y‖ ^ 2) / (τ * (1 - ‖y‖ ^ 2) + 2) ^ 2 :=
    hnear.mono fun _ hy ↦ erratumConformalW_eq_of_ne hy
  have hnum : HasFDerivAt (fun y : Space3 ↦ 4 * sqrt 2 * τ * ‖y‖ ^ 2)
      ((8 * sqrt 2 * τ) • innerSL ℝ χ) χ := by
    have hns := (hasStrictFDerivAt_norm_sq χ).hasFDerivAt.const_mul (4 * sqrt 2 * τ)
    refine hns.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  have hden : HasFDerivAt (fun y : Space3 ↦ (τ * (1 - ‖y‖ ^ 2) + 2) ^ 2)
      ((-4 * τ * (τ * (1 - ‖χ‖ ^ 2) + 2)) • innerSL ℝ χ) χ := by
    refine ((hasFDerivAt_erratumDenom τ χ).pow 2).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_apply, innerSL_apply_apply,
      smul_eq_mul]; ring
  have hW := (hasFDerivAt_div_fun hnum hden (pow_ne_zero 2 hD)).congr_of_eventuallyEq hev
  rw [radialEulerOp_apply, hW.fderiv]
  simp only [sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_self_eq_norm_sq]
  field_simp [hD]; ring

private lemma radialEulerOp_erratumConformalPi_eq_of_ne {τ : ℝ} {χ : Space3}
    (hD : τ * (1 - ‖χ‖ ^ 2) + 2 ≠ 0) :
    radialEulerOp (erratumConformalPi τ) χ =
      4 * sqrt 2 * ‖χ‖ ^ 2 * (2 - τ * (1 - ‖χ‖ ^ 2)) / (τ * (1 - ‖χ‖ ^ 2) + 2) ^ 3 := by
  have hnear : ∀ᶠ y : Space3 in 𝓝 χ, τ * (1 - ‖y‖ ^ 2) + 2 ≠ 0 :=
    ((continuous_const.mul (continuous_const.sub (continuous_norm.pow 2))).add
      continuous_const).continuousAt.eventually_ne hD
  have hev : erratumConformalPi τ =ᶠ[𝓝 χ]
      fun y ↦ -(2 * sqrt 2 * (1 - ‖y‖ ^ 2)) / (τ * (1 - ‖y‖ ^ 2) + 2) ^ 2 :=
    hnear.mono fun _ hy ↦ by rw [erratumConformalPi_eq_of_ne hy]; ring
  have hnum : HasFDerivAt (fun y : Space3 ↦ -(2 * sqrt 2 * (1 - ‖y‖ ^ 2)))
      ((4 * sqrt 2) • innerSL ℝ χ) χ := by
    have h1 : HasFDerivAt (fun y : Space3 ↦ 1 - ‖y‖ ^ 2) ((-2 : ℝ) • innerSL ℝ χ) χ := by
      simpa [two_smul, neg_smul] using
        (hasFDerivAt_const (1 : ℝ) χ).fun_sub (hasStrictFDerivAt_norm_sq χ).hasFDerivAt
    refine ((h1.const_mul (-(2 * sqrt 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by ring)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  have hden : HasFDerivAt (fun y : Space3 ↦ (τ * (1 - ‖y‖ ^ 2) + 2) ^ 2)
      ((-4 * τ * (τ * (1 - ‖χ‖ ^ 2) + 2)) • innerSL ℝ χ) χ := by
    refine ((hasFDerivAt_erratumDenom τ χ).pow 2).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_apply, innerSL_apply_apply,
      smul_eq_mul]; ring
  have hPi := (hasFDerivAt_div_fun hnum hden (pow_ne_zero 2 hD)).congr_of_eventuallyEq hev
  rw [radialEulerOp_apply, hPi.fderiv]
  simp only [sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_self_eq_norm_sq]
  field_simp [hD]; ring

private lemma laplacian_erratumConformalU_eq_of_ne {τ : ℝ} {χ : Space3}
    (hD : τ * (1 - ‖χ‖ ^ 2) + 2 ≠ 0) :
    laplacian (erratumConformalU τ) χ =
      4 * sqrt 2 * τ * (4 * τ * ‖χ‖ ^ 2 + 3 * (τ * (1 - ‖χ‖ ^ 2) + 2)) /
        (τ * (1 - ‖χ‖ ^ 2) + 2) ^ 3 := by
  let F : ℝ → ℝ := fun u ↦ 2 * sqrt 2 / u
  let q : Space3 → ℝ := fun y ↦ τ * (1 - ‖y‖ ^ 2) + 2
  have hcomp : erratumConformalU τ = F ∘ q := rfl
  have hq_cd : ContDiffAt ℝ 2 q χ :=
    ((contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))).add contDiff_const).contDiffAt
  have hF_cd : ContDiffAt ℝ 2 F (q χ) := contDiffAt_const.div contDiffAt_id hD
  have hgrad : HasGradientAt q ((-2 * τ) • χ) χ := by
    refine hasGradientAt_iff_hasFDerivAt.2 ((hasFDerivAt_erratumDenom τ χ).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_))
    simp [InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  have hΔq : laplacian q χ = -6 * τ := by
    rw [show q = (fun _ : Space3 ↦ τ + 2) - fun y : Space3 ↦ τ * ‖y‖ ^ 2 from
        funext fun y ↦ by dsimp [q]; ring,
      ContDiffAt.laplacian_sub contDiffAt_const
        (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffAt,
      laplacian_const, Pi.zero_apply, zero_sub,
      show (fun y : Space3 ↦ τ * ‖y‖ ^ 2) = τ • fun y : Space3 ↦ ‖y‖ ^ 2 from rfl,
      InnerProductSpace.laplacian_smul τ (contDiff_norm_sq ℝ).contDiffAt,
      TauCeti.laplacian_norm_sq χ, finrank_euclideanSpace_fin, smul_eq_mul]
    norm_num; ring
  have hFd1 : ∀ᶠ s in 𝓝 (q χ), deriv F s = -(2 * sqrt 2) / s ^ 2 := by
    filter_upwards [continuousAt_id.eventually_ne hD] with s (hs : s ≠ 0)
    have h1 : HasDerivAt F (-(2 * sqrt 2) / s ^ 2) s := by
      refine ((hasDerivAt_const s (2 * sqrt 2)).div (hasDerivAt_id s) hs).congr_deriv ?_
      simp
    exact h1.deriv
  have hFd2 : deriv (deriv F) (q χ) = 4 * sqrt 2 / (q χ) ^ 3 := by
    rw [Filter.EventuallyEq.deriv_eq hFd1]
    have hq_ne : q χ ≠ 0 := hD
    have h1 : HasDerivAt (fun s : ℝ ↦ -(2 * sqrt 2) / s ^ 2) (4 * sqrt 2 / (q χ) ^ 3) (q χ) := by
      refine ((hasDerivAt_const (q χ) (-(2 * sqrt 2))).div (hasDerivAt_pow 2 (q χ))
        (pow_ne_zero 2 hq_ne)).congr_deriv ?_
      field_simp [hq_ne]; ring
    exact h1.deriv
  rw [hcomp, hF_cd.laplacian_comp hq_cd, hFd2, hFd1.self_of_nhds, hgrad.gradient, hΔq,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  dsimp [q]; field_simp [hD]; ring

private lemma erratum_repaired_eq_of_ne {τ : ℝ} {χ : Space3}
    (hD : τ * (1 - ‖χ‖ ^ 2) + 2 ≠ 0) :
    deriv (fun s ↦ erratumConformalPi s χ) τ =
      stationaryRepairedBallRHS 3 1 (erratumConformalU τ) (erratumConformalPi τ)
        (erratumConformalW τ) χ := by
  have hsq3 : sqrt 2 ^ 3 = 2 * sqrt 2 := by rw [pow_succ, sq_sqrt (by norm_num)]
  have h1p : 1 + ‖χ‖ ^ 2 ≠ 0 := by positivity
  rw [deriv_erratumConformalPi_eq_of_ne hD, stationaryRepairedBallRHS_apply,
    laplacian_erratumConformalU_eq_of_ne hD, radialEulerOp_erratumConformalW_eq_of_ne hD,
    radialEulerOp_erratumConformalPi_eq_of_ne hD, erratumConformalPi_eq_of_ne hD,
    erratumConformalW_eq_of_ne hD, erratumConformalU_apply,
    poincareBallD_apply, poincareBallCPi_apply, poincareBallCW_apply, poincareBallCU_apply]
  simp only [Nat.sub_self, pow_zero, mul_one, one_div]
  rw [div_pow, mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num, hsq3]
  field_simp [hD, h1p]; ring

/-- For all `τ ≥ 0` and `χ` in the closed unit ball `‖χ‖ ≤ 1`, the witness
`(erratumConformalU, erratumConformalPi, erratumConformalW)` solves the repaired stationary
regular-ball system `∂_τ Π = stationaryRepairedBallRHS 3 1 U Π W χ` (`app:numerics`). -/
theorem erratum_satisfies_repaired_ball_system {τ : ℝ} (hτ : 0 ≤ τ) {χ : Space3}
    (hχ : ‖χ‖ ≤ 1) :
    deriv (fun s ↦ erratumConformalPi s χ) τ =
      stationaryRepairedBallRHS 3 1 (erratumConformalU τ) (erratumConformalPi τ)
        (erratumConformalW τ) χ := by
  have h1c : 0 ≤ 1 - ‖χ‖ ^ 2 := by nlinarith [norm_nonneg χ]
  have hD : τ * (1 - ‖χ‖ ^ 2) + 2 ≠ 0 := by nlinarith
  exact erratum_repaired_eq_of_ne hD

/-- At `τ = 0`, the erratum witness solves the repaired stationary regular-ball system for
every `χ : Space3`. -/
theorem erratum_satisfies_repaired_ball_system_at_zero (χ : Space3) :
    deriv (fun s ↦ erratumConformalPi s χ) 0 =
      stationaryRepairedBallRHS 3 1 (erratumConformalU 0) (erratumConformalPi 0)
        (erratumConformalW 0) χ :=
  erratum_repaired_eq_of_ne (by norm_num)

/-- Exact discrepancy of the paper's displayed stationary regular-ball system (Appendix A,
Section A.1) at `τ = 0`: `stationaryDisplayedBallRHS - ∂_τ Π = 2 √2 ‖χ‖²` (`app:numerics`). -/
theorem erratum_displayed_ball_discrepancy (χ : Space3) :
    stationaryDisplayedBallRHS 3 1 (erratumConformalU 0) (erratumConformalPi 0)
        (erratumConformalW 0) χ -
      deriv (fun s ↦ erratumConformalPi s χ) 0 = 2 * sqrt 2 * ‖χ‖ ^ 2 := by
  rw [erratum_satisfies_repaired_ball_system_at_zero χ, stationaryDisplayedBallRHS_sub_repaired,
    radialEulerOp_erratumConformalPi_eq_of_ne (by norm_num)]
  ring

/-- Counterexample to the displayed stationary regular-ball equation in Appendix A (Section A.1,
"Regularity at the origin"): for every nonzero `χ : Space3` (in particular every `0 < ‖χ‖ ≤ 1`),
the conformal witness violates the displayed stationary regular-ball system at `τ = 0` because of
the missing `-(2/R) 𝒟_ρ Π` term. -/
theorem erratum_violates_displayed_ball_system {χ : Space3} (hχ : χ ≠ 0) :
    deriv (fun s ↦ erratumConformalPi s χ) 0 ≠
      stationaryDisplayedBallRHS 3 1 (erratumConformalU 0) (erratumConformalPi 0)
        (erratumConformalW 0) χ := by
  intro heq
  have hdisc := erratum_displayed_ball_discrepancy χ
  rw [← heq, sub_self] at hdisc
  have hpos : 0 < 2 * sqrt 2 * ‖χ‖ ^ 2 := by positivity
  linarith

end StationaryBallErratum

end Papers.arxiv_2608_08863
