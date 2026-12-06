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

public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovConservation
public import PaperLib.Analysis.PDE.ConservationLaw
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Tendsto
public import Papers.arxiv_2607_28860.HypersphericalCoordinates
public import Papers.arxiv_2607_28860.LinearHyperbolic
public import Papers.arxiv_2607_28860.NonlinearityAndRadial
public import Papers.arxiv_2607_28860.PolarDecomposition

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Classical Riemann Solutions for Structured Keyfitz–Kranzer Systems

Formalization of Section 4 of Ralph Saxton and Katarzyna Saxton, *Some remarks on structured
Keyfitz-Kranzer systems* (`arXiv:2607.28860`, `Ohio-finref4.tex`,
lines 676–970). All results are proved under standard Lean axioms.

## Main declarations

- `kkZVar`, `kkZFlux`, `kkZMu`, `KKPhiHyp`, `IsAntipodalOdd`, `HasNondegenerateZeros`: standing
  hypotheses (`\re{phihyp}`, `\re{odd}`, `\re{nond}`) and $\Sigma \cap \Upsilon$ characterization.
- `kkZ_rankineHugoniot`, `backward_shock_entropy_ineq`, `forward_shock_entropy_ineq`,
  `overcompressive_shock_entropy_ineq`: Rankine–Hugoniot reduction and entropy inequalities.
- `selfSimilar_polar_decoupling`, `selfSimilar_polar_dichotomy`,
  `rarefactionSol_solves_selfSimilar`, `riemann_contact_forwardShock`,
  `riemann_contact_forwardRarefaction`, `riemann_backwardShock_contact`,
  `riemann_backwardRarefaction_contact`, `riemann_backwardRarefaction_forwardRarefaction`:
  self-similar waves and classical Riemann configurations.
- `limit_js_z_integral`, `limit_js_u_integral`, `limit_sj_z_integral`,
  `limit_sj_u_integral_repaired`, `erratum_d4_counterexample`, `deltaAlpha_nonneg`,
  `deltaShock_z_balance`, `deltaShock_u_deficit_eq`: singular limits and delta-shock lemma.
- `angularFlux`, `thetaLevelSet`, `angular_rankineHugoniot_classification`,
  `selfSimilar_angular_cavitation_forced`, `cavitationSol_properties`, `innerLevelSet`:
  angular flux classification, forced cavitation, and geometrical optics witness.

## Source correspondence

`Ohio-finref4.tex`, Section 4 (lines 676–970):
`\re{phihyp}`–`\re{nond}`, `\re{RH}`–`\re{com}`, `\re{ssu}`–`\re{5.6}`, `\re{d1}`–`\re{d4}`,
`\re{zKK}`–`\re{uu-+2}`, `\re{rhtheta}`–`\re{th}`.

## Formalization Notes

- **`\re{d4}` (line 867 of `Ohio-finref4.tex`, `arXiv:2607.28860`)**: The source prints
  $0 = -\phi(z_+) u_- + \int_{\phi(z_+)^-}^{\phi(z_+)} u\, d\xi$ for $\overleftarrow{S} + J$ as
  $z_- \to 0^-$. Integration by parts on $[s, \phi(z_+)]$ yields $+\phi(z_+) u_- + \int u\, d\xi
  = 0$ (`limit_sj_u_integral_repaired`, counterexample `erratum_d4_counterexample`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Topology RealInnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2607_28860

section Helpers

private lemma deriv_fun_smul''' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ} {F : ℝ → E} {x : ℝ} (hg : DifferentiableAt ℝ g x) (hF : DifferentiableAt ℝ F x) :
    deriv (fun t ↦ g t • F t) x = deriv g x • F x + g x • deriv F x := by
  have hd := (hg.hasDerivAt.fun_smul hF.hasDerivAt).deriv; rwa [add_comm] at hd

private lemma inner_unitCurve_deriv_of_ne_zero {n : ℕ} {U : ℝ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℝ} (hU : U ξ ≠ 0) (hdiff : DifferentiableAt ℝ U ξ) :
    ⟪(‖U ξ‖)⁻¹ • U ξ, deriv (fun η ↦ (‖U η‖)⁻¹ • U η) ξ⟫ = 0 := by
  let θ : ℝ → EuclideanSpace ℝ (Fin n) := fun η ↦ (‖U η‖)⁻¹ • U η
  have hev : ∀ᶠ η in 𝓝 ξ, ‖θ η‖ = ‖θ ξ‖ :=
    (hdiff.continuousAt.eventually_ne hU).mono fun η hη ↦ by
      simp only [θ, norm_smul, norm_inv, norm_norm]
      rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hU)]
  have hextr : IsLocalExtr (fun s ↦ ‖θ s‖) ξ :=
    IsMinFilter.isExtrFilter (hev.mono fun _ hs ↦ hs.ge)
  simpa [θ, fderiv_apply_one_eq_deriv] using hextr.inner_fderiv_eq_zero (1 : ℝ)

end Helpers

section StandingHypotheses

/-- Scalar coordinate $z(u) = \|u\|\, K(\|u\|^{-1} u)$ (returning `0` at `u = 0`). -/
def kkZVar {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖u‖ * K (‖u‖⁻¹ • u)
theorem kkZVar_def {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ) :
    kkZVar K = fun u ↦ ‖u‖ * K (‖u‖⁻¹ • u) := rfl
@[simp, grind =] theorem kkZVar_apply {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : kkZVar K u = ‖u‖ * K (‖u‖⁻¹ • u) := rfl
theorem kkZVar_zero {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ) : kkZVar K 0 = 0 := by simp
theorem kkZVar_smul {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ) {r : ℝ}
    {Θ : EuclideanSpace ℝ (Fin n)} (hr : 0 < r) (hΘ : ‖Θ‖ = 1) :
    kkZVar K (r • Θ) = r * K Θ := by
  rw [kkZVar_apply, norm_smul, Real.norm_of_nonneg hr.le, hΘ, mul_one, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

private lemma k_pos_of_kkZVar_pos {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ}
    {Θ : EuclideanSpace ℝ (Fin n)} (hr : 0 < r) (hΘ : ‖Θ‖ = 1)
    (hz : 0 < kkZVar K (r • Θ)) : 0 < K Θ := by
  rw [kkZVar_smul K hr hΘ] at hz; exact lt_of_not_ge fun h ↦ by nlinarith

private lemma k_neg_of_kkZVar_neg {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ}
    {Θ : EuclideanSpace ℝ (Fin n)} (hr : 0 < r) (hΘ : ‖Θ‖ = 1)
    (hz : kkZVar K (r • Θ) < 0) : K Θ < 0 := by
  rw [kkZVar_smul K hr hΘ] at hz; exact lt_of_not_ge fun h ↦ by nlinarith

/-- Flux $z \mapsto \phi(z)\, z$ in the scalar conservation law `\re{z1}`. -/
def kkZFlux (Φ : ℝ → ℝ) (z : ℝ) : ℝ := Φ z * z
theorem kkZFlux_def (Φ : ℝ → ℝ) : kkZFlux Φ = fun z ↦ Φ z * z := rfl
@[simp, grind =] theorem kkZFlux_apply (Φ : ℝ → ℝ) (z : ℝ) : kkZFlux Φ z = Φ z * z := rfl

/-- Characteristic speed $\mu(z) = (\phi(z)\, z)_z$. -/
def kkZMu (Φ : ℝ → ℝ) (z : ℝ) : ℝ := deriv (kkZFlux Φ) z
theorem kkZMu_def (Φ : ℝ → ℝ) : kkZMu Φ = deriv (kkZFlux Φ) := rfl
@[simp, grind =] theorem kkZMu_apply (Φ : ℝ → ℝ) (z : ℝ) : kkZMu Φ z = deriv (kkZFlux Φ) z := rfl
theorem kkZMu_eq {Φ : ℝ → ℝ} {z : ℝ} (hΦ : DifferentiableAt ℝ Φ z) :
    kkZMu Φ z = Φ z + z * deriv Φ z := by
  have hd : HasDerivAt (kkZFlux Φ) (deriv Φ z * z + Φ z * 1) z :=
    hΦ.hasDerivAt.mul (hasDerivAt_id z)
  rw [kkZMu_apply, hd.deriv]; ring

/-- Standing hypotheses `\re{phihyp}` on $\phi : \mathbb{R} \to \mathbb{R}$. -/
def KKPhiHyp (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ φ 0 = 0 ∧ (∀ z : ℝ, 0 < deriv φ z) ∧
    ∀ z : ℝ, 0 < deriv (deriv (fun s ↦ φ s * s)) z
theorem kkPhiHyp_def (φ : ℝ → ℝ) :
    KKPhiHyp φ = (ContDiff ℝ 2 φ ∧ φ 0 = 0 ∧ (∀ z : ℝ, 0 < deriv φ z) ∧
      ∀ z : ℝ, 0 < deriv (deriv (fun s ↦ φ s * s)) z) := rfl
@[simp, grind =] theorem kkPhiHyp_iff {φ : ℝ → ℝ} :
    KKPhiHyp φ ↔ ContDiff ℝ 2 φ ∧ φ 0 = 0 ∧ (∀ z : ℝ, 0 < deriv φ z) ∧
      ∀ z : ℝ, 0 < deriv (deriv (fun s ↦ φ s * s)) z := Iff.rfl

theorem KKPhiHyp.contDiff {φ : ℝ → ℝ} (h : KKPhiHyp φ) : ContDiff ℝ 2 φ := h.1
theorem KKPhiHyp.map_zero {φ : ℝ → ℝ} (h : KKPhiHyp φ) : φ 0 = 0 := h.2.1
theorem KKPhiHyp.deriv_pos {φ : ℝ → ℝ} (h : KKPhiHyp φ) (z : ℝ) : 0 < deriv φ z := h.2.2.1 z
theorem KKPhiHyp.second_deriv_mul_pos {φ : ℝ → ℝ} (h : KKPhiHyp φ) (z : ℝ) :
    0 < deriv (deriv (fun s ↦ φ s * s)) z := h.2.2.2 z
theorem KKPhiHyp.differentiable {φ : ℝ → ℝ} (h : KKPhiHyp φ) : Differentiable ℝ φ :=
  h.contDiff.differentiable (by decide)
theorem KKPhiHyp.continuous {φ : ℝ → ℝ} (h : KKPhiHyp φ) : Continuous φ :=
  h.differentiable.continuous
theorem KKPhiHyp.differentiable_kkZFlux {φ : ℝ → ℝ} (h : KKPhiHyp φ) :
    Differentiable ℝ (kkZFlux φ) := (h.contDiff.mul contDiff_id).differentiable (by decide)
theorem KKPhiHyp.contDiff_kkZMu {φ : ℝ → ℝ} (h : KKPhiHyp φ) : ContDiff ℝ 1 (kkZMu φ) :=
  (h.contDiff.mul contDiff_id).deriv' (n := 1)
theorem KKPhiHyp.continuous_kkZMu {φ : ℝ → ℝ} (h : KKPhiHyp φ) : Continuous (kkZMu φ) :=
  (h.contDiff_kkZMu.differentiable one_ne_zero).continuous
theorem KKPhiHyp.strictMono {φ : ℝ → ℝ} (h : KKPhiHyp φ) : StrictMono φ :=
  strictMono_of_deriv_pos h.deriv_pos
theorem KKPhiHyp.strictConvexOn_kkZFlux {φ : ℝ → ℝ} (h : KKPhiHyp φ) :
    StrictConvexOn ℝ Set.univ (kkZFlux φ) :=
  strictConvexOn_of_deriv2_pos convex_univ h.differentiable_kkZFlux.continuous.continuousOn
    fun z _ ↦ h.second_deriv_mul_pos z
theorem KKPhiHyp.strictMono_kkZMu {φ : ℝ → ℝ} (h : KKPhiHyp φ) : StrictMono (kkZMu φ) :=
  strictMono_of_deriv_pos h.second_deriv_mul_pos
theorem KKPhiHyp.kkZMu_zero {φ : ℝ → ℝ} (h : KKPhiHyp φ) : kkZMu φ 0 = 0 := by
  rw [kkZMu_eq (h.differentiable 0), h.map_zero, zero_mul, add_zero]
theorem KKPhiHyp.pos_iff {φ : ℝ → ℝ} (h : KKPhiHyp φ) {z : ℝ} : 0 < φ z ↔ 0 < z := by
  rw [← h.map_zero, h.strictMono.lt_iff_lt, h.map_zero]
theorem KKPhiHyp.neg_iff {φ : ℝ → ℝ} (h : KKPhiHyp φ) {z : ℝ} : φ z < 0 ↔ z < 0 := by
  rw [← h.map_zero, h.strictMono.lt_iff_lt, h.map_zero]
theorem KKPhiHyp.kkZMu_pos_iff {φ : ℝ → ℝ} (h : KKPhiHyp φ) {z : ℝ} : 0 < kkZMu φ z ↔ 0 < z := by
  rw [← h.kkZMu_zero, h.strictMono_kkZMu.lt_iff_lt, h.kkZMu_zero]
theorem KKPhiHyp.kkZMu_neg_iff {φ : ℝ → ℝ} (h : KKPhiHyp φ) {z : ℝ} : kkZMu φ z < 0 ↔ z < 0 := by
  rw [← h.kkZMu_zero, h.strictMono_kkZMu.lt_iff_lt, h.kkZMu_zero]

/-- Burgers witness `φ = id` satisfies `\re{phihyp}`. -/
theorem kkPhiHyp_id : KKPhiHyp id := by
  refine ⟨contDiff_id, rfl, fun _ ↦ by simp, fun _ ↦ ?_⟩
  rw [show (fun s : ℝ ↦ id s * s) = fun s ↦ s ^ 2 from funext fun s ↦ by simp [sq],
    show deriv (fun s : ℝ ↦ s ^ 2) = fun s ↦ 2 * s from funext fun s ↦ by simp]; simp

/-- Characterization of $\Sigma \cap \Upsilon$: under `KKPhiHyp Φ` and `K` $C^2$ at `Θ`,
`r • Θ ∈ Σ ∩ Υ ↔ K Θ = 0` for `r > 0`, `‖Θ‖ = 1`. -/
theorem KKPhiHyp.mem_kkSigma_inter_kkUpsilon_iff {n : ℕ} {Φ : ℝ → ℝ} (hΦ : KKPhiHyp Φ)
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {Θ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) (hΘ : ‖Θ‖ = 1) (hK : ContDiffAt ℝ 2 K Θ) :
    (r • Θ ∈ kkSigma (fun y ↦ Φ (kkZVar K y)) ∧
      r • Θ ∈ kkUpsilon (fun y ↦ Φ (kkZVar K y))) ↔ K Θ = 0 := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Φ (kkZVar K y)
  have hu_ne : r • Θ ≠ 0 := smul_ne_zero hr.ne' (norm_ne_zero_iff.mp (by linarith))
  have hdir_u : ‖r • Θ‖⁻¹ • (r • Θ) = Θ := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, hΘ, mul_one, smul_smul, inv_mul_cancel₀ hr.ne',
      one_smul]
  have hSig : r • Θ ∈ kkSigma φ ↔ K Θ = 0 := by
    have hm := mem_kkSigma_comp_radialWeighted_iff (f := Φ) (K := K) (u := r • Θ) hu_ne
      (by rw [hdir_u]; exact hK.differentiableAt (by decide)) (hΦ.differentiable _)
    rw [hdir_u] at hm; exact hm.trans (or_iff_left (hΦ.deriv_pos _).ne')
  refine ⟨fun h ↦ hSig.mp h.1, fun hK0 ↦ ?_⟩
  have hmemSig := hSig.mpr hK0
  have hn2 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (r • Θ) :=
    contDiffAt_id.norm ℝ hu_ne
  have hcont_φ : ContDiffAt ℝ 2 φ (r • Θ) := hΦ.contDiff.contDiffAt.comp (r • Θ) (hn2.mul
    ((by rwa [hdir_u] : ContDiffAt ℝ 2 K _).comp (f := fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖y‖⁻¹ • y) (r • Θ) ((hn2.inv (norm_ne_zero_iff.mpr hu_ne)).smul contDiffAt_id)))
  have hev : (fun s : ℝ ↦ φ (s • Θ)) =ᶠ[𝓝 r] fun _ ↦ 0 := (eventually_gt_nhds hr).mono fun s hs ↦
    by dsimp only [φ]; rw [kkZVar_smul K hs hΘ, hK0, mul_zero, hΦ.map_zero]
  have hd1 : deriv (fun s : ℝ ↦ φ (s • Θ)) =ᶠ[𝓝 r] fun _ ↦ 0 :=
    hev.eventuallyEq_nhds.mono fun _ hs ↦ by rw [hs.deriv_eq, deriv_const']
  exact ⟨hmemSig, (mem_kkUpsilon_smul_iff_of_mem hcont_φ hmemSig).mpr
    (by rw [hd1.deriv_eq, deriv_const', mul_zero])⟩

/-- Antipodal oddness `\re{odd}` of $K : \mathbb{R}^n \to \mathbb{R}$:
$K(-\Theta) = -K(\Theta)$. -/
def IsAntipodalOdd {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ Θ : EuclideanSpace ℝ (Fin n), K (-Θ) = -K Θ
theorem isAntipodalOdd_def {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsAntipodalOdd K = ∀ Θ : EuclideanSpace ℝ (Fin n), K (-Θ) = -K Θ := rfl
@[simp, grind =] theorem isAntipodalOdd_iff {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsAntipodalOdd K ↔ ∀ Θ : EuclideanSpace ℝ (Fin n), K (-Θ) = -K Θ := Iff.rfl

theorem IsAntipodalOdd.polarSphere {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : IsAntipodalOdd K) (hn : 2 ≤ n) (ϑ : Fin (n - 1) → ℝ) :
    K (polarSphere n (antipodeAngles n ϑ)) = -K (polarSphere n ϑ) := by
  rw [polarSphere_antipodeAngles hn, hK]

private lemma exists_polarSphere_eq_succ :
    ∀ (k : ℕ) (Θ : EuclideanSpace ℝ (Fin (k + 2))), ‖Θ‖ = 1 →
      ∃ ϑ : Fin (k + 1) → ℝ, polarSphere (k + 2) ϑ = Θ
  | 0, Θ, hΘ => by
    have hsq : (Θ 0) ^ 2 + (Θ 1) ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hΘ
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h; simpa using h
    have h0_le : -1 ≤ Θ 0 ∧ Θ 0 ≤ 1 :=
      ⟨by nlinarith [sq_nonneg (Θ 1)], by nlinarith [sq_nonneg (Θ 1)]⟩
    let t : ℝ := if 0 ≤ Θ 1 then Real.arccos (Θ 0) else -Real.arccos (Θ 0)
    have hcos : Real.cos t = Θ 0 := by
      dsimp only [t]; split_ifs <;> simp [Real.cos_arccos h0_le.1 h0_le.2]
    have hsin : Real.sin t = Θ 1 := by
      have hsqrt : √(1 - (Θ 0) ^ 2) = |Θ 1| := by
        rw [show 1 - (Θ 0) ^ 2 = (Θ 1) ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      dsimp only [t]; split_ifs with h1
      · rw [Real.sin_arccos, hsqrt, abs_of_nonneg h1]
      · rw [Real.sin_neg, Real.sin_arccos, hsqrt, abs_of_neg (lt_of_not_ge h1), neg_neg]
    refine ⟨![t], ?_⟩; ext j; fin_cases j <;> simp [polarSphere_apply, hcos, hsin]
  | k + 1, Θ, hΘ => by
    have hsq : (Θ 0) ^ 2 + ∑ j : Fin (k + 2), (Θ j.succ) ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hΘ
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] at h; simpa using h
    set sTail : ℝ := ∑ j : Fin (k + 2), (Θ j.succ) ^ 2
    have hsTail_nn : 0 ≤ sTail := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    by_cases hs0 : sTail = 0
    · have ht0 : ∀ j : Fin (k + 2), Θ j.succ = 0 := fun j ↦ by
        have hle := Finset.single_le_sum (fun i _ ↦ sq_nonneg (Θ i.succ)) (Finset.mem_univ j)
        nlinarith [sq_nonneg (Θ j.succ)]
      let ϑ₀ : ℝ := if Θ 0 = 1 then 0 else Real.pi
      have hsin0 : Real.sin ϑ₀ = 0 := by dsimp only [ϑ₀]; split_ifs <;> simp
      refine ⟨Fin.cons (α := fun _ ↦ ℝ) ϑ₀ fun _ ↦ 0, ?_⟩; ext j
      refine Fin.cases ?_ (fun i ↦ by
        rw [polarSphere_succ_succ, Fin.cons_zero, hsin0, zero_mul, ht0 i]) j
      rw [polarSphere_succ_zero, Fin.cons_zero]
      rcases sq_eq_one_iff.mp (by linarith : (Θ 0) ^ 2 = 1) with h0 | h0
      · simp [ϑ₀, h0]
      · dsimp only [ϑ₀]; rw [ite_eq_right_iff.mpr fun hc ↦ by linarith, Real.cos_pi, h0]
    · have hs_pos : 0 < sTail := lt_of_le_of_ne hsTail_nn (Ne.symm hs0)
      have h0_le : -1 ≤ Θ 0 ∧ Θ 0 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      let ϑ₀ := Real.arccos (Θ 0)
      let Θ' : EuclideanSpace ℝ (Fin (k + 2)) := WithLp.toLp 2 fun j ↦ Θ j.succ / √sTail
      have hΘ'_norm : ‖Θ'‖ = 1 := (sq_eq_one_iff.mp (by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp only [Θ', div_pow, ← Finset.sum_div, Real.sq_sqrt hsTail_nn]
        exact div_self hs_pos.ne')).resolve_right (by linarith [norm_nonneg Θ'])
      obtain ⟨ϑ', hϑ'⟩ := exists_polarSphere_eq_succ k Θ' hΘ'_norm
      refine ⟨Fin.cons (α := fun _ ↦ ℝ) ϑ₀ ϑ', ?_⟩; ext j
      refine Fin.cases (by rw [polarSphere_succ_zero]; simp [ϑ₀, Real.cos_arccos h0_le.1 h0_le.2])
        (fun i ↦ ?_) j
      rw [polarSphere_succ_succ, Fin.cons_zero]
      have hps : polarSphere (k + 2) (fun q ↦ (Fin.cons (α := fun _ ↦ ℝ) ϑ₀ ϑ') q.succ) = Θ' :=
        by simpa only [Fin.cons_succ] using hϑ'
      rw [hps, show Real.sin ϑ₀ = √sTail by
        rw [Real.sin_arccos, show 1 - (Θ 0) ^ 2 = sTail by linarith]]
      exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr hs_pos).ne'

/-- Surjectivity of `polarSphere n` onto `Metric.sphere 0 1` for `2 ≤ n`. -/
theorem exists_polarSphere_eq_of_mem_sphere {n : ℕ} (hn : 2 ≤ n)
    {Θ : EuclideanSpace ℝ (Fin n)} (hΘ : ‖Θ‖ = 1) :
    ∃ ϑ : Fin (n - 1) → ℝ, polarSphere n ϑ = Θ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact exists_polarSphere_eq_succ k Θ hΘ

/-- Equivalence between antipodal oddness on $S^{n-1}$ and `\re{odd}` in hyperspherical
coordinates for `2 ≤ n`. -/
theorem isAntipodalOdd_on_sphere_iff_polarSphere {n : ℕ} (hn : 2 ≤ n)
    (K : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∀ Θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, K (-Θ) = -K Θ) ↔
      ∀ ϑ : Fin (n - 1) → ℝ, K (polarSphere n (antipodeAngles n ϑ)) = -K (polarSphere n ϑ) := by
  refine ⟨fun h ϑ ↦ ?_, fun h Θ hΘ ↦ ?_⟩
  · rw [polarSphere_antipodeAngles hn]
    exact h (polarSphere n ϑ) (polarSphere_mem_sphere (by omega) ϑ)
  · rw [Metric.mem_sphere, dist_zero_right] at hΘ
    obtain ⟨ϑ, rfl⟩ := exists_polarSphere_eq_of_mem_sphere hn hΘ
    rw [← polarSphere_antipodeAngles hn]; exact h ϑ

/-- Nondegeneracy `\re{nond}`: $K(\Theta(\vartheta)) = 0 \implies \nabla_\vartheta K \neq 0$. -/
def HasNondegenerateZeros {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ ϑ : Fin (n - 1) → ℝ, K (polarSphere n ϑ) = 0 →
    gradient (fun θ : EuclideanSpace ℝ (Fin (n - 1)) ↦ K (polarSphere n θ.ofLp))
      (WithLp.toLp 2 ϑ) ≠ 0
theorem hasNondegenerateZeros_def {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasNondegenerateZeros K =
      ∀ ϑ : Fin (n - 1) → ℝ, K (polarSphere n ϑ) = 0 →
        gradient (fun θ : EuclideanSpace ℝ (Fin (n - 1)) ↦ K (polarSphere n θ.ofLp))
          (WithLp.toLp 2 ϑ) ≠ 0 := rfl
@[simp, grind =] theorem hasNondegenerateZeros_iff {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasNondegenerateZeros K ↔
      ∀ ϑ : Fin (n - 1) → ℝ, K (polarSphere n ϑ) = 0 →
        gradient (fun θ : EuclideanSpace ℝ (Fin (n - 1)) ↦ K (polarSphere n θ.ofLp))
          (WithLp.toLp 2 ϑ) ≠ 0 := Iff.rfl

/-- Equivalence of `HasNondegenerateZeros` with nonvanishing Fréchet derivative in
`Fin (n - 1) → ℝ`. -/
theorem hasNondegenerateZeros_iff_fderiv {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasNondegenerateZeros K ↔
      ∀ ϑ : Fin (n - 1) → ℝ, K (polarSphere n ϑ) = 0 →
        fderiv ℝ (fun θ : Fin (n - 1) → ℝ ↦ K (polarSphere n θ)) ϑ ≠ 0 := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n - 1) ↦ ℝ)
  have heq : ∀ ϑ : Fin (n - 1) → ℝ,
      (gradient (fun θ : EuclideanSpace ℝ (Fin (n - 1)) ↦ K (polarSphere n θ.ofLp))
          (WithLp.toLp 2 ϑ) = 0) ↔
        fderiv ℝ (fun θ : Fin (n - 1) → ℝ ↦ K (polarSphere n θ)) ϑ = 0 := by
    intro ϑ; let g : (Fin (n - 1) → ℝ) → ℝ := fun θ ↦ K (polarSphere n θ)
    change (gradient (g ∘ e) (WithLp.toLp 2 ϑ) = 0) ↔ fderiv ℝ g ϑ = 0
    by_cases hg : DifferentiableAt ℝ g ϑ
    · have hfg := (hg.hasFDerivAt.comp (WithLp.toLp 2 ϑ) e.hasFDerivAt).fderiv
      refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
      · ext w; rw [show fderiv ℝ g ϑ w = fderiv ℝ (g ∘ e) (WithLp.toLp 2 ϑ) (e.symm w) by
          simp [hfg], ← inner_gradient_left, h0, inner_zero_left, zero_apply]
      · rw [← inner_self_eq_zero (𝕜 := ℝ), inner_gradient_left, hfg, h0,
          ContinuousLinearMap.zero_comp, zero_apply]
    · have hge : ¬ DifferentiableAt ℝ (g ∘ e) (WithLp.toLp 2 ϑ) :=
        fun h ↦ hg (h.comp ϑ e.symm.differentiableAt)
      simp only [gradient_eq_zero_of_not_differentiableAt hge,
        fderiv_zero_of_not_differentiableAt hg]
  simp only [hasNondegenerateZeros_iff, ne_eq, heq]

/-- Under `\re{nond}`, at any zero $K(\Theta) = 0$, $\nabla K(\Theta) \notin \mathbb{R}\Theta$. -/
theorem HasNondegenerateZeros.gradient_notMem_span {n : ℕ} (hn : 1 ≤ n)
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hnd : HasNondegenerateZeros K)
    {ϑ : Fin (n - 1) → ℝ} (hK : DifferentiableAt ℝ K (polarSphere n ϑ))
    (hzero : K (polarSphere n ϑ) = 0) :
    gradient K (polarSphere n ϑ) ∉ ℝ ∙ polarSphere n ϑ := by
  intro hmem; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hf_zero : fderiv ℝ (fun θ : Fin (n - 1) → ℝ ↦ K (polarSphere n θ)) ϑ = 0 := by
    change fderiv ℝ (K ∘ polarSphere n) ϑ = 0
    rw [(hK.hasFDerivAt.comp ϑ (differentiable_polarSphere n ϑ).hasFDerivAt).fderiv]; ext v
    rw [show v = ∑ i : Fin (n - 1), v i • Pi.single i 1 by
      ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    simp only [map_smul, smul_eq_mul, zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, fderiv_polarSphere_single, ← inner_gradient_left,
      ← hc, inner_smul_left, inner_polarSphere_deriv_eq_zero hn ϑ i, mul_zero]
  exact ((hasNondegenerateZeros_iff_fderiv K).mp hnd ϑ hzero) hf_zero

theorem isAntipodalOdd_projZero : IsAntipodalOdd (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) :=
  fun _ ↦ by simp

theorem hasNondegenerateZeros_projZero :
    HasNondegenerateZeros (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) := by
  rw [hasNondegenerateZeros_iff_fderiv]; intro ϑ h0 hfd
  have heq : (fun θ : Fin 1 → ℝ ↦ polarSphere 2 θ 0) = fun θ ↦ Real.cos (θ 0) :=
    funext fun θ ↦ polarSphere_succ_zero 0 θ
  have hcos0 : Real.cos (ϑ 0) = 0 := by simpa [heq] using h0
  have hd : HasFDerivAt (fun θ : Fin 1 → ℝ ↦ polarSphere 2 θ 0)
      (-Real.sin (ϑ 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) ϑ := by
    rw [heq]; exact (Real.hasDerivAt_cos (ϑ 0)).comp_hasFDerivAt ϑ
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  have hsin0 : Real.sin (ϑ 0) = 0 := by
    simpa [Pi.single_eq_same] using
      congrArg (fun L : (Fin 1 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single 0 1)) (hd.fderiv.symm.trans hfd)
  have h1 := Real.sin_sq_add_cos_sq (ϑ 0); rw [hsin0, hcos0] at h1; norm_num at h1

end StandingHypotheses

section RankineHugoniotAndEntropy

/-- Equivalence between `SatisfiesRankineHugoniot (kkFlux φ)` and `\re{RH1}`. -/
theorem satisfiesRankineHugoniot_kkFlux_iff {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : ℝ) (uMinus uPlus : EuclideanSpace ℝ (Fin n)) :
    SatisfiesRankineHugoniot (kkFlux φ) s uPlus uMinus ↔
      (s - φ uPlus) • uPlus = (s - φ uMinus) • uMinus := by
  rw [satisfiesRankineHugoniot_iff, kkFlux_def, kkFlux_def]; constructor <;> intro h <;> ext i <;>
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h <;>
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢ <;> linarith

theorem polar_rankineHugoniot_iff {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ)
    {rMinus rPlus : ℝ} {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} :
    SatisfiesRankineHugoniot (kkFlux φ) s (rPlus • ΘPlus) (rMinus • ΘMinus) ↔
      ((s - φ (rPlus • ΘPlus)) * rPlus) • ΘPlus =
        ((s - φ (rMinus • ΘMinus)) * rMinus) • ΘMinus := by
  rw [satisfiesRankineHugoniot_kkFlux_iff, smul_smul, smul_smul]

/-- Polar Rankine–Hugoniot classification (`\re{RH1}`). -/
theorem polar_rankineHugoniot_dichotomy {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ}
    {rMinus rPlus : ℝ} {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    (hrMinus : 0 < rMinus) (hrPlus : 0 < rPlus) (hΘMinus : ‖ΘMinus‖ = 1) (hΘPlus : ‖ΘPlus‖ = 1)
    (hRH : SatisfiesRankineHugoniot (kkFlux φ) s (rPlus • ΘPlus) (rMinus • ΘMinus)) :
    rPlus • ΘPlus = rMinus • ΘMinus ∨
      (s = φ (rPlus • ΘPlus) ∧ s = φ (rMinus • ΘMinus)) ∨
      (φ (rPlus • ΘPlus) ≠ φ (rMinus • ΘMinus) ∧ (ΘPlus = ΘMinus ∨ ΘPlus = -ΘMinus)) := by
  rw [polar_rankineHugoniot_iff] at hRH
  set uPlus := rPlus • ΘPlus; set uMinus := rMinus • ΘMinus
  by_cases hφ : φ uPlus = φ uMinus
  · by_cases hs : s = φ uPlus
    · exact Or.inr (Or.inl ⟨hs, hs.trans hφ⟩)
    · left; rw [← hφ, mul_smul, mul_smul] at hRH
      exact smul_right_injective _ (sub_ne_zero.mpr hs) hRH
  · right; right; refine ⟨hφ, ?_⟩
    have hnorm := congrArg norm hRH
    simp only [norm_smul, Real.norm_eq_abs, hΘPlus, hΘMinus, mul_one] at hnorm
    have hsP : s - φ uPlus ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul, abs_zero, eq_comm, abs_eq_zero, mul_eq_zero] at hnorm
      rcases hnorm with hM | hr0
      · exact hφ (by linarith [sub_eq_zero.mp h0, sub_eq_zero.mp hM])
      · exact hrMinus.ne' hr0
    have haP : (s - φ uPlus) * rPlus ≠ 0 := mul_ne_zero hsP hrPlus.ne'
    rcases abs_eq_abs.mp hnorm with heq | heq
    · exact Or.inl (smul_right_injective _ haP (heq ▸ hRH))
    · exact Or.inr (smul_right_injective _ haP (by
        dsimp only; rw [smul_neg, hRH, heq, neg_smul, neg_neg]))

/-- Rankine–Hugoniot reduction (`\re{J}`, `\re{srz}`, `\re{z1}`) for `φ(u) = Φ(z(u))`. -/
theorem kkZ_rankineHugoniot {n : ℕ} {Φ : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ}
    {rMinus rPlus : ℝ} {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    (hΦ : KKPhiHyp Φ) (hK : IsAntipodalOdd K)
    (hrMinus : 0 < rMinus) (hrPlus : 0 < rPlus) (hΘMinus : ‖ΘMinus‖ = 1) (hΘPlus : ‖ΘPlus‖ = 1)
    (hRH : SatisfiesRankineHugoniot (kkFlux (fun u ↦ Φ (kkZVar K u))) s
      (rPlus • ΘPlus) (rMinus • ΘMinus)) :
    let zMinus := kkZVar K (rMinus • ΘMinus); let zPlus := kkZVar K (rPlus • ΘPlus)
    SatisfiesRankineHugoniot (kkZFlux Φ) s zPlus zMinus ∧
      (rPlus • ΘPlus = rMinus • ΘMinus ∨
        (s = Φ zPlus ∧ s = Φ zMinus ∧ zPlus = zMinus) ∨
        (Φ zPlus ≠ Φ zMinus ∧ zPlus ≠ zMinus ∧ (ΘPlus = ΘMinus ∨ ΘPlus = -ΘMinus) ∧
          s = TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus)) := by
  intro zMinus zPlus
  have hzM := kkZVar_smul K hrMinus hΘMinus; have hzP := kkZVar_smul K hrPlus hΘPlus
  have hpolar := (polar_rankineHugoniot_iff (fun u ↦ Φ (kkZVar K u)) s).mp hRH
  have hΘM_ne : ΘMinus ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have mk_rh : (s - Φ zPlus) * zPlus = (s - Φ zMinus) * zMinus →
      SatisfiesRankineHugoniot (kkZFlux Φ) s zPlus zMinus := fun hbal ↦ by
    rw [satisfiesRankineHugoniot_iff, kkZFlux_apply, kkZFlux_apply, smul_eq_mul]; linarith
  rcases polar_rankineHugoniot_dichotomy hrMinus hrPlus hΘMinus hΘPlus hRH with
    heq | ⟨hsP, hsM⟩ | ⟨hφ, hdir⟩
  · exact ⟨mk_rh (by dsimp only [zPlus, zMinus]; rw [heq]), Or.inl heq⟩
  · have hzeq : zPlus = zMinus := hΦ.strictMono.injective (hsP.symm.trans hsM)
    exact ⟨mk_rh (by rw [hzeq]), Or.inr (Or.inl ⟨hsP, hsM, hzeq⟩)⟩
  · have hbal : (s - Φ zPlus) * zPlus = (s - Φ zMinus) * zMinus := by
      rw [hzP, hzM] at hpolar; dsimp only [zPlus, zMinus]; rw [hzP, hzM]
      rcases hdir with hdir | hdir
      · rw [hdir] at hpolar ⊢
        have hc := smul_left_injective ℝ hΘM_ne hpolar; linear_combination K ΘMinus * hc
      · rw [hdir, hK, smul_neg, ← neg_smul] at hpolar
        have hc := smul_left_injective ℝ hΘM_ne hpolar
        rw [hdir, hK]; linear_combination K ΘMinus * hc
    have hscalar := mk_rh hbal; have hzne : zPlus ≠ zMinus := fun h ↦ hφ (congrArg Φ h)
    refine ⟨hscalar, Or.inr (Or.inr ⟨hφ, hzne, hdir, ?_⟩)⟩
    rw [TauCeti.PDE.rankineHugoniotSpeed_apply, eq_div_iff (sub_ne_zero.mpr hzne)]
    rw [satisfiesRankineHugoniot_iff, smul_eq_mul] at hscalar; linarith

theorem kkZ_le_kkZMu_of_nonneg {Φ : ℝ → ℝ} (hΦ : KKPhiHyp Φ) {z : ℝ} (hz : 0 ≤ z) :
    Φ z ≤ kkZMu Φ z := by rw [kkZMu_eq (hΦ.differentiable z)]; nlinarith [hΦ.deriv_pos z]
theorem kkZMu_le_kkZ_of_nonpos {Φ : ℝ → ℝ} (hΦ : KKPhiHyp Φ) {z : ℝ} (hz : z ≤ 0) :
    kkZMu Φ z ≤ Φ z := by rw [kkZMu_eq (hΦ.differentiable z)]; nlinarith [hΦ.deriv_pos z]

theorem rankineHugoniotSpeed_sub_right_eq {Φ : ℝ → ℝ} {zMinus zPlus : ℝ} (hne : zMinus ≠ zPlus) :
    TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus - Φ zPlus =
      zMinus * ((Φ zMinus - Φ zPlus) / (zMinus - zPlus)) := by
  rw [TauCeti.PDE.rankineHugoniotSpeed_comm, TauCeti.PDE.rankineHugoniotSpeed_apply,
    kkZFlux_apply, kkZFlux_apply]
  have hne' : zMinus - zPlus ≠ 0 := sub_ne_zero.mpr hne; field_simp; ring

theorem rankineHugoniotSpeed_sub_left_eq {Φ : ℝ → ℝ} {zMinus zPlus : ℝ} (hne : zMinus ≠ zPlus) :
    TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus - Φ zMinus =
      zPlus * ((Φ zMinus - Φ zPlus) / (zMinus - zPlus)) := by
  rw [TauCeti.PDE.rankineHugoniotSpeed_comm, TauCeti.PDE.rankineHugoniotSpeed_apply,
    kkZFlux_apply, kkZFlux_apply]
  have hne' : zMinus - zPlus ≠ 0 := sub_ne_zero.mpr hne; field_simp; ring

private lemma laxShock_kkZFlux_aux {Φ : ℝ → ℝ} (hΦ : KKPhiHyp Φ) {zMinus zPlus : ℝ}
    (hz : zPlus < zMinus) :
    let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus
    TauCeti.PDE.IsStrictLaxShock (kkZFlux Φ) zMinus zPlus ∧
      kkZMu Φ zPlus < s ∧ s < kkZMu Φ zMinus ∧ 0 < (Φ zMinus - Φ zPlus) / (zMinus - zPlus) := by
  have hlax := (TauCeti.PDE.isStrictLaxShock_iff_lt_of_strictConvexOn hΦ.differentiable_kkZFlux
    hΦ.strictConvexOn_kkZFlux).mpr hz
  have hmu := (TauCeti.PDE.isStrictLaxShock_iff.mp hlax).2.2.2
  exact ⟨hlax, hmu.1, hmu.2, div_pos (sub_pos.mpr (hΦ.strictMono hz)) (sub_pos.mpr hz)⟩

/-- Backward Lax shock entropy inequalities `\re{ent1}` for $z_+ < z_- < 0$. -/
theorem backward_shock_entropy_ineq {Φ : ℝ → ℝ} (hΦ : KKPhiHyp Φ) {zMinus zPlus : ℝ}
    (hz : zPlus < zMinus) (hzM : zMinus < 0) :
    let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus
    TauCeti.PDE.IsStrictLaxShock (kkZFlux Φ) zMinus zPlus ∧
      kkZMu Φ zPlus < s ∧ s < kkZMu Φ zMinus ∧ s < Φ zPlus ∧ s < Φ zMinus := by
  obtain ⟨hlax, hm1, hm2, hsl⟩ := laxShock_kkZFlux_aux hΦ hz
  refine ⟨hlax, hm1, hm2, sub_neg.mp ?_, sub_neg.mp ?_⟩
  · rw [rankineHugoniotSpeed_sub_right_eq hz.ne']; exact mul_neg_of_neg_of_pos hzM hsl
  · rw [rankineHugoniotSpeed_sub_left_eq hz.ne']; exact mul_neg_of_neg_of_pos (hz.trans hzM) hsl

/-- Forward Lax shock entropy inequalities `\re{ent2}` for $0 < z_+ < z_-$. -/
theorem forward_shock_entropy_ineq {Φ : ℝ → ℝ} (hΦ : KKPhiHyp Φ) {zMinus zPlus : ℝ}
    (hzP : 0 < zPlus) (hz : zPlus < zMinus) :
    let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus
    TauCeti.PDE.IsStrictLaxShock (kkZFlux Φ) zMinus zPlus ∧
      kkZMu Φ zPlus < s ∧ s < kkZMu Φ zMinus ∧ Φ zPlus < s ∧ Φ zMinus < s := by
  obtain ⟨hlax, hm1, hm2, hsl⟩ := laxShock_kkZFlux_aux hΦ hz
  refine ⟨hlax, hm1, hm2, sub_pos.mp ?_, sub_pos.mp ?_⟩
  · rw [rankineHugoniotSpeed_sub_right_eq hz.ne']; exact mul_pos (hzP.trans hz) hsl
  · rw [rankineHugoniotSpeed_sub_left_eq hz.ne']; exact mul_pos hzP hsl

theorem laxShock_same_direction_of_z_mul_pos {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : IsAntipodalOdd K) {rMinus rPlus : ℝ} {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    (hrMinus : 0 < rMinus) (hrPlus : 0 < rPlus)
    (hprod : 0 < (rPlus * K ΘPlus) * (rMinus * K ΘMinus))
    (hdir : ΘPlus = ΘMinus ∨ ΘPlus = -ΘMinus) : ΘPlus = ΘMinus := by
  rcases hdir with rfl | hdir
  · rfl
  · rw [hdir, hK] at hprod
    nlinarith [mul_nonneg (mul_pos hrPlus hrMinus).le (sq_nonneg (K ΘMinus))]

/-- Overcompressive inequalities `\re{com}` for $z_+ \le 0 \le z_-$ with $z_+ < z_-$. -/
theorem overcompressive_shock_entropy_ineq {Φ : ℝ → ℝ} (hΦ : KKPhiHyp Φ) {zMinus zPlus : ℝ}
    (hzP : zPlus ≤ 0) (hzM : 0 ≤ zMinus) (hz : zPlus < zMinus) :
    let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus
    kkZMu Φ zPlus ≤ Φ zPlus ∧ Φ zPlus ≤ s ∧ s ≤ Φ zMinus ∧ Φ zMinus ≤ kkZMu Φ zMinus := by
  have hsl : 0 < (Φ zMinus - Φ zPlus) / (zMinus - zPlus) :=
    div_pos (sub_pos.mpr (hΦ.strictMono hz)) (sub_pos.mpr hz)
  exact ⟨kkZMu_le_kkZ_of_nonpos hΦ hzP,
    sub_nonneg.mp (by rw [rankineHugoniotSpeed_sub_right_eq hz.ne']; exact mul_nonneg hzM hsl.le),
    sub_nonpos.mp (by rw [rankineHugoniotSpeed_sub_left_eq hz.ne']
                      exact mul_nonpos_of_nonpos_of_nonneg hzP hsl.le),
    kkZ_le_kkZMu_of_nonneg hΦ hzM⟩

end RankineHugoniotAndEntropy

section SelfSimilarAndClassicalRiemann

/-- Self-similar ODE reduction `\re{ssu}` along $u(t, x) = U(x/t)$ for $t \neq 0$. -/
theorem selfSimilar_kkPDE_iff {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : ℝ → EuclideanSpace ℝ (Fin n)) {t x : ℝ} (ht : t ≠ 0)
    (hU : DifferentiableAt ℝ U (x / t)) (hφ : DifferentiableAt ℝ (fun η ↦ φ (U η)) (x / t)) :
    let u : ℝ × ℝ → EuclideanSpace ℝ (Fin n) := fun p ↦ U (p.2 / p.1); let ξ : ℝ := x / t
    (deriv (fun s ↦ u (s, x)) t + deriv (fun y ↦ φ (u (t, y)) • u (t, y)) x = 0) ↔
      ((-ξ + φ (U ξ)) • deriv U ξ + deriv (fun η ↦ φ (U η)) ξ • U ξ = 0) := by
  intro u ξ
  have hut : HasDerivAt (fun s ↦ u (s, x)) ((-x / t ^ 2) • deriv U (x / t)) t :=
    hU.hasDerivAt.scomp t (by simpa using (hasDerivAt_const t x).fun_div (hasDerivAt_id t) ht)
  have hg : HasDerivAt (fun η ↦ φ (U η) • U η)
      (φ (U ξ) • deriv U ξ + deriv (fun η ↦ φ (U η)) ξ • U ξ) ξ :=
    hφ.hasDerivAt.fun_smul hU.hasDerivAt
  have hux : HasDerivAt (fun y ↦ φ (u (t, y)) • u (t, y))
      (t⁻¹ • (φ (U ξ) • deriv U ξ + deriv (fun η ↦ φ (U η)) ξ • U ξ)) x := by
    rw [← one_div]; exact hg.scomp x ((hasDerivAt_id x).div_const t)
  have hsum : deriv (fun s ↦ u (s, x)) t + deriv (fun y ↦ φ (u (t, y)) • u (t, y)) x =
      t⁻¹ • ((-ξ + φ (U ξ)) • deriv U ξ + deriv (fun η ↦ φ (U η)) ξ • U ξ) := by
    rw [hut.deriv, hux.deriv, show -x / t ^ 2 = t⁻¹ * (-ξ) by simp only [ξ]; field_simp,
      ← smul_smul, ← smul_add]; congr 1; simp only [add_smul]; abel
  rw [hsum, smul_eq_zero]; simp [inv_ne_zero ht]

/-- Polar decoupling `\re{5.6}` of the self-similar ODE `\re{ssu}` at $U(\xi) \neq 0$. -/
theorem selfSimilar_polar_decoupling {n : ℕ} (Φ : ℝ → ℝ) (K : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : ℝ → EuclideanSpace ℝ (Fin n)) {ξ : ℝ} (hU : DifferentiableAt ℝ U ξ) (hne : U ξ ≠ 0)
    (hK : DifferentiableAt ℝ K ((‖U ξ‖)⁻¹ • U ξ)) (hΦ : DifferentiableAt ℝ Φ (kkZVar K (U ξ))) :
    let r : ℝ → ℝ := fun η ↦ ‖U η‖
    let Θ : ℝ → EuclideanSpace ℝ (Fin n) := fun η ↦ (‖U η‖)⁻¹ • U η
    let z : ℝ → ℝ := fun η ↦ kkZVar K (U η)
    (-ξ + Φ (z ξ)) • deriv U ξ + (deriv Φ (z ξ) * deriv z ξ) • U ξ =
      ((-ξ + kkZMu Φ (z ξ)) * deriv r ξ + deriv Φ (z ξ) * r ξ ^ 2 * deriv (K ∘ Θ) ξ) • Θ ξ +
        ((-ξ + Φ (z ξ)) * r ξ) • deriv Θ ξ := by
  intro r Θ z
  have hrt : DifferentiableAt ℝ r ξ := hU.norm ℝ hne
  have hθt : DifferentiableAt ℝ Θ ξ := (hrt.inv (norm_ne_zero_iff.mpr hne)).smul hU
  have hU_eq : U = fun η ↦ r η • Θ η := funext fun η ↦ by
    by_cases h0 : U η = 0 <;> simp [r, Θ, h0, smul_smul, mul_inv_cancel₀]
  rw [show deriv U ξ = deriv r ξ • Θ ξ + r ξ • deriv Θ ξ by rw [hU_eq, deriv_fun_smul''' hrt hθt],
    show deriv z ξ = deriv r ξ * (K ∘ Θ) ξ + r ξ * deriv (K ∘ Θ) ξ from
      deriv_fun_mul hrt (hK.comp ξ hθt),
    show U ξ = r ξ • Θ ξ by rw [hU_eq], kkZMu_eq hΦ]
  dsimp only [z, r, Θ]; change (-ξ + Φ (‖U ξ‖ * K (‖U ξ‖⁻¹ • U ξ))) • _ + _ = _
  ext i; simp; ring

/-- Wave dichotomy (`\re{xilambda}`, `\re{ximu}`) from `\re{5.6}`. -/
theorem selfSimilar_polar_dichotomy {n : ℕ} {Φ : ℝ → ℝ} (hΦ : KKPhiHyp Φ)
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {U : ℝ → EuclideanSpace ℝ (Fin n)} {ξ : ℝ}
    (hU : DifferentiableAt ℝ U ξ) (hne : U ξ ≠ 0)
    (hK : DifferentiableAt ℝ K ((‖U ξ‖)⁻¹ • U ξ))
    (hode : (-ξ + Φ (kkZVar K (U ξ))) • deriv U ξ +
      (deriv Φ (kkZVar K (U ξ)) * deriv (fun η ↦ kkZVar K (U η)) ξ) • U ξ = 0) :
    let Θ : ℝ → EuclideanSpace ℝ (Fin n) := fun η ↦ (‖U η‖)⁻¹ • U η
    let z : ℝ → ℝ := fun η ↦ kkZVar K (U η)
    (deriv Θ ξ = 0 → deriv U ξ = 0 ∨ ξ = kkZMu Φ (z ξ)) ∧
      (deriv Θ ξ ≠ 0 → ξ = Φ (z ξ) ∧ deriv z ξ = 0) := by
  intro Θ z; let r : ℝ → ℝ := fun η ↦ ‖U η‖
  have hr_ne : r ξ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hrt : DifferentiableAt ℝ r ξ := hU.norm ℝ hne
  have hθt : DifferentiableAt ℝ Θ ξ := (hrt.inv hr_ne).smul hU
  have hdec := selfSimilar_polar_decoupling Φ K U hU hne hK (hΦ.differentiable _)
  dsimp only at hdec; rw [hode, show (‖U ξ‖⁻¹ • U ξ) = Θ ξ from rfl] at hdec
  have hΘ_norm : ‖Θ ξ‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr_ne]
  have hcoeff1 : (-ξ + kkZMu Φ (z ξ)) * deriv r ξ +
      deriv Φ (z ξ) * r ξ ^ 2 * deriv (K ∘ Θ) ξ = 0 := by
    have hin := congrArg (fun v ↦ ⟪Θ ξ, v⟫) hdec
    rw [inner_zero_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hΘ_norm, one_pow, mul_one, real_inner_smul_right, inner_unitCurve_deriv_of_ne_zero hne hU,
      mul_zero, add_zero] at hin; exact hin.symm
  have hcoeff2 : ((-ξ + Φ (z ξ)) * r ξ) • deriv Θ ξ = 0 := by
    rw [hcoeff1, zero_smul, zero_add] at hdec; exact hdec.symm
  refine ⟨fun hΘ0 ↦ ?_, fun hΘne ↦ ?_⟩
  · have hK0 : deriv (K ∘ Θ) ξ = 0 := by
      have hc := (hK.hasFDerivAt.comp_hasDerivAt ξ hθt.hasDerivAt).deriv
      rwa [hΘ0, map_zero] at hc
    rw [hK0, mul_zero, add_zero, mul_eq_zero] at hcoeff1
    rcases hcoeff1 with hmu | hr0
    · exact Or.inr (by linarith)
    · have hU_eq : U = fun η ↦ r η • Θ η := funext fun η ↦ by
        by_cases h0 : U η = 0 <;> simp [r, Θ, h0, smul_smul, mul_inv_cancel₀]
      exact Or.inl (by rw [hU_eq, deriv_fun_smul''' hrt hθt, hr0, hΘ0, zero_smul, smul_zero,
        add_zero])
  · rw [smul_eq_zero] at hcoeff2
    have hξ : ξ = Φ (z ξ) := by
      linarith [(mul_eq_zero.mp (hcoeff2.resolve_right hΘne)).resolve_right hr_ne]
    refine ⟨hξ, ?_⟩
    rw [show z = fun η ↦ r η * (K ∘ Θ) η from rfl, deriv_fun_mul hrt (hK.comp ξ hθt)]
    have hc1 : (-Φ (z ξ) + kkZMu Φ (z ξ)) * deriv r ξ +
        deriv Φ (z ξ) * r ξ ^ 2 * deriv (K ∘ Θ) ξ = 0 := by rwa [← hξ]
    rw [kkZMu_eq (hΦ.differentiable _)] at hc1
    have hmul : deriv Φ (z ξ) * r ξ * (deriv r ξ * (K ∘ Θ) ξ + r ξ * deriv (K ∘ Θ) ξ) = 0 := by
      have hz_val : z ξ = r ξ * (K ∘ Θ) ξ := rfl; rw [hz_val] at hc1 ⊢; linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (hΦ.deriv_pos _).ne' hr_ne)

/-- Inverse characteristic map $\xi \mapsto \mu^{-1}(\xi)$ for rarefaction waves. -/
def rarefactionZ (Φ : ℝ → ℝ) (ξ : ℝ) : ℝ := Function.invFun (kkZMu Φ) ξ
theorem rarefactionZ_def (Φ : ℝ → ℝ) : rarefactionZ Φ = Function.invFun (kkZMu Φ) := rfl
@[simp, grind =] theorem rarefactionZ_apply (Φ : ℝ → ℝ) (ξ : ℝ) :
    rarefactionZ Φ ξ = Function.invFun (kkZMu Φ) ξ := rfl

/-- Explicit rarefaction state $U(\xi) = (z(\xi)/K(\Theta)) \Theta$ along constant $\Theta$. -/
def rarefactionSol {n : ℕ} (Φ : ℝ → ℝ) (K : EuclideanSpace ℝ (Fin n) → ℝ)
    (Θ : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (rarefactionZ Φ ξ / K Θ) • Θ
theorem rarefactionSol_def {n : ℕ} (Φ : ℝ → ℝ) (K : EuclideanSpace ℝ (Fin n) → ℝ)
    (Θ : EuclideanSpace ℝ (Fin n)) :
    rarefactionSol Φ K Θ = fun ξ ↦ (rarefactionZ Φ ξ / K Θ) • Θ := rfl
@[simp, grind =] theorem rarefactionSol_apply {n : ℕ} (Φ : ℝ → ℝ)
    (K : EuclideanSpace ℝ (Fin n) → ℝ) (Θ : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) :
    rarefactionSol Φ K Θ ξ = (rarefactionZ Φ ξ / K Θ) • Θ := rfl

/-- Pointwise self-similar rarefaction ODE property at $\xi$: $U(\xi) \neq 0$,
$z(U(\xi)) = \mu^{-1}(\xi)$, and $(-\xi + \phi(z)) U_\xi + \phi_z(z) z_\xi U = 0$. -/
def IsSelfSimilarKKODE {n : ℕ} (Φ : ℝ → ℝ) (K : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : ℝ → EuclideanSpace ℝ (Fin n)) (ξ : ℝ) : Prop :=
  U ξ ≠ 0 ∧ kkZVar K (U ξ) = rarefactionZ Φ ξ ∧
    (-ξ + Φ (kkZVar K (U ξ))) • deriv U ξ +
      (deriv Φ (kkZVar K (U ξ)) * deriv (fun η ↦ kkZVar K (U η)) ξ) • U ξ = 0
theorem isSelfSimilarKKODE_def {n : ℕ} (Φ : ℝ → ℝ) (K : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : ℝ → EuclideanSpace ℝ (Fin n)) (ξ : ℝ) :
    IsSelfSimilarKKODE Φ K U ξ = (U ξ ≠ 0 ∧ kkZVar K (U ξ) = rarefactionZ Φ ξ ∧
      (-ξ + Φ (kkZVar K (U ξ))) • deriv U ξ +
        (deriv Φ (kkZVar K (U ξ)) * deriv (fun η ↦ kkZVar K (U η)) ξ) • U ξ = 0) := rfl
@[simp, grind =] theorem isSelfSimilarKKODE_iff {n : ℕ} (Φ : ℝ → ℝ)
    (K : EuclideanSpace ℝ (Fin n) → ℝ) (U : ℝ → EuclideanSpace ℝ (Fin n)) (ξ : ℝ) :
    IsSelfSimilarKKODE Φ K U ξ ↔ U ξ ≠ 0 ∧ kkZVar K (U ξ) = rarefactionZ Φ ξ ∧
      (-ξ + Φ (kkZVar K (U ξ))) • deriv U ξ +
        (deriv Φ (kkZVar K (U ξ)) * deriv (fun η ↦ kkZVar K (U η)) ξ) • U ξ = 0 := Iff.rfl

theorem rarefactionZ_spec {Φ : ℝ → ℝ} (hΦ : KKPhiHyp Φ) {zMinus zPlus ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (kkZMu Φ zMinus) (kkZMu Φ zPlus)) :
    kkZMu Φ (rarefactionZ Φ ξ) = ξ ∧ rarefactionZ Φ ξ ∈ Set.Ioo zMinus zPlus ∧
      HasDerivAt (rarefactionZ Φ) (deriv (kkZMu Φ) (rarefactionZ Φ ξ))⁻¹ ξ := by
  have hzle : zMinus ≤ zPlus := by
    by_contra h; have := hΦ.strictMono_kkZMu (not_le.mp h); linarith [hξ.1, hξ.2]
  have hinv : kkZMu Φ (rarefactionZ Φ ξ) = ξ := by
    obtain ⟨z₀, _, hz₀⟩ := intermediate_value_Icc hzle hΦ.continuous_kkZMu.continuousOn
      ⟨hξ.1.le, hξ.2.le⟩
    exact Function.invFun_eq ⟨z₀, hz₀⟩
  have hstrict : HasStrictDerivAt (kkZMu Φ) (deriv (kkZMu Φ) (rarefactionZ Φ ξ))
      (rarefactionZ Φ ξ) :=
    (hΦ.contDiff_kkZMu.contDiffAt (x := rarefactionZ Φ ξ)).hasStrictDerivAt_deriv (by decide)
  have hd := (hstrict.to_local_left_inverse (hΦ.second_deriv_mul_pos _).ne'
    (Eventually.of_forall (Function.leftInverse_invFun hΦ.strictMono_kkZMu.injective))).hasDerivAt
  rw [hinv] at hd
  exact ⟨hinv, ⟨hΦ.strictMono_kkZMu.lt_iff_lt.mp (by rw [hinv]; exact hξ.1),
    hΦ.strictMono_kkZMu.lt_iff_lt.mp (by rw [hinv]; exact hξ.2)⟩, hd⟩

/-- `rarefactionSol Φ K Θ` solves `\re{ssu}` on $(\mu(z_-), \mu(z_+))$. -/
theorem rarefactionSol_solves_selfSimilar {n : ℕ} {Φ : ℝ → ℝ} (hΦ : KKPhiHyp Φ)
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {Θ : EuclideanSpace ℝ (Fin n)} (hΘ : ‖Θ‖ = 1)
    (hK : K Θ ≠ 0) {zMinus zPlus : ℝ} (hpos : ∀ z ∈ Set.Ioo zMinus zPlus, 0 < z / K Θ)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (kkZMu Φ zMinus) (kkZMu Φ zPlus)) :
    IsSelfSimilarKKODE Φ K (rarefactionSol Φ K Θ) ξ := by
  let U := rarefactionSol Φ K Θ
  obtain ⟨hinv, hz_mem, hdz⟩ := rarefactionZ_spec hΦ hξ
  have hrad_pos : 0 < rarefactionZ Φ ξ / K Θ := hpos _ hz_mem
  have hz_eq : kkZVar K (U ξ) = rarefactionZ Φ ξ := by
    dsimp only [U]; rw [rarefactionSol_apply, kkZVar_smul K hrad_pos hΘ, div_mul_cancel₀ _ hK]
  have hev_z : (fun η ↦ kkZVar K (U η)) =ᶠ[𝓝 ξ] rarefactionZ Φ :=
    (hdz.continuousAt.eventually (isOpen_Ioo.mem_nhds hz_mem)).mono fun η hη ↦ by
      dsimp only [U]
      rw [rarefactionSol_apply, kkZVar_smul K (hpos _ hη) hΘ, div_mul_cancel₀ _ hK]
  have hd_U : HasDerivAt U ((deriv (rarefactionZ Φ) ξ / K Θ) • Θ) ξ := by
    simpa [U, rarefactionSol_def, hdz.deriv] using (hdz.div_const (K Θ)).smul_const Θ
  refine ⟨smul_ne_zero hrad_pos.ne' (norm_ne_zero_iff.mp (by linarith)), hz_eq, ?_⟩
  rw [hz_eq, hd_U.deriv, hev_z.deriv_eq, rarefactionSol_apply, smul_smul, smul_smul, ← add_smul]
  have hξ' : -ξ + Φ (rarefactionZ Φ ξ) + rarefactionZ Φ ξ * deriv Φ (rarefactionZ Φ ξ) = 0 := by
    have hmu := kkZMu_eq (hΦ.differentiable (rarefactionZ Φ ξ)); linarith
  rw [show (-ξ + Φ (rarefactionZ Φ ξ)) * (deriv (rarefactionZ Φ) ξ / K Θ) +
      deriv Φ (rarefactionZ Φ ξ) * deriv (rarefactionZ Φ) ξ * (rarefactionZ Φ ξ / K Θ) =
    (-ξ + Φ (rarefactionZ Φ ξ) + rarefactionZ Φ ξ * deriv Φ (rarefactionZ Φ ξ)) *
      (deriv (rarefactionZ Φ) ξ / K Θ) by ring, hξ', zero_mul, zero_smul]

private lemma sameDir_shock_satisfiesRH {n : ℕ} (Φ : ℝ → ℝ)
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {rA rB : ℝ} {Θ : EuclideanSpace ℝ (Fin n)}
    (hrA : 0 < rA) (hrB : 0 < rB) (hΘ : ‖Θ‖ = 1)
    (hzne : kkZVar K (rB • Θ) ≠ kkZVar K (rA • Θ)) :
    SatisfiesRankineHugoniot (kkFlux (fun u ↦ Φ (kkZVar K u)))
      (TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) (kkZVar K (rB • Θ)) (kkZVar K (rA • Θ)))
      (rA • Θ) (rB • Θ) := by
  rw [satisfiesRankineHugoniot_kkFlux_iff, smul_smul, smul_smul,
    rankineHugoniotSpeed_sub_right_eq hzne, rankineHugoniotSpeed_sub_left_eq hzne,
    kkZVar_smul K hrA hΘ, kkZVar_smul K hrB hΘ]; congr 1; ring

private lemma contact_satisfiesRH {n : ℕ} (Φ : ℝ → ℝ) {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {uA uB : EuclideanSpace ℝ (Fin n)} {z₀ : ℝ} (hzA : kkZVar K uA = z₀)
    (hzB : kkZVar K uB = z₀) :
    SatisfiesRankineHugoniot (kkFlux (fun u ↦ Φ (kkZVar K u))) (Φ z₀) uA uB := by
  rw [satisfiesRankineHugoniot_kkFlux_iff, hzA, hzB, sub_self, zero_smul, zero_smul]

/-- **Classical Riemann 1 (`J + \overrightarrow{S}`)**: for $0 < z_+ < z_-$,
$u_- \xrightarrow{J} u_* \xrightarrow{\overrightarrow{S}} u_+$ with $s_J < s_S$. -/
theorem riemann_contact_forwardShock {n : ℕ} {Φ : ℝ → ℝ} (hΦ : KKPhiHyp Φ)
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {uMinus : EuclideanSpace ℝ (Fin n)} {rPlus : ℝ}
    {ΘPlus : EuclideanSpace ℝ (Fin n)} (hrPlus : 0 < rPlus) (hΘPlus : ‖ΘPlus‖ = 1)
    (hzP : 0 < kkZVar K (rPlus • ΘPlus)) (hz : kkZVar K (rPlus • ΘPlus) < kkZVar K uMinus) :
    let uPlus := rPlus • ΘPlus; let zMinus := kkZVar K uMinus; let zPlus := kkZVar K uPlus
    let uStar := (zMinus / K ΘPlus) • ΘPlus
    let sJ := Φ zMinus; let sS := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus
    0 < zMinus / K ΘPlus ∧ kkZVar K uStar = zMinus ∧
      SatisfiesRankineHugoniot (kkFlux (fun u ↦ Φ (kkZVar K u))) sJ uStar uMinus ∧
      SatisfiesRankineHugoniot (kkFlux (fun u ↦ Φ (kkZVar K u))) sS uPlus uStar ∧
      TauCeti.PDE.IsStrictLaxShock (kkZFlux Φ) zMinus zPlus ∧
      kkZMu Φ zPlus < sS ∧ sS < kkZMu Φ zMinus ∧ Φ zPlus < sS ∧ sJ < sS := by
  intro uPlus zMinus zPlus uStar sJ sS
  have hKP_pos := k_pos_of_kkZVar_pos hrPlus hΘPlus hzP
  have hrStar_pos : 0 < zMinus / K ΘPlus := div_pos (hzP.trans hz) hKP_pos
  have hzStar : kkZVar K uStar = zMinus := by
    rw [kkZVar_smul K hrStar_pos hΘPlus, div_mul_cancel₀ _ hKP_pos.ne']
  have hS : SatisfiesRankineHugoniot (kkFlux (fun u ↦ Φ (kkZVar K u))) sS uPlus uStar := by
    have h0 := sameDir_shock_satisfiesRH Φ hrPlus hrStar_pos hΘPlus (by rw [hzStar]; exact hz.ne')
    rwa [hzStar] at h0
  obtain ⟨hlax, hm1, hm2, hp1, hp2⟩ := forward_shock_entropy_ineq hΦ hzP hz
  exact ⟨hrStar_pos, hzStar, contact_satisfiesRH Φ hzStar rfl, hS, hlax, hm1, hm2, hp1, hp2⟩

/-- **Classical Riemann 2 (`J + \overrightarrow{R}`)**: for $0 \le z_- < z_+$. -/
theorem riemann_contact_forwardRarefaction {n : ℕ} {Φ : ℝ → ℝ} (hΦ : KKPhiHyp Φ)
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {uMinus : EuclideanSpace ℝ (Fin n)} {rPlus : ℝ}
    {ΘPlus : EuclideanSpace ℝ (Fin n)} (hrPlus : 0 < rPlus) (hΘPlus : ‖ΘPlus‖ = 1)
    (hzM : 0 ≤ kkZVar K uMinus) (hz : kkZVar K uMinus < kkZVar K (rPlus • ΘPlus)) :
    let uPlus := rPlus • ΘPlus; let zMinus := kkZVar K uMinus; let zPlus := kkZVar K uPlus
    let uStar := (zMinus / K ΘPlus) • ΘPlus
    0 ≤ zMinus / K ΘPlus ∧ kkZVar K uStar = zMinus ∧
      SatisfiesRankineHugoniot (kkFlux (fun u ↦ Φ (kkZVar K u))) (Φ zMinus) uStar uMinus ∧
      Φ zMinus ≤ kkZMu Φ zMinus ∧ kkZMu Φ zMinus < kkZMu Φ zPlus ∧
      ∀ ξ ∈ Set.Ioo (kkZMu Φ zMinus) (kkZMu Φ zPlus),
        IsSelfSimilarKKODE Φ K (rarefactionSol Φ K ΘPlus) ξ := by
  intro uPlus zMinus zPlus uStar
  have hKP_pos := k_pos_of_kkZVar_pos hrPlus hΘPlus (hzM.trans_lt hz)
  have hzStar : kkZVar K uStar = zMinus := by
    rcases hzM.eq_or_lt with h0 | hpos
    · dsimp only [uStar, zMinus]; rw [← h0, zero_div, zero_smul, kkZVar_zero]
    · rw [kkZVar_smul K (div_pos hpos hKP_pos) hΘPlus, div_mul_cancel₀ _ hKP_pos.ne']
  exact ⟨div_nonneg hzM hKP_pos.le, hzStar, contact_satisfiesRH Φ hzStar rfl,
    kkZ_le_kkZMu_of_nonneg hΦ hzM, hΦ.strictMono_kkZMu hz, fun ξ hξ ↦
      rarefactionSol_solves_selfSimilar hΦ hΘPlus hKP_pos.ne'
        (fun z hzm ↦ div_pos (hzM.trans_lt hzm.1) hKP_pos) hξ⟩

/-- **Classical Riemann 3 (`\overleftarrow{S} + J`)**: for $z_+ < z_- < 0$. -/
theorem riemann_backwardShock_contact {n : ℕ} {Φ : ℝ → ℝ} (hΦ : KKPhiHyp Φ)
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {rMinus : ℝ} {ΘMinus uPlus : EuclideanSpace ℝ (Fin n)}
    (hrMinus : 0 < rMinus) (hΘMinus : ‖ΘMinus‖ = 1) (hzM : kkZVar K (rMinus • ΘMinus) < 0)
    (hz : kkZVar K uPlus < kkZVar K (rMinus • ΘMinus)) :
    let uMinus := rMinus • ΘMinus; let zMinus := kkZVar K uMinus; let zPlus := kkZVar K uPlus
    let uStar := (zPlus / K ΘMinus) • ΘMinus
    let sS := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus; let sJ := Φ zPlus
    0 < zPlus / K ΘMinus ∧ kkZVar K uStar = zPlus ∧
      SatisfiesRankineHugoniot (kkFlux (fun u ↦ Φ (kkZVar K u))) sS uStar uMinus ∧
      SatisfiesRankineHugoniot (kkFlux (fun u ↦ Φ (kkZVar K u))) sJ uPlus uStar ∧
      TauCeti.PDE.IsStrictLaxShock (kkZFlux Φ) zMinus zPlus ∧
      kkZMu Φ zPlus < sS ∧ sS < kkZMu Φ zMinus ∧ sS < sJ ∧ sS < Φ zMinus := by
  intro uMinus zMinus zPlus uStar sS sJ
  have hKM_neg := k_neg_of_kkZVar_neg hrMinus hΘMinus hzM
  have hrStar_pos : 0 < zPlus / K ΘMinus := div_pos_of_neg_of_neg (hz.trans hzM) hKM_neg
  have hzStar : kkZVar K uStar = zPlus := by
    rw [kkZVar_smul K hrStar_pos hΘMinus, div_mul_cancel₀ _ hKM_neg.ne]
  have hS : SatisfiesRankineHugoniot (kkFlux (fun u ↦ Φ (kkZVar K u))) sS uStar uMinus := by
    have h0 := sameDir_shock_satisfiesRH Φ hrStar_pos hrMinus hΘMinus
      (by rw [hzStar]; exact hz.ne')
    rwa [hzStar] at h0
  obtain ⟨hlax, hm1, hm2, hp1, hp2⟩ := backward_shock_entropy_ineq hΦ hz hzM
  exact ⟨hrStar_pos, hzStar, hS, contact_satisfiesRH Φ rfl hzStar, hlax, hm1, hm2, hp1, hp2⟩

/-- **Classical Riemann 4 (`\overleftarrow{R} + J`)**: for $z_- < z_+ \le 0$. -/
theorem riemann_backwardRarefaction_contact {n : ℕ} {Φ : ℝ → ℝ} (hΦ : KKPhiHyp Φ)
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {rMinus : ℝ} {ΘMinus uPlus : EuclideanSpace ℝ (Fin n)}
    (hrMinus : 0 < rMinus) (hΘMinus : ‖ΘMinus‖ = 1) (hzP : kkZVar K uPlus ≤ 0)
    (hz : kkZVar K (rMinus • ΘMinus) < kkZVar K uPlus) :
    let uMinus := rMinus • ΘMinus; let zMinus := kkZVar K uMinus; let zPlus := kkZVar K uPlus
    let uStar := (zPlus / K ΘMinus) • ΘMinus
    0 ≤ zPlus / K ΘMinus ∧ kkZVar K uStar = zPlus ∧
      SatisfiesRankineHugoniot (kkFlux (fun u ↦ Φ (kkZVar K u))) (Φ zPlus) uPlus uStar ∧
      kkZMu Φ zMinus < kkZMu Φ zPlus ∧ kkZMu Φ zPlus ≤ Φ zPlus ∧
      ∀ ξ ∈ Set.Ioo (kkZMu Φ zMinus) (kkZMu Φ zPlus),
        IsSelfSimilarKKODE Φ K (rarefactionSol Φ K ΘMinus) ξ := by
  intro uMinus zMinus zPlus uStar
  have hKM_neg := k_neg_of_kkZVar_neg hrMinus hΘMinus (hz.trans_le hzP)
  have hzStar : kkZVar K uStar = zPlus := by
    rcases hzP.eq_or_lt with h0 | hneg
    · dsimp only [uStar, zPlus]; rw [h0, zero_div, zero_smul, kkZVar_zero]
    · rw [kkZVar_smul K (div_pos_of_neg_of_neg hneg hKM_neg) hΘMinus,
        div_mul_cancel₀ _ hKM_neg.ne]
  exact ⟨div_nonneg_of_nonpos hzP hKM_neg.le, hzStar, contact_satisfiesRH Φ rfl hzStar,
    hΦ.strictMono_kkZMu hz, kkZMu_le_kkZ_of_nonpos hΦ hzP, fun ξ hξ ↦
      rarefactionSol_solves_selfSimilar hΦ hΘMinus hKM_neg.ne
        (fun z hzm ↦ div_pos_of_neg_of_neg (hzm.2.trans_le hzP) hKM_neg) hξ⟩

/-- **Classical Riemann 5 (`\overleftarrow{R} + \overrightarrow{R}`)**: for $z_- < 0 < z_+$. -/
theorem riemann_backwardRarefaction_forwardRarefaction {n : ℕ} {Φ : ℝ → ℝ} (hΦ : KKPhiHyp Φ)
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {rMinus rPlus : ℝ}
    {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} (hrMinus : 0 < rMinus) (hrPlus : 0 < rPlus)
    (hΘMinus : ‖ΘMinus‖ = 1) (hΘPlus : ‖ΘPlus‖ = 1)
    (hzM : kkZVar K (rMinus • ΘMinus) < 0) (hzP : 0 < kkZVar K (rPlus • ΘPlus)) :
    let zMinus := kkZVar K (rMinus • ΘMinus); let zPlus := kkZVar K (rPlus • ΘPlus)
    kkZMu Φ zMinus < 0 ∧ 0 < kkZMu Φ zPlus ∧
      (∀ ξ ∈ Set.Ioo (kkZMu Φ zMinus) 0, IsSelfSimilarKKODE Φ K (rarefactionSol Φ K ΘMinus) ξ) ∧
      (∀ ξ ∈ Set.Ioo 0 (kkZMu Φ zPlus), IsSelfSimilarKKODE Φ K (rarefactionSol Φ K ΘPlus) ξ) := by
  intro zMinus zPlus
  have hKM_neg := k_neg_of_kkZVar_neg hrMinus hΘMinus hzM
  have hKP_pos := k_pos_of_kkZVar_pos hrPlus hΘPlus hzP
  exact ⟨hΦ.kkZMu_neg_iff.mpr hzM, hΦ.kkZMu_pos_iff.mpr hzP, fun ξ hξ ↦
      rarefactionSol_solves_selfSimilar hΦ hΘMinus hKM_neg.ne (fun z hzm ↦
        div_pos_of_neg_of_neg hzm.2 hKM_neg) ⟨hξ.1, by rw [hΦ.kkZMu_zero]; exact hξ.2⟩,
    fun ξ hξ ↦ rarefactionSol_solves_selfSimilar hΦ hΘPlus hKP_pos.ne'
      (fun z hzm ↦ div_pos hzm.1 hKP_pos) ⟨by rw [hΦ.kkZMu_zero]; exact hξ.1, hξ.2⟩⟩

/-- Obstruction for $z_+ < 0 < z_-$: no monotone rarefaction and no same-direction Lax shock
exists. -/
theorem overcompressive_no_classical_sameDir_or_rarefaction {n : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {rMinus rPlus : ℝ}
    {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} (hrMinus : 0 < rMinus) (hrPlus : 0 < rPlus)
    (hΘMinus : ‖ΘMinus‖ = 1) (hΘPlus : ‖ΘPlus‖ = 1)
    (hzP : kkZVar K (rPlus • ΘPlus) < 0) (hzM : 0 < kkZVar K (rMinus • ΘMinus)) :
    ¬ (kkZVar K (rMinus • ΘMinus) < kkZVar K (rPlus • ΘPlus)) ∧ ΘPlus ≠ ΘMinus := by
  refine ⟨by linarith, fun heq ↦ ?_⟩
  rw [kkZVar_smul K hrPlus hΘPlus, heq] at hzP
  rw [kkZVar_smul K hrMinus hΘMinus] at hzM; nlinarith

end SelfSimilarAndClassicalRiemann

section SingularLimitsAndDeltaShockLemma

theorem rStar_tendsto_atTop_of_tendsto_zero_right {zMinus : ℝ} (hzM : 0 < zMinus) :
    Tendsto (fun k : ℝ ↦ zMinus / k) (𝓝[>] 0) atTop :=
  tendsto_const_nhds.pos_mul_atTop hzM tendsto_inv_nhdsGT_zero

theorem forwardShockSpeed_tendsto_nhdsGT {Φ : ℝ → ℝ} (hΦ : KKPhiHyp Φ) {zMinus : ℝ}
    (hzM : 0 < zMinus) :
    Tendsto (fun zPlus ↦ TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus)
      (𝓝[>] 0) (𝓝[>] (Φ zMinus)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.eventually_of_mem (Ioo_mem_nhdsGT hzM) fun z hz ↦
    (forward_shock_entropy_ineq hΦ hz.1 hz.2).2.2.2.2⟩
  have hlim : Tendsto (fun zPlus : ℝ ↦ (Φ zPlus * zPlus - Φ zMinus * zMinus) / (zPlus - zMinus))
      (𝓝 (0 : ℝ)) (𝓝 ((Φ 0 * 0 - Φ zMinus * zMinus) / (0 - zMinus))) :=
    (((hΦ.continuous.continuousAt.mul continuousAt_id).sub continuousAt_const).div
      (continuousAt_id.sub continuousAt_const) (by simp [hzM.ne'])).tendsto
  rw [hΦ.map_zero, zero_mul, zero_sub, zero_sub, neg_div_neg_eq, mul_div_cancel_right₀ _ hzM.ne']
    at hlim
  exact (hlim.mono_left nhdsWithin_le_nhds).congr'
    (Eventually.of_forall fun _ ↦ by simp [TauCeti.PDE.rankineHugoniotSpeed_apply])

theorem backwardShockSpeed_tendsto_nhdsLT {Φ : ℝ → ℝ} (hΦ : KKPhiHyp Φ) {zPlus : ℝ}
    (hzP : zPlus < 0) :
    Tendsto (fun zMinus ↦ TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus)
      (𝓝[<] 0) (𝓝[<] (Φ zPlus)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.eventually_of_mem (Ioo_mem_nhdsLT hzP) fun z hz ↦
    (backward_shock_entropy_ineq hΦ hz.1 hz.2).2.2.2.1⟩
  have hlim : Tendsto (fun zMinus : ℝ ↦ (Φ zPlus * zPlus - Φ zMinus * zMinus) / (zPlus - zMinus))
      (𝓝 (0 : ℝ)) (𝓝 ((Φ zPlus * zPlus - Φ 0 * 0) / (zPlus - 0))) :=
    ((continuousAt_const.sub (hΦ.continuous.continuousAt.mul continuousAt_id)).div
      (continuousAt_const.sub continuousAt_id) (by simp [hzP.ne])).tendsto
  rw [hΦ.map_zero, zero_mul, sub_zero, sub_zero, mul_div_cancel_right₀ _ hzP.ne] at hlim
  exact (hlim.mono_left nhdsWithin_le_nhds).congr'
    (Eventually.of_forall fun _ ↦ by simp [TauCeti.PDE.rankineHugoniotSpeed_apply])

/-- Integration-by-parts identity for vector self-similar equations `\re{rxi}`:
$\int_a^b q(\xi)\, d\xi = (b - \phi_z(b)) q(b) - (a - \phi_z(a)) q(a)$. -/
theorem selfSimilar_ibp_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {q q' g' : ℝ → E} {φz : ℝ → ℝ} {a b : ℝ}
    (hq : ∀ ξ ∈ Set.uIcc a b, HasDerivAt q (q' ξ) ξ)
    (hg : ∀ ξ ∈ Set.uIcc a b, HasDerivAt (fun η ↦ φz η • q η) (g' ξ) ξ)
    (hq_cont : ContinuousOn q (Set.uIcc a b))
    (hode : ∀ ξ ∈ Set.uIcc a b, -ξ • q' ξ + g' ξ = 0) :
    (∫ ξ in a..b, q ξ) = (b - φz b) • q b - (a - φz a) • q a := by
  have hF : ∀ ξ ∈ Set.uIcc a b, HasDerivAt (fun η ↦ (-η + φz η) • q η) (-q ξ) ξ := fun ξ hξ ↦ by
    have hxq : HasDerivAt (fun η : ℝ ↦ η • q η) (q ξ + ξ • q' ξ) ξ :=
      ((hasDerivAt_id ξ).smul (hq ξ hξ)).congr_deriv (by dsimp; rw [one_smul, add_comm])
    have hd : g' ξ - (q ξ + ξ • q' ξ) = -q ξ := by
      rw [show g' ξ - (q ξ + ξ • q' ξ) = (-ξ • q' ξ + g' ξ) - q ξ by rw [neg_smul]; abel,
        hode ξ hξ, zero_sub]
    have hf : (fun η ↦ φz η • q η - η • q η) = fun η ↦ (-η + φz η) • q η :=
      funext fun η ↦ by rw [add_smul, neg_smul]; abel
    exact hd ▸ (hf ▸ ((hg ξ hξ).sub hxq))
  have hint := congrArg Neg.neg
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hF hq_cont.neg.intervalIntegrable)
  rw [intervalIntegral.integral_neg, neg_neg] at hint
  rw [hint, show b - φz b = -(-b + φz b) by ring, show a - φz a = -(-a + φz a) by ring,
    neg_smul, neg_smul]; abel

/-- Scalar integration-by-parts identity for `\re{zxi}`. -/
theorem selfSimilar_ibp_scalar {z z' g' φz : ℝ → ℝ} {a b : ℝ}
    (hz : ∀ ξ ∈ Set.uIcc a b, HasDerivAt z (z' ξ) ξ)
    (hg : ∀ ξ ∈ Set.uIcc a b, HasDerivAt (fun η ↦ φz η * z η) (g' ξ) ξ)
    (hz_cont : ContinuousOn z (Set.uIcc a b))
    (hode : ∀ ξ ∈ Set.uIcc a b, -ξ * z' ξ + g' ξ = 0) :
    (∫ ξ in a..b, z ξ) = (b - φz b) * z b - (a - φz a) * z a := by
  simpa only [smul_eq_mul, neg_mul] using selfSimilar_ibp_vec (E := ℝ) hz hg hz_cont
    fun ξ hξ ↦ by simpa only [smul_eq_mul, neg_mul] using hode ξ hξ

private lemma integral_const_kkSpeed_eq {Φ : ℝ → ℝ} {zA zB : ℝ} (hne : zA ≠ zB) :
    let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zA zB
    (∫ _ in Φ zA..s, zA) = s * zB - Φ zB * zB := by
  intro s; dsimp only [s]; rw [intervalIntegral.integral_const, smul_eq_mul,
    TauCeti.PDE.rankineHugoniotSpeed_apply, kkZFlux_apply, kkZFlux_apply]
  have hne' : zB - zA ≠ 0 := sub_ne_zero.mpr hne.symm; field_simp; ring

private lemma integral_uStar_eq {n : ℕ} {Φ : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {zA rB : ℝ} {Θ : EuclideanSpace ℝ (Fin n)} (hK : K Θ ≠ 0) (hzne : zA ≠ rB * K Θ) :
    let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zA (rB * K Θ)
    (∫ _ in Φ zA..s, (zA / K Θ) • Θ) = (s - Φ (rB * K Θ)) • (rB • Θ) := by
  intro s; dsimp only [s]; rw [intervalIntegral.integral_const, smul_smul, smul_smul,
    rankineHugoniotSpeed_sub_right_eq hzne, rankineHugoniotSpeed_sub_left_eq hzne]
  congr 1; field_simp

/-- Singular limit `\re{d1}` in $J + \overrightarrow{S}$ as $z_+ \to 0^+$. -/
theorem limit_js_z_integral {Φ : ℝ → ℝ} (hΦ : KKPhiHyp Φ) {zMinus : ℝ} (hzM : 0 < zMinus) :
    (∀ zPlus ∈ Set.Ioo 0 zMinus,
      let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus
      (∫ _ in Φ zMinus..s, zMinus) = s * zPlus - Φ zPlus * zPlus) ∧
    Tendsto (fun zPlus : ℝ ↦
      ∫ _ in Φ zMinus..TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus, zMinus)
      (𝓝[>] 0) (𝓝 0) := by
  have hid : ∀ zPlus ∈ Set.Ioo 0 zMinus,
      (∫ _ in Φ zMinus..TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus, zMinus) =
        TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus * zPlus - Φ zPlus * zPlus :=
    fun _ hz ↦ integral_const_kkSpeed_eq hz.2.ne'
  have hs := (forwardShockSpeed_tendsto_nhdsGT hΦ hzM).mono_right nhdsWithin_le_nhds
  have h0 : Tendsto (fun z : ℝ ↦ z) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hφ := (hΦ.continuous.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hlim := (hs.mul h0).sub (hφ.mul h0); simp only [mul_zero, sub_self] at hlim
  exact ⟨hid, hlim.congr'
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hzM) fun z hz ↦ (hid z hz).symm)⟩

/-- Singular limit `\re{d2}` in $J + \overrightarrow{S}$ as $z_+ \to 0^+$. -/
theorem limit_js_u_integral {n : ℕ} {ι : Type*} {l : Filter ι} {Φ : ℝ → ℝ} (hΦ : KKPhiHyp Φ)
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {zMinus : ℝ} (hzM : 0 < zMinus)
    {rPlus : ι → ℝ} {ΘPlus : ι → EuclideanSpace ℝ (Fin n)} {uLim : EuclideanSpace ℝ (Fin n)}
    (hpol : ∀ᶠ i in l, 0 < rPlus i ∧ 0 < K (ΘPlus i) ∧ rPlus i * K (ΘPlus i) < zMinus)
    (hzP : Tendsto (fun i ↦ rPlus i * K (ΘPlus i)) l (𝓝[>] 0))
    (huP : Tendsto (fun i ↦ rPlus i • ΘPlus i) l (𝓝 uLim)) :
    Tendsto (fun i ↦
      let zPlus := rPlus i * K (ΘPlus i);
      let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus;
      let uStar := (zMinus / K (ΘPlus i)) • ΘPlus i;
      -(Φ zMinus) • (rPlus i • ΘPlus i) + ∫ _ in Φ zMinus..s, uStar) l (𝓝 0) := by
  have hs := ((forwardShockSpeed_tendsto_nhdsGT hΦ hzM).mono_right nhdsWithin_le_nhds).comp hzP
  have hφ := (hΦ.continuous.continuousAt (x := 0)).tendsto.comp
    (hzP.mono_right nhdsWithin_le_nhds)
  have hlim_c := (hs.sub (tendsto_const_nhds (x := Φ zMinus))).sub hφ
  rw [sub_self, zero_sub, hΦ.map_zero, neg_zero] at hlim_c
  have hlim0 := hlim_c.smul huP; rw [zero_smul] at hlim0
  refine hlim0.congr' (hpol.mono fun i ⟨_, hKP, hzlt⟩ ↦ ?_)
  dsimp only; simp only [Function.comp_apply]
  rw [integral_uStar_eq hKP.ne' hzlt.ne', ← add_smul]; congr 1; ring

/-- Singular limit `\re{d3}` in $\overleftarrow{S} + J$ as $z_- \to 0^-$. -/
theorem limit_sj_z_integral {Φ : ℝ → ℝ} (hΦ : KKPhiHyp Φ) {zPlus : ℝ} (hzP : zPlus < 0) :
    (∀ zMinus ∈ Set.Ioo zPlus 0,
      let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus
      (∫ _ in s..Φ zPlus, zPlus) = -(s * zMinus - Φ zMinus * zMinus)) ∧
    Tendsto (fun zMinus : ℝ ↦
      ∫ _ in TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus..Φ zPlus, zPlus)
      (𝓝[<] 0) (𝓝 0) := by
  have hid : ∀ zMinus ∈ Set.Ioo zPlus 0,
      (∫ _ in TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus..Φ zPlus, zPlus) =
        -(TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus * zMinus -
          Φ zMinus * zMinus) := fun _ hz ↦ by
    rw [intervalIntegral.integral_symm, TauCeti.PDE.rankineHugoniotSpeed_comm,
      integral_const_kkSpeed_eq hz.1.ne, TauCeti.PDE.rankineHugoniotSpeed_comm]
  have hs := (backwardShockSpeed_tendsto_nhdsLT hΦ hzP).mono_right nhdsWithin_le_nhds
  have h0 : Tendsto (fun z : ℝ ↦ z) (𝓝[<] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hφ := (hΦ.continuous.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Iio 0))
  have hlim := ((hs.mul h0).sub (hφ.mul h0)).neg; simp only [mul_zero, sub_self, neg_zero] at hlim
  exact ⟨hid, hlim.congr'
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT hzP) fun z hz ↦ (hid z hz).symm)⟩

/-- Repaired singular limit `\re{d4}` in $\overleftarrow{S} + J$ as $z_- \to 0^-$:
$+\phi(z_+) u_- + \int_s^{\phi(z_+)} u_*\, d\xi \to 0$. -/
theorem limit_sj_u_integral_repaired {n : ℕ} {ι : Type*} {l : Filter ι} {Φ : ℝ → ℝ}
    (hΦ : KKPhiHyp Φ) {K : EuclideanSpace ℝ (Fin n) → ℝ} {zPlus : ℝ} (hzP : zPlus < 0)
    {rMinus : ι → ℝ} {ΘMinus : ι → EuclideanSpace ℝ (Fin n)} {uLim : EuclideanSpace ℝ (Fin n)}
    (hpol : ∀ᶠ i in l, 0 < rMinus i ∧ K (ΘMinus i) < 0 ∧ zPlus < rMinus i * K (ΘMinus i))
    (hzM : Tendsto (fun i ↦ rMinus i * K (ΘMinus i)) l (𝓝[<] 0))
    (huM : Tendsto (fun i ↦ rMinus i • ΘMinus i) l (𝓝 uLim)) :
    Tendsto (fun i ↦
      let zMinus := rMinus i * K (ΘMinus i);
      let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus;
      let uStar := (zPlus / K (ΘMinus i)) • ΘMinus i;
      Φ zPlus • (rMinus i • ΘMinus i) + ∫ _ in s..Φ zPlus, uStar) l (𝓝 0) := by
  have hφ := (hΦ.continuous.continuousAt (x := 0)).tendsto.comp
    (hzM.mono_right nhdsWithin_le_nhds)
  have hs := ((backwardShockSpeed_tendsto_nhdsLT hΦ hzP).mono_right nhdsWithin_le_nhds).comp hzM
  have hlim_c := ((tendsto_const_nhds (x := Φ zPlus)).add hφ).sub hs
  rw [hΦ.map_zero, add_zero, sub_self] at hlim_c
  have hlim0 := hlim_c.smul huM; rw [zero_smul] at hlim0
  refine hlim0.congr' (hpol.mono fun i ⟨_, hKM, hzgt⟩ ↦ ?_)
  dsimp only; simp only [Function.comp_apply]
  rw [intervalIntegral.integral_symm, TauCeti.PDE.rankineHugoniotSpeed_comm,
    integral_uStar_eq hKM.ne hzgt.ne, TauCeti.PDE.rankineHugoniotSpeed_comm, ← neg_smul,
    ← add_smul]; congr 1; ring

/-- Counterexample refuting the printed sign in `\re{d4}` of the source paper. -/
theorem erratum_d4_counterexample :
    let K : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ v 0
    let zPlus : ℝ := -1
    let ΘMinus : ℝ → EuclideanSpace ℝ (Fin 2) := fun ε ↦ !₂[-ε, √(1 - ε ^ 2)]
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      let zMinus := K (ΘMinus ε);
      let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux id) zMinus zPlus;
      let uStar := (zPlus / K (ΘMinus ε)) • ΘMinus ε;
      id zPlus • ΘMinus ε + (∫ _ in s..id zPlus, uStar) = 0 ∧
      -(id zPlus) • ΘMinus ε + (∫ _ in s..id zPlus, uStar) = (2 : ℝ) • ΘMinus ε) ∧
    Tendsto (fun ε : ℝ ↦
      let zMinus := K (ΘMinus ε);
      let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux id) zMinus zPlus;
      let uStar := (zPlus / K (ΘMinus ε)) • ΘMinus ε;
      -(id zPlus) • ΘMinus ε + (∫ _ in s..id zPlus, uStar)) (𝓝[>] 0) (𝓝 !₂[0, 2]) := by
  intro K zPlus ΘMinus
  have hid_eq : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (∫ _ in TauCeti.PDE.rankineHugoniotSpeed (kkZFlux id) (K (ΘMinus ε)) zPlus..id zPlus,
        (zPlus / K (ΘMinus ε)) • ΘMinus ε) = ΘMinus ε := fun ε hε ↦ by
    have hK_eq : K (ΘMinus ε) = -ε := by simp [K, ΘMinus]
    have hne : (-1 : ℝ) - (-ε) ≠ 0 := by linarith [hε.1, hε.2]
    have hs : TauCeti.PDE.rankineHugoniotSpeed (kkZFlux id) (K (ΘMinus ε)) zPlus = -1 - ε := by
      rw [hK_eq, TauCeti.PDE.rankineHugoniotSpeed_apply]; dsimp [zPlus, kkZFlux]
      field_simp [hε.1.ne']; ring
    rw [hs, intervalIntegral.integral_const, smul_smul, hK_eq,
      show (id zPlus - (-1 - ε)) * (zPlus / -ε) = 1 by
        dsimp [zPlus]; field_simp [hε.1.ne']; ring, one_smul]
  refine ⟨fun ε hε ↦ by
    dsimp only; rw [hid_eq ε hε]
    exact ⟨by dsimp [zPlus]; rw [neg_smul, one_smul, neg_add_cancel],
      by dsimp [zPlus]; rw [neg_neg, one_smul, ← two_smul ℝ]⟩, ?_⟩
  have hpi : ContinuousAt (fun ε : ℝ ↦ ![-ε, √(1 - ε ^ 2)]) 0 := continuousAt_pi.mpr fun j ↦ by
    fin_cases j
    · exact continuousAt_id.neg
    · exact (continuousAt_const.sub (continuousAt_id.pow 2)).sqrt
  have hcont0 : ContinuousAt ΘMinus 0 :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.comp hpi
  have hval : (2 : ℝ) • ΘMinus 0 = !₂[0, 2] := by ext j; fin_cases j <;> simp [ΘMinus]
  exact ((hval ▸ tendsto_const_nhds.smul hcont0).mono_left nhdsWithin_le_nhds).congr'
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ by
      dsimp only; rw [hid_eq ε hε]; dsimp [zPlus]; rw [neg_neg, one_smul, ← two_smul ℝ])

/-- Left delta-shock weight $\alpha_- = -(s - \phi(z_-)) r_-$ (`\re{oc}`). -/
def deltaAlphaMinus (Φ : ℝ → ℝ) (s zMinus rMinus : ℝ) : ℝ := -(s - Φ zMinus) * rMinus
theorem deltaAlphaMinus_def (Φ : ℝ → ℝ) :
    deltaAlphaMinus Φ = fun s zMinus rMinus ↦ -(s - Φ zMinus) * rMinus := rfl
@[simp, grind =] theorem deltaAlphaMinus_apply (Φ : ℝ → ℝ) (s zMinus rMinus : ℝ) :
    deltaAlphaMinus Φ s zMinus rMinus = -(s - Φ zMinus) * rMinus := rfl

/-- Right delta-shock weight $\alpha_+ = (s - \phi(z_+)) r_+$ (`\re{oc}`). -/
def deltaAlphaPlus (Φ : ℝ → ℝ) (s zPlus rPlus : ℝ) : ℝ := (s - Φ zPlus) * rPlus
theorem deltaAlphaPlus_def (Φ : ℝ → ℝ) :
    deltaAlphaPlus Φ = fun s zPlus rPlus ↦ (s - Φ zPlus) * rPlus := rfl
@[simp, grind =] theorem deltaAlphaPlus_apply (Φ : ℝ → ℝ) (s zPlus rPlus : ℝ) :
    deltaAlphaPlus Φ s zPlus rPlus = (s - Φ zPlus) * rPlus := rfl

/-- Nonnegativity `\re{oc}` of $\alpha_\pm$ for $z_+ \le 0 \le z_-$ with $z_+ < z_-$. -/
theorem deltaAlpha_nonneg {Φ : ℝ → ℝ} (hΦ : KKPhiHyp Φ) {zMinus zPlus rMinus rPlus : ℝ}
    (hzP : zPlus ≤ 0) (hzM : 0 ≤ zMinus) (hz : zPlus < zMinus)
    (hrM : 0 ≤ rMinus) (hrP : 0 ≤ rPlus) :
    let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus
    0 ≤ deltaAlphaMinus Φ s zMinus rMinus ∧ 0 ≤ deltaAlphaPlus Φ s zPlus rPlus := by
  intro s; obtain ⟨_, hs1, hs2, _⟩ := overcompressive_shock_entropy_ineq hΦ hzP hzM hz
  exact ⟨mul_nonneg (by linarith) hrM, mul_nonneg (by linarith) hrP⟩

/-- Scalar Rankine–Hugoniot balance `\re{zKK}` / `\re{z-+}`. -/
theorem deltaShock_z_balance {n : ℕ} {Φ : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {s rMinus rPlus : ℝ} {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    (hrM : 0 < rMinus) (hrP : 0 < rPlus) (hΘM : ‖ΘMinus‖ = 1) (hΘP : ‖ΘPlus‖ = 1)
    (hRH : SatisfiesRankineHugoniot (kkZFlux Φ) s
      (kkZVar K (rPlus • ΘPlus)) (kkZVar K (rMinus • ΘMinus))) :
    let zMinus := kkZVar K (rMinus • ΘMinus); let zPlus := kkZVar K (rPlus • ΘPlus)
    deltaAlphaMinus Φ s zMinus rMinus * K ΘMinus +
      deltaAlphaPlus Φ s zPlus rPlus * K ΘPlus = 0 ∧
    -s * (zMinus - zPlus) + zMinus * Φ zMinus - zPlus * Φ zPlus = 0 := by
  intro zMinus zPlus
  have hzM_eq : zMinus = rMinus * K ΘMinus := kkZVar_smul K hrM hΘM
  have hzP_eq : zPlus = rPlus * K ΘPlus := kkZVar_smul K hrP hΘP
  rw [satisfiesRankineHugoniot_iff, kkZFlux_apply, kkZFlux_apply, smul_eq_mul] at hRH
  have h2 : -s * (zMinus - zPlus) + zMinus * Φ zMinus - zPlus * Φ zPlus = 0 := by linarith
  refine ⟨?_, h2⟩; rw [deltaAlphaMinus_apply, deltaAlphaPlus_apply]
  linear_combination h2 + (s - Φ zMinus) * hzM_eq - (s - Φ zPlus) * hzP_eq

/-- Rankine–Hugoniot vector deficit `\re{uKK}` / `\re{uu-+2}`. -/
theorem deltaShock_u_deficit_eq {n : ℕ} {Φ : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {rMinus rPlus : ℝ} {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    (hrM : 0 < rMinus) (hrP : 0 < rPlus) (hΘM : ‖ΘMinus‖ = 1) (hΘP : ‖ΘPlus‖ = 1)
    (hzne : kkZVar K (rMinus • ΘMinus) ≠ kkZVar K (rPlus • ΘPlus)) :
    let uMinus := rMinus • ΘMinus; let uPlus := rPlus • ΘPlus
    let zMinus := kkZVar K uMinus; let zPlus := kkZVar K uPlus
    let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus
    (s - Φ zPlus) • uPlus + (Φ zMinus - s) • uMinus =
      deltaAlphaMinus Φ s zMinus rMinus • ΘMinus + deltaAlphaPlus Φ s zPlus rPlus • ΘPlus ∧
    deltaAlphaMinus Φ s zMinus rMinus • ΘMinus + deltaAlphaPlus Φ s zPlus rPlus • ΘPlus =
      ((Φ zMinus - Φ zPlus) / (zMinus - zPlus) * rMinus * rPlus) •
        (K ΘMinus • ΘPlus - K ΘPlus • ΘMinus) := by
  intro uMinus uPlus zMinus zPlus s
  have hzM_eq : kkZVar K (rMinus • ΘMinus) = rMinus * K ΘMinus := kkZVar_smul K hrM hΘM
  have hzP_eq : kkZVar K (rPlus • ΘPlus) = rPlus * K ΘPlus := kkZVar_smul K hrP hΘP
  refine ⟨by ext i; simp [uPlus, uMinus]; ring, ?_⟩
  rw [deltaAlphaMinus_apply, deltaAlphaPlus_apply, rankineHugoniotSpeed_sub_right_eq hzne,
    rankineHugoniotSpeed_sub_left_eq hzne]
  dsimp only [zMinus, zPlus, uMinus, uPlus]; rw [hzM_eq, hzP_eq]; ext i; simp; ring

/-- Vanishing deficit characterization for $z_+ < 0 < z_-$. -/
theorem deltaShock_u_deficit_eq_zero_iff {n : ℕ} {Φ : ℝ → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : KKPhiHyp Φ) (hK : IsAntipodalOdd K) {rMinus rPlus : ℝ}
    {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)} (hrM : 0 < rMinus) (hrP : 0 < rPlus)
    (hΘM : ‖ΘMinus‖ = 1) (hΘP : ‖ΘPlus‖ = 1)
    (hzP : kkZVar K (rPlus • ΘPlus) < 0) (hzM : 0 < kkZVar K (rMinus • ΘMinus)) :
    let zMinus := kkZVar K (rMinus • ΘMinus); let zPlus := kkZVar K (rPlus • ΘPlus)
    let s := TauCeti.PDE.rankineHugoniotSpeed (kkZFlux Φ) zMinus zPlus
    (deltaAlphaMinus Φ s zMinus rMinus • ΘMinus + deltaAlphaPlus Φ s zPlus rPlus • ΘPlus = 0) ↔
      (ΘPlus = ΘMinus ∨ ΘPlus = -ΘMinus) := by
  intro zMinus zPlus s
  have hzne : zMinus ≠ zPlus := (hzP.trans hzM).ne'
  rw [(deltaShock_u_deficit_eq (Φ := Φ) hrM hrP hΘM hΘP hzne).2, smul_eq_zero]
  have hc_pos : 0 < (Φ zMinus - Φ zPlus) / (zMinus - zPlus) * rMinus * rPlus := mul_pos
    (mul_pos (div_pos (sub_pos.mpr (hΦ.strictMono (hzP.trans hzM))) (sub_pos.mpr (hzP.trans hzM)))
      hrM) hrP
  rw [or_iff_right hc_pos.ne', sub_eq_zero]
  have hKM_pos := k_pos_of_kkZVar_pos hrM hΘM hzM; have hKP_neg := k_neg_of_kkZVar_neg hrP hΘP hzP
  constructor
  · intro heq; have hnorm := congrArg norm heq
    simp only [norm_smul, Real.norm_eq_abs, hΘM, hΘP, mul_one] at hnorm
    rcases abs_eq_abs.mp hnorm with hK_eq | hK_eq
    · linarith
    · right; have heq' : K ΘMinus • ΘPlus = K ΘMinus • (-ΘMinus) := by
        rw [smul_neg, heq, show K ΘPlus = -K ΘMinus by linarith, neg_smul]
      exact smul_right_injective _ hKM_pos.ne' heq'
  · rintro (rfl | rfl) <;> first | linarith | rw [hK ΘMinus, neg_smul, smul_neg]

end SingularLimitsAndDeltaShockLemma

section AngularFluxCase

/-- Purely angular flux $\phi(u) = \phi(\|u\|^{-1} u)$. -/
def angularFlux {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : ℝ := φ (‖u‖⁻¹ • u)
theorem angularFlux_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    angularFlux φ = fun u ↦ φ (‖u‖⁻¹ • u) := rfl
@[simp, grind =] theorem angularFlux_apply {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : angularFlux φ u = φ (‖u‖⁻¹ • u) := rfl

theorem angularFlux_smul {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) {r : ℝ}
    {Θ : EuclideanSpace ℝ (Fin n)} (hr : 0 < r) (hΘ : ‖Θ‖ = 1) :
    angularFlux φ (r • Θ) = φ Θ := by
  rw [angularFlux_apply, norm_smul, Real.norm_of_nonneg hr.le, hΘ, mul_one, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

/-- Angular level set $U_{\phi_0} = \{u \neq 0 : \phi(\|u\|^{-1} u) = \phi_0\}$. -/
def thetaLevelSet {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (φ₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {u | u ≠ 0 ∧ φ (‖u‖⁻¹ • u) = φ₀}
theorem thetaLevelSet_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (φ₀ : ℝ) :
    thetaLevelSet φ φ₀ = {u | u ≠ 0 ∧ φ (‖u‖⁻¹ • u) = φ₀} := rfl
@[simp, grind =] theorem mem_thetaLevelSet_iff {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ₀ : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ thetaLevelSet φ φ₀ ↔ u ≠ 0 ∧ φ (‖u‖⁻¹ • u) = φ₀ := Iff.rfl

theorem mem_thetaLevelSet_iff_polar {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (φ₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ thetaLevelSet φ φ₀ ↔
      ∃ r : ℝ, 0 < r ∧ ∃ Θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        u = r • Θ ∧ φ Θ = φ₀ := by
  refine ⟨fun ⟨hu, hφ⟩ ↦ ⟨‖u‖, norm_pos_iff.mpr hu, ‖u‖⁻¹ • u, ?_, ?_, hφ⟩, ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]
  · rintro ⟨r, hr, Θ, hΘ, rfl, hφ⟩; rw [Metric.mem_sphere, dist_zero_right] at hΘ
    exact ⟨smul_ne_zero hr.ne' (norm_ne_zero_iff.mp (by linarith)),
      by rw [← hφ, ← angularFlux_smul φ hr hΘ, angularFlux_apply]⟩

/-- Rankine–Hugoniot classification `\re{rhtheta}` for $\phi = \phi(\Theta)$. -/
theorem angular_rankineHugoniot_classification {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {s rMinus rPlus : ℝ} {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    (hrM : 0 < rMinus) (hrP : 0 < rPlus) (hΘM : ‖ΘMinus‖ = 1) (hΘP : ‖ΘPlus‖ = 1)
    (hRH : SatisfiesRankineHugoniot (kkFlux (angularFlux φ)) s
      (rPlus • ΘPlus) (rMinus • ΘMinus)) :
    (s = φ ΘPlus ∧ φ ΘPlus = φ ΘMinus) ∨
      (ΘPlus = ΘMinus ∧ (rPlus • ΘPlus = rMinus • ΘMinus ∨ s = φ ΘMinus)) ∨
      (ΘPlus = -ΘMinus ∧ s = (φ ΘMinus * rMinus + φ (-ΘMinus) * rPlus) / (rMinus + rPlus)) := by
  have hP := angularFlux_smul φ hrP hΘP; have hM := angularFlux_smul φ hrM hΘM
  rcases polar_rankineHugoniot_dichotomy hrM hrP hΘM hΘP hRH with heq | ⟨hsP, hsM⟩ | ⟨hφ, hdir⟩
  · have hn := congrArg norm heq
    simp only [norm_smul, Real.norm_eq_abs, hΘM, hΘP, mul_one, abs_of_pos hrP, abs_of_pos hrM]
      at hn
    exact Or.inr (Or.inl ⟨smul_right_injective _ hrM.ne' (hn ▸ heq), Or.inl heq⟩)
  · rw [hP] at hsP; rw [hM] at hsM; exact Or.inl ⟨hsP, hsP.symm.trans hsM⟩
  · rw [hP, hM] at hφ
    rcases hdir with hdir | hdir
    · exact absurd (congrArg φ hdir) hφ
    · right; right; refine ⟨hdir, ?_⟩
      rw [polar_rankineHugoniot_iff, hP, hM, hdir] at hRH
      have hc := smul_left_injective ℝ (norm_ne_zero_iff.mp (by linarith : ‖ΘMinus‖ ≠ 0))
        (by simpa [smul_neg, neg_smul] using hRH :
          (-((s - φ (-ΘMinus)) * rPlus)) • ΘMinus = ((s - φ ΘMinus) * rMinus) • ΘMinus)
      rw [eq_div_iff (add_pos hrM hrP).ne']; linarith

theorem angular_contact_iff_mem_thetaLevelSet {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {uMinus uPlus : EuclideanSpace ℝ (Fin n)} (huM : uMinus ≠ 0) (huP : uPlus ≠ 0)
    (hnotAnti : ‖uPlus‖⁻¹ • uPlus ≠ -(‖uMinus‖⁻¹ • uMinus)) :
    (∃ s : ℝ, SatisfiesRankineHugoniot (kkFlux (angularFlux φ)) s uPlus uMinus) ↔
      ∃ φ₀ : ℝ, uMinus ∈ thetaLevelSet φ φ₀ ∧ uPlus ∈ thetaLevelSet φ φ₀ := by
  let rM := ‖uMinus‖; let rP := ‖uPlus‖; let ΘM := rM⁻¹ • uMinus; let ΘP := rP⁻¹ • uPlus
  have hrM : 0 < rM := norm_pos_iff.mpr huM; have hrP : 0 < rP := norm_pos_iff.mpr huP
  have hΘM : ‖ΘM‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hrM.ne']
  have hΘP : ‖ΘP‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hrP.ne']
  constructor
  · rintro ⟨s, hRH⟩
    rw [show uMinus = rM • ΘM by simp [rM, ΘM, smul_smul, mul_inv_cancel₀ hrM.ne'],
      show uPlus = rP • ΘP by simp [rP, ΘP, smul_smul, mul_inv_cancel₀ hrP.ne']] at hRH
    rcases angular_rankineHugoniot_classification hrM hrP hΘM hΘP hRH with
      ⟨_, hφ⟩ | ⟨hΘ, _⟩ | ⟨hanti, _⟩
    · exact ⟨φ ΘM, ⟨huM, rfl⟩, ⟨huP, show φ ΘP = φ ΘM from hφ⟩⟩
    · exact ⟨φ ΘM, ⟨huM, rfl⟩, ⟨huP, show φ ΘP = φ ΘM from by rw [hΘ]⟩⟩
    · exact absurd hanti hnotAnti
  · rintro ⟨φ₀, ⟨_, hφM⟩, ⟨_, hφP⟩⟩; refine ⟨φ₀, ?_⟩; rw [satisfiesRankineHugoniot_kkFlux_iff]
    change (φ₀ - φ ΘP) • uPlus = (φ₀ - φ ΘM) • uMinus
    rw [hφP, hφM, sub_self, zero_smul, zero_smul]

/-- Self-similar angular ODE `\re{th}` for $\phi = \phi(\Theta)$. -/
theorem selfSimilar_angular_polar {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : ℝ → EuclideanSpace ℝ (Fin n)) {ξ : ℝ} (hU : DifferentiableAt ℝ U ξ) (hne : U ξ ≠ 0) :
    let r : ℝ → ℝ := fun η ↦ ‖U η‖
    let Θ : ℝ → EuclideanSpace ℝ (Fin n) := fun η ↦ (‖U η‖)⁻¹ • U η
    (-ξ + φ (Θ ξ)) • deriv U ξ + deriv (fun η ↦ φ (Θ η)) ξ • U ξ =
      (deriv (fun η ↦ φ (Θ η)) ξ * r ξ + (φ (Θ ξ) - ξ) * deriv r ξ) • Θ ξ +
        ((φ (Θ ξ) - ξ) * r ξ) • deriv Θ ξ := by
  intro r Θ
  have hrt : DifferentiableAt ℝ r ξ := hU.norm ℝ hne
  have hθt : DifferentiableAt ℝ Θ ξ := (hrt.inv (norm_ne_zero_iff.mpr hne)).smul hU
  have hU_eq : U = fun η ↦ r η • Θ η := funext fun η ↦ by
    by_cases h0 : U η = 0 <;> simp [r, Θ, h0, smul_smul, mul_inv_cancel₀]
  rw [show U ξ = r ξ • Θ ξ from congrFun hU_eq ξ, hU_eq, deriv_fun_smul''' hrt hθt]
  ext i; simp; ring

/-- No non-constant non-vacuum smooth self-similar solution exists in `\re{th}`. -/
theorem selfSimilar_angular_cavitation_forced {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    {r : ℝ → ℝ} {Θ : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    (hr_diff : ∀ ξ ∈ Set.Ioo a b, DifferentiableAt ℝ r ξ)
    (hΘ_diff : ∀ ξ ∈ Set.Ioo a b, DifferentiableAt ℝ Θ ξ)
    (hΘ_norm : ∀ ξ ∈ Set.Ioo a b, ‖Θ ξ‖ = 1)
    (hth : ∀ ξ ∈ Set.Ioo a b,
      (deriv (fun η ↦ φ (Θ η)) ξ * r ξ + (φ (Θ ξ) - ξ) * deriv r ξ) • Θ ξ +
        ((φ (Θ ξ) - ξ) * r ξ) • deriv Θ ξ = 0) :
    ((∀ ξ ∈ Set.Ioo a b, deriv Θ ξ = 0) →
      ∀ ξ₁ ∈ Set.Ioo a b, ∀ ξ₂ ∈ Set.Ioo a b, r ξ₁ • Θ ξ₁ = r ξ₂ • Θ ξ₂) ∧
    (∀ c d : ℝ, c < d → Set.Ioo c d ⊆ Set.Ioo a b →
      ¬ ∀ ξ ∈ Set.Ioo c d, r ξ ≠ 0 ∧ deriv Θ ξ ≠ 0) ∧
    ((∀ ξ ∈ Set.Ioo a b, r ξ ≠ 0 → deriv Θ ξ ≠ 0) → ∀ ξ ∈ Set.Ioo a b, r ξ = 0) := by
  have horth : ∀ ξ ∈ Set.Ioo a b, ⟪Θ ξ, deriv Θ ξ⟫ = 0 := fun ξ hξ ↦ by
    have hextr : IsLocalExtr (fun s ↦ ‖Θ s‖) ξ := IsMinFilter.isExtrFilter
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hξ) fun η hη ↦ by
        dsimp only; rw [hΘ_norm η hη, hΘ_norm ξ hξ])
    simpa [fderiv_apply_one_eq_deriv] using hextr.inner_fderiv_eq_zero (1 : ℝ)
  have hsplit : ∀ ξ ∈ Set.Ioo a b,
      (deriv (fun η ↦ φ (Θ η)) ξ * r ξ + (φ (Θ ξ) - ξ) * deriv r ξ = 0) ∧
      (((φ (Θ ξ) - ξ) * r ξ) • deriv Θ ξ = 0) := fun ξ hξ ↦ by
    have heq := hth ξ hξ; have hin := congrArg (fun v ↦ ⟪Θ ξ, v⟫) heq
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hΘ_norm ξ hξ, one_pow,
      mul_one, real_inner_smul_right, horth ξ hξ, mul_zero, add_zero, inner_zero_right] at hin
    rw [hin, zero_smul, zero_add] at heq; exact ⟨hin, heq⟩
  have h1 : (∀ ξ ∈ Set.Ioo a b, deriv Θ ξ = 0) →
      ∀ ξ₁ ∈ Set.Ioo a b, ∀ ξ₂ ∈ Set.Ioo a b, r ξ₁ • Θ ξ₁ = r ξ₂ • Θ ξ₂ := by
    intro hΘ0 ξ₁ hξ₁ ξ₂ hξ₂
    have hΘ_c : ∀ η₁ ∈ Set.Ioo a b, ∀ η₂ ∈ Set.Ioo a b, Θ η₁ = Θ η₂ := fun _ h1 _ h2 ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun x hx ↦ (hΘ_diff x hx).differentiableWithinAt) hΘ0 h1 h2
    let c₀ := φ (Θ ξ₁)
    have hsub_c : ∀ c d : ℝ, Set.Ioo c d ⊆ Set.Ioo a b → c₀ ∉ Set.Ioo c d →
        ∀ x ∈ Set.Ioo c d, ∀ y ∈ Set.Ioo c d, r x = r y := fun c d hsub hc0 x hx y hy ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun t ht ↦ (hr_diff t (hsub ht)).differentiableWithinAt) (fun t ht ↦ by
          have hhd := (hsplit t (hsub ht)).1
          have hev : (fun ζ ↦ φ (Θ ζ)) =ᶠ[𝓝 t] fun _ ↦ c₀ := Filter.eventually_of_mem
            (isOpen_Ioo.mem_nhds (hsub ht)) fun ζ hζ ↦ congrArg φ (hΘ_c ζ hζ ξ₁ hξ₁)
          rw [hev.deriv_eq, deriv_const, zero_mul, zero_add, mul_eq_zero,
            congrArg φ (hΘ_c t (hsub ht) ξ₁ hξ₁)] at hhd
          exact hhd.resolve_left (sub_ne_zero.mpr (Ne.symm fun h ↦
            hc0 (by dsimp only [c₀]; rw [← h]; exact ht)))) hx hy
    have hr_c : r ξ₁ = r ξ₂ := by
      by_cases hc₀ : c₀ ∈ Set.Ioo a b
      · have hside : ∀ p ∈ Set.Ioo a b, r p = r c₀ := fun p hp ↦ by
          rcases lt_trichotomy p c₀ with hlt | rfl | hgt
          · exact tendsto_nhds_unique (tendsto_const_nhds.congr' (Filter.eventually_of_mem
              (Ioo_mem_nhdsLT hlt) fun q hq ↦ hsub_c a c₀ (Set.Ioo_subset_Ioo_right hc₀.2.le)
                (fun h ↦ lt_irrefl _ h.2) p ⟨hp.1, hlt⟩ q ⟨hp.1.trans hq.1, hq.2⟩))
              ((hr_diff c₀ hc₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          · rfl
          · exact tendsto_nhds_unique (tendsto_const_nhds.congr' (Filter.eventually_of_mem
              (Ioo_mem_nhdsGT hgt) fun q hq ↦ hsub_c c₀ b (Set.Ioo_subset_Ioo_left hc₀.1.le)
                (fun h ↦ lt_irrefl _ h.1) p ⟨hgt, hp.2⟩ q ⟨hq.1, hq.2.trans hp.2⟩))
              ((hr_diff c₀ hc₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        exact (hside ξ₁ hξ₁).trans (hside ξ₂ hξ₂).symm
      · exact hsub_c a b Set.Subset.rfl hc₀ ξ₁ hξ₁ ξ₂ hξ₂
    rw [hr_c, hΘ_c ξ₁ hξ₁ ξ₂ hξ₂]
  have h2 : ∀ c d : ℝ, c < d → Set.Ioo c d ⊆ Set.Ioo a b →
      ¬ ∀ ξ ∈ Set.Ioo c d, r ξ ≠ 0 ∧ deriv Θ ξ ≠ 0 := fun c d hcd hsub hbad ↦ by
    set ξ₀ := (c + d) / 2
    have hmid : ξ₀ ∈ Set.Ioo c d := ⟨by dsimp [ξ₀]; linarith, by dsimp [ξ₀]; linarith⟩
    have hφ_eq : ∀ η ∈ Set.Ioo c d, φ (Θ η) = η := fun η hη ↦ sub_eq_zero.mp
      ((mul_eq_zero.mp (((smul_eq_zero.mp (hsplit η (hsub hη)).2)).resolve_right
        (hbad η hη).2)).resolve_right (hbad η hη).1)
    have hev_id : (fun η ↦ φ (Θ η)) =ᶠ[𝓝 ξ₀] id :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hmid) hφ_eq
    have hd1 : deriv (fun η ↦ φ (Θ η)) ξ₀ = 1 := by rw [hev_id.deriv_eq, deriv_id]
    have h1eq := (hsplit ξ₀ (hsub hmid)).1
    rw [hφ_eq ξ₀ hmid, sub_self, zero_mul, add_zero, hd1, one_mul] at h1eq
    exact (hbad ξ₀ hmid).1 h1eq
  refine ⟨h1, h2, fun hne ξ hξ ↦ by_contra fun hr0 ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (isOpen_Ioo.mem_nhds hξ) ((hr_diff ξ hξ).continuousAt.eventually_ne hr0))
  have hmem : ∀ η ∈ Set.Ioo (ξ - δ) (ξ + δ), η ∈ Set.Ioo a b ∧ r η ≠ 0 := fun η hη ↦
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hη.1], by linarith [hη.2]⟩)
  exact h2 (ξ - δ) (ξ + δ) (by linarith) (fun η hη ↦ (hmem η hη).1)
    fun η hη ↦ ⟨(hmem η hη).2, hne η (hmem η hη).1 (hmem η hη).2⟩

/-- Piecewise cavitation Riemann solution for $\phi_- < \phi_+$. -/
def cavitationSol {n : ℕ} (uMinus uPlus : EuclideanSpace ℝ (Fin n)) (φMinus φPlus : ℝ)
    (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin n) :=
  if p.2 < φMinus * p.1 then uMinus else if p.2 ≤ φPlus * p.1 then 0 else uPlus
theorem cavitationSol_def {n : ℕ} (uMinus uPlus : EuclideanSpace ℝ (Fin n)) (φMinus φPlus : ℝ) :
    cavitationSol uMinus uPlus φMinus φPlus =
      fun p ↦ if p.2 < φMinus * p.1 then uMinus else if p.2 ≤ φPlus * p.1 then 0 else uPlus := rfl
@[simp, grind =] theorem cavitationSol_apply {n : ℕ} (uMinus uPlus : EuclideanSpace ℝ (Fin n))
    (φMinus φPlus : ℝ) (p : ℝ × ℝ) :
    cavitationSol uMinus uPlus φMinus φPlus p =
      if p.2 < φMinus * p.1 then uMinus else if p.2 ≤ φPlus * p.1 then 0 else uPlus := rfl

/-- Properties of `cavitationSol` for $t > 0$ when $\phi_- \le \phi_+$. -/
theorem cavitationSol_properties {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    {uMinus uPlus : EuclideanSpace ℝ (Fin n)}
    (hord : angularFlux φ uMinus ≤ angularFlux φ uPlus) :
    let φMinus := angularFlux φ uMinus; let φPlus := angularFlux φ uPlus
    let u := cavitationSol uMinus uPlus φMinus φPlus
    (∀ t x : ℝ, φMinus * t < x → x ≤ φPlus * t → u (t, x) = 0) ∧
      IsClassicalKKSol (angularFlux φ) u {p : ℝ × ℝ | 0 < p.1 ∧ p.2 < φMinus * p.1} ∧
      IsClassicalKKSol (angularFlux φ) u
        {p : ℝ × ℝ | 0 < p.1 ∧ φMinus * p.1 < p.2 ∧ p.2 < φPlus * p.1} ∧
      IsClassicalKKSol (angularFlux φ) u {p : ℝ × ℝ | 0 < p.1 ∧ φPlus * p.1 < p.2} ∧
      SatisfiesRankineHugoniot (kkFlux (angularFlux φ)) φMinus uMinus 0 ∧
      SatisfiesRankineHugoniot (kkFlux (angularFlux φ)) φPlus 0 uPlus := by
  intro φMinus φPlus u
  have hwedge : ∀ t x : ℝ, φMinus * t < x → x ≤ φPlus * t → u (t, x) = 0 := fun t x h1 h2 ↦ by
    dsimp only [u]; rw [cavitationSol_apply]; split_ifs <;> first | rfl | linarith
  have hsol_const : ∀ (S : Set (ℝ × ℝ)) (c : EuclideanSpace ℝ (Fin n)), IsOpen S →
      (∀ p ∈ S, u p = c) → IsClassicalKKSol (angularFlux φ) u S := fun S c hS huc t x htx ↦ by
    have hevt : (fun s ↦ u (s, x)) =ᶠ[𝓝 t] fun _ ↦ c := Filter.eventually_of_mem
      ((continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds (hS.mem_nhds htx))
      fun s hs ↦ huc (s, x) hs
    have hevx : (fun y ↦ angularFlux φ (u (t, y)) • u (t, y)) =ᶠ[𝓝 x]
        fun _ ↦ angularFlux φ c • c := Filter.eventually_of_mem
      ((continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds (hS.mem_nhds htx))
      fun y hy ↦ by dsimp only; rw [huc (t, y) hy]
    refine ⟨(differentiableAt_const c).congr_of_eventuallyEq hevt,
      (differentiableAt_const (angularFlux φ c • c)).congr_of_eventuallyEq hevx, ?_⟩
    rw [hevt.deriv_eq, hevx.deriv_eq, deriv_const', deriv_const', add_zero]
  have ho_t := isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ ↦ (0 : ℝ)) continuous_fst
  have ho_lt : ∀ c : ℝ, IsOpen {p : ℝ × ℝ | p.2 < c * p.1} :=
    fun c ↦ isOpen_lt continuous_snd ((continuous_const (y := c)).mul continuous_fst)
  have ho_gt : ∀ c : ℝ, IsOpen {p : ℝ × ℝ | c * p.1 < p.2} :=
    fun c ↦ isOpen_lt ((continuous_const (y := c)).mul continuous_fst) continuous_snd
  refine ⟨hwedge, hsol_const _ uMinus (ho_t.inter (ho_lt φMinus)) fun p hp ↦ by
      dsimp only [u]; rw [cavitationSol_apply]; split_ifs <;> first | rfl | linarith [hp.2],
    hsol_const _ 0 (ho_t.inter ((ho_gt φMinus).inter (ho_lt φPlus))) fun p hp ↦
      hwedge p.1 p.2 hp.2.1 hp.2.2.le,
    hsol_const _ uPlus (ho_t.inter (ho_gt φPlus)) fun p hp ↦ by
      have hle : φMinus * p.1 ≤ φPlus * p.1 := mul_le_mul_of_nonneg_right hord hp.1.le
      dsimp only [u]; rw [cavitationSol_apply]; split_ifs <;> first | rfl | linarith [hp.2],
    by simp [satisfiesRankineHugoniot_iff, kkFlux_def, φMinus],
    by simp [satisfiesRankineHugoniot_iff, kkFlux_def, φPlus]⟩

/-- Inner-product angular level set
$U_{q_0} = \{u \neq 0 : \langle a, \|u\|^{-1} u\rangle = q_0\}$. -/
def innerLevelSet {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (q₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {u | u ≠ 0 ∧ ⟪a, ‖u‖⁻¹ • u⟫ = q₀}
theorem innerLevelSet_def {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (q₀ : ℝ) :
    innerLevelSet a q₀ = {u | u ≠ 0 ∧ ⟪a, ‖u‖⁻¹ • u⟫ = q₀} := rfl
@[simp, grind =] theorem mem_innerLevelSet_iff {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (q₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ innerLevelSet a q₀ ↔ u ≠ 0 ∧ ⟪a, ‖u‖⁻¹ • u⟫ = q₀ := Iff.rfl

theorem mem_thetaLevelSet_comp_inner_iff {n : ℕ} {ψ : ℝ → ℝ} (hψ : StrictMono ψ)
    (a : EuclideanSpace ℝ (Fin n)) (q₀ : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ thetaLevelSet (fun Θ ↦ ψ ⟪a, Θ⟫) (ψ q₀) ↔ u ∈ innerLevelSet a q₀ := by
  simp only [mem_thetaLevelSet_iff, mem_innerLevelSet_iff, hψ.injective.eq_iff]

/-- Geometrical optics witness (`n = 2`, `a = !₂[1, 0]`, `φ(Θ) = Θ 0`). -/
theorem geometricOptics_cavitation_witness :
    let a : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun Θ ↦ ⟪a, Θ⟫
    let uMinus : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let uPlus : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, √3 / 2]
    uMinus ∈ innerLevelSet a 0 ∧ uPlus ∈ innerLevelSet a (1 / 2) ∧
      angularFlux φ uMinus = 0 ∧ angularFlux φ uPlus = 1 / 2 ∧
      (∀ t x : ℝ, 0 < t → 0 < x → x ≤ (1 / 2) * t →
        cavitationSol uMinus uPlus 0 (1 / 2) (t, x) = 0) := by
  intro a φ uMinus uPlus
  have hnuM : ‖uMinus‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [uMinus]
  have hnuP : ‖uPlus‖ = 1 := (sq_eq_one_iff.mp (by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [uPlus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num)).resolve_right
    (by linarith [norm_nonneg uPlus])
  have hiM : ⟪a, ‖uMinus‖⁻¹ • uMinus⟫ = 0 := by
    rw [hnuM, inv_one, one_smul, PiLp.inner_apply, Fin.sum_univ_two]; simp [a, uMinus]
  have hiP : ⟪a, ‖uPlus‖⁻¹ • uPlus⟫ = 1 / 2 := by
    rw [hnuP, inv_one, one_smul, PiLp.inner_apply, Fin.sum_univ_two]; simp [a, uPlus]
  refine ⟨⟨norm_ne_zero_iff.mp (by linarith), hiM⟩,
    ⟨norm_ne_zero_iff.mp (by linarith), hiP⟩, hiM, hiP, fun t x _ h1 h2 ↦ ?_⟩
  rw [cavitationSol_apply]; split_ifs <;> first | rfl | linarith

theorem no_shock_of_angular_gt {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {rMinus rPlus : ℝ} {ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    (hrM : 0 < rMinus) (hrP : 0 < rPlus) (hΘM : ‖ΘMinus‖ = 1) (hΘP : ‖ΘPlus‖ = 1)
    (hnotAnti : ΘPlus ≠ -ΘMinus) (hgt : φ ΘPlus < φ ΘMinus) :
    ¬ ∃ s : ℝ, SatisfiesRankineHugoniot (kkFlux (angularFlux φ)) s
      (rPlus • ΘPlus) (rMinus • ΘMinus) := by
  rintro ⟨s, hRH⟩
  rcases angular_rankineHugoniot_classification hrM hrP hΘM hΘP hRH with
    ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨h, _⟩
  exacts [hgt.ne h, hgt.ne rfl, hnotAnti h]

end AngularFluxCase

end Papers.arxiv_2607_28860
