module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolf-Juergen Beyn, Michail E. Kavousanakis,
   Yannis G. Kevrekidis, "The Right Space for Dynamics: Numerics with Diffeomorphism
   Equivariance", arXiv:2607.06536 (v1), https://arxiv.org/abs/2607.06536. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2607_06536.Defs
public import TauCeti.Geometry.Manifold.Instances.AddCircle

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Flowing Closed Curves, Lax–Wendroff Discretization, and Oscillator Examples

Sections 4 and 5 of Beyn, Kavousanakis, and Kevrekidis (`arXiv:2607.06536v1`) formalized under
standard Lean axioms: quasi-periodic lifts on $S^1 = \mathbb{R}/\mathbb{Z}$, characteristics for
the Freezing PDE, Lax–Wendroff/IMEX schemes and cyclic tridiagonal energy matrices, and the
Andronov–Hopf and Hamiltonian cubic oscillator test systems.

## Main declarations
* `quasiPeriodicCircleMap`, `quasiPeriodicCircleDiffeomorph`,
  `hasMFDerivAt_quasiPeriodicCircleMap_time`, `IsCharacteristicSystem`,
  `hasDerivAt_along_characteristic`, `characteristic_relation_unique_on_Ioo`,
  `characteristic_relation_unique_on_Ioo_of_contDiff`,
  `characteristic_relation_unique_on_Ioo_of_lipschitzWith`,
  `characteristicSystem_joint_nonvacuity`,
  `isReducedFreezingSolution_of_characteristics`.
* `centralDiff1`, `centralDiff2`, `centralDiff3`, `forwardTimeDiff`, `taylorOrder2Step`,
  `laxWendroffStepLiteral`, `laxWendroffStep`, `laxWendroffStepLiteral_ne_taylorOrder2Step`,
  `laxWendroffStep_zero_mu`, `second_time_deriv_freezing_1d`, `imexDriftTerm`, `imexSlopeTerm`,
  `laxWendroff_imex_decomp`, `existsUnique_imex_ortho_timeDiff`, `reconHalfStepPlus`,
  `reconHalfStepMinus`, `reconLaxWendroffStep`, `reconLaxWendroffStep_quasiPeriodic`,
  `semiDiscreteEnergyOp`, `semiDiscreteEnergyMatrix`, `semiDiscreteEnergyMatrix_mulVec`,
  `semiDiscreteEnergyMatrix_eq_zero_of_off_tridiagonal`.
* `hopfNormalForm`, `hasDerivAt_norm_sq_of_hopfNormalForm`, `hopfUnitCircleOrbit`,
  `hopfUnitCircleOrbit_properties`, `norm_sq_eq_of_hopfNormalForm_one`,
  `tendsto_norm_hopfNormalForm_one`, `cubicOscillator`, `cubicPotential`, `cubicEnergyPrinted`,
  `cubicEnergy`, `exists_cubicOscillator_not_conserving_printed_energy`,
  `hasDerivAt_cubicEnergy_eq_zero`, `cubicEnergy_eq_initial`,
  `orthoPhase_unique_and_stationary_freezing_of_collinear`.

## Source correspondence
* Section 4 (Eqs. (4.1)–(4.4) and unnumbered reconstruction scheme,
  `diffeoequivariance_new.tex:981-1161`) & Section 5.2 (`diffeoequivariance_new.tex:1332-1344`):
  circle lifts, characteristics, Lax–Wendroff/IMEX, and cyclic tridiagonal matrix.
* Section 5.1 & 5.3 (Eqs. (5.5)–(5.6) and unnumbered energy display,
  `diffeoequivariance_new.tex:1199-1228,1493-1540`): Andronov–Hopf normal form and cubic
  oscillator examples.

## Formalization Notes
1. Section 4.2, Eq. (4.4) (`diffeoequivariance_new.tex:1070-1079`) omits $\mu_i^n$ on
   $\partial_{\Delta x} v_i^n$ in the $\Delta t$ bracket
   (`laxWendroffStepLiteral_ne_taylorOrder2Step`); `laxWendroffStep` restores it
   (`laxWendroffStep_zero_mu`, `second_time_deriv_freezing_1d`).
2. Section 5.3 (`diffeoequivariance_new.tex:1503-1505`) swaps $u_1, u_2$ in
   $\frac{1}{2} u_1^2 + V(u_2)$ (`exists_cubicOscillator_not_conserving_printed_energy`);
   `cubicEnergy` restores conservation (`hasDerivAt_cubicEnergy_eq_zero`, `cubicEnergy_eq_initial`).
-/

public section
namespace Papers.arxiv_2607_06536
open Bundle Filter Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

/-! ### Quasi-periodic lifts on the unit circle -/

section QuasiPeriodicCircle
private lemma quasiPeriodic_add_int {G : ℝ → ℝ} (hG : ∀ x, G (x + 1) = G x + 1) (x : ℝ) :
    ∀ k : ℤ, G (x + k) = G x + k := fun k ↦ by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => push_cast at ih ⊢; rw [← add_assoc, hG, ih, add_assoc]
  | pred n ih =>
    push_cast at ih ⊢; have h1 := hG (x + (-(n : ℝ) - 1))
    rw [show x + (-(n : ℝ) - 1) + 1 = x + -(n : ℝ) by ring] at h1; linarith

/-- Congruent reals modulo $1$ have congruent images under $G(x + 1) = G(x) + 1$. -/
theorem quasiPeriodic_coe_eq_of_coe_eq {G : ℝ → ℝ} (hG : ∀ x, G (x + 1) = G x + 1) {x y : ℝ}
    (hxy : (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ))) :
    (G x : AddCircle (1 : ℝ)) = (G y : AddCircle (1 : ℝ)) := by
  have hsub : ((y - x : ℝ) : AddCircle (1 : ℝ)) = 0 := by rw [AddCircle.coe_sub, hxy, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hsub; obtain ⟨k, hk⟩ := hsub
  have hk0 : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]; exact ⟨k, by simp⟩
  rw [show y = x + (k : ℝ) by linarith [show (k : ℝ) * 1 = y - x by simpa using hk],
    quasiPeriodic_add_int hG x k, AddCircle.coe_add, hk0, add_zero]

/-- Circle map on `AddCircle (1 : ℝ)` descended from a lift satisfying $G(x + 1) = G(x) + 1$. -/
def quasiPeriodicCircleMap (G : ℝ → ℝ) (hG : ∀ x, G (x + 1) = G x + 1) :
    AddCircle (1 : ℝ) → AddCircle (1 : ℝ) :=
  Quotient.lift (fun x : ℝ ↦ (G x : AddCircle (1 : ℝ))) fun _ _ h ↦
    quasiPeriodic_coe_eq_of_coe_eq hG (Quotient.sound h)
theorem quasiPeriodicCircleMap_def (G : ℝ → ℝ) (hG : ∀ x, G (x + 1) = G x + 1) :
    quasiPeriodicCircleMap G hG = Quotient.lift (fun x : ℝ ↦ (G x : AddCircle (1 : ℝ)))
      fun _ _ h ↦ quasiPeriodic_coe_eq_of_coe_eq hG (Quotient.sound h) := by rfl
@[simp, grind =] theorem quasiPeriodicCircleMap_coe (G : ℝ → ℝ) (hG : ∀ x, G (x + 1) = G x + 1)
    (x : ℝ) : quasiPeriodicCircleMap G hG (x : AddCircle (1 : ℝ)) = G x := by rfl

section CircleDiffeomorph
variable {n : ℕ∞ω} (G G_inv : ℝ → ℝ) (hG : ∀ x, G (x + 1) = G x + 1)
  (hG_inv : ∀ x, G_inv (x + 1) = G_inv x + 1) (hGs : ContDiff ℝ n G)
  (hG_invs : ContDiff ℝ n G_inv) (hleft : ∀ x, G_inv (G x) = x) (hright : ∀ x, G (G_inv x) = x)
/-- Mutually inverse $C^n$ quasi-periodic lifts descend to a $C^n$ diffeomorphism of $S^1$. -/
noncomputable def quasiPeriodicCircleDiffeomorph :
    AddCircle (1 : ℝ) ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle (1 : ℝ) where
  toFun := quasiPeriodicCircleMap G hG
  invFun := quasiPeriodicCircleMap G_inv hG_inv
  left_inv x := by obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x; simp [hleft]
  right_inv x := by obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x; simp [hright]
  contMDiff_toFun := AddCircle.contMDiff_of_comp_coe_eq rfl hGs
  contMDiff_invFun := AddCircle.contMDiff_of_comp_coe_eq rfl hG_invs
theorem quasiPeriodicCircleDiffeomorph_def :
    ⇑(quasiPeriodicCircleDiffeomorph G G_inv hG hG_inv hGs hG_invs hleft hright) =
      quasiPeriodicCircleMap G hG := by rfl
@[simp, grind =] theorem quasiPeriodicCircleDiffeomorph_apply (x : AddCircle (1 : ℝ)) :
    quasiPeriodicCircleDiffeomorph G G_inv hG hG_inv hGs hG_invs hleft hright x =
      quasiPeriodicCircleMap G hG x := by rfl
@[simp, grind =] theorem quasiPeriodicCircleDiffeomorph_symm_apply (x : AddCircle (1 : ℝ)) :
    (quasiPeriodicCircleDiffeomorph G G_inv hG hG_inv hGs hG_invs hleft hright).symm x =
      quasiPeriodicCircleMap G_inv hG_inv x := by rfl
end CircleDiffeomorph

/-- Lifts solving $\partial_t G(t, r) = \partial_r G(t, r)\,\mu([r])$ descend to solutions of the
circle reconstruction velocity law on `AddCircle (1 : ℝ)`. -/
theorem hasMFDerivAt_quasiPeriodicCircleMap_time {G : ℝ → ℝ → ℝ}
    (hG : ∀ t x, G t (x + 1) = G t x + 1) {μ : (x : AddCircle (1 : ℝ)) → TangentSpace 𝓘(ℝ) x}
    {t r : ℝ} (hGt : HasDerivAt (fun s ↦ G s r)
      (deriv (G t) r * tangentSpaceCastModel 𝓘(ℝ) (r : AddCircle (1 : ℝ)) (μ r)) t)
    (hGr : DifferentiableAt ℝ (G t) r) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ) (fun s ↦ quasiPeriodicCircleMap (G s) (hG s) r) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv 𝓘(ℝ) 𝓘(ℝ) (quasiPeriodicCircleMap (G t) (hG t))
        (r : AddCircle (1 : ℝ)) (μ r))) := by
  let x₀ : AddCircle (1 : ℝ) := r; let gx := quasiPeriodicCircleMap (G t) (hG t) x₀
  have hmf_x : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (quasiPeriodicCircleMap (G t) (hG t)) x₀
      ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv (G t) r)) :=
    AddCircle.hasMFDerivAt_of_comp_coe_eq rfl hGr.hasDerivAt.hasFDerivAt
  have heq : mfderiv 𝓘(ℝ) 𝓘(ℝ) (quasiPeriodicCircleMap (G t) (hG t)) x₀ (μ x₀) =
      (tangentSpaceCastModel 𝓘(ℝ) gx).symm
        (deriv (G t) r * tangentSpaceCastModel 𝓘(ℝ) x₀ (μ x₀)) := by
    rw [hmf_x.mfderiv]; apply (tangentSpaceCastModel 𝓘(ℝ) gx).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]; exact mul_comm _ _
  rw [heq]; exact ((AddCircle.hasMFDerivAt_coe (1 : ℝ) (G t r)).comp t
    hGt.hasFDerivAt.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.id_comp _)
end QuasiPeriodicCircle

/-! ### Method of characteristics for the Freezing PDE -/

section MethodOfCharacteristics
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
section CharDef
variable (f : V → V) (μ : ℝ → (x : M) → TangentSpace I x) (x₀ : M) (u₀ : M → V)
  (ξ : ℝ → M) (h : ℝ → V) (S : Set ℝ)
/-- Characteristic ODE system $\xi'(t) = -\mu(t, \xi(t))$, $\xi(0) = x_0$, and
$h'(t) = f(h(t))$, $h(0) = u_0(x_0)$ associated with the Freezing PDE. -/
def IsCharacteristicSystem : Prop := ξ 0 = x₀ ∧ h 0 = u₀ x₀ ∧
  ∀ t ∈ S, HasMFDerivAt 𝓘(ℝ, ℝ) I ξ t ((1 : ℝ →L[ℝ] ℝ).smulRight (-μ t (ξ t))) ∧
    HasDerivAt h (f (h t)) t
theorem isCharacteristicSystem_def : IsCharacteristicSystem I f μ x₀ u₀ ξ h S =
    (ξ 0 = x₀ ∧ h 0 = u₀ x₀ ∧ ∀ t ∈ S,
      HasMFDerivAt 𝓘(ℝ, ℝ) I ξ t ((1 : ℝ →L[ℝ] ℝ).smulRight (-μ t (ξ t))) ∧
        HasDerivAt h (f (h t)) t) := by rfl
end CharDef
@[grind =] theorem isCharacteristicSystem_iff {f : V → V}
    {μ : ℝ → (x : M) → TangentSpace I x} {x₀ : M} {u₀ : M → V} {ξ : ℝ → M} {h : ℝ → V}
    {S : Set ℝ} : IsCharacteristicSystem I f μ x₀ u₀ ξ h S ↔ ξ 0 = x₀ ∧ h 0 = u₀ x₀ ∧
      ∀ t ∈ S, HasMFDerivAt 𝓘(ℝ, ℝ) I ξ t ((1 : ℝ →L[ℝ] ℝ).smulRight (-μ t (ξ t))) ∧
        HasDerivAt h (f (h t)) t := by rfl

private lemma hasDerivAt_comp_spacetime {I : ModelWithCorners ℝ E H} {w : ℝ → M → V} {S : Set ℝ}
    (hS : IsOpen S)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) 1 (fun p : ℝ × M ↦ w p.1 p.2) (S ×ˢ Set.univ))
    {γ : ℝ → M} {t : ℝ} (ht : t ∈ S) {vel : TangentSpace I (γ t)}
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight vel)) {wt : V}
    (hwt : HasDerivAt (fun s ↦ w s (γ t)) wt t) :
    HasDerivAt (fun s ↦ w s (γ s)) (wt + mvfderiv I (w t) (γ t) vel) t := by
  have hw_at : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) (fun p : ℝ × M ↦ w p.1 p.2) (t, γ t) :=
    (hw.contMDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)).mdifferentiableAt
      one_ne_zero
  have hpair : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun s ↦ (s, γ s)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (((1 : ℝ), vel) : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, γ t))) := by
    refine ((hasMFDerivAt_id t).prodMk hγ).congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
    let c : ℝ := NormedSpace.fromTangentSpace t r
    change (c, c • vel) = c • ((1 : ℝ), vel); exact Prod.ext (by simp) rfl
  have hraw := TauCeti.Manifold.hasDerivAt_comp_curve hw_at hpair
  change HasDerivAt (fun s ↦ w s (γ s)) _ t at hraw
  rw [hw_at.mvfderiv_prod_eq_add_apply (v := ((1 : ℝ), vel)), mvfderiv_eq_fderiv] at hraw
  change HasDerivAt (fun s ↦ w s (γ s)) (fderiv ℝ (fun s ↦ w s (γ t)) t (1 : ℝ) + _) t at hraw
  rwa [fderiv_apply_one_eq_deriv, hwt.deriv] at hraw

section CharTheorems
variable {f : V → V} {v : ℝ → M → V} {μ : ℝ → (x : M) → TangentSpace I x} {u₀ : M → V}
/-- **Forward characteristic theorem**: along $\xi'(t) = -\mu(t, \xi(t))$ from $x_0$, any jointly
$C^1$ reduced Freezing solution satisfies $\frac{d}{dt} v(t, \xi(t)) = f(v(t, \xi(t)))$. -/
theorem hasDerivAt_along_characteristic {S : Set ℝ} (hS : IsOpen S)
    (hv_sol : IsReducedFreezingSolution I (nemytskiiOperator f) v μ u₀ S)
    (hv_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) 1
      (fun p : ℝ × M ↦ v p.1 p.2) (S ×ˢ Set.univ)) {x₀ : M} {ξ : ℝ → M} (hξ0 : ξ 0 = x₀)
    (hξ : ∀ t ∈ S, HasMFDerivAt 𝓘(ℝ, ℝ) I ξ t ((1 : ℝ →L[ℝ] ℝ).smulRight (-μ t (ξ t)))) :
    v 0 (ξ 0) = u₀ x₀ ∧ ∀ t ∈ S, HasDerivAt (fun s ↦ v s (ξ s)) (f (v t (ξ t))) t := by
  rw [isReducedFreezingSolution_iff] at hv_sol; refine ⟨by rw [hv_sol.1, hξ0], fun t ht ↦ ?_⟩
  have h := hasDerivAt_comp_spacetime hS hv_smooth ht (hξ t ht) (hv_sol.2 t ht (ξ t)).1
  rwa [nemytskiiOperator_apply, map_neg, add_neg_cancel_right] at h

/-- **Characteristic identity (locally Lipschitz)**: for locally Lipschitz $f$, any jointly $C^1$
reduced Freezing solution satisfies $v(t, \xi(t)) = h(t)$ along every characteristic solution on
$(a, b) \ni 0$. -/
theorem characteristic_relation_unique_on_Ioo
    (hf : ∀ x : V, ∃ K : NNReal, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U) {a b : ℝ}
    (h0 : (0 : ℝ) ∈ Ioo a b)
    (hv_sol : IsReducedFreezingSolution I (nemytskiiOperator f) v μ u₀ (Ioo a b))
    (hv_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) 1
      (fun p : ℝ × M ↦ v p.1 p.2) (Ioo a b ×ˢ Set.univ)) {x₀ : M} {ξ : ℝ → M} {h : ℝ → V}
    (hchar : IsCharacteristicSystem I f μ x₀ u₀ ξ h (Ioo a b)) :
    ∀ t ∈ Ioo a b, v t (ξ t) = h t := by
  rw [isCharacteristicSystem_iff] at hchar; obtain ⟨hξ0, hh0, hchar_t⟩ := hchar
  obtain ⟨hv0, hv_t⟩ := hasDerivAt_along_characteristic I isOpen_Ioo hv_sol hv_smooth hξ0
    (fun t ht ↦ (hchar_t t ht).1)
  let u₁ : ℝ → V := fun s ↦ v s (ξ s)
  have hu₁_cont : ContinuousOn u₁ (Ioo a b) :=
    fun s hs ↦ (hv_t s hs).continuousAt.continuousWithinAt
  have hh_cont : ContinuousOn h (Ioo a b) :=
    fun s hs ↦ (hchar_t s hs).2.continuousAt.continuousWithinAt
  let S : Set (Ioo a b) := {s | u₁ s.1 = h s.1}
  have hS_closed : IsClosed S := isClosed_eq
    (continuousOn_iff_continuous_domRestrict.mp hu₁_cont)
    (continuousOn_iff_continuous_domRestrict.mp hh_cont)
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]; rintro ⟨t₀, ht₀⟩ (ht₀_eq : u₁ t₀ = h t₀)
    obtain ⟨K, U, hU, hLip⟩ := hf (u₁ t₀)
    have hu₁_U : ∀ᶠ s in 𝓝 t₀, u₁ s ∈ U :=
      (hv_t t₀ ht₀).continuousAt.preimage_mem_nhds hU
    have hh_U : ∀ᶠ s in 𝓝 t₀, h s ∈ U :=
      (hchar_t t₀ ht₀).2.continuousAt.preimage_mem_nhds (ht₀_eq ▸ hU)
    have hIoo_mem : ∀ᶠ s in 𝓝 t₀, s ∈ Ioo a b := isOpen_Ioo.mem_nhds ht₀
    have hev : u₁ =ᶠ[𝓝 t₀] h := ODE_solution_unique_of_eventually (v := fun _ ↦ f)
      (s := fun _ ↦ U) (Filter.Eventually.of_forall fun _ ↦ hLip)
      ((hIoo_mem.and hu₁_U).mono fun s ⟨hs, hsU⟩ ↦ ⟨hv_t s hs, hsU⟩)
      ((hIoo_mem.and hh_U).mono fun s ⟨hs, hsU⟩ ↦ ⟨(hchar_t s hs).2, hsU⟩) ht₀_eq
    obtain ⟨W, hW_mem, hW_eq⟩ := Filter.eventuallyEq_iff_exists_mem.mp hev
    exact Filter.mem_of_superset
      ((continuous_subtype_val.continuousAt (x := (⟨t₀, ht₀⟩ : Ioo a b))).preimage_mem_nhds hW_mem)
      fun s hs ↦ hW_eq hs
  have : PreconnectedSpace (Ioo a b) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨0, h0⟩, hv0.trans hh0.symm⟩
  intro t ht; exact (Set.eq_univ_iff_forall.mp hS_univ) ⟨t, ht⟩

/-- **Characteristic identity ($C^1$ / $C^\infty$)**: for $C^1$ vector fields $f$, any jointly
$C^1$ reduced Freezing solution satisfies $v(t, \xi(t)) = h(t)$ along every characteristic solution
on $(a, b) \ni 0$. -/
theorem characteristic_relation_unique_on_Ioo_of_contDiff (hf : ContDiff ℝ 1 f) {a b : ℝ}
    (h0 : (0 : ℝ) ∈ Ioo a b)
    (hv_sol : IsReducedFreezingSolution I (nemytskiiOperator f) v μ u₀ (Ioo a b))
    (hv_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) 1
      (fun p : ℝ × M ↦ v p.1 p.2) (Ioo a b ×ˢ Set.univ)) {x₀ : M} {ξ : ℝ → M} {h : ℝ → V}
    (hchar : IsCharacteristicSystem I f μ x₀ u₀ ξ h (Ioo a b)) :
    ∀ t ∈ Ioo a b, v t (ξ t) = h t :=
  characteristic_relation_unique_on_Ioo I (fun x ↦ by
    have hder : ∀ᶠ y in 𝓝[Set.univ] x, HasFDerivWithinAt f (fderiv ℝ f y) Set.univ y :=
      Filter.Eventually.of_forall fun y ↦
        (hf.differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt
    have hcont : ContinuousWithinAt (fderiv ℝ f) Set.univ x :=
      (hf.continuous_fderiv one_ne_zero).continuousAt.continuousWithinAt
    obtain ⟨K, U, hU, hLip⟩ :=
      convex_univ.exists_nhdsWithin_lipschitzOnWith_of_hasFDerivWithinAt hder hcont
    exact ⟨K, U, by simpa only [nhdsWithin_univ] using hU, hLip⟩) h0 hv_sol hv_smooth hchar

/-- **Characteristic identity (globally Lipschitz)**: for globally Lipschitz $f$, any jointly
$C^1$ reduced Freezing solution satisfies $v(t, \xi(t)) = h(t)$ along every characteristic solution
on $(a, b) \ni 0$. -/
theorem characteristic_relation_unique_on_Ioo_of_lipschitzWith {K : NNReal} (hf : LipschitzWith K f)
    {a b : ℝ} (h0 : (0 : ℝ) ∈ Ioo a b)
    (hv_sol : IsReducedFreezingSolution I (nemytskiiOperator f) v μ u₀ (Ioo a b))
    (hv_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) 1
      (fun p : ℝ × M ↦ v p.1 p.2) (Ioo a b ×ˢ Set.univ)) {x₀ : M} {ξ : ℝ → M} {h : ℝ → V}
    (hchar : IsCharacteristicSystem I f μ x₀ u₀ ξ h (Ioo a b)) :
    ∀ t ∈ Ioo a b, v t (ξ t) = h t :=
  characteristic_relation_unique_on_Ioo I
    (fun _ ↦ ⟨K, Set.univ, Filter.univ_mem, hf.lipschitzOnWith⟩) h0 hv_sol hv_smooth hchar

/-- Unconditional non-degenerate joint-hypothesis witness for `IsCharacteristicSystem`,
`IsReducedFreezingSolution`, and `characteristic_relation_unique_on_Ioo_of_contDiff` on
`(-1, 1)` with $f = \mathrm{id}$, $\mu \equiv 1$, and $u_0 = \mathrm{id}$. -/
theorem characteristicSystem_joint_nonvacuity (x₀ : ℝ) :
    let f : ℝ → ℝ := id
    let μ : ℝ → (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x := fun _ _ ↦ 1
    let u₀ : ℝ → ℝ := id
    let v : ℝ → ℝ → ℝ := fun t x ↦ Real.exp t * (x + t)
    let ξ : ℝ → ℝ := fun t ↦ x₀ - t
    let h : ℝ → ℝ := fun t ↦ Real.exp t * x₀
    ContDiff ℝ 1 f ∧
      IsReducedFreezingSolution 𝓘(ℝ, ℝ) (nemytskiiOperator f) v μ u₀ (Ioo (-1) 1) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 1
        (fun p : ℝ × ℝ ↦ v p.1 p.2) (Ioo (-1) 1 ×ˢ Set.univ) ∧
      IsCharacteristicSystem 𝓘(ℝ, ℝ) f μ x₀ u₀ ξ h (Ioo (-1) 1) ∧
      (∀ t ∈ Ioo (-1) 1, v t (ξ t) = h t) := by
  intro f μ u₀ v ξ h
  have hred : IsReducedFreezingSolution 𝓘(ℝ, ℝ) (nemytskiiOperator f) v μ u₀ (Ioo (-1) 1) := by
    rw [isReducedFreezingSolution_iff]
    refine ⟨by ext x; simp [v, u₀], fun t _ x ↦ ⟨?_, ?_⟩⟩
    · have hd : HasDerivAt (fun s : ℝ ↦ Real.exp s * (x + s))
          (Real.exp t * (x + t) + Real.exp t * 1) t :=
        (Real.hasDerivAt_exp t).mul ((hasDerivAt_id t).const_add x)
      have hmv : mvfderiv 𝓘(ℝ, ℝ) (v t) x (μ t x) = Real.exp t := by
        have hvx : HasDerivAt (v t) (Real.exp t * 1) x :=
          ((hasDerivAt_id x).add_const t).const_mul (Real.exp t)
        rw [mvfderiv_eq_fderiv, hvx.hasFDerivAt.fderiv]
        change (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp t * 1)) (1 : ℝ) =
          Real.exp t
        simp
      rw [nemytskiiOperator_apply, hmv]
      simpa [f, v] using hd
    · have hdiff : DifferentiableAt ℝ (fun y : ℝ ↦ Real.exp t * (y + t)) x :=
        (differentiableAt_id.add (differentiableAt_const t)).const_mul (Real.exp t)
      exact hdiff.mdifferentiableAt
  have hvs : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × ℝ ↦ v p.1 p.2) (Ioo (-1) 1 ×ˢ Set.univ) :=
    ((Real.contDiff_exp.contMDiff.comp contMDiff_fst).mul
      (contMDiff_snd.add contMDiff_fst)).contMDiffOn
  have hchar : IsCharacteristicSystem 𝓘(ℝ, ℝ) f μ x₀ u₀ ξ h (Ioo (-1) 1) := by
    rw [isCharacteristicSystem_iff]
    refine ⟨by simp [ξ], by simp [h, u₀], fun t _ ↦ ⟨?_, ?_⟩⟩
    · have hξf : HasFDerivAt ξ ((1 : ℝ →L[ℝ] ℝ).smulRight (-μ t (ξ t))) t :=
        ((hasFDerivAt_const x₀ t).sub (hasFDerivAt_id t)).congr_fderiv (by
          ext
          rw [sub_apply, zero_apply, zero_sub, ContinuousLinearMap.id_apply]
          change -1 = ((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • (-1 : ℝ)
          simp)
      exact hξf.hasMFDerivAt
    · simpa [f, h] using (Real.hasDerivAt_exp t).mul_const x₀
  exact ⟨contDiff_id, hred, hvs, hchar,
    characteristic_relation_unique_on_Ioo_of_contDiff 𝓘(ℝ, ℝ) contDiff_id (by norm_num)
      hred hvs hchar⟩
end CharTheorems

/-- **Converse characteristic reconstruction**: composing a jointly $C^1$ family $h(t, x_0)$ of
$\dot{u} = f(u)$ with a reconstruction flow $g(t)$ yields a reduced Freezing solution. -/
theorem isReducedFreezingSolution_of_characteristics {n : ℕ∞ω} (hn : n ≠ 0) {f : V → V}
    {h : ℝ → M → V} {u₀ : M → V} {S : Set ℝ} (hS : IsOpen S) (hh0 : ∀ x₀, h 0 x₀ = u₀ x₀)
    (hh_ode : ∀ t ∈ S, ∀ x₀ : M, HasDerivAt (fun s ↦ h s x₀) (f (h t x₀)) t)
    (hh_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) 1
      (fun p : ℝ × M ↦ h p.1 p.2) (S ×ˢ Set.univ))
    {g : ℝ → M ≃ₘ^n⟮I, I⟯ M} {μ : ℝ → (x : M) → TangentSpace I x} (hg0 : g 0 = 1)
    (hg_ode : ∀ t ∈ S, ∀ x : M, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ g s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv I I (g t) x (μ t x)))) :
    (∀ (t : ℝ) (x₀ : M), (fun s x ↦ h s (g s x)) t ((g t).symm x₀) = h t x₀) ∧
      IsReducedFreezingSolution I (nemytskiiOperator f) (fun t x ↦ h t (g t x)) μ u₀ S := by
  refine ⟨fun t x₀ ↦ by simp only [(g t).apply_symm_apply], ?_⟩
  rw [isReducedFreezingSolution_iff]
  refine ⟨funext fun x ↦ by simp only [hg0, Diffeomorph.one_apply, hh0], fun t ht x ↦ ⟨?_, ?_⟩⟩
  · have hraw := hasDerivAt_comp_spacetime hS hh_smooth ht (hg_ode t ht x) (hh_ode t ht (g t x))
    have hdx : mvfderiv I (h t) (g t x) (mfderiv I I (g t) x (μ t x)) =
        mvfderiv I (fun y ↦ h t (g t y)) x (μ t x) := by
      rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
      change mfderiv I 𝓘(ℝ, V) (h t) (g t x) (mfderiv I I (g t) x (μ t x)) =
        mfderiv I 𝓘(ℝ, V) ((h t) ∘ (g t)) x (μ t x)
      rw [(g t).mfderiv_comp_diffeomorph hn (h t) x, ContinuousLinearMap.comp_apply]
    rw [nemytskiiOperator_apply]; rwa [hdx] at hraw
  · have hS_open : IsOpen (S ×ˢ (Set.univ : Set M)) := hS.prod isOpen_univ
    have hh_prod : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V)
        (fun p : ℝ × M ↦ h p.1 p.2) (t, g t x) :=
      (hh_smooth.contMDiffAt (hS_open.mem_nhds ⟨ht, mem_univ _⟩)).mdifferentiableAt one_ne_zero
    exact (hh_prod.comp (g t x) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)).comp x
      ((g t).mdifferentiable hn x)
end MethodOfCharacteristics
/-! ### Lax–Wendroff discretization, IMEX coupling, and cyclic tridiagonal system -/
section LaxWendroffDiscretization
section FiniteDiffDefs
variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (dx dt : ℝ) (u v : ZMod N → V)
/-- First-order central spatial difference quotient on `ZMod N`. -/
noncomputable def centralDiff1 (i : ZMod N) : V := (2 * dx)⁻¹ • (u (i + 1) - u (i - 1))
theorem centralDiff1_def : centralDiff1 dx u = fun i ↦ (2 * dx)⁻¹ • (u (i + 1) - u (i - 1)) := by
  rfl
@[simp, grind =] theorem centralDiff1_apply (i : ZMod N) :
    centralDiff1 dx u i = (2 * dx)⁻¹ • (u (i + 1) - u (i - 1)) := by rfl
/-- Second-order central spatial difference quotient on `ZMod N`. -/
noncomputable def centralDiff2 (i : ZMod N) : V :=
  (dx ^ 2)⁻¹ • (u (i + 1) - (2 : ℝ) • u i + u (i - 1))
theorem centralDiff2_def :
    centralDiff2 dx u = fun i ↦ (dx ^ 2)⁻¹ • (u (i + 1) - (2 : ℝ) • u i + u (i - 1)) := by rfl
@[simp, grind =] theorem centralDiff2_apply (i : ZMod N) :
    centralDiff2 dx u i = (dx ^ 2)⁻¹ • (u (i + 1) - (2 : ℝ) • u i + u (i - 1)) := by rfl
/-- Third-order central spatial difference quotient on `ZMod N`. -/
noncomputable def centralDiff3 (i : ZMod N) : V := centralDiff1 dx (centralDiff2 dx u) i
theorem centralDiff3_def : centralDiff3 dx u = fun i ↦ centralDiff1 dx (centralDiff2 dx u) i := by
  rfl
@[simp, grind =] theorem centralDiff3_apply (i : ZMod N) :
    centralDiff3 dx u i = centralDiff1 dx (centralDiff2 dx u) i := by rfl
/-- Slope vector $b_i^n = \frac{\Delta t}{2} \partial_{\Delta x} v_i^n$ in the IMEX step. -/
noncomputable def imexSlopeTerm (i : ZMod N) : V := (dt / 2) • centralDiff1 dx v i
theorem imexSlopeTerm_def : imexSlopeTerm dx dt v = fun i ↦ (dt / 2) • centralDiff1 dx v i := by
  rfl
@[simp, grind =] theorem imexSlopeTerm_apply (i : ZMod N) :
    imexSlopeTerm dx dt v i = (dt / 2) • centralDiff1 dx v i := by rfl
end FiniteDiffDefs

/-- Forward time difference quotient $\partial_{\Delta t} \mu_i^n$ on `ZMod N`. -/
noncomputable def forwardTimeDiff {N : ℕ} (dt : ℝ) (μ μ' : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  dt⁻¹ * (μ' i - μ i)
theorem forwardTimeDiff_def {N : ℕ} (dt : ℝ) (μ μ' : ZMod N → ℝ) :
    forwardTimeDiff dt μ μ' = fun i ↦ dt⁻¹ * (μ' i - μ i) := by rfl
@[simp, grind =] theorem forwardTimeDiff_apply {N : ℕ} (dt : ℝ) (μ μ' : ZMod N → ℝ) (i : ZMod N) :
    forwardTimeDiff dt μ μ' i = dt⁻¹ * (μ' i - μ i) := by rfl

section NormedStepDefs
variable {N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (f : V → V) (Df : V → V →L[ℝ] V) (dx dt : ℝ) (v : ZMod N → V) (μ μ' : ZMod N → ℝ)
/-- Second-order explicit Taylor step for the uncoupled ODE $\dot{u} = f(u)$. -/
noncomputable def taylorOrder2Step (i : ZMod N) : V :=
  v i + dt • f (v i) + (dt ^ 2 / 2) • Df (v i) (f (v i))
theorem taylorOrder2Step_def : taylorOrder2Step f Df dt v =
    fun i ↦ v i + dt • f (v i) + (dt ^ 2 / 2) • Df (v i) (f (v i)) := by rfl
@[simp, grind =] theorem taylorOrder2Step_apply (i : ZMod N) : taylorOrder2Step f Df dt v i =
    v i + dt • f (v i) + (dt ^ 2 / 2) • Df (v i) (f (v i)) := by rfl
/-- Literal printed Lax–Wendroff step omitting $\mu_i^n$ in the $\Delta t$ bracket. -/
noncomputable def laxWendroffStepLiteral (i : ZMod N) : V :=
  v i + dt • (centralDiff1 dx v i + f (v i)) +
    (dt ^ 2 / 2) • Df (v i) (f (v i) + (2 * μ i) • centralDiff1 dx v i) + (dt ^ 2 / 2) •
      ((μ i ^ 2) • centralDiff2 dx v i + (centralDiff1 dx μ i * μ i) • centralDiff1 dx v i +
        forwardTimeDiff dt μ μ' i • centralDiff1 dx v i)
theorem laxWendroffStepLiteral_def : laxWendroffStepLiteral f Df dx dt v μ μ' = fun i ↦
    v i + dt • (centralDiff1 dx v i + f (v i)) +
      (dt ^ 2 / 2) • Df (v i) (f (v i) + (2 * μ i) • centralDiff1 dx v i) + (dt ^ 2 / 2) •
        ((μ i ^ 2) • centralDiff2 dx v i + (centralDiff1 dx μ i * μ i) • centralDiff1 dx v i +
          forwardTimeDiff dt μ μ' i • centralDiff1 dx v i) := by rfl
@[simp, grind =] theorem laxWendroffStepLiteral_apply (i : ZMod N) :
    laxWendroffStepLiteral f Df dx dt v μ μ' i = v i + dt • (centralDiff1 dx v i + f (v i)) +
      (dt ^ 2 / 2) • Df (v i) (f (v i) + (2 * μ i) • centralDiff1 dx v i) + (dt ^ 2 / 2) •
        ((μ i ^ 2) • centralDiff2 dx v i + (centralDiff1 dx μ i * μ i) • centralDiff1 dx v i +
          forwardTimeDiff dt μ μ' i • centralDiff1 dx v i) := by rfl
/-- Repaired Lax–Wendroff step restoring $\mu_i^n$ on $\partial_{\Delta x} v_i^n$. -/
noncomputable def laxWendroffStep (i : ZMod N) : V :=
  v i + dt • (μ i • centralDiff1 dx v i + f (v i)) +
    (dt ^ 2 / 2) • Df (v i) (f (v i) + (2 * μ i) • centralDiff1 dx v i) + (dt ^ 2 / 2) •
      ((μ i ^ 2) • centralDiff2 dx v i + (centralDiff1 dx μ i * μ i) • centralDiff1 dx v i +
        forwardTimeDiff dt μ μ' i • centralDiff1 dx v i)
theorem laxWendroffStep_def : laxWendroffStep f Df dx dt v μ μ' = fun i ↦
    v i + dt • (μ i • centralDiff1 dx v i + f (v i)) +
      (dt ^ 2 / 2) • Df (v i) (f (v i) + (2 * μ i) • centralDiff1 dx v i) + (dt ^ 2 / 2) •
        ((μ i ^ 2) • centralDiff2 dx v i + (centralDiff1 dx μ i * μ i) • centralDiff1 dx v i +
          forwardTimeDiff dt μ μ' i • centralDiff1 dx v i) := by rfl
@[simp, grind =] theorem laxWendroffStep_apply (i : ZMod N) :
    laxWendroffStep f Df dx dt v μ μ' i = v i + dt • (μ i • centralDiff1 dx v i + f (v i)) +
      (dt ^ 2 / 2) • Df (v i) (f (v i) + (2 * μ i) • centralDiff1 dx v i) + (dt ^ 2 / 2) •
        ((μ i ^ 2) • centralDiff2 dx v i + (centralDiff1 dx μ i * μ i) • centralDiff1 dx v i +
          forwardTimeDiff dt μ μ' i • centralDiff1 dx v i) := by rfl
/-- Explicit drift vector $a_i^n$ in the IMEX decomposition of `laxWendroffStep`. -/
noncomputable def imexDriftTerm (i : ZMod N) : V :=
  μ i • centralDiff1 dx v i + f (v i) +
    (dt / 2) • Df (v i) (f (v i) + (2 * μ i) • centralDiff1 dx v i) +
    (dt / 2) • (μ i ^ 2 • centralDiff2 dx v i + (centralDiff1 dx μ i * μ i) • centralDiff1 dx v i)
theorem imexDriftTerm_def : imexDriftTerm f Df dx dt v μ = fun i ↦
    μ i • centralDiff1 dx v i + f (v i) +
      (dt / 2) • Df (v i) (f (v i) + (2 * μ i) • centralDiff1 dx v i) + (dt / 2) •
        (μ i ^ 2 • centralDiff2 dx v i + (centralDiff1 dx μ i * μ i) • centralDiff1 dx v i) := by
  rfl
@[simp, grind =] theorem imexDriftTerm_apply (i : ZMod N) : imexDriftTerm f Df dx dt v μ i =
    μ i • centralDiff1 dx v i + f (v i) +
      (dt / 2) • Df (v i) (f (v i) + (2 * μ i) • centralDiff1 dx v i) + (dt / 2) •
        (μ i ^ 2 • centralDiff2 dx v i + (centralDiff1 dx μ i * μ i) • centralDiff1 dx v i) := by
  rfl
private lemma laxWendroffStepLiteral_zero_mu (i : ZMod N) :
    laxWendroffStepLiteral f Df dx dt v 0 0 i =
      taylorOrder2Step f Df dt v i + dt • centralDiff1 dx v i := by
  simp only [laxWendroffStepLiteral_apply, taylorOrder2Step_apply, forwardTimeDiff_apply,
    Pi.zero_apply, sub_zero, mul_zero, zero_smul, smul_zero, add_zero, sq]; rw [smul_add]; abel
/-- When $\mu^n = \mu^{n+1} = 0$, `laxWendroffStep` collapses to `taylorOrder2Step`. -/
theorem laxWendroffStep_zero_mu (i : ZMod N) :
    laxWendroffStep f Df dx dt v 0 0 i = taylorOrder2Step f Df dt v i := by
  simp only [laxWendroffStep_apply, taylorOrder2Step_apply, forwardTimeDiff_apply, Pi.zero_apply,
    sub_zero, mul_zero, zero_smul, smul_zero, zero_add, add_zero, sq]
end NormedStepDefs

/-- Affine-linear IMEX decomposition of the discrete time difference of `laxWendroffStep`. -/
theorem laxWendroff_imex_decomp {N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → V) (Df : V → V →L[ℝ] V) (dx : ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    (v : ZMod N → V) (μ μ' : ZMod N → ℝ) (i : ZMod N) :
    dt⁻¹ • (laxWendroffStep f Df dx dt v μ μ' i - v i) =
      imexDriftTerm f Df dx dt v μ i + forwardTimeDiff dt μ μ' i • imexSlopeTerm dx dt v i := by
  rw [laxWendroffStep_apply, show ∀ a b c d : V, a + b + c + d - a = b + c + d by intros; abel,
    imexDriftTerm_apply, imexSlopeTerm_apply]
  simp only [smul_add, smul_smul, ← mul_assoc, inv_mul_cancel₀ hdt, one_mul, one_smul,
    show dt⁻¹ * (dt ^ 2 / 2) = dt / 2 by field_simp]
  rw [mul_comm (dt / 2) (forwardTimeDiff dt μ μ' i)]; abel

/-- 4-node discrete unit-circle counterexample witnessing that `laxWendroffStepLiteral` fails to
collapse to `taylorOrder2Step` when $\mu \equiv 0$, for every $f$ and $Df$. -/
theorem laxWendroffStepLiteral_ne_taylorOrder2Step
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (Df : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    let v : ZMod 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      !₂[Real.cos (2 * Real.pi * (i.val : ℝ) / 4), Real.sin (2 * Real.pi * (i.val : ℝ) / 4)]
    laxWendroffStepLiteral f Df (1 / 4) (1 / 10) v 0 0 0 ≠
      taylorOrder2Step f Df (1 / 10) v 0 := by
  intro v heq
  have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)
    (add_eq_left.mp (laxWendroffStepLiteral_zero_mu f Df (1 / 4) (1 / 10) v 0 ▸ heq))
  simp only [v, centralDiff1_apply, zero_add, zero_sub, PiLp.smul_apply, PiLp.sub_apply,
    PiLp.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul] at hcoord
  rw [show (1 : ZMod 4).val = 1 by decide, show (-1 : ZMod 4).val = 3 by decide] at hcoord
  push_cast at hcoord; rw [show 2 * Real.pi * 1 / 4 = Real.pi / 2 by ring,
    show 2 * Real.pi * 3 / 4 = Real.pi + Real.pi / 2 by ring,
    Real.sin_pi_div_two, Real.sin_add_pi_div_two, Real.cos_pi] at hcoord; norm_num at hcoord

private lemma hasDerivAt_uncurry_fst {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : ℝ × ℝ → W} {t x : ℝ} (hg : DifferentiableAt ℝ g (t, x)) :
    HasDerivAt (fun s ↦ g (s, x)) (fderiv ℝ g (t, x) (1, 0)) t :=
  (hg.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk
    (hasDerivAt_const t x))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
private lemma hasDerivAt_uncurry_snd {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : ℝ × ℝ → W} {t x : ℝ} (hg : DifferentiableAt ℝ g (t, x)) :
    HasDerivAt (fun y ↦ g (t, y)) (fderiv ℝ g (t, x) (0, 1)) x :=
  (hg.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk
    (hasDerivAt_id x))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
private lemma hasDerivAt_fderiv_fst {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ℝ × ℝ → V} {t x : ℝ} (hg : DifferentiableAt ℝ (fderiv ℝ g) (t, x)) (e : ℝ × ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ g (s, x) e) (fderiv ℝ (fderiv ℝ g) (t, x) (1, 0) e) t :=
  ((ContinuousLinearMap.apply ℝ V e).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_uncurry_fst hg)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
private lemma hasDerivAt_fderiv_snd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ℝ × ℝ → V} {t x : ℝ} (hg : DifferentiableAt ℝ (fderiv ℝ g) (t, x)) (e : ℝ × ℝ) :
    HasDerivAt (fun y ↦ fderiv ℝ g (t, y) e) (fderiv ℝ (fderiv ℝ g) (t, x) (0, 1) e) x :=
  ((ContinuousLinearMap.apply ℝ V e).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_uncurry_snd hg)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
private lemma hasDerivAt_snd_and_mixed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : ℝ → ℝ → V} (hv : ContDiff ℝ 2 (Function.uncurry v)) (t x : ℝ) :
    HasDerivAt (deriv (v t)) (deriv (deriv (v t)) x) x ∧
      ∀ {w : V}, HasDerivAt (fun y ↦ deriv (fun s ↦ v s y) t) w x →
        HasDerivAt (fun s ↦ deriv (v s) x) w t := by
  let U := Function.uncurry v; have hU : Differentiable ℝ U := hv.differentiable two_ne_zero
  have hU_at := hv.contDiffAt (x := (t, x))
  have hU2 := (hU_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  refine ⟨((hasDerivAt_fderiv_snd hU2 (0, 1)).congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun y ↦ (hasDerivAt_uncurry_snd (hU (t, y))).deriv)).differentiableAt.hasDerivAt,
    fun hw ↦ ?_⟩
  have hdt_vx := (hasDerivAt_fderiv_fst hU2 (0, 1)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (hasDerivAt_uncurry_snd (hU (s, x))).deriv)
  have hdx_vt := (hasDerivAt_fderiv_snd hU2 (1, 0)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (hasDerivAt_uncurry_fst (hU (t, y))).deriv)
  rwa [(hU_at.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1), hdx_vt.unique hw] at hdt_vx
/-- **Second-order PDE consistency**: for smooth solutions of
$\partial_t v = f(v) + \mu \partial_x v$, $\partial_{tt} v(t, x)$ matches the $\Delta t^2 / 2$
coefficient in `laxWendroffStep`. -/
theorem second_time_deriv_freezing_1d {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → V} {v : ℝ → ℝ → V} {μ : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hv : ContDiff ℝ 2 (Function.uncurry v)) (hμ : ContDiff ℝ 1 (Function.uncurry μ))
    (hpde : ∀ t x, deriv (fun s ↦ v s x) t = f (v t x) + μ t x • deriv (v t) x) (t x : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ v r x) s) t =
      fderiv ℝ f (v t x) (f (v t x) + (2 * μ t x) • deriv (v t) x) +
        (μ t x ^ 2) • deriv (deriv (v t)) x + (deriv (μ t) x * μ t x) • deriv (v t) x +
        deriv (fun s ↦ μ s x) t • deriv (v t) x := by
  have hU := hv.differentiable two_ne_zero; have hf1 := hf.differentiable two_ne_zero
  have hμ1 := hμ.differentiable one_ne_zero
  obtain ⟨hv_xx, hswap⟩ := hasDerivAt_snd_and_mixed hv t x
  have hv_t : HasDerivAt (fun s ↦ v s x) (f (v t x) + μ t x • deriv (v t) x) t := by
    rw [← hpde t x]; exact (hasDerivAt_uncurry_fst (hU (t, x))).differentiableAt.hasDerivAt
  have hv_x : HasDerivAt (v t) (deriv (v t) x) x :=
    (hasDerivAt_uncurry_snd (hU (t, x))).differentiableAt.hasDerivAt
  have hμ_t : HasDerivAt (fun s ↦ μ s x) (deriv (fun s ↦ μ s x) t) t :=
    (hasDerivAt_uncurry_fst (hμ1 (t, x))).differentiableAt.hasDerivAt
  have hμ_x : HasDerivAt (μ t) (deriv (μ t) x) x :=
    (hasDerivAt_uncurry_snd (hμ1 (t, x))).differentiableAt.hasDerivAt
  have hmix := hswap ((((hf1 (v t x)).hasFDerivAt.comp_hasDerivAt x hv_x).add
    (hμ_x.smul hv_xx)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ hpde t y))
  have htotal := (((hf1 (v t x)).hasFDerivAt.comp_hasDerivAt t hv_t).add
    (hμ_t.smul hmix)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hpde s x)
  have hlin : fderiv ℝ f (v t x) (f (v t x) + (2 * μ t x) • deriv (v t) x) =
      fderiv ℝ f (v t x) (f (v t x) + μ t x • deriv (v t) x) +
        μ t x • fderiv ℝ f (v t x) (deriv (v t) x) := by
    rw [← map_smul, ← map_add]; congr 1; rw [add_assoc, ← add_smul]; ring_nf
  rw [htotal.deriv, hlin]; simp only [smul_add, smul_smul, sq, mul_comm (μ t x)]; abel
/-- Unique solvability of the IMEX orthogonal phase step when $\Delta t \neq 0$ and
$\partial_{\Delta x} v_i^n \neq 0$. -/
theorem existsUnique_imex_ortho_timeDiff {N : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (f : V → V) (Df : V → V →L[ℝ] V) (dx : ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    (v : ZMod N → V) (μ : ZMod N → ℝ) (i : ZMod N) (hvx : centralDiff1 dx v i ≠ 0) :
    ∃! dμ : ℝ, inner ℝ (centralDiff1 dx v i)
      (imexDriftTerm f Df dx dt v μ i + dμ • imexSlopeTerm dx dt v i) = 0 := by
  let w := centralDiff1 dx v i; let a := imexDriftTerm f Df dx dt v μ i
  have hdenom : (dt / 2) * ‖w‖ ^ 2 ≠ 0 :=
    mul_ne_zero (div_ne_zero hdt two_ne_zero) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hvx))
  have hlin dμ : inner ℝ w (a + dμ • imexSlopeTerm dx dt v i) =
      inner ℝ w a + dμ * ((dt / 2) * ‖w‖ ^ 2) := by
    simp only [imexSlopeTerm_apply, w, inner_add_right, smul_smul, inner_smul_right,
      real_inner_self_eq_norm_sq, mul_assoc]
  refine ⟨-inner ℝ w a / ((dt / 2) * ‖w‖ ^ 2), ?_, fun dμ hdμ ↦ ?_⟩
  · dsimp only; rw [hlin, div_mul_cancel₀ _ hdenom, add_neg_cancel]
  · dsimp only at hdμ; rw [hlin] at hdμ; exact eq_div_of_mul_eq hdenom (by linarith)
section ReconDefs
variable (dx dt : ℝ) (g μ μ' : ℤ → ℝ)
/-- Right half-step reconstruction value $g_{i + 1/2}^{n + 1/2}$ on the lifted integer grid. -/
noncomputable def reconHalfStepPlus (i : ℤ) : ℝ :=
  (g (i + 1) + g i) / 2 + dt * ((g (i + 1) - g i) / (2 * dx)) * μ i
theorem reconHalfStepPlus_def : reconHalfStepPlus dx dt g μ = fun i ↦
    (g (i + 1) + g i) / 2 + dt * ((g (i + 1) - g i) / (2 * dx)) * μ i := by rfl
@[simp, grind =] theorem reconHalfStepPlus_apply (i : ℤ) : reconHalfStepPlus dx dt g μ i =
    (g (i + 1) + g i) / 2 + dt * ((g (i + 1) - g i) / (2 * dx)) * μ i := by rfl
/-- Left half-step reconstruction value $g_{i - 1/2}^{n + 1/2}$ on the lifted integer grid. -/
noncomputable def reconHalfStepMinus (i : ℤ) : ℝ :=
  (g (i - 1) + g i) / 2 - dt * ((g (i - 1) - g i) / (2 * dx)) * μ i
theorem reconHalfStepMinus_def : reconHalfStepMinus dx dt g μ = fun i ↦
    (g (i - 1) + g i) / 2 - dt * ((g (i - 1) - g i) / (2 * dx)) * μ i := by rfl
@[simp, grind =] theorem reconHalfStepMinus_apply (i : ℤ) : reconHalfStepMinus dx dt g μ i =
    (g (i - 1) + g i) / 2 - dt * ((g (i - 1) - g i) / (2 * dx)) * μ i := by rfl
/-- Full Lax–Wendroff update $g_i^{n+1}$ for the lifted scalar reconstruction equation. -/
noncomputable def reconLaxWendroffStep (i : ℤ) : ℝ :=
  g i + (dt / dx) * (reconHalfStepPlus dx dt g μ i - reconHalfStepMinus dx dt g μ i) * μ' i
theorem reconLaxWendroffStep_def : reconLaxWendroffStep dx dt g μ μ' = fun i ↦ g i +
    (dt / dx) * (reconHalfStepPlus dx dt g μ i - reconHalfStepMinus dx dt g μ i) * μ' i := by rfl
@[simp, grind =] theorem reconLaxWendroffStep_apply (i : ℤ) :
    reconLaxWendroffStep dx dt g μ μ' i = g i + (dt / dx) *
      (reconHalfStepPlus dx dt g μ i - reconHalfStepMinus dx dt g μ i) * μ' i := by rfl
end ReconDefs
/-- `reconLaxWendroffStep` preserves $g_{i + N} = g_i + 1$ for $N$-periodic $\mu^n, \mu^{n+1}$. -/
theorem reconLaxWendroffStep_quasiPeriodic {N : ℤ} (dx dt : ℝ) {g μ μ' : ℤ → ℝ}
    (hg : ∀ i, g (i + N) = g i + 1) (hμ : ∀ i, μ (i + N) = μ i) (hμ' : ∀ i, μ' (i + N) = μ' i)
    (i : ℤ) :
    reconLaxWendroffStep dx dt g μ μ' (i + N) = reconLaxWendroffStep dx dt g μ μ' i + 1 := by
  simp only [reconLaxWendroffStep_apply, reconHalfStepPlus_apply, reconHalfStepMinus_apply]
  rw [show i + N + 1 = (i + 1) + N by ring, show i + N - 1 = (i - 1) + N by ring,
    hg (i + 1), hg (i - 1), hg i, hμ i, hμ' i]; ring
section SemiDiscreteEnergySystem
variable {N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (dx dt : ℝ) (v : ZMod N → V)
/-- Discrete periodic linear operator acting on $\mu^{n+1}$ in the semi-discrete energy phase. -/
noncomputable def semiDiscreteEnergyOp (μ : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  dt * ‖centralDiff1 dx v i‖ ^ 2 * centralDiff2 dx μ i +
    2 * dt * inner ℝ (centralDiff1 dx v i) (centralDiff2 dx v i) * centralDiff1 dx μ i +
    dt * inner ℝ (centralDiff1 dx v i) (centralDiff3 dx v i) * μ i
theorem semiDiscreteEnergyOp_def (μ : ZMod N → ℝ) : semiDiscreteEnergyOp dx dt v μ = fun i ↦
    dt * ‖centralDiff1 dx v i‖ ^ 2 * centralDiff2 dx μ i +
      2 * dt * inner ℝ (centralDiff1 dx v i) (centralDiff2 dx v i) * centralDiff1 dx μ i +
      dt * inner ℝ (centralDiff1 dx v i) (centralDiff3 dx v i) * μ i := by rfl
@[simp, grind =] theorem semiDiscreteEnergyOp_apply (μ : ZMod N → ℝ) (i : ZMod N) :
    semiDiscreteEnergyOp dx dt v μ i = dt * ‖centralDiff1 dx v i‖ ^ 2 * centralDiff2 dx μ i +
      2 * dt * inner ℝ (centralDiff1 dx v i) (centralDiff2 dx v i) * centralDiff1 dx μ i +
      dt * inner ℝ (centralDiff1 dx v i) (centralDiff3 dx v i) * μ i := by rfl
/-- Associated $N \times N$ periodic matrix representing `semiDiscreteEnergyOp`. -/
noncomputable def semiDiscreteEnergyMatrix : Matrix (ZMod N) (ZMod N) ℝ :=
  fun i j ↦ semiDiscreteEnergyOp dx dt v (Pi.single j 1) i
theorem semiDiscreteEnergyMatrix_def : semiDiscreteEnergyMatrix dx dt v =
    fun i j ↦ semiDiscreteEnergyOp dx dt v (Pi.single j 1) i := by rfl
@[simp, grind =] theorem semiDiscreteEnergyMatrix_apply (i j : ZMod N) :
    semiDiscreteEnergyMatrix dx dt v i j =
      semiDiscreteEnergyOp dx dt v (Pi.single j 1) i := by rfl
/-- Matrix-vector product with `semiDiscreteEnergyMatrix` reproduces `semiDiscreteEnergyOp`. -/
theorem semiDiscreteEnergyMatrix_mulVec [NeZero N] (μ : ZMod N → ℝ) :
    Matrix.mulVec (semiDiscreteEnergyMatrix dx dt v) μ = semiDiscreteEnergyOp dx dt v μ := by
  ext i; have hsum k : ∑ j : ZMod N, Pi.single (M := fun _ ↦ ℝ) j 1 k * μ j = μ k := by
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [Pi.single_eq_of_ne hjk.symm, zero_mul])
      (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same, one_mul]
  simp only [Matrix.mulVec, dotProduct, semiDiscreteEnergyMatrix_apply,
    semiDiscreteEnergyOp_apply, centralDiff1_apply (V := ℝ), centralDiff2_apply (V := ℝ),
    smul_eq_mul, add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hsum]
/-- **Cyclic tridiagonal sparsity**: `semiDiscreteEnergyMatrix` vanishes outside
$j \in \{i - 1, i, i + 1\}$. -/
theorem semiDiscreteEnergyMatrix_eq_zero_of_off_tridiagonal {i j : ZMod N}
    (hj : j ∉ ({i - 1, i, i + 1} : Finset (ZMod N))) :
    semiDiscreteEnergyMatrix dx dt v i j = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; obtain ⟨h1, h2, h3⟩ := hj
  simp only [semiDiscreteEnergyMatrix_apply, semiDiscreteEnergyOp_apply, centralDiff1_apply,
    centralDiff2_apply, smul_eq_mul, Pi.single_eq_of_ne (Ne.symm h3),
    Pi.single_eq_of_ne (Ne.symm h2), Pi.single_eq_of_ne (Ne.symm h1)]; ring
end SemiDiscreteEnergySystem
end LaxWendroffDiscretization
/-! ### Andronov–Hopf normal form and cubic oscillator examples -/
section OscillatorExamples
private noncomputable def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
private lemma hasDerivAt_coord (i : Fin 2) {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hu : HasDerivAt u v t) :
    HasDerivAt (fun s ↦ u s i) (v i) t :=
  ((coordCLM i).hasFDerivAt.comp_hasDerivAt t hu).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
private lemma euclidean_fin2_norm_sq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
/-- Planar Andronov–Hopf normal form vector field. -/
noncomputable def hopfNormalForm (lam : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[-u 1 + u 0 * (lam - (u 0 ^ 2 + u 1 ^ 2)), u 0 + u 1 * (lam - (u 0 ^ 2 + u 1 ^ 2))]
theorem hopfNormalForm_def (lam : ℝ) : hopfNormalForm lam = fun u ↦
    !₂[-u 1 + u 0 * (lam - (u 0 ^ 2 + u 1 ^ 2)),
      u 0 + u 1 * (lam - (u 0 ^ 2 + u 1 ^ 2))] := by rfl
@[simp, grind =] theorem hopfNormalForm_apply_zero (lam : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    hopfNormalForm lam u 0 = -u 1 + u 0 * (lam - (u 0 ^ 2 + u 1 ^ 2)) := by rfl
@[simp, grind =] theorem hopfNormalForm_apply_one (lam : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    hopfNormalForm lam u 1 = u 0 + u 1 * (lam - (u 0 ^ 2 + u 1 ^ 2)) := by rfl
/-- Squared-norm logistic ODE along trajectories of `hopfNormalForm lam`. -/
theorem hasDerivAt_norm_sq_of_hopfNormalForm {lam : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hu : HasDerivAt u (hopfNormalForm lam (u t)) t) :
    HasDerivAt (fun s ↦ ‖u s‖ ^ 2) (2 * ‖u t‖ ^ 2 * (lam - ‖u t‖ ^ 2)) t := by
  refine ((HasDerivAt.inner (𝕜 := ℝ) hu hu).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (real_inner_self_eq_norm_sq (u s)).symm)).congr_deriv ?_
  rw [real_inner_comm (hopfNormalForm lam (u t)), EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]; simp [euclidean_fin2_norm_sq]; ring
/-- Exact unit-circle periodic orbit $t \mapsto (\cos t, \sin t)$ of `hopfNormalForm 1`. -/
noncomputable def hopfUnitCircleOrbit (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos t, Real.sin t]
theorem hopfUnitCircleOrbit_def : hopfUnitCircleOrbit = fun t ↦ !₂[Real.cos t, Real.sin t] := by
  rfl
@[simp, grind =] theorem hopfUnitCircleOrbit_apply_zero (t : ℝ) :
    hopfUnitCircleOrbit t 0 = Real.cos t := by rfl
@[simp, grind =] theorem hopfUnitCircleOrbit_apply_one (t : ℝ) :
    hopfUnitCircleOrbit t 1 = Real.sin t := by rfl
/-- `hopfUnitCircleOrbit` has unit norm, period $2\pi$, and solves `hopfNormalForm 1`. -/
theorem hopfUnitCircleOrbit_properties :
    (∀ t, ‖hopfUnitCircleOrbit t‖ = 1) ∧ Function.Periodic hopfUnitCircleOrbit (2 * Real.pi) ∧
      ∀ t, HasDerivAt hopfUnitCircleOrbit (hopfNormalForm 1 (hopfUnitCircleOrbit t)) t := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hsq : ‖hopfUnitCircleOrbit t‖ ^ 2 = 1 := by simp [euclidean_fin2_norm_sq]
    nlinarith [norm_nonneg (hopfUnitCircleOrbit t)]
  · ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have hpi : HasDerivAt (fun s : ℝ ↦ (![Real.cos s, Real.sin s] : Fin 2 → ℝ))
        (hopfNormalForm 1 (hopfUnitCircleOrbit t)).ofLp t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      exacts [by simpa using Real.hasDerivAt_cos t, by simpa using Real.hasDerivAt_sin t]
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t hpi).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
private lemma logistic_lipschitzOnWith (R : NNReal) :
    LipschitzOnWith (2 + 4 * R) (fun y : ℝ ↦ 2 * y * (1 - y)) (Metric.closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx hy
  rw [Real.dist_eq, Real.dist_eq, show 2 * x * (1 - x) - 2 * y * (1 - y) =
    (2 - 2 * (x + y)) * (x - y) by ring, abs_mul]
  refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg _) <;>
    { push_cast; linarith [abs_le.mp hx, abs_le.mp hy] }
/-- Radial solution formula for forward trajectories of `hopfNormalForm 1` with $u(0) \neq 0$. -/
theorem norm_sq_eq_of_hopfNormalForm_one {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu0 : u 0 ≠ 0) (hu : ∀ t ≥ 0, HasDerivAt u (hopfNormalForm 1 (u t)) t) {t : ℝ} (ht : 0 ≤ t) :
    ‖u t‖ ^ 2 = ‖u 0‖ ^ 2 / (‖u 0‖ ^ 2 + (1 - ‖u 0‖ ^ 2) * Real.exp (-2 * t)) := by
  let y0 : ℝ := ‖u 0‖ ^ 2; have hy0_pos : 0 < y0 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  let D : ℝ → ℝ := fun s ↦ y0 + (1 - y0) * Real.exp (-2 * s)
  have hD_pos : ∀ s ≥ 0, 0 < D s := fun s hs ↦ by
    rw [show D s = y0 * (1 - Real.exp (-2 * s)) + Real.exp (-2 * s) by simp only [D]; ring]
    nlinarith [Real.exp_pos (-2 * s), Real.exp_le_one_iff.mpr (by linarith : -2 * s ≤ 0)]
  let r : ℝ → ℝ := fun s ↦ y0 / D s; let y : ℝ → ℝ := fun s ↦ ‖u s‖ ^ 2
  have hr_deriv : ∀ s ≥ 0, HasDerivAt r (2 * r s * (1 - r s)) s := fun s hs ↦ by
    have hD_deriv : HasDerivAt D ((1 - y0) * (Real.exp (-2 * s) * (-2))) s := by
      simpa [D, mul_comm (-2 : ℝ)] using
        ((((hasDerivAt_id s).const_mul (-2)).exp).const_mul (1 - y0)).const_add y0
    refine ((hasDerivAt_const s y0).div hD_deriv (hD_pos s hs).ne').congr_deriv ?_
    have hDs_ne : D s ≠ 0 := (hD_pos s hs).ne'; simp only [r]
    rw [show (1 - y0) * (Real.exp (-2 * s) * (-2)) = -2 * (D s - y0) by simp only [D]; ring]
    field_simp; ring
  have hy_deriv : ∀ s ≥ 0, HasDerivAt y (2 * y s * (1 - y s)) s := fun s hs ↦
    hasDerivAt_norm_sq_of_hopfNormalForm (hu s hs)
  let I₀ := Icc 0 t
  have hy_cont : ContinuousOn y I₀ := fun s hs ↦ (hy_deriv s hs.1).continuousAt.continuousWithinAt
  have hr_cont : ContinuousOn r I₀ := fun s hs ↦ (hr_deriv s hs.1).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn (hy_cont.norm.add hr_cont.norm)).bddAbove
  let R : NNReal := ⟨max 0 C, le_max_left _ _⟩
  have hb {z s : ℝ} (hs : s ∈ Ico 0 t) (hz : ‖z‖ ≤ ‖y s‖ + ‖r s‖) : z ∈ Metric.closedBall 0 R :=
    Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le
      (hz.trans ((hC ⟨_, ⟨hs.1, hs.2.le⟩, rfl⟩).trans (le_max_right 0 C))))
  have hr0 : y 0 = r 0 := by simp [y, r, D, y0]
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ z ↦ 2 * z * (1 - z))
    (s := fun _ ↦ Metric.closedBall 0 R) (fun _ _ ↦ logistic_lipschitzOnWith R) hy_cont
    (fun s hs ↦ (hy_deriv s hs.1).hasDerivWithinAt)
    (fun s hs ↦ hb hs (le_add_of_nonneg_right (norm_nonneg _))) hr_cont
    (fun s hs ↦ (hr_deriv s hs.1).hasDerivWithinAt)
    (fun s hs ↦ hb hs (le_add_of_nonneg_left (norm_nonneg _))) hr0 (right_mem_Icc.mpr ht)
/-- **Global radial attraction**: trajectories of `hopfNormalForm 1` from $u(0) \neq 0$ satisfy
$\|u(t)\| \to 1$. -/
theorem tendsto_norm_hopfNormalForm_one {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu0 : u 0 ≠ 0) (hu : ∀ t ≥ 0, HasDerivAt u (hopfNormalForm 1 (u t)) t) :
    Tendsto (fun t ↦ ‖u t‖) atTop (𝓝 1) := by
  have hy0_ne : ‖u 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp
    (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  have hdenom : Tendsto (fun t : ℝ ↦ ‖u 0‖ ^ 2 + (1 - ‖u 0‖ ^ 2) * Real.exp (-2 * t))
      atTop (𝓝 (‖u 0‖ ^ 2)) := by simpa using tendsto_const_nhds.add (hexp.const_mul _)
  have hdiv := div_self hy0_ne ▸ (tendsto_const_nhds (x := ‖u 0‖ ^ 2)).div hdenom hy0_ne
  have hsqrt := (Real.continuous_sqrt.tendsto 1).comp (hdiv.congr'
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
      (norm_sq_eq_of_hopfNormalForm_one hu0 hu ht).symm))
  rw [Real.sqrt_one] at hsqrt; exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg (u t))
/-- Planar cubic oscillator vector field $(u_2, -4 u_1^3 + 2 u_1)$. -/
noncomputable def cubicOscillator (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[u 1, -4 * u 0 ^ 3 + 2 * u 0]
theorem cubicOscillator_def : cubicOscillator = fun u ↦ !₂[u 1, -4 * u 0 ^ 3 + 2 * u 0] := by rfl
@[simp, grind =] theorem cubicOscillator_apply_zero (u : EuclideanSpace ℝ (Fin 2)) :
    cubicOscillator u 0 = u 1 := by rfl
@[simp, grind =] theorem cubicOscillator_apply_one (u : EuclideanSpace ℝ (Fin 2)) :
    cubicOscillator u 1 = -4 * u 0 ^ 3 + 2 * u 0 := by rfl
/-- Double-well potential $V(s) = s^2(s^2 - 1)$ of the cubic oscillator. -/
def cubicPotential (s : ℝ) : ℝ := s ^ 2 * (s ^ 2 - 1)
theorem cubicPotential_def : cubicPotential = fun s ↦ s ^ 2 * (s ^ 2 - 1) := by rfl
@[simp, grind =] theorem cubicPotential_apply (s : ℝ) :
    cubicPotential s = s ^ 2 * (s ^ 2 - 1) := by rfl
/-- Printed energy formula $\frac{1}{2} u_1^2 + V(u_2)$ with swapped coordinates. -/
noncomputable def cubicEnergyPrinted (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * u 0 ^ 2 + cubicPotential (u 1)
theorem cubicEnergyPrinted_def :
    cubicEnergyPrinted = fun u ↦ (1 / 2) * u 0 ^ 2 + cubicPotential (u 1) := by rfl
@[simp, grind =] theorem cubicEnergyPrinted_apply (u : EuclideanSpace ℝ (Fin 2)) :
    cubicEnergyPrinted u = (1 / 2) * u 0 ^ 2 + cubicPotential (u 1) := by rfl
/-- Repaired Hamiltonian energy $E(u_1, u_2) = \frac{1}{2} u_2^2 + V(u_1)$. -/
noncomputable def cubicEnergy (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * u 1 ^ 2 + cubicPotential (u 0)
theorem cubicEnergy_def : cubicEnergy = fun u ↦ (1 / 2) * u 1 ^ 2 + cubicPotential (u 0) := by rfl
@[simp, grind =] theorem cubicEnergy_apply (u : EuclideanSpace ℝ (Fin 2)) :
    cubicEnergy u = (1 / 2) * u 1 ^ 2 + cubicPotential (u 0) := by rfl
/-- Smoothness ($C^\infty$) of `cubicOscillator`. -/
theorem contDiff_cubicOscillator : ContDiff ℝ ∞ cubicOscillator := by
  have hpi : ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin 2) ↦ (cubicOscillator u).ofLp) := by
    rw [contDiff_pi]; intro i; fin_cases i
    exacts [(coordCLM 1).contDiff, (contDiff_const.mul ((coordCLM 0).contDiff.pow 3)).add
      (contDiff_const.mul (coordCLM 0).contDiff)]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
private lemma hasDerivAt_cubicPotential {g : ℝ → ℝ} {t g' : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ cubicPotential (g s)) ((4 * g t ^ 3 - 2 * g t) * g') t := by
  rw [show (fun s ↦ cubicPotential (g s)) = fun s ↦ g s ^ 4 - g s ^ 2 by
    ext s; simp only [cubicPotential_apply]; ring]
  exact ((hg.pow 4).sub (hg.pow 2)).congr_deriv (by ring)
/-- Through $(1, 1)$, `cubicEnergyPrinted` has derivative $-3$ along `cubicOscillator`. -/
theorem hasDerivAt_cubicEnergyPrinted_at_ones {u : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hu : HasDerivAt u (cubicOscillator (u t)) t) (hpt : u t = !₂[1, 1]) :
    HasDerivAt (fun s ↦ cubicEnergyPrinted (u s)) (-3) t := by
  refine ((((hasDerivAt_coord 0 hu).pow 2).const_mul (1 / 2)).add
    (hasDerivAt_cubicPotential (hasDerivAt_coord 1 hu))).congr_deriv ?_
  rw [hpt]; norm_num [cubicOscillator_apply_zero, cubicOscillator_apply_one]
/-- Local ODE counterexample: `cubicEnergyPrinted` is not conserved along `cubicOscillator`. -/
theorem exists_cubicOscillator_not_conserving_printed_energy :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 2), u 0 = !₂[1, 1] ∧
      ∃ ε > 0, (∀ t ∈ Ioo (-ε) ε, HasDerivAt u (cubicOscillator (u t)) t) ∧
        HasDerivAt (fun s ↦ cubicEnergyPrinted (u s)) (-3) 0 ∧
        ∃ t ∈ Ioo (-ε) ε, cubicEnergyPrinted (u t) ≠ cubicEnergyPrinted (u 0) := by
  have hle : (1 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  obtain ⟨u, hu0, ε, hε, hu_ode⟩ := ((contDiff_cubicOscillator.of_le hle).contDiffAt
    (x := !₂[1, 1])).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub, zero_add] at hu_ode
  have h0_mem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hd0 := hasDerivAt_cubicEnergyPrinted_at_ones (hu_ode 0 h0_mem) hu0
  refine ⟨u, hu0, ε, hε, hu_ode, hd0, ?_⟩; by_contra hconst; push Not at hconst
  have hzero : HasDerivAt (fun s ↦ cubicEnergyPrinted (u s)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (cubicEnergyPrinted (u 0))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_mem) hconst)
  linarith [hd0.unique hzero]
/-- **Hamiltonian conservation**: `cubicEnergy` has zero derivative along `cubicOscillator`. -/
theorem hasDerivAt_cubicEnergy_eq_zero {u : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hu : HasDerivAt u (cubicOscillator (u t)) t) :
    HasDerivAt (fun s ↦ cubicEnergy (u s)) 0 t := by
  refine ((((hasDerivAt_coord 1 hu).pow 2).const_mul (1 / 2)).add
    (hasDerivAt_cubicPotential (hasDerivAt_coord 0 hu))).congr_deriv ?_
  simp only [cubicOscillator_apply_zero, cubicOscillator_apply_one, Nat.cast_ofNat]; ring
/-- Level-set invariance of `cubicEnergy` on any convex time domain $S$ containing $0$. -/
theorem cubicEnergy_eq_initial {u : ℝ → EuclideanSpace ℝ (Fin 2)} {S : Set ℝ}
    (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S)
    (hu : ∀ t ∈ S, HasDerivAt u (cubicOscillator (u t)) t) {t : ℝ} (ht : t ∈ S) :
    cubicEnergy (u t) = cubicEnergy (u 0) := by
  let Ecurve : ℝ → ℝ := fun s ↦ cubicEnergy (u s)
  have hd : ∀ s ∈ S, HasDerivAt Ecurve 0 s := fun s hs ↦ hasDerivAt_cubicEnergy_eq_zero (hu s hs)
  have hIcc : ∀ {a b : ℝ}, a < b → a ∈ S → b ∈ S → Ecurve b = Ecurve a := fun hab ha hb ↦ by
    have hsub : Icc _ _ ⊆ S := hS.ordConnected.out ha hb
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Ecurve hab
      (fun s hs ↦ (hd s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd s (hsub ⟨hs.1.le, hs.2.le⟩)).differentiableAt.differentiableWithinAt)
    rw [(hd c (hsub ⟨hc.1.le, hc.2.le⟩)).deriv, eq_comm, div_eq_zero_iff] at hslope
    linarith [hslope.resolve_right (sub_ne_zero.mpr hab.ne')]
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  exacts [(hIcc hlt ht h0).symm, rfl, hIcc hgt h0 ht]
/-- **Exact orthogonal-phase Freezing on invariant curves**: when $\partial_x u_0(x) \neq 0$ and
$f(u_0(x)) = -c(x)\,\partial_x u_0(x)$, $\mu = c$ uniquely solves `orthoPhaseFunc` and freezes
$v \equiv u_0$. -/
theorem orthoPhase_unique_and_stationary_freezing_of_collinear {d : ℕ}
    {u₀ : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c : AddCircle (1 : ℝ) → ℝ}
    (hcol : ∀ x, f (u₀ x) = -(c x) • mvfderiv 𝓘(ℝ) u₀ x ((tangentSpaceCastModel 𝓘(ℝ) x).symm 1))
    (hreg : ∀ x, mvfderiv 𝓘(ℝ) u₀ x ((tangentSpaceCastModel 𝓘(ℝ) x).symm 1) ≠ 0) :
    (∀ ν : (x : AddCircle (1 : ℝ)) → TangentSpace 𝓘(ℝ) x,
        (∀ (x : AddCircle (1 : ℝ)) (X : TangentSpace 𝓘(ℝ) x),
          orthoPhaseFunc 𝓘(ℝ) (nemytskiiOperator f) u₀ ν (TotalSpace.mk' ℝ x X) = 0) ↔
        ∀ x, ν x = (tangentSpaceCastModel 𝓘(ℝ) x).symm (c x)) ∧
      IsReducedFreezingSolution 𝓘(ℝ) (nemytskiiOperator f)
        (fun _ ↦ u₀) (fun _ x ↦ (tangentSpaceCastModel 𝓘(ℝ) x).symm (c x)) u₀ Set.univ := by
  have h1d (x : AddCircle (1 : ℝ)) (X : TangentSpace 𝓘(ℝ) x) :
      mvfderiv 𝓘(ℝ) u₀ x X = tangentSpaceCastModel 𝓘(ℝ) x X •
        mvfderiv 𝓘(ℝ) u₀ x ((tangentSpaceCastModel 𝓘(ℝ) x).symm 1) := by
    conv_lhs => rw [show X = tangentSpaceCastModel 𝓘(ℝ) x X •
      (tangentSpaceCastModel 𝓘(ℝ) x).symm 1 by simp [← map_smul, smul_eq_mul]]
    exact map_smul (mvfderiv 𝓘(ℝ) u₀ x) _ _
  refine ⟨fun ν ↦ ⟨fun hν x ↦ ?_, fun hν x X ↦ ?_⟩, ?_⟩
  · have hx := hν x ((tangentSpaceCastModel 𝓘(ℝ) x).symm 1)
    rw [orthoPhaseFunc_apply, nemytskiiOperator_apply, hcol x, h1d x (ν x), ← add_smul,
      inner_smul_left, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial] at hx
    have hsub := (mul_eq_zero.mp hx).resolve_right
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hreg x)))
    exact (tangentSpaceCastModel 𝓘(ℝ) x).injective (by simp; linarith)
  · rw [orthoPhaseFunc_apply, nemytskiiOperator_apply, hcol x, hν x,
      h1d x ((tangentSpaceCastModel 𝓘(ℝ) x).symm (c x)),
      ContinuousLinearEquiv.apply_symm_apply, neg_smul, neg_add_cancel, inner_zero_left]
  · rw [isReducedFreezingSolution_iff]; refine ⟨rfl, fun t _ x ↦ ⟨?_, ?_⟩⟩
    · rw [nemytskiiOperator_apply, hcol x, h1d x ((tangentSpaceCastModel 𝓘(ℝ) x).symm (c x)),
        ContinuousLinearEquiv.apply_symm_apply, neg_smul, neg_add_cancel]
      exact hasDerivAt_const t (u₀ x)
    · by_contra hnd
      have h0 : mvfderiv 𝓘(ℝ) u₀ x ((tangentSpaceCastModel 𝓘(ℝ) x).symm 1) = 0 := by
        rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_zero_of_not_mdifferentiableAt hnd]; rfl
      exact hreg x h0
end OscillatorExamples
end Papers.arxiv_2607_06536
