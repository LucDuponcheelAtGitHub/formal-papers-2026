module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Mason Pember, Wayne Rossman,
   "Special cases of the discretization principle via permutability", arXiv:2603.21870,
   https://arxiv.org/abs/2603.21870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21870.SurfaceClassesOmega
public import Papers.arxiv_2603_21870.Permutability

import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Papers.arxiv_2603_21870.SmoothIsothermic

/-!
# Non-Degenerate Intended-Domain Witnesses in `ℝ^{4,1}` and `ℝ^{4,2}`

Concrete, non-degenerate instances of the smooth structures and theorems of `arXiv:2603.21870`:
1. `sampleParabolaSurface`, `sampleParabola_specialIsothermic_zero`,
   `sampleParabola_cmc_witness`.
2. `omegaPlusSurface`, `omegaNegSurface`, `omegaSurface_witness` (`η̂ = η - dτ`), and
   non-constant `τ` witnesses `omegaNonConstTau_witness`, `omegaNonConstTau_dTau_ne_zero`,
   `omegaNonConstTau_plus_sign_false`.
3. Shared helper constructors and lemmas (`mem_mk_submodule`, `oneFormOnReal`, `zeroFormOfFn`,
   `wedgeCLM42`, `mkWedgeSurface42`, `mkOmegaPlusSurface`, `mkOmegaNegSurface`, `mkOmegaIsoWith`)
   used by the companion witness modules:
   - `Papers.arxiv_2603_21870.WitnessesPermutability`: Theorem 2.3 global
     `φ(x) = Real.exp x` witnesses (`expPermiso_witness`, `expLieDarboux_witness`).
   - `Papers.arxiv_2603_21870.WitnessesOmega`: `Ω`-subclass witnesses
     (`omegaGuichard_witness`, `circleOmegaRiemannian_witness`, `omegaSubclasses_nonvacuous`).
-/

public section
noncomputable section

namespace Papers.arxiv_2603_21870

open Module Projectivization TauCeti
open scoped ContDiff Manifold BigOperators

/-- Every nonzero vector lies in the submodule of its projective equivalence class. -/
theorem mem_mk_submodule {V : Type*} [AddCommGroup V] [Module ℝ V] (v : V) (hv : v ≠ 0) :
    v ∈ (Projectivization.mk ℝ v hv).submodule := by
  rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self v

/-- A representative of `[v]` is a nonzero scalar multiple of `v`. -/
theorem mk_rep_mem {V : Type*} [AddCommGroup V] [Module ℝ V] (v : V) (hv : v ≠ 0) :
    ∃ a : ℝ, a ≠ 0 ∧ (Projectivization.mk ℝ v hv).rep = a • v := by
  have hm : (Projectivization.mk ℝ v hv).rep ∈ ℝ ∙ v := by
    simpa [Projectivization.submodule_mk] using rep_mem_line (Projectivization.mk ℝ v hv)
  rcases Submodule.mem_span_singleton.mp hm with ⟨a, ha⟩
  exact ⟨a, fun h0 ↦ (Projectivization.mk ℝ v hv).rep_ne_zero (by simpa [h0] using ha.symm),
    ha.symm⟩

/-- Anticommutativity of canonical generators in `ExteriorAlgebra ℝ V`. -/
theorem iota_anticomm {V : Type*} [AddCommGroup V] [Module ℝ V] (x y : V) :
    ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y =
      -(ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ x) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := ℝ) (x + y)
  simp only [map_add, add_mul, mul_add, ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private def oneFormOnRealCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →L[ℝ] (ℝ [⋀^Fin 1]→L[ℝ] E) :=
  LinearMap.mkContinuous
    { toFun := fun e ↦
        { toFun := fun v ↦ (v 0 : ℝ) • e
          map_update_add' := fun _ i _ _ ↦ by fin_cases i; simp [add_smul]
          map_update_smul' := fun _ i _ _ ↦ by fin_cases i; simp [mul_smul]
          map_eq_zero_of_eq' := fun _ _ _ _ hij ↦ absurd (Subsingleton.elim _ _) hij
          cont := (continuous_apply (0 : Fin 1)).smul continuous_const }
      map_add' := fun e₁ e₂ ↦ by ext; exact smul_add (1 : ℝ) e₁ e₂
      map_smul' := fun c e ↦ by ext; exact smul_comm (1 : ℝ) c e }
    1 (fun e ↦ by
      rw [ContinuousAlternatingMap.opNorm_le_iff (mul_nonneg zero_le_one (norm_nonneg e))]
      intro v; simp only [one_mul, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
      change ‖(v 0 : ℝ) • e‖ ≤ ‖e‖ * ‖v 0‖; rw [norm_smul, mul_comm])

/-- Construct a smooth `1`-form on `ℝ` from a smooth map `fForm : ℝ → E`. -/
def oneFormOnReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fForm : ℝ → E) (hfForm : ContDiff ℝ ∞ fForm) : SmoothForm 𝓘(ℝ, ℝ) ℝ E 1 where
  val x := oneFormOnRealCLM E (fForm x)
  property := IsSmoothForm.mem_smoothBundleForms
    (isSmoothForm_modelSpace_iff.2 ((oneFormOnRealCLM E).contDiff.comp hfForm))

/-- Pointwise evaluation of `oneFormOnReal fForm hfForm` on a tangent vector `u` at `x`. -/
theorem oneFormOnReal_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fForm : ℝ → E) (hfForm : ContDiff ℝ ∞ fForm) (x : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) x) :
    (oneFormOnReal fForm hfForm).1 x ![u] = let r : ℝ := u; r • fForm x := by
  dsimp [oneFormOnReal, oneFormOnRealCLM]; rfl

/-- Construct a smooth `0`-form on `ℝ` from a smooth map `g : ℝ → F`. -/
def zeroFormOfFn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → F) (hg : ContDiff ℝ ∞ g) : SmoothForm 𝓘(ℝ, ℝ) ℝ F 0 :=
  ⟨RoughForm.ofFunction 𝓘(ℝ, ℝ) g,
    (isSmoothForm_ofFunction_iff.2 hg.contMDiff).mem_smoothBundleForms⟩

/-- Pointwise evaluation of `zeroFormOfFn g hg` at `x`. -/
theorem zeroFormOfFn_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → F) (hg : ContDiff ℝ ∞ g) (x : ℝ) : (zeroFormOfFn g hg).1 x ![] = g x := by
  change (RoughForm.ofFunction 𝓘(ℝ, ℝ) g x) ![] = g x
  rw [Subsingleton.elim (![] : Fin 0 → TangentSpace 𝓘(ℝ, ℝ) x) 0]
  exact RoughForm.ofFunction_apply g x 0

/-- Manifold directional derivative `mvfderiv` on `ℝ` in terms of `HasDerivAt`. -/
theorem mvfderiv_real_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {g' : F} {x : ℝ} (hg : HasDerivAt g g' x) (u : TangentSpace 𝓘(ℝ, ℝ) x) :
    mvfderiv 𝓘(ℝ, ℝ) g x u = let r : ℝ := u; r • g' := by
  let r : ℝ := u; rw [mvfderiv, mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
  change (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g') r = r • g'; simp

/-- Exterior derivative of `zeroFormOfFn g hg` at `x` along `u` in terms of `HasDerivAt`. -/
theorem mextDeriv_zeroFormOfFn_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → F) (hg : ContDiff ℝ ∞ g) {g' : F} {x : ℝ} (hdx : HasDerivAt g g' x)
    (u : TangentSpace 𝓘(ℝ, ℝ) x) :
    mextDeriv (zeroFormOfFn g hg).1 x ![u] = let r : ℝ := u; r • g' := by
  let r : ℝ := u; change mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ℝ) g) x ![u] = r • g'
  rw [mextDeriv_ofFunction_apply, mfderiv_eq_fderiv, hdx.hasFDerivAt.fderiv]
  change (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g') r = r • g'; simp

private def wedgeCLM {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) : V →L[ℝ] V →L[ℝ] (V →L[ℝ] V) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun w ↦
            (B.wedgeSkewEndo (ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ w)).toContinuousLinearMap
          map_add' := fun _ _ ↦ by ext y; simp [mul_add, map_add]
          map_smul' := fun _ _ ↦ by ext y; simp [Algebra.mul_smul_comm, map_smul] }
      map_add' := fun _ _ ↦ by ext w y; simp [add_mul, map_add,
        LinearMap.coe_toContinuousLinearMap']
      map_smul' := fun _ _ ↦ by
        ext w y; simp [Algebra.smul_mul_assoc, map_smul, LinearMap.coe_toContinuousLinearMap'] }
private theorem wedgeCLM_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V) (u w y : V) :
    wedgeCLM B u w y = B.wedgeSkewEndo (ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ w) y := by
  simp [wedgeCLM, LinearMap.coe_toContinuousLinearMap']

/-- Smoothness (`ContDiff ℝ ∞`) of a six-term linear combination of constant vectors in `E`. -/
theorem contDiff_sum6 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ f₃ f₄ f₅ f₆ : ℝ → ℝ} (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂)
    (h₃ : ContDiff ℝ ∞ f₃) (h₄ : ContDiff ℝ ∞ f₄) (h₅ : ContDiff ℝ ∞ f₅)
    (h₆ : ContDiff ℝ ∞ f₆) (T₁ T₂ T₃ T₄ T₅ T₆ : E) :
    ContDiff ℝ ∞ (fun x ↦ f₁ x • T₁ + f₂ x • T₂ + f₃ x • T₃ + f₄ x • T₄ + f₅ x • T₅ +
      f₆ x • T₆) :=
  (((((h₁.smul contDiff_const).add (h₂.smul contDiff_const)).add (h₃.smul contDiff_const)).add
    (h₄.smul contDiff_const)).add (h₅.smul contDiff_const)).add (h₆.smul contDiff_const)

section Witnesses41

/-- Standard coordinate basis vectors in `ℝ^{4,1} = PseudoEuclideanSpace 3 0`. -/
def basis41 (i : Fin 5) : PseudoEuclideanSpace 3 0 := Pi.single i 1

@[simp]
theorem pseudoMetric41_basis (i j : Fin 5) :
    pseudoMetric 3 0 (basis41 i) (basis41 j) = if i = j then signatureSign 3 0 i else 0 := by
  simp only [pseudoMetric_apply, basis41, Pi.single_apply]; rw [Finset.sum_eq_single i]
  · by_cases hij : i = j <;> simp [hij]
  · intro k _ hki; simp [hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Lightlike vector `v_+ = e₀ + e₄` in `ℝ^{4,1}`. -/
def vPlus41 : PseudoEuclideanSpace 3 0 := basis41 0 + basis41 4
/-- Lightlike vector `v_- = e₀ - e₄` in `ℝ^{4,1}`. -/
def vMinus41 : PseudoEuclideanSpace 3 0 := basis41 0 - basis41 4

theorem vPlus41_null : pseudoMetric 3 0 vPlus41 vPlus41 = 0 := by simp [vPlus41, map_add]
theorem vMinus41_null : pseudoMetric 3 0 vMinus41 vMinus41 = 0 := by simp [vMinus41, map_sub]
theorem vPlus41_vMinus41_inner : pseudoMetric 3 0 vPlus41 vMinus41 = 2 := by
  simp [vPlus41, vMinus41, map_add, map_sub]; norm_num
theorem vPlus41_ne_zero : vPlus41 ≠ 0 := fun h ↦ by
  have h0 := congrArg (pseudoMetric 3 0 · vMinus41) h; simp [vPlus41_vMinus41_inner] at h0
theorem vMinus41_ne_zero : vMinus41 ≠ 0 := fun h ↦ by
  have h0 := congrArg (pseudoMetric 3 0 vPlus41 ·) h; simp [vPlus41_vMinus41_inner] at h0

/-- Smooth conformal parabola lift `σ(x) = v_- + x e₁ - (x²/4) v_+` in `ℝ^{4,1}`. -/
def parabolaLift (x : ℝ) : PseudoEuclideanSpace 3 0 :=
  vMinus41 + x • basis41 1 - (x ^ 2 / 4) • vPlus41

theorem parabolaLift_null (x : ℝ) : pseudoMetric 3 0 (parabolaLift x) (parabolaLift x) = 0 := by
  simp [parabolaLift, vPlus41, vMinus41, map_add, map_sub, map_smul]; ring
theorem parabolaLift_vPlus41_inner (x : ℝ) : pseudoMetric 3 0 (parabolaLift x) vPlus41 = 2 := by
  simp [parabolaLift, vPlus41, vMinus41, map_add, map_sub, map_smul]; norm_num
theorem parabolaLift_ne_zero (x : ℝ) : parabolaLift x ≠ 0 := fun h ↦ by
  have h0 := congrArg (pseudoMetric 3 0 · vPlus41) h
  rw [map_zero, parabolaLift_vPlus41_inner] at h0; norm_num at h0

/-- Tangent direction `σ'(x) = e₁ - (x/2) v_+` orthogonal to `σ(x)`. -/
def parabolaDeriv (x : ℝ) : PseudoEuclideanSpace 3 0 := basis41 1 - (x / 2) • vPlus41

theorem parabolaLift_parabolaDeriv_ortho (x : ℝ) :
    pseudoMetric 3 0 (parabolaLift x) (parabolaDeriv x) = 0 := by
  simp [parabolaLift, parabolaDeriv, vPlus41, vMinus41, map_add, map_sub, map_smul]; ring

/-- Non-constant projective null curve `f(x) = [σ(x)] ∈ ℙ(ℒ) ⊂ ℙ(ℝ^{4,1})`. -/
def parabolaLine (x : ℝ) : Projectivization ℝ (PseudoEuclideanSpace 3 0) :=
  Projectivization.mk ℝ (parabolaLift x) (parabolaLift_ne_zero x)

theorem parabolaLine_zero_ne_one : parabolaLine 0 ≠ parabolaLine 1 := fun h ↦ by
  rw [parabolaLine, parabolaLine, Projectivization.mk_eq_mk_iff'] at h; rcases h with ⟨c, hc⟩
  have hc1 : c = 1 := by
    have hinner := congrArg (pseudoMetric 3 0 · vPlus41) hc
    simp [parabolaLift_vPlus41_inner, map_smul] at hinner
    linarith
  subst hc1; rw [one_smul] at hc
  have h1 := congrArg (pseudoMetric 3 0 · (basis41 1)) hc
  simp [parabolaLift, vPlus41, vMinus41, map_add, map_sub, map_smul] at h1

private def wedgeCLM41 := wedgeCLM (pseudoMetric 3 0)
private def parabolaEndo (x : ℝ) := wedgeCLM41 (parabolaLift x) (parabolaDeriv x)

private theorem parabolaEndo_poly (x : ℝ) :
    parabolaEndo x = wedgeCLM41 vMinus41 (basis41 1) +
      x • ((-(1 / 2 : ℝ)) • wedgeCLM41 vMinus41 vPlus41) +
      (x ^ 2) • ((-(1 / 4 : ℝ)) • wedgeCLM41 (basis41 1) vPlus41) := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  simp only [parabolaEndo, wedgeCLM41, wedgeCLM_apply, parabolaLift, parabolaDeriv, map_add,
    map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_add, smul_sub, smul_smul,
    LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι]; module

private theorem parabolaEndo_contDiff : ContDiff ℝ ∞ parabolaEndo := by
  rw [show parabolaEndo = fun x : ℝ ↦ _ from funext parabolaEndo_poly]
  exact (contDiff_const.add (contDiff_id.smul contDiff_const)).add
    ((contDiff_id.pow 2).smul contDiff_const)

private theorem parabolaEndo_ne_zero (x : ℝ) : parabolaEndo x ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun T ↦ T vPlus41) h
  simp only [parabolaEndo, wedgeCLM41, wedgeCLM_apply, zero_apply,
    LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι] at h0
  have hperp : pseudoMetric 3 0 vPlus41 (parabolaDeriv x) = 0 := by
    simp [parabolaDeriv, vPlus41, map_add]
  rw [hperp, zero_smul, sub_zero, (pseudoMetric_isSymm 3 0).eq vPlus41 (parabolaLift x),
    parabolaLift_vPlus41_inner] at h0
  have h1 := congrArg (pseudoMetric 3 0 (basis41 1)) h0
  simp [parabolaDeriv, vPlus41, map_smul, map_add] at h1

/-- Associated `𝔬(ℝ^{4,1})`-valued `1`-form `η_x(u) = u • Φ_B(σ(x) ∧ σ'(x))`. -/
def parabolaEta : SmoothForm 𝓘(ℝ,
    ℝ) ℝ (PseudoEuclideanSpace 3 0 →L[ℝ] PseudoEuclideanSpace 3 0) 1 :=
  oneFormOnReal parabolaEndo parabolaEndo_contDiff

theorem parabolaEta_pt_ne_zero (x : ℝ) : parabolaEta.1 x ≠ 0 := fun h ↦ by
  let u1 : TangentSpace 𝓘(ℝ, ℝ) x := (1 : ℝ)
  have h0 : parabolaEta.1 x ![u1] = 0 := by rw [h]; rfl
  rw [parabolaEta, oneFormOnReal_apply] at h0
  change (1 : ℝ) • parabolaEndo x = 0 at h0; rw [one_smul] at h0; exact parabolaEndo_ne_zero x h0

theorem parabolaEta_ne_zero : parabolaEta ≠ 0 := fun h ↦ parabolaEta_pt_ne_zero 0 (by rw [h]; rfl)

/-- Concrete non-degenerate smooth isothermic surface in `ℙ(ℒ) ⊂ ℙ(ℝ^{4,1})`. -/
def sampleParabolaSurface : SmoothIsothermicSurface (pseudoMetric 3 0) 𝓘(ℝ, ℝ) ℝ where
  f := parabolaLine
  null_line x := by
    rw [parabolaLine, (pseudoMetric 3 0).isNullLine_iff_of_mem
      (mem_mk_submodule (parabolaLift x) (parabolaLift_ne_zero x)) (parabolaLift_ne_zero x)]
    exact parabolaLift_null x
  lift := parabolaLift
  lift_mem x := mem_mk_submodule (parabolaLift x) (parabolaLift_ne_zero x)
  lift_ne_zero := parabolaLift_ne_zero
  lift_smooth := ((contDiff_const.add (contDiff_id.smul contDiff_const)).sub
    (((contDiff_id.pow 2).div_const (4 : ℝ)).smul contDiff_const) :
      ContDiff ℝ ∞ parabolaLift).contMDiff
  etaWedge x :=
    { toFun := fun u ↦ let r : ℝ := u
        r • (ExteriorAlgebra.ι ℝ (parabolaLift x) * ExteriorAlgebra.ι ℝ (parabolaDeriv x))
      map_add' := fun a b ↦ by
        let ra : ℝ := a; let rb : ℝ := b
        change (ra + rb) • _ = ra • _ + rb • _; exact add_smul ra rb _
      map_smul' := fun c a ↦ by
        let ra : ℝ := a; change (c * ra) • _ = c • (ra • _); exact mul_smul c ra _ }
  etaWedge_mem x u := by
    let r : ℝ := u; rw [inWedgePerp_iff]
    refine Submodule.smul_mem _ r (Submodule.subset_span ⟨parabolaLift x,
      mem_mk_submodule (parabolaLift x) (parabolaLift_ne_zero x), parabolaDeriv x,
      fun z hz ↦ ?_, rfl⟩)
    rw [parabolaLine, Projectivization.submodule_mk, Submodule.mem_span_singleton] at hz
    rcases hz with ⟨c, rfl⟩
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, parabolaLift_parabolaDeriv_ortho, mul_zero]
  eta := parabolaEta
  eta_eq_wedgeSkewEndo x u y := by
    let r : ℝ := u; rw [parabolaEta, oneFormOnReal_apply]
    change r • parabolaEndo x y = ((pseudoMetric 3 0).wedgeSkewEndo
      (r • (ExteriorAlgebra.ι ℝ (parabolaLift x) * ExteriorAlgebra.ι ℝ (parabolaDeriv x)))) y
    simp [parabolaEndo, wedgeCLM41, wedgeCLM_apply, map_smul]
  eta_ne_zero := parabolaEta_ne_zero
  eta_pt_ne_zero := parabolaEta_pt_ne_zero
  eta_closed := parabolaEta.isClosed_of_finrank_le (by simp)

private theorem parabolaEta_perp_eval (w : PseudoEuclideanSpace 3 0)
    (hwP : pseudoMetric 3 0 vPlus41 w = 0) (hwM : pseudoMetric 3 0 vMinus41 w = 0)
    (hw1 : pseudoMetric 3 0 (basis41 1) w = 0) (x : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) x) :
    parabolaEta.1 x ![u] w = 0 := by
  let ru : ℝ := u; rw [parabolaEta, oneFormOnReal_apply]; change ru • parabolaEndo x w = 0
  rw [parabolaEndo_poly]
  simp [wedgeCLM41, wedgeCLM_apply, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι,
    (pseudoMetric_isSymm 3 0).eq w vPlus41, (pseudoMetric_isSymm 3 0).eq w vMinus41,
    (pseudoMetric_isSymm 3 0).eq w (basis41 1), hwP, hwM, hw1]

/-- Constant conserved quantity (`d = 0`) on `sampleParabolaSurface` for `w ⊥ v_+, v_-, e₁`. -/
def parabolaConstCQ (w : PseudoEuclideanSpace 3 0)
    (hwPlus : pseudoMetric 3 0 vPlus41 w = 0) (hwMinus : pseudoMetric 3 0 vMinus41 w = 0)
    (hw1 : pseudoMetric 3 0 (basis41 1) w = 0) :
    PolynomialConservedQuantity 𝓘(ℝ, ℝ) ℝ sampleParabolaSurface.eta 0 where
  coeff _ _ := w
  coeff_smooth _ := mdifferentiable_const
  parallel t x u := by
    have hderiv : mvfderiv 𝓘(ℝ, ℝ) (fun _ : ℝ ↦ w) x u = 0 := by simp [mvfderiv, mfderiv_const]
    simp [assocConn_apply, sampleParabolaSurface, parabolaEta_perp_eval w hwPlus hwMinus hw1 x u]

/-- Non-vacuity of `IsSpecialIsothermic` (`d = 0`) on `sampleParabolaSurface` via `e₃`. -/
theorem sampleParabola_specialIsothermic_zero : IsSpecialIsothermic sampleParabolaSurface 0 :=
  ⟨parabolaConstCQ (basis41 3) (by simp [vPlus41, map_add]) (by simp [vMinus41, map_sub]) (by simp),
   fun _ ↦ ⟨0, fun h ↦ by
     have h1 := congrArg (pseudoMetric 3 0 (basis41 3)) h
     dsimp [parabolaConstCQ] at h1; simp at h1⟩⟩

/-- Non-vacuity of `IsSmoothCMCSurface` (`H = 0`, minimal surface in `H³`) on
`sampleParabolaSurface` via `q = e₂` and `Y = e₃`. -/
theorem sampleParabola_cmc_witness :
    IsSmoothCMCSurface sampleParabolaSurface (basis41 2) 0 := by
  refine ⟨fun h ↦ by have h1 := congrArg (pseudoMetric 3 0 (basis41 2)) h; simp at h1, ?_⟩
  have h2 := parabolaEta_perp_eval (basis41 2)
    (by simp [vPlus41, map_add]) (by simp [vMinus41, map_sub]) (by simp)
  have h3 := parabolaEta_perp_eval (basis41 3)
    (by simp [vPlus41, map_add]) (by simp [vMinus41, map_sub]) (by simp)
  exact ⟨{ coeff := fun ι _ ↦ if ι = 0 then basis41 2 else basis41 3
           coeff_smooth := fun ι ↦ by fin_cases ι <;> exact mdifferentiable_const
           parallel := fun t x u ↦ by
             have hsum : (fun _ : ℝ ↦
                 ∑ ι : Fin 2, (t ^ ι.1) • (if ι = 0 then basis41 2 else basis41 3)) =
                 (fun _ : ℝ ↦ basis41 2 + t • basis41 3) := by
               funext _; simp [Fin.sum_univ_two]
             have hderiv : mvfderiv 𝓘(ℝ, ℝ) (fun _ : ℝ ↦ basis41 2 + t • basis41 3) x u = 0 := by
               simp [mvfderiv, mfderiv_const]
             simp only [assocConn_apply]; rw [hsum, hderiv, zero_add, Fin.sum_univ_two]
             simp [sampleParabolaSurface, h2 x u, h3 x u, map_add, map_smul] },
    fun _ ↦ rfl, fun _ ↦ by simp, fun _ ↦ by simp⟩

end Witnesses41

section Witnesses42

/-- Standard coordinate basis vectors in `ℝ^{4,2} = PseudoEuclideanSpace 3 1`. -/
def basis42 (i : Fin 6) : PseudoEuclideanSpace 3 1 := Pi.single i 1

@[simp]
theorem pseudoMetric42_basis (i j : Fin 6) :
    pseudoMetric 3 1 (basis42 i) (basis42 j) = if i = j then signatureSign 3 1 i else 0 := by
  simp only [pseudoMetric_apply, basis42, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j <;> simp [hij]
  · intro k _ hki; simp [hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Lightlike vector `v_+ = e₀ + e₄` in `ℝ^{4,2}`. -/
def vPlus42 : PseudoEuclideanSpace 3 1 := basis42 0 + basis42 4
/-- Defining equation for `vPlus42`. -/
theorem vPlus42_def : vPlus42 = basis42 0 + basis42 4 := by rfl
/-- Lightlike vector `v_- = e₀ - e₄` in `ℝ^{4,2}`. -/
def vMinus42 : PseudoEuclideanSpace 3 1 := basis42 0 - basis42 4
/-- Defining equation for `vMinus42`. -/
theorem vMinus42_def : vMinus42 = basis42 0 - basis42 4 := by rfl
/-- Lightlike vector `w_+ = e₂ + e₅` in `ℝ^{4,2}`. -/
def wPlus42 : PseudoEuclideanSpace 3 1 := basis42 2 + basis42 5
/-- Defining equation for `wPlus42`. -/
theorem wPlus42_def : wPlus42 = basis42 2 + basis42 5 := by rfl
/-- Lightlike vector `w_- = e₂ - e₅` in `ℝ^{4,2}`. -/
def wMinus42 : PseudoEuclideanSpace 3 1 := basis42 2 - basis42 5
/-- Defining equation for `wMinus42`. -/
theorem wMinus42_def : wMinus42 = basis42 2 - basis42 5 := by rfl

theorem vPlus42_null : pseudoMetric 3 1 vPlus42 vPlus42 = 0 := by simp [vPlus42, map_add]
theorem vMinus42_null : pseudoMetric 3 1 vMinus42 vMinus42 = 0 := by simp [vMinus42, map_sub]
theorem wPlus42_null : pseudoMetric 3 1 wPlus42 wPlus42 = 0 := by simp [wPlus42, map_add]
theorem wMinus42_null : pseudoMetric 3 1 wMinus42 wMinus42 = 0 := by simp [wMinus42, map_sub]
theorem vPlus42_vMinus42_inner : pseudoMetric 3 1 vPlus42 vMinus42 = 2 := by
  simp [vPlus42, vMinus42, map_add, map_sub]; norm_num
theorem wPlus42_wMinus42_inner : pseudoMetric 3 1 wPlus42 wMinus42 = 2 := by
  simp [wPlus42, wMinus42, map_add, map_sub]; norm_num
theorem vPlus42_wPlus42_ortho : pseudoMetric 3 1 vPlus42 wPlus42 = 0 := by
  simp [vPlus42, wPlus42, map_add]
theorem vPlus42_ne_zero : vPlus42 ≠ 0 := fun h ↦ by
  have h0 := congrArg (pseudoMetric 3 1 · vMinus42) h; simp [vPlus42_vMinus42_inner] at h0
theorem wPlus42_ne_zero : wPlus42 ≠ 0 := fun h ↦ by
  have h0 := congrArg (pseudoMetric 3 1 · wMinus42) h; simp [wPlus42_wMinus42_inner] at h0
theorem wMinus42_ne_zero : wMinus42 ≠ 0 := fun h ↦ by
  have h0 := congrArg (pseudoMetric 3 1 wPlus42 ·) h; simp [wPlus42_wMinus42_inner] at h0

/-- Continuous bilinear wedge skew-endomorphism map `u ↦ w ↦ Φ_B(u ∧ w)` on `ℝ^{4,2}`. -/
def wedgeCLM42 := wedgeCLM (pseudoMetric 3 1)

/-- Pointwise evaluation of `wedgeCLM42 u w` on `y`. -/
theorem wedgeCLM42_apply (u w y : PseudoEuclideanSpace 3 1) :
    wedgeCLM42 u w y =
      (pseudoMetric 3 1).wedgeSkewEndo (ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ w) y :=
  wedgeCLM_apply (pseudoMetric 3 1) u w y

/-- Antisymmetry of `wedgeCLM42` in its two vector arguments. -/
theorem wedgeCLM42_anticomm (u w : PseudoEuclideanSpace 3 1) :
    wedgeCLM42 u w = -wedgeCLM42 w u := by
  ext y i; simp [wedgeCLM42_apply, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι]

/-- Construct a smooth isothermic surface in `ℝ^{4,2}` over `ℝ` from a null lift `lift`, an
orthogonal vector field `w`, a scalar scale factor `scale`, and a matching skew-endomorphism
field `etaEndo`. -/
def mkWedgeSurface42 (lift w : ℝ → PseudoEuclideanSpace 3 1)
    (hnull : ∀ x, pseudoMetric 3 1 (lift x) (lift x) = 0)
    (hne : ∀ x, lift x ≠ 0) (hlift : ContDiff ℝ ∞ lift)
    (hw_ortho : ∀ x, pseudoMetric 3 1 (lift x) (w x) = 0)
    (scale : ℝ → ℝ) (etaEndo : ℝ → (PseudoEuclideanSpace 3 1 →L[ℝ] PseudoEuclideanSpace 3 1))
    (hetaEndo_eq : ∀ x y, etaEndo x y = scale x • (pseudoMetric 3 1).wedgeSkewEndo
      (ExteriorAlgebra.ι ℝ (lift x) * ExteriorAlgebra.ι ℝ (w x)) y)
    (hetaEndo_cd : ContDiff ℝ ∞ etaEndo) (hetaEndo_ne : ∀ x, etaEndo x ≠ 0) :
    SmoothIsothermicSurface (pseudoMetric 3 1) 𝓘(ℝ, ℝ) ℝ where
  f x := Projectivization.mk ℝ (lift x) (hne x)
  null_line x := by
    rw [(pseudoMetric 3 1).isNullLine_iff_of_mem (mem_mk_submodule _ (hne x)) (hne x)]
    exact hnull x
  lift := lift
  lift_mem x := mem_mk_submodule _ (hne x)
  lift_ne_zero := hne
  lift_smooth := hlift.contMDiff
  etaWedge x :=
    { toFun := fun u ↦ let r : ℝ := u
        (r * scale x) • (ExteriorAlgebra.ι ℝ (lift x) * ExteriorAlgebra.ι ℝ (w x))
      map_add' := fun a b ↦ by
        let ra : ℝ := a; let rb : ℝ := b
        change ((ra + rb) * scale x) • _ = (ra * scale x) • _ + (rb * scale x) • _
        rw [add_mul, add_smul]
      map_smul' := fun s a ↦ by
        let ra : ℝ := a; change ((s * ra) * scale x) • _ = s • ((ra * scale x) • _)
        rw [smul_smul]; congr 1; ring }
  etaWedge_mem x u := by
    let r : ℝ := u; rw [inWedgePerp_iff]
    refine Submodule.smul_mem _ (r * scale x) (Submodule.subset_span ⟨lift x,
      mem_mk_submodule _ (hne x), w x, fun z hz ↦ ?_, rfl⟩)
    rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hz
    rcases hz with ⟨a, rfl⟩
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hw_ortho x, mul_zero]
  eta := oneFormOnReal etaEndo hetaEndo_cd
  eta_eq_wedgeSkewEndo x u y := by
    let r : ℝ := u; rw [oneFormOnReal_apply]
    change r • etaEndo x y = ((pseudoMetric 3 1).wedgeSkewEndo
      ((r * scale x) • (ExteriorAlgebra.ι ℝ (lift x) * ExteriorAlgebra.ι ℝ (w x)))) y
    rw [hetaEndo_eq x y, map_smul, LinearMap.smul_apply, smul_smul, mul_comm r]
  eta_ne_zero h := hetaEndo_ne 0 (by
    let u1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
    have h0 : (oneFormOnReal etaEndo hetaEndo_cd).1 0 ![u1] = 0 := by rw [h]; rfl
    rw [oneFormOnReal_apply] at h0; change (1 : ℝ) • etaEndo 0 = 0 at h0; rwa [one_smul] at h0)
  eta_pt_ne_zero x h := hetaEndo_ne x (by
    let u1 : TangentSpace 𝓘(ℝ, ℝ) x := (1 : ℝ)
    have h0 : (oneFormOnReal etaEndo hetaEndo_cd).1 x ![u1] = 0 := by rw [h]; rfl
    rw [oneFormOnReal_apply] at h0; change (1 : ℝ) • etaEndo x = 0 at h0; rwa [one_smul] at h0)
  eta_closed := (oneFormOnReal etaEndo hetaEndo_cd).isClosed_of_finrank_le (by simp)

/-- Projective line map `.f` of `mkWedgeSurface42`. -/
theorem mkWedgeSurface42_f (lift w : ℝ → PseudoEuclideanSpace 3 1)
    (hnull : ∀ x, pseudoMetric 3 1 (lift x) (lift x) = 0)
    (hne : ∀ x, lift x ≠ 0) (hlift : ContDiff ℝ ∞ lift)
    (hw_ortho : ∀ x, pseudoMetric 3 1 (lift x) (w x) = 0)
    (scale : ℝ → ℝ) (etaEndo : ℝ → (PseudoEuclideanSpace 3 1 →L[ℝ] PseudoEuclideanSpace 3 1))
    (hetaEndo_eq : ∀ x y, etaEndo x y = scale x • (pseudoMetric 3 1).wedgeSkewEndo
      (ExteriorAlgebra.ι ℝ (lift x) * ExteriorAlgebra.ι ℝ (w x)) y)
    (hetaEndo_cd : ContDiff ℝ ∞ etaEndo) (hetaEndo_ne : ∀ x, etaEndo x ≠ 0) (x : ℝ) :
    (mkWedgeSurface42 lift w hnull hne hlift hw_ortho scale etaEndo hetaEndo_eq hetaEndo_cd
      hetaEndo_ne).f x = Projectivization.mk ℝ (lift x) (hne x) := by rfl

/-- Null lift `.lift` of `mkWedgeSurface42`. -/
theorem mkWedgeSurface42_lift (lift w : ℝ → PseudoEuclideanSpace 3 1)
    (hnull : ∀ x, pseudoMetric 3 1 (lift x) (lift x) = 0)
    (hne : ∀ x, lift x ≠ 0) (hlift : ContDiff ℝ ∞ lift)
    (hw_ortho : ∀ x, pseudoMetric 3 1 (lift x) (w x) = 0)
    (scale : ℝ → ℝ) (etaEndo : ℝ → (PseudoEuclideanSpace 3 1 →L[ℝ] PseudoEuclideanSpace 3 1))
    (hetaEndo_eq : ∀ x y, etaEndo x y = scale x • (pseudoMetric 3 1).wedgeSkewEndo
      (ExteriorAlgebra.ι ℝ (lift x) * ExteriorAlgebra.ι ℝ (w x)) y)
    (hetaEndo_cd : ContDiff ℝ ∞ etaEndo) (hetaEndo_ne : ∀ x, etaEndo x ≠ 0) :
    (mkWedgeSurface42 lift w hnull hne hlift hw_ortho scale etaEndo hetaEndo_eq hetaEndo_cd
      hetaEndo_ne).lift = lift := by rfl

/-- Associated `1`-form `.eta` of `mkWedgeSurface42`. -/
theorem mkWedgeSurface42_eta (lift w : ℝ → PseudoEuclideanSpace 3 1)
    (hnull : ∀ x, pseudoMetric 3 1 (lift x) (lift x) = 0)
    (hne : ∀ x, lift x ≠ 0) (hlift : ContDiff ℝ ∞ lift)
    (hw_ortho : ∀ x, pseudoMetric 3 1 (lift x) (w x) = 0)
    (scale : ℝ → ℝ) (etaEndo : ℝ → (PseudoEuclideanSpace 3 1 →L[ℝ] PseudoEuclideanSpace 3 1))
    (hetaEndo_eq : ∀ x y, etaEndo x y = scale x • (pseudoMetric 3 1).wedgeSkewEndo
      (ExteriorAlgebra.ι ℝ (lift x) * ExteriorAlgebra.ι ℝ (w x)) y)
    (hetaEndo_cd : ContDiff ℝ ∞ etaEndo) (hetaEndo_ne : ∀ x, etaEndo x ≠ 0) :
    (mkWedgeSurface42 lift w hnull hne hlift hw_ortho scale etaEndo hetaEndo_eq hetaEndo_cd
      hetaEndo_ne).eta = oneFormOnReal etaEndo hetaEndo_cd := by rfl

/-- Constant skew-endomorphism `Φ_B(v_+ ∧ w_+)` in `𝔬(ℝ^{4,2})`. -/
def omegaEndo42 := wedgeCLM42 vPlus42 wPlus42

/-- Defining equation for `omegaEndo42`. -/
theorem omegaEndo42_def : omegaEndo42 = wedgeCLM42 vPlus42 wPlus42 := by rfl

/-- Pointwise evaluation of `omegaEndo42` on `y`. -/
theorem omegaEndo42_apply (y : PseudoEuclideanSpace 3 1) :
    omegaEndo42 y = (pseudoMetric 3 1).wedgeSkewEndo
      (ExteriorAlgebra.ι ℝ vPlus42 * ExteriorAlgebra.ι ℝ wPlus42) y :=
  wedgeCLM42_apply vPlus42 wPlus42 y

/-- Non-vanishing of `omegaEndo42`. -/
theorem omegaEndo42_ne_zero : omegaEndo42 ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun T ↦ T wMinus42) h
  simp only [omegaEndo42, wedgeCLM42_apply, zero_apply,
    LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι] at h0
  have hvm : pseudoMetric 3 1 vPlus42 wMinus42 = 0 := by simp [vPlus42, wMinus42, map_add, map_sub]
  rw [(pseudoMetric_isSymm 3 1).eq wMinus42 vPlus42, hvm,
    (pseudoMetric_isSymm 3 1).eq wMinus42 wPlus42, wPlus42_wMinus42_inner,
    zero_smul, zero_sub, neg_eq_zero, smul_eq_zero] at h0
  exact h0.elim (by norm_num) vPlus42_ne_zero

private theorem omegaEndo42_sq_apply (y : PseudoEuclideanSpace 3 1) :
    omegaEndo42 (omegaEndo42 y) = 0 := by
  simp [omegaEndo42, wedgeCLM42_apply, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι,
    vPlus42_null, wPlus42_null, vPlus42_wPlus42_ortho, (pseudoMetric_isSymm 3 1).eq wPlus42 vPlus42]

/-- Base `𝔬(ℝ^{4,2})`-valued `1`-form `η₀(u) = u • Φ_B(v_+ ∧ w_+)`. -/
def omegaBaseEta42 :
    SmoothForm 𝓘(ℝ, ℝ) ℝ (PseudoEuclideanSpace 3 1 →L[ℝ] PseudoEuclideanSpace 3 1) 1 :=
  oneFormOnReal (fun _ : ℝ ↦ omegaEndo42) contDiff_const

/-- Scaled `𝔬(ℝ^{4,2})`-valued `1`-form `η_x(u) = (c * u) • Φ_B(v_+ ∧ w_+)`. -/
def omegaEta42 (c : ℝ) :
    SmoothForm 𝓘(ℝ, ℝ) ℝ (PseudoEuclideanSpace 3 1 →L[ℝ] PseudoEuclideanSpace 3 1) 1 :=
  c • omegaBaseEta42

/-- Pointwise evaluation of `omegaEta42 c` on a tangent vector `u` and vector `y`. -/
theorem omegaEta42_apply (c x : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) x)
    (y : PseudoEuclideanSpace 3 1) :
    (omegaEta42 c).1 x ![u] y = let r : ℝ := u; (c * r) • omegaEndo42 y := by
  let r : ℝ := u; change (c • (omegaBaseEta42.1 x ![u])) y = (c * r) • omegaEndo42 y
  rw [omegaBaseEta42, oneFormOnReal_apply]; change (c • (r • omegaEndo42)) y = _; simp [mul_smul]

theorem omegaEta42_pt_ne_zero {c : ℝ} (hc : c ≠ 0) (x : ℝ) : (omegaEta42 c).1 x ≠ 0 := fun h ↦ by
  let u1 : TangentSpace 𝓘(ℝ, ℝ) x := (1 : ℝ)
  have h0 : (omegaEta42 c).1 x ![u1] = 0 := by rw [h]; rfl
  change c • (omegaBaseEta42.1 x ![u1]) = 0 at h0; rw [omegaBaseEta42, oneFormOnReal_apply] at h0
  change c • ((1 : ℝ) • omegaEndo42) = 0 at h0; rw [one_smul, smul_eq_zero] at h0
  exact h0.elim hc omegaEndo42_ne_zero

theorem omegaEta42_ne_zero {c : ℝ} (hc : c ≠ 0) : omegaEta42 c ≠ 0 := fun h ↦
  omegaEta42_pt_ne_zero hc 0 (by rw [h]; rfl)

/-- Constant `oneFormOnReal` of `c • omegaEndo42` equals `omegaEta42 c`. -/
theorem oneFormOnReal_const_eq_omegaEta42 (c : ℝ) :
    oneFormOnReal (fun _ : ℝ ↦ c • omegaEndo42) contDiff_const = omegaEta42 c := by
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun u ↦
    ContinuousLinearMap.ext fun y ↦ ?_)
  rw [show u = ![u 0] from by ext i; fin_cases i; rfl, oneFormOnReal_apply, omegaEta42_apply]
  let r : ℝ := u 0; change (r • (c • omegaEndo42)) y = (c * r) • omegaEndo42 y
  simp only [smul_apply, smul_smul, mul_comm r c]

/-- Nullity of `v_+ + φ(x) w_+` in `ℝ^{4,2}`. -/
theorem isotropicLinePlus_null (φ : ℝ → ℝ) (x : ℝ) :
    pseudoMetric 3 1 (vPlus42 + φ x • wPlus42) (vPlus42 + φ x • wPlus42) = 0 := by
  simp [vPlus42_null, wPlus42_null, vPlus42_wPlus42_ortho,
    (pseudoMetric_isSymm 3 1).eq wPlus42 vPlus42]

/-- Non-vanishing of `v_+ + φ(x) w_+` in `ℝ^{4,2}`. -/
theorem isotropicLinePlus_ne_zero (φ : ℝ → ℝ) (x : ℝ) : vPlus42 + φ x • wPlus42 ≠ 0 := fun h ↦ by
  have h0 := congrArg (pseudoMetric 3 1 · vMinus42) h
  have hwm : pseudoMetric 3 1 wPlus42 vMinus42 = 0 := by simp [wPlus42, vMinus42, map_add, map_sub]
  simp [hwm, vPlus42_vMinus42_inner] at h0

/-- Nullity of `w_+ + ψ(x) v_+` in `ℝ^{4,2}`. -/
theorem isotropicLineNeg_null (ψ : ℝ → ℝ) (x : ℝ) :
    pseudoMetric 3 1 (wPlus42 + ψ x • vPlus42) (wPlus42 + ψ x • vPlus42) = 0 := by
  simp [vPlus42_null, wPlus42_null, vPlus42_wPlus42_ortho,
    (pseudoMetric_isSymm 3 1).eq wPlus42 vPlus42]

/-- Non-vanishing of `w_+ + ψ(x) v_+` in `ℝ^{4,2}`. -/
theorem isotropicLineNeg_ne_zero (ψ : ℝ → ℝ) (x : ℝ) : wPlus42 + ψ x • vPlus42 ≠ 0 := fun h ↦ by
  have h0 := congrArg (pseudoMetric 3 1 · wMinus42) h
  have hvm : pseudoMetric 3 1 vPlus42 wMinus42 = 0 := by simp [vPlus42, wMinus42, map_add, map_sub]
  simp [hvm, wPlus42_wMinus42_inner] at h0

/-- Construct a smooth isothermic surface in `ℝ^{4,2}` with lift `v_+ + φ(x) w_+` and `1`-form
`c • η₀`. -/
def mkOmegaPlusSurface (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (hc : c ≠ 0) :
    SmoothIsothermicSurface (pseudoMetric 3 1) 𝓘(ℝ, ℝ) ℝ :=
  mkWedgeSurface42 (fun x ↦ vPlus42 + φ x • wPlus42) (fun _ ↦ wPlus42) (isotropicLinePlus_null φ)
    (isotropicLinePlus_ne_zero φ) (contDiff_const.add (hφ.smul contDiff_const))
    (fun _ ↦ by simp [map_add, map_smul, vPlus42_wPlus42_ortho, wPlus42_null]) (fun _ ↦ c)
    (fun _ ↦ c • omegaEndo42) (fun x y ↦ by
      have heq : ExteriorAlgebra.ι ℝ (vPlus42 + φ x • wPlus42) * ExteriorAlgebra.ι ℝ wPlus42 =
          ExteriorAlgebra.ι ℝ vPlus42 * ExteriorAlgebra.ι ℝ wPlus42 := by
        simp [add_mul, Algebra.smul_mul_assoc]
      rw [heq]; rfl)
    contDiff_const (fun _ h ↦ hc (smul_eq_zero.mp h |>.resolve_right omegaEndo42_ne_zero))

/-- Projective line map `.f` of `mkOmegaPlusSurface`. -/
theorem mkOmegaPlusSurface_f (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (hc : c ≠ 0) (x : ℝ) :
    (mkOmegaPlusSurface φ hφ c hc).f x =
      Projectivization.mk ℝ (vPlus42 + φ x • wPlus42) (isotropicLinePlus_ne_zero φ x) := by rfl

/-- Null lift `.lift` of `mkOmegaPlusSurface`. -/
theorem mkOmegaPlusSurface_lift (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (hc : c ≠ 0) :
    (mkOmegaPlusSurface φ hφ c hc).lift = fun x ↦ vPlus42 + φ x • wPlus42 := by rfl

/-- Associated `1`-form `.eta` of `mkOmegaPlusSurface`. -/
theorem mkOmegaPlusSurface_eta (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (hc : c ≠ 0) :
    (mkOmegaPlusSurface φ hφ c hc).eta = omegaEta42 c := by
  exact oneFormOnReal_const_eq_omegaEta42 c

/-- Construct a smooth isothermic surface in `ℝ^{4,2}` with lift `w_+ + ψ(x) v_+` and `1`-form
`c • η₀`. -/
def mkOmegaNegSurface (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (c : ℝ) (hc : c ≠ 0) :
    SmoothIsothermicSurface (pseudoMetric 3 1) 𝓘(ℝ, ℝ) ℝ :=
  mkWedgeSurface42 (fun x ↦ wPlus42 + ψ x • vPlus42) (fun _ ↦ -vPlus42) (isotropicLineNeg_null ψ)
    (isotropicLineNeg_ne_zero ψ) (contDiff_const.add (hψ.smul contDiff_const))
    (fun _ ↦ by
      simp [(pseudoMetric_isSymm 3 1).eq wPlus42 vPlus42, vPlus42_wPlus42_ortho, vPlus42_null])
    (fun _ ↦ c) (fun _ ↦ c • omegaEndo42) (fun x y ↦ by
      have heq : ExteriorAlgebra.ι ℝ (wPlus42 + ψ x • vPlus42) * ExteriorAlgebra.ι ℝ (-vPlus42) =
          ExteriorAlgebra.ι ℝ vPlus42 * ExteriorAlgebra.ι ℝ wPlus42 := by
        simp [add_mul, map_neg, mul_neg, Algebra.smul_mul_assoc, iota_anticomm wPlus42 vPlus42]
      rw [heq]; rfl)
    contDiff_const (fun _ h ↦ hc (smul_eq_zero.mp h |>.resolve_right omegaEndo42_ne_zero))

/-- Projective line map `.f` of `mkOmegaNegSurface`. -/
theorem mkOmegaNegSurface_f (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (c : ℝ) (hc : c ≠ 0) (x : ℝ) :
    (mkOmegaNegSurface ψ hψ c hc).f x =
      Projectivization.mk ℝ (wPlus42 + ψ x • vPlus42) (isotropicLineNeg_ne_zero ψ x) := by rfl

/-- Null lift `.lift` of `mkOmegaNegSurface`. -/
theorem mkOmegaNegSurface_lift (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (c : ℝ) (hc : c ≠ 0) :
    (mkOmegaNegSurface ψ hψ c hc).lift = fun x ↦ wPlus42 + ψ x • vPlus42 := by rfl

/-- Associated `1`-form `.eta` of `mkOmegaNegSurface`. -/
theorem mkOmegaNegSurface_eta (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (c : ℝ) (hc : c ≠ 0) :
    (mkOmegaNegSurface ψ hψ c hc).eta = omegaEta42 c := by
  exact oneFormOnReal_const_eq_omegaEta42 c

/-- Construct an `IsIsotropicDarbouxWith` witness for the pair `(mkOmegaPlusSurface φ ...,
mkOmegaNegSurface ψ ...)` with `τ(x) = (k x + k₀) (v_+ ∧ w_+)`. -/
theorem mkOmegaIsoWith (φ ψ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hnd : ∀ x, 1 - φ x * ψ x ≠ 0) (c₁ c₂ k k₀ : ℝ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hc : c₂ = c₁ - k) :
    let SPlus := mkOmegaPlusSurface φ hφ c₁ hc₁
    let SNeg := mkOmegaNegSurface ψ hψ c₂ hc₂
    let τ : ℝ → ExteriorAlgebra ℝ (PseudoEuclideanSpace 3 1) :=
      fun x ↦ (k * x + k₀) • (ExteriorAlgebra.ι ℝ vPlus42 * ExteriorAlgebra.ι ℝ wPlus42)
    let τForm := zeroFormOfFn (fun x : ℝ ↦ (k * x + k₀) • omegaEndo42)
      (((contDiff_const.mul contDiff_id).add contDiff_const).smul contDiff_const)
    IsIsotropicDarbouxWith (pseudoMetric_isSymm 3 1) SPlus SNeg τ τForm := by
  intro surfPlus surfNeg τ τForm
  have hne : ∀ x : ℝ, surfPlus.f x ≠ surfNeg.f x := fun x h ↦ by
    simp only [surfPlus, surfNeg, mkOmegaPlusSurface, mkOmegaNegSurface, mkWedgeSurface42,
      Projectivization.mk_eq_mk_iff'] at h; rcases h with ⟨a, ha⟩
    have h1 : 2 * (a * ψ x) = 2 := by
      have h' := congrArg (pseudoMetric 3 1 · vMinus42) ha
      simp [vPlus42, vMinus42, wPlus42, map_add, map_sub, map_smul] at h'
      linarith
    have h2 : 2 * a = 2 * φ x := by
      have h' := congrArg (pseudoMetric 3 1 · wMinus42) ha
      simp [vPlus42, wPlus42, wMinus42, map_add, map_sub, map_smul] at h'
      linarith
    have ha_eq : a = φ x := by linarith
    rw [ha_eq] at h1; exact hnd x (by linarith)
  have hortho : ∀ x : ℝ, pseudoMetric 3 1 (surfPlus.f x).rep (surfNeg.f x).rep = 0 := fun x ↦ by
    obtain ⟨a, _, ha⟩ := mk_rep_mem (vPlus42 + φ x • wPlus42) (isotropicLinePlus_ne_zero φ x)
    obtain ⟨b, _, hb⟩ := mk_rep_mem (wPlus42 + ψ x • vPlus42) (isotropicLineNeg_ne_zero ψ x)
    change pseudoMetric 3 1 (Projectivization.mk ℝ (vPlus42 + φ x • wPlus42) _).rep
      (Projectivization.mk ℝ (wPlus42 + ψ x • vPlus42) _).rep = 0
    rw [ha, hb]; simp [vPlus42_null, wPlus42_null, vPlus42_wPlus42_ortho,
      (pseudoMetric_isSymm 3 1).eq wPlus42 vPlus42]
  have htau : ∀ x : ℝ, InWedgeTwoLines (surfPlus.f x) (surfNeg.f x) (τ x) := fun x ↦ by
    obtain ⟨a, ha0, ha⟩ := mk_rep_mem (vPlus42 + φ x • wPlus42) (isotropicLinePlus_ne_zero φ x)
    obtain ⟨b, hb0, hb⟩ := mk_rep_mem (wPlus42 + ψ x • vPlus42) (isotropicLineNeg_ne_zero ψ x)
    have hid : ExteriorAlgebra.ι ℝ (vPlus42 + φ x • wPlus42) *
        ExteriorAlgebra.ι ℝ (wPlus42 + ψ x • vPlus42) =
        (1 - φ x * ψ x) • (ExteriorAlgebra.ι ℝ vPlus42 * ExteriorAlgebra.ι ℝ wPlus42) := by
      simp only [map_add, map_smul, add_mul, mul_add, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero, add_zero, zero_add,
        smul_smul, iota_anticomm wPlus42 vPlus42, smul_neg]
      rw [mul_comm (ψ x) (φ x), ← sub_eq_add_neg, sub_smul, one_smul]
    have hab : (k * x + k₀) * (a * b * (1 - φ x * ψ x))⁻¹ * a * b * (1 - φ x * ψ x) =
        k * x + k₀ := by field_simp [ha0, hb0, hnd x]
    rw [inWedgeTwoLines_iff, Submodule.mem_span_singleton]
    refine ⟨(k * x + k₀) * (a * b * (1 - φ x * ψ x))⁻¹, ?_⟩
    change _ • (ExteriorAlgebra.ι ℝ (Projectivization.mk ℝ (vPlus42 + φ x • wPlus42) _).rep *
      ExteriorAlgebra.ι ℝ (Projectivization.mk ℝ (wPlus42 + ψ x • vPlus42) _).rep) = τ x
    rw [ha, hb, map_smul, map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      hid, smul_smul, smul_smul, hab]
  have htauForm : ∀ x y, τForm.1 x ![] y = (pseudoMetric 3 1).wedgeSkewEndo (τ x) y :=
    fun x y ↦ by
      rw [zeroFormOfFn_apply]
      simp only [τ, omegaEndo42, wedgeCLM42_apply, smul_apply, map_smul, LinearMap.smul_apply]
  have hd_tau : ∀ (x : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) x) (y : PseudoEuclideanSpace 3 1),
      mextDeriv τForm.1 x ![u] y = ((omegaEta42 k).1 x ![u]) y := fun x u y ↦ by
    have hdx : HasDerivAt (fun z : ℝ ↦ (k * z + k₀) • omegaEndo42) (k • omegaEndo42) x := by
      simpa using (((hasDerivAt_id x).const_mul k).add_const k₀).smul_const omegaEndo42
    rw [mextDeriv_zeroFormOfFn_apply _ _ hdx u, omegaEta42_apply]
    let r : ℝ := u; change (r • (k • omegaEndo42)) y = (k * r) • omegaEndo42 y
    simp only [smul_apply, smul_smul, mul_comm r k]
  have hSp : surfPlus.eta = omegaEta42 c₁ := oneFormOnReal_const_eq_omegaEta42 c₁
  have hSn : surfNeg.eta = omegaEta42 c₂ := oneFormOnReal_const_eq_omegaEta42 c₂
  refine ⟨hne, hortho, htau, htauForm, fun x u y ↦ ?_, fun t s hs ↦ ?_⟩
  · let r : ℝ := u
    rw [hSp, hSn, hd_tau x u y, omegaEta42_apply, omegaEta42_apply, omegaEta42_apply, hc]
    change ((c₁ - k) * r) • omegaEndo42 y = (c₁ * r) • omegaEndo42 y - (k * r) • omegaEndo42 y
    rw [sub_mul, sub_smul]
  · have hΦ_dΦ : ∀ (x : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) x) (y : PseudoEuclideanSpace 3 1),
        τForm.1 x ![] ((mextDerivₗ 𝓘(ℝ, ℝ) 0 τForm).1 x ![v] y) = 0 := fun x v y ↦ by
      rw [zeroFormOfFn_apply, TauCeti.mextDerivₗ_apply, hd_tau x v y, omegaEta42_apply]
      let rv : ℝ := v; change ((k * x + k₀) • omegaEndo42) ((k * rv) • omegaEndo42 y) = 0
      simp [map_smul, omegaEndo42_sq_apply]
    have heta_eq : surfPlus.eta - mextDerivₗ 𝓘(ℝ, ℝ) 0 τForm = surfNeg.eta := by
      refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun u ↦
        ContinuousLinearMap.ext fun y ↦ ?_)
      rw [show u = ![u 0] from by ext i; fin_cases i; rfl]
      change surfPlus.eta.1 x ![u 0] y - (mextDerivₗ 𝓘(ℝ, ℝ) 0 τForm).1 x ![u 0] y =
        surfNeg.eta.1 x ![u 0] y
      let r : ℝ := u 0
      rw [TauCeti.mextDerivₗ_apply, hd_tau x (u 0) y, hSp, hSn, omegaEta42_apply,
        omegaEta42_apply, omegaEta42_apply, hc]
      change (c₁ * r) • omegaEndo42 y - (k * r) • omegaEndo42 y = ((c₁ - k) * r) • omegaEndo42 y
      rw [sub_mul, sub_smul]
    have hsq : ∀ x : ℝ, (pseudoMetric 3 1).wedgeSkewEndo (τ x) ∘ₗ
        (pseudoMetric 3 1).wedgeSkewEndo (τ x) = 0 := fun x ↦ LinearMap.ext fun y ↦ by
      simp only [τ, map_smul, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.zero_apply]
      have h0 := omegaEndo42_sq_apply y; simp only [omegaEndo42, wedgeCLM42_apply] at h0
      rw [h0, smul_zero, smul_zero]
    have hgu := unipotentGauge_assocConn (pseudoMetric_isSymm 3 1) surfPlus.null_line
      surfPlus.lift_mem (fun x ↦ by
        change pseudoMetric 3 1 (vPlus42 + φ x • wPlus42) wPlus42 = 0
        simp [map_add, map_smul, vPlus42_wPlus42_ortho, wPlus42_null])
      (fun x ↦ Submodule.mem_span_singleton.mpr ⟨k * x + k₀, by
        dsimp only [surfPlus, mkOmegaPlusSurface, mkWedgeSurface42, τ]
        simp [add_mul, Algebra.smul_mul_assoc]⟩)
      τForm htauForm hΦ_dΦ surfPlus.etaWedge_mem surfPlus.eta_eq_wedgeSkewEndo hsq t hs
    rwa [heta_eq] at hgu

/-- Totally isotropic null curve `f^+(x) = [v_+ + x w_+]` in `ℙ(ℒ) ⊂ ℙ(ℝ^{4,2})`. -/
def omegaPlusLift (x : ℝ) : PseudoEuclideanSpace 3 1 := vPlus42 + x • wPlus42
/-- Defining equation for `omegaPlusLift`. -/
theorem omegaPlusLift_def : omegaPlusLift = fun x : ℝ ↦ vPlus42 + x • wPlus42 := by rfl
theorem omegaPlusLift_null (x : ℝ) : pseudoMetric 3 1 (omegaPlusLift x) (omegaPlusLift x) = 0 :=
  isotropicLinePlus_null id x
theorem omegaPlusLift_ne_zero (x : ℝ) : omegaPlusLift x ≠ 0 := isotropicLinePlus_ne_zero id x

/-- First enveloping congruence `S^+` (`f^+(x) = [v_+ + x w_+]`) of the `Ω`-surface in `ℝ^{4,2}`.
-/
def omegaPlusSurface : SmoothIsothermicSurface (pseudoMetric 3 1) 𝓘(ℝ, ℝ) ℝ :=
  mkOmegaPlusSurface id contDiff_id 1 one_ne_zero

/-- Defining equation for `omegaPlusSurface`. -/
theorem omegaPlusSurface_def :
    omegaPlusSurface = mkOmegaPlusSurface id contDiff_id 1 one_ne_zero := by rfl

/-- Projective line map `.f` of `omegaPlusSurface`. -/
theorem omegaPlusSurface_f (x : ℝ) :
    omegaPlusSurface.f x =
      Projectivization.mk ℝ (vPlus42 + x • wPlus42) (isotropicLinePlus_ne_zero id x) := by rfl

/-- Null lift `.lift` of `omegaPlusSurface`. -/
theorem omegaPlusSurface_lift : omegaPlusSurface.lift = fun x : ℝ ↦ vPlus42 + x • wPlus42 := by
  rfl

/-- Associated `1`-form of `omegaPlusSurface`. -/
theorem omegaPlusSurface_eta : omegaPlusSurface.eta = omegaEta42 1 := by
  exact mkOmegaPlusSurface_eta id contDiff_id 1 one_ne_zero

/-- Second enveloping congruence `S^-` (`f^-(x) = [w_+]`) of the `Ω`-surface in `ℝ^{4,2}`. -/
def omegaNegSurface : SmoothIsothermicSurface (pseudoMetric 3 1) 𝓘(ℝ, ℝ) ℝ :=
  mkOmegaNegSurface (fun _ ↦ 0) contDiff_const 1 one_ne_zero

/-- Defining equation for `omegaNegSurface`. -/
theorem omegaNegSurface_def :
    omegaNegSurface = mkOmegaNegSurface (fun _ ↦ 0) contDiff_const 1 one_ne_zero := by rfl

/-- Projective line map `.f` of `omegaNegSurface`. -/
theorem omegaNegSurface_f (x : ℝ) :
    omegaNegSurface.f x = Projectivization.mk ℝ wPlus42 wPlus42_ne_zero := by
  simp only [omegaNegSurface, mkOmegaNegSurface, mkWedgeSurface42, zero_smul, add_zero]

/-- Null lift `.lift` of `omegaNegSurface`. -/
theorem omegaNegSurface_lift : omegaNegSurface.lift = fun _ : ℝ ↦ wPlus42 := by
  funext _; simp [omegaNegSurface, mkOmegaNegSurface, mkWedgeSurface42]

/-- Associated `1`-form of `omegaNegSurface`. -/
theorem omegaNegSurface_eta : omegaNegSurface.eta = omegaEta42 1 := by
  exact mkOmegaNegSurface_eta (fun _ ↦ 0) contDiff_const 1 one_ne_zero

/-- Non-vacuity of `omegaPlusSurface`: `f^+(0) ≠ f^+(1)`. -/
theorem omegaPlusSurface_f_zero_ne_one : omegaPlusSurface.f 0 ≠ omegaPlusSurface.f 1 := fun h ↦ by
  simp only [omegaPlusSurface, mkOmegaPlusSurface, mkWedgeSurface42,
    Projectivization.mk_eq_mk_iff'] at h; rcases h with ⟨c, hc⟩
  have h1 := congrArg (pseudoMetric 3 1 · vMinus42) hc
  have h2 := congrArg (pseudoMetric 3 1 · wMinus42) hc
  simp [vPlus42, vMinus42, wPlus42, wMinus42, map_add, map_sub, map_smul] at h1 h2; linarith

/-- Unconditional proof that `(omegaPlusSurface, omegaNegSurface)` is a smooth `Ω`-surface
(isotropic Darboux pair with `η̂ = η - dτ` and Legendre contact condition) in `ℙ(ℒ) ⊂ ℙ(ℝ^{4,2})`.
-/
theorem omegaSurface_witness : IsSmoothOmegaSurface omegaPlusSurface omegaNegSurface where
  iso := (mkOmegaIsoWith id (fun _ ↦ 0) contDiff_id contDiff_const (fun _ ↦ by norm_num)
    1 1 0 1 one_ne_zero one_ne_zero (by norm_num)).toIsIsotropicDarbouxPair
  contact x v := by
    have hdv : HasDerivAt omegaPlusSurface.lift wPlus42 x := by
      rw [omegaPlusSurface_lift]
      refine ((hasDerivAt_const x vPlus42).add ((hasDerivAt_id x).smul_const wPlus42)).congr_deriv
        ?_
      simp
    rw [mvfderiv_real_of_hasDerivAt hdv v, omegaNegSurface_lift]
    let rv : ℝ := v
    change pseudoMetric 3 1 (rv • wPlus42) wPlus42 = 0
    simp [wPlus42_null]

/-- First congruence of the non-constant-`τ` isotropic Darboux witness (`η⁺ = 2 • η₀`). -/
def omegaNonConstPlus : SmoothIsothermicSurface (pseudoMetric 3 1) 𝓘(ℝ, ℝ) ℝ :=
  mkOmegaPlusSurface id contDiff_id 2 (by norm_num)

/-- Second congruence of the non-constant-`τ` isotropic Darboux witness (`η⁻ = 1 • η₀`). -/
def omegaNonConstNeg : SmoothIsothermicSurface (pseudoMetric 3 1) 𝓘(ℝ, ℝ) ℝ :=
  mkOmegaNegSurface (fun _ ↦ 0) contDiff_const 1 one_ne_zero

/-- Non-constant bivector section `τ(x) = x • (v_+ ∧ w_+)` with `dτ = η₀ ≠ 0`. -/
def omegaNonConstTau (x : ℝ) : ExteriorAlgebra ℝ (PseudoEuclideanSpace 3 1) :=
  x • (ExteriorAlgebra.ι ℝ vPlus42 * ExteriorAlgebra.ι ℝ wPlus42)

/-- Smooth `0`-form realizing `Φ_B(omegaNonConstTau)`. -/
def omegaNonConstTauForm :
    SmoothForm 𝓘(ℝ, ℝ) ℝ (PseudoEuclideanSpace 3 1 →L[ℝ] PseudoEuclideanSpace 3 1) 0 :=
  zeroFormOfFn (fun x : ℝ ↦ (1 * x + 0) • omegaEndo42)
    (((contDiff_const.mul contDiff_id).add contDiff_const).smul contDiff_const)

/-- Unconditional non-constant-`τ` (`dτ ≠ 0`) isotropic Darboux witness (`η⁻ = η⁺ - dτ`). -/
theorem omegaNonConstTau_witness :
    IsIsotropicDarbouxWith (pseudoMetric_isSymm 3 1)
      omegaNonConstPlus omegaNonConstNeg omegaNonConstTau omegaNonConstTauForm := by
  rw [show omegaNonConstTau = fun x : ℝ ↦
    (1 * x + 0) • (ExteriorAlgebra.ι ℝ vPlus42 * ExteriorAlgebra.ι ℝ wPlus42) from
      funext fun x ↦ by simp [omegaNonConstTau]]
  exact mkOmegaIsoWith id (fun _ ↦ 0) contDiff_id contDiff_const (fun _ ↦ by norm_num)
    2 1 1 0 (by norm_num) one_ne_zero (by norm_num)

/-- The exterior derivative `d(Φ_B(τ))` of `omegaNonConstTauForm` is nonzero. -/
theorem omegaNonConstTau_dTau_ne_zero :
    ∃ (x : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) x) (y : PseudoEuclideanSpace 3 1),
      mextDeriv omegaNonConstTauForm.1 x ![v] y ≠ 0 := by
  refine ⟨0, (1 : ℝ), wMinus42, ?_⟩
  have hdx : HasDerivAt (fun z : ℝ ↦ (1 * z + 0) • omegaEndo42) ((1 : ℝ) • omegaEndo42) 0 := by
    simpa using (((hasDerivAt_id 0).const_mul (1 : ℝ)).add_const (0 : ℝ)).smul_const omegaEndo42
  rw [omegaNonConstTauForm, mextDeriv_zeroFormOfFn_apply _ _ hdx (1 : ℝ)]
  change ((1 : ℝ) • ((1 : ℝ) • omegaEndo42)) wMinus42 ≠ 0; simp only [one_smul]; intro h
  have h0 : pseudoMetric 3 1 vMinus42 (omegaEndo42 wMinus42) = 0 := by rw [h, map_zero]
  simp [omegaEndo42, wedgeCLM42_apply, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι,
    vPlus42, wPlus42, vMinus42, wMinus42, map_add, map_sub] at h0; norm_num at h0

/-- Explicit counterexample showing the `+ dτ` sign in `IsIsotropicDarbouxPair` is false when
`dτ ≠ 0`, via `isotropicDarboux_sign_obstruction`. -/
theorem omegaNonConstTau_plus_sign_false :
    ¬ (∀ (x : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) x) (y : PseudoEuclideanSpace 3 1),
      omegaNonConstNeg.eta.1 x ![v] y =
        omegaNonConstPlus.eta.1 x ![v] y + mextDeriv omegaNonConstTauForm.1 x ![v] y) := by
  intro hplus
  have hsq : ∀ x : ℝ, (pseudoMetric 3 1).wedgeSkewEndo (omegaNonConstTau x) ∘ₗ
      (pseudoMetric 3 1).wedgeSkewEndo (omegaNonConstTau x) = 0 := fun x ↦
    LinearMap.ext fun y ↦ by
      simp only [omegaNonConstTau, map_smul, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.zero_apply]
      have hsq0 := omegaEndo42_sq_apply y
      simp only [omegaEndo42, wedgeCLM42_apply] at hsq0; rw [hsq0, smul_zero, smul_zero]
  have hzero := isotropicDarboux_sign_obstruction omegaNonConstPlus omegaNonConstNeg
    omegaNonConstTau omegaNonConstTauForm omegaNonConstTau_witness.tauForm_eq hsq
    omegaNonConstTau_witness.gauge_compat hplus
  rcases omegaNonConstTau_dTau_ne_zero with ⟨x, v, y, hne⟩; exact hne (hzero x v y)

end Witnesses42

end Papers.arxiv_2603_21870
