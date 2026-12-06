module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine El Gantouh, Jun Zheng, Guchuan Zhu,
   Dingshi Li, "A Spectral-based ISS small-gain theorem for boundary control systems with
   infinite couplings", arXiv:2604.11031v1, https://arxiv.org/abs/2604.11031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11031.GreinerBoundaryControl
public import Papers.arxiv_2604_11031.PositiveOperatorCalculus

import PaperLib.Analysis.Normed.BanachLattice.AutomaticContinuity

/-!
# Boundary Perturbation Framework, Assumptions `(A1)–(A4)`, and Operator Equivalence

This module formalizes the resolvent-based Greiner Dirichlet operator, the coupled closed-loop
operator $\mathcal{A} = \tilde{A}|_{\ker(G - P)}$, standing Assumptions `(A1)`–`(A4)`, the
uncoupled positive semigroup $T$, bounded operators $D_\lambda, P D_\lambda, P R(\lambda, A)$,
and the operator identity $\check{\mathcal{A}} = (A_{-1} + B P)|_{D(\tilde{A})} = \mathcal{A}$
under standard Lean axioms.

## Main declarations

- **Resolvent-based Greiner & coupled operators**: `dirichletLinearMapOfResolvent`,
  `dirichletMapFun`, `coupledOp`, `mem_coupledOp_domain_iff`, `coupledOp_apply`.
- **Assumptions & base operators**: `BoundaryCouplingAssumptions`, `uncoupledSemigroup`,
  `dirichletCLM`, `boundaryControlOp`, `pdCLM`, `prCLM`.
- **Extrapolated coupled operator**: `checkOp`, `checkOp_embed_apply`, `checkOp_eq_coupledOp`.

## Source correspondence

Reference: `Yassine_ISS.tex`, Section 3, eq. `(3.3)`,
Theorem 3.1 assumptions, Remark 3.1, and Section 4, eq. `(4.1)`.

## Formalization notes

* Assumption `(A1)` (eq. `(3.4)`) in `arXiv:2604.11031v1` states a uniform lower bound
  `∀ λ ≥ λ₀, ...`; we formalize the sharp single-point Arendt condition at `λ₀ > s(A)`.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory TauCeti.Semigroups
open scoped NNReal ENNReal

namespace Papers.arxiv_2604_11031

/-! ### 1. Resolvent-Based Greiner Decomposition, Coupled Operator, and Assumptions `(A1)–(A4)` -/

section ResolventGreiner

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem disjoint_ker_eigenSubmodule_of_mem_resolventSet
    (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    {μ : ℝ} (hμ : μ ∈ (kerOp tildeA Γ).resolventSet) :
    Disjoint (LinearMap.ker Γ) (eigenSubmodule tildeA μ) := by
  rw [Submodule.disjoint_def]
  intro z hz_ker hz_eig
  have hz_domA : (z : X) ∈ (kerOp tildeA Γ).domain := by
    rw [mem_kerOp_domain_iff]; exact ⟨z.2, hz_ker⟩
  let w : (kerOp tildeA Γ).domain := ⟨z.1, hz_domA⟩
  have hsub : μ • (w : X) - kerOp tildeA Γ w = 0 := by
    rw [kerOp_apply]; exact sub_eq_zero.mpr hz_eig.symm
  have hw0 := LinearPMap.resolvent_smul_sub_apply hμ w
  rw [hsub, map_zero] at hw0
  exact Subtype.ext hw0.symm

theorem domain_eq_ker_sup_eigenSubmodule_of_mem_resolventSet
    (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    {μ : ℝ} (hμ : μ ∈ (kerOp tildeA Γ).resolventSet) :
    LinearMap.ker Γ ⊔ eigenSubmodule tildeA μ = ⊤ := by
  rw [eq_top_iff]
  intro z _
  let x₀ : X := (kerOp tildeA Γ).resolvent μ (μ • (z : X) - tildeA z)
  have hx₀_dom : x₀ ∈ (kerOp tildeA Γ).domain := LinearPMap.resolvent_mem_domain hμ _
  obtain ⟨hx₀_tilde, hΓ_x₀⟩ := (mem_kerOp_domain_iff tildeA Γ).mp hx₀_dom
  let z₀ : tildeA.domain := ⟨x₀, hx₀_tilde⟩
  have hz_diff_eig : z - z₀ ∈ eigenSubmodule tildeA μ := by
    rw [mem_eigenSubmodule_iff, tildeA.map_sub, Submodule.coe_sub, smul_sub]
    have hres := LinearPMap.smul_sub_apply_resolvent hμ (μ • (z : X) - tildeA z)
    have hgen_z₀ : kerOp tildeA Γ ⟨x₀, hx₀_dom⟩ = tildeA z₀ := kerOp_apply tildeA Γ _
    rw [hgen_z₀] at hres
    have hsub0 : (μ • x₀ - tildeA z₀) - (μ • (z : X) - tildeA z) = 0 := sub_eq_zero.mpr hres
    exact sub_eq_zero.mp (by rw [← hsub0]; abel)
  have hsum : z₀ + (z - z₀) = z := add_sub_cancel z₀ z
  exact hsum ▸ Submodule.mem_sup.mpr ⟨z₀, hΓ_x₀, z - z₀, hz_diff_eig, rfl⟩

theorem bijective_gamma_domRestrict_eigenSubmodule_of_mem_resolventSet
    (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    (hsurj : Function.Surjective Γ) {μ : ℝ} (hμ : μ ∈ (kerOp tildeA Γ).resolventSet) :
    Function.Bijective (Γ.domRestrict (eigenSubmodule tildeA μ)) := by
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    exact Subtype.ext <| Submodule.disjoint_def.mp
      (disjoint_ker_eigenSubmodule_of_mem_resolventSet tildeA Γ hμ) w.1 hw w.2
  · intro y
    obtain ⟨z, rfl⟩ := hsurj y
    have htop : z ∈ LinearMap.ker Γ ⊔ eigenSubmodule tildeA μ := by
      rw [domain_eq_ker_sup_eigenSubmodule_of_mem_resolventSet tildeA Γ hμ]; trivial
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp htop
    refine ⟨⟨z₂, hz₂⟩, ?_⟩
    change Γ z₂ = Γ (z₁ + z₂)
    rw [map_add, LinearMap.mem_ker.mp hz₁, zero_add]

/-- Algebraic Dirichlet map $D_\mu := (\Gamma|_{\ker(\mu I - \tilde{A})})^{-1}$ at
$\mu \in \rho(\tilde{A}|_{\ker \Gamma})$. -/
@[expose] def dirichletLinearMapOfResolvent (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    (hsurj : Function.Surjective Γ) (μ : ℝ) (hμ : μ ∈ (kerOp tildeA Γ).resolventSet) :
    Y →ₗ[ℝ] tildeA.domain :=
  (eigenSubmodule tildeA μ).subtype.comp
    (LinearEquiv.ofBijective (Γ.domRestrict (eigenSubmodule tildeA μ))
      (bijective_gamma_domRestrict_eigenSubmodule_of_mem_resolventSet
        tildeA Γ hsurj hμ)).symm.toLinearMap

@[simp]
theorem gamma_dirichletLinearMapOfResolvent (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    (hsurj : Function.Surjective Γ) (μ : ℝ) (hμ : μ ∈ (kerOp tildeA Γ).resolventSet) (y : Y) :
    Γ (dirichletLinearMapOfResolvent tildeA Γ hsurj μ hμ y) = y := by
  dsimp [dirichletLinearMapOfResolvent]
  exact LinearEquiv.apply_symm_apply
    (LinearEquiv.ofBijective (Γ.domRestrict (eigenSubmodule tildeA μ))
      (bijective_gamma_domRestrict_eigenSubmodule_of_mem_resolventSet tildeA Γ hsurj hμ)) y

@[simp]
theorem tildeA_dirichletLinearMapOfResolvent (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    (hsurj : Function.Surjective Γ) (μ : ℝ) (hμ : μ ∈ (kerOp tildeA Γ).resolventSet) (y : Y) :
    tildeA (dirichletLinearMapOfResolvent tildeA Γ hsurj μ hμ y) =
      μ • (dirichletLinearMapOfResolvent tildeA Γ hsurj μ hμ y : X) :=
  ((LinearEquiv.ofBijective (Γ.domRestrict (eigenSubmodule tildeA μ))
    (bijective_gamma_domRestrict_eigenSubmodule_of_mem_resolventSet
      tildeA Γ hsurj hμ)).symm y).2

theorem eq_dirichletLinearMapOfResolvent_of_tildeA_eq_of_gamma_eq
    (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    (hsurj : Function.Surjective Γ) {μ : ℝ} (hμ : μ ∈ (kerOp tildeA Γ).resolventSet)
    {z : tildeA.domain} {y : Y} (heig : tildeA z = μ • (z : X)) (hΓ : Γ z = y) :
    z = dirichletLinearMapOfResolvent tildeA Γ hsurj μ hμ y := by
  let d := dirichletLinearMapOfResolvent tildeA Γ hsurj μ hμ y
  have hker : z - d ∈ LinearMap.ker Γ := by
    rw [LinearMap.mem_ker, map_sub, hΓ, gamma_dirichletLinearMapOfResolvent, sub_self]
  have heig' : z - d ∈ eigenSubmodule tildeA μ := by
    rw [mem_eigenSubmodule_iff, tildeA.map_sub, heig, tildeA_dirichletLinearMapOfResolvent,
      Submodule.coe_sub, smul_sub]
  exact sub_eq_zero.mp <| Submodule.disjoint_def.mp
    (disjoint_ker_eigenSubmodule_of_mem_resolventSet tildeA Γ hμ) (z - d) hker heig'

theorem dirichletLinearMapOfResolvent_sub (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    (hsurj : Function.Surjective Γ) {μ ν : ℝ}
    (hμ : μ ∈ (kerOp tildeA Γ).resolventSet) (hν : ν ∈ (kerOp tildeA Γ).resolventSet)
    (y : Y) :
    (dirichletLinearMapOfResolvent tildeA Γ hsurj μ hμ y : X) -
        (dirichletLinearMapOfResolvent tildeA Γ hsurj ν hν y : X) =
      (ν - μ) • (kerOp tildeA Γ).resolvent μ
        (dirichletLinearMapOfResolvent tildeA Γ hsurj ν hν y : X) := by
  let dμ := dirichletLinearMapOfResolvent tildeA Γ hsurj μ hμ y
  let dν := dirichletLinearMapOfResolvent tildeA Γ hsurj ν hν y
  have hker : (dμ - dν : tildeA.domain) ∈ LinearMap.ker Γ := by
    rw [LinearMap.mem_ker, map_sub, gamma_dirichletLinearMapOfResolvent,
      gamma_dirichletLinearMapOfResolvent, sub_self]
  have hdomA : ((dμ - dν : tildeA.domain) : X) ∈ (kerOp tildeA Γ).domain := by
    rw [mem_kerOp_domain_iff]; exact ⟨(dμ - dν).2, hker⟩
  let w : (kerOp tildeA Γ).domain := ⟨(dμ - dν : tildeA.domain).1, hdomA⟩
  have hgen_w : kerOp tildeA Γ w = μ • (dμ : X) - ν • (dν : X) := by
    rw [kerOp_apply]
    change tildeA (dμ - dν) = _
    rw [tildeA.map_sub, tildeA_dirichletLinearMapOfResolvent, tildeA_dirichletLinearMapOfResolvent]
  have hcalc : μ • (w : X) - kerOp tildeA Γ w = (ν - μ) • (dν : X) := by
    change μ • ((dμ : X) - (dν : X)) - kerOp tildeA Γ w = _
    rw [hgen_w, smul_sub, sub_smul]; abel
  have hres := LinearPMap.resolvent_smul_sub_apply hμ w
  rw [hcalc, map_smul] at hres
  exact hres.symm

theorem dirichletLinearMap_eq_dirichletLinearMapOfResolvent
    (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    {T : StronglyContinuousSemigroup X} (hgen : T.generator = kerOp tildeA Γ)
    (hsurj : Function.Surjective Γ) (μ : ℝ) (hμ : μ ∈ T.generator.resolventSet) :
    dirichletLinearMap tildeA Γ hgen hsurj μ hμ =
      dirichletLinearMapOfResolvent tildeA Γ hsurj μ (hgen ▸ hμ) := by
  ext y
  exact congrArg Subtype.val <|
    eq_dirichletLinearMapOfResolvent_of_tildeA_eq_of_gamma_eq tildeA Γ hsurj (hgen ▸ hμ)
      (tildeA_dirichletLinearMap tildeA Γ hgen hsurj μ hμ y)
      (gamma_dirichletLinearMap tildeA Γ hgen hsurj μ hμ y)

/-- Spectral-parameter function extending `dirichletLinearMapOfResolvent` by `0` outside the
resolvent set of `kerOp tildeA Γ`. -/
def dirichletMapFun (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    (hsurj : Function.Surjective Γ) (μ : ℝ) : Y →ₗ[ℝ] tildeA.domain := by
  classical
  exact if hμ : μ ∈ (kerOp tildeA Γ).resolventSet then
    dirichletLinearMapOfResolvent tildeA Γ hsurj μ hμ
  else 0

@[simp]
theorem dirichletMapFun_of_mem_resolventSet (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    (hsurj : Function.Surjective Γ) {μ : ℝ} (hμ : μ ∈ (kerOp tildeA Γ).resolventSet) :
    dirichletMapFun tildeA Γ hsurj μ =
      dirichletLinearMapOfResolvent tildeA Γ hsurj μ hμ := by
  classical
  simp [dirichletMapFun, hμ]

/-- **Coupled closed-loop operator `(4.1)`**:
$\mathcal{A} := \tilde{A}|_{\ker(G - P)}$ on domain $\{x \in D(\tilde{A}) : G x = P x\}$. -/
@[expose] def coupledOp (tildeA : X →ₗ.[ℝ] X) (G P : tildeA.domain →ₗ[ℝ] Y) : X →ₗ.[ℝ] X :=
  kerOp tildeA (G - P)

theorem coupledOp_def (tildeA : X →ₗ.[ℝ] X) (G P : tildeA.domain →ₗ[ℝ] Y) :
    coupledOp tildeA G P = kerOp tildeA (G - P) := by rfl

theorem mem_coupledOp_domain_iff (tildeA : X →ₗ.[ℝ] X) (G P : tildeA.domain →ₗ[ℝ] Y) {x : X} :
    x ∈ (coupledOp tildeA G P).domain ↔ ∃ hx : x ∈ tildeA.domain, G ⟨x, hx⟩ = P ⟨x, hx⟩ := by
  rw [coupledOp_def, mem_kerOp_domain_iff]
  exact exists_congr fun _ ↦ sub_eq_zero

theorem coupledOp_apply (tildeA : X →ₗ.[ℝ] X) (G P : tildeA.domain →ₗ[ℝ] Y)
    (x : (coupledOp tildeA G P).domain) :
    coupledOp tildeA G P x =
      tildeA ⟨x.1, (mem_coupledOp_domain_iff tildeA G P).mp x.2 |>.1⟩ := by rfl

end ResolventGreiner

section CoupledOperatorAndAssumptions

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

omit [CompleteSpace Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] in
theorem dirichlet_nonneg_of_base {tildeA : X →ₗ.[ℝ] X} {G : tildeA.domain →ₗ[ℝ] Y}
    (hres : IsResolventPositive (kerOp tildeA G)) (hsurj : Function.Surjective G)
    (hD_ev : ∃ μ₂ : ℝ, ∀ μ : ℝ, μ₂ ≤ μ → ∃ hμ : μ ∈ (kerOp tildeA G).resolventSet,
      ∀ y : Y, 0 ≤ y → 0 ≤ (dirichletLinearMapOfResolvent tildeA G hsurj μ hμ y : X))
    {μ : ℝ} (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) :
    ∀ y : Y, 0 ≤ y →
      0 ≤ (dirichletLinearMapOfResolvent tildeA G hsurj μ
        (hres.mem_resolventSet_and_resolvent_nonneg hμ).1 y : X) := by
  intro y hy
  obtain ⟨μ₂, hμ₂⟩ := hD_ev
  let ν : ℝ := max (μ + 1) μ₂
  have hμ_le_ν : μ ≤ ν := by dsimp [ν]; linarith [le_max_left (μ + 1) μ₂]
  obtain ⟨hν_res, hν_pos⟩ := hμ₂ ν (le_max_right _ _)
  obtain ⟨hμ_res, hR_pos⟩ := hres.mem_resolventSet_and_resolvent_nonneg hμ
  have hsub := dirichletLinearMapOfResolvent_sub tildeA G hsurj hμ_res hν_res y
  have heq : (dirichletLinearMapOfResolvent tildeA G hsurj μ hμ_res y : X) =
      (dirichletLinearMapOfResolvent tildeA G hsurj ν hν_res y : X) +
        (ν - μ) • (kerOp tildeA G).resolvent μ
          (dirichletLinearMapOfResolvent tildeA G hsurj ν hν_res y : X) :=
    eq_add_of_sub_eq' hsub
  rw [heq]
  exact add_nonneg (hν_pos y hy)
    (smul_nonneg (sub_nonneg.mpr hμ_le_ν) (hR_pos _ (hν_pos y hy)))

/-- Continuous operator $D_\mu : Y \toL[\mathbb{R}] X$ for $\mu > s(A)$ (Remark 3.1). -/
@[expose] def dirichletCLMOfBase {tildeA : X →ₗ.[ℝ] X} {G : tildeA.domain →ₗ[ℝ] Y}
    (hres : IsResolventPositive (kerOp tildeA G)) (hsurj : Function.Surjective G)
    (hD_ev : ∃ μ₂ : ℝ, ∀ μ : ℝ, μ₂ ≤ μ → ∃ hμ : μ ∈ (kerOp tildeA G).resolventSet,
      ∀ y : Y, 0 ≤ y → 0 ≤ (dirichletLinearMapOfResolvent tildeA G hsurj μ hμ y : X))
    (μ : ℝ) (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) : Y →L[ℝ] X :=
  let hμ_res := (hres.mem_resolventSet_and_resolvent_nonneg hμ).1
  { toLinearMap := tildeA.domain.subtype.comp
      (dirichletLinearMapOfResolvent tildeA G hsurj μ hμ_res)
    cont := LinearMap.continuous_of_nonneg
      (tildeA.domain.subtype.comp (dirichletLinearMapOfResolvent tildeA G hsurj μ hμ_res))
      fun y hy ↦ dirichlet_nonneg_of_base hres hsurj hD_ev hμ y hy }

@[simp, grind =]
theorem dirichletCLMOfBase_apply {tildeA : X →ₗ.[ℝ] X} {G : tildeA.domain →ₗ[ℝ] Y}
    (hres : IsResolventPositive (kerOp tildeA G)) (hsurj : Function.Surjective G)
    (hD_ev : ∃ μ₂ : ℝ, ∀ μ : ℝ, μ₂ ≤ μ → ∃ hμ : μ ∈ (kerOp tildeA G).resolventSet,
      ∀ y : Y, 0 ≤ y → 0 ≤ (dirichletLinearMapOfResolvent tildeA G hsurj μ hμ y : X))
    (μ : ℝ) (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) (y : Y) :
    dirichletCLMOfBase hres hsurj hD_ev μ hμ y =
      (dirichletLinearMapOfResolvent tildeA G hsurj μ
        (hres.mem_resolventSet_and_resolvent_nonneg hμ).1 y : X) := by rfl

/-- Continuous positive feedback operator $P D_\mu \in \mathcal{L}(Y)$ for $\mu > s(A)$
(Remark 3.1). -/
@[expose] def pdCLMOfBase {tildeA : X →ₗ.[ℝ] X} {G P : tildeA.domain →ₗ[ℝ] Y}
    (hres : IsResolventPositive (kerOp tildeA G)) (hsurj : Function.Surjective G)
    (hD_ev : ∃ μ₂ : ℝ, ∀ μ : ℝ, μ₂ ≤ μ → ∃ hμ : μ ∈ (kerOp tildeA G).resolventSet,
      ∀ y : Y, 0 ≤ y → 0 ≤ (dirichletLinearMapOfResolvent tildeA G hsurj μ hμ y : X))
    (hP : ∀ z : tildeA.domain, 0 ≤ (z : X) → 0 ≤ P z)
    (μ : ℝ) (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) : Y →L[ℝ] Y :=
  let hμ_res := (hres.mem_resolventSet_and_resolvent_nonneg hμ).1
  { toLinearMap := P.comp (dirichletLinearMapOfResolvent tildeA G hsurj μ hμ_res)
    cont := LinearMap.continuous_of_nonneg
      (P.comp (dirichletLinearMapOfResolvent tildeA G hsurj μ hμ_res))
      fun y hy ↦ hP _ (dirichlet_nonneg_of_base hres hsurj hD_ev hμ y hy) }

@[simp, grind =]
theorem pdCLMOfBase_apply {tildeA : X →ₗ.[ℝ] X} {G P : tildeA.domain →ₗ[ℝ] Y}
    (hres : IsResolventPositive (kerOp tildeA G)) (hsurj : Function.Surjective G)
    (hD_ev : ∃ μ₂ : ℝ, ∀ μ : ℝ, μ₂ ≤ μ → ∃ hμ : μ ∈ (kerOp tildeA G).resolventSet,
      ∀ y : Y, 0 ≤ y → 0 ≤ (dirichletLinearMapOfResolvent tildeA G hsurj μ hμ y : X))
    (hP : ∀ z : tildeA.domain, 0 ≤ (z : X) → 0 ≤ P z)
    (μ : ℝ) (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) (y : Y) :
    pdCLMOfBase hres hsurj hD_ev hP μ hμ y =
      P (dirichletLinearMapOfResolvent tildeA G hsurj μ
        (hres.mem_resolventSet_and_resolvent_nonneg hμ).1 y) := by rfl

/-- **Standing Assumptions `(A1)`–`(A4)` of Theorem 3.1**:
- `(A1)`: $A := \tilde{A}|_{\ker G}$ is densely defined, resolvent positive, and satisfies the
  Arendt cone resolvent lower bound $\|R(\lambda_0, A) x\| \ge c \|x\|$ at some
  $\lambda_0 > s(A)$.
- `(A2)`: $G$ is surjective and $D_\lambda \ge 0$ for all sufficiently large
  $\lambda \in \mathbb{R}$.
- `(A3)`: $P \ge 0$ and $r(P D_{\lambda_1}) < 1$ for some $\lambda_1 > s(A)$.
- `(A4)`: $P D_\lambda y \to 0$ weakly in $Y$ as $\lambda \to +\infty$ for all $y \in Y$. -/
structure BoundaryCouplingAssumptions (tildeA : X →ₗ.[ℝ] X) (G P : tildeA.domain →ₗ[ℝ] Y) :
    Prop where
  dense_ker : Dense ((kerOp tildeA G).domain : Set X)
  resolventPositive_ker : IsResolventPositive (kerOp tildeA G)
  resolvent_lower_bound : ∃ (lambda0 c : ℝ),
    spectralBound (kerOp tildeA G) < (lambda0 : EReal) ∧ 0 < c ∧
      ∀ x : X, 0 ≤ x → c * ‖x‖ ≤ ‖(kerOp tildeA G).resolvent lambda0 x‖
  surjective_G : Function.Surjective G
  dirichlet_nonneg_eventually : ∃ μ₂ : ℝ, ∀ μ : ℝ, μ₂ ≤ μ →
    ∃ hμ : μ ∈ (kerOp tildeA G).resolventSet,
      ∀ y : Y, 0 ≤ y → 0 ≤ (dirichletLinearMapOfResolvent tildeA G surjective_G μ hμ y : X)
  P_nonneg : ∀ z : tildeA.domain, 0 ≤ (z : X) → 0 ≤ P z
  gelfandRadius_PD_lt_one : ∃ (lambda1 : ℝ)
    (hlam1 : spectralBound (kerOp tildeA G) < (lambda1 : EReal)),
      gelfandRadius (pdCLMOfBase resolventPositive_ker surjective_G dirichlet_nonneg_eventually
        P_nonneg lambda1 hlam1) < 1
  weak_tendsto_PD_zero : ∀ (y : Y) (y' : StrongDual ℝ Y),
    Tendsto (fun μ : ℝ ↦ y' (P (dirichletMapFun tildeA G surjective_G μ y))) atTop (𝓝 0)

namespace BoundaryCouplingAssumptions

variable {tildeA : X →ₗ.[ℝ] X} {G P : tildeA.domain →ₗ[ℝ] Y}
  (hca : BoundaryCouplingAssumptions tildeA G P)

/-- Chosen resolvent lower-bound parameter $\lambda_0 > s(A)$ from `(A1)`. -/
def lambda0 : ℝ := hca.resolvent_lower_bound.choose

/-- Positive lower-bound constant $c > 0$ at $\lambda_0$ from `(A1)`. -/
def resolventLowerConst : ℝ := hca.resolvent_lower_bound.choose_spec.choose

theorem spectralBound_lt_lambda0 :
    spectralBound (kerOp tildeA G) < (hca.lambda0 : EReal) :=
  hca.resolvent_lower_bound.choose_spec.choose_spec.1

theorem resolventLowerConst_pos : 0 < hca.resolventLowerConst :=
  hca.resolvent_lower_bound.choose_spec.choose_spec.2.1

theorem resolvent_lower_bound_lambda0 :
    ∀ x : X, 0 ≤ x →
      hca.resolventLowerConst * ‖x‖ ≤ ‖(kerOp tildeA G).resolvent hca.lambda0 x‖ :=
  hca.resolvent_lower_bound.choose_spec.choose_spec.2.2

/-- Chosen small-gain parameter $\lambda_1 > s(A)$ from `(A3)`. -/
def lambda1 : ℝ := hca.gelfandRadius_PD_lt_one.choose

theorem spectralBound_lt_lambda1 :
    spectralBound (kerOp tildeA G) < (hca.lambda1 : EReal) :=
  hca.gelfandRadius_PD_lt_one.choose_spec.choose

theorem uncoupled_exists (hca : BoundaryCouplingAssumptions tildeA G P) :
    ∃ T : StronglyContinuousSemigroup X,
      T.generator = kerOp tildeA G ∧ T.IsPositive ∧
      (T.growthBound : EReal) = spectralBound (kerOp tildeA G) ∧
      HasSpectrumDeterminedGrowth T ∧
      ∀ S : StronglyContinuousSemigroup X, S.generator = kerOp tildeA G → S = T :=
  arendt_positive_semigroup_of_isResolventPositive_lower_bound hca.dense_ker
    hca.resolventPositive_ker hca.spectralBound_lt_lambda0 hca.resolventLowerConst_pos
    hca.resolvent_lower_bound_lambda0

/-- Positive `C₀`-semigroup $T$ generated by $A = \tilde{A}|_{\ker G}$ via Arendt's theorem. -/
def uncoupledSemigroup : StronglyContinuousSemigroup X := hca.uncoupled_exists.choose

theorem uncoupledSemigroup_generator :
    hca.uncoupledSemigroup.generator = kerOp tildeA G :=
  hca.uncoupled_exists.choose_spec.1

theorem uncoupledSemigroup_isPositive : hca.uncoupledSemigroup.IsPositive :=
  hca.uncoupled_exists.choose_spec.2.1

theorem uncoupledSemigroup_growthBound :
    (hca.uncoupledSemigroup.growthBound : EReal) = spectralBound (kerOp tildeA G) :=
  hca.uncoupled_exists.choose_spec.2.2.1

theorem uncoupledSemigroup_hasSpectrumDeterminedGrowth :
    HasSpectrumDeterminedGrowth hca.uncoupledSemigroup :=
  hca.uncoupled_exists.choose_spec.2.2.2.1

theorem uncoupledSemigroup_eq {S : StronglyContinuousSemigroup X}
    (hS : S.generator = kerOp tildeA G) : S = hca.uncoupledSemigroup :=
  hca.uncoupled_exists.choose_spec.2.2.2.2 S hS

theorem mem_resolventSet_kerOp (hca : BoundaryCouplingAssumptions tildeA G P)
    {μ : ℝ} (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) :
    μ ∈ (kerOp tildeA G).resolventSet :=
  (hca.resolventPositive_ker.mem_resolventSet_and_resolvent_nonneg hμ).1

theorem mem_resolventSet_uncoupled {μ : ℝ} (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) :
    μ ∈ hca.uncoupledSemigroup.generator.resolventSet :=
  hca.uncoupledSemigroup_generator.symm ▸ hca.mem_resolventSet_kerOp hμ

theorem resolvent_kerOp_nonneg (hca : BoundaryCouplingAssumptions tildeA G P)
    {μ : ℝ} (hμ : spectralBound (kerOp tildeA G) < (μ : EReal))
    {x : X} (hx : 0 ≤ x) : 0 ≤ (kerOp tildeA G).resolvent μ x :=
  (hca.resolventPositive_ker.mem_resolventSet_and_resolvent_nonneg hμ).2 x hx

/-- Bounded Dirichlet operator $D_\mu \in \mathcal{L}(Y, X)$ for $\mu > s(A)$. -/
@[expose] def dirichletCLM (μ : ℝ) (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) :
    Y →L[ℝ] X :=
  dirichletCLMOfBase hca.resolventPositive_ker hca.surjective_G hca.dirichlet_nonneg_eventually μ hμ

@[simp, grind =]
theorem dirichletCLM_apply (μ : ℝ) (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) (y : Y) :
    hca.dirichletCLM μ hμ y =
      (dirichletLinearMapOfResolvent tildeA G hca.surjective_G μ
        (hca.mem_resolventSet_kerOp hμ) y : X) := by rfl

/-- Positivity of $D_\mu$ for all $\mu > s(A)$ (Remark 3.1). -/
theorem dirichletCLM_nonneg {μ : ℝ} (hμ : spectralBound (kerOp tildeA G) < (μ : EReal))
    {y : Y} (hy : 0 ≤ y) : 0 ≤ hca.dirichletCLM μ hμ y :=
  dirichlet_nonneg_of_base hca.resolventPositive_ker hca.surjective_G
    hca.dirichlet_nonneg_eventually hμ y hy

/-- Antitone monotonicity of $(D_\mu)_{\mu > s(A)}$ on $Y_+$ (Remark 3.1). -/
theorem dirichletCLM_antitone {μ ν : ℝ} (hμ : spectralBound (kerOp tildeA G) < (μ : EReal))
    (hμν : μ ≤ ν) {y : Y} (hy : 0 ≤ y) :
    0 ≤ hca.dirichletCLM ν (lt_of_lt_of_le hμ (EReal.coe_le_coe_iff.mpr hμν)) y ∧
      hca.dirichletCLM ν (lt_of_lt_of_le hμ (EReal.coe_le_coe_iff.mpr hμν)) y ≤
        hca.dirichletCLM μ hμ y := by
  have hν := lt_of_lt_of_le hμ (EReal.coe_le_coe_iff.mpr hμν)
  refine ⟨hca.dirichletCLM_nonneg hν hy, ?_⟩
  rw [← sub_nonneg, dirichletCLM_apply, dirichletCLM_apply,
    dirichletLinearMapOfResolvent_sub tildeA G hca.surjective_G
      (hca.mem_resolventSet_kerOp hμ) (hca.mem_resolventSet_kerOp hν) y]
  exact smul_nonneg (sub_nonneg.mpr hμν)
    (hca.resolvent_kerOp_nonneg hμ (hca.dirichletCLM_nonneg hν hy))

theorem cont_dirichlet_lambda0 :
    Continuous (fun y : Y ↦ (dirichletLinearMap tildeA G hca.uncoupledSemigroup_generator
      hca.surjective_G hca.lambda0
      (hca.mem_resolventSet_uncoupled hca.spectralBound_lt_lambda0) y : X)) :=
  continuous_dirichletLinearMap_of_nonneg tildeA G hca.uncoupledSemigroup_generator
    hca.surjective_G (hca.mem_resolventSet_uncoupled hca.spectralBound_lt_lambda0) fun _ hy ↦ by
      simpa [dirichletLinearMap_eq_dirichletLinearMapOfResolvent] using
        hca.dirichletCLM_nonneg hca.spectralBound_lt_lambda0 hy

theorem dirichletCLM_eq_greinerDirichletCLM
    (μ : ℝ) (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) :
    hca.dirichletCLM μ hμ =
      Papers.arxiv_2604_11031.dirichletCLM tildeA G hca.uncoupledSemigroup_generator
        hca.surjective_G (hca.mem_resolventSet_uncoupled hca.spectralBound_lt_lambda0)
        hca.cont_dirichlet_lambda0 μ (hca.mem_resolventSet_uncoupled hμ) := by
  ext y; simp [dirichletLinearMap_eq_dirichletLinearMapOfResolvent]

/-- Boundary control operator $B \in \mathcal{L}(Y, X_{-1, A})$ associated with $(A, G)$. -/
@[expose] def boundaryControlOp : Y →L[ℝ] ExtrapolationSpace hca.uncoupledSemigroup :=
  Papers.arxiv_2604_11031.boundaryControlOp tildeA G hca.uncoupledSemigroup_generator
    hca.surjective_G (hca.mem_resolventSet_uncoupled hca.spectralBound_lt_lambda0)
    hca.cont_dirichlet_lambda0

theorem resolventEquiv_comp_boundaryControlOp
    (μ : ℝ) (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) :
    (ExtrapolationSpace.resolventEquiv hca.uncoupledSemigroup μ
      (hca.mem_resolventSet_uncoupled hμ)).toContinuousLinearMap.comp hca.boundaryControlOp =
      hca.dirichletCLM μ hμ := by
  rw [boundaryControlOp, Papers.arxiv_2604_11031.resolventEquiv_comp_boundaryControlOp,
    hca.dirichletCLM_eq_greinerDirichletCLM μ hμ]

/-- Positivity of $B$ into `ExtrapolationSpace.nonnegCone uncoupledSemigroup` (Remark 3.1). -/
theorem boundaryControlOp_mem_nonnegCone {y : Y} (hy : 0 ≤ y) :
    hca.boundaryControlOp y ∈ ExtrapolationSpace.nonnegCone hca.uncoupledSemigroup := by
  rw [ExtrapolationSpace.mem_nonnegCone_iff_forall_resolventEquiv_nonneg
    hca.uncoupledSemigroup isClosed_Ici hca.uncoupledSemigroup_isPositive
    hca.uncoupledSemigroup.canonicalGrowthBound]
  intro μ hμ
  have hω : spectralBound (kerOp tildeA G) < (μ : EReal) := by
    have h1 : (hca.uncoupledSemigroup.growthBound : EReal) ≤
        (hca.uncoupledSemigroup.canonicalGrowthOmega : EReal) :=
      StronglyContinuousSemigroup.growthBound_le_of_hasGrowthBound
        hca.uncoupledSemigroup.canonicalGrowthBound
    rw [hca.uncoupledSemigroup_growthBound] at h1
    exact lt_of_le_of_lt h1 (EReal.coe_lt_coe_iff.mpr hμ)
  have hres := congrArg (fun L : Y →L[ℝ] X ↦ L y)
    (hca.resolventEquiv_comp_boundaryControlOp μ hω)
  change ExtrapolationSpace.resolventEquiv hca.uncoupledSemigroup μ
      (hca.mem_resolventSet_uncoupled hω) (hca.boundaryControlOp y) =
    hca.dirichletCLM μ hω y at hres
  exact hres ▸ hca.dirichletCLM_nonneg hω hy

/-- Bounded positive feedback operator $P D_\mu \in \mathcal{L}(Y)$ for $\mu > s(A)$. -/
@[expose] def pdCLM (μ : ℝ) (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) : Y →L[ℝ] Y :=
  pdCLMOfBase hca.resolventPositive_ker hca.surjective_G hca.dirichlet_nonneg_eventually
    hca.P_nonneg μ hμ

@[simp, grind =]
theorem pdCLM_apply (μ : ℝ) (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) (y : Y) :
    hca.pdCLM μ hμ y =
      P (dirichletLinearMapOfResolvent tildeA G hca.surjective_G μ
        (hca.mem_resolventSet_kerOp hμ) y) := by rfl

theorem pdCLM_nonneg {μ : ℝ} (hμ : spectralBound (kerOp tildeA G) < (μ : EReal))
    {y : Y} (hy : 0 ≤ y) : 0 ≤ hca.pdCLM μ hμ y :=
  hca.P_nonneg _ (hca.dirichletCLM_nonneg hμ hy)

theorem pdCLM_antitone {μ ν : ℝ} (hμ : spectralBound (kerOp tildeA G) < (μ : EReal))
    (hμν : μ ≤ ν) {y : Y} (hy : 0 ≤ y) :
    0 ≤ hca.pdCLM ν (lt_of_lt_of_le hμ (EReal.coe_le_coe_iff.mpr hμν)) y ∧
      hca.pdCLM ν (lt_of_lt_of_le hμ (EReal.coe_le_coe_iff.mpr hμν)) y ≤ hca.pdCLM μ hμ y := by
  have hν := lt_of_lt_of_le hμ (EReal.coe_le_coe_iff.mpr hμν)
  refine ⟨hca.pdCLM_nonneg hν hy, ?_⟩
  rw [← sub_nonneg, pdCLM_apply, pdCLM_apply, ← P.map_sub]
  exact hca.P_nonneg _
    (by rw [Submodule.coe_sub, sub_nonneg]; exact (hca.dirichletCLM_antitone hμ hμν hy).2)

theorem gelfandRadius_pdCLM_lambda1_lt_one :
    gelfandRadius (hca.pdCLM hca.lambda1 hca.spectralBound_lt_lambda1) < 1 :=
  hca.gelfandRadius_PD_lt_one.choose_spec.choose_spec

theorem gelfandRadius_pdCLM_lt_one_of_le {μ : ℝ} (hμ : hca.lambda1 ≤ μ) :
    gelfandRadius (hca.pdCLM μ (lt_of_lt_of_le hca.spectralBound_lt_lambda1
      (EReal.coe_le_coe_iff.mpr hμ))) < 1 :=
  (gelfandRadius_mono_of_nonneg (fun _ hy ↦ hca.pdCLM_nonneg _ hy)
    fun _ hy ↦ (hca.pdCLM_antitone hca.spectralBound_lt_lambda1 hμ hy).2).trans_lt
      hca.gelfandRadius_pdCLM_lambda1_lt_one

/-- Bounded operator $P R(\mu, A) \in \mathcal{L}(X, Y)$ for $\mu > s(A)$. -/
@[expose] def prCLM (μ : ℝ) (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) : X →L[ℝ] Y :=
  let hμ_res := hca.mem_resolventSet_kerOp hμ
  let R_toDom : X →ₗ[ℝ] tildeA.domain :=
    { toFun := fun x ↦ ⟨(kerOp tildeA G).resolvent μ x,
        (mem_kerOp_domain_iff tildeA G).mp (LinearPMap.resolvent_mem_domain hμ_res x) |>.1⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext ((kerOp tildeA G).resolvent μ |>.map_add x₁ x₂)
      map_smul' := fun c x ↦ Subtype.ext ((kerOp tildeA G).resolvent μ |>.map_smul c x) }
  { toLinearMap := P.comp R_toDom
    cont := LinearMap.continuous_of_nonneg (P.comp R_toDom) fun _ hx ↦
      hca.P_nonneg _ (hca.resolvent_kerOp_nonneg hμ hx) }

@[simp, grind =]
theorem prCLM_apply (μ : ℝ) (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) (x : X) :
    hca.prCLM μ hμ x = P ⟨(kerOp tildeA G).resolvent μ x,
      (mem_kerOp_domain_iff tildeA G).mp
        (LinearPMap.resolvent_mem_domain (hca.mem_resolventSet_kerOp hμ) x) |>.1⟩ := by rfl

theorem prCLM_nonneg {μ : ℝ} (hμ : spectralBound (kerOp tildeA G) < (μ : EReal))
    {x : X} (hx : 0 ≤ x) : 0 ≤ hca.prCLM μ hμ x :=
  hca.P_nonneg _ (hca.resolvent_kerOp_nonneg hμ hx)

end BoundaryCouplingAssumptions

section CheckOp

theorem checkOp_zero_mem {tildeA : X →ₗ.[ℝ] X} {G P : tildeA.domain →ₗ[ℝ] Y}
    (hca : BoundaryCouplingAssumptions tildeA G P) :
    ∃ hx : (0 : X) ∈ tildeA.domain,
      extrapolatedGeneratorCLM hca.uncoupledSemigroup 0 +
          hca.boundaryControlOp (P ⟨0, hx⟩) ∈
        Set.range (ExtrapolationSpace.embed hca.uncoupledSemigroup) :=
  ⟨tildeA.domain.zero_mem, 0, by
    simp [show (⟨0, tildeA.domain.zero_mem⟩ : tildeA.domain) = 0 from rfl]⟩

theorem checkOp_add_mem {tildeA : X →ₗ.[ℝ] X} {G P : tildeA.domain →ₗ[ℝ] Y}
    (hca : BoundaryCouplingAssumptions tildeA G P) {x₁ x₂ : X}
    (hx₁_mem : ∃ hx : x₁ ∈ tildeA.domain,
      extrapolatedGeneratorCLM hca.uncoupledSemigroup x₁ +
          hca.boundaryControlOp (P ⟨x₁, hx⟩) ∈
        Set.range (ExtrapolationSpace.embed hca.uncoupledSemigroup))
    (hx₂_mem : ∃ hx : x₂ ∈ tildeA.domain,
      extrapolatedGeneratorCLM hca.uncoupledSemigroup x₂ +
          hca.boundaryControlOp (P ⟨x₂, hx⟩) ∈
        Set.range (ExtrapolationSpace.embed hca.uncoupledSemigroup)) :
    ∃ hx : x₁ + x₂ ∈ tildeA.domain,
      extrapolatedGeneratorCLM hca.uncoupledSemigroup (x₁ + x₂) +
          hca.boundaryControlOp (P ⟨x₁ + x₂, hx⟩) ∈
        Set.range (ExtrapolationSpace.embed hca.uncoupledSemigroup) := by
  obtain ⟨hx₁, w₁, hw₁⟩ := hx₁_mem
  obtain ⟨hx₂, w₂, hw₂⟩ := hx₂_mem
  refine ⟨tildeA.domain.add_mem hx₁ hx₂, w₁ + w₂, ?_⟩
  have hsub : (⟨x₁ + x₂, tildeA.domain.add_mem hx₁ hx₂⟩ : tildeA.domain) =
      ⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩ := Subtype.ext rfl
  rw [hsub, P.map_add, (extrapolatedGeneratorCLM hca.uncoupledSemigroup).map_add,
    hca.boundaryControlOp.map_add, (ExtrapolationSpace.embed hca.uncoupledSemigroup).map_add]
  calc ExtrapolationSpace.embed hca.uncoupledSemigroup w₁ +
          ExtrapolationSpace.embed hca.uncoupledSemigroup w₂
      = (extrapolatedGeneratorCLM hca.uncoupledSemigroup x₁ +
            hca.boundaryControlOp (P ⟨x₁, hx₁⟩)) +
          (extrapolatedGeneratorCLM hca.uncoupledSemigroup x₂ +
            hca.boundaryControlOp (P ⟨x₂, hx₂⟩)) := by rw [hw₁, hw₂]
    _ = extrapolatedGeneratorCLM hca.uncoupledSemigroup x₁ +
          extrapolatedGeneratorCLM hca.uncoupledSemigroup x₂ +
          (hca.boundaryControlOp (P ⟨x₁, hx₁⟩) +
            hca.boundaryControlOp (P ⟨x₂, hx₂⟩)) := by abel

theorem checkOp_smul_mem {tildeA : X →ₗ.[ℝ] X} {G P : tildeA.domain →ₗ[ℝ] Y}
    (hca : BoundaryCouplingAssumptions tildeA G P) (c : ℝ) {x : X}
    (hx_mem : ∃ hx : x ∈ tildeA.domain,
      extrapolatedGeneratorCLM hca.uncoupledSemigroup x +
          hca.boundaryControlOp (P ⟨x, hx⟩) ∈
        Set.range (ExtrapolationSpace.embed hca.uncoupledSemigroup)) :
    ∃ hx : c • x ∈ tildeA.domain,
      extrapolatedGeneratorCLM hca.uncoupledSemigroup (c • x) +
          hca.boundaryControlOp (P ⟨c • x, hx⟩) ∈
        Set.range (ExtrapolationSpace.embed hca.uncoupledSemigroup) := by
  obtain ⟨hx, w, hw⟩ := hx_mem
  refine ⟨tildeA.domain.smul_mem c hx, c • w, ?_⟩
  have hsub : (⟨c • x, tildeA.domain.smul_mem c hx⟩ : tildeA.domain) =
      c • ⟨x, hx⟩ := Subtype.ext rfl
  rw [hsub, P.map_smul, (extrapolatedGeneratorCLM hca.uncoupledSemigroup).map_smul,
    hca.boundaryControlOp.map_smul, (ExtrapolationSpace.embed hca.uncoupledSemigroup).map_smul,
    ← smul_add, hw]

/-- **Extrapolated coupled operator `(3.3)`**:
$\check{\mathcal{A}} x := (A_{-1} + B P) x$ on
$D(\check{\mathcal{A}}) := \{x \in D(\tilde{A}) : (A_{-1} + B P) x \in X\}$. -/
@[expose] def checkOp {tildeA : X →ₗ.[ℝ] X} {G P : tildeA.domain →ₗ[ℝ] Y}
    (hca : BoundaryCouplingAssumptions tildeA G P) : X →ₗ.[ℝ] X where
  domain :=
    { carrier := {x : X | ∃ hx : x ∈ tildeA.domain,
        extrapolatedGeneratorCLM hca.uncoupledSemigroup x +
          hca.boundaryControlOp (P ⟨x, hx⟩) ∈
          Set.range (ExtrapolationSpace.embed hca.uncoupledSemigroup)}
      zero_mem' := checkOp_zero_mem hca
      add_mem' := fun hx₁ hx₂ ↦ checkOp_add_mem hca hx₁ hx₂
      smul_mem' := fun c _ hx ↦ checkOp_smul_mem hca c hx }
  toFun :=
    { toFun := fun x ↦ x.2.choose_spec.choose
      map_add' := fun x₁ x₂ ↦ by
        apply ExtrapolationSpace.embed_injective hca.uncoupledSemigroup
        have hsub : (⟨(x₁ + x₂).1, (x₁ + x₂).2.choose⟩ : tildeA.domain) =
            ⟨x₁.1, x₁.2.choose⟩ + ⟨x₂.1, x₂.2.choose⟩ := Subtype.ext rfl
        calc ExtrapolationSpace.embed hca.uncoupledSemigroup (x₁ + x₂).2.choose_spec.choose
            = extrapolatedGeneratorCLM hca.uncoupledSemigroup (x₁ + x₂).1 +
                hca.boundaryControlOp (P ⟨(x₁ + x₂).1, (x₁ + x₂).2.choose⟩) :=
              (x₁ + x₂).2.choose_spec.choose_spec
          _ = (extrapolatedGeneratorCLM hca.uncoupledSemigroup x₁.1 +
                  extrapolatedGeneratorCLM hca.uncoupledSemigroup x₂.1) +
                (hca.boundaryControlOp (P ⟨x₁.1, x₁.2.choose⟩) +
                  hca.boundaryControlOp (P ⟨x₂.1, x₂.2.choose⟩)) := by
              rw [hsub, P.map_add, Submodule.coe_add,
                (extrapolatedGeneratorCLM hca.uncoupledSemigroup).map_add,
                hca.boundaryControlOp.map_add]
          _ = (extrapolatedGeneratorCLM hca.uncoupledSemigroup x₁.1 +
                  hca.boundaryControlOp (P ⟨x₁.1, x₁.2.choose⟩)) +
                (extrapolatedGeneratorCLM hca.uncoupledSemigroup x₂.1 +
                  hca.boundaryControlOp (P ⟨x₂.1, x₂.2.choose⟩)) := by abel
          _ = ExtrapolationSpace.embed hca.uncoupledSemigroup x₁.2.choose_spec.choose +
                ExtrapolationSpace.embed hca.uncoupledSemigroup x₂.2.choose_spec.choose :=
              congrArg₂ (· + ·) x₁.2.choose_spec.choose_spec.symm
                x₂.2.choose_spec.choose_spec.symm
          _ = ExtrapolationSpace.embed hca.uncoupledSemigroup
                (x₁.2.choose_spec.choose + x₂.2.choose_spec.choose) :=
              ((ExtrapolationSpace.embed hca.uncoupledSemigroup).map_add _ _).symm
      map_smul' := fun c x ↦ by
        apply ExtrapolationSpace.embed_injective hca.uncoupledSemigroup
        have hsub : (⟨(c • x).1, (c • x).2.choose⟩ : tildeA.domain) =
            c • ⟨x.1, x.2.choose⟩ := Subtype.ext rfl
        rw [RingHom.id_apply]
        calc ExtrapolationSpace.embed hca.uncoupledSemigroup (c • x).2.choose_spec.choose
            = extrapolatedGeneratorCLM hca.uncoupledSemigroup (c • x).1 +
                hca.boundaryControlOp (P ⟨(c • x).1, (c • x).2.choose⟩) :=
              (c • x).2.choose_spec.choose_spec
          _ = c • (extrapolatedGeneratorCLM hca.uncoupledSemigroup x.1 +
                  hca.boundaryControlOp (P ⟨x.1, x.2.choose⟩)) := by
              rw [hsub, P.map_smul, Submodule.coe_smul_of_tower,
                (extrapolatedGeneratorCLM hca.uncoupledSemigroup).map_smul,
                hca.boundaryControlOp.map_smul, smul_add]
          _ = c • ExtrapolationSpace.embed hca.uncoupledSemigroup x.2.choose_spec.choose :=
              congrArg (c • ·) x.2.choose_spec.choose_spec.symm
          _ = ExtrapolationSpace.embed hca.uncoupledSemigroup (c • x.2.choose_spec.choose) :=
              ((ExtrapolationSpace.embed hca.uncoupledSemigroup).map_smul _ _).symm }

theorem checkOp_embed_apply {tildeA : X →ₗ.[ℝ] X} {G P : tildeA.domain →ₗ[ℝ] Y}
    (hca : BoundaryCouplingAssumptions tildeA G P) (x : (checkOp hca).domain) :
    ExtrapolationSpace.embed hca.uncoupledSemigroup (checkOp hca x) =
      extrapolatedGeneratorCLM hca.uncoupledSemigroup (x : X) +
        hca.boundaryControlOp (P ⟨x.1, x.2.choose⟩) :=
  (x.2.choose_spec.choose_spec :
    ExtrapolationSpace.embed hca.uncoupledSemigroup (checkOp hca x) = _)

/-- Operator identity $\check{\mathcal{A}} = \mathcal{A}$ (`(4.15)`). -/
theorem checkOp_eq_coupledOp {tildeA : X →ₗ.[ℝ] X} {G P : tildeA.domain →ₗ[ℝ] Y}
    (hca : BoundaryCouplingAssumptions tildeA G P) :
    checkOp hca = coupledOp tildeA G P := by
  have hrep : ∀ z : tildeA.domain,
      ExtrapolationSpace.embed hca.uncoupledSemigroup (tildeA z) =
        extrapolatedGeneratorCLM hca.uncoupledSemigroup (z : X) +
          hca.boundaryControlOp (G z) := fun z ↦ by
    simpa only [BoundaryCouplingAssumptions.boundaryControlOp] using
      embed_tildeA_eq_add_boundaryControlOp tildeA G hca.uncoupledSemigroup_generator
        hca.surjective_G (hca.mem_resolventSet_uncoupled hca.spectralBound_lt_lambda0)
        hca.cont_dirichlet_lambda0 z
  refine LinearPMap.ext ?_ ?_
  · ext x; rw [mem_coupledOp_domain_iff]
    constructor
    · rintro ⟨hx, w, hw⟩
      refine ⟨hx, sub_eq_zero.mp ?_⟩
      exact eq_zero_of_boundaryControlOp_mem_range_embed tildeA G hca.uncoupledSemigroup_generator
        hca.surjective_G (hca.mem_resolventSet_uncoupled hca.spectralBound_lt_lambda0)
        hca.cont_dirichlet_lambda0
        ⟨tildeA ⟨x, hx⟩ - w, by
          rw [map_sub, map_sub, hrep ⟨x, hx⟩, hw]
          change (extrapolatedGeneratorCLM hca.uncoupledSemigroup x +
              hca.boundaryControlOp (G ⟨x, hx⟩)) -
            (extrapolatedGeneratorCLM hca.uncoupledSemigroup x +
              hca.boundaryControlOp (P ⟨x, hx⟩)) =
            hca.boundaryControlOp (G ⟨x, hx⟩) - hca.boundaryControlOp (P ⟨x, hx⟩)
          abel⟩
    · rintro ⟨hx, hGP⟩; exact ⟨hx, tildeA ⟨x, hx⟩, by rw [hrep ⟨x, hx⟩, hGP]⟩
  · intro x hx₁ hx₂
    apply ExtrapolationSpace.embed_injective hca.uncoupledSemigroup
    rw [checkOp_embed_apply hca ⟨x, hx₁⟩, coupledOp_apply]
    have hx_sub : (⟨x, hx₁.choose⟩ : tildeA.domain) =
        ⟨x, (mem_coupledOp_domain_iff tildeA G P).mp hx₂ |>.1⟩ := by rfl
    have hGP : G ⟨x, (mem_coupledOp_domain_iff tildeA G P).mp hx₂ |>.1⟩ =
        P ⟨x, (mem_coupledOp_domain_iff tildeA G P).mp hx₂ |>.1⟩ :=
      (mem_coupledOp_domain_iff tildeA G P).mp hx₂ |>.2
    rw [hx_sub, ← hGP, hrep]

end CheckOp

end CoupledOperatorAndAssumptions

end Papers.arxiv_2604_11031

end
