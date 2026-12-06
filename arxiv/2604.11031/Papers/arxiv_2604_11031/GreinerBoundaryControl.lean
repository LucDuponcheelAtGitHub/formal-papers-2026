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

public import Papers.arxiv_2604_11031.ExtrapolatedInputMaps

import PaperLib.Analysis.Normed.BanachLattice.AutomaticContinuity

/-!
# Greiner Boundary Control Systems and Dirichlet Operators

This module formalizes Greiner boundary control systems $(A, B)$ associated with a linear
operator $\tilde{A}$ and boundary trace $\Gamma$: the kernel restriction `kerOp`, eigenspace
decomposition, abstract Dirichlet map `dirichletLinearMap` / `dirichletCLM`, automatic continuity
on Banach lattices, and the boundary control operator `boundaryControlOp` under standard Lean
axioms.

## Main declarations

- **Boundary operator decomposition**: `kerOp`, `eigenSubmodule`,
  `domain_eq_ker_sup_eigenSubmodule`, `disjoint_ker_eigenSubmodule`.
- **Dirichlet and boundary control operators**: `dirichletLinearMap`, `dirichletLinearMap_sub`,
  `dirichletCLM`, `continuous_dirichletLinearMap_of_nonneg`, `boundaryControlOp`,
  `smul_embed_sub_extrapolatedGeneratorCLM_comp_dirichletCLM`,
  `resolventEquiv_comp_boundaryControlOp`, `eq_zero_of_boundaryControlOp_mem_range_embed`,
  `embed_tildeA_eq_add_boundaryControlOp`.

## Source correspondence

Reference: `Yassine_ISS.tex`, Section 2.2 (eqs. `(2.1)`–`(2.5)`) and Remark 3.1.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory TauCeti.Semigroups
open scoped NNReal ENNReal

namespace Papers.arxiv_2604_11031

/-! ### 5. Greiner Boundary Control Systems and Positive Control Admissibility -/

section GreinerBoundaryControl

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [CompleteSpace X] in
theorem kerOp_mem_tildeA_domain {tildeA : X →ₗ.[ℝ] X} {Γ : tildeA.domain →ₗ[ℝ] Y}
    {x : X} (hx : x ∈ (LinearMap.ker Γ).map tildeA.domain.subtype) :
    x ∈ tildeA.domain := by
  obtain ⟨z, _, hzx⟩ := Submodule.mem_map.mp hx
  exact hzx ▸ z.2

/-- Restriction $A := \tilde{A}|_{\ker \Gamma}$ of $\tilde{A} : D(\tilde{A}) \subset X \to X$ to
$\ker \Gamma \le D(\tilde{A})$. -/
@[expose] def kerOp (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y) : X →ₗ.[ℝ] X where
  domain := (LinearMap.ker Γ).map tildeA.domain.subtype
  toFun :=
    { toFun := fun x ↦ tildeA ⟨x.1, kerOp_mem_tildeA_domain x.2⟩
      map_add' := fun x₁ x₂ ↦ by
        have hx : (⟨(x₁ + x₂ : (LinearMap.ker Γ).map tildeA.domain.subtype).1,
            kerOp_mem_tildeA_domain (x₁ + x₂).2⟩ : tildeA.domain) =
            ⟨x₁.1, kerOp_mem_tildeA_domain x₁.2⟩ + ⟨x₂.1, kerOp_mem_tildeA_domain x₂.2⟩ := rfl
        rw [hx, tildeA.map_add]
      map_smul' := fun c x ↦ by
        have hx : (⟨(c • x : (LinearMap.ker Γ).map tildeA.domain.subtype).1,
            kerOp_mem_tildeA_domain (c • x).2⟩ : tildeA.domain) =
            c • ⟨x.1, kerOp_mem_tildeA_domain x.2⟩ := rfl
        rw [hx, tildeA.map_smul, RingHom.id_apply] }

omit [CompleteSpace X] in
theorem mem_kerOp_domain_iff (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y) {x : X} :
    x ∈ (kerOp tildeA Γ).domain ↔ ∃ hx : x ∈ tildeA.domain, Γ ⟨x, hx⟩ = 0 := by
  simp only [kerOp, Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨z, hz, hΓ, hzx⟩ ↦ ⟨hzx ▸ hz, by
    have : (⟨x, hzx ▸ hz⟩ : tildeA.domain) = ⟨z, hz⟩ := Subtype.ext hzx.symm
    rwa [this]⟩, fun ⟨hx, hΓ⟩ ↦ ⟨x, hx, hΓ, rfl⟩⟩

omit [CompleteSpace X] in
theorem kerOp_apply (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    (x : (kerOp tildeA Γ).domain) :
    kerOp tildeA Γ x = tildeA ⟨x.1, (mem_kerOp_domain_iff tildeA Γ).mp x.2 |>.1⟩ := by rfl

/-- The $\lambda$-eigenspace $\ker(\lambda I - \tilde{A}) \le D(\tilde{A})$ viewed inside
`tildeA.domain`. -/
@[expose] def eigenSubmodule (tildeA : X →ₗ.[ℝ] X) (μ : ℝ) : Submodule ℝ tildeA.domain where
  carrier := {z : tildeA.domain | tildeA z = μ • (z : X)}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change tildeA (a + b) = μ • ((a + b : tildeA.domain) : X)
    rw [tildeA.map_add, Submodule.coe_add, smul_add, ha, hb]
  smul_mem' c a ha := by
    change tildeA (c • a) = μ • ((c • a : tildeA.domain) : X)
    rw [tildeA.map_smul, Submodule.coe_smul_of_tower, ha, smul_comm]

omit [CompleteSpace X] in
@[simp, grind =]
theorem mem_eigenSubmodule_iff (tildeA : X →ₗ.[ℝ] X) (μ : ℝ) (z : tildeA.domain) :
    z ∈ eigenSubmodule tildeA μ ↔ tildeA z = μ • (z : X) := Iff.rfl

omit [CompleteSpace X] in
/-- **Greiner Lemma 1.2 (Domain Decomposition `(2.2)`)**: Under `(H1)` and `(H2)`,
`LinearMap.ker Γ` and `eigenSubmodule tildeA μ` are disjoint and span `tildeA.domain`. -/
theorem disjoint_ker_eigenSubmodule (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    {T : StronglyContinuousSemigroup X} (hgen : T.generator = kerOp tildeA Γ)
    {μ : ℝ} (hμ : μ ∈ T.generator.resolventSet) :
    Disjoint (LinearMap.ker Γ) (eigenSubmodule tildeA μ) := by
  rw [Submodule.disjoint_def]
  intro z hz_ker hz_eig
  have hz_domA : (z : X) ∈ T.generator.domain := by
    rw [hgen, mem_kerOp_domain_iff]; exact ⟨z.2, hz_ker⟩
  let w : T.generator.domain := ⟨z.1, hz_domA⟩
  have hgen_w : T.generator w = μ • (w : X) := by
    have : T.generator w = kerOp tildeA Γ ⟨z.1, hgen ▸ hz_domA⟩ := by congr!
    rw [this, kerOp_apply]; exact hz_eig
  have hsub : μ • (w : X) - T.generator w = 0 := by rw [hgen_w, sub_self]
  have hw0 : (w : X) = 0 := by
    have := LinearPMap.resolvent_smul_sub_apply hμ w
    rw [hsub, map_zero] at this
    exact this.symm
  exact Subtype.ext hw0

omit [CompleteSpace X] in
theorem domain_eq_ker_sup_eigenSubmodule (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    {T : StronglyContinuousSemigroup X} (hgen : T.generator = kerOp tildeA Γ)
    {μ : ℝ} (hμ : μ ∈ T.generator.resolventSet) :
    LinearMap.ker Γ ⊔ eigenSubmodule tildeA μ = ⊤ := by
  rw [eq_top_iff]
  intro z _
  let x₀ : X := T.generator.resolvent μ (μ • (z : X) - tildeA z)
  have hx₀_dom : x₀ ∈ T.generator.domain := LinearPMap.resolvent_mem_domain hμ _
  have hx₀_kerOp : x₀ ∈ (kerOp tildeA Γ).domain := hgen ▸ hx₀_dom
  obtain ⟨hx₀_tilde, hΓ_x₀⟩ := (mem_kerOp_domain_iff tildeA Γ).mp hx₀_kerOp
  let z₀ : tildeA.domain := ⟨x₀, hx₀_tilde⟩
  have hz₀_ker : z₀ ∈ LinearMap.ker Γ := hΓ_x₀
  have hz_diff_eig : z - z₀ ∈ eigenSubmodule tildeA μ := by
    rw [mem_eigenSubmodule_iff, tildeA.map_sub]
    have hres := LinearPMap.smul_sub_apply_resolvent hμ (μ • (z : X) - tildeA z)
    have hgen_z₀ : T.generator ⟨x₀, hx₀_dom⟩ = tildeA z₀ := by
      have : T.generator ⟨x₀, hx₀_dom⟩ = kerOp tildeA Γ ⟨x₀, hx₀_kerOp⟩ := by congr!
      rw [this, kerOp_apply]
    rw [hgen_z₀] at hres
    rw [Submodule.coe_sub, smul_sub]
    have hsub0 : (μ • x₀ - tildeA z₀) - (μ • (z : X) - tildeA z) = 0 := sub_eq_zero.mpr hres
    have hcalc : (tildeA z - tildeA z₀) - (μ • (z : X) - μ • x₀) =
        (μ • x₀ - tildeA z₀) - (μ • (z : X) - tildeA z) := by abel
    exact sub_eq_zero.mp (hcalc.trans hsub0)
  have hsum : z₀ + (z - z₀) = z := add_sub_cancel z₀ z
  exact hsum ▸ Submodule.mem_sup.mpr ⟨z₀, hz₀_ker, z - z₀, hz_diff_eig, rfl⟩

omit [CompleteSpace X] in
theorem bijective_gamma_domRestrict_eigenSubmodule (tildeA : X →ₗ.[ℝ] X)
    (Γ : tildeA.domain →ₗ[ℝ] Y) {T : StronglyContinuousSemigroup X}
    (hgen : T.generator = kerOp tildeA Γ) (hsurj : Function.Surjective Γ)
    {μ : ℝ} (hμ : μ ∈ T.generator.resolventSet) :
    Function.Bijective (Γ.domRestrict (eigenSubmodule tildeA μ)) := by
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    have hw_ker : (w : tildeA.domain) ∈ LinearMap.ker Γ := hw
    exact Subtype.ext <| Submodule.disjoint_def.mp
      (disjoint_ker_eigenSubmodule tildeA Γ hgen hμ) w.1 hw_ker w.2
  · intro y
    obtain ⟨z, rfl⟩ := hsurj y
    have htop : z ∈ LinearMap.ker Γ ⊔ eigenSubmodule tildeA μ := by
      rw [domain_eq_ker_sup_eigenSubmodule tildeA Γ hgen hμ]; trivial
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp htop
    refine ⟨⟨z₂, hz₂⟩, ?_⟩
    change Γ z₂ = Γ (z₁ + z₂)
    rw [map_add, LinearMap.mem_ker.mp hz₁, zero_add]

/-- **Greiner's algebraic Dirichlet map** $D_\mu := (\Gamma|_{\ker(\mu I - \tilde{A})})^{-1} :
Y \to_{\mathrm{lin}} D(\tilde{A})$ for $\mu \in \rho(A)$. -/
def dirichletLinearMap (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    {T : StronglyContinuousSemigroup X} (hgen : T.generator = kerOp tildeA Γ)
    (hsurj : Function.Surjective Γ) (μ : ℝ) (hμ : μ ∈ T.generator.resolventSet) :
    Y →ₗ[ℝ] tildeA.domain :=
  (eigenSubmodule tildeA μ).subtype.comp
    (LinearEquiv.ofBijective (Γ.domRestrict (eigenSubmodule tildeA μ))
      (bijective_gamma_domRestrict_eigenSubmodule tildeA Γ hgen hsurj hμ)).symm.toLinearMap

omit [CompleteSpace X] in
@[simp]
theorem gamma_dirichletLinearMap (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    {T : StronglyContinuousSemigroup X} (hgen : T.generator = kerOp tildeA Γ)
    (hsurj : Function.Surjective Γ) (μ : ℝ) (hμ : μ ∈ T.generator.resolventSet) (y : Y) :
    Γ (dirichletLinearMap tildeA Γ hgen hsurj μ hμ y) = y := by
  dsimp [dirichletLinearMap]
  exact LinearEquiv.apply_symm_apply
    (LinearEquiv.ofBijective (Γ.domRestrict (eigenSubmodule tildeA μ))
      (bijective_gamma_domRestrict_eigenSubmodule tildeA Γ hgen hsurj hμ)) y

omit [CompleteSpace X] in
@[simp]
theorem tildeA_dirichletLinearMap (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    {T : StronglyContinuousSemigroup X} (hgen : T.generator = kerOp tildeA Γ)
    (hsurj : Function.Surjective Γ) (μ : ℝ) (hμ : μ ∈ T.generator.resolventSet) (y : Y) :
    tildeA (dirichletLinearMap tildeA Γ hgen hsurj μ hμ y) =
      μ • (dirichletLinearMap tildeA Γ hgen hsurj μ hμ y : X) :=
  ((LinearEquiv.ofBijective (Γ.domRestrict (eigenSubmodule tildeA μ))
    (bijective_gamma_domRestrict_eigenSubmodule tildeA Γ hgen hsurj hμ)).symm y).2

omit [CompleteSpace X] in
/-- Unique characterization of `dirichletLinearMap`: if $z \in D(\tilde{A})$ satisfies
$\tilde{A} z = \mu z$ and $\Gamma z = y$, then $z = D_\mu y$. -/
theorem eq_dirichletLinearMap_of_tildeA_eq_of_gamma_eq (tildeA : X →ₗ.[ℝ] X)
    (Γ : tildeA.domain →ₗ[ℝ] Y) {T : StronglyContinuousSemigroup X}
    (hgen : T.generator = kerOp tildeA Γ) (hsurj : Function.Surjective Γ)
    {μ : ℝ} (hμ : μ ∈ T.generator.resolventSet) {z : tildeA.domain} {y : Y}
    (heig : tildeA z = μ • (z : X)) (hΓ : Γ z = y) :
    z = dirichletLinearMap tildeA Γ hgen hsurj μ hμ y := by
  let d := dirichletLinearMap tildeA Γ hgen hsurj μ hμ y
  have hker : z - d ∈ LinearMap.ker Γ := by
    rw [LinearMap.mem_ker, map_sub, hΓ, gamma_dirichletLinearMap, sub_self]
  have heig' : z - d ∈ eigenSubmodule tildeA μ := by
    rw [mem_eigenSubmodule_iff, tildeA.map_sub, heig, tildeA_dirichletLinearMap,
      Submodule.coe_sub, smul_sub]
  exact sub_eq_zero.mp <| Submodule.disjoint_def.mp
    (disjoint_ker_eigenSubmodule tildeA Γ hgen hμ) (z - d) hker heig'

omit [CompleteSpace X] in
/-- **Greiner Lemma 1.3 (Resolvent-Dirichlet identity)**:
$D_\lambda y - D_\nu y = (\nu - \lambda) R(\lambda, A) D_\nu y$ for $\lambda, \nu \in \rho(A)$. -/
theorem dirichletLinearMap_sub (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    {T : StronglyContinuousSemigroup X} (hgen : T.generator = kerOp tildeA Γ)
    (hsurj : Function.Surjective Γ) {μ ν : ℝ}
    (hμ : μ ∈ T.generator.resolventSet) (hν : ν ∈ T.generator.resolventSet) (y : Y) :
    (dirichletLinearMap tildeA Γ hgen hsurj μ hμ y : X) -
        (dirichletLinearMap tildeA Γ hgen hsurj ν hν y : X) =
      (ν - μ) • T.generator.resolvent μ (dirichletLinearMap tildeA Γ hgen hsurj ν hν y : X) := by
  let dμ := dirichletLinearMap tildeA Γ hgen hsurj μ hμ y
  let dν := dirichletLinearMap tildeA Γ hgen hsurj ν hν y
  have hker : (dμ - dν : tildeA.domain) ∈ LinearMap.ker Γ := by
    rw [LinearMap.mem_ker, map_sub, gamma_dirichletLinearMap, gamma_dirichletLinearMap, sub_self]
  have hdomA : ((dμ - dν : tildeA.domain) : X) ∈ T.generator.domain := by
    rw [hgen, mem_kerOp_domain_iff]; exact ⟨(dμ - dν).2, hker⟩
  let w : T.generator.domain := ⟨(dμ - dν : tildeA.domain).1, hdomA⟩
  have hgen_w : T.generator w = μ • (dμ : X) - ν • (dν : X) := by
    have : T.generator w = kerOp tildeA Γ ⟨w.1, hgen ▸ hdomA⟩ := by congr!
    rw [this, kerOp_apply]
    change tildeA (dμ - dν) = _
    rw [tildeA.map_sub, tildeA_dirichletLinearMap, tildeA_dirichletLinearMap]
  have hcalc : μ • (w : X) - T.generator w = (ν - μ) • (dν : X) := by
    change μ • ((dμ : X) - (dν : X)) - T.generator w = _
    rw [hgen_w, smul_sub, sub_smul]
    abel
  have hres := LinearPMap.resolvent_smul_sub_apply hμ w
  rw [hcalc, map_smul] at hres
  exact hres.symm

/-- Given continuity at $\mu_0 \in \rho(A)$, the Dirichlet operator $D_\mu \in \mathcal{L}(Y, X)$
is continuous at **every** $\mu \in \rho(A)$ via `dirichletLinearMap_sub`. -/
def dirichletCLM (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    {T : StronglyContinuousSemigroup X} (hgen : T.generator = kerOp tildeA Γ)
    (hsurj : Function.Surjective Γ) {μ₀ : ℝ} (hμ₀ : μ₀ ∈ T.generator.resolventSet)
    (hcont₀ : Continuous (fun y : Y ↦ (dirichletLinearMap tildeA Γ hgen hsurj μ₀ hμ₀ y : X)))
    (μ : ℝ) (hμ : μ ∈ T.generator.resolventSet) : Y →L[ℝ] X :=
  { toLinearMap := tildeA.domain.subtype.comp (dirichletLinearMap tildeA Γ hgen hsurj μ hμ)
    cont := by
      have heq : (fun y : Y ↦
            (tildeA.domain.subtype.comp (dirichletLinearMap tildeA Γ hgen hsurj μ hμ)) y) =
          fun y : Y ↦ (dirichletLinearMap tildeA Γ hgen hsurj μ₀ hμ₀ y : X) +
            (μ₀ - μ) • T.generator.resolvent μ
              (dirichletLinearMap tildeA Γ hgen hsurj μ₀ hμ₀ y : X) := by
        ext y
        change (dirichletLinearMap tildeA Γ hgen hsurj μ hμ y : X) = _
        exact eq_add_of_sub_eq' (dirichletLinearMap_sub tildeA Γ hgen hsurj hμ hμ₀ y)
      change Continuous (fun y : Y ↦
        (tildeA.domain.subtype.comp (dirichletLinearMap tildeA Γ hgen hsurj μ hμ)) y)
      rw [heq]
      exact hcont₀.add (continuous_const.smul ((T.generator.resolvent μ).continuous.comp hcont₀)) }

omit [CompleteSpace X] in
@[simp, grind =]
theorem dirichletCLM_apply (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    {T : StronglyContinuousSemigroup X} (hgen : T.generator = kerOp tildeA Γ)
    (hsurj : Function.Surjective Γ) {μ₀ : ℝ} (hμ₀ : μ₀ ∈ T.generator.resolventSet)
    (hcont₀ : Continuous (fun y : Y ↦ (dirichletLinearMap tildeA Γ hgen hsurj μ₀ hμ₀ y : X)))
    (μ : ℝ) (hμ : μ ∈ T.generator.resolventSet) (y : Y) :
    dirichletCLM tildeA Γ hgen hsurj hμ₀ hcont₀ μ hμ y =
      (dirichletLinearMap tildeA Γ hgen hsurj μ hμ y : X) := by rfl

end GreinerBoundaryControl

section GreinerPositiveDirichlet

/-- **Automatic continuity of positive Dirichlet operators on Banach lattices** (Remark 3.1). -/
theorem continuous_dirichletLinearMap_of_nonneg
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    {T : StronglyContinuousSemigroup X} (hgen : T.generator = kerOp tildeA Γ)
    (hsurj : Function.Surjective Γ) {μ₀ : ℝ} (hμ₀ : μ₀ ∈ T.generator.resolventSet)
    (hpos : ∀ y : Y, 0 ≤ y → 0 ≤ (dirichletLinearMap tildeA Γ hgen hsurj μ₀ hμ₀ y : X)) :
    Continuous (fun y : Y ↦ (dirichletLinearMap tildeA Γ hgen hsurj μ₀ hμ₀ y : X)) :=
  LinearMap.continuous_of_nonneg
    (tildeA.domain.subtype.comp (dirichletLinearMap tildeA Γ hgen hsurj μ₀ hμ₀))
    fun y hy ↦ hpos y hy

end GreinerPositiveDirichlet

section GreinerBoundaryControl

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Boundary control operator** `(2.4)` $B := (\mu_0 \mathrm{embed} - A_{-1}) D_{\mu_0} \in
\mathcal{L}(Y, X_{-1, A})$. -/
@[expose] def boundaryControlOp (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    {T : StronglyContinuousSemigroup X} (hgen : T.generator = kerOp tildeA Γ)
    (hsurj : Function.Surjective Γ) {μ₀ : ℝ} (hμ₀ : μ₀ ∈ T.generator.resolventSet)
    (hcont₀ : Continuous (fun y : Y ↦ (dirichletLinearMap tildeA Γ hgen hsurj μ₀ hμ₀ y : X))) :
    Y →L[ℝ] ExtrapolationSpace T :=
  (μ₀ • ExtrapolationSpace.embed T - extrapolatedGeneratorCLM T).comp
    (dirichletCLM tildeA Γ hgen hsurj hμ₀ hcont₀ μ₀ hμ₀)

/-- Independence of $\mu \in \rho(A)$: for every $\mu \in \rho(A)$,
$R(\mu, A_{-1}) B = D_\mu$. -/
theorem resolventEquiv_comp_boundaryControlOp (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    {T : StronglyContinuousSemigroup X} (hgen : T.generator = kerOp tildeA Γ)
    (hsurj : Function.Surjective Γ) {μ₀ : ℝ} (hμ₀ : μ₀ ∈ T.generator.resolventSet)
    (hcont₀ : Continuous (fun y : Y ↦ (dirichletLinearMap tildeA Γ hgen hsurj μ₀ hμ₀ y : X)))
    (μ : ℝ) (hμ : μ ∈ T.generator.resolventSet) :
    (ExtrapolationSpace.resolventEquiv T μ hμ).toContinuousLinearMap.comp
        (boundaryControlOp tildeA Γ hgen hsurj hμ₀ hcont₀) =
      dirichletCLM tildeA Γ hgen hsurj hμ₀ hcont₀ μ hμ := by
  ext y
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, boundaryControlOp,
    smul_embed_sub_extrapolatedGeneratorCLM T μ₀ hμ₀, dirichletCLM_apply]
  let d₀ := (dirichletLinearMap tildeA Γ hgen hsurj μ₀ hμ₀ y : X)
  have hsub := dirichletLinearMap_sub tildeA Γ hgen hsurj hμ hμ₀ y
  have hres_rel : ExtrapolationSpace.resolventEquiv T μ hμ
      ((ExtrapolationSpace.resolventEquiv T μ₀ hμ₀).symm d₀) =
      d₀ + (μ₀ - μ) • T.generator.resolvent μ d₀ := by
    have hclm : (ExtrapolationSpace.resolventEquiv T μ hμ).toContinuousLinearMap.comp
          (ExtrapolationSpace.resolventEquiv T μ₀ hμ₀).symm.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ X + (μ₀ - μ) • T.generator.resolvent μ := by
      refine ContinuousLinearMap.ext_on (R₁ := ℝ) (s := (T.domain : Set X))
        (by rw [Submodule.span_eq]; exact T.dense_domain) fun x hx ↦ ?_
      let x' : T.generator.domain := ⟨x, T.generator_domain.symm ▸ hx⟩
      have hsymm_x : (ExtrapolationSpace.resolventEquiv T μ₀ hμ₀).symm x =
          (μ₀ • ExtrapolationSpace.embed T - extrapolatedGeneratorCLM T) x := by
        rw [smul_embed_sub_extrapolatedGeneratorCLM T μ₀ hμ₀]; rfl
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hsymm_x,
        sub_apply, smul_apply, extrapolatedGeneratorCLM_coe_domain T ⟨x, hx⟩, ← map_smul,
        ← map_sub, ExtrapolationSpace.resolventEquiv_embed, add_apply,
        ContinuousLinearMap.id_apply]
      have hsplit : μ₀ • x - T.generator x' = (μ • x - T.generator x') + (μ₀ - μ) • x := by
        rw [sub_smul]; abel
      rw [hsplit, map_add, LinearPMap.resolvent_smul_sub_apply hμ x', map_smul]
    exact congrArg (fun L : X →L[ℝ] X ↦ L d₀) hclm
  rw [hres_rel]
  exact (eq_add_of_sub_eq' hsub).symm

theorem smul_embed_sub_extrapolatedGeneratorCLM_comp_dirichletCLM
    (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    {T : StronglyContinuousSemigroup X} (hgen : T.generator = kerOp tildeA Γ)
    (hsurj : Function.Surjective Γ) {μ₀ : ℝ} (hμ₀ : μ₀ ∈ T.generator.resolventSet)
    (hcont₀ : Continuous (fun y : Y ↦ (dirichletLinearMap tildeA Γ hgen hsurj μ₀ hμ₀ y : X)))
    (μ : ℝ) (hμ : μ ∈ T.generator.resolventSet) :
    (μ • ExtrapolationSpace.embed T - extrapolatedGeneratorCLM T).comp
        (dirichletCLM tildeA Γ hgen hsurj hμ₀ hcont₀ μ hμ) =
      boundaryControlOp tildeA Γ hgen hsurj hμ₀ hcont₀ := by
  ext y
  apply (ExtrapolationSpace.resolventEquiv T μ hμ).injective
  rw [ContinuousLinearMap.comp_apply, smul_embed_sub_extrapolatedGeneratorCLM T μ hμ,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  exact (congrArg (fun L : Y →L[ℝ] X ↦ L y)
    (resolventEquiv_comp_boundaryControlOp tildeA Γ hgen hsurj hμ₀ hcont₀ μ hμ)).symm

/-- **Intersection property** $\mathrm{ran}\, B \cap \mathrm{ran}(\mathrm{embed}) = \{0\}$. -/
theorem eq_zero_of_boundaryControlOp_mem_range_embed
    (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    {T : StronglyContinuousSemigroup X} (hgen : T.generator = kerOp tildeA Γ)
    (hsurj : Function.Surjective Γ) {μ₀ : ℝ} (hμ₀ : μ₀ ∈ T.generator.resolventSet)
    (hcont₀ : Continuous (fun y : Y ↦ (dirichletLinearMap tildeA Γ hgen hsurj μ₀ hμ₀ y : X)))
    {y : Y} (hy : boundaryControlOp tildeA Γ hgen hsurj hμ₀ hcont₀ y ∈
      Set.range (ExtrapolationSpace.embed T)) :
    y = 0 := by
  obtain ⟨x, hx⟩ := hy
  have hres := congrArg (ExtrapolationSpace.resolventEquiv T μ₀ hμ₀) hx.symm
  have hlhs : ExtrapolationSpace.resolventEquiv T μ₀ hμ₀
      (boundaryControlOp tildeA Γ hgen hsurj hμ₀ hcont₀ y) =
      (dirichletLinearMap tildeA Γ hgen hsurj μ₀ hμ₀ y : X) :=
    congrArg (fun L : Y →L[ℝ] X ↦ L y)
      (resolventEquiv_comp_boundaryControlOp tildeA Γ hgen hsurj hμ₀ hcont₀ μ₀ hμ₀)
  rw [hlhs, ExtrapolationSpace.resolventEquiv_embed] at hres
  have hdomA : (dirichletLinearMap tildeA Γ hgen hsurj μ₀ hμ₀ y : X) ∈ (kerOp tildeA Γ).domain := by
    rw [← hgen, hres]; exact LinearPMap.resolvent_mem_domain hμ₀ x
  obtain ⟨hmem_tilde, hΓ0⟩ := (mem_kerOp_domain_iff tildeA Γ).mp hdomA
  have hsub_eq : (⟨(dirichletLinearMap tildeA Γ hgen hsurj μ₀ hμ₀ y : X), hmem_tilde⟩ :
      tildeA.domain) = dirichletLinearMap tildeA Γ hgen hsurj μ₀ hμ₀ y := Subtype.ext rfl
  rw [hsub_eq, gamma_dirichletLinearMap] at hΓ0
  exact hΓ0

/-- **Representation formula `(2.5)`**:
$\mathrm{embed}(\tilde{A} z) = A_{-1} z + B (\Gamma z)$ for every $z \in D(\tilde{A})$. -/
theorem embed_tildeA_eq_add_boundaryControlOp
    (tildeA : X →ₗ.[ℝ] X) (Γ : tildeA.domain →ₗ[ℝ] Y)
    {T : StronglyContinuousSemigroup X} (hgen : T.generator = kerOp tildeA Γ)
    (hsurj : Function.Surjective Γ) {μ₀ : ℝ} (hμ₀ : μ₀ ∈ T.generator.resolventSet)
    (hcont₀ : Continuous (fun y : Y ↦ (dirichletLinearMap tildeA Γ hgen hsurj μ₀ hμ₀ y : X)))
    (z : tildeA.domain) :
    ExtrapolationSpace.embed T (tildeA z) =
      extrapolatedGeneratorCLM T (z : X) +
        boundaryControlOp tildeA Γ hgen hsurj hμ₀ hcont₀ (Γ z) := by
  let d := dirichletLinearMap tildeA Γ hgen hsurj μ₀ hμ₀ (Γ z)
  have hker : z - d ∈ LinearMap.ker Γ := by
    rw [LinearMap.mem_ker, map_sub, gamma_dirichletLinearMap, sub_self]
  have hdomA : ((z - d : tildeA.domain) : X) ∈ T.domain := by
    rw [← T.generator_domain, hgen, mem_kerOp_domain_iff]; exact ⟨(z - d).2, hker⟩
  have hgen_zd : extrapolatedGeneratorCLM T ((z : X) - (d : X)) =
      ExtrapolationSpace.embed T (tildeA (z - d)) := by
    have h1 := extrapolatedGeneratorCLM_coe_domain T ⟨(z : X) - (d : X), hdomA⟩
    have h2 :
        T.generator ⟨(z : X) - (d : X), T.generator_domain.symm ▸ hdomA⟩ = tildeA (z - d) := by
      have : T.generator ⟨(z : X) - (d : X), T.generator_domain.symm ▸ hdomA⟩ =
          kerOp tildeA Γ ⟨(z : X) - (d : X), hgen ▸ (T.generator_domain.symm ▸ hdomA)⟩ := by
        congr!
      rw [this, kerOp_apply]; rfl
    exact h1.trans (congrArg (ExtrapolationSpace.embed T) h2)
  rw [map_sub, tildeA.map_sub, tildeA_dirichletLinearMap, map_sub, map_smul] at hgen_zd
  have hB : boundaryControlOp tildeA Γ hgen hsurj hμ₀ hcont₀ (Γ z) =
      μ₀ • ExtrapolationSpace.embed T (d : X) - extrapolatedGeneratorCLM T (d : X) := by
    change ((μ₀ • ExtrapolationSpace.embed T - extrapolatedGeneratorCLM T)
      (dirichletCLM tildeA Γ hgen hsurj hμ₀ hcont₀ μ₀ hμ₀ (Γ z))) = _
    rfl
  rw [hB]
  have h0 : extrapolatedGeneratorCLM T (z : X) - extrapolatedGeneratorCLM T (d : X) =
      ExtrapolationSpace.embed T (tildeA z) - μ₀ • ExtrapolationSpace.embed T (d : X) :=
    hgen_zd
  rw [show ExtrapolationSpace.embed T (tildeA z) =
      (ExtrapolationSpace.embed T (tildeA z) - μ₀ • ExtrapolationSpace.embed T (d : X)) +
        μ₀ • ExtrapolationSpace.embed T (d : X) from (sub_add_cancel _ _).symm, ← h0]
  abel

end GreinerBoundaryControl

end Papers.arxiv_2604_11031

end
