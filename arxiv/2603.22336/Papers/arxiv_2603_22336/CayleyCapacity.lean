module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliseo Sarmiento Rosales, Egor Maximenko,
   Dionisio Manuel Tun Molina, Juan Carlos Jimenez Cervantes, Jose Alberto Guzman Vega, Rodrigo
   Leon Morales, "Geometric Classification of Biased Quantum Capacity via Harmonic Translation",
   arXiv:2603.22336 (v1), https://arxiv.org/abs/2603.22336. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
public import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity
public import PaperLib.InformationTheory.Coding.JohnsonElias
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2603_22336.Defs
public import Papers.arxiv_2603_22336.KnillLaflamme

import PaperLib.InformationTheory.Coding.SpherePacking
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.StdBasis

/-!
# Structured Noise and Graph-Theoretic Reformulation

Formalization of Section 5 of `arXiv:2603.22336v1`:
1. **Arbitrary phase-error families**: exact correction of `phaseErrorFamily Ω` by
   `fourierSupportCode S` is equivalent to `(S - S) ∩ (Ω - Ω) ⊆ {0}` (and `= {0}` when `S` and `Ω`
   are nonempty) and to translate disjointness `(S + v) ∩ S = ∅` for `v ∈ D_Ω`.
2. **Additive Cayley graph reformulation**: admissible spectral supports are the independent sets
   of `cayleyNoiseGraph Ω = Cay(V, D_Ω)`, giving `maxPhaseCapacity F n Ω = α(Γ_Ω)`.
3. **Subgroup coset cliques and structural capacity collapse**: when `W ≤ Fin n → F` satisfies
   `W \ {0} ⊆ D_Ω`, every coset `x + W` is a clique in `cayleyNoiseGraph Ω`, yielding
   `α(Γ_Ω) * Nat.card W ≤ |F| ^ n` and `S.card ≤ |F| ^ (n - dim_F W)` for subspaces `W ⊆ Ω - Ω`.
4. **Semidefinite Lovász bounds, zero-error Shannon capacity, and binary uniform scale**:
   `maxPhaseCapacity F n Ω ≤ Θ(Γ_Ω) ≤ ϑ(Γ_Ω)`, the `k`-fold block-product isomorphism with
   `(cayleyNoiseGraph Ω).strongPow k` (`1 ≤ k`), general clique-translate Lovász $\vartheta$ upper
   bounds `(cayleyNoiseGraph Ω).lovaszTheta ≤ |F| ^ n / Ω.card`, and two-sided
   `Θ(2^n / n^2)` scaling for `maxUniformPhaseCapacity (ZMod 2) n 2` via binary BCH codes alongside
   `ϑ(Γ_n) = O(2^n / n^2)`.

## Main declarations
* `phase_noncollision_iff_translate_disjoint`, `thm_general_phase_condition`,
  `thm_general_phase_condition_nonempty`
* `cor_independence_characterization_set`, `cor_independence_characterization`,
  `cor_independence_characterization_nonempty`, `corrects_phaseErrorFamily_iff_isIndepSet`,
  `cor_exact_capacity_identity`
* `lem_coset_clique`, `thm_algebraic_capacity_bound`, `thm_algebraic_capacity_bound_div`,
  `thm_algebraic_capacity_bound_submodule`, `cor_structural_collapse`,
  `maxPhaseCapacity_le_pow_sub_finrank`
* `maxPhaseCapacity_le_lovaszTheta`, `maxPhaseCapacity_le_shannonCapacity_and_le_lovaszTheta`,
  `blockSplitEquiv`, `blockProductErrorSet`, `cayleyNoiseGraphStrongPowIso`,
  `maxPhaseCapacity_blockProductErrorSet`, `shannonCapacity_cayleyNoiseGraph_eq_sSup`,
  `binary_uniform_capacity_mul_le_one`, `binary_uniform_capacity_mul_le_two`,
  `binary_uniform_asymptotic_scale`, `lovaszTheta_cayleyNoiseGraph_le_div_card`,
  `lovaszTheta_binary_uniform_le`, `binary_uniform_two_lower_bound`,
  `binary_uniform_two_asymptotic_theta`

## Source correspondence
* `main_quantum.tex` (`arXiv:2603.22336v1`, Section 5):
  * Theorem 5.1: `phase_noncollision_iff_translate_disjoint`,
    `thm_general_phase_condition`, `thm_general_phase_condition_nonempty`
  * Corollary 5.2: `cor_independence_characterization_set`,
    `cor_independence_characterization`, `cor_independence_characterization_nonempty`,
    `corrects_phaseErrorFamily_iff_isIndepSet`
  * Corollary 5.3: `cor_exact_capacity_identity`
  * Lemma 5.4: `lem_coset_clique`
  * Theorem 5.5: `thm_algebraic_capacity_bound`,
    `thm_algebraic_capacity_bound_div`, `thm_algebraic_capacity_bound_submodule`
  * Corollary 5.6: `cor_structural_collapse`,
    `maxPhaseCapacity_le_pow_sub_finrank`
  * Section 5.4: `maxPhaseCapacity_le_lovaszTheta`,
    `maxPhaseCapacity_le_shannonCapacity_and_le_lovaszTheta`, `blockSplitEquiv`,
    `blockProductErrorSet`, `cayleyNoiseGraphStrongPowIso`,
    `maxPhaseCapacity_blockProductErrorSet`, `shannonCapacity_cayleyNoiseGraph_eq_sSup`,
    `binary_uniform_capacity_mul_le_one`, `binary_uniform_capacity_mul_le_two`,
    `binary_uniform_asymptotic_scale`, `lovaszTheta_cayleyNoiseGraph_le_div_card`,
    `lovaszTheta_binary_uniform_le`, `binary_uniform_two_lower_bound`,
    `binary_uniform_two_asymptotic_theta`

-/

public section

namespace Papers.arxiv_2603_22336

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Pointwise

/-! ### 1. Generalized Phase-Error Correction Condition -/

section ArbitraryPhaseNoise

private lemma starProjection_fourierSupportCode_eq {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S : Finset (Fin n → F)) (ψ : EuclideanSpace ℂ (Fin n → F)) :
    (fourierSupportCode S).starProjection ψ = ∑ s ∈ S, ⟪fourierVec s, ψ⟫_ℂ • fourierVec s := by
  classical
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun s hs ↦
      Submodule.smul_mem _ _ (fourierVec_mem_fourierSupportCode hs)) fun w hw ↦ ?_
  rw [fourierSupportCode_def] at hw
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hw
  rintro _ ⟨s₀, hs₀, rfl⟩
  rw [inner_sub_left, sum_inner]
  have hterm : ∀ s ∈ S, ⟪⟪fourierVec s, ψ⟫_ℂ • fourierVec s, fourierVec s₀⟫_ℂ =
      if s = s₀ then ⟪ψ, fourierVec s₀⟫_ℂ else 0 := fun s _ ↦ by
    rw [inner_smul_left, inner_fourierVec]
    split_ifs with hss
    · subst hss; rw [mul_one, inner_conj_symm]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S s₀]; simp [Finset.mem_coe.mp hs₀]

private lemma starProjection_fourierSupportCode_fourierVec {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (S : Finset (Fin n → F)) (t : Fin n → F) :
    (fourierSupportCode S).starProjection (fourierVec t) = if t ∈ S then fourierVec t else 0 := by
  rw [starProjection_fourierSupportCode_eq]
  have hterm : ∀ s ∈ S, ⟪fourierVec s, fourierVec t⟫_ℂ • fourierVec s =
      if s = t then fourierVec t else 0 := fun s _ ↦ by
    rw [inner_fourierVec]; split_ifs with hst <;> simp [hst]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S t]

private lemma starProjection_phaseOp_starProjection_iff {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S : Finset (Fin n → F)) (v : Fin n → F) :
    (∃ μ : ℂ, (fourierSupportCode S).starProjection.comp
      ((phaseOp v).comp (fourierSupportCode S).starProjection) =
        μ • (fourierSupportCode S).starProjection) ↔
      ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ - s₂ = v → v = 0 := by
  classical
  constructor
  · rintro ⟨μ, hμ⟩ s₁ hs₁ s₂ hs₂ hsub
    by_contra hv0
    have hs₁_eq : s₂ + v = s₁ := by rw [← hsub, add_sub_cancel]
    have hne : s₁ ≠ s₂ := fun heq ↦ hv0 (by rw [← hsub, heq, sub_self])
    have happ := congrArg (fun L : EuclideanSpace ℂ (Fin n → F) →L[ℂ] _ ↦
      ⟪fourierVec s₁, L (fourierVec s₂)⟫_ℂ) hμ
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      starProjection_fourierSupportCode_fourierVec, hs₂, ↓reduceIte, phaseOp_fourierVec,
      hs₁_eq, hs₁, inner_smul_right, inner_fourierVec, hne, mul_zero] at happ
    exact one_ne_zero happ
  · intro hsep
    by_cases hv0 : v = 0
    · subst hv0; refine ⟨1, ?_⟩; ext ψ : 1
      simp only [ContinuousLinearMap.comp_apply, phaseOp_zero, ContinuousLinearMap.id_apply,
        one_smul]
      rw [starProjection_fourierSupportCode_eq S ψ, map_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [map_smul, starProjection_fourierSupportCode_fourierVec]; simp [hs]
    · refine ⟨0, ?_⟩; ext ψ : 1
      simp only [ContinuousLinearMap.comp_apply, zero_smul, zero_apply]
      rw [starProjection_fourierSupportCode_eq S ψ, map_sum, map_sum]
      refine Finset.sum_eq_zero fun s₂ hs₂ ↦ ?_
      rw [map_smul, phaseOp_fourierVec, map_smul, starProjection_fourierSupportCode_fourierVec]
      simp [show s₂ + v ∉ S from fun hs₁ ↦ hv0 (hsep (s₂ + v) hs₁ s₂ hs₂ (add_sub_cancel_left _ _))]

/-- Equivalence between the difference-set separation `(S - S) ∩ (Ω - Ω) ⊆ {0}` and disjointness
of every nontrivial noise-difference translate `(S + v) ∩ S = ∅` for `v ∈ noiseDiffSet Ω`. -/
theorem phase_noncollision_iff_translate_disjoint {F : Type*} [Field F] {n : ℕ}
    (S Ω : Finset (Fin n → F)) :
    ((S : Set (Fin n → F)) - (S : Set (Fin n → F))) ∩
        ((Ω : Set (Fin n → F)) - (Ω : Set (Fin n → F))) ⊆ {0} ↔
      ∀ v ∈ noiseDiffSet Ω,
        Disjoint ((· + v) '' (S : Set (Fin n → F))) (S : Set (Fin n → F)) := by
  constructor
  · intro hsub v hv
    rw [Set.disjoint_left]
    rintro _ ⟨s₂, hs₂, rfl⟩ hs₁
    rcases mem_noiseDiffSet_iff.mp hv with ⟨hv0, ω₁, hω₁, ω₂, hω₂, rfl⟩
    exact hv0 (Set.mem_singleton_iff.mp (hsub
      ⟨⟨s₂ + (ω₁ - ω₂), hs₁, s₂, hs₂, add_sub_cancel_left s₂ (ω₁ - ω₂)⟩,
        ⟨ω₁, hω₁, ω₂, hω₂, rfl⟩⟩))
  · intro hdisj d ⟨hdS, hdΩ⟩
    by_contra hd0
    have hd_ne : d ≠ 0 := Set.notMem_singleton_iff.mp hd0
    rcases Set.mem_sub.mp hdS with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    rcases Set.mem_sub.mp hdΩ with ⟨ω₁, hω₁, ω₂, hω₂, hω⟩
    have hv : s₁ - s₂ ∈ noiseDiffSet Ω :=
      mem_noiseDiffSet_iff.mpr ⟨hd_ne, ω₁, hω₁, ω₂, hω₂, hω⟩
    exact Set.disjoint_left.mp (hdisj (s₁ - s₂) hv) ⟨s₂, hs₂, add_sub_cancel s₂ s₁⟩ hs₁

/-- **Generalized Phase Correction Condition**: a Fourier-support quantum code
`fourierSupportCode S` exactly corrects the structured phase-error family `phaseErrorFamily Ω` if
and only if `(S - S) ∩ (Ω - Ω) ⊆ {0}`. -/
theorem thm_general_phase_condition {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S Ω : Finset (Fin n → F)) :
    Corrects (fourierSupportCode S) (phaseErrorFamily Ω) ↔
      ((S : Set (Fin n → F)) - (S : Set (Fin n → F))) ∩
        ((Ω : Set (Fin n → F)) - (Ω : Set (Fin n → F))) ⊆ {0} := by
  rw [knill_laflamme_correction]
  have hprod : ∀ a b : Ω,
      (phaseErrorFamily Ω a).adjoint.comp
        ((phaseErrorFamily Ω b).comp (fourierSupportCode S).starProjection) =
        (phaseOp (b.1 - a.1)).comp (fourierSupportCode S).starProjection := fun a b ↦ by
    rw [← ContinuousLinearMap.comp_assoc, phaseErrorFamily_apply, phaseErrorFamily_apply,
      phaseOp_adjoint, phaseOp_comp_phaseOp, neg_add_eq_sub]
  constructor
  · intro hKL d ⟨hdS, hdΩ⟩
    rcases Set.mem_sub.mp hdS with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    rcases Set.mem_sub.mp hdΩ with ⟨ω₂, hω₂, ω₁, hω₁, hωdiff⟩
    obtain ⟨cab, h⟩ := hKL ⟨ω₁, hω₁⟩ ⟨ω₂, hω₂⟩
    rw [hprod] at h
    have hzero := (starProjection_phaseOp_starProjection_iff S (ω₂ - ω₁)).mp ⟨cab, h⟩
      s₁ hs₁ s₂ hs₂ hωdiff.symm
    exact Set.mem_singleton_iff.mpr (hωdiff.symm.trans hzero)
  · intro hsub a b
    have hsep : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ - s₂ = b.1 - a.1 → b.1 - a.1 = 0 := fun s₁ hs₁ s₂ hs₂ heq ↦
      Set.mem_singleton_iff.mp (hsub ⟨⟨s₁, hs₁, s₂, hs₂, heq⟩, ⟨b.1, b.2, a.1, a.2, rfl⟩⟩)
    obtain ⟨cab, hcab⟩ := (starProjection_phaseOp_starProjection_iff S (b.1 - a.1)).mpr hsep
    exact ⟨cab, by rw [hprod, hcab]⟩

/-- Equality form of the generalized phase correction condition when both `S` and `Ω` are
nonempty: `Corrects (fourierSupportCode S) (phaseErrorFamily Ω)` holds if and only if
`(S - S) ∩ (Ω - Ω) = {0}`. -/
theorem thm_general_phase_condition_nonempty {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {S Ω : Finset (Fin n → F)} (hS : S.Nonempty) (hΩ : Ω.Nonempty) :
    Corrects (fourierSupportCode S) (phaseErrorFamily Ω) ↔
      ((S : Set (Fin n → F)) - (S : Set (Fin n → F))) ∩
        ((Ω : Set (Fin n → F)) - (Ω : Set (Fin n → F))) = {0} := by
  rw [thm_general_phase_condition]
  refine ⟨fun hsub ↦ Set.Subset.antisymm hsub ?_, fun heq ↦ heq.subset⟩
  rintro _ rfl
  obtain ⟨s₀, hs₀⟩ := hS; obtain ⟨ω₀, hω₀⟩ := hΩ
  exact ⟨⟨s₀, hs₀, s₀, hs₀, sub_self s₀⟩, ⟨ω₀, hω₀, ω₀, hω₀, sub_self ω₀⟩⟩

end ArbitraryPhaseNoise

/-! ### 2. Additive Cayley Graph Reformulation and Exact Capacity Identity -/

section CayleyFormulation

/-- For any subset `T ⊆ Fin n → F`, `T` is an independent set in the additive Cayley graph
`cayleyNoiseGraph Ω` if and only if `(T - T) ∩ (Ω - Ω) ⊆ {0}`. -/
theorem cor_independence_characterization_set {F : Type*} [Field F] {n : ℕ}
    (Ω : Finset (Fin n → F)) (T : Set (Fin n → F)) :
    (cayleyNoiseGraph Ω).IsIndepSet T ↔
      (T - T) ∩ ((Ω : Set (Fin n → F)) - (Ω : Set (Fin n → F))) ⊆ {0} := by
  constructor
  · intro hind d ⟨hdT, hdΩ⟩
    by_contra hd0
    have hd_ne : d ≠ 0 := Set.notMem_singleton_iff.mp hd0
    rcases Set.mem_sub.mp hdT with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    rcases Set.mem_sub.mp hdΩ with ⟨ω₁, hω₁, ω₂, hω₂, hω⟩
    have hs_ne : s₁ ≠ s₂ := fun heq ↦ hd_ne (by rw [heq, sub_self])
    exact hind hs₁ hs₂ hs_ne ((cayleyNoiseGraph_adj Ω s₁ s₂).mpr
      ⟨hs_ne, mem_noiseDiffSet_iff.mpr ⟨hd_ne, ω₁, hω₁, ω₂, hω₂, hω⟩⟩)
  · intro hsub s₁ hs₁ s₂ hs₂ _ hadj
    rcases (cayleyNoiseGraph_adj Ω s₁ s₂).mp hadj with ⟨_, hdiff⟩
    rcases mem_noiseDiffSet_iff.mp hdiff with ⟨hd_ne, ω₁, hω₁, ω₂, hω₂, hω⟩
    exact hd_ne (Set.mem_singleton_iff.mp
      (hsub ⟨⟨s₁, hs₁, s₂, hs₂, rfl⟩, ⟨ω₁, hω₁, ω₂, hω₂, hω⟩⟩))

/-- **Independence Characterization**: a finite spectral support `S ⊆ Fin n → F` is an independent
set in `cayleyNoiseGraph Ω` if and only if `(S - S) ∩ (Ω - Ω) ⊆ {0}`. -/
theorem cor_independence_characterization {F : Type*} [Field F] {n : ℕ}
    (Ω S : Finset (Fin n → F)) :
    (cayleyNoiseGraph Ω).IsIndepSet (S : Set (Fin n → F)) ↔
      ((S : Set (Fin n → F)) - (S : Set (Fin n → F))) ∩
        ((Ω : Set (Fin n → F)) - (Ω : Set (Fin n → F))) ⊆ {0} :=
  cor_independence_characterization_set Ω (S : Set (Fin n → F))

/-- Equality form of the independence characterization when both `S` and `Ω` are nonempty. -/
theorem cor_independence_characterization_nonempty {F : Type*} [Field F] {n : ℕ}
    {Ω S : Finset (Fin n → F)} (hS : S.Nonempty) (hΩ : Ω.Nonempty) :
    (cayleyNoiseGraph Ω).IsIndepSet (S : Set (Fin n → F)) ↔
      ((S : Set (Fin n → F)) - (S : Set (Fin n → F))) ∩
        ((Ω : Set (Fin n → F)) - (Ω : Set (Fin n → F))) = {0} := by
  rw [cor_independence_characterization]
  refine ⟨fun hsub ↦ Set.Subset.antisymm hsub ?_, fun heq ↦ heq.subset⟩
  rintro _ rfl
  obtain ⟨s₀, hs₀⟩ := hS; obtain ⟨ω₀, hω₀⟩ := hΩ
  exact ⟨⟨s₀, hs₀, s₀, hs₀, sub_self s₀⟩, ⟨ω₀, hω₀, ω₀, hω₀, sub_self ω₀⟩⟩

/-- Direct equivalence between exact quantum phase-error correction by `fourierSupportCode S` and
independence of `S` in `cayleyNoiseGraph Ω`. -/
theorem corrects_phaseErrorFamily_iff_isIndepSet {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S Ω : Finset (Fin n → F)) :
    Corrects (fourierSupportCode S) (phaseErrorFamily Ω) ↔
      (cayleyNoiseGraph Ω).IsIndepSet (S : Set (Fin n → F)) :=
  (thm_general_phase_condition S Ω).trans (cor_independence_characterization Ω S).symm

/-- **Exact Capacity Identity**: the maximal logical dimension `maxPhaseCapacity F n Ω` of a
Fourier-support code correcting `phaseErrorFamily Ω` equals the independence number
`(cayleyNoiseGraph Ω).indepNum` of the additive Cayley graph `cayleyNoiseGraph Ω`. -/
theorem cor_exact_capacity_identity (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (Ω : Finset (Fin n → F)) :
    maxPhaseCapacity F n Ω = (cayleyNoiseGraph Ω).indepNum := by
  classical
  rw [maxPhaseCapacity_def]
  refine le_antisymm (Finset.sup_le fun S hS ↦ ?_) ?_
  · exact ((corrects_phaseErrorFamily_iff_isIndepSet S Ω).mp
      (Finset.mem_filter.mp hS).2.2).card_le_indepNum
  · obtain ⟨S, hS⟩ := (cayleyNoiseGraph Ω).exists_isNIndepSet_indepNum
    have hsing : (cayleyNoiseGraph Ω).IsIndepSet (({0} : Finset (Fin n → F)) : Set (Fin n → F)) :=
      fun x hx y hy hne _ ↦
        hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)
    have hpos : 0 < S.card := by
      have h1 := hsing.card_le_indepNum
      rw [Finset.card_singleton, ← hS.card_eq] at h1; omega
    rw [← hS.card_eq]
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ S, Finset.card_pos.mp hpos,
        (corrects_phaseErrorFamily_iff_isIndepSet S Ω).mpr hS.isIndepSet⟩)

end CayleyFormulation

/-! ### 3. Subgroup Coset Cliques and Structural Capacity Collapse -/

section SubgroupBounds

/-- **Coset Clique Lemma**: if an additive subgroup `W ≤ Fin n → F` satisfies
`W \ {0} ⊆ noiseDiffSet Ω`, then every left coset `{y | ∃ w ∈ W, y = x + w}` is a clique in
`cayleyNoiseGraph Ω`. -/
theorem lem_coset_clique {F : Type*} [Field F] {n : ℕ} {Ω : Finset (Fin n → F)}
    {W : AddSubgroup (Fin n → F)} (hW : (W : Set (Fin n → F)) \ {0} ⊆ noiseDiffSet Ω)
    (x : Fin n → F) : (cayleyNoiseGraph Ω).IsClique {y : Fin n → F | ∃ w ∈ W, y = x + w} := by
  rintro y₁ ⟨w₁, hw₁, rfl⟩ y₂ ⟨w₂, hw₂, rfl⟩ hne
  rw [cayleyNoiseGraph_adj]; refine ⟨hne, hW ⟨?_, ?_⟩⟩
  · change (x + w₁) - (x + w₂) ∈ W; rw [add_sub_add_left_eq_sub]; exact W.sub_mem hw₁ hw₂
  · rw [Set.mem_singleton_iff, add_sub_add_left_eq_sub, sub_eq_zero]
    exact fun hw_eq ↦ hne (congrArg (x + ·) hw_eq)

private lemma card_mul_natCard_le_of_isIndepSet {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {Ω S : Finset (Fin n → F)} {W : AddSubgroup (Fin n → F)}
    (hW : (W : Set (Fin n → F)) \ {0} ⊆ noiseDiffSet Ω)
    (hS : (cayleyNoiseGraph Ω).IsIndepSet (S : Set (Fin n → F))) :
    S.card * Nat.card W ≤ (Fintype.card F) ^ n := by
  let φ : S × W → Fin n → F := fun p ↦ p.1.1 + p.2.1
  have hφ_inj : Function.Injective φ := by
    rintro ⟨⟨s₁, hs₁⟩, ⟨w₁, hw₁⟩⟩ ⟨⟨s₂, hs₂⟩, ⟨w₂, hw₂⟩⟩ heq
    dsimp only [φ] at heq
    by_cases hs : s₁ = s₂
    · subst hs; exact Prod.ext rfl (Subtype.ext (add_left_cancel heq))
    · exfalso
      have hm₁ : s₁ ∈ {y : Fin n → F | ∃ w ∈ W, y = s₁ + w} := ⟨0, W.zero_mem, (add_zero s₁).symm⟩
      have hm₂ : s₂ ∈ {y : Fin n → F | ∃ w ∈ W, y = s₁ + w} :=
        ⟨w₁ - w₂, W.sub_mem hw₁ hw₂, by
          calc s₂ = (s₂ + w₂) - w₂ := (add_sub_cancel_right s₂ w₂).symm
            _ = (s₁ + w₁) - w₂ := by rw [heq]
            _ = s₁ + (w₁ - w₂) := add_sub_assoc s₁ w₁ w₂⟩
      exact hS hs₁ hs₂ hs (lem_coset_clique hW s₁ hm₁ hm₂ hs)
  simpa only [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_fun,
    Fintype.card_fin] using Nat.card_le_card_of_injective φ hφ_inj

/-- **Algebraic Capacity Bound**: if an additive subgroup `W ≤ Fin n → F` satisfies
`W \ {0} ⊆ noiseDiffSet Ω`, then `(cayleyNoiseGraph Ω).indepNum * Nat.card W ≤ |F| ^ n`. -/
theorem thm_algebraic_capacity_bound {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {Ω : Finset (Fin n → F)} {W : AddSubgroup (Fin n → F)}
    (hW : (W : Set (Fin n → F)) \ {0} ⊆ noiseDiffSet Ω) :
    (cayleyNoiseGraph Ω).indepNum * Nat.card W ≤ (Fintype.card F) ^ n := by
  obtain ⟨S, hS⟩ := (cayleyNoiseGraph Ω).exists_isNIndepSet_indepNum
  rw [← hS.card_eq]; exact card_mul_natCard_le_of_isIndepSet hW hS.isIndepSet

/-- Quotient-cardinality division form of the subgroup algebraic capacity bound: if
`W \ {0} ⊆ noiseDiffSet Ω`, then `(cayleyNoiseGraph Ω).indepNum ≤ |F| ^ n / Nat.card W`. -/
theorem thm_algebraic_capacity_bound_div {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {Ω : Finset (Fin n → F)} {W : AddSubgroup (Fin n → F)}
    (hW : (W : Set (Fin n → F)) \ {0} ⊆ noiseDiffSet Ω) :
    (cayleyNoiseGraph Ω).indepNum ≤ (Fintype.card F) ^ n / Nat.card W :=
  (Nat.le_div_iff_mul_le Nat.card_pos).mpr (thm_algebraic_capacity_bound hW)

/-- Linear-subspace form of the algebraic capacity bound: if an `F`-linear subspace
`W : Submodule F (Fin n → F)` satisfies `W \ {0} ⊆ noiseDiffSet Ω`, then
`(cayleyNoiseGraph Ω).indepNum ≤ |F| ^ (n - Module.finrank F W)`. -/
theorem thm_algebraic_capacity_bound_submodule {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {Ω : Finset (Fin n → F)} (W : Submodule F (Fin n → F))
    (hW : (W : Set (Fin n → F)) \ {0} ⊆ noiseDiffSet Ω) :
    (cayleyNoiseGraph Ω).indepNum ≤ (Fintype.card F) ^ (n - Module.finrank F W) := by
  have hmul := thm_algebraic_capacity_bound (W := W.toAddSubgroup) hW
  have hcardW : Nat.card W.toAddSubgroup = (Fintype.card F) ^ Module.finrank F W := by
    change Nat.card W = (Fintype.card F) ^ Module.finrank F W
    rw [Module.natCard_eq_pow_finrank (K := F) (V := W), Nat.card_eq_fintype_card]
  have hrk_le : Module.finrank F W ≤ n := by
    simpa only [Module.finrank_fin_fun] using Submodule.finrank_le W
  have hpow : (Fintype.card F) ^ n =
      (Fintype.card F) ^ (n - Module.finrank F W) * (Fintype.card F) ^ Module.finrank F W := by
    rw [← pow_add, Nat.sub_add_cancel hrk_le]
  rw [hcardW, hpow] at hmul; exact Nat.le_of_mul_le_mul_right hmul (pow_pos Fintype.card_pos _)

/-- **Structural Capacity Collapse**: if `Ω - Ω` contains an `F`-linear subspace
`W : Submodule F (Fin n → F)`, then every Fourier-support code `fourierSupportCode S` correcting
`phaseErrorFamily Ω` satisfies `S.card ≤ |F| ^ (n - Module.finrank F W)`. -/
theorem cor_structural_collapse {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {Ω : Finset (Fin n → F)} (W : Submodule F (Fin n → F))
    (hW : (W : Set (Fin n → F)) ⊆ (Ω : Set (Fin n → F)) - (Ω : Set (Fin n → F)))
    (S : Finset (Fin n → F)) (hcorr : Corrects (fourierSupportCode S) (phaseErrorFamily Ω)) :
    S.card ≤ (Fintype.card F) ^ (n - Module.finrank F W) := by
  have hW_diff : (W : Set (Fin n → F)) \ {0} ⊆ noiseDiffSet Ω := by
    rw [noiseDiffSet_def]; exact fun x ⟨hxW, hx0⟩ ↦ ⟨hW hxW, hx0⟩
  exact ((corrects_phaseErrorFamily_iff_isIndepSet S Ω).mp hcorr).card_le_indepNum.trans
    (thm_algebraic_capacity_bound_submodule W hW_diff)

/-- Exponential codimension bound on `maxPhaseCapacity F n Ω` whenever `Ω - Ω` contains an
`F`-linear subspace `W : Submodule F (Fin n → F)`. -/
theorem maxPhaseCapacity_le_pow_sub_finrank {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {Ω : Finset (Fin n → F)} (W : Submodule F (Fin n → F))
    (hW : (W : Set (Fin n → F)) ⊆ (Ω : Set (Fin n → F)) - (Ω : Set (Fin n → F))) :
    maxPhaseCapacity F n Ω ≤ (Fintype.card F) ^ (n - Module.finrank F W) := by
  rw [cor_exact_capacity_identity]; refine thm_algebraic_capacity_bound_submodule W ?_
  rw [noiseDiffSet_def]; exact fun x ⟨hxW, hx0⟩ ↦ ⟨hW hxW, hx0⟩

end SubgroupBounds

/-! ### 4. Semidefinite Lovász Bounds, Zero-Error Capacity, and Binary Uniform Scale -/

section ZeroErrorAndTheta

/-- Semidefinite Lovász $\vartheta$-bound on structured phase capacity:
`(maxPhaseCapacity F n Ω : ℝ) ≤ (cayleyNoiseGraph Ω).lovaszTheta`. -/
theorem maxPhaseCapacity_le_lovaszTheta (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (Ω : Finset (Fin n → F)) :
    (maxPhaseCapacity F n Ω : ℝ) ≤ (cayleyNoiseGraph Ω).lovaszTheta := by
  rw [cor_exact_capacity_identity]; exact (cayleyNoiseGraph Ω).indepNum_le_lovaszTheta

/-- Zero-error Shannon capacity and Lovász $\vartheta$ sandwich for structured phase capacity:
`(maxPhaseCapacity F n Ω : ℝ) ≤ (cayleyNoiseGraph Ω).shannonCapacity` and
`(cayleyNoiseGraph Ω).shannonCapacity ≤ (cayleyNoiseGraph Ω).lovaszTheta`. -/
theorem maxPhaseCapacity_le_shannonCapacity_and_le_lovaszTheta (F : Type*) [Field F] [Fintype F]
    (n : ℕ) (Ω : Finset (Fin n → F)) :
    (maxPhaseCapacity F n Ω : ℝ) ≤ (cayleyNoiseGraph Ω).shannonCapacity ∧
      (cayleyNoiseGraph Ω).shannonCapacity ≤ (cayleyNoiseGraph Ω).lovaszTheta := by
  rw [cor_exact_capacity_identity]
  exact (cayleyNoiseGraph Ω).indepNum_le_shannonCapacity_and_le_lovaszTheta

/-- Coordinate-splitting equivalence identifying a `(k * n)`-qudit vector in `Fin (k * n) → F`
with its `k`-tuple of `n`-qudit blocks in `Fin k → Fin n → F` via `finProdFinEquiv`. -/
def blockSplitEquiv (F : Type*) (k n : ℕ) : (Fin (k * n) → F) ≃ (Fin k → Fin n → F) where
  toFun x i j := x (finProdFinEquiv (i, j))
  invFun u idx := u (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  left_inv x := funext fun idx ↦ by simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv u := funext fun i ↦ funext fun j ↦ by simp only [Equiv.symm_apply_apply]

/-- Evaluation of `blockSplitEquiv F k n` at block `i : Fin k` and coordinate `j : Fin n`. -/
@[simp] theorem blockSplitEquiv_apply {F : Type*} {k n : ℕ} (x : Fin (k * n) → F)
    (i : Fin k) (j : Fin n) : blockSplitEquiv F k n x i j = x (finProdFinEquiv (i, j)) := by
  unfold blockSplitEquiv; rfl

/-- Evaluation of `(blockSplitEquiv F k n).symm` at index `idx : Fin (k * n)`. -/
@[simp] theorem blockSplitEquiv_symm_apply {F : Type*} {k n : ℕ} (u : Fin k → Fin n → F)
    (idx : Fin (k * n)) : (blockSplitEquiv F k n).symm u idx =
      u (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by
  unfold blockSplitEquiv; rfl

/-- The `k`-fold independent block-product phase-error set `Ω^{× k}` on `Fin (k * n) → F`,
consisting of concatenated `k`-tuples of `n`-qudit error vectors from `Ω`. -/
def blockProductErrorSet {F : Type*} {n : ℕ} (Ω : Finset (Fin n → F)) (k : ℕ) :
    Finset (Fin (k * n) → F) :=
  (Fintype.piFinset fun _ : Fin k ↦ Ω).map (blockSplitEquiv F k n).symm.toEmbedding

/-- Definitional unfolding of `blockProductErrorSet`. -/
theorem blockProductErrorSet_def {F : Type*} {n : ℕ} (Ω : Finset (Fin n → F)) (k : ℕ) :
    blockProductErrorSet Ω k =
      (Fintype.piFinset fun _ : Fin k ↦ Ω).map (blockSplitEquiv F k n).symm.toEmbedding := by
  unfold blockProductErrorSet; rfl

/-- Blockwise membership characterization of `blockProductErrorSet Ω k`. -/
@[simp] theorem mem_blockProductErrorSet_iff {F : Type*} {n : ℕ} {Ω : Finset (Fin n → F)} {k : ℕ}
    {x : Fin (k * n) → F} :
    x ∈ blockProductErrorSet Ω k ↔ ∀ i : Fin k, blockSplitEquiv F k n x i ∈ Ω := by
  rw [blockProductErrorSet_def, Finset.mem_map]
  refine ⟨?_, fun hx ↦ ⟨blockSplitEquiv F k n x, Fintype.mem_piFinset.mpr hx,
    Equiv.symm_apply_apply (blockSplitEquiv F k n) x⟩⟩
  rintro ⟨u, hu, rfl⟩ i
  change blockSplitEquiv F k n ((blockSplitEquiv F k n).symm u) i ∈ Ω
  rw [Equiv.apply_symm_apply]; exact Fintype.mem_piFinset.mp hu i

/-- For `1 ≤ k`, the additive Cayley noise graph of the `k`-fold block-product error set on
`Fin (k * n) → F` is isomorphic to the `k`-fold strong graph power
`(cayleyNoiseGraph Ω).strongPow k`. -/
def cayleyNoiseGraphStrongPowIso {F : Type*} [Field F] {n : ℕ}
    (Ω : Finset (Fin n → F)) {k : ℕ} (hk : 1 ≤ k) :
    cayleyNoiseGraph (blockProductErrorSet Ω k) ≃g (cayleyNoiseGraph Ω).strongPow k where
  toEquiv := blockSplitEquiv F k n
  map_rel_iff' {x y} := by
    let e := blockSplitEquiv F k n
    change ((cayleyNoiseGraph Ω).strongPow k).Adj (e x) (e y) ↔
      (cayleyNoiseGraph (blockProductErrorSet Ω k)).Adj x y
    rw [SimpleGraph.strongPow_adj, cayleyNoiseGraph_adj, e.injective.ne_iff]
    refine and_congr_right fun hne ↦ ?_
    rw [mem_noiseDiffSet_iff, and_iff_right (sub_ne_zero.mpr hne)]
    rcases Ω.eq_empty_or_nonempty with rfl | ⟨ω₀, hω₀⟩
    · refine ⟨fun hcoord ↦ False.elim (e.injective.ne hne (funext fun i ↦ ?_)),
        fun ⟨w₁, hw₁, _⟩ ↦
          False.elim (Finset.notMem_empty _ (mem_blockProductErrorSet_iff.mp hw₁ ⟨0, hk⟩))⟩
      rcases hcoord i with hi | hadj
      · exact hi
      · rcases mem_noiseDiffSet_iff.mp ((cayleyNoiseGraph_adj ∅ (e x i) (e y i)).mp hadj).2
          with ⟨_, _, h1, _⟩
        exact False.elim (Finset.notMem_empty _ h1)
    · constructor
      · intro hcoord
        have hex : ∀ i : Fin k, ∃ a ∈ Ω, ∃ b ∈ Ω, a - b = e x i - e y i := fun i ↦ by
          rcases hcoord i with hi | hadj
          · exact ⟨ω₀, hω₀, ω₀, hω₀, by rw [hi, sub_self, sub_self]⟩
          · exact (mem_noiseDiffSet_iff.mp ((cayleyNoiseGraph_adj Ω (e x i) (e y i)).mp hadj).2).2
        choose u₁ hu₁ u₂ hu₂ hdiff using hex
        refine ⟨e.symm u₁, ?_, e.symm u₂, ?_, ?_⟩
        · rw [mem_blockProductErrorSet_iff]; intro i
          change e (e.symm u₁) i ∈ Ω; rw [e.apply_symm_apply]; exact hu₁ i
        · rw [mem_blockProductErrorSet_iff]; intro i
          change e (e.symm u₂) i ∈ Ω; rw [e.apply_symm_apply]; exact hu₂ i
        · apply e.injective; funext i j
          simpa only [e, Pi.sub_apply, blockSplitEquiv_apply, blockSplitEquiv_symm_apply,
            Equiv.symm_apply_apply] using congrFun (hdiff i) j
      · rintro ⟨w₁, hw₁, w₂, hw₂, hdiff⟩ i
        by_cases hi : e x i = e y i
        · exact Or.inl hi
        · refine Or.inr ((cayleyNoiseGraph_adj Ω (e x i) (e y i)).mpr ⟨hi, ?_⟩)
          refine mem_noiseDiffSet_iff.mpr
            ⟨sub_ne_zero.mpr hi, e w₁ i, mem_blockProductErrorSet_iff.mp hw₁ i,
              e w₂ i, mem_blockProductErrorSet_iff.mp hw₂ i, funext fun j ↦ ?_⟩
          simpa only [e, Pi.sub_apply, blockSplitEquiv_apply] using
            congrFun hdiff (finProdFinEquiv (i, j))

private lemma indepNum_le_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : G.indepNum ≤ H.indepNum := by
  have := Fintype.ofFinite V
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hind : H.IsIndepSet ((s.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
    intro x hx y hy hne hadj
    rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
    exact hs.isIndepSet hu hv (fun h ↦ hne (congrArg e h)) (e.map_rel_iff.mp hadj)
  simpa only [Finset.card_map, hs.card_eq] using hind.card_le_indepNum

private lemma indepNum_eq_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : G.indepNum = H.indepNum :=
  le_antisymm (indepNum_le_of_iso e) (indepNum_le_of_iso e.symm)

/-- Under `k ≥ 1` independent uses of the phase-error set `Ω`, the maximal logical dimension on
`Fin (k * n) → F` equals the independence number of `(cayleyNoiseGraph Ω).strongPow k`. -/
theorem maxPhaseCapacity_blockProductErrorSet (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (Ω : Finset (Fin n → F)) {k : ℕ} (hk : 1 ≤ k) :
    maxPhaseCapacity F (k * n) (blockProductErrorSet Ω k) =
      ((cayleyNoiseGraph Ω).strongPow k).indepNum := by
  rw [cor_exact_capacity_identity]
  exact indepNum_eq_of_iso (cayleyNoiseGraphStrongPowIso Ω hk)

/-- The zero-error Shannon capacity `(cayleyNoiseGraph Ω).shannonCapacity` equals the supremum over
`k ≥ 1` of the per-use logical dimension `maxPhaseCapacity F (k * n) (blockProductErrorSet Ω k)`
raised to the `(1 / k)`-th power. -/
theorem shannonCapacity_cayleyNoiseGraph_eq_sSup (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (Ω : Finset (Fin n → F)) :
    (cayleyNoiseGraph Ω).shannonCapacity =
      sSup ((fun k : ℕ ↦
        (maxPhaseCapacity F (k * n) (blockProductErrorSet Ω k) : ℝ) ^ (1 / (k : ℝ))) ''
        {k : ℕ | 1 ≤ k}) := by
  rw [SimpleGraph.shannonCapacity_def]; congr 1
  exact Set.image_congr fun k hk ↦ by rw [maxPhaseCapacity_blockProductErrorSet F n Ω hk]

private lemma exists_diff_mem_hammingBall_zero_of_norm_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n t : ℕ} {v : Fin n → F} (hv : hammingNorm v ≤ 2 * t) :
    ∃ ω₁ ∈ TauCeti.hammingBall (0 : Fin n → F) t,
      ∃ ω₂ ∈ TauCeti.hammingBall (0 : Fin n → F) t, ω₁ - ω₂ = v := by
  let supp : Finset (Fin n) := Finset.univ.filter fun i ↦ v i ≠ 0
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq (min_le_right t supp.card)
  let ω₁ : Fin n → F := fun i ↦ if i ∈ A then v i else 0
  let ω₂ : Fin n → F := fun i ↦ if i ∈ supp \ A then -v i else 0
  refine ⟨ω₁, ?_, ω₂, ?_, funext fun i ↦ ?_⟩
  · rw [TauCeti.mem_hammingBall, hammingDist_zero_left]
    have hsub : (Finset.univ.filter fun i ↦ ω₁ i ≠ 0) ⊆ A := fun i hi ↦ by
      simp only [ω₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hnA; simp [hnA] at hi
    exact (Finset.card_le_card hsub).trans (hA_card.trans_le (min_le_left t supp.card))
  · rw [TauCeti.mem_hammingBall, hammingDist_zero_left]
    have hsub : (Finset.univ.filter fun i ↦ ω₂ i ≠ 0) ⊆ supp \ A := fun i hi ↦ by
      simp only [ω₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hnB; simp [hnB] at hi
    have hcard_sdiff : (supp \ A).card ≤ t := by
      have hsc : supp.card = hammingNorm v := rfl
      rw [Finset.card_sdiff_of_subset hA_sub, hA_card, hsc]; omega
    exact (Finset.card_le_card hsub).trans hcard_sdiff
  · simp only [Pi.sub_apply, ω₁, ω₂]
    by_cases hiA : i ∈ A
    · simp [hiA, show i ∉ supp \ A from fun h ↦ (Finset.mem_sdiff.mp h).2 hiA]
    · by_cases hiS : i ∈ supp
      · simp [hiA, Finset.mem_sdiff.mpr ⟨hiS, hiA⟩]
      · have hv0 : v i = 0 := by
          by_contra hne; exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        simp [hiA, show i ∉ supp \ A from fun h ↦ hiS (Finset.mem_sdiff.mp h).1, hv0]

private lemma maxUniformPhaseCapacity_le_maxHammingCodeCard (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (n t : ℕ) : maxUniformPhaseCapacity F n t ≤
      TauCeti.maxHammingCodeCard (Fintype.card F) n (2 * t + 1) := by
  rw [maxUniformPhaseCapacity_def, cor_exact_capacity_identity]
  obtain ⟨S, hS⟩ :=
    (cayleyNoiseGraph (TauCeti.hammingBall (0 : Fin n → F) t)).exists_isNIndepSet_indepNum
  rw [← hS.card_eq]
  have hsub :=
    (cor_independence_characterization (TauCeti.hammingBall (0 : Fin n → F) t) S).mp hS.isIndepSet
  refine TauCeti.card_le_maxHammingCodeCard (fun x hx y hy hne ↦ ?_) (Fintype.card_fin n) rfl
  by_contra hlt
  have hnorm : hammingNorm (x - y) ≤ 2 * t := by
    rw [← neg_add_eq_sub, ← hammingDist_eq_hammingNorm, hammingDist_comm]; omega
  obtain ⟨ω₁, hω₁, ω₂, hω₂, hω⟩ := exists_diff_mem_hammingBall_zero_of_norm_le hnorm
  exact hne (sub_eq_zero.mp (Set.mem_singleton_iff.mp
    (hsub ⟨⟨x, hx, y, hy, rfl⟩, ⟨ω₁, hω₁, ω₂, hω₂, hω⟩⟩)))

/-- Explicit `O(2^n / n)` sphere-packing bound for single-error binary uniform phase noise
(`F = ZMod 2`, `t = 1`): `maxUniformPhaseCapacity (ZMod 2) n 1 * (1 + n) ≤ 2 ^ n`. -/
theorem binary_uniform_capacity_mul_le_one (n : ℕ) :
    maxUniformPhaseCapacity (ZMod 2) n 1 * (1 + n) ≤ 2 ^ n := by
  have hle := maxUniformPhaseCapacity_le_maxHammingCodeCard (ZMod 2) n 1
  rw [ZMod.card 2] at hle
  have hvol : TauCeti.hammingBallVolume 2 n 1 = 1 + n := by
    rw [TauCeti.hammingBallVolume_succ, TauCeti.hammingBallVolume_zero_right,
      TauCeti.hammingSphereVolume_def]; simp
  have hsp := TauCeti.maxHammingCodeCard_mul_hammingBallVolume_le 2 n 1
  rw [hvol] at hsp; exact (Nat.mul_le_mul_right (1 + n) hle).trans hsp

/-- Explicit `O(2^n / n^2)` sphere-packing bound for two-error binary uniform phase noise
(`F = ZMod 2`, `t = 2`):
`maxUniformPhaseCapacity (ZMod 2) n 2 * (1 + n + n * (n - 1) / 2) ≤ 2 ^ n`. -/
theorem binary_uniform_capacity_mul_le_two (n : ℕ) :
    maxUniformPhaseCapacity (ZMod 2) n 2 * (1 + n + n * (n - 1) / 2) ≤ 2 ^ n := by
  have hle := maxUniformPhaseCapacity_le_maxHammingCodeCard (ZMod 2) n 2
  rw [ZMod.card 2] at hle
  have hvol : TauCeti.hammingBallVolume 2 n 2 = 1 + n + n * (n - 1) / 2 := by
    rw [TauCeti.hammingBallVolume_succ, TauCeti.hammingBallVolume_succ,
      TauCeti.hammingBallVolume_zero_right, TauCeti.hammingSphereVolume_def,
      TauCeti.hammingSphereVolume_def, Nat.choose_two_right]; simp
  have hsp := TauCeti.maxHammingCodeCard_mul_hammingBallVolume_le 2 n 2
  rw [hvol] at hsp; exact (Nat.mul_le_mul_right _ hle).trans hsp

/-- Explicit `O(2^n / n)` and `O(2^n / n^2)` upper-bound scaling of binary uniform-locality phase
capacity at radii `t = 1` and `t = 2` for `2 ≤ n`. -/
theorem binary_uniform_asymptotic_scale {n : ℕ} (hn : 2 ≤ n) :
    maxUniformPhaseCapacity (ZMod 2) n 1 * (1 + n) ≤ 2 ^ n ∧
      maxUniformPhaseCapacity (ZMod 2) n 2 * (1 + n + n * (n - 1) / 2) ≤ 2 ^ n ∧
      (maxUniformPhaseCapacity (ZMod 2) n 1 : ℝ) ≤ (2 : ℝ) ^ n / (n : ℝ) ∧
      (maxUniformPhaseCapacity (ZMod 2) n 2 : ℝ) ≤ 2 * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) := by
  have h1 := binary_uniform_capacity_mul_le_one n
  have h2 := binary_uniform_capacity_mul_le_two n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [le_div_iff₀ hn_pos]
    exact_mod_cast (Nat.mul_le_mul_left _ (by omega : n ≤ 1 + n)).trans h1
  · rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hn_pos)]
    have hdvd : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
    have hquad : n ^ 2 ≤ 2 * (1 + n + n * (n - 1) / 2) := by
      rw [Nat.mul_add 2 (1 + n), Nat.mul_div_cancel' hdvd]
      cases n with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel]; nlinarith
    have h2' : maxUniformPhaseCapacity (ZMod 2) n 2 * n ^ 2 ≤ 2 * 2 ^ n :=
      calc maxUniformPhaseCapacity (ZMod 2) n 2 * n ^ 2
        _ ≤ maxUniformPhaseCapacity (ZMod 2) n 2 * (2 * (1 + n + n * (n - 1) / 2)) :=
          Nat.mul_le_mul_left _ hquad
        _ = 2 * (maxUniformPhaseCapacity (ZMod 2) n 2 * (1 + n + n * (n - 1) / 2)) := by ring
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 h2
    exact_mod_cast h2'

/-- **Clique-translate Lovász $\vartheta$ upper bound**: for any nonempty phase-error set
`Ω : Finset (Fin n → F)`, the harmonic dual SDP certificate formed by normalized clique indicators
of translates `z - Ω` yields `(cayleyNoiseGraph Ω).lovaszTheta ≤ |F| ^ n / Ω.card`. -/
theorem lovaszTheta_cayleyNoiseGraph_le_div_card {F : Type*} [Field F] [Fintype F]
    {n : ℕ} {Ω : Finset (Fin n → F)} (hΩ : Ω.Nonempty) :
    (cayleyNoiseGraph Ω).lovaszTheta ≤
      (Fintype.card F : ℝ) ^ n / (Ω.card : ℝ) := by
  classical
  let V := Fin n → F
  let qN : ℝ := (Fintype.card F : ℝ) ^ n
  let m : ℝ := (Ω.card : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr hΩ.card_pos
  have hcardV : (Fintype.card V : ℝ) = qN := by simp [V, qN]
  let M : Matrix V V ℝ := Matrix.of fun x y : V ↦
    (qN / m ^ 2) * ∑ z : V, if z - x ∈ Ω ∧ z - y ∈ Ω then (1 : ℝ) else 0
  have hsum_eq : ∀ u : V, (∑ z : V, if z - u ∈ Ω then (1 : ℝ) else 0) = m := fun u ↦ by
    have heq := Fintype.sum_equiv (Equiv.subRight u)
      (fun z : V ↦ if z - u ∈ Ω then (1 : ℝ) else 0)
      (fun w : V ↦ if w ∈ Ω then (1 : ℝ) else 0) (fun _ ↦ rfl)
    rw [heq]
    simp [m]
  have hdiag : ∀ u : V, M u u ≤ qN / m := fun u ↦ by
    have hself : M u u = (qN / m ^ 2) * ∑ z : V, if z - u ∈ Ω then (1 : ℝ) else 0 := by
      simp only [M, Matrix.of_apply]; congr 1
      exact Finset.sum_congr rfl fun z _ ↦ by simp [and_self]
    rw [hself, hsum_eq u, show (qN / m ^ 2) * m = qN / m by field_simp]
  have hoff : ∀ u v : V, u ≠ v → ¬ (cayleyNoiseGraph Ω).Adj u v → M u v = 0 := by
    intro u v hne hnadj
    have hz0 : ∀ z : V, ¬ (z - u ∈ Ω ∧ z - v ∈ Ω) := fun z ⟨hzu, hzv⟩ ↦
      hnadj ((cayleyNoiseGraph_adj Ω u v).mpr ⟨hne, mem_noiseDiffSet_iff.mpr
        ⟨sub_ne_zero.mpr hne, z - v, hzv, z - u, hzu, by abel⟩⟩)
    simp [M, hz0]
  have hMJ : (M - Matrix.of (fun _ _ : V ↦ (1 : ℝ))).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩
    · ext x y
      simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.of_apply, star_trivial, M]
      congr 2; exact Finset.sum_congr rfl fun z _ ↦ by simp [and_comm]
    · simp only [star_trivial]
      rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
      let S : V → ℝ := fun z ↦ ∑ x : V, if z - x ∈ Ω then v x else 0
      have hJ : v ⬝ᵥ (Matrix.of (fun _ _ : V ↦ (1 : ℝ)) *ᵥ v) = (∑ x : V, v x) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, sq, Finset.sum_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
      have hM : v ⬝ᵥ (M *ᵥ v) = (qN / m ^ 2) * ∑ z : V, S z ^ 2 := by
        have hS2 : ∀ z : V, S z ^ 2 =
            ∑ x : V, ∑ y : V,
              (if z - x ∈ Ω ∧ z - y ∈ Ω then (1 : ℝ) else 0) * (v x * v y) := by
          intro z; simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hx : z - x ∈ Ω <;> by_cases hy : z - y ∈ Ω <;> simp [hx, hy]; ring
        have h1 : (qN / m ^ 2) * ∑ z : V, S z ^ 2 =
            ∑ x : V, ∑ y : V, ∑ z : V,
              v x * (((qN / m ^ 2) * (if z - x ∈ Ω ∧ z - y ∈ Ω then (1 : ℝ) else 0)) * v y) := by
          simp_rw [hS2, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          exact Finset.sum_congr rfl fun z _ ↦ by ring
        rw [h1]
        simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      have hS_sum : ∑ z : V, S z = m * ∑ x : V, v x := by
        calc ∑ z : V, S z
          _ = ∑ x : V, ∑ z : V, if z - x ∈ Ω then v x else 0 := Finset.sum_comm
          _ = ∑ x : V, v x * ∑ z : V, if z - x ∈ Ω then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun x _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> ring
          _ = m * ∑ x : V, v x := by
              simp_rw [hsum_eq]; rw [← Finset.sum_mul]; ring
      have hcs : (∑ z : V, S z) ^ 2 ≤ (Finset.univ : Finset V).card * ∑ z : V, S z ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      rw [hS_sum, Finset.card_univ, hcardV] at hcs
      rw [hJ, hM]
      have hcs' : (m * ∑ x : V, v x) ^ 2 / m ^ 2 ≤ (qN * ∑ z : V, S z ^ 2) / m ^ 2 :=
        div_le_div_of_nonneg_right hcs (by positivity)
      calc (∑ x : V, v x) ^ 2
        _ = (m * ∑ x : V, v x) ^ 2 / m ^ 2 := by field_simp
        _ ≤ (qN * ∑ z : V, S z ^ 2) / m ^ 2 := hcs'
        _ = (qN / m ^ 2) * ∑ z : V, S z ^ 2 := by ring
  exact SimpleGraph.lovaszTheta_le_of_dual_certificate hdiag hoff hMJ

/-- Explicit `O(2^n / n)` and `O(2^n / n^2)` Lovász $\vartheta$ upper bounds for binary
uniform-locality phase-noise graphs at radii `t = 1` and `t = 2` (`2 ≤ n`). -/
theorem lovaszTheta_binary_uniform_le {n : ℕ} (hn : 2 ≤ n) :
    (cayleyNoiseGraph (TauCeti.hammingBall (0 : Fin n → ZMod 2) 1)).lovaszTheta ≤
      (2 : ℝ) ^ n / (n : ℝ) ∧
    (cayleyNoiseGraph (TauCeti.hammingBall (0 : Fin n → ZMod 2) 2)).lovaszTheta ≤
      2 * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) := by
  have h1ne : (TauCeti.hammingBall (0 : Fin n → ZMod 2) 1).Nonempty :=
    ⟨0, TauCeti.self_mem_hammingBall (0 : Fin n → ZMod 2) 1⟩
  have h2ne : (TauCeti.hammingBall (0 : Fin n → ZMod 2) 2).Nonempty :=
    ⟨0, TauCeti.self_mem_hammingBall (0 : Fin n → ZMod 2) 2⟩
  have hth1 := lovaszTheta_cayleyNoiseGraph_le_div_card h1ne
  have hth2 := lovaszTheta_cayleyNoiseGraph_le_div_card h2ne
  rw [ZMod.card 2] at hth1 hth2
  have hc1 : (TauCeti.hammingBall (0 : Fin n → ZMod 2) 1).card = 1 + n := by
    rw [TauCeti.card_hammingBall, Fintype.card_fin, ZMod.card 2,
      TauCeti.hammingBallVolume_succ, TauCeti.hammingBallVolume_zero_right,
      TauCeti.hammingSphereVolume_def]; simp
  have hc2 : (TauCeti.hammingBall (0 : Fin n → ZMod 2) 2).card = 1 + n + n * (n - 1) / 2 := by
    rw [TauCeti.card_hammingBall, Fintype.card_fin, ZMod.card 2,
      TauCeti.hammingBallVolume_succ, TauCeti.hammingBallVolume_succ,
      TauCeti.hammingBallVolume_zero_right, TauCeti.hammingSphereVolume_def,
      TauCeti.hammingSphereVolume_def, Nat.choose_two_right]; simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨hth1.trans ?_, hth2.trans ?_⟩
  · rw [hc1]
    exact div_le_div_of_nonneg_left (by positivity) hn_pos
      (by exact_mod_cast (by omega : n ≤ 1 + n))
  · rw [hc2, ← mul_div_assoc]
    have hdvd : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
    have hquad : n ^ 2 ≤ 2 * (1 + n + n * (n - 1) / 2) := by
      rw [Nat.mul_add 2 (1 + n), Nat.mul_div_cancel' hdvd]
      cases n with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel]; nlinarith
    have hden_pos : (0 : ℝ) < (1 + n + n * (n - 1) / 2 : ℕ) := by positivity
    rw [div_le_div_iff₀ hden_pos (sq_pos_of_pos hn_pos)]
    have hqR : (n : ℝ) ^ 2 ≤ 2 * ((1 + n + n * (n - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hquad
    nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) n]

/-- Explicit double-error-correcting binary BCH lower bound showing
`maxUniformPhaseCapacity (ZMod 2) n 2 = Ω(2^n / n^2)` for `2 ≤ n`. -/
theorem binary_uniform_two_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    (1 / 4 : ℝ) * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) ≤
      (maxUniformPhaseCapacity (ZMod 2) n 2 : ℝ) := by
  classical
  let m : ℕ := Nat.clog 2 (n + 1)
  have hm_pos : 1 ≤ m := Nat.clog_pos (by decide) (by omega)
  have hm_ne0 : m ≠ 0 := by omega
  have hle_pow : n + 1 ≤ 2 ^ m := Nat.le_pow_clog (by decide) (n + 1)
  have hpred_lt : 2 ^ m.pred < n + 1 := by
    by_contra hle
    have hm_le : m ≤ m.pred := (Nat.clog_le_iff_le_pow (by decide)).mpr (not_lt.mp hle)
    rw [Nat.pred_eq_sub_one] at hm_le
    omega
  have hpow_le_2n : 2 ^ m ≤ 2 * n := by
    have hsucc : m.pred + 1 = m := Nat.succ_pred_eq_of_pos hm_pos
    have hle_pred : 2 ^ m.pred ≤ n := Nat.lt_succ_iff.mp hpred_lt
    rw [← hsucc, pow_succ']
    exact Nat.mul_le_mul_left 2 hle_pred
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 m
  have hcardK_nat : Nat.card K = 2 ^ m := GaloisField.card 2 m hm_ne0
  have hfinK : Finite K := Nat.finite_of_card_ne_zero (by rw [hcardK_nat]; positivity)
  let : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 ^ m := by rwa [← Nat.card_eq_fintype_card]
  have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hadd_self : ∀ x : K, x + x = 0 := fun x ↦ by rw [← two_mul, h2K, zero_mul]
  have hz2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a ↦ by
    match a with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr rfl
  have hcube : ∀ x y : K, x ^ 3 + y ^ 3 + (x + y) ^ 3 = x * y * (x + y) := fun x y ↦ by
    calc x ^ 3 + y ^ 3 + (x + y) ^ 3
      _ = 2 * (x ^ 3 + y ^ 3 + x * y * (x + y)) + x * y * (x + y) := by ring
      _ = x * y * (x + y) := by rw [h2K, zero_mul, zero_add]
  let U : Finset K := Finset.univ.erase 0
  have hUcard : U.card = 2 ^ m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardK]
  let eU := U.equivFin.symm
  let α : Fin n → K := fun i ↦ (eU ⟨i.1, lt_of_lt_of_le i.2 (by omega : n ≤ U.card)⟩).1
  have hα_inj : Function.Injective α := fun i j hij ↦ by
    have hinj := eU.injective (Subtype.ext hij)
    exact Fin.ext (congrArg (Fin.val : Fin U.card → ℕ) hinj)
  have hα_ne0 : ∀ i : Fin n, α i ≠ 0 := fun i ↦
    (Finset.mem_erase.mp (eU ⟨i.1, lt_of_lt_of_le i.2 (by omega : n ≤ U.card)⟩).2).1
  let H : (Fin n → ZMod 2) → K × K := fun v ↦
    (∑ i : Fin n, if v i = 0 then 0 else α i,
     ∑ i : Fin n, if v i = 0 then 0 else (α i) ^ 3)
  have hH_add : ∀ u v : Fin n → ZMod 2, H (u + v) = H u + H v := fun u v ↦ by
    have hpt : ∀ (a b : ZMod 2) (c : K),
        (if a + b = 0 then (0 : K) else c) =
          (if a = 0 then 0 else c) + (if b = 0 then 0 else c) := fun a b c ↦ by
      rcases hz2_cases a with rfl | rfl <;> rcases hz2_cases b with rfl | rfl
      · simp
      · simp
      · simp
      · rw [show (1 + 1 : ZMod 2) = 0 from rfl]
        simp [hadd_self]
    ext <;> simp only [H, Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib] <;>
      exact Finset.sum_congr rfl fun i _ ↦ hpt (u i) (v i) _
  let C : Finset (Fin n → ZMod 2) := Finset.univ.filter fun v ↦ H v = 0
  have hfiber : ∀ y : K × K, (Finset.univ.filter fun v : Fin n → ZMod 2 ↦ H v = y).card ≤
      C.card := fun y ↦ by
    by_cases he : (Finset.univ.filter fun v : Fin n → ZMod 2 ↦ H v = y).Nonempty
    · obtain ⟨v₀, hv₀⟩ := he
      have hv₀y : H v₀ = y := (Finset.mem_filter.mp hv₀).2
      refine Finset.card_le_card_of_injOn (fun v ↦ v + v₀) (fun v hv ↦ ?_)
        (fun a _ b _ hab ↦ add_right_cancel hab)
      rw [Finset.mem_coe, Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hH_add, hv.2, hv₀y]
      ext <;> simp [hadd_self]
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty]; exact Nat.zero_le _
  have hCcard_bound : 2 ^ n ≤ Fintype.card (K × K) * C.card := by
    have hsplit : (Finset.univ : Finset (Fin n → ZMod 2)).card =
        ∑ y ∈ (Finset.univ : Finset (K × K)),
          (Finset.univ.filter fun v : Fin n → ZMod 2 ↦ H v = y).card :=
      Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
    have hle_sum : ∑ y ∈ (Finset.univ : Finset (K × K)),
        (Finset.univ.filter fun v : Fin n → ZMod 2 ↦ H v = y).card ≤
        ∑ _y ∈ (Finset.univ : Finset (K × K)), C.card :=
      Finset.sum_le_sum fun y _ ↦ hfiber y
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle_sum
    have hcard_dom : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
      simp [ZMod.card]
    linarith
  have hCdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 5 ≤ hammingDist x y := by
    intro x hx y hy hne
    have hHx : H x = 0 := (Finset.mem_filter.mp hx).2
    have hHy : H y = 0 := (Finset.mem_filter.mp hy).2
    let v : Fin n → ZMod 2 := x - y
    have hv_ne0 : v ≠ 0 := sub_ne_zero.mpr hne
    have hv_eq : v = x + y := funext fun i ↦ by
      change x i - y i = x i + y i
      rcases hz2_cases (y i) with h0 | h1
      · simp [h0]
      · rw [h1, sub_eq_add_neg, show (-1 : ZMod 2) = 1 from rfl]
    have hHv : H v = 0 := by rw [hv_eq, hH_add, hHx, hHy, add_zero]
    rw [hammingDist_comm, hammingDist_eq_hammingNorm,
      show (-y + x : Fin n → ZMod 2) = v from neg_add_eq_sub y x]
    by_contra hlt5
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ v i ≠ 0
    have hScard : S.card = hammingNorm v := rfl
    have hSne : S.Nonempty := by
      by_contra hempty
      apply hv_ne0; ext i
      by_contra hvi
      exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩⟩
    have hS_sum1 : ∑ i ∈ S, α i = 0 := by
      have h1 : (H v).1 = 0 := congrArg Prod.fst hHv
      have hrew2 : ∑ i ∈ S, α i = ∑ i ∈ S, if v i = 0 then (0 : K) else α i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      calc ∑ i ∈ S, α i
        _ = ∑ i ∈ S, if v i = 0 then (0 : K) else α i := hrew2
        _ = ∑ i : Fin n, if v i = 0 then (0 : K) else α i := by
            refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
            have hvi0 : v i = 0 := by
              by_contra hne0; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0⟩)
            simp [hvi0]
        _ = 0 := h1
    have hS_sum3 : ∑ i ∈ S, (α i) ^ 3 = 0 := by
      have h3 : (H v).2 = 0 := congrArg Prod.snd hHv
      have hrew2 : ∑ i ∈ S, (α i) ^ 3 = ∑ i ∈ S, if v i = 0 then (0 : K) else (α i) ^ 3 :=
        Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      calc ∑ i ∈ S, (α i) ^ 3
        _ = ∑ i ∈ S, if v i = 0 then (0 : K) else (α i) ^ 3 := hrew2
        _ = ∑ i : Fin n, if v i = 0 then (0 : K) else (α i) ^ 3 := by
            refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
            have hvi0 : v i = 0 := by
              by_contra hne0; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0⟩)
            simp [hvi0]
        _ = 0 := h3
    have hSpos : 1 ≤ S.card := hSne.card_pos
    have hSle4 : S.card ≤ 4 := by omega
    interval_cases hcard : S.card
    · obtain ⟨a, hS⟩ := Finset.card_eq_one.mp hcard
      rw [hS, Finset.sum_singleton] at hS_sum1
      exact hα_ne0 a hS_sum1
    · obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp hcard
      rw [hS, Finset.sum_pair hab] at hS_sum1
      have heq : α a = α b := by
        calc α a = α a + (α b + α b) := by rw [hadd_self, add_zero]
          _ = (α a + α b) + α b := by rw [add_assoc]
          _ = α b := by rw [hS_sum1, zero_add]
      exact hab (hα_inj heq)
    · obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := Finset.card_eq_three.mp hcard
      rw [hS] at hS_sum1 hS_sum3
      have h1_pair : α a + α b + α c = 0 := by
        simpa [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hab, hac, hbc,
          add_assoc] using hS_sum1
      have h3_pair : (α a) ^ 3 + (α b) ^ 3 + (α c) ^ 3 = 0 := by
        simpa [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hab, hac, hbc,
          add_assoc] using hS_sum3
      have hc_eq : α c = α a + α b := by
        calc α c = (α a + α a) + (α b + α b) + α c := by
              rw [hadd_self, hadd_self, zero_add, zero_add]
          _ = (α a + α b + α c) + (α a + α b) := by ring
          _ = α a + α b := by rw [h1_pair, zero_add]
      have hc_eq' : (α c) ^ 3 = (α a + α b) ^ 3 := congrArg (· ^ 3) hc_eq
      have hprod : α a * α b * (α a + α b) = 0 := by
        rw [← hcube (α a) (α b), ← hc_eq', h3_pair]
      rw [← hc_eq] at hprod
      exact mul_ne_zero (mul_ne_zero (hα_ne0 a) (hα_ne0 b)) (hα_ne0 c) hprod
    · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hS⟩ := Finset.card_eq_four.mp hcard
      rw [hS] at hS_sum1 hS_sum3
      have h1_sum : α a + α b + (α c + α d) = 0 := by
        simpa [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hab, hac, had, hbc, hbd,
          hcd, add_assoc] using hS_sum1
      have h3_sum : (α a) ^ 3 + (α b) ^ 3 + ((α c) ^ 3 + (α d) ^ 3) = 0 := by
        simpa [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hab, hac, had, hbc, hbd,
          hcd, add_assoc] using hS_sum3
      let s : K := α a + α b
      have hcd_eq : α c + α d = s := by
        calc α c + α d = s + (α a + α b + (α c + α d)) := by
              dsimp [s]; rw [← add_assoc (α a + α b), hadd_self, zero_add]
          _ = s := by rw [h1_sum, add_zero]
      have hs_ne0 : s ≠ 0 := fun hs0 ↦ hab (hα_inj (by
        calc α a = α a + (α b + α b) := by rw [hadd_self, add_zero]
          _ = s + α b := by dsimp [s]; rw [add_assoc]
          _ = α b := by rw [hs0, zero_add]))
      have hab3 : (α a) ^ 3 + (α b) ^ 3 = s ^ 3 + s * (α a * α b) := by
        have h := hcube (α a) (α b)
        calc (α a) ^ 3 + (α b) ^ 3
          _ = ((α a) ^ 3 + (α b) ^ 3 + (α a + α b) ^ 3) + (α a + α b) ^ 3 := by
              rw [add_assoc, hadd_self, add_zero]
          _ = (α a * α b * s) + s ^ 3 := by rw [h]
          _ = s ^ 3 + s * (α a * α b) := by ring
      have hcd3 : (α c) ^ 3 + (α d) ^ 3 = s ^ 3 + s * (α c * α d) := by
        have h := hcube (α c) (α d)
        calc (α c) ^ 3 + (α d) ^ 3
          _ = ((α c) ^ 3 + (α d) ^ 3 + (α c + α d) ^ 3) + (α c + α d) ^ 3 := by
              rw [add_assoc, hadd_self, add_zero]
          _ = (α c * α d * s) + s ^ 3 := by rw [h, hcd_eq]
          _ = s ^ 3 + s * (α c * α d) := by ring
      have hmul_eq0 : s * (α a * α b + α c * α d) = 0 := by
        calc s * (α a * α b + α c * α d)
          _ = (s ^ 3 + s ^ 3) + (s * (α a * α b) + s * (α c * α d)) := by
              rw [hadd_self, zero_add]; ring
          _ = ((α a) ^ 3 + (α b) ^ 3) + ((α c) ^ 3 + (α d) ^ 3) := by rw [hab3, hcd3]; ring
          _ = 0 := h3_sum
      have hprod_eq : α a * α b = α c * α d := by
        have h0 := (mul_eq_zero.mp hmul_eq0).resolve_left hs_ne0
        calc α a * α b = (α a * α b + α c * α d) + α c * α d := by
              rw [add_assoc, hadd_self, add_zero]
          _ = α c * α d := by rw [h0, zero_add]
      have hquad : (α a - α c) * (α a - α d) = 0 := by
        calc (α a - α c) * (α a - α d)
          _ = (α a) ^ 2 - (α c + α d) * α a + α c * α d := by ring
          _ = (α a) ^ 2 - (α a + α b) * α a + α a * α b := by rw [hcd_eq, hprod_eq]
          _ = 0 := by ring
      rcases mul_eq_zero.mp hquad with h1 | h2
      · exact hac (hα_inj (sub_eq_zero.mp h1))
      · exact had (hα_inj (sub_eq_zero.mp h2))
  have hC_indep :
      (cayleyNoiseGraph (TauCeti.hammingBall (0 : Fin n → ZMod 2) 2)).IsIndepSet
        (C : Set (Fin n → ZMod 2)) :=
    (cor_independence_characterization (TauCeti.hammingBall (0 : Fin n → ZMod 2) 2) C).mpr
      (by
        rintro z ⟨⟨x, hx, y, hy, rfl⟩, ⟨ω₁, hω₁, ω₂, hω₂, hω⟩⟩
        change ω₁ - ω₂ = x - y at hω
        rw [Set.mem_singleton_iff, sub_eq_zero]
        by_contra hne
        have hd : 5 ≤ hammingDist x y := hCdist x hx y hy hne
        have h1 : hammingDist x y = hammingDist ω₁ ω₂ := by
          rw [hammingDist_comm, hammingDist_eq_hammingNorm, hammingDist_comm ω₁ ω₂,
            hammingDist_eq_hammingNorm, neg_add_eq_sub, neg_add_eq_sub, ← hω]
        have htri : hammingDist ω₁ ω₂ ≤ hammingDist ω₁ 0 + hammingDist 0 ω₂ :=
          hammingDist_triangle ω₁ 0 ω₂
        rw [hammingDist_zero_right, hammingDist_zero_left] at htri
        have hn1 : hammingNorm ω₁ ≤ 2 := by
          simpa [hammingDist_zero_left] using TauCeti.mem_hammingBall.mp hω₁
        have hn2 : hammingNorm ω₂ ≤ 2 := by
          simpa [hammingDist_zero_left] using TauCeti.mem_hammingBall.mp hω₂
        omega)
  have hC_le_cap : C.card ≤ maxUniformPhaseCapacity (ZMod 2) n 2 := by
    rw [maxUniformPhaseCapacity_def, cor_exact_capacity_identity]
    exact hC_indep.card_le_indepNum
  have hKK : Fintype.card (K × K) = (2 ^ m) ^ 2 := by
    rw [Fintype.card_prod, hcardK, sq]
  have hle_R : (2 : ℝ) ^ n ≤ (maxUniformPhaseCapacity (ZMod 2) n 2 : ℝ) * (4 * (n : ℝ) ^ 2) := by
    have h1 : 2 ^ n ≤ (2 ^ m) ^ 2 * C.card := hKK ▸ hCcard_bound
    have h2 : (2 ^ m) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left hpow_le_2n 2
    have h3 : 2 ^ n ≤ (4 * n ^ 2) * maxUniformPhaseCapacity (ZMod 2) n 2 := by
      calc 2 ^ n
        _ ≤ (2 ^ m) ^ 2 * C.card := h1
        _ ≤ (2 * n) ^ 2 * maxUniformPhaseCapacity (ZMod 2) n 2 :=
            Nat.mul_le_mul h2 hC_le_cap
        _ = (4 * n ^ 2) * maxUniformPhaseCapacity (ZMod 2) n 2 := by ring
    exact_mod_cast (by linarith : 2 ^ n ≤ maxUniformPhaseCapacity (ZMod 2) n 2 * (4 * n ^ 2))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [show (1 / 4 : ℝ) * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) = (2 : ℝ) ^ n / (4 * (n : ℝ) ^ 2) by ring,
    div_le_iff₀ (by positivity)]
  exact hle_R

/-- Two-sided asymptotic scaling `α(Γ_n) = Θ(2^n / n^2)` and `ϑ(Γ_n) = O(2^n / n^2)` in the
binary uniform-locality regime (`t = 2`, `2 ≤ n`). -/
theorem binary_uniform_two_asymptotic_theta {n : ℕ} (hn : 2 ≤ n) :
    (1 / 4 : ℝ) * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) ≤ (maxUniformPhaseCapacity (ZMod 2) n 2 : ℝ) ∧
    (maxUniformPhaseCapacity (ZMod 2) n 2 : ℝ) =
      ((cayleyNoiseGraph (TauCeti.hammingBall (0 : Fin n → ZMod 2) 2)).indepNum : ℝ) ∧
    ((cayleyNoiseGraph (TauCeti.hammingBall (0 : Fin n → ZMod 2) 2)).indepNum : ℝ) ≤
      (cayleyNoiseGraph (TauCeti.hammingBall (0 : Fin n → ZMod 2) 2)).lovaszTheta ∧
    (cayleyNoiseGraph (TauCeti.hammingBall (0 : Fin n → ZMod 2) 2)).lovaszTheta ≤
      2 * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) := by
  refine ⟨binary_uniform_two_lower_bound hn, ?_, (cayleyNoiseGraph _).indepNum_le_lovaszTheta,
    (lovaszTheta_binary_uniform_le hn).2⟩
  rw [maxUniformPhaseCapacity_def, cor_exact_capacity_identity]

end ZeroErrorAndTheta

end Papers.arxiv_2603_22336
