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

public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Coding.JohnsonElias
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2603_22336.Defs
public import Papers.arxiv_2603_22336.KnillLaflamme
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import PaperLib.InformationTheory.Coding.SingletonBound
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Spectral Non-Collision and Classical Coding Transfer

Formalization of Sections 2.2, 2.3, and 3 of `arXiv:2603.22336v1`: logical dimension and projector
of `fourierSupportCode`, spectral translation, exact harmonic non-collision criteria for detection
and correction, Hamming-distance equivalence, exact uniform capacity `A_{|F|}(n, 2t + 1)`, classical
upper/asymptotic rate bounds, and unique minimum-Hamming-distance decoding.

## Main declarations
* `fourierSupportCode_finrank`, `starProjection_fourierSupportCode_apply`,
  `starProjection_fourierSupportCode_fourierVec`, `spectral_translation`, `phaseOp_sum_fourierVec`
* `fourierSupportCode_detects_iff`, `fourierSupportCode_detects_iff_eq_singleton_zero`,
  `thm_main_detection`, `hammingBall_zero_sub_hammingBall_zero`,
  `fourierSupportCode_corrects_iff`, `cor_correction_general`, `cor_correction_uniform`
* `detects_uniform_iff_pairwise_dist`, `detects_uniform_iff_hammingMinDist`,
  `corrects_uniform_iff_pairwise_dist`, `corrects_uniform_iff_hammingMinDist`,
  `maxUniformPhaseCapacity_eq_maxHammingCodeCard`
* `uniform_sphere_packing_mul_bound`, `uniform_sphere_packing_bound`, `uniform_singleton_bound`,
  `uniform_gilbert_varshamov_finite_rate_bound`, `uniform_gilbert_varshamov_rate_bound`,
  `uniform_hamming_finite_rate_bound`, `uniform_hamming_asymptotic_rate_bound`,
  `decoding_equivalence`, `maxUniformPhaseCapacity_zmod_two_three_one`

## Source correspondence
* `main_quantum.tex` (`arXiv:2603.22336v1`):
  * Lemma 2.2: `spectral_translation`, `phaseOp_sum_fourierVec`
  * Section 2.3: `fourierSupportCode_finrank`,
    `starProjection_fourierSupportCode_apply`, `starProjection_fourierSupportCode_fourierVec`
  * Theorem 2.5: `fourierSupportCode_detects_iff`,
    `fourierSupportCode_detects_iff_eq_singleton_zero`, `thm_main_detection`
  * Corollary 2.6: `hammingBall_zero_sub_hammingBall_zero`,
    `fourierSupportCode_corrects_iff`, `cor_correction_general`, `cor_correction_uniform`
  * Theorem 3.1: `detects_uniform_iff_pairwise_dist`,
    `detects_uniform_iff_hammingMinDist`, `corrects_uniform_iff_pairwise_dist`,
    `corrects_uniform_iff_hammingMinDist`
  * Corollary 3.2: `maxUniformPhaseCapacity_eq_maxHammingCodeCard`
  * Corollary 3.3: `uniform_sphere_packing_mul_bound`,
    `uniform_sphere_packing_bound`, `uniform_singleton_bound`
  * Corollary 3.4: `uniform_gilbert_varshamov_finite_rate_bound`,
    `uniform_gilbert_varshamov_rate_bound`, `uniform_hamming_finite_rate_bound`,
    `uniform_hamming_asymptotic_rate_bound`
  * Proposition 3.5: `decoding_equivalence`

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2603_22336

open scoped BigOperators ComplexConjugate InnerProductSpace Pointwise Topology

/-! ### 1. Dimension, orthogonal projection, and spectral translation -/

section FourierSupportProjector

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- The logical dimension `Module.finrank ℂ (fourierSupportCode S)` of a Fourier-support code equals
the cardinality `S.card` of its spectral support `S`. -/
@[simp]
theorem fourierSupportCode_finrank (S : Finset (Fin n → F)) :
    Module.finrank ℂ (fourierSupportCode S) = S.card := by
  classical
  have hli : LinearIndependent ℂ (fun s : S ↦ fourierVec s.1) :=
    orthonormal_fourierVec.linearIndependent.comp Subtype.val Subtype.val_injective
  have hset : (Set.range fun s : S ↦ fourierVec s.1) = fourierVec '' (S : Set (Fin n → F)) := by
    ext x; simp
  rw [fourierSupportCode_def, ← hset, finrank_span_eq_card hli, Fintype.card_coe]

/-- Explicit rank-`S.card` Fourier expansion of the orthogonal projector onto
`fourierSupportCode S`: `P_S ψ = ∑ s ∈ S, ⟪fourierVec s, ψ⟫_ℂ • fourierVec s`. -/
theorem starProjection_fourierSupportCode_apply (S : Finset (Fin n → F))
    (ψ : EuclideanSpace ℂ (Fin n → F)) :
    (fourierSupportCode S).starProjection ψ = ∑ s ∈ S, ⟪fourierVec s, ψ⟫_ℂ • fourierVec s := by
  classical
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ (fourierVec_mem_fourierSupportCode hs))
    fun w hw ↦ ?_
  rw [fourierSupportCode_def] at hw
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv ↦ by rw [inner_add_right, hu, hv, add_zero])
    (fun c u _ hu ↦ by rw [inner_smul_right, hu, mul_zero]) hw
  rintro _ ⟨s₀, hs₀, rfl⟩
  rw [inner_sub_left, sum_inner]
  have hterm : ∀ s ∈ S, ⟪⟪fourierVec s, ψ⟫_ℂ • fourierVec s, fourierVec s₀⟫_ℂ =
      if s = s₀ then ⟪ψ, fourierVec s₀⟫_ℂ else 0 := fun s _ ↦ by
    rw [inner_smul_left, inner_fourierVec]
    split_ifs with hss₀
    · subst hss₀; rw [mul_one]; exact inner_conj_symm ψ (fourierVec s)
    · rw [mul_zero]
  have hs₀' : s₀ ∈ S := hs₀
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [hs₀']

/-- Orthogonal projection of a Fourier basis state `fourierVec s` onto `fourierSupportCode S`
equals `fourierVec s` when `s ∈ S` and `0` otherwise. -/
@[simp]
theorem starProjection_fourierSupportCode_fourierVec [DecidableEq F]
    (S : Finset (Fin n → F)) (s : Fin n → F) :
    (fourierSupportCode S).starProjection (fourierVec s) =
      if s ∈ S then fourierVec s else 0 := by
  rw [starProjection_fourierSupportCode_apply]
  simp only [inner_fourierVec, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq']

/-- Diagonal phase operators act as rigid translations on Fourier basis states:
`phaseOp ω (fourierVec s) = fourierVec (s + ω)`. -/
theorem spectral_translation (s ω : Fin n → F) :
    phaseOp ω (fourierVec s) = fourierVec (s + ω) :=
  phaseOp_fourierVec ω s

/-- Action of a diagonal phase operator `phaseOp ω` on a spectral superposition
`∑ s ∈ S, α s • fourierVec s` by rigid index translation `s ↦ s + ω`. -/
theorem phaseOp_sum_fourierVec (ω : Fin n → F) (S : Finset (Fin n → F))
    (α : (Fin n → F) → ℂ) :
    phaseOp ω (∑ s ∈ S, α s • fourierVec s) = ∑ s ∈ S, α s • fourierVec (s + ω) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [map_smul, phaseOp_fourierVec]

end FourierSupportProjector

/-! ### 2. Exact harmonic non-collision and phase-error correction -/

section NonCollision

private lemma singleton_zero_subset_diff_inter {G : Type*} [AddGroup G]
    {A B : Set G} (hA : A.Nonempty) (h0 : (0 : G) ∈ B) : ({0} : Set G) ⊆ (A - A) ∩ B := by
  rintro _ rfl; obtain ⟨a₀, ha₀⟩ := hA; exact ⟨⟨a₀, ha₀, a₀, ha₀, sub_self a₀⟩, h0⟩

private lemma diff_inter_subset_zero_iff {G : Type*} [AddGroup G] (A B : Set G) :
    (A - A) ∩ B ⊆ {0} ↔ ∀ s₁ ∈ A, ∀ s₂ ∈ A, s₁ - s₂ ∈ B → s₁ - s₂ = 0 := by
  constructor
  · intro h s₁ hs₁ s₂ hs₂ hB; exact Set.mem_singleton_iff.mp (h ⟨⟨s₁, hs₁, s₂, hs₂, rfl⟩, hB⟩)
  · rintro h _ ⟨⟨s₁, hs₁, s₂, hs₂, rfl⟩, hB⟩; exact Set.mem_singleton_iff.mpr (h s₁ hs₁ s₂ hs₂ hB)

private lemma hammingNorm_sub_eq_hammingDist {ι α : Type*} [Fintype ι] [AddGroup α] [DecidableEq α]
    (u w : ι → α) : hammingNorm (u - w) = hammingDist u w := by
  simp [hammingNorm, hammingDist, sub_eq_zero]

private lemma proj_phaseOp_proj_eq_scalar_iff {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S : Finset (Fin n → F)) (ω : Fin n → F) :
    (∃ μ : ℂ,
      (fourierSupportCode S).starProjection.comp
        ((phaseOp ω).comp (fourierSupportCode S).starProjection) =
        μ • (fourierSupportCode S).starProjection) ↔
      ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ - s₂ = ω → ω = 0 := by
  classical
  constructor
  · rintro ⟨μ, hμ⟩ s₁ hs₁ s₂ hs₂ hsub
    by_contra hω0
    have hdiag : μ = 0 := by
      have happ := congrArg (fun L : EuclideanSpace ℂ (Fin n → F) →L[ℂ] _ ↦
        ⟪fourierVec s₂, L (fourierVec s₂)⟫_ℂ) hμ
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        starProjection_fourierSupportCode_fourierVec, hs₂, ↓reduceIte,
        phaseOp_fourierVec, inner_smul_right, inner_fourierVec] at happ
      have hne2 : s₂ ≠ s₂ + ω := fun h ↦ hω0 (by simpa using congrArg (· - s₂) h.symm)
      by_cases hmem : s₂ + ω ∈ S <;> simp [hmem, hne2] at happ <;> exact happ.symm
    subst hdiag
    have hoff := congrArg (fun L : EuclideanSpace ℂ (Fin n → F) →L[ℂ] _ ↦
      ⟪fourierVec s₁, L (fourierVec s₂)⟫_ℂ) hμ
    have hs₁eq : s₂ + ω = s₁ := by rw [← hsub, add_sub_cancel]
    simp only [ContinuousLinearMap.comp_apply, zero_smul, zero_apply,
      starProjection_fourierSupportCode_fourierVec, hs₂, ↓reduceIte,
      phaseOp_fourierVec, hs₁eq, hs₁, inner_fourierVec, inner_zero_right] at hoff
    exact one_ne_zero hoff
  · intro hno
    by_cases hω0 : ω = 0
    · subst hω0; refine ⟨1, ?_⟩; ext ψ : 1
      simp only [ContinuousLinearMap.comp_apply, phaseOp_zero, ContinuousLinearMap.id_apply,
        one_smul]
      rw [starProjection_fourierSupportCode_apply S ψ, map_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [map_smul, starProjection_fourierSupportCode_fourierVec]; simp [hs]
    · refine ⟨0, ?_⟩; ext ψ : 1
      simp only [ContinuousLinearMap.comp_apply, zero_smul, zero_apply]
      rw [starProjection_fourierSupportCode_apply S ψ, map_sum, map_sum]
      refine Finset.sum_eq_zero fun s₂ hs₂ ↦ ?_
      rw [map_smul, phaseOp_fourierVec, map_smul, starProjection_fourierSupportCode_fourierVec]
      have hnmem : s₂ + ω ∉ S := fun hs₁ ↦ hω0 (hno (s₂ + ω) hs₁ s₂ hs₂ (add_sub_cancel_left _ _))
      simp [hnmem]

private lemma phaseOp_adjoint_comp_phaseOp {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (ω₁ ω₂ : Fin n → F) : (phaseOp ω₁).adjoint.comp (phaseOp ω₂) = phaseOp (ω₂ - ω₁) := by
  rw [phaseOp_adjoint, phaseOp_comp_phaseOp, neg_add_eq_sub]

/-- For any spectral support `S` and any phase-error set `Ω`, `fourierSupportCode S` detects
`phaseErrorFamily Ω` if and only if `((S : Set _) - (S : Set _)) ∩ (Ω : Set _) ⊆ {0}`. -/
theorem fourierSupportCode_detects_iff {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S Ω : Finset (Fin n → F)) :
    Detects (fourierSupportCode S) (phaseErrorFamily Ω) ↔
      ((S : Set (Fin n → F)) - (S : Set (Fin n → F))) ∩ (Ω : Set (Fin n → F)) ⊆ {0} := by
  rw [knill_laflamme_detection, diff_inter_subset_zero_iff]
  constructor
  · intro h s₁ hs₁ s₂ hs₂ hω
    have hp := h ⟨s₁ - s₂, hω⟩
    rw [phaseErrorFamily_apply] at hp
    exact (proj_phaseOp_proj_eq_scalar_iff S (s₁ - s₂)).mp hp s₁ hs₁ s₂ hs₂ rfl
  · rintro h ⟨ω, hω⟩
    rw [phaseErrorFamily_apply]
    refine (proj_phaseOp_proj_eq_scalar_iff S ω).mpr fun s₁ hs₁ s₂ hs₂ hsub ↦ ?_
    rw [← hsub]
    exact h s₁ hs₁ s₂ hs₂ (by simpa [hsub] using hω)

/-- When `S` is nonempty and `0 ∈ Ω`, phase-error detection of `phaseErrorFamily Ω` by
`fourierSupportCode S` is equivalent to the exact set equality `(S - S) ∩ Ω = {0}`. -/
theorem fourierSupportCode_detects_iff_eq_singleton_zero {F : Type*} [Field F] [Fintype F]
    {n : ℕ} {S Ω : Finset (Fin n → F)} (hS : S.Nonempty) (h0 : (0 : Fin n → F) ∈ Ω) :
    Detects (fourierSupportCode S) (phaseErrorFamily Ω) ↔
      ((S : Set (Fin n → F)) - (S : Set (Fin n → F))) ∩ (Ω : Set (Fin n → F)) = {0} := by
  rw [fourierSupportCode_detects_iff]
  exact ⟨fun h ↦ Set.Subset.antisymm h (singleton_zero_subset_diff_inter (by simpa using hS) h0),
    fun h ↦ h.subset⟩

/-- Exact harmonic non-collision criterion for uniform `t`-local phase-error detection:
for any nonempty support `S`, `fourierSupportCode S` detects
`phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → F) t)` iff `(S - S) ∩ E_t = {0}`. -/
theorem thm_main_detection {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n t : ℕ} {S : Finset (Fin n → F)} (hS : S.Nonempty) :
    Detects (fourierSupportCode S) (phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → F) t)) ↔
      ((S : Set (Fin n → F)) - (S : Set (Fin n → F))) ∩
        (TauCeti.hammingBall (0 : Fin n → F) t : Set (Fin n → F)) = {0} :=
  fourierSupportCode_detects_iff_eq_singleton_zero hS
    (TauCeti.self_mem_hammingBall (0 : Fin n → F) t)

/-- Uniform `t`-local Hamming balls satisfy the exact Minkowski difference identity
`E_t - E_t = E_{2t}` over every finite field `F`. -/
theorem hammingBall_zero_sub_hammingBall_zero (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n t : ℕ) :
    ((TauCeti.hammingBall (0 : Fin n → F) t : Set (Fin n → F)) -
        (TauCeti.hammingBall (0 : Fin n → F) t : Set (Fin n → F))) =
      (TauCeti.hammingBall (0 : Fin n → F) (2 * t) : Set (Fin n → F)) := by
  ext v; simp only [Set.mem_sub, Finset.mem_coe, TauCeti.mem_hammingBall, hammingDist_zero_left]
  constructor
  · rintro ⟨u, hu, w, hw, rfl⟩
    calc hammingNorm (u - w) = hammingDist u w := hammingNorm_sub_eq_hammingDist u w
      _ ≤ hammingDist u 0 + hammingDist 0 w := hammingDist_triangle u 0 w
      _ = hammingNorm u + hammingNorm w := by
          rw [hammingDist_zero_right, hammingDist_comm, hammingDist_zero_right]
      _ ≤ 2 * t := by omega
  · intro hv
    let supp : Finset (Fin n) := Finset.univ.filter fun i ↦ v i ≠ 0
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq (min_le_right t supp.card)
    let u : Fin n → F := fun i ↦ if i ∈ A then v i else 0
    let w : Fin n → F := fun i ↦ if i ∈ supp \ A then -v i else 0
    refine ⟨u, ?_, w, ?_, ?_⟩
    · have hsub : (Finset.univ.filter fun i ↦ u i ≠ 0) ⊆ A := fun i hi ↦ by
        simp only [u, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_contra hnA; simp [hnA] at hi
      exact (Finset.card_le_card hsub).trans (hA_card.trans_le (min_le_left t supp.card))
    · have hsub : (Finset.univ.filter fun i ↦ w i ≠ 0) ⊆ supp \ A := fun i hi ↦ by
        simp only [w, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_contra hnB; simp [hnB] at hi
      have hB_card : (supp \ A).card ≤ t := by
        rw [Finset.card_sdiff_of_subset hA_sub, hA_card, show supp.card = hammingNorm v from rfl]
        omega
      exact (Finset.card_le_card hsub).trans hB_card
    · ext i; simp only [Pi.sub_apply, u, w]
      by_cases hiA : i ∈ A
      · simp [hiA, show i ∉ supp \ A from fun hB ↦ (Finset.mem_sdiff.mp hB).2 hiA]
      · by_cases his : i ∈ supp
        · simp [hiA, Finset.mem_sdiff.mpr ⟨his, hiA⟩]
        · simp [hiA, show i ∉ supp \ A from fun hB ↦ his (Finset.mem_sdiff.mp hB).1,
            show v i = 0 by simpa [supp] using his]

/-- For any spectral support `S` and any phase-error set `Ω`, `fourierSupportCode S` is exactly
recoverable from `phaseErrorFamily Ω` if and only if `(S - S) ∩ (Ω - Ω) ⊆ {0}`. -/
theorem fourierSupportCode_corrects_iff {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S Ω : Finset (Fin n → F)) :
    Corrects (fourierSupportCode S) (phaseErrorFamily Ω) ↔
      ((S : Set (Fin n → F)) - (S : Set (Fin n → F))) ∩
        ((Ω : Set (Fin n → F)) - (Ω : Set (Fin n → F))) ⊆ {0} := by
  rw [corrects_iff_detects_products, knill_laflamme_detection, diff_inter_subset_zero_iff]
  constructor
  · rintro h s₁ hs₁ s₂ hs₂ ⟨ω₂, hω₂, ω₁, hω₁, hdiff⟩
    have hp := h (⟨ω₁, hω₁⟩, ⟨ω₂, hω₂⟩)
    simp only [phaseErrorFamily_apply, phaseOp_adjoint_comp_phaseOp] at hp
    have h0 := (proj_phaseOp_proj_eq_scalar_iff S (ω₂ - ω₁)).mp hp s₁ hs₁ s₂ hs₂ hdiff.symm
    rwa [← hdiff]
  · rintro h ⟨⟨ω₁, hω₁⟩, ⟨ω₂, hω₂⟩⟩
    simp only [phaseErrorFamily_apply, phaseOp_adjoint_comp_phaseOp]
    refine (proj_phaseOp_proj_eq_scalar_iff S (ω₂ - ω₁)).mpr fun s₁ hs₁ s₂ hs₂ hsub ↦ ?_
    rw [← hsub]
    exact h s₁ hs₁ s₂ hs₂ ⟨ω₂, hω₂, ω₁, hω₁, hsub.symm⟩

/-- Exact phase-error correction criterion for nonempty `S` and nonempty `Ω`:
`fourierSupportCode S` corrects `phaseErrorFamily Ω` if and only if `(S - S) ∩ (Ω - Ω) = {0}`. -/
theorem cor_correction_general {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {S Ω : Finset (Fin n → F)} (hS : S.Nonempty) (hΩ : Ω.Nonempty) :
    Corrects (fourierSupportCode S) (phaseErrorFamily Ω) ↔
      ((S : Set (Fin n → F)) - (S : Set (Fin n → F))) ∩
        ((Ω : Set (Fin n → F)) - (Ω : Set (Fin n → F))) = {0} := by
  rw [fourierSupportCode_corrects_iff]
  obtain ⟨ω₀, hω₀⟩ := hΩ
  have h0 : (0 : Fin n → F) ∈ (Ω : Set (Fin n → F)) - (Ω : Set (Fin n → F)) :=
    ⟨ω₀, hω₀, ω₀, hω₀, sub_self ω₀⟩
  exact ⟨fun h ↦ Set.Subset.antisymm h (singleton_zero_subset_diff_inter (by simpa using hS) h0),
    fun h ↦ h.subset⟩

/-- Exact phase-error correction criterion under uniform `t`-local phase noise: for any nonempty
support `S`, `fourierSupportCode S` corrects
`phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → F) t)` if and only if
`(S - S) ∩ E_{2t} = {0}`. -/
theorem cor_correction_uniform {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n t : ℕ} {S : Finset (Fin n → F)} (hS : S.Nonempty) :
    Corrects (fourierSupportCode S) (phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → F) t)) ↔
      ((S : Set (Fin n → F)) - (S : Set (Fin n → F))) ∩
        (TauCeti.hammingBall (0 : Fin n → F) (2 * t) : Set (Fin n → F)) = {0} := by
  rw [cor_correction_general hS ⟨0, TauCeti.self_mem_hammingBall (0 : Fin n → F) t⟩,
    hammingBall_zero_sub_hammingBall_zero]

end NonCollision

/-! ### 3. Distance equivalence and exact uniform phase capacity -/

section DistanceAndCapacity

private lemma diff_inter_hammingBall_zero_subset_zero_iff
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n r : ℕ}
    (S : Finset (Fin n → F)) :
    ((S : Set (Fin n → F)) - (S : Set (Fin n → F))) ∩
      (TauCeti.hammingBall (0 : Fin n → F) r : Set (Fin n → F)) ⊆ {0} ↔
      ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → r + 1 ≤ hammingDist s₁ s₂ := by
  rw [diff_inter_subset_zero_iff]
  constructor
  · intro h s₁ hs₁ s₂ hs₂ hne
    by_contra hlt
    have hle : hammingDist (0 : Fin n → F) (s₁ - s₂) ≤ r := by
      rw [hammingDist_zero_left, hammingNorm_sub_eq_hammingDist]; omega
    exact hne (sub_eq_zero.mp (h s₁ hs₁ s₂ hs₂ (TauCeti.mem_hammingBall.mpr hle)))
  · intro h s₁ hs₁ s₂ hs₂ hB
    rw [Finset.mem_coe, TauCeti.mem_hammingBall, hammingDist_zero_left,
      hammingNorm_sub_eq_hammingDist] at hB
    rw [sub_eq_zero]
    by_contra hne; have := h s₁ hs₁ s₂ hs₂ hne; omega

private lemma pairwise_dist_iff_hammingMinDist
    {F : Type*} [DecidableEq F] {n d : ℕ} {S : Finset (Fin n → F)} (hS : 2 ≤ S.card) :
    (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → d ≤ hammingDist s₁ s₂) ↔
      d ≤ (S : Set (Fin n → F)).hammingMinDist :=
  (Set.le_hammingMinDist_iff (Finset.one_lt_card_iff_nontrivial.mp (by omega))).symm

/-- Pairwise Hamming-distance characterization of uniform `t`-local phase-error detection:
`fourierSupportCode S` detects `phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → F) t)` if and
only if every pair of distinct elements in `S` has Hamming distance at least `t + 1`. -/
theorem detects_uniform_iff_pairwise_dist {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n t : ℕ} (S : Finset (Fin n → F)) :
    Detects (fourierSupportCode S) (phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → F) t)) ↔
      ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → t + 1 ≤ hammingDist s₁ s₂ := by
  rw [fourierSupportCode_detects_iff, diff_inter_hammingBall_zero_subset_zero_iff]

/-- Minimum-distance characterization of uniform `t`-local phase-error detection for nontrivial
supports (`2 ≤ S.card`): `fourierSupportCode S` detects
`phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → F) t)` if and only if
`t + 1 ≤ (S : Set (Fin n → F)).hammingMinDist`. -/
theorem detects_uniform_iff_hammingMinDist {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n t : ℕ} {S : Finset (Fin n → F)} (hS : 2 ≤ S.card) :
    Detects (fourierSupportCode S) (phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → F) t)) ↔
      t + 1 ≤ (S : Set (Fin n → F)).hammingMinDist := by
  rw [detects_uniform_iff_pairwise_dist, pairwise_dist_iff_hammingMinDist hS]

/-- Pairwise Hamming-distance characterization of uniform `t`-local phase-error correction:
`fourierSupportCode S` corrects `phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → F) t)` if and
only if every pair of distinct elements in `S` has Hamming distance at least `2 * t + 1`. -/
theorem corrects_uniform_iff_pairwise_dist {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n t : ℕ} (S : Finset (Fin n → F)) :
    Corrects (fourierSupportCode S)
        (phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → F) t)) ↔
      ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → 2 * t + 1 ≤ hammingDist s₁ s₂ := by
  rw [fourierSupportCode_corrects_iff, hammingBall_zero_sub_hammingBall_zero,
    diff_inter_hammingBall_zero_subset_zero_iff]

/-- Minimum-distance characterization of uniform `t`-local phase-error correction for nontrivial
supports (`2 ≤ S.card`): `fourierSupportCode S` corrects
`phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → F) t)` if and only if
`2 * t + 1 ≤ (S : Set (Fin n → F)).hammingMinDist`. -/
theorem corrects_uniform_iff_hammingMinDist {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n t : ℕ} {S : Finset (Fin n → F)} (hS : 2 ≤ S.card) :
    Corrects (fourierSupportCode S)
        (phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → F) t)) ↔
      2 * t + 1 ≤ (S : Set (Fin n → F)).hammingMinDist := by
  rw [corrects_uniform_iff_pairwise_dist, pairwise_dist_iff_hammingMinDist hS]

/-- Exact uniform phase-local capacity identity: the maximal logical dimension
`maxUniformPhaseCapacity F n t` achievable by a Fourier-support code under uniform `t`-local phase
noise equals the classical `|F|`-ary packing number `A_{|F|}(n, 2 * t + 1)`. -/
theorem maxUniformPhaseCapacity_eq_maxHammingCodeCard (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (n t : ℕ) :
    maxUniformPhaseCapacity F n t = TauCeti.maxHammingCodeCard (Fintype.card F) n (2 * t + 1) := by
  classical
  rw [maxUniformPhaseCapacity_def, maxPhaseCapacity_def]
  refine le_antisymm (Finset.sup_le fun S hS ↦ ?_) ?_
  · have hpair := (corrects_uniform_iff_pairwise_dist S).mp (Finset.mem_filter.mp hS).2.2
    exact TauCeti.card_le_maxHammingCodeCard hpair (Fintype.card_fin n) rfl
  · obtain ⟨C, hC, hcard⟩ :=
      TauCeti.exists_hammingCode_card_eq_maxHammingCodeCard (Fintype.card F) n (2 * t + 1)
    have hq : 1 ≤ Fintype.card F := Nat.one_le_of_lt Fintype.one_lt_card
    have hCpos : 0 < C.card := hcard ▸ TauCeti.maxHammingCodeCard_pos hq n (2 * t + 1)
    let e : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
    let emb : (Fin n → Fin (Fintype.card F)) ↪ (Fin n → F) :=
      ⟨fun x i ↦ e (x i), fun x y hxy ↦ funext fun i ↦ e.injective (congrFun hxy i)⟩
    let S : Finset (Fin n → F) := C.map emb
    have hdist : ∀ x y, hammingDist (emb x) (emb y) = hammingDist x y := fun x y ↦ by
      rw [hammingDist, hammingDist]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ,
        true_and]; exact e.injective.ne_iff
    have hSpair : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → 2 * t + 1 ≤ hammingDist s₁ s₂ := by
      intro s₁ hs₁ s₂ hs₂ hne
      rcases Finset.mem_map.mp hs₁ with ⟨x, hx, rfl⟩
      rcases Finset.mem_map.mp hs₂ with ⟨y, hy, rfl⟩
      rw [hdist]; exact hC x hx y hy fun h ↦ hne (congrArg emb h)
    have hSmem : S ∈ Finset.univ.filter fun S' : Finset (Fin n → F) ↦
        S'.Nonempty ∧
          Corrects (fourierSupportCode S')
            (phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → F) t)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ S, Finset.card_pos.mp (by simpa [S] using hCpos),
        (corrects_uniform_iff_pairwise_dist S).mpr hSpair⟩
    exact hcard.symm.trans_le ((Finset.card_map emb).symm.trans_le
      (Finset.le_sup (f := Finset.card) hSmem))

end DistanceAndCapacity

/-! ### 4. Classical finite-length bounds, asymptotic rate bounds, and ML decoding -/

section BoundsAndDecoding

private lemma maxHammingCodeCard_singleton_bound_aux (q n t : ℕ) (hq : 1 ≤ q) (ht : 2 * t ≤ n) :
    TauCeti.maxHammingCodeCard q n (2 * t + 1) ≤ q ^ (n - 2 * t) := by
  obtain ⟨C, hC, hcard⟩ := TauCeti.exists_hammingCode_card_eq_maxHammingCodeCard q n (2 * t + 1)
  rw [← hcard]
  rcases le_or_gt C.card 1 with hle1 | hgt1
  · exact hle1.trans (Nat.one_le_pow _ _ hq)
  · have hnt : (C : Set (Fin n → Fin q)).Nontrivial := Finset.one_lt_card_iff_nontrivial.mp hgt1
    have hd := (Set.le_hammingMinDist_iff hnt).mpr hC
    have hd_le_n : (C : Set (Fin n → Fin q)).hammingMinDist ≤ n := by
      simpa using (Set.hammingMinDist_le_card (C := (C : Set (Fin n → Fin q))))
    have hsing := Set.natCard_le_pow_card_sub_hammingMinDist_add_one hnt
    simp only [SetLike.coe_sort_coe, Nat.card_eq_fintype_card, Fintype.card_coe,
      Fintype.card_fin] at hsing
    exact hsing.trans (Nat.pow_le_pow_right hq (by omega))

private lemma tendsto_logb_add_one_div_self {q : ℕ} :
    Filter.Tendsto (fun n : ℕ ↦ Real.logb q ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (nhds 0) :=
  ((Real.tendsto_pow_logb_div_mul_add_atTop (b := q) 1 (-1) 1 one_ne_zero).comp
    (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop
      (tendsto_const_nhds (x := (1 : ℝ))))).congr' (by
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    simp only [Function.comp_apply, pow_one, one_mul, add_neg_cancel_right])

/-- Multiplicative sphere-packing (Hamming) upper bound on uniform phase-local quantum capacity:
`maxUniformPhaseCapacity F n t * V_{|F|}(n, t) ≤ |F| ^ n`. -/
theorem uniform_sphere_packing_mul_bound (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n t : ℕ) :
    maxUniformPhaseCapacity F n t * TauCeti.hammingBallVolume (Fintype.card F) n t ≤
      Fintype.card F ^ n := by
  rw [maxUniformPhaseCapacity_eq_maxHammingCodeCard]
  exact TauCeti.maxHammingCodeCard_mul_hammingBallVolume_le (Fintype.card F) n t

/-- Sphere-packing (Hamming) upper bound on uniform phase-local quantum capacity:
`(maxUniformPhaseCapacity F n t : ℝ) ≤ |F| ^ n / V_{|F|}(n, t)`. -/
theorem uniform_sphere_packing_bound (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n t : ℕ) :
    (maxUniformPhaseCapacity F n t : ℝ) ≤
      ((Fintype.card F : ℝ) ^ n) / (TauCeti.hammingBallVolume (Fintype.card F) n t : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos (Fintype.card F) n t))]
  exact_mod_cast uniform_sphere_packing_mul_bound F n t

/-- Singleton upper bound on uniform phase-local quantum capacity: whenever `2 * t ≤ n`,
`maxUniformPhaseCapacity F n t ≤ |F| ^ (n - 2 * t)`. -/
theorem uniform_singleton_bound (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n t : ℕ} (ht : 2 * t ≤ n) :
    maxUniformPhaseCapacity F n t ≤ Fintype.card F ^ (n - 2 * t) := by
  rw [maxUniformPhaseCapacity_eq_maxHammingCodeCard]
  exact maxHammingCodeCard_singleton_bound_aux (Fintype.card F) n t
    (Nat.one_le_of_lt Fintype.one_lt_card) ht

/-- Non-asymptotic Gilbert–Varshamov rate lower bound for uniform phase-local quantum capacity:
for `1 ≤ n` and `(2 * t : ℝ) / n ≤ 1 - 1 / |F|`,
`1 - H_{|F|}((2 * t) / n) ≤ log_{|F|}(maxUniformPhaseCapacity F n t) / n`. -/
theorem uniform_gilbert_varshamov_finite_rate_bound (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {n t : ℕ} (hn : 1 ≤ n)
    (ht : (2 * (t : ℝ)) / (n : ℝ) ≤ 1 - 1 / (Fintype.card F : ℝ)) :
    1 - Real.qaryEntropyBase (Fintype.card F) ((2 * (t : ℝ)) / (n : ℝ)) ≤
      Real.logb (Fintype.card F) (maxUniformPhaseCapacity F n t) / (n : ℝ) := by
  rw [maxUniformPhaseCapacity_eq_maxHammingCodeCard]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hn0 : (0 : ℝ) < n := by positivity
  have hMpos := TauCeti.maxHammingCodeCard_pos (q := Fintype.card F) (by omega) n (2 * t + 1)
  have hgv := TauCeti.pow_le_maxHammingCodeCard_mul_hammingBallVolume
    (q := Fintype.card F) (by omega) n (d := 2 * t + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hgv
  have hgvR : ((Fintype.card F : ℝ) ^ n) ≤
      (TauCeti.maxHammingCodeCard (Fintype.card F) n (2 * t + 1) : ℝ) *
        (TauCeti.hammingBallVolume (Fintype.card F) n (2 * t) : ℝ) := by exact_mod_cast hgv
  have ht' : ((2 * t : ℕ) : ℝ) / (n : ℝ) ≤ 1 - 1 / (Fintype.card F : ℝ) := by
    simpa [Nat.cast_mul] using ht
  have hvol : (TauCeti.hammingBallVolume (Fintype.card F) n (2 * t) : ℝ) ≤
      (Fintype.card F : ℝ) ^
        ((n : ℝ) * Real.qaryEntropyBase (Fintype.card F) ((2 * (t : ℝ)) / (n : ℝ))) := by
    simpa [Nat.cast_mul] using TauCeti.hammingBallVolume_le_rpow_qaryEntropyBase hq hn ht'
  have hlog := Real.logb_le_logb_of_le hq1 (by positivity)
    (hgvR.trans (mul_le_mul_of_nonneg_left hvol (by positivity)))
  rw [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one,
    Real.logb_mul (by positivity) (by positivity), Real.logb_rpow (by positivity) hq1.ne'] at hlog
  rw [le_div_iff₀ hn0]; linarith

/-- Asymptotic Gilbert–Varshamov rate transfer for uniform phase-local quantum capacity: for any
relative distance `δ ∈ [0, 1 - 1 / |F|]`, any error-weight schedule `t : ℕ → ℕ` with
`(2 * t n : ℝ) / n → δ`, and any `ε > 0`, eventually
`1 - H_{|F|}(δ) - ε ≤ log_{|F|}(maxUniformPhaseCapacity F n (t n)) / n`. -/
theorem uniform_gilbert_varshamov_rate_bound (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {t : ℕ → ℕ} {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) (1 - 1 / (Fintype.card F : ℝ)))
    (ht : Filter.Tendsto (fun n : ℕ ↦ (2 * (t n : ℝ)) / (n : ℝ)) Filter.atTop (nhds δ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      1 - Real.qaryEntropyBase (Fintype.card F) δ - ε ≤
        Real.logb (Fintype.card F) (maxUniformPhaseCapacity F n (t n)) / (n : ℝ) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  rcases eq_or_lt_of_le hδ.2 with rfl | hlt
  · filter_upwards [Filter.eventually_ge_atTop 1] with n _
    rw [Real.qaryEntropyBase_one_sub_inv hq, sub_self, zero_sub,
      maxUniformPhaseCapacity_eq_maxHammingCodeCard]
    have hM1 : (1 : ℝ) ≤ TauCeti.maxHammingCodeCard (Fintype.card F) n (2 * t n + 1) := by
      exact_mod_cast TauCeti.maxHammingCodeCard_pos (by omega) n (2 * t n + 1)
    linarith [div_nonneg (Real.logb_nonneg hq1 hM1) (by positivity : (0 : ℝ) ≤ n)]
  · have hlt_ev := ht.eventually (gt_mem_nhds hlt)
    have hH_cont : Filter.Tendsto
        (fun n : ℕ ↦ Real.qaryEntropyBase (Fintype.card F) ((2 * (t n : ℝ)) / (n : ℝ)))
        Filter.atTop (nhds (Real.qaryEntropyBase (Fintype.card F) δ)) :=
      (Real.qaryEntropyBase_continuous (Fintype.card F)).continuousAt.tendsto.comp ht
    have hH_ev := hH_cont.eventually (gt_mem_nhds (by linarith :
      Real.qaryEntropyBase (Fintype.card F) δ < Real.qaryEntropyBase (Fintype.card F) δ + ε))
    filter_upwards [Filter.eventually_ge_atTop 1, hlt_ev, hH_ev] with n hn htn hHn
    linarith [uniform_gilbert_varshamov_finite_rate_bound F hn htn.le]

/-- Non-asymptotic Hamming rate upper bound for uniform phase-local quantum capacity:
for `1 ≤ n` and `t ≤ n`,
`log_{|F|}(maxUniformPhaseCapacity F n t) / n ≤ 1 - H_{|F|}(t / n) + log_{|F|}(n + 1) / n`. -/
theorem uniform_hamming_finite_rate_bound (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ n) :
    Real.logb (Fintype.card F) (maxUniformPhaseCapacity F n t) / (n : ℝ) ≤
      1 - Real.qaryEntropyBase (Fintype.card F) ((t : ℝ) / (n : ℝ)) +
        Real.logb (Fintype.card F) ((n : ℝ) + 1) / (n : ℝ) := by
  rw [maxUniformPhaseCapacity_eq_maxHammingCodeCard]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hn0 : (0 : ℝ) < n := by positivity
  have hMpos := TauCeti.maxHammingCodeCard_pos (q := Fintype.card F) (by omega) n (2 * t + 1)
  have hspR : (TauCeti.maxHammingCodeCard (Fintype.card F) n (2 * t + 1) : ℝ) *
      (TauCeti.hammingBallVolume (Fintype.card F) n t : ℝ) ≤ (Fintype.card F : ℝ) ^ n := by
    exact_mod_cast TauCeti.maxHammingCodeCard_mul_hammingBallVolume_le (Fintype.card F) n t
  have hvol := TauCeti.rpow_qaryEntropyBase_div_le_hammingBallVolume hq hn ht
  have hlog := Real.logb_le_logb_of_le hq1 (by positivity)
    ((mul_le_mul_of_nonneg_left hvol (by positivity)).trans hspR)
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_div (by positivity) (by positivity),
    Real.logb_rpow (by positivity) hq1.ne', Real.logb_pow, Real.logb_self_eq_one hq1,
    mul_one] at hlog
  rw [div_le_iff₀ hn0]
  nlinarith [div_mul_cancel₀ (Real.logb (Fintype.card F) ((n : ℝ) + 1)) hn0.ne']

/-- Asymptotic Hamming rate upper bound for uniform phase-local quantum capacity: for any relative
distance `δ ∈ [0, 1]`, any error-weight schedule `t : ℕ → ℕ` with `(2 * t n : ℝ) / n → δ`, and any
`ε > 0`, eventually
`log_{|F|}(maxUniformPhaseCapacity F n (t n)) / n ≤ 1 - H_{|F|}(δ / 2) + ε`. -/
theorem uniform_hamming_asymptotic_rate_bound (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {t : ℕ → ℕ} {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (ht : Filter.Tendsto (fun n : ℕ ↦ (2 * (t n : ℝ)) / (n : ℝ)) Filter.atTop (nhds δ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.logb (Fintype.card F) (maxUniformPhaseCapacity F n (t n)) / (n : ℝ) ≤
        1 - Real.qaryEntropyBase (Fintype.card F) (δ / 2) + ε := by
  have h2_ev := ht.eventually (gt_mem_nhds (by linarith [hδ.2] : δ < 2))
  have hhalf : Filter.Tendsto (fun n : ℕ ↦ (t n : ℝ) / (n : ℝ)) Filter.atTop (nhds (δ / 2)) :=
    (ht.div_const (2 : ℝ)).congr' (by filter_upwards [Filter.eventually_ge_atTop 1] with n _; ring)
  have hH_cont : Filter.Tendsto
      (fun n : ℕ ↦ 1 - Real.qaryEntropyBase (Fintype.card F) ((t n : ℝ) / (n : ℝ)) +
        Real.logb (Fintype.card F) ((n : ℝ) + 1) / (n : ℝ))
      Filter.atTop (nhds (1 - Real.qaryEntropyBase (Fintype.card F) (δ / 2))) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((Real.qaryEntropyBase_continuous (Fintype.card F)).continuousAt.tendsto.comp hhalf)
    simpa [add_zero] using h1.add (tendsto_logb_add_one_div_self (q := Fintype.card F))
  have hH_ev := hH_cont.eventually (gt_mem_nhds (by linarith :
    1 - Real.qaryEntropyBase (Fintype.card F) (δ / 2) <
      1 - Real.qaryEntropyBase (Fintype.card F) (δ / 2) + ε))
  filter_upwards [Filter.eventually_ge_atTop 1, h2_ev, hH_ev] with n hn htn hHn
  have hn0 : (0 : ℝ) < n := by positivity
  have htn_le : t n ≤ n := by
    have hmul : 2 * (t n : ℝ) < 2 * (n : ℝ) := (div_lt_iff₀ hn0).mp htn
    exact (Nat.cast_lt.mp (by linarith : (t n : ℝ) < (n : ℝ))).le
  exact (uniform_hamming_finite_rate_bound F hn htn_le).trans hHn.le

/-- Equivalence between uniform `t`-local quantum phase recovery and classical unique
minimum-Hamming-distance decoding: if `fourierSupportCode S` corrects
`phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → F) t)`, for all `s ∈ S` and
`ω ∈ TauCeti.hammingBall (0 : Fin n → F) t`, `phaseOp ω` translates `fourierVec s` to
`fourierVec (s + ω)` and `s` is the unique element of `S` minimizing `hammingDist (s + ω) ·`
across `S`. -/
theorem decoding_equivalence {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n t : ℕ} {S : Finset (Fin n → F)}
    (hcorr : Corrects (fourierSupportCode S)
      (phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → F) t)))
    {s ω : Fin n → F} (hs : s ∈ S) (hω : ω ∈ TauCeti.hammingBall (0 : Fin n → F) t) :
    phaseOp ω (fourierVec s) = fourierVec (s + ω) ∧
      ∀ s' ∈ S, (∀ s'' ∈ S, hammingDist (s + ω) s' ≤ hammingDist (s + ω) s'') ↔ s' = s := by
  refine ⟨phaseOp_fourierVec ω s, ?_⟩
  have hpair := (corrects_uniform_iff_pairwise_dist S).mp hcorr
  have hds : hammingDist (s + ω) s ≤ t := by
    rw [← hammingNorm_sub_eq_hammingDist, add_sub_cancel_left, ← hammingDist_zero_left]
    exact TauCeti.mem_hammingBall.mp hω
  have hstrict : ∀ s' ∈ S, s' ≠ s → hammingDist (s + ω) s < hammingDist (s + ω) s' :=
    fun s' hs' hne ↦ by
      have h2t1 := hpair s hs s' hs' hne.symm
      have htri := hammingDist_triangle s (s + ω) s'
      rw [hammingDist_comm s (s + ω)] at htri; omega
  intro s' hs'; refine ⟨fun hmin ↦ ?_, fun heq s'' hs'' ↦ ?_⟩
  · by_contra hne; exact (hstrict s' hs' hne).not_ge (hmin s hs)
  · rw [heq]; by_cases hne : s'' = s
    · subst hne; exact le_rfl
    · exact (hstrict s'' hs'' hne).le

/-- Concrete evaluation on 3 qubits under single-qubit phase noise (`n = 3, t = 1`):
`maxUniformPhaseCapacity (ZMod 2) 3 1 = 2`, realized by the spectral repetition support. -/
theorem maxUniformPhaseCapacity_zmod_two_three_one :
    maxUniformPhaseCapacity (ZMod 2) 3 1 = 2 := by
  refine le_antisymm
    (by simpa [ZMod.card 2] using uniform_singleton_bound (ZMod 2) (n := 3) (t := 1) (by omega)) ?_
  rw [maxUniformPhaseCapacity_eq_maxHammingCodeCard, ZMod.card 2]
  let C : Finset (Fin 3 → ZMod 2) := {fun _ ↦ 0, fun _ ↦ 1}
  have hne01 : (fun _ : Fin 3 ↦ (0 : ZMod 2)) ≠ (fun _ ↦ 1) := by decide
  have hpair : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ hammingDist x y := by decide
  exact (Finset.card_pair hne01).symm.trans_le
    (TauCeti.card_le_maxHammingCodeCard hpair (Fintype.card_fin 3) (ZMod.card 2))

end BoundsAndDecoding
end Papers.arxiv_2603_22336
