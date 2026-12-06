module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Thibeault, Benjamin Claveau,
   Antoine Allard, Patrick Desrosiers, "Operator-theoretic approach to the partial integration
   of randomly coupled phase oscillators", arXiv:2607.02617, https://arxiv.org/abs/2607.02617.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2607_02617.PartiallyIntegrableModel
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Modular Random Ensemble, Separated Dynamics, and Split Koopman Generator

Formalizes Section II.C, Table I (`tab:random_graph`), and Supplementary Information Section SIII
(Part 1) of `arXiv:2607.02617` under standard Lean axioms: partition dimensions, cross-ratio
membership matrix, realization-wise and `MeasureTheory.Measure` random-ensemble integrability,
separated phase and complex ODEs (`eq:kumonomez`, `eq:kucross`), and the split Koopman generator
(`eq:kookucross`, `eq:splitted_generator`).
-/

public section

namespace Papers.arxiv_2607_02617

open Complex Matrix MeasureTheory
open scoped ComplexConjugate

private theorem VertexMotifPartition.sum_univ {V α : Type*} [Fintype V] [AddCommMonoid α]
    {m c : ℕ} (P : VertexMotifPartition V m c) (f : V → α) :
    (∑ j : V, f j) = (∑ τ : Fin m, ∑ j ∈ P.monomialPart τ, f j) +
      (∑ γ : Fin c, ∑ j ∈ P.crossRatioPart γ, f j) + ∑ j ∈ P.nonIntegrablePart, f j := by
  classical
  have huniv : (Finset.univ : Finset V) =
      (P.monomialUnion ∪ P.crossRatioUnion) ∪ P.nonIntegrablePart := by
    ext v; simp [P.mem_parts v]
  have hdMC : Disjoint P.monomialUnion P.crossRatioUnion := Finset.disjoint_left.mpr fun v hM hC ↦
    Finset.disjoint_left.mp (P.disjoint_monomial_crossRatio _ _)
      ((P.mem_monomialUnion v).mp hM).choose_spec ((P.mem_crossRatioUnion v).mp hC).choose_spec
  have hdMP : Disjoint (P.monomialUnion ∪ P.crossRatioUnion) P.nonIntegrablePart := by
    rw [Finset.disjoint_union_left, Finset.disjoint_left, Finset.disjoint_left]
    exact ⟨fun v hv hp ↦ Finset.disjoint_left.mp (P.disjoint_monomial_nonIntegrable _)
        ((P.mem_monomialUnion v).mp hv).choose_spec hp,
      fun v hv hp ↦ Finset.disjoint_left.mp (P.disjoint_crossRatio_nonIntegrable _)
        ((P.mem_crossRatioUnion v).mp hv).choose_spec hp⟩
  have hMU : P.monomialUnion = Finset.univ.biUnion P.monomialPart := by ext v; simp
  have hCU : P.crossRatioUnion = Finset.univ.biUnion P.crossRatioPart := by ext v; simp
  rw [huniv, Finset.sum_union hdMP, Finset.sum_union hdMC, hMU, hCU,
    Finset.sum_biUnion fun _ _ _ _ h ↦ P.disjoint_monomial h,
    Finset.sum_biUnion fun _ _ _ _ h ↦ P.disjoint_crossRatio h]

/-- Total vertex cardinality decomposition across a `VertexMotifPartition`. -/
theorem VertexMotifPartition.card_univ {V : Type*} [Fintype V] {m c : ℕ}
    (P : VertexMotifPartition V m c) :
    Fintype.card V = (∑ τ : Fin m, (P.monomialPart τ).card) +
      (∑ γ : Fin c, (P.crossRatioPart γ).card) + P.nonIntegrablePart.card := by
  simpa using P.sum_univ fun _ ↦ (1 : ℕ)

/-- Binary membership matrix `M_{j γ} = 1` if `j ∈ P.crossRatioPart γ` and `0` otherwise. -/
noncomputable def crossMembershipMatrix {V : Type*} [Fintype V] {m c : ℕ}
    (P : VertexMotifPartition V m c) : Matrix V (Fin c) ℝ :=
  Matrix.of fun j γ ↦ by classical exact if j ∈ P.crossRatioPart γ then 1 else 0

/-- Evaluation of `crossMembershipMatrix P` inside `P.crossRatioPart γ`. -/
@[simp]
theorem crossMembershipMatrix_of_mem {V : Type*} [Fintype V] {m c : ℕ}
    (P : VertexMotifPartition V m c) {j : V} {γ : Fin c} (hj : j ∈ P.crossRatioPart γ) :
    crossMembershipMatrix P j γ = 1 := by classical simp [crossMembershipMatrix, hj]

/-- Evaluation of `crossMembershipMatrix P` outside `P.crossRatioPart γ`. -/
@[simp]
theorem crossMembershipMatrix_of_not_mem {V : Type*} [Fintype V] {m c : ℕ}
    (P : VertexMotifPartition V m c) {j : V} {γ : Fin c} (hj : j ∉ P.crossRatioPart γ) :
    crossMembershipMatrix P j γ = 0 := by classical simp [crossMembershipMatrix, hj]

/-- Column orthogonality `(Mᵀ * M)_{γ₁ γ₂} = |𝒞_{γ₁}| δ_{γ₁ γ₂}` of `crossMembershipMatrix`. -/
theorem crossMembershipMatrix_transpose_mul_self {V : Type*} [Fintype V] {m c : ℕ}
    (P : VertexMotifPartition V m c) (γ₁ γ₂ : Fin c) :
    ((crossMembershipMatrix P)ᵀ * crossMembershipMatrix P) γ₁ γ₂ =
      if γ₁ = γ₂ then ((P.crossRatioPart γ₁).card : ℝ) else 0 := by
  classical
  rw [Matrix.mul_apply]; by_cases hγ : γ₁ = γ₂
  · subst hγ; simp only [↓reduceIte, Matrix.transpose_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (P.crossRatioPart γ₁))]
    · rw [Finset.sum_congr rfl fun j hj ↦ (by simp [hj] : _ = (1 : ℝ))]; simp
    · intro j _ hj; simp [hj]
  · simp only [hγ, ↓reduceIte, Matrix.transpose_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j ∈ P.crossRatioPart γ₁
    · simp [hj, show j ∉ P.crossRatioPart γ₂ from fun h2 ↦ hγ (P.crossRatioPart_unique hj h2)]
    · simp [hj]

/-- Single-membership row-sum identity `∑_γ M_{j γ} = 1` for every `j ∈ P.crossRatioUnion`. -/
theorem crossMembershipMatrix_sum_eq_one {V : Type*} [Fintype V] {m c : ℕ}
    (P : VertexMotifPartition V m c) {j : V} (hj : j ∈ P.crossRatioUnion) :
    ∑ γ : Fin c, crossMembershipMatrix P j γ = 1 := by
  obtain ⟨γ, hγ⟩ := (P.mem_crossRatioUnion j).mp hj
  rw [Finset.sum_eq_single γ (fun γ' _ hne ↦ crossMembershipMatrix_of_not_mem P fun h' ↦
      hne (P.crossRatioPart_unique h' hγ))
    (fun h ↦ absurd (Finset.mem_univ γ) h), crossMembershipMatrix_of_mem P hγ]

/-- Block-row selection `(M * Cᵀ)_{j k} = C_{k γ}` for `j ∈ P.crossRatioPart γ`. -/
theorem crossMembershipMatrix_mul_transpose {V : Type*} [Fintype V] {m c : ℕ}
    (P : VertexMotifPartition V m c) (C : Matrix V (Fin c) ℝ) {γ : Fin c} {j : V}
    (hj : j ∈ P.crossRatioPart γ) (k : V) :
    (crossMembershipMatrix P * Cᵀ) j k = C k γ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single γ
    (fun γ' _ hne ↦ by
      rw [crossMembershipMatrix_of_not_mem P fun h' ↦ hne (P.crossRatioPart_unique h' hj),
        zero_mul])
    (fun h ↦ absurd (Finset.mem_univ γ) h), crossMembershipMatrix_of_mem P hj, one_mul,
    Matrix.transpose_apply]

/-- Off-diagonal cross-ratio weight block identity `W_{j k} = (M * Cᵀ)_{j k}` for `j ∈ 𝒞_γ`. -/
theorem ModularKuramotoGraph.weightMatrix_eq_mul_crossWeightC_transpose {V : Type*} [Fintype V]
    {m c : ℕ} (M : ModularKuramotoGraph V m c) {γ : Fin c} {j k : V}
    (hjk : j ≠ k) (hj : j ∈ M.part.crossRatioPart γ) :
    M.weightMatrix j k = (crossMembershipMatrix M.part * M.crossWeightCᵀ) j k := by
  rw [M.weightMatrix_of_mem_crossRatioPart hjk hj,
    crossMembershipMatrix_mul_transpose M.part M.crossWeightC hj k]

/-- Off-diagonal cross-ratio phase-lag block identity `α_{j k} = (M * χᵀ)_{j k}` for `j ∈ 𝒞_γ`. -/
theorem ModularKuramotoGraph.phaseLagMatrix_eq_mul_crossLagChi_transpose {V : Type*} [Fintype V]
    {m c : ℕ} (M : ModularKuramotoGraph V m c) {γ : Fin c} {j k : V}
    (hjk : j ≠ k) (hj : j ∈ M.part.crossRatioPart γ) :
    M.phaseLagMatrix j k = (crossMembershipMatrix M.part * M.crossLagChiᵀ) j k := by
  rw [M.phaseLagMatrix_of_mem_crossRatioPart hjk hj,
    crossMembershipMatrix_mul_transpose M.part M.crossLagChi hj k]

private theorem ModularKuramotoGraph.symmBlockS_of_mem_not_mem {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) {τ : Fin m} {j k : V}
    (hj : j ∈ M.part.monomialPart τ) (hk : k ∉ M.part.monomialPart τ) :
    M.symmBlockS j k = 0 := by
  rw [ModularKuramotoGraph.symmBlockS_apply,
    M.blockMatB_blockDiag j k fun τ' ⟨hj', hk'⟩ ↦ hk (M.part.monomialPart_unique hj' hj ▸ hk'),
    M.blockMatB_blockDiag k j fun τ' ⟨hk', hj'⟩ ↦ hk (M.part.monomialPart_unique hj' hj ▸ hk'),
    add_zero]

/-- Every monomial part `ℳ_τ` of a `ModularKuramotoGraph` satisfies `IsMonomialMotif`. -/
theorem ModularKuramotoGraph.isMonomialMotif {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (τ : Fin m) :
    IsMonomialMotif M.toKuramotoGraph (M.part.monomialPart τ) := by
  have hbal (j) (hj : j ∈ M.part.monomialPart τ) (k) (hk : k ∈ M.part.monomialPart τ) :
      M.monomialExp τ j * M.toKuramotoGraph.weight j k =
        M.monomialExp τ k * M.toKuramotoGraph.weight k j := by
    by_cases hjk : j = k
    · subst hjk; rfl
    · rw [ModularKuramotoGraph.toKuramotoGraph_weight, M.weightMatrix_of_mem_monomialPart hjk hj,
        M.weightMatrix_of_mem_monomialPart (Ne.symm hjk) hk,
        mul_div_cancel₀ _ ((M.monomialExp_ne_zero_iff τ j).mpr hj),
        mul_div_cancel₀ _ ((M.monomialExp_ne_zero_iff τ k).mpr hk), M.symmBlockS_symm]
  obtain ⟨hsymm, hcyc⟩ := (rowSymmetrizable_iff_support_and_cycle M.toKuramotoGraph
    (M.part.monomialPart τ)).mpr ⟨M.monomialExp τ,
      fun j hj ↦ (M.monomialExp_ne_zero_iff τ j).mpr hj, hbal⟩
  refine ⟨fun j hj k hk ↦ ?_, hsymm, hcyc, fun j hj k hk hjk _ ↦ ?_⟩
  · rw [ModularKuramotoGraph.toKuramotoGraph_weight,
      M.weightMatrix_of_mem_monomialPart (fun e ↦ hk (by subst e; exact hj)) hj,
      M.symmBlockS_of_mem_not_mem hj hk, zero_div]
  · rw [ModularKuramotoGraph.toKuramotoGraph_phaseLag,
      M.phaseLagMatrix_of_mem_monomialPart hjk hj,
      M.phaseLagMatrix_of_mem_monomialPart hjk.symm hk, M.skewLagKappa_skew]

/-- Separated real phase velocity on each monomial motif `ℳ_τ` of a `ModularKuramotoGraph`. -/
theorem ModularKuramotoGraph.kuramotoPhaseVec_eq_of_mem_monomialPart {V : Type*} [Fintype V]
    {m c : ℕ} (M : ModularKuramotoGraph V m c) {τ : Fin m} {j : V}
    (hj : j ∈ M.part.monomialPart τ) (θ : V → ℝ) :
    kuramotoPhaseVec M.toKuramotoGraph θ j =
      M.natFreq j + (1 / M.monomialExp τ j) * ∑ k ∈ M.part.monomialPart τ,
        M.symmBlockS j k * Real.sin (θ k - θ j - M.skewLagKappa j k) := by
  classical
  rw [kuramotoPhaseVec_apply, ModularKuramotoGraph.toKuramotoGraph_natFreq,
    ModularKuramotoGraph.toKuramotoGraph_weight, ModularKuramotoGraph.toKuramotoGraph_phaseLag,
    ← Finset.sum_subset (Finset.subset_univ (M.part.monomialPart τ))]
  · rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp [M.diag_blockMatB j]
    · rw [M.weightMatrix_of_mem_monomialPart hjk hj, M.phaseLagMatrix_of_mem_monomialPart hjk hj]
      ring
  · intro k _ hk
    rw [M.weightMatrix_of_mem_monomialPart (fun e ↦ hk (by subst e; exact hj)) hj,
      M.symmBlockS_of_mem_not_mem hj hk, zero_div, zero_mul]

/-- For every `τ`, `phaseMonomial (M.monomialExp τ)` is a Koopman eigenfunction of
`M.toKuramotoGraph` with eigenvalue `i * M.monomialFreq τ`. -/
theorem ModularKuramotoGraph.isPhaseKoopmanEigenfunction_monomial {V : Type*} [Fintype V]
    {m c : ℕ} (M : ModularKuramotoGraph V m c) (τ : Fin m) :
    IsPhaseKoopmanEigenfunction M.toKuramotoGraph (phaseMonomial (M.monomialExp τ))
      (Complex.I * (M.monomialFreq τ : ℂ)) := by
  classical
  rw [isPhaseKoopmanEigenfunction_phaseMonomial_iff]; intro θ; congr 1
  have hsumM (q : V → ℝ) :
      (∑ j, M.monomialExp τ j * q j) = ∑ j ∈ M.part.monomialPart τ, M.monomialExp τ j * q j :=
    (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
      rw [not_not.mp ((not_iff_not.mpr (M.monomialExp_ne_zero_iff τ j)).mpr hj), zero_mul]).symm
  have hreal : ∑ j, M.monomialExp τ j * kuramotoPhaseVec M.toKuramotoGraph θ j =
      M.monomialFreq τ := by
    rw [ModularKuramotoGraph.monomialFreq_apply, hsumM, hsumM,
      Finset.sum_congr rfl fun j hj ↦ show M.monomialExp τ j *
          kuramotoPhaseVec M.toKuramotoGraph θ j = M.monomialExp τ j * M.natFreq j +
            ∑ k ∈ M.part.monomialPart τ,
              M.symmBlockS j k * Real.sin (θ k - θ j - M.skewLagKappa j k)
        by rw [M.kuramotoPhaseVec_eq_of_mem_monomialPart hj θ, mul_add, ← mul_assoc,
             mul_one_div_cancel ((M.monomialExp_ne_zero_iff τ j).mpr hj), one_mul],
      Finset.sum_add_distrib, sum_skew_eq_zero (M.part.monomialPart τ) fun j _ k _ ↦ by
        rw [M.symmBlockS_symm j k, show θ k - θ j - M.skewLagKappa j k =
          -(θ j - θ k - M.skewLagKappa k j) by linarith [M.skewLagKappa_skew j k],
          Real.sin_neg, mul_neg], add_zero]
  exact_mod_cast hreal

/-- Every cross-ratio part `𝒞_γ` of a `ModularKuramotoGraph` satisfies `IsCrossRatioMotif` with
coupling profile `M.crossCouplingA γ`. -/
theorem ModularKuramotoGraph.isCrossRatioMotif {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (γ : Fin c) :
    IsCrossRatioMotif (interactionMatrix M.toKuramotoGraph) M.natFreq
      (M.part.crossRatioPart γ) (M.crossCouplingA γ) := by
  have hc {j k : V} (hj : j ∈ M.part.crossRatioPart γ) (hjk : j ≠ k) :
      interactionMatrix M.toKuramotoGraph j k = M.crossCouplingA γ k := by
    rw [interactionMatrix_offDiag M.toKuramotoGraph hjk,
      ModularKuramotoGraph.toKuramotoGraph_weight, ModularKuramotoGraph.toKuramotoGraph_phaseLag,
      M.weightMatrix_of_mem_crossRatioPart hjk hj, M.phaseLagMatrix_of_mem_crossRatioPart hjk hj,
      M.crossCouplingA_apply]
  exact
    { internal_coupling := fun _ hj _ _ hjk ↦ hc hj hjk
      external_coupling := fun _ hj _ hk ↦ hc hj fun e ↦ hk (e ▸ hj)
      shifted_freq_eq := fun _ hj _ hk ↦ by
        rw [M.natFreq_of_mem_crossRatioPart hj, M.natFreq_of_mem_crossRatioPart hk]; ring }

/-- Any four pairwise distinct vertices in `M.part.crossRatioPart γ` satisfy
`IsCrossRatioQuadruple`. -/
theorem ModularKuramotoGraph.isCrossRatioQuadruple_of_mem {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) {γ : Fin c} {a b c' d : V}
    (ha : a ∈ M.part.crossRatioPart γ) (hb : b ∈ M.part.crossRatioPart γ)
    (hc : c' ∈ M.part.crossRatioPart γ) (hd : d ∈ M.part.crossRatioPart γ)
    (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d) (hbc : b ≠ c') (hbd : b ≠ d) (hcd : c' ≠ d) :
    IsCrossRatioQuadruple (interactionMatrix M.toKuramotoGraph) M.natFreq a b c' d := by
  classical
  have hm := M.isCrossRatioMotif γ
  have hA {j k : V} (hj : j ∈ M.part.crossRatioPart γ) (hjk : j ≠ k) :
      interactionMatrix M.toKuramotoGraph j k = M.crossCouplingA γ k :=
    if hkC : k ∈ M.part.crossRatioPart γ then hm.internal_coupling j hj k hkC hjk
    else hm.external_coupling j hj k hkC
  refine
    { out_a := ⟨(hA hb hab.symm).trans (hA hc hac.symm).symm,
        (hA hc hac.symm).trans (hA hd had.symm).symm⟩
      out_b := ⟨(hA ha hab).trans (hA hc hbc.symm).symm,
        (hA hc hbc.symm).trans (hA hd hbd.symm).symm⟩
      out_c := ⟨(hA ha hac).trans (hA hb hbc).symm, (hA hb hbc).trans (hA hd hcd.symm).symm⟩
      out_d := ⟨(hA ha had).trans (hA hb hbd).symm, (hA hb hbd).trans (hA hc hcd).symm⟩
      incoming_ext := fun k hka hkb hkc hkd ↦
        ⟨(hA ha hka.symm).trans (hA hb hkb.symm).symm,
          (hA hb hkb.symm).trans (hA hc hkc.symm).symm,
          (hA hc hkc.symm).trans (hA hd hkd.symm).symm⟩
      shifted_freq := ?_ }
  rw [hA hb hab.symm, hA ha hab, hA ha hac, hA ha had]
  exact ⟨hm.shifted_freq_eq a ha b hb, hm.shifted_freq_eq b hb c' hc,
    hm.shifted_freq_eq c' hc d hd⟩

/-- Phase-Koopman conservation of `oscillatorCrossRatio a b c' d` for any four pairwise distinct
vertices in `M.part.crossRatioPart γ`. -/
theorem ModularKuramotoGraph.conserved_oscillatorCrossRatio {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) {γ : Fin c} {a b c' d : V}
    (ha : a ∈ M.part.crossRatioPart γ) (hb : b ∈ M.part.crossRatioPart γ)
    (hc : c' ∈ M.part.crossRatioPart γ) (hd : d ∈ M.part.crossRatioPart γ)
    (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d) (hbc : b ≠ c') (hbd : b ≠ d) (hcd : c' ≠ d)
    (θ : V → ℝ) (hab' : torusPoint θ a ≠ torusPoint θ b)
    (hac' : torusPoint θ a ≠ torusPoint θ c') (had' : torusPoint θ a ≠ torusPoint θ d)
    (hbc' : torusPoint θ b ≠ torusPoint θ c') (hbd' : torusPoint θ b ≠ torusPoint θ d)
    (hcd' : torusPoint θ c' ≠ torusPoint θ d) :
    phaseKoopmanGen M.toKuramotoGraph (oscillatorCrossRatio a b c' d ∘ torusPoint) θ = 0 :=
  (conserved_oscillatorCrossRatio_iff_isCrossRatioQuadruple M.toKuramotoGraph
    hab hac had hbc hbd hcd).mpr (ModularKuramotoGraph.toKuramotoGraph_natFreq M ▸
      M.isCrossRatioQuadruple_of_mem ha hb hc hd hab hac had hbc hbd hcd)
    θ hab' hac' had' hbc' hbd' hcd'

/-- Measurable random-matrix ensemble of modular Kuramoto graphs with Bernoulli-masked Hadamard
cross-ratio weights `C(ω₀) = Matrix.hadamard (Q ω₀) (R ω₀)`. -/
structure RandomModularKuramotoEnsemble (Ω₀ : Type*) [MeasurableSpace Ω₀]
    (V : Type*) [Fintype V] (m c : ℕ) where
  /-- Deterministic vertex motif partition. -/
  part : VertexMotifPartition V m c
  /-- Reference vertex `ℓ_γ ∈ 𝒞_γ` for each cross-ratio motif. -/
  refVertex : Fin c → V
  /-- Sample-wise modular Kuramoto graph realization. -/
  realization : Ω₀ → ModularKuramotoGraph V m c
  /-- Consistency of `part` across all realizations. -/
  realization_part : ∀ ω₀ : Ω₀, (realization ω₀).part = part
  /-- Consistency of `refVertex` across all realizations. -/
  realization_refVertex : ∀ ω₀ : Ω₀, (realization ω₀).refVertex = refVertex
  /-- Bernoulli adjacency mask `Q(ω₀)` taking values in `{0, 1}`. -/
  bernoulliMaskQ : Ω₀ → Matrix V (Fin c) ℝ
  /-- Binary values of `bernoulliMaskQ`. -/
  bernoulliMaskQ_binary : ∀ ω₀ k γ, bernoulliMaskQ ω₀ k γ = 0 ∨ bernoulliMaskQ ω₀ k γ = 1
  /-- Real random weight matrix `R(ω₀)` paired with `Q(ω₀)` via `C = Q ∘ R`. -/
  crossWeightR : Ω₀ → Matrix V (Fin c) ℝ
  /-- Hadamard factorization `C(ω₀) = Q(ω₀) ∘ R(ω₀)`. -/
  realization_crossWeightC_eq : ∀ ω₀ : Ω₀,
    (realization ω₀).crossWeightC = Matrix.hadamard (bernoulliMaskQ ω₀) (crossWeightR ω₀)
  /-- Entrywise Borel measurability of all primitive random blocks. -/
  measurable_blocks :
    (∀ τ j, Measurable fun ω₀ ↦ (realization ω₀).monomialExp τ j) ∧
    (∀ j k, Measurable fun ω₀ ↦ (realization ω₀).blockMatB j k) ∧
    (∀ j k, Measurable fun ω₀ ↦ (realization ω₀).blockLagBeta j k) ∧
    (∀ k γ, Measurable fun ω₀ ↦ bernoulliMaskQ ω₀ k γ) ∧
    (∀ k γ, Measurable fun ω₀ ↦ crossWeightR ω₀ k γ) ∧
    (∀ k γ, Measurable fun ω₀ ↦ (realization ω₀).crossLagChi k γ) ∧
    (∀ j, Measurable fun ω₀ ↦ (realization ω₀).baseFreq j) ∧
    (∀ j k, Measurable fun ω₀ ↦ (realization ω₀).nonIntegrableWeight j k) ∧
    (∀ j k, Measurable fun ω₀ ↦ (realization ω₀).nonIntegrableLag j k)

/-- Hadamard factorization of `(E.realization ω₀).crossWeightC`. -/
@[simp]
theorem RandomModularKuramotoEnsemble.realization_crossWeightC {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {V : Type*} [Fintype V] {m c : ℕ} (E : RandomModularKuramotoEnsemble Ω₀ V m c) (ω₀ : Ω₀) :
    (E.realization ω₀).crossWeightC =
      Matrix.hadamard (E.bernoulliMaskQ ω₀) (E.crossWeightR ω₀) :=
  E.realization_crossWeightC_eq ω₀

/-- Entrywise measurability of induced random weight, phase-lag, and frequency realizations. -/
theorem RandomModularKuramotoEnsemble.measurable_parameters {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {V : Type*} [Fintype V] {m c : ℕ}
    (E : RandomModularKuramotoEnsemble Ω₀ V m c) (j k : V) :
    (Measurable fun ω₀ ↦ (E.realization ω₀).weightMatrix j k) ∧
      (Measurable fun ω₀ ↦ (E.realization ω₀).phaseLagMatrix j k) ∧
      (Measurable fun ω₀ ↦ (E.realization ω₀).natFreq j) := by
  classical
  obtain ⟨hmμ, hmB, hmβ, hmQ, hmR, hmχ, hmω, hmW, hmα⟩ := E.measurable_blocks
  have hmC (u γ) : Measurable fun ω₀ ↦ (E.realization ω₀).crossWeightC u γ := by
    simp_rw [E.realization_crossWeightC]; exact (hmQ u γ).mul (hmR u γ)
  have hmA (γ u) : Measurable fun ω₀ ↦ (E.realization ω₀).crossCouplingA γ u := by
    simp_rw [ModularKuramotoGraph.crossCouplingA_apply]
    exact ((Complex.continuous_ofReal.measurable.comp (hmC u γ)).const_mul _).mul
      (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp (hmχ u γ)).const_mul (-Complex.I)))
  refine ⟨?_, ?_, ?_⟩
  · by_cases hjk : j = k
    · subst hjk; simp only [ModularKuramotoGraph.weightMatrix_diag]; exact measurable_const
    · rcases E.part.mem_parts j with ⟨τ, hj⟩ | ⟨γ, hj⟩ | hj
      · simp_rw [fun ω₀ ↦ (E.realization ω₀).weightMatrix_of_mem_monomialPart hjk
          (E.realization_part ω₀ ▸ hj), ModularKuramotoGraph.symmBlockS_apply]
        exact ((hmB j k).add (hmB k j)).div (hmμ τ j)
      · simp_rw [fun ω₀ ↦ (E.realization ω₀).weightMatrix_of_mem_crossRatioPart hjk
          (E.realization_part ω₀ ▸ hj)]; exact hmC k γ
      · simp_rw [fun ω₀ ↦ (E.realization ω₀).weightMatrix_of_mem_nonIntegrablePart hjk
          (E.realization_part ω₀ ▸ hj)]; exact hmW j k
  · by_cases hjk : j = k
    · subst hjk; simp only [ModularKuramotoGraph.phaseLagMatrix_diag]; exact measurable_const
    · rcases E.part.mem_parts j with ⟨τ, hj⟩ | ⟨γ, hj⟩ | hj
      · simp_rw [fun ω₀ ↦ (E.realization ω₀).phaseLagMatrix_of_mem_monomialPart hjk
          (E.realization_part ω₀ ▸ hj), ModularKuramotoGraph.skewLagKappa_apply]
        exact (hmβ j k).sub (hmβ k j)
      · simp_rw [fun ω₀ ↦ (E.realization ω₀).phaseLagMatrix_of_mem_crossRatioPart hjk
          (E.realization_part ω₀ ▸ hj)]; exact hmχ k γ
      · simp_rw [fun ω₀ ↦ (E.realization ω₀).phaseLagMatrix_of_mem_nonIntegrablePart hjk
          (E.realization_part ω₀ ▸ hj)]; exact hmα j k
  · by_cases hj : j ∈ E.part.crossRatioUnion
    · obtain ⟨γ, hγ⟩ := (E.part.mem_crossRatioUnion j).mp hj
      simp_rw [fun ω₀ ↦ (E.realization ω₀).natFreq_of_mem_crossRatioPart
          (E.realization_part ω₀ ▸ hγ), E.realization_refVertex]
      exact (hmω (E.refVertex γ)).add (((Complex.continuous_im.measurable.comp (hmA γ j)).sub
        (Complex.continuous_im.measurable.comp (hmA γ (E.refVertex γ)))).const_mul 2)
    · simp_rw [fun ω₀ ↦ (E.realization ω₀).natFreq_of_not_mem_crossRatioUnion
        (E.realization_part ω₀ ▸ hj)]; exact hmω j

/-- Under any probability measure `μP` on `Ω₀`, the event that a random realization admits all `m`
monomial Koopman eigenfunctions and conserved cross-ratios on all `c` cross-ratio motifs has
probability `1` (and holds at every `ω₀ : Ω₀`). -/
theorem RandomModularKuramotoEnsemble.prob_integrable_eq_one {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {V : Type*} [Fintype V] {m c : ℕ} (E : RandomModularKuramotoEnsemble Ω₀ V m c)
    (μP : Measure Ω₀) [IsProbabilityMeasure μP] :
    μP {ω₀ : Ω₀ |
      (∀ τ : Fin m, IsPhaseKoopmanEigenfunction (E.realization ω₀).toKuramotoGraph
        (phaseMonomial ((E.realization ω₀).monomialExp τ))
        (Complex.I * ((E.realization ω₀).monomialFreq τ : ℂ))) ∧
      ∀ (γ : Fin c) (a b c' d : V),
        a ∈ E.part.crossRatioPart γ → b ∈ E.part.crossRatioPart γ →
        c' ∈ E.part.crossRatioPart γ → d ∈ E.part.crossRatioPart γ →
        a ≠ b → a ≠ c' → a ≠ d → b ≠ c' → b ≠ d → c' ≠ d →
        IsCrossRatioQuadruple (interactionMatrix (E.realization ω₀).toKuramotoGraph)
          (E.realization ω₀).natFreq a b c' d} = 1 := by
  rw [show {ω₀ : Ω₀ |
      (∀ τ : Fin m, IsPhaseKoopmanEigenfunction (E.realization ω₀).toKuramotoGraph
        (phaseMonomial ((E.realization ω₀).monomialExp τ))
        (Complex.I * ((E.realization ω₀).monomialFreq τ : ℂ))) ∧
      ∀ (γ : Fin c) (a b c' d : V),
        a ∈ E.part.crossRatioPart γ → b ∈ E.part.crossRatioPart γ →
        c' ∈ E.part.crossRatioPart γ → d ∈ E.part.crossRatioPart γ →
        a ≠ b → a ≠ c' → a ≠ d → b ≠ c' → b ≠ d → c' ≠ d →
        IsCrossRatioQuadruple (interactionMatrix (E.realization ω₀).toKuramotoGraph)
          (E.realization ω₀).natFreq a b c' d} = Set.univ from
      Set.eq_univ_of_forall fun ω₀ ↦ ⟨(E.realization ω₀).isPhaseKoopmanEigenfunction_monomial,
        fun _ _ _ _ _ ha hb hc hd hab hac had hbc hbd hcd ↦
          (E.realization ω₀).isCrossRatioQuadruple_of_mem (E.realization_part ω₀ ▸ ha)
            (E.realization_part ω₀ ▸ hb) (E.realization_part ω₀ ▸ hc)
            (E.realization_part ω₀ ▸ hd) hab hac had hbc hbd hcd⟩, measure_univ]

/-- Separated complex oscillator vector field on each monomial motif `ℳ_τ`. -/
theorem ModularKuramotoGraph.kuramotoComplexVec_of_mem_monomialPart {V : Type*} [Fintype V]
    {m c : ℕ} (M : ModularKuramotoGraph V m c) {τ : Fin m} {j : V}
    (hj : j ∈ M.part.monomialPart τ) {z : V → ℂ} (hzj : ‖z j‖ = 1) :
    kuramotoComplexVec (interactionMatrix M.toKuramotoGraph) z j =
      Complex.I * (M.natFreq j : ℂ) * z j +
        (1 / (2 * (M.monomialExp τ j : ℂ))) * ∑ k ∈ M.part.monomialPart τ,
          (M.symmBlockS j k : ℂ) *
            (z k * Complex.exp (-Complex.I * (M.skewLagKappa j k : ℂ)) -
              conj (z k) * z j ^ 2 * Complex.exp (Complex.I * (M.skewLagKappa j k : ℂ))) := by
  classical
  rw [kuramotoComplexVec_eq_sum, ← Finset.sum_subset (Finset.subset_univ (M.part.monomialPart τ))]
  · rw [← Finset.add_sum_erase _ _ hj, Finset.mul_sum, ← Finset.add_sum_erase _ _ hj,
      show (1 / (2 * (M.monomialExp τ j : ℂ))) * ((M.symmBlockS j j : ℂ) *
        (z j * Complex.exp (-Complex.I * (M.skewLagKappa j j : ℂ)) -
          conj (z j) * z j ^ 2 * Complex.exp (Complex.I * (M.skewLagKappa j j : ℂ)))) = 0 by
        simp [M.diag_blockMatB j], zero_add]
    congr 1
    · rw [interactionMatrix_diag, ModularKuramotoGraph.toKuramotoGraph_natFreq,
        mul_assoc _ (conj (z j)), conj_mul_sq_of_norm_eq_one hzj]
      simp [div_eq_mul_inv, map_ofNat]; ring
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
      rw [interactionMatrix_offDiag M.toKuramotoGraph hjk,
        ModularKuramotoGraph.toKuramotoGraph_weight,
        ModularKuramotoGraph.toKuramotoGraph_phaseLag,
        M.weightMatrix_of_mem_monomialPart hjk hj, M.phaseLagMatrix_of_mem_monomialPart hjk hj,
        map_mul, map_mul, ← Complex.exp_conj, show conj (1 / 2 : ℂ) = 1 / 2 by simp [map_ofNat],
        show conj (-Complex.I * (M.skewLagKappa j k : ℂ)) =
          Complex.I * (M.skewLagKappa j k : ℂ) by simp]
      push_cast; simp only [map_div₀, Complex.conj_ofReal]; ring
  · intro k _ hkM
    have hjk : j ≠ k := fun e ↦ hkM (e ▸ hj)
    rw [interactionMatrix_offDiag M.toKuramotoGraph hjk,
      ModularKuramotoGraph.toKuramotoGraph_weight, M.weightMatrix_of_mem_monomialPart hjk hj,
      M.symmBlockS_of_mem_not_mem hj hkM]; simp

/-- Separated complex oscillator vector field on each cross-ratio motif `𝒞_γ`. -/
theorem ModularKuramotoGraph.kuramotoComplexVec_of_mem_crossRatioPart {V : Type*} [Fintype V]
    {m c : ℕ} (M : ModularKuramotoGraph V m c) {γ : Fin c} {j : V}
    (hj : j ∈ M.part.crossRatioPart γ) {z : V → ℂ} (hzj : ‖z j‖ = 1) :
    kuramotoComplexVec (interactionMatrix M.toKuramotoGraph) z j =
      Complex.I * (M.effectiveFreq γ : ℂ) * z j +
        ∑ k : V, (M.crossCouplingA γ k * z k -
          conj (M.crossCouplingA γ k) * conj (z k) * z j ^ 2) := by
  have hm : IsCrossRatioMotif (interactionMatrix M.toKuramotoGraph) M.toKuramotoGraph.natFreq
      (M.part.crossRatioPart γ) (M.crossCouplingA γ) := by
    rw [ModularKuramotoGraph.toKuramotoGraph_natFreq]; exact M.isCrossRatioMotif γ
  have h := hm.kuramotoComplexVec_eq hj (M.refVertex_mem γ) hzj
  rwa [ModularKuramotoGraph.toKuramotoGraph_natFreq, M.natFreq_refVertex γ,
    ← M.effectiveFreq_apply γ] at h

/-- Koopman sub-generator `𝒥_τ` associated with monomial motif `ℳ_τ`. -/
noncomputable def monomialSubGen {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (τ : Fin m) (f : (V → ℂ) → ℂ) (z : V → ℂ) : ℂ :=
  ∑ j ∈ M.part.monomialPart τ,
    (Complex.I * (M.natFreq j : ℂ) * z j +
      (1 / (2 * (M.monomialExp τ j : ℂ))) * ∑ k ∈ M.part.monomialPart τ,
        (M.symmBlockS j k : ℂ) *
          (z k * Complex.exp (-Complex.I * (M.skewLagKappa j k : ℂ)) -
            conj (z k) * z j ^ 2 * Complex.exp (Complex.I * (M.skewLagKappa j k : ℂ)))) *
      deriv (fun w : ℂ ↦ f (coordUpdate z j w)) (z j)

/-- Pointwise evaluation of `monomialSubGen M τ`. -/
@[simp]
theorem monomialSubGen_apply {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (τ : Fin m) (f : (V → ℂ) → ℂ) (z : V → ℂ) :
    monomialSubGen M τ f z =
      ∑ j ∈ M.part.monomialPart τ,
        (Complex.I * (M.natFreq j : ℂ) * z j +
          (1 / (2 * (M.monomialExp τ j : ℂ))) * ∑ k ∈ M.part.monomialPart τ,
            (M.symmBlockS j k : ℂ) *
              (z k * Complex.exp (-Complex.I * (M.skewLagKappa j k : ℂ)) -
                conj (z k) * z j ^ 2 * Complex.exp (Complex.I * (M.skewLagKappa j k : ℂ)))) *
          deriv (fun w : ℂ ↦ f (coordUpdate z j w)) (z j) := by rfl

/-- Koopman sub-generator `𝒦_γ = ρ_γ(z) L_{-1}^γ + i Ω_γ L_0^γ - conj(ρ_γ(z)) L_1^γ` on `𝒞_γ`. -/
noncomputable def crossRatioSubGen {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (γ : Fin c) (f : (V → ℂ) → ℂ) (z : V → ℂ) : ℂ :=
  M.rhoField γ z * wittSubsetOp (M.part.crossRatioPart γ) (-1) f z +
    Complex.I * (M.effectiveFreq γ : ℂ) * wittSubsetOp (M.part.crossRatioPart γ) 0 f z -
    conj (M.rhoField γ z) * wittSubsetOp (M.part.crossRatioPart γ) 1 f z

/-- Pointwise evaluation of `crossRatioSubGen M γ`. -/
@[simp]
theorem crossRatioSubGen_apply {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (γ : Fin c) (f : (V → ℂ) → ℂ) (z : V → ℂ) :
    crossRatioSubGen M γ f z =
      M.rhoField γ z * wittSubsetOp (M.part.crossRatioPart γ) (-1) f z +
        Complex.I * (M.effectiveFreq γ : ℂ) * wittSubsetOp (M.part.crossRatioPart γ) 0 f z -
        conj (M.rhoField γ z) * wittSubsetOp (M.part.crossRatioPart γ) 1 f z := by rfl

/-- Vanishing of `crossRatioSubGen M γ` on any cross-ratio of four distinct vertices in `𝒞_γ`. -/
theorem crossRatioSubGen_oscillatorCrossRatio {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (γ : Fin c) {a b c' d : V}
    (ha : a ∈ M.part.crossRatioPart γ) (hb : b ∈ M.part.crossRatioPart γ)
    (hc : c' ∈ M.part.crossRatioPart γ) (hd : d ∈ M.part.crossRatioPart γ)
    (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d) (hbc : b ≠ c') (hbd : b ≠ d) (hcd : c' ≠ d)
    {z : V → ℂ} (hzcb : z c' ≠ z b) (hzda : z d ≠ z a) :
    crossRatioSubGen M γ (oscillatorCrossRatio a b c' d) z = 0 := by
  rw [crossRatioSubGen_apply,
    wittSubsetOp_neg_one_oscillatorCrossRatio _ ha hb hc hd hab hac had hbc hbd hcd hzcb hzda,
    wittSubsetOp_zero_oscillatorCrossRatio _ ha hb hc hd hab hac had hbc hbd hcd hzcb hzda,
    wittSubsetOp_one_oscillatorCrossRatio _ ha hb hc hd hab hac had hbc hbd hcd hzcb hzda]; simp

/-- Coordinate-sum equivalence of `crossRatioSubGen M γ` on `𝕋^V`. -/
theorem crossRatioSubGen_eq_sum {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (γ : Fin c) (f : (V → ℂ) → ℂ) {z : V → ℂ}
    (hz : ∀ j ∈ M.part.crossRatioPart γ, ‖z j‖ = 1) :
    crossRatioSubGen M γ f z =
      ∑ j ∈ M.part.crossRatioPart γ,
        kuramotoComplexVec (interactionMatrix M.toKuramotoGraph) z j *
          deriv (fun w : ℂ ↦ f (coordUpdate z j w)) (z j) := by
  rw [crossRatioSubGen_apply, wittSubsetOp_apply, wittSubsetOp_apply, wittSubsetOp_apply,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [M.kuramotoComplexVec_of_mem_crossRatioPart hj (hz j hj), wittCoordOp_apply,
    wittCoordOp_apply, wittCoordOp_apply, show (-1 : ℤ) + 1 = 0 by norm_num,
    show (0 : ℤ) + 1 = 1 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num, zpow_zero, zpow_one,
    zpow_two, show ∑ k : V, (M.crossCouplingA γ k * z k -
      conj (M.crossCouplingA γ k) * conj (z k) * z j ^ 2) =
      M.rhoField γ z - conj (M.rhoField γ z) * z j ^ 2 by
      simp [ModularKuramotoGraph.rhoField_apply, map_sum, Finset.sum_mul, Finset.sum_sub_distrib,
        mul_assoc]]; ring

/-- Koopman sub-generator `𝒦_NI` on the non-integrable vertex subset `𝒫`. -/
noncomputable def nonIntegrableSubGen {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (f : (V → ℂ) → ℂ) (z : V → ℂ) : ℂ :=
  ∑ j ∈ M.part.nonIntegrablePart,
    kuramotoComplexVec (interactionMatrix M.toKuramotoGraph) z j *
      deriv (fun w : ℂ ↦ f (coordUpdate z j w)) (z j)

/-- Pointwise evaluation of `nonIntegrableSubGen M`. -/
@[simp]
theorem nonIntegrableSubGen_apply {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (f : (V → ℂ) → ℂ) (z : V → ℂ) :
    nonIntegrableSubGen M f z =
      ∑ j ∈ M.part.nonIntegrablePart,
        kuramotoComplexVec (interactionMatrix M.toKuramotoGraph) z j *
          deriv (fun w : ℂ ↦ f (coordUpdate z j w)) (z j) := by rfl

/-- Decomposition `𝒦 = ∑_τ 𝒥_τ + ∑_γ 𝒦_γ + 𝒦_NI` of the Koopman generator of a
`ModularKuramotoGraph` on `𝕋^V`. -/
theorem ModularKuramotoGraph.koopmanGen_eq_split {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (f : (V → ℂ) → ℂ) {z : V → ℂ}
    (hz : ∀ k : V, ‖z k‖ = 1) :
    koopmanGen (interactionMatrix M.toKuramotoGraph) f z =
      (∑ τ : Fin m, monomialSubGen M τ f z) +
        (∑ γ : Fin c, crossRatioSubGen M γ f z) + nonIntegrableSubGen M f z := by
  rw [koopmanGen_eq_sum_kuramotoComplexVec, M.part.sum_univ]
  congr 2
  · refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [monomialSubGen_apply]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [M.kuramotoComplexVec_of_mem_monomialPart hj (hz j)]
  · refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [crossRatioSubGen_eq_sum M γ f fun j _ ↦ hz j]

end Papers.arxiv_2607_02617
