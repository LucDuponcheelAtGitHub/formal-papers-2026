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

public import Papers.arxiv_2607_02617.Defs

/-!
# Block-Structured Modular Kuramoto Graphs and Reduced Couplings

This module defines the block-structured modular Kuramoto graph family of Table I
(`tab:random_graph`) — supporting `m` monomial eigenfunctions and `∑_γ (n_γ - 3)` conserved
cross-ratios — together with its effective frequencies, order fields, consecutive conserved
monomial exponents, and the closed coupling functions `F_γ` and `G_j` of Table II
(`tab:partially_integrated`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.02617».ModularKuramotoGraph`: block-structured graph family of Table I.
* `Papers.«arxiv-2607.02617».ModularKuramotoGraph.toKuramotoGraph`: induced `KuramotoGraph`.
* `Papers.«arxiv-2607.02617».ModularKuramotoGraph.effectiveFreq`,
  `Papers.«arxiv-2607.02617».ModularKuramotoGraph.rhoField`: effective frequencies `Ω_γ` and
  order fields `ρ_γ` (`subsec:partially_integrable_model`, `eq:rho`).
* `Papers.«arxiv-2607.02617».ModularKuramotoGraph.monomialFreq`,
  `Papers.«arxiv-2607.02617».ModularKuramotoGraph.consecMonomialExp`: monomial eigenfrequencies
  `ω̃_τ` and consecutive conserved exponent vectors `ν_η` (`eq:nueta`).
* `Papers.«arxiv-2607.02617».reducedCouplingF`, `Papers.«arxiv-2607.02617».reducedCouplingG`:
  closed coupling functions `F_γ` and `G_j` (`tab:partially_integrated`).

## Source correspondence

* `arXiv:2607.02617`, Section II (`tab:random_graph`, `eq:complex_random_matrix`,
  `subsec:partially_integrable_model`, `eq:rho`) and Section III (`eq:nueta`,
  `tab:partially_integrated`).
-/

public section

namespace Papers.arxiv_2607_02617

open Complex Matrix
open scoped ComplexConjugate

/-- Block-structured modular Kuramoto graph constructed in Table I (`tab:random_graph`), admitting
`m` monomial eigenfunctions and `∑_γ (n_γ - 3)` conserved cross-ratios. -/
structure ModularKuramotoGraph (V : Type*) [Fintype V] (m c : ℕ) where
  /-- Underlying vertex motif partition `P = {ℳ_1, ..., ℳ_m, 𝒞_1, ..., 𝒞_c, 𝒫}`. -/
  part : VertexMotifPartition V m c
  /-- Monomial exponent vector `μ_τ` for each part `ℳ_τ`. -/
  monomialExp : Fin m → V → ℝ
  /-- Support condition: `μ_{τ j} ≠ 0 ↔ j ∈ ℳ_τ`. -/
  monomialExp_ne_zero_iff : ∀ (τ : Fin m) (j : V),
    monomialExp τ j ≠ 0 ↔ j ∈ part.monomialPart τ
  /-- Real block-diagonal generator `B` on `ℳ_1, ..., ℳ_m` with `S = B + Bᵀ`. -/
  blockMatB : Matrix V V ℝ
  /-- Zero entries of `B` outside the diagonal blocks `ℳ_τ × ℳ_τ`. -/
  blockMatB_blockDiag : ∀ j k : V,
    (∀ τ : Fin m, ¬(j ∈ part.monomialPart τ ∧ k ∈ part.monomialPart τ)) → blockMatB j k = 0
  /-- Vanishing diagonal of `B` so self-loops `W_{jj} = 0` hold. -/
  diag_blockMatB : ∀ j : V, blockMatB j j = 0
  /-- Real block-diagonal phase-lag generator `β` on `ℳ_1, ..., ℳ_m` with `κ = β - βᵀ`. -/
  blockLagBeta : Matrix V V ℝ
  /-- Zero entries of `β` outside the diagonal blocks `ℳ_τ × ℳ_τ`. -/
  blockLagBeta_blockDiag : ∀ j k : V,
    (∀ τ : Fin m, ¬(j ∈ part.monomialPart τ ∧ k ∈ part.monomialPart τ)) → blockLagBeta j k = 0
  /-- Phase-lag bound `|β_{jk} - β_{kj}| < π / 2` on each `ℳ_τ`. -/
  blockLagBeta_lt_pi_div_two : ∀ (τ : Fin m),
    ∀ j ∈ part.monomialPart τ, ∀ k ∈ part.monomialPart τ,
      |blockLagBeta j k - blockLagBeta k j| < Real.pi / 2
  /-- Cross-ratio coupling weight matrix `C` of size `|V| × c` (e.g. `Q ∘ R`). -/
  crossWeightC : Matrix V (Fin c) ℝ
  /-- Cross-ratio phase-lag matrix `χ` of size `|V| × c`. -/
  crossLagChi : Matrix V (Fin c) ℝ
  /-- Phase-lag bound `|χ_{k γ}| < π / 2` for all `k ∈ V` and `γ`. -/
  crossLagChi_lt_pi_div_two : ∀ (k : V) (γ : Fin c), |crossLagChi k γ| < Real.pi / 2
  /-- Reference oscillator `ℓ_γ ∈ 𝒞_γ` for each cross-ratio motif. -/
  refVertex : Fin c → V
  /-- Membership `ℓ_γ ∈ 𝒞_γ`. -/
  refVertex_mem : ∀ γ : Fin c, refVertex γ ∈ part.crossRatioPart γ
  /-- Base natural frequencies (unrestricted on `ℳ`, `𝒫`, and at reference vertices `ℓ_γ`). -/
  baseFreq : V → ℝ
  /-- Arbitrary coupling weights on the non-integrable block `𝒫 × V`. -/
  nonIntegrableWeight : Matrix V V ℝ
  /-- Vanishing diagonal on `nonIntegrableWeight`. -/
  diag_nonIntegrableWeight : ∀ j : V, nonIntegrableWeight j j = 0
  /-- Arbitrary phase lags on the non-integrable block `𝒫 × V`. -/
  nonIntegrableLag : Matrix V V ℝ
  /-- Vanishing diagonal on `nonIntegrableLag`. -/
  diag_nonIntegrableLag : ∀ j : V, nonIntegrableLag j j = 0

/-- Symmetric block matrix `S = B + Bᵀ` of Table I. -/
def ModularKuramotoGraph.symmBlockS {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) : Matrix V V ℝ :=
  M.blockMatB + M.blockMatBᵀ

@[simp]
theorem ModularKuramotoGraph.symmBlockS_apply {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (j k : V) :
    M.symmBlockS j k = M.blockMatB j k + M.blockMatB k j := by rfl

theorem ModularKuramotoGraph.symmBlockS_symm {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (j k : V) :
    M.symmBlockS j k = M.symmBlockS k j := by
  simp [add_comm]

theorem ModularKuramotoGraph.diag_symmBlockS {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (j : V) :
    M.symmBlockS j j = 0 := by
  simp [M.diag_blockMatB j]

/-- Skew-symmetric phase-lag block matrix `κ = β - βᵀ` of Table I. -/
def ModularKuramotoGraph.skewLagKappa {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) : Matrix V V ℝ :=
  M.blockLagBeta - M.blockLagBetaᵀ

@[simp]
theorem ModularKuramotoGraph.skewLagKappa_apply {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (j k : V) :
    M.skewLagKappa j k = M.blockLagBeta j k - M.blockLagBeta k j := by rfl

theorem ModularKuramotoGraph.skewLagKappa_skew {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (j k : V) :
    M.skewLagKappa j k = -M.skewLagKappa k j := by
  simp [neg_sub]

theorem ModularKuramotoGraph.diag_skewLagKappa {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (j : V) :
    M.skewLagKappa j j = 0 := by
  simp

/-- Complex coupling matrix `𝒜_{γ k} = (1/2) C_{k γ} exp(-i χ_{k γ})` of Table I. -/
noncomputable def ModularKuramotoGraph.crossCouplingA {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (γ : Fin c) (k : V) : ℂ :=
  (1 / 2 : ℂ) * (M.crossWeightC k γ : ℂ) *
    Complex.exp (-Complex.I * (M.crossLagChi k γ : ℂ))

@[simp]
theorem ModularKuramotoGraph.crossCouplingA_apply {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (γ : Fin c) (k : V) :
    M.crossCouplingA γ k =
      (1 / 2 : ℂ) * (M.crossWeightC k γ : ℂ) *
        Complex.exp (-Complex.I * (M.crossLagChi k γ : ℂ)) := by rfl

/-- Effective natural frequency `Ω_γ = ω_{ℓ_γ} - 2 Im(𝒜_{γ, ℓ_γ})` of motif `𝒞_γ`. -/
noncomputable def ModularKuramotoGraph.effectiveFreq {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (γ : Fin c) : ℝ :=
  M.baseFreq (M.refVertex γ) - 2 * (M.crossCouplingA γ (M.refVertex γ)).im

@[simp]
theorem ModularKuramotoGraph.effectiveFreq_apply {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (γ : Fin c) :
    M.effectiveFreq γ =
      M.baseFreq (M.refVertex γ) - 2 * (M.crossCouplingA γ (M.refVertex γ)).im := by rfl

/-- Complex order field `ρ_γ(z) = ∑_{k ∈ V} 𝒜_{γ k} z_k` driving cross-ratio motif `𝒞_γ`
(`eq:rho`). -/
noncomputable def ModularKuramotoGraph.rhoField {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (γ : Fin c) (z : V → ℂ) : ℂ :=
  ∑ k : V, M.crossCouplingA γ k * z k

@[simp]
theorem ModularKuramotoGraph.rhoField_apply {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (γ : Fin c) (z : V → ℂ) :
    M.rhoField γ z = ∑ k : V, M.crossCouplingA γ k * z k := by rfl

/-- Natural frequency assignment `ω_j` of Table I (`tab:random_graph`, Frequency row). -/
noncomputable def ModularKuramotoGraph.natFreq {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (j : V) : ℝ := by
  classical
  exact if h : ∃ γ : Fin c, j ∈ M.part.crossRatioPart γ then
    let γ := h.choose
    M.baseFreq (M.refVertex γ) +
      2 * ((M.crossCouplingA γ j).im - (M.crossCouplingA γ (M.refVertex γ)).im)
  else
    M.baseFreq j

theorem ModularKuramotoGraph.natFreq_of_mem_crossRatioPart {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) {γ : Fin c} {j : V} (hj : j ∈ M.part.crossRatioPart γ) :
    M.natFreq j = M.baseFreq (M.refVertex γ) +
      2 * ((M.crossCouplingA γ j).im - (M.crossCouplingA γ (M.refVertex γ)).im) := by
  classical
  have hex : ∃ γ' : Fin c, j ∈ M.part.crossRatioPart γ' := ⟨γ, hj⟩
  have hγ : hex.choose = γ := M.part.crossRatioPart_unique hex.choose_spec hj
  simp [ModularKuramotoGraph.natFreq, hex, hγ]

theorem ModularKuramotoGraph.natFreq_of_not_mem_crossRatioUnion {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) {j : V} (hj : j ∉ M.part.crossRatioUnion) :
    M.natFreq j = M.baseFreq j := by
  classical
  have hno : ¬ ∃ γ : Fin c, j ∈ M.part.crossRatioPart γ := by
    simpa [VertexMotifPartition.mem_crossRatioUnion] using hj
  simp [ModularKuramotoGraph.natFreq, hno]

@[simp]
theorem ModularKuramotoGraph.natFreq_refVertex {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (γ : Fin c) :
    M.natFreq (M.refVertex γ) = M.baseFreq (M.refVertex γ) := by
  rw [M.natFreq_of_mem_crossRatioPart (M.refVertex_mem γ)]
  ring

/-- Directed weight matrix `W` of Table I (with zero diagonal self-loops per Section I). -/
noncomputable def ModularKuramotoGraph.weightMatrix {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) : Matrix V V ℝ :=
  Matrix.of fun j k ↦ by
    classical
    exact if j = k then 0
    else if hM : ∃ τ : Fin m, j ∈ M.part.monomialPart τ then
      let τ := hM.choose
      M.symmBlockS j k / M.monomialExp τ j
    else if hC : ∃ γ : Fin c, j ∈ M.part.crossRatioPart γ then
      let γ := hC.choose
      M.crossWeightC k γ
    else
      M.nonIntegrableWeight j k

@[simp]
theorem ModularKuramotoGraph.weightMatrix_diag {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (j : V) :
    M.weightMatrix j j = 0 := by
  classical
  simp [ModularKuramotoGraph.weightMatrix]

theorem ModularKuramotoGraph.weightMatrix_of_mem_monomialPart {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) {τ : Fin m} {j k : V}
    (hjk : j ≠ k) (hj : j ∈ M.part.monomialPart τ) :
    M.weightMatrix j k = M.symmBlockS j k / M.monomialExp τ j := by
  classical
  have hex : ∃ τ' : Fin m, j ∈ M.part.monomialPart τ' := ⟨τ, hj⟩
  have hτ : hex.choose = τ := M.part.monomialPart_unique hex.choose_spec hj
  simp [ModularKuramotoGraph.weightMatrix, hjk, hex, hτ]

theorem ModularKuramotoGraph.weightMatrix_of_mem_crossRatioPart {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) {γ : Fin c} {j k : V}
    (hjk : j ≠ k) (hj : j ∈ M.part.crossRatioPart γ) :
    M.weightMatrix j k = M.crossWeightC k γ := by
  classical
  have hnoM : ¬ ∃ τ : Fin m, j ∈ M.part.monomialPart τ := by
    rintro ⟨τ, hτ⟩
    exact Finset.disjoint_left.mp (M.part.disjoint_monomial_crossRatio τ γ) hτ hj
  have hex : ∃ γ' : Fin c, j ∈ M.part.crossRatioPart γ' := ⟨γ, hj⟩
  have hγ : hex.choose = γ := M.part.crossRatioPart_unique hex.choose_spec hj
  simp [ModularKuramotoGraph.weightMatrix, hjk, hnoM, hex, hγ]

theorem ModularKuramotoGraph.weightMatrix_of_mem_nonIntegrablePart {V : Type*} [Fintype V]
    {m c : ℕ} (M : ModularKuramotoGraph V m c) {j k : V}
    (hjk : j ≠ k) (hj : j ∈ M.part.nonIntegrablePart) :
    M.weightMatrix j k = M.nonIntegrableWeight j k := by
  classical
  have hnoM : ¬ ∃ τ : Fin m, j ∈ M.part.monomialPart τ := by
    rintro ⟨τ, hτ⟩
    exact Finset.disjoint_left.mp (M.part.disjoint_monomial_nonIntegrable τ) hτ hj
  have hnoC : ¬ ∃ γ : Fin c, j ∈ M.part.crossRatioPart γ := by
    rintro ⟨γ, hγ⟩
    exact Finset.disjoint_left.mp (M.part.disjoint_crossRatio_nonIntegrable γ) hγ hj
  simp [ModularKuramotoGraph.weightMatrix, hjk, hnoM, hnoC]

/-- Phase-lag matrix `α` of Table I (with zero diagonal self-loops per Section I). -/
noncomputable def ModularKuramotoGraph.phaseLagMatrix {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) : Matrix V V ℝ :=
  Matrix.of fun j k ↦ by
    classical
    exact if j = k then 0
    else if ∃ τ : Fin m, j ∈ M.part.monomialPart τ then
      M.skewLagKappa j k
    else if hC : ∃ γ : Fin c, j ∈ M.part.crossRatioPart γ then
      let γ := hC.choose
      M.crossLagChi k γ
    else
      M.nonIntegrableLag j k

@[simp]
theorem ModularKuramotoGraph.phaseLagMatrix_diag {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (j : V) :
    M.phaseLagMatrix j j = 0 := by
  classical
  simp [ModularKuramotoGraph.phaseLagMatrix]

theorem ModularKuramotoGraph.phaseLagMatrix_of_mem_monomialPart {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) {τ : Fin m} {j k : V}
    (hjk : j ≠ k) (hj : j ∈ M.part.monomialPart τ) :
    M.phaseLagMatrix j k = M.skewLagKappa j k := by
  classical
  have hex : ∃ τ' : Fin m, j ∈ M.part.monomialPart τ' := ⟨τ, hj⟩
  simp [ModularKuramotoGraph.phaseLagMatrix, hjk, hex]

theorem ModularKuramotoGraph.phaseLagMatrix_of_mem_crossRatioPart {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) {γ : Fin c} {j k : V}
    (hjk : j ≠ k) (hj : j ∈ M.part.crossRatioPart γ) :
    M.phaseLagMatrix j k = M.crossLagChi k γ := by
  classical
  have hnoM : ¬ ∃ τ : Fin m, j ∈ M.part.monomialPart τ := by
    rintro ⟨τ, hτ⟩
    exact Finset.disjoint_left.mp (M.part.disjoint_monomial_crossRatio τ γ) hτ hj
  have hex : ∃ γ' : Fin c, j ∈ M.part.crossRatioPart γ' := ⟨γ, hj⟩
  have hγ : hex.choose = γ := M.part.crossRatioPart_unique hex.choose_spec hj
  simp [ModularKuramotoGraph.phaseLagMatrix, hjk, hnoM, hex, hγ]

theorem ModularKuramotoGraph.phaseLagMatrix_of_mem_nonIntegrablePart {V : Type*} [Fintype V]
    {m c : ℕ} (M : ModularKuramotoGraph V m c) {j k : V}
    (hjk : j ≠ k) (hj : j ∈ M.part.nonIntegrablePart) :
    M.phaseLagMatrix j k = M.nonIntegrableLag j k := by
  classical
  have hnoM : ¬ ∃ τ : Fin m, j ∈ M.part.monomialPart τ := by
    rintro ⟨τ, hτ⟩
    exact Finset.disjoint_left.mp (M.part.disjoint_monomial_nonIntegrable τ) hτ hj
  have hnoC : ¬ ∃ γ : Fin c, j ∈ M.part.crossRatioPart γ := by
    rintro ⟨γ, hγ⟩
    exact Finset.disjoint_left.mp (M.part.disjoint_crossRatio_nonIntegrable γ) hγ hj
  simp [ModularKuramotoGraph.phaseLagMatrix, hjk, hnoM, hnoC]

/-- Canonical `KuramotoGraph V` underlying a `ModularKuramotoGraph V m c`. -/
noncomputable def ModularKuramotoGraph.toKuramotoGraph {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) : KuramotoGraph V where
  natFreq := M.natFreq
  weight := M.weightMatrix
  phaseLag := M.phaseLagMatrix
  diag_weight := M.weightMatrix_diag
  diag_phaseLag := M.phaseLagMatrix_diag

@[simp]
theorem ModularKuramotoGraph.toKuramotoGraph_natFreq {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) :
    M.toKuramotoGraph.natFreq = M.natFreq := by rfl

@[simp]
theorem ModularKuramotoGraph.toKuramotoGraph_weight {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) :
    M.toKuramotoGraph.weight = M.weightMatrix := by rfl

@[simp]
theorem ModularKuramotoGraph.toKuramotoGraph_phaseLag {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) :
    M.toKuramotoGraph.phaseLag = M.phaseLagMatrix := by rfl

/-- Monomial eigenfunction frequency `ω̃_τ = μ_τᵀ ω`. -/
noncomputable def ModularKuramotoGraph.monomialFreq {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (τ : Fin m) : ℝ :=
  ∑ j : V, M.monomialExp τ j * M.natFreq j

@[simp]
theorem ModularKuramotoGraph.monomialFreq_apply {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (τ : Fin m) :
    M.monomialFreq τ = ∑ j : V, M.monomialExp τ j * M.natFreq j := by rfl

/-- Consecutive conserved monomial exponent vector `ν_η = ω̃_{η+1} μ_η - ω̃_η μ_{η+1}` (`eq:nueta`)
indexed by `η : Fin (m - 1)` when `m ≥ 1`. -/
noncomputable def ModularKuramotoGraph.consecMonomialExp {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (η : Fin (m - 1)) (j : V) : ℝ :=
  let τ₀ : Fin m := ⟨η.1, by omega⟩
  let τ₁ : Fin m := ⟨η.1 + 1, by omega⟩
  M.monomialFreq τ₁ * M.monomialExp τ₀ j - M.monomialFreq τ₀ * M.monomialExp τ₁ j

@[simp]
theorem ModularKuramotoGraph.consecMonomialExp_apply {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (η : Fin (m - 1)) (j : V) :
    M.consecMonomialExp η j =
      M.monomialFreq ⟨η.1 + 1, by omega⟩ * M.monomialExp ⟨η.1, by omega⟩ j -
        M.monomialFreq ⟨η.1, by omega⟩ * M.monomialExp ⟨η.1 + 1, by omega⟩ j := by rfl

/-- Closed coupling function `F_γ(Z, ζ, ξ, z_𝒫)` driving `(Z_γ, ζ_γ)` in Table II
(`tab:partially_integrated`). Here `elimIdx` indexes `ℐ = {j_1, ..., j_{m-1}}`, `elimSet` is `ℐ`,
and `elimTerm ε` is `e^{i κ_ε} ξ^{v_ε}`. -/
noncomputable def reducedCouplingF {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (elimIdx : Fin (m - 1) → V) (elimSet : Finset V)
    (w : V → ℂ) (Z ζ : Fin c → ℂ) (ξ : V → ℂ) (elimTerm : Fin (m - 1) → ℂ)
    (zP : V → ℂ) (γ : Fin c) : ℂ := by
  classical
  exact (∑ k ∈ M.part.monomialUnion \ elimSet, M.crossCouplingA γ k * ξ k) +
    (∑ ε : Fin (m - 1), M.crossCouplingA γ (elimIdx ε) * elimTerm ε) +
    (∑ δ : Fin c, ∑ k ∈ M.part.crossRatioPart δ,
      M.crossCouplingA γ k * wsMap (Z δ) (ζ δ) (w k)) +
    (∑ k ∈ M.part.nonIntegrablePart, M.crossCouplingA γ k * zP k)

theorem reducedCouplingF_apply {V : Type*} [Fintype V] [DecidableEq V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (elimIdx : Fin (m - 1) → V) (elimSet : Finset V)
    (w : V → ℂ) (Z ζ : Fin c → ℂ) (ξ : V → ℂ) (elimTerm : Fin (m - 1) → ℂ)
    (zP : V → ℂ) (γ : Fin c) :
    reducedCouplingF M elimIdx elimSet w Z ζ ξ elimTerm zP γ =
      (∑ k ∈ M.part.monomialUnion \ elimSet, M.crossCouplingA γ k * ξ k) +
      (∑ ε : Fin (m - 1), M.crossCouplingA γ (elimIdx ε) * elimTerm ε) +
      (∑ δ : Fin c, ∑ k ∈ M.part.crossRatioPart δ,
        M.crossCouplingA γ k * wsMap (Z δ) (ζ δ) (w k)) +
      (∑ k ∈ M.part.nonIntegrablePart, M.crossCouplingA γ k * zP k) := by
  unfold reducedCouplingF
  congr 3
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp

/-- Closed coupling function `G_j(Z, ζ, ξ, z_𝒫)` driving `z_j` (`j ∈ 𝒫`) in Table II
(`tab:partially_integrated`). -/
noncomputable def reducedCouplingG {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (elimIdx : Fin (m - 1) → V) (elimSet : Finset V)
    (w : V → ℂ) (Z ζ : Fin c → ℂ) (ξ : V → ℂ) (elimTerm : Fin (m - 1) → ℂ)
    (zP : V → ℂ) (j : V) : ℂ := by
  classical
  let A := interactionMatrix M.toKuramotoGraph
  exact (∑ k ∈ M.part.monomialUnion \ elimSet, A j k * ξ k) +
    (∑ ε : Fin (m - 1), A j (elimIdx ε) * elimTerm ε) +
    (∑ δ : Fin c, ∑ k ∈ M.part.crossRatioPart δ,
      A j k * wsMap (Z δ) (ζ δ) (w k)) +
    (∑ k ∈ M.part.nonIntegrablePart, A j k * zP k)

theorem reducedCouplingG_apply {V : Type*} [Fintype V] [DecidableEq V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (elimIdx : Fin (m - 1) → V) (elimSet : Finset V)
    (w : V → ℂ) (Z ζ : Fin c → ℂ) (ξ : V → ℂ) (elimTerm : Fin (m - 1) → ℂ)
    (zP : V → ℂ) (j : V) :
    reducedCouplingG M elimIdx elimSet w Z ζ ξ elimTerm zP j =
      let A := interactionMatrix M.toKuramotoGraph
      (∑ k ∈ M.part.monomialUnion \ elimSet, A j k * ξ k) +
      (∑ ε : Fin (m - 1), A j (elimIdx ε) * elimTerm ε) +
      (∑ δ : Fin c, ∑ k ∈ M.part.crossRatioPart δ,
        A j k * wsMap (Z δ) (ζ δ) (w k)) +
      (∑ k ∈ M.part.nonIntegrablePart, A j k * zP k) := by
  dsimp only [reducedCouplingG]
  congr 3
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp

end Papers.arxiv_2607_02617
