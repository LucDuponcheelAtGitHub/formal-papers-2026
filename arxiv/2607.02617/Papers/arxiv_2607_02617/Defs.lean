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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Algebra.Field.CrossRatio

/-!
# Core Kuramoto, Koopman, Motif, and Disk-Automorphism Definitions

This module defines the canonical mathematical objects for the generalized Kuramoto-Sakaguchi
phase-oscillator network, its complex unit-circle formulation, its Koopman and Witt differential
generators, monomial and cross-ratio observables, vertex motif partitions, motif conditions
1.1–1.4 and 2.1–2.3, and disk-automorphism / Watanabe-Strogatz maps under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.02617».KuramotoGraph`: weighted, phase-lagged oscillator network on `V`.
* `Papers.«arxiv-2607.02617».interactionMatrix`: complex interaction matrix `A`
  (`eq:complex_matrix`).
* `Papers.«arxiv-2607.02617».kuramotoPhaseVec`, `Papers.«arxiv-2607.02617».kuramotoComplexVec`:
  real phase (`eq:kuramoto`) and complex unit-circle (`eq:kuramotoz`) Kuramoto vector fields.
* `Papers.«arxiv-2607.02617».wittCoordOp`, `Papers.«arxiv-2607.02617».koopmanGen`,
  `Papers.«arxiv-2607.02617».phaseKoopmanGen`: Witt operators and Koopman generators (`eq:kooku`).
* `Papers.«arxiv-2607.02617».phaseMonomial`, `Papers.«arxiv-2607.02617».oscillatorCrossRatio`:
  monomial observables and cross-ratios (`eq:cross_ratio`) via `Field.crossRatio`.
* `Papers.«arxiv-2607.02617».VertexMotifPartition`, `Papers.«arxiv-2607.02617».IsMonomialMotif`,
  `Papers.«arxiv-2607.02617».IsCrossRatioQuadruple`, `Papers.«arxiv-2607.02617».IsCrossRatioMotif`:
  vertex motif partitions and structural conditions 1.1–1.4 and 2.1–2.3.
* `Papers.«arxiv-2607.02617».diskAut`, `Papers.«arxiv-2607.02617».wsMap`,
  `Papers.«arxiv-2607.02617».wsInvMap`: Poincaré disk automorphisms and Watanabe-Strogatz maps.

## Source correspondence

* `arXiv:2607.02617`, Section I (`sec:different_descriptions`, `eq:kuramoto`, `eq:kuramotoz`,
  `eq:complex_matrix`, `eq:kooku`), Section II (`eq:cross_ratio`, `itm:1.1`–`itm:1.4`,
  `itm:2.1`–`itm:2.3`), and Section III (`subsec:WS_derivation`, `eq:auto_ric`, `eq:wj`).

## Formalization notes

* In `paper_partial_integration.tex:220`, the inline definition of `L_n` writes exponent `n - 1`
  instead of `n + 1`; `wittCoordOp` uses the exponent `n + 1` matching `eq:kooku` (`L891`) and
  `L_n^γ` (`L380, L961`).
* In `paper_partial_integration.tex:561` (`eq:wj`), the inverse Watanabe-Strogatz prefactor is
  written `e^{+i φ_γ}` instead of `e^{-i φ_γ}` (`conj ζ_γ`); `wsInvMap` uses `conj ζ`.
-/

public section

namespace Papers.arxiv_2607_02617

open Complex Matrix
open scoped ComplexConjugate

/-! ### Coordinate updates and Section I: Generalized Kuramoto network -/

/-- DecidableEq-free coordinate update replacing entry `j` of `x : V → α` with `v`. -/
noncomputable def coordUpdate {V α : Type*} (x : V → α) (j : V) (v : α) : V → α :=
  fun i ↦ by
    classical
    exact if i = j then v else x i

@[simp]
theorem coordUpdate_same {V α : Type*} (x : V → α) (j : V) (v : α) :
    coordUpdate x j v j = v := by
  classical
  simp [coordUpdate]

theorem coordUpdate_ne {V α : Type*} (x : V → α) {i j : V} (v : α) (h : i ≠ j) :
    coordUpdate x j v i = x i := by
  classical
  simp [coordUpdate, h]

@[simp]
theorem coordUpdate_self {V α : Type*} (x : V → α) (j : V) :
    coordUpdate x j (x j) = x := by
  ext i
  by_cases h : i = j
  · subst h
    simp
  · exact coordUpdate_ne x (x j) h

theorem coordUpdate_eq_update {V α : Type*} [DecidableEq V] (x : V → α) (j : V) (v : α) :
    coordUpdate x j v = Function.update x j v := by
  ext i
  by_cases h : i = j
  · subst h
    simp
  · simp [coordUpdate_ne _ _ h, h]

/-- A generalized Kuramoto-Sakaguchi oscillator network on vertex type `V`, consisting of natural
frequencies `natFreq`, real coupling weights `weight`, and phase lags `phaseLag` with vanishing
self-loops on the diagonal. -/
@[ext]
structure KuramotoGraph (V : Type*) where
  /-- Natural frequency `ω_j` of each oscillator `j`. -/
  natFreq : V → ℝ
  /-- Directed coupling weight `W_{jk}` from oscillator `k` to oscillator `j`. -/
  weight : Matrix V V ℝ
  /-- Phase lag `α_{jk}` on the directed interaction from `k` to `j`. -/
  phaseLag : Matrix V V ℝ
  /-- Vanishing diagonal coupling weights `W_{jj} = 0`. -/
  diag_weight : ∀ j : V, weight j j = 0
  /-- Vanishing diagonal phase lags `α_{jj} = 0`. -/
  diag_phaseLag : ∀ j : V, phaseLag j j = 0

/-- Embed a real phase configuration `θ : V → ℝ` into the complex torus `𝕋^V ⊂ ℂ^V` via
`z_j = exp (i θ_j)`. -/
noncomputable def torusPoint {V : Type*} (θ : V → ℝ) (j : V) : ℂ :=
  Complex.exp (Complex.I * (θ j : ℂ))

theorem torusPoint_def {V : Type*} (θ : V → ℝ) :
    torusPoint θ = fun j ↦ Complex.exp (Complex.I * (θ j : ℂ)) := by rfl

@[simp]
theorem torusPoint_apply {V : Type*} (θ : V → ℝ) (j : V) :
    torusPoint θ j = Complex.exp (Complex.I * (θ j : ℂ)) := by rfl

theorem norm_torusPoint {V : Type*} (θ : V → ℝ) (j : V) :
    ‖torusPoint θ j‖ = 1 := by
  rw [torusPoint_apply, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (θ j)

theorem conj_torusPoint {V : Type*} (θ : V → ℝ) (j : V) :
    conj (torusPoint θ j) = Complex.exp (-Complex.I * (θ j : ℂ)) := by
  rw [torusPoint_apply, ← Complex.exp_conj]
  simp

theorem torusPoint_coordUpdate {V : Type*} (θ : V → ℝ) (j : V) (s : ℝ) :
    torusPoint (coordUpdate θ j s) =
      coordUpdate (torusPoint θ) j (Complex.exp (Complex.I * (s : ℂ))) := by
  ext i
  by_cases h : i = j
  · subst h
    simp
  · simp [torusPoint_apply, coordUpdate_ne _ _ h]

/-- Right-hand side `ω_j + ∑_k W_{jk} sin(θ_k - θ_j - α_{jk})` of the generalized Kuramoto phase
dynamics. -/
noncomputable def kuramotoPhaseVec {V : Type*} [Fintype V] (G : KuramotoGraph V)
    (θ : V → ℝ) (j : V) : ℝ :=
  G.natFreq j + ∑ k : V, G.weight j k * Real.sin (θ k - θ j - G.phaseLag j k)

theorem kuramotoPhaseVec_def {V : Type*} [Fintype V] (G : KuramotoGraph V) :
    kuramotoPhaseVec G = fun θ j ↦
      G.natFreq j + ∑ k : V, G.weight j k * Real.sin (θ k - θ j - G.phaseLag j k) := by rfl

@[simp]
theorem kuramotoPhaseVec_apply {V : Type*} [Fintype V] (G : KuramotoGraph V)
    (θ : V → ℝ) (j : V) :
    kuramotoPhaseVec G θ j =
      G.natFreq j + ∑ k : V, G.weight j k * Real.sin (θ k - θ j - G.phaseLag j k) := by rfl

/-- Complex interaction matrix `A = (1/2) (W ∘ e^{-i α} + i diag(ω))` associated with a
`KuramotoGraph`. -/
noncomputable def interactionMatrix {V : Type*} (G : KuramotoGraph V) : Matrix V V ℂ :=
  Matrix.of fun j k ↦ by
    classical
    exact (1 / 2 : ℂ) * ((G.weight j k : ℂ) * Complex.exp (-Complex.I * (G.phaseLag j k : ℂ)) +
      if j = k then Complex.I * (G.natFreq j : ℂ) else 0)

@[simp]
theorem interactionMatrix_diag {V : Type*} (G : KuramotoGraph V) (j : V) :
    interactionMatrix G j j = Complex.I * (G.natFreq j : ℂ) / 2 := by
  classical
  simp [interactionMatrix, G.diag_weight j, G.diag_phaseLag j]
  ring

theorem interactionMatrix_offDiag {V : Type*} (G : KuramotoGraph V) {j k : V} (hjk : j ≠ k) :
    interactionMatrix G j k =
      (1 / 2 : ℂ) * (G.weight j k : ℂ) * Complex.exp (-Complex.I * (G.phaseLag j k : ℂ)) := by
  classical
  simp [interactionMatrix, hjk, mul_assoc]

/-- Local complex coupling field `p_j(z) = ∑_k A_{jk} z_k` generated by a complex interaction
matrix `A`. -/
noncomputable def kuramotoOrderField {V : Type*} [Fintype V] (A : Matrix V V ℂ)
    (z : V → ℂ) (j : V) : ℂ :=
  ∑ k : V, A j k * z k

theorem kuramotoOrderField_def {V : Type*} [Fintype V] (A : Matrix V V ℂ) :
    kuramotoOrderField A = fun z j ↦ ∑ k : V, A j k * z k := by rfl

@[simp]
theorem kuramotoOrderField_apply {V : Type*} [Fintype V] (A : Matrix V V ℂ)
    (z : V → ℂ) (j : V) :
    kuramotoOrderField A z j = ∑ k : V, A j k * z k := by rfl

/-- Complex Kuramoto vector field `p_j(z) - conj(p_j(z)) z_j^2` on `ℂ^V`. -/
noncomputable def kuramotoComplexVec {V : Type*} [Fintype V] (A : Matrix V V ℂ)
    (z : V → ℂ) (j : V) : ℂ :=
  kuramotoOrderField A z j - conj (kuramotoOrderField A z j) * z j ^ 2

theorem kuramotoComplexVec_def {V : Type*} [Fintype V] (A : Matrix V V ℂ) :
    kuramotoComplexVec A = fun z j ↦
      kuramotoOrderField A z j - conj (kuramotoOrderField A z j) * z j ^ 2 := by rfl

@[simp]
theorem kuramotoComplexVec_apply {V : Type*} [Fintype V] (A : Matrix V V ℂ)
    (z : V → ℂ) (j : V) :
    kuramotoComplexVec A z j =
      kuramotoOrderField A z j - conj (kuramotoOrderField A z j) * z j ^ 2 := by rfl

/-- Complex coordinate Witt differential operator `L_{n, j} f(z) = z_j^{n + 1} ∂_{z_j} f(z)`. -/
noncomputable def wittCoordOp {V : Type*} (n : ℤ) (j : V)
    (f : (V → ℂ) → ℂ) (z : V → ℂ) : ℂ :=
  z j ^ (n + 1) * deriv (fun w : ℂ ↦ f (coordUpdate z j w)) (z j)

@[simp]
theorem wittCoordOp_apply {V : Type*} (n : ℤ) (j : V)
    (f : (V → ℂ) → ℂ) (z : V → ℂ) :
    wittCoordOp n j f z =
      z j ^ (n + 1) * deriv (fun w : ℂ ↦ f (coordUpdate z j w)) (z j) := by rfl

/-- Subset-summed complex Witt operator `L_n^S = ∑_{j ∈ S} z_j^{n + 1} ∂_{z_j}`. -/
noncomputable def wittSubsetOp {V : Type*} (S : Finset V) (n : ℤ)
    (f : (V → ℂ) → ℂ) (z : V → ℂ) : ℂ :=
  ∑ j ∈ S, wittCoordOp n j f z

@[simp]
theorem wittSubsetOp_apply {V : Type*} (S : Finset V) (n : ℤ)
    (f : (V → ℂ) → ℂ) (z : V → ℂ) :
    wittSubsetOp S n f z = ∑ j ∈ S, wittCoordOp n j f z := by rfl

/-- Phase-coordinate Witt operator `-i e^{i n θ_j} ∂_{θ_j}` corresponding to `z_j^{n + 1} ∂_{z_j}`
on `𝕋^V`. -/
noncomputable def phaseWittCoordOp {V : Type*} (n : ℤ) (j : V)
    (g : (V → ℝ) → ℂ) (θ : V → ℝ) : ℂ :=
  -Complex.I * Complex.exp (Complex.I * (n : ℂ) * (θ j : ℂ)) *
    deriv (fun s : ℝ ↦ g (coordUpdate θ j s)) (θ j)

@[simp]
theorem phaseWittCoordOp_apply {V : Type*} (n : ℤ) (j : V)
    (g : (V → ℝ) → ℂ) (θ : V → ℝ) :
    phaseWittCoordOp n j g θ =
      -Complex.I * Complex.exp (Complex.I * (n : ℂ) * (θ j : ℂ)) *
        deriv (fun s : ℝ ↦ g (coordUpdate θ j s)) (θ j) := by rfl

/-- Complex Koopman generator `𝒦 = p(z)ᵀ L_{-1} - conj(p(z))ᵀ L_1` acting on complex observables. -/
noncomputable def koopmanGen {V : Type*} [Fintype V] (A : Matrix V V ℂ)
    (f : (V → ℂ) → ℂ) (z : V → ℂ) : ℂ :=
  ∑ j : V, (kuramotoOrderField A z j * wittCoordOp (-1) j f z -
    conj (kuramotoOrderField A z j) * wittCoordOp 1 j f z)

theorem koopmanGen_def {V : Type*} [Fintype V] (A : Matrix V V ℂ) :
    koopmanGen A = fun f z ↦
      ∑ j : V, (kuramotoOrderField A z j * wittCoordOp (-1) j f z -
        conj (kuramotoOrderField A z j) * wittCoordOp 1 j f z) := by rfl

@[simp]
theorem koopmanGen_apply {V : Type*} [Fintype V] (A : Matrix V V ℂ)
    (f : (V → ℂ) → ℂ) (z : V → ℂ) :
    koopmanGen A f z =
      ∑ j : V, (kuramotoOrderField A z j * wittCoordOp (-1) j f z -
        conj (kuramotoOrderField A z j) * wittCoordOp 1 j f z) := by rfl

/-- Phase-space Koopman generator `∑_j θ̇_j ∂_{θ_j}` acting on real-phase observables. -/
noncomputable def phaseKoopmanGen {V : Type*} [Fintype V] (G : KuramotoGraph V)
    (g : (V → ℝ) → ℂ) (θ : V → ℝ) : ℂ :=
  ∑ j : V, (kuramotoPhaseVec G θ j : ℂ) *
    deriv (fun s : ℝ ↦ g (coordUpdate θ j s)) (θ j)

@[simp]
theorem phaseKoopmanGen_apply {V : Type*} [Fintype V] (G : KuramotoGraph V)
    (g : (V → ℝ) → ℂ) (θ : V → ℝ) :
    phaseKoopmanGen G g θ =
      ∑ j : V, (kuramotoPhaseVec G θ j : ℂ) *
        deriv (fun s : ℝ ↦ g (coordUpdate θ j s)) (θ j) := by rfl

/-- Predicate that a phase observable `ψ : (V → ℝ) → ℂ` is a partially differentiable
eigenfunction of `phaseKoopmanGen G` with eigenvalue `lam`. -/
def IsPhaseKoopmanEigenfunction {V : Type*} [Fintype V] (G : KuramotoGraph V)
    (ψ : (V → ℝ) → ℂ) (lam : ℂ) : Prop :=
  (∀ (θ : V → ℝ) (j : V), DifferentiableAt ℝ (fun s : ℝ ↦ ψ (coordUpdate θ j s)) (θ j)) ∧
    ∀ θ : V → ℝ, phaseKoopmanGen G ψ θ = lam * ψ θ

@[simp]
theorem isPhaseKoopmanEigenfunction_iff {V : Type*} [Fintype V] (G : KuramotoGraph V)
    (ψ : (V → ℝ) → ℂ) (lam : ℂ) :
    IsPhaseKoopmanEigenfunction G ψ lam ↔
      (∀ (θ : V → ℝ) (j : V), DifferentiableAt ℝ (fun s : ℝ ↦ ψ (coordUpdate θ j s)) (θ j)) ∧
        ∀ θ : V → ℝ, phaseKoopmanGen G ψ θ = lam * ψ θ := by rfl

/-- Predicate that a complex observable `ψ : (V → ℂ) → ℂ` is a complex-differentiable
eigenfunction of `koopmanGen A` on `U ⊆ ℂ^V` with eigenvalue `lam`. -/
def IsComplexKoopmanEigenfunctionOn {V : Type*} [Fintype V] (A : Matrix V V ℂ)
    (U : Set (V → ℂ)) (ψ : (V → ℂ) → ℂ) (lam : ℂ) : Prop :=
  (∀ z ∈ U, ∀ j : V, DifferentiableAt ℂ (fun w : ℂ ↦ ψ (coordUpdate z j w)) (z j)) ∧
    ∀ z ∈ U, koopmanGen A ψ z = lam * ψ z

@[simp]
theorem isComplexKoopmanEigenfunctionOn_iff {V : Type*} [Fintype V] (A : Matrix V V ℂ)
    (U : Set (V → ℂ)) (ψ : (V → ℂ) → ℂ) (lam : ℂ) :
    IsComplexKoopmanEigenfunctionOn A U ψ lam ↔
      (∀ z ∈ U, ∀ j : V, DifferentiableAt ℂ (fun w : ℂ ↦ ψ (coordUpdate z j w)) (z j)) ∧
        ∀ z ∈ U, koopmanGen A ψ z = lam * ψ z := by rfl

/-! ### Section II: Monomials, cross-ratios, vertex partitions, and motif predicates -/

/-- Monomial observable `z^μ = exp(i ∑_j μ_j θ_j)` in lifted phase coordinates `θ : V → ℝ`. -/
noncomputable def phaseMonomial {V : Type*} [Fintype V] (μ : V → ℝ) (θ : V → ℝ) : ℂ :=
  Complex.exp (Complex.I * ∑ j : V, (μ j : ℂ) * (θ j : ℂ))

theorem phaseMonomial_def {V : Type*} [Fintype V] (μ : V → ℝ) :
    phaseMonomial μ = fun θ ↦ Complex.exp (Complex.I * ∑ j : V, (μ j : ℂ) * (θ j : ℂ)) := by rfl

@[simp]
theorem phaseMonomial_apply {V : Type*} [Fintype V] (μ : V → ℝ) (θ : V → ℝ) :
    phaseMonomial μ θ = Complex.exp (Complex.I * ∑ j : V, (μ j : ℂ) * (θ j : ℂ)) := by rfl

theorem phaseMonomial_ne_zero {V : Type*} [Fintype V] (μ : V → ℝ) (θ : V → ℝ) :
    phaseMonomial μ θ ≠ 0 :=
  Complex.exp_ne_zero _

/-- Principal-branch complex monomial `∏_j z_j^{μ_j}` on `ℂ^V`. -/
noncomputable def complexMonomial {V : Type*} [Fintype V] (μ : V → ℝ) (z : V → ℂ) : ℂ :=
  ∏ j : V, z j ^ (μ j : ℂ)

@[simp]
theorem complexMonomial_apply {V : Type*} [Fintype V] (μ : V → ℝ) (z : V → ℂ) :
    complexMonomial μ z = ∏ j : V, z j ^ (μ j : ℂ) := by rfl

/-- Oscillator cross-ratio `c_{abcd}(z) = ((z_c - z_a)(z_d - z_b)) / ((z_c - z_b)(z_d - z_a))`,
defined canonically via `Field.crossRatio (z a) (z d) (z b) (z c)`. -/
noncomputable def oscillatorCrossRatio {V : Type*} (a b c d : V) (z : V → ℂ) : ℂ :=
  Field.crossRatio (z a) (z d) (z b) (z c)

theorem oscillatorCrossRatio_def {V : Type*} (a b c d : V) (z : V → ℂ) :
    oscillatorCrossRatio a b c d z = Field.crossRatio (z a) (z d) (z b) (z c) := by rfl

@[simp]
theorem oscillatorCrossRatio_apply {V : Type*} (a b c d : V) (z : V → ℂ) :
    oscillatorCrossRatio a b c d z =
      (z c - z a) * (z d - z b) / ((z c - z b) * (z d - z a)) :=
  Field.crossRatio_def (z a) (z d) (z b) (z c)

/-- Partition `P = {ℳ_1, ..., ℳ_m, 𝒞_1, ..., 𝒞_c, 𝒫}` of a finite oscillator vertex set `V`
into `m` non-empty monomial-motif parts, `c` cross-ratio-motif parts of size at least `4`, and a
possibly empty non-integrable part `𝒫`. -/
structure VertexMotifPartition (V : Type*) [Fintype V] (m c : ℕ) where
  /-- Monomial-eigenfunction parts `ℳ_1, ..., ℳ_m`. -/
  monomialPart : Fin m → Finset V
  /-- Conserved-cross-ratio parts `𝒞_1, ..., 𝒞_c`. -/
  crossRatioPart : Fin c → Finset V
  /-- Non-integrable vertex subset `𝒫`. -/
  nonIntegrablePart : Finset V
  /-- Pairwise disjointness among `ℳ_1, ..., ℳ_m`. -/
  disjoint_monomial : Pairwise fun τ₁ τ₂ ↦ Disjoint (monomialPart τ₁) (monomialPart τ₂)
  /-- Pairwise disjointness among `𝒞_1, ..., 𝒞_c`. -/
  disjoint_crossRatio : Pairwise fun γ₁ γ₂ ↦ Disjoint (crossRatioPart γ₁) (crossRatioPart γ₂)
  /-- Disjointness between every `ℳ_τ` and `𝒞_γ`. -/
  disjoint_monomial_crossRatio : ∀ τ γ, Disjoint (monomialPart τ) (crossRatioPart γ)
  /-- Disjointness between every `ℳ_τ` and `𝒫`. -/
  disjoint_monomial_nonIntegrable : ∀ τ, Disjoint (monomialPart τ) nonIntegrablePart
  /-- Disjointness between every `𝒞_γ` and `𝒫`. -/
  disjoint_crossRatio_nonIntegrable : ∀ γ, Disjoint (crossRatioPart γ) nonIntegrablePart
  /-- Every vertex in `V` belongs to `⋃_τ ℳ_τ ∪ ⋃_γ 𝒞_γ ∪ 𝒫`. -/
  mem_parts : ∀ v : V,
    (∃ τ, v ∈ monomialPart τ) ∨ (∃ γ, v ∈ crossRatioPart γ) ∨ v ∈ nonIntegrablePart
  /-- Each monomial part `ℳ_τ` has at least one vertex (`d_τ ≥ 1`). -/
  monomialPart_nonempty : ∀ τ : Fin m, (monomialPart τ).Nonempty
  /-- Each cross-ratio part `𝒞_γ` has at least four vertices (`n_γ ≥ 4`). -/
  four_le_crossRatioCard : ∀ γ : Fin c, 4 ≤ (crossRatioPart γ).card

/-- Union `ℳ = ℳ_1 ∪ ... ∪ ℳ_m` of all monomial-eigenfunction parts. -/
noncomputable def VertexMotifPartition.monomialUnion {V : Type*} [Fintype V] {m c : ℕ}
    (P : VertexMotifPartition V m c) : Finset V := by
  classical
  exact Finset.univ.biUnion P.monomialPart

/-- Union `𝒞 = 𝒞_1 ∪ ... 𝒞_c` of all cross-ratio parts. -/
noncomputable def VertexMotifPartition.crossRatioUnion {V : Type*} [Fintype V] {m c : ℕ}
    (P : VertexMotifPartition V m c) : Finset V := by
  classical
  exact Finset.univ.biUnion P.crossRatioPart

@[simp]
theorem VertexMotifPartition.mem_monomialUnion {V : Type*} [Fintype V] {m c : ℕ}
    (P : VertexMotifPartition V m c) (v : V) :
    v ∈ P.monomialUnion ↔ ∃ τ : Fin m, v ∈ P.monomialPart τ := by
  classical
  simp [VertexMotifPartition.monomialUnion]

@[simp]
theorem VertexMotifPartition.mem_crossRatioUnion {V : Type*} [Fintype V] {m c : ℕ}
    (P : VertexMotifPartition V m c) (v : V) :
    v ∈ P.crossRatioUnion ↔ ∃ γ : Fin c, v ∈ P.crossRatioPart γ := by
  classical
  simp [VertexMotifPartition.crossRatioUnion]

theorem VertexMotifPartition.monomialPart_unique {V : Type*} [Fintype V] {m c : ℕ}
    (P : VertexMotifPartition V m c) {τ₁ τ₂ : Fin m} {v : V}
    (h₁ : v ∈ P.monomialPart τ₁) (h₂ : v ∈ P.monomialPart τ₂) : τ₁ = τ₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (P.disjoint_monomial hne) h₁ h₂

theorem VertexMotifPartition.crossRatioPart_unique {V : Type*} [Fintype V] {m c : ℕ}
    (P : VertexMotifPartition V m c) {γ₁ γ₂ : Fin c} {v : V}
    (h₁ : v ∈ P.crossRatioPart γ₁) (h₂ : v ∈ P.crossRatioPart γ₂) : γ₁ = γ₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (P.disjoint_crossRatio hne) h₁ h₂

/-- Structural conditions 1.1–1.4 characterizing when a vertex subset `M ⊆ V` supports a
monomial Koopman eigenfunction `z^μ` with support `M`. -/
structure IsMonomialMotif {V : Type*} (G : KuramotoGraph V) (M : Finset V) : Prop where
  /-- Condition 1.1: `M` has no incoming edges from `V \ M` (`M` is a source). -/
  source_out : ∀ j ∈ M, ∀ k ∉ M, G.weight j k = 0
  /-- Condition 1.2: support symmetry of `W` within `M`. -/
  weight_symm_support : ∀ j ∈ M, ∀ k ∈ M, G.weight k j ≠ 0 → G.weight j k ≠ 0
  /-- Condition 1.3: Kolmogorov cycle-product condition for every finite sequence in `M`. -/
  cycle_balance : ∀ (n : ℕ) (seq : Fin (n + 1) → V),
    (∀ r : Fin (n + 1), seq r ∈ M) →
    (∏ r : Fin (n + 1), G.weight (seq r) (seq (r + 1))) =
      ∏ r : Fin (n + 1), G.weight (seq (r + 1)) (seq r)
  /-- Condition 1.4: skew-symmetry of phase lags on non-zero edges within `M`. -/
  phaseLag_skew : ∀ j ∈ M, ∀ k ∈ M, j ≠ k → G.weight j k ≠ 0 →
    G.phaseLag j k = -G.phaseLag k j

/-- Structural conditions 2.1–2.3 characterizing when the cross-ratio `c_{abcd}` of four distinct
vertices `a, b, c, d` is a constant of motion. -/
structure IsCrossRatioQuadruple {V : Type*} (A : Matrix V V ℂ) (ω : V → ℝ)
    (a b c d : V) : Prop where
  /-- Condition 2.1: uniform outgoing complex interactions within `{a, b, c, d}`. -/
  out_a : A b a = A c a ∧ A c a = A d a
  /-- Condition 2.1 for vertex `b`. -/
  out_b : A a b = A c b ∧ A c b = A d b
  /-- Condition 2.1 for vertex `c`. -/
  out_c : A a c = A b c ∧ A b c = A d c
  /-- Condition 2.1 for vertex `d`. -/
  out_d : A a d = A b d ∧ A b d = A c d
  /-- Condition 2.2: uniform incoming interactions from every external vertex `k ∉ {a, b, c, d}`. -/
  incoming_ext : ∀ k : V, k ≠ a → k ≠ b → k ≠ c → k ≠ d →
    A a k = A b k ∧ A b k = A c k ∧ A c k = A d k
  /-- Condition 2.3: equality of shifted natural frequencies across `{a, b, c, d}`. -/
  shifted_freq :
    ω a - 2 * (A b a).im = ω b - 2 * (A a b).im ∧
    ω b - 2 * (A a b).im = ω c - 2 * (A a c).im ∧
    ω c - 2 * (A a c).im = ω d - 2 * (A a d).im

/-- Motif-level conditions 2.1–2.3 on a subset `C ⊆ V` with profile `𝒜 : V → ℂ`. -/
structure IsCrossRatioMotif {V : Type*} (A : Matrix V V ℂ) (ω : V → ℝ)
    (C : Finset V) (𝒜 : V → ℂ) : Prop where
  /-- Condition 2.1: for distinct `j, k ∈ C`, `A_{jk} = 𝒜_k`. -/
  internal_coupling : ∀ j ∈ C, ∀ k ∈ C, j ≠ k → A j k = 𝒜 k
  /-- Condition 2.2: for `j ∈ C` and `k ∉ C`, `A_{jk} = 𝒜_k`. -/
  external_coupling : ∀ j ∈ C, ∀ k ∉ C, A j k = 𝒜 k
  /-- Condition 2.3: uniform shifted natural frequency `ω_j - 2 Im(𝒜_j)` across `C`. -/
  shifted_freq_eq : ∀ j ∈ C, ∀ k ∈ C, ω j - 2 * (𝒜 j).im = ω k - 2 * (𝒜 k).im

/-! ### Section III: Disk automorphisms and Watanabe-Strogatz maps -/

/-- Poincaré disk automorphism `f_{U, V}(z) = (U z + V) / (conj(V) z + conj(U))`
(`eq:automorphisme_disque_UV_tz`). -/
noncomputable def diskAut (U V z : ℂ) : ℂ :=
  (U * z + V) / (conj V * z + conj U)

theorem diskAut_def (U V : ℂ) :
    diskAut U V = fun z ↦ (U * z + V) / (conj V * z + conj U) := by rfl

@[simp]
theorem diskAut_apply (U V z : ℂ) :
    diskAut U V z = (U * z + V) / (conj V * z + conj U) := by rfl

/-- Complex Watanabe-Strogatz transformation `M_{Z, ζ}(w) = (ζ w + Z) / (1 + ζ conj(Z) w)`
(`eq:auto_ric`, `eq:auto_ricSI`). -/
noncomputable def wsMap (Z ζ w : ℂ) : ℂ :=
  (ζ * w + Z) / (1 + ζ * conj Z * w)

theorem wsMap_def (Z ζ : ℂ) :
    wsMap Z ζ = fun w ↦ (ζ * w + Z) / (1 + ζ * conj Z * w) := by rfl

@[simp]
theorem wsMap_apply (Z ζ w : ℂ) :
    wsMap Z ζ w = (ζ * w + Z) / (1 + ζ * conj Z * w) := by rfl

/-- Repaired inverse Watanabe-Strogatz map `w = conj(ζ) (z - Z) / (1 - conj(Z) z)` for `ζ ∈ 𝕋`
(repairing the `e^{+i φ_γ}` sign in `eq:wj`). -/
noncomputable def wsInvMap (Z ζ z : ℂ) : ℂ :=
  conj ζ * (z - Z) / (1 - conj Z * z)

theorem wsInvMap_def (Z ζ : ℂ) :
    wsInvMap Z ζ = fun z ↦ conj ζ * (z - Z) / (1 - conj Z * z) := by rfl

@[simp]
theorem wsInvMap_apply (Z ζ z : ℂ) :
    wsInvMap Z ζ z = conj ζ * (z - Z) / (1 - conj Z * z) := by rfl

end Papers.arxiv_2607_02617
