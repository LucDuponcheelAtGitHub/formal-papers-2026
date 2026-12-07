module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Betteti, Giacomo Baggio, Sandro
   Zampieri, "A Dynamical Theory of Sequential Retrieval in Input-Driven Hopfield Networks",
   arXiv:2603.03201 (v2), https://arxiv.org/abs/2603.03201v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.ODE.Basic
public import Papers.arxiv_2603_03201.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Matrix Identities, Quasi-Gradient Energy, and Tripartite Reduction

Formalization of the algebraic, energetic, and structural identities for the input-driven
plasticity (IDP) Hopfield network and its tripartite-to-two-timescale reduction from
*A Dynamical Theory of Sequential Retrieval in Input-Driven Hopfield Networks*
(`arXiv:2603.03201v2`).

## Main declarations

* `memoryMatrix_transpose_mul_self`, `synapticMatrix_eq_memoryMatrix_mul_diagonal`,
  `isSymm_synapticMatrix`, `synapticMatrix_const`, `cyclicShiftMatrix_mulVec_single`,
  `transitionMatrix_eq_memoryMatrix_mul_cyclicShift`, `transitionMatrix_eq_sum_split`, and
  `rademacher_expected_orthogonality`: matrix factorizations, symmetry, cyclic transition
  identities, and expected orthogonality over uniform bipolar memories.
* `hasGradientAt_convexPotentialEnergy`, `idpField_eq_neg_inv_gradient_convexPotential`,
  `hasGradientAt_idpEnergy`, `idpField_eq_neg_inv_gradient_idpEnergy`,
  `hasDerivWithinAt_idpEnergy_along_integralCurve`, and
  `antitoneOn_idpEnergy_along_integralCurve`: quasi-gradient structure and energy dissipation
  along integral curves of the IDP Hopfield vector field.
* `tripartiteMemoryRHS`, `tripartiteFeatureRHS`, `tripartiteSlowRHS`,
  `tripartite_reduction_feature`, and `tripartite_reduction_slow`: exact elimination of the
  infinitely fast memory layer `y = Mᵀ Ψ(x)` reducing the tripartite system to the coupled
  two-timescale reasoning system.

## Source correspondence

* Source file (`arXiv:2603.03201`):
  `A_dynamical_theory_of_sequential_retrieval_in_input-driven_Hopfield_networks.tex`
  (`\label{eq: hopf}`, `\label{eq: supfast}`–`\label{eq: slow}`, Remark 1).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_03201

open scoped InnerProductSpace Matrix

/-! ### 1. Matrix, Cyclic Shift, and Rademacher Orthogonality Identities -/

section MatrixIdentities

/-- Under Assumption `ass: W` (`IsOrthogonalBipolarMemories ξ`) with `0 < N`, the normalized
memory matrix `M = N^{-1/2} [ξ^1, ..., ξ^P]` has orthonormal columns: `Mᵀ * M = 1`. -/
theorem memoryMatrix_transpose_mul_self {N P : ℕ} (hN : 0 < N)
    {ξ : Fin P → EuclideanSpace ℝ (Fin N)} (hξ : IsOrthogonalBipolarMemories ξ) :
    (memoryMatrix ξ)ᵀ * memoryMatrix ξ = 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  ext μ ν
  simp only [Matrix.mul_apply, Matrix.transpose_apply, memoryMatrix_apply, Matrix.one_apply]
  have hsum :
      (∑ i : Fin N, (1 / Real.sqrt N * ξ μ i) * (1 / Real.sqrt N * ξ ν i)) =
        (1 / (N : ℝ)) * ⟪ξ μ, ξ ν⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    have hsq : (1 / Real.sqrt N) * (1 / Real.sqrt N) = 1 / (N : ℝ) := by
      rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hNpos.le]
    calc
      (1 / Real.sqrt N * ξ μ i) * (1 / Real.sqrt N * ξ ν i)
          = ((1 / Real.sqrt N) * (1 / Real.sqrt N)) * (ξ ν i * ξ μ i) := by ring
      _ = (1 / (N : ℝ)) * (ξ ν i * ξ μ i) := by rw [hsq]
  rw [hsum, hξ.inner_eq μ ν]
  split_ifs with h
  · simp [hNne]
  · simp

/-- Remark 1: For `0 < N`, the input-modulated synaptic matrix factors as
`W(α) = M * diagonal α * Mᵀ`. -/
theorem synapticMatrix_eq_memoryMatrix_mul_diagonal {N P : ℕ} (hN : 0 < N)
    (ξ : Fin P → EuclideanSpace ℝ (Fin N)) (α : Fin P → ℝ) :
    synapticMatrix ξ α =
      memoryMatrix ξ * Matrix.diagonal α * (memoryMatrix ξ)ᵀ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsq : (1 / Real.sqrt N) * (1 / Real.sqrt N) = 1 / (N : ℝ) := by
    rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hNpos.le]
  ext i j
  simp only [synapticMatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, memoryMatrix_apply, mul_ite, mul_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_eq_single μ]
  · simp only [↓reduceIte]
    calc
      (1 / (N : ℝ)) * (α μ * (ξ μ i * ξ μ j))
          = ((1 / Real.sqrt N) * (1 / Real.sqrt N)) * (α μ * (ξ μ i * ξ μ j)) := by rw [hsq]
      _ = 1 / Real.sqrt N * ξ μ i * α μ * (1 / Real.sqrt N * ξ μ j) := by ring
  · intro ν _ hν; exact ite_eq_right_iff.mpr (fun h ↦ absurd h hν)
  · intro hμ; exact absurd (Finset.mem_univ μ) hμ

/-- The input-modulated synaptic matrix `W(α)` is symmetric for every `α : Fin P → ℝ`. -/
theorem isSymm_synapticMatrix {N P : ℕ}
    (ξ : Fin P → EuclideanSpace ℝ (Fin N)) (α : Fin P → ℝ) :
    (synapticMatrix ξ α).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, synapticMatrix_apply]
  congr 1
  exact Finset.sum_congr rfl fun μ _ ↦ by ring

/-- Classical Hopfield recovery (Remark 1): setting `α μ = c` rescales the uniform synaptic
matrix `W(1)` by `c`. -/
theorem synapticMatrix_const {N P : ℕ}
    (ξ : Fin P → EuclideanSpace ℝ (Fin N)) (c : ℝ) :
    synapticMatrix ξ (fun _ ↦ c) = c • synapticMatrix ξ (fun _ ↦ 1) := by
  ext i j
  simp only [synapticMatrix_apply, Matrix.smul_apply, smul_eq_mul, one_mul]
  calc
    (1 / (N : ℝ)) * ∑ μ : Fin P, c * (ξ μ i * ξ μ j)
        = ∑ μ : Fin P, (1 / (N : ℝ)) * (c * (ξ μ i * ξ μ j)) := Finset.mul_sum ..
    _ = ∑ μ : Fin P, c * ((1 / (N : ℝ)) * (ξ μ i * ξ μ j)) :=
          Finset.sum_congr rfl fun μ _ ↦ by ring
    _ = c * ∑ μ : Fin P, (1 / (N : ℝ)) * (ξ μ i * ξ μ j) := (Finset.mul_sum ..).symm
    _ = c * ((1 / (N : ℝ)) * ∑ μ : Fin P, ξ μ i * ξ μ j) := by rw [← Finset.mul_sum]

/-- The cyclic shift matrix `A` advances canonical basis vectors modulo `P`:
`A *ᵥ e_ν = e_{ν + 1}`. -/
theorem cyclicShiftMatrix_mulVec_single (P : ℕ) [NeZero P] (ν : Fin P) :
    cyclicShiftMatrix P *ᵥ Pi.single ν (1 : ℝ) = Pi.single (ν + 1) 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, cyclicShiftMatrix_apply, Pi.single_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single ν]
  · simp
  · intro j _ hj; simp [hj]
  · intro hν; exact absurd (Finset.mem_univ ν) hν

/-- Kleinfeld transition matrix factorization `Q = M A Mᵀ` for `0 < N` and `[NeZero P]`. -/
theorem transitionMatrix_eq_memoryMatrix_mul_cyclicShift {N P : ℕ} [NeZero P] (hN : 0 < N)
    (ξ : Fin P → EuclideanSpace ℝ (Fin N)) :
    transitionMatrix ξ =
      memoryMatrix ξ * cyclicShiftMatrix P * (memoryMatrix ξ)ᵀ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsq : (1 / Real.sqrt N) * (1 / Real.sqrt N) = 1 / (N : ℝ) := by
    rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hNpos.le]
  ext i j
  simp only [transitionMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    memoryMatrix_apply, cyclicShiftMatrix_apply]
  rw [Finset.mul_sum]
  calc
    (∑ μ : Fin P, (1 / (N : ℝ)) * (ξ (μ + 1) i * ξ μ j))
        = ∑ μ : Fin P,
            (∑ ν : Fin P,
              (1 / Real.sqrt N * ξ ν i * (if ν = μ + 1 then 1 else 0)) *
                (1 / Real.sqrt N * ξ μ j)) := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [Finset.sum_eq_single (μ + 1)]
          · simp only [↓reduceIte, mul_one]
            calc
              (1 / (N : ℝ)) * (ξ (μ + 1) i * ξ μ j)
                  = ((1 / Real.sqrt N) * (1 / Real.sqrt N)) * (ξ (μ + 1) i * ξ μ j) := by
                      rw [hsq]
              _ = 1 / Real.sqrt N * ξ (μ + 1) i * (1 / Real.sqrt N * ξ μ j) := by ring
          · intro ν _ hν; simp [hν]
          · intro hμ; exact absurd (Finset.mem_univ (μ + 1)) hμ
    _ = ∑ μ : Fin P,
          (∑ ν : Fin P, 1 / Real.sqrt N * ξ ν i * (if ν = μ + 1 then 1 else 0)) *
            (1 / Real.sqrt N * ξ μ j) :=
          Finset.sum_congr rfl fun μ _ ↦ (Finset.sum_mul ..).symm

/-- Explicit index split for `Q` matching Eq. (8): for `2 ≤ P`, the cyclic transition matrix
splits into `∑_{k=0}^{P-2} ξ^{k+1} (ξ^k)ᵀ + ξ^0 (ξ^{P-1})ᵀ` scaled by `1 / N`. -/
theorem transitionMatrix_eq_sum_split {N P : ℕ} [NeZero P] (hP : 2 ≤ P)
    (ξ : Fin P → EuclideanSpace ℝ (Fin N)) :
    transitionMatrix ξ =
      (1 / (N : ℝ)) •
        ((∑ k : Fin (P - 1),
            Matrix.vecMulVec (ξ ⟨k.1 + 1, by omega⟩).ofLp (ξ ⟨k.1, by omega⟩).ofLp) +
          Matrix.vecMulVec (ξ ⟨0, by omega⟩).ofLp (ξ ⟨P - 1, by omega⟩).ofLp) := by
  have hPeq : P - 1 + 1 = P := Nat.sub_add_cancel (by omega)
  rw [transitionMatrix_def]
  congr 1
  have hre :
      (∑ μ : Fin P, Matrix.vecMulVec (ξ (μ + 1)).ofLp (ξ μ).ofLp) =
        ∑ m : Fin (P - 1 + 1),
          Matrix.vecMulVec (ξ ((finCongr hPeq m) + 1)).ofLp (ξ (finCongr hPeq m)).ofLp :=
    (Equiv.sum_comp (finCongr hPeq)
      (fun μ : Fin P ↦ Matrix.vecMulVec (ξ (μ + 1)).ofLp (ξ μ).ofLp)).symm
  rw [hre, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk0 : finCongr hPeq k.castSucc = ⟨k.1, by omega⟩ := by ext; simp
    have hk1 : (⟨k.1, by omega⟩ : Fin P) + 1 = ⟨k.1 + 1, by omega⟩ := by
      ext
      change (k.1 + 1 % P) % P = k.1 + 1
      have h1P : 1 % P = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1P]; exact Nat.mod_eq_of_lt (by omega)
    rw [hk0, hk1]
  · have hlast0 : finCongr hPeq (Fin.last (P - 1)) = ⟨P - 1, by omega⟩ := by ext; simp
    have hlast1 : (⟨P - 1, by omega⟩ : Fin P) + 1 = ⟨0, by omega⟩ := by
      ext
      change ((P - 1) + 1 % P) % P = 0
      have h1P : 1 % P = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1P, hPeq, Nat.mod_self]
    rw [hlast0, hlast1]

/-- Rademacher realization `b ↦ if b then 1 else -1` of independent symmetric bipolar memories
indexed by `Fin P → Fin N → Bool`. -/
def rademacherMemory {N P : ℕ} (b : Fin P → Fin N → Bool) (μ : Fin P) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ if b μ i then (1 : ℝ) else -1

theorem rademacherMemory_def {N P : ℕ} :
    rademacherMemory (N := N) (P := P) =
      fun b μ ↦ WithLp.toLp 2 fun i ↦ if b μ i then (1 : ℝ) else -1 := by rfl

@[simp]
theorem rademacherMemory_apply {N P : ℕ} (b : Fin P → Fin N → Bool) (μ : Fin P) (i : Fin N) :
    rademacherMemory b μ i = if b μ i then (1 : ℝ) else -1 := by rfl

private lemma sum_bool_rademacher_pair {N P : ℕ} {μ ν : Fin P} {i : Fin N} (hne : μ ≠ ν) :
    (∑ b : Fin P → Fin N → Bool, rademacherMemory b μ i * rademacherMemory b ν i) = 0 := by
  let flip : (Fin P → Fin N → Bool) → (Fin P → Fin N → Bool) :=
    fun b ρ j ↦ if ρ = μ ∧ j = i then !(b ρ j) else b ρ j
  have hflip_inv : Function.Involutive flip := by
    intro b; ext ρ j; dsimp [flip]; split_ifs <;> simp
  have hflip_term :
      ∀ b : Fin P → Fin N → Bool,
        rademacherMemory (flip b) μ i * rademacherMemory (flip b) ν i =
          -(rademacherMemory b μ i * rademacherMemory b ν i) := by
    intro b
    have h1 : rademacherMemory (flip b) μ i = -rademacherMemory b μ i := by
      simp only [rademacherMemory_apply, flip, true_and, ↓reduceIte]
      cases b μ i <;> norm_num
    have h2 : rademacherMemory (flip b) ν i = rademacherMemory b ν i := by
      simp only [rademacherMemory_apply, flip, hne.symm, false_and, ↓reduceIte]
    rw [h1, h2]; ring
  have hsum_eq :
      (∑ b : Fin P → Fin N → Bool,
          rademacherMemory (flip b) μ i * rademacherMemory (flip b) ν i) =
        ∑ b : Fin P → Fin N → Bool, rademacherMemory b μ i * rademacherMemory b ν i :=
    hflip_inv.bijective.sum_comp (fun b ↦ rademacherMemory b μ i * rademacherMemory b ν i)
  have hneg :
      (∑ b : Fin P → Fin N → Bool, rademacherMemory b μ i * rademacherMemory b ν i) =
        -(∑ b : Fin P → Fin N → Bool, rademacherMemory b μ i * rademacherMemory b ν i) := by
    calc
      (∑ b : Fin P → Fin N → Bool, rademacherMemory b μ i * rademacherMemory b ν i)
          = ∑ b : Fin P → Fin N → Bool,
              rademacherMemory (flip b) μ i * rademacherMemory (flip b) ν i := hsum_eq.symm
      _ = ∑ b : Fin P → Fin N → Bool, -(rademacherMemory b μ i * rademacherMemory b ν i) :=
            Finset.sum_congr rfl fun b _ ↦ hflip_term b
      _ = -(∑ b : Fin P → Fin N → Bool, rademacherMemory b μ i * rademacherMemory b ν i) :=
            Finset.sum_neg_distrib
              (f := fun b : Fin P → Fin N → Bool ↦
                rademacherMemory b μ i * rademacherMemory b ν i)
  linarith

/-- Expected orthogonality over uniform i.i.d. Rademacher memories `P(ξ^ν_i = ±1) = 1/2`:
the uniform average of `⟪ξ^μ, ξ^ν⟫` equals `N δ_{μ,ν}`. -/
theorem rademacher_expected_orthogonality (N P : ℕ) (μ ν : Fin P) :
    ((Fintype.card (Fin P → Fin N → Bool) : ℝ))⁻¹ *
        ∑ b : Fin P → Fin N → Bool,
          ⟪rademacherMemory b μ, rademacherMemory b ν⟫_ℝ =
      if μ = ν then (N : ℝ) else 0 := by
  have hcard_ne : (Fintype.card (Fin P → Fin N → Bool) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr Fintype.card_pos).ne'
  by_cases hμν : μ = ν
  · subst hμν
    simp only [↓reduceIte]
    have hinner :
        ∀ b : Fin P → Fin N → Bool,
          ⟪rademacherMemory b μ, rademacherMemory b μ⟫_ℝ = (N : ℝ) := by
      intro b
      rw [PiLp.inner_apply]
      have hterm :
          ∀ i : Fin N,
            inner ℝ (rademacherMemory b μ i) (rademacherMemory b μ i) = (1 : ℝ) := by
        intro i
        simp only [RCLike.inner_apply, conj_trivial, rademacherMemory_apply]
        cases b μ i <;> norm_num
      simp_rw [hterm]; simp
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hcard_ne, one_mul]
  · simp only [hμν, ↓reduceIte]
    have hswap :
        (∑ b : Fin P → Fin N → Bool, ⟪rademacherMemory b μ, rademacherMemory b ν⟫_ℝ) =
          ∑ i : Fin N,
            ∑ b : Fin P → Fin N → Bool,
              rademacherMemory b μ i * rademacherMemory b ν i := by
      simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    rw [hswap]
    have hzero :
        (∑ i : Fin N,
          ∑ b : Fin P → Fin N → Bool, rademacherMemory b μ i * rademacherMemory b ν i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ sum_bool_rademacher_pair hμν
    rw [hzero, mul_zero]

end MatrixIdentities

/-! ### 2. Quasi-Gradient Energy and Dissipation Along Integral Curves -/

section EnergyAndDissipation

private lemma inner_toEuclideanLin_symm {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm)
    (u v : EuclideanSpace ℝ (Fin N)) :
    ⟪u, W.toEuclideanLin v⟫_ℝ = ⟪W.toEuclideanLin u, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  calc
    ∑ i : Fin N, (∑ j : Fin N, W i j * v j) * u i
        = ∑ i : Fin N, ∑ j : Fin N, W i j * v j * u i :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul ..
    _ = ∑ j : Fin N, ∑ i : Fin N, W i j * v j * u i := Finset.sum_comm
    _ = ∑ j : Fin N, v j * ∑ i : Fin N, W j i * u i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hij : W i j = W j i := congr_fun (congr_fun hW j) i
          rw [hij]; ring

/-- Gradient of the general quasi-gradient energy
`E(x) = -(1/2) ⟪Ψ(x), W Ψ(x)⟫ + ⟪x, Ψ(x)⟫ - Φ(x)` when `W` is symmetric, `Ψ = ∇Φ`, and
`DΨ(x) = J` is symmetric. -/
theorem hasGradientAt_convexPotentialEnergy {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : W.IsSymm) {Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    {J : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (hΦ : HasGradientAt Φ (Ψ x) x) (hΨ : HasFDerivAt Ψ J x)
    (hJ : ∀ u v, ⟪J u, v⟫_ℝ = ⟪u, J v⟫_ℝ) :
    HasGradientAt (convexPotentialEnergy W Ψ Φ)
      (J (x - W.toEuclideanLin (Ψ x))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let WL : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    W.toEuclideanLin.toContinuousLinearMap
  have hWΨ : HasFDerivAt (fun y ↦ W.toEuclideanLin (Ψ y)) (WL.comp J) x :=
    WL.hasFDerivAt.comp x hΨ
  have hterm1 :
      HasFDerivAt (fun y ↦ -(1 / 2 : ℝ) * ⟪Ψ y, W.toEuclideanLin (Ψ y)⟫_ℝ)
        ((-(1 / 2 : ℝ)) •
          ((fderivInnerCLM ℝ (Ψ x, W.toEuclideanLin (Ψ x))).comp (J.prod (WL.comp J)))) x :=
    (hΨ.inner ℝ hWΨ).const_mul (-(1 / 2 : ℝ))
  have hterm2 :
      HasFDerivAt (fun y ↦ ⟪y, Ψ y⟫_ℝ)
        ((fderivInnerCLM ℝ (x, Ψ x)).comp ((ContinuousLinearMap.id ℝ _).prod J)) x :=
    (hasFDerivAt_id x).inner ℝ hΨ
  have htot := (hterm1.add hterm2).sub hΦ.hasFDerivAt
  have heq_fn :
      ((fun y ↦ -(1 / 2 : ℝ) * ⟪Ψ y, W.toEuclideanLin (Ψ y)⟫_ℝ) +
        fun y ↦ ⟪y, Ψ y⟫_ℝ) - Φ = convexPotentialEnergy W Ψ Φ := by
    ext y; simp only [Pi.sub_apply, Pi.add_apply, convexPotentialEnergy_apply]
  rw [heq_fn] at htot
  convert htot using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_eq_mul, WL,
    LinearMap.coe_toContinuousLinearMap']
  have hw1 : ⟪J v, W.toEuclideanLin (Ψ x)⟫_ℝ = ⟪Ψ x, W.toEuclideanLin (J v)⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_symm hW]
  have hw2 : ⟪W.toEuclideanLin (Ψ x), J v⟫_ℝ = ⟪Ψ x, W.toEuclideanLin (J v)⟫_ℝ :=
    (inner_toEuclideanLin_symm hW (Ψ x) (J v)).symm
  have hj1 : ⟪J (x - W.toEuclideanLin (Ψ x)), v⟫_ℝ =
      ⟪x, J v⟫_ℝ - ⟪W.toEuclideanLin (Ψ x), J v⟫_ℝ := by
    rw [hJ, inner_sub_left]
  rw [hj1, hw1, hw2, real_inner_comm v (Ψ x)]
  ring

/-- Quasi-gradient representation (Eq. (2)): when `J = DΨ(x)` is invertible,
`f(x) = -x + W Ψ(x) = -J⁻¹ ∇E(x)`. -/
theorem idpField_eq_neg_inv_gradient_convexPotential {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm)
    {Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (hΦ : HasGradientAt Φ (Ψ x) x) (hΨ : HasFDerivAt Ψ e.toContinuousLinearMap x)
    (he : ∀ u v, ⟪e u, v⟫_ℝ = ⟪u, e v⟫_ℝ) :
    idpField W Ψ x = -e.symm (gradient (convexPotentialEnergy W Ψ Φ) x) := by
  have hgrad := hasGradientAt_convexPotentialEnergy hW hΦ hΨ he
  rw [hgrad.gradient]
  change idpField W Ψ x = -e.symm (e (x - W.toEuclideanLin (Ψ x)))
  rw [e.symm_apply_apply, neg_sub, idpField_apply, sub_eq_neg_add]

private def diagScaleCLM {N : ℕ} (d : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm :
    (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N)).comp
    (ContinuousLinearMap.pi fun i ↦ d i • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) i)

private lemma diagScaleCLM_apply {N : ℕ} (d : Fin N → ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    diagScaleCLM d v i = d i * v i := by
  simp [diagScaleCLM, PiLp.continuousLinearEquiv_symm_apply]

private lemma diagScaleCLM_symm {N : ℕ} (d : Fin N → ℝ)
    (u v : EuclideanSpace ℝ (Fin N)) :
    ⟪diagScaleCLM d u, v⟫_ℝ = ⟪u, diagScaleCLM d v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, diagScaleCLM_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma hasFDerivAt_diagApply {N : ℕ} {ψ : ℝ → ℝ} {ψ' : Fin N → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hψ : ∀ i, HasDerivAt ψ (ψ' i) (x i)) :
    HasFDerivAt (diagApply ψ) (diagScaleCLM ψ') x := by
  rw [diagApply_def]
  let projCLM : Fin N → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    fun i ↦ ψ' i • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) i
  have hcoord :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ fun i : Fin N ↦ ψ (y i))
        (ContinuousLinearMap.pi projCLM) x := by
    rw [hasFDerivAt_pi]
    intro i
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ y i)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) i) x :=
      PiLp.hasFDerivAt_apply 2 x i
    have hi := HasFDerivAt.comp (𝕜 := ℝ) x (hψ i).hasFDerivAt hproj
    refine hi.congr_fderiv ?_
    ext v
    simp [projCLM, ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
  exact (PiLp.hasFDerivAt_toLp 2 (fun i : Fin N ↦ ψ (x i))).comp x hcoord

private lemma hasGradientAt_sum_integral {N : ℕ} {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, ∫ s in (0 : ℝ)..y i, ψ s)
      (diagApply ψ x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let termCLM : Fin N → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    fun i ↦ ψ (x i) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) i
  have hterm :
      ∀ i : Fin N,
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ∫ s in (0 : ℝ)..y i, ψ s)
          (termCLM i) x := by
    intro i
    have hftc : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, ψ s) (ψ (x i)) (x i) :=
      intervalIntegral.integral_hasDerivAt_right
        (hψ.intervalIntegrable 0 (x i))
        (hψ.stronglyMeasurableAtFilter _ _)
        hψ.continuousAt
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ y i)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) i) x :=
      PiLp.hasFDerivAt_apply 2 x i
    have hcomp := HasFDerivAt.comp (𝕜 := ℝ) x hftc.hasFDerivAt hproj
    refine hcomp.congr_fderiv ?_
    ext v
    simp [termCLM, ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
  have hsum :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, ∫ s in (0 : ℝ)..y i, ψ s)
        (∑ i ∈ Finset.univ, termCLM i) x := by
    convert HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i using 1
    ext y; simp
  refine hsum.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, diagApply_apply, sum_apply, smul_apply, smul_eq_mul, termCLM, PiLp.proj_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Gradient of the diagonal IDP Hopfield energy `eq: ener` at `x`. -/
theorem hasGradientAt_idpEnergy {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) {ψ' : Fin N → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hψ' : ∀ i, HasDerivAt ψ (ψ' i) (x i)) :
    HasGradientAt (idpEnergy W ψ)
      (WithLp.toLp 2 fun i ↦ ψ' i * (x i - (W.toEuclideanLin (diagApply ψ x)) i)) x := by
  have h := hasGradientAt_convexPotentialEnergy hW (hasGradientAt_sum_integral hψ x)
    (hasFDerivAt_diagApply hψ') (diagScaleCLM_symm ψ')
  have heq : convexPotentialEnergy W (diagApply ψ)
      (fun y ↦ ∑ i : Fin N, ∫ s in (0 : ℝ)..y i, ψ s) = idpEnergy W ψ := by
    ext y; simp only [convexPotentialEnergy_apply, idpEnergy_apply]
  rw [heq] at h
  have hgrad_eq :
      (diagScaleCLM ψ') (x - W.toEuclideanLin (diagApply ψ x)) =
        WithLp.toLp 2 fun i ↦ ψ' i * (x i - (W.toEuclideanLin (diagApply ψ x)) i) := by
    ext i
    simp [diagScaleCLM_apply, mul_sub]
  rwa [hgrad_eq] at h

/-- Componentwise quasi-gradient relation for the diagonal IDP energy `eq: ener`
whenever `ψ'(x_i) ≠ 0`. -/
theorem idpField_eq_neg_inv_gradient_idpEnergy {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : W.IsSymm) {ψ : ℝ → ℝ} (hψ : Continuous ψ) {ψ' : Fin N → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hψ' : ∀ i, HasDerivAt ψ (ψ' i) (x i))
    (hnonzero : ∀ i, ψ' i ≠ 0) (i : Fin N) :
    (idpField W (diagApply ψ) x) i = -(ψ' i)⁻¹ * (gradient (idpEnergy W ψ) x) i := by
  rw [(hasGradientAt_idpEnergy hW hψ hψ').gradient]
  simp only [idpField_apply, PiLp.add_apply, PiLp.neg_apply]
  have hne := hnonzero i
  field_simp [hne]; ring

/-- Time derivative of `E(γ(t))` along an integral curve `γ` of `f(x) = -x + W Ψ(x)` on `s`:
`d/dt E(γ(t)) = -∑_i ψ'(γ_i(t)) f_i(γ(t))^2`. -/
theorem hasDerivWithinAt_idpEnergy_along_integralCurve {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm) {ψ ψ' : ℝ → ℝ}
    (hψ : Continuous ψ) (hψ' : ∀ u, HasDerivAt ψ (ψ' u) u)
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {s : Set ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ y ↦ idpField W (diagApply ψ) y) s)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ idpEnergy W ψ (γ τ))
      (-∑ i : Fin N, ψ' (γ t i) * (idpField W (diagApply ψ) (γ t) i) ^ 2) s t := by
  have hgrad := hasGradientAt_idpEnergy hW hψ (fun i ↦ hψ' (γ t i))
  have hcomp := hgrad.hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
  refine hcomp.congr_deriv ?_
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, idpField_apply, PiLp.add_apply, PiLp.neg_apply]
  rw [← Finset.sum_neg_distrib
    (f := fun i : Fin N ↦
      ψ' (γ t i) * (-(γ t i) + (W.toEuclideanLin (diagApply ψ (γ t))) i) ^ 2)]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Monotone energy dissipation: when `W` is symmetric and `ψ' ≥ 0`, the energy `E(γ(t))` is
nonincreasing (`AntitoneOn`) along any integral curve `γ` on a convex set `s`. -/
theorem antitoneOn_idpEnergy_along_integralCurve {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm) {ψ ψ' : ℝ → ℝ}
    (hψ : Continuous ψ) (hψ' : ∀ u, HasDerivAt ψ (ψ' u) u)
    (hψ'_nonneg : ∀ u, 0 ≤ ψ' u)
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {s : Set ℝ} (hs : Convex ℝ s)
    (hγ : IsIntegralCurveOn γ (fun _ y ↦ idpField W (diagApply ψ) y) s) :
    AntitoneOn (fun t ↦ idpEnergy W ψ (γ t)) s := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos hs
    (fun t ht ↦
      (hasDerivWithinAt_idpEnergy_along_integralCurve hW hψ hψ' hγ ht).continuousWithinAt)
    (fun t ht ↦ (hasDerivWithinAt_idpEnergy_along_integralCurve hW hψ hψ' hγ
      (interior_subset ht)).mono interior_subset)
    (f' := fun t ↦ -∑ i : Fin N, ψ' (γ t i) * (idpField W (diagApply ψ) (γ t) i) ^ 2) ?_
  intro t _
  rw [neg_nonpos]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hψ'_nonneg (γ t i)) (sq_nonneg _)

end EnergyAndDissipation

/-! ### 3. Tripartite-to-Two-Timescale Reduction (`eq: supfast`–`eq: slow` to `eq: ttreas`) -/

section TripartiteReduction

/-- Right-hand side of the fast memory layer `eq: supfast`: `-y + M_y Ψ_y(x)`. -/
def tripartiteMemoryRHS {N P : ℕ} (My : Matrix (Fin P) (Fin N) ℝ)
    (Ψy : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin P)) :
    EuclideanSpace ℝ (Fin P) :=
  -y + My.toEuclideanLin (Ψy x)

theorem tripartiteMemoryRHS_def {N P : ℕ} (My : Matrix (Fin P) (Fin N) ℝ)
    (Ψy : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    tripartiteMemoryRHS My Ψy = fun x y ↦ -y + My.toEuclideanLin (Ψy x) := by rfl

@[simp]
theorem tripartiteMemoryRHS_apply {N P : ℕ} (My : Matrix (Fin P) (Fin N) ℝ)
    (Ψy : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin P)) :
    tripartiteMemoryRHS My Ψy x y = -y + My.toEuclideanLin (Ψy x) := by rfl

/-- Right-hand side of the feature layer `eq: fast`: `-x + M_x (z ⊙ Ψ_x(z ⊙ y))`. -/
def tripartiteFeatureRHS {N P : ℕ} (Mx : Matrix (Fin N) (Fin P) ℝ)
    (Ψx : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P))
    (x : EuclideanSpace ℝ (Fin N)) (y z : EuclideanSpace ℝ (Fin P)) :
    EuclideanSpace ℝ (Fin N) :=
  -x + Mx.toEuclideanLin
    (WithLp.toLp 2 fun μ ↦ z μ * Ψx (WithLp.toLp 2 fun ν ↦ z ν * y ν) μ)

theorem tripartiteFeatureRHS_def {N P : ℕ} (Mx : Matrix (Fin N) (Fin P) ℝ)
    (Ψx : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)) :
    tripartiteFeatureRHS Mx Ψx = fun x y z ↦
      -x + Mx.toEuclideanLin
        (WithLp.toLp 2 fun μ ↦ z μ * Ψx (WithLp.toLp 2 fun ν ↦ z ν * y ν) μ) := by rfl

@[simp]
theorem tripartiteFeatureRHS_apply {N P : ℕ} (Mx : Matrix (Fin N) (Fin P) ℝ)
    (Ψx : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P))
    (x : EuclideanSpace ℝ (Fin N)) (y z : EuclideanSpace ℝ (Fin P)) :
    tripartiteFeatureRHS Mx Ψx x y z =
      -x + Mx.toEuclideanLin
        (WithLp.toLp 2 fun μ ↦ z μ * Ψx (WithLp.toLp 2 fun ν ↦ z ν * y ν) μ) := by rfl

/-- Right-hand side of the slow reasoning layer `eq: slow`: `-z + M_z Ψ_z(u)`. -/
def tripartiteSlowRHS {N P : ℕ} (Mz : Matrix (Fin P) (Fin N) ℝ)
    (Ψz : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N)) (z : EuclideanSpace ℝ (Fin P)) :
    EuclideanSpace ℝ (Fin P) :=
  -z + Mz.toEuclideanLin (Ψz u)

theorem tripartiteSlowRHS_def {N P : ℕ} (Mz : Matrix (Fin P) (Fin N) ℝ)
    (Ψz : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    tripartiteSlowRHS Mz Ψz = fun u z ↦ -z + Mz.toEuclideanLin (Ψz u) := by rfl

@[simp]
theorem tripartiteSlowRHS_apply {N P : ℕ} (Mz : Matrix (Fin P) (Fin N) ℝ)
    (Ψz : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N)) (z : EuclideanSpace ℝ (Fin P)) :
    tripartiteSlowRHS Mz Ψz u z = -z + Mz.toEuclideanLin (Ψz u) := by rfl

/-- Fast-memory manifold reduction for the feature layer (`eq: fast` to `eq: ttreas`):
substituting `y = Mᵀ Ψ(x)`, `M_x = M`, `Ψ_x = id`, and `α_μ = z_μ^2` yields
`-x + (M * diagonal α * Mᵀ) Ψ(x)`. -/
theorem tripartite_reduction_feature {N P : ℕ}
    (M : Matrix (Fin N) (Fin P) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (z : EuclideanSpace ℝ (Fin P)) :
    tripartiteFeatureRHS M id x (Mᵀ.toEuclideanLin (Ψ x)) z =
      -x + (M * Matrix.diagonal (fun μ ↦ z μ ^ 2) * Mᵀ).toEuclideanLin (Ψ x) := by
  ext i
  simp only [tripartiteFeatureRHS_apply, id_eq, PiLp.add_apply, PiLp.neg_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero]
  refine congr_arg (fun s : ℝ ↦ -x i + s) ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Fast-memory reduction for the slow reasoning layer (`eq: slow` to `eq: ttreas`):
setting `M_z = (κ / √N) • A * Mᵀ`, `Ψ_z = Ψ`, and feedback `u = x` yields
`-z + ((κ / √N) • A * Mᵀ) Ψ(x)`. -/
theorem tripartite_reduction_slow {N P : ℕ} [NeZero P] (κ : ℝ)
    (M : Matrix (Fin N) (Fin P) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (z : EuclideanSpace ℝ (Fin P)) :
    tripartiteSlowRHS ((κ / Real.sqrt N) • cyclicShiftMatrix P * Mᵀ) Ψ x z =
      -z + ((κ / Real.sqrt N) • cyclicShiftMatrix P * Mᵀ).toEuclideanLin (Ψ x) := by
  simp only [tripartiteSlowRHS_apply]

end TripartiteReduction

end Papers.arxiv_2603_03201
