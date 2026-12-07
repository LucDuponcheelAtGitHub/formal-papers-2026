module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Penafiel, Kádmo Laxa,
   "Metastability and phase transition in a social network model with multiple opinions",
   arXiv:2607.19651v1, https://arxiv.org/abs/2607.19651v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Multi-Opinion Social Network Model

This module formalizes the social pressure operators, unbiased and communication-biased state
spaces, ladder sets, consensus sets, extended consensus sets, auxiliary induction sets
`\mathcal{S}^o`, and macroscopic observables (public opinion and actor trust) from Penafiel and
Laxa (`arXiv:2607.19651`).

For the communication-biased state space Eq. (6), we include both the literal
definition `literalBiasedStateSpace` (used to demonstrate its non-invariance under
`biasOp` in `PhaseTransition.lean`) and the sharp invariant repair `biasedStateSpace`
requiring pairwise distinct expression-count totals `n_a` (with a zero-row actor).
-/

public section

namespace Papers.arxiv_2607_19651

open Finset

/-! ### Operators, norms, and macroscopic observables -/

/-- Auxiliary communication-bias drop parameter `gamma = 1 / (M - 1) - alpha`. -/
noncomputable def gammaParam (M : ℕ) (α : ℝ) : ℝ :=
  1 / ((M : ℝ) - 1) - α

theorem gammaParam_def (M : ℕ) (α : ℝ) :
    gammaParam M α = 1 / ((M : ℝ) - 1) - α := by
  unfold gammaParam; rfl

@[simp, grind =]
theorem gammaParam_zero (M : ℕ) : gammaParam M 0 = 1 / ((M : ℝ) - 1) := by
  simp [gammaParam]

/-- Social pressure update operator `pi^{a,o}(u)` without communication bias
(Eq. (1)). -/
noncomputable def piOp {N M : ℕ} (a : Fin N) (o : Fin M) (u : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin N) (Fin M) ℝ :=
  fun b p ↦
    if b = a then 0
    else if p = o then u b p + 1
    else u b p - 1 / ((M : ℝ) - 1)

theorem piOp_def {N M : ℕ} (a : Fin N) (o : Fin M) :
    piOp (N := N) (M := M) a o = fun u b p ↦
      if b = a then 0 else if p = o then u b p + 1 else u b p - 1 / ((M : ℝ) - 1) := by
  unfold piOp; rfl

@[simp, grind =]
theorem piOp_apply {N M : ℕ} (a : Fin N) (o : Fin M) (u : Matrix (Fin N) (Fin M) ℝ)
    (b : Fin N) (p : Fin M) :
    piOp a o u b p =
      if b = a then 0 else if p = o then u b p + 1 else u b p - 1 / ((M : ℝ) - 1) := by
  unfold piOp; rfl

/-- Social pressure update operator `pi_alpha^{a,o}(u)` with communication bias `alpha`
(Eq. (5)). -/
noncomputable def biasOp {N M : ℕ} (α : ℝ) (a : Fin N) (o : Fin M)
    (u : Matrix (Fin N) (Fin M) ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  fun b p ↦
    if b = a then 0
    else if p = o then u b p + 1
    else u b p - 1 / ((M : ℝ) - 1) + α

theorem biasOp_def {N M : ℕ} (α : ℝ) (a : Fin N) (o : Fin M) :
    biasOp (N := N) (M := M) α a o = fun u b p ↦
      if b = a then 0 else if p = o then u b p + 1 else u b p - 1 / ((M : ℝ) - 1) + α := by
  unfold biasOp; rfl

@[simp, grind =]
theorem biasOp_apply {N M : ℕ} (α : ℝ) (a : Fin N) (o : Fin M) (u : Matrix (Fin N) (Fin M) ℝ)
    (b : Fin N) (p : Fin M) :
    biasOp α a o u b p =
      if b = a then 0 else if p = o then u b p + 1 else u b p - 1 / ((M : ℝ) - 1) + α := by
  unfold biasOp; rfl

@[simp, grind =]
theorem biasOp_zero {N M : ℕ} (a : Fin N) (o : Fin M) (u : Matrix (Fin N) (Fin M) ℝ) :
    biasOp 0 a o u = piOp a o u := by
  ext b p
  simp only [biasOp_apply, piOp_apply]
  split_ifs <;> ring

theorem biasOp_eq_gamma {N M : ℕ} (α : ℝ) (a : Fin N) (o : Fin M) (u : Matrix (Fin N) (Fin M) ℝ)
    (b : Fin N) (p : Fin M) (hb : b ≠ a) (hp : p ≠ o) :
    biasOp α a o u b p = u b p - gammaParam M α := by
  simp only [biasOp_apply, gammaParam, ite_eq_right_iff.mpr fun h ↦ absurd h hb,
    ite_eq_right_iff.mpr fun h ↦ absurd h hp]
  ring

/-- Row sup-norm `‖u(a, ·)‖_∞` of actor `a`. -/
noncomputable def rowNorm {N M : ℕ} [NeZero M] (u : Matrix (Fin N) (Fin M) ℝ) (a : Fin N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun o : Fin M ↦ |u a o|)

theorem rowNorm_def {N M : ℕ} [NeZero M] (u : Matrix (Fin N) (Fin M) ℝ) (a : Fin N) :
    rowNorm u a = Finset.univ.sup' Finset.univ_nonempty (fun o : Fin M ↦ |u a o|) := by
  unfold rowNorm; rfl

theorem rowNorm_nonneg {N M : ℕ} [NeZero M] (u : Matrix (Fin N) (Fin M) ℝ) (a : Fin N) :
    0 ≤ rowNorm u a := by
  unfold rowNorm
  exact le_trans (abs_nonneg (u a 0)) (Finset.le_sup' (fun o : Fin M ↦ |u a o|) (mem_univ 0))

theorem abs_le_rowNorm {N M : ℕ} [NeZero M] (u : Matrix (Fin N) (Fin M) ℝ) (a : Fin N)
    (o : Fin M) : |u a o| ≤ rowNorm u a := by
  unfold rowNorm
  exact Finset.le_sup' (fun p : Fin M ↦ |u a p|) (mem_univ o)

theorem rowNorm_lt_iff {N M : ℕ} [NeZero M] {u : Matrix (Fin N) (Fin M) ℝ} {a : Fin N} {r : ℝ} :
    rowNorm u a < r ↔ ∀ o : Fin M, |u a o| < r := by
  unfold rowNorm
  simp [Finset.sup'_lt_iff]

theorem rowNorm_le_iff {N M : ℕ} [NeZero M] {u : Matrix (Fin N) (Fin M) ℝ} {a : Fin N} {r : ℝ} :
    rowNorm u a ≤ r ↔ ∀ o : Fin M, |u a o| ≤ r := by
  unfold rowNorm
  simp [Finset.sup'_le_iff]

@[simp, grind =]
theorem rowNorm_eq_zero_iff {N M : ℕ} [NeZero M] (u : Matrix (Fin N) (Fin M) ℝ) (a : Fin N) :
    rowNorm u a = 0 ↔ ∀ o : Fin M, u a o = 0 := by
  refine ⟨fun h o ↦ abs_nonpos_iff.mp ((abs_le_rowNorm u a o).trans_eq h), fun h ↦ ?_⟩
  exact le_antisymm (rowNorm_le_iff.mpr fun o ↦ by simp [h o]) (rowNorm_nonneg u a)

/-- Minimum row sup-norm `min_a ‖u(a, ·)‖_∞` across all actors. -/
noncomputable def minRowNorm {N M : ℕ} [NeZero N] [NeZero M] (u : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (rowNorm u)

theorem minRowNorm_def {N M : ℕ} [NeZero N] [NeZero M] (u : Matrix (Fin N) (Fin M) ℝ) :
    minRowNorm u = Finset.univ.inf' Finset.univ_nonempty (rowNorm u) := by
  unfold minRowNorm; rfl

@[simp, grind =]
theorem minRowNorm_eq_zero_iff {N M : ℕ} [NeZero N] [NeZero M] (u : Matrix (Fin N) (Fin M) ℝ) :
    minRowNorm u = 0 ↔ ∃ a : Fin N, ∀ o : Fin M, u a o = 0 := by
  unfold minRowNorm
  have hnonneg : ∀ a ∈ (Finset.univ : Finset (Fin N)), 0 ≤ rowNorm u a :=
    fun a _ ↦ rowNorm_nonneg u a
  refine ⟨fun h ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (rowNorm u)
    exact ⟨a, (rowNorm_eq_zero_iff u a).mp (ha.symm.trans h)⟩
  · exact le_antisymm
      ((Finset.inf'_le (rowNorm u) (mem_univ a)).trans ((rowNorm_eq_zero_iff u a).mpr ha).le)
      (Finset.le_inf' Finset.univ_nonempty (rowNorm u) hnonneg)

/-- Maximum entry `max_{(a,o)} u(a,o)` across the social pressure matrix. -/
noncomputable def maxEntry {N M : ℕ} [NeZero N] [NeZero M] (u : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : Fin N × Fin M ↦ u p.1 p.2)

theorem maxEntry_def {N M : ℕ} [NeZero N] [NeZero M] (u : Matrix (Fin N) (Fin M) ℝ) :
    maxEntry u = Finset.univ.sup' Finset.univ_nonempty (fun p : Fin N × Fin M ↦ u p.1 p.2) := by
  unfold maxEntry; rfl

theorem le_maxEntry {N M : ℕ} [NeZero N] [NeZero M] (u : Matrix (Fin N) (Fin M) ℝ)
    (a : Fin N) (o : Fin M) : u a o ≤ maxEntry u := by
  unfold maxEntry
  exact Finset.le_sup' (fun p : Fin N × Fin M ↦ u p.1 p.2) (mem_univ (a, o))

theorem exists_eq_maxEntry {N M : ℕ} [NeZero N] [NeZero M] (u : Matrix (Fin N) (Fin M) ℝ) :
    ∃ (a : Fin N) (o : Fin M), u a o = maxEntry u := by
  unfold maxEntry
  obtain ⟨⟨a, o⟩, _, h⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun p : Fin N × Fin M ↦ u p.1 p.2)
  exact ⟨a, o, h.symm⟩

theorem maxEntry_lt_iff {N M : ℕ} [NeZero N] [NeZero M] {u : Matrix (Fin N) (Fin M) ℝ} {r : ℝ} :
    maxEntry u < r ↔ ∀ a o, u a o < r := by
  unfold maxEntry
  simp [Finset.sup'_lt_iff]

theorem maxEntry_le_iff {N M : ℕ} [NeZero N] [NeZero M] {u : Matrix (Fin N) (Fin M) ℝ} {r : ℝ} :
    maxEntry u ≤ r ↔ ∀ a o, u a o ≤ r := by
  unfold maxEntry
  simp [Finset.sup'_le_iff]

theorem maxEntry_nonneg {N M : ℕ} [NeZero N] [NeZero M] {u : Matrix (Fin N) (Fin M) ℝ}
    (hmin : minRowNorm u = 0) : 0 ≤ maxEntry u := by
  obtain ⟨a₀, ha₀⟩ := (minRowNorm_eq_zero_iff u).mp hmin
  simpa [ha₀ 0] using le_maxEntry u a₀ 0

/-- Public opinion `P_o(u) = ∑_{a ∈ A} u(a, o)` toward opinion `o`. -/
def publicOpinion {N M : ℕ} (o : Fin M) (u : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  ∑ a : Fin N, u a o

theorem publicOpinion_def {N M : ℕ} (o : Fin M) :
    publicOpinion (N := N) (M := M) o = fun u ↦ ∑ a : Fin N, u a o := by
  unfold publicOpinion; rfl

@[simp, grind =]
theorem publicOpinion_apply {N M : ℕ} (o : Fin M) (u : Matrix (Fin N) (Fin M) ℝ) :
    publicOpinion o u = ∑ a : Fin N, u a o := by
  unfold publicOpinion; rfl

/-- Trust `T_a(u) = ∑_{o ∈ O} u(a, o)` of actor `a`. -/
def actorTrust {N M : ℕ} (a : Fin N) (u : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  ∑ o : Fin M, u a o

theorem actorTrust_def {N M : ℕ} (a : Fin N) :
    actorTrust (N := N) (M := M) a = fun u ↦ ∑ o : Fin M, u a o := by
  unfold actorTrust; rfl

@[simp, grind =]
theorem actorTrust_apply {N M : ℕ} (a : Fin N) (u : Matrix (Fin N) (Fin M) ℝ) :
    actorTrust a u = ∑ o : Fin M, u a o := by
  unfold actorTrust; rfl

/-! ### Unbiased and biased state spaces -/

/-- Unbiased state space `\mathcal{S}` (Eq. (2)): entries in `ℤ + (1/(M-1))ℤ`,
at least one zero row (`min_a ‖u(a,·)‖_∞ = 0`), and row sums equal to zero (`T_a(u) = 0`). -/
def unbiasedStateSpace (N M : ℕ) [NeZero N] [NeZero M] : Set (Matrix (Fin N) (Fin M) ℝ) :=
  {u | (∀ a o, ∃ z₁ z₂ : ℤ, u a o = (z₁ : ℝ) + (1 / ((M : ℝ) - 1)) * (z₂ : ℝ)) ∧
    minRowNorm u = 0 ∧ (∀ a : Fin N, ∑ o : Fin M, u a o = 0)}

theorem unbiasedStateSpace_def (N M : ℕ) [NeZero N] [NeZero M] :
    unbiasedStateSpace N M =
      {u | (∀ a o, ∃ z₁ z₂ : ℤ, u a o = (z₁ : ℝ) + (1 / ((M : ℝ) - 1)) * (z₂ : ℝ)) ∧
        minRowNorm u = 0 ∧ (∀ a : Fin N, ∑ o : Fin M, u a o = 0)} := by
  unfold unbiasedStateSpace; rfl

@[simp, grind =]
theorem mem_unbiasedStateSpace_iff {N M : ℕ} [NeZero N] [NeZero M]
    {u : Matrix (Fin N) (Fin M) ℝ} :
    u ∈ unbiasedStateSpace N M ↔
      (∀ a o, ∃ z₁ z₂ : ℤ, u a o = (z₁ : ℝ) + (1 / ((M : ℝ) - 1)) * (z₂ : ℝ)) ∧
        minRowNorm u = 0 ∧ (∀ a : Fin N, ∑ o : Fin M, u a o = 0) := by
  unfold unbiasedStateSpace; rfl

theorem zero_mem_unbiasedStateSpace (N M : ℕ) [NeZero N] [NeZero M] :
    (0 : Matrix (Fin N) (Fin M) ℝ) ∈ unbiasedStateSpace N M := by
  refine mem_unbiasedStateSpace_iff.mpr ⟨fun _ _ ↦ ⟨0, 0, by simp⟩, ?_, fun _ ↦ by simp⟩
  exact (minRowNorm_eq_zero_iff 0).mpr ⟨0, fun _ ↦ rfl⟩

theorem unbiasedStateSpace_entry_eq_div {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {u : Matrix (Fin N) (Fin M) ℝ} (hu : u ∈ unbiasedStateSpace N M) (a : Fin N) (o : Fin M) :
    ∃ z : ℤ, u a o = (z : ℝ) / ((M : ℝ) - 1) := by
  obtain ⟨z₁, z₂, hz⟩ := (mem_unbiasedStateSpace_iff.mp hu).1 a o
  have hMne : (M : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  refine ⟨z₁ * ((M : ℤ) - 1) + z₂, ?_⟩
  rw [hz]
  push_cast
  field_simp [hMne]

theorem piOp_mem_unbiasedStateSpace {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {u : Matrix (Fin N) (Fin M) ℝ} (hu : u ∈ unbiasedStateSpace N M) (a : Fin N) (o : Fin M) :
    piOp a o u ∈ unbiasedStateSpace N M := by
  rcases mem_unbiasedStateSpace_iff.mp hu with ⟨hlattice, _, hsum⟩
  have hMne : (M : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  refine mem_unbiasedStateSpace_iff.mpr ⟨fun b p ↦ ?_, ?_, fun b ↦ ?_⟩
  · simp only [piOp_apply]
    split_ifs with hba hpo
    · exact ⟨0, 0, by simp⟩
    · obtain ⟨z₁, z₂, hz⟩ := hlattice b p
      exact ⟨z₁ + 1, z₂, by rw [hz]; push_cast; ring⟩
    · obtain ⟨z₁, z₂, hz⟩ := hlattice b p
      exact ⟨z₁, z₂ - 1, by rw [hz]; push_cast; ring⟩
  · exact (minRowNorm_eq_zero_iff _).mpr ⟨a, fun p ↦ by simp [piOp_apply]⟩
  · by_cases hba : b = a
    · subst hba; simp [piOp_apply]
    · have hrow : (∑ p : Fin M, piOp a o u b p) =
          (∑ p : Fin M, u b p) +
            ∑ p : Fin M, (if p = o then (1 : ℝ) else -(1 / ((M : ℝ) - 1))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [piOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hba]
        split_ifs <;> ring
      have hdelta : (∑ p : Fin M, (if p = o then (1 : ℝ) else -(1 / ((M : ℝ) - 1)))) = 0 := by
        have hconst : (∑ _ ∈ Finset.univ.erase o, (-(1 / ((M : ℝ) - 1)))) = -1 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ o), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one,
            mul_neg, mul_one_div, div_self hMne]
        rw [← Finset.add_sum_erase Finset.univ _ (mem_univ o)]
        simp only [ite_true]
        have hrest : ∑ p ∈ Finset.univ.erase o,
            (if p = o then (1 : ℝ) else -(1 / ((M : ℝ) - 1))) =
            ∑ _ ∈ Finset.univ.erase o, -(1 / ((M : ℝ) - 1)) :=
          Finset.sum_congr rfl fun p hp ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hp)
        rw [hrest, hconst]; ring
      rw [hrow, hsum b, hdelta, zero_add]

/-- Row expression `c_p (1 + gamma) - gamma * ∑_q c_q` for count vector `c : Fin M → ℕ`. -/
noncomputable def biasedRow {M : ℕ} (α : ℝ) (c : Fin M → ℕ) (p : Fin M) : ℝ :=
  (c p : ℝ) * (1 + gammaParam M α) - gammaParam M α * ((∑ q : Fin M, c q : ℕ) : ℝ)

theorem biasedRow_def {M : ℕ} (α : ℝ) (c : Fin M → ℕ) :
    biasedRow α c = fun p ↦
      (c p : ℝ) * (1 + gammaParam M α) - gammaParam M α * ((∑ q : Fin M, c q : ℕ) : ℝ) := by
  unfold biasedRow; rfl

@[simp, grind =]
theorem biasedRow_apply {M : ℕ} (α : ℝ) (c : Fin M → ℕ) (p : Fin M) :
    biasedRow α c p =
      (c p : ℝ) * (1 + gammaParam M α) - gammaParam M α * ((∑ q : Fin M, c q : ℕ) : ℝ) := by
  unfold biasedRow; rfl

theorem biasedRow_zero {M : ℕ} (α : ℝ) (p : Fin M) :
    biasedRow α (fun _ : Fin M ↦ (0 : ℕ)) p = 0 := by
  simp [biasedRow]

theorem sum_biasedRow {M : ℕ} (hM : 2 ≤ M) (α : ℝ) (c : Fin M → ℕ) :
    ∑ p : Fin M, biasedRow α c p = ((∑ q : Fin M, c q : ℕ) : ℝ) * ((M : ℝ) - 1) * α := by
  have hMne : (M : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  simp only [biasedRow_apply, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, gammaParam]
  push_cast
  field_simp [hMne]
  ring

/-- Literal communication-biased state space Eq. (6) as written in the paper.
Note: this literal set is not invariant under `biasOp` for `alpha ≠ 0` (`PhaseTransition.lean`). -/
def literalBiasedStateSpace (N M : ℕ) [NeZero N] [NeZero M] (α : ℝ) :
    Set (Matrix (Fin N) (Fin M) ℝ) :=
  {u | minRowNorm u = 0 ∧
    ∃ (n : Fin N → ℕ) (c : Fin N → Fin M → ℕ),
      N * (N - 1) / 2 ≤ ∑ a : Fin N, n a ∧
      (∀ a, ∑ p : Fin M, c a p = n a) ∧
      (∀ a p, u a p = biasedRow α (c a) p)}

theorem literalBiasedStateSpace_def (N M : ℕ) [NeZero N] [NeZero M] (α : ℝ) :
    literalBiasedStateSpace N M α =
      {u | minRowNorm u = 0 ∧
        ∃ (n : Fin N → ℕ) (c : Fin N → Fin M → ℕ),
          N * (N - 1) / 2 ≤ ∑ a : Fin N, n a ∧
          (∀ a, ∑ p : Fin M, c a p = n a) ∧
          (∀ a p, u a p = biasedRow α (c a) p)} := by
  unfold literalBiasedStateSpace; rfl

/-- Repaired communication-biased state space `\mathcal{S}^α` requiring pairwise distinct
heard-expression counts `n_a = ∑_p c_{a,p}` and at least one zero-count actor `n_{a₀} = 0`.
This is invariant under all `biasOp α a o`, embeds in `literalBiasedStateSpace N M α`, and
excludes `0` whenever `α ≠ 0`. -/
def biasedStateSpace (N M : ℕ) (α : ℝ) : Set (Matrix (Fin N) (Fin M) ℝ) :=
  {u | ∃ c : Fin N → Fin M → ℕ,
    Function.Injective (fun a ↦ ∑ p : Fin M, c a p) ∧
    (∃ a₀ : Fin N, ∑ p : Fin M, c a₀ p = 0) ∧
    (∀ a p, u a p = biasedRow α (c a) p)}

theorem biasedStateSpace_def (N M : ℕ) (α : ℝ) :
    biasedStateSpace N M α =
      {u | ∃ c : Fin N → Fin M → ℕ,
        Function.Injective (fun a ↦ ∑ p : Fin M, c a p) ∧
        (∃ a₀ : Fin N, ∑ p : Fin M, c a₀ p = 0) ∧
        (∀ a p, u a p = biasedRow α (c a) p)} := by
  unfold biasedStateSpace; rfl

@[simp, grind =]
theorem mem_biasedStateSpace_iff {N M : ℕ} {α : ℝ} {u : Matrix (Fin N) (Fin M) ℝ} :
    u ∈ biasedStateSpace N M α ↔
      ∃ c : Fin N → Fin M → ℕ,
        Function.Injective (fun a ↦ ∑ p : Fin M, c a p) ∧
        (∃ a₀ : Fin N, ∑ p : Fin M, c a₀ p = 0) ∧
        (∀ a p, u a p = biasedRow α (c a) p) := by
  unfold biasedStateSpace; rfl

private lemma sum_range_le_sum_of_card_eq :
    ∀ (k : ℕ) (T : Finset ℕ), T.card = k → ∑ i ∈ Finset.range k, i ≤ ∑ j ∈ T, j
  | 0, _, _ => by simp
  | k + 1, T, hT => by
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    let m : ℕ := T.max' hTne
    let T' : Finset ℕ := T.erase m
    have hm_mem : m ∈ T := Finset.max'_mem T hTne
    have hT'card : T'.card = k := by
      rw [Finset.card_erase_of_mem hm_mem, hT]; simp
    have hmk : k ≤ m := by
      by_contra hlt
      have hsub : T ⊆ Finset.range k := fun x hx ↦
        Finset.mem_range.mpr ((Finset.le_max' T x hx).trans_lt (Nat.lt_of_not_le hlt))
      have hle := Finset.card_le_card hsub
      rw [hT, Finset.card_range] at hle
      omega
    have hih := sum_range_le_sum_of_card_eq k T' hT'card
    have hsplit : ∑ j ∈ T, j = (∑ j ∈ T', j) + m := by
      rw [add_comm, ← Finset.add_sum_erase T (fun j ↦ j) hm_mem]
    rw [Finset.sum_range_succ, hsplit]
    omega

private lemma sum_ge_triangular_of_injective {N : ℕ} (n : Fin N → ℕ)
    (hinj : Function.Injective n) :
    N * (N - 1) / 2 ≤ ∑ a : Fin N, n a := by
  let S_img : Finset ℕ := Finset.univ.image n
  have hcard : S_img.card = N := by
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  have hsum_eq : ∑ a : Fin N, n a = ∑ k ∈ S_img, k := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
  have htri : ∑ i ∈ Finset.range N, i = N * (N - 1) / 2 := by
    simpa [Nat.mul_comm] using Finset.sum_range_id N
  rw [hsum_eq, ← htri]
  exact sum_range_le_sum_of_card_eq N S_img hcard

theorem biasedStateSpace_minRowNorm_eq_zero {N M : ℕ} [NeZero N] [NeZero M] {α : ℝ}
    {u : Matrix (Fin N) (Fin M) ℝ} (hu : u ∈ biasedStateSpace N M α) :
    minRowNorm u = 0 := by
  rcases mem_biasedStateSpace_iff.mp hu with ⟨c, _, ⟨a₀, ha₀⟩, hrow⟩
  refine (minRowNorm_eq_zero_iff u).mpr ⟨a₀, fun p ↦ ?_⟩
  have hcp0 : ∀ q : Fin M, c a₀ q = 0 := fun q ↦
    Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ q)).trans_eq
      ha₀)
  simp [hrow a₀ p, biasedRow_apply, hcp0]

theorem biasedStateSpace_subset_literal {N M : ℕ} [NeZero N] [NeZero M] (α : ℝ) :
    biasedStateSpace N M α ⊆ literalBiasedStateSpace N M α := by
  intro u hu
  have hmin := biasedStateSpace_minRowNorm_eq_zero hu
  rcases mem_biasedStateSpace_iff.mp hu with ⟨c, hinj, _, hrow⟩
  refine ⟨hmin, fun a ↦ ∑ p : Fin M, c a p, c, ?_, fun _ ↦ rfl, hrow⟩
  exact sum_ge_triangular_of_injective _ hinj

theorem biasOp_mem_biasedStateSpace {N M : ℕ} (hM : 2 ≤ M) (α : ℝ) (a : Fin N) (o : Fin M)
    {u : Matrix (Fin N) (Fin M) ℝ} (hu : u ∈ biasedStateSpace N M α) :
    biasOp α a o u ∈ biasedStateSpace N M α := by
  rcases mem_biasedStateSpace_iff.mp hu with ⟨c, hinj, _, hrow⟩
  let c' : Fin N → Fin M → ℕ := fun b p ↦
    if b = a then 0 else if p = o then c b p + 1 else c b p
  have hn' : ∀ b : Fin N, ∑ p : Fin M, c' b p = if b = a then 0 else (∑ p : Fin M, c b p) + 1 :=
    fun b ↦ by
      by_cases hba : b = a
      · simp [c', hba]
      · simp only [c', ite_eq_right_iff.mpr fun h ↦ absurd h hba]
        rw [← Finset.add_sum_erase Finset.univ _ (mem_univ o),
          ← Finset.add_sum_erase Finset.univ (c b) (mem_univ o)]
        simp only [ite_true]
        have hrest : ∑ p ∈ Finset.univ.erase o, (if p = o then c b p + 1 else c b p) =
            ∑ p ∈ Finset.univ.erase o, c b p :=
          Finset.sum_congr rfl fun p hp ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hp)
        rw [hrest]; omega
  refine mem_biasedStateSpace_iff.mpr ⟨c', ?_, ⟨a, by simp [hn']⟩, fun b p ↦ ?_⟩
  · intro b₁ b₂ h
    dsimp only at h
    rw [hn' b₁, hn' b₂] at h
    by_cases h1 : b₁ = a <;> by_cases h2 : b₂ = a
    · exact h1.trans h2.symm
    · simp only [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc h2] at h; omega
    · simp only [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1,
        ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc] at h; omega
    · simp only [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc h2] at h
      exact hinj (Nat.succ_injective h)
  · by_cases hba : b = a
    · subst hba
      have hc'0 : ∀ q : Fin M, c' b q = 0 := fun q ↦ by simp [c']
      simp [biasOp_apply, biasedRow_apply, hc'0]
    · have hMne : (M : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ M := by exact_mod_cast hM
        linarith
      by_cases hpo : p = o
      · subst hpo
        simp only [biasOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hba, ite_true,
          biasedRow_apply, hn' b]
        rw [hrow b p]
        have hc'p : c' b p = c b p + 1 := by simp [c', hba]
        rw [hc'p]
        simp only [biasedRow_apply, gammaParam, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
        field_simp [hMne]
        ring
      · simp only [biasOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hba,
          ite_eq_right_iff.mpr fun h ↦ absurd h hpo, biasedRow_apply, hn' b]
        rw [hrow b p]
        have hc'p : c' b p = c b p := by simp [c', hba, hpo]
        rw [hc'p]
        simp only [biasedRow_apply, gammaParam, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
        field_simp [hMne]
        ring

/-! ### Ladder sets, consensus sets, and auxiliary sets -/

/-- Ladder set `\mathcal{L}^o` supporting opinion `o` (Definition 1). -/
def ladderSet (N M : ℕ) [NeZero N] [NeZero M] (o : Fin M) :
    Set (Matrix (Fin N) (Fin M) ℝ) :=
  {u | u ∈ unbiasedStateSpace N M ∧
    (∃ f : Fin N ≃ Fin N, ∀ a : Fin N, u a o = (f a : ℝ)) ∧
    (∀ a : Fin N, ∀ p : Fin M, p ≠ o → u a p = -u a o / ((M : ℝ) - 1))}

theorem ladderSet_def (N M : ℕ) [NeZero N] [NeZero M] (o : Fin M) :
    ladderSet N M o =
      {u | u ∈ unbiasedStateSpace N M ∧
        (∃ f : Fin N ≃ Fin N, ∀ a : Fin N, u a o = (f a : ℝ)) ∧
        (∀ a : Fin N, ∀ p : Fin M, p ≠ o → u a p = -u a o / ((M : ℝ) - 1))} := by
  unfold ladderSet; rfl

@[simp, grind =]
theorem mem_ladderSet_iff {N M : ℕ} [NeZero N] [NeZero M] {o : Fin M}
    {u : Matrix (Fin N) (Fin M) ℝ} :
    u ∈ ladderSet N M o ↔ u ∈ unbiasedStateSpace N M ∧
      (∃ f : Fin N ≃ Fin N, ∀ a : Fin N, u a o = (f a : ℝ)) ∧
      (∀ a : Fin N, ∀ p : Fin M, p ≠ o → u a p = -u a o / ((M : ℝ) - 1)) := by
  unfold ladderSet; rfl

/-- Total unbiased ladder set `\mathcal{L} = \bigcup_{o} \mathcal{L}^o`. -/
def totalLadderSet (N M : ℕ) [NeZero N] [NeZero M] : Set (Matrix (Fin N) (Fin M) ℝ) :=
  ⋃ o : Fin M, ladderSet N M o

@[simp, grind =]
theorem mem_totalLadderSet_iff {N M : ℕ} [NeZero N] [NeZero M] {u : Matrix (Fin N) (Fin M) ℝ} :
    u ∈ totalLadderSet N M ↔ ∃ o : Fin M, u ∈ ladderSet N M o := by
  unfold totalLadderSet; simp

/-- Consensus set `\mathcal{C}^o` for opinion `o` (Definition 2, Eq. (4)). -/
def consensusSet (N M : ℕ) [NeZero N] [NeZero M] (o : Fin M) :
    Set (Matrix (Fin N) (Fin M) ℝ) :=
  {u | u ∈ unbiasedStateSpace N M ∧ u ≠ 0 ∧
    (∀ a : Fin N, 0 ≤ u a o) ∧ (∀ a : Fin N, ∀ p : Fin M, p ≠ o → u a p ≤ 0)}

@[simp, grind =]
theorem mem_consensusSet_iff {N M : ℕ} [NeZero N] [NeZero M] {o : Fin M}
    {u : Matrix (Fin N) (Fin M) ℝ} :
    u ∈ consensusSet N M o ↔ u ∈ unbiasedStateSpace N M ∧ u ≠ 0 ∧
      (∀ a : Fin N, 0 ≤ u a o) ∧ (∀ a : Fin N, ∀ p : Fin M, p ≠ o → u a p ≤ 0) := by
  unfold consensusSet; rfl

/-- Alternative-consensus target set `\mathcal{C}^{-o} = \bigcup_{p ≠ o} \mathcal{C}^p`. -/
def otherConsensusSet (N M : ℕ) [NeZero N] [NeZero M] (o : Fin M) :
    Set (Matrix (Fin N) (Fin M) ℝ) :=
  ⋃ (p : Fin M) (_ : p ≠ o), consensusSet N M p

@[simp, grind =]
theorem mem_otherConsensusSet_iff {N M : ℕ} [NeZero N] [NeZero M] {o : Fin M}
    {u : Matrix (Fin N) (Fin M) ℝ} :
    u ∈ otherConsensusSet N M o ↔ ∃ p : Fin M, p ≠ o ∧ u ∈ consensusSet N M p := by
  unfold otherConsensusSet; simp only [Set.mem_iUnion, exists_prop]

/-- Steep ladder set `\hat{\mathcal{L}}^o` (Definition 4). -/
def hatLadderSet (N M : ℕ) [NeZero N] [NeZero M] (o : Fin M) :
    Set (Matrix (Fin N) (Fin M) ℝ) :=
  {u | u ∈ unbiasedStateSpace N M ∧
    (∀ a : Fin N, ∃ k : ℕ, u a o = (k : ℝ)) ∧
    Function.Injective (fun a : Fin N ↦ u a o) ∧
    (∃ a₀ : Fin N, u a₀ o = 0) ∧
    (∀ a : Fin N, ∀ p : Fin M, p ≠ o → u a p = -u a o / ((M : ℝ) - 1))}

@[simp, grind =]
theorem mem_hatLadderSet_iff {N M : ℕ} [NeZero N] [NeZero M] {o : Fin M}
    {u : Matrix (Fin N) (Fin M) ℝ} :
    u ∈ hatLadderSet N M o ↔ u ∈ unbiasedStateSpace N M ∧
      (∀ a : Fin N, ∃ k : ℕ, u a o = (k : ℝ)) ∧
      Function.Injective (fun a : Fin N ↦ u a o) ∧
      (∃ a₀ : Fin N, u a₀ o = 0) ∧
      (∀ a : Fin N, ∀ p : Fin M, p ≠ o → u a p = -u a o / ((M : ℝ) - 1)) := by
  unfold hatLadderSet; rfl

/-- Total steep ladder set `\hat{\mathcal{L}} = \bigcup_o \hat{\mathcal{L}}^o`. -/
def totalHatLadderSet (N M : ℕ) [NeZero N] [NeZero M] : Set (Matrix (Fin N) (Fin M) ℝ) :=
  ⋃ o : Fin M, hatLadderSet N M o

@[simp, grind =]
theorem mem_totalHatLadderSet_iff {N M : ℕ} [NeZero N] [NeZero M]
    {u : Matrix (Fin N) (Fin M) ℝ} :
    u ∈ totalHatLadderSet N M ↔ ∃ o : Fin M, u ∈ hatLadderSet N M o := by
  unfold totalHatLadderSet; simp

/-- Extended consensus set `\hat{\mathcal{C}}^o` (Appendix B). -/
def extendedConsensusSet (N M : ℕ) [NeZero N] [NeZero M] (o : Fin M) :
    Set (Matrix (Fin N) (Fin M) ℝ) :=
  {u | u ∈ unbiasedStateSpace N M ∧
    (∃ b : Fin N, 1 ≤ u b o) ∧
    (∀ b : Fin N, 0 ≤ u b o) ∧ (∃ b : Fin N, u b o = 0) ∧
    (∀ b : Fin N, ∀ p : Fin M, p ≠ o → u b p < 1)}

@[simp, grind =]
theorem mem_extendedConsensusSet_iff {N M : ℕ} [NeZero N] [NeZero M] {o : Fin M}
    {u : Matrix (Fin N) (Fin M) ℝ} :
    u ∈ extendedConsensusSet N M o ↔ u ∈ unbiasedStateSpace N M ∧
      (∃ b : Fin N, 1 ≤ u b o) ∧
      (∀ b : Fin N, 0 ≤ u b o) ∧ (∃ b : Fin N, u b o = 0) ∧
      (∀ b : Fin N, ∀ p : Fin M, p ≠ o → u b p < 1) := by
  unfold extendedConsensusSet; rfl

/-- Witness predicate `(r, n, a)` for membership in the Appendix A set
`\mathcal{S}^o`. -/
def IsStSetWitness {N M : ℕ} (o : Fin M) (u : Matrix (Fin N) (Fin M) ℝ) (r : ℝ)
    (n : ℕ) (a : Fin n → Fin N) : Prop :=
  0 ≤ r ∧ r < 1 ∧ 1 ≤ n ∧ n ≤ N - 1 ∧ Function.Injective a ∧
    (∀ j : Fin n, ((j.1 : ℝ) + 1) + r ≤ u (a j) o) ∧
    (∀ (b : Fin N) (p : Fin M), p ≠ o → u b p ≤ (n : ℝ) + r - 1 / ((M : ℝ) - 1))

theorem isStSetWitness_iff {N M : ℕ} {o : Fin M} {u : Matrix (Fin N) (Fin M) ℝ} {r : ℝ}
    {n : ℕ} {a : Fin n → Fin N} :
    IsStSetWitness o u r n a ↔
      0 ≤ r ∧ r < 1 ∧ 1 ≤ n ∧ n ≤ N - 1 ∧ Function.Injective a ∧
        (∀ j : Fin n, ((j.1 : ℝ) + 1) + r ≤ u (a j) o) ∧
        (∀ (b : Fin N) (p : Fin M), p ≠ o → u b p ≤ (n : ℝ) + r - 1 / ((M : ℝ) - 1)) := by
  unfold IsStSetWitness; rfl

/-- Auxiliary Appendix A set `\mathcal{S}^o`. -/
def stSet (N M : ℕ) [NeZero N] [NeZero M] (o : Fin M) : Set (Matrix (Fin N) (Fin M) ℝ) :=
  {u | u ∈ unbiasedStateSpace N M ∧
    ∃ (r : ℝ) (n : ℕ) (a : Fin n → Fin N), IsStSetWitness o u r n a}

@[simp, grind =]
theorem mem_stSet_iff {N M : ℕ} [NeZero N] [NeZero M] {o : Fin M}
    {u : Matrix (Fin N) (Fin M) ℝ} :
    u ∈ stSet N M o ↔ u ∈ unbiasedStateSpace N M ∧
      ∃ (r : ℝ) (n : ℕ) (a : Fin n → Fin N), IsStSetWitness o u r n a := by
  unfold stSet; rfl

/-- Communication-biased consensus set `\mathcal{C}_\alpha^o` (Eq. (8)). -/
def biasedConsensusSet (N M : ℕ) (α : ℝ) (o : Fin M) : Set (Matrix (Fin N) (Fin M) ℝ) :=
  {u | u ∈ biasedStateSpace N M α ∧ u ≠ 0 ∧
    (∀ a : Fin N, 0 ≤ u a o) ∧ (∀ a : Fin N, ∀ p : Fin M, p ≠ o → u a p ≤ 0)}

@[simp, grind =]
theorem mem_biasedConsensusSet_iff {N M : ℕ} {α : ℝ} {o : Fin M}
    {u : Matrix (Fin N) (Fin M) ℝ} :
    u ∈ biasedConsensusSet N M α o ↔ u ∈ biasedStateSpace N M α ∧ u ≠ 0 ∧
      (∀ a : Fin N, 0 ≤ u a o) ∧ (∀ a : Fin N, ∀ p : Fin M, p ≠ o → u a p ≤ 0) := by
  unfold biasedConsensusSet; rfl

/-- Communication-biased alternative consensus set `\mathcal{C}_\alpha^{-o}`. -/
def otherBiasedConsensusSet (N M : ℕ) (α : ℝ) (o : Fin M) : Set (Matrix (Fin N) (Fin M) ℝ) :=
  ⋃ (p : Fin M) (_ : p ≠ o), biasedConsensusSet N M α p

@[simp, grind =]
theorem mem_otherBiasedConsensusSet_iff {N M : ℕ} {α : ℝ} {o : Fin M}
    {u : Matrix (Fin N) (Fin M) ℝ} :
    u ∈ otherBiasedConsensusSet N M α o ↔
      ∃ p : Fin M, p ≠ o ∧ u ∈ biasedConsensusSet N M α p := by
  unfold otherBiasedConsensusSet; simp only [Set.mem_iUnion, exists_prop]

/-- Communication-biased ladder set `\mathcal{L}_\alpha^o` (Eq. (9)). -/
def biasedLadderSet (N M : ℕ) (α : ℝ) (o : Fin M) : Set (Matrix (Fin N) (Fin M) ℝ) :=
  {u | u ∈ biasedStateSpace N M α ∧
    (∃ f : Fin N ≃ Fin N, ∀ a : Fin N, u a o = (f a : ℝ)) ∧
    (∀ a : Fin N, ∀ p : Fin M, p ≠ o → u a p = -gammaParam M α * u a o)}

@[simp, grind =]
theorem mem_biasedLadderSet_iff {N M : ℕ} {α : ℝ} {o : Fin M}
    {u : Matrix (Fin N) (Fin M) ℝ} :
    u ∈ biasedLadderSet N M α o ↔ u ∈ biasedStateSpace N M α ∧
      (∃ f : Fin N ≃ Fin N, ∀ a : Fin N, u a o = (f a : ℝ)) ∧
      (∀ a : Fin N, ∀ p : Fin M, p ≠ o → u a p = -gammaParam M α * u a o) := by
  unfold biasedLadderSet; rfl

/-- Total communication-biased ladder set `\mathcal{L}_\alpha = \bigcup_o \mathcal{L}_\alpha^o`. -/
def totalBiasedLadderSet (N M : ℕ) (α : ℝ) : Set (Matrix (Fin N) (Fin M) ℝ) :=
  ⋃ o : Fin M, biasedLadderSet N M α o

@[simp, grind =]
theorem mem_totalBiasedLadderSet_iff {N M : ℕ} {α : ℝ} {u : Matrix (Fin N) (Fin M) ℝ} :
    u ∈ totalBiasedLadderSet N M α ↔ ∃ o : Fin M, u ∈ biasedLadderSet N M α o := by
  unfold totalBiasedLadderSet; simp

/-- Biased steep ladder set `\hat{\mathcal{L}}_\alpha^o` (Appendix C). -/
def biasedHatLadderSet (N M : ℕ) (α : ℝ) (o : Fin M) : Set (Matrix (Fin N) (Fin M) ℝ) :=
  {u | u ∈ biasedStateSpace N M α ∧
    (∀ a : Fin N, ∃ k : ℕ, u a o = (k : ℝ)) ∧
    Function.Injective (fun a : Fin N ↦ u a o) ∧
    (∃ a₀ : Fin N, u a₀ o = 0) ∧
    (∀ a : Fin N, ∀ p : Fin M, p ≠ o → u a p = -gammaParam M α * u a o)}

@[simp, grind =]
theorem mem_biasedHatLadderSet_iff {N M : ℕ} {α : ℝ} {o : Fin M}
    {u : Matrix (Fin N) (Fin M) ℝ} :
    u ∈ biasedHatLadderSet N M α o ↔ u ∈ biasedStateSpace N M α ∧
      (∀ a : Fin N, ∃ k : ℕ, u a o = (k : ℝ)) ∧
      Function.Injective (fun a : Fin N ↦ u a o) ∧
      (∃ a₀ : Fin N, u a₀ o = 0) ∧
      (∀ a : Fin N, ∀ p : Fin M, p ≠ o → u a p = -gammaParam M α * u a o) := by
  unfold biasedHatLadderSet; rfl

/-- Total biased steep ladder set `\hat{\mathcal{L}}_\alpha`. -/
def totalBiasedHatLadderSet (N M : ℕ) (α : ℝ) : Set (Matrix (Fin N) (Fin M) ℝ) :=
  ⋃ o : Fin M, biasedHatLadderSet N M α o

@[simp, grind =]
theorem mem_totalBiasedHatLadderSet_iff {N M : ℕ} {α : ℝ} {u : Matrix (Fin N) (Fin M) ℝ} :
    u ∈ totalBiasedHatLadderSet N M α ↔ ∃ o : Fin M, u ∈ biasedHatLadderSet N M α o := by
  unfold totalBiasedHatLadderSet; simp

/-- Bounded communication-biased matrix set `B_N^\alpha = {u ∈ S^α | max_{(a,o)} u(a,o) ≤ N}`. -/
def BNSet (N M : ℕ) [NeZero N] [NeZero M] (α : ℝ) : Set (Matrix (Fin N) (Fin M) ℝ) :=
  {u | u ∈ biasedStateSpace N M α ∧ maxEntry u ≤ (N : ℝ)}

@[simp, grind =]
theorem mem_BNSet_iff {N M : ℕ} [NeZero N] [NeZero M] {α : ℝ}
    {u : Matrix (Fin N) (Fin M) ℝ} :
    u ∈ BNSet N M α ↔ u ∈ biasedStateSpace N M α ∧ maxEntry u ≤ (N : ℝ) := by
  unfold BNSet; rfl

end Papers.arxiv_2607_19651

