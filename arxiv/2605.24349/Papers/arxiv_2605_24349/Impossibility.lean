/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour-Eddine Fahssi, "The limits of Schur
   multipliers in Pólya conversion problems for the $q$-permanent function", arXiv:2605.24349v2,
   https://arxiv.org/abs/2605.24349v1. Original paper copyright (c) 2026 Nour-Eddine Fahssi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2605_24349.Defs

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Matrix.Basis
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Equiv.Fintype

/-!
# General Impossibility and the $q = 1$ Counterexample

Formalizes Section 2, Theorem 2.1 (`\label{thm:impossibility}`) of `arXiv:2605.24349v2`, including
the $q = 1$ counterexample to the literal statement and the complete proof of the repaired
impossibility theorem under standard Lean axioms.

## Main declarations

* `isPermConverter_one_id`, `impossibility_perm_counterexample_at_one`,
  `not_for_all_ne_neg_one_permConverter`: counterexample at $q = 1 \neq -1$ for all $n$.
* `injective_of_isGeneralConverter`, `linearEquivOfIsGeneralConverter`: automatic invertibility
  of linear $q$-permanent converters ($q \neq 0$).
* `qPermDeriv`, `infPreservers`, `infPreserversConjEquiv`: directional derivative and Lie
  algebra of infinitesimal $q$-permanent preservers.
* `finrank_infPreservers_neg_one_ge`: lower bound $2 n^2 - 2 \le \dim \mathfrak{g}_{-1}$.
* `hadamardEnd`, `mem_infPreservers_eq_hadamardEnd`, `finrank_infPreservers_le`,
  `infPreservers_eq_one`: diagonal rigidity for $n \ge 3$, $q \notin \{-1, 0\}$.
* `not_detConverter_of_three_le`, `not_permConverter_of_three_le`, `impossibility_repaired`:
  repaired impossibility for $n \ge 3$ ($q \notin \{-1, 0\}$ for $\det$; $q \notin \{0, 1\}$ for
  $\mathrm{per}$).
* `fin_two_detConverter_exists`, `fin_two_permConverter_exists`: $n = 2$ witnesses ($q \neq 0$).

## Source correspondence

Corresponds to `q-permanent.tex`, Section 2, Theorem 2.1 (`L188--208`); see `README.md`
(`## Formalization Notes`) for the $q = 1$ permanent counterexample and standing $q \neq 0$
convention.
-/

public section

namespace Papers.arxiv_2605_24349

open Finset Matrix Polynomial
open scoped Matrix

/-! ### 1. Counterexample at `q = 1` and low-dimensional / boundary witnesses -/

section CounterexampleAndWitnesses

/-- At `q = 1`, the identity map is a permanent converter for every matrix size `n`. -/
theorem isPermConverter_one_id (n : ℕ) : IsPermConverter n 1 LinearMap.id :=
  (isPermConverter_iff _ _ _).mpr ⟨Function.injective_id,
    fun X ↦ by simp [Matrix.qPermanent_one_eq_permanent]⟩

/-- Counterexample to the literal wording of Theorem 2.1 (`q ≠ -1`): at `q = 1 ≠ -1`, a linear
permanent converter exists for every `n`. -/
theorem impossibility_perm_counterexample_at_one (n : ℕ) :
    (1 : ℂ) ≠ -1 ∧ ∃ φ, IsPermConverter n 1 φ :=
  ⟨by norm_num, LinearMap.id, isPermConverter_one_id n⟩

/-- Negation of the literal `q ≠ -1` permanent-conversion statement of Theorem 2.1. -/
theorem not_for_all_ne_neg_one_permConverter :
    ¬ (∀ (n : ℕ) (q : ℂ), 3 ≤ n → q ≠ -1 → ¬ ∃ φ, IsPermConverter n q φ) :=
  fun h ↦ h 3 1 (by decide) (by norm_num) ⟨LinearMap.id, isPermConverter_one_id 3⟩

/-- At `q = -1`, the identity map is a determinant converter for every matrix size `n`. -/
theorem isDetConverter_neg_one_id (n : ℕ) : IsDetConverter n (-1) LinearMap.id :=
  (isDetConverter_iff _ _ _).mpr ⟨Function.injective_id,
    fun X ↦ by simp [Matrix.qPermanent_neg_one_eq_det]⟩

/-- Non-vacuity witness at `n = 2`: for every `q ≠ 0`, a linear determinant converter exists. -/
theorem fin_two_detConverter_exists (q : ℂ) (hq : q ≠ 0) : ∃ φ, IsDetConverter 2 q φ := by
  let φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun X ↦ Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then q * X 1 0 else -X 1 1)
        else (if j = 0 then X 0 0 else X 0 1)
      map_add' := fun X Y ↦ by ext i j; simp; split_ifs <;> ring
      map_smul' := fun c X ↦ by ext i j; simp; split_ifs <;> ring }
  refine ⟨φ, (isDetConverter_iff _ _ _).mpr ⟨(injective_iff_map_eq_zero _).mpr fun X hX ↦ ?_,
    fun X ↦ ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j
    · simpa [φ] using congrFun (congrFun hX 1) 0
    · simpa [φ] using congrFun (congrFun hX 1) 1
    · exact (mul_eq_zero.mp (by simpa [φ] using congrFun (congrFun hX 0) 0)).resolve_left hq
    · exact neg_eq_zero.mp (by simpa [φ] using congrFun (congrFun hX 0) 1)
  · rw [Matrix.qPermanent_fin_two, Matrix.det_fin_two]; simp [φ]; ring

/-- Non-vacuity witness at `n = 2`: for every `q ≠ 0`, a linear permanent converter exists. -/
theorem fin_two_permConverter_exists (q : ℂ) (hq : q ≠ 0) : ∃ φ, IsPermConverter 2 q φ := by
  let φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun X ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then q * X 0 1 else X i j
      map_add' := fun X Y ↦ by ext i j; simp; split_ifs <;> ring
      map_smul' := fun c X ↦ by ext i j; simp; split_ifs <;> ring }
  refine ⟨φ, (isPermConverter_iff _ _ _).mpr ⟨(injective_iff_map_eq_zero _).mpr fun X hX ↦ ?_,
    fun X ↦ ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j
    · simpa [φ] using congrFun (congrFun hX 0) 0
    · exact (mul_eq_zero.mp (by simpa [φ] using congrFun (congrFun hX 0) 1)).resolve_left hq
    · simpa [φ] using congrFun (congrFun hX 1) 0
    · simpa [φ] using congrFun (congrFun hX 1) 1
  · rw [← Matrix.qPermanent_one_eq_permanent, Matrix.qPermanent_fin_two,
      Matrix.qPermanent_fin_two]
    simp [φ]

end CounterexampleAndWitnesses

/-! ### 2. Automatic invertibility of linear converters (`q ≠ 0`) -/

section AutomaticInvertibility

private lemma perm_eq_of_ne_eq {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (i₀ : Fin n)
    (h : ∀ i : Fin n, i ≠ i₀ → σ i = τ i) : σ = τ := by
  refine Equiv.Perm.ext fun i ↦ ?_
  by_cases hi : i = i₀
  · subst hi; by_contra hne
    have hinj : τ⁻¹ (σ i) ≠ i := fun heq ↦ hne (by simpa using congrArg τ heq)
    exact hinj (σ.injective (by simpa using h (τ⁻¹ (σ i)) hinj))
  · exact h i hi

/-- Any linear map satisfying `Per_q(X) = Per_{q'}(φ(X))` for `q ≠ 0` is injective. -/
theorem injective_of_isGeneralConverter {n : ℕ} {q q' : ℂ} (hq : q ≠ 0)
    {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hφ : IsGeneralConverter n q q' φ) : Function.Injective φ := by
  rw [isGeneralConverter_iff] at hφ; rw [injective_iff_map_eq_zero]
  intro A hA; by_contra hAne
  obtain ⟨i₀, j₀, hAij⟩ : ∃ i₀ j₀ : Fin n, A i₀ j₀ ≠ 0 := by
    by_contra hno; push Not at hno; exact hAne (Matrix.ext fun i j ↦ hno i j)
  let τ : Equiv.Perm (Fin n) := Equiv.swap i₀ j₀
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦
    if i = i₀ then -A i₀ j else if j = τ i then 1 else 0
  have hBA_zero : (B + A).qPermanent q = 0 := by
    rw [Matrix.qPermanent_def]
    exact Finset.sum_eq_zero fun σ _ ↦ by
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [B]), mul_zero]
  have hB_eq : B.qPermanent q = q ^ τ.invLength * (-A i₀ j₀) := by
    rw [Matrix.qPermanent_def]
    refine (Finset.sum_eq_single τ (fun σ _ hσ ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)).trans
      ?_
    · obtain ⟨i, hi0, hi⟩ : ∃ i : Fin n, i ≠ i₀ ∧ σ i ≠ τ i := by
        by_contra hno; push Not at hno; exact hσ (perm_eq_of_ne_eq σ τ i₀ hno)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [B, hi0, hi]), mul_zero]
    · rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ B i (τ i)) (Finset.mem_univ i₀),
        show B i₀ (τ i₀) = -A i₀ j₀ by simp [B, τ],
        Finset.prod_eq_one fun i hi ↦ by simp [B, Finset.ne_of_mem_erase hi], mul_one]
  have hB_same : B.qPermanent q = (B + A).qPermanent q := by
    rw [hφ B, hφ (B + A), map_add, hA, add_zero]
  rw [hB_eq, hBA_zero] at hB_same
  exact mul_ne_zero (pow_ne_zero _ hq) (neg_ne_zero.mpr hAij) hB_same

/-- Automatic injectivity upgrade for determinant conversion when `q ≠ 0`. -/
theorem isDetConverter_of_forall_qPermanent_eq_det {n : ℕ} {q : ℂ} (hq : q ≠ 0)
    {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hφ : ∀ X, X.qPermanent q = (φ X).det) : IsDetConverter n q φ :=
  (isDetConverter_iff _ _ _).mpr ⟨injective_of_isGeneralConverter hq
    ((isGeneralConverter_iff _ _ _ _).mpr fun X ↦
      (hφ X).trans (Matrix.qPermanent_neg_one_eq_det _).symm), hφ⟩

/-- Automatic injectivity upgrade for permanent conversion when `q ≠ 0`. -/
theorem isPermConverter_of_forall_qPermanent_eq_perm {n : ℕ} {q : ℂ} (hq : q ≠ 0)
    {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hφ : ∀ X, X.qPermanent q = (φ X).permanent) : IsPermConverter n q φ :=
  (isPermConverter_iff _ _ _).mpr ⟨injective_of_isGeneralConverter hq
    ((isGeneralConverter_iff _ _ _ _).mpr fun X ↦
      (hφ X).trans (Matrix.qPermanent_one_eq_permanent _).symm), hφ⟩

/-- Upgrade any general converter (`q ≠ 0`) to a linear equivalence on `M_n(ℂ)`. -/
noncomputable def linearEquivOfIsGeneralConverter {n : ℕ} {q q' : ℂ} (hq : q ≠ 0)
    {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hφ : IsGeneralConverter n q q' φ) :
    Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  LinearEquiv.ofBijective φ ⟨injective_of_isGeneralConverter hq hφ,
    LinearMap.injective_iff_surjective.mp (injective_of_isGeneralConverter hq hφ)⟩

@[simp]
theorem linearEquivOfIsGeneralConverter_apply {n : ℕ} {q q' : ℂ} (hq : q ≠ 0)
    {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hφ : IsGeneralConverter n q q' φ) (X : Matrix (Fin n) (Fin n) ℂ) :
    linearEquivOfIsGeneralConverter hq hφ X = φ X := by rfl

end AutomaticInvertibility

/-! ### 3. Directional derivative and infinitesimal preserver Lie algebra -/

section InfinitesimalPreservers

/-- Directional derivative of `Per_q` at `X` in direction `Y`: the coefficient of `t^1` in
`Per_q(X + t Y)`. -/
def qPermDeriv {n : ℕ} (q : ℂ) (X Y : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n),
    q ^ σ.invLength * ∑ r : Fin n, Y r (σ r) * ∏ i ∈ Finset.univ.erase r, X i (σ i)

theorem qPermDeriv_def {n : ℕ} (q : ℂ) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    qPermDeriv q X Y = ∑ σ : Equiv.Perm (Fin n),
      q ^ σ.invLength * ∑ r : Fin n, Y r (σ r) * ∏ i ∈ Finset.univ.erase r, X i (σ i) := by rfl

@[simp]
theorem qPermDeriv_zero_right {n : ℕ} (q : ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    qPermDeriv q X 0 = 0 := by simp [qPermDeriv]

@[simp]
theorem qPermDeriv_add_right {n : ℕ} (q : ℂ) (X Y₁ Y₂ : Matrix (Fin n) (Fin n) ℂ) :
    qPermDeriv q X (Y₁ + Y₂) = qPermDeriv q X Y₁ + qPermDeriv q X Y₂ := by
  simp only [qPermDeriv, Matrix.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

@[simp]
theorem qPermDeriv_smul_right {n : ℕ} (q c : ℂ) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    qPermDeriv q X (c • Y) = c * qPermDeriv q X Y := by
  simp only [qPermDeriv, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

@[simp]
theorem qPermDeriv_transpose {n : ℕ} (q : ℂ) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    qPermDeriv q Xᵀ Yᵀ = qPermDeriv q X Y := by
  rw [qPermDeriv_def, qPermDeriv_def]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ ↦ ?_
  simp only [Equiv.inv_apply, Equiv.Perm.invLength_inv, Matrix.transpose_apply]
  refine congrArg (HMul.hMul _) (Fintype.sum_equiv σ _ _ fun r ↦ ?_)
  simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  refine congrArg (HMul.hMul _) (Finset.prod_bij (fun i _ ↦ σ i)
    (fun i hi ↦ by simpa [Finset.mem_erase] using fun h ↦
      (Finset.mem_erase.mp hi).1 (σ.injective h))
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ⁻¹ j, Finset.mem_erase.mpr ⟨fun h ↦
      (Finset.mem_erase.mp hj).1 (by simpa using congrArg σ h), Finset.mem_univ _⟩, by simp⟩)
    (fun i _ ↦ by simp only [Equiv.symm_apply_apply]))

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha]

private lemma coeff_one_mul (p q : Polynomial ℂ) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma coeff_one_prod_linear {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℂ) :
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).coeff 1 =
      ∑ r ∈ s, b r * ∏ i ∈ s.erase r, a i := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert r s hr ih =>
    have hprod0 :
        (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).coeff 0 =
          ∏ i ∈ s, a i := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by simp
    have hc0 : (Polynomial.C (a r) + Polynomial.C (b r) * Polynomial.X).coeff 0 = a r := by simp
    have hc1 : (Polynomial.C (a r) + Polynomial.C (b r) * Polynomial.X).coeff 1 = b r := by simp
    rw [Finset.prod_insert hr, coeff_one_mul, ih, hprod0, hc0, hc1, Finset.sum_insert hr,
      Finset.erase_insert hr, Finset.mul_sum]
    have hsum : (∑ k ∈ s, a r * (b k * ∏ i ∈ s.erase k, a i)) =
        ∑ k ∈ s, b k * ∏ i ∈ (insert r s).erase k, a i := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.erase_insert_of_ne (by rintro rfl; exact hr hk),
        Finset.prod_insert (fun h ↦ hr (Finset.mem_of_mem_erase h))]; ring
    rw [hsum]; ring

private noncomputable def qPermPoly {n : ℕ} (q : ℂ) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    Polynomial ℂ :=
  (X.map (Polynomial.C : ℂ →+* Polynomial ℂ) +
    (Polynomial.X : Polynomial ℂ) • Y.map (Polynomial.C : ℂ →+* Polynomial ℂ)).qPermanent
      (Polynomial.C q)

private lemma qPermPoly_eval {n : ℕ} (q t : ℂ) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (qPermPoly q X Y).eval t = (X + t • Y).qPermanent q := by
  simp only [qPermPoly, Matrix.qPermanent_def, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_prod]
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg (HMul.hMul _)
    (Finset.prod_congr rfl fun i _ ↦ ?_)
  simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma qPermPoly_coeff_one {n : ℕ} (q : ℂ) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (qPermPoly q X Y).coeff 1 = qPermDeriv q X Y := by
  simp only [qPermPoly, Matrix.qPermanent_def, qPermDeriv_def, coeff_finset_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Polynomial.C_pow, Polynomial.coeff_C_mul]
  have hlin : (∏ i : Fin n, (X.map (Polynomial.C : ℂ →+* Polynomial ℂ) +
      (Polynomial.X : Polynomial ℂ) • Y.map (Polynomial.C : ℂ →+* Polynomial ℂ)) i (σ i)) =
      ∏ i : Fin n, (Polynomial.C (X i (σ i)) + Polynomial.C (Y i (σ i)) * Polynomial.X) :=
    Finset.prod_congr rfl fun i _ ↦ by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]; ring
  rw [hlin, coeff_one_prod_linear]

/-- A linear general converter intertwines `qPermDeriv q` with `qPermDeriv q'`. -/
theorem qPermDeriv_eq_of_isGeneralConverter {n : ℕ} {q q' : ℂ}
    {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hφ : IsGeneralConverter n q q' φ) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    qPermDeriv q X Y = qPermDeriv q' (φ X) (φ Y) := by
  rw [isGeneralConverter_iff] at hφ
  have hev : ∀ t : ℂ, (qPermPoly q X Y).eval t = (qPermPoly q' (φ X) (φ Y)).eval t := fun t ↦ by
    rw [qPermPoly_eval, qPermPoly_eval, hφ (X + t • Y), map_add, map_smul]
  rw [← qPermPoly_coeff_one, ← qPermPoly_coeff_one, Polynomial.funext hev]

/-- The Lie algebra (as a `ℂ`-subspace of `End_ℂ(M_n(ℂ))`) of infinitesimal `q`-permanent
preservers: linear maps `L` satisfying `qPermDeriv q X (L X) = 0` for all `X`. -/
def infPreservers (n : ℕ) (q : ℂ) :
    Submodule ℂ (Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)) where
  carrier := { L | ∀ X : Matrix (Fin n) (Fin n) ℂ, qPermDeriv q X (L X) = 0 }
  add_mem' {L₁ L₂} h₁ h₂ X := by change qPermDeriv q X (L₁ X + L₂ X) = 0; simp [h₁ X, h₂ X]
  zero_mem' X := by change qPermDeriv q X 0 = 0; simp
  smul_mem' c {L} h X := by change qPermDeriv q X (c • L X) = 0; simp [h X]

theorem infPreservers_def (n : ℕ) (q : ℂ) :
    (infPreservers n q : Set (Module.End ℂ (Matrix (Fin n) (Fin n) ℂ))) =
      { L | ∀ X : Matrix (Fin n) (Fin n) ℂ, qPermDeriv q X (L X) = 0 } := by rfl

@[simp]
theorem mem_infPreservers_iff {n : ℕ} {q : ℂ}
    {L : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)} :
    L ∈ infPreservers n q ↔ ∀ X : Matrix (Fin n) (Fin n) ℂ, qPermDeriv q X (L X) = 0 := Iff.rfl

/-- Conjugation by a general converter `φ` induces a linear equivalence between
`infPreservers n q` and `infPreservers n q'`. -/
noncomputable def infPreserversConjEquiv {n : ℕ} {q q' : ℂ} (hq : q ≠ 0)
    {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hφ : IsGeneralConverter n q q' φ) : infPreservers n q ≃ₗ[ℂ] infPreservers n q' :=
  let e := linearEquivOfIsGeneralConverter hq hφ
  { toFun := fun L ↦ ⟨e.conj L.1, fun Z ↦ by
      have hZ : φ (e.symm Z) = Z := e.apply_symm_apply Z
      have hstep : qPermDeriv q' Z (φ (L.1 (e.symm Z))) =
          qPermDeriv q' (φ (e.symm Z)) (φ (L.1 (e.symm Z))) := by rw [hZ]
      change qPermDeriv q' Z (φ (L.1 (e.symm Z))) = 0
      rw [hstep, ← qPermDeriv_eq_of_isGeneralConverter hφ]; exact L.2 (e.symm Z)⟩
    invFun := fun M ↦ ⟨e.symm.conj M.1, fun X ↦ by
      change qPermDeriv q X (e.symm (M.1 (φ X))) = 0
      rw [qPermDeriv_eq_of_isGeneralConverter hφ,
        show φ (e.symm (M.1 (φ X))) = M.1 (φ X) from e.apply_symm_apply _]
      exact M.2 (φ X)⟩
    map_add' := fun _ _ ↦ Subtype.ext (by simp)
    map_smul' := fun _ _ ↦ Subtype.ext (by simp)
    left_inv := fun _ ↦ Subtype.ext (by ext X; simp)
    right_inv := fun _ ↦ Subtype.ext (by ext Z; simp) }

@[simp]
theorem infPreserversConjEquiv_apply {n : ℕ} {q q' : ℂ} (hq : q ≠ 0)
    {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hφ : IsGeneralConverter n q q' φ) (L : infPreservers n q)
    (Z : Matrix (Fin n) (Fin n) ℂ) :
    ((infPreserversConjEquiv hq hφ L : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)) Z) =
      φ (L.1 ((linearEquivOfIsGeneralConverter hq hφ).symm Z)) := by rfl

/-- Any general converter (`q ≠ 0`) equates `finrank (infPreservers n q)` and
`finrank (infPreservers n q')`. -/
theorem finrank_infPreservers_eq {n : ℕ} {q q' : ℂ} (hq : q ≠ 0)
    {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hφ : IsGeneralConverter n q q' φ) :
    Module.finrank ℂ (infPreservers n q) = Module.finrank ℂ (infPreservers n q') :=
  (infPreserversConjEquiv hq hφ).finrank_eq

end InfinitesimalPreservers

/-! ### 4. Lower bound on determinant infinitesimal preservers (`q = -1`) -/

section DetLowerBound

private lemma prod_coeff_zero_one_eq {ι : Type*} (s : Finset ι) (f g : ι → Polynomial ℂ)
    (h : ∀ i ∈ s, (f i).coeff 0 = (g i).coeff 0 ∧ (f i).coeff 1 = (g i).coeff 1) :
    (∏ i ∈ s, f i).coeff 0 = (∏ i ∈ s, g i).coeff 0 ∧
      (∏ i ∈ s, f i).coeff 1 = (∏ i ∈ s, g i).coeff 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha01 := h a (Finset.mem_insert_self a s)
    have hs01 := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨by rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, ha01.1, hs01.1],
      by rw [coeff_one_mul, coeff_one_mul, ha01.1, ha01.2, hs01.1, hs01.2]⟩

private lemma det_coeff_zero_one_eq {n : ℕ}
    (M₁ M₂ : Matrix (Fin n) (Fin n) (Polynomial ℂ))
    (h : ∀ i j : Fin n, (M₁ i j).coeff 0 = (M₂ i j).coeff 0 ∧
      (M₁ i j).coeff 1 = (M₂ i j).coeff 1) :
    M₁.det.coeff 0 = M₂.det.coeff 0 ∧ M₁.det.coeff 1 = M₂.det.coeff 1 := by
  simp only [Matrix.det_apply, coeff_finset_sum]
  constructor <;>
    (refine Finset.sum_congr rfl fun σ _ ↦ ?_
     simp only [Units.smul_def, zsmul_eq_mul, ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
     exact congrArg (HMul.hMul _) (by
       first
       | exact (prod_coeff_zero_one_eq Finset.univ _ _ fun i _ ↦ h (σ i) i).1
       | exact (prod_coeff_zero_one_eq Finset.univ _ _ fun i _ ↦ h (σ i) i).2))

private lemma qPermDeriv_neg_one_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    qPermDeriv (-1) 1 A = A.trace := by
  rw [qPermDeriv_def, Matrix.trace]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (-1 : ℂ) ^ σ.invLength * ∑ r : Fin n,
        A r (σ r) * ∏ i ∈ Finset.univ.erase r, (1 : Matrix (Fin n) (Fin n) ℂ) i (σ i) =
      if σ = 1 then ∑ r : Fin n, A r r else 0 := fun σ ↦ by
    split_ifs with hσ
    · subst hσ; simp [Matrix.one_apply]
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ ↦ mul_eq_zero_of_right _ ?_)
      obtain ⟨i, hir, his⟩ : ∃ i : Fin n, i ≠ r ∧ σ i ≠ i := by
        by_contra hno; push Not at hno; exact hσ (perm_eq_of_ne_eq σ 1 r hno)
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hir, Finset.mem_univ i⟩)
        (Matrix.one_apply_ne his.symm)
  simp [hterm, Matrix.diag_apply]

/-- Any pair `(A, B)` with `A.trace + B.trace = 0` yields an infinitesimal determinant preserver
`X ↦ A * X + X * B`. -/
theorem trace_add_mem_infPreservers_neg_one {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (htr : A.trace + B.trace = 0) :
    { toFun := fun X : Matrix (Fin n) (Fin n) ℂ ↦ A * X + X * B
      map_add' := fun X Y ↦ by rw [mul_add, add_mul]; abel
      map_smul' := fun c X ↦ by simp [smul_add] } ∈ infPreservers n (-1) := by
  intro X; change qPermDeriv (-1) X (A * X + X * B) = 0
  let CMap : ℂ →+* Polynomial ℂ := Polynomial.C
  let px : Polynomial ℂ := Polynomial.X
  let ML : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
    (1 : Matrix (Fin n) (Fin n) ℂ).map CMap + px • A.map CMap
  let MX : Matrix (Fin n) (Fin n) (Polynomial ℂ) := X.map CMap
  let MR : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
    (1 : Matrix (Fin n) (Fin n) ℂ).map CMap + px • B.map CMap
  have hprod_mat : ML * MX * MR =
      X.map CMap + px • (A * X + X * B).map CMap + px ^ 2 • (A * X * B).map CMap := by
    have hone : (1 : Matrix (Fin n) (Fin n) ℂ).map CMap = 1 := by ext i j; simp [Matrix.one_apply]
    simp only [ML, MX, MR, hone, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul]
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, smul_add, smul_smul, ← pow_two,
      Matrix.map_add CMap CMap.map_add (A * X) (X * B), smul_add]
    abel
  have hentry_main : ∀ i j : Fin n,
      ((ML * MX * MR) i j).coeff 0 =
        ((X.map CMap + px • (A * X + X * B).map CMap) i j).coeff 0 ∧
      ((ML * MX * MR) i j).coeff 1 =
        ((X.map CMap + px • (A * X + X * B).map CMap) i j).coeff 1 := fun i j ↦ by
    rw [hprod_mat]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Polynomial.coeff_add]
    have hsq : ∀ k : ℕ, k ≤ 1 → (px ^ 2 * CMap ((A * X * B) i j)).coeff k = 0 := fun k hk ↦ by
      rw [mul_comm, Polynomial.coeff_C_mul_X_pow]; simp [show k ≠ 2 by omega]
    simp [hsq 0 (by omega), hsq 1 le_rfl]
  have hdet_main := det_coeff_zero_one_eq (ML * MX * MR)
    (X.map CMap + px • (A * X + X * B).map CMap) hentry_main
  have hpoly_det : (X.map CMap + px • (A * X + X * B).map CMap).det =
      qPermPoly (-1) X (A * X + X * B) := by
    rw [qPermPoly, ← Matrix.qPermanent_neg_one_eq_det]; simp [CMap, px]
  have hML_det : ML.det = qPermPoly (-1) 1 A := by
    rw [qPermPoly, ← Matrix.qPermanent_neg_one_eq_det]; simp [ML, CMap, px]
  have hMR_det : MR.det = qPermPoly (-1) 1 B := by
    rw [qPermPoly, ← Matrix.qPermanent_neg_one_eq_det]; simp [MR, CMap, px]
  have hML0 : ML.det.coeff 0 = 1 := by
    rw [hML_det, Polynomial.coeff_zero_eq_eval_zero, qPermPoly_eval]; simp [Matrix.qPermanent_one]
  have hML1 : ML.det.coeff 1 = A.trace := by
    rw [hML_det, qPermPoly_coeff_one, qPermDeriv_neg_one_one]
  have hMR0 : MR.det.coeff 0 = 1 := by
    rw [hMR_det, Polynomial.coeff_zero_eq_eval_zero, qPermPoly_eval]; simp [Matrix.qPermanent_one]
  have hMR1 : MR.det.coeff 1 = B.trace := by
    rw [hMR_det, qPermPoly_coeff_one, qPermDeriv_neg_one_one]
  have hcoeff_prod : (ML * MX * MR).det.coeff 1 = (A.trace + B.trace) * X.det := by
    have hMX_det : MX.det = CMap X.det := (RingHom.map_det CMap X).symm
    rw [Matrix.det_mul, Matrix.det_mul, coeff_one_mul, coeff_one_mul, Polynomial.mul_coeff_zero,
      hMX_det, hML0, hML1, hMR0, hMR1]
    simp [CMap]; ring
  rw [← qPermPoly_coeff_one, ← hpoly_det, ← hdet_main.2, hcoeff_prod, htr, zero_mul]

private lemma eq_scalar_of_commute_all {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℂ)
    (hcomm : ∀ X : Matrix (Fin n) (Fin n) ℂ, A * X = X * A) :
    A = (A 0 0) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hdiag_off : ∀ i j : Fin n, i ≠ j → A i j = 0 := fun i j hij ↦ by
    have hc := congrFun (congrFun (hcomm (Matrix.single j j (1 : ℂ))) i) j
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single j
        (fun k _ hk ↦ by simp [hk.symm]) (fun h ↦ absurd (Finset.mem_univ j) h),
      Finset.sum_eq_zero fun k _ ↦ by simp [hij.symm]] at hc
    simpa using hc
  have hdiag_eq : ∀ i : Fin n, A i i = A 0 0 := fun i ↦ by
    have hc := congrFun (congrFun (hcomm (Matrix.single i (0 : Fin n) (1 : ℂ))) i) 0
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single i
        (fun k _ hk ↦ by simp [hk.symm]) (fun h ↦ absurd (Finset.mem_univ i) h),
      Finset.sum_eq_single (0 : Fin n) (fun k _ hk ↦ by simp [hk.symm])
        (fun h ↦ absurd (Finset.mem_univ (0 : Fin n)) h)] at hc
    simpa using hc
  ext i j; by_cases hij : i = j
  · subst hij; simp [hdiag_eq i]
  · simp [hij, hdiag_off i j hij]

/-- Dimension lower bound `2 * n ^ 2 - 2 ≤ Module.finrank ℂ (infPreservers n (-1))`. -/
theorem finrank_infPreservers_neg_one_ge (n : ℕ) :
    2 * n ^ 2 - 2 ≤ Module.finrank ℂ (infPreservers n (-1)) := by
  by_cases hn : n = 0
  · subst hn; simp
  have : NeZero n := ⟨hn⟩
  let M := Matrix (Fin n) (Fin n) ℂ
  let T : M × M →ₗ[ℂ] ℂ :=
    { toFun := fun p ↦ p.1.trace + p.2.trace
      map_add' := fun p q ↦ by
        rw [Prod.fst_add, Prod.snd_add, Matrix.trace_add, Matrix.trace_add]; ring
      map_smul' := fun c p ↦ by
        rw [Prod.smul_fst, Prod.smul_snd, Matrix.trace_smul, Matrix.trace_smul]
        simp [smul_eq_mul]; ring }
  set K : Submodule ℂ (M × M) := LinearMap.ker T
  let lr : M × M →ₗ[ℂ] Module.End ℂ M :=
    { toFun := fun p ↦
        { toFun := fun X ↦ p.1 * X + X * p.2
          map_add' := fun X Y ↦ by rw [mul_add, add_mul]; abel
          map_smul' := fun c X ↦ by simp [smul_add] }
      map_add' := fun p q ↦ LinearMap.ext fun X ↦ by
        change (p.1 + q.1) * X + X * (p.2 + q.2) = (p.1 * X + X * p.2) + (q.1 * X + X * q.2)
        rw [Matrix.add_mul, Matrix.mul_add]; abel
      map_smul' := fun c p ↦ LinearMap.ext fun X ↦ by
        change (c • p.1) * X + X * (c • p.2) = c • (p.1 * X + X * p.2); simp [smul_add] }
  let Φ : K →ₗ[ℂ] Module.End ℂ M := lr.domRestrict K
  have hK_dim : 2 * n ^ 2 - 1 ≤ Module.finrank ℂ K := by
    have hrk := LinearMap.finrank_range_add_finrank_ker T
    have hMM : Module.finrank ℂ (M × M) = 2 * n ^ 2 := by
      rw [Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]; ring
    have hrg : Module.finrank ℂ (LinearMap.range T) ≤ 1 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_self ℂ)
    have hK_eq : Module.finrank ℂ (LinearMap.ker T) = Module.finrank ℂ K := rfl
    omega
  have hker_dim : Module.finrank ℂ (LinearMap.ker Φ) ≤ 1 := by
    let proj00 : LinearMap.ker Φ →ₗ[ℂ] ℂ :=
      { toFun := fun p ↦ p.1.1.1 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective proj00 := (injective_iff_map_eq_zero _).mpr fun p hp ↦ by
      have hp00 : p.1.1.1 0 0 = 0 := hp
      have hΦp : Φ p = 0 := p.2
      have hcomm1 : p.1.1.1 + p.1.1.2 = 0 := by
        simpa only [Φ, lr, LinearMap.domRestrict_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.zero_apply, mul_one, one_mul] using LinearMap.congr_fun hΦp (1 : M)
      have hB : p.1.1.2 = -p.1.1.1 := eq_neg_of_add_eq_zero_right hcomm1
      have hcomm : ∀ X : M, p.1.1.1 * X = X * p.1.1.1 := fun X ↦ sub_eq_zero.mp (by
        simpa only [Φ, lr, LinearMap.domRestrict_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.zero_apply, hB, mul_neg, sub_eq_add_neg] using LinearMap.congr_fun hΦp X)
      have hA : p.1.1.1 = 0 := by rw [eq_scalar_of_commute_all p.1.1.1 hcomm, hp00, zero_smul]
      have hB0 : p.1.1.2 = 0 := by rw [hB, hA, neg_zero]
      ext <;> simp [hA, hB0]
    exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq (Module.finrank_self ℂ)
  have hrg_le : LinearMap.range Φ ≤ infPreservers n (-1) := by
    rintro _ ⟨⟨⟨A, B⟩, hAB⟩, rfl⟩; exact trace_add_mem_infPreservers_neg_one A B hAB
  have hrg_dim : 2 * n ^ 2 - 2 ≤ Module.finrank ℂ (LinearMap.range Φ) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ; omega
  exact hrg_dim.trans (Submodule.finrank_mono hrg_le)

end DetLowerBound

/-! ### 5. Diagonal rigidity of `infPreservers n q` (`n ≥ 3`, `q ≠ 0`, `q ≠ -1`) -/

section DiagonalRigidity

private noncomputable def singleDerivCoeff {n : ℕ} (q : ℂ) (a b : Fin n)
    (M W : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ a = b),
    q ^ σ.invLength * ∑ r ∈ Finset.univ.erase a,
      W r (σ r) * ∏ i ∈ (Finset.univ.erase r).erase a, M i (σ i)

private lemma qPermDeriv_add_single_eq {n : ℕ} (q x : ℂ) (a b : Fin n)
    (M W : Matrix (Fin n) (Fin n) ℂ) :
    qPermDeriv q (x • Matrix.single a b 1 + M) W =
      x * singleDerivCoeff q a b M W + qPermDeriv q M W := by
  rw [qPermDeriv_def, qPermDeriv_def, singleDerivCoeff]
  have hterm : ∀ σ : Equiv.Perm (Fin n), ∀ r : Fin n,
      W r (σ r) * ∏ i ∈ Finset.univ.erase r, (x • Matrix.single a b (1 : ℂ) + M) i (σ i) =
      (if σ a = b ∧ r ≠ a then
        x * (W r (σ r) * ∏ i ∈ (Finset.univ.erase r).erase a, M i (σ i)) else 0) +
      W r (σ r) * ∏ i ∈ Finset.univ.erase r, M i (σ i) := fun σ r ↦ by
    by_cases hra : r = a
    · subst hra; simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add]
      exact congrArg (HMul.hMul _) (Finset.prod_congr rfl fun i hi ↦ by
        simp [Matrix.single_apply_of_row_ne (Finset.ne_of_mem_erase hi).symm])
    · have ha_mem : a ∈ Finset.univ.erase r :=
        Finset.mem_erase.mpr ⟨Ne.symm hra, Finset.mem_univ a⟩
      have hrest : (∏ i ∈ (Finset.univ.erase r).erase a,
          (x • Matrix.single a b (1 : ℂ) + M) i (σ i)) =
          ∏ i ∈ (Finset.univ.erase r).erase a, M i (σ i) := Finset.prod_congr rfl fun i hi ↦ by
        simp [Matrix.single_apply_of_row_ne (Finset.ne_of_mem_erase hi).symm]
      rw [← Finset.mul_prod_erase _ _ ha_mem,
        ← Finset.mul_prod_erase _ (fun i ↦ M i (σ i)) ha_mem, hrest]
      by_cases hσ : σ a = b
      · simp only [hσ, ne_eq, hra, not_false_eq_true, and_self, ↓reduceIte,
          Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply_same, smul_eq_mul, mul_one]
        ring
      · simp only [hσ, false_and, ↓reduceIte, zero_add, Matrix.add_apply, Matrix.smul_apply,
          Matrix.single_apply_of_col_ne _ _ (Ne.symm hσ), smul_eq_mul, mul_zero]
  have hsum : ∀ σ : Equiv.Perm (Fin n),
      (∑ r : Fin n, W r (σ r) *
        ∏ i ∈ Finset.univ.erase r, (x • Matrix.single a b (1 : ℂ) + M) i (σ i)) =
      (if σ a = b then x * ∑ r ∈ Finset.univ.erase a,
        W r (σ r) * ∏ i ∈ (Finset.univ.erase r).erase a, M i (σ i) else 0) +
      ∑ r : Fin n, W r (σ r) * ∏ i ∈ Finset.univ.erase r, M i (σ i) := fun σ ↦ by
    simp_rw [hterm σ, Finset.sum_add_distrib]; congr 1
    by_cases hσ : σ a = b
    · simp only [hσ, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_ite,
        Finset.sum_const_zero, add_zero]
      exact Finset.sum_congr (by ext r; simp) fun _ _ ↦ rfl
    · simp [hσ]
  refine (Finset.sum_congr rfl fun σ _ ↦ by rw [hsum σ]).trans ?_
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, ← Finset.sum_filter]
  rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun σ _ ↦ by ring

private lemma singleDerivCoeff_quad_zero {n : ℕ} {q : ℂ}
    {L : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)} (hL : L ∈ infPreservers n q)
    (a b : Fin n) (M : Matrix (Fin n) (Fin n) ℂ) :
    singleDerivCoeff q a b M (L (Matrix.single a b 1)) = 0 ∧
      qPermDeriv q M (L (Matrix.single a b 1)) + singleDerivCoeff q a b M (L M) = 0 := by
  let E : Matrix (Fin n) (Fin n) ℂ := Matrix.single a b 1
  let A1 := singleDerivCoeff q a b M (L E)
  let B1 := qPermDeriv q M (L E) + singleDerivCoeff q a b M (L M)
  let C1 := qPermDeriv q M (L M)
  have hP : ∀ x : ℂ, x ^ 2 * A1 + x * B1 + C1 = 0 := fun x ↦ by
    have hx := hL (x • E + M)
    rw [map_add, map_smul, qPermDeriv_add_right, qPermDeriv_smul_right,
      qPermDeriv_add_single_eq, qPermDeriv_add_single_eq] at hx
    linear_combination hx
  exact ⟨(mul_eq_zero.mp (by linear_combination hP 1 + hP (-1) - 2 * hP 0 :
    2 * A1 = 0)).resolve_left (by norm_num),
    (mul_eq_zero.mp (by linear_combination hP 1 - hP (-1) :
    2 * B1 = 0)).resolve_left (by norm_num)⟩

private lemma exists_perm_map_two {n : ℕ} {a c b d : Fin n} (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ π : Equiv.Perm (Fin n), π a = b ∧ π c = d := by
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap a b
  have hτ₁a : τ₁ a = b := Equiv.swap_apply_left a b
  have hτ₁c_ne : τ₁ c ≠ b := fun h ↦ hac (τ₁.injective (hτ₁a.trans h.symm))
  refine ⟨Equiv.swap (τ₁ c) d * τ₁, ?_, by simp⟩
  simp only [Equiv.Perm.mul_apply, hτ₁a]; exact Equiv.swap_apply_of_ne_of_ne hτ₁c_ne.symm hbd

private lemma entry_offdiag_eq_zero {n : ℕ} {q : ℂ} (hq : q ≠ 0)
    {L : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)} (hL : L ∈ infPreservers n q)
    {a b c d : Fin n} (hac : a ≠ c) (hbd : b ≠ d) : (L (Matrix.single a b 1)) c d = 0 := by
  obtain ⟨π, hπa, hπc⟩ := exists_perm_map_two hac hbd
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if i ≠ c ∧ j = π i then 1 else 0
  have h0 := (singleDerivCoeff_quad_zero hL a b M).1
  rw [singleDerivCoeff, Finset.sum_eq_single π (fun σ hσ hσπ ↦ by
    rw [Finset.mem_filter] at hσ; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ ↦ ?_)
    by_cases hrc : r = c
    · subst hrc; obtain ⟨i, hia, hir, hiσ⟩ : ∃ i : Fin n, i ≠ a ∧ i ≠ r ∧ σ i ≠ π i := by
        by_contra hno; push Not at hno
        exact hσπ (perm_eq_of_ne_eq σ π r fun i hir ↦
          if hia : i = a then hia ▸ hσ.2.trans hπa.symm else hno i hia hir)
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hia, Finset.mem_erase.mpr
        ⟨hir, Finset.mem_univ i⟩⟩) (by simp [M, hir, hiσ]), mul_zero]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_erase.mpr
        ⟨Ne.symm hrc, Finset.mem_univ c⟩⟩) (by simp [M]), mul_zero])
    (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ π, hπa⟩) h)] at h0
  rw [Finset.sum_eq_single c (fun r _ hrc_ne ↦ by
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_erase.mpr
      ⟨hrc_ne.symm, Finset.mem_univ c⟩⟩) (by simp [M]), mul_zero])
    (fun h ↦ absurd (Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩) h)] at h0
  have hprod : (∏ i ∈ (Finset.univ.erase c).erase a, M i (π i)) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      simp [M, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)]
  rw [hprod, mul_one, hπc] at h0
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hq)

private lemma invLength_fin3 (σ : Equiv.Perm (Fin 3)) :
    σ.invLength = (if σ 1 < σ 0 then 1 else 0) + (if σ 2 < σ 0 then 1 else 0) +
      (if σ 2 < σ 1 then 1 else 0) := by
  classical
  rw [Equiv.Perm.invLength_def, Finset.inversions_univ]
  let S : Finset (Fin 3 × Fin 3) := {(0, 1), (0, 2), (1, 2)}
  have hfilt : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 < p.2 ∧ σ p.2 < σ p.1) =
      S.filter (fun p ↦ σ p.2 < σ p.1) := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [S, and_comm]
  rw [hfilt, Finset.card_filter]; dsimp [S]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring

private lemma decide_lt_swap {α : Type*} [LinearOrder α] {x y : α} (hxy : x ≠ y) :
    decide (y < x) = !decide (x < y) := by
  by_cases h : x < y
  · simp [h, lt_asymm h]
  · simp [h, lt_of_le_of_ne (not_lt.mp h) hxy.symm]

private def pairInv (σ : Equiv.Perm (Fin 3)) (u v : Fin 3) : ℕ :=
  if decide (u < v) = decide (σ u < σ v) then 0 else 1

private lemma pairInv_symm (σ : Equiv.Perm (Fin 3)) {u v : Fin 3} (huv : u ≠ v) :
    pairInv σ v u = pairInv σ u v := by
  simp only [pairInv, decide_lt_swap huv, decide_lt_swap (σ.injective.ne huv)]
  cases decide (u < v) <;> cases decide (σ u < σ v) <;> rfl

private lemma pairInv_lt_eq (σ : Equiv.Perm (Fin 3)) {u v : Fin 3} (huv : u < v) :
    pairInv σ u v = if σ v < σ u then 1 else 0 := by
  have hne : σ u ≠ σ v := σ.injective.ne huv.ne
  simp only [pairInv, decide_eq_true huv, decide_lt_swap hne.symm]
  by_cases h : σ v < σ u <;> simp [h]

private lemma invLength_fin3_pair (σ : Equiv.Perm (Fin 3)) {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    σ.invLength = pairInv σ i₀ i₁ + pairInv σ i₀ i₂ + pairInv σ i₁ i₂ := by
  rw [invLength_fin3, ← pairInv_lt_eq σ (by decide : (0 : Fin 3) < 1),
    ← pairInv_lt_eq σ (by decide : (0 : Fin 3) < 2),
    ← pairInv_lt_eq σ (by decide : (1 : Fin 3) < 2)]
  have hs10 := pairInv_symm σ (by decide : (1 : Fin 3) ≠ 0)
  have hs20 := pairInv_symm σ (by decide : (2 : Fin 3) ≠ 0)
  have hs21 := pairInv_symm σ (by decide : (2 : Fin 3) ≠ 1)
  fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;>
    try (first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12)
  all_goals simp only [Fin.reduceFinMk, ← hs10, ← hs20, ← hs21]
  all_goals ring

private lemma bool_three_pair_inv (b01 b02 b12 cdb cde cbe : Bool)
    (hb1 : b01 = true → b12 = true → b02 = true) (hb2 : b01 = false → b12 = false → b02 = false)
    (hc1 : cdb = true → cbe = true → cde = true) (hc2 : cdb = false → cbe = false → cde = false) :
    let d (b c : Bool) : ℕ := if b = c then 0 else 1
    let l1 := d b01 cdb + d b02 cde + d b12 cbe
    let l1' := d b01 (!cdb) + d b02 cbe + d b12 cde
    let l2 := d b01 cde + d b02 cdb + d b12 (!cbe)
    let l2' := d b01 cbe + d b02 (!cdb) + d b12 (!cde)
    let l3 := d b01 (!cde) + d b02 (!cbe) + d b12 cdb
    let l3' := d b01 (!cbe) + d b02 (!cde) + d b12 (!cdb)
    l1 + l3 + l2' = l1' + l3' + l2 + 1 ∨ l1' + l3' + l2 = l1 + l3 + l2' + 1 := by
  revert b01 b02 b12 cdb cde cbe; decide

private lemma fin3_three_pair_invLength {i₀ i₁ i₂ jd jb je : Fin 3}
    (hi01 : i₀ ≠ i₁) (hi02 : i₀ ≠ i₂) (hi12 : i₁ ≠ i₂)
    (hjdb : jd ≠ jb) (hjde : jd ≠ je) (hjbe : jb ≠ je)
    {α₁ α₁' α₂ α₂' α₃ α₃' : Equiv.Perm (Fin 3)}
    (h1 : α₁ i₀ = jd ∧ α₁ i₁ = jb ∧ α₁ i₂ = je)
    (h1' : α₁' i₀ = jb ∧ α₁' i₁ = jd ∧ α₁' i₂ = je)
    (h2 : α₂ i₀ = jd ∧ α₂ i₁ = je ∧ α₂ i₂ = jb)
    (h2' : α₂' i₀ = jb ∧ α₂' i₁ = je ∧ α₂' i₂ = jd)
    (h3 : α₃ i₀ = je ∧ α₃ i₁ = jd ∧ α₃ i₂ = jb)
    (h3' : α₃' i₀ = je ∧ α₃' i₁ = jb ∧ α₃' i₂ = jd) :
    α₁.invLength + α₃.invLength + α₂'.invLength =
        α₁'.invLength + α₃'.invLength + α₂.invLength + 1 ∨
      α₁'.invLength + α₃'.invLength + α₂.invLength =
        α₁.invLength + α₃.invLength + α₂'.invLength + 1 := by
  have tr_t : ∀ {x y z : Fin 3}, decide (x < y) = true → decide (y < z) = true →
      decide (x < z) = true := fun h1 h2 ↦
    decide_eq_true (lt_trans (of_decide_eq_true h1) (of_decide_eq_true h2))
  have tr_f : ∀ {x y z : Fin 3}, x ≠ y → y ≠ z → decide (x < y) = false →
      decide (y < z) = false → decide (x < z) = false := fun hxy hyz ha hb ↦
    decide_eq_false (lt_asymm (lt_trans (lt_of_le_of_ne (not_lt.mp (of_decide_eq_false hb))
      hyz.symm) (lt_of_le_of_ne (not_lt.mp (of_decide_eq_false ha)) hxy.symm)))
  rw [invLength_fin3_pair α₁ hi01 hi02 hi12, invLength_fin3_pair α₁' hi01 hi02 hi12,
    invLength_fin3_pair α₂ hi01 hi02 hi12, invLength_fin3_pair α₂' hi01 hi02 hi12,
    invLength_fin3_pair α₃ hi01 hi02 hi12, invLength_fin3_pair α₃' hi01 hi02 hi12]
  simp only [pairInv, h1.1, h1.2.1, h1.2.2, h1'.1, h1'.2.1, h1'.2.2, h2.1, h2.2.1, h2.2.2,
    h2'.1, h2'.2.1, h2'.2.2, h3.1, h3.2.1, h3.2.2, h3'.1, h3'.2.1, h3'.2.2,
    decide_lt_swap hjdb, decide_lt_swap hjde, decide_lt_swap hjbe]
  exact bool_three_pair_inv (decide (i₀ < i₁)) (decide (i₀ < i₂)) (decide (i₁ < i₂))
    (decide (jd < jb)) (decide (jd < je)) (decide (jb < je))
    tr_t (tr_f hi01 hi12) tr_t (tr_f hjdb hjbe)

private lemma row_offdiag_eq_zero_of_perm_pair {n : ℕ} {q : ℂ}
    {L : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)} (hL : L ∈ infPreservers n q)
    (hq0 : q ≠ 0) {a b d y : Fin n} (hay : a ≠ y) (hbd : d ≠ b) (π : Equiv.Perm (Fin n))
    (hπa : π a = d) (hπy : π y = b) :
    q ^ π.invLength * (L (Matrix.single a b 1)) a d +
      q ^ (π * Equiv.swap a y).invLength * (L (Matrix.single y b 1)) y d = 0 := by
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if i ≠ a ∧ j = π i then 1 else 0
  have h1 := (singleDerivCoeff_quad_zero hL a b M).2
  have hderiv : qPermDeriv q M (L (Matrix.single a b 1)) =
      q ^ π.invLength * (L (Matrix.single a b 1)) a d := by
    rw [qPermDeriv_def, Finset.sum_eq_single π (fun σ _ hσπ ↦
      mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ ↦ by
        by_cases hra : r = a
        · subst hra; obtain ⟨i, hir, hiσ⟩ : ∃ i : Fin n, i ≠ r ∧ σ i ≠ π i := by
            by_contra hno; push Not at hno; exact hσπ (perm_eq_of_ne_eq σ π r hno)
          rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hir, Finset.mem_univ i⟩)
            (by simp [M, hir, hiσ]), mul_zero]
        · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hra, Finset.mem_univ a⟩)
            (by simp [M]), mul_zero])) (fun h ↦ absurd (Finset.mem_univ π) h),
      Finset.sum_eq_single a (fun r _ hra ↦ mul_eq_zero_of_right _ (Finset.prod_eq_zero
        (Finset.mem_erase.mpr ⟨hra.symm, Finset.mem_univ a⟩) (by simp [M])))
        (fun h ↦ absurd (Finset.mem_univ a) h),
      Finset.prod_eq_one fun i hi ↦ by simp [M, Finset.ne_of_mem_erase hi]]
    rw [mul_one, hπa]
  let σ' : Equiv.Perm (Fin n) := π * Equiv.swap a y
  have hσ'a : σ' a = b := by simp [σ', hπy]
  have hσ'y : σ' y = d := by simp [σ', hπa]
  have hymem_a : y ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hay.symm, Finset.mem_univ y⟩
  have hsingle : singleDerivCoeff q a b M (L M) = q ^ σ'.invLength * (L M) y d := by
    rw [singleDerivCoeff, Finset.sum_eq_single σ' (fun σ hσ hσσ' ↦ by
      rw [Finset.mem_filter] at hσ
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ ↦ ?_)
      by_cases hry : r = y
      · subst hry; obtain ⟨i, hia, hir, hiσ⟩ : ∃ i : Fin n, i ≠ a ∧ i ≠ r ∧ σ i ≠ σ' i := by
          by_contra hno; push Not at hno; refine hσσ' (perm_eq_of_ne_eq σ σ' r fun i hir ↦ ?_)
          exact if hia : i = a then hia ▸ hσ.2.trans hσ'a.symm else hno i hia hir
        have hσ'i : σ' i = π i := by simp [σ', Equiv.swap_apply_of_ne_of_ne hia hir]
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hia, Finset.mem_erase.mpr
          ⟨hir, Finset.mem_univ i⟩⟩) (by simp [M, hia, hσ'i ▸ hiσ]), mul_zero]
      · have hymem : y ∈ (Finset.univ.erase r).erase a :=
          Finset.mem_erase.mpr ⟨hay.symm, Finset.mem_erase.mpr ⟨Ne.symm hry, Finset.mem_univ y⟩⟩
        by_cases hσy : σ y = π y
        · obtain ⟨i, hia, hir, hiσ⟩ : ∃ i : Fin n, i ≠ a ∧ i ≠ r ∧ σ i ≠ π i := by
            by_contra hno; push Not at hno
            have heq := perm_eq_of_ne_eq σ π r fun i hir ↦ by
              by_cases hia : i = a
              · subst hia; exact absurd (σ.injective (hσ.2.trans (hσy.trans hπy).symm)) hay
              · exact hno i hia hir
            exact hbd (by rw [← hπa, ← congrArg (fun f : Equiv.Perm (Fin n) ↦ f a) heq, hσ.2])
          rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hia, Finset.mem_erase.mpr
            ⟨hir, Finset.mem_univ i⟩⟩) (by simp [M, hia, hiσ]), mul_zero]
        · rw [Finset.prod_eq_zero hymem (by simp [M, hay.symm, hσy]), mul_zero])
      (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ σ', hσ'a⟩) h),
      Finset.sum_eq_single y (fun r _ hry ↦ by
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hay.symm, Finset.mem_erase.mpr
          ⟨hry.symm, Finset.mem_univ y⟩⟩) (by simp [M, hay.symm, hσ'y, hπy, hbd]), mul_zero])
        (fun h ↦ absurd hymem_a h),
      Finset.prod_eq_one fun i hi ↦ by
        have hia := Finset.ne_of_mem_erase hi
        have hiy := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
        simp [M, hia, σ', Equiv.swap_apply_of_ne_of_ne hia hiy]]
    rw [mul_one, hσ'y]
  have hLM_eq : (L M) y d = (L (Matrix.single y b 1)) y d := by
    have hM_sum : M = ∑ i ∈ Finset.univ.erase a, Matrix.single i (π i) (1 : ℂ) := by
      ext i j; rw [Matrix.sum_apply]; by_cases hia : i = a
      · subst hia; simp only [M, Matrix.of_apply, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
        exact (Finset.sum_eq_zero fun k hk ↦
          Matrix.single_apply_of_row_ne (Finset.ne_of_mem_erase hk) _ _ _).symm
      · rw [Finset.sum_eq_single i (fun k _ hki ↦ Matrix.single_apply_of_row_ne hki _ _ _)
          (fun h ↦ absurd (Finset.mem_erase.mpr ⟨hia, Finset.mem_univ i⟩) h)]
        simp [M, hia, Matrix.single_apply, @eq_comm _ j]
    rw [hM_sum, map_sum, Matrix.sum_apply, Finset.sum_eq_single y (fun k hk hky ↦
      entry_offdiag_eq_zero hq0 hL hky (fun h ↦ (Finset.ne_of_mem_erase hk)
        (π.injective (h.trans hπa.symm)))) (fun h ↦ absurd hymem_a h), hπy]
  rw [hderiv, hsingle, hLM_eq] at h1; exact h1

private lemma perm_contiguous_invLength {n : ℕ} (rMap cMap : Fin 3 ↪o Fin n)
    (m : ℕ) (hm : ∀ k : Fin n, k ∈ Set.range rMap ↔ m ≤ (k : ℕ) ∧ (k : ℕ) ≤ m + 2)
    (π₀ : Equiv.Perm (Fin n)) (hπ₀ : ∀ i : Fin 3, π₀ (rMap i) = cMap i)
    (α : Equiv.Perm (Fin 3)) :
    (π₀ * α.viaFintypeEmbedding rMap.toEmbedding).invLength = α.invLength +
      #{ p : Fin n × Fin n | p.1 < p.2 ∧ π₀ p.2 < π₀ p.1 ∧
        ¬ (p.1 ∈ Set.range rMap ∧ p.2 ∈ Set.range rMap) } := by
  classical
  let β := α.viaFintypeEmbedding rMap.toEmbedding; let σ := π₀ * β
  have hβ_r : ∀ i : Fin 3, β (rMap i) = rMap (α i) :=
    Equiv.Perm.viaFintypeEmbedding_apply_image α rMap.toEmbedding
  have hsplit := (Finset.univ.inversions σ).card_filter_add_card_filter_not
    (fun p : Fin n × Fin n ↦ p.1 ∈ Set.range rMap ∧ p.2 ∈ Set.range rMap)
  rw [Equiv.Perm.invLength_def, ← hsplit]; congr 1
  · rw [Equiv.Perm.invLength_def]
    refine (Finset.card_bij (fun (p : Fin 3 × Fin 3) _ ↦ (rMap p.1, rMap p.2))
      (fun p hp ↦ by
        simp only [Finset.inversions_univ, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        refine ⟨⟨rMap.lt_iff_lt.mpr hp.1, ?_⟩, ⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩
        change π₀ (β (rMap p.2)) < π₀ (β (rMap p.1))
        rw [hβ_r, hβ_r, hπ₀, hπ₀, cMap.lt_iff_lt]; exact hp.2)
      (fun _ _ _ _ h ↦ Prod.ext (rMap.injective (Prod.ext_iff.mp h).1)
        (rMap.injective (Prod.ext_iff.mp h).2))
      (fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.inversions_univ, Finset.mem_univ, true_and] at hq
        obtain ⟨⟨hq1, hq2⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hq; rw [← hi, ← hj] at hq1 hq2
        refine ⟨(i, j), ?_, Prod.ext hi hj⟩
        simp only [Finset.inversions_univ, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨rMap.lt_iff_lt.mp hq1, ?_⟩; change π₀ (β (rMap j)) < π₀ (β (rMap i)) at hq2
        rw [hβ_r, hβ_r, hπ₀, hπ₀, cMap.lt_iff_lt] at hq2; exact hq2)).symm
  · have hβ_mem : ∀ x : Fin n, β x ∈ Set.range rMap ↔ x ∈ Set.range rMap := fun x ↦ by
      by_cases hx : x ∈ Set.range rMap
      · rcases hx with ⟨i, rfl⟩; exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ ⟨α i, (hβ_r i).symm⟩⟩
      · rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range α rMap.toEmbedding hx]
    have hβ_lt : ∀ x y : Fin n, ¬ (x ∈ Set.range rMap ∧ y ∈ Set.range rMap) →
        (β x < β y ↔ x < y) := fun x y hxy ↦ by
      by_cases hx : x ∈ Set.range rMap
      · have hy : y ∉ Set.range rMap := fun h ↦ hxy ⟨hx, h⟩
        rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range α rMap.toEmbedding hy]
        have := (hm x).mp hx; have := (hm (β x)).mp ((hβ_mem x).mpr hx)
        have := mt (hm y).mpr hy; change ((β x : ℕ) < (y : ℕ) ↔ (x : ℕ) < (y : ℕ)); omega
      · rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range α rMap.toEmbedding hx]
        by_cases hy : y ∈ Set.range rMap
        · have := (hm y).mp hy; have := (hm (β y)).mp ((hβ_mem y).mpr hy)
          have := mt (hm x).mpr hx; change ((x : ℕ) < (β y : ℕ) ↔ (x : ℕ) < (y : ℕ)); omega
        · rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range α rMap.toEmbedding hy]
    refine Finset.card_bij (fun p _ ↦ (β p.1, β p.2))
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.inversions_univ, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨(hβ_lt p.1 p.2 hp.2).mpr hp.1.1, hp.1.2, by simpa [hβ_mem] using hp.2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (β.injective (Prod.ext_iff.mp h).1)
        (β.injective (Prod.ext_iff.mp h).2))
      (fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(β⁻¹ q.1, β⁻¹ q.2), ?_, by simp⟩
        have hnot : ¬ (β⁻¹ q.1 ∈ Set.range rMap ∧ β⁻¹ q.2 ∈ Set.range rMap) := fun hm' ↦
          hq.2.2 ⟨(hβ_mem _).mpr hm'.1 |>.imp fun i hi ↦ by simpa using hi,
            (hβ_mem _).mpr hm'.2 |>.imp fun i hi ↦ by simpa using hi⟩
        have hlt : β⁻¹ q.1 < β⁻¹ q.2 := by
          rw [← hβ_lt (β⁻¹ q.1) (β⁻¹ q.2) hnot]; simpa using hq.1
        simp only [Finset.mem_filter, Finset.inversions_univ, Finset.mem_univ, true_and]
        exact ⟨⟨hlt, by simpa [σ] using hq.2.1⟩, hnot⟩)

private lemma exists_perm_map_three {n : ℕ} (rMap cMap : Fin 3 ↪o Fin n) :
    ∃ π₀ : Equiv.Perm (Fin n), ∀ i : Fin 3, π₀ (rMap i) = cMap i := by
  let τ₀ := Equiv.swap (rMap 0) (cMap 0)
  let τ₁ := Equiv.swap (τ₀ (rMap 1)) (cMap 1)
  let τ₂ := Equiv.swap (τ₁ (τ₀ (rMap 2))) (cMap 2)
  refine ⟨τ₂ * τ₁ * τ₀, fun i ↦ ?_⟩
  have h10 : τ₀ (rMap 1) ≠ cMap 0 := fun h ↦ absurd (rMap.injective (τ₀.injective
    (h.trans (Equiv.swap_apply_left _ _).symm))) (by decide)
  have h20 : τ₁ (τ₀ (rMap 2)) ≠ cMap 0 := fun h ↦ by
    have h1 : τ₁ (cMap 0) = cMap 0 :=
      Equiv.swap_apply_of_ne_of_ne h10.symm (cMap.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    exact absurd (rMap.injective (τ₀.injective ((τ₁.injective (h.trans h1.symm)).trans
      (Equiv.swap_apply_left _ _).symm))) (by decide)
  have h21 : τ₁ (τ₀ (rMap 2)) ≠ cMap 1 := fun h ↦ absurd (rMap.injective (τ₀.injective
    (τ₁.injective (h.trans (Equiv.swap_apply_left _ _).symm)))) (by decide)
  fin_cases i <;> simp only [Fin.reduceFinMk, Equiv.Perm.mul_apply]
  · rw [show τ₀ (rMap 0) = cMap 0 from Equiv.swap_apply_left _ _,
      Equiv.swap_apply_of_ne_of_ne h10.symm (cMap.injective.ne (by decide : (0 : Fin 3) ≠ 1))]
    exact Equiv.swap_apply_of_ne_of_ne h20.symm (cMap.injective.ne (by decide : (0 : Fin 3) ≠ 2))
  · rw [show τ₁ (τ₀ (rMap 1)) = cMap 1 from Equiv.swap_apply_left _ _]
    exact Equiv.swap_apply_of_ne_of_ne h21.symm (cMap.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  · exact Equiv.swap_apply_left _ _

private lemma eq_zero_of_pow_add_pow_mul_eq_zero {q u : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ -1)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂ + 1 ∨ k₂ = k₁ + 1) (helim : (q ^ k₁ + q ^ k₂) * u = 0) :
    u = 0 := by
  have h1q : 1 + q ≠ 0 := fun h ↦ hq1 (by linear_combination h)
  rcases hk with rfl | rfl <;> rw [pow_succ] at helim
  · exact (mul_eq_zero.mp (by linear_combination helim : q ^ k₂ * (1 + q) * u = 0)).resolve_left
      (mul_ne_zero (pow_ne_zero _ hq0) h1q)
  · exact (mul_eq_zero.mp (by linear_combination helim : q ^ k₁ * (1 + q) * u = 0)).resolve_left
      (mul_ne_zero (pow_ne_zero _ hq0) h1q)

private noncomputable def permFin3 {x₀ x₁ x₂ : Fin 3} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂)
    (h12 : x₁ ≠ x₂) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun k : Fin 3 ↦ if k = 0 then x₀ else if k = 1 then x₁ else x₂) (by
    rw [Fintype.bijective_iff_injective_and_card]; refine ⟨fun x y hxy ↦ ?_, rfl⟩
    fin_cases x <;> fin_cases y <;> simp_all [h01.symm, h02.symm, h12.symm])

private lemma row_offdiag_eq_zero {n : ℕ} (hn : 3 ≤ n) {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ -1)
    {L : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)} (hL : L ∈ infPreservers n q)
    {a b d : Fin n} (hbd : d ≠ b) : (L (Matrix.single a b 1)) a d = 0 := by
  let m : ℕ := if (a : ℕ) + 2 < n then (a : ℕ) else n - 3
  have hm_lt : m + 2 < n := by dsimp [m]; split_ifs <;> omega
  have ha_in : m ≤ (a : ℕ) ∧ (a : ℕ) ≤ m + 2 := by
    dsimp [m]; have := Fin.is_lt a; split_ifs <;> omega
  let rMap : Fin 3 ↪o Fin n :=
    { toFun := fun i ↦ ⟨m + (i : ℕ), by omega⟩
      inj' := fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)
      map_rel_iff' := fun {i j} ↦ by
        change m + (i : ℕ) ≤ m + (j : ℕ) ↔ (i : ℕ) ≤ (j : ℕ); omega }
  have hm_range : ∀ k : Fin n, k ∈ Set.range rMap ↔ m ≤ (k : ℕ) ∧ (k : ℕ) ≤ m + 2 := fun k ↦
    ⟨fun ⟨i, hi⟩ ↦ by subst hi; have := Fin.is_lt i; change m ≤ m + ↑i ∧ m + ↑i ≤ m + 2; omega,
     fun hk ↦ ⟨⟨(k : ℕ) - m, by omega⟩, Fin.ext (by change m + ((k : ℕ) - m) = ↑k; omega)⟩⟩
  obtain ⟨e, heb, hed⟩ : ∃ e : Fin n, e ≠ b ∧ e ≠ d := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by
      have hcard : ({b, d} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega : 0 < (Finset.univ \ ({b, d} : Finset (Fin n))).card)
    exact ⟨e, by simpa using he⟩
  let Scol : Finset (Fin n) := {d, b, e}
  let cMap : Fin 3 ↪o Fin n := Scol.orderEmbOfFin (by
    rw [Finset.card_insert_of_notMem (by simp [hbd, hed.symm]),
      Finset.card_insert_of_notMem (by simp [heb.symm]), Finset.card_singleton])
  have hc_range : Set.range cMap = (Scol : Set (Fin n)) := Finset.range_orderEmbOfFin _ _
  obtain ⟨jd, hjd⟩ : d ∈ Set.range cMap := by rw [hc_range]; simp [Scol]
  obtain ⟨jb, hjb⟩ : b ∈ Set.range cMap := by rw [hc_range]; simp [Scol]
  obtain ⟨je, hje⟩ : e ∈ Set.range cMap := by rw [hc_range]; simp [Scol]
  let i₀ : Fin 3 := ⟨(a : ℕ) - m, by omega⟩
  have hi₀ : rMap i₀ = a := Fin.ext (by change m + ((a : ℕ) - m) = (a : ℕ); omega)
  let i₁ : Fin 3 := i₀ + 1; let i₂ : Fin 3 := i₀ + 2
  have hi₀₁ : i₀ ≠ i₁ := (by decide : ∀ x : Fin 3, x ≠ x + 1) i₀
  have hi₀₂ : i₀ ≠ i₂ := (by decide : ∀ x : Fin 3, x ≠ x + 2) i₀
  have hi₁₂ : i₁ ≠ i₂ := (by decide : ∀ x : Fin 3, x + 1 ≠ x + 2) i₀
  have hjd_jb : jd ≠ jb := fun h ↦ hbd (hjd.symm.trans (congrArg cMap h |>.trans hjb))
  have hjd_je : jd ≠ je := fun h ↦ hed.symm (hjd.symm.trans (congrArg cMap h |>.trans hje))
  have hjb_je : jb ≠ je := fun h ↦ heb.symm (hjb.symm.trans (congrArg cMap h |>.trans hje))
  let f_r := permFin3 hi₀₁ hi₀₂ hi₁₂; let f_c := permFin3 hjd_jb hjd_je hjb_je
  have hfr : f_r 0 = i₀ ∧ f_r 1 = i₁ ∧ f_r 2 = i₂ := ⟨rfl, rfl, rfl⟩
  have hfc : f_c 0 = jd ∧ f_c 1 = jb ∧ f_c 2 = je := ⟨rfl, rfl, rfl⟩
  obtain ⟨π₀, hπ₀⟩ := exists_perm_map_three rMap cMap
  let permOf (α : Equiv.Perm (Fin 3)) := π₀ * α.viaFintypeEmbedding rMap.toEmbedding
  have hpermOf_apply : ∀ (α : Equiv.Perm (Fin 3)) (i : Fin 3),
      permOf α (rMap i) = cMap (α i) := fun α i ↦ by
    change π₀ ((α.viaFintypeEmbedding rMap.toEmbedding) (rMap.toEmbedding i)) = cMap (α i)
    rw [Equiv.Perm.viaFintypeEmbedding_apply_image]; change π₀ (rMap (α i)) = cMap (α i); rw [hπ₀]
  let y := rMap i₁; let z := rMap i₂
  have hay : a ≠ y := by rw [← hi₀]; exact fun h ↦ hi₀₁ (rMap.injective h)
  have haz : a ≠ z := by rw [← hi₀]; exact fun h ↦ hi₀₂ (rMap.injective h)
  have hyz : y ≠ z := fun h ↦ hi₁₂ (rMap.injective h)
  let α₁ := f_c * f_r⁻¹; let α₁' := α₁ * Equiv.swap i₀ i₁
  let α₂ := f_c * Equiv.swap 1 2 * f_r⁻¹; let α₂' := α₂ * Equiv.swap i₀ i₂
  let α₃ := f_c * (Equiv.swap 0 2 * Equiv.swap 1 2) * f_r⁻¹; let α₃' := α₃ * Equiv.swap i₁ i₂
  have hswap_gen : ∀ (α : Equiv.Perm (Fin 3)) (u v : Fin 3),
      permOf α * Equiv.swap (rMap u) (rMap v) = permOf (α * Equiv.swap u v) := fun α u v ↦ by
    ext x; by_cases hx : x ∈ Set.range rMap
    · rcases hx with ⟨i, rfl⟩; rw [Equiv.Perm.mul_apply, hpermOf_apply]
      by_cases hiu : i = u
      · subst hiu; simp [hpermOf_apply]
      · by_cases hiv : i = v
        · subst hiv; simp [hpermOf_apply]
        · rw [Equiv.swap_apply_of_ne_of_ne (rMap.injective.ne hiu) (rMap.injective.ne hiv),
            hpermOf_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hiu hiv]
    · simp [permOf, Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx ⟨u, h.symm⟩)
        (fun h ↦ hx ⟨v, h.symm⟩), Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hx]
  have hs_fix : Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have hα₁_vals : α₁ i₀ = jd ∧ α₁ i₁ = jb ∧ α₁ i₂ = je := by
    simp [α₁, ← hfr.1, ← hfr.2.1, ← hfr.2.2, hfc.1, hfc.2.1, hfc.2.2]
  have hα₁'_vals : α₁' i₀ = jb ∧ α₁' i₁ = jd ∧ α₁' i₂ = je := by
    simp [α₁', Equiv.swap_apply_of_ne_of_ne hi₀₂.symm hi₁₂.symm, hα₁_vals]
  have hα₂_vals : α₂ i₀ = jd ∧ α₂ i₁ = je ∧ α₂ i₂ = jb := by
    simp [α₂, ← hfr.1, ← hfr.2.1, ← hfr.2.2, hs_fix.1, hfc.1, hfc.2.1, hfc.2.2]
  have hα₂'_vals : α₂' i₀ = jb ∧ α₂' i₁ = je ∧ α₂' i₂ = jd := by
    simp [α₂', Equiv.swap_apply_of_ne_of_ne hi₀₁.symm hi₁₂, hα₂_vals]
  have hα₃_vals : α₃ i₀ = je ∧ α₃ i₁ = jd ∧ α₃ i₂ = jb := by
    simp [α₃, ← hfr.1, ← hfr.2.1, ← hfr.2.2, hs_fix.1, hs_fix.2, hfc.1, hfc.2.1, hfc.2.2]
  have hα₃'_vals : α₃' i₀ = je ∧ α₃' i₁ = jb ∧ α₃' i₂ = jd := by
    simp [α₃', Equiv.swap_apply_of_ne_of_ne hi₀₁ hi₀₂, hα₃_vals]
  have eq1 := row_offdiag_eq_zero_of_perm_pair hL hq0 hay hbd (permOf α₁)
    (by rw [← hi₀, hpermOf_apply, hα₁_vals.1, hjd]) (by rw [hpermOf_apply, hα₁_vals.2.1, hjb])
  have eq2 := row_offdiag_eq_zero_of_perm_pair hL hq0 haz hbd (permOf α₂)
    (by rw [← hi₀, hpermOf_apply, hα₂_vals.1, hjd]) (by rw [hpermOf_apply, hα₂_vals.2.2, hjb])
  have eq3 := row_offdiag_eq_zero_of_perm_pair hL hq0 hyz hbd (permOf α₃)
    (by rw [hpermOf_apply, hα₃_vals.2.1, hjd]) (by rw [hpermOf_apply, hα₃_vals.2.2, hjb])
  rw [show permOf α₁ * Equiv.swap a y = permOf α₁' from hi₀ ▸ hswap_gen α₁ i₀ i₁] at eq1
  rw [show permOf α₂ * Equiv.swap a z = permOf α₂' from hi₀ ▸ hswap_gen α₂ i₀ i₂] at eq2
  rw [hswap_gen α₃ i₁ i₂] at eq3
  let u := (L (Matrix.single a b 1)) a d; let v := (L (Matrix.single y b 1)) y d
  let w := (L (Matrix.single z b 1)) z d
  change q ^ (permOf α₁).invLength * u + q ^ (permOf α₁').invLength * v = 0 at eq1
  change q ^ (permOf α₂).invLength * u + q ^ (permOf α₂').invLength * w = 0 at eq2
  change q ^ (permOf α₃).invLength * v + q ^ (permOf α₃').invLength * w = 0 at eq3
  have helim : (q ^ ((permOf α₁).invLength + (permOf α₃).invLength + (permOf α₂').invLength) +
      q ^ ((permOf α₁').invLength + (permOf α₃').invLength + (permOf α₂).invLength)) * u = 0 := by
    simp only [pow_add]
    linear_combination q ^ (permOf α₃).invLength * q ^ (permOf α₂').invLength * eq1 +
      (-(q ^ (permOf α₁').invLength * q ^ (permOf α₂').invLength) * eq3) +
      q ^ (permOf α₁').invLength * q ^ (permOf α₃').invLength * eq2
  have hinv := fin3_three_pair_invLength hi₀₁ hi₀₂ hi₁₂ hjd_jb hjd_je hjb_je
    hα₁_vals hα₁'_vals hα₂_vals hα₂'_vals hα₃_vals hα₃'_vals
  have hC : ∀ α : Equiv.Perm (Fin 3), (permOf α).invLength = α.invLength +
      #{ p : Fin n × Fin n | p.1 < p.2 ∧ π₀ p.2 < π₀ p.1 ∧
        ¬ (p.1 ∈ Set.range rMap ∧ p.2 ∈ Set.range rMap) } :=
    fun α ↦ perm_contiguous_invLength rMap cMap m hm_range π₀ hπ₀ α
  refine eq_zero_of_pow_add_pow_mul_eq_zero hq0 hq1 ?_ helim
  rcases hinv with hplus | hminus <;> [left; right] <;> rw [hC, hC, hC, hC, hC, hC] <;> omega

private lemma col_offdiag_eq_zero {n : ℕ} (hn : 3 ≤ n) {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ -1)
    {L : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)} (hL : L ∈ infPreservers n q)
    {a b c : Fin n} (hac : c ≠ a) : (L (Matrix.single a b 1)) c b = 0 := by
  let L' : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ) :=
    { toFun := fun X ↦ (L Xᵀ)ᵀ
      map_add' := fun X Y ↦ by simp [Matrix.transpose_add]
      map_smul' := fun s X ↦ by simp [Matrix.transpose_smul] }
  have hL' : L' ∈ infPreservers n q := fun X ↦ by
    change qPermDeriv q X (L Xᵀ)ᵀ = 0
    rw [← qPermDeriv_transpose q X (L Xᵀ)ᵀ, Matrix.transpose_transpose]; exact hL Xᵀ
  have htr : (Matrix.single b a (1 : ℂ))ᵀ = Matrix.single a b (1 : ℂ) := by
    ext i j; simp [Matrix.single_apply, and_comm]
  simpa [L', htr] using row_offdiag_eq_zero hn hq0 hq1 hL' (a := b) (b := a) (d := c) hac

/-- The linear endomorphism `X ↦ Λ ⊙ X` of entrywise Hadamard multiplication by `Λ`. -/
def hadamardEnd {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℂ) :
    Module.End ℂ (Matrix (Fin n) (Fin n) ℂ) where
  toFun X := Λ ⊙ X
  map_add' X Y := by ext i j; simp [mul_add]
  map_smul' c X := by ext i j; simp; ring

theorem hadamardEnd_def {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℂ) :
    hadamardEnd Λ =
      { toFun := fun X ↦ Λ ⊙ X
        map_add' := fun X Y ↦ by ext i j; simp [mul_add]
        map_smul' := fun c X ↦ by ext i j; simp; ring } := by rfl

@[simp]
theorem hadamardEnd_apply {n : ℕ} (Λ X : Matrix (Fin n) (Fin n) ℂ) :
    hadamardEnd Λ X = Λ ⊙ X := by rfl

/-- Every matrix `Λ` with vanishing `σ`-traces defines an infinitesimal `q`-permanent preserver
`X ↦ Λ ⊙ X` for all `q : ℂ`. -/
theorem hadamardEnd_mem_infPreservers {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℂ)
    (hΛ : ∀ σ : Equiv.Perm (Fin n), σTrace σ Λ = 0) (q : ℂ) :
    hadamardEnd Λ ∈ infPreservers n q := by
  intro X; rw [hadamardEnd_apply, qPermDeriv_def]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hsum : (∑ r : Fin n, (Λ ⊙ X) r (σ r) * ∏ i ∈ Finset.univ.erase r, X i (σ i)) =
      σTrace σ Λ * diagProd σ X := by
    rw [σTrace_def, diagProd_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Matrix.hadamard_apply, mul_assoc, Finset.mul_prod_erase Finset.univ (fun i ↦ X i (σ i))
        (Finset.mem_univ r)]
  rw [hsum, hΛ σ, zero_mul, mul_zero]

/-- Diagonal rigidity: for `n ≥ 3` and `q ∉ {-1, 0}`, every `L ∈ infPreservers n q` is entrywise
multiplication by a matrix `Λ` whose `σ`-traces all vanish. -/
theorem mem_infPreservers_eq_hadamardEnd {n : ℕ} (hn : 3 ≤ n) {q : ℂ} (hq0 : q ≠ 0)
    (hq1 : q ≠ -1) {L : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)} (hL : L ∈ infPreservers n q) :
    ∃ Λ : Matrix (Fin n) (Fin n) ℂ,
      L = hadamardEnd Λ ∧ ∀ σ : Equiv.Perm (Fin n), σTrace σ Λ = 0 := by
  let Λ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b ↦ (L (Matrix.single a b 1)) a b
  have hsingle : ∀ a b : Fin n, L (Matrix.single a b 1) = Λ a b • Matrix.single a b 1 := by
    intro a b; ext c d; rw [Matrix.smul_apply, smul_eq_mul]
    by_cases hca : c = a <;> by_cases hdb : d = b
    · subst hca hdb; simp [Λ]
    · rw [Matrix.single_apply_of_col_ne a c (Ne.symm hdb), mul_zero, hca]
      exact row_offdiag_eq_zero hn hq0 hq1 hL hdb
    · rw [Matrix.single_apply_of_row_ne (Ne.symm hca), mul_zero, hdb]
      exact col_offdiag_eq_zero hn hq0 hq1 hL hca
    · rw [Matrix.single_apply_of_row_ne (Ne.symm hca), mul_zero]
      exact entry_offdiag_eq_zero hq0 hL (Ne.symm hca) (Ne.symm hdb)
  have hL_eq : L = hadamardEnd Λ := by
    ext X c d
    have hX' : X = ∑ a : Fin n, ∑ b : Fin n, X a b • Matrix.single a b (1 : ℂ) :=
      (Matrix.matrix_eq_sum_single X).trans (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ext i j; simp [Matrix.single_apply])
    conv_lhs => rw [hX']
    simp only [map_sum, map_smul, hsingle, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single c (fun a _ hac ↦ Finset.sum_eq_zero fun b _ ↦ by
        simp [Matrix.single_apply_of_row_ne hac]) (fun h ↦ absurd (Finset.mem_univ c) h),
      Finset.sum_eq_single d (fun b _ hbd ↦ by simp [Matrix.single_apply_of_col_ne c c hbd])
        (fun h ↦ absurd (Finset.mem_univ d) h)]
    simp [mul_comm]
  refine ⟨Λ, hL_eq, fun σ ↦ ?_⟩
  have hderiv : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      (∑ τ : Equiv.Perm (Fin n), (q ^ τ.invLength * σTrace τ Λ) * diagProd τ X) = 0 := fun X ↦ by
    have hLX := hL X; rw [hL_eq, hadamardEnd_apply, qPermDeriv_def] at hLX
    refine Eq.trans (Finset.sum_congr rfl fun τ _ ↦ ?_) hLX
    rw [mul_assoc]; congr 1; rw [σTrace_def, diagProd_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Matrix.hadamard_apply, mul_assoc,
        Finset.mul_prod_erase Finset.univ (fun i ↦ X i (τ i)) (Finset.mem_univ r)]
  exact (mul_eq_zero.mp (eq_zero_of_sum_diagProd_eq_zero _ hderiv σ)).resolve_left
    (pow_ne_zero _ hq0)

/-- Dimension upper bound `Module.finrank ℂ (infPreservers n q) ≤ n ^ 2` for `n ≥ 3`,
`q ∉ {-1, 0}`. -/
theorem finrank_infPreservers_le {n : ℕ} (hn : 3 ≤ n) {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ -1) :
    Module.finrank ℂ (infPreservers n q) ≤ n ^ 2 := by
  let extract : infPreservers n q →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun L ↦ Matrix.of fun a b ↦ (L.1 (Matrix.single a b 1)) a b
      map_add' := fun _ _ ↦ by ext a b; simp
      map_smul' := fun _ _ ↦ by ext a b; simp }
  have hinj : Function.Injective extract := (injective_iff_map_eq_zero _).mpr fun L hL ↦ by
    obtain ⟨Λ, hL_eq, _⟩ := mem_infPreservers_eq_hadamardEnd hn hq0 hq1 L.2
    have hΛ0 : Λ = 0 := by
      ext a b; simpa [extract, hL_eq] using congrFun (congrFun hL a) b
    exact Subtype.ext (by ext X; simp [hL_eq, hΛ0])
  calc Module.finrank ℂ (infPreservers n q)
      ≤ Module.finrank ℂ (Matrix (Fin n) (Fin n) ℂ) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = n ^ 2 := by rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]; ring

/-- For `n ≥ 3` and `q ∉ {-1, 0}`, `infPreservers n q = infPreservers n 1`. -/
theorem infPreservers_eq_one {n : ℕ} (hn : 3 ≤ n) {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ -1) :
    infPreservers n q = infPreservers n 1 := by
  ext L; constructor
  · intro hL; obtain ⟨_, rfl, hσ⟩ := mem_infPreservers_eq_hadamardEnd hn hq0 hq1 hL
    exact hadamardEnd_mem_infPreservers _ hσ 1
  · intro hL
    obtain ⟨_, rfl, hσ⟩ := mem_infPreservers_eq_hadamardEnd hn one_ne_zero (by norm_num) hL
    exact hadamardEnd_mem_infPreservers _ hσ q

end DiagonalRigidity

/-! ### 6. Repaired impossibility theorems for `n ≥ 3` -/

section MainImpossibility

/-- For `n ≥ 3` and `q ∉ {-1, 0}`, no linear transformation converts `Per_q` to `det`. -/
theorem not_detConverter_of_three_le {n : ℕ} (hn : 3 ≤ n) {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ -1) :
    (¬ ∃ φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ,
      ∀ X, X.qPermanent q = (φ X).det) ∧
      ¬ ∃ φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ,
        IsDetConverter n q φ := by
  have h1 : ¬ ∃ φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ,
      ∀ X, X.qPermanent q = (φ X).det := by
    rintro ⟨φ, hφ⟩
    have hgen : IsGeneralConverter n q (-1) φ := (isGeneralConverter_iff _ _ _ _).mpr fun X ↦
      (hφ X).trans (Matrix.qPermanent_neg_one_eq_det _).symm
    have heq := finrank_infPreservers_eq hq0 hgen
    have hle := finrank_infPreservers_le hn hq0 hq1
    have hge := finrank_infPreservers_neg_one_ge n
    have hlt : n ^ 2 + 2 < 2 * n ^ 2 := by nlinarith
    omega
  exact ⟨h1, fun ⟨φ, hφ⟩ ↦ h1 ⟨φ, ((isDetConverter_iff _ _ _).mp hφ).2⟩⟩

private lemma trace_zero_row_col_sep {n : ℕ} {a₁ b₁ a₂ b₂ : Fin n} (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    ∃ Λ : Matrix (Fin n) (Fin n) ℂ,
      (∀ σ : Equiv.Perm (Fin n), σTrace σ Λ = 0) ∧ Λ a₁ b₁ = 1 ∧ Λ a₂ b₂ = -1 := by
  by_cases ha : a₁ = a₂
  · have hb : b₁ ≠ b₂ := fun h ↦ hne (Prod.ext ha h)
    let Λ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun _ j ↦ if j = b₁ then 1 else if j = b₂ then -1 else 0
    refine ⟨Λ, fun σ ↦ ?_, by simp [Λ], by simp [Λ, hb.symm]⟩
    rw [σTrace_def]; exact (Fintype.sum_equiv σ _ _ fun _ ↦ rfl).trans (by
      simp [Finset.sum_ite, Finset.filter_eq', Finset.mem_univ, hb.symm])
  · let Λ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i _ ↦ if i = a₁ then 1 else if i = a₂ then -1 else 0
    refine ⟨Λ, fun σ ↦ ?_, by simp [Λ], by simp [Λ, Ne.symm ha]⟩
    simp [σTrace_def, Λ, Finset.sum_ite, Finset.filter_eq', Finset.mem_univ, Ne.symm ha]

private lemma qPermanent_one_sum_single {n : ℕ} (p : Fin n → Fin n × Fin n)
    (hp : Function.Injective p) (c : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M = ∑ i : Fin n, c i • Matrix.single (p i).1 (p i).2 1)
    (hne0 : M.qPermanent 1 ≠ 0) : M.qPermanent 1 = ∏ i : Fin n, c i := by
  classical
  have hM_entry : ∀ r k : Fin n, (M r k = 0 ∧ (r, k) ∉ Finset.univ.image p) ∨
      (∃ i : Fin n, p i = (r, k) ∧ M r k = c i) := fun r k ↦ by
    rw [hM, Matrix.sum_apply]
    by_cases hmem : (r, k) ∈ Finset.univ.image p
    · right; rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩; refine ⟨i, hi, ?_⟩
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        simp [show ¬ ((p j).1 = r ∧ (p j).2 = k) from
          fun h ↦ hji (hp ((Prod.ext h.1 h.2).trans hi.symm))])
        (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [hi]
    · left; refine ⟨Finset.sum_eq_zero fun i _ ↦ ?_, hmem⟩
      simp [show ¬ ((p i).1 = r ∧ (p i).2 = k) from
        fun h ↦ hmem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Prod.ext h.1 h.2⟩)]
  rw [Matrix.qPermanent_def] at hne0
  obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
  simp only [one_pow, one_mul] at hτ
  let S : Finset (Fin n × Fin n) := Finset.univ.image p
  have hS_card : S.card = n := (Finset.card_image_of_injective _ hp).trans (Finset.card_fin n)
  have hτ_mem : ∀ r : Fin n, (r, τ r) ∈ S := fun r ↦ by
    rcases hM_entry r (τ r) with ⟨h0, _⟩ | ⟨i, hi, _⟩
    · exact absurd h0 fun h ↦ hτ (Finset.prod_eq_zero (Finset.mem_univ r) h)
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
  have hbij_S : Finset.univ.image (fun r : Fin n ↦ (r, τ r)) = S := by
    have hL : (Finset.univ.image (fun r : Fin n ↦ (r, τ r))).card = n := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1), Finset.card_fin]
    exact Finset.eq_of_subset_of_card_le
      (fun _ hq ↦ by rcases Finset.mem_image.mp hq with ⟨r, _, rfl⟩; exact hτ_mem r) (by omega)
  have hq1 : M.qPermanent 1 = ∏ r : Fin n, M r (τ r) := by
    rw [Matrix.qPermanent_def, Finset.sum_eq_single τ (fun ν _ hν ↦ by
      by_contra hnz; refine hν (Equiv.Perm.ext fun r ↦ ?_)
      have hfac : M r (ν r) ≠ 0 := fun h0 ↦ hnz (mul_eq_zero_of_right _
        (Finset.prod_eq_zero (f := fun i ↦ M i (ν i)) (Finset.mem_univ r) h0))
      have hmem : (r, ν r) ∈ Finset.univ.image (fun r' : Fin n ↦ (r', τ r')) := by
        rw [hbij_S]; rcases hM_entry r (ν r) with ⟨h0, _⟩ | ⟨i, hi, _⟩
        · exact absurd h0 hfac
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
      rcases Finset.mem_image.mp hmem with ⟨r', -, hr'⟩
      have hr_eq : r' = r := (Prod.ext_iff.mp hr').1
      subst hr_eq; exact (Prod.ext_iff.mp hr').2.symm) (fun h ↦ absurd (Finset.mem_univ τ) h)]
    simp
  have hex_i : ∀ r : Fin n, ∃! i : Fin n, p i = (r, τ r) := fun r ↦ by
    rcases Finset.mem_image.mp (hτ_mem r) with ⟨i, _, hi⟩
    exact ⟨i, hi, fun i' hi' ↦ hp (hi'.trans hi.symm)⟩
  rw [hq1]
  refine Finset.prod_bij (fun r _ ↦ Classical.choose (hex_i r)) (fun _ _ ↦ Finset.mem_univ _)
    (fun r₁ _ r₂ _ h ↦ by
      have h1 := (Classical.choose_spec (hex_i r₁)).1
      have h2 := (Classical.choose_spec (hex_i r₂)).1
      rw [h] at h1; exact (Prod.ext_iff.mp (h1.symm.trans h2)).1)
    (fun i _ ↦ by
      have hm : p i ∈ Finset.univ.image (fun r : Fin n ↦ (r, τ r)) :=
        hbij_S ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      rcases Finset.mem_image.mp hm with ⟨r, _, hr⟩
      exact ⟨r, Finset.mem_univ r, ((Classical.choose_spec (hex_i r)).2 i hr.symm).symm⟩)
    (fun r _ ↦ by
      rcases hM_entry r (τ r) with ⟨_, hnot⟩ | ⟨i, hi, heq⟩
      · exact absurd (hτ_mem r) hnot
      · rw [heq, (Classical.choose_spec (hex_i r)).2 i hi])

private lemma converter_maps_single_to_single {n : ℕ} (hn : 3 ≤ n) {q : ℂ} (hq0 : q ≠ 0)
    (hqm1 : q ≠ -1) {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hgen : IsGeneralConverter n q 1 φ) :
    ∃ (π : Fin n × Fin n → Fin n × Fin n) (c : Fin n × Fin n → ℂ),
      (∀ p, c p ≠ 0) ∧ Function.Injective π ∧
      ∀ p, φ (Matrix.single p.1 p.2 1) = c p • Matrix.single (π p).1 (π p).2 1 := by
  let e := linearEquivOfIsGeneralConverter hq0 hgen
  have hconj_mem : ∀ Λ : Matrix (Fin n) (Fin n) ℂ,
      (∀ σ : Equiv.Perm (Fin n), σTrace σ Λ = 0) →
      ∃ Λ' : Matrix (Fin n) (Fin n) ℂ,
        ∀ X : Matrix (Fin n) (Fin n) ℂ, Λ ⊙ φ X = φ (Λ' ⊙ X) := fun Λ hΛ ↦ by
    let L' := (infPreserversConjEquiv hq0 hgen).symm
      ⟨hadamardEnd Λ, hadamardEnd_mem_infPreservers Λ hΛ 1⟩
    obtain ⟨Λ', hL'_eq, _⟩ := mem_infPreservers_eq_hadamardEnd hn hq0 hqm1 L'.2
    refine ⟨Λ', fun X ↦ ?_⟩
    simpa [e, show e (L'.1 X) = hadamardEnd Λ (φ X) from e.apply_symm_apply _] using
      congrArg (fun T ↦ e ((T : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)) X)) hL'_eq
  have hunit_supp : ∀ p : Fin n × Fin n, ∃ q' : Fin n × Fin n, ∃ c : ℂ, c ≠ 0 ∧
      φ (Matrix.single p.1 p.2 1) = c • Matrix.single q'.1 q'.2 1 := by
    rintro ⟨i, j⟩
    have hne0 : φ (Matrix.single i j 1) ≠ 0 := fun h0 ↦ by
      have heq : Matrix.single i j (1 : ℂ) = 0 :=
        (injective_of_isGeneralConverter hq0 hgen) (by simp [h0])
      simpa using congrFun (congrFun heq i) j
    obtain ⟨a₁, b₁, hab₁⟩ : ∃ a b : Fin n, φ (Matrix.single i j 1) a b ≠ 0 := by
      by_contra hno; push Not at hno; exact hne0 (Matrix.ext hno)
    have huniq : ∀ a₂ b₂ : Fin n, φ (Matrix.single i j 1) a₂ b₂ ≠ 0 → (a₂, b₂) = (a₁, b₁) := by
      intro a₂ b₂ hab₂; by_contra hne
      obtain ⟨Λ, hΛ, hΛ2, hΛ1⟩ := trace_zero_row_col_sep hne
      obtain ⟨Λ', hΛ'⟩ := hconj_mem Λ hΛ
      have hE := hΛ' (Matrix.single i j 1)
      rw [show Λ' ⊙ Matrix.single i j (1 : ℂ) = Λ' i j • Matrix.single i j 1 from by
        ext u v; by_cases hu : i = u <;> by_cases hv : j = v <;> simp [hu, hv], map_smul] at hE
      have he1 := congrFun (congrFun hE a₁) b₁; have he2 := congrFun (congrFun hE a₂) b₂
      simp only [Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul, hΛ1, hΛ2] at he1 he2
      have hc1 : Λ' i j = -1 := (mul_right_cancel₀ hab₁ (by linear_combination he1)).symm
      have hc2 : Λ' i j = 1 := (mul_right_cancel₀ hab₂ (by linear_combination he2)).symm
      norm_num [hc1] at hc2
    refine ⟨(a₁, b₁), φ (Matrix.single i j 1) a₁ b₁, hab₁, ?_⟩; ext a b
    by_cases hab : a = a₁ ∧ b = b₁
    · rcases hab with ⟨rfl, rfl⟩; simp
    · have h0 : φ (Matrix.single i j 1) a b = 0 := by
        by_contra hnz; exact hab (Prod.ext_iff.mp (huniq a b hnz))
      simp [h0, show ¬ (a₁ = a ∧ b₁ = b) from fun h ↦ hab ⟨h.1.symm, h.2.symm⟩]
  choose π c hc_ne hc_eq using hunit_supp
  refine ⟨π, c, hc_ne, fun p₁ p₂ hp ↦ ?_, hc_eq⟩
  have hdiff : φ (c p₂ • Matrix.single p₁.1 p₁.2 1 - c p₁ • Matrix.single p₂.1 p₂.2 1) = 0 := by
    rw [map_sub, map_smul, map_smul, hc_eq p₁, hc_eq p₂, hp]; ext a b; simp; ring
  have hlin : c p₂ • Matrix.single p₁.1 p₁.2 (1 : ℂ) - c p₁ • Matrix.single p₂.1 p₂.2 1 = 0 :=
    injective_of_isGeneralConverter hq0 hgen (hdiff.trans (map_zero φ).symm)
  have hentry := congrFun (congrFun hlin p₁.1) p₁.2; by_contra hne
  have hne_pair : ¬ (p₂.1 = p₁.1 ∧ p₂.2 = p₁.2) := fun h ↦ hne (Prod.ext h.1.symm h.2.symm)
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
    and_self, ↓reduceIte, mul_one, Matrix.zero_apply, hne_pair, mul_zero, sub_zero] at hentry
  exact hc_ne p₂ hentry

/-- For `n ≥ 3` and `q ∉ {0, 1}`, no linear transformation converts `Per_q` to `permanent`. -/
theorem not_permConverter_of_three_le {n : ℕ} (hn : 3 ≤ n) {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    (¬ ∃ φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ,
      ∀ X, X.qPermanent q = (φ X).permanent) ∧
      ¬ ∃ φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ,
        IsPermConverter n q φ := by
  have h1 : ¬ ∃ φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ,
      ∀ X, X.qPermanent q = (φ X).permanent := by
    rintro ⟨φ, hφ⟩
    have hgen : IsGeneralConverter n q 1 φ := (isGeneralConverter_iff _ _ _ _).mpr fun X ↦
      (hφ X).trans (Matrix.qPermanent_one_eq_permanent _).symm
    let e := linearEquivOfIsGeneralConverter hq0 hgen
    by_cases hqm1 : q = -1
    · subst hqm1
      have hdet : ∀ Y : Matrix (Fin n) (Fin n) ℂ, Y.qPermanent 1 = (e.symm Y).det := fun Y ↦ by
        have he : φ (e.symm Y) = Y := e.apply_symm_apply Y
        rw [← Matrix.qPermanent_neg_one_eq_det, hφ (e.symm Y), he,
          Matrix.qPermanent_one_eq_permanent]
      exact (not_detConverter_of_three_le hn one_ne_zero (by norm_num)).1
        ⟨e.symm.toLinearMap, hdet⟩
    · obtain ⟨π, c, _, hπ_inj, hc_eq⟩ := converter_maps_single_to_single hn hq0 hqm1 hgen
      have hperm_prod : ∀ σ : Equiv.Perm (Fin n),
          q ^ σ.invLength = ∏ i : Fin n, c (i, σ i) := fun σ ↦ by
        let P : Matrix (Fin n) (Fin n) ℂ := σ.permMatrix ℂ
        have hPq : P.qPermanent q = q ^ σ.invLength := by
          rw [Matrix.qPermanent_def, Finset.sum_eq_single σ
            (fun ν _ hν ↦ mul_eq_zero_of_right _
              (by rw [← diagProd_def, diagProd_permMatrix]; simp [hν]))
            (fun h ↦ absurd (Finset.mem_univ σ) h)]
          have hprod : (∏ i : Fin n, P i (σ i)) = 1 := Finset.prod_eq_one fun i _ ↦ by
            simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
          rw [hprod, mul_one]
        have hP_sum : P = ∑ i : Fin n, Matrix.single i (σ i) (1 : ℂ) := by
          ext i j; rw [Matrix.sum_apply, Finset.sum_eq_single i
            (fun k _ hki ↦ Matrix.single_apply_of_row_ne hki _ _ _)
            (fun h ↦ absurd (Finset.mem_univ i) h)]
          simp [P, Matrix.single_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
            Equiv.toPEquiv_apply, eq_comm]
        have hφP : φ P = ∑ i : Fin n, c (i, σ i) •
            Matrix.single (π (i, σ i)).1 (π (i, σ i)).2 1 := by
          rw [hP_sum, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ hc_eq (i, σ i)
        have hφP_q1 : (φ P).qPermanent 1 = q ^ σ.invLength := by
          rw [Matrix.qPermanent_one_eq_permanent, ← hφ P, hPq]
        rw [← hφP_q1]
        exact qPermanent_one_sum_single (fun i ↦ π (i, σ i))
          (fun _ _ h ↦ congrArg Prod.fst (hπ_inj h)) (fun i ↦ c (i, σ i)) (φ P) hφP
          (by rw [hφP_q1]; exact pow_ne_zero _ hq0)
      let emb : Fin 3 ↪o Fin n :=
        { toFun := fun i ↦ ⟨(i : ℕ), by omega⟩
          inj' := fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
          map_rel_iff' := Iff.rfl }
      have hm_range : ∀ k : Fin n, k ∈ Set.range emb ↔ 0 ≤ (k : ℕ) ∧ (k : ℕ) ≤ 0 + 2 :=
        fun k ↦ ⟨fun ⟨i, hi⟩ ↦ by subst hi; have := Fin.is_lt i; change 0 ≤ ↑i ∧ ↑i ≤ 2; omega,
          fun hk ↦ ⟨⟨k.1, by omega⟩, Fin.ext rfl⟩⟩
      let perm3 (α : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin n) :=
        α.viaFintypeEmbedding emb.toEmbedding
      have hinv3 : ∀ α : Equiv.Perm (Fin 3), (perm3 α).invLength = α.invLength := fun α ↦ by
        have h := perm_contiguous_invLength emb emb 0 hm_range 1 (fun _ ↦ rfl) α
        have h0 : #{ p : Fin n × Fin n | p.1 < p.2 ∧ (1 : Equiv.Perm (Fin n)) p.2 <
            (1 : Equiv.Perm (Fin n)) p.1 ∧
            ¬ (p.1 ∈ Set.range emb ∧ p.2 ∈ Set.range emb) } = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun p _ ⟨h12, h21, _⟩ ↦ lt_asymm h12 h21
        change (perm3 α).invLength = _ at h; rw [h, h0, add_zero]
      let p₁ : Equiv.Perm (Fin 3) := 1; let q₃ := Equiv.swap (0 : Fin 3) 2
      let p₂ := Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2
      let p₃ := Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1
      let q₁ := Equiv.swap (0 : Fin 3) 1; let q₂ := Equiv.swap (1 : Fin 3) 2
      have heval : ∀ α : Equiv.Perm (Fin 3), q ^ α.invLength = ∏ i : Fin n, c (i, perm3 α i) :=
        fun α ↦ by rw [← hinv3 α, hperm_prod (perm3 α)]
      have hLHS : q ^ 4 = ∏ i : Fin n,
          c (i, perm3 p₁ i) * c (i, perm3 p₂ i) * c (i, perm3 p₃ i) := by
        rw [show q ^ 4 = q ^ p₁.invLength * q ^ p₂.invLength * q ^ p₃.invLength by
          rw [show p₁.invLength = 0 by rw [invLength_fin3]; decide,
            show p₂.invLength = 2 by rw [invLength_fin3]; decide,
            show p₃.invLength = 2 by rw [invLength_fin3]; decide]; ring,
          heval p₁, heval p₂, heval p₃, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      have hRHS : q ^ 5 = ∏ i : Fin n,
          c (i, perm3 q₁ i) * c (i, perm3 q₂ i) * c (i, perm3 q₃ i) := by
        rw [show q ^ 5 = q ^ q₁.invLength * q ^ q₂.invLength * q ^ q₃.invLength by
          rw [show q₁.invLength = 1 by rw [invLength_fin3]; decide,
            show q₂.invLength = 1 by rw [invLength_fin3]; decide,
            show q₃.invLength = 3 by rw [invLength_fin3]; decide]; ring,
          heval q₁, heval q₂, heval q₃, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      have h45 : q ^ 4 = q ^ 5 := by
        rw [hLHS, hRHS]; refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hi : (i : ℕ) < 3
        · obtain ⟨j, rfl⟩ : ∃ j : Fin 3, i = emb j := ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
          have happly : ∀ α : Equiv.Perm (Fin 3), perm3 α (emb j) = emb (α j) := fun α ↦
            Equiv.Perm.viaFintypeEmbedding_apply_image α emb.toEmbedding j
          have hp_vals : p₁ 0 = 0 ∧ p₂ 0 = 1 ∧ p₃ 0 = 2 ∧ q₁ 0 = 1 ∧ q₂ 0 = 0 ∧ q₃ 0 = 2 ∧
              p₁ 1 = 1 ∧ p₂ 1 = 2 ∧ p₃ 1 = 0 ∧ q₁ 1 = 0 ∧ q₂ 1 = 2 ∧ q₃ 1 = 1 ∧
              p₁ 2 = 2 ∧ p₂ 2 = 0 ∧ p₃ 2 = 1 ∧ q₁ 2 = 2 ∧ q₂ 2 = 1 ∧ q₃ 2 = 0 := by decide
          rw [happly, happly, happly, happly, happly, happly]
          fin_cases j <;> simp only [Fin.reduceFinMk, hp_vals] <;> ring
        · have hnot : i ∉ Set.range emb.toEmbedding :=
            fun ⟨j, hj⟩ ↦ by have := (hm_range i).mp ⟨j, hj⟩; omega
          simp only [perm3, Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hnot]
      rcases mul_eq_zero.mp (by linear_combination h45 : q ^ 4 * (1 - q) = 0) with hq4 | h1q
      · exact hq0 (eq_zero_of_pow_eq_zero hq4)
      · exact hq1 (sub_eq_zero.mp h1q).symm
  refine ⟨h1, fun ⟨φ, hφ⟩ ↦ h1 ⟨φ, ((isPermConverter_iff _ _ _).mp hφ).2⟩⟩

/-- Repaired Theorem 2.1: for `n ≥ 3` and `q ∉ {-1, 0, 1}`, no linear transformation converts
`Per_q` to either `det` or `permanent`. -/
theorem impossibility_repaired {n : ℕ} (hn : 3 ≤ n) {q : ℂ} (hq0 : q ≠ 0) (hqm1 : q ≠ -1)
    (hq1 : q ≠ 1) :
    (¬ ∃ φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ, IsDetConverter n q φ) ∧
    (¬ ∃ φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ, IsPermConverter n q φ) ∧
    (¬ ∃ φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ,
      ∀ X, X.qPermanent q = (φ X).det) ∧
    (¬ ∃ φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ,
      ∀ X, X.qPermanent q = (φ X).permanent) :=
  ⟨(not_detConverter_of_three_le hn hq0 hqm1).2, (not_permConverter_of_three_le hn hq0 hq1).2,
   (not_detConverter_of_three_le hn hq0 hqm1).1, (not_permConverter_of_three_le hn hq0 hq1).1⟩

end MainImpossibility

end Papers.arxiv_2605_24349
