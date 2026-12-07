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
public import Papers.arxiv_2605_24349.PreserverSpace
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Permutational Symmetries and the Dihedral Threshold

Formalization of Section 5 (fibers, reversal duality `\eqref{duality}` via
`qPermanent_mul_revPerm_eq` and `qPermanent_mul_revPerm_complex`, dihedral existence,
Lemma 5.3 `\label{lem:pattern}`, and the `n ≥ 4` dihedral threshold in Theorem 5.2(2)) of
`arXiv:2605.24349v2` inside `namespace Papers.arxiv_2605_24349`. Low-dimensional fibers
(`n = 2, 3`), unit-circle cosets, modular affine lattices, Table 1, and Remark 5.4 are
formalized in `Papers.arxiv_2605_24349.PermutationalLowDim`; see `README.md`
(`## Formalization Notes`) for the accompanying source notes and repairs.
-/

public section

namespace Papers.arxiv_2605_24349

open Finset Matrix
open scoped Matrix

/-! ### 1. Converter fibers, trace characterization, composition closure, and reversal duality -/

section FibersAndDuality

/-- The fixed-target $\tau$-converter exponent fiber: matrices `Λ : Matrix (Fin n) (Fin n) ℝ`
satisfying `Per_q(A P_τ) = Per_r(q ^ Λ ⊙ A)` for all `A : Matrix (Fin n) (Fin n) ℂ`. -/
def permConverterFiber (n : ℕ) (q : ℂ) (τ : Equiv.Perm (Fin n)) (r : ℂ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  { Λ | ∀ A : Matrix (Fin n) (Fin n) ℂ,
    (A * τ.permMatrix ℂ).qPermanent q = (cpowMatrix q Λ ⊙ A).qPermanent r }

theorem permConverterFiber_def (n : ℕ) (q : ℂ) (τ : Equiv.Perm (Fin n)) (r : ℂ) :
    permConverterFiber n q τ r =
      { Λ | ∀ A : Matrix (Fin n) (Fin n) ℂ,
        (A * τ.permMatrix ℂ).qPermanent q = (cpowMatrix q Λ ⊙ A).qPermanent r } := by rfl

@[simp]
theorem mem_permConverterFiber_iff {n : ℕ} {q : ℂ} {τ : Equiv.Perm (Fin n)} {r : ℂ}
    {Λ : Matrix (Fin n) (Fin n) ℝ} :
    Λ ∈ permConverterFiber n q τ r ↔
      ∀ A : Matrix (Fin n) (Fin n) ℂ,
        (A * τ.permMatrix ℂ).qPermanent q = (cpowMatrix q Λ ⊙ A).qPermanent r := by rfl

theorem mem_permConverterExponents_iff_exists_fiber {n : ℕ} {q : ℂ} {τ : Equiv.Perm (Fin n)}
    {Λ : Matrix (Fin n) (Fin n) ℝ} :
    Λ ∈ permConverterExponents n q τ ↔ ∃ r : ℂ, r ≠ 0 ∧ Λ ∈ permConverterFiber n q τ r := by
  rw [mem_permConverterExponents_iff]; rfl

/-- Coefficient-wise characterization of `permConverterFiber n q τ r` for `q ≠ 0`. -/
theorem mem_permConverterFiber_iff_forall_perm {n : ℕ} {q : ℂ} (hq : q ≠ 0)
    {τ : Equiv.Perm (Fin n)} {r : ℂ} {Λ : Matrix (Fin n) (Fin n) ℝ} :
    Λ ∈ permConverterFiber n q τ r ↔
      ∀ ν : Equiv.Perm (Fin n),
        q ^ (τ * ν).invLength = r ^ ν.invLength * q ^ ((σTrace ν Λ : ℝ) : ℂ) := by
  rw [mem_permConverterFiber_iff]; constructor
  · intro hA ν
    refine eq_of_sum_diagProd_eq (fun ν ↦ q ^ (τ * ν).invLength)
      (fun ν ↦ r ^ ν.invLength * q ^ ((σTrace ν Λ : ℝ) : ℂ)) (fun A ↦ ?_) ν
    have h1 := hA A; rw [qPermanent_mul_permMatrix, qPermanent_cpowMatrix_hadamard hq] at h1
    exact h1
  · intro hν A; rw [qPermanent_mul_permMatrix, qPermanent_cpowMatrix_hadamard hq]
    exact Finset.sum_congr rfl fun ν _ ↦ by rw [hν ν]

private lemma norm_cpow_ofReal {q : ℂ} (hq : q ≠ 0) (a : ℝ) : ‖q ^ (a : ℂ)‖ = ‖q‖ ^ a := by
  rw [Complex.cpow_def_of_ne_zero hq, Complex.norm_exp,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hq)]
  congr 1; simp [Complex.mul_re, Complex.log_re]

/-- When `q ≠ 0` and `‖q‖ ≠ 1`, the map `a ↦ q ^ (a : ℂ)` is injective on `ℝ`. -/
theorem cpow_ofReal_inj_of_norm_ne_one {q : ℂ} (hq : q ≠ 0) (hq1 : ‖q‖ ≠ 1) {a b : ℝ} :
    q ^ (a : ℂ) = q ^ (b : ℂ) ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hn : ‖q‖ ^ a = ‖q‖ ^ b := by rw [← norm_cpow_ofReal hq a, ← norm_cpow_ofReal hq b, h]
  have hpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hab <;> rcases lt_or_gt_of_ne hq1 with hlt | hgt
  · exact absurd hn (Real.rpow_lt_rpow_of_exponent_gt hpos hlt hab).ne'
  · exact absurd hn (Real.rpow_lt_rpow_of_exponent_lt hgt hab).ne
  · exact absurd hn (Real.rpow_lt_rpow_of_exponent_gt hpos hlt hab).ne
  · exact absurd hn (Real.rpow_lt_rpow_of_exponent_lt hgt hab).ne'

/-- Linear trace-system characterization (`\eqref{eq:trace_system}`) when `|q| ≠ 1` and
`r = q ^ (x : ℂ)`. -/
theorem mem_permConverterFiber_cpow_iff_trace_eq {n : ℕ} {q : ℂ} (hq : q ≠ 0) (hq1 : ‖q‖ ≠ 1)
    {τ : Equiv.Perm (Fin n)} {x : ℝ} {Λ : Matrix (Fin n) (Fin n) ℝ} :
    Λ ∈ permConverterFiber n q τ (q ^ (x : ℂ)) ↔
      ∀ ν : Equiv.Perm (Fin n),
        σTrace ν Λ = ((τ * ν).invLength : ℝ) - x * (ν.invLength : ℝ) := by
  rw [mem_permConverterFiber_iff_forall_perm hq]; refine forall_congr' fun ν ↦ ?_
  have h1 : q ^ (τ * ν).invLength = q ^ (((τ * ν).invLength : ℝ) : ℂ) := by
    rw [← Complex.cpow_natCast q, Complex.ofReal_natCast]
  have h2 : (q ^ (x : ℂ)) ^ ν.invLength = q ^ ((x * (ν.invLength : ℝ) : ℝ) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero hq, ← Complex.exp_nat_mul, Complex.cpow_def_of_ne_zero hq]
    congr 1; push_cast; ring
  rw [h1, h2, ← Complex.cpow_add _ _ hq, ← Complex.ofReal_add,
    cpow_ofReal_inj_of_norm_ne_one hq hq1]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Any nonempty fiber `permConverterFiber n q τ r` at `|q| ≠ 1` is an affine coset modeled on
`preserverSubmodule n`. -/
theorem permConverterFiber_eq_coset_of_mem {n : ℕ} {q : ℂ} (hq : q ≠ 0) (hq1 : ‖q‖ ≠ 1)
    {τ : Equiv.Perm (Fin n)} {r : ℂ} {Λ₀ : Matrix (Fin n) (Fin n) ℝ}
    (hΛ₀ : Λ₀ ∈ permConverterFiber n q τ r) :
    permConverterFiber n q τ r =
      { Λ : Matrix (Fin n) (Fin n) ℝ | ∃ R ∈ preserverSubmodule n, Λ = Λ₀ + R } := by
  ext Λ; rw [mem_permConverterFiber_iff_forall_perm hq, Set.mem_ofPred_eq]
  have h₀ := (mem_permConverterFiber_iff_forall_perm hq).mp hΛ₀
  constructor
  · intro hΛ; refine ⟨Λ - Λ₀, mem_preserverSubmodule_iff.mpr fun ν ↦ ?_, by abel⟩
    have hr : r ^ ν.invLength ≠ 0 := fun hr0 ↦ pow_ne_zero _ hq (by rw [h₀ ν, hr0, zero_mul])
    rw [σTrace_sub, (cpow_ofReal_inj_of_norm_ne_one hq hq1).mp
      (mul_left_cancel₀ hr ((hΛ ν).symm.trans (h₀ ν))), sub_self]
  · rintro ⟨R, hR, rfl⟩ ν
    rw [σTrace_add, (mem_preserverSubmodule_iff.mp hR) ν, add_zero]; exact h₀ ν

private lemma invLength_eq_sum_ind {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (σ.invLength : ℤ) =
      ∑ p ∈ Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2,
        if σ p.2 < σ p.1 then (1 : ℤ) else 0 := by
  classical
  have hinv : Finset.univ.inversions σ =
      (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2).filter fun p ↦ σ p.2 < σ p.1 := by
    ext ⟨a, b⟩; simp [Finset.inversions_univ]
  rw [Equiv.Perm.invLength_def, hinv, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp

private def finThreeCycle1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
private def finThreeCycle2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1

private lemma invLength_viaEmbedding_finThree {n : ℕ} (hn : 3 ≤ n) (π : Equiv.Perm (Fin 3)) :
    (π.viaEmbedding (Fin.castLEEmb hn)).invLength = π.invLength := by
  classical
  let e := Fin.castLEEmb hn
  have he_strict : StrictMono e := fun _ _ h ↦ h
  have hlt3 : ∀ i : Fin n, i ∈ Set.range e ↔ (i : ℕ) < 3 := fun i ↦
    ⟨by rintro ⟨a, rfl⟩; exact a.isLt, fun h ↦ ⟨⟨i, h⟩, Fin.ext rfl⟩⟩
  rw [Equiv.Perm.invLength_def, Equiv.Perm.invLength_def, Finset.inversions_univ,
    Finset.inversions_univ]; symm
  have he : ∀ x : Fin 3, (π.viaEmbedding e) (e x) = e (π x) :=
    fun x ↦ Equiv.Perm.viaEmbedding_apply π e x
  refine Finset.card_bij (fun q _ ↦ (e q.1, e q.2))
    (fun ⟨a, b⟩ hq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rw [he, he]
      exact ⟨he_strict hq.1, he_strict hq.2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (e.injective (Prod.mk.inj h).1) (e.injective (Prod.mk.inj h).2))
    fun ⟨i, j⟩ hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hj : j ∈ Set.range e := by
    by_contra hnj; rw [Equiv.Perm.viaEmbedding_apply_of_notMem π e j hnj] at hp
    by_cases hi : i ∈ Set.range e
    · rcases hi with ⟨a, rfl⟩; rw [he] at hp
      have hpa := (π a).isLt; have hnj' := (hlt3 j).not.mp hnj
      have hlt : ((e (π a) : Fin n) : ℕ) > (j : ℕ) := Fin.lt_def.mp hp.2
      dsimp [e] at hlt; omega
    · rw [Equiv.Perm.viaEmbedding_apply_of_notMem π e i hi] at hp; exact hp.2.not_gt hp.1
  obtain ⟨b, rfl⟩ := hj; obtain ⟨a, ha⟩ := (hlt3 i).mpr (lt_trans hp.1 b.isLt)
  subst ha; refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  rw [he, he] at hp
  exact ⟨he_strict.lt_iff_lt.mp hp.1, he_strict.lt_iff_lt.mp hp.2⟩

private lemma invLength_finThree_vals :
    (1 : Equiv.Perm (Fin 3)).invLength = 0 ∧ (Equiv.swap (0 : Fin 3) 1).invLength = 1 ∧
    (Equiv.swap (1 : Fin 3) 2).invLength = 1 ∧ (Equiv.swap (0 : Fin 3) 2).invLength = 3 ∧
    finThreeCycle1.invLength = 2 ∧ finThreeCycle2.invLength = 2 := by
  simp only [finThreeCycle1, finThreeCycle2, Equiv.Perm.invLength_def, Finset.inversions_univ]
  decide

private lemma σTrace_viaEmbedding_finThree_eq {n : ℕ} (hn : 3 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    σTrace 1 M + σTrace (finThreeCycle1.viaEmbedding (Fin.castLEEmb hn)) M +
        σTrace (finThreeCycle2.viaEmbedding (Fin.castLEEmb hn)) M =
      σTrace ((Equiv.swap (0 : Fin 3) 1).viaEmbedding (Fin.castLEEmb hn)) M +
        σTrace ((Equiv.swap (1 : Fin 3) 2).viaEmbedding (Fin.castLEEmb hn)) M +
        σTrace ((Equiv.swap (0 : Fin 3) 2).viaEmbedding (Fin.castLEEmb hn)) M := by
  set e := Fin.castLEEmb hn; simp only [σTrace_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < 3
  · obtain ⟨a, rfl⟩ : ∃ a : Fin 3, e a = i := ⟨⟨i, hi⟩, Fin.ext rfl⟩
    simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.viaEmbedding_apply]
    fin_cases a <;>
      simp only [finThreeCycle1, finThreeCycle2, Equiv.Perm.mul_apply, Equiv.swap_apply_def] <;>
      simp <;> ring
  · have hi_not : i ∉ Set.range e := by rintro ⟨a, rfl⟩; exact hi a.isLt
    simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.viaEmbedding_apply_of_notMem _ e i hi_not]

/-- Target-parameter uniqueness for `n ≥ 3` and `q ≠ 0`: any two converters for the same `τ`
must share the same target parameter `r`. -/
theorem permConverterFiber_target_unique {n : ℕ} (hn : 3 ≤ n) {q : ℂ} (hq : q ≠ 0)
    {τ : Equiv.Perm (Fin n)} {r₁ r₂ : ℂ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    {Λ₁ Λ₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : Λ₁ ∈ permConverterFiber n q τ r₁) (h₂ : Λ₂ ∈ permConverterFiber n q τ r₂) :
    r₁ = r₂ := by
  have hf₁ := (mem_permConverterFiber_iff_forall_perm hq).mp h₁
  have hf₂ := (mem_permConverterFiber_iff_forall_perm hq).mp h₂
  have hratio : ∀ ν : Equiv.Perm (Fin n),
      (r₁ / r₂) ^ ν.invLength = q ^ ((σTrace ν (Λ₂ - Λ₁) : ℝ) : ℂ) := fun ν ↦ by
    rw [div_pow, div_eq_iff (pow_ne_zero _ hr₂)]
    refine mul_right_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hq) :
      q ^ ((σTrace ν Λ₁ : ℝ) : ℂ) ≠ 0) ?_
    calc
      r₁ ^ ν.invLength * q ^ ((σTrace ν Λ₁ : ℝ) : ℂ)
          = q ^ (τ * ν).invLength := (hf₁ ν).symm
      _ = r₂ ^ ν.invLength * q ^ ((σTrace ν Λ₂ : ℝ) : ℂ) := hf₂ ν
      _ = r₂ ^ ν.invLength * q ^ (((σTrace ν (Λ₂ - Λ₁) + σTrace ν Λ₁ : ℝ) : ℂ)) := by
          rw [σTrace_sub, sub_add_cancel]
      _ = q ^ ((σTrace ν (Λ₂ - Λ₁) : ℝ) : ℂ) * r₂ ^ ν.invLength *
            q ^ ((σTrace ν Λ₁ : ℝ) : ℂ) := by
          rw [Complex.ofReal_add, Complex.cpow_add _ _ hq]; ring
  let e := Fin.castLEEmb hn; obtain ⟨_, hv2, hv3, hv4, hv5, hv6⟩ := invLength_finThree_vals
  have hprod3 : ∀ (a b c : Equiv.Perm (Fin n)) (k : ℕ),
      a.invLength + b.invLength + c.invLength = k → (r₁ / r₂) ^ k =
        q ^ ((σTrace a (Λ₂ - Λ₁) + σTrace b (Λ₂ - Λ₁) + σTrace c (Λ₂ - Λ₁) : ℝ) : ℂ) :=
    fun a b c k hk ↦ by
      rw [← hk, pow_add, pow_add, hratio a, hratio b, hratio c, ← Complex.cpow_add _ _ hq,
        ← Complex.cpow_add _ _ hq, ← Complex.ofReal_add, ← Complex.ofReal_add]
  have heven := hprod3 1 (finThreeCycle1.viaEmbedding e) (finThreeCycle2.viaEmbedding e) 4 (by
    rw [Equiv.Perm.invLength_one, zero_add, invLength_viaEmbedding_finThree hn,
      invLength_viaEmbedding_finThree hn, hv5, hv6])
  have hodd := hprod3 ((Equiv.swap (0 : Fin 3) 1).viaEmbedding e)
    ((Equiv.swap (1 : Fin 3) 2).viaEmbedding e) ((Equiv.swap (0 : Fin 3) 2).viaEmbedding e) 5
    (by
      rw [invLength_viaEmbedding_finThree hn, invLength_viaEmbedding_finThree hn,
        invLength_viaEmbedding_finThree hn, hv2, hv3, hv4])
  have hpow45 : (r₁ / r₂) ^ 4 = (r₁ / r₂) ^ 5 := by
    rw [heven, hodd, σTrace_viaEmbedding_finThree_eq]
  have hdiv1 : 1 = r₁ / r₂ := mul_left_cancel₀ (pow_ne_zero 4 (div_ne_zero hr₁ hr₂))
    (by rw [mul_one, ← pow_succ, hpow45])
  exact (div_eq_one_iff_eq hr₂).mp hdiv1.symm

/-- Composition closure (`L823--830`) when `τ₁` has integer parameter `x₁ : ℤ`, valid for all
`q ≠ 0` (including `|q| = 1`) and arbitrary `r₂`. -/
theorem permConverterFiber_mul_int {n : ℕ} {q : ℂ} (hq : q ≠ 0)
    {τ₁ τ₂ : Equiv.Perm (Fin n)} {x₁ : ℤ} {r₂ : ℂ} {Λ₁ Λ₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : Λ₁ ∈ permConverterFiber n q τ₁ (q ^ x₁))
    (h₂ : Λ₂ ∈ permConverterFiber n q τ₂ r₂) :
    (x₁ : ℝ) • Λ₂ + Λ₁ * (τ₂.permMatrix ℝ)ᵀ ∈
      permConverterFiber n q (τ₁ * τ₂) (r₂ ^ x₁) := by
  rw [mem_permConverterFiber_iff_forall_perm hq]; intro ν
  have hf₁ := (mem_permConverterFiber_iff_forall_perm hq).mp h₁ (τ₂ * ν)
  have hf₂ := (mem_permConverterFiber_iff_forall_perm hq).mp h₂ ν; rw [← mul_assoc] at hf₁
  have hpow1 : q ^ (τ₁ * τ₂ * ν).invLength =
      (q ^ ((τ₂ * ν).invLength : ℤ)) ^ x₁ * q ^ ((σTrace (τ₂ * ν) Λ₁ : ℝ) : ℂ) := by
    rw [hf₁, ← _root_.zpow_natCast (q ^ x₁), ← _root_.zpow_mul, mul_comm x₁, _root_.zpow_mul,
      _root_.zpow_natCast]
  have hpow2 : (q ^ ((τ₂ * ν).invLength : ℤ)) ^ x₁ =
      (r₂ ^ x₁) ^ ν.invLength * q ^ (((x₁ : ℝ) * σTrace ν Λ₂ : ℝ) : ℂ) := by
    have hz2 : q ^ ((τ₂ * ν).invLength : ℤ) = r₂ ^ ν.invLength * q ^ ((σTrace ν Λ₂ : ℝ) : ℂ) :=
      by simpa using hf₂
    rw [hz2, mul_zpow, ← _root_.zpow_natCast r₂, ← _root_.zpow_mul, mul_comm _ x₁,
      _root_.zpow_mul, _root_.zpow_natCast, Complex.cpow_def_of_ne_zero hq,
      ← Complex.exp_int_mul, Complex.cpow_def_of_ne_zero hq]; congr 2; push_cast; ring
  rw [hpow1, hpow2, mul_assoc, ← Complex.cpow_add _ _ hq, ← Complex.ofReal_add]
  congr 2; rw [σTrace_add, σTrace_smul, smul_eq_mul, σTrace_mul_permMatrix_transpose]

/-- Composition closure (`L823--830`) for arbitrary real parameters `x₁, x₂ : ℝ` when `|q| ≠ 1`.
-/
theorem permConverterFiber_mul {n : ℕ} {q : ℂ} (hq : q ≠ 0) (hq1 : ‖q‖ ≠ 1)
    {τ₁ τ₂ : Equiv.Perm (Fin n)} {x₁ x₂ : ℝ} {Λ₁ Λ₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : Λ₁ ∈ permConverterFiber n q τ₁ (q ^ (x₁ : ℂ)))
    (h₂ : Λ₂ ∈ permConverterFiber n q τ₂ (q ^ (x₂ : ℂ))) :
    x₁ • Λ₂ + Λ₁ * (τ₂.permMatrix ℝ)ᵀ ∈
      permConverterFiber n q (τ₁ * τ₂) (q ^ ((x₁ * x₂ : ℝ) : ℂ)) := by
  rw [mem_permConverterFiber_cpow_iff_trace_eq hq hq1] at h₁ h₂ ⊢; intro ν
  rw [σTrace_add, σTrace_smul, smul_eq_mul, σTrace_mul_permMatrix_transpose, h₂ ν, h₁ (τ₂ * ν),
    mul_assoc]; ring

/-- Reversal duality (`\eqref{duality}`, first equality) over `ℂ` for any `q ≠ 0`. -/
theorem qPermanent_mul_revPerm_eq {n : ℕ} {q : ℂ} (hq : q ≠ 0) (A : Matrix (Fin n) (Fin n) ℂ) :
    (A * (Fin.revPerm : Equiv.Perm (Fin n)).permMatrix ℂ).qPermanent q =
      q ^ n.choose 2 * A.qPermanent q⁻¹ := by
  simpa using Matrix.qPermanent_mul_permMatrix_revPerm (Units.mk0 q hq) A

/-- Reversal duality (`\eqref{duality}`, second equality): evaluating the Hadamard scaling by
`((n - 1 : ℝ) / 2) • J_n` at `q⁻¹`. -/
theorem qPermanent_inv_cpow_allOnes {n : ℕ} {q : ℂ} (hq : q ≠ 0) (A : Matrix (Fin n) (Fin n) ℂ) :
    (cpowMatrix q (((n - 1 : ℝ) / 2) • allOnesMatrix n ℝ) ⊙ A).qPermanent q⁻¹ =
      q ^ n.choose 2 * A.qPermanent q⁻¹ := by
  have hmat : cpowMatrix q (((n - 1 : ℝ) / 2) • allOnesMatrix n ℝ) ⊙ A =
      (q ^ (((n - 1 : ℝ) / 2 : ℝ) : ℂ)) • A := by ext i j; simp
  rw [hmat, Matrix.qPermanent_smul, Fintype.card_fin]; congr 1
  have hchoose : ((n : ℂ) * (((n - 1 : ℝ) / 2 : ℝ) : ℂ)) = ((n.choose 2 : ℕ) : ℂ) := by
    exact_mod_cast (show (n : ℝ) * (((n : ℝ) - 1) / 2) = (n.choose 2 : ℕ) by
      rw [Nat.choose_two_right]; rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
          Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]; ring)
  rw [Complex.cpow_def_of_ne_zero hq, ← Complex.exp_nat_mul, ← mul_assoc,
    mul_comm (n : ℂ), mul_assoc, hchoose, ← Complex.cpow_natCast,
    Complex.cpow_def_of_ne_zero hq, mul_comm]

/-- Combined reversal duality (`\eqref{duality}`, L668--680) for any `q ≠ 0`. -/
theorem qPermanent_mul_revPerm_complex {n : ℕ} {q : ℂ} (hq : q ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (A * (Fin.revPerm : Equiv.Perm (Fin n)).permMatrix ℂ).qPermanent q =
        q ^ n.choose 2 * A.qPermanent q⁻¹ ∧
      q ^ n.choose 2 * A.qPermanent q⁻¹ =
        (cpowMatrix q (((n - 1 : ℝ) / 2) • allOnesMatrix n ℝ) ⊙ A).qPermanent q⁻¹ :=
  ⟨qPermanent_mul_revPerm_eq hq A, (qPermanent_inv_cpow_allOnes hq A).symm⟩

theorem half_sub_one_allOnes_mem_permConverterFiber (n : ℕ) {q : ℂ} (hq : q ≠ 0) :
    ((n - 1 : ℝ) / 2) • allOnesMatrix n ℝ ∈ permConverterFiber n q Fin.revPerm q⁻¹ := fun A ↦
  (qPermanent_mul_revPerm_complex hq A).1.trans (qPermanent_mul_revPerm_complex hq A).2

theorem half_sub_one_allOnes_mem_permConverterExponents (n : ℕ) {q : ℂ} (hq : q ≠ 0) :
    ((n - 1 : ℝ) / 2) • allOnesMatrix n ℝ ∈ permConverterExponents n q Fin.revPerm :=
  mem_permConverterExponents_iff.mpr
    ⟨q⁻¹, inv_ne_zero hq, half_sub_one_allOnes_mem_permConverterFiber n hq⟩

/-- Integer converter exponent matrix for `Fin.revPerm`: row `0` equals `n.choose 2` and all
other rows vanish, satisfying `σTrace ν M = n.choose 2` for every `ν`. -/
def revPermConverterMatInt (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun (i _ : Fin n) ↦ if (i : ℕ) = 0 then (n.choose 2 : ℤ) else 0

theorem revPermConverterMatInt_def (n : ℕ) :
    revPermConverterMatInt n =
      Matrix.of fun (i _ : Fin n) ↦ if (i : ℕ) = 0 then (n.choose 2 : ℤ) else 0 := by rfl

@[simp]
theorem revPermConverterMatInt_apply (n : ℕ) (i j : Fin n) :
    revPermConverterMatInt n i j = if (i : ℕ) = 0 then (n.choose 2 : ℤ) else 0 := by
  simp [revPermConverterMatInt]

theorem σTrace_revPermConverterMatInt (n : ℕ) [NeZero n] (ν : Equiv.Perm (Fin n)) :
    σTrace ν (revPermConverterMatInt n) = (n.choose 2 : ℤ) := by
  rw [σTrace_def, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [Fin.val_ne_zero_iff.mpr hi]
  · intro h; exact (h (Finset.mem_univ _)).elim

end FibersAndDuality

/-! ### 2. Cyclic shift converter and dihedral group existence -/

section DihedralExistence

/-- The integer cyclic-shift converter matrix `Λ^{(c)}` (`L816--818`) in 0-based indexing:
`(i, n - 1) ↦ 2 * i + 1 - n`, and `0` elsewhere. -/
def finCycleConverterMatInt (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun (i j : Fin n) ↦ if (j : ℕ) + 1 = n then 2 * (i : ℤ) + 1 - (n : ℤ) else 0

theorem finCycleConverterMatInt_def (n : ℕ) :
    finCycleConverterMatInt n =
      Matrix.of fun (i j : Fin n) ↦
        if (j : ℕ) + 1 = n then 2 * (i : ℤ) + 1 - (n : ℤ) else 0 := by rfl

@[simp]
theorem finCycleConverterMatInt_apply (n : ℕ) (i j : Fin n) :
    finCycleConverterMatInt n i j =
      if (j : ℕ) + 1 = n then 2 * (i : ℤ) + 1 - (n : ℤ) else 0 := by
  simp [finCycleConverterMatInt]

/-- Real-valued cyclic-shift converter matrix `Λ^{(c)}`. -/
def finCycleConverterMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (finCycleConverterMatInt n).map Int.cast

theorem finCycleConverterMat_def (n : ℕ) :
    finCycleConverterMat n = (finCycleConverterMatInt n).map Int.cast := by rfl

@[simp]
theorem finCycleConverterMat_apply (n : ℕ) (i j : Fin n) :
    finCycleConverterMat n i j =
      if (j : ℕ) + 1 = n then 2 * (i : ℝ) + 1 - (n : ℝ) else 0 := by
  simp only [finCycleConverterMat, Matrix.map_apply, finCycleConverterMatInt_apply]
  split_ifs <;> simp

private lemma fin_val_one_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) : ((1 : Fin n) : ℕ) = 1 :=
  Fin.val_one' n |>.trans (Nat.mod_eq_of_lt hn)

theorem invLength_finCycle_mul {n : ℕ} [NeZero n] (ν : Equiv.Perm (Fin n)) :
    ((finCycle n * ν).invLength : ℤ) - (ν.invLength : ℤ) =
      2 * ((ν⁻¹ ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ : Fin n) : ℤ) + 1 -
        (n : ℤ) := by
  classical
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  let k := ν⁻¹ last; have hνk : ν k = last := ν.apply_symm_apply last
  have hn_pos : 0 < n := NeZero.pos n
  have hc_last : finCycle n last = 0 := Fin.ext <| by
    rw [finCycle_apply, Fin.val_add, Fin.val_zero]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with hn1 | hn2
    · obtain rfl : n = 1 := hn1.symm; simp [last]
    · rw [fin_val_one_of_two_le hn2, show (last : ℕ) = n - 1 from rfl,
        Nat.sub_add_cancel hn_pos, Nat.mod_self]
  have hc_lt : ∀ x y : Fin n, x ≠ last → y ≠ last → (finCycle n x < finCycle n y ↔ x < y) :=
    fun x y hx hy ↦ by
      have hn2 : 2 ≤ n := by
        by_contra hlt; have : n = 1 := by omega
        subst this; exact hx (Subsingleton.elim _ _)
      have hv : ∀ z : Fin n, z ≠ last → ((finCycle n z : Fin n) : ℕ) = (z : ℕ) + 1 :=
        fun z hz ↦ by
          have : (z : ℕ) ≠ n - 1 := fun h ↦ hz (Fin.ext h)
          rw [finCycle_apply, Fin.val_add, fin_val_one_of_two_le hn2,
            Nat.mod_eq_of_lt (by have := z.isLt; omega)]
      simp only [Fin.lt_def, hv x hx, hv y hy]; omega
  let Pn := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  let ind : Equiv.Perm (Fin n) → Fin n × Fin n → ℤ := fun σ p ↦ if σ p.2 < σ p.1 then 1 else 0
  have hpt : ∀ p ∈ Pn, ind (finCycle n * ν) p - ind ν p =
      (if p.2 = k then (1 : ℤ) else 0) - (if p.1 = k then 1 else 0) := by
    rintro ⟨a, b⟩ hp; have hab : a < b := (Finset.mem_filter.mp hp).2
    by_cases ha : a = k
    · subst ha; have hb : b ≠ k := hab.ne'
      have hνb : ν b ≠ last := fun h ↦ hb (ν.injective (h.trans hνk.symm))
      have h1 : ν b < ν k := Fin.lt_def.mpr (by
        rw [hνk]; have := (ν b).isLt; have : (ν b : ℕ) ≠ n - 1 := fun h ↦ hνb (Fin.ext h)
        dsimp [last]; omega)
      have h2 : ¬ (finCycle n * ν) b < (finCycle n * ν) k := by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hνk, hc_last]
        exact not_lt_of_ge (Fin.zero_le _)
      simp only [ind, hb, ↓reduceIte, h1, h2]
    · by_cases hb : b = k
      · subst hb; have hνa : ν a ≠ last := fun h ↦ ha (ν.injective (h.trans hνk.symm))
        have h1 : ¬ ν k < ν a := not_lt_of_ge (Fin.le_def.mpr (by
          rw [hνk]; have := (ν a).isLt; dsimp [last]; omega))
        have h2 : (finCycle n * ν) k < (finCycle n * ν) a := by
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hνk, hc_last]
          exact Fin.pos_iff_ne_zero.mpr fun h0 ↦
            hνa ((finCycle n).injective (h0.trans hc_last.symm))
        simp only [ind, ha, ↓reduceIte, h1, h2]
      · have hiff := hc_lt (ν b) (ν a) (fun h ↦ hb (ν.injective (h.trans hνk.symm)))
          (fun h ↦ ha (ν.injective (h.trans hνk.symm)))
        simp only [ind, ha, hb, ↓reduceIte, Equiv.Perm.mul_apply] at *; simp only [hiff, sub_self]
  have hc1 : (Pn.filter fun p ↦ p.2 = k).card = (k : ℕ) := by
    have heq : Pn.filter (fun p ↦ p.2 = k) =
        (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < (k : ℕ)).image (fun i ↦ (i, k)) := by
      ext ⟨a, b⟩; simp only [Pn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fin.lt_def]
      exact ⟨fun ⟨h, hb⟩ ↦ ⟨a, hb ▸ h, hb ▸ rfl⟩, by rintro ⟨i, hi, rfl, rfl⟩; exact ⟨hi, rfl⟩⟩
    rw [heq, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1,
      Fin.card_filter_val_lt, Nat.min_eq_right k.isLt.le]
  have hc2 : (Pn.filter fun p ↦ p.1 = k).card = n - 1 - (k : ℕ) := by
    have heq : Pn.filter (fun p ↦ p.1 = k) =
        (Finset.univ.filter fun j : Fin n ↦ ¬ (j : ℕ) < (k : ℕ) + 1).image (fun j ↦ (k, j)) := by
      ext ⟨a, b⟩; simp only [Pn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fin.lt_def]
      refine ⟨fun ⟨h, ha⟩ ↦ ⟨b, by subst ha; omega, ha ▸ rfl⟩, ?_⟩
      rintro ⟨j, hj, rfl, rfl⟩; exact ⟨by omega, rfl⟩
    rw [heq, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2,
      Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Fin.card_filter_val_lt, Nat.min_eq_right k.isLt]; omega
  rw [invLength_eq_sum_ind, invLength_eq_sum_ind, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole,
    hc1, hc2]
  have hk_le : (k : ℕ) ≤ n - 1 := by have := k.isLt; omega
  zify [hn_pos, hk_le]; ring

theorem σTrace_finCycleConverterMatInt {n : ℕ} [NeZero n] (ν : Equiv.Perm (Fin n)) :
    σTrace ν (finCycleConverterMatInt n) =
      2 * ((ν⁻¹ ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ : Fin n) : ℤ) + 1 -
        (n : ℤ) := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  have hνl : ν (ν⁻¹ last) = last := ν.apply_symm_apply last
  rw [σTrace_def, Finset.sum_eq_single (ν⁻¹ last)]
  · rw [finCycleConverterMatInt_apply, hνl]; dsimp only [last]
    split_ifs with h
    · rfl
    · exact absurd (Nat.sub_add_cancel (NeZero.pos n)) h
  · intro i _ hi
    rw [finCycleConverterMatInt_apply, ite_eq_right_iff.mpr fun h ↦
      absurd (Fin.ext (by dsimp [last]; omega)) fun h2 ↦ hi (ν.injective (h2.trans hνl.symm))]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem mem_permConverterFiber_of_int_trace {n : ℕ} {q : ℂ} (hq : q ≠ 0)
    {τ : Equiv.Perm (Fin n)} {x : ℤ} {Λ₀ : Matrix (Fin n) (Fin n) ℤ}
    (hΛ₀ : ∀ ν : Equiv.Perm (Fin n),
      σTrace ν Λ₀ = ((τ * ν).invLength : ℤ) - x * (ν.invLength : ℤ)) :
    Λ₀.map Int.cast ∈ permConverterFiber n q τ (q ^ x) := by
  rw [mem_permConverterFiber_iff_forall_perm hq]; intro ν
  have htr : ((σTrace ν (Λ₀.map Int.cast) : ℝ) : ℂ) = ((σTrace ν Λ₀ : ℤ) : ℂ) := by
    simp [σTrace_def, Int.cast_sum]
  have hid : ((τ * ν).invLength : ℤ) = x * (ν.invLength : ℤ) + σTrace ν Λ₀ := by linarith [hΛ₀ ν]
  rw [htr, Complex.cpow_intCast, ← _root_.zpow_natCast, ← _root_.zpow_natCast (q ^ x), hid,
    _root_.zpow_add₀ hq, _root_.zpow_mul]

/-- `Λ^{(c)}` converts `finCycle n` with parameter `r = q` for every `q ≠ 0` and `n ≥ 1`. -/
theorem permConverter_finCycle (n : ℕ) [NeZero n] {q : ℂ} (hq : q ≠ 0) :
    finCycleConverterMat n ∈ permConverterFiber n q (finCycle n) q := by
  simpa [finCycleConverterMat] using mem_permConverterFiber_of_int_trace hq
    (τ := finCycle n) (x := 1) fun ν ↦ by
      rw [σTrace_finCycleConverterMatInt, ← invLength_finCycle_mul]; ring

/-- Orientation character `DihedralGroup n →* ℤˣ` sending rotations to `1` and reflections to
`-1`. -/
def dihedralSignHom (n : ℕ) : DihedralGroup n →* ℤˣ where
  toFun | DihedralGroup.r _ => 1 | DihedralGroup.sr _ => -1
  map_one' := rfl
  map_mul' a b := by rcases a with a | a <;> rcases b with b | b <;> simp

@[simp] theorem dihedralSignHom_r (n : ℕ) (k : ZMod n) :
    dihedralSignHom n (DihedralGroup.r k) = 1 := by rfl

@[simp] theorem dihedralSignHom_sr (n : ℕ) (k : ZMod n) :
    dihedralSignHom n (DihedralGroup.sr k) = -1 := by rfl

private lemma dihedralPermHom_r_one (n : ℕ) [NeZero n] :
    dihedralPermHom n (DihedralGroup.r 1) = finCycle n := by
  ext i; rw [dihedralPermHom_r, finCycle_apply]
  suffices (⟨(1 : ZMod n).val, ZMod.val_lt 1⟩ : Fin n) = 1 by rw [this]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos n)) with hn1 | hn2
  · apply Fin.ext; omega
  · have : Fact (1 < n) := ⟨hn2⟩
    exact Fin.ext ((ZMod.val_one n).trans (fin_val_one_of_two_le hn2).symm)

private lemma dihedralPermHom_sr_zero (n : ℕ) [NeZero n] :
    dihedralPermHom n (DihedralGroup.sr 0) = Fin.revPerm := by
  ext i; rw [dihedralPermHom_sr, Fin.revPerm_apply]; simp [ZMod.val_zero]

theorem exists_int_converter_of_dihedral (n : ℕ) [NeZero n] (g : DihedralGroup n) :
    ∃ Λ₀ : Matrix (Fin n) (Fin n) ℤ, ∀ ν : Equiv.Perm (Fin n),
      σTrace ν Λ₀ =
        ((dihedralPermHom n g * ν).invLength : ℤ) -
          (dihedralSignHom n g : ℤ) * (ν.invLength : ℤ) := by
  have hpow : ∀ m : ℕ, ∃ Λ₀ : Matrix (Fin n) (Fin n) ℤ, ∀ ν : Equiv.Perm (Fin n),
      σTrace ν Λ₀ = (((finCycle n ^ m) * ν).invLength : ℤ) - (ν.invLength : ℤ) := fun m ↦ by
    induction m with
    | zero => exact ⟨0, fun ν ↦ by simp⟩
    | succ m ih =>
      obtain ⟨Λm, hΛm⟩ := ih
      refine ⟨Λm + finCycleConverterMatInt n * ((finCycle n ^ m).permMatrix ℤ)ᵀ, fun ν ↦ ?_⟩
      rw [pow_succ', mul_assoc, σTrace_add, σTrace_mul_permMatrix_transpose,
        hΛm, σTrace_finCycleConverterMatInt, ← invLength_finCycle_mul]; ring
  rcases g with k | k
  · obtain ⟨Λ₀, hΛ₀⟩ := hpow k.val
    have hk : dihedralPermHom n (DihedralGroup.r k) = finCycle n ^ k.val := by
      rw [show DihedralGroup.r k = (DihedralGroup.r (1 : ZMod n)) ^ k.val by
        rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val], map_pow, dihedralPermHom_r_one]
    exact ⟨Λ₀, fun ν ↦ by rw [hk, dihedralSignHom_r]; simpa using hΛ₀ ν⟩
  · obtain ⟨Λr, hΛr⟩ := hpow k.val
    refine ⟨-Λr + revPermConverterMatInt n * ((finCycle n ^ k.val).permMatrix ℤ)ᵀ, fun ν ↦ ?_⟩
    have hsr : dihedralPermHom n (DihedralGroup.sr k) = Fin.revPerm * finCycle n ^ k.val := by
      rw [show DihedralGroup.sr k = DihedralGroup.sr 0 * (DihedralGroup.r (1 : ZMod n)) ^ k.val by
        rw [DihedralGroup.r_one_pow, DihedralGroup.sr_mul_r]; simp,
        map_mul, map_pow, dihedralPermHom_sr_zero, dihedralPermHom_r_one]
    have hle : (finCycle n ^ k.val * ν).invLength ≤ n.choose 2 := by
      rw [Equiv.Perm.invLength_def, Finset.inversions_univ]
      exact (Finset.card_le_card fun p hp ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩).trans_eq
        (by rw [Fintype.card_product_filter_lt, Fintype.card_fin])
    rw [hsr, dihedralSignHom_sr, mul_assoc, σTrace_add, σTrace_neg,
      σTrace_mul_permMatrix_transpose, σTrace_revPermConverterMatInt,
      Equiv.Perm.invLength_revPerm_mul, Int.ofNat_sub hle, hΛr ν]
    simp only [Units.val_neg, Units.val_one]; ring

theorem dihedral_r_permConverterFiber_nonempty (n : ℕ) [NeZero n] {q : ℂ} (hq : q ≠ 0)
    (k : ZMod n) :
    (permConverterFiber n q (dihedralPermHom n (DihedralGroup.r k)) q).Nonempty :=
  let ⟨Λ₀, hΛ₀⟩ := exists_int_converter_of_dihedral n (DihedralGroup.r k)
  ⟨Λ₀.map Int.cast, by
    simpa using mem_permConverterFiber_of_int_trace hq (x := 1) fun ν ↦ by simpa using hΛ₀ ν⟩

theorem dihedral_sr_permConverterFiber_nonempty (n : ℕ) [NeZero n] {q : ℂ} (hq : q ≠ 0)
    (k : ZMod n) :
    (permConverterFiber n q (dihedralPermHom n (DihedralGroup.sr k)) q⁻¹).Nonempty :=
  let ⟨Λ₀, hΛ₀⟩ := exists_int_converter_of_dihedral n (DihedralGroup.sr k)
  ⟨Λ₀.map Int.cast, by
    simpa using mem_permConverterFiber_of_int_trace hq (x := -1) fun ν ↦ by simpa using hΛ₀ ν⟩

theorem dihedral_mem_permConverterExponents {n : ℕ} [NeZero n] {q : ℂ} (hq : q ≠ 0)
    {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ dihedralSubgroup n) :
    (permConverterExponents n q τ).Nonempty := by
  obtain ⟨g, rfl⟩ := mem_dihedralSubgroup_iff.mp hτ; rcases g with k | k
  · exact (dihedral_r_permConverterFiber_nonempty n hq k).imp fun _ h ↦
      mem_permConverterExponents_iff.mpr ⟨q, hq, h⟩
  · exact (dihedral_sr_permConverterFiber_nonempty n hq k).imp fun _ h ↦
      mem_permConverterExponents_iff.mpr ⟨q⁻¹, inv_ne_zero hq, h⟩

end DihedralExistence

/-! ### 3. Dihedral pattern avoidance and Lemma 5.3 (`\label{lem:pattern}`) -/

section LemmaPattern

/-- Standardization `τ_I ∈ S_4` of `τ ∈ S_n` along an order embedding `ι : Fin 4 ↪o Fin n`
(`lem:pattern`, L714--729). -/
noncomputable def standardizePerm {n : ℕ} (ι : Fin 4 ↪o Fin n) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin 4) :=
  let S : Finset (Fin n) := Finset.univ.image fun a : Fin 4 ↦ τ (ι a)
  have hS : S.card = 4 :=
    (Finset.card_image_of_injective _ (τ.injective.comp ι.injective)).trans (by simp)
  Equiv.ofBijective (fun a ↦ (S.orderIsoOfFin hS).symm ⟨τ (ι a), Finset.mem_image_of_mem _
    (Finset.mem_univ a)⟩) ((Finite.injective_iff_bijective).mp fun _ _ hab ↦ ι.injective <|
      τ.injective <| congrArg Subtype.val <| (S.orderIsoOfFin hS).symm.injective hab)

theorem standardizePerm_def {n : ℕ} (ι : Fin 4 ↪o Fin n) (τ : Equiv.Perm (Fin n)) :
    standardizePerm ι τ =
      let S : Finset (Fin n) := Finset.univ.image fun a : Fin 4 ↦ τ (ι a)
      let hS : S.card = 4 :=
        (Finset.card_image_of_injective _ (τ.injective.comp ι.injective)).trans (by simp)
      Equiv.ofBijective (fun a ↦ (S.orderIsoOfFin hS).symm ⟨τ (ι a), Finset.mem_image_of_mem _
        (Finset.mem_univ a)⟩) ((Finite.injective_iff_bijective).mp fun _ _ hab ↦ ι.injective <|
          τ.injective <| congrArg Subtype.val <| (S.orderIsoOfFin hS).symm.injective hab) := by
  rfl

@[simp]
theorem standardizePerm_lt_iff {n : ℕ} (ι : Fin 4 ↪o Fin n) (τ : Equiv.Perm (Fin n))
    (a b : Fin 4) :
    standardizePerm ι τ a < standardizePerm ι τ b ↔ τ (ι a) < τ (ι b) := by
  simp only [standardizePerm, Equiv.ofBijective_apply, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]

private lemma perm_eq_of_lt_iff {m : ℕ} {π₁ π₂ : Equiv.Perm (Fin m)}
    (h : ∀ a b : Fin m, π₁ a < π₁ b ↔ π₂ a < π₂ b) : π₁ = π₂ := by
  have hcard : ∀ (π : Equiv.Perm (Fin m)) (a : Fin m),
      (Finset.univ.filter fun b : Fin m ↦ π b < π a).card = (π a : ℕ) := fun π a ↦ by
    rw [← (Finset.card_bij (s := Finset.univ.filter fun y : Fin m ↦ y < π a)
      (t := Finset.univ.filter fun b : Fin m ↦ π b < π a) (fun y _ ↦ π⁻¹ y)
      (fun y hy ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; simpa)
      (fun _ _ _ _ h ↦ π⁻¹.injective h)
      fun b hb ↦ ⟨π b, by simpa using hb, π.symm_apply_apply b⟩)]
    simp only [Fin.lt_def]; rw [Fin.card_filter_val_lt, Nat.min_eq_right (π a).isLt.le]
  refine Equiv.ext fun a ↦ Fin.ext ?_
  calc (π₁ a : ℕ) = (Finset.univ.filter fun b : Fin m ↦ π₁ b < π₁ a).card := (hcard π₁ a).symm
    _ = (Finset.univ.filter fun b : Fin m ↦ π₂ b < π₂ a).card := by congr 1; ext b; simp [h]
    _ = (π₂ a : ℕ) := hcard π₂ a

theorem standardizePerm_revPerm_mul {n : ℕ} (ι : Fin 4 ↪o Fin n) (τ : Equiv.Perm (Fin n)) :
    standardizePerm ι (Fin.revPerm * τ) = Fin.revPerm * standardizePerm ι τ :=
  perm_eq_of_lt_iff fun a b ↦ by
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, standardizePerm_lt_iff, Fin.rev_lt_rev]

private lemma exists_orderEmb_standardizePerm {n : ℕ} (ι : Fin 4 ↪o Fin n)
    (τ : Equiv.Perm (Fin n)) :
    ∃ e : Fin 4 ↪o Fin n, ∀ a : Fin 4, e (standardizePerm ι τ a) = τ (ι a) := by
  let S := Finset.univ.image fun a : Fin 4 ↦ τ (ι a)
  have hS : S.card = 4 :=
    (Finset.card_image_of_injective _ (τ.injective.comp ι.injective)).trans (by simp)
  refine ⟨S.orderEmbOfFin hS, fun a ↦ ?_⟩
  change ((S.orderIsoOfFin hS) (standardizePerm ι τ a) : Fin n) = τ (ι a)
  simp [standardizePerm, S]

private lemma fin_rev_add_self {n : ℕ} [NeZero n] (x : Fin n) : Fin.rev x + x + 1 = 0 :=
  Fin.ext <| by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos n)) with hn1 | hn2
    · obtain rfl : n = 1 := hn1.symm; simp
    · rw [Fin.val_add, Fin.val_add, Fin.val_rev, fin_val_one_of_two_le hn2, Fin.val_zero]
      have := x.isLt
      rw [Nat.mod_eq_of_lt (by omega : n - ((x : ℕ) + 1) + (x : ℕ) < n),
        show n - ((x : ℕ) + 1) + (x : ℕ) + 1 = n by omega, Nat.mod_self]

private lemma fin_rev_add_one {n : ℕ} [NeZero n] (x : Fin n) : Fin.rev (x + 1) = Fin.rev x - 1 :=
  eq_sub_of_add_eq <| by
    calc Fin.rev (x + 1) + 1 = (Fin.rev (x + 1) + (x + 1) + 1) - (x + 1) := by abel
      _ = (Fin.rev x + x + 1) - (x + 1) := by rw [fin_rev_add_self (x + 1), fin_rev_add_self x]
      _ = Fin.rev x := by abel

private lemma fin_rev_sub_one {n : ℕ} [NeZero n] (x : Fin n) :
    Fin.rev (x - 1) = Fin.rev x + 1 := by
  nth_rw 2 [← sub_add_cancel x 1]; rw [fin_rev_add_one (x - 1), sub_add_cancel]

private lemma finOfNat_succ {n : ℕ} [NeZero n] (m : ℕ) :
    Fin.ofNat n (m + 1) = Fin.ofNat n m + 1 := Fin.ext <| by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos n)) with hn1 | hn2
  · obtain rfl : n = 1 := hn1.symm; simp
  · change (m + 1) % n = (m % n + ((1 : Fin n) : ℕ)) % n
    rw [fin_val_one_of_two_le hn2]; simp [Nat.add_mod]

private lemma revPerm_mul_inv {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Fin.revPerm * (Fin.revPerm * τ) = τ := by ext i; simp [Equiv.Perm.mul_apply]

/-- A permutation `τ : Equiv.Perm (Fin n)` belongs to `dihedralSubgroup n` iff it shifts
cyclically by `+1` everywhere or `-1` everywhere. -/
theorem mem_dihedralSubgroup_iff_cyclic {n : ℕ} [NeZero n] (τ : Equiv.Perm (Fin n)) :
    τ ∈ dihedralSubgroup n ↔
      (∀ i : Fin n, τ (i + 1) = τ i + 1) ∨ (∀ i : Fin n, τ (i + 1) = τ i - 1) := by
  constructor
  · intro hτ; obtain ⟨g, rfl⟩ := mem_dihedralSubgroup_iff.mp hτ; rcases g with k | k
    · exact Or.inl fun i ↦ by rw [dihedralPermHom_r, dihedralPermHom_r]; abel
    · exact Or.inr fun i ↦ by
        rw [dihedralPermHom_sr, dihedralPermHom_sr,
          show i + 1 + ⟨k.val, ZMod.val_lt k⟩ = (i + ⟨k.val, ZMod.val_lt k⟩) + 1 by abel,
          fin_rev_add_one]
  · have hr_mem : ∀ σ : Equiv.Perm (Fin n),
        (∀ i : Fin n, σ (i + 1) = σ i + 1) → σ ∈ dihedralSubgroup n := fun σ hσ ↦ by
      have hstep : ∀ m : ℕ, σ (Fin.ofNat n m) = σ 0 + Fin.ofNat n m := fun m ↦ by
        induction m with | zero => simp | succ m ih => rw [finOfNat_succ, hσ, ih]; abel
      refine mem_dihedralSubgroup_iff.mpr
        ⟨DihedralGroup.r ((σ 0 : ℕ) : ZMod n), Equiv.ext fun i ↦ ?_⟩
      have hk : (⟨(((σ 0 : ℕ) : ZMod n)).val, ZMod.val_lt _⟩ : Fin n) = σ 0 :=
        Fin.ext (ZMod.val_natCast_of_lt (σ 0).isLt)
      rw [dihedralPermHom_r, hk, add_comm,
        ← (Fin.ext (Nat.mod_eq_of_lt i.isLt) : Fin.ofNat n i = i), hstep i, add_comm]
    rintro (hplus | hminus)
    · exact hr_mem τ hplus
    · rw [← revPerm_mul_inv τ]; exact (dihedralSubgroup n).mul_mem
        (mem_dihedralSubgroup_iff.mpr ⟨DihedralGroup.sr 0, dihedralPermHom_sr_zero n⟩)
        (hr_mem _ fun i ↦ by simp [Equiv.Perm.mul_apply, hminus i, fin_rev_sub_one])

private lemma standardizePerm_dihedral_r {n : ℕ} [NeZero n] (ι : Fin 4 ↪o Fin n)
    {τ : Equiv.Perm (Fin n)} (hτ : ∀ i : Fin n, τ (i + 1) = τ i + 1) :
    standardizePerm ι τ ∈ dihedralSubgroup 4 := by
  let c : Fin n := τ 0
  have hstep : ∀ m : ℕ, τ (Fin.ofNat n m) = c + Fin.ofNat n m := fun m ↦ by
    induction m with | zero => simp [c] | succ m ih => rw [finOfNat_succ, hτ, ih]; abel
  have hτ_eq : ∀ i : Fin n, τ i = i + c := fun i ↦ by
    rw [← (Fin.ext (Nat.mod_eq_of_lt i.isLt) : Fin.ofNat n i = i), hstep i, add_comm]
  let A := Finset.univ.filter fun a : Fin 4 ↦ (ι a : ℕ) + (c : ℕ) < n
  let m := A.card; have hm_le : m ≤ 4 := (Finset.card_le_univ A).trans (by simp)
  have hm_iff : ∀ a : Fin 4, (ι a : ℕ) + (c : ℕ) < n ↔ (a : ℕ) < m := fun a ↦ ⟨fun ha ↦ by
    have hc := Finset.card_le_card (s := Finset.univ.filter fun b : Fin 4 ↦ (b : ℕ) < (a : ℕ) + 1)
      (t := A) fun b hb ↦ by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        have := Fin.le_def.mp (ι.monotone (Fin.le_def.mpr (by omega : b ≤ a))); omega
    rw [Fin.card_filter_val_lt, Nat.min_eq_right (by omega)] at hc; omega, fun ha ↦ by
    by_contra hnot
    have hc := Finset.card_le_card (s := A) (t := Finset.univ.filter fun b : Fin 4 ↦ (b : ℕ) < a)
      fun b hb ↦ by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; by_contra hba
        have := Fin.le_def.mp (ι.monotone (Fin.le_def.mpr (by omega : a ≤ b))); omega
    rw [Fin.card_filter_val_lt, Nat.min_eq_right a.isLt.le] at hc; omega⟩
  have hpi : standardizePerm ι τ = Equiv.addRight (Fin.ofNat 4 (4 - m)) :=
    perm_eq_of_lt_iff fun a b ↦ by
      rw [standardizePerm_lt_iff, hτ_eq (ι a), hτ_eq (ι b)]
      simp only [Equiv.coe_addRight, Fin.lt_def, Fin.val_add]
      have hvn : ∀ x : Fin 4, ((ι x : ℕ) + (c : ℕ)) % n =
          if (x : ℕ) < m then (ι x : ℕ) + (c : ℕ) else (ι x : ℕ) + (c : ℕ) - n := fun x ↦ by
        have := c.isLt; have := (ι x).isLt; split_ifs with hx
        · exact Nat.mod_eq_of_lt ((hm_iff x).mpr hx)
        · exact (Nat.mod_eq_sub_mod (Nat.le_of_not_lt fun h ↦ hx ((hm_iff x).mp h))).trans
            (Nat.mod_eq_of_lt (by omega))
      have hv4 : ∀ x : Fin 4, ((x : ℕ) + (Fin.ofNat 4 (4 - m) : ℕ)) % 4 =
          if (x : ℕ) < m then (x : ℕ) + (4 - m) else (x : ℕ) - m := fun x ↦ by
        change ((x : ℕ) + (4 - m) % 4) % 4 = _; have := x.isLt; split_ifs <;> omega
      rw [hvn a, hvn b, hv4 a, hv4 b]
      have := c.isLt; have := (ι a).isLt; have := (ι b).isLt
      have h_iff : (ι a : ℕ) < (ι b : ℕ) ↔ (a : ℕ) < (b : ℕ) := ι.lt_iff_lt
      by_cases ha : (a : ℕ) < m <;> by_cases hb : (b : ℕ) < m <;> simp only [ha, hb, ↓reduceIte]
      · omega
      · have := (hm_iff a).mpr ha
        have := Nat.le_of_not_lt fun h ↦ hb ((hm_iff b).mp h)
        exact iff_of_false (by omega) (by omega)
      · have := (hm_iff b).mpr hb
        have := Nat.le_of_not_lt fun h ↦ ha ((hm_iff a).mp h)
        exact iff_of_true (by omega) (by omega)
      · have := Nat.le_of_not_lt fun h ↦ ha ((hm_iff a).mp h)
        have := Nat.le_of_not_lt fun h ↦ hb ((hm_iff b).mp h); omega
  rw [hpi]; exact (mem_dihedralSubgroup_iff_cyclic _).mpr
    (Or.inl fun i ↦ by simp only [Equiv.coe_addRight]; abel)

private lemma mem_dihedralSubgroup_of_adj_diff_one {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ k : Fin n, (k : ℕ) + 1 < n → σ (k + 1) = σ k + 1 ∨ σ (k + 1) = σ k - 1)
    (hσ1 : σ 1 = σ 0 + 1) : σ ∈ dihedralSubgroup n := by
  have h1val : ((1 : Fin n) : ℕ) = 1 := fin_val_one_of_two_le (by omega)
  have hval : ∀ m : ℕ, (hm : m < n) → σ ⟨m, hm⟩ = σ 0 + ⟨m, hm⟩ := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; rcases m with _ | _ | m
      · simp
      · simpa [show (⟨1, hm⟩ : Fin n) = 1 from Fin.ext h1val.symm] using hσ1
      · have hst := hσ ⟨m + 1, by omega⟩ hm
        have heq1 : (⟨m + 1, by omega⟩ : Fin n) + 1 = ⟨m + 2, hm⟩ :=
          Fin.ext (by rw [Fin.val_add, Fin.val_mk, h1val]; exact Nat.mod_eq_of_lt hm)
        have hm1 : (⟨m + 2, hm⟩ : Fin n) = ⟨m + 1, by omega⟩ + 1 := heq1.symm
        rw [heq1] at hst; rcases hst with hadd | hsub
        · rw [hadd, ih (m + 1) (by omega) (by omega), hm1]; abel
        · have h1sub : (⟨m + 1, by omega⟩ : Fin n) - 1 = ⟨m, by omega⟩ := by
            rw [sub_eq_iff_eq_add]
            exact Fin.ext (by
              rw [Fin.val_add, Fin.val_mk, Fin.val_mk, h1val]
              exact (Nat.mod_eq_of_lt (by omega)).symm)
          have hL : σ ⟨m + 2, hm⟩ = σ 0 + ⟨m, by omega⟩ := by
            rw [hsub, ih (m + 1) (by omega) (by omega), add_sub_assoc, h1sub]
          have hne : (⟨m + 2, hm⟩ : Fin n) ≠ ⟨m, by omega⟩ := by simp [Fin.ext_iff]
          exact absurd (σ.injective (hL.trans (ih m (by omega) (by omega)).symm)) hne
  refine (mem_dihedralSubgroup_iff_cyclic σ).mpr (Or.inl fun i ↦ ?_)
  rw [hval (i + 1 : Fin n).1 (i + 1).isLt, hval i.1 i.isLt, Fin.eta, Fin.eta]; abel

private lemma mem_dihedralSubgroup_of_adj_diff {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {τ : Equiv.Perm (Fin n)}
    (h : ∀ k : Fin n, (k : ℕ) + 1 < n → τ (k + 1) = τ k + 1 ∨ τ (k + 1) = τ k - 1) :
    τ ∈ dihedralSubgroup n := by
  have h0 := h 0 (by simp; omega); rw [zero_add] at h0
  rcases h0 with h1 | h1
  · exact mem_dihedralSubgroup_of_adj_diff_one hn h h1
  · let τ' := Fin.revPerm * τ
    have hrev : ∀ k : Fin n, (k : ℕ) + 1 < n → τ' (k + 1) = τ' k + 1 ∨ τ' (k + 1) = τ' k - 1 :=
      fun k hk ↦ by
        simp only [τ', Equiv.Perm.mul_apply, Fin.revPerm_apply]
        rcases h k hk with hadd | hsub
        · right; rw [hadd, fin_rev_add_one]
        · left; rw [hsub, fin_rev_sub_one]
    rw [← revPerm_mul_inv τ]; exact (dihedralSubgroup n).mul_mem
      (mem_dihedralSubgroup_iff.mpr ⟨DihedralGroup.sr 0, dihedralPermHom_sr_zero n⟩)
      (mem_dihedralSubgroup_of_adj_diff_one hn hrev (by
        simp [Equiv.Perm.mul_apply, h1, fin_rev_sub_one]))

private lemma not_std_dihedral_of_bad_adj_lt {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    (τ : Equiv.Perm (Fin n)) (k : Fin n) (hk : (k : ℕ) + 1 < n) (hlt : τ k < τ (k + 1))
    (hne1 : τ (k + 1) ≠ τ k + 1) (hne2 : τ (k + 1) ≠ τ k - 1) :
    ∃ ι : Fin 4 ↪o Fin n, standardizePerm ι τ ∉ dihedralSubgroup 4 := by
  have h1val : ((1 : Fin n) : ℕ) = 1 := fin_val_one_of_two_le (by omega)
  have hk1 : ((k + 1 : Fin n) : ℕ) = (k : ℕ) + 1 := by
    rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hk]
  let x := τ k; let y := τ (k + 1)
  have hxy : (x : ℕ) + 1 < (y : ℕ) := by
    have : (y : ℕ) ≠ (x : ℕ) + 1 := fun h ↦ hne1 (Fin.ext (by
      have := y.isLt; rw [h, Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]))
    have := (hlt : (x : ℕ) < (y : ℕ)); omega
  let z₁ : Fin n := ⟨(x : ℕ) + 1, by omega⟩
  have hxz1 : x < z₁ := Fin.lt_def.mpr (by dsimp [z₁]; omega)
  have hz1y : z₁ < y := Fin.lt_def.mpr (by dsimp [z₁]; omega)
  obtain ⟨z₂, hz₂⟩ : ∃ z₂ : Fin n, z₂ < x ∨ y < z₂ := by
    rcases Nat.eq_zero_or_pos (x : ℕ) with hx0 | hxpos
    · have hyn : (y : ℕ) ≠ n - 1 := fun h ↦ hne2 (Fin.ext (by
        change (y : ℕ) = (τ k - 1 : Fin n).val
        rw [show τ k = 0 from Fin.ext hx0, zero_sub, Fin.val_neg', h1val,
          Nat.mod_eq_of_lt (by omega)]; exact h))
      have := y.isLt; exact ⟨⟨n - 1, by omega⟩, Or.inr (Fin.lt_def.mpr (by dsimp; omega))⟩
    · exact ⟨0, Or.inl (Fin.lt_def.mpr (by change 0 < (x : ℕ); omega))⟩
  let u₁ := τ⁻¹ z₁; let u₂ := τ⁻¹ z₂; let S : Finset (Fin n) := {k, k + 1, u₁, u₂}
  have hS : S.card = 4 := by
    have hzx : z₂ ≠ x := hz₂.elim ne_of_lt fun h ↦ (lt_trans hlt h).ne'
    have hzy : z₂ ≠ y := hz₂.elim (fun h ↦ (lt_trans h hlt).ne) ne_of_gt
    have hzz : z₂ ≠ z₁ := hz₂.elim (fun h ↦ (lt_trans h hxz1).ne) (fun h ↦ (lt_trans hz1y h).ne')
    have hkk1 : k ≠ k + 1 := Fin.ne_of_lt (Fin.lt_def.mpr (by rw [hk1]; omega))
    have hku1 : k ≠ u₁ := fun h ↦ hxz1.ne (by simpa [x, u₁] using congrArg τ h)
    have hku2 : k ≠ u₂ := fun h ↦ hzx.symm (by simpa [x, u₂] using congrArg τ h)
    have hk1u1 : k + 1 ≠ u₁ := fun h ↦ hz1y.ne' (by simpa [y, u₁] using congrArg τ h)
    have hk1u2 : k + 1 ≠ u₂ := fun h ↦ hzy.symm (by simpa [y, u₂] using congrArg τ h)
    have hu12 : u₁ ≠ u₂ := fun h ↦ hzz.symm (by simpa [u₁, u₂] using congrArg τ h)
    rw [Finset.card_insert_of_notMem (by simp [hkk1, hku1, hku2]),
      Finset.card_insert_of_notMem (by simp [hk1u1, hk1u2]),
      Finset.card_pair hu12]
  let ι := S.orderEmbOfFin hS
  have hex : ∀ w ∈ S, ∃ a : Fin 4, ι a = w := fun w hw ↦ (Finset.range_orderEmbOfFin S hS).ge hw
  obtain ⟨a, ha⟩ := hex k (by simp [S]); obtain ⟨b, hb⟩ := hex (k + 1) (by simp [S])
  obtain ⟨c₁, hc₁⟩ := hex u₁ (by simp [S]); obtain ⟨c₂, hc₂⟩ := hex u₂ (by simp [S])
  have hab_lt : a < b := by rw [← ι.lt_iff_lt, ha, hb, Fin.lt_def, hk1]; omega
  have hb_succ : b = a + 1 := by
    have hle : (b : ℕ) ≤ (a : ℕ) + 1 := by
      by_contra hgt; let c : Fin 4 := ⟨(a : ℕ) + 1, by have := b.isLt; omega⟩
      have h1 := Fin.lt_def.mp (ι.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp [c]; omega :
        (a : ℕ) < (c : ℕ))))
      have h2 := Fin.lt_def.mp (ι.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp [c]; omega :
        (c : ℕ) < (b : ℕ))))
      rw [ha] at h1; rw [hb, hk1] at h2; omega
    exact Fin.ext (by rw [Fin.val_add, show ((1 : Fin 4) : ℕ) = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : (a : ℕ) + 1 < 4)]; omega)
  refine ⟨ι, fun hmem ↦ ?_⟩; let π := standardizePerm ι τ
  have hπ1 : (π a : ℕ) < (π c₁ : ℕ) ∧ (π c₁ : ℕ) < (π b : ℕ) :=
    ⟨(standardizePerm_lt_iff _ _ _ _).mpr (by rw [ha, hc₁]; simpa [x, u₁] using hxz1),
     (standardizePerm_lt_iff _ _ _ _).mpr (by rw [hc₁, hb]; simpa [y, u₁] using hz1y)⟩
  have hπ2 : (π c₂ : ℕ) < (π a : ℕ) ∨ (π b : ℕ) < (π c₂ : ℕ) := hz₂.elim
    (fun h ↦ Or.inl ((standardizePerm_lt_iff _ _ _ _).mpr (by
      rw [hc₂, ha]; simpa [x, u₂] using h)))
    (fun h ↦ Or.inr ((standardizePerm_lt_iff _ _ _ _).mpr (by
      rw [hb, hc₂]; simpa [y, u₂] using h)))
  have hbad : π b = π a + 1 ∨ π b = π a - 1 := by
    rw [hb_succ]; rcases (mem_dihedralSubgroup_iff_cyclic π).mp hmem with h1 | h1 <;>
      [left; right] <;> exact h1 a
  have ha4 := (π a).isLt; have hb4 := (π b).isLt
  have hc14 := (π c₁).isLt; have hc24 := (π c₂).isLt; have h14 : ((1 : Fin 4) : ℕ) = 1 := rfl
  rcases hbad with hadd | hsub
  · have : (π b : ℕ) = ((π a : ℕ) + 1) % 4 := by rw [hadd, Fin.val_add, h14]
    omega
  · have : (π a : ℕ) = ((π b : ℕ) + 1) % 4 := by
      rw [← (eq_add_of_sub_eq hsub.symm).symm, Fin.val_add, h14]
    rcases hπ2 with h2 | h2 <;> omega

/-- Lemma 5.3 (`\label{lem:pattern}`, L714--729): for `n ≥ 4`, `τ ∈ D_n` iff every 4-element
standardization `standardizePerm ι τ` lies in `D_4`. -/
theorem mem_dihedralSubgroup_iff_forall_standardizePerm {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    (τ : Equiv.Perm (Fin n)) :
    τ ∈ dihedralSubgroup n ↔
      ∀ ι : Fin 4 ↪o Fin n, standardizePerm ι τ ∈ dihedralSubgroup 4 := by
  have hrev4 : Fin.revPerm ∈ dihedralSubgroup 4 :=
    mem_dihedralSubgroup_iff.mpr ⟨DihedralGroup.sr 0, dihedralPermHom_sr_zero 4⟩
  constructor
  · intro hτ ι; rcases (mem_dihedralSubgroup_iff_cyclic τ).mp hτ with hplus | hminus
    · exact standardizePerm_dihedral_r ι hplus
    · have hstd := standardizePerm_dihedral_r ι (τ := Fin.revPerm * τ) fun i ↦ by
        simp [Equiv.Perm.mul_apply, hminus i, fin_rev_sub_one]
      rw [standardizePerm_revPerm_mul] at hstd; rw [← revPerm_mul_inv (standardizePerm ι τ)]
      exact (dihedralSubgroup 4).mul_mem hrev4 hstd
  · intro hstd; by_contra hnot
    obtain ⟨k, hk, hne1, hne2⟩ : ∃ k : Fin n, (k : ℕ) + 1 < n ∧
        τ (k + 1) ≠ τ k + 1 ∧ τ (k + 1) ≠ τ k - 1 := by
      by_contra hno; push Not at hno
      exact hnot (mem_dihedralSubgroup_of_adj_diff (by omega)
        fun k hk ↦ Classical.or_iff_not_imp_left.mpr (hno k hk))
    have hk_ne : k ≠ k + 1 := Fin.ne_of_lt (Fin.lt_def.mpr (by
      rw [Fin.val_add, fin_val_one_of_two_le (by omega), Nat.mod_eq_of_lt hk]; omega))
    rcases lt_or_gt_of_ne fun h ↦ hk_ne (τ.injective h) with hlt | hgt
    · exact (not_std_dihedral_of_bad_adj_lt hn τ k hk hlt hne1 hne2).elim fun ι hι ↦ hι (hstd ι)
    · let τ' := Fin.revPerm * τ
      obtain ⟨ι, hι⟩ := not_std_dihedral_of_bad_adj_lt hn τ' k hk
        (by simp [τ', Equiv.Perm.mul_apply, hgt])
        (fun heq ↦ hne2 (Fin.revPerm.injective <| by
          simpa [τ', Equiv.Perm.mul_apply, fin_rev_sub_one] using heq))
        (fun heq ↦ hne1 (Fin.revPerm.injective <| by
          simpa [τ', Equiv.Perm.mul_apply, fin_rev_add_one] using heq))
      apply hι; rw [standardizePerm_revPerm_mul]
      exact (dihedralSubgroup 4).mul_mem hrev4 (hstd ι)

end LemmaPattern

/-! ### 4. Balanced quadruples and the dihedral threshold (Theorem 5.2, item 2) -/

section BalancedQuadAndThreshold

/-- A quadruple `(π₁, π₂, π₃, π₄)` is balanced (`eq:bal`, L797--799) if for every `i`,
`{π₁ i, π₄ i} = {π₂ i, π₃ i}` as multisets. -/
def IsBalancedQuad {n : ℕ} (π₁ π₂ π₃ π₄ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, (π₁ i = π₂ i ∧ π₄ i = π₃ i) ∨ (π₁ i = π₃ i ∧ π₄ i = π₂ i)

theorem isBalancedQuad_def {n : ℕ} (π₁ π₂ π₃ π₄ : Equiv.Perm (Fin n)) :
    IsBalancedQuad π₁ π₂ π₃ π₄ =
      (∀ i : Fin n, (π₁ i = π₂ i ∧ π₄ i = π₃ i) ∨ (π₁ i = π₃ i ∧ π₄ i = π₂ i)) := by rfl

@[simp]
theorem isBalancedQuad_iff {n : ℕ} (π₁ π₂ π₃ π₄ : Equiv.Perm (Fin n)) :
    IsBalancedQuad π₁ π₂ π₃ π₄ ↔
      ∀ i : Fin n, (π₁ i = π₂ i ∧ π₄ i = π₃ i) ∨ (π₁ i = π₃ i ∧ π₄ i = π₂ i) := by rfl

/-- Alternating `invLength` sum `ℓ(π₁) - ℓ(π₂) - ℓ(π₃) + ℓ(π₄)`. -/
def altInvLength {n : ℕ} (π₁ π₂ π₃ π₄ : Equiv.Perm (Fin n)) : ℤ :=
  (π₁.invLength : ℤ) - (π₂.invLength : ℤ) - (π₃.invLength : ℤ) + (π₄.invLength : ℤ)

theorem altInvLength_def {n : ℕ} (π₁ π₂ π₃ π₄ : Equiv.Perm (Fin n)) :
    altInvLength π₁ π₂ π₃ π₄ =
      (π₁.invLength : ℤ) - (π₂.invLength : ℤ) - (π₃.invLength : ℤ) + (π₄.invLength : ℤ) := by
  rfl

/-- The Monge trace identity (`eq:monge`, L801--806) for any balanced quadruple. -/
theorem σTrace_alternating_eq_zero_of_isBalancedQuad {n : ℕ} {R : Type*} [AddCommGroup R]
    {π₁ π₂ π₃ π₄ : Equiv.Perm (Fin n)} (h : IsBalancedQuad π₁ π₂ π₃ π₄)
    (Λ : Matrix (Fin n) (Fin n) R) :
    σTrace π₁ Λ - σTrace π₂ Λ - σTrace π₃ Λ + σTrace π₄ Λ = 0 := by
  simp only [σTrace_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases h i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

theorem isBalancedQuad_mul_left {n : ℕ} (τ : Equiv.Perm (Fin n))
    {π₁ π₂ π₃ π₄ : Equiv.Perm (Fin n)} (h : IsBalancedQuad π₁ π₂ π₃ π₄) :
    IsBalancedQuad (τ * π₁) (τ * π₂) (τ * π₃) (τ * π₄) := fun i ↦ by
  rcases h i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;> simp [Equiv.Perm.mul_apply, h1, h2]

theorem altInvLength_dihedral_mul_left {n : ℕ} [NeZero n] {δ : Equiv.Perm (Fin n)}
    (hδ : δ ∈ dihedralSubgroup n) {π₁ π₂ π₃ π₄ : Equiv.Perm (Fin n)}
    (h : IsBalancedQuad π₁ π₂ π₃ π₄) :
    ∃ s : ℤˣ,
      altInvLength (δ * π₁) (δ * π₂) (δ * π₃) (δ * π₄) =
        (s : ℤ) * altInvLength π₁ π₂ π₃ π₄ := by
  obtain ⟨g, rfl⟩ := mem_dihedralSubgroup_iff.mp hδ
  obtain ⟨Λ₀, hΛ₀⟩ := exists_int_converter_of_dihedral n g; refine ⟨dihedralSignHom n g, ?_⟩
  have hid : ∀ ν : Equiv.Perm (Fin n), ((dihedralPermHom n g * ν).invLength : ℤ) =
      (dihedralSignHom n g : ℤ) * (ν.invLength : ℤ) + σTrace ν Λ₀ := fun ν ↦ by linarith [hΛ₀ ν]
  simp only [altInvLength_def, hid]; linarith [σTrace_alternating_eq_zero_of_isBalancedQuad h Λ₀]

theorem zpow_altInvLength_eq_of_mem_fiber {n : ℕ} {q r : ℂ} (hq : q ≠ 0) (hr : r ≠ 0)
    {τ : Equiv.Perm (Fin n)} {Λ : Matrix (Fin n) (Fin n) ℝ}
    (hΛ : Λ ∈ permConverterFiber n q τ r)
    {π₁ π₂ π₃ π₄ : Equiv.Perm (Fin n)} (hbal : IsBalancedQuad π₁ π₂ π₃ π₄) :
    q ^ altInvLength (τ * π₁) (τ * π₂) (τ * π₃) (τ * π₄) =
      r ^ altInvLength π₁ π₂ π₃ π₄ := by
  have hz : ∀ ν : Equiv.Perm (Fin n),
      q ^ ((τ * ν).invLength : ℤ) = r ^ (ν.invLength : ℤ) * q ^ ((σTrace ν Λ : ℝ) : ℂ) :=
    fun ν ↦ by simpa [_root_.zpow_natCast] using (mem_permConverterFiber_iff_forall_perm hq).mp hΛ ν
  have hdiv : ∀ (z : ℂ), z ≠ 0 → ∀ a b c d : ℤ,
      z ^ (a - b - c + d) = (z ^ a * z ^ d) / (z ^ b * z ^ c) := fun z hz0 a b c d ↦ by
    rw [show a - b - c + d = (a + d) - (b + c) by ring, _root_.zpow_sub₀ hz0,
      _root_.zpow_add₀ hz0, _root_.zpow_add₀ hz0]
  have h0 : ((σTrace π₁ Λ : ℝ) : ℂ) + (σTrace π₄ Λ : ℝ) -
      ((σTrace π₂ Λ : ℝ) + (σTrace π₃ Λ : ℝ)) = 0 := by
    exact_mod_cast (by linarith [σTrace_alternating_eq_zero_of_isBalancedQuad hbal Λ] :
      σTrace π₁ Λ + σTrace π₄ Λ - (σTrace π₂ Λ + σTrace π₃ Λ) = 0)
  have hqtr : (q ^ ((σTrace π₁ Λ : ℝ) : ℂ) * q ^ ((σTrace π₄ Λ : ℝ) : ℂ)) /
      (q ^ ((σTrace π₂ Λ : ℝ) : ℂ) * q ^ ((σTrace π₃ Λ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ hq, ← Complex.cpow_add _ _ hq, ← Complex.cpow_sub _ _ hq, h0,
      Complex.cpow_zero]
  rw [altInvLength_def, altInvLength_def, hdiv q hq, hdiv r hr, hz π₁, hz π₂, hz π₃, hz π₄,
    mul_mul_mul_comm (r ^ (π₁.invLength : ℤ)), mul_mul_mul_comm (r ^ (π₂.invLength : ℤ)),
    mul_div_mul_comm, hqtr, mul_one]

private lemma finFour_witness_exists :
    ∃ π₁ π₂ π₃ π₄ : Equiv.Perm (Fin 4),
      IsBalancedQuad π₁ π₂ π₃ π₄ ∧ altInvLength π₁ π₂ π₃ π₄ = 0 ∧
        altInvLength (Equiv.swap (0 : Fin 4) 1 * π₁) (Equiv.swap 0 1 * π₂)
          (Equiv.swap 0 1 * π₃) (Equiv.swap 0 1 * π₄) = 2 := by
  refine ⟨Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 2 3, Equiv.swap 1 2 * Equiv.swap 2 3,
    Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 2 3, fun i ↦ by fin_cases i <;> decide, ?_, ?_⟩ <;>
    simp only [altInvLength_def, Equiv.Perm.invLength_def, Finset.inversions_univ] <;> decide

private def d4Perm : DihedralGroup 4 → Equiv.Perm (Fin 4)
  | DihedralGroup.r k => Equiv.addRight ⟨k.val, ZMod.val_lt k⟩
  | DihedralGroup.sr k => (Equiv.addRight ⟨k.val, ZMod.val_lt k⟩).trans Fin.revPerm

private lemma dihedralPermHom_four_eq (g : DihedralGroup 4) : dihedralPermHom 4 g = d4Perm g := by
  rcases g with k | k <;> ext i <;> simp [d4Perm, dihedralPermHom_r, dihedralPermHom_sr]

private lemma finFour_witness_of_not_dihedral {τ : Equiv.Perm (Fin 4)}
    (hτ : τ ∉ dihedralSubgroup 4) :
    ∃ π₁ π₂ π₃ π₄ : Equiv.Perm (Fin 4), IsBalancedQuad π₁ π₂ π₃ π₄ ∧
      altInvLength π₁ π₂ π₃ π₄ = 0 ∧
      (altInvLength (τ * π₁) (τ * π₂) (τ * π₃) (τ * π₄) = 2 ∨
        altInvLength (τ * π₁) (τ * π₂) (τ * π₃) (τ * π₄) = -2) := by
  have hall : ∀ σ : Equiv.Perm (Fin 4), (∃ g : DihedralGroup 4, d4Perm g = σ) ∨
      ∃ g₁ g₂ : DihedralGroup 4, σ = d4Perm g₁ * Equiv.swap 0 1 * d4Perm g₂ := by decide
  obtain ⟨g₁, g₂, hdecomp⟩ : ∃ g₁ g₂ : DihedralGroup 4,
      τ = dihedralPermHom 4 g₁ * Equiv.swap 0 1 * dihedralPermHom 4 g₂ := by
    rcases hall τ with ⟨g, hg⟩ | ⟨g₁, g₂, h⟩
    · exact absurd (mem_dihedralSubgroup_iff.mpr ⟨g, (dihedralPermHom_four_eq g).trans hg⟩) hτ
    · exact ⟨g₁, g₂, by simp [dihedralPermHom_four_eq, h]⟩
  obtain ⟨π₁, π₂, π₃, π₄, hbal, h0, h2⟩ := finFour_witness_exists
  let δ₁ := dihedralPermHom 4 g₁; let δ₂ := dihedralPermHom 4 g₂
  have hδ₂inv : δ₂⁻¹ ∈ dihedralSubgroup 4 :=
    (dihedralSubgroup 4).inv_mem (mem_dihedralSubgroup_iff.mpr ⟨g₂, rfl⟩)
  refine ⟨δ₂⁻¹ * π₁, δ₂⁻¹ * π₂, δ₂⁻¹ * π₃, δ₂⁻¹ * π₄, isBalancedQuad_mul_left δ₂⁻¹ hbal, ?_, ?_⟩
  · obtain ⟨_, hs₂⟩ := altInvLength_dihedral_mul_left hδ₂inv hbal; rw [hs₂, h0, mul_zero]
  · have hm : ∀ π : Equiv.Perm (Fin 4), τ * (δ₂⁻¹ * π) = δ₁ * (Equiv.swap 0 1 * π) :=
      fun π ↦ by rw [hdecomp]; simp only [δ₁, δ₂, mul_assoc, mul_inv_cancel_left]
    rw [hm π₁, hm π₂, hm π₃, hm π₄]
    obtain ⟨s₁, hs₁⟩ := altInvLength_dihedral_mul_left
      (mem_dihedralSubgroup_iff.mpr ⟨g₁, rfl⟩) (isBalancedQuad_mul_left (Equiv.swap 0 1) hbal)
    rw [hs₁, h2]; rcases Int.units_eq_one_or s₁ with rfl | rfl <;> simp

private lemma altInvLength_eq_of_embed {n : ℕ} (ι e₂ : Fin 4 ↪o Fin n)
    (σ₁ σ₂ σ₃ σ₄ : Equiv.Perm (Fin n)) (ρ₁ ρ₂ ρ₃ ρ₄ : Equiv.Perm (Fin 4))
    (hbal : IsBalancedQuad ρ₁ ρ₂ ρ₃ ρ₄)
    (hon : (∀ a : Fin 4, σ₁ (ι a) = e₂ (ρ₁ a)) ∧ (∀ a : Fin 4, σ₂ (ι a) = e₂ (ρ₂ a)) ∧
      (∀ a : Fin 4, σ₃ (ι a) = e₂ (ρ₃ a)) ∧ (∀ a : Fin 4, σ₄ (ι a) = e₂ (ρ₄ a)))
    (hoff : ∀ i : Fin n, i ∉ Set.range ι → σ₁ i = σ₂ i ∧ σ₂ i = σ₃ i ∧ σ₃ i = σ₄ i) :
    altInvLength σ₁ σ₂ σ₃ σ₄ = altInvLength ρ₁ ρ₂ ρ₃ ρ₄ := by
  classical
  let indN : Equiv.Perm (Fin n) → Fin n × Fin n → ℤ := fun σ p ↦ if σ p.2 < σ p.1 then 1 else 0
  let Pn := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  let P4 := Finset.univ.filter fun q : Fin 4 × Fin 4 ↦ q.1 < q.2
  let f : Fin 4 × Fin 4 → Fin n × Fin n := fun q ↦ (ι q.1, ι q.2)
  have hsub : P4.image f ⊆ Pn := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨⟨a, b⟩, hab, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ι.lt_iff_lt.mpr (Finset.mem_filter.mp hab).2⟩
  have hzero : ∀ p ∈ Pn \ P4.image f, indN σ₁ p - indN σ₂ p - indN σ₃ p + indN σ₄ p = 0 := by
    rintro ⟨i, j⟩ hp; rw [Finset.mem_sdiff] at hp; have hij := (Finset.mem_filter.mp hp.1).2
    by_cases hi : i ∈ Set.range ι <;> by_cases hj : j ∈ Set.range ι
    · rcases hi with ⟨a, rfl⟩; rcases hj with ⟨b, rfl⟩
      exact absurd (Finset.mem_image.mpr ⟨(a, b), by simp [P4, ι.lt_iff_lt.mp hij], rfl⟩) hp.2
    · rcases hi with ⟨a, rfl⟩; obtain ⟨j12, j23, j34⟩ := hoff j hj
      simp only [indN, j12, j23, j34, hon.1 a, hon.2.1 a, hon.2.2.1 a, hon.2.2.2 a]
      rcases hbal a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2] <;> ring
    · rcases hj with ⟨b, rfl⟩; obtain ⟨i12, i23, i34⟩ := hoff i hi
      simp only [indN, i12, i23, i34, hon.1 b, hon.2.1 b, hon.2.2.1 b, hon.2.2.2 b]
      rcases hbal b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2] <;> ring
    · obtain ⟨i12, i23, i34⟩ := hoff i hi; obtain ⟨j12, j23, j34⟩ := hoff j hj
      simp only [indN, i12, i23, i34, j12, j23, j34]; ring
  simp only [altInvLength_def, invLength_eq_sum_ind, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  rw [← Finset.sum_sdiff hsub, Finset.sum_eq_zero hzero, zero_add, Finset.sum_image fun _ _ _ _ h ↦
      Prod.ext (ι.injective (Prod.mk.inj h).1) (ι.injective (Prod.mk.inj h).2)]
  exact Finset.sum_congr rfl fun ⟨_, _⟩ _ ↦ by
    simp only [hon.1, hon.2.1, hon.2.2.1, hon.2.2.2, e₂.lt_iff_lt]

/-- Necessary condition for `permConverterExponents n q τ` when `n ≥ 4` and `τ ∉ D_n`:
it forces `q ^ 2 = 1` (so `q = 1` or `q = -1`), regardless of whether `|q| ≠ 1` or `|q| = 1`. -/
theorem q_sq_eq_one_of_mem_permConverterExponents_not_mem_dihedral {n : ℕ} (hn : 4 ≤ n)
    {q : ℂ} (hq : q ≠ 0) {τ : Equiv.Perm (Fin n)}
    (hnot : have : NeZero n := ⟨by omega⟩; τ ∉ dihedralSubgroup n)
    (hne : (permConverterExponents n q τ).Nonempty) : q ^ 2 = 1 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨Λ, hΛ⟩ := hne; obtain ⟨r, hr, hΛr⟩ := mem_permConverterExponents_iff_exists_fiber.mp hΛ
  obtain ⟨ι, hι⟩ : ∃ ι : Fin 4 ↪o Fin n, standardizePerm ι τ ∉ dihedralSubgroup 4 := by
    by_contra hno; push Not at hno
    exact hnot ((mem_dihedralSubgroup_iff_forall_standardizePerm hn τ).mpr hno)
  obtain ⟨π₁, π₂, π₃, π₄, hbal4, h0, hpm2⟩ := finFour_witness_of_not_dihedral hι
  let πn := fun π : Equiv.Perm (Fin 4) ↦ π.viaEmbedding ι.toEmbedding
  have hvia : ∀ (π : Equiv.Perm (Fin 4)) (a : Fin 4), πn π (ι a) = ι (π a) :=
    fun π a ↦ Equiv.Perm.viaEmbedding_apply π ι.toEmbedding a
  have hbalN : IsBalancedQuad (πn π₁) (πn π₂) (πn π₃) (πn π₄) := fun i ↦ by
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hi; rcases hbal4 a with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨by rw [hvia, hvia, h1], by rw [hvia, hvia, h2]⟩
      · right; exact ⟨by rw [hvia, hvia, h1], by rw [hvia, hvia, h2]⟩
    · left; simp [πn, Equiv.Perm.viaEmbedding_apply_of_notMem _ ι.toEmbedding i hi]
  have halt0 : altInvLength (πn π₁) (πn π₂) (πn π₃) (πn π₄) = 0 :=
    (altInvLength_eq_of_embed ι ι _ _ _ _ π₁ π₂ π₃ π₄ hbal4 ⟨hvia π₁, hvia π₂, hvia π₃, hvia π₄⟩
      fun i hi ↦ by
        simp [πn, Equiv.Perm.viaEmbedding_apply_of_notMem _ ι.toEmbedding i hi]).trans h0
  obtain ⟨e₂, he₂⟩ := exists_orderEmb_standardizePerm ι τ
  have halt_pm2 : altInvLength (τ * πn π₁) (τ * πn π₂) (τ * πn π₃) (τ * πn π₄) = 2 ∨
      altInvLength (τ * πn π₁) (τ * πn π₂) (τ * πn π₃) (τ * πn π₄) = -2 := by
    rw [altInvLength_eq_of_embed ι e₂ _ _ _ _ (standardizePerm ι τ * π₁)
      (standardizePerm ι τ * π₂) (standardizePerm ι τ * π₃) (standardizePerm ι τ * π₄)
      (isBalancedQuad_mul_left (standardizePerm ι τ) hbal4)
      ⟨fun _ ↦ by simp [hvia, he₂], fun _ ↦ by simp [hvia, he₂],
        fun _ ↦ by simp [hvia, he₂], fun _ ↦ by simp [hvia, he₂]⟩
      fun i hi ↦ by simp [Equiv.Perm.mul_apply, πn,
        Equiv.Perm.viaEmbedding_apply_of_notMem _ ι.toEmbedding i hi]]
    exact hpm2
  have hrel := zpow_altInvLength_eq_of_mem_fiber hq hr hΛr hbalN
  rw [halt0, zpow_zero] at hrel; rcases halt_pm2 with h2 | hneg2
  · rw [h2] at hrel; exact_mod_cast hrel
  · rw [hneg2, _root_.zpow_neg] at hrel; exact inv_eq_one.mp (by exact_mod_cast hrel)

/-- Theorem 5.2(2) threshold (`\label{thm:permutational}`, L694--704, L848--865): for all `n ≥ 4`
and all `q ∉ {-1, 0, 1}` (both `|q| ≠ 1` and `|q| = 1`), `permConverterExponents n q τ` is
nonempty iff `τ ∈ dihedralSubgroup n`. -/
theorem permConverterExponents_nonempty_iff_mem_dihedralSubgroup {n : ℕ} (hn : 4 ≤ n)
    {q : ℂ} (hq : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1) (τ : Equiv.Perm (Fin n)) :
    have : NeZero n := ⟨by omega⟩
    (permConverterExponents n q τ).Nonempty ↔ τ ∈ dihedralSubgroup n := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun hne ↦ ?_, dihedral_mem_permConverterExponents hq⟩; by_contra hnot
  rcases sq_eq_one_iff.mp
    (q_sq_eq_one_of_mem_permConverterExponents_not_mem_dihedral hn hq hnot hne) with rfl | rfl
  · exact hq1 rfl
  · exact hqm1 rfl

theorem permConverterExponents_eq_fiber_of_nonempty {n : ℕ} (hn : 3 ≤ n) {q r : ℂ}
    (hq : q ≠ 0) (hr : r ≠ 0) {τ : Equiv.Perm (Fin n)}
    (hne : (permConverterFiber n q τ r).Nonempty) :
    permConverterExponents n q τ = permConverterFiber n q τ r := by
  ext Λ; rw [mem_permConverterExponents_iff_exists_fiber]
  refine ⟨fun ⟨r', hr', hΛ⟩ ↦ ?_, fun h ↦ ⟨r, hr, h⟩⟩
  obtain ⟨Λ₀, hΛ₀⟩ := hne; rwa [permConverterFiber_target_unique hn hq hr' hr hΛ hΛ₀] at hΛ

theorem permConverterExponents_dihedral_r_eq_fiber {n : ℕ} (hn : 3 ≤ n) {q : ℂ} (hq : q ≠ 0)
    (k : ZMod n) :
    have : NeZero n := ⟨by omega⟩
    permConverterExponents n q (dihedralPermHom n (DihedralGroup.r k)) =
      permConverterFiber n q (dihedralPermHom n (DihedralGroup.r k)) q :=
  let _ : NeZero n := ⟨by omega⟩
  permConverterExponents_eq_fiber_of_nonempty hn hq hq
    (dihedral_r_permConverterFiber_nonempty n hq k)

theorem permConverterExponents_dihedral_sr_eq_fiber {n : ℕ} (hn : 3 ≤ n) {q : ℂ} (hq : q ≠ 0)
    (k : ZMod n) :
    have : NeZero n := ⟨by omega⟩
    permConverterExponents n q (dihedralPermHom n (DihedralGroup.sr k)) =
      permConverterFiber n q (dihedralPermHom n (DihedralGroup.sr k)) q⁻¹ :=
  let _ : NeZero n := ⟨by omega⟩
  permConverterExponents_eq_fiber_of_nonempty hn hq (inv_ne_zero hq)
    (dihedral_sr_permConverterFiber_nonempty n hq k)

theorem permConverterExponents_dihedral_r_coset {n : ℕ} (hn : 3 ≤ n) {q : ℂ} (hq : q ≠ 0)
    (hq1 : ‖q‖ ≠ 1) (k : ZMod n) :
    have : NeZero n := ⟨by omega⟩
    ∃ Λ₀ ∈ permConverterFiber n q (dihedralPermHom n (DihedralGroup.r k)) q,
      permConverterExponents n q (dihedralPermHom n (DihedralGroup.r k)) =
        { Λ : Matrix (Fin n) (Fin n) ℝ | ∃ R ∈ preserverSubmodule n, Λ = Λ₀ + R } :=
  let _ : NeZero n := ⟨by omega⟩
  let ⟨Λ₀, hΛ₀⟩ := dihedral_r_permConverterFiber_nonempty n hq k
  ⟨Λ₀, hΛ₀, (permConverterExponents_dihedral_r_eq_fiber hn hq k).trans
    (permConverterFiber_eq_coset_of_mem hq hq1 hΛ₀)⟩

theorem permConverterExponents_dihedral_sr_coset {n : ℕ} (hn : 3 ≤ n) {q : ℂ} (hq : q ≠ 0)
    (hq1 : ‖q‖ ≠ 1) (k : ZMod n) :
    have : NeZero n := ⟨by omega⟩
    ∃ Λ₀ ∈ permConverterFiber n q (dihedralPermHom n (DihedralGroup.sr k)) q⁻¹,
      permConverterExponents n q (dihedralPermHom n (DihedralGroup.sr k)) =
        { Λ : Matrix (Fin n) (Fin n) ℝ | ∃ R ∈ preserverSubmodule n, Λ = Λ₀ + R } :=
  let _ : NeZero n := ⟨by omega⟩
  let ⟨Λ₀, hΛ₀⟩ := dihedral_sr_permConverterFiber_nonempty n hq k
  ⟨Λ₀, hΛ₀, (permConverterExponents_dihedral_sr_eq_fiber hn hq k).trans
    (permConverterFiber_eq_coset_of_mem hq hq1 hΛ₀)⟩

end BalancedQuadAndThreshold

end Papers.arxiv_2605_24349
