module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisen Ding, Xiangyi Peng, Dongling Wang,
   "Temporal Two-Grid Compact Difference Scheme for Benjamin-Bona-Mahony-Burgers Equation",
   arXiv:2601.00193, https://arxiv.org/abs/2601.00193. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00193.ConservationSolvability

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2601_00193.Defs
import Papers.arxiv_2601_00193.GridLemmas
import Papers.arxiv_2601_00193.Stability
import Papers.arxiv_2601_00193.Step1L2Stencil

/-!
# Step I Literal $L^2$-RHS Perturbation Instability Counterexample

Constructs an explicit pure-rational family on $M = 2k$ ($k \ge 500$, $L = 1$, $\mu = \lambda = 1$,
$T = 1/10$, $N_c = 1$, $\phi = 0$, $E_0 = 0$, $r = 0$, satisfying $2 R_1 \tau_c = 1/4 < 1/3$)
showing $\|\varepsilon_c^1\|^2 / \|\zeta\|^2 \to \infty$ as $M \to \infty$, refuting any
mesh-independent constant $C$ for literal $\|\zeta\|^2$ on the RHS of Theorem 5.4 Eq. (5.39)
(`V2.tex:1167-1168`) even under the coarse time-step condition.

## Source correspondence

- `V2.tex` (`arXiv:2601.00193v1`), Section 5.4 (`V2.tex:1165-1175`).
- `README.md#formalization-notes`, Item 4.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2601_00193

private lemma zmod_val_eq_of_cast {M : ℕ} {x : ZMod M} {b : ℕ} (hb : b < M)
    (heq : (b : ZMod M) = x) : x.val = b := by
  rw [← heq, ZMod.val_natCast, Nat.mod_eq_of_lt hb]

private lemma exists_nonneg_sub_500 {k : ℕ} (hk : 500 ≤ k) :
    ∃ t : ℝ, 0 ≤ t ∧ (k : ℝ) = t + 500 :=
  ⟨(k : ℝ) - 500, sub_nonneg.mpr (by exact_mod_cast hk), by ring⟩

private lemma step1CexZ0_patch_km2 {k : ℕ} [NeZero (2 * k)] (hk : 500 ≤ k) :
    |step1CexZ0 k ((k - 2 : ℕ) : ZMod (2 * k))| ≤ 3 * ((2 * k : ℕ) : ℝ) := by
  have hh : spatialStep 1 (2 * k) = 1 / ((2 * k : ℕ) : ℝ) := spatialStep_apply 1 (2 * k)
  have hM_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ne : ((2 * k : ℕ) : ℝ) ≠ 0 := hM_pos.ne'
  rw [step1CexZ0_eq_stencilZ0, hh]
  have hm2 : ((k - 2 : ℕ) : ZMod (2 * k)) - 2 = ((k - 4 : ℕ) : ZMod (2 * k)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hm1 : ((k - 2 : ℕ) : ZMod (2 * k)) - 1 = ((k - 3 : ℕ) : ZMod (2 * k)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hp1 : ((k - 2 : ℕ) : ZMod (2 * k)) + 1 = ((k - 1 : ℕ) : ZMod (2 * k)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hp2 : ((k - 2 : ℕ) : ZMod (2 * k)) + 2 = (k : ZMod (2 * k)) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hm2, hm1, hp1, hp2,
    step1CexGOdd_eval_nat (by omega) (k - 4) (by omega) (by omega),
    step1CexGOdd_eval_nat (by omega) (k - 3) (by omega) (by omega),
    step1CexGOdd_eval_nat (by omega) (k - 2) (by omega) (by omega),
    step1CexGOdd_eval_nat (by omega) (k - 1) (by omega) (by omega),
    step1CexGOdd_eval_k (by omega)]
  have hvk1 : ((k - 1 : ℕ) : ZMod (2 * k)).val = k - 1 := zmod_val_eq_of_cast (by omega) rfl
  have hvkm2 : ((k - 2 : ℕ) : ZMod (2 * k)).val = k - 2 := zmod_val_eq_of_cast (by omega) rfl
  have hvkm3 : ((k - 3 : ℕ) : ZMod (2 * k)).val = k - 3 := zmod_val_eq_of_cast (by omega) rfl
  have hψ1_km2 : step1CexPsi1 k ((k - 2 : ℕ) : ZMod (2 * k)) = 0 :=
    step1CexPsi1_zero_of (by rw [hvkm2]; omega) (by rw [hvkm2]; omega)
      (by rw [hvkm2]; omega) (by rw [hvkm2]; omega) (by rw [hvkm2]; omega)
  have hψ1_km1 : step1CexPsi1 k ((k - 1 : ℕ) : ZMod (2 * k)) =
      -(435 / 247 : ℝ) * ((2 * k : ℕ) : ℝ) := by
    rw [step1CexPsi1_apply, hvk1]; simp
  have hψ2_km3 : step1CexPsi2 k ((k - 3 : ℕ) : ZMod (2 * k)) = 0 :=
    step1CexPsi2_zero_of (by rw [hvkm3]; omega) (by rw [hvkm3]; omega) (by rw [hvkm3]; omega)
      (by rw [hvkm3]; omega) (by rw [hvkm3]; omega) (by rw [hvkm3]; omega)
      (by rw [hvkm3]; omega) (by rw [hvkm3]; omega)
  have hψ2_km2 : step1CexPsi2 k ((k - 2 : ℕ) : ZMod (2 * k)) = 0 :=
    step1CexPsi2_zero_of (by rw [hvkm2]; omega) (by rw [hvkm2]; omega) (by rw [hvkm2]; omega)
      (by rw [hvkm2]; omega) (by rw [hvkm2]; omega) (by rw [hvkm2]; omega)
      (by rw [hvkm2]; omega) (by rw [hvkm2]; omega)
  have hψ2_km1 : step1CexPsi2 k ((k - 1 : ℕ) : ZMod (2 * k)) =
      (204363 / 90250 : ℝ) * ((2 * k : ℕ) : ℝ) := by
    rw [step1CexPsi2_apply, hvk1]
    simp [show k - 1 ≠ 0 by omega, show k - 1 ≠ 1 by omega, show k - 1 ≠ 2 by omega]
  rw [hψ1_km2, hψ1_km1, hψ2_km3, hψ2_km2, hψ2_km1,
    Nat.cast_sub (by omega), Nat.cast_sub (by omega),
    Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  rw [stencilZ0_apply, step1CexC_def, step1CexD_def]; dsimp only
  obtain ⟨t, ht, hk_t⟩ := exists_nonneg_sub_500 hk
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  rw [abs_le]
  constructor <;>
    · rw [← sub_nonneg]; field_simp [hM_ne, hk_ne]; rw [hk_t]; ring_nf; positivity

private lemma step1CexZ0_patch_km1 {k : ℕ} [NeZero (2 * k)] (hk : 500 ≤ k) :
    |step1CexZ0 k ((k - 1 : ℕ) : ZMod (2 * k))| ≤ 23 * ((2 * k : ℕ) : ℝ) := by
  have hh : spatialStep 1 (2 * k) = 1 / ((2 * k : ℕ) : ℝ) := spatialStep_apply 1 (2 * k)
  have hM_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ne : ((2 * k : ℕ) : ℝ) ≠ 0 := hM_pos.ne'
  rw [step1CexZ0_eq_stencilZ0, hh]
  have hm2 : ((k - 1 : ℕ) : ZMod (2 * k)) - 2 = ((k - 3 : ℕ) : ZMod (2 * k)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hm1 : ((k - 1 : ℕ) : ZMod (2 * k)) - 1 = ((k - 2 : ℕ) : ZMod (2 * k)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hp1 : ((k - 1 : ℕ) : ZMod (2 * k)) + 1 = (k : ZMod (2 * k)) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hp2 : ((k - 1 : ℕ) : ZMod (2 * k)) + 2 = (k : ZMod (2 * k)) + 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hm2, hm1, hp1, hp2,
    step1CexGOdd_eval_nat (by omega) (k - 3) (by omega) (by omega),
    step1CexGOdd_eval_nat (by omega) (k - 2) (by omega) (by omega),
    step1CexGOdd_eval_nat (by omega) (k - 1) (by omega) (by omega),
    step1CexGOdd_eval_k (by omega), step1CexGOdd_k_add_one (by omega)]
  have hvk1 : ((k - 1 : ℕ) : ZMod (2 * k)).val = k - 1 := zmod_val_eq_of_cast (by omega) rfl
  have hvkm2 : ((k - 2 : ℕ) : ZMod (2 * k)).val = k - 2 := zmod_val_eq_of_cast (by omega) rfl
  have hvk : (k : ZMod (2 * k)).val = k := zmod_val_eq_of_cast (by omega) rfl
  have hψ1_km1 : step1CexPsi1 k ((k - 1 : ℕ) : ZMod (2 * k)) =
      -(435 / 247 : ℝ) * ((2 * k : ℕ) : ℝ) := by
    rw [step1CexPsi1_apply, hvk1]; simp
  have hψ1_k : step1CexPsi1 k (k : ZMod (2 * k)) =
      (98071 / 9880 : ℝ) * ((2 * k : ℕ) : ℝ) := by
    rw [step1CexPsi1_apply, hvk]; simp [show k ≠ k - 1 by omega]
  have hψ2_km2 : step1CexPsi2 k ((k - 2 : ℕ) : ZMod (2 * k)) = 0 :=
    step1CexPsi2_zero_of (by rw [hvkm2]; omega) (by rw [hvkm2]; omega) (by rw [hvkm2]; omega)
      (by rw [hvkm2]; omega) (by rw [hvkm2]; omega) (by rw [hvkm2]; omega)
      (by rw [hvkm2]; omega) (by rw [hvkm2]; omega)
  have hψ2_km1 : step1CexPsi2 k ((k - 1 : ℕ) : ZMod (2 * k)) =
      (204363 / 90250 : ℝ) * ((2 * k : ℕ) : ℝ) := by
    rw [step1CexPsi2_apply, hvk1]
    simp [show k - 1 ≠ 0 by omega, show k - 1 ≠ 1 by omega, show k - 1 ≠ 2 by omega]
  have hψ2_k : step1CexPsi2 k (k : ZMod (2 * k)) =
      (11327661 / 7626125 : ℝ) * ((2 * k : ℕ) : ℝ) := by
    rw [step1CexPsi2_apply, hvk]
    simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ k - 1 by omega]
  rw [hψ1_km1, hψ1_k, hψ2_km2, hψ2_km1, hψ2_k,
    Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  rw [stencilZ0_apply, step1CexC_def, step1CexD_def]; dsimp only
  obtain ⟨t, ht, hk_t⟩ := exists_nonneg_sub_500 hk
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  rw [abs_le]
  constructor <;>
    · rw [← sub_nonneg]; field_simp [hM_ne, hk_ne]; rw [hk_t]; ring_nf; positivity

private lemma step1CexZ0_patch_k {k : ℕ} [NeZero (2 * k)] (hk : 500 ≤ k) :
    |step1CexZ0 k (k : ZMod (2 * k))| ≤ 41 * ((2 * k : ℕ) : ℝ) := by
  have hh : spatialStep 1 (2 * k) = 1 / ((2 * k : ℕ) : ℝ) := spatialStep_apply 1 (2 * k)
  have hM_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ne : ((2 * k : ℕ) : ℝ) ≠ 0 := hM_pos.ne'
  rw [step1CexZ0_eq_stencilZ0, hh]
  have hm2 : (k : ZMod (2 * k)) - 2 = ((k - 2 : ℕ) : ZMod (2 * k)) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hm1 : (k : ZMod (2 * k)) - 1 = ((k - 1 : ℕ) : ZMod (2 * k)) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hm2, hm1,
    step1CexGOdd_eval_nat (by omega) (k - 2) (by omega) (by omega),
    step1CexGOdd_eval_nat (by omega) (k - 1) (by omega) (by omega),
    step1CexGOdd_eval_k (by omega), step1CexGOdd_k_add_one (by omega),
    step1CexGOdd_k_add_two (by omega)]
  have hvk1 : ((k - 1 : ℕ) : ZMod (2 * k)).val = k - 1 := zmod_val_eq_of_cast (by omega) rfl
  have hvk : (k : ZMod (2 * k)).val = k := zmod_val_eq_of_cast (by omega) rfl
  have hvkp1 : ((k : ZMod (2 * k)) + 1).val = k + 1 := by
    apply zmod_val_eq_of_cast (by omega); push_cast; rfl
  have hψ1_k : step1CexPsi1 k (k : ZMod (2 * k)) =
      (98071 / 9880 : ℝ) * ((2 * k : ℕ) : ℝ) := by
    rw [step1CexPsi1_apply, hvk]; simp [show k ≠ k - 1 by omega]
  have hψ1_kp1 : step1CexPsi1 k ((k : ZMod (2 * k)) + 1) =
      (99383 / 2470 : ℝ) * ((2 * k : ℕ) : ℝ) := by
    rw [step1CexPsi1_apply, hvkp1]; simp [show k + 1 ≠ k - 1 by omega]
  have hψ2_km1 : step1CexPsi2 k ((k - 1 : ℕ) : ZMod (2 * k)) =
      (204363 / 90250 : ℝ) * ((2 * k : ℕ) : ℝ) := by
    rw [step1CexPsi2_apply, hvk1]
    simp [show k - 1 ≠ 0 by omega, show k - 1 ≠ 1 by omega, show k - 1 ≠ 2 by omega]
  have hψ2_k : step1CexPsi2 k (k : ZMod (2 * k)) =
      (11327661 / 7626125 : ℝ) * ((2 * k : ℕ) : ℝ) := by
    rw [step1CexPsi2_apply, hvk]
    simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ k - 1 by omega]
  have hψ2_kp1 : step1CexPsi2 k ((k : ZMod (2 * k)) + 1) =
      -(11327661 / 7626125 : ℝ) * ((2 * k : ℕ) : ℝ) := by
    rw [step1CexPsi2_apply, hvkp1]
    simp [show k + 1 ≠ 2 by omega, show k + 1 ≠ k - 1 by omega]
  rw [hψ1_k, hψ1_kp1, hψ2_km1, hψ2_k, hψ2_kp1,
    Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  rw [stencilZ0_apply, step1CexC_def, step1CexD_def]; dsimp only
  obtain ⟨t, ht, hk_t⟩ := exists_nonneg_sub_500 hk
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  rw [abs_le]
  constructor <;>
    · rw [← sub_nonneg]; field_simp [hM_ne, hk_ne]; rw [hk_t]; ring_nf; positivity

private lemma step1CexZ0_refl_bound {k : ℕ} [NeZero (2 * k)] (hk : 500 ≤ k)
    {p : ZMod (2 * k)} {B : ℝ} (hB : |step1CexZ0 k p| ≤ B * ((2 * k : ℕ) : ℝ)) :
    |step1CexZ0 k (1 - p)| ≤ (B + 1) * ((2 * k : ℕ) : ℝ) := by
  have hodd := step1CexZ0_odd (by omega : 8 ≤ k) p
  have hM : (2 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * k)
  rw [hodd, abs_le]; rw [abs_le] at hB
  constructor <;> linarith

private lemma ite_sq_nonneg {α : Type*} [DecidableEq α] (p q : α) (x : ℝ) :
    0 ≤ (if p = q then x ^ 2 else (0 : ℝ)) := by
  split_ifs <;> positivity

private lemma step1CexZ0_pointwise_sq {k : ℕ} [NeZero (2 * k)] (hk : 500 ≤ k)
    (p : ZMod (2 * k)) :
    let M : ℝ := ((2 * k : ℕ) : ℝ)
    step1CexZ0 k p ^ 2 ≤ 1 +
      (if p = (-2 : ZMod (2 * k)) then (1 * M) ^ 2 else 0) +
      (if p = (-1 : ZMod (2 * k)) then (20 * M) ^ 2 else 0) +
      (if p = (0 : ZMod (2 * k)) then (40 * M) ^ 2 else 0) +
      (if p = ((k - 2 : ℕ) : ZMod (2 * k)) then (3 * M) ^ 2 else 0) +
      (if p = ((k - 1 : ℕ) : ZMod (2 * k)) then (23 * M) ^ 2 else 0) +
      (if p = (k : ZMod (2 * k)) then (41 * M) ^ 2 else 0) +
      (if p = 1 - (-2 : ZMod (2 * k)) then (2 * M) ^ 2 else 0) +
      (if p = 1 - (-1 : ZMod (2 * k)) then (21 * M) ^ 2 else 0) +
      (if p = 1 - (0 : ZMod (2 * k)) then (41 * M) ^ 2 else 0) +
      (if p = 1 - ((k - 2 : ℕ) : ZMod (2 * k)) then (4 * M) ^ 2 else 0) +
      (if p = 1 - ((k - 1 : ℕ) : ZMod (2 * k)) then (24 * M) ^ 2 else 0) +
      (if p = 1 - (k : ZMod (2 * k)) then (42 * M) ^ 2 else 0) := by
  intro M
  have hlt := ZMod.val_lt p
  have hn1 := ite_sq_nonneg p (-2 : ZMod (2 * k)) (1 * M)
  have hn2 := ite_sq_nonneg p (-1 : ZMod (2 * k)) (20 * M)
  have hn3 := ite_sq_nonneg p (0 : ZMod (2 * k)) (40 * M)
  have hn4 := ite_sq_nonneg p ((k - 2 : ℕ) : ZMod (2 * k)) (3 * M)
  have hn5 := ite_sq_nonneg p ((k - 1 : ℕ) : ZMod (2 * k)) (23 * M)
  have hn6 := ite_sq_nonneg p (k : ZMod (2 * k)) (41 * M)
  have hn7 := ite_sq_nonneg p (1 - (-2 : ZMod (2 * k))) (2 * M)
  have hn8 := ite_sq_nonneg p (1 - (-1 : ZMod (2 * k))) (21 * M)
  have hn9 := ite_sq_nonneg p (1 - (0 : ZMod (2 * k))) (41 * M)
  have hn10 := ite_sq_nonneg p (1 - ((k - 2 : ℕ) : ZMod (2 * k))) (4 * M)
  have hn11 := ite_sq_nonneg p (1 - ((k - 1 : ℕ) : ZMod (2 * k))) (24 * M)
  have hn12 := ite_sq_nonneg p (1 - (k : ZMod (2 * k))) (42 * M)
  have hsq_of : ∀ {q : ZMod (2 * k)} {B : ℝ}, p = q → |step1CexZ0 k q| ≤ B * M →
      step1CexZ0 k p ^ 2 ≤ (B * M) ^ 2 := fun hpq hbd ↦ by
    rw [hpq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
  have hz : ((2 * k : ℕ) : ZMod (2 * k)) = 0 := ZMod.natCast_self (2 * k)
  rcases (by omega : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 ∨ p.val = 3 ∨
      (4 ≤ p.val ∧ p.val ≤ k - 3) ∨ p.val = k - 2 ∨ p.val = k - 1 ∨ p.val = k ∨
      p.val = k + 1 ∨ p.val = k + 2 ∨ p.val = k + 3 ∨
      (k + 4 ≤ p.val ∧ p.val ≤ 2 * k - 3) ∨ p.val = 2 * k - 2 ∨ p.val = 2 * k - 1) with
    h | h | h | h | ⟨h1, h2⟩ | h | h | h | h | h | h | ⟨h1, h2⟩ | h | h
  · have hp : p = (0 : ZMod (2 * k)) := by rw [← ZMod.natCast_zmod_val p, h]; simp
    have hbd := hsq_of hp (step1CexZ0_patch_0 hk)
    have hit : (if p = (0 : ZMod (2 * k)) then (40 * M) ^ 2 else 0) = (40 * M) ^ 2 := by
      rw [hp]; simp
    linarith only [hbd, hit, hn1, hn2, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]
  · have hp : p = 1 - (0 : ZMod (2 * k)) := by rw [← ZMod.natCast_zmod_val p, h]; simp
    have hbd := hsq_of hp (step1CexZ0_refl_bound hk (step1CexZ0_patch_0 hk))
    have hit : (if p = 1 - (0 : ZMod (2 * k)) then (41 * M) ^ 2 else 0) = (41 * M) ^ 2 := by
      rw [hp]; simp
    linarith only [hbd, hit, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn10, hn11, hn12]
  · have hp : p = 1 - (-1 : ZMod (2 * k)) := by
      rw [← ZMod.natCast_zmod_val p, h]; push_cast; ring
    have hbd := hsq_of hp (step1CexZ0_refl_bound hk (step1CexZ0_patch_m1 hk))
    have hit : (if p = 1 - (-1 : ZMod (2 * k)) then (21 * M) ^ 2 else 0) = (21 * M) ^ 2 := by
      rw [hp]; simp
    linarith only [hbd, hit, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn9, hn10, hn11, hn12]
  · have hp : p = 1 - (-2 : ZMod (2 * k)) := by
      rw [← ZMod.natCast_zmod_val p, h]; push_cast; ring
    have hbd := hsq_of hp (step1CexZ0_refl_bound hk (step1CexZ0_patch_m2 hk))
    have hit : (if p = 1 - (-2 : ZMod (2 * k)) then (2 * M) ^ 2 else 0) = (2 * M) ^ 2 := by
      rw [hp]; simp
    linarith only [hbd, hit, hn1, hn2, hn3, hn4, hn5, hn6, hn8, hn9, hn10, hn11, hn12]
  · have hb : step1CexZ0 k p ^ 2 = 1 := by
      rw [step1CexZ0_bulk (by omega) h1 h2]; norm_num
    linarith only [hb, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]
  · have hp : p = ((k - 2 : ℕ) : ZMod (2 * k)) := by rw [← ZMod.natCast_zmod_val p, h]
    have hbd := hsq_of hp (step1CexZ0_patch_km2 hk)
    have hit : (if p = ((k - 2 : ℕ) : ZMod (2 * k)) then (3 * M) ^ 2 else 0) =
        (3 * M) ^ 2 := by rw [hp]; simp
    linarith only [hbd, hit, hn1, hn2, hn3, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]
  · have hp : p = ((k - 1 : ℕ) : ZMod (2 * k)) := by rw [← ZMod.natCast_zmod_val p, h]
    have hbd := hsq_of hp (step1CexZ0_patch_km1 hk)
    have hit : (if p = ((k - 1 : ℕ) : ZMod (2 * k)) then (23 * M) ^ 2 else 0) =
        (23 * M) ^ 2 := by rw [hp]; simp
    linarith only [hbd, hit, hn1, hn2, hn3, hn4, hn6, hn7, hn8, hn9, hn10, hn11, hn12]
  · have hp : p = (k : ZMod (2 * k)) := by rw [← ZMod.natCast_zmod_val p, h]
    have hbd := hsq_of hp (step1CexZ0_patch_k hk)
    have hit : (if p = (k : ZMod (2 * k)) then (41 * M) ^ 2 else 0) = (41 * M) ^ 2 := by
      rw [hp]; simp
    linarith only [hbd, hit, hn1, hn2, hn3, hn4, hn5, hn7, hn8, hn9, hn10, hn11, hn12]
  · have hp : p = 1 - (k : ZMod (2 * k)) := by
      rw [← ZMod.natCast_zmod_val p, h]; push_cast at hz ⊢; linear_combination hz
    have hbd := hsq_of hp (step1CexZ0_refl_bound hk (step1CexZ0_patch_k hk))
    have hit : (if p = 1 - (k : ZMod (2 * k)) then (42 * M) ^ 2 else 0) = (42 * M) ^ 2 := by
      rw [hp]; simp
    linarith only [hbd, hit, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11]
  · have hp : p = 1 - ((k - 1 : ℕ) : ZMod (2 * k)) := by
      rw [← ZMod.natCast_zmod_val p, h, Nat.cast_sub (by omega)]
      push_cast at hz ⊢; linear_combination hz
    have hbd := hsq_of hp (step1CexZ0_refl_bound hk (step1CexZ0_patch_km1 hk))
    have hit : (if p = 1 - ((k - 1 : ℕ) : ZMod (2 * k)) then (24 * M) ^ 2 else 0) =
        (24 * M) ^ 2 := by rw [hp]; simp
    linarith only [hbd, hit, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn12]
  · have hp : p = 1 - ((k - 2 : ℕ) : ZMod (2 * k)) := by
      rw [← ZMod.natCast_zmod_val p, h, Nat.cast_sub (by omega)]
      push_cast at hz ⊢; linear_combination hz
    have hbd := hsq_of hp (step1CexZ0_refl_bound hk (step1CexZ0_patch_km2 hk))
    have hit : (if p = 1 - ((k - 2 : ℕ) : ZMod (2 * k)) then (4 * M) ^ 2 else 0) =
        (4 * M) ^ 2 := by rw [hp]; simp
    linarith only [hbd, hit, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn11, hn12]
  · have hb : step1CexZ0 k p ^ 2 = 1 := by
      rw [step1CexZ0_reflected_bulk (by omega) h1 h2]; norm_num
    linarith only [hb, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]
  · have hp : p = (-2 : ZMod (2 * k)) := by
      rw [← ZMod.natCast_zmod_val p, h, Nat.cast_sub (by omega)]
      push_cast at hz ⊢; linear_combination hz
    have hbd := hsq_of hp (step1CexZ0_patch_m2 hk)
    have hit : (if p = (-2 : ZMod (2 * k)) then (1 * M) ^ 2 else 0) = (1 * M) ^ 2 := by
      rw [hp]; simp
    linarith only [hbd, hit, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]
  · have hp : p = (-1 : ZMod (2 * k)) := by
      rw [← ZMod.natCast_zmod_val p, h, Nat.cast_sub (by omega)]
      push_cast at hz ⊢; linear_combination hz
    have hbd := hsq_of hp (step1CexZ0_patch_m1 hk)
    have hit : (if p = (-1 : ZMod (2 * k)) then (20 * M) ^ 2 else 0) = (20 * M) ^ 2 := by
      rw [hp]; simp
    linarith only [hbd, hit, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]

private lemma step1CexZ0_l2_le {k : ℕ} [NeZero (2 * k)] (hk : 500 ≤ k) :
    gridL2Norm (spatialStep 1 (2 * k)) (step1CexZ0 k) ≤ 94 * Real.sqrt ((2 * k : ℕ) : ℝ) := by
  set M : ℝ := ((2 * k : ℕ) : ℝ)
  have hh := spatialStep_pos zero_lt_one (2 * k)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hsum : ∑ p : ZMod (2 * k), step1CexZ0 k p ^ 2 ≤ M + 8702 * M ^ 2 := by
    have hs := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset (ZMod (2 * k)))) ↦
      step1CexZ0_pointwise_sq hk p
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hs
    linarith only [hs]
  have hsq : gridL2Norm (spatialStep 1 (2 * k)) (step1CexZ0 k) ^ 2 ≤
      (94 * Real.sqrt M) ^ 2 := by
    rw [gridL2Norm_sq hh.le, gridInner_apply, spatialStep_apply, one_div]
    change M⁻¹ * (∑ p : ZMod (2 * k), step1CexZ0 k p * step1CexZ0 k p) ≤ _
    have hmul := mul_le_mul_of_nonneg_left
      (by simpa only [sq] using hsum : ∑ p : ZMod (2 * k), step1CexZ0 k p * step1CexZ0 k p ≤
        M + 8702 * M ^ 2)
      (inv_nonneg.mpr hM_pos.le)
    have hM1 : (1 : ℝ) ≤ M := by dsimp [M]; exact_mod_cast (by omega : 1 ≤ 2 * k)
    have h1 : M⁻¹ * (M + 8702 * M ^ 2) = 1 + 8702 * M := by field_simp [hM_ne]
    have h2 : (94 * Real.sqrt M) ^ 2 = 8836 * M := by
      rw [mul_pow, Real.sq_sqrt hM_pos.le]; norm_num
    linarith only [hmul, h1, h2, hM1]
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (mul_nonneg (by norm_num)
    (Real.sqrt_nonneg M)))

private lemma step1CexPsi1_l2_le {k : ℕ} [NeZero (2 * k)] (hk : 8 ≤ k) :
    gridL2Norm (spatialStep 1 (2 * k)) (step1CexPsi1 k) ≤ 44 * Real.sqrt ((2 * k : ℕ) : ℝ) := by
  set M : ℝ := ((2 * k : ℕ) : ℝ)
  have hh := spatialStep_pos zero_lt_one (2 * k)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hpt : ∀ p : ZMod (2 * k), step1CexPsi1 k p ^ 2 ≤
      (if p = ((k - 1 : ℕ) : ZMod (2 * k)) then (2 * M) ^ 2 else 0) +
      (if p = ((k + 3 : ℕ) : ZMod (2 * k)) then (2 * M) ^ 2 else 0) +
      (if p = (k : ZMod (2 * k)) then (10 * M) ^ 2 else 0) +
      (if p = ((k + 2 : ℕ) : ZMod (2 * k)) then (10 * M) ^ 2 else 0) +
      (if p = ((k + 1 : ℕ) : ZMod (2 * k)) then (41 * M) ^ 2 else 0) := by
    intro p; have hlt := ZMod.val_lt p
    have hn1 := ite_sq_nonneg p ((k - 1 : ℕ) : ZMod (2 * k)) (2 * M)
    have hn2 := ite_sq_nonneg p ((k + 3 : ℕ) : ZMod (2 * k)) (2 * M)
    have hn3 := ite_sq_nonneg p (k : ZMod (2 * k)) (10 * M)
    have hn4 := ite_sq_nonneg p ((k + 2 : ℕ) : ZMod (2 * k)) (10 * M)
    have hn5 := ite_sq_nonneg p ((k + 1 : ℕ) : ZMod (2 * k)) (41 * M)
    have hMsq : 0 ≤ M ^ 2 := sq_nonneg M
    by_cases h1 : p.val = k - 1
    · have hp : p = ((k - 1 : ℕ) : ZMod (2 * k)) := by rw [← ZMod.natCast_zmod_val p, h1]
      have hv : step1CexPsi1 k p = -(435 / 247 : ℝ) * M := by
        rw [step1CexPsi1_apply]; simp only [h1, true_or, ↓reduceIte]; rfl
      have hit : (if p = ((k - 1 : ℕ) : ZMod (2 * k)) then (2 * M) ^ 2 else 0) =
          (2 * M) ^ 2 := by rw [hp]; simp
      have hle : (-(435 / 247 : ℝ) * M) ^ 2 ≤ (2 * M) ^ 2 := by nlinarith only [hMsq]
      rw [hv]; linarith only [hle, hit, hn2, hn3, hn4, hn5]
    · by_cases h2 : p.val = k + 3
      · have hp : p = ((k + 3 : ℕ) : ZMod (2 * k)) := by rw [← ZMod.natCast_zmod_val p, h2]
        have hv : step1CexPsi1 k p = -(435 / 247 : ℝ) * M := by
          rw [step1CexPsi1_apply]; simp only [h2, or_true, ↓reduceIte]; rfl
        have hit : (if p = ((k + 3 : ℕ) : ZMod (2 * k)) then (2 * M) ^ 2 else 0) =
            (2 * M) ^ 2 := by rw [hp]; simp
        have hle : (-(435 / 247 : ℝ) * M) ^ 2 ≤ (2 * M) ^ 2 := by nlinarith only [hMsq]
        rw [hv]; linarith only [hle, hit, hn1, hn3, hn4, hn5]
      · by_cases h3 : p.val = k
        · have hp : p = (k : ZMod (2 * k)) := by rw [← ZMod.natCast_zmod_val p, h3]
          have hv : step1CexPsi1 k p = (98071 / 9880 : ℝ) * M := by
            rw [step1CexPsi1_apply]
            simp only [h3, show k ≠ k - 1 by omega, show k ≠ k + 3 by omega, or_self,
              true_or, ↓reduceIte]; rfl
          have hit : (if p = (k : ZMod (2 * k)) then (10 * M) ^ 2 else 0) =
              (10 * M) ^ 2 := by rw [hp]; simp
          have hle : ((98071 / 9880 : ℝ) * M) ^ 2 ≤ (10 * M) ^ 2 := by nlinarith only [hMsq]
          rw [hv]; linarith only [hle, hit, hn1, hn2, hn4, hn5]
        · by_cases h4 : p.val = k + 2
          · have hp : p = ((k + 2 : ℕ) : ZMod (2 * k)) := by rw [← ZMod.natCast_zmod_val p, h4]
            have hv : step1CexPsi1 k p = (98071 / 9880 : ℝ) * M := by
              rw [step1CexPsi1_apply]
              simp only [h4, show k + 2 ≠ k - 1 by omega, show k + 2 ≠ k + 3 by omega, or_self,
                or_true, ↓reduceIte]; rfl
            have hit : (if p = ((k + 2 : ℕ) : ZMod (2 * k)) then (10 * M) ^ 2 else 0) =
                (10 * M) ^ 2 := by rw [hp]; simp
            have hle : ((98071 / 9880 : ℝ) * M) ^ 2 ≤ (10 * M) ^ 2 := by nlinarith only [hMsq]
            rw [hv]; linarith only [hle, hit, hn1, hn2, hn3, hn5]
          · by_cases h5 : p.val = k + 1
            · have hp : p = ((k + 1 : ℕ) : ZMod (2 * k)) := by rw [← ZMod.natCast_zmod_val p, h5]
              have hv : step1CexPsi1 k p = (99383 / 2470 : ℝ) * M := by
                rw [step1CexPsi1_apply]
                simp only [h5, show k + 1 ≠ k - 1 by omega, show k + 1 ≠ k + 3 by omega,
                  show k + 1 ≠ k by omega, show k + 1 ≠ k + 2 by omega, or_self, ↓reduceIte]; rfl
              have hit : (if p = ((k + 1 : ℕ) : ZMod (2 * k)) then (41 * M) ^ 2 else 0) =
                  (41 * M) ^ 2 := by rw [hp]; simp
              have hle : ((99383 / 2470 : ℝ) * M) ^ 2 ≤ (41 * M) ^ 2 := by nlinarith only [hMsq]
              rw [hv]; linarith only [hle, hit, hn1, hn2, hn3, hn4]
            · have hv : step1CexPsi1 k p = 0 := step1CexPsi1_zero_of h1 h3 h5 h4 h2
              rw [hv, zero_pow two_ne_zero]; linarith only [hn1, hn2, hn3, hn4, hn5]
  have hsum : ∑ p : ZMod (2 * k), step1CexPsi1 k p ^ 2 ≤ 1889 * M ^ 2 := by
    have hs := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset (ZMod (2 * k)))) ↦ hpt p
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs
    linarith only [hs]
  have hsq : gridL2Norm (spatialStep 1 (2 * k)) (step1CexPsi1 k) ^ 2 ≤
      (44 * Real.sqrt M) ^ 2 := by
    rw [gridL2Norm_sq hh.le, gridInner_apply, spatialStep_apply, one_div]
    change M⁻¹ * (∑ p : ZMod (2 * k), step1CexPsi1 k p * step1CexPsi1 k p) ≤ _
    have hmul := mul_le_mul_of_nonneg_left
      (by simpa only [sq] using hsum :
        ∑ p : ZMod (2 * k), step1CexPsi1 k p * step1CexPsi1 k p ≤ 1889 * M ^ 2)
      (inv_nonneg.mpr hM_pos.le)
    have h1 : M⁻¹ * (1889 * M ^ 2) = 1889 * M := by field_simp [hM_ne]
    have h2 : (44 * Real.sqrt M) ^ 2 = 1936 * M := by
      rw [mul_pow, Real.sq_sqrt hM_pos.le]; norm_num
    linarith only [hmul, h1, h2, hM_pos]
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (mul_nonneg (by norm_num)
    (Real.sqrt_nonneg M)))

private lemma step1CexPsi2_l2_le {k : ℕ} [NeZero (2 * k)] (hk : 8 ≤ k) :
    gridL2Norm (spatialStep 1 (2 * k)) (step1CexPsi2 k) ≤ 206 * Real.sqrt ((2 * k : ℕ) : ℝ) := by
  set M : ℝ := ((2 * k : ℕ) : ℝ)
  have hh := spatialStep_pos zero_lt_one (2 * k)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hpt : ∀ p : ZMod (2 * k), step1CexPsi2 k p ^ 2 ≤
      (if p = (0 : ZMod (2 * k)) then (145 * M) ^ 2 else 0) +
      (if p = (1 : ZMod (2 * k)) then (145 * M) ^ 2 else 0) +
      (if p = (2 : ZMod (2 * k)) then (6 * M) ^ 2 else 0) +
      (if p = ((k - 1 : ℕ) : ZMod (2 * k)) then (3 * M) ^ 2 else 0) +
      (if p = (k : ZMod (2 * k)) then (2 * M) ^ 2 else 0) +
      (if p = ((k + 1 : ℕ) : ZMod (2 * k)) then (2 * M) ^ 2 else 0) +
      (if p = ((k + 2 : ℕ) : ZMod (2 * k)) then (3 * M) ^ 2 else 0) +
      (if p = ((2 * k - 1 : ℕ) : ZMod (2 * k)) then (6 * M) ^ 2 else 0) := by
    intro p; have hlt := ZMod.val_lt p
    have hn1 := ite_sq_nonneg p (0 : ZMod (2 * k)) (145 * M)
    have hn2 := ite_sq_nonneg p (1 : ZMod (2 * k)) (145 * M)
    have hn3 := ite_sq_nonneg p (2 : ZMod (2 * k)) (6 * M)
    have hn4 := ite_sq_nonneg p ((k - 1 : ℕ) : ZMod (2 * k)) (3 * M)
    have hn5 := ite_sq_nonneg p (k : ZMod (2 * k)) (2 * M)
    have hn6 := ite_sq_nonneg p ((k + 1 : ℕ) : ZMod (2 * k)) (2 * M)
    have hn7 := ite_sq_nonneg p ((k + 2 : ℕ) : ZMod (2 * k)) (3 * M)
    have hn8 := ite_sq_nonneg p ((2 * k - 1 : ℕ) : ZMod (2 * k)) (6 * M)
    have hMsq : 0 ≤ M ^ 2 := sq_nonneg M
    rcases (by omega : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 ∨ p.val = k - 1 ∨ p.val = k ∨
        p.val = k + 1 ∨ p.val = k + 2 ∨ p.val = 2 * k - 1 ∨
        (p.val ≠ 0 ∧ p.val ≠ 1 ∧ p.val ≠ 2 ∧ p.val ≠ k - 1 ∧ p.val ≠ k ∧
         p.val ≠ k + 1 ∧ p.val ≠ k + 2 ∧ p.val ≠ 2 * k - 1)) with
      h | h | h | h | h | h | h | h | h
    · have hp : p = (0 : ZMod (2 * k)) := by rw [← ZMod.natCast_zmod_val p, h]; simp
      have hv : step1CexPsi2 k p = (1105339176 / 7626125 : ℝ) * M := by
        rw [step1CexPsi2_apply]; simp only [h, ↓reduceIte]; rfl
      have hit : (if p = (0 : ZMod (2 * k)) then (145 * M) ^ 2 else 0) = (145 * M) ^ 2 := by
        rw [hp]; simp
      have hle : ((1105339176 / 7626125 : ℝ) * M) ^ 2 ≤ (145 * M) ^ 2 := by nlinarith only [hMsq]
      rw [hv]; linarith only [hle, hit, hn2, hn3, hn4, hn5, hn6, hn7, hn8]
    · have hp : p = (1 : ZMod (2 * k)) := by rw [← ZMod.natCast_zmod_val p, h]; simp
      have hv : step1CexPsi2 k p = -(1105339176 / 7626125 : ℝ) * M := by
        rw [step1CexPsi2_apply]; simp only [h, Nat.one_ne_zero, ↓reduceIte]; rfl
      have hit : (if p = (1 : ZMod (2 * k)) then (145 * M) ^ 2 else 0) = (145 * M) ^ 2 := by
        rw [hp]; simp
      have hle : (-(1105339176 / 7626125 : ℝ) * M) ^ 2 ≤ (145 * M) ^ 2 := by
        nlinarith only [hMsq]
      rw [hv]; linarith only [hle, hit, hn1, hn3, hn4, hn5, hn6, hn7, hn8]
    · have hp : p = (2 : ZMod (2 * k)) := by rw [← ZMod.natCast_zmod_val p, h]; simp
      have hv : step1CexPsi2 k p = (88534593 / 15252250 : ℝ) * M := by
        rw [step1CexPsi2_apply]
        simp only [h, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]; rfl
      have hit : (if p = (2 : ZMod (2 * k)) then (6 * M) ^ 2 else 0) = (6 * M) ^ 2 := by
        rw [hp]; simp
      have hle : ((88534593 / 15252250 : ℝ) * M) ^ 2 ≤ (6 * M) ^ 2 := by nlinarith only [hMsq]
      rw [hv]; linarith only [hle, hit, hn1, hn2, hn4, hn5, hn6, hn7, hn8]
    · have hp : p = ((k - 1 : ℕ) : ZMod (2 * k)) := by rw [← ZMod.natCast_zmod_val p, h]
      have hv : step1CexPsi2 k p = (204363 / 90250 : ℝ) * M := by
        rw [step1CexPsi2_apply]
        simp only [h, show k - 1 ≠ 0 by omega, show k - 1 ≠ 1 by omega,
          show k - 1 ≠ 2 by omega, ↓reduceIte]; rfl
      have hit : (if p = ((k - 1 : ℕ) : ZMod (2 * k)) then (3 * M) ^ 2 else 0) =
          (3 * M) ^ 2 := by rw [hp]; simp
      have hle : ((204363 / 90250 : ℝ) * M) ^ 2 ≤ (3 * M) ^ 2 := by nlinarith only [hMsq]
      rw [hv]; linarith only [hle, hit, hn1, hn2, hn3, hn5, hn6, hn7, hn8]
    · have hp : p = (k : ZMod (2 * k)) := by rw [← ZMod.natCast_zmod_val p, h]
      have hv : step1CexPsi2 k p = (11327661 / 7626125 : ℝ) * M := by
        rw [step1CexPsi2_apply]
        simp only [h, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega,
          show k ≠ k - 1 by omega, ↓reduceIte]; rfl
      have hit : (if p = (k : ZMod (2 * k)) then (2 * M) ^ 2 else 0) = (2 * M) ^ 2 := by
        rw [hp]; simp
      have hle : ((11327661 / 7626125 : ℝ) * M) ^ 2 ≤ (2 * M) ^ 2 := by nlinarith only [hMsq]
      rw [hv]; linarith only [hle, hit, hn1, hn2, hn3, hn4, hn6, hn7, hn8]
    · have hp : p = ((k + 1 : ℕ) : ZMod (2 * k)) := by rw [← ZMod.natCast_zmod_val p, h]
      have hv : step1CexPsi2 k p = -(11327661 / 7626125 : ℝ) * M := by
        rw [step1CexPsi2_apply]
        simp only [h, show k + 1 ≠ 0 by omega, show k + 1 ≠ 1 by omega, show k + 1 ≠ 2 by omega,
          show k + 1 ≠ k - 1 by omega, show k + 1 ≠ k by omega, ↓reduceIte]; rfl
      have hit : (if p = ((k + 1 : ℕ) : ZMod (2 * k)) then (2 * M) ^ 2 else 0) =
          (2 * M) ^ 2 := by rw [hp]; simp
      have hle : (-(11327661 / 7626125 : ℝ) * M) ^ 2 ≤ (2 * M) ^ 2 := by nlinarith only [hMsq]
      rw [hv]; linarith only [hle, hit, hn1, hn2, hn3, hn4, hn5, hn7, hn8]
    · have hp : p = ((k + 2 : ℕ) : ZMod (2 * k)) := by rw [← ZMod.natCast_zmod_val p, h]
      have hv : step1CexPsi2 k p = -(204363 / 90250 : ℝ) * M := by
        rw [step1CexPsi2_apply]
        simp only [h, show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, show k + 2 ≠ 2 by omega,
          show k + 2 ≠ k - 1 by omega, show k + 2 ≠ k by omega, show k + 2 ≠ k + 1 by omega,
          ↓reduceIte]; rfl
      have hit : (if p = ((k + 2 : ℕ) : ZMod (2 * k)) then (3 * M) ^ 2 else 0) =
          (3 * M) ^ 2 := by rw [hp]; simp
      have hle : (-(204363 / 90250 : ℝ) * M) ^ 2 ≤ (3 * M) ^ 2 := by nlinarith only [hMsq]
      rw [hv]; linarith only [hle, hit, hn1, hn2, hn3, hn4, hn5, hn6, hn8]
    · have hp : p = ((2 * k - 1 : ℕ) : ZMod (2 * k)) := by rw [← ZMod.natCast_zmod_val p, h]
      have hv : step1CexPsi2 k p = -(88534593 / 15252250 : ℝ) * M := by
        rw [step1CexPsi2_apply]
        simp only [h, show 2 * k - 1 ≠ 0 by omega, show 2 * k - 1 ≠ 1 by omega,
          show 2 * k - 1 ≠ 2 by omega, show 2 * k - 1 ≠ k - 1 by omega,
          show 2 * k - 1 ≠ k by omega, show 2 * k - 1 ≠ k + 1 by omega,
          show 2 * k - 1 ≠ k + 2 by omega, ↓reduceIte]; rfl
      have hit : (if p = ((2 * k - 1 : ℕ) : ZMod (2 * k)) then (6 * M) ^ 2 else 0) =
          (6 * M) ^ 2 := by rw [hp]; simp
      have hle : (-(88534593 / 15252250 : ℝ) * M) ^ 2 ≤ (6 * M) ^ 2 := by nlinarith only [hMsq]
      rw [hv]; linarith only [hle, hit, hn1, hn2, hn3, hn4, hn5, hn6, hn7]
    · have hv : step1CexPsi2 k p = 0 :=
        step1CexPsi2_zero_of h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
          h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2
      rw [hv, zero_pow two_ne_zero]; linarith only [hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8]
  have hsum : ∑ p : ZMod (2 * k), step1CexPsi2 k p ^ 2 ≤ 42148 * M ^ 2 := by
    have hs := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset (ZMod (2 * k)))) ↦ hpt p
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs
    linarith only [hs]
  have hsq : gridL2Norm (spatialStep 1 (2 * k)) (step1CexPsi2 k) ^ 2 ≤
      (206 * Real.sqrt M) ^ 2 := by
    rw [gridL2Norm_sq hh.le, gridInner_apply, spatialStep_apply, one_div]
    change M⁻¹ * (∑ p : ZMod (2 * k), step1CexPsi2 k p * step1CexPsi2 k p) ≤ _
    have hmul := mul_le_mul_of_nonneg_left
      (by simpa only [sq] using hsum :
        ∑ p : ZMod (2 * k), step1CexPsi2 k p * step1CexPsi2 k p ≤ 42148 * M ^ 2)
      (inv_nonneg.mpr hM_pos.le)
    have h1 : M⁻¹ * (42148 * M ^ 2) = 42148 * M := by field_simp [hM_ne]
    have h2 : (206 * Real.sqrt M) ^ 2 = 42436 * M := by
      rw [mul_pow, Real.sq_sqrt hM_pos.le]; norm_num
    linarith only [hmul, h1, h2, hM_pos]
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (mul_nonneg (by norm_num)
    (Real.sqrt_nonneg M)))

private lemma step1Cex_zeta_l2_le {k : ℕ} [NeZero (2 * k)] (hk : 500 ≤ k) :
    let h := spatialStep 1 (2 * k)
    let v : ZMod (2 * k) → ℝ := fun q ↦ padeOperator h (step1CexGOdd k) q - 1
    let ζ := (helmholtzCompactEquiv 1 1 zero_le_one zero_lt_one (2 * k)).symm
      (step1CexZ (2 * k) v)
    gridL2Norm h ζ ≤ 528 * Real.sqrt ((2 * k : ℕ) : ℝ) := by
  intro h v ζ
  have hh := spatialStep_pos zero_lt_one (2 * k)
  let E := helmholtzCompactEquiv 1 1 zero_le_one zero_lt_one (2 * k)
  have hz_eq : step1CexZ (2 * k) v =
      step1CexZ0 k + forwardDiffX h (step1CexPsi1 k) + secondDiffX h (step1CexPsi2 k) := by
    ext p; rw [Pi.add_apply, Pi.add_apply, step1CexZ0_apply k p]; ring
  have hζ_eq : ζ = E.symm (step1CexZ0 k) + E.symm (forwardDiffX h (step1CexPsi1 k)) +
      E.symm (secondDiffX h (step1CexPsi2 k)) := by
    dsimp only [ζ, E]; rw [hz_eq, map_add, map_add]
  rw [hζ_eq]
  have htri1 := gridL2Norm_add_le hh.le
    (E.symm (step1CexZ0 k) + E.symm (forwardDiffX h (step1CexPsi1 k)))
    (E.symm (secondDiffX h (step1CexPsi2 k)))
  have htri2 := gridL2Norm_add_le hh.le
    (E.symm (step1CexZ0 k)) (E.symm (forwardDiffX h (step1CexPsi1 k)))
  have b0 := (helmholtz_symm_l2_le (2 * k) (step1CexZ0 k)).trans (step1CexZ0_l2_le hk)
  have b1 := (helmholtz_symm_forwardDiffX_le (2 * k) (step1CexPsi1 k)).trans
    (mul_le_mul_of_nonneg_left (step1CexPsi1_l2_le (by omega)) (by norm_num))
  have b2 := (helmholtz_symm_secondDiffX_le (2 * k) (step1CexPsi2 k)).trans
    (mul_le_mul_of_nonneg_left (step1CexPsi2_l2_le (by omega)) zero_le_two)
  linarith only [htri1, htri2, b0, b1, b2]

private lemma step1Cex_v_l2_ge {k : ℕ} [NeZero (2 * k)] (hk : 500 ≤ k) :
    let h := spatialStep 1 (2 * k)
    let v : ZMod (2 * k) → ℝ := fun q ↦ padeOperator h (step1CexGOdd k) q - 1
    44 * ((2 * k : ℕ) : ℝ) ≤ gridL2Norm h v := by
  intro h v
  set M : ℝ := ((2 * k : ℕ) : ℝ)
  have hh := spatialStep_pos zero_lt_one (2 * k)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hsd0 : ∀ q : ZMod (2 * k), 3 ≤ q.val → q.val ≤ k - 2 →
      secondDiffX h (step1CexGOdd k) q = 0 := by
    intro q hq1 hq2
    have hlt := ZMod.val_lt q
    have hvm1 : (q - 1).val = q.val - 1 := zmod_val_eq_of_cast (by omega) (by
      rw [Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_zmod_val])
    have hvp1 : (q + 1).val = q.val + 1 := zmod_val_eq_of_cast (by omega) (by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val])
    have hh_ne : h ≠ 0 := hh.ne'
    have h2k_ne : (2 : ℝ) * (k : ℝ) ≠ 0 := by positivity
    rw [secondDiffX_eq_threePoint,
      step1CexGOdd_eval_val (q - 1) (by omega) (by omega),
      step1CexGOdd_eval_val q (by omega) (by omega),
      step1CexGOdd_eval_val (q + 1) (by omega) (by omega),
      hvm1, hvp1, Nat.cast_sub (by omega)]
    push_cast; field_simp [hh_ne, h2k_ne]; ring
  have hv_lb : ∀ q : ZMod (2 * k), 3 ≤ q.val → q.val ≤ k - 2 → (72 * M) ^ 2 ≤ v q ^ 2 := by
    intro q hq1 hq2
    have hv_eq : v q = step1CexC * M - (20 * (q.val : ℝ) - 10) / M - 1 := by
      dsimp only [v]
      rw [padeOperator_apply, hsd0 q hq1 hq2, mul_zero, add_zero,
        step1CexGOdd_eval_val q (by omega) (by omega)]
    have hq_le : (20 * (q.val : ℝ) - 10) / M ≤ 10 := by
      rw [div_le_iff₀ hM_pos]
      have hqk : (q.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : q.val ≤ k)
      have hMk : M = 2 * (k : ℝ) := by dsimp [M]; push_cast; ring
      nlinarith only [hqk, hMk]
    have hM1000 : (1000 : ℝ) ≤ M := by dsimp [M]; exact_mod_cast (by omega : 1000 ≤ 2 * k)
    have h72 : 72 * M ≤ v q := by
      rw [hv_eq, step1CexC_def]
      linarith only [hq_le, hM1000]
    exact pow_le_pow_left₀ (by positivity) h72 2
  let I := Finset.Icc 3 (k - 2)
  let S := I.image (Nat.cast : ℕ → ZMod (2 * k))
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod (2 * k)) I := by
    intro a ha b hb hab
    rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
    have hval := congrArg ZMod.val hab
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hval
    exact hval
  have hcard : S.card = k - 4 := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
  have hsum_S : ∑ q ∈ S, (72 * M) ^ 2 ≤ ∑ q : ZMod (2 * k), v q ^ 2 := by
    refine (Finset.sum_le_sum fun q hq ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _)
    rcases Finset.mem_image.mp hq with ⟨m, hm, rfl⟩
    rw [Finset.mem_Icc] at hm
    have hvm : ((m : ZMod (2 * k))).val = m := zmod_val_eq_of_cast (by omega) rfl
    exact hv_lb _ (by omega) (by omega)
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum_S
  have hk4 : (3 / 8 : ℝ) * M ≤ ((k - 4 : ℕ) : ℝ) := by
    have h1 : (3 * (2 * k) : ℕ) ≤ 8 * (k - 4) := by omega
    have h2 : (3 : ℝ) * M ≤ 8 * ((k - 4 : ℕ) : ℝ) := by dsimp [M]; exact_mod_cast h1
    linarith
  have hsq : (44 * M) ^ 2 ≤ gridL2Norm h v ^ 2 := by
    rw [gridL2Norm_sq hh.le, gridInner_apply, spatialStep_apply, one_div]
    change _ ≤ M⁻¹ * (∑ p : ZMod (2 * k), v p * v p)
    have hsum_S' : (3 / 8 : ℝ) * M * (72 * M) ^ 2 ≤
        ∑ p : ZMod (2 * k), v p * v p := by
      have hsub := mul_le_mul_of_nonneg_right hk4 (sq_nonneg (72 * M))
      simpa only [sq] using hsub.trans hsum_S
    have hmul := mul_le_mul_of_nonneg_left hsum_S' (inv_nonneg.mpr hM_pos.le)
    have heq : M⁻¹ * ((3 / 8 : ℝ) * M * (72 * M) ^ 2) = 1944 * M ^ 2 := by
      field_simp [hM_ne]; ring
    rw [heq] at hmul
    nlinarith only [hmul, sq_nonneg M]
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (gridL2Norm_nonneg h v))

private lemma step1Cex_zeta_ne_zero {k : ℕ} [NeZero (2 * k)] (hk : 500 ≤ k) :
    let h := spatialStep 1 (2 * k)
    let v : ZMod (2 * k) → ℝ := fun q ↦ padeOperator h (step1CexGOdd k) q - 1
    (helmholtzCompactEquiv 1 1 zero_le_one zero_lt_one (2 * k)).symm
      (step1CexZ (2 * k) v) ≠ 0 := by
  intro h v h0
  set ζ := (helmholtzCompactEquiv 1 1 zero_le_one zero_lt_one (2 * k)).symm
    (step1CexZ (2 * k) v)
  have hz_eq : ζ - compactSecondDiff 1 zero_lt_one (2 * k) ζ = step1CexZ (2 * k) v := by
    simpa only [helmholtzCompactEquiv_apply, one_smul] using
      (helmholtzCompactEquiv 1 1 zero_le_one zero_lt_one (2 * k)).apply_symm_apply
        (step1CexZ (2 * k) v)
  have hzero : step1CexZ (2 * k) v = 0 := by
    rw [← hz_eq, h0, map_zero, sub_zero]
  have h4 : (4 : ZMod (2 * k)).val = 4 := zmod_val_eq_of_cast (by omega) (by push_cast; rfl)
  have h5 : ((4 : ZMod (2 * k)) + 1).val = 5 :=
    zmod_val_eq_of_cast (by omega) (by push_cast; norm_num)
  have h3 : ((4 : ZMod (2 * k)) - 1).val = 3 :=
    zmod_val_eq_of_cast (by omega) (by push_cast; norm_num)
  have hψ1_4 : step1CexPsi1 k 4 = 0 :=
    step1CexPsi1_zero_of (by omega) (by omega) (by omega) (by omega) (by omega)
  have hψ1_5 : step1CexPsi1 k (4 + 1) = 0 :=
    step1CexPsi1_zero_of (by omega) (by omega) (by omega) (by omega) (by omega)
  have hψ2_3 : step1CexPsi2 k (4 - 1) = 0 :=
    step1CexPsi2_zero_of (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hψ2_4 : step1CexPsi2 k 4 = 0 :=
    step1CexPsi2_zero_of (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hψ2_5 : step1CexPsi2 k (4 + 1) = 0 :=
    step1CexPsi2_zero_of (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hfd : forwardDiffX h (step1CexPsi1 k) 4 = 0 := by
    rw [forwardDiffX_apply, hψ1_4, hψ1_5]; ring
  have hsd : secondDiffX h (step1CexPsi2 k) 4 = 0 := by
    rw [secondDiffX_eq_threePoint, hψ2_3, hψ2_4, hψ2_5]; ring
  have hb := step1CexZ0_bulk (by omega) (p := (4 : ZMod (2 * k))) (by omega) (by omega)
  have hv4 := congrFun hzero (4 : ZMod (2 * k))
  rw [Pi.zero_apply] at hv4
  have hz0_eq : step1CexZ0 k 4 =
      step1CexZ (2 * k) v 4 - forwardDiffX h (step1CexPsi1 k) 4 -
        secondDiffX h (step1CexPsi2 k) 4 := step1CexZ0_apply k 4
  rw [hv4, hfd, hsd] at hz0_eq
  linarith

private lemma step1Cex_instability_for_k {k : ℕ} [NeZero (2 * k)] (hk : 500 ≤ k) (C : ℝ)
    (hMC : 200 * max C 1 ≤ ((2 * k : ℕ) : ℝ)) :
    ∃ (ζ : ZMod (2 * k) → ℝ) (ε_c σ_c : ℕ → ZMod (2 * k) → ℝ),
      IsStep1PerturbationDiff 1 1 1 (1 / 10) (2 * k) 1
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) ζ (fun _ _ ↦ 0) ε_c σ_c ∧
        0 < gridL2Norm (spatialStep 1 (2 * k)) ζ ^ 2 ∧
        ¬ (gridL2Norm (spatialStep 1 (2 * k)) (ε_c 1) ^ 2 ≤
          C * (∑ n ∈ Finset.Icc 1 1,
            gridL2Norm (spatialStep 1 (2 * k)) ((fun (_ : ℕ) (_ : ZMod (2 * k)) ↦ (0 : ℝ)) n) ^ 2 +
            gridL2Norm (spatialStep 1 (2 * k)) ζ ^ 2)) := by
  set h := spatialStep 1 (2 * k)
  have hh := spatialStep_pos zero_lt_one (2 * k)
  let v : ZMod (2 * k) → ℝ := fun q ↦ padeOperator h (step1CexGOdd k) q - 1
  let ζ := (helmholtzCompactEquiv 1 1 zero_le_one zero_lt_one (2 * k)).symm (step1CexZ (2 * k) v)
  let ε_c : ℕ → ZMod (2 * k) → ℝ := fun q ↦ if q = 0 then ζ else (2 : ℝ) • v - ζ
  let σ_c : ℕ → ZMod (2 * k) → ℝ := fun q ↦ compactSecondDiff 1 zero_lt_one (2 * k) (ε_c q)
  refine ⟨ζ, ε_c, σ_c, step1_perturbation_from_midpoint (2 * k) v, ?_, ?_⟩
  · exact sq_pos_of_pos (lt_of_le_of_ne (gridL2Norm_nonneg h ζ) fun h0 ↦
      step1Cex_zeta_ne_zero hk ((gridL2Norm_eq_zero_iff hh ζ).mp h0.symm))
  · set M : ℝ := ((2 * k : ℕ) : ℝ)
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hM1000 : (1000 : ℝ) ≤ M := by dsimp [M]; exact_mod_cast (by omega : 1000 ≤ 2 * k)
    have hzeta := step1Cex_zeta_l2_le hk
    have hv := step1Cex_v_l2_ge hk
    have hsqrt_le : 31 * Real.sqrt M ≤ M := by
      have hsq : (31 * Real.sqrt M) ^ 2 ≤ M ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hM_pos.le]; nlinarith only [hM1000, hM_pos]
      exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq hM_pos.le)
    have hε1 : 70 * M ≤ gridL2Norm h (ε_c 1) := by
      have h2v : (2 : ℝ) • v = ε_c 1 + ζ := funext fun p ↦ by simp [ε_c]
      have htri := gridL2Norm_add_le hh.le (ε_c 1) ζ
      rw [← h2v, gridL2Norm_smul, abs_of_pos zero_lt_two] at htri
      linarith only [htri, hzeta, hv, hsqrt_le]
    have hε_sq : 4900 * M ^ 2 ≤ gridL2Norm h (ε_c 1) ^ 2 := by
      have hle := pow_le_pow_left₀ (by positivity) hε1 2
      linarith only [hle]
    have hzeta_sq : gridL2Norm h ζ ^ 2 ≤ 278784 * M := by
      have hle := pow_le_pow_left₀ (gridL2Norm_nonneg h ζ) hzeta 2
      rw [mul_pow, Real.sq_sqrt hM_pos.le] at hle
      linarith only [hle]
    have hsum0 : ∑ n ∈ Finset.Icc 1 1,
        gridL2Norm h ((fun (_ : ℕ) (_ : ZMod (2 * k)) ↦ (0 : ℝ)) n) ^ 2 = 0 := by
      rw [Finset.Icc_self, Finset.sum_singleton]
      have hz0 : gridL2Norm h (0 : ZMod (2 * k) → ℝ) = 0 :=
        (gridL2Norm_eq_zero_iff hh 0).mpr rfl
      change gridL2Norm h (0 : ZMod (2 * k) → ℝ) ^ 2 = 0
      rw [hz0]; norm_num
    rw [hsum0, zero_add, not_le]
    have hC_le : C ≤ max C 1 := le_max_left _ _
    have hC_rhs : C * gridL2Norm h ζ ^ 2 ≤ max C 1 * (278784 * M) := by
      rcases le_or_gt C 0 with hC0 | hC0
      · have h0 : C * gridL2Norm h ζ ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hC0 (sq_nonneg _)
        have hpos : 0 ≤ max C 1 * (278784 * M) := by positivity
        linarith only [h0, hpos]
      · have h1 := mul_le_mul_of_nonneg_left hzeta_sq hC0.le
        have h2 := mul_le_mul_of_nonneg_right hC_le (by positivity : 0 ≤ 278784 * M)
        linarith only [h1, h2]
    have hstrict : max C 1 * (278784 * M) < 4900 * M ^ 2 := by
      have h2 : 278784 * max C 1 * M ≤ (278784 / 200 : ℝ) * M ^ 2 := by
        nlinarith only [hMC, hM_pos]
      nlinarith only [h2, hM_pos, hM1000]
    linarith only [hC_rhs, hstrict, hε_sq]

/-- Refutation of a mesh-independent literal initial-$L^2$ constant $C$ on the RHS of
Theorem 5.4 Eq. (5.39) (`V2.tex:1167-1168`) even under the coarse time-step condition
`2 * R_1 * τ_c < 1 / 3` (`φ = 0`, `E_0 = 0`, `μ = λ = L = 1`, `T = 1 / 10`, `N_c = 1`, `r = 0`). -/
theorem counterexample_step1_l2_rhs_instability :
    let φ : ℝ → ℝ := fun _ ↦ 0
    ContDiff ℝ ⊤ φ ∧ Function.Periodic φ 1 ∧
      2 * step1StabilityRate 1 1 0 * coarseTimeStep (1 / 10) 1 < 1 / 3 ∧
      (∀ (M : ℕ) [NeZero M],
        IsStep1Solution 1 1 0 1 (1 / 10) M 1 φ (fun _ _ ↦ 0) (fun _ _ ↦ 0) ∧
          initialDiscreteEnergy 1 1 zero_lt_one (sampleSpatial 0 1 M φ) ≤ 0) ∧
      ∀ C : ℝ,
        ∃ (M : ℕ) (_ : NeZero M) (ζ : ZMod M → ℝ) (ε_c σ_c : ℕ → ZMod M → ℝ),
          IsStep1PerturbationDiff 1 1 1 (1 / 10) M 1
            (fun _ _ ↦ 0) (fun _ _ ↦ 0) ζ (fun _ _ ↦ 0) ε_c σ_c ∧
            0 < gridL2Norm (spatialStep 1 M) ζ ^ 2 ∧
            ¬ (gridL2Norm (spatialStep 1 M) (ε_c 1) ^ 2 ≤
              C * (∑ n ∈ Finset.Icc 1 1,
                gridL2Norm (spatialStep 1 M) ((fun (_ : ℕ) (_ : ZMod M) ↦ (0 : ℝ)) n) ^ 2 +
                gridL2Norm (spatialStep 1 M) ζ ^ 2)) := by
  intro φ
  have hφ_smooth : ContDiff ℝ ⊤ φ := contDiff_const
  have hφ_per : Function.Periodic φ 1 := fun _ ↦ rfl
  have hstep : 2 * step1StabilityRate 1 1 0 * coarseTimeStep (1 / 10) 1 < 1 / 3 := by
    rw [step1StabilityRate_apply, coarseTimeStep_apply]
    norm_num
  have hbg : ∀ (M : ℕ) [NeZero M],
      IsStep1Solution 1 1 0 1 (1 / 10) M 1 φ (fun _ _ ↦ 0) (fun _ _ ↦ 0) ∧
        initialDiscreteEnergy 1 1 zero_lt_one (sampleSpatial 0 1 M φ) ≤ 0 := by
    intro M _
    constructor
    · rw [isStep1Solution_iff, isNCDSolution_iff]
      refine ⟨fun l _ p ↦ ?_, fun l _ p ↦ ?_, fun p ↦ rfl⟩
      · simp [ncdStepResidual_apply, timeDiff_apply, timeAvg_apply, advectionPsi_apply,
          centerDiffX_apply]
      · simp [secondDiffX_apply, forwardDiffX_apply, backwardDiffX_apply]
    · have hs0 : sampleSpatial 0 1 M φ = 0 := funext fun p ↦ by simp [sampleSpatial_apply, φ]
      have hc0 : compactSecondDiff 1 zero_lt_one M 0 = 0 := map_zero _
      rw [initialDiscreteEnergy_apply, hs0, hc0, compactSliceEnergy_apply]
      simp [gridL2Norm_apply, gridH1Seminorm_apply, gridInner_apply, gridH1Inner_apply,
        backwardDiffX_apply]
  refine ⟨hφ_smooth, hφ_per, hstep, hbg, fun C ↦ ?_⟩
  obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, k = max 500 (Nat.ceil (max C 1) * 100 + 500) := ⟨_, rfl⟩
  have hk : 500 ≤ k := by rw [hk_eq]; exact le_max_left _ _
  have hNe : NeZero (2 * k) := ⟨by omega⟩
  have hk_ge : Nat.ceil (max C 1) * 100 ≤ k := by
    rw [hk_eq]; exact le_trans (Nat.le_add_right _ _) (le_max_right _ _)
  have hMC : 200 * max C 1 ≤ ((2 * k : ℕ) : ℝ) := by
    have hnat' : Nat.ceil (max C 1) * 200 ≤ 2 * k := by omega
    have hnat : (Nat.ceil (max C 1) : ℝ) * 200 ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast hnat'
    nlinarith only [hnat, Nat.le_ceil (max C 1)]
  obtain ⟨ζ, ε_c, σ_c, hprop⟩ := @step1Cex_instability_for_k k hNe hk C hMC
  exact ⟨2 * k, hNe, ζ, ε_c, σ_c, hprop⟩

end Papers.arxiv_2601_00193
