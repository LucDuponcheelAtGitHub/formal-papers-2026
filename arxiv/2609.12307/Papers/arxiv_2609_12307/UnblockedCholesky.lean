module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Demmel, Greg Henry, Igor Kozachenko,
   Julien Langou, Xiaoye Sherry Li, Jason Riedy, Jackson Vanover, "How to grade the accuracy of
   the BLAS", arXiv:2609.12307 (v1), https://arxiv.org/abs/2609.12307. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12307.Equilibration

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-Point Triangular Solves and Unblocked Cholesky Factorization

Formalization of computable floating-point dot products (`flDotFin`), forward and back
substitution (`forwardSubst`, `backSubst`), and unblocked Cholesky factorization
(`unblockedCholesky`) together with componentwise backward error bounds (`Higham2002` Sec. 10.1),
proved under standard Lean axioms.

## Main declarations

- **Floating-point dot product**: `flDotFin`, `flDotFin_eq_sum_one_add`.
- **Triangular solves**: `forwardSubst`, `forwardSubst_apply`, `forwardSubst_backward_error`,
  `backSubst`, `backSubst_backward_error`, `backSubst_rnBinade_mul_pow2Diag`.
- **Unblocked Cholesky factorization**: `unblockedCholesky`, `unblockedCholesky_isLowerTriangular`,
  `cholStepRadicand`, `UnblockedCholeskyCompletes`, `unblockedCholesky_apply_diag`,
  `unblockedCholesky_apply_lt`, `unblockedCholesky_diag_pos`, `unblockedCholesky_isUnit`, and
  `unblockedCholesky_entrywise_error`.

## Source correspondence

- `main_v3_long-version.tex` (`arXiv:2609.12307v1`), Section 8
  (`\label{sec:LUQRChol}`), lines 2524–2636: conventional floating-point forward/back substitution,
  unblocked Cholesky factorization, and Higham componentwise backward error analysis.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_12307

open scoped Matrix

/-! ### Private Finset and Gamma Product Helpers -/

section Helpers

private theorem abs_inv_prod_sub_one_le {k : ℕ} {Q u : ℝ} (hu : 0 ≤ u)
    (hku : (k : ℝ) * u ≤ 1 / 2) (hlo : (1 - u) ^ k ≤ Q) (hhi : Q ≤ (1 + u) ^ k) :
    |Q⁻¹ - 1| ≤ 2 * (k : ℝ) * u := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [pow_zero] at hlo hhi; simp [le_antisymm hhi hlo]
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have h1u : 0 < 1 - u := by nlinarith
    have hQpos : 0 < Q := lt_of_lt_of_le (pow_pos h1u k) hlo
    have hM_ge : (1 : ℝ) ≤ (1 - u)⁻¹ ^ k := one_le_pow₀ ((one_le_inv₀ h1u).mpr (by linarith))
    have hQinv_hi : Q⁻¹ ≤ (1 - u)⁻¹ ^ k := by rw [inv_pow]; exact inv_anti₀ (pow_pos h1u k) hlo
    have h1u_inv : 1 - u ≤ (1 + u)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by linarith : 0 < 1 + u)]; nlinarith [sq_nonneg u]
    have hQinv_lo : (1 - u) ^ k ≤ Q⁻¹ :=
      ((pow_le_pow_left₀ h1u.le h1u_inv k).trans_eq (inv_pow _ _)).trans (inv_anti₀ hQpos hhi)
    have hmul : (1 - u) ^ k * ((1 - u)⁻¹ ^ k) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ h1u.ne', one_pow]
    have hinv_gam := inv_one_sub_pow_sub_one_le hu hku
    rw [abs_le]; constructor <;> nlinarith [pow_nonneg h1u.le k, hM_ge]

private theorem prod_two_one_add_bounds {a b u : ℝ} (ha : |a| ≤ u) (hb : |b| ≤ u)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - u) ^ 2 ≤ (1 + a) * (1 + b) ∧ (1 + a) * (1 + b) ≤ (1 + u) ^ 2 := by
  have h1a := abs_le.mp ha; have h1b := abs_le.mp hb; rw [sq, sq]
  exact ⟨mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith),
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)⟩

private theorem sum_ite_lt_eq_sum_fin {n : ℕ} (k : ℕ) (hk : k ≤ n) (g : Fin n → ℝ) :
    ∑ j : Fin n, (if j.val < k then g j else 0) =
      ∑ j : Fin k, g ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_bij (fun (j : Fin k) _ ↦ (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin n))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)).symm

private theorem sum_lt_add_diag_eq_sum_of_upper_zero {n : ℕ} (k : Fin n) (g : Fin n → ℝ)
    (hupper : ∀ j : Fin n, k < j → g j = 0) :
    ∑ j : Fin n, g j = (∑ j : Fin k.val, g ⟨j.val, lt_trans j.isLt k.isLt⟩) + g k := by
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ k), add_comm]; congr 1
  rw [← sum_ite_lt_eq_sum_fin k.val k.isLt.le g,
    ← Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ if j.val < k.val then g j else 0)
      (Finset.mem_univ k)]
  simp only [lt_irrefl, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  split_ifs with hlt
  · rfl
  · exact hupper j (lt_of_le_of_ne (by omega) (Finset.mem_erase.mp hj).1.symm)

end Helpers

/-! ### Floating-Point Dot Product, Triangular Solves, and Unblocked Cholesky -/

section TriangularAndCholesky

/-- Left-to-right floating-point inner product using scalar `flAdd` and `flMul`. -/
def flDotFin (flAdd flMul : ℝ → ℝ → ℝ) : {k : ℕ} → (Fin k → ℝ) → (Fin k → ℝ) → ℝ
  | 0, _, _ => 0
  | 1, x, y => flMul (x 0) (y 0)
  | _ + 2, x, y =>
    flAdd (flDotFin flAdd flMul (Fin.init x) (Fin.init y))
      (flMul (x (Fin.last _)) (y (Fin.last _)))

@[simp, grind =] theorem flDotFin_zero (flAdd flMul : ℝ → ℝ → ℝ) (x y : Fin 0 → ℝ) :
    flDotFin flAdd flMul x y = 0 := by rfl
@[simp, grind =] theorem flDotFin_one (flAdd flMul : ℝ → ℝ → ℝ) (x y : Fin 1 → ℝ) :
    flDotFin flAdd flMul x y = flMul (x 0) (y 0) := by rfl
@[simp, grind =] theorem flDotFin_succ_succ (flAdd flMul : ℝ → ℝ → ℝ) {k : ℕ}
    (x y : Fin (k + 2) → ℝ) :
    flDotFin flAdd flMul x y =
      flAdd (flDotFin flAdd flMul (Fin.init x) (Fin.init y))
        (flMul (x (Fin.last _)) (y (Fin.last _))) := by rfl

/-- Backward representation of `flDotFin` under `IsFloatRound u`: each product term receives a
relative perturbation `1 + θ i` with `|θ i| ≤ (1 + u)^k - 1`. -/
theorem flDotFin_eq_sum_one_add (flAdd flMul : ℝ → ℝ → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hflAdd : ∀ a b, FloatingPoint.IsFloatRound u (a + b) (flAdd a b))
    (hflMul : ∀ a b, FloatingPoint.IsFloatRound u (a * b) (flMul a b)) :
    ∀ {k : ℕ} (x y : Fin k → ℝ), ∃ θ : Fin k → ℝ,
      (∀ i, |θ i| ≤ (1 + u) ^ k - 1) ∧
      flDotFin flAdd flMul x y = ∑ i : Fin k, x i * y i * (1 + θ i)
  | 0, _, _ => ⟨0, fun i ↦ Fin.elim0 i, by simp⟩
  | 1, x, y => by
    obtain ⟨δ, hδ, hmul⟩ := (FloatingPoint.isFloatRound_iff _ _ _).mp (hflMul (x 0) (y 0))
    exact ⟨fun _ ↦ δ, fun _ ↦ by simpa using hδ, by simp [hmul]⟩
  | m + 2, x, y => by
    obtain ⟨θ', hθ', hdot'⟩ :=
      flDotFin_eq_sum_one_add flAdd flMul hu hflAdd hflMul (Fin.init x) (Fin.init y)
    obtain ⟨δ, hδ, hmul⟩ := (FloatingPoint.isFloatRound_iff _ _ _).mp
      (hflMul (x (Fin.last (m + 1))) (y (Fin.last (m + 1))))
    obtain ⟨η, hη, hadd⟩ := (FloatingPoint.isFloatRound_iff _ _ _).mp (hflAdd
      (flDotFin flAdd flMul (Fin.init x) (Fin.init y))
      (flMul (x (Fin.last (m + 1))) (y (Fin.last (m + 1)))))
    let θ : Fin (m + 2) → ℝ :=
      Fin.snoc (fun j : Fin (m + 1) ↦ (1 + θ' j) * (1 + η) - 1) ((1 + δ) * (1 + η) - 1)
    have h1η : |1 + η| ≤ 1 + u := (abs_add_le 1 η).trans (by rw [abs_one]; linarith)
    refine ⟨θ, fun i ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [θ, Fin.snoc_last, show (1 + δ) * (1 + η) - 1 = δ * (1 + η) + η by ring]
        calc |δ * (1 + η) + η| ≤ |δ| * |1 + η| + |η| := (abs_add_le _ _).trans (by rw [abs_mul])
          _ ≤ u * (1 + u) + u := by gcongr
          _ = (1 + u) ^ 2 - 1 := by ring
          _ ≤ (1 + u) ^ (m + 2) - 1 := by
              have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + u) (by omega : 2 ≤ m + 2)
              linarith
      · simp only [θ, Fin.snoc_castSucc,
          show (1 + θ' j) * (1 + η) - 1 = θ' j * (1 + η) + η by ring]
        have hj := hθ' j
        have hpow_nn : 0 ≤ (1 + u) ^ (m + 1) - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
        calc |θ' j * (1 + η) + η| ≤ |θ' j| * |1 + η| + |η| :=
              (abs_add_le _ _).trans (by rw [abs_mul])
          _ ≤ ((1 + u) ^ (m + 1) - 1) * (1 + u) + u := by gcongr
          _ = (1 + u) ^ (m + 2) - 1 := by rw [pow_succ]; ring
    · rw [flDotFin_succ_succ, hadd, hdot', hmul, add_mul, Finset.sum_mul]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [Fin.init, θ, Fin.snoc_castSucc]; ring
      · simp only [θ, Fin.snoc_last]; ring

private theorem flDotFin_rnBinade_inv_pow2 (p : ℕ) :
    ∀ {k : ℕ} (x x' y y' : Fin k → ℝ) (e : Fin k → ℤ),
      (∀ i, x' i = x i * (2 : ℝ) ^ e i) → (∀ i, y' i = y i * (2 : ℝ) ^ (-e i)) →
      flDotFin (fun a b ↦ FloatingPoint.rnBinade p (a + b))
        (fun a b ↦ FloatingPoint.rnBinade p (a * b)) x' y' =
      flDotFin (fun a b ↦ FloatingPoint.rnBinade p (a + b))
        (fun a b ↦ FloatingPoint.rnBinade p (a * b)) x y
  | 0, _, _, _, _, _, _, _ => rfl
  | 1, x, x', y, y', e, hx, hy => by
    simp only [flDotFin_one, hx 0, hy 0]; congr 1
    rw [mul_mul_mul_comm, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero,
      mul_one]
  | m + 2, x, x', y, y', e, hx, hy => by
    simp only [flDotFin_succ_succ]
    rw [flDotFin_rnBinade_inv_pow2 p (Fin.init x) (Fin.init x') (Fin.init y)
      (Fin.init y') (Fin.init e) (fun i ↦ hx i.castSucc) (fun i ↦ hy i.castSucc)]
    congr 2; rw [hx (Fin.last _), hy (Fin.last _), mul_mul_mul_comm,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, mul_one]

private def forwardSubstLoop (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : (k : ℕ) → k ≤ n → Fin k → ℝ
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := forwardSubstLoop flAdd flSub flMul flDiv L b k (Nat.le_of_succ_le hk)
    let i : Fin n := ⟨k, hk⟩
    let rowPrefix : Fin k → ℝ :=
      fun j ↦ L i ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hk)⟩
    Fin.snoc prev (flDiv (flSub (b i) (flDotFin flAdd flMul rowPrefix prev)) (L i i))

private theorem forwardSubstLoop_castLE (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    ∀ (k₂ k₁ : ℕ) (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ n) (j : Fin k₁),
      forwardSubstLoop flAdd flSub flMul flDiv L b k₂ hk₂ (Fin.castLE hk₁ j) =
        forwardSubstLoop flAdd flSub flMul flDiv L b k₁ (le_trans hk₁ hk₂) j
  | 0, k₁, hk₁, _, j => by have hk0 : k₁ = 0 := (by omega); subst hk0; exact Fin.elim0 j
  | k + 1, k₁, hk₁, hk₂, j => by
    rcases eq_or_lt_of_le hk₁ with rfl | hlt
    · rfl
    · have hk1k : k₁ ≤ k := Nat.le_of_lt_succ hlt
      rw [show Fin.castLE hk₁ j = (Fin.castLE hk1k j).castSucc from rfl,
        forwardSubstLoop, Fin.snoc_castSucc]
      exact forwardSubstLoop_castLE flAdd flSub flMul flDiv L b k k₁ hk1k
        (Nat.le_of_succ_le hk₂) j

/-- Computable floating-point forward substitution solving `L *ᵥ y = b` for lower triangular `L`. -/
def forwardSubst (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : Fin n → ℝ :=
  forwardSubstLoop flAdd flSub flMul flDiv L b n le_rfl

/-- Row recurrence identity for `forwardSubst`. -/
theorem forwardSubst_apply (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : Fin n) :
    forwardSubst flAdd flSub flMul flDiv L b i =
      flDiv (flSub (b i) (flDotFin flAdd flMul
        (fun j : Fin i.val ↦ L i ⟨j.val, lt_trans j.isLt i.isLt⟩)
        (fun j : Fin i.val ↦ forwardSubst flAdd flSub flMul flDiv L b
          ⟨j.val, lt_trans j.isLt i.isLt⟩))) (L i i) := by
  have hcast := forwardSubstLoop_castLE flAdd flSub flMul flDiv L b n (i.val + 1) i.isLt le_rfl
    (Fin.last i.val)
  rw [show (Fin.castLE i.isLt (Fin.last i.val) : Fin n) = i from Fin.ext rfl] at hcast
  change forwardSubstLoop flAdd flSub flMul flDiv L b n le_rfl i = _
  rw [hcast, forwardSubstLoop, Fin.snoc_last]; congr 1; congr 1; congr 1
  exact funext fun j ↦ (forwardSubstLoop_castLE flAdd flSub flMul flDiv L b n i.val
    (Nat.le_of_lt i.isLt) le_rfl j).symm

/-- Backward error theorem for floating-point forward substitution `forwardSubst`. -/
theorem forwardSubst_backward_error (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (hLtri : L.IsLowerTriangular) (hLdiag : ∀ i, L i i ≠ 0)
    {u : ℝ} (hu : 0 ≤ u) (hnu : ((n : ℝ) + 3) * u ≤ 1 / 2)
    (hflAdd : ∀ x y, FloatingPoint.IsFloatRound u (x + y) (flAdd x y))
    (hflSub : ∀ x y, FloatingPoint.IsFloatRound u (x - y) (flSub x y))
    (hflMul : ∀ x y, FloatingPoint.IsFloatRound u (x * y) (flMul x y))
    (hflDiv : ∀ x y, y ≠ 0 → FloatingPoint.IsFloatRound u (x / y) (flDiv x y)) :
    ∃ ΔL : Matrix (Fin n) (Fin n) ℝ,
      (L + ΔL) *ᵥ forwardSubst flAdd flSub flMul flDiv L b = b ∧
      ∀ i j, |ΔL i j| ≤ 2 * ((n : ℝ) + 2) * u * |L i j| := by
  classical
  set yhat := forwardSubst flAdd flSub flMul flDiv L b
  have hrow : ∀ i : Fin n, ∃ θ : Fin i.val → ℝ, ∃ c : ℝ,
      (∀ j, |θ j| ≤ 2 * ((n : ℝ) + 2) * u) ∧ |c| ≤ 2 * ((n : ℝ) + 2) * u ∧
      (∑ j : Fin i.val, L i ⟨j.val, lt_trans j.isLt i.isLt⟩ *
        yhat ⟨j.val, lt_trans j.isLt i.isLt⟩ * (1 + θ j)) + L i i * yhat i * (1 + c) = b i := by
    intro i
    let rowPref : Fin i.val → ℝ := fun j ↦ L i ⟨j.val, lt_trans j.isLt i.isLt⟩
    let yPref : Fin i.val → ℝ := fun j ↦ yhat ⟨j.val, lt_trans j.isLt i.isLt⟩
    obtain ⟨θ, hθ, hdot⟩ := flDotFin_eq_sum_one_add flAdd flMul hu hflAdd hflMul rowPref yPref
    obtain ⟨δs, hδs, hsub⟩ := (FloatingPoint.isFloatRound_iff _ _ _).mp
      (hflSub (b i) (flDotFin flAdd flMul rowPref yPref))
    obtain ⟨δd, hδd, hdiv⟩ := (FloatingPoint.isFloatRound_iff _ _ _).mp
      (hflDiv (flSub (b i) (flDotFin flAdd flMul rowPref yPref)) (L i i) (hLdiag i))
    have hyi := forwardSubst_apply flAdd flSub flMul flDiv L b i
    let Q := (1 + δs) * (1 + δd)
    have hiu : (i.val : ℝ) * u ≤ 1 / 2 := by
      have : (i.val : ℝ) ≤ (n : ℝ) + 3 := by exact_mod_cast (i.isLt.le.trans (by omega))
      nlinarith
    have h2u : (2 : ℝ) * u ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) + 3 := by exact_mod_cast (show 2 ≤ n + 3 by omega)
      nlinarith
    obtain ⟨hQlo, hQhi⟩ := prod_two_one_add_bounds hδs hδd hu (by nlinarith)
    have hQpos : 0 < Q := lt_of_lt_of_le (pow_pos (by nlinarith) 2) hQlo
    have hQinv := abs_inv_prod_sub_one_le (k := 2) hu h2u hQlo hQhi
    have hLy0 : L i i * yhat i = (b i - flDotFin flAdd flMul rowPref yPref) * Q := by
      change L i i * forwardSubst flAdd flSub flMul flDiv L b i = _
      rw [hyi, hdiv, hsub]; dsimp only [Q]; field_simp [hLdiag i]
    have hLy : L i i * yhat i * Q⁻¹ = b i - flDotFin flAdd flMul rowPref yPref := by
      rw [hLy0, mul_inv_cancel_right₀ hQpos.ne']
    refine ⟨θ, Q⁻¹ - 1, fun j ↦ ?_, ?_, ?_⟩
    · have : (i.val : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (i.isLt.le.trans (by omega))
      exact (hθ j).trans ((one_add_pow_sub_one_le_two_mul hu hiu).trans (by nlinarith))
    · have : (2 : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (show 2 ≤ n + 2 by omega)
      nlinarith
    · rw [← hdot, show 1 + (Q⁻¹ - 1) = Q⁻¹ by ring, hLy]; ring
  choose θ c hθ hc heq using hrow
  let ΔL : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if hlt : j.val < i.val then L i j * θ i ⟨j.val, hlt⟩ else if j = i then L i i * c i else 0
  refine ⟨ΔL, ?_, fun i j ↦ ?_⟩
  · ext i; change ∑ j : Fin n, (L + ΔL) i j * yhat j = b i
    rw [sum_lt_add_diag_eq_sum_of_upper_zero i _ fun j hij ↦ by simp [ΔL, hij.ne', hLtri hij]]
    have hpref : (∑ j : Fin i.val, (L + ΔL) i ⟨j.val, lt_trans j.isLt i.isLt⟩ *
        yhat ⟨j.val, lt_trans j.isLt i.isLt⟩) =
        ∑ j : Fin i.val, L i ⟨j.val, lt_trans j.isLt i.isLt⟩ *
          yhat ⟨j.val, lt_trans j.isLt i.isLt⟩ * (1 + θ i j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp only [Matrix.add_apply, ΔL, Matrix.of_apply, j.isLt, ↓reduceDIte]; ring
    have hdiag : (L + ΔL) i i * yhat i = L i i * yhat i * (1 + c i) := by
      simp only [Matrix.add_apply, ΔL, Matrix.of_apply, lt_irrefl, ↓reduceDIte, ↓reduceIte]; ring
    rw [hpref, hdiag, heq i]
  · dsimp only [ΔL, Matrix.of_apply]
    split_ifs with hlt hdiag
    · rw [abs_mul, mul_comm |L i j|]
      exact mul_le_mul_of_nonneg_right (hθ i ⟨j.val, hlt⟩) (abs_nonneg _)
    · subst hdiag; rw [abs_mul, mul_comm |L j j|]
      exact mul_le_mul_of_nonneg_right (hc j) (abs_nonneg _)
    · rw [abs_zero]; exact mul_nonneg (by positivity) (abs_nonneg _)

/-- Computable floating-point back substitution solving `U *ᵥ x = b` for upper triangular `U`. -/
def backSubst (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : Fin n) : ℝ :=
  forwardSubst flAdd flSub flMul flDiv (U.submatrix Fin.rev Fin.rev) (b ∘ Fin.rev) (Fin.rev i)
theorem backSubst_def (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : Fin n) :
    backSubst flAdd flSub flMul flDiv U b i =
      forwardSubst flAdd flSub flMul flDiv (U.submatrix Fin.rev Fin.rev) (b ∘ Fin.rev)
        (Fin.rev i) := by rfl

/-- Backward error theorem for floating-point back substitution `backSubst`. -/
theorem backSubst_backward_error (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (hUtri : U.IsUpperTriangular) (hUdiag : ∀ i, U i i ≠ 0)
    {u : ℝ} (hu : 0 ≤ u) (hnu : ((n : ℝ) + 3) * u ≤ 1 / 2)
    (hflAdd : ∀ x y, FloatingPoint.IsFloatRound u (x + y) (flAdd x y))
    (hflSub : ∀ x y, FloatingPoint.IsFloatRound u (x - y) (flSub x y))
    (hflMul : ∀ x y, FloatingPoint.IsFloatRound u (x * y) (flMul x y))
    (hflDiv : ∀ x y, y ≠ 0 → FloatingPoint.IsFloatRound u (x / y) (flDiv x y)) :
    ∃ ΔU : Matrix (Fin n) (Fin n) ℝ,
      (U + ΔU) *ᵥ backSubst flAdd flSub flMul flDiv U b = b ∧
      ∀ i j, |ΔU i j| ≤ 2 * ((n : ℝ) + 2) * u * |U i j| := by
  let U' := U.submatrix Fin.rev Fin.rev
  obtain ⟨ΔU', hsol', hbnd'⟩ := forwardSubst_backward_error flAdd flSub flMul flDiv U'
    (b ∘ Fin.rev) (fun i j hij ↦ hUtri (Fin.rev_lt_rev.mpr hij)) (fun i ↦ hUdiag (Fin.rev i))
    hu hnu hflAdd hflSub hflMul hflDiv
  let ΔU := ΔU'.submatrix Fin.rev Fin.rev
  refine ⟨ΔU, ?_, fun i j ↦ by simpa [U', ΔU] using hbnd' (Fin.rev i) (Fin.rev j)⟩
  ext i; have hi := congr_fun hsol' (Fin.rev i); simp only [Function.comp_apply, Fin.rev_rev] at hi
  rw [← hi, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← Equiv.sum_comp Fin.revPerm]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [U', ΔU, backSubst_def]

/-- Exact power-of-two column-scaling mantissa invariance for binary floating-point back
substitution: `backSubst` on `(U * pow2Diag k, b)` equals `(backSubst ... U b i) * 2 ^ (-k i)`. -/
theorem backSubst_rnBinade_mul_pow2Diag (p : ℕ) {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (k : Fin n → ℤ) (i : Fin n) :
    let flAdd := fun a c ↦ FloatingPoint.rnBinade p (a + c)
    let flSub := fun a c ↦ FloatingPoint.rnBinade p (a - c)
    let flMul := fun a c ↦ FloatingPoint.rnBinade p (a * c)
    let flDiv := fun a c ↦ FloatingPoint.rnBinade p (a / c)
    backSubst flAdd flSub flMul flDiv (U * pow2Diag k) b i =
      backSubst flAdd flSub flMul flDiv U b i * (2 : ℝ) ^ (-k i) := by
  intro flAdd flSub flMul flDiv
  let U₀ := U.submatrix Fin.rev Fin.rev; let U₁ := (U * pow2Diag k).submatrix Fin.rev Fin.rev
  let y₀ := forwardSubst flAdd flSub flMul flDiv U₀ (b ∘ Fin.rev)
  let y₁ := forwardSubst flAdd flSub flMul flDiv U₁ (b ∘ Fin.rev)
  have hmain : ∀ m : ℕ, ∀ hm : m < n,
      y₁ ⟨m, hm⟩ = y₀ ⟨m, hm⟩ * (2 : ℝ) ^ (-k (Fin.rev ⟨m, hm⟩)) := by
    intro m; induction m using Nat.strong_induction_on with | ind m ih =>
      intro hm; let a : Fin n := ⟨m, hm⟩
      have hU1_eq : ∀ j : Fin n, U₁ a j = U₀ a j * (2 : ℝ) ^ k (Fin.rev j) := fun j ↦ by
        simp [U₁, U₀, pow2Diag_def, Matrix.mul_diagonal]
      have hdot := flDotFin_rnBinade_inv_pow2 p
        (fun j : Fin a.val ↦ U₀ a ⟨j.val, lt_trans j.isLt a.isLt⟩)
        (fun j : Fin a.val ↦ U₁ a ⟨j.val, lt_trans j.isLt a.isLt⟩)
        (fun j : Fin a.val ↦ y₀ ⟨j.val, lt_trans j.isLt a.isLt⟩)
        (fun j : Fin a.val ↦ y₁ ⟨j.val, lt_trans j.isLt a.isLt⟩)
        (fun j ↦ k (Fin.rev ⟨j.val, lt_trans j.isLt a.isLt⟩))
        (fun j ↦ hU1_eq ⟨j.val, lt_trans j.isLt a.isLt⟩)
        (fun j ↦ ih j.val j.isLt (lt_trans j.isLt a.isLt))
      change y₁ a = y₀ a * (2 : ℝ) ^ (-k (Fin.rev a))
      rw [show y₁ a = forwardSubst flAdd flSub flMul flDiv U₁ (b ∘ Fin.rev) a from rfl,
        show y₀ a = forwardSubst flAdd flSub flMul flDiv U₀ (b ∘ Fin.rev) a from rfl,
        forwardSubst_apply, forwardSubst_apply, hdot, hU1_eq a]
      exact rnBinade_div_right_zpow_two p _ (U₀ a a) (k (Fin.rev a))
  have hi := hmain (Fin.rev i).val (Fin.rev i).isLt
  rw [show (⟨(Fin.rev i).val, (Fin.rev i).isLt⟩ : Fin n) = Fin.rev i from Fin.ext rfl,
    Fin.rev_rev] at hi; exact hi

private def cholRowPrefix (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) {n k : ℕ} (hk : k < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (prevRows : Fin k → Fin n → ℝ) : (c : ℕ) → c ≤ k → Fin c → ℝ
  | 0, _ => Fin.elim0
  | c + 1, hc =>
    let pref := cholRowPrefix flAdd flSub flMul flDiv hk A prevRows c (Nat.le_of_succ_le hc)
    let jc : Fin k := ⟨c, hc⟩; let jn : Fin n := ⟨c, lt_trans hc hk⟩; let in_ : Fin n := ⟨k, hk⟩
    let other : Fin c → ℝ := fun m ↦ prevRows jc ⟨m.val, lt_trans m.isLt (lt_trans hc hk)⟩
    Fin.snoc pref (flDiv (flSub (A in_ jn) (flDotFin flAdd flMul pref other)) (prevRows jc jn))

private theorem cholRowPrefix_castLE (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) {n k : ℕ}
    (hk : k < n) (A : Matrix (Fin n) (Fin n) ℝ) (prevRows : Fin k → Fin n → ℝ) :
    ∀ (c₂ c₁ : ℕ) (hc₁ : c₁ ≤ c₂) (hc₂ : c₂ ≤ k) (m : Fin c₁),
      cholRowPrefix flAdd flSub flMul flDiv hk A prevRows c₂ hc₂ (Fin.castLE hc₁ m) =
        cholRowPrefix flAdd flSub flMul flDiv hk A prevRows c₁ (le_trans hc₁ hc₂) m
  | 0, c₁, hc₁, _, m => by have h0 : c₁ = 0 := (by omega); subst h0; exact Fin.elim0 m
  | c + 1, c₁, hc₁, hc₂, m => by
    rcases eq_or_lt_of_le hc₁ with rfl | hlt
    · rfl
    · have hc1c : c₁ ≤ c := Nat.le_of_lt_succ hlt
      rw [show Fin.castLE hc₁ m = (Fin.castLE hc1c m).castSucc from rfl,
        cholRowPrefix, Fin.snoc_castSucc]
      exact cholRowPrefix_castLE flAdd flSub flMul flDiv hk A prevRows c c₁ hc1c
        (Nat.le_of_succ_le hc₂) m

private def cholBuildRows (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) (flSqrt : ℝ → ℝ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) : (k : ℕ) → k ≤ n → (Fin k → Fin n → ℝ)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prevRows := cholBuildRows flAdd flSub flMul flDiv flSqrt A k (Nat.le_of_succ_le hk)
    let rowPref := cholRowPrefix flAdd flSub flMul flDiv hk A prevRows k le_rfl
    let in_ : Fin n := ⟨k, hk⟩
    let diagVal := flSqrt (flSub (A in_ in_) (flDotFin flAdd flMul rowPref rowPref))
    Fin.snoc prevRows fun j ↦
      if hlt : j.val < k then rowPref ⟨j.val, hlt⟩ else if j.val = k then diagVal else 0

private theorem cholBuildRows_castLE (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) (flSqrt : ℝ → ℝ)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (k₂ k₁ : ℕ) (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ n) (i : Fin k₁),
      cholBuildRows flAdd flSub flMul flDiv flSqrt A k₂ hk₂ (Fin.castLE hk₁ i) =
        cholBuildRows flAdd flSub flMul flDiv flSqrt A k₁ (le_trans hk₁ hk₂) i
  | 0, k₁, hk₁, _, i => by have h0 : k₁ = 0 := (by omega); subst h0; exact Fin.elim0 i
  | k + 1, k₁, hk₁, hk₂, i => by
    rcases eq_or_lt_of_le hk₁ with rfl | hlt
    · rfl
    · have hk1k : k₁ ≤ k := Nat.le_of_lt_succ hlt
      rw [show Fin.castLE hk₁ i = (Fin.castLE hk1k i).castSucc from rfl,
        cholBuildRows, Fin.snoc_castSucc]
      exact cholBuildRows_castLE flAdd flSub flMul flDiv flSqrt A k k₁ hk1k
        (Nat.le_of_succ_le hk₂) i

/-- Computable floating-point unblocked Cholesky factorization producing lower triangular `Lhat`. -/
def unblockedCholesky (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) (flSqrt : ℝ → ℝ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (cholBuildRows flAdd flSub flMul flDiv flSqrt A n le_rfl)

/-- `unblockedCholesky` always produces a lower triangular matrix. -/
theorem unblockedCholesky_isLowerTriangular (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ)
    (flSqrt : ℝ → ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (unblockedCholesky flAdd flSub flMul flDiv flSqrt A).IsLowerTriangular := by
  intro i j hij; have hij_val : i.val < j.val := hij
  have hcast := cholBuildRows_castLE flAdd flSub flMul flDiv flSqrt A n (i.val + 1) i.isLt le_rfl
    (Fin.last i.val)
  rw [show (Fin.castLE i.isLt (Fin.last i.val) : Fin n) = i from Fin.ext rfl] at hcast
  change cholBuildRows flAdd flSub flMul flDiv flSqrt A n le_rfl i j = 0
  rw [hcast, cholBuildRows, Fin.snoc_last]
  simp [show ¬ j.val < i.val by omega, show j.val ≠ i.val by omega]

/-- The computed floating-point radicand `flSub (A i i) (flDot ...)` at step `i` of
`unblockedCholesky`. -/
def cholStepRadicand (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) (flSqrt : ℝ → ℝ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  let Lhat := unblockedCholesky flAdd flSub flMul flDiv flSqrt A
  flSub (A i i) (flDotFin flAdd flMul
    (fun k : Fin i.val ↦ Lhat i ⟨k.val, lt_trans k.isLt i.isLt⟩)
    (fun k : Fin i.val ↦ Lhat i ⟨k.val, lt_trans k.isLt i.isLt⟩))
theorem cholStepRadicand_def (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) (flSqrt : ℝ → ℝ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    cholStepRadicand flAdd flSub flMul flDiv flSqrt A i =
      let Lhat := unblockedCholesky flAdd flSub flMul flDiv flSqrt A
      flSub (A i i) (flDotFin flAdd flMul
        (fun k : Fin i.val ↦ Lhat i ⟨k.val, lt_trans k.isLt i.isLt⟩)
        (fun k : Fin i.val ↦ Lhat i ⟨k.val, lt_trans k.isLt i.isLt⟩)) := by rfl

/-- Predicate expressing that `unblockedCholesky` encounters strictly positive radicands at every
diagonal step and thus runs to completion. -/
def UnblockedCholeskyCompletes (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) (flSqrt : ℝ → ℝ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i : Fin n, 0 < cholStepRadicand flAdd flSub flMul flDiv flSqrt A i
theorem unblockedCholeskyCompletes_def (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) (flSqrt : ℝ → ℝ)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    UnblockedCholeskyCompletes flAdd flSub flMul flDiv flSqrt A =
      (∀ i : Fin n, 0 < cholStepRadicand flAdd flSub flMul flDiv flSqrt A i) := by rfl
@[simp, grind =] theorem unblockedCholeskyCompletes_iff (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ)
    (flSqrt : ℝ → ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    UnblockedCholeskyCompletes flAdd flSub flMul flDiv flSqrt A ↔
      ∀ i : Fin n, 0 < cholStepRadicand flAdd flSub flMul flDiv flSqrt A i := by rfl

private theorem unblockedCholesky_row_eq_rowPref (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ)
    (flSqrt : ℝ → ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (k : Fin i.val) :
    unblockedCholesky flAdd flSub flMul flDiv flSqrt A i ⟨k.val, lt_trans k.isLt i.isLt⟩ =
      cholRowPrefix flAdd flSub flMul flDiv i.isLt A
        (cholBuildRows flAdd flSub flMul flDiv flSqrt A i.val (Nat.le_of_lt i.isLt))
        i.val le_rfl k := by
  have hcast := cholBuildRows_castLE flAdd flSub flMul flDiv flSqrt A n (i.val + 1) i.isLt le_rfl
    (Fin.last i.val)
  rw [show (Fin.castLE i.isLt (Fin.last i.val) : Fin n) = i from Fin.ext rfl] at hcast
  change cholBuildRows flAdd flSub flMul flDiv flSqrt A n le_rfl i
    ⟨k.val, lt_trans k.isLt i.isLt⟩ = _
  rw [hcast, cholBuildRows, Fin.snoc_last]; simp only [k.isLt, ↓reduceDIte]

/-- Diagonal recurrence for `unblockedCholesky`: `Lhat i i = flSqrt (cholStepRadicand ... i)`. -/
theorem unblockedCholesky_apply_diag (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) (flSqrt : ℝ → ℝ)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    unblockedCholesky flAdd flSub flMul flDiv flSqrt A i i =
      flSqrt (cholStepRadicand flAdd flSub flMul flDiv flSqrt A i) := by
  have hcast := cholBuildRows_castLE flAdd flSub flMul flDiv flSqrt A n (i.val + 1) i.isLt le_rfl
    (Fin.last i.val)
  rw [show (Fin.castLE i.isLt (Fin.last i.val) : Fin n) = i from Fin.ext rfl] at hcast
  change cholBuildRows flAdd flSub flMul flDiv flSqrt A n le_rfl i i = _
  rw [hcast, cholBuildRows, Fin.snoc_last, cholStepRadicand_def]
  simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
  rw [show (fun k : Fin i.val ↦ unblockedCholesky flAdd flSub flMul flDiv flSqrt A i
      ⟨k.val, lt_trans k.isLt i.isLt⟩) = _ from
    funext (unblockedCholesky_row_eq_rowPref flAdd flSub flMul flDiv flSqrt A i)]

/-- Strictly lower-triangular recurrence for `unblockedCholesky`. -/
theorem unblockedCholesky_apply_lt (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) (flSqrt : ℝ → ℝ)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hij : j < i) :
    let Lhat := unblockedCholesky flAdd flSub flMul flDiv flSqrt A
    Lhat i j = flDiv (flSub (A i j) (flDotFin flAdd flMul
      (fun k : Fin j.val ↦ Lhat i ⟨k.val, lt_trans k.isLt (lt_trans hij i.isLt)⟩)
      (fun k : Fin j.val ↦ Lhat j ⟨k.val, lt_trans k.isLt j.isLt⟩))) (Lhat j j) := by
  intro Lhat; have hj_lt : j.val < i.val := hij
  have hrow := unblockedCholesky_row_eq_rowPref flAdd flSub flMul flDiv flSqrt A i ⟨j.val, hj_lt⟩
  have hpref := cholRowPrefix_castLE flAdd flSub flMul flDiv i.isLt A
    (cholBuildRows flAdd flSub flMul flDiv flSqrt A i.val (Nat.le_of_lt i.isLt))
    i.val (j.val + 1) hj_lt le_rfl (Fin.last j.val)
  rw [show (Fin.castLE hj_lt (Fin.last j.val) : Fin i.val) = ⟨j.val, hj_lt⟩ from
    Fin.ext rfl] at hpref
  change Lhat i j = _
  rw [show Lhat i j = cholRowPrefix flAdd flSub flMul flDiv i.isLt A
      (cholBuildRows flAdd flSub flMul flDiv flSqrt A i.val (Nat.le_of_lt i.isLt))
      (j.val + 1) hj_lt (Fin.last j.val) from hrow.trans hpref, cholRowPrefix, Fin.snoc_last]
  have hrow_j : cholBuildRows flAdd flSub flMul flDiv flSqrt A i.val (Nat.le_of_lt i.isLt)
      ⟨j.val, hj_lt⟩ = Lhat j :=
    (cholBuildRows_castLE flAdd flSub flMul flDiv flSqrt A n i.val (Nat.le_of_lt i.isLt)
      le_rfl ⟨j.val, hj_lt⟩).symm
  have hother : (fun m : Fin j.val ↦ cholBuildRows flAdd flSub flMul flDiv flSqrt A i.val
      (Nat.le_of_lt i.isLt) ⟨j.val, hj_lt⟩ ⟨m.val, lt_trans m.isLt (lt_trans hj_lt i.isLt)⟩) =
      fun k : Fin j.val ↦ Lhat j ⟨k.val, lt_trans k.isLt j.isLt⟩ :=
    funext fun m ↦ congrFun hrow_j ⟨m.val, lt_trans m.isLt j.isLt⟩
  have hpref_eq : cholRowPrefix flAdd flSub flMul flDiv i.isLt A
      (cholBuildRows flAdd flSub flMul flDiv flSqrt A i.val (Nat.le_of_lt i.isLt))
      j.val (Nat.le_of_lt hj_lt) =
      fun k : Fin j.val ↦ Lhat i ⟨k.val, lt_trans k.isLt (lt_trans hij i.isLt)⟩ :=
    funext fun m ↦ ((cholRowPrefix_castLE flAdd flSub flMul flDiv i.isLt A _ i.val j.val
      (Nat.le_of_lt hj_lt) le_rfl m).symm).trans
      ((unblockedCholesky_row_eq_rowPref flAdd flSub flMul flDiv flSqrt A i
        ⟨m.val, lt_trans m.isLt hj_lt⟩).symm)
  rw [hpref_eq, hother, congrFun hrow_j j]

/-- Under completion and `u < 1`, every diagonal entry of `unblockedCholesky` is positive. -/
theorem unblockedCholesky_diag_pos (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) (flSqrt : ℝ → ℝ)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {u : ℝ} (hu1 : u < 1)
    (hflSqrt : ∀ x, 0 < x → FloatingPoint.IsFloatRound u (Real.sqrt x) (flSqrt x))
    (hcomp : UnblockedCholeskyCompletes flAdd flSub flMul flDiv flSqrt A) (i : Fin n) :
    0 < unblockedCholesky flAdd flSub flMul flDiv flSqrt A i i := by
  rw [unblockedCholesky_apply_diag]
  obtain ⟨δ, hδ, hsq⟩ := (FloatingPoint.isFloatRound_iff _ _ _).mp (hflSqrt _ (hcomp i))
  rw [hsq]; exact mul_pos (Real.sqrt_pos.mpr (hcomp i)) (by linarith [(abs_le.mp hδ).1])

/-- Under completion and `u < 1`, `unblockedCholesky` returns an invertible matrix. -/
theorem unblockedCholesky_isUnit (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) (flSqrt : ℝ → ℝ)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {u : ℝ} (hu1 : u < 1)
    (hflSqrt : ∀ x, 0 < x → FloatingPoint.IsFloatRound u (Real.sqrt x) (flSqrt x))
    (hcomp : UnblockedCholeskyCompletes flAdd flSub flMul flDiv flSqrt A) :
    IsUnit (unblockedCholesky flAdd flSub flMul flDiv flSqrt A) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular _
    (unblockedCholesky_isLowerTriangular flAdd flSub flMul flDiv flSqrt A)]
  exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    (unblockedCholesky_diag_pos flAdd flSub flMul flDiv flSqrt A hu1 hflSqrt hcomp i).ne').isUnit

private theorem entrywise_chol_step_bound {n m r : ℕ} {u a_last b_last A_ij Q : ℝ}
    (x y θ : Fin m → ℝ) (hu : 0 ≤ u) (hnu : ((n : ℝ) + 3) * u ≤ 1 / 2)
    (hm : m ≤ n) (hr : r ≤ n + 3) (hθ : ∀ k, |θ k| ≤ (1 + u) ^ m - 1)
    (hQlo : (1 - u) ^ r ≤ Q) (hQhi : Q ≤ (1 + u) ^ r)
    (hAeq : a_last * b_last = (A_ij - ∑ k : Fin m, x k * y k * (1 + θ k)) * Q) :
    |(∑ k : Fin m, x k * y k) + a_last * b_last - A_ij| ≤
      2 * ((n : ℝ) + 3) * u * ((∑ k : Fin m, |x k| * |y k|) + |a_last| * |b_last|) := by
  have hru : (r : ℝ) * u ≤ 1 / 2 := by
    have : (r : ℝ) ≤ (n : ℝ) + 3 := by exact_mod_cast hr
    nlinarith
  have hmu : (m : ℝ) * u ≤ 1 / 2 := by
    have : (m : ℝ) ≤ (n : ℝ) + 3 := by exact_mod_cast (hm.trans (by omega))
    nlinarith
  have h1u : 0 < 1 - u := by
    have : (1 : ℝ) ≤ (n : ℝ) + 3 := by exact_mod_cast (show 1 ≤ n + 3 by omega)
    nlinarith
  have hQpos : 0 < Q := lt_of_lt_of_le (pow_pos h1u r) hQlo
  have hQinv := abs_inv_prod_sub_one_le hu hru hQlo hQhi
  have hsubA : A_ij = (∑ k : Fin m, x k * y k * (1 + θ k)) + a_last * b_last * Q⁻¹ := by
    rw [hAeq, mul_inv_cancel_right₀ hQpos.ne']; ring
  have hdiff : (∑ k : Fin m, x k * y k) + a_last * b_last - A_ij =
      (∑ k : Fin m, -(x k * y k * θ k)) + a_last * b_last * (1 - Q⁻¹) := by
    rw [hsubA]
    calc (∑ k : Fin m, x k * y k) + a_last * b_last -
          ((∑ k : Fin m, x k * y k * (1 + θ k)) + a_last * b_last * Q⁻¹)
        = (∑ k : Fin m, (x k * y k - x k * y k * (1 + θ k))) + a_last * b_last * (1 - Q⁻¹) := by
          rw [Finset.sum_sub_distrib]; ring
      _ = (∑ k : Fin m, -(x k * y k * θ k)) + a_last * b_last * (1 - Q⁻¹) := by
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hgam_m : (1 + u) ^ m - 1 ≤ 2 * ((n : ℝ) + 3) * u :=
    (one_add_pow_sub_one_le_two_mul hu hmu).trans (by
      have : (m : ℝ) ≤ (n : ℝ) + 3 := by exact_mod_cast (hm.trans (by omega))
      nlinarith)
  have hgam_r : |1 - Q⁻¹| ≤ 2 * ((n : ℝ) + 3) * u := by
    rw [abs_sub_comm]; exact hQinv.trans (by
      have : (r : ℝ) ≤ (n : ℝ) + 3 := by exact_mod_cast hr
      nlinarith)
  rw [hdiff]
  calc |(∑ k : Fin m, -(x k * y k * θ k)) + a_last * b_last * (1 - Q⁻¹)|
      ≤ |∑ k : Fin m, -(x k * y k * θ k)| + |a_last * b_last * (1 - Q⁻¹)| := abs_add_le _ _
    _ ≤ (∑ k : Fin m, |-(x k * y k * θ k)|) + |a_last| * |b_last| * |1 - Q⁻¹| := by
        gcongr
        · exact Finset.abs_sum_le_sum_abs _ _
        · rw [abs_mul, abs_mul]
    _ ≤ (∑ k : Fin m, 2 * ((n : ℝ) + 3) * u * (|x k| * |y k|)) +
          2 * ((n : ℝ) + 3) * u * (|a_last| * |b_last|) := by
        refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) ?_
        · rw [abs_neg, abs_mul, abs_mul, mul_comm (|x k| * |y k|)]
          exact mul_le_mul_of_nonneg_right ((hθ k).trans hgam_m) (by positivity)
        · rw [mul_comm (|a_last| * |b_last|)]
          exact mul_le_mul_of_nonneg_right hgam_r (by positivity)
    _ = 2 * ((n : ℝ) + 3) * u * ((∑ k : Fin m, |x k| * |y k|) + |a_last| * |b_last|) := by
        rw [← Finset.mul_sum]; ring

/-- Entrywise backward error of `unblockedCholesky`: for symmetric `A` on which Cholesky completes
with `((n : ℝ) + 3) * u ≤ 1 / 2`,
`|(Lhat * Lhatᵀ - A) i j| ≤ 2 * (n + 3) * u * (|Lhat| * |Lhatᵀ|) i j`. -/
theorem unblockedCholesky_entrywise_error (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) (flSqrt : ℝ → ℝ)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hAsymm : A.IsSymm)
    {u : ℝ} (hu : 0 ≤ u) (hnu : ((n : ℝ) + 3) * u ≤ 1 / 2)
    (hflAdd : ∀ x y, FloatingPoint.IsFloatRound u (x + y) (flAdd x y))
    (hflSub : ∀ x y, FloatingPoint.IsFloatRound u (x - y) (flSub x y))
    (hflMul : ∀ x y, FloatingPoint.IsFloatRound u (x * y) (flMul x y))
    (hflDiv : ∀ x y, y ≠ 0 → FloatingPoint.IsFloatRound u (x / y) (flDiv x y))
    (hflSqrt : ∀ x, 0 < x → FloatingPoint.IsFloatRound u (Real.sqrt x) (flSqrt x))
    (hcomp : UnblockedCholeskyCompletes flAdd flSub flMul flDiv flSqrt A) :
    let Lhat := unblockedCholesky flAdd flSub flMul flDiv flSqrt A
    ∀ i j, |(Lhat * Lhatᵀ - A) i j| ≤
      2 * ((n : ℝ) + 3) * u * (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i j := by
  intro Lhat
  have hLtri := unblockedCholesky_isLowerTriangular flAdd flSub flMul flDiv flSqrt A
  have hu1 : u < 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) + 3 := by exact_mod_cast (show 3 ≤ n + 3 by omega)
    nlinarith
  have hLdiag := unblockedCholesky_diag_pos flAdd flSub flMul flDiv flSqrt A hu1 hflSqrt hcomp
  have hlow : ∀ i j : Fin n, j ≤ i →
      |(Lhat * Lhatᵀ - A) i j| ≤
        2 * ((n : ℝ) + 3) * u * (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i j := by
    intro i j hji
    have hmul_split : (Lhat * Lhatᵀ) i j =
        (∑ k : Fin j.val, Lhat i ⟨k.val, lt_trans k.isLt j.isLt⟩ *
          Lhat j ⟨k.val, lt_trans k.isLt j.isLt⟩) + Lhat i j * Lhat j j := by
      rw [Matrix.mul_apply]; simpa [Matrix.transpose_apply] using
        sum_lt_add_diag_eq_sum_of_upper_zero j (fun k ↦ Lhat i k * Lhatᵀ k j)
          fun k hjk ↦ by rw [Matrix.transpose_apply, show Lhat j k = 0 from hLtri hjk, mul_zero]
    have habs_split : (∑ k : Fin j.val, |Lhat i ⟨k.val, lt_trans k.isLt j.isLt⟩| *
          |Lhat j ⟨k.val, lt_trans k.isLt j.isLt⟩|) + |Lhat i j| * |Lhat j j| ≤
        (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i j := by
      have heq : (∑ k : Fin j.val, |Lhat i ⟨k.val, lt_trans k.isLt j.isLt⟩| *
            |Lhat j ⟨k.val, lt_trans k.isLt j.isLt⟩|) + |Lhat i j| * |Lhat j j| =
          (∑ k : Fin n, if k.val < j.val then |Lhat i k| * |Lhat j k| else 0) +
            |Lhat i j| * |Lhat j j| := by
        rw [sum_ite_lt_eq_sum_fin j.val j.isLt.le (fun k ↦ |Lhat i k| * |Lhat j k|)]
      rw [heq, Matrix.mul_apply, ← Finset.sum_erase_add Finset.univ
        (fun k ↦ Matrix.entryAbs Lhat i k * Matrix.entryAbs Lhatᵀ k j) (Finset.mem_univ j)]
      simp only [Matrix.entryAbs_apply, Matrix.transpose_apply]; refine add_le_add ?_ le_rfl
      rw [← Finset.sum_erase_add Finset.univ
        (fun k : Fin n ↦ if k.val < j.val then |Lhat i k| * |Lhat j k| else 0) (Finset.mem_univ j)]
      simp only [lt_irrefl, ↓reduceIte, add_zero]
      exact Finset.sum_le_sum fun k _ ↦ by split_ifs <;> [exact le_rfl; positivity]
    rw [Matrix.sub_apply, hmul_split]
    rcases eq_or_lt_of_le hji with rfl | hjlt
    · let pref : Fin j.val → ℝ := fun k ↦ Lhat j ⟨k.val, lt_trans k.isLt j.isLt⟩
      obtain ⟨θ, hθ, hdot⟩ := flDotFin_eq_sum_one_add flAdd flMul hu hflAdd hflMul pref pref
      obtain ⟨δs, hδs, hsub⟩ := (FloatingPoint.isFloatRound_iff _ _ _).mp
        (hflSub (A j j) (flDotFin flAdd flMul pref pref))
      obtain ⟨δr, hδr, hsqrt⟩ := (FloatingPoint.isFloatRound_iff _ _ _).mp
        (hflSqrt (cholStepRadicand flAdd flSub flMul flDiv flSqrt A j) (hcomp j))
      have hLj : Lhat j j =
          Real.sqrt (cholStepRadicand flAdd flSub flMul flDiv flSqrt A j) * (1 + δr) := by
        change unblockedCholesky flAdd flSub flMul flDiv flSqrt A j j = _
        rw [unblockedCholesky_apply_diag, hsqrt]
      have hLj2 : Lhat j j ^ 2 =
          cholStepRadicand flAdd flSub flMul flDiv flSqrt A j * (1 + δr) ^ 2 := by
        rw [hLj, mul_pow, Real.sq_sqrt (hcomp j).le]
      have hLsq : Lhat j j * Lhat j j =
          (A j j - ∑ k : Fin j.val, pref k * pref k * (1 + θ k)) * ((1 + δs) * (1 + δr) ^ 2) := by
        rw [← hdot, ← sq, hLj2, cholStepRadicand_def, hsub]; ring
      obtain ⟨h2lo, h2hi⟩ := prod_two_one_add_bounds hδr hδr hu hu1.le
      have h1δs := abs_le.mp hδs; have h1δr := abs_le.mp hδr
      have hQlo : (1 - u) ^ 3 ≤ (1 + δs) * (1 + δr) ^ 2 :=
        calc (1 - u) ^ 3 = (1 - u) * (1 - u) ^ 2 := by ring
          _ ≤ (1 + δs) * ((1 + δr) * (1 + δr)) :=
              mul_le_mul (by linarith) h2lo (by positivity) (by linarith)
          _ = (1 + δs) * (1 + δr) ^ 2 := by ring
      have hQhi : (1 + δs) * (1 + δr) ^ 2 ≤ (1 + u) ^ 3 :=
        calc (1 + δs) * (1 + δr) ^ 2 = (1 + δs) * ((1 + δr) * (1 + δr)) := by ring
          _ ≤ (1 + u) * (1 + u) ^ 2 :=
              mul_le_mul (by linarith) h2hi (mul_nonneg (by linarith) (by linarith)) (by linarith)
          _ = (1 + u) ^ 3 := by ring
      exact (entrywise_chol_step_bound pref pref θ hu hnu j.isLt.le (by omega) hθ hQlo hQhi
        hLsq).trans (mul_le_mul_of_nonneg_left habs_split (by positivity))
    · let pref_i : Fin j.val → ℝ :=
        fun k ↦ Lhat i ⟨k.val, lt_trans k.isLt (lt_trans hjlt i.isLt)⟩
      let pref_j : Fin j.val → ℝ := fun k ↦ Lhat j ⟨k.val, lt_trans k.isLt j.isLt⟩
      obtain ⟨θ, hθ, hdot⟩ := flDotFin_eq_sum_one_add flAdd flMul hu hflAdd hflMul pref_i pref_j
      obtain ⟨δs, hδs, hsub⟩ := (FloatingPoint.isFloatRound_iff _ _ _).mp
        (hflSub (A i j) (flDotFin flAdd flMul pref_i pref_j))
      obtain ⟨δd, hδd, hdiv⟩ := (FloatingPoint.isFloatRound_iff _ _ _).mp
        (hflDiv (flSub (A i j) (flDotFin flAdd flMul pref_i pref_j)) (Lhat j j) (hLdiag j).ne')
      have hLij := unblockedCholesky_apply_lt flAdd flSub flMul flDiv flSqrt A hjlt
      have hLprod : Lhat i j * Lhat j j =
          (A i j - ∑ k : Fin j.val, pref_i k * pref_j k * (1 + θ k)) * ((1 + δs) * (1 + δd)) := by
        have hLj_ne : Lhat j j ≠ 0 := (hLdiag j).ne'
        change unblockedCholesky flAdd flSub flMul flDiv flSqrt A i j * Lhat j j = _
        rw [← hdot, hLij, hdiv, hsub]; field_simp [hLj_ne]
      obtain ⟨hQlo, hQhi⟩ := prod_two_one_add_bounds hδs hδd hu hu1.le
      exact (entrywise_chol_step_bound pref_i pref_j θ hu hnu j.isLt.le (by omega) hθ hQlo hQhi
        hLprod).trans (mul_le_mul_of_nonneg_left habs_split (by positivity))
  intro i j; rcases le_or_gt j i with hji | hij
  · exact hlow i j hji
  · have hsym_E : (Lhat * Lhatᵀ - A) i j = (Lhat * Lhatᵀ - A) j i := by
      have hLL : (Lhat * Lhatᵀ) i j = (Lhat * Lhatᵀ) j i := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by simp only [Matrix.transpose_apply]; ring
      have hAji : A i j = A j i := (congrFun (congrFun hAsymm.eq i) j).symm
      simp only [Matrix.sub_apply, hLL, hAji]
    have hsym_abs : (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) i j =
        (Matrix.entryAbs Lhat * Matrix.entryAbs Lhatᵀ) j i := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [Matrix.entryAbs_apply, Matrix.transpose_apply]; ring
    rw [hsym_E, hsym_abs]; exact hlow j i hij.le

end TriangularAndCholesky

end Papers.arxiv_2609_12307
