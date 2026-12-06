module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Hachem, "The SK model with a sparse
   variance profile: free energy and AMP-based magnetization estimation at high temperature",
   arXiv:2604.25535 (v2), https://arxiv.org/abs/2604.25535. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25535.AmpConvergence
public import Papers.arxiv_2604_25535.FreeEnergy

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Joint Non-Vacuity Witnesses on Sparse Circulant and Banded Toeplitz Profiles

Constructs explicit non-degenerate sparse variance-profile sequences with sparsity scale
$K_n = \min(n, 2\lfloor\sqrt{n}\rfloor) \ll n$ (satisfying $K_n \ge \log n$ and $K_n / n \to 0$)
at temperature $t = 1/2 < \log 2$ and external field $h = 1/2 \ne 0$, verifying that all
standing assumptions (`SatisfiesAssCard`, `SatisfiesAssK`, `SatisfiesAssHT`, $K_n \ge \log n$,
`doublyStochastic`, and `IsSKMatrixSeq`) and all headline conclusions (`theorem_freeEnergy`,
`corollary_bisto`, `corollary_band`, and `theorem_amp`) hold jointly.

## Main declarations

- `Papers.arxiv_2604_25535.sparseScale`: sparsity scale $K_n = \min(n, 2\lfloor\sqrt{n}\rfloor)$
  satisfying $K_n \to \infty$, $K_n \ge \log n$, and $K_n / n \to 0$.
- `Papers.arxiv_2604_25535.sparseBandKernel`, `sparseBandMatrix`: sparse banded Toeplitz kernel
  and variance profile supported on $\{1, \ldots, \lfloor\sqrt{n}\rfloor\}$.
- `Papers.arxiv_2604_25535.sparseCircMatrix`: sparse doubly-stochastic circulant completion
  of `sparseBandMatrix` for $n \ge 5$ (uniform off-diagonal on $2 \le n < 5$, zero at $n < 2$).
- `Papers.arxiv_2604_25535.jointWitness_sparseCirculant`: simultaneous instantiation of
  Assumptions 2 and 3, $K_n \ge \log n$, doubly-stochastic row structure, **Theorem 2**,
  **Corollary 3**, and **Theorem 5**.
- `Papers.arxiv_2604_25535.jointWitness_sparseBandedToeplitz`: simultaneous instantiation of
  Assumptions 2 and 3, $K_n \ge \log n$, banded Toeplitz hypotheses, **Theorem 2**,
  **Corollary 4**, and **Theorem 5**.

## Source correspondence

- Joint domain non-vacuity witnesses for `arXiv:2604.25535v2`, Section 1.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-! ### Sparse sparsity scale $K_n = \min(n, 2\lfloor\sqrt{n}\rfloor)$ and matrix profiles -/

/-- Sparsity scale $K_n = \min(n, 2\lfloor\sqrt{n}\rfloor)$ satisfying $0 < K_n \le n$,
$K_n \ge \log n$, $K_n \to \infty$, and $K_n / n \to 0$. -/
noncomputable def sparseScale (n : ℕ) : ℝ :=
  min (n : ℝ) (2 * (Nat.sqrt n : ℝ))

/-- Banded Toeplitz kernel $\psi^{(n)}(k)$ supported on $\{1, \ldots, \lfloor\sqrt{n}\rfloor\}$
with uniform positive weights $1 / (2 \lfloor\sqrt{n}\rfloor)$. -/
noncomputable def sparseBandKernel (n k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k ≤ Nat.sqrt n then 1 / (2 * (Nat.sqrt n : ℝ)) else 0

/-- Banded Toeplitz variance-profile matrix $s^{(n)}_{ij} = \psi^{(n)}(|i - j|)$. -/
noncomputable def sparseBandMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ sparseBandKernel n (Int.natAbs ((i : ℤ) - j))

/-- Doubly stochastic sparse circulant variance-profile matrix agreeing with the circulant
completion of `sparseBandMatrix` for all $n \ge 5$. -/
noncomputable def sparseCircMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  if n < 2 then 0
  else if n < 5 then Matrix.of fun i j : Fin n ↦ if i = j then 0 else ((n : ℝ) - 1)⁻¹
  else sparseBandMatrix n +
    Matrix.of fun i j : Fin n ↦
      if i = j then 0 else sparseBandKernel n (n - Int.natAbs ((i : ℤ) - j))

private lemma two_mul_le_exp_nat : ∀ m : ℕ, 1 ≤ m → 2 * (m : ℝ) ≤ Real.exp (m : ℝ)
  | 0, hm => by omega
  | 1, _ => by
      have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      push_cast; linarith
  | m + 2, _ => by
      have ih := two_mul_le_exp_nat (m + 1) (by omega)
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have hsucc : Real.exp ((m + 2 : ℕ) : ℝ) = Real.exp ((m + 1 : ℕ) : ℝ) * Real.exp 1 := by
        rw [show ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring, Real.exp_add]
      rw [hsucc]
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      calc 2 * ((m + 2 : ℕ) : ℝ)
          = 2 * ((m + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
        _ ≤ 2 * ((m + 1 : ℕ) : ℝ) + 2 * ((m + 1 : ℕ) : ℝ) := by linarith
        _ = (2 * ((m + 1 : ℕ) : ℝ)) * 2 := by ring
        _ ≤ Real.exp ((m + 1 : ℕ) : ℝ) * Real.exp 1 :=
            mul_le_mul ih hexp1 zero_le_two (Real.exp_pos _).le

private lemma tendsto_natSqrt_atTop :
    Tendsto (fun n : ℕ ↦ (Nat.sqrt n : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨(Nat.ceil (max b 0) + 1) ^ 2, fun n hn ↦ ?_⟩
  have h1 : Nat.ceil (max b 0) + 1 ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt, ← sq]
    exact hn
  have h2 : b ≤ (Nat.ceil (max b 0) + 1 : ℝ) :=
    (le_max_left b 0).trans ((Nat.le_ceil (max b 0)).trans (by linarith))
  exact h2.trans (by exact_mod_cast h1)

theorem isSparsityScale_sparseScale : IsSparsityScale sparseScale := by
  refine isSparsityScale_iff.mpr ⟨fun n hn ↦ ?_, ?_⟩
  · have hm : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn
    have h2m : 0 < 2 * (Nat.sqrt n : ℝ) := by positivity
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact ⟨lt_min hn' h2m, min_le_left _ _⟩
  · rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp tendsto_natCast_atTop_atTop b
    obtain ⟨N₂, hN₂⟩ :=
      tendsto_atTop_atTop.mp (tendsto_natSqrt_atTop.const_mul_atTop zero_lt_two) b
    exact ⟨max N₁ N₂, fun n hn ↦ le_min (hN₁ n (le_of_max_le_left hn))
      (hN₂ n (le_of_max_le_right hn))⟩

theorem tendsto_sparseScale_div_nat :
    Tendsto (fun n : ℕ ↦ sparseScale n / (n : ℝ)) atTop (𝓝 0) := by
  have hsqrt_div : Tendsto (fun n : ℕ ↦ 2 / (Nat.sqrt n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natSqrt_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_div
    (eventually_atTop.mpr ⟨1, fun n hn ↦ div_nonneg
      ((isSparsityScale_sparseScale.pos hn).le) (Nat.cast_nonneg n)⟩)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < Nat.sqrt n := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr hn)
  have hm_sq : (Nat.sqrt n : ℝ) ^ 2 ≤ n := by rw [sq]; exact_mod_cast Nat.sqrt_le n
  calc sparseScale n / (n : ℝ)
      ≤ (2 * (Nat.sqrt n : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right (min_le_right _ _) hn_pos.le
    _ ≤ (2 * (Nat.sqrt n : ℝ)) / ((Nat.sqrt n : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hm_pos) hm_sq
    _ = 2 / (Nat.sqrt n : ℝ) := by field_simp [hm_pos.ne']

theorem log_le_sparseScale {n : ℕ} (hn : 0 < n) :
    Real.log (n : ℝ) ≤ sparseScale n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm1 : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn
  have h1 : Real.log (n : ℝ) ≤ n := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hlt : n < (Nat.sqrt n + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt n
  have hle_nat : n ≤ (2 * Nat.sqrt n) ^ 2 := by
    have hsub : Nat.sqrt n + 1 ≤ 2 * Nat.sqrt n := by omega
    exact hlt.le.trans (Nat.pow_le_pow_left hsub 2)
  have hexp_le : (n : ℝ) ≤ Real.exp (2 * (Nat.sqrt n : ℝ)) := by
    have hr : (n : ℝ) ≤ (2 * (Nat.sqrt n : ℝ)) ^ 2 := by exact_mod_cast hle_nat
    have he := two_mul_le_exp_nat (Nat.sqrt n) hm1
    calc (n : ℝ)
        ≤ (2 * (Nat.sqrt n : ℝ)) ^ 2 := hr
      _ ≤ (Real.exp (Nat.sqrt n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) he 2
      _ = Real.exp (2 * (Nat.sqrt n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : Real.log (n : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) :=
    (Real.log_le_log hn_pos hexp_le).trans_eq (Real.log_exp _)
  exact le_min h1 h2

private lemma five_le_two_mul_sqrt_lt {n : ℕ} (hn : 5 ≤ n) : 2 * Nat.sqrt n < n := by
  have hm : 2 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  rcases eq_or_lt_of_le hm with h2 | h3
  · rw [← h2]; omega
  · have hsq := Nat.sqrt_le n
    nlinarith

private lemma sparseBandKernel_nonneg (n k : ℕ) : 0 ≤ sparseBandKernel n k := by
  dsimp only [sparseBandKernel]
  split_ifs <;> positivity

private lemma sparseBandKernel_supp (n k : ℕ) (hk : k = 0 ∨ sparseScale n < (k : ℝ)) :
    sparseBandKernel n k = 0 := by
  dsimp only [sparseBandKernel]
  split_ifs with h
  · rcases hk with rfl | hgt
    · exact False.elim (by omega)
    · have hk_le : (k : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
        exact_mod_cast (by omega : k ≤ 2 * Nat.sqrt n)
      have hsqrt_le : sparseScale n ≤ (n : ℝ) := min_le_left _ _
      by_cases hmin : (n : ℝ) ≤ 2 * (Nat.sqrt n : ℝ)
      · have hkn : sparseScale n = n := min_eq_left hmin
        rw [hkn] at hgt
        have : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
        have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.2.trans this
        linarith
      · have hkn : sparseScale n = 2 * (Nat.sqrt n : ℝ) := min_eq_right (not_le.mp hmin).le
        rw [hkn] at hgt
        linarith
  · rfl

private lemma sparseBandKernel_le {n : ℕ} (hn : 0 < n) (k : ℕ) :
    sparseBandKernel n k ≤ (sparseScale n)⁻¹ := by
  dsimp only [sparseBandKernel]
  split_ifs with h
  · have hm : 0 < (Nat.sqrt n : ℝ) := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr hn)
    have hK_pos : 0 < sparseScale n := isSparsityScale_sparseScale.pos hn
    have hK_le : sparseScale n ≤ 2 * (Nat.sqrt n : ℝ) := min_le_right _ _
    rw [one_div]
    exact inv_anti₀ hK_pos hK_le
  · exact inv_nonneg.mpr (isSparsityScale_sparseScale.pos hn).le

private lemma sparseBandKernel_sum_ge5 {n : ℕ} (hn : 5 ≤ n) :
    ∑ k : Fin n, sparseBandKernel n k.1 = 1 / 2 := by
  have hm_lt : Nat.sqrt n < n := lt_of_le_of_lt (by omega) (five_le_two_mul_sqrt_lt hn)
  have hm_pos : (0 : ℝ) < Nat.sqrt n := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr (by omega))
  let s : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ 1 ≤ k.1 ∧ k.1 ≤ Nat.sqrt n
  have hsum_eq : ∑ k : Fin n, sparseBandKernel n k.1 = ∑ k ∈ s, (1 / (2 * (Nat.sqrt n : ℝ))) := by
    rw [← Finset.sum_subset (Finset.subset_univ s)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [s, Finset.mem_filter] at hk
      simp [sparseBandKernel, hk.2]
    · intro k _ hk
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp [sparseBandKernel, hk]
  have hbij : s.image Fin.val = Finset.Icc 1 (Nat.sqrt n) := by
    ext k
    simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    refine ⟨?_, fun hk ↦ ⟨⟨k, by omega⟩, hk, rfl⟩⟩
    rintro ⟨a, ha, rfl⟩; exact ha
  have hcard : s.card = Nat.sqrt n := by
    rw [← Finset.card_image_of_injective s Fin.val_injective, hbij, Nat.card_Icc]
    omega
  rw [hsum_eq, Finset.sum_const, hcard, nsmul_eq_mul]
  field_simp [hm_pos.ne']

private lemma sub_one_le_two_mul_sqrt_of_lt_five {n : ℕ} (hn : 0 < n) (hn5 : n < 5) :
    n - 1 ≤ 2 * Nat.sqrt n := by
  by_cases hn4 : n < 4
  · have h1 : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn
    omega
  · have h2 : 2 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    omega

private lemma sparseBandMatrix_row_card_and_sum {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ((Finset.univ.filter fun j : Fin n ↦ 0 < sparseBandMatrix n i j).card : ℝ) ≤ sparseScale n ∧
      ∑ j : Fin n, sparseBandMatrix n i j ≤ 1 := by
  rcases Nat.lt_or_ge n 5 with hn5 | hn5
  · have hcard : ((Finset.univ.filter fun j : Fin n ↦ 0 < sparseBandMatrix n i j).card : ℝ) ≤
        sparseScale n := by
      have hne_sub : Finset.univ.filter (fun j : Fin n ↦ 0 < sparseBandMatrix n i j) ⊆
          Finset.univ.filter (fun j : Fin n ↦ j ≠ i) := fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hj ⊢
        rintro rfl
        simp [sparseBandMatrix, sparseBandKernel] at hj
      have hcard_le : (Finset.univ.filter (fun j : Fin n ↦ 0 < sparseBandMatrix n i j)).card ≤
          n - 1 := by
        refine (Finset.card_le_card hne_sub).trans ?_
        have hcomp : Finset.univ.filter (fun j : Fin n ↦ j ≠ i) = Finset.univ.erase i := by
          ext j; simp [Finset.mem_erase, ne_comm]
        rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hle_K : (n - 1 : ℕ) ≤ 2 * Nat.sqrt n := sub_one_le_two_mul_sqrt_of_lt_five hn hn5
      have hle_n : (n - 1 : ℕ) ≤ n := by omega
      exact le_min (by exact_mod_cast hcard_le.trans hle_n) (by exact_mod_cast hcard_le.trans hle_K)
    have hsum : ∑ j : Fin n, sparseBandMatrix n i j ≤ 1 := by
      have hm_pos : (0 : ℝ) < Nat.sqrt n := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr hn)
      have hterm : ∀ j : Fin n, sparseBandMatrix n i j ≤
          if j = i then 0 else 1 / (2 * (Nat.sqrt n : ℝ)) := fun j ↦ by
        dsimp only [sparseBandMatrix, Matrix.of_apply, sparseBandKernel]
        split_ifs with h1 h2
        · subst h2; simp at h1
        · exact le_rfl
        · exact le_rfl
        · positivity
      have hle : ∑ j : Fin n, sparseBandMatrix n i j ≤
          ((n - 1 : ℕ) : ℝ) * (1 / (2 * (Nat.sqrt n : ℝ))) := by
        have heq : ∀ j : Fin n, (if j = i then (0 : ℝ) else 1 / (2 * (Nat.sqrt n : ℝ))) =
            1 / (2 * (Nat.sqrt n : ℝ)) -
              (if j = i then 1 / (2 * (Nat.sqrt n : ℝ)) else 0) := fun j ↦ by
          split_ifs <;> ring
        calc ∑ j : Fin n, sparseBandMatrix n i j
            ≤ ∑ j : Fin n, (if j = i then (0 : ℝ) else 1 / (2 * (Nat.sqrt n : ℝ))) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = ((n - 1 : ℕ) : ℝ) * (1 / (2 * (Nat.sqrt n : ℝ))) := by
              simp_rw [heq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq']
              simp only [Finset.mem_univ, ↓reduceIte]
              rw [Nat.cast_sub hn, Nat.cast_one]
              ring
      have hnum : (n - 1 : ℕ) ≤ 2 * Nat.sqrt n := sub_one_le_two_mul_sqrt_of_lt_five hn hn5
      calc ∑ j : Fin n, sparseBandMatrix n i j
          ≤ ((n - 1 : ℕ) : ℝ) * (1 / (2 * (Nat.sqrt n : ℝ))) := hle
        _ ≤ (2 * (Nat.sqrt n : ℝ)) * (1 / (2 * (Nat.sqrt n : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
        _ = 1 := by field_simp [hm_pos.ne']
    exact ⟨hcard, hsum⟩
  · have h2m_lt : 2 * Nat.sqrt n < n := five_le_two_mul_sqrt_lt hn5
    have hK_eq : sparseScale n = 2 * (Nat.sqrt n : ℝ) :=
      min_eq_right (by exact_mod_cast h2m_lt.le)
    let m := Nat.sqrt n
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr hn)
    let sR : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ i < j ∧ j.1 - i.1 ≤ m
    let sL : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j < i ∧ i.1 - j.1 ≤ m
    have hsub : Finset.univ.filter (fun j : Fin n ↦ 0 < sparseBandMatrix n i j) ⊆ sR ∪ sL := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨_, hj⟩
      dsimp only [sparseBandMatrix, Matrix.of_apply, sparseBandKernel] at hj
      split_ifs at hj with h
      · rcases lt_trichotomy i j with hlt | rfl | hgt
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩)
          have : Int.natAbs ((i : ℤ) - j) = j.1 - i.1 := by omega
          omega
        · simp at h
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, ?_⟩)
          have : Int.natAbs ((i : ℤ) - j) = i.1 - j.1 := by omega
          omega
      · linarith
    have hsR_card : sR.card ≤ m := by
      have hinj : Set.InjOn (fun j : Fin n ↦ j.1 - i.1) ↑sR := fun j₁ hj₁ j₂ hj₂ heq ↦ by
        dsimp only at heq
        have h1 : i.1 < j₁.1 := Fin.lt_def.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).2.1
        have h2 : i.1 < j₂.1 := Fin.lt_def.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).2.1
        exact Fin.ext (by omega)
      have himg : sR.image (fun j : Fin n ↦ j.1 - i.1) ⊆ Finset.Icc 1 m := fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        have h := (Finset.mem_filter.mp hj).2
        exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card himg).trans_eq (by rw [Nat.card_Icc]; omega)
    have hsL_card : sL.card ≤ m := by
      have hinj : Set.InjOn (fun j : Fin n ↦ i.1 - j.1) ↑sL := fun j₁ hj₁ j₂ hj₂ heq ↦ by
        dsimp only at heq
        have h1 : j₁.1 < i.1 := Fin.lt_def.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).2.1
        have h2 : j₂.1 < i.1 := Fin.lt_def.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).2.1
        exact Fin.ext (by omega)
      have himg : sL.image (fun j : Fin n ↦ i.1 - j.1) ⊆ Finset.Icc 1 m := fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        have h := (Finset.mem_filter.mp hj).2
        exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card himg).trans_eq (by rw [Nat.card_Icc]; omega)
    have hcard_le : (Finset.univ.filter (fun j : Fin n ↦ 0 < sparseBandMatrix n i j)).card ≤
        2 * m :=
      ((Finset.card_le_card hsub).trans (Finset.card_union_le sR sL)).trans (by omega)
    have hcard_real : ((Finset.univ.filter (fun j : Fin n ↦ 0 < sparseBandMatrix n i j)).card : ℝ) ≤
        sparseScale n := by
      rw [hK_eq]; exact_mod_cast hcard_le
    have hsum_le : ∑ j : Fin n, sparseBandMatrix n i j ≤ 1 := by
      have hterm : ∀ j : Fin n, sparseBandMatrix n i j ≤
          if j ∈ sR ∪ sL then 1 / (2 * (m : ℝ)) else 0 := fun j ↦ by
        by_cases hm' : j ∈ sR ∪ sL
        · simp only [hm', ↓reduceIte]
          dsimp only [sparseBandMatrix, Matrix.of_apply, sparseBandKernel]
          split_ifs <;> first | exact le_rfl | positivity
        · simp only [hm', ↓reduceIte]
          by_cases hpos : 0 < sparseBandMatrix n i j
          · exact False.elim (hm' (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)))
          · exact not_lt.mp hpos
      calc ∑ j : Fin n, sparseBandMatrix n i j
          ≤ ∑ j : Fin n, (if j ∈ sR ∪ sL then 1 / (2 * (m : ℝ)) else 0) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = ((sR ∪ sL).card : ℝ) * (1 / (2 * (m : ℝ))) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 * m : ℕ) : ℝ) * (1 / (2 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast (Finset.card_union_le sR sL).trans (by omega)) (by positivity)
        _ = 1 := by push_cast; field_simp [hm_pos.ne']
    exact ⟨hcard_real, hsum_le⟩

theorem satisfiesAssCard_sparseBandMatrix :
    SatisfiesAssCard sparseBandMatrix sparseScale 1 1 := by
  refine satisfiesAssCard_iff.mpr ⟨?_, isSparsityScale_sparseScale, one_pos, one_pos, ?_, ?_⟩
  · refine isVarianceProfileSeq_iff.mpr fun n _ ↦ isVarianceProfile_iff.mpr ⟨?_, ?_, ?_⟩
    · ext i j
      simp only [Matrix.transpose_apply, sparseBandMatrix, Matrix.of_apply]
      rw [show Int.natAbs ((j : ℤ) - i) = Int.natAbs ((i : ℤ) - j) by
        rw [← Int.natAbs_neg]; ring_nf]
    · intro i j; exact sparseBandKernel_nonneg n _
    · intro i; simp [sparseBandMatrix, sparseBandKernel]
  · intro n hn i j
    rw [one_mul]
    exact sparseBandKernel_le hn _
  · intro n hn i
    rw [one_mul]
    exact (sparseBandMatrix_row_card_and_sum hn i).1

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  exact (Real.log_exp (1 / 2 : ℝ)).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hexp)

theorem satisfiesAssHT_sparseBandMatrix : SatisfiesAssHT (1 / 2) sparseBandMatrix := by
  refine satisfiesAssHT_iff.mpr ⟨by norm_num, ?_⟩
  have hK := satisfiesAssCard_sparseBandMatrix.satisfiesAssK
  have hcRow : cRow sparseBandMatrix ≤ 1 := by
    rw [cRow_def]
    refine ciSup_le fun ⟨n, hn⟩ ↦ ?_
    rw [rowSumNorm_le_iff _ zero_le_one]
    intro i
    have hnn := (hK.isVarianceProfile hn).nonneg i
    calc ∑ j : Fin n, |sparseBandMatrix n i j|
        = ∑ j : Fin n, sparseBandMatrix n i j := by
          exact Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hnn j)
      _ ≤ 1 := (sparseBandMatrix_row_card_and_sum hn i).2
  change (1 / 2 : ℝ) * cRow sparseBandMatrix < Real.log 2
  linarith [half_lt_log_two]

private lemma sparseCircMatrix_eq_circ_ge5 {n : ℕ} (hn : 5 ≤ n) (i j : Fin n) :
    sparseCircMatrix n i j =
      sparseBandKernel n (j - i).1 + sparseBandKernel n (i - j).1 := by
  have : NeZero n := ⟨by omega⟩
  have hnot2 : ¬ n < 2 := by omega
  have hnot5 : ¬ n < 5 := by omega
  simp only [sparseCircMatrix, hnot2, hnot5, ↓reduceIte, Matrix.add_apply, sparseBandMatrix,
    Matrix.of_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hne : i ≠ j := hlt.ne
    have hnat : Int.natAbs ((i : ℤ) - j) = j.1 - i.1 := by omega
    have hji : (j - i).1 = j.1 - i.1 := Fin.coe_sub_iff_le.mpr hlt.le
    have hij : (i - j).1 = n - (j.1 - i.1) := by rw [Fin.coe_sub_iff_lt.mpr hlt]; omega
    simp only [hne, ↓reduceIte, hnat, hji, hij]
  · simp [sparseBandKernel]
  · have hne : i ≠ j := hgt.ne'
    have hnat : Int.natAbs ((i : ℤ) - j) = i.1 - j.1 := by omega
    have hij : (i - j).1 = i.1 - j.1 := Fin.coe_sub_iff_le.mpr hgt.le
    have hji : (j - i).1 = n - (i.1 - j.1) := by rw [Fin.coe_sub_iff_lt.mpr hgt]; omega
    simp only [hne, ↓reduceIte, hnat, hij, hji]
    ring

theorem sparseCircMatrix_mem_doublyStochastic {n : ℕ} (hn : 2 ≤ n) :
    sparseCircMatrix n ∈ doublyStochastic ℝ (Fin n) := by
  have hnot2 : ¬ n < 2 := by omega
  rw [mem_doublyStochastic_iff_sum]
  rcases Nat.lt_or_ge n 5 with hn5 | hn5
  · have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hnn : ∀ i j : Fin n, 0 ≤ sparseCircMatrix n i j := fun i j ↦ by
      simp only [sparseCircMatrix, hnot2, hn5, ↓reduceIte, Matrix.of_apply]
      split_ifs <;> positivity
    have hrow : ∀ i : Fin n, ∑ j : Fin n, sparseCircMatrix n i j = 1 := fun i ↦ by
      simp only [sparseCircMatrix, hnot2, hn5, ↓reduceIte, Matrix.of_apply]
      have hsub : ∑ j : Fin n, (if i = j then (0 : ℝ) else ((n : ℝ) - 1)⁻¹) =
          (∑ _j : Fin n, ((n : ℝ) - 1)⁻¹) -
            ∑ j : Fin n, (if i = j then ((n : ℝ) - 1)⁻¹ else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      rw [hsub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      field_simp [hn1.ne']
    have hsym : (sparseCircMatrix n).IsSymm := by
      ext i j; simp only [Matrix.transpose_apply, sparseCircMatrix, hnot2, hn5, ↓reduceIte,
        Matrix.of_apply, eq_comm]
    exact ⟨hnn, hrow, fun j ↦ by simpa only [hsym.apply j] using hrow j⟩
  · have : NeZero n := ⟨by omega⟩
    have hnn : ∀ i j : Fin n, 0 ≤ sparseCircMatrix n i j := fun i j ↦ by
      rw [sparseCircMatrix_eq_circ_ge5 hn5 i j]
      exact add_nonneg (sparseBandKernel_nonneg n _) (sparseBandKernel_nonneg n _)
    have hrow : ∀ i : Fin n, ∑ j : Fin n, sparseCircMatrix n i j = 1 := fun i ↦ by
      simp_rw [sparseCircMatrix_eq_circ_ge5 hn5 i]
      have h1 : (∑ j : Fin n, sparseBandKernel n (j - i).1) =
          ∑ k : Fin n, sparseBandKernel n k.1 :=
        Equiv.sum_comp (Equiv.subRight i) (fun k : Fin n ↦ sparseBandKernel n k.1)
      have h2 : (∑ j : Fin n, sparseBandKernel n (i - j).1) =
          ∑ k : Fin n, sparseBandKernel n k.1 :=
        Equiv.sum_comp (Equiv.subLeft i) (fun k : Fin n ↦ sparseBandKernel n k.1)
      rw [Finset.sum_add_distrib, h1, h2, sparseBandKernel_sum_ge5 hn5]
      norm_num
    have hsym : (sparseCircMatrix n).IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply, sparseCircMatrix_eq_circ_ge5 hn5]
      ring
    exact ⟨hnn, hrow, fun j ↦ by simpa only [hsym.apply j] using hrow j⟩

theorem satisfiesAssCard_sparseCircMatrix :
    SatisfiesAssCard sparseCircMatrix sparseScale 2 1 := by
  refine satisfiesAssCard_iff.mpr ⟨?_, isSparsityScale_sparseScale, by norm_num, one_pos, ?_, ?_⟩
  · refine isVarianceProfileSeq_iff.mpr fun n hn ↦ isVarianceProfile_iff.mpr ⟨?_, ?_, ?_⟩
    · rcases Nat.lt_or_ge n 2 with hn2 | hn2
      · ext i j; simp [sparseCircMatrix, hn2]
      · rcases Nat.lt_or_ge n 5 with hn5 | hn5
        · ext i j
          have hnot2 : ¬ n < 2 := by omega
          simp [sparseCircMatrix, hnot2, hn5, eq_comm]
        · ext i j
          simp only [Matrix.transpose_apply, sparseCircMatrix_eq_circ_ge5 hn5]
          ring
    · rcases Nat.lt_or_ge n 2 with hn2 | hn2
      · intro i j; simp [sparseCircMatrix, hn2]
      · exact fun _ _ ↦ nonneg_of_mem_doublyStochastic (sparseCircMatrix_mem_doublyStochastic hn2)
    · intro i
      rcases Nat.lt_or_ge n 2 with hn2 | hn2
      · simp [sparseCircMatrix, hn2]
      · rcases Nat.lt_or_ge n 5 with hn5 | hn5
        · have hnot2 : ¬ n < 2 := by omega
          simp [sparseCircMatrix, hnot2, hn5]
        · have hii : (i - i).1 = 0 := by rw [Fin.coe_sub_iff_le.mpr le_rfl, Nat.sub_self]
          simp [sparseCircMatrix_eq_circ_ge5 hn5, hii, sparseBandKernel]
  · intro n hn i j
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · simp only [sparseCircMatrix, hn2, ↓reduceIte, Matrix.zero_apply]
      have : 0 ≤ sparseScale n := (isSparsityScale_sparseScale.pos hn).le
      positivity
    · rcases Nat.lt_or_ge n 5 with hn5 | hn5
      · have hnot2 : ¬ n < 2 := by omega
        simp only [sparseCircMatrix, hnot2, hn5, ↓reduceIte, Matrix.of_apply]
        split_ifs
        · have : 0 ≤ sparseScale n := (isSparsityScale_sparseScale.pos hn).le
          positivity
        · have hK_pos : 0 < sparseScale n := isSparsityScale_sparseScale.pos hn
          have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
            linarith
          have hK_le : sparseScale n ≤ 2 * ((n : ℝ) - 1) := by
            have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
            exact (min_le_left _ _).trans (by linarith)
          rw [← div_eq_mul_inv, le_div_iff₀ hK_pos, inv_mul_le_iff₀ hn1]
          linarith
      · rw [sparseCircMatrix_eq_circ_ge5 hn5 i j]
        linarith [sparseBandKernel_le hn (j - i).1, sparseBandKernel_le hn (i - j).1]
  · intro n hn i
    rw [one_mul]
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · have hn1 : n = 1 := by omega
      subst hn1
      have hK_nn : 0 ≤ sparseScale 1 := (isSparsityScale_sparseScale.pos zero_lt_one).le
      simpa [sparseCircMatrix] using hK_nn
    · rcases Nat.lt_or_ge n 5 with hn5 | hn5
      · have hnot2 : ¬ n < 2 := by omega
        have hsub : Finset.univ.filter (fun j : Fin n ↦ 0 < sparseCircMatrix n i j) ⊆
            Finset.univ.erase i := fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, sparseCircMatrix, hnot2, hn5,
            ↓reduceIte, Matrix.of_apply] at hj
          split_ifs at hj with heq
          · linarith
          · exact Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ j⟩
        have hcard : (Finset.univ.filter (fun j : Fin n ↦ 0 < sparseCircMatrix n i j)).card ≤
            n - 1 :=
          (Finset.card_le_card hsub).trans_eq (by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin])
        have hle_K : (n - 1 : ℕ) ≤ 2 * Nat.sqrt n := sub_one_le_two_mul_sqrt_of_lt_five hn hn5
        have hle_n : (n - 1 : ℕ) ≤ n := by omega
        exact le_min (by exact_mod_cast hcard.trans hle_n) (by exact_mod_cast hcard.trans hle_K)
      · have : NeZero n := ⟨by omega⟩
        have h2m_lt : 2 * Nat.sqrt n < n := five_le_two_mul_sqrt_lt hn5
        have hK_eq : sparseScale n = 2 * (Nat.sqrt n : ℝ) :=
          min_eq_right (by exact_mod_cast h2m_lt.le)
        let m := Nat.sqrt n
        let s₁ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ 1 ≤ (j - i).1 ∧ (j - i).1 ≤ m
        let s₂ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ 1 ≤ (i - j).1 ∧ (i - j).1 ≤ m
        have hsub : Finset.univ.filter (fun j : Fin n ↦ 0 < sparseCircMatrix n i j) ⊆ s₁ ∪ s₂ := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            sparseCircMatrix_eq_circ_ge5 hn5] at hj
          by_cases h1 : 0 < sparseBandKernel n (j - i).1
          · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩)
            dsimp only [sparseBandKernel] at h1
            split_ifs at h1 with hk
            · exact hk
            · linarith
          · have h2 : 0 < sparseBandKernel n (i - j).1 := by linarith [not_lt.mp h1]
            refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩)
            dsimp only [sparseBandKernel] at h2
            split_ifs at h2 with hk
            · exact hk
            · linarith
        have hs₁_card : s₁.card ≤ m := by
          have hinj : Set.InjOn (fun j : Fin n ↦ (j - i).1) ↑s₁ := fun j₁ _ j₂ _ heq ↦
            (Equiv.subRight i).injective (Fin.ext heq)
          have himg : s₁.image (fun j : Fin n ↦ (j - i).1) ⊆ Finset.Icc 1 m := fun k hk ↦ by
            rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
            exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2
          rw [← Finset.card_image_of_injOn hinj]
          exact (Finset.card_le_card himg).trans_eq (by rw [Nat.card_Icc]; omega)
        have hs₂_card : s₂.card ≤ m := by
          have hinj : Set.InjOn (fun j : Fin n ↦ (i - j).1) ↑s₂ := fun j₁ _ j₂ _ heq ↦
            (Equiv.subLeft i).injective (Fin.ext heq)
          have himg : s₂.image (fun j : Fin n ↦ (i - j).1) ⊆ Finset.Icc 1 m := fun k hk ↦ by
            rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
            exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2
          rw [← Finset.card_image_of_injOn hinj]
          exact (Finset.card_le_card himg).trans_eq (by rw [Nat.card_Icc]; omega)
        have hcard_le : (Finset.univ.filter (fun j : Fin n ↦ 0 < sparseCircMatrix n i j)).card ≤
            2 * m :=
          ((Finset.card_le_card hsub).trans (Finset.card_union_le s₁ s₂)).trans (by omega)
        rw [hK_eq]
        exact_mod_cast hcard_le

theorem satisfiesAssHT_sparseCircMatrix : SatisfiesAssHT (1 / 2) sparseCircMatrix := by
  refine satisfiesAssHT_iff.mpr ⟨by norm_num, ?_⟩
  have hK := satisfiesAssCard_sparseCircMatrix.satisfiesAssK
  have hcRow := cRow_eq_one_of_doublyStochastic hK.isVarianceProfileSeq
    (fun _ hn ↦ sparseCircMatrix_mem_doublyStochastic hn)
  rw [hcRow, mul_one]
  exact half_lt_log_two

/-- Joint non-vacuity witness on the sparse doubly-stochastic circulant profile
`sparseCircMatrix` ($K_n = \min(n, 2\lfloor\sqrt{n}\rfloor) \ll n$, $t = 1/2$, $h = 1/2$),
simultaneously satisfying Assumptions 1, 2, 3, $K_n \ge \log n$, doubly-stochastic rows, and
the conclusions of **Theorem 2**, **Corollary 3**, and **Theorem 5**. -/
theorem jointWitness_sparseCirculant :
    let t : ℝ := 1 / 2
    let h : ℝ := 1 / 2
    let P : ∀ n : ℕ, Measure (UpperTriIdx n → ℝ) := stdUpperGaussianMeasure
    let W : ∀ n : ℕ, (UpperTriIdx n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
      fun n ↦ canonicalSKMatrix t (sparseCircMatrix n)
    SatisfiesAssCard sparseCircMatrix sparseScale 2 1 ∧
      SatisfiesAssHT t sparseCircMatrix ∧
      (∀ n : ℕ, 0 < n → Real.log (n : ℝ) ≤ sparseScale n) ∧
      (∀ n : ℕ, 2 ≤ n → sparseCircMatrix n ∈ doublyStochastic ℝ (Fin n)) ∧
      IsSKMatrixSeq t sparseCircMatrix P W ∧
      Tendsto (fun n ↦ skFreeEnergy (P n) (W n) h) atTop
        (𝓝 (bistoFreeEnergy t h (scalarOverlapSol t h))) ∧
      Tendsto (fun k : ℕ ↦ atTop.limsup (fun n : ℕ ↦
        ∫ g, normN (skMagnetization (W n g) h -
          skTanh h ∘ ampXIter t h (sparseCircMatrix n) (W n g) k) ^ 2 ∂(P n)))
        atTop (𝓝 0) := by
  intro t h P W
  have hC := satisfiesAssCard_sparseCircMatrix
  have ht := satisfiesAssHT_sparseCircMatrix
  have hlog : ∀ n : ℕ, 0 < n → Real.log (n : ℝ) ≤ sparseScale n :=
    fun _ hn ↦ log_le_sparseScale hn
  have hds : ∀ n : ℕ, 2 ≤ n → sparseCircMatrix n ∈ doublyStochastic ℝ (Fin n) :=
    fun _ hn ↦ sparseCircMatrix_mem_doublyStochastic hn
  have hW : IsSKMatrixSeq t sparseCircMatrix P W :=
    (isSKMatrixSeq_def t sparseCircMatrix P W).mpr fun n hn ↦
      isSKMatrix_canonicalSKMatrix ht.pos.le (hC.isVarianceProfile hn)
  have hlog2 : t < Real.log 2 := by
    have h1 := ht.mul_cRow_lt
    rwa [cRow_eq_one_of_doublyStochastic hC.isVarianceProfileSeq hds, mul_one] at h1
  exact ⟨hC, ht, hlog, hds, hW,
    corollary_bisto hC.satisfiesAssK ht.pos hlog2 hds h hW,
    theorem_amp hC ht hlog h hW⟩

/-- Joint non-vacuity witness on the sparse banded Toeplitz profile `sparseBandMatrix`
($K_n = \min(n, 2\lfloor\sqrt{n}\rfloor) \ll n$, $t = 1/2$, $h = 1/2$), simultaneously
satisfying Assumptions 1, 2, 3, $K_n \ge \log n$, the banded Toeplitz kernel hypotheses,
and the conclusions of **Theorem 2**, **Corollary 4**, and **Theorem 5**. -/
theorem jointWitness_sparseBandedToeplitz :
    let t : ℝ := 1 / 2
    let h : ℝ := 1 / 2
    let P : ∀ n : ℕ, Measure (UpperTriIdx n → ℝ) := stdUpperGaussianMeasure
    let W : ∀ n : ℕ, (UpperTriIdx n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
      fun n ↦ canonicalSKMatrix t (sparseBandMatrix n)
    SatisfiesAssCard sparseBandMatrix sparseScale 1 1 ∧
      SatisfiesAssHT t sparseBandMatrix ∧
      (∀ n : ℕ, 0 < n → Real.log (n : ℝ) ≤ sparseScale n) ∧
      Tendsto (fun n : ℕ ↦ sparseScale n / (n : ℝ)) atTop (𝓝 0) ∧
      IsSKMatrixSeq t sparseBandMatrix P W ∧
      Tendsto (fun n ↦ skFreeEnergy (P n) (W n) h) atTop
        (𝓝 (bistoFreeEnergy t h (scalarOverlapSol t h))) ∧
      Tendsto (fun k : ℕ ↦ atTop.limsup (fun n : ℕ ↦
        ∫ g, normN (skMagnetization (W n g) h -
          skTanh h ∘ ampXIter t h (sparseBandMatrix n) (W n g) k) ^ 2 ∂(P n)))
        atTop (𝓝 0) := by
  intro t h P W
  have hC := satisfiesAssCard_sparseBandMatrix
  have ht := satisfiesAssHT_sparseBandMatrix
  have hlog : ∀ n : ℕ, 0 < n → Real.log (n : ℝ) ≤ sparseScale n :=
    fun _ hn ↦ log_le_sparseScale hn
  have hW : IsSKMatrixSeq t sparseBandMatrix P W :=
    (isSKMatrixSeq_def t sparseBandMatrix P W).mpr fun n hn ↦
      isSKMatrix_canonicalSKMatrix ht.pos.le (hC.isVarianceProfile hn)
  have hcor := corollary_band isSparsityScale_sparseScale tendsto_sparseScale_div_nat
    one_pos (by norm_num : (0 : ℝ) < t) half_lt_log_two
    sparseBandKernel_nonneg (fun _ hn k _ ↦ by rw [one_mul]; exact sparseBandKernel_le hn k)
    (eventually_atTop.mpr ⟨5, fun _ hn ↦ sparseBandKernel_sum_ge5 hn⟩)
    (fun _ _ k hk ↦ sparseBandKernel_supp _ k hk) h hW
  exact ⟨hC, ht, hlog, tendsto_sparseScale_div_nat, hW, hcor, theorem_amp hC ht hlog h hW⟩

end Papers.arxiv_2604_25535
