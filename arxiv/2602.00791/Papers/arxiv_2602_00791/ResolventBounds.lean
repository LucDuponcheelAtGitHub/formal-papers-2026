module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahryar Zehtabi, Dong-Jun Han, Seyyedali
   Hosseinalipour, Christopher Brinton, "Sporadic Gradient Tracking over Directed Graphs: A
   Theoretical Perspective on Decentralized Federated Learning", arXiv:2602.00791 (v1),
   https://arxiv.org/abs/2602.00791. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00791.SpectralBounds

/-!
# Neumann Partial-Sum and `2 × 2` Resolvent Bounds for `Spod-GT`

Neumann partial-sum domination bounds for left-ordered matrix transition products, explicit `2 × 2`
resolvent entry upper bounds for `(I - Ψ'^(0))⁻¹`, and scalar domination bounds for `c_{B0}` and
`avgMixed0`/`avgMixed1` in `arXiv:2602.00791v1`.

## Main declarations

* `sum_pow_le_inv_one_sub`, `sum_Icc_vecMul_matProdLeft_le`, `sum_range_vecMul_matProdLeft_le`:
  entrywise and vector-weighted Neumann partial-sum bounds under `perronRoot A < 1`.
* `finTwo_resolvent_bounds`: explicit entrywise upper bounds on `(1 - psiMatSharp S R_A R_B 0)⁻¹`
  when `maxEta S 0 < lrBoundSharp S R_A R_B / √2`.
* `rhoTildeB_mul_cB0_le`, `avgMixed0_le`, `avgMixed1_le`: scalar domination inequalities used in
  `LossDescentConstraints` and `Convergence`.

## Source correspondence

Corresponds to `appendix.tex` (`Appendix G.2` and `Appendix H`,
Neumann-series resolvent bounds `(I - Ψ)⁻¹` in `Proposition 4.9` and `Theorem 4.10`).

## Formalization Notes

* Replaces the scalar bound `∑ Ψ^t ≤ (1 - ρ_Ψ)⁻¹` with exact entrywise bounds on `(I - Ψ'^(0))⁻¹`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section NeumannPartialSums

private lemma matrix_pow_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) : ∀ k i j, 0 ≤ (A ^ k) i j
  | 0, i, j => by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (matrix_pow_nonneg hA k i l) (hA l j)

/-- Partial sums of a nonnegative matrix with `perronRoot A < 1` are bounded entrywise by
`(I - A)⁻¹`. -/
lemma sum_pow_le_inv_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hρ : Matrix.perronRoot A < 1)
    (N : ℕ) (a b : ι) :
    (∑ j ∈ Finset.range N, A ^ j) a b ≤ ((1 : Matrix ι ι ℝ) - A)⁻¹ a b := by
  have hsum : HasSum (fun j : ℕ ↦ (A ^ j) a b) (((1 : Matrix ι ι ℝ) - A)⁻¹ a b) :=
    Pi.hasSum.mp (Pi.hasSum.mp (Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ) a) b
  have hfin : ∑ j ∈ Finset.range N, (A ^ j) a b ≤ ((1 : Matrix ι ι ℝ) - A)⁻¹ a b :=
    hsum.summable.sum_le_tsum (Finset.range N) (fun j _ ↦ matrix_pow_nonneg hA j a b) |>.trans_eq
      hsum.tsum_eq
  simpa only [Matrix.sum_apply] using hfin

private lemma vecMul_finsetSum {ι α : Type*} [Fintype ι]
    (u : ι → ℝ) (S : Finset α) (M : α → Matrix ι ι ℝ) :
    ∑ s ∈ S, u ᵥ* M s = u ᵥ* ∑ s ∈ S, M s := by
  ext j
  simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Constant-transition Neumann sum over `Icc (r + 1) k` is bounded entrywise by `u ᵥ* (I - A)⁻¹`.
-/
lemma sum_Icc_vecMul_matProdLeft_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : Matrix.perronRoot A < 1) (r k : ℕ) (j : ι) :
    (∑ s ∈ Finset.Icc (r + 1) k, u ᵥ* matProdLeft (fun _ ↦ A) (r + 1) s) j ≤
      (u ᵥ* ((1 : Matrix ι ι ℝ) - A)⁻¹) j := by
  have hsum : ∑ s ∈ Finset.Icc (r + 1) k, matProdLeft (fun _ ↦ A) (r + 1) s =
      ∑ t ∈ Finset.range (k - r), A ^ t := by
    refine Finset.sum_bij (fun s _ ↦ s - (r + 1)) ?_ ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
    · intro s₁ hs₁ s₂ hs₂ h; rw [Finset.mem_Icc] at hs₁ hs₂; omega
    · intro t ht; rw [Finset.mem_range] at ht
      exact ⟨r + 1 + t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro s _; rw [matProdLeft_const]
  rw [vecMul_finsetSum, hsum]
  simp only [Matrix.vecMul, dotProduct]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (sum_pow_le_inv_one_sub hA hρ (k - r) i j) (hu i)

/-- Constant-transition Neumann sum over `range N` is bounded entrywise by `u ᵥ* (I - A)⁻¹`. -/
lemma sum_range_vecMul_matProdLeft_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : Matrix.perronRoot A < 1) (N : ℕ) (j : ι) :
    (∑ s ∈ Finset.range N, u ᵥ* matProdLeft (fun _ ↦ A) 0 s) j ≤
      (u ᵥ* ((1 : Matrix ι ι ℝ) - A)⁻¹) j := by
  have hsum : ∑ s ∈ Finset.range N, matProdLeft (fun _ ↦ A) 0 s =
      ∑ t ∈ Finset.range N, A ^ t :=
    Finset.sum_congr rfl fun s _ ↦ by rw [matProdLeft_const, Nat.sub_zero]
  rw [vecMul_finsetSum, hsum]
  simp only [Matrix.vecMul, dotProduct]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (sum_pow_le_inv_one_sub hA hρ N i j) (hu i)

end NeumannPartialSums

section FinTwoResolvent

private lemma finTwo_inv_eq {C : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : C 0 0 * C 1 1 - C 0 1 * C 1 0 ≠ 0) :
    C⁻¹ = Matrix.of
      ![![C 1 1 / (C 0 0 * C 1 1 - C 0 1 * C 1 0),
          -C 0 1 / (C 0 0 * C 1 1 - C 0 1 * C 1 0)],
        ![-C 1 0 / (C 0 0 * C 1 1 - C 0 1 * C 1 0),
          C 0 0 / (C 0 0 * C 1 1 - C 0 1 * C 1 0)]] := by
  let d := C 0 0 * C 1 1 - C 0 1 * C 1 0
  have hd : d ≠ 0 := hdet
  let R : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![C 1 1 / d, -C 0 1 / d], ![-C 1 0 / d, C 0 0 / d]]
  have hright : C * R = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, R] <;>
      · field_simp [hd]; ring
  exact Matrix.inv_eq_right_inv hright

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)
  (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B)

private lemma psi12_lt_half_bound (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    {k : ℕ} (hη : maxEta S k < lrBoundSharp S R_A R_B / Real.sqrt 2) :
    let d21 := kappa7Sharp S R_B * (2 * kappa4Sharp S + (m : ℝ) * kappa5Sharp S * rho0A S) +
      cB0 S R_B * (m : ℝ) * kappa1 S
    psi12 S R_A k <
      (1 / 2) * (((1 - rhoTildeA S R_A) / 4) * ((1 - rhoTildeB S R_B) / (8 * d21))) := by
  have hk1 := kappa1_pos S; have hk3 := kappa3_pos S; have hk4s := kappa4Sharp_pos S
  have hk5s := kappa5Sharp_pos S; have hk7s := kappa7Sharp_pos S R_B hB
  have hrA := rhoTildeA_nonneg S R_A; have hrB := rhoTildeB_nonneg S R_B
  have hr0A := rho0A_nonneg S; have hcB := cB0_nonneg S R_B
  set d21 : ℝ := kappa7Sharp S R_B * (2 * kappa4Sharp S + (m : ℝ) * kappa5Sharp S * rho0A S) +
    cB0 S R_B * (m : ℝ) * kappa1 S
  have hd21_pos : 0 < d21 := by positivity
  have hlt1 : maxEta S k * Real.sqrt 2 <
      (1 / (2 * Real.sqrt (kappa3 S))) *
        ((1 / (2 * Real.sqrt 2)) *
          ((1 - rhoTildeA S R_A) / Real.sqrt (1 + rhoTildeA S R_A)) *
          Real.sqrt ((1 - rhoTildeB S R_B) / d21)) := by
    have h1 := (lt_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)).mp hη
    refine h1.trans_le ?_
    rw [lrBoundSharp_def]
    exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) (by positivity)
  have hsq : 2 * maxEta S k ^ 2 < (1 - rhoTildeA S R_A) ^ 2 * (1 - rhoTildeB S R_B) /
      (32 * (1 + rhoTildeA S R_A) * kappa3 S * d21) := by
    have h0 := pow_lt_pow_left₀ hlt1 (mul_nonneg (maxEta_nonneg S k) (Real.sqrt_nonneg 2))
      two_ne_zero
    simp only [mul_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hk3.le,
      Real.sq_sqrt (by linarith : 0 ≤ 1 + rhoTildeA S R_A),
      Real.sq_sqrt (div_nonneg (sub_pos.mpr hB).le hd21_pos.le)] at h0
    refine h0.trans_eq' ?_ |>.trans_eq ?_
    · ring
    · field_simp [hk3.ne', (by linarith : 1 + rhoTildeA S R_A ≠ 0), hd21_pos.ne']
      norm_num
  have hsq_half : maxEta S k ^ 2 < (1 / 2) * ((1 - rhoTildeA S R_A) ^ 2 * (1 - rhoTildeB S R_B) /
      (32 * (1 + rhoTildeA S R_A) * kappa3 S * d21)) := by linarith
  have hk6_le : kappa6 S R_A ≤ (1 + rhoTildeA S R_A) / (1 - rhoTildeA S R_A) := by
    rw [kappa6_def]
    exact div_le_div_of_nonneg_right (by rw [rhoTildeA_def]; linarith) (sub_pos.mpr hA).le
  have hpow_le : psi12 S R_A k ≤
      ((1 + rhoTildeA S R_A) / (1 - rhoTildeA S R_A)) * (kappa3 S * maxEta S k ^ 2) := by
    rw [psi12_def, mul_assoc]
    exact mul_le_mul_of_nonneg_right hk6_le (by positivity)
  have hcoeff : ((1 + rhoTildeA S R_A) / (1 - rhoTildeA S R_A)) *
      (kappa3 S * ((1 / 2) * ((1 - rhoTildeA S R_A) ^ 2 * (1 - rhoTildeB S R_B) /
        (32 * (1 + rhoTildeA S R_A) * kappa3 S * d21)))) =
      (1 / 2) * (((1 - rhoTildeA S R_A) / 4) * ((1 - rhoTildeB S R_B) / (8 * d21))) := by
    field_simp [(sub_pos.mpr hA).ne', hk3.ne', hd21_pos.ne']
    ring
  exact hpow_le.trans_lt ((mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsq_half hk3)
    (div_pos (by linarith) (sub_pos.mpr hA))).trans_eq hcoeff)

/-- Explicit entrywise upper bounds and nonnegativity for the resolvent
`R = (I - Ψ'^(0))⁻¹` whenever `η_i^(0) < lrBoundSharp / √2` for all `i`. -/
theorem finTwo_resolvent_bounds (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    (hη : ∀ i, S.η 0 i < lrBoundSharp S R_A R_B / Real.sqrt 2) :
    let d21 := kappa7Sharp S R_B * (2 * kappa4Sharp S + (m : ℝ) * kappa5Sharp S * rho0A S) +
      cB0 S R_B * (m : ℝ) * kappa1 S
    let R := ((1 : Matrix (Fin 2) (Fin 2) ℝ) - psiMatSharp S R_A R_B 0)⁻¹
    (∀ i j, 0 ≤ R i j) ∧
      R 0 0 ≤ 8 / (1 - rhoTildeA S R_A) ∧
      R 1 1 ≤ 16 / (1 - rhoTildeB S R_B) ∧
      R 1 0 ≤ 64 * d21 / ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B)) ∧
      R 0 1 ≤ (64 * kappa6 S R_A * kappa3 S /
        ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B))) * maxEta S 0 ^ 2 := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hk1 := kappa1_pos S; have hk3 := kappa3_pos S; have hk4s := kappa4Sharp_pos S
  have hk5s := kappa5Sharp_pos S; have hk6 := kappa6_pos S R_A hA
  have hk7s := kappa7Sharp_pos S R_B hB; have hr0A := rho0A_nonneg S; have hcB := cB0_nonneg S R_B
  set d21 : ℝ := kappa7Sharp S R_B * (2 * kappa4Sharp S + (m : ℝ) * kappa5Sharp S * rho0A S) +
    cB0 S R_B * (m : ℝ) * kappa1 S
  have hd21_pos : 0 < d21 := by positivity
  have hmax_half : maxEta S 0 < lrBoundSharp S R_A R_B / Real.sqrt 2 := by
    rw [maxEta_def, Matrix.maxVecEntry_def, Finset.sup'_lt_iff]
    exact fun i _ ↦ hη i
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hmax : maxEta S 0 < lrBoundSharp S R_A R_B :=
    hmax_half.trans_le (div_le_self (lrBoundSharp_pos S R_A R_B hA hB).le hsqrt1)
  have h12_half := psi12_lt_half_bound S R_A R_B hA hB hmax_half
  obtain ⟨_, h11, h21, h22⟩ := sharp_psi_entries_lt S R_A R_B hA hB 0 hmax
  have hspec := (spectralRadius_psiMatSharp_lt_one S R_A R_B hA hB 0 fun i ↦
    (hη i).trans_le (div_le_self (lrBoundSharp_pos S R_A R_B hA hB).le hsqrt1)).2
  have hR_nn : ∀ i j, 0 ≤ ((1 : Matrix (Fin 2) (Fin 2) ℝ) - psiMatSharp S R_A R_B 0)⁻¹ i j :=
    Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one (psiMatSharp_nonneg S R_A R_B hA hB 0) hspec
  let C : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ) - psiMatSharp S R_A R_B 0
  have hC00 : (1 - rhoTildeA S R_A) / 4 < C 0 0 := by
    change (1 - rhoTildeA S R_A) / 4 < 1 - psi11 S R_A 0; linarith only [h11]
  have hC11 : (1 - rhoTildeB S R_B) / 8 < C 1 1 := by
    change (1 - rhoTildeB S R_B) / 8 < 1 - psi22Sharp S R_A R_B 0; linarith only [h22]
  have hC01 : C 0 1 = -psi12 S R_A 0 := by simp [C]
  have hC10 : C 1 0 = -psi21Sharp S R_A R_B 0 := by simp [C]
  have hA_pos : 0 < (1 - rhoTildeA S R_A) / 4 := div_pos (sub_pos.mpr hA) (by norm_num)
  have hB_pos : 0 < (1 - rhoTildeB S R_B) / 8 := div_pos (sub_pos.mpr hB) (by norm_num)
  have hprod_lt : psi12 S R_A 0 * psi21Sharp S R_A R_B 0 <
      (1 / 2) * (((1 - rhoTildeA S R_A) / 4) * ((1 - rhoTildeB S R_B) / 8)) := by
    have hp1 : psi12 S R_A 0 * psi21Sharp S R_A R_B 0 ≤ psi12 S R_A 0 * d21 :=
      mul_le_mul_of_nonneg_left h21.le (psi12_nonneg S R_A hA 0)
    have hp2 : psi12 S R_A 0 * d21 <
        (1 / 2) * (((1 - rhoTildeA S R_A) / 4) * ((1 - rhoTildeB S R_B) / 8)) := by
      have heq : (1 / 2) * (((1 - rhoTildeA S R_A) / 4) * ((1 - rhoTildeB S R_B) / (8 * d21))) *
            d21 =
          (1 / 2) * (((1 - rhoTildeA S R_A) / 4) * ((1 - rhoTildeB S R_B) / 8)) := by
        field_simp [hd21_pos.ne']
      exact (mul_lt_mul_of_pos_right h12_half hd21_pos).trans_eq heq
    exact hp1.trans_lt hp2
  have hAB_lt : ((1 - rhoTildeA S R_A) / 4) * ((1 - rhoTildeB S R_B) / 8) < C 0 0 * C 1 1 :=
    mul_lt_mul'' hC00 hC11 hA_pos.le hB_pos.le
  set det := C 0 0 * C 1 1 - C 0 1 * C 1 0
  have hdet_eq : det = C 0 0 * C 1 1 - psi12 S R_A 0 * psi21Sharp S R_A R_B 0 := by
    dsimp [det]; rw [hC01, hC10]; ring
  have hdet_half : (1 / 2) * (C 0 0 * C 1 1) < det := by
    rw [hdet_eq]; linarith only [hprod_lt, hAB_lt]
  have hdet_const : (1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B) / 64 < det := by
    linarith only [hdet_half, hAB_lt]
  have hdet_pos : 0 < det :=
    lt_trans (div_pos (mul_pos (sub_pos.mpr hA) (sub_pos.mpr hB)) (by norm_num)) hdet_const
  have hinv := finTwo_inv_eq hdet_pos.ne'
  have h00_pos : 0 < C 0 0 := hA_pos.trans hC00
  have h11_pos : 0 < C 1 1 := hB_pos.trans hC11
  have hinv00 : C⁻¹ 0 0 = C 1 1 / det := by rw [hinv]; rfl
  have hinv11 : C⁻¹ 1 1 = C 0 0 / det := by rw [hinv]; rfl
  have hinv10 : C⁻¹ 1 0 = -C 1 0 / det := by rw [hinv]; rfl
  have hinv01 : C⁻¹ 0 1 = -C 0 1 / det := by rw [hinv]; rfl
  refine ⟨hR_nn, ?_, ?_, ?_, ?_⟩
  · change C⁻¹ 0 0 ≤ _; rw [hinv00]
    calc C 1 1 / det ≤ C 1 1 / ((1 / 2) * (C 0 0 * C 1 1)) :=
          div_le_div_of_nonneg_left h11_pos.le (by positivity) hdet_half.le
      _ = 2 / C 0 0 := by field_simp [h00_pos.ne', h11_pos.ne']
      _ ≤ 2 / ((1 - rhoTildeA S R_A) / 4) := div_le_div_of_nonneg_left (by norm_num) hA_pos hC00.le
      _ = 8 / (1 - rhoTildeA S R_A) := by rw [div_div_eq_mul_div]; ring
  · change C⁻¹ 1 1 ≤ _; rw [hinv11]
    calc C 0 0 / det ≤ C 0 0 / ((1 / 2) * (C 0 0 * C 1 1)) :=
          div_le_div_of_nonneg_left h00_pos.le (by positivity) hdet_half.le
      _ = 2 / C 1 1 := by field_simp [h00_pos.ne', h11_pos.ne']
      _ ≤ 2 / ((1 - rhoTildeB S R_B) / 8) := div_le_div_of_nonneg_left (by norm_num) hB_pos hC11.le
      _ = 16 / (1 - rhoTildeB S R_B) := by rw [div_div_eq_mul_div]; ring
  · change C⁻¹ 1 0 ≤ _; rw [hinv10, hC10, neg_neg]
    calc psi21Sharp S R_A R_B 0 / det
        ≤ d21 / ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B) / 64) :=
          div_le_div₀ hd21_pos.le h21.le
            (div_pos (mul_pos (sub_pos.mpr hA) (sub_pos.mpr hB)) (by norm_num)) hdet_const.le
      _ = 64 * d21 / ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B)) := by
          rw [div_div_eq_mul_div]; ring
  · change C⁻¹ 0 1 ≤ _; rw [hinv01, hC01, neg_neg]
    have hp12 : psi12 S R_A 0 = kappa6 S R_A * kappa3 S * maxEta S 0 ^ 2 := rfl
    calc psi12 S R_A 0 / det
        = (kappa6 S R_A * kappa3 S * maxEta S 0 ^ 2) / det := by rw [hp12]
      _ ≤ (kappa6 S R_A * kappa3 S * maxEta S 0 ^ 2) /
            ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B) / 64) :=
          div_le_div_of_nonneg_left (by positivity)
            (div_pos (mul_pos (sub_pos.mpr hA) (sub_pos.mpr hB)) (by norm_num)) hdet_const.le
      _ = (64 * kappa6 S R_A * kappa3 S / ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B))) *
            maxEta S 0 ^ 2 := by rw [div_div_eq_mul_div]; ring

end FinTwoResolvent

section AlgebraicBounds

/-- Product bound `ρ̃_B c_{B0} ≤ ρ̂_{0,B}` valid even when `ρ̃_B = 0`. -/
lemma rhoTildeB_mul_cB0_le {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)
    (R_B : Matrix.DirectedRouting M.B) (hB : rhoTildeB S R_B < 1) :
    rhoTildeB S R_B * cB0 S R_B ≤ rho0B S := by
  rw [cB0_def]
  split_ifs with h
  · rw [h, zero_mul]; exact rho0B_nonneg S
  · have heq : rhoTildeB S R_B * ((1 + rhoTildeB S R_B) / (2 * rhoTildeB S R_B) * rho0B S) =
        ((1 + rhoTildeB S R_B) / 2) * rho0B S := by
      field_simp [h]
    rw [heq]
    exact mul_le_of_le_one_left (rho0B_nonneg S) (by linarith only [hB])

/-- `avgMixed0` is bounded above by `avgSigma0Sq + 5 * avgDelta0Sq`. -/
lemma avgMixed0_le {m n : ℕ} {P : DecentralizedLoss m n} (G : GradDiversity P) {M : MixingGraph m}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ) :
    avgMixed0 G S ≤ avgSigma0Sq S + 5 * avgDelta0Sq G S := by
  rw [avgMixed0_def, avgSigma0Sq_def, avgDelta0Sq_def, avgFin_def, avgFin_def, avgFin_def,
    mul_left_comm (5 : ℝ), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hp1 : S.p i ≤ 1 := S.p_le_one i
  have h1p : 0 ≤ 1 - S.p i := sub_nonneg.mpr hp1
  have h2 : S.p i * (5 * (1 - S.p i) * G.δ₀ i ^ 2) ≤ 5 * ((1 - S.p i) * G.δ₀ i ^ 2) := by
    have hnn : 0 ≤ 5 * ((1 - S.p i) * G.δ₀ i ^ 2) := by positivity
    simpa only [mul_assoc, mul_left_comm] using mul_le_of_le_one_left hnn hp1
  have h1 : S.p i * (S.σ₀ i ^ 2 * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)) =
      S.σ₀ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) := by ring
  linarith [mul_add (S.p i) (S.σ₀ i ^ 2 * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i))
    (5 * (1 - S.p i) * G.δ₀ i ^ 2)]

/-- `avgMixed1` is bounded above by `2 * avgSigma1Sq + 5 * avgDelta1Sq`. -/
lemma avgMixed1_le {m n : ℕ} {P : DecentralizedLoss m n} (G : GradDiversity P) {M : MixingGraph m}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ) :
    avgMixed1 G S ≤ 2 * avgSigma1Sq S + 5 * avgDelta1Sq G S := by
  rw [avgMixed1_def, avgSigma1Sq_def, avgDelta1Sq_def, avgFin_def, avgFin_def, avgFin_def,
    mul_left_comm (2 : ℝ), mul_left_comm (5 : ℝ), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hp1 : S.p i ≤ 1 := S.p_le_one i
  have h1p : 0 ≤ 1 - S.p i := sub_nonneg.mpr hp1
  have h2 : S.p i * (5 * (1 - S.p i) * G.δ₁ i ^ 2) ≤ 5 * ((1 - S.p i) * G.δ₁ i ^ 2) := by
    have hnn : 0 ≤ 5 * ((1 - S.p i) * G.δ₁ i ^ 2) := by positivity
    simpa only [mul_assoc, mul_left_comm] using mul_le_of_le_one_left hnn hp1
  have h1 : S.p i * (2 * S.σ₁ i ^ 2 * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)) =
      2 * (S.σ₁ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)) := by ring
  linarith [mul_add (S.p i) (2 * S.σ₁ i ^ 2 * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i))
    (5 * (1 - S.p i) * G.δ₁ i ^ 2)]

end AlgebraicBounds

end

end Papers.arxiv_2602_00791
