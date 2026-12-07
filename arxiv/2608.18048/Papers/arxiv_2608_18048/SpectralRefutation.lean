module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Andrew D. Lin, "An
   Approximate Cauchy-Schwarz Inequality and Improved Bounds for Sherali-Adams Refutation of
   Semirandom CSPs", arXiv:2608.18048v1, https://arxiv.org/abs/2608.18048. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18048.OS19TensorRefutation

/-!
# Spectral Refutation of Random, Semirandom, and Induced $k$-XOR Instances

This module formalizes the four Sherali–Adams spectral refutation reductions of `arXiv:2608.18048v1`
under standard Lean axioms, building on `Papers.arxiv_2608_18048.OS19TensorRefutation`:

1. **Random odd $k$-XOR refutation from a $\delta$-spectral certificate** (Lemma 3.10):
`randomRefutationRounds`,
   `random_xor_refutation_of_certificate`.
2. **Semirandom odd $k$-XOR refutation from a $(\gamma, \delta)$-spectral certificate** (Lemma
4.7): `semirandomOddRefutationRounds`,
   `semirandom_odd_xor_refutation_of_certificate`.
3. **Induced $2$-XOR pullback** (Lemma 4.10):
   `induced_two_xor_to_orig`.
4. **Refutation from an induced $(\gamma, \delta)$-spectral certificate** (Lemma 4.11):
`inducedRefutationRounds`,
   `refute_of_induced_spectral_certificate`.

We also provide explicit $n$-independent locality bounds (`os19StepCount_le_const_of_rpow`,
`os19PosLocality_le_const_of_int`) establishing $R = O_{\gamma, \delta, k}(1)$ whenever $n$
satisfies the asymptotic threshold condition.

## Main declarations

- `randomRefutationRounds`, `random_xor_refutation_of_certificate`.
- `semirandomOddRefutationRounds`, `semirandom_odd_xor_refutation_of_certificate`.
- `induced_two_xor_to_orig`.
- `inducedRefutationRounds`, `refute_of_induced_spectral_certificate`.
- `os19StepCount_le_const_of_rpow`, `os19PosLocality_le_const_of_int`.

## Source correspondence

- `main.tex` (`arXiv:2608.18048v1`):
  - Section 3, Lemma 3.10 (lines 464–480):
    `randomRefutationRounds`, `random_xor_refutation_of_certificate`.
  - Section 4, Lemma 4.7 (lines 528–547):
    `semirandomOddRefutationRounds`, `semirandom_odd_xor_refutation_of_certificate`.
  - Section 4.1 & Appendix A, Lemma 4.10 (lines 581–584, 737–744):
    `induced_two_xor_to_orig`.
  - Section 4.1, Lemma 4.11 (lines 586–598):
    `inducedRefutationRounds`, `refute_of_induced_spectral_certificate`.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_18048

open Finset Cslib.BitString
open scoped BigOperators

local notation "Ω[" ι "]" => (ι → Bool)

/-! ### 1. Shared Degree, Fourier $\ell_1$, and Cauchy–Schwarz Helpers -/

private lemma fourierL1Norm_xorPoly_le {n k : ℕ} {S : Finset (Fin k → Fin n)}
    {b : (Fin k → Fin n) → ℝ} (hb : ∀ U ∈ S, |b U| ≤ 1) :
    fourierL1Norm (xorPoly S b) ≤ (S.card : ℝ) := by
  classical
  induction S using Finset.induction with
  | empty =>
    have h0 : xorPoly (∅ : Finset (Fin k → Fin n)) b = 0 := funext fun x ↦ by simp [xorPoly_def]
    simp [h0]
  | insert U S hU ih =>
    have hsplit : xorPoly (insert U S) b =
        fun x ↦ b U * tupleMonomial U x + xorPoly S b x := funext fun x ↦ by
      simp [xorPoly_def, Finset.sum_insert hU]
    have hU_l1 : fourierL1Norm (tupleMonomial U) = 1 := by
      rw [fourierL1Norm_def, sum_abs_fourierCoeff_tupleMonomial]
    have h1 := fourierL1Norm_add_le (fun x ↦ b U * tupleMonomial U x) (xorPoly S b)
    rw [hsplit]
    calc fourierL1Norm (fun x ↦ b U * tupleMonomial U x + xorPoly S b x)
        ≤ fourierL1Norm (fun x ↦ b U * tupleMonomial U x) + fourierL1Norm (xorPoly S b) := h1
      _ = |b U| * 1 + fourierL1Norm (xorPoly S b) := by rw [fourierL1Norm_smul, hU_l1]
      _ ≤ 1 + (S.card : ℝ) :=
          add_le_add (by simpa using hb U (Finset.mem_insert_self U S))
            (ih fun V hV ↦ hb V (Finset.mem_insert_of_mem hV))
      _ = ((insert U S).card : ℝ) := by rw [Finset.card_insert_of_notMem hU]; push_cast; ring

private lemma abs_pseudoExpect_quadForm_le_matrixL1Norm {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) {D : Ω[α] → ℝ} (hD : IsLocalPseudoDist 2 D) :
    |pseudoExpect D (fun x ↦ matrixQuadForm M (boolSignVec x))| ≤ matrixL1Norm M := by
  have hid : (fun x : Ω[α] ↦ matrixQuadForm M (boolSignVec x)) =
      fun x ↦ ∑ u : α, ∑ v : α, M u v * chi ℝ (symmDiff ({u} : Finset α) {v}) x :=
    funext fun x ↦ by
      rw [matrixQuadForm_def]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← chi_mul_chi, chi_singleton, chi_singleton]
      simp [boolSignVec_apply]; ring
  rw [hid, pseudoExpect_sum]
  calc |∑ u : α, pseudoExpect D (fun x ↦ ∑ v : α,
        M u v * chi ℝ (symmDiff ({u} : Finset α) {v}) x)|
      ≤ ∑ u : α, |pseudoExpect D (fun x ↦ ∑ v : α,
          M u v * chi ℝ (symmDiff ({u} : Finset α) {v}) x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ u : α, |∑ v : α, M u v * pseudoExpect D (chi ℝ (symmDiff ({u} : Finset α) {v}))| := by
        refine Finset.sum_congr rfl fun u _ ↦ congrArg abs ?_
        rw [pseudoExpect_sum]
        exact Finset.sum_congr rfl fun v _ ↦ pseudoExpect_smul D _ _
    _ ≤ ∑ u : α, ∑ v : α, |M u v * pseudoExpect D (chi ℝ (symmDiff ({u} : Finset α) {v}))| :=
        Finset.sum_le_sum fun u _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u : α, ∑ v : α, |M u v| := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
        have hcard2 : (symmDiff ({u} : Finset α) {v}).card ≤ 2 :=
          (Finset.card_le_card Finset.symmDiff_subset_union).trans
            ((Finset.card_union_le _ _).trans (by norm_num))
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hD.abs_pseudoExpect_chi_le_one hcard2)
    _ = matrixL1Norm M := (matrixL1Norm_def M).symm

private lemma sum_sqrt_le_sqrt_card_mul_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, Real.sqrt (a i)) ≤ Real.sqrt ((s.card : ℝ) * ∑ i ∈ s, a i) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt (a i))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsq : (∑ i ∈ s, Real.sqrt (a i) ^ 2) = ∑ i ∈ s, a i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (ha i hi)
  rw [hsq, ← Real.sqrt_mul (Nat.cast_nonneg s.card)] at hcs
  exact hcs

/-! ### 2. Lemma 3.10: Random Odd $k$-XOR Refutation from a $\delta$-Spectral Certificate -/

/-- Sherali–Adams locality parameter $R = \max(R(A(\psi), \gamma^2/2),
k \cdot \lceil 9 (1 + \gamma)^2 / \gamma^2 \rceil_+)$ for Lemma 3.10. -/
@[expose] def randomRefutationRounds {n k : ℕ} (hk : Odd k) (H : Finset (Fin k → Fin n))
    (b : (Fin k → Fin n) → ℝ) (γ : ℝ) : ℕ :=
  let A := Matrix.reindex (pairIdxEquivTuple hk) (pairIdxEquivTuple hk) (kikuchiMatrix H b)
  max (os19TensorPosLocality (k - 1) A (γ ^ 2 / 2)) (k * ⌈9 * (1 + γ) ^ 2 / γ ^ 2⌉₊)

/-- Lemma 3.10: any odd $k$-XOR instance with
$|\mathcal{H}| \ge 36 n / \gamma^2$, balanced slices $|\mathcal{H}_i| \le (1 + \gamma)
|\mathcal{H}| / n$, and a $\delta$-spectral certificate $A(\psi)$ with $5 n^{-\delta} < \gamma^2$
is certified to have $|\tilde{\mathbb{E}}_D[\psi(x)]| \le 2 \gamma |\mathcal{H}|$ by
`randomRefutationRounds` rounds of Sherali–Adams. -/
theorem random_xor_refutation_of_certificate {n k : ℕ} [NeZero k] (hk : Odd k) (hn : 0 < n)
    {H : Finset (Fin k → Fin n)} {b : (Fin k → Fin n) → ℝ}
    (hb : ∀ U ∈ H, b U = 1 ∨ b U = -1) {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2)
    (hHcard : 36 * (n : ℝ) / γ ^ 2 ≤ (H.card : ℝ))
    (hslice : ∀ i : Fin n, ((lastCoordSlice H i).card : ℝ) ≤ (H.card : ℝ) / (n : ℝ) * (1 + γ))
    (hcert : IsDeltaSpectralCertificate H b δ)
    (hδ : 5 * (n : ℝ) ^ (-δ) < γ ^ 2)
    {D : Ω[Fin n] → ℝ} (hD : IsLocalPseudoDist (randomRefutationRounds hk H b γ) D) :
    |pseudoExpect D (xorPoly H b)| ≤ 2 * γ * (H.card : ℝ) := by
  let A := Matrix.reindex (pairIdxEquivTuple hk) (pairIdxEquivTuple hk) (kikuchiMatrix H b)
  let s : ℕ := ⌈9 * (1 + γ) ^ 2 / γ ^ 2⌉₊
  have hs_pos : 0 < s := Nat.ceil_pos.mpr (by positivity)
  have hs_ge : 9 * (1 + γ) ^ 2 / γ ^ 2 ≤ (s : ℝ) := Nat.le_ceil _
  have hD_os19 : IsLocalPseudoDist (os19TensorPosLocality (k - 1) A (γ ^ 2 / 2)) D :=
    hD.of_le (le_max_left _ _)
  have hD_cs : IsLocalPseudoDist (k * s) D := hD.of_le (le_max_right _ _)
  have hA_symm : A.IsSymm := isSymm_reindex (pairIdxEquivTuple hk) (kikuchiMatrix_isSymm H b)
  have hρ : (5 / 2 : ℝ) * realMatrixSpectralRadius (normWalkMatrix A) < γ ^ 2 / 2 := by
    rw [show A = Matrix.reindex (pairIdxEquivTuple hk) (pairIdxEquivTuple hk)
        (kikuchiMatrix H b) from rfl,
      normWalkMatrix_reindex, realMatrixSpectralRadius_reindex]
    have hle := hcert.realMatrixSpectralRadius_le
    linarith
  have hquad := os19_tensor_quadForm_refutation_allow_zero_rows hA_symm hρ hD_os19
  have hquad_le : pseudoExpect D (fun x ↦ matrixQuadForm A (tensorVec x)) ≤
      (γ ^ 2 / 2) * matrixL1Norm A :=
    (le_abs_self _).trans hquad
  have hb_abs : ∀ U ∈ H, |b U| ≤ 1 := fun U hU ↦ by
    rcases hb U hU with h | h <;> simp [h]
  have hb_sq : ∀ U ∈ H, b U ^ 2 = 1 := fun U hU ↦ by
    rcases hb U hU with h | h <;> simp [h]
  have hA_L1 : matrixL1Norm A ≤
      2 * ∑ i : Fin n, ((lastCoordSlice H i).card : ℝ) * (((lastCoordSlice H i).card : ℝ) - 1) := by
    rw [matrixL1Norm_reindex]
    exact matrixL1Norm_kikuchiMatrix_le hk hb_abs
  have hsum_slice_sq :
      (∑ i : Fin n, ((lastCoordSlice H i).card : ℝ) ^ 2) ≤
        ((H.card : ℝ) ^ 2 / (n : ℝ)) * (1 + γ) ^ 2 := by
    have hle_i : ∀ i : Fin n, ((lastCoordSlice H i).card : ℝ) ^ 2 ≤
        ((H.card : ℝ) / (n : ℝ) * (1 + γ)) ^ 2 := fun i ↦
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hslice i) 2
    calc (∑ i : Fin n, ((lastCoordSlice H i).card : ℝ) ^ 2)
        ≤ ∑ _i : Fin n, ((H.card : ℝ) / (n : ℝ) * (1 + γ)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hle_i i
      _ = (n : ℝ) * (((H.card : ℝ) / (n : ℝ) * (1 + γ)) ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((H.card : ℝ) ^ 2 / (n : ℝ)) * (1 + γ) ^ 2 := by
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          field_simp [hn_ne]
  have hsum_slice_pair :
      (∑ i : Fin n, ((lastCoordSlice H i).card : ℝ) * (((lastCoordSlice H i).card : ℝ) - 1)) ≤
        ((H.card : ℝ) ^ 2 / (n : ℝ)) * (1 + γ) ^ 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hsum_slice_sq
    nlinarith [show (0 : ℝ) ≤ ((lastCoordSlice H i).card : ℝ) from Nat.cast_nonneg _]
  have hsq_sum :
      (∑ i : Fin n, pseudoExpect D (fun x ↦ xorPoly (lastCoordSlice H i) b x ^ 2)) ≤
        (H.card : ℝ) + (γ ^ 2 / 2) * ((H.card : ℝ) ^ 2 / (n : ℝ)) * (1 + γ) ^ 2 := by
    have hexp :
        (fun x : Ω[Fin n] ↦ ∑ i : Fin n, xorPoly (lastCoordSlice H i) b x ^ 2) =
          fun x ↦ (H.card : ℝ) + (1 / 2 : ℝ) * matrixQuadForm A (tensorVec x) := funext fun x ↦ by
      rw [sum_xorPoly_lastCoordSlice_sq hk H b x,
        Finset.sum_congr rfl fun U hU ↦ hb_sq U hU, Finset.sum_const, nsmul_eq_mul, mul_one,
        matrixQuadForm_reindex, Function.comp_def]
    rw [← pseudoExpect_sum, hexp, pseudoExpect_add, hD.pseudoExpect_const, pseudoExpect_smul]
    have h1 : (1 / 2 : ℝ) * pseudoExpect D (fun x ↦ matrixQuadForm A (tensorVec x)) ≤
        (1 / 2 : ℝ) * ((γ ^ 2 / 2) * matrixL1Norm A) :=
      mul_le_mul_of_nonneg_left hquad_le (by norm_num)
    have h2 : (1 / 2 : ℝ) * ((γ ^ 2 / 2) * matrixL1Norm A) ≤
        (γ ^ 2 / 2) * ((H.card : ℝ) ^ 2 / (n : ℝ)) * (1 + γ) ^ 2 := by
      have h3 : (1 / 2 : ℝ) * ((γ ^ 2 / 2) * matrixL1Norm A) ≤
          (1 / 2 : ℝ) * ((γ ^ 2 / 2) * (2 * ((H.card : ℝ) ^ 2 / (n : ℝ)) * (1 + γ) ^ 2)) := by
        have hL1_comb : matrixL1Norm A ≤ 2 * ((H.card : ℝ) ^ 2 / (n : ℝ)) * (1 + γ) ^ 2 := by
          linarith [hA_L1, hsum_slice_pair]
        nlinarith [sq_nonneg γ]
      linarith
    linarith
  have hstep_i : ∀ i : Fin n,
      |pseudoExpect D (xorPoly (lastCoordSlice H i) b)| ≤
        Real.sqrt ((1 - 1 / (s : ℝ)) *
            pseudoExpect D (fun x ↦ xorPoly (lastCoordSlice H i) b x ^ 2) +
          (1 / (s : ℝ)) * ((lastCoordSlice H i).card : ℝ) ^ 2) := fun i ↦ by
    have hcs := abs_pseudoExpect_le_sqrt_approx_cs
      (xorPoly_mem_lowDegree (lastCoordSlice H i) b) hD_cs hs_pos le_rfl
    refine hcs.trans (Real.sqrt_le_sqrt ?_)
    have hl1 := fourierL1Norm_xorPoly_le (S := lastCoordSlice H i)
      (fun U hU ↦ hb_abs U (lastCoordSlice_subset H i hU))
    have hsq_l1 : fourierL1Norm (xorPoly (lastCoordSlice H i) b) ^ 2 ≤
        ((lastCoordSlice H i).card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (fourierL1Norm_nonneg _) hl1 2
    gcongr
  have hrad_nn : ∀ i : Fin n,
      0 ≤ (1 - 1 / (s : ℝ)) *
          pseudoExpect D (fun x ↦ xorPoly (lastCoordSlice H i) b x ^ 2) +
        (1 / (s : ℝ)) * ((lastCoordSlice H i).card : ℝ) ^ 2 := fun i ↦ by
    have h0 := approx_cs_radicand_nonneg (xorPoly_mem_lowDegree (lastCoordSlice H i) b)
      hD_cs hs_pos le_rfl
    have hl1 := fourierL1Norm_xorPoly_le (S := lastCoordSlice H i)
      (fun U hU ↦ hb_abs U (lastCoordSlice_subset H i hU))
    have hsq_l1 : fourierL1Norm (xorPoly (lastCoordSlice H i) b) ^ 2 ≤
        ((lastCoordSlice H i).card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (fourierL1Norm_nonneg _) hl1 2
    have hmul : (1 / (s : ℝ)) * fourierL1Norm (xorPoly (lastCoordSlice H i) b) ^ 2 ≤
        (1 / (s : ℝ)) * ((lastCoordSlice H i).card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_l1 (by positivity)
    linarith
  have h1s_nonneg : (0 : ℝ) ≤ 1 - 1 / (s : ℝ) := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
    have : 1 / (s : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hs1
    linarith
  have h1s_le1 : 1 - 1 / (s : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
    linarith
  have htotal :
      (n : ℝ) * ∑ i : Fin n,
          ((1 - 1 / (s : ℝ)) *
              pseudoExpect D (fun x ↦ xorPoly (lastCoordSlice H i) b x ^ 2) +
            (1 / (s : ℝ)) * ((lastCoordSlice H i).card : ℝ) ^ 2) ≤
        (2 * γ * (H.card : ℝ)) ^ 2 := by
    have hsum_eq :
        (∑ i : Fin n,
          ((1 - 1 / (s : ℝ)) *
              pseudoExpect D (fun x ↦ xorPoly (lastCoordSlice H i) b x ^ 2) +
            (1 / (s : ℝ)) * ((lastCoordSlice H i).card : ℝ) ^ 2)) =
        (1 - 1 / (s : ℝ)) *
            (∑ i : Fin n, pseudoExpect D (fun x ↦ xorPoly (lastCoordSlice H i) b x ^ 2)) +
          (1 / (s : ℝ)) * (∑ i : Fin n, ((lastCoordSlice H i).card : ℝ) ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum_eq]
    have hterm1 : (1 - 1 / (s : ℝ)) *
        (∑ i : Fin n, pseudoExpect D (fun x ↦ xorPoly (lastCoordSlice H i) b x ^ 2)) ≤
        (H.card : ℝ) + (γ ^ 2 / 2) * ((H.card : ℝ) ^ 2 / (n : ℝ)) * (1 + γ) ^ 2 :=
      (mul_le_mul_of_nonneg_left hsq_sum h1s_nonneg).trans
        (mul_le_of_le_one_left (by positivity) h1s_le1)
    have hterm2 : (1 / (s : ℝ)) * (∑ i : Fin n, ((lastCoordSlice H i).card : ℝ) ^ 2) ≤
        (γ ^ 2 / 9) * ((H.card : ℝ) ^ 2 / (n : ℝ)) := by
      have hs_inv : (1 / (s : ℝ)) * (1 + γ) ^ 2 ≤ γ ^ 2 / 9 := by
        have hpos_s : (0 : ℝ) < (s : ℝ) := by positivity
        rw [one_div, inv_mul_eq_div, div_le_div_iff₀ hpos_s (by norm_num : (0 : ℝ) < 9)]
        have hmul := mul_le_mul_of_nonneg_left hs_ge (sq_nonneg γ)
        rw [mul_div_cancel₀ _ (pow_ne_zero 2 hγ0.ne')] at hmul
        linarith
      calc (1 / (s : ℝ)) * (∑ i : Fin n, ((lastCoordSlice H i).card : ℝ) ^ 2)
          ≤ (1 / (s : ℝ)) * (((H.card : ℝ) ^ 2 / (n : ℝ)) * (1 + γ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_slice_sq (by positivity)
        _ = ((1 / (s : ℝ)) * (1 + γ) ^ 2) * ((H.card : ℝ) ^ 2 / (n : ℝ)) := by ring
        _ ≤ (γ ^ 2 / 9) * ((H.card : ℝ) ^ 2 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hs_inv (by positivity)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hmul_n :
        (n : ℝ) * (((H.card : ℝ) + (γ ^ 2 / 2) * ((H.card : ℝ) ^ 2 / (n : ℝ)) * (1 + γ) ^ 2) +
          (γ ^ 2 / 9) * ((H.card : ℝ) ^ 2 / (n : ℝ))) =
        (n : ℝ) * (H.card : ℝ) +
          ((γ ^ 2 / 2) * (1 + γ) ^ 2 + γ ^ 2 / 9) * (H.card : ℝ) ^ 2 := by
      field_simp [hn_ne]; ring
    have hnH : (n : ℝ) * (H.card : ℝ) ≤ (γ ^ 2 / 36) * (H.card : ℝ) ^ 2 := by
      have h1 : 36 * (n : ℝ) ≤ γ ^ 2 * (H.card : ℝ) := by
        have := (div_le_iff₀ (pow_pos hγ0 2)).mp hHcard
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg H.card)
      linarith
    have h1g : (1 + γ) ^ 2 ≤ 9 / 4 := by nlinarith
    have hcoeff : γ ^ 2 / 36 + (γ ^ 2 / 2) * (1 + γ) ^ 2 + γ ^ 2 / 9 ≤ 4 * γ ^ 2 := by
      nlinarith [sq_nonneg γ]
    calc (n : ℝ) * ((1 - 1 / (s : ℝ)) *
            (∑ i : Fin n, pseudoExpect D (fun x ↦ xorPoly (lastCoordSlice H i) b x ^ 2)) +
          (1 / (s : ℝ)) * (∑ i : Fin n, ((lastCoordSlice H i).card : ℝ) ^ 2))
        ≤ (n : ℝ) * (((H.card : ℝ) + (γ ^ 2 / 2) * ((H.card : ℝ) ^ 2 / (n : ℝ)) * (1 + γ) ^ 2) +
            (γ ^ 2 / 9) * ((H.card : ℝ) ^ 2 / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (Nat.cast_nonneg n)
      _ = (n : ℝ) * (H.card : ℝ) +
            ((γ ^ 2 / 2) * (1 + γ) ^ 2 + γ ^ 2 / 9) * (H.card : ℝ) ^ 2 := hmul_n
      _ ≤ (γ ^ 2 / 36 + (γ ^ 2 / 2) * (1 + γ) ^ 2 + γ ^ 2 / 9) * (H.card : ℝ) ^ 2 := by linarith
      _ ≤ (4 * γ ^ 2) * (H.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ = (2 * γ * (H.card : ℝ)) ^ 2 := by ring
  calc |pseudoExpect D (xorPoly H b)|
      = |∑ i : Fin n, pseudoExpect D (xorPoly (lastCoordSlice H i) b)| := by
        rw [show xorPoly H b = fun x ↦ ∑ i : Fin n, xorPoly (lastCoordSlice H i) b x from
          funext fun x ↦ (sum_xorPoly_lastCoordSlice H b x).symm, pseudoExpect_sum]
    _ ≤ ∑ i : Fin n, |pseudoExpect D (xorPoly (lastCoordSlice H i) b)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, Real.sqrt ((1 - 1 / (s : ℝ)) *
            pseudoExpect D (fun x ↦ xorPoly (lastCoordSlice H i) b x ^ 2) +
          (1 / (s : ℝ)) * ((lastCoordSlice H i).card : ℝ) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hstep_i i
    _ ≤ Real.sqrt ((n : ℝ) * ∑ i : Fin n,
          ((1 - 1 / (s : ℝ)) *
              pseudoExpect D (fun x ↦ xorPoly (lastCoordSlice H i) b x ^ 2) +
            (1 / (s : ℝ)) * ((lastCoordSlice H i).card : ℝ) ^ 2)) := by
        simpa [Finset.card_univ, Fintype.card_fin] using
          sum_sqrt_le_sqrt_card_mul_sum Finset.univ _ (fun i _ ↦ hrad_nn i)
    _ ≤ Real.sqrt ((2 * γ * (H.card : ℝ)) ^ 2) := Real.sqrt_le_sqrt htotal
    _ = 2 * γ * (H.card : ℝ) := Real.sqrt_sq (by positivity)

/-! ### 3. Lemma 4.7: Semirandom Odd $k$-XOR Refutation from a $(\gamma, \delta)$-Certificate -/

/-- Sherali–Adams locality parameter $R = \max(R(A(\psi), \gamma^2/2),
k \cdot \lceil 4 / \gamma^2 \rceil_+)$ for Lemma 4.7. -/
@[expose] def semirandomOddRefutationRounds {n k : ℕ} [NeZero k] (hk : Odd k)
    (H : Finset (Fin k → Fin n)) (P : RegularPartition H) (b : (Fin k → Fin n) → ℝ)
    (keep : Finset (PairIdx n k)) (γ : ℝ) : ℕ :=
  let A := Matrix.reindex (pairIdxEquivTuple hk) (pairIdxEquivTuple hk)
    (zeroPadSubmatrix keep (partKikuchiMatrix H P b))
  max (os19TensorPosLocality (k - 1) A (γ ^ 2 / 2)) (k * ⌈4 / γ ^ 2⌉₊)

/-- Lemma 4.7: any odd $k$-XOR instance with
$|\mathcal{H}| \ge 4 n / \gamma^2$ admitting a $(\gamma, \delta)$-spectral certificate with respect
to a regular partition $P$ and satisfying $5 n^{-\delta/2} < \gamma^2$ is certified to have
$|\tilde{\mathbb{E}}_D[\psi(x)]| \le 2 \gamma |\mathcal{H}|$ by
`semirandomOddRefutationRounds` rounds of Sherali–Adams. -/
theorem semirandom_odd_xor_refutation_of_certificate {n k : ℕ} [NeZero k] (hk : Odd k)
    (hn : 0 < n) {H : Finset (Fin k → Fin n)} {P : RegularPartition H}
    {b : (Fin k → Fin n) → ℝ} (hb : ∀ U ∈ H, b U = 1 ∨ b U = -1)
    {γ δ : ℝ} (hγ0 : 0 < γ) (_hγ1 : γ ≤ 1 / 2)
    (hHcard : 4 * (n : ℝ) / γ ^ 2 ≤ (H.card : ℝ))
    {keep : Finset (PairIdx n k)}
    (hcert : IsGammaDeltaSpectralCertificateAt H P b γ δ keep)
    (hδ : 5 * (n : ℝ) ^ (-δ / 2) < γ ^ 2)
    {D : Ω[Fin n] → ℝ}
    (hD : IsLocalPseudoDist (semirandomOddRefutationRounds hk H P b keep γ) D) :
    |pseudoExpect D (xorPoly H b)| ≤ 2 * γ * (H.card : ℝ) := by
  let A' := partKikuchiMatrix H P b
  let Akeep := zeroPadSubmatrix keep A'
  let A := Matrix.reindex (pairIdxEquivTuple hk) (pairIdxEquivTuple hk) Akeep
  let s : ℕ := ⌈4 / γ ^ 2⌉₊
  have hs_pos : 0 < s := Nat.ceil_pos.mpr (by positivity)
  have hs_ge : 4 / γ ^ 2 ≤ (s : ℝ) := Nat.le_ceil _
  have hD_os19 : IsLocalPseudoDist (os19TensorPosLocality (k - 1) A (γ ^ 2 / 2)) D :=
    hD.of_le (le_max_left _ _)
  have hD_cs : IsLocalPseudoDist (k * s) D := hD.of_le (le_max_right _ _)
  have hD_2k : IsLocalPseudoDist (2 * (k - 1)) D := by
    have h2 : 2 ≤ os19PosLocality A (γ ^ 2 / 2) := two_le_os19PosLocality A (by positivity)
    have hmul : (k - 1) * 2 ≤ os19TensorPosLocality (k - 1) A (γ ^ 2 / 2) :=
      Nat.mul_le_mul_left (k - 1) h2
    exact hD_os19.of_le (by omega)
  have hAkeep_symm : Akeep.IsSymm := IsSymm_zeroPadSubmatrix keep (partKikuchiMatrix_isSymm H P b)
  have hA_symm : A.IsSymm := isSymm_reindex (pairIdxEquivTuple hk) hAkeep_symm
  have hρ : (5 / 2 : ℝ) * realMatrixSpectralRadius (normWalkMatrix A) < γ ^ 2 / 2 := by
    rw [show A = Matrix.reindex (pairIdxEquivTuple hk) (pairIdxEquivTuple hk) Akeep from rfl,
      normWalkMatrix_reindex, realMatrixSpectralRadius_reindex]
    linarith [((isGammaDeltaSpectralCertificateAt_def H P b γ δ keep).mp hcert).2]
  have hquad := os19_tensor_quadForm_refutation_allow_zero_rows hA_symm hρ hD_os19
  have hquad_le : pseudoExpect D (fun x ↦ matrixQuadForm A (tensorVec x)) ≤
      (γ ^ 2 / 2) * matrixL1Norm A := (le_abs_self _).trans hquad
  have hb_abs : ∀ U ∈ H, |b U| ≤ 1 := fun U hU ↦ by
    rcases hb U hU with h | h <;> simp [h]
  have hb_sq : ∀ U ∈ H, b U ^ 2 = 1 := fun U hU ↦ by
    rcases hb U hU with h | h <;> simp [h]
  have hA_L1_le : matrixL1Norm A ≤
      2 * ∑ i : Fin n, ∑ j : Fin (P.numParts i),
        ((P.part i j).card : ℝ) * (((P.part i j).card : ℝ) - 1) := by
    rw [matrixL1Norm_reindex]
    exact (matrixL1Norm_zeroPadSubmatrix_le keep A').trans
      (matrixL1Norm_partKikuchiMatrix_le hk P hb_abs)
  have hdiff_qf :
      |pseudoExpect D (fun x ↦ matrixQuadForm (A' - Akeep)
          (fun u ↦ tensorVec x (pairIdxEquivTuple hk u)))| ≤
        (γ ^ 2 / 2) * ∑ i : Fin n, ∑ j : Fin (P.numParts i),
          ((P.part i j).card : ℝ) * (((P.part i j).card : ℝ) - 1) := by
    let D' : Ω[Fin (k - 1) → Fin n] → ℝ := pushforwardPseudoDist (tupleParityMap id) D
    have hD'2 : IsLocalPseudoDist 2 D' := by
      have hD_2 : IsLocalPseudoDist ((k - 1) * 2) D := by
        have h2 : 2 ≤ os19PosLocality A (γ ^ 2 / 2) := two_le_os19PosLocality A (by positivity)
        exact hD_os19.of_le (Nat.mul_le_mul_left (k - 1) h2)
      exact hD_2.pushforward_tupleParityMap
    let M := Matrix.reindex (pairIdxEquivTuple hk) (pairIdxEquivTuple hk) (A' - Akeep)
    have hqf_eq : (fun x : Ω[Fin n] ↦ matrixQuadForm (A' - Akeep)
          (fun u ↦ tensorVec x (pairIdxEquivTuple hk u))) =
        fun x ↦ matrixQuadForm M (boolSignVec (tupleParityMap id x)) := funext fun x ↦ by
      rw [matrixQuadForm_reindex]
      congr 1; ext u
      simp [tensorVec_def, tupleMonomial_def, boolSignVec_apply]
    rw [hqf_eq, ← pseudoExpect_pushforwardPseudoDist (g := tupleParityMap id)
      (h := fun y ↦ matrixQuadForm M (boolSignVec y))]
    exact (abs_pseudoExpect_quadForm_le_matrixL1Norm M hD'2).trans
      (by rw [matrixL1Norm_reindex]
          exact ((isGammaDeltaSpectralCertificateAt_def H P b γ δ keep).mp hcert).1)
  have hsum_parts_sq :
      (∑ i : Fin n, ∑ j : Fin (P.numParts i), ((P.part i j).card : ℝ) ^ 2) ≤
        (H.card : ℝ) ^ 2 / (n : ℝ) := by
    have hsum_card :
        (∑ i : Fin n, ∑ j : Fin (P.numParts i), ((P.part i j).card : ℝ)) = (H.card : ℝ) := by
      have hnat : (∑ i : Fin n, ∑ j : Fin (P.numParts i), (P.part i j).card) = H.card := by
        simp_rw [P.sum_card_parts, sum_card_lastCoordSlice]
      exact_mod_cast hnat
    calc (∑ i : Fin n, ∑ j : Fin (P.numParts i), ((P.part i j).card : ℝ) ^ 2)
        ≤ ∑ i : Fin n, ∑ j : Fin (P.numParts i),
            ((H.card : ℝ) / (n : ℝ)) * ((P.part i j).card : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [sq]; exact mul_le_mul_of_nonneg_right (P.card_part_le i j) (Nat.cast_nonneg _)
      _ = ((H.card : ℝ) / (n : ℝ)) *
            (∑ i : Fin n, ∑ j : Fin (P.numParts i), ((P.part i j).card : ℝ)) := by
          simp_rw [← Finset.mul_sum]
      _ = (H.card : ℝ) ^ 2 / (n : ℝ) := by rw [hsum_card]; ring
  have hsum_parts_pair :
      (∑ i : Fin n, ∑ j : Fin (P.numParts i),
          ((P.part i j).card : ℝ) * (((P.part i j).card : ℝ) - 1)) ≤
        (H.card : ℝ) ^ 2 / (n : ℝ) := by
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_).trans hsum_parts_sq
    nlinarith [show (0 : ℝ) ≤ ((P.part i j).card : ℝ) from Nat.cast_nonneg _]
  have hsq_sum :
      (∑ i : Fin n, ∑ j : Fin (P.numParts i),
          pseudoExpect D (fun x ↦ xorPoly (P.part i j) b x ^ 2)) ≤
        (H.card : ℝ) + (3 * γ ^ 2 / 4) * ((H.card : ℝ) ^ 2 / (n : ℝ)) := by
    have hsplit_qf : ∀ x : Ω[Fin n],
        matrixQuadForm A' (fun u ↦ tensorVec x (pairIdxEquivTuple hk u)) =
          matrixQuadForm A (tensorVec x) +
          matrixQuadForm (A' - Akeep) (fun u ↦ tensorVec x (pairIdxEquivTuple hk u)) := fun x ↦ by
      rw [matrixQuadForm_reindex, Function.comp_def]
      simp_rw [matrixQuadForm_def, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
      ring
    have hexp :
        (fun x : Ω[Fin n] ↦ ∑ i : Fin n, ∑ j : Fin (P.numParts i),
            xorPoly (P.part i j) b x ^ 2) =
          fun x ↦ (H.card : ℝ) +
            (1 / 2 : ℝ) * matrixQuadForm A (tensorVec x) +
            (1 / 2 : ℝ) * matrixQuadForm (A' - Akeep)
              (fun u ↦ tensorVec x (pairIdxEquivTuple hk u)) := funext fun x ↦ by
      rw [sum_xorPoly_parts_sq hk H P b x,
        Finset.sum_congr rfl fun U hU ↦ hb_sq U hU, Finset.sum_const, nsmul_eq_mul, mul_one,
        hsplit_qf x]
      ring
    have hpe_sum :
        (∑ i : Fin n, ∑ j : Fin (P.numParts i),
            pseudoExpect D (fun x ↦ xorPoly (P.part i j) b x ^ 2)) =
          pseudoExpect D (fun x ↦ ∑ i : Fin n, ∑ j : Fin (P.numParts i),
            xorPoly (P.part i j) b x ^ 2) := by
      rw [pseudoExpect_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (pseudoExpect_sum D _ _).symm
    rw [hpe_sum, hexp, pseudoExpect_add, pseudoExpect_add, hD.pseudoExpect_const,
      pseudoExpect_smul, pseudoExpect_smul]
    have h1 : (1 / 2 : ℝ) * pseudoExpect D (fun x ↦ matrixQuadForm A (tensorVec x)) ≤
        (γ ^ 2 / 2) * ((H.card : ℝ) ^ 2 / (n : ℝ)) := by
      have ha : (1 / 2 : ℝ) * pseudoExpect D (fun x ↦ matrixQuadForm A (tensorVec x)) ≤
          (1 / 2 : ℝ) * ((γ ^ 2 / 2) * (2 * ((H.card : ℝ) ^ 2 / (n : ℝ)))) := by
        have hL1 : matrixL1Norm A ≤ 2 * ((H.card : ℝ) ^ 2 / (n : ℝ)) := by
          linarith [hA_L1_le, hsum_parts_pair]
        nlinarith [sq_nonneg γ]
      linarith
    have h2 : (1 / 2 : ℝ) * pseudoExpect D (fun x ↦ matrixQuadForm (A' - Akeep)
          (fun u ↦ tensorVec x (pairIdxEquivTuple hk u))) ≤
        (γ ^ 2 / 4) * ((H.card : ℝ) ^ 2 / (n : ℝ)) := by
      have ha := (le_abs_self _).trans hdiff_qf
      nlinarith [sq_nonneg γ]
    linarith
  let idxSet : Finset (Σ i : Fin n, Fin (P.numParts i)) := Finset.univ
  have hcard_idx : idxSet.card ≤ 2 * n := by
    simpa [idxSet, Fintype.card_sigma] using P.sum_numParts_le
  have hstep_ij : ∀ p : Σ i : Fin n, Fin (P.numParts i),
      |pseudoExpect D (xorPoly (P.part p.1 p.2) b)| ≤
        Real.sqrt ((1 - 1 / (s : ℝ)) *
            pseudoExpect D (fun x ↦ xorPoly (P.part p.1 p.2) b x ^ 2) +
          (1 / (s : ℝ)) * ((P.part p.1 p.2).card : ℝ) ^ 2) := fun p ↦ by
    have hcs := abs_pseudoExpect_le_sqrt_approx_cs
      (xorPoly_mem_lowDegree (P.part p.1 p.2) b) hD_cs hs_pos le_rfl
    refine hcs.trans (Real.sqrt_le_sqrt ?_)
    have hl1 := fourierL1Norm_xorPoly_le (S := P.part p.1 p.2)
      (fun U hU ↦ hb_abs U (P.part_subset p.1 p.2 hU))
    have hsq_l1 : fourierL1Norm (xorPoly (P.part p.1 p.2) b) ^ 2 ≤
        ((P.part p.1 p.2).card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (fourierL1Norm_nonneg _) hl1 2
    gcongr
  have hrad_nn : ∀ p : Σ i : Fin n, Fin (P.numParts i),
      0 ≤ (1 - 1 / (s : ℝ)) *
          pseudoExpect D (fun x ↦ xorPoly (P.part p.1 p.2) b x ^ 2) +
        (1 / (s : ℝ)) * ((P.part p.1 p.2).card : ℝ) ^ 2 := fun p ↦ by
    have h0 := approx_cs_radicand_nonneg (xorPoly_mem_lowDegree (P.part p.1 p.2) b)
      hD_cs hs_pos le_rfl
    have hl1 := fourierL1Norm_xorPoly_le (S := P.part p.1 p.2)
      (fun U hU ↦ hb_abs U (P.part_subset p.1 p.2 hU))
    have hsq_l1 : fourierL1Norm (xorPoly (P.part p.1 p.2) b) ^ 2 ≤
        ((P.part p.1 p.2).card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (fourierL1Norm_nonneg _) hl1 2
    have hmul : (1 / (s : ℝ)) * fourierL1Norm (xorPoly (P.part p.1 p.2) b) ^ 2 ≤
        (1 / (s : ℝ)) * ((P.part p.1 p.2).card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_l1 (by positivity)
    linarith
  have h1s_nonneg : (0 : ℝ) ≤ 1 - 1 / (s : ℝ) := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
    have : 1 / (s : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hs1
    linarith
  have h1s_le1 : 1 - 1 / (s : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
    linarith
  have htotal :
      (idxSet.card : ℝ) * ∑ p ∈ idxSet,
          ((1 - 1 / (s : ℝ)) *
              pseudoExpect D (fun x ↦ xorPoly (P.part p.1 p.2) b x ^ 2) +
            (1 / (s : ℝ)) * ((P.part p.1 p.2).card : ℝ) ^ 2) ≤
        (2 * γ * (H.card : ℝ)) ^ 2 := by
    have hsum_nn : 0 ≤ ∑ p ∈ idxSet,
        ((1 - 1 / (s : ℝ)) *
            pseudoExpect D (fun x ↦ xorPoly (P.part p.1 p.2) b x ^ 2) +
          (1 / (s : ℝ)) * ((P.part p.1 p.2).card : ℝ) ^ 2) :=
      Finset.sum_nonneg fun p _ ↦ hrad_nn p
    have hsum_rew :
        (∑ p ∈ idxSet,
          ((1 - 1 / (s : ℝ)) *
              pseudoExpect D (fun x ↦ xorPoly (P.part p.1 p.2) b x ^ 2) +
            (1 / (s : ℝ)) * ((P.part p.1 p.2).card : ℝ) ^ 2)) =
        (1 - 1 / (s : ℝ)) *
            (∑ i : Fin n, ∑ j : Fin (P.numParts i),
              pseudoExpect D (fun x ↦ xorPoly (P.part i j) b x ^ 2)) +
          (1 / (s : ℝ)) *
            (∑ i : Fin n, ∑ j : Fin (P.numParts i), ((P.part i j).card : ℝ) ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp [idxSet, Fintype.sum_sigma]
    have hterm1 : (1 - 1 / (s : ℝ)) *
        (∑ i : Fin n, ∑ j : Fin (P.numParts i),
          pseudoExpect D (fun x ↦ xorPoly (P.part i j) b x ^ 2)) ≤
        (H.card : ℝ) + (3 * γ ^ 2 / 4) * ((H.card : ℝ) ^ 2 / (n : ℝ)) :=
      (mul_le_mul_of_nonneg_left hsq_sum h1s_nonneg).trans
        (mul_le_of_le_one_left (by positivity) h1s_le1)
    have hterm2 : (1 / (s : ℝ)) *
        (∑ i : Fin n, ∑ j : Fin (P.numParts i), ((P.part i j).card : ℝ) ^ 2) ≤
        (γ ^ 2 / 4) * ((H.card : ℝ) ^ 2 / (n : ℝ)) := by
      have hs_inv : 1 / (s : ℝ) ≤ γ ^ 2 / 4 := by
        have hpos_s : (0 : ℝ) < (s : ℝ) := by positivity
        rw [div_le_div_iff₀ hpos_s (by norm_num : (0 : ℝ) < 4)]
        have hmul := mul_le_mul_of_nonneg_left hs_ge (sq_nonneg γ)
        rw [mul_div_cancel₀ _ (pow_ne_zero 2 hγ0.ne')] at hmul
        linarith
      exact (mul_le_mul_of_nonneg_left hsum_parts_sq (by positivity)).trans
        (mul_le_mul_of_nonneg_right hs_inv (by positivity))
    have hcard_r : (idxSet.card : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hcard_idx
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h2n_mul :
        (2 * (n : ℝ)) * (((H.card : ℝ) + (3 * γ ^ 2 / 4) * ((H.card : ℝ) ^ 2 / (n : ℝ))) +
          (γ ^ 2 / 4) * ((H.card : ℝ) ^ 2 / (n : ℝ))) =
        2 * (n : ℝ) * (H.card : ℝ) + 2 * γ ^ 2 * (H.card : ℝ) ^ 2 := by
      field_simp [hn_ne]; ring
    have h2nH : 2 * (n : ℝ) * (H.card : ℝ) ≤ (γ ^ 2 / 2) * (H.card : ℝ) ^ 2 := by
      have h1 : 4 * (n : ℝ) ≤ γ ^ 2 * (H.card : ℝ) := by
        have := (div_le_iff₀ (pow_pos hγ0 2)).mp hHcard
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg H.card)
      linarith
    calc (idxSet.card : ℝ) * ∑ p ∈ idxSet,
            ((1 - 1 / (s : ℝ)) *
                pseudoExpect D (fun x ↦ xorPoly (P.part p.1 p.2) b x ^ 2) +
              (1 / (s : ℝ)) * ((P.part p.1 p.2).card : ℝ) ^ 2)
        ≤ (2 * (n : ℝ)) * (((H.card : ℝ) + (3 * γ ^ 2 / 4) * ((H.card : ℝ) ^ 2 / (n : ℝ))) +
            (γ ^ 2 / 4) * ((H.card : ℝ) ^ 2 / (n : ℝ))) :=
          mul_le_mul hcard_r (by rw [hsum_rew]; exact add_le_add hterm1 hterm2) hsum_nn
            (by positivity)
      _ = 2 * (n : ℝ) * (H.card : ℝ) + 2 * γ ^ 2 * (H.card : ℝ) ^ 2 := h2n_mul
      _ ≤ (5 / 2 : ℝ) * γ ^ 2 * (H.card : ℝ) ^ 2 := by linarith
      _ ≤ (2 * γ * (H.card : ℝ)) ^ 2 := by nlinarith [sq_nonneg γ, sq_nonneg (H.card : ℝ)]
  have hpe_xor :
      pseudoExpect D (xorPoly H b) =
        ∑ p ∈ idxSet, pseudoExpect D (xorPoly (P.part p.1 p.2) b) := by
    rw [show xorPoly H b = fun x ↦ ∑ i : Fin n, ∑ j : Fin (P.numParts i),
        xorPoly (P.part i j) b x from funext fun x ↦ (P.sum_sum_xorPoly_parts b x).symm,
      pseudoExpect_sum]
    simp_rw [pseudoExpect_sum]
    simp [idxSet, Fintype.sum_sigma]
  calc |pseudoExpect D (xorPoly H b)|
      = |∑ p ∈ idxSet, pseudoExpect D (xorPoly (P.part p.1 p.2) b)| := by rw [hpe_xor]
    _ ≤ ∑ p ∈ idxSet, |pseudoExpect D (xorPoly (P.part p.1 p.2) b)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ idxSet, Real.sqrt ((1 - 1 / (s : ℝ)) *
            pseudoExpect D (fun x ↦ xorPoly (P.part p.1 p.2) b x ^ 2) +
          (1 / (s : ℝ)) * ((P.part p.1 p.2).card : ℝ) ^ 2) :=
        Finset.sum_le_sum fun p _ ↦ hstep_ij p
    _ ≤ Real.sqrt ((idxSet.card : ℝ) * ∑ p ∈ idxSet,
          ((1 - 1 / (s : ℝ)) *
              pseudoExpect D (fun x ↦ xorPoly (P.part p.1 p.2) b x ^ 2) +
            (1 / (s : ℝ)) * ((P.part p.1 p.2).card : ℝ) ^ 2)) :=
        sum_sqrt_le_sqrt_card_mul_sum idxSet _ (fun p _ ↦ hrad_nn p)
    _ ≤ Real.sqrt ((2 * γ * (H.card : ℝ)) ^ 2) := Real.sqrt_le_sqrt htotal
    _ = 2 * γ * (H.card : ℝ) := Real.sqrt_sq (by positivity)

/-! ### 4. Lemmas 4.10 & 4.11: Induced $2$-XOR Pullback and Refutation -/

/-- Lemma 4.10: an $R$-round Sherali–Adams upper bound on an
$f$-induced $2$-XOR instance $\phi$ pulls back to a $(k R)$-round Sherali–Adams upper bound on
the parent $k$-XOR instance $\psi$. -/
theorem induced_two_xor_to_orig {n k R : ℕ} {H : Finset (Fin k → Fin n)}
    (φ : InducedTwoXOR H) (b : (Fin k → Fin n) → ℝ) {B : ℝ}
    (hφ : ∀ D' : Ω[↥φ.vars] → ℝ, IsLocalPseudoDist R D' → |pseudoExpect D' (inducedPoly φ b)| ≤ B)
    {D : Ω[Fin n] → ℝ} (hD : IsLocalPseudoDist (k * R) D) :
    |pseudoExpect D (xorPoly H b)| ≤ B := by
  let L : ↥φ.vars → List (Fin n) := fun S ↦ S.1
  have hmap_eq : inducedAssign φ = listParityMap L := funext fun x ↦ funext fun S ↦ by
    have hsign : signVal (inducedAssign φ x S) = signVal (listParityMap L x S) := by
      rw [inducedAssign_apply, signVal_listParityBool, signVal_listParityMap]
      dsimp only [L]
      induction S.1 with
      | nil => simp
      | cons i l ih => simp [ih]
    cases h1 : inducedAssign φ x S <;> cases h2 : listParityMap L x S
    · rfl
    · rw [h1, h2, signVal_false, signVal_true] at hsign; norm_num at hsign
    · rw [h1, h2, signVal_true, signVal_false] at hsign; norm_num at hsign
    · rfl
  let D' : Ω[↥φ.vars] → ℝ := pushforwardPseudoDist (inducedAssign φ) D
  have hD' : IsLocalPseudoDist R D' := by
    dsimp only [D']
    rw [hmap_eq]
    exact hD.pushforward_listParityMap fun S ↦ φ.vars_length_le S.1 S.2
  have hpe : pseudoExpect D (xorPoly H b) = pseudoExpect D' (inducedPoly φ b) := by
    rw [pseudoExpect_pushforwardPseudoDist]
    congr 1; funext x
    exact (inducedPoly_inducedAssign_eq_xorPoly φ b x).symm
  rw [hpe]
  exact hφ D' hD'

/-- Sherali–Adams locality parameter $R = k \cdot R_{\mathrm{pos}}(A(\phi), \gamma)$ for
Lemma 4.11. -/
@[expose] def inducedRefutationRounds {n k : ℕ} {H : Finset (Fin k → Fin n)}
    (φ : InducedTwoXOR H) (b : (Fin k → Fin n) → ℝ)
    (keep : Finset ↥φ.vars) (γ : ℝ) : ℕ :=
  k * os19PosLocality (zeroPadSubmatrix keep (inducedAdjMatrix φ b)) γ

/-- Lemma 4.11: any $k$-XOR instance admitting an induced
$(\gamma, \delta)$-spectral certificate with $5 n^{-\delta} < 2 \gamma$ is certified to have
$|\tilde{\mathbb{E}}_D[\psi(x)]| \le 2 \gamma |\mathcal{H}|$ by `inducedRefutationRounds`
rounds of Sherali–Adams. -/
theorem refute_of_induced_spectral_certificate {n k : ℕ} {H : Finset (Fin k → Fin n)}
    {φ : InducedTwoXOR H} {b : (Fin k → Fin n) → ℝ} (hb : ∀ U ∈ H, |b U| ≤ 1)
    {γ δ : ℝ} (hγ0 : 0 < γ) {keep : Finset ↥φ.vars}
    (hcert : IsInducedSpectralCertificateAt φ b γ δ keep)
    (hδ : (5 / 2 : ℝ) * (n : ℝ) ^ (-δ) < γ)
    {D : Ω[Fin n] → ℝ} (hD : IsLocalPseudoDist (inducedRefutationRounds φ b keep γ) D) :
    |pseudoExpect D (xorPoly H b)| ≤ 2 * γ * (H.card : ℝ) := by
  let A' := inducedAdjMatrix φ b
  let A := zeroPadSubmatrix keep A'
  refine induced_two_xor_to_orig φ b (R := os19PosLocality A γ) (fun D' hD' ↦ ?_) hD
  have hA_symm : A.IsSymm := IsSymm_zeroPadSubmatrix keep (inducedAdjMatrix_isSymm φ b)
  have hρ : (5 / 2 : ℝ) * realMatrixSpectralRadius (normWalkMatrix A) < γ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((isInducedSpectralCertificateAt_def φ b γ δ keep).mp hcert).2 (by norm_num)) hδ
  have hD'2 : IsLocalPseudoDist 2 D' := hD'.of_le (two_le_os19PosLocality A hγ0)
  have hqf_A := os19_two_xor_refutation_allow_zero_rows hA_symm hρ hD'
  have hqf_diff : |pseudoExpect D' (fun y ↦ matrixQuadForm (A' - A) (boolSignVec y))| ≤
      γ * matrixL1Norm A' :=
    (abs_pseudoExpect_quadForm_le_matrixL1Norm (A' - A) hD'2).trans
      ((isInducedSpectralCertificateAt_def φ b γ δ keep).mp hcert).1
  have hL1_A : matrixL1Norm A ≤ matrixL1Norm A' := matrixL1Norm_zeroPadSubmatrix_le keep A'
  have hL1_A' : matrixL1Norm A' ≤ 2 * (H.card : ℝ) := matrixL1Norm_inducedAdjMatrix_le φ hb
  have hsplit : (fun y : Ω[↥φ.vars] ↦ matrixQuadForm A' (boolSignVec y)) =
      fun y ↦ matrixQuadForm A (boolSignVec y) + matrixQuadForm (A' - A) (boolSignVec y) :=
    funext fun y ↦ by
      simp_rw [matrixQuadForm_def, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
      ring
  have h2phi : (2 : ℝ) * |pseudoExpect D' (inducedPoly φ b)| ≤ 4 * γ * (H.card : ℝ) := by
    calc (2 : ℝ) * |pseudoExpect D' (inducedPoly φ b)|
        = |pseudoExpect D' (fun y ↦ 2 * inducedPoly φ b y)| := by
          rw [pseudoExpect_smul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ = |pseudoExpect D' (fun y ↦ matrixQuadForm A' (boolSignVec y))| := by
          dsimp only [A']; simp_rw [quadForm_inducedAdjMatrix]
      _ = |pseudoExpect D' (fun y ↦ matrixQuadForm A (boolSignVec y)) +
            pseudoExpect D' (fun y ↦ matrixQuadForm (A' - A) (boolSignVec y))| := by
          rw [hsplit, pseudoExpect_add]
      _ ≤ |pseudoExpect D' (fun y ↦ matrixQuadForm A (boolSignVec y))| +
            |pseudoExpect D' (fun y ↦ matrixQuadForm (A' - A) (boolSignVec y))| := abs_add_le _ _
      _ ≤ γ * matrixL1Norm A + γ * matrixL1Norm A' := add_le_add hqf_A hqf_diff
      _ ≤ γ * matrixL1Norm A' + γ * matrixL1Norm A' := by
          have := mul_le_mul_of_nonneg_left hL1_A hγ0.le; linarith
      _ = 2 * γ * matrixL1Norm A' := by ring
      _ ≤ 2 * γ * (2 * (H.card : ℝ)) := mul_le_mul_of_nonneg_left hL1_A' (by positivity)
      _ = 4 * γ * (H.card : ℝ) := by ring
  linarith

/-! ### 5. Explicit $n$-Independent Round Bounds ($R = O_{\gamma, \delta, k}(1)$) -/

/-- Explicit $n$-independent step-count bound for any integer matrix with $\ell_1$ norm at most
$2 n^{e}$ and walk spectral radius at most $n^{-\delta}$ whenever $5 / (2 \eta) \le n^{\delta / 2}$
and $n \ge 2$. -/
theorem os19StepCount_le_const_of_rpow {n e : ℕ} (hn : 2 ≤ n) {δ η : ℝ} (hδ0 : 0 < δ)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hscale : 5 / (2 * η) ≤ (n : ℝ) ^ (δ / 2)) :
    os19StepCount (1 / (2 * (n : ℝ) ^ e)) ((n : ℝ) ^ (-δ)) η ≤
      max 1 ⌈(1 / 4 : ℝ) * (Real.log (25 / (2 * η ^ 2)) / ((δ / 2) * Real.log 2) +
        2 * (e : ℝ) / δ)⌉₊ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlogn
  have h52 : 5 * (n : ℝ) ^ (-δ) / (2 * η) ≤ (n : ℝ) ^ (-δ / 2) := by
    have hsplit : (n : ℝ) ^ (-δ) = (n : ℝ) ^ (-δ / 2) * (n : ℝ) ^ (-δ / 2) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hinv : (5 / (2 * η)) * (n : ℝ) ^ (-δ / 2) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hn_pos.le (-δ / 2))
      rw [← Real.rpow_add hn_pos, show δ / 2 + -δ / 2 = 0 by ring, Real.rpow_zero] at hmul
      exact hmul
    calc 5 * (n : ℝ) ^ (-δ) / (2 * η)
        = ((5 / (2 * η)) * (n : ℝ) ^ (-δ / 2)) * (n : ℝ) ^ (-δ / 2) := by rw [hsplit]; ring
      _ ≤ 1 * (n : ℝ) ^ (-δ / 2) :=
          mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-δ / 2) := one_mul _
  have hden_le : Real.log (5 * (n : ℝ) ^ (-δ) / (2 * η)) ≤ -(δ / 2) * Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by positivity) h52
    rw [Real.log_rpow hn_pos] at h1
    linarith
  have hden_neg : -(δ / 2) * Real.log (n : ℝ) < 0 := by nlinarith
  have hnum_eq : 4 * η ^ 2 * (1 / (2 * (n : ℝ) ^ e)) / 25 = (2 * η ^ 2 / 25) * ((n : ℝ) ^ e)⁻¹ := by
    field_simp; ring
  have hnum_ge : Real.log (4 * η ^ 2 * (1 / (2 * (n : ℝ) ^ e)) / 25) =
      -Real.log (25 / (2 * η ^ 2)) - (e : ℝ) * Real.log (n : ℝ) := by
    rw [hnum_eq, Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow]
    have hinv2 : Real.log (2 * η ^ 2 / 25) = -Real.log (25 / (2 * η ^ 2)) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv2]; ring
  have hnum_neg : -Real.log (25 / (2 * η ^ 2)) - (e : ℝ) * Real.log (n : ℝ) < 0 := by
    have h25 : (1 : ℝ) < 25 / (2 * η ^ 2) := by
      rw [one_lt_div (by positivity)]
      have : η ^ 2 ≤ 1 := by nlinarith
      linarith
    have hlog25 : 0 < Real.log (25 / (2 * η ^ 2)) := Real.log_pos h25
    have he0 : 0 ≤ (e : ℝ) * Real.log (n : ℝ) := by positivity
    linarith
  have hratio :
      (1 / 4 : ℝ) * Real.log (4 * η ^ 2 * (1 / (2 * (n : ℝ) ^ e)) / 25) /
        Real.log (5 * (n : ℝ) ^ (-δ) / (2 * η)) ≤
      (1 / 4 : ℝ) * (Real.log (25 / (2 * η ^ 2)) / ((δ / 2) * Real.log 2) + 2 * (e : ℝ) / δ) := by
    rw [hnum_ge]
    have hrew1 :
        (1 / 4 : ℝ) * (-Real.log (25 / (2 * η ^ 2)) - (e : ℝ) * Real.log (n : ℝ)) /
          Real.log (5 * (n : ℝ) ^ (-δ) / (2 * η)) =
        ((1 / 4 : ℝ) * (Real.log (25 / (2 * η ^ 2)) + (e : ℝ) * Real.log (n : ℝ))) /
          (-Real.log (5 * (n : ℝ) ^ (-δ) / (2 * η))) := by
      have hne : Real.log (5 * (n : ℝ) ^ (-δ) / (2 * η)) ≠ 0 := (lt_of_le_of_lt hden_le hden_neg).ne
      field_simp [hne]; ring
    rw [hrew1]
    have hden_pos : 0 < (δ / 2) * Real.log (n : ℝ) := by positivity
    have hden_ge : (δ / 2) * Real.log (n : ℝ) ≤ -Real.log (5 * (n : ℝ) ^ (-δ) / (2 * η)) := by
      linarith
    have hstep1 :
        ((1 / 4 : ℝ) * (Real.log (25 / (2 * η ^ 2)) + (e : ℝ) * Real.log (n : ℝ))) /
          (-Real.log (5 * (n : ℝ) ^ (-δ) / (2 * η))) ≤
        ((1 / 4 : ℝ) * (Real.log (25 / (2 * η ^ 2)) + (e : ℝ) * Real.log (n : ℝ))) /
          ((δ / 2) * Real.log (n : ℝ)) :=
      div_le_div_of_nonneg_left (by linarith) hden_pos hden_ge
    have hstep2 :
        ((1 / 4 : ℝ) * (Real.log (25 / (2 * η ^ 2)) + (e : ℝ) * Real.log (n : ℝ))) /
          ((δ / 2) * Real.log (n : ℝ)) =
        (1 / 4 : ℝ) * (Real.log (25 / (2 * η ^ 2)) / ((δ / 2) * Real.log (n : ℝ)) +
          2 * (e : ℝ) / δ) := by
      field_simp [hlogn_pos.ne', hδ0.ne']
    have hlog25_nn : 0 ≤ Real.log (25 / (2 * η ^ 2)) := by
      have h25 : (1 : ℝ) ≤ 25 / (2 * η ^ 2) := by
        rw [one_le_div (by positivity)]
        have : η ^ 2 ≤ 1 := by nlinarith
        linarith
      exact Real.log_nonneg h25
    have hstep3 :
        Real.log (25 / (2 * η ^ 2)) / ((δ / 2) * Real.log (n : ℝ)) ≤
        Real.log (25 / (2 * η ^ 2)) / ((δ / 2) * Real.log 2) :=
      div_le_div_of_nonneg_left hlog25_nn (by positivity) (by gcongr)
    linarith
  exact max_le_max_left 1 (Nat.ceil_mono hratio)

/-- Explicit $n$-independent round bound for `os19PosLocality` on any symmetric integer matrix
with $\ell_1$ norm at most $2 n^e$ and spectral radius at most $n^{-\delta}$. -/
theorem os19PosLocality_le_const_of_int {α : Type*} [Fintype α] [DecidableEq α] {n e : ℕ}
    (hn : 2 ≤ n) {A : Matrix α α ℝ} (hA : A.IsSymm)
    (hAint : ∀ u v : α, ∃ z : ℤ, A u v = (z : ℝ)) {δ η : ℝ} (hδ0 : 0 < δ)
    (hL1 : matrixL1Norm A ≤ 2 * (n : ℝ) ^ e)
    (hρ : realMatrixSpectralRadius (normWalkMatrix A) ≤ (n : ℝ) ^ (-δ))
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hscale : 5 / (2 * η) ≤ (n : ℝ) ^ (δ / 2)) :
    let ℓ₀ := max 1 ⌈(1 / 4 : ℝ) * (Real.log (25 / (2 * η ^ 2)) / ((δ / 2) * Real.log 2) +
      2 * (e : ℝ) / δ)⌉₊
    os19PosLocality A η ≤ os19SampleCount η ℓ₀ * ℓ₀ + 2 := by
  intro ℓ₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hM : (1 : ℝ) ≤ 2 * (n : ℝ) ^ e := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ e := one_le_pow₀ (by linarith)
    linarith
  have hρ_ub : (5 / 2 : ℝ) * (n : ℝ) ^ (-δ) < η := by
    have hn_gt1 : (1 : ℝ) < (n : ℝ) ^ (δ / 2) :=
      Real.one_lt_rpow (by linarith) (by positivity)
    have hsplit : (n : ℝ) ^ (-δ) = (n : ℝ) ^ (-δ / 2) * (n : ℝ) ^ (-δ / 2) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hinv : (5 / (2 * η)) * (n : ℝ) ^ (-δ / 2) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hn_pos.le (-δ / 2))
      rw [← Real.rpow_add hn_pos, show δ / 2 + -δ / 2 = 0 by ring, Real.rpow_zero] at hmul
      exact hmul
    have hlt1 : (n : ℝ) ^ (-δ / 2) < 1 := by
      rw [show -δ / 2 = -(δ / 2) by ring, Real.rpow_neg hn_pos.le]
      exact inv_lt_one_of_one_lt₀ hn_gt1
    have h1 : (5 / (2 * η)) * (n : ℝ) ^ (-δ) < 1 := by
      calc (5 / (2 * η)) * (n : ℝ) ^ (-δ)
          = ((5 / (2 * η)) * (n : ℝ) ^ (-δ / 2)) * (n : ℝ) ^ (-δ / 2) := by rw [hsplit]; ring
        _ ≤ 1 * (n : ℝ) ^ (-δ / 2) :=
            mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (-δ / 2) := one_mul _
        _ < 1 := hlt1
    have h2 := mul_lt_mul_of_pos_right h1 hη0
    field_simp [hη0.ne'] at h2 ⊢
    linarith
  have hpos_le := os19PosLocality_le_of_int_bounds hA hAint hM hL1 hρ hη0 hη1 hρ_ub
  have hstep_le : os19StepCount (1 / (2 * (n : ℝ) ^ e)) ((n : ℝ) ^ (-δ)) η ≤ ℓ₀ :=
    os19StepCount_le_const_of_rpow hn hδ0 hη0 hη1 hscale
  have hsamp_le : os19SampleCount η (os19StepCount (1 / (2 * (n : ℝ) ^ e)) ((n : ℝ) ^ (-δ)) η) ≤
      os19SampleCount η ℓ₀ :=
    os19SampleCount_mono hη0 hη1 hstep_le
  exact hpos_le.trans (Nat.add_le_add_right (Nat.mul_le_mul hsamp_le hstep_le) 2)

end Papers.arxiv_2608_18048
