module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wang, Chi-Wang Shu, Qi Tang,
   "LGNO: A Local-Global Neural Operator for Hyperbolic Conservation Laws",
   arXiv:2606.18221 (v1), https://arxiv.org/abs/2606.18221. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Papers.arxiv_2606_18221.PhysicalLoss
public import Papers.arxiv_2606_18221.SpectralBranch

/-!
# High-Frequency Spectral Penalty, Discrete Parseval Bound, and Total Training Loss

Mathematical formalization of the high-frequency spectral penalty and combined supervised training
objective in Section 3.4 (`\eqref{eq:high_freq_loss}` and `\eqref{eq:total_training_loss}`) of Hao
Wang, Chi-Wang Shu, and Qi Tang, *LGNO: A Local--Global Neural Operator for Hyperbolic Conservation
Laws* (`arXiv:2606.18221v2`), verified under standard Lean axioms:

1. **Channelwise 1D discrete Fourier transform and high-frequency spectral penalty**: channelwise
   DFT `dftField` via `ZMod.dft` and `realToComplex`, squared Euclidean mode amplitudes
   `modeNormSq`, frequency cutoff `highFreqCutoff` ($k_0 = \lfloor \kappa K \rfloor$), and
   high-frequency spectral penalty `highFreqLoss` with non-negativity, symmetry, and exact-zero
   mode characterization.
2. **Conjugate symmetry and discrete Parseval / `rfft` bounds**: Hermitian conjugate symmetry
   `dftField_neg` and `modeNormSq_dftField_neg` for real fields, exact discrete Parseval identity
   `sum_modeNormSq_dftField` derived from `ZMod.sum_norm_dft_sq_eq`
   (`PaperLib.Analysis.Fourier.CyclicPlancherel`), sharp Parseval upper bound
   `highFreqLoss_le_mul_sum_sq`, and one-sided real-FFT specialization
   `highFreqLoss_le_mul_sum_sq_of_rfft`.
3. **Complementary `ZMod 4` separation witnesses**: explicit DC (`constFieldZMod4`), smooth
   fundamental cosine (`smoothCosZMod4`), and oscillatory Nyquist (`nyquistFieldZMod4`) fields with
   identical positive `physLoss = 1`, where only the Nyquist oscillatory error activates
   `highFreqLoss > 0` (`exists_complementary_physLoss_highFreqLoss`).
4. **Total training objective (`totalLoss`)**: non-negativity, definiteness (`totalLoss = 0` iff
   `uHat = u`), global minimality `isMinOn_totalLoss_self`, and strict preference for smooth states
   over Nyquist oscillations.

## Main declarations

- `Papers.arxiv_2606_18221.dftField`,
  `Papers.arxiv_2606_18221.dftField_eq_zero_iff`,
  `Papers.arxiv_2606_18221.modeNormSq`,
  `Papers.arxiv_2606_18221.modeNormSq_one_eq_norm_sq`,
  `Papers.arxiv_2606_18221.modeNormSq_nonneg`,
  `Papers.arxiv_2606_18221.modeNormSq_eq_zero_iff`,
  `Papers.arxiv_2606_18221.highFreqCutoff`,
  `Papers.arxiv_2606_18221.highFreqCutoff_lt`,
  `Papers.arxiv_2606_18221.sub_highFreqCutoff_pos`,
  `Papers.arxiv_2606_18221.cast_sub_highFreqCutoff_pos`,
  `Papers.arxiv_2606_18221.highFreqLoss`,
  `Papers.arxiv_2606_18221.highFreqLoss_self`,
  `Papers.arxiv_2606_18221.highFreqLoss_comm`,
  `Papers.arxiv_2606_18221.highFreqLoss_nonneg`,
  `Papers.arxiv_2606_18221.highFreqLoss_eq_zero_iff`.
- `Papers.arxiv_2606_18221.dftField_neg`,
  `Papers.arxiv_2606_18221.modeNormSq_dftField_neg`,
  `Papers.arxiv_2606_18221.sum_modeNormSq_dftField`,
  `Papers.arxiv_2606_18221.highFreqLoss_le_mul_sum_sq`,
  `Papers.arxiv_2606_18221.highFreqLoss_le_mul_sum_sq_of_rfft`.
- `Papers.arxiv_2606_18221.constFieldZMod4`,
  `Papers.arxiv_2606_18221.smoothCosZMod4`,
  `Papers.arxiv_2606_18221.nyquistFieldZMod4`,
  `Papers.arxiv_2606_18221.highFreqCutoff_three_quarters_three`,
  `Papers.arxiv_2606_18221.physLoss_constFieldZMod4`,
  `Papers.arxiv_2606_18221.physLoss_smoothCosZMod4`,
  `Papers.arxiv_2606_18221.physLoss_nyquistFieldZMod4`,
  `Papers.arxiv_2606_18221.highFreqLoss_constFieldZMod4`,
  `Papers.arxiv_2606_18221.dftField_smoothCosZMod4_one`,
  `Papers.arxiv_2606_18221.dftField_smoothCosZMod4_two`,
  `Papers.arxiv_2606_18221.highFreqLoss_smoothCosZMod4`,
  `Papers.arxiv_2606_18221.highFreqLoss_nyquistFieldZMod4`,
  `Papers.arxiv_2606_18221.exists_complementary_physLoss_highFreqLoss`.
- `Papers.arxiv_2606_18221.totalLoss`,
  `Papers.arxiv_2606_18221.totalLoss_self`,
  `Papers.arxiv_2606_18221.totalLoss_nonneg`,
  `Papers.arxiv_2606_18221.totalLoss_eq_zero_iff`,
  `Papers.arxiv_2606_18221.totalLoss_eq_zero_iff_of_pos`,
  `Papers.arxiv_2606_18221.isMinOn_totalLoss_self`,
  `Papers.arxiv_2606_18221.totalLoss_pos_of_ne`,
  `Papers.arxiv_2606_18221.totalLoss_constFieldZMod4_lt_nyquistFieldZMod4`,
  `Papers.arxiv_2606_18221.totalLoss_smoothCosZMod4_lt_nyquistFieldZMod4`.

## Source correspondence

- `secs/methods.tex`, Section 3.4:
  - `\eqref{eq:high_freq_loss}` (`\label{eq:high_freq_loss}`, lines 333–344): `dftField`,
    `modeNormSq`, `highFreqCutoff`, `highFreqLoss`, `dftField_neg`, `modeNormSq_dftField_neg`,
    `sum_modeNormSq_dftField`, `highFreqLoss_le_mul_sum_sq`, `highFreqLoss_le_mul_sum_sq_of_rfft`,
    `constFieldZMod4`, `smoothCosZMod4`, `nyquistFieldZMod4`,
    `exists_complementary_physLoss_highFreqLoss`.
  - `\eqref{eq:total_training_loss}` (`\label{eq:total_training_loss}`, lines 345–353): `totalLoss`,
    `totalLoss_self`, `totalLoss_nonneg`, `totalLoss_eq_zero_iff`, `totalLoss_eq_zero_iff_of_pos`,
    `isMinOn_totalLoss_self`, `totalLoss_pos_of_ne`,
    `totalLoss_constFieldZMod4_lt_nyquistFieldZMod4`,
    `totalLoss_smoothCosZMod4_lt_nyquistFieldZMod4`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18221

/-! ### 1. Channelwise 1D Discrete Fourier Transform and High-Frequency Spectral Penalty -/

section SpectralDefs

/-- Discrete Fourier transform of a real `d`-component field on `ZMod N`, obtained by applying
`ZMod.dft` to `realToComplex v`. -/
noncomputable def dftField {N d : ℕ} [NeZero N] (v : ZMod N → Fin d → ℝ) :
    ZMod N → Fin d → ℂ :=
  ZMod.dft (realToComplex v)

theorem dftField_def {N d : ℕ} [NeZero N] (v : ZMod N → Fin d → ℝ) :
    dftField v = ZMod.dft (realToComplex v) := by rfl

/-- Componentwise Fourier-sum formula for `dftField v k m`. -/
theorem dftField_apply {N d : ℕ} [NeZero N] (v : ZMod N → Fin d → ℝ) (k : ZMod N) (m : Fin d) :
    dftField v k m = ∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) * (v j m : ℂ) := by
  rw [dftField_def, ZMod.dft_apply, Finset.sum_apply]; simp [realToComplex_apply, smul_eq_mul]

@[simp, grind =]
theorem dftField_zero {N d : ℕ} [NeZero N] : dftField (0 : ZMod N → Fin d → ℝ) = 0 := by
  rw [dftField_def, realToComplex_zero, map_zero]

@[simp, grind =]
theorem dftField_const_zero {N d : ℕ} [NeZero N] :
    dftField (fun (_ : ZMod N) (_ : Fin d) ↦ (0 : ℝ)) = 0 := by
  rw [dftField_def, realToComplex_const_zero, map_zero]

/-- Linearity of `dftField` under pointwise addition. -/
theorem dftField_add {N d : ℕ} [NeZero N] (u v : ZMod N → Fin d → ℝ) :
    dftField (fun j m ↦ u j m + v j m) = dftField u + dftField v := by
  rw [dftField_def, dftField_def, dftField_def, realToComplex_add, map_add]

/-- Linearity of `dftField` under pointwise subtraction. -/
theorem dftField_sub {N d : ℕ} [NeZero N] (u v : ZMod N → Fin d → ℝ) :
    dftField (fun j m ↦ u j m - v j m) = dftField u - dftField v := by
  rw [dftField_def, dftField_def, dftField_def, realToComplex_sub, map_sub]

/-- `dftField v` vanishes at all Fourier modes if and only if `v = 0`. -/
@[simp, grind =]
theorem dftField_eq_zero_iff {N d : ℕ} [NeZero N] {v : ZMod N → Fin d → ℝ} :
    dftField v = 0 ↔ v = 0 := by
  rw [dftField_def, LinearEquiv.map_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, realToComplex_zero]⟩
  ext j m
  have hm := congrFun (congrFun h j) m
  simp only [realToComplex_apply, Pi.zero_apply, Complex.ofReal_eq_zero] at hm
  exact hm

/-- Squared Euclidean norm $\sum_{m = 1}^d |w_m|^2$ of a `d`-component complex Fourier mode vector
`w : Fin d → ℂ`. -/
def modeNormSq {d : ℕ} (w : Fin d → ℂ) : ℝ :=
  ∑ m : Fin d, Complex.normSq (w m)

theorem modeNormSq_def {d : ℕ} (w : Fin d → ℂ) :
    modeNormSq w = ∑ m : Fin d, Complex.normSq (w m) := by rfl

@[grind =]
theorem modeNormSq_apply {d : ℕ} (w : Fin d → ℂ) :
    modeNormSq w = ∑ m : Fin d, Complex.normSq (w m) := by rfl

@[simp, grind =]
theorem modeNormSq_zero {d : ℕ} : modeNormSq (0 : Fin d → ℂ) = 0 := by
  simp [modeNormSq_def]

@[simp]
theorem modeNormSq_neg {d : ℕ} (w : Fin d → ℂ) : modeNormSq (-w) = modeNormSq w := by
  simp [modeNormSq_def]

/-- In the scalar case (`d = 1`), `modeNormSq w` reduces to `‖w 0‖ ^ 2`. -/
theorem modeNormSq_one_eq_norm_sq (w : Fin 1 → ℂ) : modeNormSq w = ‖w 0‖ ^ 2 := by
  rw [modeNormSq_def, Fin.sum_univ_one, Complex.normSq_eq_norm_sq]

/-- Non-negativity of `modeNormSq`. -/
theorem modeNormSq_nonneg {d : ℕ} (w : Fin d → ℂ) : 0 ≤ modeNormSq w :=
  Finset.sum_nonneg fun m _ ↦ Complex.normSq_nonneg (w m)

/-- `modeNormSq w = 0` if and only if every component of `w` vanishes. -/
@[simp, grind =]
theorem modeNormSq_eq_zero_iff {d : ℕ} {w : Fin d → ℂ} : modeNormSq w = 0 ↔ w = 0 := by
  rw [modeNormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ Complex.normSq_nonneg (w m)]
  simp only [Finset.mem_univ, Complex.normSq_eq_zero, forall_const]
  exact ⟨fun h ↦ funext h, fun h m ↦ congrFun h m⟩

/-- High-frequency mode cutoff index $k_0 = \lfloor \kappa K \rfloor$ for cutoff fraction `κ` and
retained mode count `K`. -/
noncomputable def highFreqCutoff (κ : ℝ) (K : ℕ) : ℕ :=
  ⌊κ * (K : ℝ)⌋₊

theorem highFreqCutoff_def (κ : ℝ) (K : ℕ) : highFreqCutoff κ K = ⌊κ * (K : ℝ)⌋₊ := by rfl

/-- Non-degeneracy guard for `highFreqCutoff`: when `0 < K` and `0 ≤ κ < 1`, the cutoff index
`⌊κ * K⌋₊` is strictly less than `K`. -/
theorem highFreqCutoff_lt {κ : ℝ} {K : ℕ} (hK : 0 < K) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    highFreqCutoff κ K < K := by
  rw [highFreqCutoff_def]
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  exact (Nat.floor_lt (mul_nonneg hκ0 hKR.le)).mpr (by nlinarith)

/-- For `0 < K` and `0 ≤ κ < 1`, the number of penalized high-frequency modes
`K - highFreqCutoff κ K` is strictly positive. -/
theorem sub_highFreqCutoff_pos {κ : ℝ} {K : ℕ} (hK : 0 < K) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    0 < K - highFreqCutoff κ K :=
  Nat.sub_pos_of_lt (highFreqCutoff_lt hK hκ0 hκ1)

/-- Real-cast positivity of `K - highFreqCutoff κ K` for `0 < K` and `0 ≤ κ < 1`. -/
theorem cast_sub_highFreqCutoff_pos {κ : ℝ} {K : ℕ} (hK : 0 < K) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    0 < (K : ℝ) - (highFreqCutoff κ K : ℝ) :=
  sub_pos.mpr (Nat.cast_lt.mpr (highFreqCutoff_lt hK hκ0 hκ1))

/-- High-frequency spectral penalty on a `ZMod N` spatial grid with `K` retained Fourier modes,
averaging the squared Euclidean Fourier mode norms of the prediction error `uHat - u` over modes
`k ∈ [⌊κ * K⌋₊, K - 1]`. -/
noncomputable def highFreqLoss {N d : ℕ} [NeZero N] (K : ℕ) (κ : ℝ)
    (uHat u : ZMod N → Fin d → ℝ) : ℝ :=
  let k0 := highFreqCutoff κ K
  ((K - k0 : ℕ) : ℝ)⁻¹ *
    ∑ k ∈ Finset.Ico k0 K, modeNormSq (dftField (fun j m ↦ uHat j m - u j m) (k : ZMod N))

theorem highFreqLoss_def {N d : ℕ} [NeZero N] (K : ℕ) (κ : ℝ)
    (uHat u : ZMod N → Fin d → ℝ) :
    highFreqLoss K κ uHat u =
      ((K - highFreqCutoff κ K : ℕ) : ℝ)⁻¹ *
        ∑ k ∈ Finset.Ico (highFreqCutoff κ K) K,
          modeNormSq (dftField (fun j m ↦ uHat j m - u j m) (k : ZMod N)) := by rfl

/-- `highFreqLoss` vanishes on identical predicted and reference states. -/
@[simp, grind =]
theorem highFreqLoss_self {N d : ℕ} [NeZero N] (K : ℕ) (κ : ℝ) (u : ZMod N → Fin d → ℝ) :
    highFreqLoss K κ u u = 0 := by
  simp [highFreqLoss_def]

/-- Symmetry of `highFreqLoss` in the predicted and reference states. -/
theorem highFreqLoss_comm {N d : ℕ} [NeZero N] (K : ℕ) (κ : ℝ)
    (uHat u : ZMod N → Fin d → ℝ) :
    highFreqLoss K κ uHat u = highFreqLoss K κ u uHat := by
  rw [highFreqLoss_def, highFreqLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dftField_sub uHat u, dftField_sub u uHat, Pi.sub_apply, Pi.sub_apply,
    ← neg_sub (dftField u (k : ZMod N)), modeNormSq_neg]

/-- Non-negativity of `highFreqLoss`. -/
theorem highFreqLoss_nonneg {N d : ℕ} [NeZero N] (K : ℕ) (κ : ℝ)
    (uHat u : ZMod N → Fin d → ℝ) :
    0 ≤ highFreqLoss K κ uHat u :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ modeNormSq_nonneg _)

/-- Exact-zero characterization of `highFreqLoss` for `0 < K` and `0 ≤ κ < 1`:
`highFreqLoss K κ uHat u = 0` if and only if every retained high-frequency Fourier mode
`k ∈ [⌊κ * K⌋₊, K - 1]` of the prediction error `uHat - u` vanishes. -/
theorem highFreqLoss_eq_zero_iff {N d : ℕ} [NeZero N] {K : ℕ} (hK : 0 < K)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (uHat u : ZMod N → Fin d → ℝ) :
    highFreqLoss K κ uHat u = 0 ↔
      ∀ k ∈ Finset.Ico (highFreqCutoff κ K) K,
        dftField (fun j m ↦ uHat j m - u j m) (k : ZMod N) = 0 := by
  have hpos : (0 : ℝ) < ((K - highFreqCutoff κ K : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (sub_highFreqCutoff_pos hK hκ0 hκ1)
  rw [highFreqLoss_def, mul_eq_zero, or_iff_right (inv_ne_zero hpos.ne'),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ modeNormSq_nonneg _]
  simp only [modeNormSq_eq_zero_iff]

end SpectralDefs

/-! ### 2. Conjugate Symmetry and Discrete Parseval Identity on `ZMod N` -/

section Parseval

private lemma star_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj (ZMod.toCircle x)).symm

/-- Hermitian conjugate symmetry of the discrete Fourier transform on real-valued fields:
evaluating `dftField e` at negated mode `-k` yields the complex conjugate of mode `k`. -/
theorem dftField_neg {N d : ℕ} [NeZero N] (e : ZMod N → Fin d → ℝ) (k : ZMod N) (m : Fin d) :
    dftField e (-k) m = (starRingEnd ℂ) (dftField e k m) := by
  rw [dftField_apply, dftField_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, star_stdAddChar, Complex.conj_ofReal]
  congr 2; ring

/-- Hermitian symmetry of Euclidean Fourier mode norms on real-valued signals: mode `-k` carries
identical spectral energy to mode `k`, motivating one-sided `rfft` retained mode counts
`K ≤ N / 2 + 1`. -/
theorem modeNormSq_dftField_neg {N d : ℕ} [NeZero N] (e : ZMod N → Fin d → ℝ) (k : ZMod N) :
    modeNormSq (dftField e (-k)) = modeNormSq (dftField e k) := by
  rw [modeNormSq_def, modeNormSq_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [dftField_neg, Complex.normSq_conj]

/-- Discrete Parseval / Plancherel identity on `ZMod N` derived from `ZMod.sum_norm_dft_sq_eq`: the
total squared Euclidean Fourier norm across all modes `k : ZMod N` equals `N` times the discrete
physical-space $L^2$ norm squared of `e`. -/
theorem sum_modeNormSq_dftField {N d : ℕ} [NeZero N] (e : ZMod N → Fin d → ℝ) :
    (∑ k : ZMod N, modeNormSq (dftField e k)) =
      (N : ℝ) * ∑ j : ZMod N, ∑ m : Fin d, (e j m) ^ 2 := by
  simp only [modeNormSq_def]
  rw [Finset.sum_comm]
  have hcomp (m : Fin d) :
      (∑ k : ZMod N, Complex.normSq (dftField e k m)) =
        (N : ℝ) * ∑ j : ZMod N, (e j m) ^ 2 := by
    have hproj (k : ZMod N) : dftField e k m = ZMod.dft (fun j ↦ (e j m : ℂ)) k := by
      rw [dftField_apply, ZMod.dft_apply]; simp [smul_eq_mul]
    simp_rw [hproj, Complex.normSq_eq_norm_sq]
    rw [ZMod.sum_norm_dft_sq_eq (fun j ↦ (e j m : ℂ))]
    simp [Complex.norm_real, sq_abs]
  simp_rw [hcomp, ← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Sharp discrete Parseval upper bound on `highFreqLoss`: for `0 < K ≤ N` and `0 ≤ κ < 1`, the
high-frequency spectral penalty on `ZMod N` is bounded above by `(N / (K - ⌊κ * K⌋₊))` times the
discrete $L^2$ error energy `∑ j, ∑ m, (uHat j m - u j m) ^ 2`. -/
theorem highFreqLoss_le_mul_sum_sq {N d : ℕ} [NeZero N] {K : ℕ} (hK : 0 < K) (hKN : K ≤ N)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (uHat u : ZMod N → Fin d → ℝ) :
    highFreqLoss K κ uHat u ≤
      ((N : ℝ) / ((K - highFreqCutoff κ K : ℕ) : ℝ)) *
        ∑ j : ZMod N, ∑ m : Fin d, (uHat j m - u j m) ^ 2 := by
  set k0 := highFreqCutoff κ K
  set e : ZMod N → Fin d → ℝ := fun j m ↦ uHat j m - u j m
  have hpos : (0 : ℝ) < ((K - k0 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (sub_highFreqCutoff_pos hK hκ0 hκ1)
  have hinj : Set.InjOn (fun k : ℕ ↦ (k : ZMod N)) (Finset.Ico k0 K : Set ℕ) := by
    intro a ha b hb hab
    have haN : a < N := lt_of_lt_of_le (Finset.mem_Ico.mp ha).2 hKN
    have hbN : b < N := lt_of_lt_of_le (Finset.mem_Ico.mp hb).2 hKN
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt haN, ZMod.val_natCast_of_lt hbN] at hval
  have hsub :
      (∑ k ∈ Finset.Ico k0 K, modeNormSq (dftField e (k : ZMod N))) ≤
        ∑ x : ZMod N, modeNormSq (dftField e x) := by
    rw [← Finset.sum_image (f := fun x : ZMod N ↦ modeNormSq (dftField e x)) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun x _ _ ↦ modeNormSq_nonneg _
  rw [highFreqLoss_def, inv_mul_le_iff₀ hpos]
  calc (∑ k ∈ Finset.Ico k0 K, modeNormSq (dftField e (k : ZMod N)))
      ≤ ∑ x : ZMod N, modeNormSq (dftField e x) := hsub
    _ = (N : ℝ) * ∑ j : ZMod N, ∑ m : Fin d, (e j m) ^ 2 := sum_modeNormSq_dftField e
    _ = ((K - k0 : ℕ) : ℝ) *
          (((N : ℝ) / ((K - k0 : ℕ) : ℝ)) * ∑ j : ZMod N, ∑ m : Fin d, (e j m) ^ 2) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hpos.ne']

/-- One-sided real-FFT (`rfft`) specialization of `highFreqLoss_le_mul_sum_sq`: for `2 ≤ N`,
`0 < K ≤ N / 2 + 1`, and `0 ≤ κ < 1`, the retained non-aliased Fourier modes inject into `ZMod N`
and satisfy the discrete Parseval $L^2$ upper bound. -/
theorem highFreqLoss_le_mul_sum_sq_of_rfft {N d : ℕ} [NeZero N] {K : ℕ} (hK : 0 < K)
    (hKN : K ≤ N / 2 + 1) (hN2 : 2 ≤ N) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (uHat u : ZMod N → Fin d → ℝ) :
    highFreqLoss K κ uHat u ≤
      ((N : ℝ) / ((K - highFreqCutoff κ K : ℕ) : ℝ)) *
        ∑ j : ZMod N, ∑ m : Fin d, (uHat j m - u j m) ^ 2 :=
  highFreqLoss_le_mul_sum_sq hK (by omega) hκ0 hκ1 uHat u

end Parseval

/-! ### 3. Complementary DC, Smooth-Cosine, and Nyquist Witnesses on `ZMod 4` -/

section Witnesses

/-- Constant (`k = 0` DC mode) unit scalar field on `ZMod 4`. -/
def constFieldZMod4 : ZMod 4 → Fin 1 → ℝ :=
  fun _ _ ↦ 1

theorem constFieldZMod4_def : constFieldZMod4 = fun _ _ ↦ (1 : ℝ) := by rfl

@[simp, grind =]
theorem constFieldZMod4_apply (j : ZMod 4) (m : Fin 1) : constFieldZMod4 j m = 1 := by rfl

/-- Fundamental smooth cosine (`k = 1` mode, $j \mapsto 2 \cos(\pi j / 2)$) scalar field on
`ZMod 4`, taking values `(2, 0, -2, 0)` across `j = (0, 1, 2, 3)`. -/
def smoothCosZMod4 : ZMod 4 → Fin 1 → ℝ :=
  fun j _ ↦ if j.val = 0 then 2 else if j.val = 2 then -2 else 0

theorem smoothCosZMod4_def :
    smoothCosZMod4 =
      fun (j : ZMod 4) (_ : Fin 1) ↦ if j.val = 0 then (2 : ℝ) else if j.val = 2 then -2 else 0 :=
  by rfl

@[simp, grind =]
theorem smoothCosZMod4_apply (j : ZMod 4) (m : Fin 1) :
    smoothCosZMod4 j m = if j.val = 0 then 2 else if j.val = 2 then -2 else 0 := by rfl

/-- Oscillatory Nyquist (`k = 2` mode) alternating scalar field `(-1) ^ j.val` on `ZMod 4`. -/
def nyquistFieldZMod4 : ZMod 4 → Fin 1 → ℝ :=
  fun j _ ↦ (-1 : ℝ) ^ j.val

theorem nyquistFieldZMod4_def :
    nyquistFieldZMod4 = fun (j : ZMod 4) (_ : Fin 1) ↦ (-1 : ℝ) ^ j.val := by rfl

@[simp, grind =]
theorem nyquistFieldZMod4_apply (j : ZMod 4) (m : Fin 1) :
    nyquistFieldZMod4 j m = (-1 : ℝ) ^ j.val := by rfl

/-- For the one-sided `rfft` retained mode count `K = 3 = 4 / 2 + 1` on `ZMod 4` and cutoff
fraction `κ = 3 / 4`, the high-frequency cutoff index is `k₀ = ⌊(3 / 4) * 3⌋₊ = 2`, isolating the
Nyquist mode `k = 2`. -/
theorem highFreqCutoff_three_quarters_three : highFreqCutoff (3 / 4) 3 = 2 := by
  rw [highFreqCutoff_def]
  exact (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩

private lemma val_zmod4 :
    ZMod.val (0 : ZMod 4) = 0 ∧ ZMod.val (1 : ZMod 4) = 1 ∧
      ZMod.val (2 : ZMod 4) = 2 ∧ ZMod.val (3 : ZMod 4) = 3 := by
  decide

private lemma sum_zmod4 {M : Type*} [AddCommMonoid M] (f : ZMod 4 → M) :
    (∑ j : ZMod 4, f j) = f 0 + f 1 + f 2 + f 3 := by
  have hu : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

private lemma stdAddChar_two_zmod4 : ZMod.stdAddChar (2 : ZMod 4) = -1 := by
  have hsq : ZMod.stdAddChar (2 : ZMod 4) ^ 2 = 1 := by
    rw [sq, ← AddChar.map_add_eq_mul]
    have h22 : (2 : ZMod 4) + 2 = 0 := by decide
    rw [h22, AddChar.map_zero_eq_one]
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exfalso
    rw [← (ZMod.stdAddChar (N := 4)).map_zero_eq_one] at h1
    have h20 : (2 : ZMod 4) = 0 := ZMod.injective_stdAddChar h1
    exact (by decide : (2 : ZMod 4) ≠ 0) h20
  · exact hm1

/-- `constFieldZMod4` is strictly nonzero. -/
theorem constFieldZMod4_ne_zero : constFieldZMod4 ≠ 0 := by
  intro h
  have h0 : constFieldZMod4 0 0 = 0 := congrFun (congrFun h 0) 0
  norm_num at h0

/-- `smoothCosZMod4` is strictly nonzero. -/
theorem smoothCosZMod4_ne_zero : smoothCosZMod4 ≠ 0 := by
  intro h
  have h0 : smoothCosZMod4 0 0 = 0 := congrFun (congrFun h 0) 0
  simp [val_zmod4.1] at h0

/-- `smoothCosZMod4` is non-constant (`smoothCosZMod4 ≠ constFieldZMod4`). -/
theorem smoothCosZMod4_ne_constFieldZMod4 : smoothCosZMod4 ≠ constFieldZMod4 := by
  intro h
  have h0 : smoothCosZMod4 0 0 = constFieldZMod4 0 0 := congrFun (congrFun h 0) 0
  simp [val_zmod4.1] at h0

/-- `nyquistFieldZMod4` is strictly nonzero. -/
theorem nyquistFieldZMod4_ne_zero : nyquistFieldZMod4 ≠ 0 := by
  intro h
  have h0 : nyquistFieldZMod4 0 0 = 0 := congrFun (congrFun h 0) 0
  simp [val_zmod4.1] at h0

/-- On `ZMod 4`, the constant field `constFieldZMod4` has unit physical-space loss `physLoss = 1`
relative to `0` for every `ε`. -/
theorem physLoss_constFieldZMod4 (ε : ℝ) : physLoss ε constFieldZMod4 0 = 1 := by
  rw [physLoss_one_eq_meanAbsError, NeuralNetwork.meanAbsError_def]
  simp only [constFieldZMod4_apply, Pi.zero_apply, sub_zero, abs_one, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  norm_num

/-- On `ZMod 4`, the fundamental smooth cosine field `smoothCosZMod4` has unit physical-space loss
`physLoss = 1` relative to `0` for every `ε`. -/
theorem physLoss_smoothCosZMod4 (ε : ℝ) : physLoss ε smoothCosZMod4 0 = 1 := by
  rw [physLoss_one_eq_meanAbsError, NeuralNetwork.meanAbsError_def]
  have hsum : (∑ x : ZMod 4, |smoothCosZMod4 x 0 - 0|) = 4 := by
    rcases val_zmod4 with ⟨hv0, hv1, hv2, hv3⟩
    rw [sum_zmod4]
    simp only [smoothCosZMod4_apply, hv0, hv1, hv2, hv3, sub_zero]
    norm_num
  simp only [Pi.zero_apply, hsum, Fintype.card_eq_nat_card, Nat.card_zmod]
  norm_num

/-- On `ZMod 4`, the Nyquist oscillatory field `nyquistFieldZMod4` also has unit physical-space
loss `physLoss = 1` relative to `0` for every `ε`. -/
theorem physLoss_nyquistFieldZMod4 (ε : ℝ) : physLoss ε nyquistFieldZMod4 0 = 1 := by
  rw [physLoss_one_eq_meanAbsError, NeuralNetwork.meanAbsError_def]
  have h1 (j : ZMod 4) : |nyquistFieldZMod4 j 0 - (0 : ZMod 4 → Fin 1 → ℝ) j 0| = 1 := by
    simp
  simp only [h1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  norm_num

/-- On `ZMod 4` with one-sided retained mode count `K = 3` and cutoff fraction `κ = 3 / 4`
(`k₀ = 2`), the nonzero DC error `constFieldZMod4` has identically zero `highFreqLoss`. -/
theorem highFreqLoss_constFieldZMod4 : highFreqLoss 3 (3 / 4) constFieldZMod4 0 = 0 := by
  refine (highFreqLoss_eq_zero_iff (by norm_num) (by norm_num) (by norm_num)
    constFieldZMod4 0).mpr ?_
  rw [highFreqCutoff_three_quarters_three]
  intro k hk
  have hk2 : k = 2 := by
    rcases Finset.mem_Ico.mp hk with ⟨hk_lo, hk_hi⟩
    omega
  subst hk2
  ext m
  fin_cases m
  have hsub : (fun j m ↦ constFieldZMod4 j m - (0 : ZMod 4 → Fin 1 → ℝ) j m) =
      constFieldZMod4 := by
    ext j c; simp
  rw [hsub, dftField_apply]
  simp only [constFieldZMod4_apply, Complex.ofReal_one, mul_one, Pi.zero_apply, Nat.cast_ofNat]
  have h : (∑ j : ZMod 4, ZMod.stdAddChar (-(j * (2 : ZMod 4)))) =
      ∑ j : ZMod 4, (ZMod.stdAddCharHom (-(2 : ZMod 4))) j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [ZMod.stdAddCharHom_apply]; congr 1; ring
  have hne : ZMod.stdAddCharHom (-(2 : ZMod 4)) ≠ 0 := fun h0 ↦
    (by decide : -(2 : ZMod 4) ≠ 0)
      (ZMod.stdAddCharHom_injective (h0.trans ZMod.stdAddCharHom_zero.symm))
  rw [h, AddChar.sum_eq_zero_of_ne_one hne]

private lemma dftField_zmod4_apply (v : ZMod 4 → Fin 1 → ℝ) (k : ZMod 4) :
    dftField v k 0 =
      (v 0 0 : ℂ) + ZMod.stdAddChar (-k) * (v 1 0 : ℂ) +
        ZMod.stdAddChar (-(2 * k)) * (v 2 0 : ℂ) +
        ZMod.stdAddChar (-(3 * k)) * (v 3 0 : ℂ) := by
  rw [dftField_apply, sum_zmod4]
  simp

/-- `smoothCosZMod4` carries nonzero Fourier amplitude `4` at fundamental smooth wavenumber
`k = 1`. -/
theorem dftField_smoothCosZMod4_one : dftField smoothCosZMod4 (1 : ZMod 4) 0 = 4 := by
  rcases val_zmod4 with ⟨hv0, hv1, hv2, hv3⟩
  have hc2 : -((2 : ZMod 4) * 1) = (2 : ZMod 4) := by decide
  rw [dftField_zmod4_apply]
  simp only [smoothCosZMod4_apply, hv0, hv1, hv2, hv3, hc2, stdAddChar_two_zmod4]
  norm_num

/-- `smoothCosZMod4` has zero Fourier amplitude at Nyquist wavenumber `k = 2`. -/
theorem dftField_smoothCosZMod4_two : dftField smoothCosZMod4 (2 : ZMod 4) 0 = 0 := by
  rcases val_zmod4 with ⟨hv0, hv1, hv2, hv3⟩
  have hc2 : -((2 : ZMod 4) * 2) = (0 : ZMod 4) := by decide
  rw [dftField_zmod4_apply]
  simp only [smoothCosZMod4_apply, hv0, hv1, hv2, hv3, hc2, AddChar.map_zero_eq_one]
  norm_num

/-- On `ZMod 4` with one-sided retained mode count `K = 3` and cutoff fraction `κ = 3 / 4`
(`k₀ = 2`), the smooth fundamental wave `smoothCosZMod4` (`k = 1`) has identically zero
`highFreqLoss`. -/
theorem highFreqLoss_smoothCosZMod4 : highFreqLoss 3 (3 / 4) smoothCosZMod4 0 = 0 := by
  refine (highFreqLoss_eq_zero_iff (by norm_num) (by norm_num) (by norm_num)
    smoothCosZMod4 0).mpr ?_
  rw [highFreqCutoff_three_quarters_three]
  intro k hk
  have hk2 : k = 2 := by
    rcases Finset.mem_Ico.mp hk with ⟨hk_lo, hk_hi⟩
    omega
  subst hk2
  ext m
  fin_cases m
  have hsub : (fun j m ↦ smoothCosZMod4 j m - (0 : ZMod 4 → Fin 1 → ℝ) j m) =
      smoothCosZMod4 := by
    ext j c; simp
  rw [hsub, Nat.cast_ofNat]
  exact dftField_smoothCosZMod4_two

/-- On `ZMod 4` with one-sided retained mode count `K = 3` and cutoff fraction `κ = 3 / 4`
(`k₀ = 2`), the Nyquist oscillatory field `nyquistFieldZMod4` achieves
`highFreqLoss 3 (3 / 4) nyquistFieldZMod4 0 = 16 > 0`, attaining the discrete Parseval bound with
equality. -/
theorem highFreqLoss_nyquistFieldZMod4 : highFreqLoss 3 (3 / 4) nyquistFieldZMod4 0 = 16 := by
  have hsub : (fun j m ↦ nyquistFieldZMod4 j m - (0 : ZMod 4 → Fin 1 → ℝ) j m) =
      nyquistFieldZMod4 := by
    ext j c; simp
  have hdft2 : dftField nyquistFieldZMod4 (2 : ZMod 4) 0 = 4 := by
    rcases val_zmod4 with ⟨hv0, hv1, hv2, hv3⟩
    have hc1 : -(2 : ZMod 4) = (2 : ZMod 4) := by decide
    have hc2 : -((2 : ZMod 4) * 2) = (0 : ZMod 4) := by decide
    have hc3 : -((3 : ZMod 4) * 2) = (2 : ZMod 4) := by decide
    rw [dftField_zmod4_apply]
    simp only [nyquistFieldZMod4_apply, hv0, hv1, hv2, hv3, hc1, hc2, hc3,
      AddChar.map_zero_eq_one, stdAddChar_two_zmod4]
    norm_num
  have hmode2 : modeNormSq (dftField nyquistFieldZMod4 (2 : ZMod 4)) = 16 := by
    rw [modeNormSq_def, Fin.sum_univ_one, hdft2]
    norm_num [Complex.normSq_apply]
  have hIco : Finset.Ico 2 3 = {2} := rfl
  rw [highFreqLoss_def, highFreqCutoff_three_quarters_three, hsub, hIco, Finset.sum_singleton,
    Nat.cast_ofNat, hmode2]
  norm_num

/-- Complementary-role separation theorem on `ZMod 4` at `K = 3` and `κ = 3 / 4`: there exist a
nonzero DC state `uDC ≠ u`, a non-constant smooth fundamental-mode state `uSmooth ≠ u`
(`uSmooth ≠ uDC`), and a high-frequency Nyquist state `uHigh ≠ u` having identical positive
physical-space loss (`physLoss = 1 > 0`), such that `highFreqLoss 3 (3 / 4)` vanishes on both `uDC`
and `uSmooth` while strictly penalizing `uHigh`. -/
theorem exists_complementary_physLoss_highFreqLoss (ε : ℝ) :
    ∃ u uDC uSmooth uHigh : ZMod 4 → Fin 1 → ℝ,
      uDC ≠ u ∧ uSmooth ≠ u ∧ uSmooth ≠ uDC ∧ uHigh ≠ u ∧
      physLoss ε uDC u = physLoss ε uHigh u ∧
      physLoss ε uSmooth u = physLoss ε uHigh u ∧
      0 < physLoss ε uSmooth u ∧
      highFreqLoss 3 (3 / 4) uDC u = 0 ∧
      highFreqLoss 3 (3 / 4) uSmooth u = 0 ∧
      0 < highFreqLoss 3 (3 / 4) uHigh u := by
  refine ⟨0, constFieldZMod4, smoothCosZMod4, nyquistFieldZMod4,
    constFieldZMod4_ne_zero, smoothCosZMod4_ne_zero, smoothCosZMod4_ne_constFieldZMod4,
    nyquistFieldZMod4_ne_zero, ?_, ?_, ?_,
    highFreqLoss_constFieldZMod4, highFreqLoss_smoothCosZMod4, ?_⟩
  · rw [physLoss_constFieldZMod4, physLoss_nyquistFieldZMod4]
  · rw [physLoss_smoothCosZMod4, physLoss_nyquistFieldZMod4]
  · rw [physLoss_smoothCosZMod4]; norm_num
  · rw [highFreqLoss_nyquistFieldZMod4]; norm_num

end Witnesses

/-! ### 4. Combined Supervised Training Objective -/

section TotalLoss

/-- Total supervised one-step training loss
$\mathcal{L} = \mathcal{L}_{\mathrm{phys}} + \lambda_{\mathrm{hf}} \mathcal{L}_{\mathrm{hf}}$ on a
`ZMod N` spatial grid with `K` retained Fourier modes. -/
noncomputable def totalLoss {N d : ℕ} [NeZero N] (K : ℕ) (ε κ lamHf : ℝ)
    (uHat u : ZMod N → Fin d → ℝ) : ℝ :=
  physLoss ε uHat u + lamHf * highFreqLoss K κ uHat u

theorem totalLoss_def {N d : ℕ} [NeZero N] (K : ℕ) (ε κ lamHf : ℝ)
    (uHat u : ZMod N → Fin d → ℝ) :
    totalLoss K ε κ lamHf uHat u = physLoss ε uHat u + lamHf * highFreqLoss K κ uHat u := by rfl

/-- `totalLoss` vanishes when the predicted state equals the reference state. -/
@[simp, grind =]
theorem totalLoss_self {N d : ℕ} [NeZero N] (K : ℕ) (ε κ lamHf : ℝ) (u : ZMod N → Fin d → ℝ) :
    totalLoss K ε κ lamHf u u = 0 := by
  simp [totalLoss_def]

/-- Non-negativity of `totalLoss` for `0 < ε` and `0 ≤ lamHf`. -/
theorem totalLoss_nonneg {N d : ℕ} [NeZero N] (K : ℕ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ) {lamHf : ℝ}
    (hlam : 0 ≤ lamHf) (uHat u : ZMod N → Fin d → ℝ) :
    0 ≤ totalLoss K ε κ lamHf uHat u :=
  add_nonneg (physLoss_nonneg hε uHat u) (mul_nonneg hlam (highFreqLoss_nonneg K κ uHat u))

/-- Exact-zero characterization of `totalLoss` for `0 < d`, `0 < ε`, and `0 ≤ lamHf`: the total
training loss vanishes if and only if `uHat = u`. -/
theorem totalLoss_eq_zero_iff {N d : ℕ} [NeZero N] (K : ℕ) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (κ : ℝ) {lamHf : ℝ} (hlam : 0 ≤ lamHf) (uHat u : ZMod N → Fin d → ℝ) :
    totalLoss K ε κ lamHf uHat u = 0 ↔ uHat = u := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, totalLoss_self]⟩
  rw [totalLoss_def, add_eq_zero_iff_of_nonneg (physLoss_nonneg hε uHat u)
    (mul_nonneg hlam (highFreqLoss_nonneg K κ uHat u))] at h
  exact (physLoss_eq_zero_iff hd hε uHat u).mp h.1

/-- Under a strictly positive spectral penalty weight `0 < lamHf` and `0 < ε`, `totalLoss` vanishes
if and only if both `physLoss` and `highFreqLoss` vanish simultaneously. -/
theorem totalLoss_eq_zero_iff_of_pos {N d : ℕ} [NeZero N] (K : ℕ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ)
    {lamHf : ℝ} (hlam : 0 < lamHf) (uHat u : ZMod N → Fin d → ℝ) :
    totalLoss K ε κ lamHf uHat u = 0 ↔
      physLoss ε uHat u = 0 ∧ highFreqLoss K κ uHat u = 0 := by
  rw [totalLoss_def, add_eq_zero_iff_of_nonneg (physLoss_nonneg hε uHat u)
    (mul_nonneg hlam.le (highFreqLoss_nonneg K κ uHat u)), mul_eq_zero, or_iff_right hlam.ne']

/-- Global optimality of the reference state `u` for `totalLoss` when `0 < ε` and `0 ≤ lamHf`. -/
theorem isMinOn_totalLoss_self {N d : ℕ} [NeZero N] (K : ℕ) {ε : ℝ} (hε : 0 < ε) (κ : ℝ)
    {lamHf : ℝ} (hlam : 0 ≤ lamHf) (u : ZMod N → Fin d → ℝ) :
    IsMinOn (fun uHat ↦ totalLoss K ε κ lamHf uHat u) Set.univ u := fun uHat _ ↦ by
  change totalLoss K ε κ lamHf u u ≤ totalLoss K ε κ lamHf uHat u
  rw [totalLoss_self]
  exact totalLoss_nonneg K hε κ hlam uHat u

/-- Strict positivity of `totalLoss` away from the reference state `u` for `0 < d`, `0 < ε`, and
`0 ≤ lamHf`. -/
theorem totalLoss_pos_of_ne {N d : ℕ} [NeZero N] (K : ℕ) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (κ : ℝ) {lamHf : ℝ} (hlam : 0 ≤ lamHf) {uHat u : ZMod N → Fin d → ℝ} (hne : uHat ≠ u) :
    0 < totalLoss K ε κ lamHf uHat u :=
  (totalLoss_nonneg K hε κ hlam uHat u).lt_of_ne'
    (mt (totalLoss_eq_zero_iff K hd hε κ hlam uHat u).mp hne)

/-- For every positive spectral penalty weight `0 < lamHf`, `totalLoss 3 ε (3 / 4) lamHf` strictly
prefers the DC error `constFieldZMod4` over the oscillatory Nyquist error `nyquistFieldZMod4`. -/
theorem totalLoss_constFieldZMod4_lt_nyquistFieldZMod4 (ε : ℝ) {lamHf : ℝ} (hlam : 0 < lamHf) :
    totalLoss 3 ε (3 / 4) lamHf constFieldZMod4 0 <
      totalLoss 3 ε (3 / 4) lamHf nyquistFieldZMod4 0 := by
  rw [totalLoss_def, totalLoss_def, physLoss_constFieldZMod4, physLoss_nyquistFieldZMod4,
    highFreqLoss_constFieldZMod4, highFreqLoss_nyquistFieldZMod4]
  linarith

/-- For every positive spectral penalty weight `0 < lamHf`, `totalLoss 3 ε (3 / 4) lamHf` strictly
prefers the non-constant smooth cosine wave `smoothCosZMod4` (`k = 1`) over the oscillatory Nyquist
error `nyquistFieldZMod4` (`k = 2`). -/
theorem totalLoss_smoothCosZMod4_lt_nyquistFieldZMod4 (ε : ℝ) {lamHf : ℝ} (hlam : 0 < lamHf) :
    totalLoss 3 ε (3 / 4) lamHf smoothCosZMod4 0 <
      totalLoss 3 ε (3 / 4) lamHf nyquistFieldZMod4 0 := by
  rw [totalLoss_def, totalLoss_def, physLoss_smoothCosZMod4, physLoss_nyquistFieldZMod4,
    highFreqLoss_smoothCosZMod4, highFreqLoss_nyquistFieldZMod4]
  linarith

end TotalLoss

end Papers.arxiv_2606_18221
