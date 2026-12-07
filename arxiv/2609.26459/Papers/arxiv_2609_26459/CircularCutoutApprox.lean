module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Wildt, Wolfgang Nowak, "Fast
   Karhunen-Loève Expansions via FFT-Accelerated Toeplitz Operators", arXiv:2609.26459,
   https://arxiv.org/abs/2609.26459v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26459.SpectralCertificates

/-!
# Rank-8 Rational Kronecker Approximation of the `48 × 48` Gaussian Kernel

Constructs and certifies a symmetric rank-8 rational 1D kernel approximation `k1TildeReal` to
`exp (-(25 * (i - j)^2 / 2592))` on `Fin 48`, using a degree-6 Taylor expansion + 6 repeated
squarings at denominator `2^20 = 1048576` and an exact Schur row-sum bound showing
`‖K_mask - K_mask_tilde‖_2 ≤ 4` on `circularCutoutMask` (`1856` cells, `ℓ = 0.15`).

## Main declarations

- `TensorGrid.ue48Real`, `TensorGrid.uo48Real`, `TensorGrid.k1TildeReal`,
  `TensorGrid.kMaskTilde`, `TensorGrid.kMask_sub_kMaskTilde_bound`.

## Source correspondence

- Supporting exact-arithmetic approximation bound for Section 3 (`lines 431--434`) of
  `arXiv:2609.26459`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_26459

open Matrix
open scoped InnerProductSpace RealInnerProductSpace

namespace TensorGrid

section CircularCutoutApprox

private def expStepsArr : List (List ℤ) :=
  [
    [1048576, 1048576, 1048576, 1048576, 1048576, 1048576, 1048576],
    [1048418, 1048260, 1047944, 1047312, 1046050, 1043530, 1038508],
    [1047944, 1047312, 1046050, 1043530, 1038508, 1028537, 1008881],
    [1047155, 1045736, 1042904, 1037263, 1026072, 1004051, 961417],
    [1046051, 1043532, 1038512, 1028545, 1008897, 970719, 898643],
    [1044633, 1040705, 1032893, 1017445, 987238, 929488, 823925],
    [1042903, 1037261, 1026068, 1004043, 961401, 881473, 741000],
    [1040861, 1033203, 1018055, 988422, 931719, 827885, 653642],
    [1038511, 1028543, 1008893, 970712, 898630, 770126, 565619],
    [1035854, 1023286, 998606, 951017, 862535, 709502, 480073],
    [1032892, 1017443, 987234, 929481, 823913, 647385, 399692],
    [1029628, 1011022, 974813, 906239, 783223, 585020, 326394],
    [1026066, 1004039, 961394, 881461, 740980, 523616, 261472],
    [1022207, 996501, 947012, 855285, 697625, 464135, 205442],
    [1018056, 988424, 931723, 827892, 653653, 407469, 158339],
    [1013617, 979824, 915580, 799453, 609517, 354300, 119713],
    [1008892, 970710, 898626, 770119, 565608, 305092, 88769],
    [1003887, 961103, 880927, 740082, 522348, 260208, 64572],
    [998606, 951017, 862535, 709502, 480073, 219793, 46071],
    [993053, 940470, 843510, 678548, 439098, 183875, 32244],
    [987234, 929481, 823913, 647385, 399692, 152353, 22136],
    [981152, 918063, 803795, 616156, 362061, 125015, 14905],
    [974815, 906243, 783230, 585031, 326406, 101605, 9845],
    [968226, 894033, 762267, 554133, 292838, 81781, 6378],
    [961393, 881459, 740976, 523611, 261467, 65198, 4054],
    [954319, 868535, 719407, 493571, 232327, 51475, 2527],
    [947013, 855287, 697628, 464139, 205445, 40252, 1545],
    [939479, 841733, 675692, 435409, 180799, 31174, 927],
    [931724, 827894, 653656, 407473, 158343, 23911, 545],
    [923754, 813791, 631576, 380409, 138007, 18164, 315],
    [915577, 799447, 609508, 354290, 119707, 13666, 178],
    [907199, 784884, 587504, 329171, 103334, 10183, 99],
    [898626, 770119, 565608, 305092, 88769, 7515, 54],
    [889867, 755180, 543877, 282099, 75893, 5493, 29],
    [880927, 740082, 522348, 260208, 64572, 3976, 15],
    [871814, 724849, 501066, 239436, 54674, 2851, 8],
    [862535, 709502, 480073, 219793, 46071, 2024, 4],
    [853098, 694061, 459405, 201276, 38635, 1424, 2],
    [843510, 678548, 439098, 183875, 32244, 992, 1],
    [833778, 662981, 419182, 167573, 26780, 684, 0],
    [823910, 647381, 399687, 152349, 22135, 467, 0],
    [813914, 631767, 380640, 138175, 18208, 316, 0],
    [803797, 616159, 362064, 125017, 14905, 212, 0],
    [793566, 600574, 343980, 112841, 12143, 141, 0],
    [783229, 585029, 326404, 101604, 9845, 92, 0],
    [772794, 569544, 309353, 91266, 7944, 60, 0],
    [762268, 554135, 292841, 81783, 6379, 39, 0],
    [751659, 538818, 276875, 73108, 5097, 25, 0]
  ]

/-- Scaled integer reversed-half even basis vectors on `Fin 24` for `k1TildeInt`. -/
@[expose] def ueRevArr : List (List ℤ) :=
  [
    [196, 196, 195, 193, 190, 187, 184, 180, 175, 170, 164, 158, 151, 144, 136, 128, 120, 111,
      102, 94, 85, 76, 68, 60],
    [142, 138, 130, 119, 104, 87, 67, 45, 22, -1, -25, -47, -69, -88, -105, -120, -131, -139,
      -144, -146, -144, -140, -134, -125],
    [75, 69, 58, 43, 25, 5, -16, -35, -52, -65, -73, -76, -73, -64, -51, -34, -14, 7, 29, 49,
      68, 83, 95, 103],
    [30, 26, 18, 7, -4, -15, -24, -29, -31, -27, -20, -11, 1, 13, 22, 29, 32, 30, 23, 12, -2,
      -18, -35, -51]
  ]

/-- Scaled integer reversed-half odd basis vectors on `Fin 24` for `k1TildeInt`. -/
@[expose] def uoRevArr : List (List ℤ) :=
  [
    [10, 29, 48, 66, 83, 100, 115, 129, 141, 151, 160, 166, 171, 173, 174, 172, 168, 163, 156,
      147, 138, 127, 116, 104],
    [12, 35, 56, 75, 90, 101, 106, 107, 102, 93, 79, 61, 40, 18, -6, -29, -52, -72, -89, -103,
      -114, -120, -123, -122],
    [8, 23, 36, 45, 49, 48, 42, 31, 17, 2, -14, -29, -41, -48, -50, -48, -39, -27, -10, 8, 27,
      46, 63, 77],
    [4, 11, 16, 18, 17, 12, 6, -2, -9, -15, -18, -18, -14, -8, 0, 8, 14, 19, 19, 16, 8, -3,
      -16, -31]
  ]

/-- Safe 2D integer list lookup defaulting to `0`. -/
@[expose] def get2D (a : List (List ℤ)) (i j : ℕ) : ℤ :=
  (a.getD i []).getD j 0

/-- Bounded Boolean universal quantifier over `{0, ..., n - 1}`. -/
@[expose] def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allBelow n p && p n

lemma allBelow_spec {n : ℕ} {p : ℕ → Bool} (h : allBelow n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.1 i hlt
    · exact h.2

/-- Integer sum `∑_{k < n} f k` for `decide` kernel certificates. -/
@[expose] def sumNat : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

lemma sumNat_eq_sum_fin (n : ℕ) (f : ℕ → ℤ) :
    (sumNat n f : ℝ) = ∑ i : Fin n, (f i.1 : ℝ) := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    rw [sumNat, Int.cast_add, Fin.sum_univ_castSucc, ih]
    simp

lemma sumNat_add (n : ℕ) (f g : ℕ → ℤ) :
    sumNat n (fun k ↦ f k + g k) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat, ih]; ring

lemma sumNat_sub (n : ℕ) (f g : ℕ → ℤ) :
    sumNat n (fun k ↦ f k - g k) = sumNat n f - sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat, ih]; ring

lemma sumNat_mul_left (n : ℕ) (c : ℤ) (f : ℕ → ℤ) :
    sumNat n (fun k ↦ c * f k) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp only [sumNat, ih]; ring

lemma sumNat_if_mul_left (n : ℕ) (p : ℕ → Bool) (c : ℤ) (f : ℕ → ℤ) :
    sumNat n (fun k ↦ if p k then c * f k else 0) =
      c * sumNat n (fun k ↦ if p k then f k else 0) := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    simp only [sumNat, ih]
    cases p k
    · simp
    · simp; ring

lemma sumNat_congr {n : ℕ} {f g : ℕ → ℤ} (h : ∀ k, k < n → f k = g k) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat]
    rw [ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

private def expStep (d j : ℕ) : ℤ :=
  get2D expStepsArr d j

private def taylor6Num (d : ℕ) : ℤ :=
  let n : ℤ := 25 * (d : ℤ) ^ 2
  let m : ℤ := 165888
  720 * m ^ 6 - 720 * n * m ^ 5 + 360 * n ^ 2 * m ^ 4 - 120 * n ^ 3 * m ^ 3 +
    30 * n ^ 4 * m ^ 2 - 6 * n ^ 5 * m + n ^ 6

private lemma expSteps_bounds_check :
    allBelow 48 (fun d ↦ allBelow 7 (fun j ↦
      decide (0 ≤ expStep d j ∧ expStep d j ≤ 1048576))) = true := by
  decide

private lemma expSteps_init_check :
    allBelow 48 (fun d ↦
      decide (2 * |taylor6Num d * 1048576 - expStep d 0 * (720 * 165888 ^ 6)| ≤
        720 * 165888 ^ 6)) = true := by
  decide

private lemma expSteps_step_check :
    allBelow 48 (fun d ↦ allBelow 6 (fun j ↦
      decide (2 * |expStep d (j + 1) * 1048576 - expStep d j ^ 2| ≤ 1048576))) = true := by
  decide

private noncomputable def expApproxReal (d : ℕ) : ℝ :=
  (expStep d 6 : ℝ) / 1048576

private lemma abs_exp_sub_expApproxReal_le (d : ℕ) (hd : d < 48) :
    |Real.exp (-(25 * (d : ℝ) ^ 2 / 2592)) - expApproxReal d| ≤ 1 / 8000 := by
  have hbnd : ∀ j < 7, (0 : ℝ) ≤ (expStep d j : ℝ) / 1048576 ∧
      (expStep d j : ℝ) / 1048576 ≤ 1 := fun j hj ↦ by
    have h0 := allBelow_spec (allBelow_spec expSteps_bounds_check d hd) j hj
    simp only [decide_eq_true_eq] at h0
    have h0' : (0 : ℝ) ≤ (expStep d j : ℝ) := by exact_mod_cast h0.1
    have h1' : (expStep d j : ℝ) ≤ 1048576 := by exact_mod_cast h0.2
    constructor <;> linarith
  have hinit_int : 2 * |taylor6Num d * 1048576 - expStep d 0 * (720 * 165888 ^ 6)| ≤
      720 * 165888 ^ 6 := by
    simpa [decide_eq_true_eq] using allBelow_spec expSteps_init_check d hd
  have hstep_int : ∀ j < 6,
      2 * |expStep d (j + 1) * 1048576 - expStep d j ^ 2| ≤ 1048576 := fun j hj ↦ by
    simpa [decide_eq_true_eq] using allBelow_spec (allBelow_spec expSteps_step_check d hd) j hj
  let y : ℝ := 25 * (d : ℝ) ^ 2 / 165888
  have hy_nn : 0 ≤ y := by positivity
  have hd_le : (d : ℝ) ≤ 47 := by exact_mod_cast Nat.lt_succ_iff.mp hd
  have hy_le : y ≤ 7 / 20 := by
    have hsq : (d : ℝ) ^ 2 ≤ 47 ^ 2 := by nlinarith
    have hdiv : y ≤ 25 * 47 ^ 2 / 165888 := by
      dsimp only [y]; gcongr
    linarith [show (25 : ℝ) * 47 ^ 2 / 165888 ≤ 7 / 20 by norm_num]
  have hy_abs : |(-y)| ≤ 1 := by rw [abs_neg, abs_of_nonneg hy_nn]; linarith
  have hexp_b := Real.exp_bound hy_abs (n := 7) (by decide)
  have htay : ∑ m ∈ Finset.range 7, (-y) ^ m / (m.factorial : ℝ) =
      (taylor6Num d : ℝ) / (720 * 165888 ^ 6) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    simp only [taylor6Num, y]
    push_cast
    norm_num [Nat.factorial]
    ring
  have htail : |-y| ^ 7 * (((7 : ℕ).succ : ℝ) / ((7 : ℕ).factorial * 7)) ≤
      (7 / 20 : ℝ) ^ 7 * (8 / (5040 * 7)) := by
    have ha : |-y| ≤ 7 / 20 := by rw [abs_neg, abs_of_nonneg hy_nn]; exact hy_le
    have hpow : |-y| ^ 7 ≤ (7 / 20 : ℝ) ^ 7 := pow_le_pow_left₀ (abs_nonneg _) ha 7
    have hconst : (((7 : ℕ).succ : ℝ) / ((7 : ℕ).factorial * 7)) = 8 / (5040 * 7) := by
      norm_num [Nat.factorial]
    rw [hconst]
    exact mul_le_mul_of_nonneg_right hpow (by norm_num)
  have herr_t : |(taylor6Num d : ℝ) / (720 * 165888 ^ 6) - (expStep d 0 : ℝ) / 1048576| ≤
      1 / 2097152 := by
    have hcast : (2 : ℝ) * |(taylor6Num d : ℝ) * 1048576 -
        (expStep d 0 : ℝ) * (720 * 165888 ^ 6)| ≤ (720 * 165888 ^ 6 : ℝ) := by
      exact_mod_cast hinit_int
    have hfac : |(taylor6Num d : ℝ) / (720 * 165888 ^ 6) - (expStep d 0 : ℝ) / 1048576| =
        |(taylor6Num d : ℝ) * 1048576 - (expStep d 0 : ℝ) * (720 * 165888 ^ 6)| /
          ((720 * 165888 ^ 6 : ℝ) * 1048576) := by
      rw [show (taylor6Num d : ℝ) / (720 * 165888 ^ 6) - (expStep d 0 : ℝ) / 1048576 =
          ((taylor6Num d : ℝ) * 1048576 - (expStep d 0 : ℝ) * (720 * 165888 ^ 6)) /
            ((720 * 165888 ^ 6 : ℝ) * 1048576) by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < (720 * 165888 ^ 6 : ℝ) * 1048576)]
    rw [hfac, div_le_iff₀ (by norm_num : (0 : ℝ) < (720 * 165888 ^ 6 : ℝ) * 1048576)]
    have hrhs : (1 / 2097152 : ℝ) * ((720 * 165888 ^ 6 : ℝ) * 1048576) =
        (720 * 165888 ^ 6 : ℝ) / 2 := by ring
    rw [hrhs]
    norm_num at hcast ⊢
    linarith
  let a : ℝ := Real.exp (-y)
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he0 : |a - (expStep d 0 : ℝ) / 1048576| ≤ 1 / 1000000 := by
    have htri := abs_sub_le a ((taylor6Num d : ℝ) / (720 * 165888 ^ 6))
      ((expStep d 0 : ℝ) / 1048576)
    rw [htay] at hexp_b
    have hbound1 := htri.trans (add_le_add (hexp_b.trans htail) herr_t)
    linarith [show (7 / 20 : ℝ) ^ 7 * (8 / (5040 * 7)) + 1 / 2097152 ≤ 1 / 1000000 by norm_num]
  have hstep_real : ∀ j < 6,
      |(expStep d (j + 1) : ℝ) / 1048576 - ((expStep d j : ℝ) / 1048576) ^ 2| ≤
        1 / 2097152 := fun j hj ↦ by
    have hcast : (2 : ℝ) * |(expStep d (j + 1) : ℝ) * 1048576 - (expStep d j : ℝ) ^ 2| ≤
        1048576 := by
      exact_mod_cast hstep_int j hj
    have hfac : |(expStep d (j + 1) : ℝ) / 1048576 - ((expStep d j : ℝ) / 1048576) ^ 2| =
        |(expStep d (j + 1) : ℝ) * 1048576 - (expStep d j : ℝ) ^ 2| / (1048576 ^ 2 : ℝ) := by
      rw [show (expStep d (j + 1) : ℝ) / 1048576 - ((expStep d j : ℝ) / 1048576) ^ 2 =
          ((expStep d (j + 1) : ℝ) * 1048576 - (expStep d j : ℝ) ^ 2) / (1048576 ^ 2 : ℝ) by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < (1048576 ^ 2 : ℝ))]
    rw [hfac, div_le_iff₀ (by norm_num : (0 : ℝ) < (1048576 ^ 2 : ℝ))]
    linarith
  have hrec : ∀ j ≤ 6, |a ^ (2 ^ j) - (expStep d j : ℝ) / 1048576| ≤
      (2 ^ j : ℝ) * (1 / 1000000) + ((2 ^ j : ℝ) - 1) * (1 / 2097152) := by
    intro j
    induction j with
    | zero =>
      intro _; simpa using he0
    | succ k ih =>
      intro hk
      have hk6 : k ≤ 6 := Nat.le_of_succ_le hk
      have ihk := ih hk6
      have hsq_b : |a ^ (2 ^ (k + 1)) - ((expStep d k : ℝ) / 1048576) ^ 2| ≤
          2 * |a ^ (2 ^ k) - (expStep d k : ℝ) / 1048576| := by
        have hpow : a ^ (2 ^ (k + 1)) = (a ^ (2 ^ k)) ^ 2 := by
          rw [pow_succ, pow_mul]
        rw [hpow, sq_sub_sq, abs_mul]
        have hsum_le : |a ^ (2 ^ k) + (expStep d k : ℝ) / 1048576| ≤ 2 := by
          have ha_pow_nn : 0 ≤ a ^ (2 ^ k) := pow_nonneg ha0 _
          have ha_pow_le : a ^ (2 ^ k) ≤ 1 := pow_le_one₀ ha0 ha1
          have hb := hbnd k (by omega)
          rw [abs_of_nonneg (add_nonneg ha_pow_nn hb.1)]
          linarith
        exact mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)
      have htri := abs_sub_le (a ^ (2 ^ (k + 1))) (((expStep d k : ℝ) / 1048576) ^ 2)
        ((expStep d (k + 1) : ℝ) / 1048576)
      rw [abs_sub_comm (((expStep d k : ℝ) / 1048576) ^ 2)] at htri
      have hs := hstep_real k (by omega)
      have hcomb := htri.trans (add_le_add hsq_b (by simpa [abs_sub_comm] using hs))
      have hfinal := hcomb.trans (add_le_add (mul_le_mul_of_nonneg_left ihk (by norm_num)) le_rfl)
      have h2k : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ, mul_comm]
      rw [h2k]
      linarith
  have h6 := hrec 6 le_rfl
  have hexp6 : Real.exp (-(25 * (d : ℝ) ^ 2 / 2592)) = a ^ (2 ^ 6) := by
    rw [show -(25 * (d : ℝ) ^ 2 / 2592) = ((2 ^ 6 : ℕ) : ℝ) * (-y) by
      simp [y]; ring, Real.exp_nat_mul]
  rw [hexp6]
  change |a ^ (2 ^ 6) - (expStep d 6 : ℝ) / 1048576| ≤ 1 / 8000
  exact h6.trans (by norm_num)

/-- Integer numerator of the 4 symmetric even 1D basis vectors on `Fin 48` (scale `256`). -/
@[expose] def ue48Int (a i : ℕ) : ℤ :=
  if i < 24 then get2D ueRevArr a (23 - i) else get2D ueRevArr a (i - 24)

/-- Integer numerator of the 4 antisymmetric odd 1D basis vectors on `Fin 48` (scale `256`). -/
@[expose] def uo48Int (a i : ℕ) : ℤ :=
  if i < 24 then get2D uoRevArr a (23 - i) else -(get2D uoRevArr a (i - 24))

/-- Even 1D mode vectors `u^e_a : Fin 48 → ℝ` (`a : Fin 4`). -/
noncomputable def ue48Real (a : Fin 4) (i : Fin 48) : ℝ :=
  (ue48Int a.1 i.1 : ℝ) / 256

/-- Odd 1D mode vectors `u^o_a : Fin 48 → ℝ` (`a : Fin 4`). -/
noncomputable def uo48Real (a : Fin 4) (i : Fin 48) : ℝ :=
  (uo48Int a.1 i.1 : ℝ) / 256

lemma ue48Real_apply (a : Fin 4) (i : Fin 48) :
    ue48Real a i = (ue48Int a.1 i.1 : ℝ) / 256 := by
  rw [ue48Real]

lemma uo48Real_apply (a : Fin 4) (i : Fin 48) :
    uo48Real a i = (uo48Int a.1 i.1 : ℝ) / 256 := by
  rw [uo48Real]

private def k1TildeInt (i j : ℕ) : ℤ :=
  ue48Int 0 i * ue48Int 0 j + ue48Int 1 i * ue48Int 1 j +
    ue48Int 2 i * ue48Int 2 j + ue48Int 3 i * ue48Int 3 j +
    uo48Int 0 i * uo48Int 0 j + uo48Int 1 i * uo48Int 1 j +
    uo48Int 2 i * uo48Int 2 j + uo48Int 3 i * uo48Int 3 j

/-- Rank-8 symmetric rational approximation `K̃₁` of the 1D `48 × 48` Gaussian kernel. -/
noncomputable def k1TildeReal (i j : Fin 48) : ℝ :=
  (k1TildeInt i.1 j.1 : ℝ) / 65536

lemma k1TildeReal_eq_sum (i j : Fin 48) :
    k1TildeReal i j =
      ∑ a : Fin 4, (ue48Real a i * ue48Real a j + uo48Real a i * uo48Real a j) := by
  simp only [k1TildeReal, k1TildeInt, ue48Real, uo48Real, Fin.sum_univ_four, Fin.val_zero,
    Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  push_cast
  ring

lemma ue48Real_reflect (a : Fin 4) (i : Fin 48) :
    ue48Real a ⟨47 - i.1, by omega⟩ = ue48Real a i := by
  simp only [ue48Real, ue48Int]
  have hi := i.isLt
  by_cases h : i.1 < 24
  · have hnot : ¬ (47 - i.1 < 24) := by omega
    simp only [h, hnot, ↓reduceIte]
    rw [show 47 - i.1 - 24 = 23 - i.1 by omega]
  · have hlt : 47 - i.1 < 24 := by omega
    simp only [h, hlt, ↓reduceIte]
    rw [show 23 - (47 - i.1) = i.1 - 24 by omega]

lemma uo48Real_reflect (a : Fin 4) (i : Fin 48) :
    uo48Real a ⟨47 - i.1, by omega⟩ = -uo48Real a i := by
  simp only [uo48Real, uo48Int]
  have hi := i.isLt
  by_cases h : i.1 < 24
  · have hnot : ¬ (47 - i.1 < 24) := by omega
    simp only [h, hnot, ↓reduceIte]
    rw [show 47 - i.1 - 24 = 23 - i.1 by omega, Int.cast_neg, neg_div]
  · have hlt : 47 - i.1 < 24 := by omega
    simp only [h, hlt, ↓reduceIte]
    rw [show 23 - (47 - i.1) = i.1 - 24 by omega, Int.cast_neg, neg_div, neg_neg]

lemma ue48Int_reflect (a : Fin 4) (x : Fin 48) :
    ue48Int a.1 (47 - x.1) = ue48Int a.1 x.1 := by
  have hx := x.isLt
  by_cases h : x.1 < 24
  · have hn : ¬(47 - x.1 < 24) := by omega
    simp only [ue48Int, h, ↓reduceIte, hn]
    congr 1; omega
  · have hlt : 47 - x.1 < 24 := by omega
    simp only [ue48Int, h, ↓reduceIte, hlt]
    congr 1; omega

lemma uo48Int_reflect (a : Fin 4) (x : Fin 48) :
    uo48Int a.1 (47 - x.1) = -uo48Int a.1 x.1 := by
  have hx := x.isLt
  by_cases h : x.1 < 24
  · have hn : ¬(47 - x.1 < 24) := by omega
    simp only [uo48Int, h, ↓reduceIte, hn]
    congr 2; omega
  · have hlt : 47 - x.1 < 24 := by omega
    simp only [uo48Int, h, ↓reduceIte, hlt]
    rw [show 23 - (47 - x.1) = x.1 - 24 by omega, neg_neg]

private def natDist (i j : ℕ) : ℕ :=
  if i ≤ j then j - i else i - j

/-- Shifted bounded Boolean universal quantifier over `{offset, ..., offset + n - 1}`. -/
@[expose] def allBelowShift (offset n : ℕ) (p : ℕ → Bool) : Bool :=
  allBelow n (fun k ↦ p (offset + k))

lemma allBelowShift_spec {offset n : ℕ} {p : ℕ → Bool}
    (h : allBelowShift offset n p = true) :
    ∀ i, offset ≤ i → i < offset + n → p i = true := by
  intro i hlo hhi
  have := allBelow_spec h (i - offset) (by omega)
  rwa [show offset + (i - offset) = i by omega] at this

private lemma k1_row_err_check_0 :
    allBelowShift 0 24 (fun i ↦ decide (sumNat 48 (fun j ↦
      |expStep (natDist i j) 6 - 16 * k1TildeInt i j|) ≤ 103809)) = true := by
  decide

private lemma k1_row_err_check_1 :
    allBelowShift 24 24 (fun i ↦ decide (sumNat 48 (fun j ↦
      |expStep (natDist i j) 6 - 16 * k1TildeInt i j|) ≤ 103809)) = true := by
  decide

private lemma k1_row_err_check :
    allBelow 48 (fun i ↦ decide (sumNat 48 (fun j ↦
      |expStep (natDist i j) 6 - 16 * k1TildeInt i j|) ≤ 103809)) = true := by
  have h0 := allBelowShift_spec k1_row_err_check_0
  have h1 := allBelowShift_spec k1_row_err_check_1
  suffices ∀ n ≤ 48, allBelow n (fun i ↦ decide (sumNat 48 (fun j ↦
      |expStep (natDist i j) 6 - 16 * k1TildeInt i j|) ≤ 103809)) = true from this 48 le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true]
    refine ⟨ih (by omega), ?_⟩
    by_cases hk : k < 24
    · exact h0 k (Nat.zero_le _) hk
    · exact h1 k (by omega) (by omega)

private lemma k1_row_approx_check :
    allBelow 48 (fun i ↦ decide (sumNat 48 (fun j ↦
      |expStep (natDist i j) 6|) ≤ 18908000)) = true := by
  decide

private lemma k1_row_tilde_check_0 :
    allBelowShift 0 24 (fun i ↦ decide (sumNat 48 (fun j ↦
      |k1TildeInt i j|) ≤ 1184762)) = true := by
  decide

private lemma k1_row_tilde_check_1 :
    allBelowShift 24 24 (fun i ↦ decide (sumNat 48 (fun j ↦
      |k1TildeInt i j|) ≤ 1184762)) = true := by
  decide

private noncomputable def k1Exact (i j : Fin 48) : ℝ :=
  Real.exp (-(25 * ((i.1 : ℝ) - (j.1 : ℝ)) ^ 2 / 2592))

private lemma natDist_sq (i j : ℕ) :
    ((i : ℝ) - (j : ℝ)) ^ 2 = ((natDist i j : ℕ) : ℝ) ^ 2 := by
  simp only [natDist]
  split_ifs with h
  · rw [Nat.cast_sub h]; ring
  · have hlt : j ≤ i := Nat.le_of_not_le h
    rw [Nat.cast_sub hlt]

private lemma k1_row_bounds (i : Fin 48) :
    (∑ j : Fin 48, |k1Exact i j - k1TildeReal i j|) ≤ 105 / 1000 ∧
    (∑ j : Fin 48, |k1Exact i j|) ≤ 1804 / 100 ∧
    (∑ j : Fin 48, |k1TildeReal i j|) ≤ 1808 / 100 := by
  have hi := i.isLt
  have herr_i : (∑ j : Fin 48, |expApproxReal (natDist i.1 j.1) - k1TildeReal i j|) ≤
      99 / 1000 := by
    have hc : sumNat 48 (fun j ↦ |expStep (natDist i.1 j) 6 - 16 * k1TildeInt i.1 j|) ≤ 103809 := by
      simpa [decide_eq_true_eq] using allBelow_spec k1_row_err_check i.1 hi
    have hsum : (∑ j : Fin 48, |expApproxReal (natDist i.1 j.1) - k1TildeReal i j|) =
        ((sumNat 48 (fun j ↦ |expStep (natDist i.1 j) 6 - 16 * k1TildeInt i.1 j|) : ℤ) : ℝ) /
          1048576 := by
      rw [sumNat_eq_sum_fin, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [expApproxReal, k1TildeReal]
      rw [show (expStep (natDist i.1 j.1) 6 : ℝ) / 1048576 - (k1TildeInt i.1 j.1 : ℝ) / 65536 =
          (((expStep (natDist i.1 j.1) 6 - 16 * k1TildeInt i.1 j.1 : ℤ) : ℝ)) / 1048576 by
        push_cast; ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1048576), Int.cast_abs]
    rw [hsum]
    have hc' : ((sumNat 48 (fun j ↦ |expStep (natDist i.1 j) 6 - 16 * k1TildeInt i.1 j|) : ℤ) : ℝ) ≤
        103809 := by exact_mod_cast hc
    linarith
  have hk1a_i : (∑ j : Fin 48, |expApproxReal (natDist i.1 j.1)|) ≤ 18033 / 1000 := by
    have hc : sumNat 48 (fun j ↦ |expStep (natDist i.1 j) 6|) ≤ 18908000 := by
      simpa [decide_eq_true_eq] using allBelow_spec k1_row_approx_check i.1 hi
    have hsum : (∑ j : Fin 48, |expApproxReal (natDist i.1 j.1)|) =
        ((sumNat 48 (fun j ↦ |expStep (natDist i.1 j) 6|) : ℤ) : ℝ) / 1048576 := by
      rw [sumNat_eq_sum_fin, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [expApproxReal, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1048576), Int.cast_abs]
    rw [hsum]
    have hc' : ((sumNat 48 (fun j ↦ |expStep (natDist i.1 j) 6|) : ℤ) : ℝ) ≤ 18908000 := by
      exact_mod_cast hc
    linarith
  have hk1t_i : (∑ j : Fin 48, |k1TildeReal i j|) ≤ 1808 / 100 := by
    have hc : sumNat 48 (fun j ↦ |k1TildeInt i.1 j|) ≤ 1184762 := by
      by_cases hi24 : i.1 < 24
      · simpa [decide_eq_true_eq] using
          allBelowShift_spec k1_row_tilde_check_0 i.1 (Nat.zero_le _) hi24
      · simpa [decide_eq_true_eq] using
          allBelowShift_spec k1_row_tilde_check_1 i.1 (by omega) hi
    have hsum : (∑ j : Fin 48, |k1TildeReal i j|) =
        ((sumNat 48 (fun j ↦ |k1TildeInt i.1 j|) : ℤ) : ℝ) / 65536 := by
      rw [sumNat_eq_sum_fin, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [k1TildeReal, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 65536), Int.cast_abs]
    rw [hsum]
    have hc' : ((sumNat 48 (fun j ↦ |k1TildeInt i.1 j|) : ℤ) : ℝ) ≤ 1184762 := by
      exact_mod_cast hc
    linarith
  have hpt : ∀ j : Fin 48, |k1Exact i j - expApproxReal (natDist i.1 j.1)| ≤ 1 / 8000 := fun j ↦ by
    have hdist : natDist i.1 j.1 < 48 := by
      have hj := j.isLt
      simp only [natDist]; split_ifs <;> omega
    have hb := abs_exp_sub_expApproxReal_le (natDist i.1 j.1) hdist
    simpa only [k1Exact, natDist_sq] using hb
  have hsum_pt : (∑ j : Fin 48, |k1Exact i j - expApproxReal (natDist i.1 j.1)|) ≤
      48 * (1 / 8000 : ℝ) := by
    refine (Finset.sum_le_sum fun j _ ↦ hpt j).trans ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨?_, ?_, hk1t_i⟩
  · calc
      (∑ j : Fin 48, |k1Exact i j - k1TildeReal i j|)
          ≤ ∑ j : Fin 48, (|k1Exact i j - expApproxReal (natDist i.1 j.1)| +
              |expApproxReal (natDist i.1 j.1) - k1TildeReal i j|) :=
        Finset.sum_le_sum fun j _ ↦ abs_sub_le _ _ _
      _ = (∑ j : Fin 48, |k1Exact i j - expApproxReal (natDist i.1 j.1)|) +
            (∑ j : Fin 48, |expApproxReal (natDist i.1 j.1) - k1TildeReal i j|) :=
        Finset.sum_add_distrib
      _ ≤ 48 * (1 / 8000 : ℝ) + 99 / 1000 := add_le_add hsum_pt herr_i
      _ = 105 / 1000 := by norm_num
  · calc
      (∑ j : Fin 48, |k1Exact i j|)
          ≤ ∑ j : Fin 48, (|k1Exact i j - expApproxReal (natDist i.1 j.1)| +
              |expApproxReal (natDist i.1 j.1)|) :=
        Finset.sum_le_sum fun j _ ↦ by
          simpa [sub_add_cancel] using abs_add_le (k1Exact i j - expApproxReal (natDist i.1 j.1))
            (expApproxReal (natDist i.1 j.1))
      _ = (∑ j : Fin 48, |k1Exact i j - expApproxReal (natDist i.1 j.1)|) +
            (∑ j : Fin 48, |expApproxReal (natDist i.1 j.1)|) := Finset.sum_add_distrib
      _ ≤ 48 * (1 / 8000 : ℝ) + 18033 / 1000 := add_le_add hsum_pt hk1a_i
      _ ≤ 1804 / 100 := by norm_num

/-- Separable rank-64 rational kernel approximation `K̃_mask` on `circularCutoutMask`. -/
noncomputable def kMaskTilde : Matrix circularCutoutMask circularCutoutMask ℝ :=
  Matrix.of fun p q ↦
    k1TildeReal ⟨(p.1 0).val, by simpa only [grid48x48_shape] using (p.1 0).isLt⟩
      ⟨(q.1 0).val, by simpa only [grid48x48_shape] using (q.1 0).isLt⟩ *
    k1TildeReal ⟨(p.1 1).val, by simpa only [grid48x48_shape] using (p.1 1).isLt⟩
      ⟨(q.1 1).val, by simpa only [grid48x48_shape] using (q.1 1).isLt⟩

lemma kMaskTilde_apply (p q : circularCutoutMask) :
    kMaskTilde p q =
      k1TildeReal ⟨(p.1 0).val, by simpa only [grid48x48_shape] using (p.1 0).isLt⟩
        ⟨(q.1 0).val, by simpa only [grid48x48_shape] using (q.1 0).isLt⟩ *
      k1TildeReal ⟨(p.1 1).val, by simpa only [grid48x48_shape] using (p.1 1).isLt⟩
        ⟨(q.1 1).val, by simpa only [grid48x48_shape] using (q.1 1).isLt⟩ := by
  rw [kMaskTilde, Matrix.of_apply]

lemma kMaskTilde_isSymm : kMaskTilde.IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, kMaskTilde, Matrix.of_apply, k1TildeReal, k1TildeInt]
  congr 1 <;> ring_nf

private lemma grid48_squaredExp_factor (i j : GridIdx grid48x48) :
    grid48x48.stationaryCovMatrix (squaredExpKernel 0.15) i j =
      k1Exact ⟨(i 0).val, by simpa only [grid48x48_shape] using (i 0).isLt⟩
          ⟨(j 0).val, by simpa only [grid48x48_shape] using (j 0).isLt⟩ *
        k1Exact ⟨(i 1).val, by simpa only [grid48x48_shape] using (i 1).isLt⟩
          ⟨(j 1).val, by simpa only [grid48x48_shape] using (j 1).isLt⟩ := by
  simp only [stationaryCovMatrix_apply, squaredExpKernel_def, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Pi.sub_apply, cellPoint_apply, grid48x48_spacing, k1Exact]
  rw [← Real.exp_add]
  congr 1
  ring

/-- Operator-norm error bound `|vᵀ (K_mask - kMaskTilde) v| ≤ 4 ‖v‖²` on `circularCutoutMask`. -/
theorem kMask_sub_kMaskTilde_bound (v : EuclideanSpace ℝ circularCutoutMask) :
    let K_mask := grid48x48.maskedCovMatrix circularCutoutMask (squaredExpKernel 0.15)
    |v.ofLp ⬝ᵥ ((K_mask - kMaskTilde) *ᵥ v.ofLp)| ≤ 4 * ‖v‖ ^ 2 := by
  intro K_mask
  have hsym : (K_mask - kMaskTilde).IsSymm :=
    (grid48x48.maskedCovMatrix_isSymm_of_even circularCutoutMask
      (squaredExpKernel_neg 0.15)).sub kMaskTilde_isSymm
  refine abs_dotProduct_mulVec_le_of_isSymm hsym (fun p ↦ ?_) v
  let idx : GridIdx grid48x48 → Fin 48 × Fin 48 := fun g ↦
    (⟨(g 0).val, by simpa only [grid48x48_shape] using (g 0).isLt⟩,
     ⟨(g 1).val, by simpa only [grid48x48_shape] using (g 1).isLt⟩)
  have hidx_inj : Function.Injective (fun q : circularCutoutMask ↦ idx q.1) := by
    intro q₁ q₂ hq
    apply Subtype.ext
    funext k
    fin_cases k
    · exact Fin.ext (congrArg (fun x ↦ x.1.val) hq)
    · exact Fin.ext (congrArg (fun x ↦ x.2.val) hq)
  let f : Fin 48 × Fin 48 → ℝ := fun b ↦
    |k1Exact (idx p.1).1 b.1 * k1Exact (idx p.1).2 b.2 -
      k1TildeReal (idx p.1).1 b.1 * k1TildeReal (idx p.1).2 b.2|
  have hentry : ∀ q : circularCutoutMask, |(K_mask - kMaskTilde) p q| = f (idx q.1) := fun q ↦ by
    dsimp only [K_mask]
    rw [Matrix.sub_apply, maskedCovMatrix_def, Matrix.submatrix_apply,
      grid48_squaredExp_factor, kMaskTilde_apply]
  have hle_sum : ∑ q : circularCutoutMask, |(K_mask - kMaskTilde) p q| ≤
      ∑ b : Fin 48 × Fin 48, f b := by
    simp_rw [hentry]
    calc
      ∑ q : circularCutoutMask, f (idx q.1)
          = ∑ b ∈ Finset.univ.image (fun q : circularCutoutMask ↦ idx q.1), f b :=
        (Finset.sum_image (fun q₁ _ q₂ _ h ↦ hidx_inj h)).symm
      _ ≤ ∑ b : Fin 48 × Fin 48, f b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
  have h2d_le : ∑ b : Fin 48 × Fin 48, f b ≤ 4 := by
    have hpt : ∀ b : Fin 48 × Fin 48,
        f b ≤ |k1Exact (idx p.1).1 b.1 - k1TildeReal (idx p.1).1 b.1| * |k1Exact (idx p.1).2 b.2| +
          |k1TildeReal (idx p.1).1 b.1| * |k1Exact (idx p.1).2 b.2 - k1TildeReal (idx p.1).2 b.2| :=
      fun b ↦ by
        simp only [f]
        have heq : k1Exact (idx p.1).1 b.1 * k1Exact (idx p.1).2 b.2 -
            k1TildeReal (idx p.1).1 b.1 * k1TildeReal (idx p.1).2 b.2 =
            (k1Exact (idx p.1).1 b.1 - k1TildeReal (idx p.1).1 b.1) * k1Exact (idx p.1).2 b.2 +
            k1TildeReal (idx p.1).1 b.1 * (k1Exact (idx p.1).2 b.2 - k1TildeReal (idx p.1).2 b.2) :=
          by ring
        rw [heq]
        exact (abs_add_le _ _).trans (by simp [abs_mul])
    have hb1 := k1_row_bounds (idx p.1).1
    have hb2 := k1_row_bounds (idx p.1).2
    calc
      ∑ b : Fin 48 × Fin 48, f b
          ≤ ∑ b : Fin 48 × Fin 48,
              (|k1Exact (idx p.1).1 b.1 - k1TildeReal (idx p.1).1 b.1| *
                  |k1Exact (idx p.1).2 b.2| +
                |k1TildeReal (idx p.1).1 b.1| *
                  |k1Exact (idx p.1).2 b.2 - k1TildeReal (idx p.1).2 b.2|) :=
        Finset.sum_le_sum fun b _ ↦ hpt b
      _ = (∑ b₁ : Fin 48, |k1Exact (idx p.1).1 b₁ - k1TildeReal (idx p.1).1 b₁|) *
              (∑ b₂ : Fin 48, |k1Exact (idx p.1).2 b₂|) +
            (∑ b₁ : Fin 48, |k1TildeReal (idx p.1).1 b₁|) *
              (∑ b₂ : Fin 48, |k1Exact (idx p.1).2 b₂ - k1TildeReal (idx p.1).2 b₂|) := by
        rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ ≤ (105 / 1000 : ℝ) * (1804 / 100) + (1808 / 100) * (105 / 1000) := by
        refine add_le_add
          (mul_le_mul hb1.1 hb2.2.1 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num))
          (mul_le_mul hb1.2.2 hb2.1 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num))
      _ ≤ 4 := by norm_num
  exact hle_sum.trans h2d_le

end CircularCutoutApprox

end TensorGrid

end Papers.arxiv_2609_26459
