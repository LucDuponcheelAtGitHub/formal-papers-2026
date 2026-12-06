module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeff Murugan, Hendrik J. R. van Zyl, "A
   Schwinger-Keldysh Formulation of Semiclassical Operator Dynamics", arXiv:2602.02106 (v2),
   https://arxiv.org/abs/2602.02106. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2602_02106.SU11Model
public import Papers.arxiv_2602_02106.TightBinding

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Unitary $D^+(k)$ Evolution Group and Perelomov Disentangling on `KrylovChain`

Hilbert-space unitary representation of Section 5.2 (*The $\mathfrak{su}(1,1)$ model*,
`arXiv:2602.02106v2`, `main.tex:579-705`), completing the operator-level Perelomov disentangling
program directly on the infinite-dimensional $D^+(k)$ Hilbert space `KrylovChain = ℓ²(ℕ, ℂ)`
(`0 < k`) rather than only in the $2 \times 2$ matrix realization:
* **Reproducing-Kernel Coherent Frame** (`su11KernelVec`, `inner_su11KernelVec`): unit-disk
  generating vectors whose finite linear span is dense in `KrylovChain`.
* **Unitary One-Parameter Evolution Group** (`su11EvolutionOp`, `su11EvolutionOp_zero`,
  `su11EvolutionOp_symm`, `su11EvolutionOp_add`, `su11EvolutionOp_krylovState_zero`): the Möbius
  unitary group `U(t) = exp(-i α t (L₊ + L₋)) : KrylovChain ≃ₗᵢ[ℂ] KrylovChain` acting
  isometrically on `KrylovChain` and carrying `|O₀⟩` onto `su11CoherentState k α t`.
* **Perelomov Disentangling & Hilbert-Space Schrödinger ODE**: `su11RaiseBasisVec`,
  `su11RaiseBasisVec_eq_iterate`, `su11_perelomov_coherent_series`,
  `hasDerivAt_su11CoherentState`, `su11PhaseOp_conj_su11RaiseAction`, and
  `su11SKGenFun_eq_inner_evolutionOp`.

Source discrepancies: None. All results are proved under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2602_02106
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix

private lemma ring_choose_eq_ascPochhammer_div (a : ℝ) (n : ℕ) :
    Ring.choose (a + (n : ℝ) - 1) n = (ascPochhammer ℝ n).eval a / (n.factorial : ℝ) := by
  rw [← Ring.multichoose_eq, eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    mul_comm, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]

private lemma ring_choose_pos_two_k {k : ℝ} (hk : 0 < k) (n : ℕ) :
    0 < Ring.choose (2 * k + (n : ℝ) - 1) n :=
  ring_choose_eq_ascPochhammer_div (2 * k) n ▸
    div_pos (ascPochhammer_pos n (2 * k) (by positivity)) (Nat.cast_pos.mpr (Nat.factorial_pos n))

private lemma tanh_sq_lt_one' (x : ℝ) : Real.tanh x ^ 2 < 1 := by
  nlinarith [Real.neg_one_lt_tanh x, Real.tanh_lt_one x]

private lemma hasSum_binomial_rpow' (a : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun n : ℕ ↦ Ring.choose (a + (n : ℝ) - 1) n * u ^ n) (1 / (1 - u) ^ a) := by
  simpa [FormalMultilinearSeries.ofScalars, zero_add] using
    (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum (by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right,
        Real.norm_eq_abs, abs_of_nonneg hu0]; exact hu1)

private lemma memℓp_kernelCoord {k : ℝ} {w : ℂ} (hw : ‖w‖ < 1) :
    Memℓp (fun n : ℕ ↦ w ^ n * (Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) : ℂ)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  let u : ℝ := ‖w‖ ^ 2
  let p := FormalMultilinearSeries.ofScalars ℝ (fun m ↦ Ring.choose (2 * k + (m : ℝ) - 1) m)
  have hy : u ∈ Metric.eball (0 : ℝ) p.radius := Metric.eball_subset_eball
    (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (2 * k)).r_le (by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : ‖w‖ ^ 2 < 1 ^ 2 := by nlinarith [norm_nonneg w]
      simpa [u] using h1)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (p.summable_norm_apply hy)
  have hu_nn : 0 ≤ u ^ n := pow_nonneg (sq_nonneg _) n
  have hsqrt_le : Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) ^ 2 ≤
      |Ring.choose (2 * k + (n : ℝ) - 1) n| := by
    rcases le_or_gt 0 (Ring.choose (2 * k + (n : ℝ) - 1) n) with h0 | hneg
    · rw [Real.sq_sqrt h0, abs_of_nonneg h0]
    · simp [Real.sqrt_eq_zero_of_nonpos hneg.le]
  have hp_eq : ‖p n (fun _ ↦ u)‖ = |Ring.choose (2 * k + (n : ℝ) - 1) n| * u ^ n := by
    rw [show p n (fun _ ↦ u) = Ring.choose (2 * k + (n : ℝ) - 1) n * u ^ n by
      simp [p, FormalMultilinearSeries.ofScalars], Real.norm_eq_abs, abs_mul, abs_of_nonneg hu_nn]
  have hnorm : ‖w ^ n * (Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) : ℂ)‖ ^ 2 =
      Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) ^ 2 * u ^ n := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      mul_comm ((‖w‖ ^ n) ^ 2), show (‖w‖ ^ n) ^ 2 = u ^ n by simp [u, ← pow_mul, mul_comm]]
  rw [hnorm, hp_eq]
  exact mul_le_mul_of_nonneg_right hsqrt_le hu_nn

/-- Reproducing-kernel coherent vector `K_w` in `KrylovChain` with coordinates
`w^n √(choose(2k + n - 1, n))` for `‖w‖ < 1` (totalized to `0` for `1 ≤ ‖w‖`). -/
@[nolint defsWithUnderscore]
noncomputable def su11KernelVec (k : ℝ) (w : ℂ) : KrylovChain :=
  if hw : ‖w‖ < 1 then
    ⟨fun n : ℕ ↦ w ^ n * (Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) : ℂ),
      memℓp_kernelCoord hw⟩
  else 0

/-- Coordinate evaluation of `su11KernelVec` inside the open unit disk `‖w‖ < 1`. -/
@[simp] theorem su11KernelVec_apply {k : ℝ} {w : ℂ} (hw : ‖w‖ < 1) (n : ℕ) :
    su11KernelVec k w n = w ^ n * (Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) : ℂ) := by
  simp [su11KernelVec, hw]

/-- At `w = 0`, `su11KernelVec k 0` is the lowest-weight seed state `krylovState 0`. -/
@[simp] theorem su11KernelVec_zero (k : ℝ) : su11KernelVec k 0 = krylovState 0 := by
  ext n; rcases n with _ | m <;> simp [su11KernelVec]

private lemma one_sub_re_pos_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 0 < (1 - z).re := by
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  simp only [Complex.sub_re, Complex.one_re]; linarith

private lemma re_pos_mem_slitPlane {z : ℂ} (hz : 0 < z.re) : z ∈ Complex.slitPlane :=
  Or.inl hz

private lemma cpow_mul_of_re_pos {a b s : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    (a * b) ^ s = a ^ s * b ^ s := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  have hargA : |a.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha)
  have hargB : |b.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb)
  have hlo : -Real.pi < a.arg + b.arg := by linarith [abs_lt.mp hargA, abs_lt.mp hargB]
  have hhi : a.arg + b.arg ≤ Real.pi := by linarith [abs_lt.mp hargA, abs_lt.mp hargB]
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha0 hb0), Complex.cpow_def_of_ne_zero ha0,
    Complex.cpow_def_of_ne_zero hb0, Complex.log_mul ha0 hb0 ⟨hlo, hhi⟩, add_mul, Complex.exp_add]

private lemma cpow_mul_three_of_re_pos {W A B Z s : ℂ}
    (hW : 0 < W.re) (hA : 0 < A.re) (hB : 0 < B.re) (hZ : 0 < Z.re)
    (hprod : W * A * B = Z) :
    W ^ s * A ^ s * B ^ s = Z ^ s := by
  have hW0 : W ≠ 0 := fun h ↦ by simp [h] at hW
  have hA0 : A ≠ 0 := fun h ↦ by simp [h] at hA
  have hB0 : B ≠ 0 := fun h ↦ by simp [h] at hB
  have hZ0 : Z ≠ 0 := fun h ↦ by simp [h] at hZ
  have hargW : |W.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hW)
  have hargA : |A.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hA)
  have hargB : |B.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hB)
  have hargZ : |Z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hZ)
  have hexp : Complex.exp (Complex.log W + Complex.log A + Complex.log B) =
      Complex.exp (Complex.log Z) := by
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_log hW0, Complex.exp_log hA0,
      Complex.exp_log hB0, Complex.exp_log hZ0, hprod]
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him : W.arg + A.arg + B.arg = Z.arg + (m : ℝ) * (2 * Real.pi) := by
    have h0 := congrArg Complex.im hm
    have hmul : ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
      have : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          ((((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [this]; simp
    simpa [Complex.add_im, Complex.log_im, hmul] using h0
  have hm_abs : |(m : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
    have hdiff : (m : ℝ) * (2 * Real.pi) = W.arg + A.arg + B.arg - Z.arg := by linarith
    rw [hdiff]
    have h1 := abs_lt.mp hargW
    have h2 := abs_lt.mp hargA
    have h3 := abs_lt.mp hargB
    have h4 := abs_lt.mp hargZ
    rw [abs_lt]; constructor <;> linarith
  have hm0 : m = 0 := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at hm_abs
    have hlt : |(m : ℝ)| < 1 := by
      have := (lt_div_iff₀ Real.two_pi_pos).mpr hm_abs
      rwa [div_self Real.two_pi_pos.ne'] at this
    have hlt1 : m < 1 := by exact_mod_cast (abs_lt.mp hlt).2
    have hgt1 : -1 < m := by exact_mod_cast (abs_lt.mp hlt).1
    omega
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
  rw [Complex.cpow_def_of_ne_zero hW0, Complex.cpow_def_of_ne_zero hA0,
    Complex.cpow_def_of_ne_zero hB0, Complex.cpow_def_of_ne_zero hZ0,
    ← Complex.exp_add, ← Complex.exp_add, ← add_mul, ← add_mul, hm]

private lemma cpow_conj_of_re_pos {a : ℂ} (ha : 0 < a.re) (r : ℝ) :
    starRingEnd ℂ (a ^ (r : ℂ)) = (starRingEnd ℂ a) ^ (r : ℂ) := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hsa0 : starRingEnd ℂ a ≠ 0 := star_ne_zero.mpr ha0
  rw [Complex.cpow_def_of_ne_zero ha0, Complex.cpow_def_of_ne_zero hsa0,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    ← Complex.log_conj a (Complex.slitPlane_arg_ne_pi (re_pos_mem_slitPlane ha))]

/-- Reproducing-kernel inner product `⟪K_{w₁}, K_{w₂}⟫ = (1 - w₁* w₂)^{-2k}` for `0 < k` and
`‖w₁‖, ‖w₂‖ < 1`. -/
theorem inner_su11KernelVec {k : ℝ} (hk : 0 < k) {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ < 1) (hw₂ : ‖w₂‖ < 1) :
    ⟪su11KernelVec k w₁, su11KernelVec k w₂⟫_ℂ =
      (1 - starRingEnd ℂ w₁ * w₂) ^ (-2 * k : ℂ) := by
  let z : ℂ := starRingEnd ℂ w₁ * w₂
  have hz_norm : ‖z‖ < 1 := by
    rw [show ‖z‖ = ‖w₁‖ * ‖w₂‖ by rw [norm_mul, Complex.norm_conj]]
    nlinarith [norm_nonneg w₁, norm_nonneg w₂]
  have hz_mem : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]; exact hz_norm
  have hbin := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero
    ((2 * k : ℝ) : ℂ)).hasSum hz_mem
  have hz_ne : 1 - z ≠ 0 := fun h ↦ by
    have := one_sub_re_pos_of_norm_lt_one hz_norm; simp [h] at this
  have hcpow_eq : 1 / (1 - (0 + z)) ^ ((2 * k : ℝ) : ℂ) = (1 - z) ^ (-2 * k : ℂ) := by
    rw [zero_add, one_div, ← Complex.cpow_neg]; congr 2; push_cast; ring
  have hsum_eq : ∑' n : ℕ, ⟪su11KernelVec k w₁ n, su11KernelVec k w₂ n⟫_ℂ =
      (1 - z) ^ (-2 * k : ℂ) := by
    rw [← hcpow_eq, ← hbin.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have hterm : (FormalMultilinearSeries.ofScalars ℂ
        (fun m ↦ Ring.choose (((2 * k : ℝ) : ℂ) + (m : ℂ) - 1) m)) n (fun _ ↦ z) =
        ((Ring.choose (2 * k + (n : ℝ) - 1) n : ℝ) : ℂ) * z ^ n := by
      simp only [FormalMultilinearSeries.ofScalars, smul_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
        smul_eq_mul]; congr 1; rw [Complex.ofReal_choose]; congr 1; push_cast; ring
    have hc_pos : 0 ≤ Ring.choose (2 * k + (n : ℝ) - 1) n := (ring_choose_pos_two_k hk n).le
    rw [RCLike.inner_apply, su11KernelVec_apply hw₁, su11KernelVec_apply hw₂, hterm, map_mul,
      map_pow, Complex.conj_ofReal, mul_pow]
    have hsq : ((Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) : ℂ) *
        (Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) : ℂ)) =
        ((Ring.choose (2 * k + (n : ℝ) - 1) n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc_pos]
    linear_combination (starRingEnd ℂ w₁) ^ n * w₂ ^ n * hsq
  rw [lp.inner_eq_tsum]; exact hsum_eq

private lemma powerSeries_eq_zero_of_ball_eq_zero {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hsum : Summable (fun n : ℕ ↦ ‖c n‖ * R ^ n))
    (hzero : ∀ z : ℂ, ‖z‖ ≤ R → ∑' n : ℕ, c n * z ^ n = 0) (n : ℕ) : c n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hsum_shift : Summable (fun m : ℕ ↦ ‖c (n + 1 + m)‖ * R ^ m) := by
      have h1 := ((summable_nat_add_iff (n + 1)).mpr hsum).div_const (R ^ (n + 1))
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ le_of_eq ?_) h1
      rw [add_comm m (n + 1), pow_add]
      field_simp [pow_ne_zero (n + 1) hR.ne']
    let C : ℝ := ∑' m : ℕ, ‖c (n + 1 + m)‖ * R ^ m
    have hC_nn : 0 ≤ C := tsum_nonneg fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR.le m)
    have hle : ∀ r : ℝ, 0 < r → r ≤ R → ‖c n‖ ≤ r * C := by
      intro r hr0 hrR
      have hzr : ‖(r : ℂ)‖ ≤ R := by simpa [abs_of_pos hr0] using hrR
      have hz0 := hzero (r : ℂ) hzr
      have hsum_r : Summable (fun m : ℕ ↦ c m * (r : ℂ) ^ m) :=
        Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun m ↦ by
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hrR m) (norm_nonneg _))
          hsum
      have hsplit := hsum_r.sum_add_tsum_nat_add (n + 1)
      have hhead : ∑ i ∈ Finset.range (n + 1), c i * (r : ℂ) ^ i = c n * (r : ℂ) ^ n := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi ↦ by
          rw [ih i (Finset.mem_range.mp hi), zero_mul]), zero_add]
      rw [hz0, hhead] at hsplit
      have htail_sum : Summable (fun m : ℕ ↦ c (n + 1 + m) * (r : ℂ) ^ m) :=
        Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun m ↦ by
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hrR m) (norm_nonneg _))
          hsum_shift
      have htail_eq : ∑' m : ℕ, c (m + (n + 1)) * (r : ℂ) ^ (m + (n + 1)) =
          (r : ℂ) ^ n * ((r : ℂ) * ∑' m : ℕ, c (n + 1 + m) * (r : ℂ) ^ m) := by
        rw [← tsum_mul_left, ← tsum_mul_left]
        exact tsum_congr fun m ↦ by rw [add_comm m (n + 1), pow_add, pow_succ]; ring
      have hzero_mul :
          (r : ℂ) ^ n * (c n + (r : ℂ) * ∑' m : ℕ, c (n + 1 + m) * (r : ℂ) ^ m) = 0 := by
        rw [htail_eq] at hsplit; linear_combination hsplit
      have hrn_ne : (r : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr0.ne')
      have hfac := (mul_eq_zero.mp hzero_mul).resolve_left hrn_ne
      have hcn_eq : c n = -(r : ℂ) * ∑' m : ℕ, c (n + 1 + m) * (r : ℂ) ^ m := by
        linear_combination hfac
      have hbound : ‖∑' m : ℕ, c (n + 1 + m) * (r : ℂ) ^ m‖ ≤ C := by
        refine (norm_tsum_le_tsum_norm htail_sum.norm).trans ?_
        refine htail_sum.norm.tsum_le_tsum (fun m ↦ ?_) hsum_shift
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hrR m) (norm_nonneg _)
      calc ‖c n‖ = ‖-(r : ℂ) * ∑' m : ℕ, c (n + 1 + m) * (r : ℂ) ^ m‖ := congrArg norm hcn_eq
        _ = r * ‖∑' m : ℕ, c (n + 1 + m) * (r : ℂ) ^ m‖ := by
            rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        _ ≤ r * C := mul_le_mul_of_nonneg_left hbound hr0.le
    by_contra hne
    have hpos : 0 < ‖c n‖ := norm_pos_iff.mpr hne
    rcases eq_or_lt_of_le hC_nn with hC0 | hCpos
    · have h1 := hle R hR le_rfl
      rw [← hC0, mul_zero] at h1
      linarith
    · let r : ℝ := min R (‖c n‖ / (2 * C))
      have hr0 : 0 < r := lt_min hR (by positivity)
      have h1 := hle r hr0 (min_le_left _ _)
      have h2 : r * C ≤ ‖c n‖ / 2 := by
        calc r * C ≤ (‖c n‖ / (2 * C)) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC_nn
          _ = ‖c n‖ / 2 := by field_simp [hCpos.ne']
      linarith

private abbrev DiskParam := {w : ℂ // ‖w‖ < 1}

private noncomputable def su11ToKernel (k : ℝ) : (DiskParam →₀ ℂ) →ₗ[ℂ] KrylovChain :=
  Finsupp.linearCombination ℂ (fun w : DiskParam ↦ su11KernelVec k w.1)

private lemma denseRange_su11ToKernel {k : ℝ} (hk : 0 < k) : DenseRange (su11ToKernel k) := by
  let S : Submodule ℂ KrylovChain :=
    Submodule.span ℂ (Set.range (fun w : DiskParam ↦ su11KernelVec k w.1))
  have hrange : LinearMap.range (su11ToKernel k) = S := by
    rw [su11ToKernel, Finsupp.range_linearCombination]
  have hbot : Sᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro ψ hψ
    rw [Submodule.mem_orthogonal] at hψ
    rw [Submodule.mem_bot]
    have hzero : ∀ z : ℂ, ‖z‖ ≤ (1 / 2 : ℝ) →
        ∑' n : ℕ, ((Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) : ℂ) * ψ n) * z ^ n = 0 := by
      intro z hz
      have hzn : ‖starRingEnd ℂ z‖ < 1 := by rw [Complex.norm_conj]; linarith
      have hmem : su11KernelVec k (starRingEnd ℂ z) ∈ S :=
        Submodule.subset_span ⟨⟨starRingEnd ℂ z, hzn⟩, rfl⟩
      have h0 : ⟪su11KernelVec k (starRingEnd ℂ z), ψ⟫_ℂ = 0 := hψ _ hmem
      have h0' : ∑' n : ℕ, ⟪su11KernelVec k (starRingEnd ℂ z) n, ψ n⟫_ℂ = 0 := by
        rw [← lp.inner_eq_tsum]; exact h0
      refine h0'.symm.trans (tsum_congr fun n ↦ ?_) |>.symm
      rw [RCLike.inner_apply, su11KernelVec_apply hzn, map_mul, map_pow, Complex.conj_conj,
        Complex.conj_ofReal]
      ring
    have hsum : Summable (fun n : ℕ ↦
        ‖(Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) : ℂ) * ψ n‖ * (1 / 2 : ℝ) ^ n) := by
      have hmem := memℓp_kernelCoord (k := k) (w := (1 / 2 : ℂ)) (by norm_num)
      have hsq1 : Summable (fun n : ℕ ↦
          ‖(1 / 2 : ℂ) ^ n * (Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) : ℂ)‖ ^ 2) := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
          (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp hmem
      have hsq2 : Summable (fun n : ℕ ↦ ‖ψ n‖ ^ 2) := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
          (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp ψ)
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hsq1.add hsq2)
      have hnorm_eq : ‖(1 / 2 : ℂ) ^ n * (Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) : ℂ)‖ =
          (1 / 2 : ℝ) ^ n * Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        norm_num
      have hnorm_lhs : ‖(Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) : ℂ) * ψ n‖ *
            (1 / 2 : ℝ) ^ n =
          ((1 / 2 : ℝ) ^ n * Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n)) * ‖ψ n‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; ring
      rw [hnorm_lhs, ← hnorm_eq]
      nlinarith [sq_nonneg (‖(1 / 2 : ℂ) ^ n *
        (Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) : ℂ)‖ - ‖ψ n‖), norm_nonneg (ψ n),
        norm_nonneg ((1 / 2 : ℂ) ^ n * (Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) : ℂ))]
    ext n
    have hc := powerSeries_eq_zero_of_ball_eq_zero (by norm_num : (0 : ℝ) < 1 / 2) hsum hzero n
    have hsqrt_ne : (Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ring_choose_pos_two_k hk n)).ne'
    exact (mul_eq_zero.mp hc).resolve_left hsqrt_ne
  have htop : S.topologicalClosure = ⊤ := Submodule.topologicalClosure_eq_top_iff.mpr hbot
  rw [DenseRange, show Set.range (su11ToKernel k) = (LinearMap.range (su11ToKernel k) : Set _)
    from rfl, hrange]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr htop

/-- Möbius denominator `i sinh(θ) w + cosh(θ)` arising in the `SU(1,1)` action on the unit disk.
-/
@[nolint defsWithUnderscore]
noncomputable def su11Denom (θ : ℝ) (w : ℂ) : ℂ :=
  Complex.I * (Real.sinh θ : ℂ) * w + (Real.cosh θ : ℂ)

/-- Möbius transformation `(cosh(θ) w - i sinh(θ)) / (i sinh(θ) w + cosh(θ))` on the unit disk.
-/
@[nolint defsWithUnderscore]
noncomputable def su11Mobius (θ : ℝ) (w : ℂ) : ℂ :=
  ((Real.cosh θ : ℂ) * w - Complex.I * (Real.sinh θ : ℂ)) / su11Denom θ w

private lemma su11Denom_re_pos (θ : ℝ) {w : ℂ} (hw : ‖w‖ < 1) : 0 < (su11Denom θ w).re := by
  have h1 : |Real.sinh θ * w.im| < Real.cosh θ := by
    have him : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    calc |Real.sinh θ * w.im| = |Real.sinh θ| * |w.im| := abs_mul _ _
      _ ≤ |Real.sinh θ| * 1 := mul_le_mul_of_nonneg_left (him.trans hw.le) (abs_nonneg _)
      _ = |Real.sinh θ| := mul_one _
      _ < Real.cosh θ := by
          have := Real.cosh_sq_sub_sinh_sq θ
          nlinarith [Real.cosh_pos θ, sq_abs (Real.sinh θ)]
  have hre : (su11Denom θ w).re = Real.cosh θ - Real.sinh θ * w.im := by
    simp only [su11Denom, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  linarith [(abs_lt.mp h1).2]

private lemma norm_su11Mobius_lt_one (θ : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖su11Mobius θ w‖ < 1 := by
  have hden_pos := su11Denom_re_pos θ hw
  have hden_ne : su11Denom θ w ≠ 0 := fun h ↦ by simp [h] at hden_pos
  rw [su11Mobius, norm_div, div_lt_one (norm_pos_iff.mpr hden_ne)]
  have hdiff : Complex.normSq (su11Denom θ w) -
      Complex.normSq ((Real.cosh θ : ℂ) * w - Complex.I * (Real.sinh θ : ℂ)) =
      1 - Complex.normSq w := by
    have hcs := Real.cosh_sq_sub_sinh_sq θ
    simp only [su11Denom, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linear_combination (1 - (w.re ^ 2 + w.im ^ 2)) * hcs
  have hw_sq : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have hsq_lt : Complex.normSq ((Real.cosh θ : ℂ) * w - Complex.I * (Real.sinh θ : ℂ)) <
      Complex.normSq (su11Denom θ w) := by linarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq_lt
  nlinarith [norm_nonneg ((Real.cosh θ : ℂ) * w - Complex.I * (Real.sinh θ : ℂ)),
    norm_nonneg (su11Denom θ w)]

private lemma su11Denom_zero (w : ℂ) : su11Denom 0 w = 1 := by simp [su11Denom]

private lemma su11Mobius_zero (w : ℂ) : su11Mobius 0 w = w := by
  simp [su11Mobius, su11Denom_zero]

private lemma su11Denom_add (θ₁ θ₂ : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    su11Denom θ₁ (su11Mobius θ₂ w) * su11Denom θ₂ w = su11Denom (θ₁ + θ₂) w := by
  have hden2 : su11Denom θ₂ w ≠ 0 := fun h ↦ by
    have := su11Denom_re_pos θ₂ hw; simp [h] at this
  rw [su11Denom, su11Mobius, add_mul, mul_assoc (Complex.I * (Real.sinh θ₁ : ℂ)),
    div_mul_cancel₀ _ hden2]
  simp only [su11Denom, Real.sinh_add, Real.cosh_add, Complex.ofReal_add, Complex.ofReal_mul]
  ring_nf; simp [Complex.I_sq]

private lemma su11Mobius_add (θ₁ θ₂ : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    su11Mobius θ₁ (su11Mobius θ₂ w) = su11Mobius (θ₁ + θ₂) w := by
  have hden2 : su11Denom θ₂ w ≠ 0 := fun h ↦ by
    have := su11Denom_re_pos θ₂ hw; simp [h] at this
  have hden1 : su11Denom θ₁ (su11Mobius θ₂ w) ≠ 0 := fun h ↦ by
    have := su11Denom_re_pos θ₁ (norm_su11Mobius_lt_one θ₂ hw); simp [h] at this
  calc su11Mobius θ₁ (su11Mobius θ₂ w)
      = ((Real.cosh θ₁ : ℂ) * ((Real.cosh θ₂ : ℂ) * w - Complex.I * (Real.sinh θ₂ : ℂ)) /
          su11Denom θ₂ w - Complex.I * (Real.sinh θ₁ : ℂ)) /
          su11Denom θ₁ (su11Mobius θ₂ w) := by
          simp only [su11Mobius, mul_div_assoc]
    _ = ((Real.cosh θ₁ : ℂ) * ((Real.cosh θ₂ : ℂ) * w - Complex.I * (Real.sinh θ₂ : ℂ)) -
          Complex.I * (Real.sinh θ₁ : ℂ) * su11Denom θ₂ w) /
          (su11Denom θ₁ (su11Mobius θ₂ w) * su11Denom θ₂ w) := by
          field_simp [hden1, hden2]
    _ = su11Mobius (θ₁ + θ₂) w := by
          rw [su11Denom_add θ₁ θ₂ hw, su11Mobius]
          congr 1
          simp only [su11Denom, Real.sinh_add, Real.cosh_add, Complex.ofReal_add,
            Complex.ofReal_mul]
          ring_nf; simp [Complex.I_sq]

private lemma one_sub_conj_mul_su11Mobius (θ : ℝ) {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ < 1) (hw₂ : ‖w₂‖ < 1) :
    1 - starRingEnd ℂ (su11Mobius θ w₁) * su11Mobius θ w₂ =
      (1 - starRingEnd ℂ w₁ * w₂) /
        (starRingEnd ℂ (su11Denom θ w₁) * su11Denom θ w₂) := by
  have h1 : su11Denom θ w₁ ≠ 0 := fun h ↦ by
    have := su11Denom_re_pos θ hw₁; simp [h] at this
  have h2 : su11Denom θ w₂ ≠ 0 := fun h ↦ by
    have := su11Denom_re_pos θ hw₂; simp [h] at this
  rw [su11Mobius, su11Mobius, map_div₀]
  have hs1 : starRingEnd ℂ (su11Denom θ w₁) ≠ 0 := star_ne_zero.mpr h1
  field_simp [hs1, h2]
  simp only [su11Denom, map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hcs : ((Real.cosh θ : ℝ) : ℂ) ^ 2 - ((Real.sinh θ : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq θ
  linear_combination (1 - starRingEnd ℂ w₁ * w₂) * hcs +
    ((Real.sinh θ : ℂ) ^ 2 * (1 - starRingEnd ℂ w₁ * w₂)) * Complex.I_sq

private noncomputable def su11ToMobiusVec (k α t : ℝ) : (DiskParam →₀ ℂ) →ₗ[ℂ] KrylovChain :=
  Finsupp.linearCombination ℂ fun w : DiskParam ↦
    (su11Denom (α * t) w.1 ^ (-2 * k : ℂ)) • su11KernelVec k (su11Mobius (α * t) w.1)

private lemma inner_su11MobiusAction {k : ℝ} (hk : 0 < k) (α t : ℝ) {w₁ w₂ : ℂ}
    (hw₁ : ‖w₁‖ < 1) (hw₂ : ‖w₂‖ < 1) :
    ⟪(su11Denom (α * t) w₁ ^ (-2 * k : ℂ)) • su11KernelVec k (su11Mobius (α * t) w₁),
      (su11Denom (α * t) w₂ ^ (-2 * k : ℂ)) • su11KernelVec k (su11Mobius (α * t) w₂)⟫_ℂ =
      ⟪su11KernelVec k w₁, su11KernelVec k w₂⟫_ℂ := by
  have hm₁ := norm_su11Mobius_lt_one (α * t) hw₁
  have hm₂ := norm_su11Mobius_lt_one (α * t) hw₂
  rw [inner_smul_left, inner_smul_right, inner_su11KernelVec hk hm₁ hm₂,
    inner_su11KernelVec hk hw₁ hw₂]
  have hd₁ : 0 < (su11Denom (α * t) w₁).re := su11Denom_re_pos (α * t) hw₁
  have hsd₁ : 0 < (starRingEnd ℂ (su11Denom (α * t) w₁)).re := by simpa using hd₁
  have hd₂ : 0 < (su11Denom (α * t) w₂).re := su11Denom_re_pos (α * t) hw₂
  have h1w_re : 0 < (1 - starRingEnd ℂ w₁ * w₂).re := one_sub_re_pos_of_norm_lt_one <| by
    rw [show ‖starRingEnd ℂ w₁ * w₂‖ = ‖w₁‖ * ‖w₂‖ by rw [norm_mul, Complex.norm_conj]]
    nlinarith [norm_nonneg w₁, norm_nonneg w₂]
  have h1m_re : 0 < (1 - starRingEnd ℂ (su11Mobius (α * t) w₁) * su11Mobius (α * t) w₂).re :=
    one_sub_re_pos_of_norm_lt_one <| by
      rw [show ‖starRingEnd ℂ (su11Mobius (α * t) w₁) * su11Mobius (α * t) w₂‖ =
        ‖su11Mobius (α * t) w₁‖ * ‖su11Mobius (α * t) w₂‖ by rw [norm_mul, Complex.norm_conj]]
      nlinarith [norm_nonneg (su11Mobius (α * t) w₁), norm_nonneg (su11Mobius (α * t) w₂)]
  have hden₁ : su11Denom (α * t) w₁ ≠ 0 := fun h ↦ by simp [h] at hd₁
  have hden₂ : su11Denom (α * t) w₂ ≠ 0 := fun h ↦ by simp [h] at hd₂
  have hprod : (1 - starRingEnd ℂ (su11Mobius (α * t) w₁) * su11Mobius (α * t) w₂) *
      starRingEnd ℂ (su11Denom (α * t) w₁) * su11Denom (α * t) w₂ =
      1 - starRingEnd ℂ w₁ * w₂ := by
    rw [one_sub_conj_mul_su11Mobius (α * t) hw₁ hw₂, mul_assoc]
    exact div_mul_cancel₀ _ (mul_ne_zero (star_ne_zero.mpr hden₁) hden₂)
  have hconj : starRingEnd ℂ (su11Denom (α * t) w₁ ^ (-2 * k : ℂ)) =
      (starRingEnd ℂ (su11Denom (α * t) w₁)) ^ (-2 * k : ℂ) := by
    simpa [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat] using
      cpow_conj_of_re_pos hd₁ (-2 * k)
  rw [← mul_assoc]
  change starRingEnd ℂ (su11Denom (α * t) w₁ ^ (-2 * k : ℂ)) *
      su11Denom (α * t) w₂ ^ (-2 * k : ℂ) *
      (1 - starRingEnd ℂ (su11Mobius (α * t) w₁) * su11Mobius (α * t) w₂) ^ (-2 * k : ℂ) =
      (1 - starRingEnd ℂ w₁ * w₂) ^ (-2 * k : ℂ)
  rw [hconj]
  calc (starRingEnd ℂ (su11Denom (α * t) w₁)) ^ (-2 * k : ℂ) *
        su11Denom (α * t) w₂ ^ (-2 * k : ℂ) *
        (1 - starRingEnd ℂ (su11Mobius (α * t) w₁) * su11Mobius (α * t) w₂) ^ (-2 * k : ℂ)
      = (1 - starRingEnd ℂ (su11Mobius (α * t) w₁) * su11Mobius (α * t) w₂) ^ (-2 * k : ℂ) *
          (starRingEnd ℂ (su11Denom (α * t) w₁)) ^ (-2 * k : ℂ) *
          su11Denom (α * t) w₂ ^ (-2 * k : ℂ) := by ring
    _ = (1 - starRingEnd ℂ w₁ * w₂) ^ (-2 * k : ℂ) :=
        cpow_mul_three_of_re_pos h1m_re hsd₁ hd₂ h1w_re hprod

private lemma norm_su11ToMobiusVec_eq {k : ℝ} (hk : 0 < k) (α t : ℝ) (v : DiskParam →₀ ℂ) :
    ‖su11ToMobiusVec k α t v‖ = ‖su11ToKernel k v‖ := by
  have heq : ⟪su11ToMobiusVec k α t v, su11ToMobiusVec k α t v⟫_ℂ =
      ⟪su11ToKernel k v, su11ToKernel k v⟫_ℂ := by
    simp only [su11ToMobiusVec, su11ToKernel, Finsupp.linearCombination_apply, Finsupp.sum,
      sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
    have hinner := inner_su11MobiusAction hk α t w₂.2 w₁.2
    rw [inner_smul_left, inner_smul_right] at hinner
    linear_combination v w₁ * starRingEnd ℂ (v w₂) * hinner
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at heq
  norm_cast at heq
  nlinarith [norm_nonneg (su11ToMobiusVec k α t v), norm_nonneg (su11ToKernel k v)]

private noncomputable def su11EvolutionIsometry {k : ℝ} (hk : 0 < k) (α t : ℝ) :
    KrylovChain →ₗᵢ[ℂ] KrylovChain :=
  (su11ToMobiusVec k α t).extendOfIsometry (denseRange_su11ToKernel hk)
    (norm_su11ToMobiusVec_eq hk α t)

private lemma su11EvolutionIsometry_su11KernelVec {k : ℝ} (hk : 0 < k) (α t : ℝ)
    {w : ℂ} (hw : ‖w‖ < 1) :
    su11EvolutionIsometry hk α t (su11KernelVec k w) =
      (su11Denom (α * t) w ^ (-2 * k : ℂ)) • su11KernelVec k (su11Mobius (α * t) w) := by
  have heq := LinearMap.extendOfIsometry_eq (su11ToMobiusVec k α t) (denseRange_su11ToKernel hk)
    (norm_su11ToMobiusVec_eq hk α t) (Finsupp.single ⟨w, hw⟩ 1)
  simpa [su11EvolutionIsometry, su11ToKernel, su11ToMobiusVec] using heq

private lemma su11EvolutionIsometry_zero {k : ℝ} (hk : 0 < k) (α : ℝ) :
    su11EvolutionIsometry hk α 0 = LinearIsometry.id := by
  apply LinearIsometry.toContinuousLinearMap_injective
  refine ContinuousLinearMap.ext fun ψ ↦ congrFun ((denseRange_su11ToKernel hk).equalizer
    (su11EvolutionIsometry hk α 0).continuous continuous_id (funext fun v ↦ ?_)) ψ
  simp only [Function.comp_apply, id_eq, su11ToKernel, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum, map_smul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [su11EvolutionIsometry_su11KernelVec hk α 0 w.2, mul_zero, su11Denom_zero, su11Mobius_zero]
  simp

private lemma su11EvolutionIsometry_add {k : ℝ} (hk : 0 < k) (α t₁ t₂ : ℝ) (ψ : KrylovChain) :
    su11EvolutionIsometry hk α (t₁ + t₂) ψ =
      su11EvolutionIsometry hk α t₁ (su11EvolutionIsometry hk α t₂ ψ) := by
  have hclm : (su11EvolutionIsometry hk α (t₁ + t₂)).toContinuousLinearMap =
      ((su11EvolutionIsometry hk α t₁).comp
        (su11EvolutionIsometry hk α t₂)).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun φ ↦ congrFun ((denseRange_su11ToKernel hk).equalizer
      (su11EvolutionIsometry hk α (t₁ + t₂)).continuous
      ((su11EvolutionIsometry hk α t₁).continuous.comp
        (su11EvolutionIsometry hk α t₂).continuous) (funext fun v ↦ ?_)) φ
    simp only [Function.comp_apply, su11ToKernel, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum, map_smul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [su11EvolutionIsometry_su11KernelVec hk α (t₁ + t₂) w.2,
      su11EvolutionIsometry_su11KernelVec hk α t₂ w.2, map_smul,
      su11EvolutionIsometry_su11KernelVec hk α t₁ (norm_su11Mobius_lt_one (α * t₂) w.2),
      mul_add, su11Mobius_add (α * t₁) (α * t₂) w.2]
    have hd1 : 0 < (su11Denom (α * t₁) (su11Mobius (α * t₂) w.1)).re :=
      su11Denom_re_pos (α * t₁) (norm_su11Mobius_lt_one (α * t₂) w.2)
    have hd2 : 0 < (su11Denom (α * t₂) w.1).re := su11Denom_re_pos (α * t₂) w.2
    rw [smul_smul, smul_smul, smul_smul, mul_assoc (v w),
      mul_comm (su11Denom (α * t₂) w.1 ^ (-2 * k : ℂ)),
      ← cpow_mul_of_re_pos hd1 hd2, su11Denom_add (α * t₁) (α * t₂) w.2]
  exact DFunLike.congr_fun hclm ψ

/-- Unitary $D^+(k)$ time-evolution operator `exp(-i α t (L₊ + L₋))` on `KrylovChain` (`0 < k`).
-/
@[nolint defsWithUnderscore]
noncomputable def su11EvolutionOp {k : ℝ} (hk : 0 < k) (α t : ℝ) :
    KrylovChain ≃ₗᵢ[ℂ] KrylovChain where
  toFun := su11EvolutionIsometry hk α t
  map_add' := (su11EvolutionIsometry hk α t).map_add
  map_smul' := (su11EvolutionIsometry hk α t).map_smul
  invFun := su11EvolutionIsometry hk α (-t)
  left_inv ψ := by
    rw [← su11EvolutionIsometry_add hk α (-t) t ψ, neg_add_cancel, su11EvolutionIsometry_zero]
    rfl
  right_inv ψ := by
    rw [← su11EvolutionIsometry_add hk α t (-t) ψ, add_neg_cancel, su11EvolutionIsometry_zero]
    rfl
  norm_map' := (su11EvolutionIsometry hk α t).norm_map

/-- Coordinate / vector action of `su11EvolutionOp` on reproducing kernels `su11KernelVec`. -/
theorem su11EvolutionOp_su11KernelVec {k : ℝ} (hk : 0 < k) (α t : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    su11EvolutionOp hk α t (su11KernelVec k w) =
      (su11Denom (α * t) w ^ (-2 * k : ℂ)) • su11KernelVec k (su11Mobius (α * t) w) :=
  su11EvolutionIsometry_su11KernelVec hk α t hw

/-- Identity at `t = 0`: `su11EvolutionOp hk α 0 = 1`. -/
@[simp] theorem su11EvolutionOp_zero {k : ℝ} (hk : 0 < k) (α : ℝ) :
    su11EvolutionOp hk α 0 = LinearIsometryEquiv.refl ℂ KrylovChain := by
  ext ψ n
  change su11EvolutionIsometry hk α 0 ψ n = ψ n
  rw [su11EvolutionIsometry_zero]; rfl

/-- Adjoint / inverse of `su11EvolutionOp hk α t` is `su11EvolutionOp hk α (-t)`. -/
@[simp] theorem su11EvolutionOp_symm {k : ℝ} (hk : 0 < k) (α t : ℝ) :
    (su11EvolutionOp hk α t).symm = su11EvolutionOp hk α (-t) := by
  ext ψ n; rfl

/-- One-parameter unitary group law `U(t₁ + t₂) = U(t₁) ∘ U(t₂)` on `KrylovChain`. -/
theorem su11EvolutionOp_add {k : ℝ} (hk : 0 < k) (α t₁ t₂ : ℝ) (ψ : KrylovChain) :
    su11EvolutionOp hk α (t₁ + t₂) ψ =
      su11EvolutionOp hk α t₁ (su11EvolutionOp hk α t₂ ψ) :=
  su11EvolutionIsometry_add hk α t₁ t₂ ψ

/-- Exact evolution of the lowest-weight seed state: `U(t) |O₀⟩ = su11CoherentState k α t`
(`main.tex:679-685`). -/
theorem su11EvolutionOp_krylovState_zero {k : ℝ} (hk : 0 < k) (α t : ℝ) :
    su11EvolutionOp hk α t (krylovState 0) = su11CoherentState k α t := by
  rw [← su11KernelVec_zero k, su11EvolutionOp_su11KernelVec hk α t (by norm_num)]
  have hden : su11Denom (α * t) 0 = (Real.cosh (α * t) : ℂ) := by simp [su11Denom]
  have hmob : su11Mobius (α * t) 0 = -Complex.I * (Real.tanh (α * t) : ℂ) := by
    rw [su11Mobius, hden, Real.tanh_eq_sinh_div_cosh]
    simp; ring
  have hm_norm : ‖-Complex.I * (Real.tanh (α * t) : ℂ)‖ < 1 := by
    rw [← hmob]; exact norm_su11Mobius_lt_one (α * t) (by norm_num)
  ext n
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, su11CoherentState_apply,
    su11Amplitude_apply, hden, hmob]
  rw [su11KernelVec_apply hm_norm, Complex.ofReal_cpow (Real.cosh_pos (α * t)).le]
  push_cast; ring

/-- The `n`-th raised lowest-weight vector `(L₊^n |O₀⟩)` in `KrylovChain`. -/
@[nolint defsWithUnderscore]
noncomputable def su11RaiseBasisVec (k : ℝ) (n : ℕ) : KrylovChain :=
  (Real.sqrt ((n.factorial : ℝ) * (ascPochhammer ℝ n).eval (2 * k)) : ℂ) • krylovState n

/-- Agreement of `su11RaiseBasisVec k n` with the `n`-fold raising action
`(su11RaiseAction k)^[n] (krylovState 0)` (`main.tex:608-612`). -/
theorem su11RaiseBasisVec_eq_iterate {k : ℝ} (hk : 0 < k) (n : ℕ) :
    (su11RaiseBasisVec k n : ℕ → ℂ) = (su11RaiseAction k)^[n] (krylovState 0) := by
  induction n with
  | zero => ext m; simp [su11RaiseBasisVec]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    ext m; rcases m with _ | d
    · simp [su11RaiseBasisVec]
    · simp only [su11RaiseBasisVec, su11RaiseAction_succ, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, krylovState_apply]
      by_cases hdn : d = n
      · subst hdn
        have hp : 0 ≤ (ascPochhammer ℝ d).eval (2 * k) :=
          (ascPochhammer_pos d (2 * k) (by positivity)).le
        simp only [↓reduceIte, mul_one, ← Complex.ofReal_mul]
        rw [← Real.sqrt_mul (by positivity : 0 ≤ ((d + 1 : ℝ) * ((d : ℝ) + 2 * k))),
          Nat.factorial_succ, ascPochhammer_succ_right, Polynomial.eval_mul,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
        congr 2; push_cast; ring
      · simp [hdn]

/-- Perelomov disentangled coherent-state series directly in `KrylovChain` (`main.tex:680-685`):
`U(t) |O₀⟩ = (1 - |τ|²)^k ∑_{n ≥ 0} (τ^n / n!) L₊^n |O₀⟩` with `τ = -i tanh(α t)`. -/
theorem su11_perelomov_coherent_series {k : ℝ} (hk : 0 < k) (α t : ℝ) :
    let τ : ℂ := -Complex.I * (Real.tanh (α * t) : ℂ)
    HasSum (fun n : ℕ ↦ (τ ^ n / (n.factorial : ℂ)) • su11RaiseBasisVec k n)
      ((((1 - ‖τ‖ ^ 2) ^ (-k) : ℝ) : ℂ) • su11EvolutionOp hk α t (krylovState 0)) := by
  intro τ
  let ψ : KrylovChain :=
    ((((1 - ‖τ‖ ^ 2) ^ (-k) : ℝ) : ℂ) • su11EvolutionOp hk α t (krylovState 0))
  have hτ : ‖τ‖ ^ 2 = Real.tanh (α * t) ^ 2 := by
    simp only [τ, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have h1u : 0 < 1 - ‖τ‖ ^ 2 := by rw [hτ]; exact sub_pos.mpr (tanh_sq_lt_one' (α * t))
  have hterm (n : ℕ) : (τ ^ n / (n.factorial : ℂ)) • su11RaiseBasisVec k n =
      (ψ n) • krylovState n := by
    have hp : 0 ≤ (ascPochhammer ℝ n).eval (2 * k) :=
      (ascPochhammer_pos n (2 * k) (by positivity)).le
    have hchoose : Real.sqrt ((n.factorial : ℝ) * (ascPochhammer ℝ n).eval (2 * k)) /
        (n.factorial : ℝ) = Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) := by
      rw [ring_choose_eq_ascPochhammer_div (2 * k) n, Real.sqrt_div hp,
        Real.sqrt_mul (Nat.cast_nonneg _)]
      have hsqrt_pos : 0 < Real.sqrt (n.factorial : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))
      field_simp [hsqrt_pos.ne']
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    have hfac_div : (Real.sqrt ((n.factorial : ℝ) * (ascPochhammer ℝ n).eval (2 * k)) : ℂ) /
        (n.factorial : ℂ) = (Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) : ℂ) := by
      exact_mod_cast hchoose
    have hψn : ψ n = (Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) : ℂ) * τ ^ n := by
      have h1 : ψ n = (((1 - ‖τ‖ ^ 2) ^ (-k) : ℝ) : ℂ) * su11Amplitude k α t n := by
        dsimp only [ψ]
        rw [su11EvolutionOp_krylovState_zero hk α t, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          su11CoherentState_apply]
      have hpow_mul : (((1 - ‖τ‖ ^ 2) ^ (-k) : ℝ) : ℂ) *
          (((1 - ‖τ‖ ^ 2) ^ k : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add h1u, neg_add_cancel, Real.rpow_zero,
          Complex.ofReal_one]
      rw [h1, su11Amplitude_eq_perelomov k α t n]
      calc (((1 - ‖τ‖ ^ 2) ^ (-k) : ℝ) : ℂ) *
            ((((1 - ‖τ‖ ^ 2) ^ k : ℝ) : ℂ) * τ ^ n *
              (Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) : ℂ))
          = ((((1 - ‖τ‖ ^ 2) ^ (-k) : ℝ) : ℂ) *
              (((1 - ‖τ‖ ^ 2) ^ k : ℝ) : ℂ)) *
              (Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) : ℂ) * τ ^ n := by
                ring
        _ = (Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) : ℂ) * τ ^ n := by
              rw [hpow_mul, one_mul]
    rw [su11RaiseBasisVec, smul_smul, div_mul_eq_mul_div, mul_div_assoc, hfac_div, mul_comm, hψn]
  simp_rw [hterm]
  have hsum_sq : Summable (fun i : ℕ ↦ ‖ψ i‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp ψ)
  have hfin_sq (s : Finset ℕ) : ‖∑ i ∈ s, (ψ i) • krylovState i‖ ^ 2 = ∑ i ∈ s, ‖ψ i‖ ^ 2 := by
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < 2)
      (∑ i ∈ s, (ψ i) • krylovState i)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
    rw [h1]
    have hpt (j : ℕ) : ‖(∑ i ∈ s, (ψ i) • krylovState i) j‖ ^ 2 =
        if j ∈ s then ‖ψ j‖ ^ 2 else 0 := by
      have hval : (∑ i ∈ s, (ψ i) • krylovState i) j = if j ∈ s then ψ j else 0 := by
        rw [lp.coeFn_sum, Finset.sum_apply]
        by_cases hj : j ∈ s
        · simp only [hj, ↓reduceIte]
          rw [Finset.sum_eq_single j]
          · simp [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, krylovState_apply]
          · intro i _ hi
            simp [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, krylovState_apply, hi.symm]
          · intro hnj; exact absurd hj hnj
        · simp only [hj, ↓reduceIte]
          rw [Finset.sum_eq_zero]
          intro i hi
          have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
          simp [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, krylovState_apply, hij.symm]
      rw [hval]
      split_ifs <;> simp
    simp_rw [hpt]
    exact (tsum_eq_sum (s := s) (fun j hj ↦ by simp [hj])).trans
      (Finset.sum_congr rfl fun j hj ↦ by simp [hj])
  have hsummable : Summable (fun i : ℕ ↦ (ψ i) • krylovState i) := by
    rw [summable_iff_vanishing_norm]
    intro ε hε
    have hvan := summable_iff_vanishing_norm.mp hsum_sq (ε ^ 2) (by positivity)
    obtain ⟨e, he⟩ := hvan
    refine ⟨e, fun s hs ↦ ?_⟩
    have hlt := he s hs
    have hnn : 0 ≤ ∑ i ∈ s, ‖ψ i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg hnn] at hlt
    have hsq : ‖∑ i ∈ s, (ψ i) • krylovState i‖ ^ 2 < ε ^ 2 := (hfin_sq s).symm ▸ hlt
    nlinarith [norm_nonneg (∑ i ∈ s, (ψ i) • krylovState i)]
  rw [hsummable.hasSum_iff_tendsto_nat]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have htail (N : ℕ) : ‖∑ i ∈ Finset.range N, (ψ i) • krylovState i - ψ‖ ^ 2 =
      ∑' m : ℕ, ‖ψ (m + N)‖ ^ 2 := by
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < 2)
      (∑ i ∈ Finset.range N, (ψ i) • krylovState i - ψ)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
    rw [h1]
    have hsum_tail : Summable (fun m : ℕ ↦ ‖ψ (m + N)‖ ^ 2) := (summable_nat_add_iff N).mpr hsum_sq
    have hpt (i : ℕ) : ‖(∑ j ∈ Finset.range N, (ψ j) • krylovState j - ψ) i‖ ^ 2 =
        if i < N then 0 else ‖ψ i‖ ^ 2 := by
      have hval : (∑ j ∈ Finset.range N, (ψ j) • krylovState j - ψ) i =
          if i < N then 0 else -ψ i := by
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply]
        by_cases hi : i < N
        · simp only [hi, ↓reduceIte]
          rw [Finset.sum_eq_single i]
          · simp [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, krylovState_apply]
          · intro j _ hj
            simp [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, krylovState_apply, hj.symm]
          · intro hni; exact absurd (Finset.mem_range.mpr hi) hni
        · simp only [hi, ↓reduceIte]
          rw [Finset.sum_eq_zero]
          · ring
          · intro j hj
            have hij : j ≠ i := fun h ↦ hi (h ▸ Finset.mem_range.mp hj)
            simp [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, krylovState_apply, hij.symm]
      rw [hval]
      split_ifs <;> simp
    simp_rw [hpt]
    have hite : Summable (fun i : ℕ ↦ if i < N then (0 : ℝ) else ‖ψ i‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity)
        (fun i ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hsum_sq
    rw [← hite.sum_add_tsum_nat_add N,
      Finset.sum_eq_zero (fun i hi ↦ by simp [Finset.mem_range.mp hi]), zero_add]
    exact tsum_congr fun m ↦ by simp
  have htend : Filter.Tendsto (fun N : ℕ ↦ ‖∑ i ∈ Finset.range N, (ψ i) • krylovState i - ψ‖ ^ 2)
      Filter.atTop (nhds 0) := by
    have ht0 : Filter.Tendsto (fun N : ℕ ↦ ∑' i : ℕ, ‖ψ i‖ ^ 2 - ∑ i ∈ Finset.range N, ‖ψ i‖ ^ 2)
        Filter.atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := ∑' i : ℕ, ‖ψ i‖ ^ 2)).sub
        hsum_sq.hasSum.tendsto_sum_nat
      rw [sub_self] at h
      exact h
    exact ht0.congr fun N ↦ by rw [htail N]; linarith [hsum_sq.sum_add_tsum_nat_add N]
  have hsqrt : Filter.Tendsto (fun N : ℕ ↦ ‖∑ i ∈ Finset.range N, (ψ i) • krylovState i - ψ‖)
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp htend
  exact hsqrt

private lemma tanh_sq_le_tanh_sq_of_abs_le {x y : ℝ} (hxy : |x| ≤ |y|) :
    Real.tanh x ^ 2 ≤ Real.tanh y ^ 2 := by
  have hcosh_le : Real.cosh x ≤ Real.cosh y := by
    rw [← Real.cosh_abs x, ← Real.cosh_abs y, Real.cosh_eq, Real.cosh_eq]
    have hdiff : Real.exp (-|x|) - Real.exp (-|y|) =
        Real.exp (-|x| - |y|) * (Real.exp |y| - Real.exp |x|) := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add]; ring_nf
    have h1 : 0 ≤ Real.exp |y| - Real.exp |x| := sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)
    have h2 : Real.exp (-|x| - |y|) ≤ 1 := Real.exp_le_one_iff.mpr (by
      linarith [abs_nonneg x, abs_nonneg y])
    have h3 : Real.exp (-|x|) - Real.exp (-|y|) ≤ Real.exp |y| - Real.exp |x| := by
      rw [hdiff]; exact mul_le_of_le_one_left h1 h2
    linarith
  have hcx : 0 < Real.cosh x := Real.cosh_pos x
  have hsq_le : Real.cosh x ^ 2 ≤ Real.cosh y ^ 2 := pow_le_pow_left₀ hcx.le hcosh_le 2
  have hinv : 1 / Real.cosh y ^ 2 ≤ 1 / Real.cosh x ^ 2 :=
    one_div_le_one_div_of_le (pow_pos hcx 2) hsq_le
  rw [← Real.one_sub_tanh_sq x, ← Real.one_sub_tanh_sq y] at hinv
  linarith

private lemma su11CoherentState_deriv_majorant {k : ℝ} (hk : 0 < k) (α u₀ : ℝ)
    (hu₀ : 0 ≤ u₀) (hu₁ : u₀ < 1) :
    ∃ M : ℕ → ℝ, (∀ n : ℕ, 0 ≤ M n) ∧ Summable M ∧
      ∀ s : ℝ, Real.tanh (α * s) ^ 2 ≤ u₀ → ∀ n : ℕ,
        ‖-Complex.I * su11DeformedAction k α 0 (su11CoherentState k α s) n‖ ^ 2 ≤ M n := by
  let r : ℝ := (1 + u₀) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hur : u₀ ≤ r := by dsimp [r]; linarith
  have hpow_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, (m + 2 * k + 1 : ℝ) ^ 2 * u₀ ^ m ≤ C * r ^ m := by
    rcases eq_or_lt_of_le hu₀ with hu_eq | hu_pos
    · refine ⟨(2 * k + 1) ^ 2, by positivity, fun m ↦ ?_⟩
      rcases m with _ | d
      · simp [← hu_eq]
      · rw [← hu_eq, zero_pow (Nat.succ_ne_zero d), mul_zero]; positivity
    · have hu_lt_r : u₀ < r := by dsimp [r]; linarith
      have hr_u : 1 < r / u₀ := (one_lt_div hu_pos).mpr hu_lt_r
      let p : ℝ := Real.sqrt (r / u₀)
      have hp1 : 1 < p := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one hr_u
      let δ : ℝ := p - 1
      have hδ0 : 0 < δ := sub_pos.mpr hp1
      let C : ℝ := 2 / δ ^ 2 + 2 * (2 * k + 1) ^ 2
      refine ⟨C, by positivity, fun m ↦ ?_⟩
      have hbern : 1 + (m : ℝ) * δ ≤ p ^ m := by
        simpa [δ] using one_add_mul_le_pow (by linarith : -2 ≤ δ) m
      have hsq_m : ((m : ℝ) * δ) ^ 2 ≤ (p ^ m) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hp2 : (p ^ m) ^ 2 = (r / u₀) ^ m := by
        rw [← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt (div_pos hr0 hu_pos).le]
      have hm_le : (m : ℝ) ^ 2 ≤ (1 / δ ^ 2) * (r / u₀) ^ m := by
        rw [mul_pow] at hsq_m
        have h := (le_div_iff₀ (sq_pos_of_pos hδ0)).mpr hsq_m
        rw [div_eq_mul_inv, mul_comm _ (δ ^ 2)⁻¹, ← one_div, hp2] at h
        exact h
      have h1_le : 1 ≤ (r / u₀) ^ m := one_le_pow₀ hr_u.le
      have hsum_le : (m + 2 * k + 1 : ℝ) ^ 2 ≤ C * (r / u₀) ^ m := by
        have h2 : (m + 2 * k + 1 : ℝ) ^ 2 ≤ 2 * (m : ℝ) ^ 2 + 2 * (2 * k + 1) ^ 2 := by
          nlinarith [sq_nonneg ((m : ℝ) - (2 * k + 1))]
        calc (m + 2 * k + 1 : ℝ) ^ 2
            ≤ 2 * (m : ℝ) ^ 2 + 2 * (2 * k + 1) ^ 2 := h2
          _ ≤ 2 * ((1 / δ ^ 2) * (r / u₀) ^ m) + 2 * (2 * k + 1) ^ 2 * (r / u₀) ^ m :=
              add_le_add (mul_le_mul_of_nonneg_left hm_le zero_le_two)
                (le_mul_of_one_le_right (by positivity) h1_le)
          _ = C * (r / u₀) ^ m := by dsimp [C]; ring
      calc (m + 2 * k + 1 : ℝ) ^ 2 * u₀ ^ m
          ≤ (C * (r / u₀) ^ m) * u₀ ^ m := mul_le_mul_of_nonneg_right hsum_le (pow_nonneg hu₀ m)
        _ = C * r ^ m := by rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero m hu_pos.ne')]
  obtain ⟨C, hC0, hC⟩ := hpow_bdd
  let T : ℕ → ℝ := fun m ↦ 4 * α ^ 2 * C * (Ring.choose (2 * k + (m : ℝ) - 1) m * r ^ m)
  have hT : Summable T := ((hasSum_binomial_rpow' (2 * k) hr0.le hr1).summable).mul_left _
  let M : ℕ → ℝ := fun n ↦ T (n + 1) + T (n - 1)
  have hT_nn (m : ℕ) : 0 ≤ T m :=
    mul_nonneg (by positivity) (mul_nonneg (ring_choose_pos_two_k hk m).le (pow_nonneg hr0.le m))
  have hM_sum : Summable M :=
    ((summable_nat_add_iff 1).mpr hT).add ((summable_nat_add_iff 1).mp (by simpa using hT))
  refine ⟨M, fun n ↦ add_nonneg (hT_nn (n + 1)) (hT_nn (n - 1)), hM_sum, fun s hs n ↦ ?_⟩
  rw [su11DeformedAction_zero_drift, tightBindingAction_apply, norm_mul, norm_neg, Complex.norm_I,
    one_mul]
  have htri := norm_add_le
    ((su11Lanczos k α (n + 1) : ℂ) * su11CoherentState k α s (n + 1))
    ((su11Lanczos k α n : ℂ) * su11CoherentState k α s (n - 1))
  have htri_sq : ‖(su11Lanczos k α (n + 1) : ℂ) * su11CoherentState k α s (n + 1) +
      (su11Lanczos k α n : ℂ) * su11CoherentState k α s (n - 1)‖ ^ 2 ≤
      (‖(su11Lanczos k α (n + 1) : ℂ) * su11CoherentState k α s (n + 1)‖ +
        ‖(su11Lanczos k α n : ℂ) * su11CoherentState k α s (n - 1)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq_le : ‖(su11Lanczos k α (n + 1) : ℂ) * su11CoherentState k α s (n + 1) +
      (su11Lanczos k α n : ℂ) * su11CoherentState k α s (n - 1)‖ ^ 2 ≤
      2 * ‖(su11Lanczos k α (n + 1) : ℂ) * su11CoherentState k α s (n + 1)‖ ^ 2 +
      2 * ‖(su11Lanczos k α n : ℂ) * su11CoherentState k α s (n - 1)‖ ^ 2 := by
    linarith [htri_sq, sq_nonneg
      (‖(su11Lanczos k α (n + 1) : ℂ) * su11CoherentState k α s (n + 1)‖ -
        ‖(su11Lanczos k α n : ℂ) * su11CoherentState k α s (n - 1)‖)]
  have hamp_sq (m : ℕ) : ‖su11CoherentState k α s m‖ ^ 2 ≤
      Ring.choose (2 * k + (m : ℝ) - 1) m * u₀ ^ m := by
    have hp := su11SpreadProb_eq hk α s m
    rw [spreadProb_apply] at hp
    rw [su11CoherentState_apply, hp, pow_mul]
    have hcosh : (1 : ℝ) ≤ Real.cosh (α * s) ^ (4 * k) :=
      Real.one_le_rpow (Real.one_le_cosh _) (by positivity)
    refine (div_le_self (mul_nonneg (ring_choose_pos_two_k hk m).le (pow_nonneg (sq_nonneg _) m))
      hcosh).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hs _)
      (ring_choose_pos_two_k hk m).le
  have hbm_le (m : ℕ) : ‖(su11Lanczos k α (m + 1) : ℂ)‖ ^ 2 ≤
      α ^ 2 * ((m + 1 : ℕ) + 2 * k + 1 : ℝ) ^ 2 := by
    rw [Complex.norm_real, su11Lanczos_succ, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg α)
    push_cast; nlinarith [show (0 : ℝ) ≤ m by positivity, hk.le]
  have hprod_le (m : ℕ) :
      2 * ‖(su11Lanczos k α (m + 1) : ℂ) * su11CoherentState k α s (m + 1)‖ ^ 2 ≤ T (m + 1) := by
    rw [norm_mul, mul_pow]
    have h1 := mul_le_mul (hbm_le m) (hamp_sq (m + 1)) (by positivity) (by positivity)
    have h2 : α ^ 2 * ((m + 1 : ℕ) + 2 * k + 1 : ℝ) ^ 2 *
        (Ring.choose (2 * k + ((m + 1 : ℕ) : ℝ) - 1) (m + 1) * u₀ ^ (m + 1)) ≤
        α ^ 2 * C * (Ring.choose (2 * k + ((m + 1 : ℕ) : ℝ) - 1) (m + 1) * r ^ (m + 1)) := by
      have hCm := hC (m + 1)
      have hc := (ring_choose_pos_two_k hk (m + 1)).le
      calc α ^ 2 * ((m + 1 : ℕ) + 2 * k + 1 : ℝ) ^ 2 *
            (Ring.choose (2 * k + ((m + 1 : ℕ) : ℝ) - 1) (m + 1) * u₀ ^ (m + 1))
          = α ^ 2 * Ring.choose (2 * k + ((m + 1 : ℕ) : ℝ) - 1) (m + 1) *
              (((m + 1 : ℕ) + 2 * k + 1 : ℝ) ^ 2 * u₀ ^ (m + 1)) := by ring
        _ ≤ α ^ 2 * Ring.choose (2 * k + ((m + 1 : ℕ) : ℝ) - 1) (m + 1) * (C * r ^ (m + 1)) :=
              mul_le_mul_of_nonneg_left hCm (mul_nonneg (sq_nonneg _) hc)
        _ = α ^ 2 * C * (Ring.choose (2 * k + ((m + 1 : ℕ) : ℝ) - 1) (m + 1) * r ^ (m + 1)) := by
              ring
    have h3 : 2 * (α ^ 2 * C * (Ring.choose (2 * k + ((m + 1 : ℕ) : ℝ) - 1) (m + 1) *
        r ^ (m + 1))) ≤ T (m + 1) := by
      dsimp [T]
      have hnn : 0 ≤ α ^ 2 * C *
          (Ring.choose (2 * k + ((m + 1 : ℕ) : ℝ) - 1) (m + 1) * r ^ (m + 1)) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) hC0)
          (mul_nonneg (ring_choose_pos_two_k hk (m + 1)).le (pow_nonneg hr0.le _))
      linarith
    linarith
  have hup_le := hprod_le n
  have hlow_le : 2 * ‖(su11Lanczos k α n : ℂ) * su11CoherentState k α s (n - 1)‖ ^ 2 ≤
      T (n - 1) := by
    rcases n with _ | d
    · rw [su11Lanczos_zero, Complex.ofReal_zero, zero_mul, norm_zero]
      norm_num
      exact hT_nn 0
    · simp only [Nat.add_sub_cancel]
      rw [norm_mul, mul_pow]
      have hbm : ‖(su11Lanczos k α (d + 1) : ℂ)‖ ^ 2 ≤ α ^ 2 * (d + 2 * k + 1 : ℝ) ^ 2 := by
        rw [Complex.norm_real, su11Lanczos_succ, Real.norm_eq_abs, sq_abs, mul_pow,
          Real.sq_sqrt (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg α)
        nlinarith [show (0 : ℝ) ≤ d by positivity, hk.le]
      have h1 := mul_le_mul hbm (hamp_sq d) (by positivity) (by positivity)
      have h2 : α ^ 2 * (d + 2 * k + 1 : ℝ) ^ 2 *
          (Ring.choose (2 * k + (d : ℝ) - 1) d * u₀ ^ d) ≤
          α ^ 2 * C * (Ring.choose (2 * k + (d : ℝ) - 1) d * r ^ d) := by
        have hCd := hC d
        have hc := (ring_choose_pos_two_k hk d).le
        calc α ^ 2 * (d + 2 * k + 1 : ℝ) ^ 2 * (Ring.choose (2 * k + (d : ℝ) - 1) d * u₀ ^ d)
            = α ^ 2 * Ring.choose (2 * k + (d : ℝ) - 1) d *
                ((d + 2 * k + 1 : ℝ) ^ 2 * u₀ ^ d) := by ring
          _ ≤ α ^ 2 * Ring.choose (2 * k + (d : ℝ) - 1) d * (C * r ^ d) :=
                mul_le_mul_of_nonneg_left hCd (mul_nonneg (sq_nonneg _) hc)
          _ = α ^ 2 * C * (Ring.choose (2 * k + (d : ℝ) - 1) d * r ^ d) := by ring
      have h3 : 2 * (α ^ 2 * C * (Ring.choose (2 * k + (d : ℝ) - 1) d * r ^ d)) ≤ T d := by
        dsimp [T]
        have hnn : 0 ≤ α ^ 2 * C * (Ring.choose (2 * k + (d : ℝ) - 1) d * r ^ d) :=
          mul_nonneg (mul_nonneg (sq_nonneg _) hC0)
            (mul_nonneg (ring_choose_pos_two_k hk d).le (pow_nonneg hr0.le _))
        linarith
      linarith
  exact hsq_le.trans (add_le_add hup_le hlow_le)

/-- Exact Hilbert-space Schrödinger ODE
`d/dt su11CoherentState k α t = -i ℒ su11CoherentState k α t` in `KrylovChain` norm (`0 < k`),
where `ℒ` is the tight-binding Liouvillian `su11DeformedAction k α 0`. -/
theorem hasDerivAt_su11CoherentState {k : ℝ} (hk : 0 < k) (α t : ℝ) :
    ∃ derivVec : KrylovChain,
      (∀ n : ℕ, derivVec n =
        -Complex.I * su11DeformedAction k α 0 (su11CoherentState k α t) n) ∧
      HasDerivAt (su11CoherentState k α) derivVec t := by
  let u₀ : ℝ := Real.tanh (|α| * (|t| + 1)) ^ 2
  obtain ⟨M, hM_nn, hM_sum, hM_bnd⟩ :=
    su11CoherentState_deriv_majorant hk α u₀ (sq_nonneg _) (tanh_sq_lt_one' _)
  have hu_at (s : ℝ) (hs : |s - t| ≤ 1) : Real.tanh (α * s) ^ 2 ≤ u₀ := by
    refine tanh_sq_le_tanh_sq_of_abs_le ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg (abs_nonneg α) (by positivity : 0 ≤ |t| + 1))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
    have htri : |s| = |(s - t) + t| := by ring_nf
    rw [htri]
    exact (abs_add_le (s - t) t).trans (by linarith)
  have hmem : Memℓp (fun n : ℕ ↦
      -Complex.I * su11DeformedAction k α 0 (su11CoherentState k α t) n) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun n ↦ hM_bnd t (hu_at t (by simp)) n) hM_sum
  let derivVec : KrylovChain := ⟨_, hmem⟩
  refine ⟨derivVec, fun n ↦ rfl, ?_⟩
  have hcoord : ∀ s n, HasDerivAt (fun u ↦ su11Amplitude k α u n)
      (-Complex.I * su11DeformedAction k α 0 (su11CoherentState k α s) n) s := by
    intro s n
    have htb := (isTightBindingWavefunction_iff (su11Lanczos k α) (su11Amplitude k α)).mp
      (isTightBindingWavefunction_su11 hk α) s n
    have hfun : (su11CoherentState k α s : ℕ → ℂ) = su11Amplitude k α s :=
      funext fun m ↦ su11CoherentState_apply k α s m
    rw [su11DeformedAction_zero_drift, hfun]
    exact htb
  have hsub_pt : ∀ (u v : KrylovChain) (m : ℕ), (u - v) m = u m - v m := by
    intro u v m; simp
  have hsmul_pt : ∀ (r : ℝ) (u : KrylovChain) (m : ℕ), (r • u) m = (r : ℂ) * u m := by
    intro r u m; simp [Complex.real_smul]
  have hslope_bnd (t' : ℝ) (ht' : |t' - t| ≤ 1) (hne : t' ≠ t) (n : ℕ) :
      ‖(slope (su11CoherentState k α) t t' - derivVec) n‖ ^ 2 ≤ 4 * M n := by
    let g : ℝ → ℂ := fun u ↦ su11Amplitude k α u n - (u : ℂ) * derivVec n
    have hg_deriv (u : ℝ) (hu : u ∈ Set.uIcc t t') :
        HasDerivAt g (-Complex.I * su11DeformedAction k α 0 (su11CoherentState k α u) n -
          derivVec n) u := by
      have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * derivVec n) (derivVec n) u := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := u)).mul_const (derivVec n)
      exact (hcoord u n).sub hlin
    have hg_norm (u : ℝ) (hu : u ∈ Set.uIcc t t') :
        ‖-Complex.I * su11DeformedAction k α 0 (su11CoherentState k α u) n - derivVec n‖ ≤
          2 * Real.sqrt (M n) := by
      have hut : |u - t| ≤ 1 := by
        rcases le_total t t' with hle | hle
        · rw [Set.uIcc_of_le hle] at hu
          rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [abs_le.mp ht', hu.2]
        · rw [Set.uIcc_of_ge hle] at hu
          rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]; linarith [abs_le.mp ht', hu.1]
      have h1 : ‖-Complex.I * su11DeformedAction k α 0 (su11CoherentState k α u) n‖ ≤
          Real.sqrt (M n) :=
        Real.le_sqrt_of_sq_le (hM_bnd u (hu_at u hut) n)
      have h2 : ‖derivVec n‖ ≤ Real.sqrt (M n) :=
        Real.le_sqrt_of_sq_le (hM_bnd t (hu_at t (by simp)) n)
      calc ‖-Complex.I * su11DeformedAction k α 0 (su11CoherentState k α u) n - derivVec n‖
          ≤ ‖-Complex.I * su11DeformedAction k α 0 (su11CoherentState k α u) n‖ +
              ‖derivVec n‖ := norm_sub_le _ _
        _ ≤ Real.sqrt (M n) + Real.sqrt (M n) := add_le_add h1 h2
        _ = 2 * Real.sqrt (M n) := by ring
    have hmvt := (convex_uIcc t t').norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hg_deriv u hu).hasDerivWithinAt) hg_norm Set.left_mem_uIcc Set.right_mem_uIcc
    have hg_diff : g t' - g t =
        (su11CoherentState k α t' n - su11CoherentState k α t n) -
          ((t' - t : ℝ) : ℂ) * derivVec n := by
      dsimp [g]; rw [su11CoherentState_apply, su11CoherentState_apply]; push_cast; ring
    rw [hg_diff, Real.norm_eq_abs] at hmvt
    have hdt : |t' - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
    have hcoord_eq : (slope (su11CoherentState k α) t t' - derivVec) n =
        (((t' - t)⁻¹ : ℝ) : ℂ) *
          ((su11CoherentState k α t' n - su11CoherentState k α t n) -
            ((t' - t : ℝ) : ℂ) * derivVec n) := by
      rw [hsub_pt, slope_def_module, hsmul_pt, hsub_pt]
      have hinv : (((t' - t)⁻¹ : ℝ) : ℂ) * ((t' - t : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), Complex.ofReal_one]
      linear_combination (derivVec n) * hinv
    have hnorm_slope : ‖(slope (su11CoherentState k α) t t' - derivVec) n‖ ≤
        2 * Real.sqrt (M n) := by
      rw [hcoord_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
      calc |t' - t|⁻¹ * ‖(su11CoherentState k α t' n - su11CoherentState k α t n) -
              ((t' - t : ℝ) : ℂ) * derivVec n‖
          ≤ |t' - t|⁻¹ * (2 * Real.sqrt (M n) * |t' - t|) :=
            mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg _))
        _ = 2 * Real.sqrt (M n) := by field_simp [hdt]
    calc ‖(slope (su11CoherentState k α) t t' - derivVec) n‖ ^ 2
        ≤ (2 * Real.sqrt (M n)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_slope 2
      _ = 4 * M n := by rw [mul_pow, Real.sq_sqrt (hM_nn n)]; ring
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have hsum4M : Summable (fun n : ℕ ↦ 4 * M n) := hM_sum.mul_left 4
  have htail_lim : Filter.Tendsto (fun N : ℕ ↦ ∑' m : ℕ, 4 * M (m + N)) Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun N : ℕ ↦ ∑' n : ℕ, 4 * M n - ∑ n ∈ Finset.range N, 4 * M n)
        Filter.atTop (nhds 0) := by
      simpa [sub_self] using
        (tendsto_const_nhds (x := ∑' n : ℕ, 4 * M n)).sub hsum4M.hasSum.tendsto_sum_nat
    refine ht.congr fun N ↦ ?_
    linarith [hsum4M.sum_add_tsum_nat_add N]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail_lim (ε ^ 2 / 2) (by positivity)
  have htail_lt : ∑' m : ℕ, 4 * M (m + N) < ε ^ 2 / 2 := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun m ↦ mul_nonneg (by norm_num)
      (hM_nn _))] at h1
    exact h1
  let δn : ℝ := Real.sqrt (ε ^ 2 / (2 * ((N + 1 : ℕ) : ℝ)))
  have hδn : 0 < δn := Real.sqrt_pos.mpr (by positivity)
  have hcoord_ev (n : ℕ) :
      ∀ᶠ t' in nhdsWithin t {t}ᶜ, ‖(slope (su11CoherentState k α) t t' - derivVec) n‖ < δn := by
    have htend : Filter.Tendsto (fun t' ↦ slope (fun u ↦ su11Amplitude k α u n) t t')
        (nhdsWithin t {t}ᶜ) (nhds (derivVec n)) :=
      hasDerivAt_iff_tendsto_slope.mp (hcoord t n)
    have h1 := Metric.tendsto_nhds.mp htend δn hδn
    filter_upwards [h1] with t' ht'
    have hcongr : ‖(slope (su11CoherentState k α) t t' - derivVec) n‖ =
        dist (slope (fun u ↦ su11Amplitude k α u n) t t') (derivVec n) := by
      rw [dist_eq_norm, hsub_pt, slope_def_module, slope_def_module, hsmul_pt, hsub_pt,
        Complex.real_smul, su11CoherentState_apply, su11CoherentState_apply]
    rw [hcongr]; exact ht'
  have hfin_ev : ∀ᶠ t' in nhdsWithin t {t}ᶜ,
      ∀ n ∈ Finset.range N, ‖(slope (su11CoherentState k α) t t' - derivVec) n‖ < δn :=
    (Finset.eventually_all (Finset.range N)).mpr fun n _ ↦ hcoord_ev n
  have hball_ev : ∀ᶠ t' in nhdsWithin t {t}ᶜ, |t' - t| ≤ 1 := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [Metric.closedBall_mem_nhds t zero_lt_one] with t' ht'
    simpa [Metric.mem_closedBall, Real.dist_eq] using ht'
  have hne_ev : ∀ᶠ t' in nhdsWithin t {t}ᶜ, t' ≠ t := eventually_nhdsWithin_of_forall fun _ h ↦ h
  filter_upwards [hfin_ev, hball_ev, hne_ev] with t' hfin hball hne
  rw [dist_eq_norm]
  have hlp : ‖slope (su11CoherentState k α) t t' - derivVec‖ ^ 2 =
      ∑' n : ℕ, ‖(slope (su11CoherentState k α) t t' - derivVec) n‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < 2)
        (slope (su11CoherentState k α) t t' - derivVec)
  have hsum_s : Summable (fun n : ℕ ↦ ‖(slope (su11CoherentState k α) t t' - derivVec) n‖ ^ 2) :=
    by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
          (lp.memℓp (slope (su11CoherentState k α) t t' - derivVec))
  have hsplit := hsum_s.sum_add_tsum_nat_add N
  have hhead_lt : ∑ n ∈ Finset.range N,
      ‖(slope (su11CoherentState k α) t t' - derivVec) n‖ ^ 2 < ε ^ 2 / 2 := by
    have hle : ∑ n ∈ Finset.range N, ‖(slope (su11CoherentState k α) t t' - derivVec) n‖ ^ 2 ≤
        ∑ _n ∈ Finset.range N, δn ^ 2 :=
      Finset.sum_le_sum fun n hn ↦ pow_le_pow_left₀ (norm_nonneg _) (hfin n hn).le 2
    have hsq_δ : δn ^ 2 = ε ^ 2 / (2 * ((N + 1 : ℕ) : ℝ)) := Real.sq_sqrt (by positivity)
    calc ∑ n ∈ Finset.range N, ‖(slope (su11CoherentState k α) t t' - derivVec) n‖ ^ 2
        ≤ (N : ℝ) * δn ^ 2 := by simpa using hle
      _ = (N : ℝ) / ((N + 1 : ℕ) : ℝ) * (ε ^ 2 / 2) := by rw [hsq_δ]; ring
      _ < 1 * (ε ^ 2 / 2) := by
          gcongr
          rw [div_lt_one (by positivity)]; push_cast; linarith
      _ = ε ^ 2 / 2 := one_mul _
  have htail_le : ∑' m : ℕ, ‖(slope (su11CoherentState k α) t t' - derivVec) (m + N)‖ ^ 2 ≤
      ∑' m : ℕ, 4 * M (m + N) :=
    ((summable_nat_add_iff N).mpr hsum_s).tsum_le_tsum
      (fun m ↦ hslope_bnd t' hball hne (m + N)) ((summable_nat_add_iff N).mpr hsum4M)
  have hsq_lt : ‖slope (su11CoherentState k α) t t' - derivVec‖ ^ 2 < ε ^ 2 := by
    rw [hlp, ← hsplit]; linarith
  nlinarith [norm_nonneg (slope (su11CoherentState k α) t t' - derivVec)]

/-- Cartan adjoint conjugation identity on `KrylovChain` (`main.tex:692-694`):
`e^{i χ (L₀ - k)} L₊ e^{-i χ (L₀ - k)} φ = e^{i χ} L₊ φ`. -/
theorem su11PhaseOp_conj_su11RaiseAction (k : ℝ) (χ : ℝ) (φ : KrylovChain) (n : ℕ) :
    su11RaiseAction k (su11PhaseOp (-χ) φ) n *
        Complex.exp (Complex.I * (χ : ℂ) * (n : ℂ)) =
      Complex.exp (Complex.I * (χ : ℂ)) * su11RaiseAction k φ n := by
  rcases n with _ | m
  · simp
  · simp only [su11RaiseAction_succ, su11PhaseOp_apply]
    have hexp : Complex.exp (Complex.I * ((-χ : ℝ) : ℂ) * (m : ℂ)) *
        Complex.exp (Complex.I * (χ : ℂ) * ((m + 1 : ℕ) : ℂ)) =
        Complex.exp (Complex.I * (χ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (Real.sqrt (((m + 1 : ℝ) * ((m : ℝ) + 2 * k))) : ℂ) *
          (Complex.exp (Complex.I * ((-χ : ℝ) : ℂ) * (m : ℂ)) * φ m) *
          Complex.exp (Complex.I * (χ : ℂ) * ((m + 1 : ℕ) : ℂ))
        = (Real.sqrt (((m + 1 : ℝ) * ((m : ℝ) + 2 * k))) : ℂ) * φ m *
            (Complex.exp (Complex.I * ((-χ : ℝ) : ℂ) * (m : ℂ)) *
              Complex.exp (Complex.I * (χ : ℂ) * ((m + 1 : ℕ) : ℂ))) := by ring
      _ = Complex.exp (Complex.I * (χ : ℂ)) *
            ((Real.sqrt (((m + 1 : ℝ) * ((m : ℝ) + 2 * k))) : ℂ) * φ m) := by
          rw [hexp]; ring

/-- Operator-level Schwinger--Keldysh generating functional directly via `su11EvolutionOp` on
`D^+(k)` (`main.tex:647-653`): `Z(χ) = ⟨O₀ | e^{i ℒ t} e^{i χ (L₀ - k)} e^{-i ℒ t} | O₀⟩`. -/
theorem su11SKGenFun_eq_inner_evolutionOp {k : ℝ} (hk : 0 < k) (α t χ : ℝ) :
    su11SKGenFun k α t χ =
      ⟪krylovState 0,
        su11EvolutionOp hk α (-t) (su11PhaseOp χ (su11EvolutionOp hk α t (krylovState 0)))⟫_ℂ := by
  rw [su11SKGenFun_eq_inner_phaseOp, ← su11EvolutionOp_krylovState_zero hk α t,
    ← su11EvolutionOp_symm hk α t, LinearIsometryEquiv.inner_map_eq_flip]

end Papers.arxiv_2602_02106
