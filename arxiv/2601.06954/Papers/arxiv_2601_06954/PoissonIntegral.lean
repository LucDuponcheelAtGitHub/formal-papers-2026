module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger Boche, Volker Pohl, H. Vincent Poor,
   "Arithmetic Complexity of Solutions of the Dirichlet Problem", arXiv:2601.06954,
   https://arxiv.org/abs/2601.06954, DOI: https://doi.org/10.1016/j.acha.2026.101939. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06954.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 7 of `arXiv:2601.06954`: Solution of the Dirichlet Problem by the Poisson Integral

Complete Lean 4 formalization of Section 7 of H. Boche, V. Pohl, and H. Vincent Poor,
*"Arithmetic Complexity of Solutions of the Dirichlet Problem"* (`arXiv:2601.06954`):

* **Theorem 7 (`thm:MainThm2`)**:
  1. (`thm7_exists_computableHalfSobolev_continuous_eval_eq`): for every `θ ∈ Δ₁` and every weakly
     computable real number `α ∈ C₂`, there exists `f_* ∈ H^{1/2}_c(∂𝔻) ∩ C(∂𝔻)` such that
     `f_*(e^{iθ}) = α` (equivalently, `lim_{r → 1⁻} P[f_*](r e^{iθ}) = α`).
  2. (`thm7_eval_mem_delta2_of_computableL2_continuous`): for every `θ ∈ Δ₁` and every
     `f ∈ L²_c(∂𝔻) ∩ C(∂𝔻)`, the radial boundary value `f(e^{iθ}) = lim_{r → 1⁻} P[f](r e^{iθ})`
     lies in `Δ₂` (hence the same holds for every `f ∈ H^{1/2}_c(∂𝔻) ∩ C(∂𝔻)`).
* **Corollary 8 (`cor:NotBanachMazurComputable`)**: for every `θ ∈ Δ₁`, there exists
  `f_* ∈ H^{1/2}_c(∂𝔻) ∩ C(∂𝔻)` that is neither Banach–Mazur computable nor in `C_c(∂𝔻)`, with
  `f_*(e^{iθ}) ∉ Δ₁`.
* **Strict space inclusion (`computableHalfSobolev_inter_continuous_ssubset_l2`)**:
  `H^{1/2}_c(∂𝔻) ∩ C(∂𝔻) ⊂neq L²_c(∂𝔻) ∩ C(∂𝔻)` (witnessed by a lacunary cosine series in
  `C_c(∂𝔻) ⊆ L²_c(∂𝔻)` of infinite Dirichlet energy).
* **Corollary 9 (`cor9_no_computable_monotone_approx`)**: for every `θ ∈ Δ₁`, every
  `α ∈ C₂ \ (Σ₁ ∪ Π₁)`, and every `f_* ∈ H^{1/2}_c(∂𝔻) ∩ C(∂𝔻)` with `f_*(e^{iθ}) = α`, neither a
  monotonically increasing sequence nor a monotonically decreasing sequence converging to
  `f_*(e^{iθ})` can be a computable sequence of real numbers.
* **Non-vacuity (`section7_nonvacuity_witness`)**: unconditional intended-domain joint witness at
  the irrational computable angle `θ = π / 3 ∈ Δ₁`.
-/

public section

open MeasureTheory InnerProductSpace Metric _root_.AddCircle
open PaperLib
open PaperLib.AddCircle
open PaperLib.Complex
open PaperLib.ComputableAnalysis
open PaperLib.ComputableAnalysis.ZhengWeihrauch
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2601_06954

local instance instFactTwoPiPosPaperPois : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

noncomputable section

/-! ### Shifted Logarithmic Cosine Packets and Asymptotic Bounds -/

/-- The normalizing sum `C(M) = ∑_{n=2}^M 1 / (n log n)` (indexed by `j ∈ range (M - 1)`,
`n = j + 2`). -/
def logHarmonicSum (M : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (M - 1), 1 / (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ))

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [← Real.exp_lt_exp, Real.exp_log two_pos]
  have hsq : Real.exp (1 / 2) ^ 2 < (2 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]
    linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2)]

private lemma log_nat_add_two_pos (j : ℕ) : 0 < Real.log ((j + 2 : ℕ) : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < j + 2 by omega))

private lemma logHarmonicSum_pos {M : ℕ} (hM : 2 ≤ M) : 0 < logHarmonicSum M := by
  unfold logHarmonicSum
  refine Finset.sum_pos (fun j _ ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have h1 := log_nat_add_two_pos j
  positivity

/-- Elementary lower bound `C(M) ≥ log (log (M + 1) / log 2)` for `M ≥ 2`. -/
theorem log_div_le_logHarmonicSum {M : ℕ} (hM : 2 ≤ M) :
    Real.log (Real.log ((M + 1 : ℕ) : ℝ) / Real.log 2) ≤ logHarmonicSum M := by
  have hstep : ∀ j : ℕ,
      Real.log (Real.log ((j + 3 : ℕ) : ℝ)) - Real.log (Real.log ((j + 2 : ℕ) : ℝ)) ≤
        1 / (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) := fun j ↦ by
    set x : ℝ := ((j + 2 : ℕ) : ℝ)
    have hx : (0 : ℝ) < x := by dsimp [x]; positivity
    have hlx : 0 < Real.log x := log_nat_add_two_pos j
    have hlx1 : 0 < Real.log (x + 1) := by
      have : x + 1 = ((j + 3 : ℕ) : ℝ) := by dsimp [x]; push_cast; ring
      rw [this]; exact log_nat_add_two_pos (j + 1)
    have h1 : Real.log (x + 1) - Real.log x ≤ 1 / x := by
      rw [← Real.log_div (by positivity) hx.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      field_simp; ring_nf; rfl
    have h2 : Real.log (Real.log (x + 1)) - Real.log (Real.log x) ≤
        (Real.log (x + 1) - Real.log x) / Real.log x := by
      rw [← Real.log_div hlx1.ne' hlx.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [sub_div, div_self hlx.ne']
    have hx1 : ((j + 3 : ℕ) : ℝ) = x + 1 := by dsimp [x]; push_cast; ring
    rw [hx1]
    exact h2.trans ((div_le_div_of_nonneg_right h1 hlx.le).trans_eq (by rw [div_div]))
  have htel : ∑ j ∈ Finset.range (M - 1),
      (Real.log (Real.log ((j + 3 : ℕ) : ℝ)) - Real.log (Real.log ((j + 2 : ℕ) : ℝ))) =
      Real.log (Real.log ((M + 1 : ℕ) : ℝ)) - Real.log (Real.log 2) := by
    have := Finset.sum_range_sub (fun j : ℕ ↦ Real.log (Real.log ((j + 2 : ℕ) : ℝ))) (M - 1)
    rw [show M - 1 + 2 = M + 1 by omega, zero_add, Nat.cast_ofNat] at this
    exact (Finset.sum_congr rfl fun j _ ↦ by
      rw [show j + 1 + 2 = j + 3 by omega]).trans this
  have hlog : Real.log (Real.log ((M + 1 : ℕ) : ℝ) / Real.log 2) =
      Real.log (Real.log ((M + 1 : ℕ) : ℝ)) - Real.log (Real.log 2) :=
    Real.log_div (Real.log_pos (by exact_mod_cast (show 1 < M + 1 by omega))).ne'
      (Real.log_pos one_lt_two).ne'
  rw [hlog, ← htel, logHarmonicSum]
  exact Finset.sum_le_sum fun j _ ↦ hstep j

/-- Uniform convergence bound `∑_{n=2}^M 1 / (n (log n)²) ≤ 4` for all `M : ℕ`. -/
theorem sum_inv_mul_log_sq_le_four (M : ℕ) :
    ∑ j ∈ Finset.range (M - 1),
      1 / (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ) ^ 2) ≤ 4 := by
  rcases M - 1 with _ | K
  · simp
  · rw [Finset.sum_range_succ']
    have h0 : 1 / (((0 + 2 : ℕ) : ℝ) * Real.log ((0 + 2 : ℕ) : ℝ) ^ 2) ≤ 2 := by
      simp only [zero_add, Nat.cast_ofNat]
      have hl2 : (1 / 4 : ℝ) ≤ Real.log 2 ^ 2 := by nlinarith [half_lt_log_two]
      rw [div_le_iff₀ (by have := Real.log_pos one_lt_two; positivity)]
      nlinarith
    have hstep : ∀ i : ℕ,
        1 / (((i + 3 : ℕ) : ℝ) * Real.log ((i + 3 : ℕ) : ℝ) ^ 2) ≤
          1 / Real.log ((i + 2 : ℕ) : ℝ) - 1 / Real.log ((i + 3 : ℕ) : ℝ) := fun i ↦ by
      set a := ((i + 2 : ℕ) : ℝ)
      set b := ((i + 3 : ℕ) : ℝ)
      have ha : 0 < a := by dsimp [a]; positivity
      have hb : 0 < b := by dsimp [b]; positivity
      have hab : b - a = 1 := by dsimp [a, b]; push_cast; ring
      have hla : 0 < Real.log a := log_nat_add_two_pos i
      have hlb : 0 < Real.log b := log_nat_add_two_pos (i + 1)
      have hlab : Real.log a < Real.log b := Real.log_lt_log ha (by linarith)
      have hdiff : 1 / b ≤ Real.log b - Real.log a := by
        have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
        rw [Real.log_div ha.ne' hb.ne'] at h
        have h' : a / b - 1 = -(1 / b) := by field_simp; linarith
        linarith
      rw [div_sub_div _ _ hla.ne' hlb.ne', one_mul, mul_one]
      calc 1 / (b * Real.log b ^ 2)
          = (1 / b) / (Real.log b ^ 2) := by rw [div_div]
        _ ≤ (Real.log b - Real.log a) / (Real.log b ^ 2) :=
            div_le_div_of_nonneg_right hdiff (sq_nonneg _)
        _ ≤ (Real.log b - Real.log a) / (Real.log a * Real.log b) :=
            div_le_div_of_nonneg_left (by linarith) (mul_pos hla hlb)
              (by rw [sq]; exact mul_le_mul_of_nonneg_right hlab.le hlb.le)
    have htail : ∑ i ∈ Finset.range K,
        1 / (((i + 1 + 2 : ℕ) : ℝ) * Real.log ((i + 1 + 2 : ℕ) : ℝ) ^ 2) ≤ 2 := by
      calc ∑ i ∈ Finset.range K,
              1 / (((i + 1 + 2 : ℕ) : ℝ) * Real.log ((i + 1 + 2 : ℕ) : ℝ) ^ 2)
          ≤ ∑ i ∈ Finset.range K,
              (1 / Real.log ((i + 2 : ℕ) : ℝ) - 1 / Real.log ((i + 3 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ by simpa [add_assoc] using hstep i
        _ = 1 / Real.log 2 - 1 / Real.log ((K + 2 : ℕ) : ℝ) := by
            have := Finset.sum_range_sub' (fun i : ℕ ↦ 1 / Real.log ((i + 2 : ℕ) : ℝ)) K
            simpa [add_assoc] using this
        _ ≤ 1 / Real.log 2 := sub_le_self _ (by have := log_nat_add_two_pos K; positivity)
        _ ≤ 2 := by
            rw [div_le_iff₀ (Real.log_pos one_lt_two)]; linarith [half_lt_log_two]
    linarith

private def logCosCoeffA (θ : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => Real.cos (((j + 2 : ℕ) : ℝ) * θ) / (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ))

private def logCosCoeffB (θ : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => Real.sin (((j + 2 : ℕ) : ℝ) * θ) / (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ))

/-- Shifted logarithmic cosine packet `φ_{M,θ}(τ) = ∑_{n=2}^M cos(n(τ - θ)) / (n log n)`. -/
def logCosPacket (M : ℕ) (θ : ℝ) : C(CircleDomain, ℝ) :=
  ⟨trigPoly 0 (logCosCoeffA θ) (logCosCoeffB θ) M, continuous_trigPoly ..⟩

/-- `H^{1/2}(∂𝔻)` lift of the shifted logarithmic cosine packet `φ_{M,θ}`. -/
def logCosPacketH12 (M : ℕ) (θ : ℝ) : HalfSobolevCircle :=
  trigPolyH12 0 (logCosCoeffA θ) (logCosCoeffB θ) M

private lemma logCosPacket_coe (M : ℕ) (θ t : ℝ) :
    logCosPacket M θ (t : CircleDomain) =
      ∑ j ∈ Finset.range (M - 1),
        Real.cos (((j + 2 : ℕ) : ℝ) * (t - θ)) /
          (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) := by
  dsimp [logCosPacket]
  rw [trigPoly_apply, zero_add]
  rcases M with _ | M'
  · simp
  · rw [Finset.sum_range_succ']
    simp only [logCosCoeffA, logCosCoeffB, zero_mul, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [realCosMode_coe, realSinMode_coe, show j + 1 + 1 = j + 2 by omega]
    rw [show ((j + 2 : ℕ) : ℝ) * (t - θ) = (j + 2 : ℕ) * t - (j + 2 : ℕ) * θ by ring,
      Real.cos_sub]
    ring

private lemma logCosPacket_eval_self (M : ℕ) (θ : ℝ) :
    logCosPacket M θ (θ : CircleDomain) = logHarmonicSum M := by
  rw [logCosPacket_coe]; simp [logHarmonicSum]

private lemma norm_logCosPacket_le (M : ℕ) (θ : ℝ) :
    ‖logCosPacket M θ‖ ≤ logHarmonicSum M := by
  have hnn : 0 ≤ logHarmonicSum M :=
    Finset.sum_nonneg fun j _ ↦ by have := log_nat_add_two_pos j; positivity
  rw [ContinuousMap.norm_le _ hnn]
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    rw [Real.norm_eq_abs, logCosPacket_coe, logHarmonicSum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hd : 0 < ((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ) :=
      mul_pos (by positivity) (log_nat_add_two_pos j)
    rw [abs_div, abs_of_pos hd]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hd.le

private lemma norm_logCosPacketH12_le_two (M : ℕ) (θ : ℝ) :
    ‖logCosPacketH12 M θ‖ ≤ 2 := by
  suffices ‖logCosPacketH12 M θ‖ ^ 2 ≤ 2 ^ 2 by
    nlinarith [norm_nonneg (logCosPacketH12 M θ)]
  rw [logCosPacketH12, CircleHalfSobolev.norm_sq_eq, toLp_trigPolyH12]
  have hae := ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ)
    (haarAddCircle (T := 2 * Real.pi))
    ⟨trigPoly 0 (logCosCoeffA θ) (logCosCoeffB θ) M, continuous_trigPoly ..⟩
  rw [realCosCoeff_congr_ae hae, circleDirichletEnergy_congr_ae hae]
  change realCosCoeff (trigPoly 0 (logCosCoeffA θ) (logCosCoeffB θ) M) 0 ^ 2 / 4 +
    (circleDirichletEnergy (trigPoly 0 (logCosCoeffA θ) (logCosCoeffB θ) M)).toReal ≤ _
  rw [(fourierCoeff_trigPoly ..).1, boundaryDirichletEnergy_trigPoly,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [↓reduceIte, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, zero_add]
  rcases M with _ | M'
  · norm_num
  · rw [Finset.sum_range_succ']
    simp only [logCosCoeffA, logCosCoeffB, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, mul_zero]
    have hsum_eq : ∑ j ∈ Finset.range M', ((j + 1 : ℕ) + 1 : ℝ) *
        ((Real.cos (((j + 2 : ℕ) : ℝ) * θ) /
            (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ))) ^ 2 +
          (Real.sin (((j + 2 : ℕ) : ℝ) * θ) /
            (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ))) ^ 2) =
        ∑ j ∈ Finset.range M',
          1 / (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ) ^ 2) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hn : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hl : Real.log ((j + 2 : ℕ) : ℝ) ≠ 0 := (log_nat_add_two_pos j).ne'
      have hcast : ((j + 1 : ℕ) + 1 : ℝ) = ((j + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, div_pow, div_pow, ← add_div, Real.cos_sq_add_sin_sq, mul_pow]
      field_simp
    rw [hsum_eq]
    have h4 := sum_inv_mul_log_sq_le_four (M' + 1)
    simp only [Nat.add_sub_cancel] at h4
    linarith

private def packetDeg (k : ℕ) : ℕ := 2 ^ (2 ^ (2 * 2 ^ k))

private lemma computable_packetDeg : Computable packetDeg :=
  primrec_nat_pow.to_comp.comp (.const 2)
    (primrec_nat_pow.to_comp.comp (.const 2)
      (Primrec.nat_double.to_comp.comp (primrec_nat_pow.to_comp.comp (.const 2) .id)))

private lemma two_le_packetDeg (k : ℕ) : 2 ≤ packetDeg k := by
  have h1 : 1 ≤ 2 * 2 ^ k := by have := Nat.one_le_two_pow (n := k); omega
  have h2 : 1 ≤ 2 ^ (2 * 2 ^ k) := Nat.one_le_two_pow
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ packetDeg k := Nat.pow_le_pow_right (by norm_num) h2

private lemma two_pow_le_logHarmonicSum_packetDeg (k : ℕ) :
    (2 : ℝ) ^ k ≤ logHarmonicSum (packetDeg k) := by
  have h1 := log_div_le_logHarmonicSum (two_le_packetDeg k)
  have hlt : ((packetDeg k : ℕ) : ℝ) < ((packetDeg k + 1 : ℕ) : ℝ) := by exact_mod_cast lt_add_one _
  have hlog1 : (2 : ℝ) ^ (2 * 2 ^ k) * Real.log 2 < Real.log ((packetDeg k + 1 : ℕ) : ℝ) := by
    have heq : Real.log ((packetDeg k : ℕ) : ℝ) = (2 : ℝ) ^ (2 * 2 ^ k) * Real.log 2 := by
      dsimp [packetDeg]; push_cast; rw [Real.log_pow]; push_cast; rfl
    rw [← heq]; exact Real.log_lt_log (by exact_mod_cast (by linarith [two_le_packetDeg k])) hlt
  have hdiv : (2 : ℝ) ^ (2 * 2 ^ k) < Real.log ((packetDeg k + 1 : ℕ) : ℝ) / Real.log 2 :=
    (lt_div_iff₀ (Real.log_pos one_lt_two)).mpr hlog1
  have hlog2 : ((2 * 2 ^ k : ℕ) : ℝ) * Real.log 2 ≤
      Real.log (Real.log ((packetDeg k + 1 : ℕ) : ℝ) / Real.log 2) := by
    have := Real.log_le_log (by positivity) hdiv.le
    rwa [Real.log_pow] at this
  calc (2 : ℝ) ^ k
      = ((2 * 2 ^ k : ℕ) : ℝ) * (1 / 2 : ℝ) := by push_cast; ring
    _ ≤ ((2 * 2 ^ k : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left half_lt_log_two.le (Nat.cast_nonneg _)
    _ ≤ _ := hlog2.trans h1

/-! ### Theorem 7 (`thm:MainThm2`) -/

/-- **Theorem 7, Part 1 (`thm:MainThm2`)**: For every computable angle `θ ∈ Δ₁` and every weakly
computable real number `α ∈ C₂`, there exists a continuous function `f_* ∈ C(∂𝔻)` with finite
boundary Dirichlet energy such that its lift lies in `H^{1/2}_c(∂𝔻)` and `f_*(e^{iθ}) = α`
(and the Poisson integral `P[f_*](r e^{iθ})` converges uniformly to `f_*` as `r → 1⁻`, hence
`lim_{r → 1⁻} P[f_*](r e^{iθ}) = α`). -/
theorem thm7_exists_computableHalfSobolev_continuous_eval_eq
    {θ : ℝ} (hθ : θ ∈ Delta1) {α : ℝ} (hα : α ∈ WeaklyComputable) :
    ∃ (f : C(CircleDomain, ℝ)) (hE : boundaryDirichletEnergy f < ⊤),
      IsComputableHalfSobolev (continuousToHalfSobolev f hE) ∧
        f (θ : CircleDomain) = α ∧
        Filter.Tendsto
          (fun r : ℝ ↦ poissonIntegral f ((r : ℂ) * circlePoint θ))
          (nhdsWithin 1 (Set.Iio 1)) (nhds α) := by
  obtain ⟨α₀, hα₀_comp, hα₀_sum, hα₀_lim⟩ := mem_weaklyComputable_iff_summable_diff.mp hα
  let β : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | k + 1 => α₀ k
  have hβ_comp : IsComputableRealSeq β := isComputableRealSeq_cons isComputableReal_zero hα₀_comp
  let d : ℕ → ℝ := fun k ↦ β (k + 1) - β k
  have hd_comp : IsComputableRealSeq d := (hβ_comp.comp Computable.succ).sub hβ_comp
  have hd_sum : Summable (fun k ↦ |d k|) := by
    rw [← summable_nat_add_iff 1]
    exact hα₀_sum
  have hd_hasSum : HasSum d α := by
    refine hd_sum.of_abs.hasSum_iff_tendsto_nat.mpr ?_
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    exact hα₀_lim.congr fun N ↦ by
      have := Finset.sum_range_sub β (N + 1)
      dsimp [β] at this; rw [sub_zero] at this; exact this.symm
  -- Normalized packets `ψC k` in `C(∂𝔻)` and `ψH k` in `H^{1/2}(∂𝔻)`.
  have hC_pos : ∀ k, 0 < logHarmonicSum (packetDeg k) := fun k ↦
    logHarmonicSum_pos (two_le_packetDeg k)
  let ψC : ℕ → C(CircleDomain, ℝ) := fun k ↦
    (logHarmonicSum (packetDeg k))⁻¹ • logCosPacket (packetDeg k) θ
  let ψH : ℕ → HalfSobolevCircle := fun k ↦
    (logHarmonicSum (packetDeg k))⁻¹ • logCosPacketH12 (packetDeg k) θ
  have hψC_norm : ∀ k, ‖ψC k‖ ≤ 1 := fun k ↦ by
    dsimp [ψC]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hC_pos k))]
    exact (inv_mul_le_iff₀ (hC_pos k)).mpr (by simpa using norm_logCosPacket_le (packetDeg k) θ)
  have hψC_eval : ∀ k, ψC k (θ : CircleDomain) = 1 := fun k ↦ by
    change ((logHarmonicSum (packetDeg k))⁻¹ • logCosPacket (packetDeg k) θ) (θ : CircleDomain) = 1
    rw [ContinuousMap.smul_apply, smul_eq_mul, logCosPacket_eval_self,
      inv_mul_cancel₀ (hC_pos k).ne']
  have hψH_norm : ∀ k, ‖ψH k‖ ≤ 2 * (2 : ℝ) ^ (-(k : ℤ)) := fun k ↦ by
    dsimp [ψH]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hC_pos k)), zpow_neg, zpow_natCast,
      mul_comm 2, ← div_eq_inv_mul, ← div_eq_inv_mul]
    calc ‖logCosPacketH12 (packetDeg k) θ‖ / logHarmonicSum (packetDeg k)
        ≤ 2 / logHarmonicSum (packetDeg k) :=
          div_le_div_of_nonneg_right (norm_logCosPacketH12_le_two _ _) (hC_pos k).le
      _ ≤ 2 / (2 : ℝ) ^ k :=
          div_le_div_of_nonneg_left two_pos.le (by positivity)
            (two_pow_le_logHarmonicSum_packetDeg k)
  -- Computability of `k ↦ d k • ψH k` in `H^{1/2}_c(∂𝔻)`.
  have hterm_comp : IsComputableRealSeq fun j ↦
      1 / (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) := by
    have hn : IsComputableRealSeq fun j ↦ ((j + 2 : ℕ) : ℝ) :=
      isComputableRealSeq_nat (Primrec.nat_add.to_comp.comp .id (.const 2))
    exact isComputableReal_one.constSeq.div (hn.mul isComputableRealSeq_log_nat_add_two)
      fun j ↦ mul_ne_zero (by positivity) (log_nat_add_two_pos j).ne'
  have hlogSum_comp : IsComputableRealSeq fun k ↦ logHarmonicSum (packetDeg k) := by
    have hdbl : IsComputableRealDoubleSeq fun _ j ↦
        1 / (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) :=
      hterm_comp.comp (Computable.snd.comp .unpair)
    exact hdbl.sum_range (Primrec.pred.to_comp.comp computable_packetDeg)
  have hscale_comp : IsComputableRealSeq fun k ↦ d k / logHarmonicSum (packetDeg k) :=
    hd_comp.div hlogSum_comp fun k ↦ (hC_pos k).ne'
  have ha_seq : IsComputableRealSeq (logCosCoeffA θ) := by
    have htail : IsComputableRealSeq fun j ↦
        Real.cos (((j + 2 : ℕ) : ℝ) * θ) *
          (1 / (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ))) :=
      (((isComputableRealSeq_nat (Primrec.nat_add.to_comp.comp .id (.const 2))).mul
        hθ.constSeq).cos).mul hterm_comp
    refine (isComputableRealSeq_cons isComputableReal_zero htail).of_eq fun m ↦ ?_
    cases m <;> simp [logCosCoeffA, div_eq_mul_inv]
  have hb_seq : IsComputableRealSeq (logCosCoeffB θ) := by
    have htail : IsComputableRealSeq fun j ↦
        Real.sin (((j + 2 : ℕ) : ℝ) * θ) *
          (1 / (((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ))) :=
      (((isComputableRealSeq_nat (Primrec.nat_add.to_comp.comp .id (.const 2))).mul
        hθ.constSeq).sin).mul hterm_comp
    refine (isComputableRealSeq_cons isComputableReal_zero htail).of_eq fun m ↦ ?_
    cases m <;> simp [logCosCoeffB, div_eq_mul_inv]
  have hψH_seq : halfSobolevCircleComputability.IsComputableSeq ψH := by
    rw [isComputableSeq_halfSobolevCircle_iff]
    refine IsGenCombSeq.isGenComputableSeq (isGenCombSeq_trigBasisH12_iff.mpr ?_)
    have hinv : IsComputableRealDoubleSeq fun k _ ↦ (logHarmonicSum (packetDeg k))⁻¹ :=
      (isComputableReal_one.constSeq.div hlogSum_comp fun k ↦ (hC_pos k).ne').comp
        (Computable.fst.comp .unpair) |>.of_eq fun i ↦ by simp [Nat.unpaired, one_div]
    have ha2 : IsComputableRealDoubleSeq fun k m ↦
        (logHarmonicSum (packetDeg k))⁻¹ * logCosCoeffA θ m :=
      hinv.mul (ha_seq.comp (Computable.snd.comp .unpair))
    have hb2 : IsComputableRealDoubleSeq fun k m ↦
        (logHarmonicSum (packetDeg k))⁻¹ * logCosCoeffB θ m :=
      hinv.mul (hb_seq.comp (Computable.snd.comp .unpair))
    refine ⟨fun _ ↦ 0, _, _, packetDeg, isComputableReal_zero.constSeq, ha2, hb2,
      computable_packetDeg, fun k ↦ CircleHalfSobolev.toLp_injective ?_⟩
    dsimp [ψH, logCosPacketH12]
    rw [CircleHalfSobolev.toLp_smul, toLp_trigPolyH12, toLp_trigPolyH12, ← map_smul]
    congr 1; ext x; simp [trigPoly_apply, Finset.mul_sum, mul_add, mul_assoc]
  let SH : ℕ → HalfSobolevCircle := fun N ↦ ∑ k ∈ Finset.range (N + 1), d k • ψH k
  have hSH_seq : halfSobolevCircleComputability.IsComputableSeq SH := by
    have hd2 : IsComputableRealDoubleSeq fun _ k ↦ d k :=
      hd_comp.comp (Computable.snd.comp .unpair)
    have h0 : IsComputableRealDoubleSeq fun _ _ ↦ (0 : ℝ) :=
      isComputableReal_zero.constDoubleSeq
    have hlc := halfSobolevCircleComputability.linear_comb hψH_seq hψH_seq hd2 h0 .id
    have heq_sh : SH = fun n ↦ ∑ k ∈ Finset.range (id n + 1), (d k • ψH k + (0 : ℝ) • ψH k) := by
      ext N; simp [SH]
    exact heq_sh ▸ hlc
  -- Uniform convergence in `C(∂𝔻)` and effective convergence in `H^{1/2}(∂𝔻)`.
  have hsumC_norm : Summable (fun k ↦ ‖d k • ψC k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [norm_smul,
        Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) (hψC_norm k))
      hd_sum
  let f : C(CircleDomain, ℝ) := ∑' k, d k • ψC k
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∑' k, |d k| ≤ (2 : ℝ) ^ B := by
    obtain ⟨m, hm⟩ := exists_nat_ge (∑' k, |d k|)
    exact ⟨m, hm.trans (by exact_mod_cast Nat.lt_two_pow_self.le)⟩
  have hd_bd : ∀ k, |d k| ≤ (2 : ℝ) ^ B := fun k ↦
    (hd_sum.le_tsum k fun _ _ ↦ abs_nonneg _).trans hB
  have htermH_bd : ∀ k, ‖d k • ψH k‖ ≤ (2 : ℝ) ^ (B + 1) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    calc |d k| * ‖ψH k‖
        ≤ (2 : ℝ) ^ B * (2 * (2 : ℝ) ^ (-(k : ℤ))) :=
          mul_le_mul (hd_bd k) (hψH_norm k) (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (B + 1) * (1 / 2 : ℝ) ^ k := by
          rw [pow_succ, one_div, inv_pow, zpow_neg, zpow_natCast]; ring
  have hsumH_norm : Summable (fun k ↦ ‖d k • ψH k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htermH_bd
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  let fH : HalfSobolevCircle := ∑' k, d k • ψH k
  have hfH_eff : EffectivelyConvergesInNorm SH fH := by
    let e : ℕ → ℕ := fun P ↦ P + (B + 2)
    have he : Computable e := Primrec.nat_add.to_comp.comp .id (.const (B + 2))
    refine ⟨e, he, fun P N hN ↦ ?_⟩
    have hshift : fH - SH N = ∑' j : ℕ, d (j + (N + 1)) • ψH (j + (N + 1)) := by
      have hs := hsumH_norm.of_norm.sum_add_tsum_nat_add (N + 1)
      dsimp [fH, SH] at hs ⊢; exact (eq_sub_of_add_eq' hs).symm
    have hsh_sum : Summable (fun j : ℕ ↦ ‖d (j + (N + 1)) • ψH (j + (N + 1))‖) :=
      (summable_nat_add_iff (N + 1)).mpr hsumH_norm
    have hgeo : HasSum (fun j : ℕ ↦ (2 : ℝ) ^ (B + 1) * (1 / 2 : ℝ) ^ (j + (N + 1)))
        ((2 : ℝ) ^ ((B + 1 : ℤ) - (N : ℤ))) := by
      have hg := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).mul_left ((2 : ℝ) ^ (B + 1) * (1 / 2 : ℝ) ^ (N + 1))
      have hrhs : (2 : ℝ) ^ (B + 1) * (1 / 2 : ℝ) ^ (N + 1) * (1 - (1 / 2 : ℝ))⁻¹ =
          (2 : ℝ) ^ ((B + 1 : ℤ) - (N : ℤ)) := by
        rw [show (1 - (1 / 2 : ℝ))⁻¹ = (2 : ℝ) by norm_num, one_div, inv_pow,
          pow_succ (2 : ℝ) N, mul_inv, mul_assoc ((2 : ℝ) ^ (B + 1)), mul_assoc,
          inv_mul_cancel₀ two_ne_zero, mul_one, zpow_sub₀ two_ne_zero,
          show ((B : ℤ) + 1) = ((B + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, zpow_natCast,
          div_eq_mul_inv]
      rw [hrhs] at hg
      exact hg.congr_fun fun j ↦ by rw [pow_add]; ring
    rw [hshift]
    calc ‖∑' j : ℕ, d (j + (N + 1)) • ψH (j + (N + 1))‖
        ≤ ∑' j : ℕ, ‖d (j + (N + 1)) • ψH (j + (N + 1))‖ := norm_tsum_le_tsum_norm hsh_sum
      _ ≤ (2 : ℝ) ^ ((B + 1 : ℤ) - (N : ℤ)) :=
          (hsh_sum.tsum_le_tsum (fun j ↦ htermH_bd _) hgeo.summable).trans_eq hgeo.tsum_eq
      _ < (2 : ℝ) ^ (-(P : ℤ)) := zpow_lt_zpow_right₀ one_lt_two (by dsimp [e] at hN; omega)
  have hfH_comp : IsComputableHalfSobolev fH :=
    halfSobolevCircleComputability.isComputable_of_effectivelyConvergesInNorm hSH_seq hfH_eff
  -- Match `fH.toLp` with `ContinuousMap.toLp 2 haarAddCircle ℝ f`.
  have htoLp_eq : fH.toLp = ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T :=
    2 * Real.pi)) ℝ f := by
    have h1 : Filter.Tendsto (fun N ↦ CircleHalfSobolev.toLpCLM (∑ k ∈ Finset.range N, d k • ψH k))
        Filter.atTop (nhds (CircleHalfSobolev.toLpCLM fH)) :=
      (CircleHalfSobolev.toLpCLM.continuous.tendsto fH).comp
        hsumH_norm.of_norm.hasSum.tendsto_sum_nat
    have htoLp_cont : Continuous
        (ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ) :=
      (AddMonoidHomClass.continuous_of_bound
        (ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ) 1
        fun g ↦ by simpa using norm_toLp_circle_le g)
    have h2 : Filter.Tendsto
        (fun N ↦ ContinuousMap.toLp (E := ℝ) 2 haarAddCircle ℝ
          (∑ k ∈ Finset.range N, d k • ψC k))
        Filter.atTop (nhds (ContinuousMap.toLp (E := ℝ) 2 haarAddCircle ℝ f)) :=
      (htoLp_cont.tendsto f).comp hsumC_norm.of_norm.hasSum.tendsto_sum_nat
    have hterm_eq : ∀ k, (d k • ψH k).toLp =
        ContinuousMap.toLp (E := ℝ) 2 haarAddCircle ℝ (d k • ψC k) := fun k ↦ by
      simp [ψH, ψC, logCosPacketH12, logCosPacket, toLp_trigPolyH12, map_smul]
    have hseq_eq : ∀ N, CircleHalfSobolev.toLpCLM (∑ k ∈ Finset.range N, d k • ψH k) =
        ContinuousMap.toLp (E := ℝ) 2 haarAddCircle ℝ (∑ k ∈ Finset.range N, d k • ψC k) :=
      fun N ↦ by
        rw [map_sum, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [CircleHalfSobolev.toLpCLM_apply]; exact hterm_eq k
    rw [← CircleHalfSobolev.toLpCLM_apply]
    exact tendsto_nhds_unique h1 (h2.congr fun N ↦ (hseq_eq N).symm)
  have hE : boundaryDirichletEnergy f < ⊤ := by
    have hae := ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ)
      (haarAddCircle (T := 2 * Real.pi)) f
    rw [show boundaryDirichletEnergy f = circleDirichletEnergy f from rfl,
      ← circleDirichletEnergy_congr_ae hae, ← htoLp_eq]
    exact fH.circleDirichletEnergy_lt_top
  have hlift_eq : continuousToHalfSobolev f hE = fH :=
    CircleHalfSobolev.toLp_injective (by rw [toLp_continuousToHalfSobolev, htoLp_eq])
  have heval : f (θ : CircleDomain) = α := by
    have hev_cont : Continuous (fun g : C(CircleDomain, ℝ) ↦ g (θ : CircleDomain)) :=
      continuous_eval_const (θ : CircleDomain)
    have h1 := (hev_cont.tendsto f).comp hsumC_norm.of_norm.hasSum.tendsto_sum_nat
    have h2 : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, d k) Filter.atTop (nhds α) :=
      hd_hasSum.tendsto_sum_nat
    refine tendsto_nhds_unique h1 (h2.congr fun N ↦ ?_)
    dsimp only [Function.comp_def]; rw [ContinuousMap.sum_apply]; simp [hψC_eval]
  have hrad : Filter.Tendsto (fun r : ℝ ↦ poissonIntegral f ((r : ℂ) * circlePoint θ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds α) := by
    rw [← heval]
    exact (tendstoUniformly_diskPoissonIntegral f.continuous).tendsto_at θ
  exact ⟨f, hE, hlift_eq ▸ hfH_comp, heval, hrad⟩

/-- **Theorem 7, Part 2 (`thm:MainThm2`)**: For every computable angle `θ ∈ Δ₁` and every
`f ∈ L²_c(∂𝔻) ∩ C(∂𝔻)`, the boundary value `f(e^{iθ}) = lim_{r → 1⁻} P[f](r e^{iθ})` belongs to
the class `Δ₂` of recursively approximable real numbers. -/
theorem thm7_eval_mem_delta2_of_computableL2_continuous
    {θ : ℝ} (hθ : θ ∈ Delta1) {f : C(CircleDomain, ℝ)}
    (hf : IsComputableL2 (ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ f)) :
    f (θ : CircleDomain) ∈ Delta2 := by
  obtain ⟨ha_lp, hb_lp⟩ := isComputableRealSeq_fourierCoeff_of_computableL2 hf
  have hae := ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ)
    (haarAddCircle (T := 2 * Real.pi)) f
  have ha : IsComputableRealSeq (fourierCosCoeff f) :=
    ha_lp.of_eq fun n ↦ realCosCoeff_congr_ae hae n
  have hb : IsComputableRealSeq (fourierSinCoeff f) :=
    hb_lp.of_eq fun n ↦ realSinCoeff_congr_ae hae n
  let r : ℕ → ℝ := fun k ↦ 1 - 1 / (((k + 2 : ℕ) : ℝ))
  let M : ℕ → ℕ := fun k ↦ (k + 2) ^ 2
  have hM_comp : Computable M :=
    primrec_nat_pow.to_comp.comp (Primrec.nat_add.to_comp.comp .id (.const 2)) (.const 2)
  have hr_comp : IsComputableRealSeq r :=
    isComputableReal_one.constSeq.sub
      (isComputableReal_one.constSeq.div
        (isComputableRealSeq_nat (Primrec.nat_add.to_comp.comp .id (.const 2)))
        fun k ↦ by positivity)
  have hr_mem : ∀ k, 0 < r k ∧ r k < 1 := fun k ↦ by
    have hk : (1 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < k + 2 by omega)
    have hpos : 0 < 1 / (((k + 2 : ℕ) : ℝ)) := by positivity
    have hlt1 : 1 / (((k + 2 : ℕ) : ℝ)) < 1 := (div_lt_one (by positivity)).mpr hk
    exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  let s : ℕ → ℝ := fun k ↦ fourierCosCoeff f 0 / 2 +
    ∑ n ∈ Finset.range (M k), r k ^ (n + 1) *
      (fourierCosCoeff f (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * θ) +
        fourierSinCoeff f (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * θ))
  have hs_comp : IsComputableRealSeq s := by
    have hn1 : Computable fun i : ℕ ↦ i.unpair.2 + 1 :=
      Computable.succ.comp (Computable.snd.comp .unpair)
    have hr2 : IsComputableRealSeq fun i : ℕ ↦ r i.unpair.1 ^ (i.unpair.2 + 1) :=
      (hr_comp.comp (Computable.fst.comp .unpair)).pow hn1
    have hang : IsComputableRealSeq fun i : ℕ ↦ ((i.unpair.2 + 1 : ℕ) : ℝ) * θ :=
      (isComputableRealSeq_nat hn1).mul hθ.constSeq
    have hterm : IsComputableRealDoubleSeq fun k n ↦ r k ^ (n + 1) *
        (fourierCosCoeff f (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * θ) +
          fourierSinCoeff f (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) :=
      (hr2.mul (((ha.comp hn1).mul hang.cos).add ((hb.comp hn1).mul hang.sin))).of_eq
        fun i ↦ by simp [Nat.unpaired]
    have ha0 : IsComputableRealSeq fun _ ↦ fourierCosCoeff f 0 / 2 :=
      ((ha.apply 0).div (isComputableReal_rat 2)).constSeq
    exact ha0.add (hterm.sum_range hM_comp)
  refine ⟨s, hs_comp, ?_⟩
  -- Step 1: `P[f](r_k e^{iθ}) → f(e^{iθ})` by uniform radial convergence.
  have hr_lim : Filter.Tendsto r Filter.atTop (nhdsWithin 1 (Set.Iio 1)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within r ?_
      (Filter.Eventually.of_forall fun k ↦ (hr_mem k).2)
    have hinv : Filter.Tendsto (fun k : ℕ ↦ 1 / (((k + 2 : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
      have h := tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
      exact h.congr fun k ↦ by simp [one_div]
    simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hP_lim : Filter.Tendsto (fun k ↦ diskPoissonIntegral f ((r k : ℂ) * circlePoint θ))
      Filter.atTop (nhds (f (θ : CircleDomain))) :=
    ((tendstoUniformly_diskPoissonIntegral f.continuous).tendsto_at θ).comp hr_lim
  -- Step 2: truncation tail `s k - P[f](r_k e^{iθ}) → 0`.
  have hfi : Integrable f haarAddCircle :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htail_bd : ∀ k, |diskPoissonIntegral f ((r k : ℂ) * circlePoint θ) - s k| ≤
      8 * ‖f‖ / (((k + 2 : ℕ) : ℝ)) := fun k ↦ by
    obtain ⟨hr0, hr1⟩ := hr_mem k
    have hhas := hasSum_diskPoissonIntegral hfi hr0.le hr1 θ
    have hdiff : diskPoissonIntegral f ((r k : ℂ) * circlePoint θ) - s k =
        ∑' j : ℕ, r k ^ (j + M k + 1) *
          (fourierCosCoeff f (j + M k + 1) * Real.cos (((j + M k + 1 : ℕ) : ℝ) * θ) +
            fourierSinCoeff f (j + M k + 1) * Real.sin (((j + M k + 1 : ℕ) : ℝ) * θ)) := by
      have hs := hhas.summable.sum_add_tsum_nat_add (M k)
      rw [hhas.tsum_eq] at hs; dsimp [s] at hs ⊢; simp_rw [circlePoint_eq_exp] at hs ⊢
      simp only [add_assoc] at hs ⊢; linarith
    have hpt : ∀ m, |r k ^ m * (fourierCosCoeff f m * Real.cos ((m : ℝ) * θ) +
        fourierSinCoeff f m * Real.sin ((m : ℝ) * θ))| ≤ 4 * ‖f‖ * r k ^ m := fun m ↦ by
      rw [abs_mul, abs_of_pos (pow_pos hr0 m)]
      have hc : |fourierCosCoeff f m| * |Real.cos ((m : ℝ) * θ)| ≤ 2 * ‖f‖ :=
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
          (abs_realCosCoeff_le_two_mul_norm f m)
      have hs : |fourierSinCoeff f m| * |Real.sin ((m : ℝ) * θ)| ≤ 2 * ‖f‖ :=
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
          (abs_realSinCoeff_le_two_mul_norm f m)
      have h4 : |fourierCosCoeff f m * Real.cos ((m : ℝ) * θ) +
          fourierSinCoeff f m * Real.sin ((m : ℝ) * θ)| ≤ 4 * ‖f‖ :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; linarith)
      exact (mul_le_mul_of_nonneg_left h4 (pow_pos hr0 m).le).trans_eq (mul_comm _ _)
    have hgeo : HasSum (fun j : ℕ ↦ (4 * ‖f‖ * r k ^ (M k + 1)) * r k ^ j)
        (4 * ‖f‖ * r k ^ (M k + 1) * (1 - r k)⁻¹) :=
      (hasSum_geometric_of_lt_one hr0.le hr1).mul_left _
    have hsh_sum : Summable (fun j : ℕ ↦ ‖r k ^ (j + M k + 1) *
        (fourierCosCoeff f (j + M k + 1) * Real.cos (((j + M k + 1 : ℕ) : ℝ) * θ) +
          fourierSinCoeff f (j + M k + 1) * Real.sin (((j + M k + 1 : ℕ) : ℝ) * θ))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun j ↦ by
          rw [Real.norm_eq_abs]
          refine (hpt _).trans_eq (by rw [show j + M k + 1 =
            (M k + 1) + j by omega, pow_add]; ring))
        hgeo.summable
    set t : ℝ := ((k + 2 : ℕ) : ℝ)
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have hpow_exp : r k ^ M k ≤ 2 / t ^ 2 := by
      have h1 : r k ≤ Real.exp (-(1 / t)) := by
        have := Real.add_one_le_exp (-(1 / t)); dsimp [r, t]; linarith
      have h2 : r k ^ M k ≤ Real.exp (-t) := by
        refine (pow_le_pow_left₀ hr0.le h1 (M k)).trans_eq ?_
        rw [← Real.exp_nat_mul]; congr 1
        dsimp [M, t]; push_cast; field_simp
      have h3 : t ^ 2 / 2 ≤ Real.exp t := by
        have hq := Real.sum_le_exp_of_nonneg ht_pos.le 3
        simp [Finset.sum_range_succ, Nat.factorial] at hq
        linarith
      rw [Real.exp_neg] at h2
      exact h2.trans ((inv_anti₀ (by positivity) h3).trans_eq (inv_div _ _))
    have hpow1 : r k ^ (M k + 1) * (1 - r k)⁻¹ ≤ 2 / t := by
      have h1r : (1 - r k)⁻¹ = t := by
        have : 1 - r k = 1 / t := by dsimp [r, t]; ring
        rw [this, one_div, inv_inv]
      rw [h1r, pow_succ]
      calc r k ^ M k * r k * t
          ≤ r k ^ M k * 1 * t := by gcongr
        _ ≤ (2 / t ^ 2) * 1 * t := by gcongr
        _ = 2 / t := by rw [mul_one]; field_simp
    rw [hdiff, ← Real.norm_eq_abs]
    calc ‖∑' j : ℕ, _‖
        ≤ 4 * ‖f‖ * r k ^ (M k + 1) * (1 - r k)⁻¹ :=
          (norm_tsum_le_tsum_norm hsh_sum).trans
            ((hsh_sum.tsum_le_tsum (fun j ↦ by
              rw [Real.norm_eq_abs]
              exact (hpt _).trans_eq (by
                rw [show j + M k + 1 = (M k + 1) + j by omega, pow_add]; ring))
              hgeo.summable).trans_eq hgeo.tsum_eq)
      _ = 4 * ‖f‖ * (r k ^ (M k + 1) * (1 - r k)⁻¹) := by ring
      _ ≤ 4 * ‖f‖ * (2 / t) := mul_le_mul_of_nonneg_left hpow1 (by positivity)
      _ = 8 * ‖f‖ / t := by ring
  have htail_lim : Filter.Tendsto
      (fun k ↦ s k - diskPoissonIntegral f ((r k : ℂ) * circlePoint θ))
      Filter.atTop (nhds 0) := by
    have hmaj : Filter.Tendsto (fun k : ℕ ↦ 8 * ‖f‖ / (((k + 2 : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by
      have h := (tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ)
          tendsto_natCast_atTop_atTop)).const_mul (8 * ‖f‖)
      rw [mul_zero] at h
      exact h.congr fun k ↦ by simp [div_eq_mul_inv]
    exact squeeze_zero_norm (fun k ↦ by
      rw [Real.norm_eq_abs, abs_sub_comm]; exact htail_bd k) hmaj
  simpa using hP_lim.add htail_lim

/-- Immediate consequence of Theorem 7 Part 2 for `f ∈ H^{1/2}_c(∂𝔻) ∩ C(∂𝔻)`: `f(e^{iθ}) ∈ Δ₂`. -/
theorem thm7_eval_mem_delta2_of_computableHalfSobolev_continuous
    {θ : ℝ} (hθ : θ ∈ Delta1) {f : C(CircleDomain, ℝ)} {hE : boundaryDirichletEnergy f < ⊤}
    (hf : IsComputableHalfSobolev (continuousToHalfSobolev f hE)) :
    f (θ : CircleDomain) ∈ Delta2 :=
  thm7_eval_mem_delta2_of_computableL2_continuous hθ (by
    simpa [toLp_continuousToHalfSobolev] using isComputableL2_of_computableHalfSobolev hf)

/-! ### Corollary 8, Strict Space Inclusion, and Corollary 9 -/

/-- **Corollary 8 (`cor:NotBanachMazurComputable`)**: For every computable angle `θ ∈ Δ₁`, there
exists `f_* ∈ H^{1/2}_c(∂𝔻) ∩ C(∂𝔻)` that is not Banach–Mazur computable (and hence not in
`C_c(∂𝔻)`), with `f_*(e^{iθ}) ∉ Δ₁`. -/
theorem cor8_exists_computableHalfSobolev_not_banachMazurComputable {θ : ℝ} (hθ : θ ∈ Delta1) :
    ∃ (f : C(CircleDomain, ℝ)) (hE : boundaryDirichletEnergy f < ⊤),
      IsComputableHalfSobolev (continuousToHalfSobolev f hE) ∧
        ¬ IsBanachMazurComputable f ∧
        ¬ IsComputableContinuous f ∧
        f (θ : CircleDomain) ∉ Delta1 := by
  obtain ⟨α, hα_c2, hα_nd⟩ := exists_mem_weaklyComputable_not_mem_delta1
  obtain ⟨f, hE, hfH, heval, _⟩ := thm7_exists_computableHalfSobolev_continuous_eval_eq hθ hα_c2
  have hnd : f (θ : CircleDomain) ∉ Delta1 := heval.symm ▸ hα_nd
  have hnbm : ¬ IsBanachMazurComputable f := fun hbm ↦ hnd (hbm.eval_mem_delta1 hθ)
  exact ⟨f, hE, hfH, hnbm, mt isBanachMazurComputable_of_computableContinuous hnbm, hnd⟩

/-- Strict inclusion `H^{1/2}_c(∂𝔻) ∩ C(∂𝔻) ⊂neq L²_c(∂𝔻) ∩ C(∂𝔻)`: every continuous function in
`H^{1/2}_c(∂𝔻)` lies in `L²_c(∂𝔻)`, while the lacunary cosine series
`∑_{k=0}^∞ (k + 1)⁻² cos(2^{k+1} θ)` lies in `C_c(∂𝔻) ⊆ L²_c(∂𝔻) ∩ C(∂𝔻)` and has infinite
boundary Dirichlet energy (hence does not belong to `H^{1/2}(∂𝔻)`). -/
theorem computableHalfSobolev_inter_continuous_ssubset_l2 :
    { f : C(CircleDomain, ℝ) | ∃ hE : boundaryDirichletEnergy f < ⊤,
        IsComputableHalfSobolev (continuousToHalfSobolev f hE) } ⊂
      { f : C(CircleDomain, ℝ) |
        IsComputableL2 (ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T :=
          2 * Real.pi)) ℝ f) } := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun f ⟨_, hf⟩ ↦ by
    simpa [toLp_continuousToHalfSobolev] using isComputableL2_of_computableHalfSobolev hf,
    fun heq ↦ ?_⟩
  let lac : C(CircleDomain, ℝ) := ⟨lacunaryCosSeries, continuous_lacunaryCosSeries⟩
  have hlac_c : IsComputableContinuous lac := by
    let φ : ℕ → C(CircleDomain, ℝ) := fun N ↦
      ⟨fun θ ↦ ∑ k ∈ Finset.range N, (1 / (((k + 1 : ℕ) : ℝ) ^ 2)) * realCosMode (2 ^ (k + 1)) θ,
        by fun_prop⟩
    have hbasis_cos : continuousCircleComputability.IsComputableSeq
        (fun k ↦ (⟨realCosMode (2 ^ (k + 1)), continuous_realCosMode _⟩ : C(CircleDomain, ℝ))) := by
      have hidx : Computable fun k : ℕ ↦ 2 * (2 ^ (k + 1) - 1) + 1 :=
        Computable.succ.comp (Primrec.nat_double.to_comp.comp
          (Primrec.pred.to_comp.comp (primrec_nat_pow.to_comp.comp (.const 2) Computable.succ)))
      have hgen : continuousCircleComputability.IsComputableSeq trigBasisC :=
        isComputableSeq_continuousCircle_iff.mpr
          (IsGenCombSeq.isGenComputableSeq (isGenCombSeq_self trigBasisC))
      have hc := continuousCircleComputability.comp hgen hidx
      have heq_bc : (fun k ↦ (⟨realCosMode (2 ^ (k + 1)), continuous_realCosMode _⟩ :
          C(CircleDomain, ℝ))) = fun k ↦ trigBasisC (2 * (2 ^ (k + 1) - 1) + 1) := by
        ext k θ
        have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        set m := 2 ^ (k + 1) - 1
        rw [trigBasisC_two_mul_add_one m]
        simp [show m + 1 = 2 ^ (k + 1) by omega]
      exact heq_bc ▸ hc
    have hφ_seq : continuousCircleComputability.IsComputableSeq (fun N ↦ φ (N + 1)) := by
      have hα : IsComputableRealDoubleSeq fun _ k ↦ 1 / (((k + 1 : ℕ) : ℝ) ^ 2) := by
        simpa using isComputableRealDoubleSeq_rat
          ((IsComputableRatMap.const 1).div
            ((IsComputableRatMap.ofNat (Computable.succ.comp .snd)).pow (.const 2))).to₂
      have h0 : IsComputableRealDoubleSeq fun _ _ ↦ (0 : ℝ) :=
        isComputableReal_zero.constDoubleSeq
      have hlc := continuousCircleComputability.linear_comb hbasis_cos hbasis_cos hα h0 .id
      have heq_φ : (fun N ↦ φ (N + 1)) = fun N ↦ ∑ k ∈ Finset.range (id N + 1),
          ((1 / (((k + 1 : ℕ) : ℝ) ^ 2)) •
            (⟨realCosMode (2 ^ (k + 1)), continuous_realCosMode _⟩ : C(CircleDomain, ℝ)) +
          (0 : ℝ) •
            (⟨realCosMode (2 ^ (k + 1)), continuous_realCosMode _⟩ : C(CircleDomain, ℝ))) := by
        ext N θ; rw [ContinuousMap.sum_apply]; simp [φ]
      exact heq_φ ▸ hlc
    have hinv_tail : ∀ K : ℕ, Summable (fun j : ℕ ↦ 1 / (((j + (K + 1) + 1 : ℕ) : ℝ) ^ 2)) ∧
        (∑' j : ℕ, 1 / (((j + (K + 1) + 1 : ℕ) : ℝ) ^ 2)) ≤ 1 / (((K + 1 : ℕ) : ℝ)) := fun K ↦ by
      have hpart : ∀ L : ℕ, ∑ j ∈ Finset.range L, 1 / (((j + (K + 1) + 1 : ℕ) : ℝ) ^ 2) ≤
          1 / (((K + 1 : ℕ) : ℝ)) := fun L ↦ by
        calc ∑ j ∈ Finset.range L, 1 / (((j + (K + 1) + 1 : ℕ) : ℝ) ^ 2)
            ≤ ∑ j ∈ Finset.range L,
                (1 / (((j + (K + 1) : ℕ) : ℝ)) - 1 / (((j + (K + 1) + 1 : ℕ) : ℝ))) :=
              Finset.sum_le_sum fun j _ ↦ by
                have h1 : (0 : ℝ) < ((j + (K + 1) : ℕ) : ℝ) := by positivity
                have h2 : (0 : ℝ) < ((j + (K + 1) + 1 : ℕ) : ℝ) := by positivity
                rw [div_sub_div _ _ h1.ne' h2.ne',
                  show 1 * ((j + (K + 1) + 1 : ℕ) : ℝ) - ((j + (K + 1) : ℕ) : ℝ) * 1 = 1 by
                    push_cast; ring]
                refine div_le_div_of_nonneg_left zero_le_one (mul_pos h1 h2) ?_
                have hle : ((j + (K + 1) : ℕ) : ℝ) ≤ ((j + (K + 1) + 1 : ℕ) : ℝ) := by
                  exact_mod_cast Nat.le_succ (j + (K + 1))
                rw [sq]; exact mul_le_mul_of_nonneg_right hle h2.le
          _ = 1 / (((K + 1 : ℕ) : ℝ)) - 1 / (((L + (K + 1) : ℕ) : ℝ)) := by
            have ht := Finset.sum_range_sub' (fun j : ℕ ↦ 1 / (((j + (K + 1) : ℕ) : ℝ))) L
            rw [zero_add] at ht
            exact (Finset.sum_congr rfl fun j _ ↦ by
              rw [show j + (K + 1) + 1 = j + 1 + (K + 1) by omega]).trans ht
          _ ≤ 1 / (((K + 1 : ℕ) : ℝ)) := sub_le_self _ (by positivity)
      have hs := summable_of_sum_range_le (fun _ ↦ by positivity) hpart
      exact ⟨hs, hs.tsum_le_of_sum_range_le hpart⟩
    refine continuousCircleComputability.isComputable_of_effectivelyConvergesInNorm hφ_seq
      ⟨fun M ↦ 2 ^ M, primrec_nat_pow.to_comp.comp (.const 2) .id, fun M N hN ↦ ?_⟩
    have hbd : ‖lac - φ (N + 1)‖ ≤ 1 / (((N + 1 : ℕ) : ℝ)) := by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro θ
      have hmaj : Summable (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) ^ 2)) :=
        (Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective Nat.succ_injective |>.congr
          fun k ↦ by simp [one_div]
      have hsum : Summable (fun k : ℕ ↦ (1 / (((k + 1 : ℕ) : ℝ) ^ 2)) *
          realCosMode (2 ^ (k + 1)) θ) :=
        Summable.of_norm_bounded hmaj fun k ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (abs_realCosMode_le_one _ θ)
      have hdiff : lac θ - φ (N + 1) θ = ∑' j : ℕ,
          (1 / (((j + (N + 1) + 1 : ℕ) : ℝ) ^ 2)) * realCosMode (2 ^ (j + (N + 1) + 1)) θ := by
        have hs := hsum.sum_add_tsum_nat_add (N + 1)
        have hlac_eq : lac θ = ∑' k : ℕ,
            (1 / (((k + 1 : ℕ) : ℝ) ^ 2)) * realCosMode (2 ^ (k + 1)) θ := by
          change lacunaryCosSeries θ = _; rw [lacunaryCosSeries_apply]
          exact tsum_congr fun k ↦ by rw [one_div]; push_cast; rfl
        rw [hlac_eq, ← hs]; dsimp [φ]; ring
      have hsh_norm : Summable (fun j : ℕ ↦
          ‖(1 / (((j + (N + 1) + 1 : ℕ) : ℝ) ^ 2)) *
            realCosMode (2 ^ (j + (N + 1) + 1)) θ‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun j ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
            exact mul_le_of_le_one_right (by positivity) (abs_realCosMode_le_one _ θ))
          (hinv_tail N).1
      rw [ContinuousMap.sub_apply, hdiff, Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm hsh_norm).trans
        ((hsh_norm.tsum_le_tsum (fun j ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (abs_realCosMode_le_one _ θ))
          (hinv_tail N).1).trans (hinv_tail N).2)
    have hlt : 1 / (((N + 1 : ℕ) : ℝ)) < (2 : ℝ) ^ (-(M : ℤ)) := by
      rw [zpow_neg, zpow_natCast, ← one_div]
      exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.lt_succ_of_le hN)
    exact hbd.trans_lt hlt
  have hmem_rhs : lac ∈ { f : C(CircleDomain, ℝ) |
      IsComputableL2 (ContinuousMap.toLp (E := ℝ) 2 haarAddCircle ℝ f) } :=
    isComputableL2_of_computableContinuous hlac_c
  rw [← heq] at hmem_rhs
  obtain ⟨hE, _⟩ := hmem_rhs
  exact hE.ne circleDirichletEnergy_lacunaryCosSeries

/-- No monotone one-sided sequence converging to a value `f(e^{iθ}) ∉ C₁ = Σ₁ ∪ Π₁` can be a
computable sequence of real numbers. -/
theorem no_computable_monotone_approx_of_eval_not_mem_semiComputable
    {f : CircleDomain → ℝ} {θ : ℝ} (hns : f (θ : CircleDomain) ∉ SemiComputable) :
    (∀ α_low : ℕ → ℝ, Monotone α_low →
        Filter.Tendsto α_low Filter.atTop (nhds (f (θ : CircleDomain))) →
        ¬ IsComputableRealSeq α_low) ∧
      (∀ α_up : ℕ → ℝ, Antitone α_up →
        Filter.Tendsto α_up Filter.atTop (nhds (f (θ : CircleDomain))) →
        ¬ IsComputableRealSeq α_up) :=
  ⟨fun α_low hmono hlim hcomp ↦ hns (Or.inl ⟨α_low, hcomp, hmono, hlim⟩),
    fun α_up hanti hlim hcomp ↦ hns (Or.inr ⟨α_up, hcomp, hanti, hlim⟩)⟩

/-- **Corollary 9**: For every `θ ∈ Δ₁` and every `α ∈ C₂ \ (Σ₁ ∪ Π₁)`, there exists
`f_* ∈ H^{1/2}_c(∂𝔻) ∩ C(∂𝔻)` (as in Theorem 7 Part 1) with `f_*(e^{iθ}) = α` such that:
1. No monotonically increasing sequence `(α_low(n))` converging to `f_*(e^{iθ})` is computable.
2. No monotonically decreasing sequence `(α_up(n))` converging to `f_*(e^{iθ})` is computable. -/
theorem cor9_no_computable_monotone_approx
    {θ : ℝ} (hθ : θ ∈ Delta1) {α : ℝ} (hα : α ∈ WeaklyComputable \ SemiComputable) :
    ∃ (f : C(CircleDomain, ℝ)) (hE : boundaryDirichletEnergy f < ⊤),
      IsComputableHalfSobolev (continuousToHalfSobolev f hE) ∧
        f (θ : CircleDomain) = α ∧
        (∀ α_low : ℕ → ℝ, Monotone α_low →
          Filter.Tendsto α_low Filter.atTop (nhds (f (θ : CircleDomain))) →
          ¬ IsComputableRealSeq α_low) ∧
        (∀ α_up : ℕ → ℝ, Antitone α_up →
          Filter.Tendsto α_up Filter.atTop (nhds (f (θ : CircleDomain))) →
          ¬ IsComputableRealSeq α_up) := by
  obtain ⟨f, hE, hfH, heval, _⟩ := thm7_exists_computableHalfSobolev_continuous_eval_eq hθ hα.1
  obtain ⟨h1, h2⟩ := no_computable_monotone_approx_of_eval_not_mem_semiComputable
    (f := f) (θ := θ) (heval.symm ▸ hα.2)
  exact ⟨f, hE, hfH, heval, h1, h2⟩

/-- Unconditional intended-domain joint non-vacuity witness for Theorem 7, Corollary 8, and
Corollary 9 at the non-zero irrational computable angle `θ = π / 3 ∈ Δ₁`. -/
theorem section7_nonvacuity_witness :
    ∃ (θ α : ℝ) (f : C(CircleDomain, ℝ)) (hE : boundaryDirichletEnergy f < ⊤)
      (α_low α_up : ℕ → ℝ),
      θ ∈ Delta1 ∧ Irrational θ ∧ θ ≠ 0 ∧
      α ∈ WeaklyComputable \ SemiComputable ∧
      IsComputableHalfSobolev (continuousToHalfSobolev f hE) ∧
      f (θ : CircleDomain) = α ∧
      f (θ : CircleDomain) ∈ Delta2 \ Delta1 ∧
      ¬ IsBanachMazurComputable f ∧
      StrictMono α_low ∧ Filter.Tendsto α_low Filter.atTop (nhds (f (θ : CircleDomain))) ∧
      ¬ IsComputableRealSeq α_low ∧
      StrictAnti α_up ∧ Filter.Tendsto α_up Filter.atTop (nhds (f (θ : CircleDomain))) ∧
      ¬ IsComputableRealSeq α_up := by
  let θ : ℝ := Real.pi / 3
  have hθ_d1 : θ ∈ Delta1 := isComputableReal_pi.div (isComputableReal_rat 3)
  have hθ_irr : Irrational θ := fun ⟨q, hq⟩ ↦
    isComputableReal_pi_and_irrational.2 ⟨3 * q, by push_cast; dsimp [θ] at hq; linarith⟩
  have hθ_ne : θ ≠ 0 := div_ne_zero Real.pi_ne_zero (by norm_num)
  obtain ⟨α, hα_c2, hα_ns⟩ := exists_mem_weaklyComputable_not_mem_semiComputable
  obtain ⟨f, hE, hfH, heval, _⟩ := thm7_exists_computableHalfSobolev_continuous_eval_eq hθ_d1 hα_c2
  have hd2 : f (θ : CircleDomain) ∈ Delta2 :=
    thm7_eval_mem_delta2_of_computableHalfSobolev_continuous hθ_d1 hfH
  have hnd1 : f (θ : CircleDomain) ∉ Delta1 := fun hd1 ↦
    hα_ns (Or.inl (delta1_subset_sigma1 (heval ▸ hd1)))
  let α_low : ℕ → ℝ := fun n ↦ α - 1 / (((n + 1 : ℕ) : ℝ))
  let α_up : ℕ → ℝ := fun n ↦ α + 1 / (((n + 1 : ℕ) : ℝ))
  have hinv_lim : Filter.Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
    have h := tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    exact h.congr fun n ↦ by simp [one_div]
  have hlow_mono : StrictMono α_low := fun i j hij ↦ by
    have hlt : ((i + 1 : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (Nat.succ_lt_succ hij)
    exact sub_lt_sub_left (one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (Nat.succ_pos i)) hlt) α
  have hup_anti : StrictAnti α_up := fun i j hij ↦ by
    have hlt : ((i + 1 : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (Nat.succ_lt_succ hij)
    exact add_lt_add_right (one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (Nat.succ_pos i)) hlt) α
  have hlow_lim : Filter.Tendsto α_low Filter.atTop (nhds (f (θ : CircleDomain))) := by
    rw [heval]; simpa [α_low] using (tendsto_const_nhds (x := α)).sub hinv_lim
  have hup_lim : Filter.Tendsto α_up Filter.atTop (nhds (f (θ : CircleDomain))) := by
    rw [heval]; simpa [α_up] using (tendsto_const_nhds (x := α)).add hinv_lim
  obtain ⟨hnlow, hnup⟩ := no_computable_monotone_approx_of_eval_not_mem_semiComputable
    (f := f) (θ := θ) (heval.symm ▸ hα_ns)
  exact ⟨θ, α, f, hE, α_low, α_up, hθ_d1, hθ_irr, hθ_ne, ⟨hα_c2, hα_ns⟩, hfH, heval,
    ⟨hd2, hnd1⟩, fun hbm ↦ hnd1 (hbm.eval_mem_delta1 hθ_d1),
    hlow_mono, hlow_lim, hnlow α_low hlow_mono.monotone hlow_lim,
    hup_anti, hup_lim, hnup α_up hup_anti.antitone hup_lim⟩

end

end Papers.arxiv_2601_06954
