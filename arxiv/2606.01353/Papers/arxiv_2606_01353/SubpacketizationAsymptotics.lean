module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad NaseriTehrani, MohammadJavad
   Salehi, Antti Tölli, "Low-Subpacketization MIMO Coded Caching with Flexible Stream
   Allocation", arXiv:2606.01353 (v1), https://arxiv.org/abs/2606.01353. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2606_01353.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Subpacketization Ratio Asymptotics and Non-Integer Parameter Extensions

This module formalizes the subpacketization comparison and Stirling asymptotic analysis
(Section III, Remark 1) together with the phantom-user padding and adjacent-integer memory-sharing
extensions for non-integer operating parameters (Section III, Remark 2) of `arXiv:2606.01353v2`.

## Main declarations

- `Papers.arxiv_2606_01353.dofOptimizedSubpacketization`, `subpacketizationRatio`: Baseline
  MIMO coded-caching subpacketization $\Theta_{\mathrm{MIMO\text{-}CC}} = \beta \binom{K}{t}
  \binom{K - t - 1}{\Omega - t - 1}$ and ratio $\Theta(\Omega, \beta) /
  \Theta_{\mathrm{MIMO\text{-}CC}}$.
- `Papers.arxiv_2606_01353.subpacketizationRatio_eq`,
  `proposedSubpacketization_lt_dofOptimizedSubpacketization`: Cancellation of $\beta$ and strict
  finite-regime subpacketization reduction whenever $\Delta = \Omega - t \ge 2$.
- `Papers.arxiv_2606_01353.binaryEntropyTwo`: Base-$2$ binary entropy
  $H(\gamma) = h_{\mathrm{nat}}(\gamma) / \ln 2$ satisfying $2^{x H(\gamma)} =
  \exp(x h_{\mathrm{nat}}(\gamma))$.
- `Papers.arxiv_2606_01353.choose_mul_isEquivalent_binaryEntropy`,
  `pred_choose_isEquivalent_pow_div_factorial`: Stirling asymptotic equivalence for proportional
  central-regime binomial coefficients $\binom{mb}{ma}$ and polynomial asymptotic equivalence for
  falling binomial coefficients $\binom{n - 1}{d}$.
- `Papers.arxiv_2606_01353.subpacketizationRatio_isEquivalent`,
  `subpacketizationRatio_isBigO`: Exact asymptotic constant and
  $\mathcal{O}(K^{-(\Delta - 1)} 2^{-K (1 - 1/\Delta) H(\gamma)})$ exponential decay of the
  subpacketization ratio along admissible scaling sequences.
- `Papers.arxiv_2606_01353.paddedUsers`, `paddedGroupCount`, `memoryShareLower`,
  `memoryShareUpper`, `memoryShareWeight`, `relativePaddingDoFLoss`: Phantom-user padding
  $\bar{K} = \Delta \lceil K / \Delta \rceil$, adjacent-integer memory sharing around $P\gamma$,
  and vanishing relative padding DoF loss as $K \to \infty$.

## Source correspondence

- Section III, Remark 1 (`Virtual_Decomposition_BC_MIMO.tex:142-179`, `eq:subpack_ratio`):
  `dofOptimizedSubpacketization`,
  `subpacketizationRatio`, `subpacketizationRatio_eq`,
  `proposedSubpacketization_lt_dofOptimizedSubpacketization`, `binaryEntropyTwo`,
  `choose_mul_isEquivalent_binaryEntropy`, `pred_choose_isEquivalent_pow_div_factorial`,
  `subpacketizationRatio_isEquivalent`, `subpacketizationRatio_isBigO`.
- Section III, Remark 2 (`Virtual_Decomposition_BC_MIMO.tex:274-277`): `paddedUsers`,
  `paddedGroupCount`, `paddedUsers_eq_mul_ceil`,
  `tendsto_paddedUsers_div`, `memoryShareLower`, `memoryShareUpper`, `memoryShareWeight`,
  `memoryShare_convex_combination`, `relativePaddingDoFLoss`, `tendsto_relativePaddingDoFLoss`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_01353

open Asymptotics Filter
open scoped Nat Topology

/-! ### Finite-Regime Subpacketization Comparison -/

/-- Baseline subpacketization level $\beta \binom{K}{t} \binom{K - t - 1}{\Omega - t - 1}$ of the
DoF-optimized MIMO coded-caching scheme serving $\Omega$-user subsets with $\beta$ streams per
active user. -/
def dofOptimizedSubpacketization (K t Ω β : ℕ) : ℕ :=
  β * K.choose t * (K - t - 1).choose (Ω - t - 1)

lemma dofOptimizedSubpacketization_def (K t Ω β : ℕ) :
    dofOptimizedSubpacketization K t Ω β = β * K.choose t * (K - t - 1).choose (Ω - t - 1) := by rfl

/-- Strict positivity of `dofOptimizedSubpacketization K t Ω β` when $t + 1 \le \Omega \le K$ and
$\beta \ge 1$. -/
theorem dofOptimizedSubpacketization_pos {K t Ω β : ℕ} (hKt : t + 1 ≤ K) (hΩt : t + 1 ≤ Ω)
    (hΩK : Ω ≤ K) (hβ : 1 ≤ β) :
    1 ≤ dofOptimizedSubpacketization K t Ω β := by
  rw [dofOptimizedSubpacketization_def]
  exact le_trans (le_trans hβ (Nat.le_mul_of_pos_right β (Nat.choose_pos (by omega))))
    (Nat.le_mul_of_pos_right (β * K.choose t) (Nat.choose_pos (by omega)))

/-- Ratio $\Theta(\Omega, \beta) / \Theta_{\mathrm{MIMO\text{-}CC}}$ comparing the virtual
broadcast-channel decomposition subpacketization against the baseline MIMO coded-caching
subpacketization. -/
noncomputable def subpacketizationRatio (K t Ω β : ℕ) : ℝ :=
  (proposedSubpacketization K t Ω β : ℝ) / (dofOptimizedSubpacketization K t Ω β : ℝ)

lemma subpacketizationRatio_def (K t Ω β : ℕ) :
    subpacketizationRatio K t Ω β =
      (proposedSubpacketization K t Ω β : ℝ) / (dofOptimizedSubpacketization K t Ω β : ℝ) := by rfl

/-- Exact cancellation of the per-user stream multiplicity $\beta \ge 1$ in
`subpacketizationRatio K t Ω β` whenever $t + 1 \le \Omega \le K$. -/
theorem subpacketizationRatio_eq {K t Ω β : ℕ} (hβ : 1 ≤ β) (hKt : t + 1 ≤ K)
    (hΩt : t + 1 ≤ Ω) (hΩK : Ω ≤ K) :
    subpacketizationRatio K t Ω β =
      ((K / (Ω - t)).choose (t / (Ω - t)) : ℝ) /
        ((K.choose t : ℝ) * ((K - t - 1).choose (Ω - t - 1) : ℝ)) := by
  have hβ' : (β : ℝ) ≠ 0 := by exact_mod_cast (by omega : β ≠ 0)
  have hc1 : (K.choose t : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : t ≤ K)).ne'
  have hc2 : ((K - t - 1).choose (Ω - t - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : Ω - t - 1 ≤ K - t - 1)).ne'
  rw [subpacketizationRatio_def, proposedSubpacketization_def, dofOptimizedSubpacketization_def]
  push_cast; field_simp

private lemma choose_le_choose_add_diag (n k : ℕ) :
    ∀ d : ℕ, n.choose k ≤ (n + d).choose (k + d)
  | 0 => le_rfl
  | d + 1 => by
      have hstep : (n + d).choose (k + d) ≤ (n + d + 1).choose (k + d + 1) := by
        rw [Nat.choose_succ_succ']; exact Nat.le_add_right _ _
      simpa [Nat.add_assoc] using le_trans (choose_le_choose_add_diag n k d) hstep

private lemma choose_lt_choose_mul {P s Δ : ℕ} (hs : 1 ≤ s) (hsP : s < P) (hΔ : 2 ≤ Δ) :
    P.choose s < (Δ * P).choose (Δ * s) := by
  have hstep1 : P.choose s < (P + 1).choose (s + 1) := by
    rw [Nat.choose_succ_succ']; have := Nat.choose_pos (by omega : s + 1 ≤ P); omega
  set d : ℕ := (Δ - 1) * s - 1
  have hd_eq : 1 + d = (Δ - 1) * s := by have := Nat.mul_pos (by omega : 0 < Δ - 1) hs; omega
  have hs_eq : s + 1 + d = Δ * s := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ Δ)]
  have hP_le : P + 1 + d ≤ Δ * P := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ Δ)]
  have hdiag := hs_eq ▸ choose_le_choose_add_diag (P + 1) (s + 1) d
  exact lt_of_lt_of_le hstep1 (le_trans hdiag (Nat.choose_le_choose (Δ * s) hP_le))

/-- For every feasible operating point $(\Omega, \beta)$ with $K \ge t + 1$ and virtual group size
$\Delta = \Omega - t \ge 2$, the proposed subpacketization is strictly smaller than
`dofOptimizedSubpacketization K t Ω β`. -/
theorem proposedSubpacketization_lt_dofOptimizedSubpacketization {K t L G Ω β : ℕ}
    (hFeas : IsFeasibleOperatingPoint K t L G Ω β) (hKt : t + 1 ≤ K) (hΔ : 2 ≤ Ω - t) :
    proposedSubpacketization K t Ω β < dofOptimizedSubpacketization K t Ω β := by
  rcases (isFeasibleOperatingPoint_iff K t L G Ω β).mp hFeas with ⟨hLD, hDiv⟩
  have hβ : 1 ≤ β := (isLinearlyDecodablePoint_iff t L G Ω β).mp hLD |>.2.1
  rcases (isDivisibleOperatingPoint_iff K t Ω).mp hDiv with ⟨hΩt, hK_div, ht_div, _, hs_pos⟩
  rcases omega_le_users_of_dvd hKt hΩt hK_div ht_div with ⟨hsP, hΩK⟩
  set Δ : ℕ := Ω - t; set P : ℕ := K / Δ; set s : ℕ := t / Δ
  have hK_eq : Δ * P = K := Nat.mul_div_cancel' hK_div
  have ht_eq : Δ * s = t := Nat.mul_div_cancel' ht_div
  have hlt_choose : P.choose s < K.choose t := by
    rw [← hK_eq, ← ht_eq]; exact choose_lt_choose_mul hs_pos (by omega) hΔ
  rw [proposedSubpacketization_def, dofOptimizedSubpacketization_def]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt_choose (by omega))
    (Nat.le_mul_of_pos_right (β * K.choose t) (Nat.choose_pos (by omega)))

/-- Under the hypotheses of `proposedSubpacketization_lt_dofOptimizedSubpacketization`, the
subpacketization ratio lies strictly in $(0, 1)$. -/
theorem subpacketizationRatio_lt_one {K t L G Ω β : ℕ}
    (hFeas : IsFeasibleOperatingPoint K t L G Ω β) (hKt : t + 1 ≤ K) (hΔ : 2 ≤ Ω - t) :
    0 < subpacketizationRatio K t Ω β ∧ subpacketizationRatio K t Ω β < 1 := by
  rcases (isFeasibleOperatingPoint_iff K t L G Ω β).mp hFeas with ⟨hLD, hDiv⟩
  have hβ : 1 ≤ β := (isLinearlyDecodablePoint_iff t L G Ω β).mp hLD |>.2.1
  rcases (isDivisibleOperatingPoint_iff K t Ω).mp hDiv with ⟨hΩt, hK_div, ht_div, _, _⟩
  have hΩK : Ω ≤ K := (omega_le_users_of_dvd hKt hΩt hK_div ht_div).2
  have hprop_pos : (0 : ℝ) < proposedSubpacketization K t Ω β := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one
      (proposedSubpacketization_pos hKt hΩt hβ hK_div ht_div)
  have hdof_pos : (0 : ℝ) < dofOptimizedSubpacketization K t Ω β := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one
      (dofOptimizedSubpacketization_pos hKt hΩt hΩK hβ)
  have hlt : (proposedSubpacketization K t Ω β : ℝ) < dofOptimizedSubpacketization K t Ω β := by
    exact_mod_cast proposedSubpacketization_lt_dofOptimizedSubpacketization hFeas hKt hΔ
  rw [subpacketizationRatio_def]
  exact ⟨div_pos hprop_pos hdof_pos, (div_lt_one hdof_pos).mpr hlt⟩

/-! ### Base-2 Binary Entropy -/

/-- Base-$2$ binary entropy function $H(\gamma) = h_{\mathrm{nat}}(\gamma) / \ln 2 =
-\gamma \log_2 \gamma - (1 - \gamma) \log_2 (1 - \gamma)$. -/
noncomputable def binaryEntropyTwo (γ : ℝ) : ℝ :=
  Real.binEntropy γ / Real.log 2

lemma binaryEntropyTwo_def (γ : ℝ) : binaryEntropyTwo γ = Real.binEntropy γ / Real.log 2 := by rfl

@[simp]
theorem binaryEntropyTwo_zero : binaryEntropyTwo 0 = 0 := by
  rw [binaryEntropyTwo_def, Real.binEntropy_zero, zero_div]

@[simp]
theorem binaryEntropyTwo_one : binaryEntropyTwo 1 = 0 := by
  rw [binaryEntropyTwo_def, Real.binEntropy_one, zero_div]

/-- Strict positivity of the base-$2$ binary entropy on $(0, 1)$. -/
theorem binaryEntropyTwo_pos {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    0 < binaryEntropyTwo γ := by
  rw [binaryEntropyTwo_def]
  exact div_pos (Real.binEntropy_pos hγ₀ hγ₁) (Real.log_pos (by norm_num))

/-- Nonnegativity of the base-$2$ binary entropy on $[0, 1]$. -/
theorem binaryEntropyTwo_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    0 ≤ binaryEntropyTwo γ := by
  rw [binaryEntropyTwo_def]
  exact div_nonneg (Real.binEntropy_nonneg hγ₀ hγ₁) (Real.log_nonneg (by norm_num))

/-- Symmetry $H(1 - \gamma) = H(\gamma)$ of the base-$2$ binary entropy. -/
theorem binaryEntropyTwo_one_sub (γ : ℝ) :
    binaryEntropyTwo (1 - γ) = binaryEntropyTwo γ := by
  rw [binaryEntropyTwo_def, binaryEntropyTwo_def, Real.binEntropy_one_sub]

/-- Normalization $H(1/2) = 1$ bit at uniform cache ratio $\gamma = 1/2$. -/
theorem binaryEntropyTwo_one_half : binaryEntropyTwo (1 / 2) = 1 := by
  rw [binaryEntropyTwo_def, one_div, Real.binEntropy_two_inv,
    div_self (Real.log_pos (by norm_num)).ne']

/-- Exponential base-change identity $2^{x H(\gamma)} = \exp(x h_{\mathrm{nat}}(\gamma))$ linking
base-$2$ powers of `binaryEntropyTwo` to the natural-base `Real.binEntropy`. -/
theorem two_rpow_mul_binaryEntropyTwo (x γ : ℝ) :
    (2 : ℝ) ^ (x * binaryEntropyTwo γ) = Real.exp (x * Real.binEntropy γ) := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), binaryEntropyTwo_def]
  congr 1; field_simp

/-! ### Stirling Binomial Asymptotics and Exponential Subpacketization Reduction -/

private lemma tendsto_mul_const_atTop {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun m : ℕ ↦ m * k) atTop atTop :=
  tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_right m hk) tendsto_id

private lemma one_sub_rat_ratio {a b : ℕ} (hab : a < b) :
    1 - (a : ℝ) / (b : ℝ) = ((b - a : ℕ) : ℝ) / (b : ℝ) := by
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [Nat.cast_sub hab.le]; field_simp

private lemma stirling_binomial_ratio_eq {a b m : ℕ} (ha : 1 ≤ a) (hab : a < b) (hm : 1 ≤ m) :
    let c : ℕ := b - a
    let γ : ℝ := (a : ℝ) / (b : ℝ)
    let S : ℕ → ℝ := fun n ↦ Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n
    S (m * b) / (S (m * a) * S (m * c)) =
      (2 : ℝ) ^ ((m * b : ℝ) * binaryEntropyTwo γ) /
        Real.sqrt (2 * Real.pi * (m * b : ℝ) * γ * (1 - γ)) := by
  intro c γ S
  have habc_nat : m * a + m * c = m * b := by rw [← Nat.mul_add]; congr 1; omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hγ_pos : 0 < γ := div_pos ha_pos hb_pos
  have h1γ_eq : 1 - γ = (c : ℝ) / (b : ℝ) := one_sub_rat_ratio hab
  have h1γ_pos : 0 < 1 - γ := h1γ_eq ▸ div_pos hc_pos hb_pos
  have hma_eq : ((m * a : ℕ) : ℝ) = (m * b : ℝ) * γ := by
    dsimp [γ]; push_cast; field_simp [hb_pos.ne']
  have hmc_eq : ((m * c : ℕ) : ℝ) = (m * b : ℝ) * (1 - γ) := by
    rw [h1γ_eq]; push_cast; field_simp [hb_pos.ne']
  have hsqrt_prod :
      Real.sqrt (2 * ((m * a : ℕ) : ℝ) * Real.pi) *
          Real.sqrt (2 * ((m * c : ℕ) : ℝ) * Real.pi) =
        Real.sqrt (2 * ((m * b : ℕ) : ℝ) * Real.pi) *
          Real.sqrt (2 * Real.pi * (m * b : ℝ) * γ * (1 - γ)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1; rw [hma_eq, hmc_eq]; push_cast; ring
  have hexp_pow :
      (((m * b : ℕ) : ℝ) / Real.exp 1) ^ (m * b) /
          ((((m * a : ℕ) : ℝ) / Real.exp 1) ^ (m * a) *
            (((m * c : ℕ) : ℝ) / Real.exp 1) ^ (m * c)) =
        (2 : ℝ) ^ ((m * b : ℝ) * binaryEntropyTwo γ) := by
    rw [two_rpow_mul_binaryEntropyTwo, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.negMulLog, Real.negMulLog]
    have hlin :
        (m * b : ℝ) * (-γ * Real.log γ + -(1 - γ) * Real.log (1 - γ)) =
          ((m * a : ℕ) : ℝ) * Real.log γ⁻¹ + ((m * c : ℕ) : ℝ) * Real.log (1 - γ)⁻¹ := by
      rw [Real.log_inv, Real.log_inv, hma_eq, hmc_eq]; ring
    rw [hlin, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (inv_pos.mpr hγ_pos), Real.exp_log (inv_pos.mpr h1γ_pos)]
    have hinv_a : γ⁻¹ = ((m * b : ℕ) : ℝ) / ((m * a : ℕ) : ℝ) := by
      rw [hma_eq]; push_cast; field_simp [hm_pos.ne', hb_pos.ne', hγ_pos.ne']
    have hinv_c : (1 - γ)⁻¹ = ((m * b : ℕ) : ℝ) / ((m * c : ℕ) : ℝ) := by
      rw [hmc_eq]; push_cast; field_simp [hm_pos.ne', hb_pos.ne', h1γ_pos.ne']
    rw [hinv_a, hinv_c, div_pow, div_pow, div_pow, div_pow, div_pow, div_mul_div_comm,
      ← pow_add, habc_nat]
    have hmb_add : ((m * b : ℕ) : ℝ) ^ (m * a) * ((m * b : ℕ) : ℝ) ^ (m * c) =
        ((m * b : ℕ) : ℝ) ^ (m * b) := by rw [← pow_add, habc_nat]
    have he_ne : Real.exp 1 ^ (m * b) ≠ 0 := pow_ne_zero _ (Real.exp_pos 1).ne'
    have hma_ne : ((m * a : ℕ) : ℝ) ^ (m * a) ≠ 0 := pow_ne_zero _ (by push_cast; positivity)
    have hmc_ne : ((m * c : ℕ) : ℝ) ^ (m * c) ≠ 0 := pow_ne_zero _ (by push_cast; positivity)
    field_simp; linarith [hmb_add]
  have hsqrt_mb_ne : Real.sqrt (2 * ((m * b : ℕ) : ℝ) * Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (by push_cast; positivity)).ne'
  have hsqrt_rem_ne : Real.sqrt (2 * Real.pi * (m * b : ℝ) * γ * (1 - γ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  dsimp [S]; rw [mul_mul_mul_comm, hsqrt_prod, mul_div_mul_comm, hexp_pow]; field_simp

/-- Stirling asymptotic equivalence for proportional central-regime binomial coefficients: for fixed
integers $1 \le a < b$ and rational ratio $\gamma = a / b$, as $m \to \infty$,
$$\binom{mb}{ma} \sim \frac{2^{mb H(\gamma)}}{\sqrt{2\pi mb \gamma (1 - \gamma)}}.$$ -/
theorem choose_mul_isEquivalent_binaryEntropy {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    (fun m : ℕ ↦ ((m * b).choose (m * a) : ℝ)) ~[Filter.atTop]
      (fun m : ℕ ↦
        (2 : ℝ) ^ ((m * b : ℝ) * binaryEntropyTwo ((a : ℝ) / (b : ℝ))) /
          Real.sqrt (2 * Real.pi * (m * b : ℝ) * ((a : ℝ) / (b : ℝ)) *
            (1 - (a : ℝ) / (b : ℝ)))) := by
  set c : ℕ := b - a
  have hfact_eq :
      (fun m : ℕ ↦ ((m * b).choose (m * a) : ℝ)) =
        fun m : ℕ ↦
          ((m * b).factorial : ℝ) / (((m * a).factorial : ℝ) * ((m * c).factorial : ℝ)) := by
    ext m
    have hid := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_left m hab.le)
    rw [← Nat.mul_sub_left_distrib] at hid
    have hid_r :
        ((m * b).choose (m * a) : ℝ) * ((m * a).factorial : ℝ) * ((m * c).factorial : ℝ) =
          ((m * b).factorial : ℝ) := by exact_mod_cast hid
    have hfa : ((m * a).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (m * a)).ne'
    have hfc : ((m * c).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (m * c)).ne'
    rw [eq_div_iff (mul_ne_zero hfa hfc)]; linarith
  have hSb := Stirling.factorial_isEquivalent_stirling.comp_tendsto
    (tendsto_mul_const_atTop (by omega : 1 ≤ b))
  have hSa := Stirling.factorial_isEquivalent_stirling.comp_tendsto (tendsto_mul_const_atTop ha)
  have hSc := Stirling.factorial_isEquivalent_stirling.comp_tendsto
    (tendsto_mul_const_atTop (by omega : 1 ≤ c))
  rw [hfact_eq]
  refine (hSb.div (hSa.mul hSc)).trans_eventuallyEq ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact stirling_binomial_ratio_eq ha hab hm

private lemma nat_sub_const_isEquivalent (k : ℕ) :
    (fun n : ℕ ↦ ((n - k : ℕ) : ℝ)) ~[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine isEquivalent_of_tendsto_one ?_
  have hlim : Tendsto (fun n : ℕ ↦ 1 - (k : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (max k 1)] with n hn
  have hn_pos : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right k 1) hn)).ne'
  rw [Pi.div_apply, Nat.cast_sub (le_trans (le_max_left k 1) hn), sub_div, div_self hn_pos]

private lemma pred_descFactorial_isEquivalent_pow :
    ∀ d : ℕ, (fun n : ℕ ↦ ((n - 1).descFactorial d : ℝ)) ~[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ d)
  | 0 => by simp only [Nat.descFactorial_zero, Nat.cast_one, pow_zero]; exact IsEquivalent.refl
  | d + 1 => by
      have hterm : (fun n : ℕ ↦ ((n - 1 - d : ℕ) : ℝ)) ~[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) :=
        (nat_sub_const_isEquivalent (1 + d)).congr_left
          (Eventually.of_forall fun n ↦ by dsimp; rw [Nat.sub_sub])
      refine ((hterm.mul (pred_descFactorial_isEquivalent_pow d)).congr_left ?_).trans_eventuallyEq
        (Eventually.of_forall fun n ↦ by simp [pow_succ'])
      exact Eventually.of_forall fun n ↦ by simp [Nat.descFactorial_succ]

/-- Polynomial asymptotic equivalence for fixed-bottom binomial coefficients: for every fixed
integer $d \in \mathbb{N}$, as $n \to \infty$, $\binom{n - 1}{d} \sim n^d / d!$. -/
theorem pred_choose_isEquivalent_pow_div_factorial (d : ℕ) :
    (fun n : ℕ ↦ ((n - 1).choose d : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ d / (d.factorial : ℝ)) := by
  have hdesc : (fun n : ℕ ↦ ((n - 1).choose d : ℝ)) =
      fun n : ℕ ↦ ((n - 1).descFactorial d : ℝ) / (d.factorial : ℝ) := by
    ext n
    have hfd : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
    have hid : ((n - 1).descFactorial d : ℝ) = (d.factorial : ℝ) * ((n - 1).choose d : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (n - 1) d
    rw [hid, mul_div_cancel_left₀ _ hfd]
  rw [hdesc]; exact (pred_descFactorial_isEquivalent_pow d).div IsEquivalent.refl

/-- Every member $m \ge 1$ of the proportional scaling family $K_m = m b \Delta$,
$t_m = m a \Delta$, $\Omega_m = m a \Delta + \Delta$ defines a feasible operating point
$(\Omega_m, \beta)$ whenever $1 \le a < b$, $\Delta \ge 1$, $1 \le \beta \le G$, and
$\Delta \beta \le L$. -/
theorem isFeasibleOperatingPoint_scaling {a b Δ L G β m : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hΔ : 1 ≤ Δ) (hβ : 1 ≤ β) (hβG : β ≤ G) (hΔβL : Δ * β ≤ L) (hm : 1 ≤ m) :
    IsFeasibleOperatingPoint (m * b * Δ) (m * a * Δ) L G (m * a * Δ + Δ) β := by
  have hΔL : Δ ≤ L := le_trans (Nat.le_mul_of_pos_right Δ hβ) hΔβL
  have hsub : m * a * Δ + Δ - m * a * Δ = Δ := Nat.add_sub_cancel_left _ _
  rw [isFeasibleOperatingPoint_iff, isLinearlyDecodablePoint_iff, isDivisibleOperatingPoint_iff]
  refine ⟨⟨by omega, hβ, by omega, by omega, hβG, by rw [hsub]; exact hΔβL⟩,
    ⟨by omega, ⟨m * b, by rw [hsub]; ring⟩, ⟨m * a, by rw [hsub]; ring⟩, ?_, ?_⟩⟩
  · rw [hsub, Nat.mul_div_cancel _ (by omega : 0 < Δ)]; exact Nat.mul_pos hm (by omega)
  · rw [hsub, Nat.mul_div_cancel _ (by omega : 0 < Δ)]; exact Nat.mul_pos hm ha

/-- Exact Stirling asymptotic equivalence for the subpacketization ratio along the admissible
scaling family $K_m = m b \Delta$, $t_m = m a \Delta$, $\Omega_m = m a \Delta + \Delta$ with fixed
virtual group size $\Delta \ge 2$, stream count $\beta \ge 1$, and rational cache ratio
$\gamma = a / b \in (0, 1)$. -/
theorem subpacketizationRatio_isEquivalent {a b Δ β : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hΔ : 2 ≤ Δ) (hβ : 1 ≤ β) :
    (fun m : ℕ ↦ subpacketizationRatio (m * b * Δ) (m * a * Δ) (m * a * Δ + Δ) β) ~[Filter.atTop]
      (fun m : ℕ ↦
        ((Real.sqrt (Δ : ℝ) * ((Δ - 1).factorial : ℝ)) /
            (1 - (a : ℝ) / (b : ℝ)) ^ (Δ - 1)) *
          (((m * b * Δ : ℕ) : ℝ) ^ (-((Δ - 1 : ℕ) : ℝ)) *
            (2 : ℝ) ^ (-((m * b * Δ : ℕ) : ℝ) * (1 - 1 / (Δ : ℝ)) *
              binaryEntropyTwo ((a : ℝ) / (b : ℝ))))) := by
  set c : ℕ := b - a
  have hnum := choose_mul_isEquivalent_binaryEntropy ha hab
  set γ : ℝ := (a : ℝ) / (b : ℝ)
  have hc : 1 ≤ c := by omega
  have hγΔ : ((a * Δ : ℕ) : ℝ) / ((b * Δ : ℕ) : ℝ) = γ := by
    have hΔ_ne : (Δ : ℝ) ≠ 0 := by exact_mod_cast (by omega : Δ ≠ 0)
    dsimp [γ]; push_cast; exact mul_div_mul_right (a : ℝ) (b : ℝ) hΔ_ne
  have hden1_raw := choose_mul_isEquivalent_binaryEntropy
    (Nat.mul_pos ha (by omega : 0 < Δ)) (Nat.mul_lt_mul_of_pos_right hab (by omega : 0 < Δ))
  have hden1 :
      (fun m : ℕ ↦ ((m * b * Δ).choose (m * a * Δ) : ℝ)) ~[Filter.atTop]
        (fun m : ℕ ↦
          (2 : ℝ) ^ (((m * b * Δ : ℕ) : ℝ) * binaryEntropyTwo γ) /
            Real.sqrt (2 * Real.pi * ((m * b * Δ : ℕ) : ℝ) * γ * (1 - γ))) := by
    refine (hden1_raw.congr_left (Eventually.of_forall fun m ↦ ?_)).trans_eventuallyEq
      (Eventually.of_forall fun m ↦ ?_)
    · rw [Nat.mul_assoc, Nat.mul_assoc]
    · rw [hγΔ]; push_cast; ring_nf
  have hden2 := (pred_choose_isEquivalent_pow_div_factorial (Δ - 1)).comp_tendsto
    (tendsto_mul_const_atTop (Nat.mul_pos hc (by omega : 0 < Δ)))
  have hratio_ev :
      (fun m : ℕ ↦ subpacketizationRatio (m * b * Δ) (m * a * Δ) (m * a * Δ + Δ) β) =ᶠ[atTop]
        fun m : ℕ ↦
          ((m * b).choose (m * a) : ℝ) /
            (((m * b * Δ).choose (m * a * Δ) : ℝ) *
              (((m * (c * Δ) - 1).choose (Δ - 1) : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_diff : m * a + 1 ≤ m * b := by
      have : 1 ≤ m * (b - a) := Nat.mul_pos hm hc
      have := Nat.mul_sub_left_distrib m b a; omega
    have hΩK : m * a * Δ + Δ ≤ m * b * Δ := by nlinarith
    have hΩt : m * a * Δ + 1 ≤ m * a * Δ + Δ := by omega
    rw [subpacketizationRatio_eq hβ (le_trans hΩt hΩK) hΩt hΩK]
    have hsub1 : m * a * Δ + Δ - m * a * Δ = Δ := Nat.add_sub_cancel_left _ _
    have hsub2 : m * b * Δ - m * a * Δ = m * (c * Δ) := by
      rw [← Nat.sub_mul, ← Nat.mul_sub_left_distrib, Nat.mul_assoc]
    rw [hsub1, hsub2, Nat.mul_div_cancel _ (by omega : 0 < Δ),
      Nat.mul_div_cancel _ (by omega : 0 < Δ)]
  refine (hratio_ev.trans_isEquivalent (hnum.div (hden1.mul hden2))).trans_eventuallyEq ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc
  have hΔ_pos : (0 : ℝ) < Δ := by exact_mod_cast (by omega : 0 < Δ)
  have hγ_pos : 0 < γ := div_pos ha_pos hb_pos
  have h1γ_eq : 1 - γ = (c : ℝ) / (b : ℝ) := one_sub_rat_ratio hab
  have h1γ_pos : 0 < 1 - γ := h1γ_eq ▸ div_pos hc_pos hb_pos
  have hK_pos : (0 : ℝ) < ((m * b * Δ : ℕ) : ℝ) := by push_cast; positivity
  have hbase_pos : 0 < 2 * Real.pi * (m * b : ℝ) * γ * (1 - γ) := by positivity
  have hsqrt_K :
      Real.sqrt (2 * Real.pi * ((m * b * Δ : ℕ) : ℝ) * γ * (1 - γ)) =
        Real.sqrt (2 * Real.pi * (m * b : ℝ) * γ * (1 - γ)) * Real.sqrt (Δ : ℝ) := by
    rw [← Real.sqrt_mul hbase_pos.le]; congr 1; push_cast; ring
  have hmcΔ_eq : ((m * (c * Δ) : ℕ) : ℝ) = ((m * b * Δ : ℕ) : ℝ) * (1 - γ) := by
    rw [h1γ_eq]; push_cast; field_simp [hb_pos.ne']
  have hrpow_K :
      ((m * b * Δ : ℕ) : ℝ) ^ (-((Δ - 1 : ℕ) : ℝ)) = (((m * b * Δ : ℕ) : ℝ) ^ (Δ - 1))⁻¹ := by
    rw [Real.rpow_neg hK_pos.le, Real.rpow_natCast]
  have hpow2 :
      (2 : ℝ) ^ ((m * b : ℝ) * binaryEntropyTwo γ) /
          (2 : ℝ) ^ (((m * b * Δ : ℕ) : ℝ) * binaryEntropyTwo γ) =
        (2 : ℝ) ^ (-((m * b * Δ : ℕ) : ℝ) * (1 - 1 / (Δ : ℝ)) * binaryEntropyTwo γ) := by
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; field_simp [hΔ_pos.ne']; ring
  have hsqrt_base_ne : Real.sqrt (2 * Real.pi * (m * b : ℝ) * γ * (1 - γ)) ≠ 0 :=
    (Real.sqrt_pos.mpr hbase_pos).ne'
  have hpow2_den_ne : (2 : ℝ) ^ (((m * b * Δ : ℕ) : ℝ) * binaryEntropyTwo γ) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hKpow_ne : ((m * b * Δ : ℕ) : ℝ) ^ (Δ - 1) ≠ 0 := pow_ne_zero _ hK_pos.ne'
  have h1γpow_ne : (1 - γ) ^ (Δ - 1) ≠ 0 := pow_ne_zero _ h1γ_pos.ne'
  have hfact_ne : ((Δ - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (Δ - 1)).ne'
  dsimp [Function.comp]; rw [hsqrt_K, hmcΔ_eq, mul_pow, hrpow_K, ← hpow2]; field_simp

/-- Big-$\mathcal{O}$ exponential subpacketization reduction corollary: along the scaling family
$K_m = m b \Delta$, $t_m = m a \Delta$, $\Omega_m = m a \Delta + \Delta$ with $\Delta \ge 2$,
$\beta \ge 1$, and $\gamma = a / b \in (0, 1)$, the subpacketization ratio is
$\mathcal{O}(K_m^{-(\Delta - 1)} 2^{-K_m (1 - 1 / \Delta) H(\gamma)})$. -/
theorem subpacketizationRatio_isBigO {a b Δ β : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hΔ : 2 ≤ Δ) (hβ : 1 ≤ β) :
    (fun m : ℕ ↦ subpacketizationRatio (m * b * Δ) (m * a * Δ) (m * a * Δ + Δ) β) =O[Filter.atTop]
      (fun m : ℕ ↦
        ((m * b * Δ : ℕ) : ℝ) ^ (-((Δ - 1 : ℕ) : ℝ)) *
          (2 : ℝ) ^ (-((m * b * Δ : ℕ) : ℝ) * (1 - 1 / (Δ : ℝ)) *
            binaryEntropyTwo ((a : ℝ) / (b : ℝ)))) :=
  (subpacketizationRatio_isEquivalent ha hab hΔ hβ).trans_isBigO
    (Asymptotics.isBigO_const_mul_self _ _ _)

/-! ### Non-Integer Parameter Extensions: Phantom-User Padding and Memory Sharing -/

/-- Padded virtual group count $\bar{P} = \lceil K / \Delta \rceil = \lfloor (K + \Delta - 1) /
\Delta \rfloor$ obtained when padding $K$ users to a multiple of virtual group size $\Delta$. -/
def paddedGroupCount (K Δ : ℕ) : ℕ :=
  (K + Δ - 1) / Δ

lemma paddedGroupCount_def (K Δ : ℕ) : paddedGroupCount K Δ = (K + Δ - 1) / Δ := by rfl

/-- Phantom-user padded user count $\bar{K} = \Delta \lceil K / \Delta \rceil =
((K + \Delta - 1) / \Delta) \cdot \Delta$. -/
def paddedUsers (K Δ : ℕ) : ℕ :=
  ((K + Δ - 1) / Δ) * Δ

lemma paddedUsers_def (K Δ : ℕ) : paddedUsers K Δ = ((K + Δ - 1) / Δ) * Δ := by rfl

/-- Factorization $\bar{K} = \bar{P} \cdot \Delta$ of `paddedUsers` into `paddedGroupCount` times
$\Delta$. -/
theorem paddedUsers_eq_paddedGroupCount_mul (K Δ : ℕ) :
    paddedUsers K Δ = paddedGroupCount K Δ * Δ := by rfl

/-- Exact divisibility $\Delta \mid \bar{K}$ of the padded user count by the group size $\Delta$. -/
theorem dvd_paddedUsers (K Δ : ℕ) : Δ ∣ paddedUsers K Δ :=
  ⟨paddedGroupCount K Δ, mul_comm _ _⟩

/-- Padding never removes users: $K \le \bar{K}$ for every $\Delta \ge 1$. -/
theorem le_paddedUsers {K Δ : ℕ} (hΔ : 1 ≤ Δ) : K ≤ paddedUsers K Δ := by
  rw [paddedUsers_def]
  have hdiv := Nat.div_add_mod (K + Δ - 1) Δ
  have hmod : (K + Δ - 1) % Δ < Δ := Nat.mod_lt _ (by omega)
  have hmul : Δ * ((K + Δ - 1) / Δ) = ((K + Δ - 1) / Δ) * Δ := mul_comm _ _
  omega

/-- Strictly fewer than $\Delta$ phantom users are added: $\bar{K} < K + \Delta$ for every
$\Delta \ge 1$. -/
theorem paddedUsers_lt_add {K Δ : ℕ} (hΔ : 1 ≤ Δ) : paddedUsers K Δ < K + Δ := by
  rw [paddedUsers_def]; have := Nat.div_mul_le_self (K + Δ - 1) Δ; omega

/-- Agreement between `paddedGroupCount K Δ` and the rational ceiling $\lceil K / \Delta \rceil$
for $\Delta \ge 1$. -/
theorem paddedGroupCount_eq_ceil_div {K Δ : ℕ} (hΔ : 1 ≤ Δ) :
    paddedGroupCount K Δ = ⌈(K : ℚ) / (Δ : ℚ)⌉₊ := by
  have hΔ_pos : (0 : ℚ) < Δ := by exact_mod_cast (by omega : 0 < Δ)
  apply le_antisymm
  · by_cases hq : paddedGroupCount K Δ = 0
    · rw [hq]; exact Nat.zero_le _
    · have hlt : paddedGroupCount K Δ - 1 < ⌈(K : ℚ) / (Δ : ℚ)⌉₊ := by
        rw [Nat.lt_ceil, lt_div_iff₀ hΔ_pos]
        have hsub : (paddedGroupCount K Δ - 1) * Δ = paddedUsers K Δ - Δ := by
          rw [Nat.sub_mul, one_mul, paddedUsers_eq_paddedGroupCount_mul]
        have hbound := paddedUsers_lt_add (K := K) hΔ
        have hge : Δ ≤ paddedUsers K Δ := by
          rw [paddedUsers_eq_paddedGroupCount_mul]; nlinarith [Nat.pos_of_ne_zero hq]
        exact_mod_cast (by omega : (paddedGroupCount K Δ - 1) * Δ < K)
      omega
  · rw [Nat.ceil_le, div_le_iff₀ hΔ_pos]; exact_mod_cast le_paddedUsers (K := K) hΔ

/-- Agreement between `paddedUsers K Δ` and $\Delta \lceil K / \Delta \rceil$ for $\Delta \ge 1$. -/
theorem paddedUsers_eq_mul_ceil {K Δ : ℕ} (hΔ : 1 ≤ Δ) :
    paddedUsers K Δ = Δ * ⌈(K : ℚ) / (Δ : ℚ)⌉₊ := by
  rw [paddedUsers_eq_paddedGroupCount_mul, paddedGroupCount_eq_ceil_div hΔ, mul_comm]

/-- Asymptotic unit ratio $\bar{K} / K \to 1$ as $K \to \infty$ for fixed virtual group size
$\Delta \ge 1$. -/
theorem tendsto_paddedUsers_div {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    Tendsto (fun K : ℕ ↦ (paddedUsers K Δ : ℝ) / (K : ℝ)) atTop (𝓝 1) := by
  have hupper_lim : Tendsto (fun K : ℕ ↦ 1 + (Δ : ℝ) / (K : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with K hK
    exact (one_le_div (by exact_mod_cast hK)).mpr (by exact_mod_cast le_paddedUsers hΔ)
  · filter_upwards [eventually_ge_atTop 1] with K hK
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
    have hlt : (paddedUsers K Δ : ℝ) ≤ (K : ℝ) + (Δ : ℝ) := by
      exact_mod_cast le_of_lt (paddedUsers_lt_add (K := K) hΔ)
    simpa [add_div, div_self hK_pos.ne'] using div_le_div_of_nonneg_right hlt hK_pos.le

/-- Lower integer placement parameter $s_1 = \lfloor P \gamma \rfloor$ for memory sharing across
$P$ virtual cache groups at normalized cache size $\gamma$. -/
noncomputable def memoryShareLower (P : ℕ) (γ : ℝ) : ℕ :=
  ⌊(P : ℝ) * γ⌋₊

lemma memoryShareLower_def (P : ℕ) (γ : ℝ) : memoryShareLower P γ = ⌊(P : ℝ) * γ⌋₊ := by rfl

/-- Upper integer placement parameter $s_2 = \lceil P \gamma \rceil$ for memory sharing across
$P$ virtual cache groups at normalized cache size $\gamma$. -/
noncomputable def memoryShareUpper (P : ℕ) (γ : ℝ) : ℕ :=
  ⌈(P : ℝ) * γ⌉₊

lemma memoryShareUpper_def (P : ℕ) (γ : ℝ) : memoryShareUpper P γ = ⌈(P : ℝ) * γ⌉₊ := by rfl

/-- Convex memory-sharing weight $\eta \in [0, 1]$ splitting the file library between integer
placement parameters $s_1 = \lfloor P \gamma \rfloor$ and $s_2 = \lceil P \gamma \rceil$. -/
noncomputable def memoryShareWeight (P : ℕ) (γ : ℝ) : ℝ :=
  if memoryShareLower P γ < memoryShareUpper P γ then
    (memoryShareUpper P γ : ℝ) - (P : ℝ) * γ
  else
    1

lemma memoryShareWeight_def (P : ℕ) (γ : ℝ) :
    memoryShareWeight P γ =
      if memoryShareLower P γ < memoryShareUpper P γ then
        (memoryShareUpper P γ : ℝ) - (P : ℝ) * γ
      else 1 := by rfl

/-- For $\gamma \in [0, 1]$, the integer memory-sharing parameters bracket $P \gamma$ within at
most one unit and satisfy $s_1 \le s_2 \le P$. -/
theorem memoryShareLower_le_upper_and_le {P : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    (memoryShareLower P γ : ℝ) ≤ (P : ℝ) * γ ∧
      (P : ℝ) * γ ≤ (memoryShareUpper P γ : ℝ) ∧
      memoryShareUpper P γ ≤ memoryShareLower P γ + 1 ∧
      memoryShareUpper P γ ≤ P := by
  rw [memoryShareLower_def, memoryShareUpper_def]
  refine ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg P) hγ₀), Nat.le_ceil _,
    Nat.ceil_le_floor_add_one _, Nat.ceil_le.mpr ?_⟩
  nlinarith [Nat.cast_nonneg (α := ℝ) P]

/-- For every $\gamma \ge 0$, the memory-sharing weight `memoryShareWeight P γ` lies in $[0, 1]$. -/
theorem memoryShareWeight_mem_Icc {P : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    0 ≤ memoryShareWeight P γ ∧ memoryShareWeight P γ ≤ 1 := by
  rw [memoryShareWeight_def, memoryShareLower_def, memoryShareUpper_def]
  set x : ℝ := (P : ℝ) * γ
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg P) hγ₀
  split_ifs with hlt
  · have hle1 := Nat.ceil_le_floor_add_one x
    have hcast : (⌈x⌉₊ : ℝ) = (⌊x⌋₊ : ℝ) + 1 := by exact_mod_cast (by omega : ⌈x⌉₊ = ⌊x⌋₊ + 1)
    exact ⟨by linarith [Nat.le_ceil x], by linarith [Nat.floor_le hx]⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- Exact convex cache-ratio decomposition: for $P \ge 1$ and $\gamma \ge 0$, memory sharing with
weight $\eta = \mathrm{memoryShareWeight}\;P\;\gamma$ between $s_1 / P$ and $s_2 / P$ achieves
exact normalized cache size $\gamma$. -/
theorem memoryShare_convex_combination {P : ℕ} {γ : ℝ} (hP : 1 ≤ P) (hγ₀ : 0 ≤ γ) :
    memoryShareWeight P γ * ((memoryShareLower P γ : ℝ) / (P : ℝ)) +
        (1 - memoryShareWeight P γ) * ((memoryShareUpper P γ : ℝ) / (P : ℝ)) =
      γ := by
  have hP_ne : (P : ℝ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
  rw [memoryShareWeight_def, memoryShareLower_def, memoryShareUpper_def]
  set x : ℝ := (P : ℝ) * γ
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg P) hγ₀
  split_ifs with hlt
  · have hle1 := Nat.ceil_le_floor_add_one x
    have heq : (⌈x⌉₊ : ℝ) = (⌊x⌋₊ : ℝ) + 1 := by exact_mod_cast (by omega : ⌈x⌉₊ = ⌊x⌋₊ + 1)
    rw [heq]; dsimp [x]; field_simp [hP_ne]; ring
  · have hfc := Nat.floor_le_ceil x
    have hcast : (⌊x⌋₊ : ℝ) = (⌈x⌉₊ : ℝ) := by exact_mod_cast (by omega : ⌊x⌋₊ = ⌈x⌉₊)
    have hx_eq : (⌊x⌋₊ : ℝ) = x := by linarith [Nat.floor_le hx, Nat.le_ceil x]
    rw [hx_eq]; dsimp [x]; field_simp [hP_ne]; ring

/-- Relative DoF loss $(\bar{K} - K) / \bar{K} = 1 - K / \bar{K}$ incurred by serving $\bar{K} - K$
phantom users alongside $K$ real users in the padded network. -/
noncomputable def relativePaddingDoFLoss (K Δ : ℕ) : ℝ :=
  ((paddedUsers K Δ : ℝ) - (K : ℝ)) / (paddedUsers K Δ : ℝ)

lemma relativePaddingDoFLoss_def (K Δ : ℕ) :
    relativePaddingDoFLoss K Δ = ((paddedUsers K Δ : ℝ) - (K : ℝ)) / (paddedUsers K Δ : ℝ) := by
  rfl

/-- Exact identity $1 - (\bar{K} - K) / \bar{K} = K / \bar{K}$ relating `relativePaddingDoFLoss`
to the real-user fraction of the padded network for $K \ge 1$ and $\Delta \ge 1$. -/
theorem one_sub_relativePaddingDoFLoss {K Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) :
    1 - relativePaddingDoFLoss K Δ = (K : ℝ) / (paddedUsers K Δ : ℝ) := by
  have hpad_ne : (paddedUsers K Δ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hK (le_paddedUsers hΔ))).ne'
  rw [relativePaddingDoFLoss_def]; field_simp; ring

/-- Nonnegativity and $O(1 / K)$ upper bound $0 \le (\bar{K} - K) / \bar{K} < \Delta / K$ for the
relative padding DoF loss whenever $K \ge 1$ and $\Delta \ge 1$. -/
theorem relativePaddingDoFLoss_bounds {K Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) :
    0 ≤ relativePaddingDoFLoss K Δ ∧ relativePaddingDoFLoss K Δ < (Δ : ℝ) / (K : ℝ) := by
  have hK_le : K ≤ paddedUsers K Δ := le_paddedUsers hΔ
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hpad_pos : (0 : ℝ) < paddedUsers K Δ := by exact_mod_cast le_trans hK hK_le
  have hK_le_r : (K : ℝ) ≤ paddedUsers K Δ := by exact_mod_cast hK_le
  have hdiff_lt : (paddedUsers K Δ : ℝ) - (K : ℝ) < Δ := by
    have hlt : (paddedUsers K Δ : ℝ) < (K : ℝ) + (Δ : ℝ) := by
      exact_mod_cast paddedUsers_lt_add (K := K) hΔ
    linarith
  rw [relativePaddingDoFLoss_def]
  refine ⟨div_nonneg (sub_nonneg.mpr hK_le_r) hpad_pos.le, ?_⟩
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left (sub_nonneg.mpr hK_le_r) hK_pos hK_le_r)
    (div_lt_div_of_pos_right hdiff_lt hK_pos)

/-- Vanishing relative padding DoF loss: $(\bar{K} - K) / \bar{K} \to 0$ as $K \to \infty$ for
every fixed virtual group size $\Delta \ge 1$. -/
theorem tendsto_relativePaddingDoFLoss {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    Tendsto (fun K : ℕ ↦ relativePaddingDoFLoss K Δ) atTop (nhds 0) := by
  have hupper : Tendsto (fun K : ℕ ↦ (Δ : ℝ) / (K : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with K hK
    exact (relativePaddingDoFLoss_bounds hK hΔ).1
  · filter_upwards [eventually_ge_atTop 1] with K hK
    exact (relativePaddingDoFLoss_bounds hK hΔ).2.le

end Papers.arxiv_2606_01353
