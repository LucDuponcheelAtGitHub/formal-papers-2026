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

public import Papers.arxiv_2604_25535.AmpRecurrence

import PaperLib.Probability.RandomMatrix.InhomogeneousGaussianNorm
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2604_25535.PathCavityBounds
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# High-Temperature AMP Convergence to Gibbs Magnetization (Theorem 5)

Spectral-norm concentration under Assumption 3 and $K_n \ge \log n$, the counterexample refuting
the mean-subtraction step claimed in `arxiv.tex` (lines 2013--2023) during the proof of Lemma 17,
and the complete proof of **Theorem 5** (`theorem_amp`):
$$\lim_{k \to \infty} \limsup_{n \to \infty}
  \mathbb{E}\bigl[\|m^{(n)} - \mathrm{Tanh}(x^{(n), k})\|_n^2\bigr] = 0.$$

## Main declarations

- `Papers.arxiv_2604_25535.tendsto_spectralNorm_tail_of_assCard`: Bandeira--van Handel spectral
  norm tail decay $\mathbb{P}(\|W^{(n)}\| > C_W) \to 0$ under Assumption 3 and $K_n \ge \log n$.
- `Papers.arxiv_2604_25535.uniformSKProfile`,
  `Papers.arxiv_2604_25535.lemma17_meanSubtraction_counterexample`: counterexample refuting the
  mean-subtraction step in `arxiv.tex` (lines 2013--2023) at $l = 0$ ($z^1$) on the uniform
  SK variance profile.
- `Papers.arxiv_2604_25535.theorem_amp`: **Theorem 5**.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`, Section 1 (`arxiv.tex`,
  lines 453--481) and Section 2.3 (`arxiv.tex`, lines 2012--2072).

## Formalization notes

- In `arxiv.tex` (lines 2013--2023), the proof of Lemma 17 attempts to bound
  $\|p_c(z^{l+1}) - \mathrm{Tanh}(z^{l+1})\|_n \mathbf{1}_{\mathcal{E}}$ by subtracting
  $\mathbb{E} p_c(\widecheck{X}^{l+1})$ and claiming
  $\limsup_n \mathbb{E}\|p_c(z^{l+1}) - \mathbb{E} p_c(\widecheck{X}^{l+1})\|_n^2
  \mathbf{1}_{\mathcal{E}} \le \delta(c)$ with $\delta(c) \to 0$ as $c \to 0^+$.
  `lemma17_meanSubtraction_counterexample` refutes this intermediate bound for all $C_W$ above the
  spectral-norm threshold (so $\mathbb{P}(\mathcal{E}) \to 1$) on the uniform SK profile at
  $t = 1/2$, $h = 1$, $l = 0$. The actual proof of Lemma 17 in `AmpRecurrence.lean` bypasses
  that step cleanly via `lemma_tx_cx_of_approx_cavity`.
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-! ### Spectral-norm upper tail decay under Assumption 3 and $K_n \ge \log n$ -/

open scoped Matrix.Norms.L2Operator in
private lemma spectralNorm_measurable {n : ℕ} :
    Measurable (spectralNorm : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  have heq : (spectralNorm : Matrix (Fin n) (Fin n) ℝ → ℝ) = fun M ↦ ‖M‖ :=
    funext spectralNorm_def
  rw [heq]
  exact continuous_norm.measurable

private lemma tail_measureReal_canonicalSKMatrix_le
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : 0 < t)
    (hK_log : ∀ n : ℕ, 0 < n → Real.log (n : ℝ) ≤ K n) {n : ℕ} (hn : 0 < n) :
    let C_W := 3 * Real.sqrt (t * Cs * Ccard) +
      (9 / Real.sqrt (Real.log (3 / 2))) * Real.sqrt (t * Cs) + 1
    (stdUpperGaussianMeasure n).real {g | C_W ≤ spectralNorm (canonicalSKMatrix t (S n) g)} ≤
      Real.exp (-K n / (4 * t * Cs)) := by
  intro C_W
  have hK := hC.satisfiesAssK
  have hVP := hK.isVarianceProfile hn
  have hK_pos : 0 < K n := hK.isSparsityScale.pos hn
  have hCs_pos : 0 < Cs := hC.cs_pos
  have hCc_pos : 0 < Ccard := hC.ccard_pos
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ Real.sqrt (t * S n i j)
  have hB_symm : B.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, B, Matrix.of_apply, hVP.isSymm.apply j i]
  have hB_diag : ∀ i : Fin n, B i i = 0 := fun i ↦ by
    simp [B, hVP.diag_zero i]
  have hB_row : inhomogeneousRowStd B ≤ Real.sqrt (t * Cs * Ccard) := by
    refine inhomogeneousRowStd_le_sqrt fun i ↦ ?_
    have hrow_sum : ∑ j : Fin n, (B i j) ^ 2 = t * ∑ j : Fin n, S n i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [B, Matrix.of_apply]
      rw [Real.sq_sqrt (mul_nonneg ht.le (hVP.nonneg i j))]
    have hsum_le : ∑ j : Fin n, S n i j ≤ Cs * Ccard :=
      (sum_row_le_rowSumNorm_of_nonneg hVP.nonneg i).trans
        ((hK.rowSumNorm_le_cRow hn).trans hC.cRow_le)
    rw [hrow_sum]
    nlinarith [mul_le_mul_of_nonneg_left hsum_le ht.le]
  have hB_max : inhomogeneousMaxEntry B ≤ Real.sqrt (t * Cs / K n) := by
    refine inhomogeneousMaxEntry_le (Real.sqrt_nonneg _) fun i j ↦ ?_
    dsimp only [B, Matrix.of_apply]
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC.entry_le hn i j) ht.le
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hn)
  have hB_max_log :
      inhomogeneousMaxEntry B * Real.sqrt (Real.log (Fintype.card (Fin n) : ℝ)) ≤
        Real.sqrt (t * Cs) := by
    rw [Fintype.card_fin]
    have hmul : inhomogeneousMaxEntry B * Real.sqrt (Real.log (n : ℝ)) ≤
        Real.sqrt (t * Cs / K n) * Real.sqrt (Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hB_max (Real.sqrt_nonneg _)
    refine hmul.trans ?_
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hdiv : t * Cs / K n * Real.log (n : ℝ) = (t * Cs) * (Real.log (n : ℝ) / K n) := by ring
    rw [hdiv]
    have hfrac : Real.log (n : ℝ) / K n ≤ 1 := (div_le_one hK_pos).mpr (hK_log n hn)
    exact mul_le_of_le_one_right (by positivity) hfrac
  by_cases hzero : inhomogeneousMaxEntry B = 0
  · have hB_eq0 : B = 0 := inhomogeneousMaxEntry_eq_zero_iff.mp hzero
    have hW_eq0 : ∀ g, canonicalSKMatrix t (S n) g = 0 := fun g ↦ by
      ext i j
      have hij : Real.sqrt (t * S n i j) = 0 := by
        have := congrFun (congrFun hB_eq0 i) j
        simpa [B] using this
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [canonicalSKMatrix_apply_of_lt t (S n) g hlt, hij]
      · simp
      · have hji : Real.sqrt (t * S n j i) = 0 := by
          have := congrFun (congrFun hB_eq0 j) i
          simpa [B] using this
        simp [canonicalSKMatrix_apply_of_gt t (S n) g hgt, hji]
    have hCW_pos : 0 < C_W := by
      have : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
      dsimp only [C_W]
      positivity
    have hempty : {g | C_W ≤ spectralNorm (canonicalSKMatrix t (S n) g)} = ∅ := by
      ext g
      have h0 : spectralNorm (canonicalSKMatrix t (S n) g) = 0 := by
        rw [hW_eq0 g, spectralNorm_def]
        open scoped Matrix.Norms.L2Operator in exact norm_zero
      simp [h0, not_le.mpr hCW_pos]
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · have hmax_pos : 0 < inhomogeneousMaxEntry B :=
      lt_of_le_of_ne (inhomogeneousMaxEntry_nonneg B) (Ne.symm hzero)
    have hcan := isSKMatrix_canonicalSKMatrix ht.le hVP
    have hlaw : ∀ p : UpperTriIdx n,
        HasLaw (fun g ↦ canonicalSKMatrix t (S n) g p.1.1 p.1.2)
          (gaussianReal 0 ⟨(B p.1.1 p.1.2) ^ 2, sq_nonneg _⟩) (stdUpperGaussianMeasure n) :=
      fun p ↦ by
        have hv : (⟨(B p.1.1 p.1.2) ^ 2, sq_nonneg _⟩ : ℝ≥0) = (t * S n p.1.1 p.1.2).toNNReal := by
          apply NNReal.eq
          have hnn : 0 ≤ t * S n p.1.1 p.1.2 := mul_nonneg ht.le (hVP.nonneg _ _)
          dsimp only [B, Matrix.of_apply]
          change Real.sqrt (t * S n p.1.1 p.1.2) ^ 2 = ((t * S n p.1.1 p.1.2).toNNReal : ℝ)
          rw [Real.sq_sqrt hnn, Real.coe_toNNReal _ hnn]
        rw [hv]
        exact hcan.hasLaw_entry p.1.1 p.1.2
    have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
    have hT_le : (1 + (1 / 2 : ℝ)) * (2 * inhomogeneousRowStd B +
        (6 / Real.sqrt (Real.log (1 + 1 / 2))) * inhomogeneousMaxEntry B *
          Real.sqrt (Real.log (Fintype.card (Fin n) : ℝ))) ≤ C_W - 1 := by
      have heq : (1 + (1 / 2 : ℝ)) * (2 * inhomogeneousRowStd B +
            (6 / Real.sqrt (Real.log (1 + 1 / 2))) * inhomogeneousMaxEntry B *
              Real.sqrt (Real.log (Fintype.card (Fin n) : ℝ))) =
          3 * inhomogeneousRowStd B +
            (9 / Real.sqrt (Real.log (3 / 2))) *
              (inhomogeneousMaxEntry B * Real.sqrt (Real.log (Fintype.card (Fin n) : ℝ))) := by
        rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]; ring
      rw [heq]
      dsimp only [C_W]
      have h1 : 3 * inhomogeneousRowStd B ≤ 3 * Real.sqrt (t * Cs * Ccard) :=
        mul_le_mul_of_nonneg_left hB_row zero_le_three
      have h2 : (9 / Real.sqrt (Real.log (3 / 2))) *
            (inhomogeneousMaxEntry B * Real.sqrt (Real.log (Fintype.card (Fin n) : ℝ))) ≤
          (9 / Real.sqrt (Real.log (3 / 2))) * Real.sqrt (t * Cs) :=
        mul_le_mul_of_nonneg_left hB_max_log (by positivity)
      linarith
    have htail := open scoped Matrix.Norms.L2Operator in
      bandeira_vanHandel_opNorm_tail_of_strictUpper hB_symm hB_diag
        (isSymm_canonicalSKMatrix t (S n)) (canonicalSKMatrix_apply_self t (S n))
        hcan.iIndepFun hlaw (ε := 1 / 2) (by norm_num) le_rfl (T := C_W - 1) hT_le
        (s := 1) zero_le_one
    have hset : {g : UpperTriIdx n → ℝ | C_W ≤ spectralNorm (canonicalSKMatrix t (S n) g)} =
        {g : UpperTriIdx n → ℝ | (C_W - 1) + 1 ≤
          (open scoped Matrix.Norms.L2Operator in ‖canonicalSKMatrix t (S n) g‖)} := by
      ext g
      simp only [Set.mem_ofPred_eq, spectralNorm_def, sub_add_cancel]
    rw [hset]
    refine htail.trans (Real.exp_le_exp.mpr ?_)
    have hsq_le : inhomogeneousMaxEntry B ^ 2 ≤ t * Cs / K n := by
      calc inhomogeneousMaxEntry B ^ 2
          ≤ Real.sqrt (t * Cs / K n) ^ 2 :=
            pow_le_pow_left₀ (inhomogeneousMaxEntry_nonneg B) hB_max 2
        _ = t * Cs / K n := Real.sq_sqrt (by positivity)
    have hden_pos : 0 < 4 * inhomogeneousMaxEntry B ^ 2 := by positivity
    have hden_le : 4 * inhomogeneousMaxEntry B ^ 2 ≤ 4 * (t * Cs) / K n := by
      calc 4 * inhomogeneousMaxEntry B ^ 2
          ≤ 4 * (t * Cs / K n) := mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = 4 * (t * Cs) / K n := by ring
    have hinv_le : K n / (4 * t * Cs) ≤ (1 : ℝ) ^ 2 / (4 * inhomogeneousMaxEntry B ^ 2) := by
      rw [one_pow, div_le_div_iff₀ (by positivity) hden_pos, one_mul]
      calc K n * (4 * inhomogeneousMaxEntry B ^ 2)
          ≤ K n * (4 * (t * Cs) / K n) := mul_le_mul_of_nonneg_left hden_le hK_pos.le
        _ = 4 * t * Cs := by field_simp [hK_pos.ne']
    calc (-1 ^ 2 : ℝ) / (4 * inhomogeneousMaxEntry B ^ 2)
        = -((1 : ℝ) ^ 2 / (4 * inhomogeneousMaxEntry B ^ 2)) := by ring
      _ ≤ -(K n / (4 * t * Cs)) := neg_le_neg hinv_le
      _ = -K n / (4 * t * Cs) := by ring

/-- Under Assumption 3 (`SatisfiesAssCard`) and $K_n \ge \log n$, there exists $C_W > 0$ such
that $\mathbb{P}(\|W^{(n)}\| > C_W) \to 0$ as $n \to \infty$ (via Bandeira--van Handel Theorem 1.1
and Gaussian spectral-norm concentration). -/
theorem tendsto_spectralNorm_tail_of_assCard
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : 0 < t)
    (hK_log : ∀ n : ℕ, 0 < n → Real.log (n : ℝ) ≤ K n)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) :
    ∃ C_W > 0, Tendsto (fun n : ℕ ↦ (P n).real {ω | C_W < spectralNorm (W n ω)}) atTop (𝓝 0) := by
  let C_W : ℝ := 3 * Real.sqrt (t * Cs * Ccard) +
    (9 / Real.sqrt (Real.log (3 / 2))) * Real.sqrt (t * Cs) + 1
  have hlog32 : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hCs_pos : 0 < Cs := hC.cs_pos
  have hCc_pos : 0 < Ccard := hC.ccard_pos
  have hCW_pos : 0 < C_W := by dsimp only [C_W]; positivity
  refine ⟨C_W, hCW_pos, ?_⟩
  have hW' := (isSKMatrixSeq_def t S P W).mp hW
  have hev : ∀ᶠ n in atTop,
      (P n).real {ω | C_W < spectralNorm (W n ω)} ≤ Real.exp (-K n / (4 * t * Cs)) := by
    refine (eventually_gt_atTop 0).mono fun n hn ↦ ?_
    have hWn := hW' n hn
    have : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
    have hVP := hC.isVarianceProfile hn
    have hcan_law := hWn.hasLaw_canonical ht.le hVP
    have hG_law : HasLaw (canonicalSKMatrix t (S n))
        ((stdUpperGaussianMeasure n).map (canonicalSKMatrix t (S n)))
        (stdUpperGaussianMeasure n) :=
      hasLaw_map (measurable_canonicalSKMatrix t (S n)).aemeasurable
    have hm : MeasurableSet {M : Matrix (Fin n) (Fin n) ℝ | C_W ≤ spectralNorm M} :=
      measurableSet_Ici.preimage spectralNorm_measurable
    have hmono : (P n).real {ω | C_W < spectralNorm (W n ω)} ≤
        (P n).real {ω | C_W ≤ spectralNorm (W n ω)} :=
      measureReal_mono fun ω (hlt : C_W < spectralNorm (W n ω)) ↦
        show C_W ≤ spectralNorm (W n ω) from hlt.le
    have heq_prob : (P n).real {ω | C_W ≤ spectralNorm (W n ω)} =
        (stdUpperGaussianMeasure n).real
          {g | C_W ≤ spectralNorm (canonicalSKMatrix t (S n) g)} := by
      rw [hcan_law.measureReal_eq (p := fun M : Matrix (Fin n) (Fin n) ℝ ↦ C_W ≤ spectralNorm M) hm,
        ← hG_law.measureReal_eq (p := fun M : Matrix (Fin n) (Fin n) ℝ ↦ C_W ≤ spectralNorm M) hm]
    rw [heq_prob] at hmono
    exact hmono.trans (tail_measureReal_canonicalSKMatrix_le hC ht hK_log hn)
  have hexp_tendsto : Tendsto (fun n : ℕ ↦ Real.exp (-K n / (4 * t * Cs))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ K n / (4 * t * Cs)) atTop atTop :=
      hC.isSparsityScale.tendsto_atTop.atTop_div_const (by positivity)
    have hneg : Tendsto (fun n : ℕ ↦ -K n / (4 * t * Cs)) atTop atBot := by
      rw [show (fun n : ℕ ↦ -K n / (4 * t * Cs)) = fun n ↦ -(K n / (4 * t * Cs)) by ext n; ring]
      exact tendsto_neg_atTop_atBot.comp hdiv
    exact Real.tendsto_exp_atBot.comp hneg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tendsto
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hev

/-! ### Formalization note counterexample: mean subtraction in `arxiv.tex` (lines 2013--2023) -/

/-- Uniform off-diagonal SK variance profile
$S^{(n)}_{ij} = \frac{1}{2(n - 1)} \mathbf{1}_{i \ne j}$ used to refute the mean-subtraction
step claimed in the proof of Lemma 17. -/
noncomputable def uniformSKProfile (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else (1 / 2 : ℝ) / ((n : ℝ) - 1)

private lemma uniformSKProfile_isAssCard :
    SatisfiesAssCard uniformSKProfile (fun n : ℕ ↦ (n : ℝ)) 1 1 := by
  refine satisfiesAssCard_iff.mpr ⟨?_, ?_, one_pos, one_pos, ?_, ?_⟩
  · refine isVarianceProfileSeq_iff.mpr fun n _ ↦ isVarianceProfile_iff.mpr ⟨?_, ?_, ?_⟩
    · ext i j
      simp only [Matrix.transpose_apply, uniformSKProfile, Matrix.of_apply, eq_comm]
    · intro i j
      rcases Nat.lt_or_ge n 2 with hn2 | hn2
      · have : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
        have hij : i = j := Subsingleton.elim i j
        simp [uniformSKProfile, hij]
      · dsimp only [uniformSKProfile, Matrix.of_apply]
        split_ifs
        · exact le_rfl
        · have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
            linarith
          positivity
    · intro i
      simp [uniformSKProfile]
  · refine isSparsityScale_iff.mpr ⟨fun n hn ↦ ⟨Nat.cast_pos.mpr hn, le_rfl⟩, ?_⟩
    exact tendsto_natCast_atTop_atTop
  · intro n hn i j
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · have : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
      have hij : i = j := Subsingleton.elim i j
      simp only [uniformSKProfile, Matrix.of_apply, hij, ↓reduceIte]
      positivity
    · dsimp only [uniformSKProfile, Matrix.of_apply]
      split_ifs
      · positivity
      · have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          linarith
        have hle : (n : ℝ) ≤ 2 * ((n : ℝ) - 1) := by
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          linarith
        rw [one_mul, div_le_iff₀ hn1, ← div_eq_inv_mul, le_div_iff₀ (Nat.cast_pos.mpr hn)]
        linarith
  · intro n _ i
    rw [one_mul]
    exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _).trans_eq
      (Finset.card_fin n)

private lemma uniformSKProfile_cRow_le : cRow uniformSKProfile ≤ 1 / 2 := by
  rw [cRow_def]
  refine ciSup_le fun ⟨n, hn⟩ ↦ ?_
  rw [rowSumNorm_le_iff _ (by norm_num)]
  intro i
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have hn1 : n = 1 := by omega
    subst hn1
    have hi0 : i = (0 : Fin 1) := Subsingleton.elim i 0
    subst hi0
    simp [uniformSKProfile]
  · have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hsum : ∑ j : Fin n, |uniformSKProfile n i j| =
        ∑ j : Fin n, (if i = j then (0 : ℝ) else (1 / 2 : ℝ) / ((n : ℝ) - 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [uniformSKProfile, Matrix.of_apply]
      split_ifs
      · simp
      · exact abs_of_nonneg (div_nonneg (by norm_num) hn1.le)
    rw [hsum]
    have hrew : ∑ j : Fin n, (if i = j then (0 : ℝ) else (1 / 2 : ℝ) / ((n : ℝ) - 1)) =
        (∑ _j : Fin n, (1 / 2 : ℝ) / ((n : ℝ) - 1)) -
          ∑ j : Fin n, (if i = j then (1 / 2 : ℝ) / ((n : ℝ) - 1) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hrew, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hcalc : (n : ℝ) * ((1 / 2 : ℝ) / ((n : ℝ) - 1)) - (1 / 2 : ℝ) / ((n : ℝ) - 1) =
        1 / 2 := by
      field_simp [hn1.ne']
    exact hcalc.le

private lemma gaussianReal_zero_one_real_Icc_pos {a b : ℝ} (hab : a < b) :
    0 < (gaussianReal 0 1).real (Set.Icc a b) := by
  let M : ℝ := max |a| |b|
  have hpdf_pos : 0 < gaussianPDFReal 0 1 M := gaussianPDFReal_pos 0 1 M one_ne_zero
  have hcont : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    fun_prop
  have hmin : ∀ x ∈ Set.Icc a b, gaussianPDFReal 0 1 M ≤ gaussianPDFReal 0 1 x := fun x hx ↦ by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hxm : |x| ≤ M := abs_le.mpr ⟨by
      have h1 : -M ≤ -|a| := neg_le_neg (le_max_left _ _)
      have h2 : -|a| ≤ a := neg_abs_le a
      linarith [hx.1], by
      have h1 : b ≤ |b| := le_abs_self b
      have h2 : |b| ≤ M := le_max_right _ _
      linarith [hx.2]⟩
    have hsq : x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) hxm 2
    linarith
  have hconst : ∫ _x in Set.Icc a b, gaussianPDFReal 0 1 M = (b - a) * gaussianPDFReal 0 1 M := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le hab.le, smul_eq_mul]
  have hint_pos : 0 < ∫ x in Set.Icc a b, gaussianPDFReal 0 1 x := by
    calc (0 : ℝ) < (b - a) * gaussianPDFReal 0 1 M := mul_pos (sub_pos.mpr hab) hpdf_pos
      _ = ∫ _x in Set.Icc a b, gaussianPDFReal 0 1 M := hconst.symm
      _ ≤ ∫ x in Set.Icc a b, gaussianPDFReal 0 1 x :=
          setIntegral_mono_on (integrableOn_const (by simp))
            hcont.integrableOn_Icc measurableSet_Icc hmin
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal hint_pos.le]
  exact hint_pos

private lemma integral_skTanh_variance_pos (h α : ℝ) (hα : 0 < α) :
    0 < ∫ ξ, (skTanh h (α * ξ) - ∫ ζ, skTanh h (α * ζ) ∂gaussianReal 0 1) ^ 2
      ∂gaussianReal 0 1 := by
  have hstrict : StrictMono (skTanh h) :=
    strictMono_of_deriv_pos fun x ↦ by
      rw [deriv_skTanh]
      exact skTanhDeriv_pos h x
  let μ : ℝ := ∫ ζ, skTanh h (α * ζ) ∂gaussianReal 0 1
  let m : ℝ := (skTanh h (-α) + skTanh h α) / 2
  let d : ℝ := (skTanh h α - skTanh h (-α)) / 2
  have hd_pos : 0 < d := by
    have hlt : skTanh h (-α) < skTanh h α := hstrict (by linarith)
    dsimp only [d]; linarith
  have hint_sq : Integrable (fun ξ : ℝ ↦ (skTanh h (α * ξ) - μ) ^ 2) (gaussianReal 0 1) := by
    refine Integrable.of_bound
      ((((continuous_skTanh h).comp (continuous_const.mul continuous_id)).sub
        continuous_const).pow 2).measurable.aestronglyMeasurable
      ((1 + |μ|) ^ 2) (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    exact (abs_sub _ _).trans (by linarith [abs_skTanh_le_one h (α * ξ)])
  rcases le_or_gt μ m with hle | hgt
  · have hlower : d ^ 2 * (gaussianReal 0 1).real (Set.Icc 1 2) ≤
        ∫ ξ, (skTanh h (α * ξ) - μ) ^ 2 ∂gaussianReal 0 1 := by
      have hset : d ^ 2 * (gaussianReal 0 1).real (Set.Icc (1 : ℝ) 2) =
          ∫ _ξ in Set.Icc (1 : ℝ) 2, d ^ 2 ∂gaussianReal 0 1 := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      have hmono : ∫ _ξ in Set.Icc (1 : ℝ) 2, d ^ 2 ∂gaussianReal 0 1 ≤
          ∫ ξ in Set.Icc (1 : ℝ) 2, (skTanh h (α * ξ) - μ) ^ 2 ∂gaussianReal 0 1 := by
        refine setIntegral_mono_on (integrableOn_const (by simp)) hint_sq.integrableOn
          measurableSet_Icc fun ξ hξ ↦ ?_
        have h1 : α ≤ α * ξ := by nlinarith [hξ.1]
        have h2 : skTanh h α ≤ skTanh h (α * ξ) := hstrict.monotone h1
        have h3 : d ≤ skTanh h (α * ξ) - μ := by
          dsimp only [d, m] at hle ⊢; linarith
        exact pow_le_pow_left₀ hd_pos.le h3 2
      have hle_full : ∫ ξ in Set.Icc (1 : ℝ) 2, (skTanh h (α * ξ) - μ) ^ 2 ∂gaussianReal 0 1 ≤
          ∫ ξ, (skTanh h (α * ξ) - μ) ^ 2 ∂gaussianReal 0 1 :=
        setIntegral_le_integral hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
      exact hset.le.trans (hmono.trans hle_full)
    have hprob := gaussianReal_zero_one_real_Icc_pos (a := 1) (b := 2) one_lt_two
    exact (mul_pos (sq_pos_of_pos hd_pos) hprob).trans_le hlower
  · have hlower : d ^ 2 * (gaussianReal 0 1).real (Set.Icc (-2) (-1)) ≤
        ∫ ξ, (skTanh h (α * ξ) - μ) ^ 2 ∂gaussianReal 0 1 := by
      have hset : d ^ 2 * (gaussianReal 0 1).real (Set.Icc (-2 : ℝ) (-1)) =
          ∫ _ξ in Set.Icc (-2 : ℝ) (-1), d ^ 2 ∂gaussianReal 0 1 := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      have hmono : ∫ _ξ in Set.Icc (-2 : ℝ) (-1), d ^ 2 ∂gaussianReal 0 1 ≤
          ∫ ξ in Set.Icc (-2 : ℝ) (-1), (skTanh h (α * ξ) - μ) ^ 2 ∂gaussianReal 0 1 := by
        refine setIntegral_mono_on (integrableOn_const (by simp)) hint_sq.integrableOn
          measurableSet_Icc fun ξ hξ ↦ ?_
        have h1 : α * ξ ≤ -α := by nlinarith [hξ.2]
        have h2 : skTanh h (α * ξ) ≤ skTanh h (-α) := hstrict.monotone h1
        have h3 : d ≤ μ - skTanh h (α * ξ) := by
          dsimp only [d, m] at hgt ⊢; linarith
        simpa only [sub_sq_comm] using pow_le_pow_left₀ hd_pos.le h3 2
      have hle_full : ∫ ξ in Set.Icc (-2 : ℝ) (-1), (skTanh h (α * ξ) - μ) ^ 2 ∂gaussianReal 0 1 ≤
          ∫ ξ, (skTanh h (α * ξ) - μ) ^ 2 ∂gaussianReal 0 1 :=
        setIntegral_le_integral hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
      exact hset.le.trans (hmono.trans hle_full)
    have hprob := gaussianReal_zero_one_real_Icc_pos (a := -2) (b := -1) (by norm_num)
    exact (mul_pos (sq_pos_of_pos hd_pos) hprob).trans_le hlower

private lemma variance_skTanh_le_of_l2 {h α c : ℝ} {p : Polynomial ℝ}
    (hp : ∫ ξ, (p.eval (α * ξ) - skTanh h (α * ξ)) ^ 2 ∂gaussianReal 0 1 ≤ c) :
    let μZ : ℝ := ∫ ξ, skTanh h (α * ξ) ∂gaussianReal 0 1
    let μp : ℝ := ∫ ξ, p.eval (α * ξ) ∂gaussianReal 0 1
    ∫ ξ, (skTanh h (α * ξ) - μZ) ^ 2 ∂gaussianReal 0 1 ≤
      2 * c + 2 * ∫ ξ, (p.eval (α * ξ) - μp) ^ 2 ∂gaussianReal 0 1 := by
  intro μZ μp
  let fZ : ℝ → ℝ := fun ξ ↦ skTanh h (α * ξ)
  let fp : ℝ → ℝ := fun ξ ↦ p.eval (α * ξ)
  have hfZ_int : Integrable fZ (gaussianReal 0 1) :=
    Integrable.of_bound ((continuous_skTanh h).comp
      (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable 1
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs]; exact abs_skTanh_le_one h _)
  have hfZ2_int : Integrable (fun ξ ↦ (fZ ξ - μZ) ^ 2) (gaussianReal 0 1) := by
    simpa [fZ, zero_add] using
      (((isPseudoLipschitz_skTanh h).sub
        (isPseudoLipschitz_const μZ)).sq).integrable_comp_affine_gaussianReal 0 α 0 1
  have hfp2_int : Integrable (fun ξ ↦ (fp ξ - μp) ^ 2) (gaussianReal 0 1) := by
    simpa [fp, zero_add] using
      (((Polynomial.isPseudoLipschitz p).sub
        (isPseudoLipschitz_const μp)).sq).integrable_comp_affine_gaussianReal 0 α 0 1
  have hfZp_int : Integrable (fun ξ ↦ (fp ξ - fZ ξ) ^ 2) (gaussianReal 0 1) := by
    simpa [fp, fZ, zero_add] using
      (((Polynomial.isPseudoLipschitz p).sub
        (isPseudoLipschitz_skTanh h)).sq).integrable_comp_affine_gaussianReal 0 α 0 1
  have hZ_mp_int : Integrable (fun ξ ↦ (fZ ξ - μp) ^ 2) (gaussianReal 0 1) := by
    simpa [fZ, zero_add] using
      (((isPseudoLipschitz_skTanh h).sub
        (isPseudoLipschitz_const μp)).sq).integrable_comp_affine_gaussianReal 0 α 0 1
  have hbias : ∫ ξ, (fZ ξ - μZ) ^ 2 ∂gaussianReal 0 1 ≤
      ∫ ξ, (fZ ξ - μp) ^ 2 ∂gaussianReal 0 1 := by
    have heq : (fun ξ ↦ (fZ ξ - μp) ^ 2) =
        fun ξ ↦ (fZ ξ - μZ) ^ 2 + (2 * (μZ - μp) * (fZ ξ - μZ) + (μZ - μp) ^ 2) := by
      ext ξ; ring
    have hfZ_sub : Integrable (fun ξ ↦ fZ ξ - μZ) (gaussianReal 0 1) :=
      hfZ_int.sub (integrable_const μZ)
    have hmul_sub : Integrable (fun ξ ↦ 2 * (μZ - μp) * (fZ ξ - μZ)) (gaussianReal 0 1) :=
      hfZ_sub.const_mul (2 * (μZ - μp))
    have hcross_int : Integrable (fun ξ ↦ 2 * (μZ - μp) * (fZ ξ - μZ) + (μZ - μp) ^ 2)
        (gaussianReal 0 1) :=
      hmul_sub.add (integrable_const _)
    have hcross_val : ∫ ξ, (2 * (μZ - μp) * (fZ ξ - μZ) + (μZ - μp) ^ 2) ∂gaussianReal 0 1 =
        (μZ - μp) ^ 2 := by
      rw [integral_add hmul_sub (integrable_const _),
        integral_const_mul, integral_sub hfZ_int (integrable_const μZ)]
      simp only [integral_const, probReal_univ, one_smul]
      change 2 * (μZ - μp) * (μZ - μZ) + (μZ - μp) ^ 2 = (μZ - μp) ^ 2
      ring
    rw [heq, integral_add hfZ2_int hcross_int, hcross_val]
    linarith [sq_nonneg (μZ - μp)]
  have hsplit : ∫ ξ, (fZ ξ - μp) ^ 2 ∂gaussianReal 0 1 ≤
      2 * c + 2 * ∫ ξ, (fp ξ - μp) ^ 2 ∂gaussianReal 0 1 := by
    have hdom : Integrable (fun ξ ↦ 2 * (fp ξ - fZ ξ) ^ 2 + 2 * (fp ξ - μp) ^ 2)
        (gaussianReal 0 1) :=
      (hfZp_int.const_mul 2).add (hfp2_int.const_mul 2)
    have hpt : ∀ ξ, (fZ ξ - μp) ^ 2 ≤ 2 * (fp ξ - fZ ξ) ^ 2 + 2 * (fp ξ - μp) ^ 2 := fun ξ ↦ by
      nlinarith [sq_nonneg ((fp ξ - fZ ξ) + (fp ξ - μp))]
    refine (integral_mono hZ_mp_int hdom hpt).trans ?_
    rw [integral_add (hfZp_int.const_mul 2) (hfp2_int.const_mul 2),
      integral_const_mul, integral_const_mul]
    linarith
  exact hbias.trans hsplit

private lemma normN_fourth_le_sum_fourth {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    (normN v ^ 2) ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, v i ^ 4 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [normN_sq hn, div_eq_inv_mul, mul_pow]
  have hcs : (∑ i : Fin n, v i ^ 2) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (v i ^ 2) ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i ↦ v i ^ 2))
  have hpow4 : ∑ i : Fin n, (v i ^ 2) ^ 2 = ∑ i : Fin n, v i ^ 4 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hpow4] at hcs
  calc ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, v i ^ 2) ^ 2
      ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ i : Fin n, v i ^ 4) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, v i ^ 4 := by
        field_simp [hn_pos.ne']

/-- **Formalization Note Counterexample** (`arxiv.tex`, lines 2013--2023): in the proof of Lemma 17,
subtracting the Gaussian expectation $\mathbb{E}[p_c(\widecheck{X}^{l+1})]$ from $p_c(z^{l+1})$
fails even at $l = 0$ ($z^1$). On the uniform SK variance profile $S^{(n)}_{ij} = \frac{1}{2(n-1)}$
($i \ne j$), $t = 1/2$, $h = 1$, $K_n = n \ge \log n$, all standing assumptions and spectral-norm
tail decay $\mathbb{P}(\|W^{(n)}\| > C_W) \to 0$ hold for every sufficiently large $C_W$, yet the
variance $\mathrm{Var}(p_c(\alpha\xi))$ stays bounded away from $0$, so
$\limsup_n \mathbb{E}[\|p_c(z^1) - \mathbb{E} p_c(\widecheck{X}^1)\|_n^2 \mathbf{1}_{\mathcal{E}}]$
cannot vanish as $c \to 0^+$. -/
theorem lemma17_meanSubtraction_counterexample :
    let S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ := uniformSKProfile
    let K : ℕ → ℝ := fun n ↦ (n : ℝ)
    let t : ℝ := 1 / 2
    let h : ℝ := 1
    let P : ∀ n : ℕ, Measure (UpperTriIdx n → ℝ) := stdUpperGaussianMeasure
    let W : ∀ n : ℕ, (UpperTriIdx n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
      fun n ↦ canonicalSKMatrix t (S n)
    SatisfiesAssCard S K 1 1 ∧ SatisfiesAssHT t S ∧
      (∀ n : ℕ, 0 < n → Real.log (n : ℝ) ≤ K n) ∧
      IsSKMatrixSeq t S P W ∧
      ∃ C_W₀ > 0, ∀ C_W : ℝ, C_W₀ ≤ C_W →
        Tendsto (fun n : ℕ ↦ (P n).real {g | C_W < spectralNorm (W n g)}) atTop (𝓝 0) ∧
        ∀ δ : ℝ → ℝ, Tendsto δ (𝓝[>] 0) (𝓝 0) →
          ∃ c > 0, Real.sqrt c ≤ (1 - Real.log 2) / 10 ∧
          ∃ p : Polynomial ℝ, p.eval 0 = skTanh h 0 ∧
            (∀ α ∈ Set.Icc (0 : ℝ) (Real.sqrt 2),
              ∫ ξ, (p.eval (α * ξ) - skTanh h (α * ξ)) ^ 2 ∂gaussianReal 0 1 ≤ c) ∧
            (∀ α ∈ Set.Icc (0 : ℝ) (Real.sqrt 2),
              ∫ ξ, (p.derivative.eval (α * ξ) - skTanhDeriv h (α * ξ)) ^ 2 ∂gaussianReal 0 1 ≤ c) ∧
            δ c < atTop.limsup (fun n : ℕ ↦
              ∫ g, normN (p.eval ∘ ampZIter p (W n g) 1 -
                fun i ↦ ∫ ξ, p.eval (Real.sqrt (cqIter t (S n) p 1 i) * ξ) ∂gaussianReal 0 1) ^ 2 *
                (if spectralNorm (W n g) ≤ C_W then 1 else 0) ∂(P n)) := by
  intro S K t h P W
  have hC : SatisfiesAssCard S K 1 1 := uniformSKProfile_isAssCard
  have hK := hC.satisfiesAssK
  have ht : SatisfiesAssHT t S := by
    refine satisfiesAssHT_iff.mpr ⟨by norm_num, ?_⟩
    have hhalf : (1 / 2 : ℝ) * cRow S ≤ 1 / 4 := by
      linarith [uniformSKProfile_cRow_le]
    have hlog : (1 / 2 : ℝ) < Real.log 2 := by
      have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
          rw [← Real.exp_nat_mul]
          norm_num
          linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact (Real.log_exp (1 / 2 : ℝ)).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hexp)
    change (1 / 2 : ℝ) * cRow S < Real.log 2
    linarith
  have hK_log : ∀ n : ℕ, 0 < n → Real.log (n : ℝ) ≤ K n := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (Real.log_le_sub_one_of_pos hn_pos).trans (by dsimp [K]; linarith)
  have hW : IsSKMatrixSeq t S P W :=
    isSKMatrixSeq_def t S P W |>.mpr fun n hn ↦
      isSKMatrix_canonicalSKMatrix ht.pos.le (hK.isVarianceProfile hn)
  obtain ⟨C_W₀, hCW₀, htail₀⟩ := tendsto_spectralNorm_tail_of_assCard hC ht.pos hK_log hW
  refine ⟨hC, ht, hK_log, hW, C_W₀, hCW₀, fun C_W hCW_ge ↦ ?_⟩
  have htail : Tendsto (fun n : ℕ ↦ (P n).real {g | C_W < spectralNorm (W n g)})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail₀
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
    exact measureReal_mono fun g hg ↦ hCW_ge.trans_lt hg
  refine ⟨htail, fun δ hδ ↦ ?_⟩
  have htanh1_pos : 0 < skTanh h 0 := by
    rw [skTanh_zero, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    have hexp_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have hprod : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have hexp_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact div_pos (by linarith) (Real.cosh_pos 1)
  let q₁ : ℝ := (1 / 4 : ℝ) * (skTanh h 0) ^ 2
  have hq₁_pos : 0 < q₁ := mul_pos (by norm_num) (sq_pos_of_pos htanh1_pos)
  let α : ℝ := Real.sqrt q₁
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hq₁_pos
  have hα_mem : α ∈ Set.Icc (0 : ℝ) (Real.sqrt 2) := by
    have hq₁_le : q₁ ≤ 2 := by
      have hsq : skTanh h 0 ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (abs_skTanh_le_one h 0) 2).trans_eq (one_pow 2)
      dsimp only [q₁]; linarith
    exact ⟨hα_pos.le, Real.sqrt_le_sqrt hq₁_le⟩
  let v₀ : ℝ := ∫ ξ, (skTanh h (α * ξ) - ∫ ζ, skTanh h (α * ζ) ∂gaussianReal 0 1) ^ 2
    ∂gaussianReal 0 1
  have hv₀_pos : 0 < v₀ := integral_skTanh_variance_pos h α hα_pos
  have hη₀_pos : 0 < v₀ / 4 := by positivity
  obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp hδ (v₀ / 4) hη₀_pos
  have h1m : 0 < (1 - Real.log 2) / 10 := by linarith [log_two_lt_one]
  let c : ℝ := min (r / 2) (min (((1 - Real.log 2) / 10) ^ 2) (v₀ / 4))
  have hc_pos : 0 < c := lt_min (half_pos hr_pos) (lt_min (sq_pos_of_pos h1m) hη₀_pos)
  have hc_small : Real.sqrt c ≤ (1 - Real.log 2) / 10 :=
    (Real.sqrt_le_sqrt ((min_le_right _ _).trans (min_le_left _ _))).trans_eq (Real.sqrt_sq h1m.le)
  have hc_v : c ≤ v₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ_lt : δ c < v₀ / 4 := by
    have hdist : dist c 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq, sub_zero] using hr hc_pos hdist)
  obtain ⟨p, hp0, hp_val, hp_deriv⟩ := lemma_approx h (C := Real.sqrt 2) (by positivity) hc_pos
  refine ⟨c, hc_pos, hc_small, p, hp0, hp_val, hp_deriv, hδ_lt.trans_le ?_⟩
  let μ_p : ℝ := ∫ ξ, p.eval (α * ξ) ∂gaussianReal 0 1
  let v_p : ℝ := ∫ ξ, (p.eval (α * ξ) - μ_p) ^ 2 ∂gaussianReal 0 1
  let m4_p : ℝ := ∫ ξ, (p.eval (α * ξ) - μ_p) ^ 4 ∂gaussianReal 0 1
  have hv_lb : v₀ / 4 ≤ v_p := by
    have hvar := variance_skTanh_le_of_l2 (hp_val α hα_mem)
    dsimp only [v₀, v_p, μ_p] at hvar ⊢
    linarith
  have hcq_eq : ∀ {n : ℕ}, 2 ≤ n → ∀ i : Fin n, cqIter t (S n) p 1 i = q₁ := fun {n} hn i ↦ by
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hrow : ∑ j : Fin n, S n i j = 1 / 2 := by
      have hrew : ∑ j : Fin n, S n i j =
          (∑ _j : Fin n, (1 / 2 : ℝ) / ((n : ℝ) - 1)) -
            ∑ j : Fin n, (if i = j then (1 / 2 : ℝ) / ((n : ℝ) - 1) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [S, uniformSKProfile, Matrix.of_apply]; split_ifs <;> ring
      rw [hrew, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      field_simp [hn1.ne']
    rw [cqIter_succ, cqIter_zero, cqIterStep_apply]
    simp only [Pi.zero_apply, Real.sqrt_zero, zero_mul, integral_const, probReal_univ, one_smul,
      ← Finset.sum_mul, hrow, hp0]
    dsimp only [t, q₁]; ring
  have h24 : ∀ {n : ℕ} (hn : 2 ≤ n) (i : Fin n),
      Integrable (fun g ↦ (p.eval (ampZIter p (W n g) 1 i) - μ_p) ^ 2) (P n) ∧
      ∫ g, (p.eval (ampZIter p (W n g) 1 i) - μ_p) ^ 2 ∂(P n) = v_p ∧
      Integrable (fun g ↦ (p.eval (ampZIter p (W n g) 1 i) - μ_p) ^ 4) (P n) ∧
      ∫ g, (p.eval (ampZIter p (W n g) 1 i) - μ_p) ^ 4 ∂(P n) = m4_p := fun {n} hn i ↦ by
    have hn_pos : 0 < n := by omega
    have hWn := (isSKMatrixSeq_def t S P W).mp hW n hn_pos
    have : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
    let φ₂ : ℝ → ℝ := fun x ↦ (p.eval x - μ_p) ^ 2
    let φ₄ : ℝ → ℝ := fun x ↦ (p.eval x - μ_p) ^ 4
    have hφ₂ : IsPseudoLipschitz φ₂ :=
      ((Polynomial.isPseudoLipschitz p).sub (isPseudoLipschitz_const μ_p)).sq
    have hφ₄ : IsPseudoLipschitz φ₄ := by
      have hsub : IsPseudoLipschitz (fun x ↦ (p.eval x - μ_p) ^ 2) := hφ₂
      simpa only [φ₄, show ∀ x : ℝ, (p.eval x - μ_p) ^ 4 = ((p.eval x - μ_p) ^ 2) ^ 2 by
        intro x; ring] using hsub.sq
    obtain ⟨hi2, _, he2⟩ := integral_skMatrix_mul_pl_cxIter_succ hK ht.pos.le hn_pos hWn p hφ₂ 0
      (Finset.notMem_empty i) (ψ := fun _ ↦ (1 : ℝ)) measurable_const
      (fun _ _ _ ↦ rfl) (integrable_const _)
    obtain ⟨hi4, _, he4⟩ := integral_skMatrix_mul_pl_cxIter_succ hK ht.pos.le hn_pos hWn p hφ₄ 0
      (Finset.notMem_empty i) (ψ := fun _ ↦ (1 : ℝ)) measurable_const
      (fun _ _ _ ↦ rfl) (integrable_const _)
    have hz_cx : ∀ g, ampZIter p (W n g) 1 i = cxIter p (W n g) 1 ∅ i := fun g ↦ by
      rw [ampZIter_one, cxIter_succ_of_notMem p (W n g) 0 (Finset.notMem_empty i),
        Matrix.mulVec, dotProduct]
      have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (· ∉ insert i (∅ : Finset (Fin n))) (fun r ↦ W n g i r * p.eval 0)).symm
      have hdiag0 : ∑ r ∈ Finset.univ.filter (fun r ↦ ¬ r ∉ insert i (∅ : Finset (Fin n))),
          W n g i r * p.eval 0 = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have hri : r = i := by simpa using Finset.mem_filter.mp hr
          rw [hri, show W n g i i = 0 from canonicalSKMatrix_apply_self t (S n) g i, zero_mul]
      simp only [cxIter_zero]
      linarith
    have hcv : ∀ g, cxCondVar t (S n) p (W n g) 0 ∅ i = q₁ := fun g ↦ by
      simp only [cxCondVar_def, cxIter_zero]
      have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (· ∉ insert i (∅ : Finset (Fin n))) (fun r ↦ S n i r * p.eval 0 ^ 2)).symm
      have hdiag0 : ∑ r ∈ Finset.univ.filter (fun r ↦ ¬ r ∉ insert i (∅ : Finset (Fin n))),
          S n i r * p.eval 0 ^ 2 = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have hri : r = i := by simpa using Finset.mem_filter.mp hr
          rw [hri, (hK.isVarianceProfile hn_pos).diag_zero i, zero_mul]
      have heq_cq : t * ∑ r : Fin n, S n i r * p.eval 0 ^ 2 = cqIter t (S n) p 1 i := by
        simp [cqIter_succ, cqIter_zero, cqIterStep_apply]
      rw [← hcq_eq hn i, ← heq_cq]
      congr 1; linarith
    simp only [one_mul, hcv, integral_const, probReal_univ, one_smul] at hi2 he2 hi4 he4
    simp only [hz_cx]
    exact ⟨hi2, he2, hi4, he4⟩
  have hlimsup_lb : v_p ≤ atTop.limsup (fun n : ℕ ↦
      ∫ g, normN (p.eval ∘ ampZIter p (W n g) 1 -
        fun i ↦ ∫ ξ, p.eval (Real.sqrt (cqIter t (S n) p 1 i) * ξ) ∂gaussianReal 0 1) ^ 2 *
        (if spectralNorm (W n g) ≤ C_W then 1 else 0) ∂(P n)) := by
    let u : ℕ → ℝ := fun n ↦
      ∫ g, normN (p.eval ∘ ampZIter p (W n g) 1 -
        fun i ↦ ∫ ξ, p.eval (Real.sqrt (cqIter t (S n) p 1 i) * ξ) ∂gaussianReal 0 1) ^ 2 *
        (if spectralNorm (W n g) ≤ C_W then 1 else 0) ∂(P n)
    have hbdd_above : Filter.IsBoundedUnder (fun x1 x2 : ℝ ↦ x1 ≤ x2) atTop u := by
      refine ⟨v_p, eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
      have hn_pos : 0 < n := by omega
      have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hWn := (isSKMatrixSeq_def t S P W).mp hW n hn_pos
      have : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
      let indE : (UpperTriIdx n → ℝ) → ℝ := fun g ↦
        if spectralNorm (W n g) ≤ C_W then 1 else 0
      have heq_μ : (fun i : Fin n ↦
          ∫ ξ, p.eval (Real.sqrt (cqIter t (S n) p 1 i) * ξ) ∂gaussianReal 0 1) = fun _ ↦ μ_p :=
        funext fun i ↦ by rw [hcq_eq hn i]
      have hnorm_eq : (fun g ↦ normN (p.eval ∘ ampZIter p (W n g) 1 - fun _ : Fin n ↦ μ_p) ^ 2) =
          fun g ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (p.eval (ampZIter p (W n g) 1 i) - μ_p) ^ 2 := by
        ext g; rw [normN_sq hn_pos, div_eq_inv_mul]; rfl
      obtain ⟨hsum_int, hsum_eq⟩ := integrable_sum_and_integral (Finset.univ : Finset (Fin n))
        (f := fun i g ↦ (p.eval (ampZIter p (W n g) 1 i) - μ_p) ^ 2)
        fun i _ ↦ (h24 hn i).1
      have hfull_int : Integrable (fun g ↦
          normN (p.eval ∘ ampZIter p (W n g) 1 - fun _ : Fin n ↦ μ_p) ^ 2) (P n) := by
        rw [hnorm_eq]; exact hsum_int.const_mul _
      have hm_indE : Measurable indE :=
        Measurable.ite (measurableSet_Iic.preimage (spectralNorm_measurable.comp
          (measurable_canonicalSKMatrix t (S n)))) measurable_const measurable_const
      have hev_int : Integrable (fun g ↦
          normN (p.eval ∘ ampZIter p (W n g) 1 - fun _ : Fin n ↦ μ_p) ^ 2 * indE g) (P n) :=
        hfull_int.mono' (hfull_int.aestronglyMeasurable.mul hm_indE.aestronglyMeasurable)
          (Eventually.of_forall fun g ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
            have hi01 : |indE g| ≤ 1 := by
              dsimp only [indE]; split_ifs <;> norm_num
            exact mul_le_of_le_one_right (sq_nonneg _) hi01)
      have hmono : ∫ g, normN (p.eval ∘ ampZIter p (W n g) 1 - fun _ : Fin n ↦ μ_p) ^ 2 *
          indE g ∂(P n) ≤
          ∫ g, normN (p.eval ∘ ampZIter p (W n g) 1 - fun _ : Fin n ↦ μ_p) ^ 2 ∂(P n) :=
        integral_mono hev_int hfull_int fun g ↦ by
          have hi1 : indE g ≤ 1 := by dsimp only [indE]; split_ifs <;> norm_num
          exact mul_le_of_le_one_right (sq_nonneg _) hi1
      have hfull_val : ∫ g, normN (p.eval ∘ ampZIter p (W n g) 1 - fun _ : Fin n ↦ μ_p) ^ 2 ∂(P n) =
          v_p := by
        rw [hnorm_eq, integral_const_mul, hsum_eq]
        simp_rw [fun i ↦ (h24 hn i).2.1]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_real.ne']
      dsimp only [u]
      rw [heq_μ]
      exact hmono.trans_eq hfull_val
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hm4_nn : 0 ≤ m4_p := integral_nonneg fun ξ ↦
      show 0 ≤ (p.eval (α * ξ) - μ_p) ^ 4 from Even.pow_nonneg (by decide) _
    let thresh : ℝ := (ε / (Real.sqrt m4_p + 1)) ^ 2
    have hthresh_pos : 0 < thresh := by positivity
    have hev_lb : ∀ᶠ n in atTop, v_p - ε ≤ u n := by
      filter_upwards [eventually_ge_atTop 2, htail.eventually (Iio_mem_nhds hthresh_pos)] with
        n hn htail_n
      have hn_pos : 0 < n := by omega
      have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hWn := (isSKMatrixSeq_def t S P W).mp hW n hn_pos
      have : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
      let indE : (UpperTriIdx n → ℝ) → ℝ := fun g ↦
        if spectralNorm (W n g) ≤ C_W then 1 else 0
      let indEc : (UpperTriIdx n → ℝ) → ℝ := fun g ↦
        if C_W < spectralNorm (W n g) then 1 else 0
      have hind_add : ∀ g, indE g + indEc g = 1 := fun g ↦ by
        dsimp only [indE, indEc]
        split_ifs with h1 h2 h2
        · linarith
        · norm_num
        · norm_num
        · exact False.elim (h2 (lt_of_not_ge h1))
      have heq_μ : (fun i : Fin n ↦
          ∫ ξ, p.eval (Real.sqrt (cqIter t (S n) p 1 i) * ξ) ∂gaussianReal 0 1) = fun _ ↦ μ_p :=
        funext fun i ↦ by rw [hcq_eq hn i]
      have hnorm_eq : (fun g ↦ normN (p.eval ∘ ampZIter p (W n g) 1 - fun _ : Fin n ↦ μ_p) ^ 2) =
          fun g ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (p.eval (ampZIter p (W n g) 1 i) - μ_p) ^ 2 := by
        ext g; rw [normN_sq hn_pos, div_eq_inv_mul]; rfl
      obtain ⟨hsum2_int, hsum2_eq⟩ := integrable_sum_and_integral (Finset.univ : Finset (Fin n))
        (f := fun i g ↦ (p.eval (ampZIter p (W n g) 1 i) - μ_p) ^ 2)
        fun i _ ↦ (h24 hn i).1
      obtain ⟨hsum4_int, hsum4_eq⟩ := integrable_sum_and_integral (Finset.univ : Finset (Fin n))
        (f := fun i g ↦ (p.eval (ampZIter p (W n g) 1 i) - μ_p) ^ 4)
        fun i _ ↦ (h24 hn i).2.2.1
      have hfull_int : Integrable (fun g ↦
          normN (p.eval ∘ ampZIter p (W n g) 1 - fun _ : Fin n ↦ μ_p) ^ 2) (P n) := by
        rw [hnorm_eq]; exact hsum2_int.const_mul _
      have hfull_val : ∫ g, normN (p.eval ∘ ampZIter p (W n g) 1 - fun _ : Fin n ↦ μ_p) ^ 2 ∂(P n) =
          v_p := by
        rw [hnorm_eq, integral_const_mul, hsum2_eq]
        simp_rw [fun i ↦ (h24 hn i).2.1]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_real.ne']
      have hfourth_int : Integrable (fun g ↦
          (normN (p.eval ∘ ampZIter p (W n g) 1 - fun _ : Fin n ↦ μ_p) ^ 2) ^ 2) (P n) := by
        refine (hsum4_int.const_mul (n : ℝ)⁻¹).mono'
          ((hfull_int.aestronglyMeasurable).pow 2) (Eventually.of_forall fun g ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact normN_fourth_le_sum_fourth hn_pos _
      have hfourth_val : ∫ g,
          (normN (p.eval ∘ ampZIter p (W n g) 1 - fun _ : Fin n ↦ μ_p) ^ 2) ^ 2 ∂(P n) ≤ m4_p := by
        calc ∫ g, (normN (p.eval ∘ ampZIter p (W n g) 1 - fun _ : Fin n ↦ μ_p) ^ 2) ^ 2 ∂(P n)
            ≤ ∫ g, (n : ℝ)⁻¹ * ∑ i : Fin n, (p.eval (ampZIter p (W n g) 1 i) - μ_p) ^ 4 ∂(P n) :=
              integral_mono hfourth_int (hsum4_int.const_mul _)
                fun g ↦ normN_fourth_le_sum_fourth hn_pos _
          _ = (n : ℝ)⁻¹ * ∑ i : Fin n, m4_p := by
              rw [integral_const_mul, hsum4_eq]
              congr 1
              exact Finset.sum_congr rfl fun i _ ↦ (h24 hn i).2.2.2
          _ = m4_p := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hn_real.ne']
      have hm_indE : Measurable indE :=
        Measurable.ite (measurableSet_Iic.preimage (spectralNorm_measurable.comp
          (measurable_canonicalSKMatrix t (S n)))) measurable_const measurable_const
      have hm_indEc : Measurable indEc :=
        Measurable.ite (measurableSet_Ioi.preimage (spectralNorm_measurable.comp
          (measurable_canonicalSKMatrix t (S n)))) measurable_const measurable_const
      have hev_int : Integrable (fun g ↦
          normN (p.eval ∘ ampZIter p (W n g) 1 - fun _ : Fin n ↦ μ_p) ^ 2 * indE g) (P n) :=
        hfull_int.mono' (hfull_int.aestronglyMeasurable.mul hm_indE.aestronglyMeasurable)
          (Eventually.of_forall fun g ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
            have hi01 : |indE g| ≤ 1 := by dsimp only [indE]; split_ifs <;> norm_num
            exact mul_le_of_le_one_right (sq_nonneg _) hi01)
      have hevc_int : Integrable (fun g ↦
          normN (p.eval ∘ ampZIter p (W n g) 1 - fun _ : Fin n ↦ μ_p) ^ 2 * indEc g) (P n) :=
        hfull_int.mono' (hfull_int.aestronglyMeasurable.mul hm_indEc.aestronglyMeasurable)
          (Eventually.of_forall fun g ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
            have hi01 : |indEc g| ≤ 1 := by dsimp only [indEc]; split_ifs <;> norm_num
            exact mul_le_of_le_one_right (sq_nonneg _) hi01)
      have hindEc_sq : (fun g ↦ (indEc g) ^ 2) = indEc := funext fun g ↦ by
        dsimp only [indEc]; split_ifs <;> norm_num
      have hindEc_int : Integrable (fun g ↦ (indEc g) ^ 2) (P n) := by
        rw [hindEc_sq]
        exact Integrable.of_bound hm_indEc.aestronglyMeasurable 1 (Eventually.of_forall fun g ↦ by
          rw [Real.norm_eq_abs]; dsimp only [indEc]; split_ifs <;> norm_num)
      have hindEc_val :
          ∫ g, (indEc g) ^ 2 ∂(P n) = (P n).real {g | C_W < spectralNorm (W n g)} := by
        rw [hindEc_sq]
        have hm_set : MeasurableSet {g | C_W < spectralNorm (W n g)} :=
          measurableSet_Ioi.preimage (spectralNorm_measurable.comp
            (measurable_canonicalSKMatrix t (S n)))
        have heq_ind : indEc = {g | C_W < spectralNorm (W n g)}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext g; dsimp only [indEc]; simp [Set.indicator]
        rw [heq_ind, integral_indicator_const (1 : ℝ) hm_set, smul_eq_mul, mul_one]
      obtain ⟨_, hcs⟩ := integrable_and_abs_integral_mul_le
        hfull_int.aestronglyMeasurable hm_indEc.aestronglyMeasurable hfourth_int hindEc_int
      have hcomp_le : ∫ g,
          normN (p.eval ∘ ampZIter p (W n g) 1 - fun _ : Fin n ↦ μ_p) ^ 2 * indEc g ∂(P n) ≤ ε := by
        have hsqrt_le : Real.sqrt ((P n).real {g | C_W < spectralNorm (W n g)}) ≤
            ε / (Real.sqrt m4_p + 1) := by
          refine (Real.sqrt_le_sqrt htail_n.le).trans_eq ?_
          exact Real.sqrt_sq (by positivity)
        calc ∫ g, normN (p.eval ∘ ampZIter p (W n g) 1 - fun _ : Fin n ↦ μ_p) ^ 2 * indEc g ∂(P n)
            ≤ |∫ g, normN (p.eval ∘ ampZIter p (W n g) 1 - fun _ : Fin n ↦ μ_p) ^ 2 *
                indEc g ∂(P n)| := le_abs_self _
          _ ≤ Real.sqrt (∫ g, (normN (p.eval ∘ ampZIter p (W n g) 1 -
                fun _ : Fin n ↦ μ_p) ^ 2) ^ 2 ∂(P n)) *
              Real.sqrt (∫ g, (indEc g) ^ 2 ∂(P n)) := hcs
          _ ≤ Real.sqrt m4_p * (ε / (Real.sqrt m4_p + 1)) := by
              rw [hindEc_val]
              exact mul_le_mul (Real.sqrt_le_sqrt hfourth_val) hsqrt_le
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ ≤ (Real.sqrt m4_p + 1) * (ε / (Real.sqrt m4_p + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)
      have hsplit : ∫ g, normN (p.eval ∘ ampZIter p (W n g) 1 - fun _ : Fin n ↦ μ_p) ^ 2 ∂(P n) =
          ∫ g, normN (p.eval ∘ ampZIter p (W n g) 1 - fun _ : Fin n ↦ μ_p) ^ 2 * indE g ∂(P n) +
          ∫ g, normN (p.eval ∘ ampZIter p (W n g) 1 - fun _ : Fin n ↦ μ_p) ^ 2 *
            indEc g ∂(P n) := by
        rw [← integral_add hev_int hevc_int]
        refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
        dsimp only
        rw [← mul_add, hind_add g, mul_one]
      dsimp only [u]
      rw [heq_μ]
      linarith [hfull_val, hsplit, hcomp_le]
    have hle_lim := Filter.le_limsup_of_frequently_le hev_lb.frequently hbdd_above
    linarith
  exact hv_lb.trans hlimsup_lb

/-! ### Main convergence result: Theorem 5 -/

private lemma four_mul_sum_four_sq_le {a b c d : ℝ} :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

private lemma three_mul_sum_three_sq_le {a b c : ℝ} :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

/-- **Theorem 5** (`arxiv.tex`, lines 453--481 and 2026--2072):
Under Assumptions 3 and 2 with $K_n \ge \log n$, for every external
field $h \in \mathbb{R}$ and every sequence of SK interaction matrices $(W^{(n)})$, the TAP-based
AMP iterates $(x^{(n), k})$ satisfy
$$\lim_{k \to \infty} \limsup_{n \to \infty}
  \mathbb{E}\bigl[\|m^{(n)} - \mathrm{Tanh}(x^{(n), k})\|_n^2\bigr] = 0.$$ -/
theorem theorem_amp
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : SatisfiesAssHT t S)
    (hK_log : ∀ n : ℕ, 0 < n → Real.log (n : ℝ) ≤ K n) (h : ℝ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) :
    Tendsto (fun k : ℕ ↦ atTop.limsup (fun n : ℕ ↦
      ∫ ω, normN (skMagnetization (W n ω) h - skTanh h ∘ ampXIter t h (S n) (W n ω) k) ^ 2
        ∂(P n))) atTop (𝓝 0) := by
  have hK := hC.satisfiesAssK
  have hW' := (isSKMatrixSeq_def t S P W).mp hW
  obtain ⟨C_W, hCW, htail⟩ := tendsto_spectralNorm_tail_of_assCard hC ht.pos hK_log hW
  rw [Metric.tendsto_atTop]
  intro η hη
  have hlog_pow : Tendsto (fun k : ℕ ↦ 12 * (Real.log 2) ^ k) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.log_pos one_lt_two).le log_two_lt_one
    simpa only [mul_zero] using hp.const_mul 12
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hlog_pow.eventually (Iio_mem_nhds (by positivity :
    0 < η / 2)))
  refine ⟨max 1 K₀, fun k hk ↦ ?_⟩
  have hk_pos : 0 < k := by omega
  have hlog_k : 12 * (Real.log 2) ^ k < η / 2 := hK₀ k (le_of_max_le_right hk)
  let ε₁ : ℝ := η / 200
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨C_vm, _, hvm⟩ := lemma_v_m_normN hK ht.toNonneg h hk_pos
  obtain ⟨C_tc, hCtc, htc⟩ := lemma_tx_cx_of_approx_normN hK ht.toNonneg hW h k
  obtain ⟨δ, hδ, hzx⟩ := lemma_z_x_of_approx hC ht hW h C_W hCW k
  obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp hδ ε₁ hε₁
  have h1m : 0 < (1 - Real.log 2) / 10 := by linarith [log_two_lt_one]
  let c : ℝ := min (r / 2) (min (((1 - Real.log 2) / 10) ^ 2) (ε₁ / C_tc))
  have hc0 : 0 < c := lt_min (half_pos hr_pos) (lt_min (sq_pos_of_pos h1m) (div_pos hε₁ hCtc))
  have hc_small : Real.sqrt c ≤ (1 - Real.log 2) / 10 :=
    (Real.sqrt_le_sqrt ((min_le_right _ _).trans (min_le_left _ _))).trans_eq (Real.sqrt_sq h1m.le)
  have hCtc_c : C_tc * c ≤ ε₁ :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hCtc.le).trans_eq
      (mul_div_cancel₀ ε₁ hCtc.ne')
  have hδ_le : δ c ≤ ε₁ := by
    have hdist : dist c 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc0]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    have hlt : dist (δ c) 0 < ε₁ := hr hc0 hdist
    rw [Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self _).trans hlt.le
  obtain ⟨f, hf0, hf_val, hf_deriv⟩ := lemma_approx h (C := Real.sqrt 2) (by positivity) hc0
  obtain ⟨⟨C₁, _, hbd₁⟩, ⟨C₂, _, hbd₂⟩⟩ := prop_indep_amp hC ht.pos.le hW f k 1 le_rfl
  have hev_tc := htc hc0 hc_small hf0 hf_val
  have hev_zx := (hzx hc0 hc_small hf0 hf_val hf_deriv).1 ε₁ hε₁
  have hK_inv : Tendsto (fun n : ℕ ↦ (K n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hC.isSparsityScale.tendsto_atTop
  have hev_vm_small : ∀ᶠ n in atTop, C_vm / K n ≤ ε₁ := by
    filter_upwards [(hK_inv.const_mul C_vm).eventually
      (Iic_mem_nhds (by simpa [mul_zero] using hε₁))] with n hn
    simpa [div_eq_mul_inv] using hn
  have hev_c1_small : ∀ᶠ n in atTop, C₁ / K n ≤ ε₁ := by
    filter_upwards [(hK_inv.const_mul C₁).eventually
      (Iic_mem_nhds (by simpa [mul_zero] using hε₁))] with n hn
    simpa [div_eq_mul_inv] using hn
  have hev_c2_small : ∀ᶠ n in atTop, C₂ / K n ≤ ε₁ := by
    filter_upwards [(hK_inv.const_mul C₂).eventually
      (Iic_mem_nhds (by simpa [mul_zero] using hε₁))] with n hn
    simpa [div_eq_mul_inv] using hn
  have hev_tail_small : ∀ᶠ n in atTop,
      4 * (P n).real {ω | C_W < spectralNorm (W n ω)} ≤ ε₁ := by
    exact (htail.const_mul 4).eventually (Iic_mem_nhds (by simpa [mul_zero] using hε₁))
  have hev_bound : ∀ᶠ n in atTop,
      ∫ ω, normN (skMagnetization (W n ω) h - skTanh h ∘ ampXIter t h (S n) (W n ω) k) ^ 2
        ∂(P n) ≤ 64 * ε₁ + 12 * (Real.log 2) ^ k := by
    filter_upwards [eventually_gt_atTop 0, hev_tc, hev_zx, hev_vm_small, hev_c1_small,
      hev_c2_small, hev_tail_small] with n hn htc_n hzx_n hvm_n hc1_n hc2_n htail_n
    have hWn := hW' n hn
    have : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have normN_sub_comm : ∀ u v : Fin n → ℝ, normN (u - v) = normN (v - u) := fun u v ↦ by
      rw [← normN_neg, neg_sub]
    let indE : Ω n → ℝ := fun ω ↦ if spectralNorm (W n ω) ≤ C_W then 1 else 0
    let indEc : Ω n → ℝ := fun ω ↦ if C_W < spectralNorm (W n ω) then 1 else 0
    have hindE_nn : ∀ ω, 0 ≤ indE ω := fun ω ↦ by dsimp [indE]; split_ifs <;> norm_num
    have hindE_le1 : ∀ ω, indE ω ≤ 1 := fun ω ↦ by dsimp [indE]; split_ifs <;> norm_num
    have hind_add : ∀ ω, indE ω + indEc ω = 1 := fun ω ↦ by
      dsimp only [indE, indEc]
      split_ifs with h1 h2 h2
      · linarith
      · norm_num
      · norm_num
      · exact False.elim (h2 (lt_of_not_ge h1))
    have hm_main : Measurable fun M : Matrix (Fin n) (Fin n) ℝ ↦
        normN (skMagnetization M h - skTanh h ∘ ampXIter t h (S n) M k) ^ 2 := by
      have heq : (fun M : Matrix (Fin n) (Fin n) ℝ ↦
            normN (skMagnetization M h - skTanh h ∘ ampXIter t h (S n) M k) ^ 2) =
          fun M ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
            (skMagnetization M h i - skTanh h (ampXIter t h (S n) M k i)) ^ 2 := by
        ext M; rw [normN_sq hn, div_eq_inv_mul]; rfl
      rw [heq]
      exact measurable_const.mul (measurable_finset_sum_fun _ fun i _ ↦
        ((measurable_skMagnetization h i).sub
          ((measurable_skTanh h).comp (measurable_ampXIter t h (S n) k i))).pow_const 2)
    have hpt_4 : ∀ ω, normN (skMagnetization (W n ω) h -
        skTanh h ∘ ampXIter t h (S n) (W n ω) k) ^ 2 ≤ 4 := fun ω ↦ by
      have htri := normN_sub_le (skMagnetization (W n ω) h)
        (skTanh h ∘ ampXIter t h (S n) (W n ω) k)
      have hm1 : normN (skMagnetization (W n ω) h) ≤ 1 :=
        normN_comp_abs_le_one fun i ↦ abs_skMagnetization_le_one (W n ω) h i
      have hx1 : normN (skTanh h ∘ ampXIter t h (S n) (W n ω) k) ≤ 1 :=
        normN_comp_abs_le_one fun i ↦ abs_skTanh_le_one h _
      exact (pow_le_pow_left₀ (normN_nonneg _) (htri.trans (by linarith)) 2).trans_eq
        (show (2 : ℝ) ^ 2 = 4 by norm_num)
    have hint_main : Integrable (fun ω ↦ normN (skMagnetization (W n ω) h -
        skTanh h ∘ ampXIter t h (S n) (W n ω) k) ^ 2) (P n) :=
      Integrable.of_bound (hm_main.comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable 4
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt_4 ω)
    have hm_indE : AEMeasurable indE (P n) :=
      (Measurable.ite (measurableSet_Iic.preimage spectralNorm_measurable)
        measurable_const measurable_const).comp_aemeasurable hWn.aemeasurable
    have hm_indEc : AEMeasurable indEc (P n) :=
      (Measurable.ite (measurableSet_Ioi.preimage spectralNorm_measurable)
        measurable_const measurable_const).comp_aemeasurable hWn.aemeasurable
    have hint_main_E : Integrable (fun ω ↦ normN (skMagnetization (W n ω) h -
        skTanh h ∘ ampXIter t h (S n) (W n ω) k) ^ 2 * indE ω) (P n) :=
      hint_main.mono' ((hm_main.comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable.mul
        hm_indE.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hindE_nn ω)]
          exact mul_le_of_le_one_right (sq_nonneg _) (hindE_le1 ω))
    have hint_main_Ec : Integrable (fun ω ↦ normN (skMagnetization (W n ω) h -
        skTanh h ∘ ampXIter t h (S n) (W n ω) k) ^ 2 * indEc ω) (P n) :=
      hint_main.mono' ((hm_main.comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable.mul
        hm_indEc.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
          have h01 : |indEc ω| ≤ 1 := by dsimp only [indEc]; split_ifs <;> norm_num
          exact mul_le_of_le_one_right (sq_nonneg _) h01)
    have hsplit_int : ∫ ω, normN (skMagnetization (W n ω) h -
        skTanh h ∘ ampXIter t h (S n) (W n ω) k) ^ 2 ∂(P n) =
        ∫ ω, normN (skMagnetization (W n ω) h -
          skTanh h ∘ ampXIter t h (S n) (W n ω) k) ^ 2 * indE ω ∂(P n) +
        ∫ ω, normN (skMagnetization (W n ω) h -
          skTanh h ∘ ampXIter t h (S n) (W n ω) k) ^ 2 * indEc ω ∂(P n) := by
      rw [← integral_add hint_main_E hint_main_Ec]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [← mul_add, hind_add ω, mul_one]
    have hint_4Ec : Integrable (fun ω ↦ 4 * indEc ω) (P n) :=
      (Integrable.of_bound hm_indEc.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp only [indEc]; split_ifs <;> norm_num)).const_mul 4
    have hbd_Ec : ∫ ω, normN (skMagnetization (W n ω) h -
        skTanh h ∘ ampXIter t h (S n) (W n ω) k) ^ 2 * indEc ω ∂(P n) ≤ ε₁ := by
      have h1 : ∫ ω, normN (skMagnetization (W n ω) h -
          skTanh h ∘ ampXIter t h (S n) (W n ω) k) ^ 2 * indEc ω ∂(P n) ≤
          ∫ ω, 4 * indEc ω ∂(P n) :=
        integral_mono hint_main_Ec hint_4Ec fun ω ↦ by
          have hnn : 0 ≤ indEc ω := by dsimp only [indEc]; split_ifs <;> norm_num
          exact mul_le_mul_of_nonneg_right (hpt_4 ω) hnn
      have h2 : ∫ ω, 4 * indEc ω ∂(P n) = 4 * (P n).real {ω | C_W < spectralNorm (W n ω)} := by
        rw [integral_const_mul]
        congr 1
        have hm_set : NullMeasurableSet {ω | C_W < spectralNorm (W n ω)} (P n) :=
          hWn.aemeasurable.nullMeasurableSet_preimage
            (measurableSet_Ioi.preimage spectralNorm_measurable)
        have heq_ind : indEc = {ω | C_W < spectralNorm (W n ω)}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω; dsimp only [indEc]; simp [Set.indicator]
        rw [heq_ind, integral_indicator₀ hm_set, setIntegral_const, smul_eq_mul, mul_one]
      linarith
    obtain ⟨hint_vm, hbd_vm⟩ := hvm hn (hW' n hn)
    have hswap_vm : (fun ω ↦ normN (skMagnetization (W n ω) h -
          skTanh h ∘ yIter h (W n ω) k ∅) ^ 2) =
        fun ω ↦ normN (skTanh h ∘ yIter h (W n ω) k ∅ - skMagnetization (W n ω) h) ^ 2 :=
      funext fun ω ↦ by rw [normN_sub_comm]
    have hint_vm' : Integrable (fun ω ↦ normN (skMagnetization (W n ω) h -
        skTanh h ∘ yIter h (W n ω) k ∅) ^ 2) (P n) := by
      rw [hswap_vm]; exact hint_vm
    have hbd_vm' : ∫ ω, normN (skMagnetization (W n ω) h -
        skTanh h ∘ yIter h (W n ω) k ∅) ^ 2 ∂(P n) ≤ ε₁ := by
      rw [hswap_vm]; exact hbd_vm.trans hvm_n
    obtain ⟨hint_uv, hbd_uv⟩ := lemma_u_v_normN hK ht.toNonneg h hk_pos hn (hW' n hn)
    have hswap_uv : (fun ω ↦ normN (yIter h (W n ω) k ∅ - txIter h (W n ω) k ∅) ^ 2) =
        fun ω ↦ normN (txIter h (W n ω) k ∅ - yIter h (W n ω) k ∅) ^ 2 :=
      funext fun ω ↦ by rw [normN_sub_comm]
    have hint_uv' : Integrable (fun ω ↦ normN (yIter h (W n ω) k ∅ -
        txIter h (W n ω) k ∅) ^ 2) (P n) := by
      rw [hswap_uv]; exact hint_uv
    have hbd_uv' : ∫ ω, normN (yIter h (W n ω) k ∅ -
        txIter h (W n ω) k ∅) ^ 2 ∂(P n) ≤ 4 * (Real.log 2) ^ k := by
      rw [hswap_uv]; exact hbd_uv
    obtain ⟨hint_tc, hbd_tc⟩ := htc_n
    have hswap_tc : (fun ω ↦ normN (txIter h (W n ω) k ∅ - cxIter f (W n ω) k ∅) ^ 2) =
        fun ω ↦ normN (cxIter f (W n ω) k ∅ - txIter h (W n ω) k ∅) ^ 2 :=
      funext fun ω ↦ by rw [normN_sub_comm]
    have hint_tc' : Integrable (fun ω ↦ normN (txIter h (W n ω) k ∅ -
        cxIter f (W n ω) k ∅) ^ 2) (P n) := by
      rw [hswap_tc]; exact hint_tc
    have hbd_tc' : ∫ ω, normN (txIter h (W n ω) k ∅ -
        cxIter f (W n ω) k ∅) ^ 2 ∂(P n) ≤ ε₁ := by
      rw [hswap_tc]; exact hbd_tc.trans hCtc_c
    have hbd_cc_pair : Integrable (fun ω ↦ normN (cxIter f (W n ω) k ∅ -
        czIter f (W n ω) k) ^ 2) (P n) ∧
        ∫ ω, normN (cxIter f (W n ω) k ∅ - czIter f (W n ω) k) ^ 2 ∂(P n) ≤ ε₁ := by
      obtain ⟨hsum_int, hsum_eq⟩ := integrable_sum_and_integral (Finset.univ : Finset (Fin n))
        (f := fun i ω ↦ (cxIter f (W n ω) k ∅ i - czIter f (W n ω) k i) ^ 2)
        fun i _ ↦ by simpa using (hbd₁ n hn i).1
      have heq : (fun ω ↦ normN (cxIter f (W n ω) k ∅ - czIter f (W n ω) k) ^ 2) =
          fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (cxIter f (W n ω) k ∅ i - czIter f (W n ω) k i) ^ 2 := by
        ext ω; rw [normN_sq hn, div_eq_inv_mul]; rfl
      rw [heq]
      refine ⟨hsum_int.const_mul _, ?_⟩
      rw [integral_const_mul, hsum_eq]
      calc (n : ℝ)⁻¹ * ∑ i : Fin n,
              ∫ ω, (cxIter f (W n ω) k ∅ i - czIter f (W n ω) k i) ^ 2 ∂(P n)
          ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (C₁ / K n) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
              simpa using (hbd₁ n hn i).2) (inv_nonneg.mpr hn_pos.le)
        _ = C₁ / K n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
        _ ≤ ε₁ := hc1_n
    have hbd_cz_pair : Integrable (fun ω ↦ normN (czIter f (W n ω) k -
        ampZIter f (W n ω) k) ^ 2) (P n) ∧
        ∫ ω, normN (czIter f (W n ω) k - ampZIter f (W n ω) k) ^ 2 ∂(P n) ≤ ε₁ := by
      obtain ⟨hsum_int, hsum_eq⟩ := integrable_sum_and_integral (Finset.univ : Finset (Fin n))
        (f := fun i ω ↦ (czIter f (W n ω) k i - ampZIter f (W n ω) k i) ^ 2)
        fun i _ ↦ by simpa using (hbd₂ n hn i).1
      have heq : (fun ω ↦ normN (czIter f (W n ω) k - ampZIter f (W n ω) k) ^ 2) =
          fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (czIter f (W n ω) k i - ampZIter f (W n ω) k i) ^ 2 := by
        ext ω; rw [normN_sq hn, div_eq_inv_mul]; rfl
      rw [heq]
      refine ⟨hsum_int.const_mul _, ?_⟩
      rw [integral_const_mul, hsum_eq]
      calc (n : ℝ)⁻¹ * ∑ i : Fin n,
              ∫ ω, (czIter f (W n ω) k i - ampZIter f (W n ω) k i) ^ 2 ∂(P n)
          ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (C₂ / K n) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
              simpa using (hbd₂ n hn i).2) (inv_nonneg.mpr hn_pos.le)
        _ = C₂ / K n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
        _ ≤ ε₁ := hc2_n
    have hint_zx := integrable_normN_z_sub_x_on_event hC ht hW h C_W hCW f k hn
    have hbd_zx : ∫ ω, normN (ampZIter f (W n ω) k - ampXIter t h (S n) (W n ω) k) ^ 2 *
        indE ω ∂(P n) ≤ 2 * ε₁ := by
      dsimp only [indE]; linarith [hzx_n.1, hδ_le]
    have hdom_E : Integrable (fun ω ↦
        3 * normN (skMagnetization (W n ω) h - skTanh h ∘ yIter h (W n ω) k ∅) ^ 2 +
        3 * normN (yIter h (W n ω) k ∅ - txIter h (W n ω) k ∅) ^ 2 +
        12 * (normN (txIter h (W n ω) k ∅ - cxIter f (W n ω) k ∅) ^ 2 +
          normN (cxIter f (W n ω) k ∅ - czIter f (W n ω) k) ^ 2 +
          normN (czIter f (W n ω) k - ampZIter f (W n ω) k) ^ 2 +
          normN (ampZIter f (W n ω) k - ampXIter t h (S n) (W n ω) k) ^ 2 * indE ω)) (P n) :=
      ((hint_vm'.const_mul 3).fun_add (hint_uv'.const_mul 3)).fun_add
        ((((hint_tc'.fun_add hbd_cc_pair.1).fun_add hbd_cz_pair.1).fun_add hint_zx).const_mul 12)
    have hpt_E : ∀ ω, normN (skMagnetization (W n ω) h -
          skTanh h ∘ ampXIter t h (S n) (W n ω) k) ^ 2 * indE ω ≤
        3 * normN (skMagnetization (W n ω) h - skTanh h ∘ yIter h (W n ω) k ∅) ^ 2 +
        3 * normN (yIter h (W n ω) k ∅ - txIter h (W n ω) k ∅) ^ 2 +
        12 * (normN (txIter h (W n ω) k ∅ - cxIter f (W n ω) k ∅) ^ 2 +
          normN (cxIter f (W n ω) k ∅ - czIter f (W n ω) k) ^ 2 +
          normN (czIter f (W n ω) k - ampZIter f (W n ω) k) ^ 2 +
          normN (ampZIter f (W n ω) k - ampXIter t h (S n) (W n ω) k) ^ 2 * indE ω) := fun ω ↦ by
      let u₁ := skMagnetization (W n ω) h - skTanh h ∘ yIter h (W n ω) k ∅
      let u₂ := skTanh h ∘ yIter h (W n ω) k ∅ - skTanh h ∘ txIter h (W n ω) k ∅
      let u₃ := skTanh h ∘ txIter h (W n ω) k ∅ - skTanh h ∘ ampXIter t h (S n) (W n ω) k
      have hu123 : skMagnetization (W n ω) h - skTanh h ∘ ampXIter t h (S n) (W n ω) k =
          (u₁ + u₂) + u₃ := by ext i; dsimp [u₁, u₂, u₃]; ring
      have htri1 : normN (skMagnetization (W n ω) h -
          skTanh h ∘ ampXIter t h (S n) (W n ω) k) ≤ normN u₁ + normN u₂ + normN u₃ := by
        rw [hu123]
        linarith [normN_add_le (u₁ + u₂) u₃, normN_add_le u₁ u₂]
      have hlip_u2 : normN u₂ ^ 2 ≤ normN (yIter h (W n ω) k ∅ - txIter h (W n ω) k ∅) ^ 2 := by
        rw [normN_sq hn, normN_sq hn]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) hn_pos.le
        dsimp only [u₂, Pi.sub_apply, Function.comp_apply]
        rw [← sq_abs (skTanh h _ - skTanh h _), ← sq_abs (yIter _ _ _ _ _ - txIter _ _ _ _ _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_skTanh_sub_le h _ _) 2
      have hlip_u3 : normN u₃ ^ 2 ≤
          normN (txIter h (W n ω) k ∅ - ampXIter t h (S n) (W n ω) k) ^ 2 := by
        rw [normN_sq hn, normN_sq hn]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) hn_pos.le
        dsimp only [u₃, Pi.sub_apply, Function.comp_apply]
        rw [← sq_abs (skTanh h _ - skTanh h _), ← sq_abs (txIter _ _ _ _ _ - ampXIter _ _ _ _ _ _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_skTanh_sub_le h _ _) 2
      let v₁ := txIter h (W n ω) k ∅ - cxIter f (W n ω) k ∅
      let v₂ := cxIter f (W n ω) k ∅ - czIter f (W n ω) k
      let v₃ := czIter f (W n ω) k - ampZIter f (W n ω) k
      let v₄ := ampZIter f (W n ω) k - ampXIter t h (S n) (W n ω) k
      have hv1234 : txIter h (W n ω) k ∅ - ampXIter t h (S n) (W n ω) k =
          ((v₁ + v₂) + v₃) + v₄ := by ext i; dsimp [v₁, v₂, v₃, v₄]; ring
      have htri2 : normN (txIter h (W n ω) k ∅ - ampXIter t h (S n) (W n ω) k) ≤
          normN v₁ + normN v₂ + normN v₃ + normN v₄ := by
        rw [hv1234]
        linarith [normN_add_le ((v₁ + v₂) + v₃) v₄, normN_add_le (v₁ + v₂) v₃,
          normN_add_le v₁ v₂]
      have hsq2 : normN (txIter h (W n ω) k ∅ - ampXIter t h (S n) (W n ω) k) ^ 2 ≤
          4 * (normN v₁ ^ 2 + normN v₂ ^ 2 + normN v₃ ^ 2 + normN v₄ ^ 2) :=
        (pow_le_pow_left₀ (normN_nonneg _) htri2 2).trans four_mul_sum_four_sq_le
      have hsq1 : normN (skMagnetization (W n ω) h -
            skTanh h ∘ ampXIter t h (S n) (W n ω) k) ^ 2 ≤
          3 * normN u₁ ^ 2 + 3 * normN (yIter h (W n ω) k ∅ - txIter h (W n ω) k ∅) ^ 2 +
          12 * (normN v₁ ^ 2 + normN v₂ ^ 2 + normN v₃ ^ 2 + normN v₄ ^ 2) := by
        have h3 := (pow_le_pow_left₀ (normN_nonneg _) htri1 2).trans three_mul_sum_three_sq_le
        nlinarith [hlip_u2, hlip_u3, hsq2]
      have hmul := mul_le_mul_of_nonneg_right hsq1 (hindE_nn ω)
      have hm1 : ∀ x : ℝ, 0 ≤ x → x * indE ω ≤ x := fun x hx ↦
        mul_le_of_le_one_right hx (hindE_le1 ω)
      have ha1 := hm1 (normN u₁ ^ 2) (sq_nonneg _)
      have ha2 := hm1 (normN (yIter h (W n ω) k ∅ - txIter h (W n ω) k ∅) ^ 2) (sq_nonneg _)
      have hb1 := hm1 (normN v₁ ^ 2) (sq_nonneg _)
      have hb2 := hm1 (normN v₂ ^ 2) (sq_nonneg _)
      have hb3 := hm1 (normN v₃ ^ 2) (sq_nonneg _)
      dsimp only [u₁, v₁, v₂, v₃, v₄] at ha1 ha2 hb1 hb2 hb3 hmul ⊢
      linarith
    have hbd_E : ∫ ω, normN (skMagnetization (W n ω) h -
          skTanh h ∘ ampXIter t h (S n) (W n ω) k) ^ 2 * indE ω ∂(P n) ≤
        63 * ε₁ + 12 * (Real.log 2) ^ k := by
      refine (integral_mono hint_main_E hdom_E hpt_E).trans ?_
      rw [integral_add ((hint_vm'.const_mul 3).fun_add (hint_uv'.const_mul 3))
          ((((hint_tc'.fun_add hbd_cc_pair.1).fun_add hbd_cz_pair.1).fun_add hint_zx).const_mul 12),
        integral_add (hint_vm'.const_mul 3) (hint_uv'.const_mul 3),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_add ((hint_tc'.fun_add hbd_cc_pair.1).fun_add hbd_cz_pair.1) hint_zx,
        integral_add (hint_tc'.fun_add hbd_cc_pair.1) hbd_cz_pair.1,
        integral_add hint_tc' hbd_cc_pair.1]
      linarith only [hbd_vm', hbd_uv', hbd_tc', hbd_cc_pair.2, hbd_cz_pair.2, hbd_zx]
    linarith [hsplit_int, hbd_E, hbd_Ec]
  have hcob : Filter.IsCoboundedUnder (fun x1 x2 : ℝ ↦ x1 ≤ x2) atTop (fun n : ℕ ↦
      ∫ ω, normN (skMagnetization (W n ω) h - skTanh h ∘ ampXIter t h (S n) (W n ω) k) ^ 2
        ∂(P n)) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ))
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hlim_le : atTop.limsup (fun n : ℕ ↦
      ∫ ω, normN (skMagnetization (W n ω) h - skTanh h ∘ ampXIter t h (S n) (W n ω) k) ^ 2
        ∂(P n)) ≤ 64 * ε₁ + 12 * (Real.log 2) ^ k :=
    Filter.limsup_le_of_le hcob hev_bound
  have hlim_nn : 0 ≤ atTop.limsup (fun n : ℕ ↦
      ∫ ω, normN (skMagnetization (W n ω) h - skTanh h ∘ ampXIter t h (S n) (W n ω) k) ^ 2
        ∂(P n)) := by
    refine Filter.le_limsup_of_frequently_le
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).frequently ?_
    exact ⟨64 * ε₁ + 12 * (Real.log 2) ^ k, hev_bound⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hlim_nn]
  have hlt_eta : 64 * ε₁ + 12 * (Real.log 2) ^ k < η := by
    dsimp only [ε₁]; linarith
  exact hlim_le.trans_lt hlt_eta

end Papers.arxiv_2604_25535
