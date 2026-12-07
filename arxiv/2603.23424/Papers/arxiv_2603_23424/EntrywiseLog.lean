module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Alekseev, "Spectral Structure of the
   Mixed Hessian of the Dispersionless Toda $τ$-Function", arXiv:2603.23424 (v2),
   https://arxiv.org/abs/2603.23424. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23424.EntrywiseLogParts

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

/-!
# Entrywise Logarithmic Tail Extraction and Hilbert--Schmidt Remainder

This module proves Lemma `\ref{lem:entrywise-log}` (`appendices/app-rankone.tex`) for Oleg
Alekseev, *Spectral Structure of the Mixed Hessian of the Dispersionless Toda $\tau$-Function*
(`arXiv:2603.23424v2`):

* Exact entrywise remainder kernel `remKernel` (`R^{(q)}_{j_1 j_2}(\zeta)`) and limit kernel
  `remKernelLimit` (`(R_*^{(q)})_{j_1 j_2}`).
* Hilbert--Schmidt domination kernel `domKernel`, uniform Hilbert--Schmidt bound on `0 ≤ ζ < ζ_c`,
  operator construction `remOp` (`R^{(q)}(\zeta)`) and `remLimitOp` (`R_*^{(q)}`), convergence
  `‖R^{(q)}(\zeta) - R_*^{(q)}‖_{HS} → 0` and `‖R^{(q)}(\zeta) - R_*^{(q)}‖ → 0` as
  `\zeta \uparrow \zeta_c`, and pointwise asymptotic `\eqref{eq:app-entrywise-log}`.
-/

@[expose] public section

open Filter Topology InnerProductSpace
open scoped ENNReal NNReal BigOperators lp

namespace Papers.arxiv_2603_23424

noncomputable section

/-! ### Exact remainder kernel, limit kernel, and entrywise bounds -/

/-- Exact entrywise remainder kernel
`R^{(q)}_{j_1 j_2}(\zeta) = \widetilde G^{(q)}_{j_1 j_2}(\zeta) - L(\zeta) (K_\eta)_{j_1 j_2}`. -/
def remKernel (s q : ℕ) (β ζ : ℝ) (j₁ j₂ : ℕ) : ℝ :=
  gtildeEntry s q β ζ j₁ j₂ - logSpike s ζ * toeplitzKernel s q β (ζ / zetaC s) j₁ j₂

theorem remKernel_def (s q : ℕ) (β ζ : ℝ) (j₁ j₂ : ℕ) :
    remKernel s q β ζ j₁ j₂ =
      gtildeEntry s q β ζ j₁ j₂ - logSpike s ζ * toeplitzKernel s q β (ζ / zetaC s) j₁ j₂ :=
  rfl

theorem remKernel_symm (s q : ℕ) (β ζ : ℝ) (j₁ j₂ : ℕ) :
    remKernel s q β ζ j₁ j₂ = remKernel s q β ζ j₂ j₁ := by
  rw [remKernel_def, remKernel_def, gtildeEntry_symm, toeplitzKernel_def, toeplitzKernel_def]
  have hab : Int.natAbs ((j₁ : ℤ) - j₂) = Int.natAbs ((j₂ : ℤ) - j₁) := by omega
  rw [hab]; ring

/-- Entrywise limiting remainder `(R_*^{(q)})_{j_1 j_2} = \lim_{\zeta \uparrow \zeta_c}
R^{(q)}_{j_1 j_2}(\zeta)`. -/
def remKernelLimit (s q : ℕ) (β : ℝ) (j₁ j₂ : ℕ) : ℝ :=
  let a := min j₁ j₂
  let b := max j₁ j₂
  (∑ m ∈ Finset.range (logCutoff s q b),
      (gramTerm s q β (zetaC s) a b m - mainLogTerm s q β (zetaC s) a b m)) +
    ∑' m : ℕ, (gramTerm s q β (zetaC s) a b (logCutoff s q b + m) -
      mainLogTerm s q β (zetaC s) a b (logCutoff s q b + m))

theorem remKernelLimit_def (s q : ℕ) (β : ℝ) (j₁ j₂ : ℕ) :
    remKernelLimit s q β j₁ j₂ =
      (∑ m ∈ Finset.range (logCutoff s q (max j₁ j₂)),
          (gramTerm s q β (zetaC s) (min j₁ j₂) (max j₁ j₂) m -
            mainLogTerm s q β (zetaC s) (min j₁ j₂) (max j₁ j₂) m)) +
        ∑' m : ℕ, (gramTerm s q β (zetaC s) (min j₁ j₂) (max j₁ j₂)
            (logCutoff s q (max j₁ j₂) + m) -
          mainLogTerm s q β (zetaC s) (min j₁ j₂) (max j₁ j₂)
            (logCutoff s q (max j₁ j₂) + m)) :=
  rfl

theorem remKernelLimit_symm (s q : ℕ) (β : ℝ) (j₁ j₂ : ℕ) :
    remKernelLimit s q β j₁ j₂ = remKernelLimit s q β j₂ j₁ := by
  simp only [remKernelLimit_def, min_comm j₁ j₂, max_comm j₁ j₂]

private lemma remKernel_eq_split {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) :
    remKernel s q β ζ j₁ j₂ =
      (∑ m ∈ Finset.range (2 * blockIndex s q j₂), gramTerm s q β ζ j₁ j₂ m) +
        (∑ m ∈ Finset.Ico (2 * blockIndex s q j₂) (logCutoff s q j₂), gramTerm s q β ζ j₁ j₂ m) +
        (∑' m : ℕ, (gramTerm s q β ζ j₁ j₂ (logCutoff s q j₂ + m) -
          mainLogTerm s q β ζ j₁ j₂ (logCutoff s q j₂ + m))) -
        (∑ m ∈ Finset.range (logCutoff s q j₂), mainLogTerm s q β ζ j₁ j₂ m) +
        logGapRem s ζ * toeplitzKernel s q β (ζ / zetaC s) j₁ j₂ := by
  let N₀ := logCutoff s q j₂
  have h2p_le : 2 * blockIndex s q j₂ ≤ N₀ := two_mul_le_logCutoff s q j₂
  have hg_sum := summable_gramTerm hs hq hζ0 hζ j₁ j₂ (β := β)
  obtain ⟨hl_sum, hl_eq⟩ := mainLogTerm_hasSum hs hζ0 hζ h12 (q := q) (β := β)
  have hg_split : ∑' m : ℕ, gramTerm s q β ζ j₁ j₂ m =
      (∑ m ∈ Finset.range (2 * blockIndex s q j₂), gramTerm s q β ζ j₁ j₂ m) +
        (∑ m ∈ Finset.Ico (2 * blockIndex s q j₂) N₀, gramTerm s q β ζ j₁ j₂ m) +
        ∑' m : ℕ, gramTerm s q β ζ j₁ j₂ (N₀ + m) := by
    have hs0 := (hg_sum.sum_add_tsum_nat_add N₀).symm
    have hs1 : (∑' m : ℕ, gramTerm s q β ζ j₁ j₂ (m + N₀)) =
        ∑' m : ℕ, gramTerm s q β ζ j₁ j₂ (N₀ + m) :=
      tsum_congr fun m ↦ by rw [Nat.add_comm]
    rw [hs0, hs1, ← Finset.sum_range_add_sum_Ico _ h2p_le]
  have hl_split : ∑' m : ℕ, mainLogTerm s q β ζ j₁ j₂ m =
      (∑ m ∈ Finset.range N₀, mainLogTerm s q β ζ j₁ j₂ m) +
        ∑' m : ℕ, mainLogTerm s q β ζ j₁ j₂ (N₀ + m) := by
    have hs0 := (hl_sum.sum_add_tsum_nat_add N₀).symm
    have hs1 : (∑' m : ℕ, mainLogTerm s q β ζ j₁ j₂ (m + N₀)) =
        ∑' m : ℕ, mainLogTerm s q β ζ j₁ j₂ (N₀ + m) :=
      tsum_congr fun m ↦ by rw [Nat.add_comm]
    rw [hs0, hs1]
  have hg_tail : Summable fun m : ℕ ↦ gramTerm s q β ζ j₁ j₂ (N₀ + m) :=
    ((summable_nat_add_iff N₀).mpr hg_sum).congr fun m ↦ by rw [Nat.add_comm]
  have hl_tail : Summable fun m : ℕ ↦ mainLogTerm s q β ζ j₁ j₂ (N₀ + m) :=
    ((summable_nat_add_iff N₀).mpr hl_sum).congr fun m ↦ by rw [Nat.add_comm]
  rw [remKernel_def, gtildeEntry_eq_tsum hs hq j₁ j₂ h12, hg_split]
  have hlog : logSpike s ζ * toeplitzKernel s q β (ζ / zetaC s) j₁ j₂ =
      (∑' m : ℕ, mainLogTerm s q β ζ j₁ j₂ m) -
        logGapRem s ζ * toeplitzKernel s q β (ζ / zetaC s) j₁ j₂ := by
    rw [hl_eq]; ring
  rw [hlog, hl_split, hg_tail.tsum_sub hl_tail]
  ring

private lemma remKernel_ord_bound {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} :
    ∃ C_dom > 0, ∀ {ζ : ℝ}, 0 ≤ ζ → ζ < zetaC s → ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ →
      |remKernel s q β ζ j₁ j₂| ≤ C_dom * weightedSpikeVecCoeff s q β j₁ *
        weightedSpikeVecCoeff s q β j₂ * (1 + Real.log (blockIndex s q j₂ : ℝ)) := by
  obtain ⟨C_tail, hC_tail, htail_bd⟩ := tailPart_summable_and_bound hs hq (s := s) (q := q) (β := β)
  obtain ⟨C_mh, hC_mh, hmh_bd⟩ := mid_harm_bound hs hq (s := s) (q := q) (β := β)
  obtain ⟨C_init, hC_init, hinit_bd⟩ := initPart_bound hs hq (s := s) (q := q) (β := β)
  let C_dom : ℝ := C_init + C_mh + C_tail + 1
  refine ⟨C_dom, by positivity, fun {ζ} hζ0 hζ {j₁ j₂} h12 ↦ ?_⟩
  have heq := remKernel_eq_split hs hq hζ0 hζ h12 (β := β)
  have htail := (htail_bd hζ0 hζ.le h12).2
  have hmh := hmh_bd hζ0 hζ.le h12
  have hinit := hinit_bd hζ0 hζ.le h12
  have hd1 := weightedSpikeVecCoeff_pos hs hq β j₁
  have hd2 := weightedSpikeVecCoeff_pos hs hq β j₂
  have ⟨hη0, hη1⟩ := eta_nonneg_le_one hs hζ0 hζ.le
  have hrem : |logGapRem s ζ * toeplitzKernel s q β (ζ / zetaC s) j₁ j₂| ≤
      weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ := by
    rw [abs_mul, toeplitzKernel_def, abs_mul, abs_mul, abs_pow, abs_of_nonneg hη0,
      abs_of_pos hd1, abs_of_pos hd2]
    have hgap := abs_logGapRem_le_one hs hζ0 hζ
    have hpow : (ζ / zetaC s) ^ Int.natAbs ((j₁ : ℤ) - j₂) ≤ 1 := pow_le_one₀ hη0 hη1
    calc
      |logGapRem s ζ| * ((ζ / zetaC s) ^ Int.natAbs ((j₁ : ℤ) - j₂) *
          weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂)
        ≤ 1 * (1 * weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂) := by
          have : 0 ≤ weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ := by
            positivity
          gcongr
      _ = weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ := by ring
  have hS_init_nn : 0 ≤ ∑ m ∈ Finset.range (2 * blockIndex s q j₂), gramTerm s q β ζ j₁ j₂ m :=
    Finset.sum_nonneg fun m _ ↦ gramTerm_nonneg hs hq hζ0 j₁ j₂ m
  have hS_mid_nn : 0 ≤ ∑ m ∈ Finset.Ico (2 * blockIndex s q j₂) (logCutoff s q j₂),
      gramTerm s q β ζ j₁ j₂ m :=
    Finset.sum_nonneg fun m _ ↦ gramTerm_nonneg hs hq hζ0 j₁ j₂ m
  have hS_harm_nn : 0 ≤ ∑ m ∈ Finset.range (logCutoff s q j₂), mainLogTerm s q β ζ j₁ j₂ m :=
    Finset.sum_nonneg fun m _ ↦ by
      rw [mainLogTerm_def]
      have : 0 ≤ weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ := by
        positivity
      positivity
  have hlog_ge1 : 1 ≤ 1 + Real.log (blockIndex s q j₂ : ℝ) := by
    have : (1 : ℝ) ≤ (blockIndex s q j₂ : ℝ) := by exact_mod_cast blockIndex_pos s hq j₂
    linarith [Real.log_nonneg this]
  have habs_mid_harm :
      |(∑ m ∈ Finset.Ico (2 * blockIndex s q j₂) (logCutoff s q j₂), gramTerm s q β ζ j₁ j₂ m) -
          (∑ m ∈ Finset.range (logCutoff s q j₂), mainLogTerm s q β ζ j₁ j₂ m)| ≤
        (∑ m ∈ Finset.Ico (2 * blockIndex s q j₂) (logCutoff s q j₂), gramTerm s q β ζ j₁ j₂ m) +
          (∑ m ∈ Finset.range (logCutoff s q j₂), mainLogTerm s q β ζ j₁ j₂ m) :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have htri : |remKernel s q β ζ j₁ j₂| ≤
      (∑ m ∈ Finset.range (2 * blockIndex s q j₂), gramTerm s q β ζ j₁ j₂ m) +
      ((∑ m ∈ Finset.Ico (2 * blockIndex s q j₂) (logCutoff s q j₂), gramTerm s q β ζ j₁ j₂ m) +
        (∑ m ∈ Finset.range (logCutoff s q j₂), mainLogTerm s q β ζ j₁ j₂ m)) +
      |∑' m : ℕ, (gramTerm s q β ζ j₁ j₂ (logCutoff s q j₂ + m) -
        mainLogTerm s q β ζ j₁ j₂ (logCutoff s q j₂ + m))| +
      |logGapRem s ζ * toeplitzKernel s q β (ζ / zetaC s) j₁ j₂| := by
    rw [heq]
    have hsplit_eq :
        (∑ m ∈ Finset.range (2 * blockIndex s q j₂), gramTerm s q β ζ j₁ j₂ m) +
          (∑ m ∈ Finset.Ico (2 * blockIndex s q j₂) (logCutoff s q j₂),
            gramTerm s q β ζ j₁ j₂ m) +
          (∑' m : ℕ, (gramTerm s q β ζ j₁ j₂ (logCutoff s q j₂ + m) -
            mainLogTerm s q β ζ j₁ j₂ (logCutoff s q j₂ + m))) -
          (∑ m ∈ Finset.range (logCutoff s q j₂), mainLogTerm s q β ζ j₁ j₂ m) +
          logGapRem s ζ * toeplitzKernel s q β (ζ / zetaC s) j₁ j₂ =
        (∑ m ∈ Finset.range (2 * blockIndex s q j₂), gramTerm s q β ζ j₁ j₂ m) +
          ((∑ m ∈ Finset.Ico (2 * blockIndex s q j₂) (logCutoff s q j₂),
              gramTerm s q β ζ j₁ j₂ m) -
            (∑ m ∈ Finset.range (logCutoff s q j₂), mainLogTerm s q β ζ j₁ j₂ m)) +
          (∑' m : ℕ, (gramTerm s q β ζ j₁ j₂ (logCutoff s q j₂ + m) -
            mainLogTerm s q β ζ j₁ j₂ (logCutoff s q j₂ + m))) +
          logGapRem s ζ * toeplitzKernel s q β (ζ / zetaC s) j₁ j₂ := by ring
    rw [hsplit_eq]
    have t1 := abs_add_le
      ((∑ m ∈ Finset.range (2 * blockIndex s q j₂), gramTerm s q β ζ j₁ j₂ m) +
        ((∑ m ∈ Finset.Ico (2 * blockIndex s q j₂) (logCutoff s q j₂),
            gramTerm s q β ζ j₁ j₂ m) -
          (∑ m ∈ Finset.range (logCutoff s q j₂), mainLogTerm s q β ζ j₁ j₂ m)) +
        (∑' m : ℕ, (gramTerm s q β ζ j₁ j₂ (logCutoff s q j₂ + m) -
          mainLogTerm s q β ζ j₁ j₂ (logCutoff s q j₂ + m))))
      (logGapRem s ζ * toeplitzKernel s q β (ζ / zetaC s) j₁ j₂)
    have t2 := abs_add_le
      ((∑ m ∈ Finset.range (2 * blockIndex s q j₂), gramTerm s q β ζ j₁ j₂ m) +
        ((∑ m ∈ Finset.Ico (2 * blockIndex s q j₂) (logCutoff s q j₂),
            gramTerm s q β ζ j₁ j₂ m) -
          (∑ m ∈ Finset.range (logCutoff s q j₂), mainLogTerm s q β ζ j₁ j₂ m)))
      (∑' m : ℕ, (gramTerm s q β ζ j₁ j₂ (logCutoff s q j₂ + m) -
        mainLogTerm s q β ζ j₁ j₂ (logCutoff s q j₂ + m)))
    have t3 := abs_add_le
      (∑ m ∈ Finset.range (2 * blockIndex s q j₂), gramTerm s q β ζ j₁ j₂ m)
      ((∑ m ∈ Finset.Ico (2 * blockIndex s q j₂) (logCutoff s q j₂), gramTerm s q β ζ j₁ j₂ m) -
        (∑ m ∈ Finset.range (logCutoff s q j₂), mainLogTerm s q β ζ j₁ j₂ m))
    rw [abs_of_nonneg hS_init_nn] at t3
    linarith
  have hd12_nn : 0 ≤ weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ := by
    positivity
  calc
    |remKernel s q β ζ j₁ j₂|
      ≤ C_init * weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ +
          C_mh * weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ *
            (1 + Real.log (blockIndex s q j₂ : ℝ)) +
          C_tail * weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ +
          weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ := by linarith
    _ ≤ (C_init + C_mh + C_tail + 1) * weightedSpikeVecCoeff s q β j₁ *
          weightedSpikeVecCoeff s q β j₂ * (1 + Real.log (blockIndex s q j₂ : ℝ)) := by
        have hA : C_init * (weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂) ≤
            C_init * (weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂) *
              (1 + Real.log (blockIndex s q j₂ : ℝ)) :=
          le_mul_of_one_le_right (mul_nonneg hC_init.le hd12_nn) hlog_ge1
        have hB : C_tail * (weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂) ≤
            C_tail * (weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂) *
              (1 + Real.log (blockIndex s q j₂ : ℝ)) :=
          le_mul_of_one_le_right (mul_nonneg hC_tail.le hd12_nn) hlog_ge1
        have hC : (weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂) ≤
            (weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂) *
              (1 + Real.log (blockIndex s q j₂ : ℝ)) :=
          le_mul_of_one_le_right hd12_nn hlog_ge1
        linarith

/-! ### Hilbert--Schmidt domination kernel and `remOp` / `remLimitOp` -/

private lemma summable_weightedSpike_mul_one_add_log_sq {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q)
    {β : ℝ} (hβ : 0 < β) :
    Summable fun j : ℕ ↦
      (weightedSpikeVecCoeff s q β j * (1 + Real.log (blockIndex s q j : ℝ))) ^ 2 := by
  have hbase := summable_rpow_mul_weightedSpikeVecCoeff_sq hs hq hβ hβ.le le_rfl
  let K : ℝ := (1 + 2 / β) ^ 2 * ((q + s : ℕ) : ℝ) ^ β
  refine (hbase.mul_left K).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun j ↦ ?_
  have hp_pos : (0 : ℝ) < (blockIndex s q j : ℝ) := Nat.cast_pos.mpr (blockIndex_pos s hq j)
  have hlog : Real.log (blockIndex s q j : ℝ) ≤
      (blockIndex s q j : ℝ) ^ (β / 2) / (β / 2) :=
    Real.log_le_rpow_div hp_pos.le (by positivity)
  have h1 : (1 : ℝ) ≤ (blockIndex s q j : ℝ) ^ (β / 2) :=
    Real.one_le_rpow (by exact_mod_cast blockIndex_pos s hq j) (by positivity)
  have hsum : 1 + Real.log (blockIndex s q j : ℝ) ≤
      (1 + 2 / β) * (blockIndex s q j : ℝ) ^ (β / 2) := by
    have heq : (blockIndex s q j : ℝ) ^ (β / 2) / (β / 2) =
        (2 / β) * (blockIndex s q j : ℝ) ^ (β / 2) := by ring
    linarith
  have hp_le : (blockIndex s q j : ℝ) ≤ ((q + s : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
    rw [blockIndex_def]; push_cast; nlinarith
  have hrpow : (blockIndex s q j : ℝ) ^ (β / 2) ≤
      ((q + s : ℕ) : ℝ) ^ (β / 2) * ((j + 1 : ℕ) : ℝ) ^ (β / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow hp_pos.le hp_le (by positivity)
  have hsq : (1 + Real.log (blockIndex s q j : ℝ)) ^ 2 ≤ K * ((j + 1 : ℕ) : ℝ) ^ β := by
    have h1' : 1 + Real.log (blockIndex s q j : ℝ) ≤
        ((1 + 2 / β) * ((q + s : ℕ) : ℝ) ^ (β / 2)) * ((j + 1 : ℕ) : ℝ) ^ (β / 2) := by
      calc
        1 + Real.log (blockIndex s q j : ℝ)
          ≤ (1 + 2 / β) * (blockIndex s q j : ℝ) ^ (β / 2) := hsum
        _ ≤ (1 + 2 / β) * (((q + s : ℕ) : ℝ) ^ (β / 2) * ((j + 1 : ℕ) : ℝ) ^ (β / 2)) := by
          gcongr
        _ = ((1 + 2 / β) * ((q + s : ℕ) : ℝ) ^ (β / 2)) * ((j + 1 : ℕ) : ℝ) ^ (β / 2) := by
          ring
    have hnn : 0 ≤ 1 + Real.log (blockIndex s q j : ℝ) := by
      have : (1 : ℝ) ≤ (blockIndex s q j : ℝ) := by exact_mod_cast blockIndex_pos s hq j
      linarith [Real.log_nonneg this]
    have hsq1 := pow_le_pow_left₀ hnn h1' 2
    have hq_sq : (((q + s : ℕ) : ℝ) ^ (β / 2)) ^ 2 = ((q + s : ℕ) : ℝ) ^ β := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; ring
    have hj_sq : (((j + 1 : ℕ) : ℝ) ^ (β / 2)) ^ 2 = ((j + 1 : ℕ) : ℝ) ^ β := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; ring
    rw [mul_pow, mul_pow, hq_sq, hj_sq] at hsq1
    exact hsq1.trans_eq (by dsimp only [K])
  rw [mul_pow]
  calc
    weightedSpikeVecCoeff s q β j ^ 2 * (1 + Real.log (blockIndex s q j : ℝ)) ^ 2
      ≤ weightedSpikeVecCoeff s q β j ^ 2 * (K * ((j + 1 : ℕ) : ℝ) ^ β) := by gcongr
    _ = K * (((j + 1 : ℕ) : ℝ) ^ β * weightedSpikeVecCoeff s q β j ^ 2) := by ring

private def domKernel (s q : ℕ) (β C_dom : ℝ) (j₁ j₂ : ℕ) : ℝ :=
  C_dom * weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ *
    (1 + Real.log (blockIndex s q j₁ : ℝ) + Real.log (blockIndex s q j₂ : ℝ))

private lemma domKernel_sq_le {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β C_dom : ℝ}
    (hC : 0 ≤ C_dom) (j₁ j₂ : ℕ) :
    domKernel s q β C_dom j₁ j₂ ^ 2 ≤ 2 * C_dom ^ 2 *
      ((weightedSpikeVecCoeff s q β j₁ * (1 + Real.log (blockIndex s q j₁ : ℝ))) ^ 2 *
          weightedSpikeVecCoeff s q β j₂ ^ 2 +
        weightedSpikeVecCoeff s q β j₁ ^ 2 *
          (weightedSpikeVecCoeff s q β j₂ * (1 + Real.log (blockIndex s q j₂ : ℝ))) ^ 2) := by
  have hlog1 : 0 ≤ Real.log (blockIndex s q j₁ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast blockIndex_pos s hq j₁)
  have hlog2 : 0 ≤ Real.log (blockIndex s q j₂ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast blockIndex_pos s hq j₂)
  have hd1 := (weightedSpikeVecCoeff_pos hs hq β j₁).le
  have hd2 := (weightedSpikeVecCoeff_pos hs hq β j₂).le
  have hdom_nn : 0 ≤ C_dom * weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ *
      (1 + Real.log (blockIndex s q j₁ : ℝ) + Real.log (blockIndex s q j₂ : ℝ)) := by
    positivity
  have hsum_le : 1 + Real.log (blockIndex s q j₁ : ℝ) + Real.log (blockIndex s q j₂ : ℝ) ≤
      (1 + Real.log (blockIndex s q j₁ : ℝ)) + (1 + Real.log (blockIndex s q j₂ : ℝ)) := by
    linarith
  dsimp only [domKernel]
  calc
    (C_dom * weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ *
        (1 + Real.log (blockIndex s q j₁ : ℝ) + Real.log (blockIndex s q j₂ : ℝ))) ^ 2
      ≤ (C_dom * weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ *
          ((1 + Real.log (blockIndex s q j₁ : ℝ)) +
            (1 + Real.log (blockIndex s q j₂ : ℝ)))) ^ 2 := by
        refine pow_le_pow_left₀ hdom_nn ?_ 2
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = C_dom ^ 2 * (weightedSpikeVecCoeff s q β j₁ * (1 + Real.log (blockIndex s q j₁ : ℝ)) *
          weightedSpikeVecCoeff s q β j₂ +
        weightedSpikeVecCoeff s q β j₁ *
          (weightedSpikeVecCoeff s q β j₂ * (1 + Real.log (blockIndex s q j₂ : ℝ)))) ^ 2 := by
        ring
    _ ≤ 2 * C_dom ^ 2 *
          ((weightedSpikeVecCoeff s q β j₁ * (1 + Real.log (blockIndex s q j₁ : ℝ))) ^ 2 *
              weightedSpikeVecCoeff s q β j₂ ^ 2 +
            weightedSpikeVecCoeff s q β j₁ ^ 2 *
              (weightedSpikeVecCoeff s q β j₂ * (1 + Real.log (blockIndex s q j₂ : ℝ))) ^ 2) := by
        have hsq : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := fun u v ↦ by
          nlinarith [sq_nonneg (u - v)]
        have h := hsq (weightedSpikeVecCoeff s q β j₁ * (1 + Real.log (blockIndex s q j₁ : ℝ)) *
            weightedSpikeVecCoeff s q β j₂)
          (weightedSpikeVecCoeff s q β j₁ *
            (weightedSpikeVecCoeff s q β j₂ * (1 + Real.log (blockIndex s q j₂ : ℝ))))
        nlinarith [sq_nonneg C_dom]

private lemma domKernel_col_summable {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β C_dom : ℝ}
    (hβ : 0 < β) (hC : 0 ≤ C_dom) (j₂ : ℕ) :
    Summable fun j₁ : ℕ ↦ domKernel s q β C_dom j₁ j₂ ^ 2 := by
  have h1 := summable_weightedSpike_mul_one_add_log_sq hs hq hβ
  have h2 := summable_weightedSpikeVecCoeff_sq hs hq hβ
  have hsum : Summable fun j₁ : ℕ ↦ 2 * C_dom ^ 2 *
      ((weightedSpikeVecCoeff s q β j₁ * (1 + Real.log (blockIndex s q j₁ : ℝ))) ^ 2 *
          weightedSpikeVecCoeff s q β j₂ ^ 2 +
        weightedSpikeVecCoeff s q β j₁ ^ 2 *
          (weightedSpikeVecCoeff s q β j₂ * (1 + Real.log (blockIndex s q j₂ : ℝ))) ^ 2) :=
    ((h1.mul_right _).add (h2.mul_right _)).mul_left (2 * C_dom ^ 2)
  exact hsum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j₁ ↦ domKernel_sq_le hs hq hC j₁ j₂)

private lemma domKernel_row_summable {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β C_dom : ℝ}
    (hβ : 0 < β) (hC : 0 ≤ C_dom) :
    Summable fun j₂ : ℕ ↦ ∑' j₁ : ℕ, domKernel s q β C_dom j₁ j₂ ^ 2 := by
  have h1 := summable_weightedSpike_mul_one_add_log_sq hs hq hβ
  have h2 := summable_weightedSpikeVecCoeff_sq hs hq hβ
  let S₁ : ℝ := ∑' j₁ : ℕ,
    (weightedSpikeVecCoeff s q β j₁ * (1 + Real.log (blockIndex s q j₁ : ℝ))) ^ 2
  let S₀ : ℝ := ∑' j₁ : ℕ, weightedSpikeVecCoeff s q β j₁ ^ 2
  have hsum : Summable fun j₂ : ℕ ↦ 2 * C_dom ^ 2 *
      (S₁ * weightedSpikeVecCoeff s q β j₂ ^ 2 +
        S₀ * (weightedSpikeVecCoeff s q β j₂ * (1 + Real.log (blockIndex s q j₂ : ℝ))) ^ 2) :=
    ((h2.mul_left S₁).add (h1.mul_left S₀)).mul_left (2 * C_dom ^ 2)
  refine hsum.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) fun j₂ ↦ ?_
  have hcol := domKernel_col_summable hs hq hβ hC (C_dom := C_dom) j₂
  have hA : Summable fun j₁ : ℕ ↦
      (weightedSpikeVecCoeff s q β j₁ * (1 + Real.log (blockIndex s q j₁ : ℝ))) ^ 2 *
        weightedSpikeVecCoeff s q β j₂ ^ 2 := h1.mul_right _
  have hB : Summable fun j₁ : ℕ ↦
      weightedSpikeVecCoeff s q β j₁ ^ 2 *
        (weightedSpikeVecCoeff s q β j₂ * (1 + Real.log (blockIndex s q j₂ : ℝ))) ^ 2 :=
    h2.mul_right _
  have hrhs := (hA.add hB).mul_left (2 * C_dom ^ 2)
  calc
    ∑' j₁ : ℕ, domKernel s q β C_dom j₁ j₂ ^ 2
      ≤ ∑' j₁ : ℕ, 2 * C_dom ^ 2 *
          ((weightedSpikeVecCoeff s q β j₁ * (1 + Real.log (blockIndex s q j₁ : ℝ))) ^ 2 *
              weightedSpikeVecCoeff s q β j₂ ^ 2 +
            weightedSpikeVecCoeff s q β j₁ ^ 2 *
              (weightedSpikeVecCoeff s q β j₂ * (1 + Real.log (blockIndex s q j₂ : ℝ))) ^ 2) :=
        hcol.tsum_le_tsum (fun j₁ ↦ domKernel_sq_le hs hq hC j₁ j₂) hrhs
    _ = 2 * C_dom ^ 2 *
          (S₁ * weightedSpikeVecCoeff s q β j₂ ^ 2 +
            S₀ * (weightedSpikeVecCoeff s q β j₂ *
              (1 + Real.log (blockIndex s q j₂ : ℝ))) ^ 2) := by
        rw [tsum_mul_left, hA.tsum_add hB, tsum_mul_right, tsum_mul_right]

private lemma remKernel_dom {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} :
    ∃ C_dom > 0, ∀ {ζ : ℝ}, 0 ≤ ζ → ζ < zetaC s → ∀ j₁ j₂ : ℕ,
      |remKernel s q β ζ j₁ j₂| ≤ domKernel s q β C_dom j₁ j₂ := by
  obtain ⟨C_dom, hC_dom, hord⟩ := remKernel_ord_bound hs hq (s := s) (q := q) (β := β)
  refine ⟨C_dom, hC_dom, fun {ζ} hζ0 hζ j₁ j₂ ↦ ?_⟩
  have hlog1 : 0 ≤ Real.log (blockIndex s q j₁ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast blockIndex_pos s hq j₁)
  have hlog2 : 0 ≤ Real.log (blockIndex s q j₂ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast blockIndex_pos s hq j₂)
  have hd1 := (weightedSpikeVecCoeff_pos hs hq β j₁).le
  have hd2 := (weightedSpikeVecCoeff_pos hs hq β j₂).le
  rcases le_or_gt j₁ j₂ with h12 | h21
  · calc
      |remKernel s q β ζ j₁ j₂|
        ≤ C_dom * weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ *
            (1 + Real.log (blockIndex s q j₂ : ℝ)) := hord hζ0 hζ h12
      _ ≤ domKernel s q β C_dom j₁ j₂ := by
          dsimp only [domKernel]
          have : 0 ≤ C_dom * weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ := by
            positivity
          exact mul_le_mul_of_nonneg_left (by linarith) this
  · rw [remKernel_symm]
    calc
      |remKernel s q β ζ j₂ j₁|
        ≤ C_dom * weightedSpikeVecCoeff s q β j₂ * weightedSpikeVecCoeff s q β j₁ *
            (1 + Real.log (blockIndex s q j₁ : ℝ)) := hord hζ0 hζ h21.le
      _ ≤ domKernel s q β C_dom j₁ j₂ := by
          dsimp only [domKernel]
          have : 0 ≤ C_dom * weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ := by
            positivity
          have heq_lhs : C_dom * weightedSpikeVecCoeff s q β j₂ *
              weightedSpikeVecCoeff s q β j₁ * (1 + Real.log (blockIndex s q j₁ : ℝ)) =
              C_dom * weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ *
                (1 + Real.log (blockIndex s q j₁ : ℝ)) := by ring
          rw [heq_lhs]
          exact mul_le_mul_of_nonneg_left (by linarith) this

private lemma tendsto_remKernel_pointwise {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ}
    (j₁ j₂ : ℕ) :
    Tendsto (fun ζ : ℝ ↦ remKernel s q β ζ j₁ j₂) (𝓝[<] zetaC s)
      (𝓝 (remKernelLimit s q β j₁ j₂)) := by
  have hzc : 0 < zetaC s := zetaC_pos hs
  have hmem : Set.Ioo (0 : ℝ) (zetaC s) ∈ 𝓝[<] zetaC s :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hzc)) self_mem_nhdsWithin
  suffices hord : ∀ a b : ℕ, a ≤ b →
      Tendsto (fun ζ : ℝ ↦ remKernel s q β ζ a b) (𝓝[<] zetaC s)
        (𝓝 ((∑ m ∈ Finset.range (logCutoff s q b),
            (gramTerm s q β (zetaC s) a b m - mainLogTerm s q β (zetaC s) a b m)) +
          ∑' m : ℕ, (gramTerm s q β (zetaC s) a b (logCutoff s q b + m) -
            mainLogTerm s q β (zetaC s) a b (logCutoff s q b + m)))) by
    rcases le_or_gt j₁ j₂ with h12 | h21
    · simpa only [remKernelLimit_def, min_eq_left h12, max_eq_right h12] using hord j₁ j₂ h12
    · simpa only [remKernelLimit_def, min_eq_right h21.le, max_eq_left h21.le,
        remKernel_symm s q β _ j₁ j₂] using hord j₂ j₁ h21.le
  intro a b hab
  obtain ⟨K_tail, _hK_tail, htail_bd⟩ := tail_diff_bound hs hq (s := s) (q := q) (β := β)
  let N₀ := logCutoff s q b
  let p₂ := blockIndex s q b
  have hN_ge2 : 2 ≤ N₀ := two_le_logCutoff hq b
  have hfin : Tendsto (fun ζ : ℝ ↦
      ∑ m ∈ Finset.range N₀, (gramTerm s q β ζ a b m - mainLogTerm s q β ζ a b m))
      (𝓝[<] zetaC s)
      (𝓝 (∑ m ∈ Finset.range N₀,
        (gramTerm s q β (zetaC s) a b m - mainLogTerm s q β (zetaC s) a b m))) := by
    have hcont : Continuous fun ζ : ℝ ↦
        ∑ m ∈ Finset.range N₀, (gramTerm s q β ζ a b m - mainLogTerm s q β ζ a b m) := by
      simp only [gramTerm_def, mainLogTerm_def]
      fun_prop
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htail_lim : Tendsto (fun ζ : ℝ ↦
      ∑' m : ℕ, (gramTerm s q β ζ a b (N₀ + m) - mainLogTerm s q β ζ a b (N₀ + m)))
      (𝓝[<] zetaC s)
      (𝓝 (∑' m : ℕ, (gramTerm s q β (zetaC s) a b (N₀ + m) -
        mainLogTerm s q β (zetaC s) a b (N₀ + m)))) := by
    have hsum1 := (telescoping_inv_mul_tail (by omega : 1 ≤ N₀)).summable
    have hsum2 := (inv_nat_sq_tail_summable_and_tsum hN_ge2).1
    let d12 := weightedSpikeVecCoeff s q β a * weightedSpikeVecCoeff s q β b
    have hd12 : 0 ≤ d12 := mul_nonneg (weightedSpikeVecCoeff_pos hs hq β a).le
      (weightedSpikeVecCoeff_pos hs hq β b).le
    let dom : ℕ → ℝ := fun m ↦ d12 * (1 / (((N₀ + m : ℕ) : ℝ) * ((N₀ + m + 1 : ℕ) : ℝ)) +
      K_tail * (p₂ : ℝ) ^ 2 / ((N₀ + m : ℕ) : ℝ) ^ 2)
    have hdom_sum : Summable dom :=
      (hsum1.add ((hsum2.mul_left (K_tail * (p₂ : ℝ) ^ 2)).congr fun m ↦ by ring)).mul_left d12
    refine tendsto_tsum_of_dominated_convergence hdom_sum (fun m ↦ ?_) ?_
    · have hcont : Continuous fun ζ : ℝ ↦
          gramTerm s q β ζ a b (N₀ + m) - mainLogTerm s q β ζ a b (N₀ + m) := by
        refine Continuous.sub ?_ ?_
        · simp only [gramTerm_def]; fun_prop
        · simp only [mainLogTerm_def]; fun_prop
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [hmem] with ζ ⟨hζ0, hζ⟩ m
      rw [Real.norm_eq_abs]
      have hb := htail_bd hζ0.le hζ.le hab (Nat.le_add_right N₀ m)
      simpa only [dom, d12, p₂, N₀, Nat.cast_add, Nat.add_assoc] using hb
  have hrem_lim : Tendsto (fun ζ : ℝ ↦
      logGapRem s ζ * toeplitzKernel s q β (ζ / zetaC s) a b) (𝓝[<] zetaC s) (𝓝 0) := by
    have hK_lim : Tendsto (fun ζ : ℝ ↦ toeplitzKernel s q β (ζ / zetaC s) a b)
        (𝓝[<] zetaC s) (𝓝 (toeplitzKernel s q β 1 a b)) := by
      have hcont : Continuous fun ζ : ℝ ↦ toeplitzKernel s q β (ζ / zetaC s) a b := by
        simp only [toeplitzKernel_def]; fun_prop
      have hev : Tendsto (fun ζ : ℝ ↦ toeplitzKernel s q β (ζ / zetaC s) a b)
          (𝓝 (zetaC s)) (𝓝 (toeplitzKernel s q β 1 a b)) := by
        have hval : toeplitzKernel s q β (zetaC s / zetaC s) a b =
            toeplitzKernel s q β 1 a b := by rw [div_self hzc.ne']
        simpa [hval] using hcont.continuousAt.tendsto (x := zetaC s)
      exact hev.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using (tendsto_logGapRem_zero hs).mul hK_lim
  have htot := (hfin.add htail_lim).add hrem_lim
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [hmem] with ζ ⟨hζ0, hζ⟩
  have h2p_le : 2 * blockIndex s q b ≤ N₀ := two_mul_le_logCutoff s q b
  have hsub :
      (∑ m ∈ Finset.range N₀, (gramTerm s q β ζ a b m - mainLogTerm s q β ζ a b m)) =
        ((∑ m ∈ Finset.range (2 * blockIndex s q b), gramTerm s q β ζ a b m) +
          ∑ m ∈ Finset.Ico (2 * blockIndex s q b) N₀, gramTerm s q β ζ a b m) -
          ∑ m ∈ Finset.range N₀, mainLogTerm s q β ζ a b m := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_add_sum_Ico _ h2p_le]
  rw [hsub, remKernel_eq_split hs hq hζ0.le hζ hab]
  ring

theorem remKernel_col_summable {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) (j₂ : ℕ) :
    Summable fun j₁ : ℕ ↦ remKernel s q β ζ j₁ j₂ ^ 2 := by
  obtain ⟨C_dom, hC_dom, hdom⟩ := remKernel_dom hs hq (s := s) (q := q) (β := β)
  refine (domKernel_col_summable hs hq hβ hC_dom.le (C_dom := C_dom) j₂).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) fun j₁ ↦ ?_
  rw [← sq_abs (remKernel s q β ζ j₁ j₂)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hdom hζ0 hζ j₁ j₂) 2

theorem remKernel_row_summable {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) :
    Summable fun j₂ : ℕ ↦ ∑' j₁ : ℕ, remKernel s q β ζ j₁ j₂ ^ 2 := by
  obtain ⟨C_dom, hC_dom, hdom⟩ := remKernel_dom hs hq (s := s) (q := q) (β := β)
  refine (domKernel_row_summable hs hq hβ hC_dom.le (C_dom := C_dom)).of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) fun j₂ ↦ ?_
  refine (remKernel_col_summable hs hq hβ hζ0 hζ j₂).tsum_le_tsum (fun j₁ ↦ ?_)
    (domKernel_col_summable hs hq hβ hC_dom.le (C_dom := C_dom) j₂)
  rw [← sq_abs (remKernel s q β ζ j₁ j₂)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hdom hζ0 hζ j₁ j₂) 2

private lemma remKernelLimit_dom {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} :
    ∃ C_dom > 0, ∀ j₁ j₂ : ℕ,
      |remKernelLimit s q β j₁ j₂| ≤ domKernel s q β C_dom j₁ j₂ := by
  obtain ⟨C_dom, hC_dom, hdom⟩ := remKernel_dom hs hq (s := s) (q := q) (β := β)
  refine ⟨C_dom, hC_dom, fun j₁ j₂ ↦ ?_⟩
  have hlim := (tendsto_remKernel_pointwise hs hq j₁ j₂ (β := β)).abs
  have hzc : 0 < zetaC s := zetaC_pos hs
  have hmem : Set.Ioo (0 : ℝ) (zetaC s) ∈ 𝓝[<] zetaC s :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hzc)) self_mem_nhdsWithin
  exact le_of_tendsto hlim (by
    filter_upwards [hmem] with ζ ⟨hζ0, hζ⟩
    exact hdom hζ0.le hζ j₁ j₂)

theorem remKernelLimit_col_summable {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ}
    (hβ : 0 < β) (j₂ : ℕ) :
    Summable fun j₁ : ℕ ↦ remKernelLimit s q β j₁ j₂ ^ 2 := by
  obtain ⟨C_dom, hC_dom, hdom⟩ := remKernelLimit_dom hs hq (s := s) (q := q) (β := β)
  refine (domKernel_col_summable hs hq hβ hC_dom.le (C_dom := C_dom) j₂).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) fun j₁ ↦ ?_
  rw [← sq_abs (remKernelLimit s q β j₁ j₂)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hdom j₁ j₂) 2

theorem remKernelLimit_row_summable {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ}
    (hβ : 0 < β) :
    Summable fun j₂ : ℕ ↦ ∑' j₁ : ℕ, remKernelLimit s q β j₁ j₂ ^ 2 := by
  obtain ⟨C_dom, hC_dom, hdom⟩ := remKernelLimit_dom hs hq (s := s) (q := q) (β := β)
  refine (domKernel_row_summable hs hq hβ hC_dom.le (C_dom := C_dom)).of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) fun j₂ ↦ ?_
  refine (remKernelLimit_col_summable hs hq hβ j₂).tsum_le_tsum (fun j₁ ↦ ?_)
    (domKernel_col_summable hs hq hβ hC_dom.le (C_dom := C_dom) j₂)
  rw [← sq_abs (remKernelLimit s q β j₁ j₂)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hdom j₁ j₂) 2

/-- Hilbert--Schmidt remainder operator `R^{(q)}(\zeta) := \widetilde G^{(q)}(\zeta) -
L(\zeta) K_\eta` (`\label{lem:entrywise-log}`). -/
def remOp (s q : ℕ) (β ζ : ℝ) : L2Nat →L[ℂ] L2Nat :=
  weightedGramOp s q β ζ - ((logSpike s ζ : ℝ) : ℂ) • toeplitzKernelOp s q β (ζ / zetaC s)

theorem remOp_def (s q : ℕ) (β ζ : ℝ) :
    remOp s q β ζ =
      weightedGramOp s q β ζ -
        ((logSpike s ζ : ℝ) : ℂ) • toeplitzKernelOp s q β (ζ / zetaC s) :=
  rfl

/-- Limiting Hilbert--Schmidt remainder operator `R_*^{(q)}` as `\zeta \uparrow \zeta_c`
(`\label{lem:entrywise-log}`). -/
def remLimitOp (s q : ℕ) (β : ℝ) : L2Nat →L[ℂ] L2Nat :=
  if h : 2 ≤ s ∧ 1 ≤ q ∧ 0 < β then
    kernelOp (remKernelLimit s q β)
      (remKernelLimit_col_summable h.1 h.2.1 h.2.2)
      (remKernelLimit_row_summable h.1 h.2.1 h.2.2)
  else 0

theorem remLimitOp_eq_kernelOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    remLimitOp s q β =
      kernelOp (remKernelLimit s q β)
        (remKernelLimit_col_summable hs hq hβ)
        (remKernelLimit_row_summable hs hq hβ) := by
  simp [remLimitOp, hs, hq, hβ]

theorem remOp_eq_kernelOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) :
    remOp s q β ζ =
      kernelOp (remKernel s q β ζ)
        (remKernel_col_summable hs hq hβ hζ0 hζ)
        (remKernel_row_summable hs hq hβ hζ0 hζ) := by
  have hη_abs : |ζ / zetaC s| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hζ0 (zetaC_pos hs).le)]
    exact ((div_lt_one (zetaC_pos hs)).mpr hζ).le
  refine l2Basis_eq_of_inner fun j₁ j₂ ↦ ?_
  rw [remOp_def, sub_apply, smul_apply, inner_sub_right, inner_smul_right,
    weightedGramOp_matrixEntry hs hq hβ hζ0 hζ j₁ j₂,
    toeplitzKernelOp_matrixEntry hs hq hβ hη_abs j₁ j₂,
    kernelOp_matrixEntry, remKernel_def, gtildeEntry_def]
  push_cast
  rfl

theorem isSelfAdjoint_remOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) :
    IsSelfAdjoint (remOp s q β ζ) := by
  rw [remOp_eq_kernelOp hs hq hβ hζ0 hζ]
  exact isSelfAdjoint_kernelOp _ _ _ (remKernel_symm s q β ζ)

theorem isHilbertSchmidt_remOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) :
    (remOp s q β ζ).IsHilbertSchmidt := by
  rw [remOp_eq_kernelOp hs hq hβ hζ0 hζ]
  exact isHilbertSchmidt_kernelOp _ _ _

theorem isCompactOperator_remOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) :
    IsCompactOperator (remOp s q β ζ) :=
  isCompactOperator_of_isHilbertSchmidt (isHilbertSchmidt_remOp hs hq hβ hζ0 hζ)

theorem isSelfAdjoint_remLimitOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    IsSelfAdjoint (remLimitOp s q β) := by
  rw [remLimitOp_eq_kernelOp hs hq hβ]
  exact isSelfAdjoint_kernelOp _ _ _ (remKernelLimit_symm s q β)

theorem isHilbertSchmidt_remLimitOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    (remLimitOp s q β).IsHilbertSchmidt := by
  rw [remLimitOp_eq_kernelOp hs hq hβ]
  exact isHilbertSchmidt_kernelOp _ _ _

theorem isCompactOperator_remLimitOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    IsCompactOperator (remLimitOp s q β) :=
  isCompactOperator_of_isHilbertSchmidt (isHilbertSchmidt_remLimitOp hs hq hβ)

theorem remLimitOp_matrixEntry {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β)
    (j₁ j₂ : ℕ) :
    ⟪l2Basis j₁, remLimitOp s q β (l2Basis j₂)⟫_ℂ = ((remKernelLimit s q β j₁ j₂ : ℝ) : ℂ) := by
  rw [remLimitOp_eq_kernelOp hs hq hβ, kernelOp_matrixEntry]

/-- **Uniform Hilbert--Schmidt bound for `R^{(q)}(\zeta)` (`\label{lem:entrywise-log}`):**
`\sup_{0 \le \zeta < \zeta_c} \|R^{(q)}(\zeta)\|_{\mathrm{HS}} < \infty`. -/
theorem hilbertSchmidtNorm_remOp_le {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    ∃ M > 0, ∀ ζ : ℝ, 0 ≤ ζ → ζ < zetaC s →
      (remOp s q β ζ).hilbertSchmidtNorm ≤ M ∧ ‖remOp s q β ζ‖ ≤ M := by
  obtain ⟨C_dom, hC_dom, hdom⟩ := remKernel_dom hs hq (s := s) (q := q) (β := β)
  let E_hs : ℝ := ∑' j₂ : ℕ, ∑' j₁ : ℕ, domKernel s q β C_dom j₁ j₂ ^ 2
  have hE_nn : 0 ≤ E_hs := tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _
  let M : ℝ := Real.sqrt E_hs + 1
  refine ⟨M, by positivity, fun ζ hζ0 hζ ↦ ?_⟩
  have hnorm_sq : (remOp s q β ζ).hilbertSchmidtNorm ^ 2 ≤ M ^ 2 := by
    rw [remOp_eq_kernelOp hs hq hβ hζ0 hζ, hilbertSchmidtNorm_sq_kernelOp]
    have hts : ∑' j₂ : ℕ, ∑' j₁ : ℕ, remKernel s q β ζ j₁ j₂ ^ 2 ≤ E_hs := by
      refine (remKernel_row_summable hs hq hβ hζ0 hζ).tsum_le_tsum (fun j₂ ↦ ?_)
        (domKernel_row_summable hs hq hβ hC_dom.le (C_dom := C_dom))
      refine (remKernel_col_summable hs hq hβ hζ0 hζ j₂).tsum_le_tsum (fun j₁ ↦ ?_)
        (domKernel_col_summable hs hq hβ hC_dom.le (C_dom := C_dom) j₂)
      rw [← sq_abs (remKernel s q β ζ j₁ j₂)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hdom hζ0 hζ j₁ j₂) 2
    have hsqrt_le : E_hs ≤ M ^ 2 := by
      have hsq : Real.sqrt E_hs ^ 2 = E_hs := Real.sq_sqrt hE_nn
      dsimp only [M]; nlinarith [Real.sqrt_nonneg E_hs]
    exact hts.trans hsqrt_le
  have hhs_le : (remOp s q β ζ).hilbertSchmidtNorm ≤ M :=
    (abs_le_of_sq_le_sq' hnorm_sq (by positivity)).2
  have hop_le : ‖remOp s q β ζ‖ ≤ (remOp s q β ζ).hilbertSchmidtNorm := by
    rw [remOp_eq_kernelOp hs hq hβ hζ0 hζ]
    exact norm_kernelOp_le_hilbertSchmidtNorm _ _ _
  exact ⟨hhs_le, hop_le.trans hhs_le⟩

/-- **Hilbert--Schmidt and operator-norm convergence (`\label{lem:entrywise-log}`):**
`\|R^{(q)}(\zeta) - R_*^{(q)}\|_{\mathrm{HS}} \to 0` and
`\|R^{(q)}(\zeta) - R_*^{(q)}\| \to 0` as `\zeta \uparrow \zeta_c`. -/
theorem tendsto_hilbertSchmidtNorm_remOp_sub_zero {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q)
    {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun ζ : ℝ ↦ (remOp s q β ζ - remLimitOp s q β).hilbertSchmidtNorm)
      (𝓝[<] zetaC s) (𝓝 0) := by
  obtain ⟨C₁, hC₁, hdom1⟩ := remKernel_dom hs hq (s := s) (q := q) (β := β)
  obtain ⟨C₂, hC₂, hdom2⟩ := remKernelLimit_dom hs hq (s := s) (q := q) (β := β)
  have hzc : 0 < zetaC s := zetaC_pos hs
  have hmem : Set.Ioo (0 : ℝ) (zetaC s) ∈ 𝓝[<] zetaC s :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hzc)) self_mem_nhdsWithin
  let K : {ζ : ℝ // 0 ≤ ζ ∧ ζ < zetaC s} → ℕ → ℕ → ℝ := fun ζ ↦ remKernel s q β ζ.1
  let hcol : ∀ ζ : {ζ : ℝ // 0 ≤ ζ ∧ ζ < zetaC s}, ∀ j₂ : ℕ,
      Summable fun j₁ : ℕ ↦ K ζ j₁ j₂ ^ 2 := fun ζ ↦
    remKernel_col_summable hs hq hβ ζ.2.1 ζ.2.2
  let hrow : ∀ ζ : {ζ : ℝ // 0 ≤ ζ ∧ ζ < zetaC s},
      Summable fun j₂ : ℕ ↦ ∑' j₁ : ℕ, K ζ j₁ j₂ ^ 2 := fun ζ ↦
    remKernel_row_summable hs hq hβ ζ.2.1 ζ.2.2
  let 𝓕 := Filter.comap (Subtype.val : {ζ : ℝ // 0 ≤ ζ ∧ ζ < zetaC s} → ℝ) (𝓝[<] zetaC s)
  have hK_dom : ∀ᶠ ζ in 𝓕, ∀ j₁ j₂ : ℕ,
      |K ζ j₁ j₂ - remKernelLimit s q β j₁ j₂| ≤ domKernel s q β (C₁ + C₂) j₁ j₂ := by
    refine Eventually.of_forall fun ζ j₁ j₂ ↦ ?_
    have ht := (abs_sub (K ζ j₁ j₂) (remKernelLimit s q β j₁ j₂)).trans
      (add_le_add (hdom1 ζ.2.1 ζ.2.2 j₁ j₂) (hdom2 j₁ j₂))
    refine ht.trans_eq ?_
    dsimp only [domKernel]; ring
  have hK_lim : ∀ j₁ j₂ : ℕ,
      Tendsto (fun ζ : {ζ : ℝ // 0 ≤ ζ ∧ ζ < zetaC s} ↦ K ζ j₁ j₂) 𝓕
        (𝓝 (remKernelLimit s q β j₁ j₂)) := fun j₁ j₂ ↦
    (tendsto_remKernel_pointwise hs hq j₁ j₂ (β := β)).comp tendsto_comap
  have hsub := tendsto_hilbertSchmidtNorm_kernelOp_sub K (remKernelLimit s q β)
    (domKernel s q β (C₁ + C₂)) hcol hrow
    (remKernelLimit_col_summable hs hq hβ) (remKernelLimit_row_summable hs hq hβ)
    (domKernel_col_summable hs hq hβ (add_pos hC₁ hC₂).le)
    (domKernel_row_summable hs hq hβ (add_pos hC₁ hC₂).le)
    hK_dom hK_lim
  rw [tendsto_iff_forall_eventually_mem]
  intro U hU
  have hsub' := (tendsto_iff_forall_eventually_mem.mp hsub) U hU
  rw [Filter.eventually_comap] at hsub'
  filter_upwards [hsub', hmem] with ζ hζU ⟨hζ0, hζ⟩
  have hmem_sub : 0 ≤ ζ ∧ ζ < zetaC s := ⟨hζ0.le, hζ⟩
  have h1 := hζU ⟨ζ, hmem_sub⟩ rfl
  have hop1 : remOp s q β ζ = kernelOp (K ⟨ζ, hmem_sub⟩) (hcol ⟨ζ, hmem_sub⟩)
      (hrow ⟨ζ, hmem_sub⟩) := remOp_eq_kernelOp hs hq hβ hζ0.le hζ
  have hop2 := remLimitOp_eq_kernelOp hs hq hβ
  rwa [hop1, hop2]

theorem tendsto_remOp_norm_zero {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun ζ : ℝ ↦ ‖remOp s q β ζ - remLimitOp s q β‖) (𝓝[<] zetaC s) (𝓝 0) := by
  have hzc : 0 < zetaC s := zetaC_pos hs
  have hmem : Set.Ioo (0 : ℝ) (zetaC s) ∈ 𝓝[<] zetaC s :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hzc)) self_mem_nhdsWithin
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_hilbertSchmidtNorm_remOp_sub_zero hs hq hβ)
  filter_upwards [hmem] with ζ ⟨hζ0, hζ⟩
  have hHS : (remOp s q β ζ - remLimitOp s q β).IsHilbertSchmidt :=
    (isHilbertSchmidt_remOp hs hq hβ hζ0.le hζ).sub (isHilbertSchmidt_remLimitOp hs hq hβ)
  have hne : (remOp s q β ζ - remLimitOp s q β).hilbertSchmidtEnergy l2Basis ≠ ∞ :=
    (ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ l2Basis).mp hHS
  exact ContinuousLinearMap.norm_le_hilbertSchmidtNorm _ l2Basis hne

/-- **Entrywise asymptotic `\eqref{eq:app-entrywise-log}` (`\label{lem:entrywise-log}`):**
for each fixed `(j₁, j₂)`,
`\widetilde G^{(q)}_{j_1 j_2}(\zeta) - L(\zeta) (K_\eta)_{j_1 j_2} \to (R_*^{(q)})_{j_1 j_2}`
as `\zeta \uparrow \zeta_c`. -/
theorem gtildeEntry_entrywise_log {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} :
    ∀ j₁ j₂ : ℕ,
      Tendsto (fun ζ : ℝ ↦ gtildeEntry s q β ζ j₁ j₂ -
          logSpike s ζ * toeplitzKernel s q β (ζ / zetaC s) j₁ j₂)
        (𝓝[<] zetaC s) (𝓝 (remKernelLimit s q β j₁ j₂)) :=
  fun j₁ j₂ ↦ tendsto_remKernel_pointwise hs hq j₁ j₂

end

end Papers.arxiv_2603_23424
