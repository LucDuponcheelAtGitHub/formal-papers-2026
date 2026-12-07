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

public import Papers.arxiv_2603_23424.WeightedL2
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.Spectral.EssentialMinimax.Minimax

import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

/-!
# Weighted Gram Renormalization, Subcritical Compactness, and Block Isospectrality

This module formalizes Subsection `\ref{subsec:gram-operators}` (`sections/regime-i.tex`) and
Lemma `\ref{lem:Gram-entry}` (`appendices/app-rankone.tex`) of Oleg Alekseev, *Spectral Structure
of the Mixed Hessian of the Dispersionless Toda $\tau$-Function* (`arXiv:2603.23424v2`):

* The unweighted finite-support synthesis map `unweightedSynthFin`, the renormalized synthesis
  operator `weightedSynthOp` (`\widetilde V(\zeta)`) built as a Hilbert-Schmidt column operator,
  the weighted Gram operator `weightedGramOp` (`\widetilde G^{(q)}(\zeta)`), and the weighted
  Hessian operator `weightedHessianOp` (`\widetilde H^{(q)}(\zeta)`, `\eqref{eq:Gtilde}`).
* Subcritical compactness (`\label{prop:subcrit-compact}`): Hilbert--Schmidt membership of
  `weightedSynthOp`, exact HS norm identity `\eqref{eq:HS-sigma-sum}`, and trace-class and
  compactness of `weightedGramOp` and `weightedHessianOp` for `0 ≤ ζ < ζ_c`.
* Exact nonzero isospectrality and eigenvalue transfer between `weightedGramOp` and
  `weightedHessianOp` (`\label{lem:block-isospectral}`, `\label{cor:block-transfer}`).
* Exact series formula for the Gram block entries `G^{(q)}_{j₁j₂}(ζ)` and conjugated entries
  `\widetilde G^{(q)}_{j₁j₂}(ζ)` (`\label{lem:Gram-entry}`).

## Source correspondence

* Section `\ref{subsec:gram-operators}` (`sections/regime-i.tex`): `\label{def:weighted-conj}`,
  `\label{prop:subcrit-compact}`, `\label{lem:block-isospectral}`, `\label{cor:block-transfer}`.
* Appendix `\ref{app:rankone-form}` (`appendices/app-rankone.tex`): `\label{lem:Gram-entry}`.

## Formalization notes

None in the statements formalized in this module.
-/

@[expose] public section

open Filter Topology InnerProductSpace
open scoped ENNReal NNReal BigOperators lp

namespace Papers.arxiv_2603_23424

noncomputable section

/-! ### Renormalized synthesis, weighted Gram and Hessian operators -/

/-- Entry `(k, j)` of the weighted synthesis column vector:
`v^{(p_j)}_{p_k} / w_j`. -/
def weightedColCoeff (s q : ℕ) (β ζ : ℝ) (j k : ℕ) : ℂ :=
  ((gramVec s (blockIndex s q j) ζ (blockIndex s q k) / blockWeight s q β j : ℝ) : ℂ)

private lemma gramVec_blockIndex_eq_zero_of_lt {s q : ℕ} (hs : 1 ≤ s) (_hq : 1 ≤ q)
    (ζ : ℝ) {j k : ℕ} (hk : k < j) :
    gramVec s (blockIndex s q j) ζ (blockIndex s q k) = 0 := by
  have hlt : blockIndex s q k < blockIndex s q j := by
    rw [blockIndex_def, blockIndex_def]
    nlinarith [hs]
  have hnot : ¬ (1 ≤ blockIndex s q j ∧ blockIndex s q j ≤ blockIndex s q k ∧
      s ∣ blockIndex s q k - blockIndex s q j) := by omega
  simp [gramVec_def, hnot]

private lemma gramVec_blockIndex_eq_add {s q : ℕ} (_hs : 1 ≤ s) (_hq : 1 ≤ q)
    (ζ : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    gramVec s (blockIndex s q j) ζ (blockIndex s q k) =
      gramVec s (blockIndex s q j) ζ (blockIndex s q j + (k - j) * s) := by
  congr 1
  rw [blockIndex_def, blockIndex_def]
  have hmul : j * s + (k - j) * s = k * s := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hjk]
  omega

private lemma summable_gramVec_blockIndex_sq {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) (j : ℕ) :
    Summable fun k : ℕ ↦ ‖weightedColCoeff s q β ζ j k‖ ^ 2 := by
  have hp : 1 ≤ blockIndex s q j := blockIndex_pos s hq j
  have hs1 : 1 ≤ s := by omega
  have hsum := (summable_gramWeightSummand_iff hs hp hζ0).mpr hζ
  have hscaled : Summable fun m : ℕ ↦
      gramWeightSummand s (blockIndex s q j) ζ m / blockWeight s q β j ^ 2 :=
    hsum.div_const (blockWeight s q β j ^ 2)
  have hshift : Summable fun k : ℕ ↦
      if j ≤ k then gramWeightSummand s (blockIndex s q j) ζ (k - j) / blockWeight s q β j ^ 2
      else 0 := by
    rw [← summable_nat_add_iff j]
    refine hscaled.congr fun m ↦ ?_
    simp
  refine hshift.congr fun k ↦ ?_
  rw [weightedColCoeff, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
  by_cases hjk : j ≤ k
  · simp only [hjk, ↓reduceIte]
    rw [gramVec_blockIndex_eq_add hs1 hq ζ hjk,
      ← gramWeightSummand_eq_gramVec_blockIndex_sq hs1 hp ζ (k - j)]
  · have hlt : k < j := lt_of_not_ge hjk
    simp only [hjk, ↓reduceIte]
    rw [gramVec_blockIndex_eq_zero_of_lt hs1 hq ζ hlt, zero_pow two_ne_zero, zero_div]

lemma memℓp_weightedColCoeff {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) (j : ℕ) :
    Memℓp (weightedColCoeff s q β ζ j) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    summable_gramVec_blockIndex_sq hs hq hζ0 hζ j (β := β)

/-- The `j`-th column `\widetilde V(\zeta) e_j \in \ell^2(\mathbb N_0)` under subcritical
parameters `2 ≤ s`, `1 ≤ q`, `0 ≤ ζ < ζ_c` (totalized to `0` outside). -/
def weightedCol (s q : ℕ) (β ζ : ℝ) (j : ℕ) : L2Nat :=
  if h : 2 ≤ s ∧ 1 ≤ q ∧ 0 ≤ ζ ∧ ζ < zetaC s then
    ⟨weightedColCoeff s q β ζ j, memℓp_weightedColCoeff h.1 h.2.1 h.2.2.1 h.2.2.2 j⟩
  else 0

theorem weightedCol_apply {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) (j k : ℕ) :
    weightedCol s q β ζ j k = weightedColCoeff s q β ζ j k := by
  simp [weightedCol, hs, hq, hζ0, hζ]

theorem norm_sq_weightedCol {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) (j : ℕ) :
    ‖weightedCol s q β ζ j‖ ^ 2 =
      gramWeight s (blockIndex s q j) ζ / blockWeight s q β j ^ 2 := by
  have hp : 1 ≤ blockIndex s q j := blockIndex_pos s hq j
  have hs1 : 1 ≤ s := by omega
  have hsum := lp.hasSum_norm (p := 2) (by norm_num) (weightedCol s q β ζ j)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum
  have hterm : ∀ k : ℕ, ‖weightedCol s q β ζ j k‖ ^ 2 =
      if j ≤ k then gramWeightSummand s (blockIndex s q j) ζ (k - j) / blockWeight s q β j ^ 2
      else 0 := fun k ↦ by
    rw [weightedCol_apply hs hq hζ0 hζ j k, weightedColCoeff, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, div_pow]
    by_cases hjk : j ≤ k
    · simp only [hjk, ↓reduceIte]
      rw [gramVec_blockIndex_eq_add hs1 hq ζ hjk,
        ← gramWeightSummand_eq_gramVec_blockIndex_sq hs1 hp ζ (k - j)]
    · have hlt : k < j := lt_of_not_ge hjk
      simp only [hjk, ↓reduceIte]
      rw [gramVec_blockIndex_eq_zero_of_lt hs1 hq ζ hlt, zero_pow two_ne_zero, zero_div]
  have heq : ‖weightedCol s q β ζ j‖ ^ 2 = ∑' k : ℕ, ‖weightedCol s q β ζ j k‖ ^ 2 := by
    have hr := hsum.tsum_eq.symm
    simpa [← sq, Real.rpow_two] using hr
  rw [heq]
  simp_rw [hterm]
  have hsum_full : Summable fun k : ℕ ↦
      if j ≤ k then gramWeightSummand s (blockIndex s q j) ζ (k - j) / blockWeight s q β j ^ 2
      else 0 := by
    rw [← summable_nat_add_iff j]
    exact (((summable_gramWeightSummand_iff hs hp hζ0).mpr hζ).div_const
      (blockWeight s q β j ^ 2)).congr fun m ↦ by simp
  have hts : (∑' k : ℕ, if j ≤ k then gramWeightSummand s (blockIndex s q j) ζ (k - j) /
        blockWeight s q β j ^ 2 else 0) =
      ∑' m : ℕ, gramWeightSummand s (blockIndex s q j) ζ m / blockWeight s q β j ^ 2 := by
    rw [← hsum_full.sum_add_tsum_nat_add j, Finset.sum_eq_zero fun k hk ↦ by
      have hlt : k < j := Finset.mem_range.mp hk
      simp [not_le_of_gt hlt], zero_add]
    exact tsum_congr fun m ↦ by simp
  rw [hts, tsum_div_const, gramWeight_def]

theorem memℓp_weightedCol {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ} (hβ : 0 < β)
    (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) :
    Memℓp (weightedCol s q β ζ) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  obtain ⟨C', hC'_pos, hC'⟩ := gramWeight_subcrit_uniform_bound hs hζ0 hζ
  have hp_sum : Summable fun j : ℕ ↦ C' * ((j + 1 : ℕ) : ℝ) ^ (-(2 + 2 * β)) := by
    have h1 : 1 < 2 + 2 * β := by linarith
    have hb : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 + 2 * β))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr h1
    have hshift : Summable fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) ^ (2 + 2 * β))⁻¹ := by
      simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hb
    refine (hshift.mul_left C').congr fun j ↦ ?_
    rw [Real.rpow_neg (by positivity)]
  refine hp_sum.of_nonneg_of_le (fun j ↦ sq_nonneg _) fun j ↦ ?_
  rw [norm_sq_weightedCol hs hq hζ0 hζ j, blockWeight_sq β j]
  have hp1 : 1 ≤ blockIndex s q j := blockIndex_pos s hq j
  have hp_pos : (0 : ℝ) < (blockIndex s q j : ℝ) := Nat.cast_pos.mpr hp1
  have hM_pos : 0 < MVal s := MVal_pos hs
  have hgw := hC' (blockIndex s q j) hp1
  have hw_eq : (blockIndex s q j : ℝ) ^ (3 + 2 * β) * MVal s ^ (2 * blockIndex s q j) =
      (blockIndex s q j : ℝ) * (blockIndex s q j : ℝ) ^ (2 + 2 * β) *
        MVal s ^ (2 * blockIndex s q j) := by
    have hr : (blockIndex s q j : ℝ) ^ (3 + 2 * β) =
        (blockIndex s q j : ℝ) * (blockIndex s q j : ℝ) ^ (2 + 2 * β) := by
      conv_lhs => rw [show (3 + 2 * β) = 1 + (2 + 2 * β) by ring]
      rw [Real.rpow_add hp_pos, Real.rpow_one]
    rw [hr]
  have hden_pos :
      0 < (blockIndex s q j : ℝ) ^ (3 + 2 * β) * MVal s ^ (2 * blockIndex s q j) := by
    positivity
  have hpj_ge : ((j + 1 : ℕ) : ℝ) ≤ (blockIndex s q j : ℝ) := by
    have : j + 1 ≤ blockIndex s q j := by
      rw [blockIndex_def]
      nlinarith
    exact_mod_cast this
  have hrpow_le :
      (blockIndex s q j : ℝ) ^ (-(2 + 2 * β)) ≤ ((j + 1 : ℕ) : ℝ) ^ (-(2 + 2 * β)) := by
    rw [Real.rpow_neg hp_pos.le, Real.rpow_neg (by positivity)]
    refine inv_anti₀ (by positivity) ?_
    exact Real.rpow_le_rpow (by positivity) hpj_ge (by linarith)
  calc
    gramWeight s (blockIndex s q j) ζ /
        ((blockIndex s q j : ℝ) ^ (3 + 2 * β) * MVal s ^ (2 * blockIndex s q j))
      ≤ (C' * (blockIndex s q j : ℝ) * MVal s ^ (2 * blockIndex s q j)) /
          ((blockIndex s q j : ℝ) ^ (3 + 2 * β) * MVal s ^ (2 * blockIndex s q j)) := by
          gcongr
    _ = C' * ((blockIndex s q j : ℝ) ^ (2 + 2 * β))⁻¹ := by
          rw [hw_eq]
          have hMpow_ne : MVal s ^ (2 * blockIndex s q j) ≠ 0 := by positivity
          have hr_ne : (blockIndex s q j : ℝ) ^ (2 + 2 * β) ≠ 0 := by positivity
          field_simp [hp_pos.ne', hMpow_ne, hr_ne]
    _ = C' * (blockIndex s q j : ℝ) ^ (-(2 + 2 * β)) := by
          rw [Real.rpow_neg hp_pos.le]
    _ ≤ C' * ((j + 1 : ℕ) : ℝ) ^ (-(2 + 2 * β)) := by gcongr

/-- **Renormalized synthesis operator `\widetilde V(\zeta)`**
on `\ell^2(\mathbb{N}_0)` (`\label{def:weighted-conj}`, `\eqref{eq:Gtilde}`), realized via
`HilbertBasis.columnOperator` with columns `weightedCol s q β ζ` under `2 ≤ s`, `1 ≤ q`, `0 < β`,
`0 ≤ ζ < ζ_c`. -/
def weightedSynthOp (s q : ℕ) (β ζ : ℝ) : L2Nat →L[ℂ] L2Nat :=
  if h : 2 ≤ s ∧ 1 ≤ q ∧ 0 < β ∧ 0 ≤ ζ ∧ ζ < zetaC s then
    l2Basis.columnOperator
      ⟨weightedCol s q β ζ, memℓp_weightedCol h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
  else 0

/-- **Weighted block Gram operator**
`\widetilde G^{(q)}(\zeta) := \widetilde V(\zeta)^* \widetilde V(\zeta)`
(`\label{def:weighted-conj}`, `\eqref{eq:Gtilde}`). -/
def weightedGramOp (s q : ℕ) (β ζ : ℝ) : L2Nat →L[ℂ] L2Nat :=
  (ContinuousLinearMap.adjoint (weightedSynthOp s q β ζ)).comp (weightedSynthOp s q β ζ)

/-- **Weighted block Hessian operator**
`\widetilde H^{(q)}(\zeta) := \widetilde V(\zeta) \widetilde V(\zeta)^*`
(`\label{def:weighted-conj}`, `\eqref{eq:Gtilde}`). -/
def weightedHessianOp (s q : ℕ) (β ζ : ℝ) : L2Nat →L[ℂ] L2Nat :=
  (weightedSynthOp s q β ζ).comp (ContinuousLinearMap.adjoint (weightedSynthOp s q β ζ))

/-! ### Action on basis and finite-support relation -/

/-- Action of `\widetilde V(\zeta)` on the standard basis `e_j` (`\eqref{eq:HS-sigma-sum}`). -/
theorem weightedSynthOp_apply_basis {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ} (hβ : 0 < β)
    (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) (j : ℕ) :
    weightedSynthOp s q β ζ (l2Basis j) = weightedCol s q β ζ j := by
  have hdef : weightedSynthOp s q β ζ =
      l2Basis.columnOperator
        ⟨weightedCol s q β ζ, memℓp_weightedCol hs hq hβ hζ0 hζ⟩ := by
    simp [weightedSynthOp, hs, hq, hβ, hζ0, hζ]
  rw [hdef, l2Basis.columnOperator_apply_self]

/-- Unweighted finite-support synthesis map `V(\zeta)` sending finitely supported vectors
`x : ℕ →₀ ℂ` into `L2Nat` (`\label{def:weighted-conj}`). -/
def unweightedSynthFin (s q : ℕ) (ζ : ℝ) (x : ℕ →₀ ℂ) : L2Nat :=
  if _h : 2 ≤ s ∧ 1 ≤ q ∧ 0 ≤ ζ ∧ ζ < zetaC s then
    x.sum fun j c ↦ (c * ((blockWeight s q 1 j : ℝ) : ℂ)) • weightedCol s q 1 ζ j
  else 0

/-- Identity `\widetilde V(\zeta) (\mathcal{W} x) = V(\zeta) x` on finitely supported vectors
`x \in \mathcal{H}_β` (`\label{def:weighted-conj}`). -/
theorem weightedSynthOp_weightedUnitary_fin {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) (x : ℕ →₀ ℂ)
    (hx : WeightedL2 s q hs hq β) (hxf : ∀ j, hx j = x j) :
    weightedSynthOp s q β ζ (WeightedL2.weightedUnitary hx) = unweightedSynthFin s q ζ x := by
  have heq_vec : WeightedL2.weightedUnitary hx =
      x.sum fun j c ↦ (c * ((blockWeight s q β j : ℝ) : ℂ)) • l2Basis j := by
    ext k
    change ((blockWeight s q β k : ℝ) : ℂ) * hx k =
      ((∑ j ∈ x.support, (x j * ((blockWeight s q β j : ℝ) : ℂ)) • l2Basis j : L2Nat)) k
    rw [hxf k, lp.coeFn_sum, Finset.sum_apply]
    have hterm_j : ∀ j : ℕ,
        (((x j * ((blockWeight s q β j : ℝ) : ℂ)) • l2Basis j : L2Nat) k) =
          if j = k then x k * ((blockWeight s q β k : ℝ) : ℂ) else 0 := fun j ↦ by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, l2Basis_apply, lp.single_apply,
        Pi.single_apply]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk, Ne.symm hjk]
    simp_rw [hterm_j]
    by_cases hxk : x k = 0
    · simp [hxk]
    · have hk_mem : k ∈ x.support := Finsupp.mem_support_iff.mpr hxk
      simp [Finset.sum_ite_eq', hk_mem, mul_comm]
  rw [heq_vec]
  have hunw : unweightedSynthFin s q ζ x =
      ∑ j ∈ x.support, (x j * ((blockWeight s q 1 j : ℝ) : ℂ)) • weightedCol s q 1 ζ j := by
    simp [unweightedSynthFin, hs, hq, hζ0, hζ, Finsupp.sum]
  rw [hunw]
  simp only [Finsupp.sum, map_sum, map_smul, weightedSynthOp_apply_basis hs hq hβ hζ0 hζ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext k
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, weightedCol_apply hs hq hζ0 hζ,
    weightedColCoeff]
  have hwβ : ((blockWeight s q β j : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (blockWeight_ne_zero hs hq β j)
  have hw1 : ((blockWeight s q 1 j : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (blockWeight_ne_zero hs hq 1 j)
  push_cast
  field_simp [hwβ, hw1]

/-! ### Subcritical compactness (`\label{prop:subcrit-compact}`) -/

/-- `\widetilde V(\zeta)` is Hilbert--Schmidt for `2 ≤ s`, `1 ≤ q`, `0 < β`, `0 ≤ ζ < ζ_c`
(`\label{prop:subcrit-compact}`). -/
theorem isHilbertSchmidt_weightedSynthOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) :
    (weightedSynthOp s q β ζ).IsHilbertSchmidt := by
  have hdef : weightedSynthOp s q β ζ =
      l2Basis.columnOperator
        ⟨weightedCol s q β ζ, memℓp_weightedCol hs hq hβ hζ0 hζ⟩ := by
    simp [weightedSynthOp, hs, hq, hβ, hζ0, hζ]
  rw [hdef, ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ l2Basis,
    l2Basis.hilbertSchmidtEnergy_columnOperator]
  exact ENNReal.pow_ne_top eNorm_ne_top

/-- Exact Hilbert--Schmidt norm identity `\eqref{eq:HS-sigma-sum}`:
`\|\widetilde V(\zeta)\|_{\mathrm{HS}}^2 = \sum_{j \ge 0} \sigma_{p_j}(\zeta) / w_j^2`. -/
theorem hilbertSchmidtNorm_sq_weightedSynthOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) :
    (weightedSynthOp s q β ζ).hilbertSchmidtNorm ^ 2 =
      ∑' j : ℕ, gramWeight s (blockIndex s q j) ζ / blockWeight s q β j ^ 2 := by
  have hHS := isHilbertSchmidt_weightedSynthOp hs hq hβ hζ0 hζ
  rw [← hHS.tsum_norm_sq_apply l2Basis]
  refine tsum_congr fun j ↦ ?_
  rw [weightedSynthOp_apply_basis hs hq hβ hζ0 hζ j, norm_sq_weightedCol hs hq hζ0 hζ j]

theorem isSelfAdjoint_weightedGramOp (s q : ℕ) (β ζ : ℝ) :
    IsSelfAdjoint (weightedGramOp s q β ζ) := by
  change ContinuousLinearMap.adjoint (weightedGramOp s q β ζ) = weightedGramOp s q β ζ
  rw [weightedGramOp, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

theorem isSelfAdjoint_weightedHessianOp (s q : ℕ) (β ζ : ℝ) :
    IsSelfAdjoint (weightedHessianOp s q β ζ) := by
  change ContinuousLinearMap.adjoint (weightedHessianOp s q β ζ) = weightedHessianOp s q β ζ
  rw [weightedHessianOp, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

theorem re_inner_weightedGramOp_nonneg (s q : ℕ) (β ζ : ℝ) (x : L2Nat) :
    0 ≤ (⟪weightedGramOp s q β ζ x, x⟫_ℂ).re := by
  rw [weightedGramOp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
  norm_cast
  exact sq_nonneg _

theorem re_inner_weightedHessianOp_nonneg (s q : ℕ) (β ζ : ℝ) (x : L2Nat) :
    0 ≤ (⟪weightedHessianOp s q β ζ x, x⟫_ℂ).re := by
  rw [weightedHessianOp, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast
  exact sq_nonneg _

/-- `\widetilde G^{(q)}(\zeta)` is trace class (hence Hilbert--Schmidt and compact)
(`\label{prop:subcrit-compact}`). -/
theorem mem_traceClass_weightedGramOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) :
    weightedGramOp s q β ζ ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge L2Nat L2Nat).finiteSubmodule :=
  (isHilbertSchmidt_weightedSynthOp hs hq hβ hζ0 hζ).adjoint.comp_mem_traceClass
    (isHilbertSchmidt_weightedSynthOp hs hq hβ hζ0 hζ)

/-- `\widetilde H^{(q)}(\zeta)` is trace class (hence Hilbert--Schmidt and compact)
(`\label{prop:subcrit-compact}`). -/
theorem mem_traceClass_weightedHessianOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) :
    weightedHessianOp s q β ζ ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge L2Nat L2Nat).finiteSubmodule :=
  (isHilbertSchmidt_weightedSynthOp hs hq hβ hζ0 hζ).comp_mem_traceClass
    (isHilbertSchmidt_weightedSynthOp hs hq hβ hζ0 hζ).adjoint

theorem isHilbertSchmidt_weightedGramOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) :
    (weightedGramOp s q β ζ).IsHilbertSchmidt :=
  (isHilbertSchmidt_weightedSynthOp hs hq hβ hζ0 hζ).comp_left _

theorem isHilbertSchmidt_weightedHessianOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) :
    (weightedHessianOp s q β ζ).IsHilbertSchmidt :=
  (isHilbertSchmidt_weightedSynthOp hs hq hβ hζ0 hζ).adjoint.comp_left _

theorem isCompactOperator_weightedGramOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) :
    IsCompactOperator (weightedGramOp s q β ζ) :=
  isCompactOperator_of_isHilbertSchmidt (isHilbertSchmidt_weightedGramOp hs hq hβ hζ0 hζ)

theorem isCompactOperator_weightedHessianOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) :
    IsCompactOperator (weightedHessianOp s q β ζ) :=
  isCompactOperator_of_isHilbertSchmidt (isHilbertSchmidt_weightedHessianOp hs hq hβ hζ0 hζ)

/-! ### Block isospectrality and transfer
(`\label{lem:block-isospectral}`, `\label{cor:block-transfer}`) -/

/-- Nonzero eigenspaces of `V† ∘L V` and `V ∘L V†` are linearly isomorphic for any bounded `V`. -/
def kerAdjointCompEquivKerCompAdjoint {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V : E →L[ℂ] F) {μ : ℂ} (hμ : μ ≠ 0) :
    ((ContinuousLinearMap.adjoint V ∘L V) - μ • (1 : E →L[ℂ] E)).ker ≃ₗ[ℂ]
      ((V ∘L ContinuousLinearMap.adjoint V) - μ • (1 : F →L[ℂ] F)).ker where
  toFun x := ⟨V x, by
    have hx : (ContinuousLinearMap.adjoint V) (V x.1) = μ • x.1 := by
      simpa [sub_eq_zero] using x.2
    rw [LinearMap.mem_ker]
    change V ((ContinuousLinearMap.adjoint V) (V x.1)) - μ • V x.1 = 0
    rw [hx, map_smul, sub_self]⟩
  map_add' x y := by ext; exact map_add V x.1 y.1
  map_smul' c x := by ext; exact map_smul V c x.1
  invFun y := ⟨μ⁻¹ • ContinuousLinearMap.adjoint V y, by
    have hy : V (ContinuousLinearMap.adjoint V y.1) = μ • y.1 := by
      simpa [sub_eq_zero] using y.2
    rw [LinearMap.mem_ker]
    change ContinuousLinearMap.adjoint V (V (μ⁻¹ • ContinuousLinearMap.adjoint V y.1)) -
      μ • (μ⁻¹ • ContinuousLinearMap.adjoint V y.1) = 0
    rw [map_smul, hy, smul_smul, inv_mul_cancel₀ hμ, one_smul, smul_smul, mul_inv_cancel₀ hμ,
      one_smul, sub_self]⟩
  left_inv x := by
    ext
    have hx : (ContinuousLinearMap.adjoint V) (V x.1) = μ • x.1 := by
      simpa [sub_eq_zero] using x.2
    change μ⁻¹ • ContinuousLinearMap.adjoint V (V x.1) = x.1
    rw [hx, inv_smul_smul₀ hμ]
  right_inv y := by
    ext
    have hy : V (ContinuousLinearMap.adjoint V y.1) = μ • y.1 := by
      simpa [sub_eq_zero] using y.2
    change V (μ⁻¹ • ContinuousLinearMap.adjoint V y.1) = y.1
    rw [map_smul, hy, inv_smul_smul₀ hμ]

private lemma isUnit_sub_comp_imp {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (P : Y →L[ℂ] X) (Q : X →L[ℂ] Y) {μ : ℂ} (hμ : μ ≠ 0) :
    IsUnit (μ • (1 : X →L[ℂ] X) - P ∘L Q) → IsUnit (μ • (1 : Y →L[ℂ] Y) - Q ∘L P) := by
  rintro ⟨u, hu⟩
  let W : Y →L[ℂ] Y := μ⁻¹ • (1 + Q ∘L (u⁻¹ : (X →L[ℂ] X)ˣ).val ∘L P)
  have hL : (u⁻¹ : (X →L[ℂ] X)ˣ).val ∘L (μ • (1 : X →L[ℂ] X) - P ∘L Q) = 1 := by
    rw [← hu]
    exact u.inv_mul
  have hR : (μ • (1 : X →L[ℂ] X) - P ∘L Q) ∘L (u⁻¹ : (X →L[ℂ] X)ˣ).val = 1 := by
    rw [← hu]
    exact u.mul_inv
  refine ⟨⟨μ • (1 : Y →L[ℂ] Y) - Q ∘L P, W, ?_, ?_⟩, rfl⟩
  · ext y
    have h1 : (μ • (1 : Y →L[ℂ] Y) - Q ∘L P) (Q ((u⁻¹ : (X →L[ℂ] X)ˣ).val (P y))) =
        Q ((μ • (1 : X →L[ℂ] X) - P ∘L Q) ((u⁻¹ : (X →L[ℂ] X)ˣ).val (P y))) := by
      simp [map_sub, map_smul]
    have h2 : (μ • (1 : X →L[ℂ] X) - P ∘L Q) ((u⁻¹ : (X →L[ℂ] X)ˣ).val (P y)) = P y :=
      DFunLike.congr_fun hR (P y)
    change (μ • (1 : Y →L[ℂ] Y) - Q ∘L P) (W y) = y
    simp only [W, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      one_apply_eq_self, ContinuousLinearMap.comp_apply, map_smul, map_add, h1, h2]
    have h3 : (μ • (1 : Y →L[ℂ] Y) - Q ∘L P) y + Q (P y) = μ • y := by
      simp [sub_add_cancel]
    rw [h3, inv_smul_smul₀ hμ]
  · ext y
    have h1 : Q ((u⁻¹ : (X →L[ℂ] X)ˣ).val (P ((μ • (1 : Y →L[ℂ] Y) - Q ∘L P) y))) =
        Q ((u⁻¹ : (X →L[ℂ] X)ˣ).val ((μ • (1 : X →L[ℂ] X) - P ∘L Q) (P y))) := by
      congr 2
      simp [map_sub, map_smul]
    have h2 : (u⁻¹ : (X →L[ℂ] X)ˣ).val ((μ • (1 : X →L[ℂ] X) - P ∘L Q) (P y)) = P y :=
      DFunLike.congr_fun hL (P y)
    change W ((μ • (1 : Y →L[ℂ] Y) - Q ∘L P) y) = y
    simp only [W, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      one_apply_eq_self, ContinuousLinearMap.comp_apply, h1, h2]
    have h3 : (μ • (1 : Y →L[ℂ] Y) - Q ∘L P) y + Q (P y) = μ • y := by
      simp [sub_add_cancel]
    rw [h3, inv_smul_smul₀ hμ]

private lemma isUnit_sub_comp_iff_isUnit_sub_comp_swap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : F →L[ℂ] E) (B : E →L[ℂ] F) {μ : ℂ} (hμ : μ ≠ 0) :
    IsUnit (μ • (1 : E →L[ℂ] E) - A ∘L B) ↔ IsUnit (μ • (1 : F →L[ℂ] F) - B ∘L A) :=
  ⟨isUnit_sub_comp_imp A B hμ, isUnit_sub_comp_imp B A hμ⟩

theorem mem_spectrum_adjoint_comp_iff_of_ne_zero {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V : E →L[ℂ] F) {μ : ℂ} (hμ : μ ≠ 0) :
    μ ∈ spectrum ℂ (ContinuousLinearMap.adjoint V ∘L V) ↔
      μ ∈ spectrum ℂ (V ∘L ContinuousLinearMap.adjoint V) := by
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  exact not_congr (isUnit_sub_comp_iff_isUnit_sub_comp_swap (ContinuousLinearMap.adjoint V) V hμ)

/-- **Isospectrality and eigenvalue transfer**
(`\label{lem:block-isospectral}`, `\label{cor:block-transfer}`):
`\widetilde G^{(q)}(\zeta)` and `\widetilde H^{(q)}(\zeta)` have the same nonzero spectrum, equal
multiplicities `Module.finrank ℂ (ker (· - μ•1))` for every `μ ≠ 0`, identical negative
`discreteEigenvaluesBelow`, and equal ordered minimax eigenvalues `courantMinimax (-·) n`. -/
theorem weightedGramOp_isospectral_weightedHessianOp {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q)
    {β ζ : ℝ} (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) :
    (∀ μ : ℂ, μ ≠ 0 →
      (μ ∈ spectrum ℂ (weightedGramOp s q β ζ) ↔
        μ ∈ spectrum ℂ (weightedHessianOp s q β ζ)) ∧
      Module.finrank ℂ (weightedGramOp s q β ζ - μ • (1 : L2Nat →L[ℂ] L2Nat)).ker =
        Module.finrank ℂ (weightedHessianOp s q β ζ - μ • (1 : L2Nat →L[ℂ] L2Nat)).ker) ∧
    (ContinuousLinearMap.discreteEigenvaluesBelow (-weightedGramOp s q β ζ) =
      ContinuousLinearMap.discreteEigenvaluesBelow (-weightedHessianOp s q β ζ)) ∧
    (∀ n : ℕ,
      ContinuousLinearMap.courantMinimax (-weightedGramOp s q β ζ) n =
        ContinuousLinearMap.courantMinimax (-weightedHessianOp s q β ζ) n) := by
  let V := weightedSynthOp s q β ζ
  let G := weightedGramOp s q β ζ
  let H := weightedHessianOp s q β ζ
  have hG_sa : IsSelfAdjoint (-G) := (isSelfAdjoint_weightedGramOp s q β ζ).neg
  have hH_sa : IsSelfAdjoint (-H) := (isSelfAdjoint_weightedHessianOp s q β ζ).neg
  have hG_comp : IsCompactOperator (-G) := (isCompactOperator_weightedGramOp hs hq hβ hζ0 hζ).neg
  have hH_comp : IsCompactOperator (-H) := (isCompactOperator_weightedHessianOp hs hq hβ hζ0 hζ).neg
  have hEssG : ContinuousLinearMap.essentialInf (-G) = 0 := by
    have h0 : -G = 0 + (-G) := (zero_add (-G)).symm
    rw [h0, ContinuousLinearMap.essentialInf_add_of_isCompactOperator 0 hG_comp,
      ContinuousLinearMap.essentialInf_def]
    have hzero : ContinuousLinearMap.realEssentialSpectrum (0 : L2Nat →L[ℂ] L2Nat) = {0} := by
      ext x
      rw [ContinuousLinearMap.mem_realEssentialSpectrum_iff,
        ContinuousLinearMap.essentialSpectrum_zero_of_not_finiteDimensional
          not_finiteDimensional_L2Nat]
      simp
    rw [hzero, csInf_singleton]
  have hEssH : ContinuousLinearMap.essentialInf (-H) = 0 := by
    have h0 : -H = 0 + (-H) := (zero_add (-H)).symm
    rw [h0, ContinuousLinearMap.essentialInf_add_of_isCompactOperator 0 hH_comp,
      ContinuousLinearMap.essentialInf_def]
    have hzero : ContinuousLinearMap.realEssentialSpectrum (0 : L2Nat →L[ℂ] L2Nat) = {0} := by
      ext x
      rw [ContinuousLinearMap.mem_realEssentialSpectrum_iff,
        ContinuousLinearMap.essentialSpectrum_zero_of_not_finiteDimensional
          not_finiteDimensional_L2Nat]
      simp
    rw [hzero, csInf_singleton]
  have hspec_neg : ∀ {T : L2Nat →L[ℂ] L2Nat} (μ : ℝ),
      μ ∈ ContinuousLinearMap.realSpectrum (-T) ↔ -(μ : ℂ) ∈ spectrum ℂ T := by
    intro T μ
    rw [ContinuousLinearMap.mem_realSpectrum_iff, spectrum.mem_iff, spectrum.mem_iff,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have heq : (-(μ : ℂ) • (1 : L2Nat →L[ℂ] L2Nat) - T) =
        -((μ : ℂ) • (1 : L2Nat →L[ℂ] L2Nat) - (-T)) := by
      simp [neg_smul, sub_eq_add_neg]; abel
    rw [heq, IsUnit.neg_iff]
  have hker_neg : ∀ {T : L2Nat →L[ℂ] L2Nat} (μ : ℝ),
      ((-T) - (μ : ℂ) • (1 : L2Nat →L[ℂ] L2Nat)).ker =
        (T - (-(μ : ℂ)) • (1 : L2Nat →L[ℂ] L2Nat)).ker := by
    intro T μ
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change -(T x) - (μ : ℂ) • x = 0 ↔ T x - (-(μ : ℂ)) • x = 0
    rw [neg_smul, sub_neg_eq_add]
    constructor <;> intro hx
    · exact neg_eq_zero.mp (by rw [← hx]; abel)
    · exact neg_eq_zero.mp (by rw [← hx]; abel)
  have hpart1 : ∀ μ : ℂ, μ ≠ 0 →
      (μ ∈ spectrum ℂ G ↔ μ ∈ spectrum ℂ H) ∧
      Module.finrank ℂ (G - μ • (1 : L2Nat →L[ℂ] L2Nat)).ker =
        Module.finrank ℂ (H - μ • (1 : L2Nat →L[ℂ] L2Nat)).ker := fun μ hμ ↦
    ⟨mem_spectrum_adjoint_comp_iff_of_ne_zero V hμ,
      (kerAdjointCompEquivKerCompAdjoint V hμ).finrank_eq⟩
  have hpart2 : ContinuousLinearMap.discreteEigenvaluesBelow (-G) =
      ContinuousLinearMap.discreteEigenvaluesBelow (-H) := by
    ext ν
    simp only [ContinuousLinearMap.mem_discreteEigenvaluesBelow_iff,
      ContinuousLinearMap.realDiscreteSpectrum_eq_sdiff, Set.mem_sdiff, hEssG, hEssH]
    constructor <;> rintro ⟨⟨hνspec, _⟩, hνlt⟩
    · have hne : -(ν : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hνlt.ne)
      have hνH : ν ∈ ContinuousLinearMap.realSpectrum (-H) :=
        (hspec_neg ν).mpr ((hpart1 (-(ν : ℂ)) hne).1.mp ((hspec_neg ν).mp hνspec))
      have hness : ν ∉ ContinuousLinearMap.realEssentialSpectrum (-H) := fun h ↦ by
        have hle := (ContinuousLinearMap.isLeast_realEssentialSpectrum_essentialInf
          not_finiteDimensional_L2Nat hH_sa).2 h
        rw [hEssH] at hle
        linarith
      exact ⟨⟨hνH, hness⟩, hνlt⟩
    · have hne : -(ν : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hνlt.ne)
      have hνG : ν ∈ ContinuousLinearMap.realSpectrum (-G) :=
        (hspec_neg ν).mpr ((hpart1 (-(ν : ℂ)) hne).1.mpr ((hspec_neg ν).mp hνspec))
      have hness : ν ∉ ContinuousLinearMap.realEssentialSpectrum (-G) := fun h ↦ by
        have hle := (ContinuousLinearMap.isLeast_realEssentialSpectrum_essentialInf
          not_finiteDimensional_L2Nat hG_sa).2 h
        rw [hEssG] at hle
        linarith
      exact ⟨⟨hνG, hness⟩, hνlt⟩
  refine ⟨hpart1, hpart2, fun n ↦ ?_⟩
  have hfinrank_eq : ∀ a : ℝ, a < 0 →
      Module.finrank ℂ (ContinuousLinearMap.spectralSubspaceBelow (-G) hG_sa a) =
        Module.finrank ℂ (ContinuousLinearMap.spectralSubspaceBelow (-H) hH_sa a) := by
    intro a ha
    have haG : a < ContinuousLinearMap.essentialInf (-G) := hEssG ▸ ha
    have haH : a < ContinuousLinearMap.essentialInf (-H) := hEssH ▸ ha
    have hgapG : ∀ μ ∈ ContinuousLinearMap.realEssentialSpectrum (-G), a < μ := fun _ hμ ↦
      haG.trans_le ((ContinuousLinearMap.isLeast_realEssentialSpectrum_essentialInf
        not_finiteDimensional_L2Nat hG_sa).2 hμ)
    have hgapH : ∀ μ ∈ ContinuousLinearMap.realEssentialSpectrum (-H), a < μ := fun _ hμ ↦
      haH.trans_le ((ContinuousLinearMap.isLeast_realEssentialSpectrum_essentialInf
        not_finiteDimensional_L2Nat hH_sa).2 hμ)
    have hset_eq : ContinuousLinearMap.realSpectrum (-G) ∩ Set.Iio a =
        ContinuousLinearMap.realSpectrum (-H) ∩ Set.Iio a := by
      ext ν
      simp only [Set.mem_inter_iff, Set.mem_Iio, and_congr_left_iff]
      intro hνa
      have hne : -(ν : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hνa.trans ha).ne)
      rw [hspec_neg ν, hspec_neg ν]
      exact (hpart1 (-(ν : ℂ)) hne).1
    have hfinG : (ContinuousLinearMap.realSpectrum (-G) ∩ Set.Iio a).Finite :=
      (ContinuousLinearMap.finite_realSpectrum_inter_Iic_of_forall_lt hG_sa hgapG).subset
        (Set.inter_subset_inter_right _ Set.Iio_subset_Iic_self)
    have hfinH : (ContinuousLinearMap.realSpectrum (-H) ∩ Set.Iio a).Finite :=
      hset_eq ▸ hfinG
    rw [ContinuousLinearMap.finrank_spectralSubspaceBelow_eq_sum_finrank_ker hG_sa hgapG hfinG,
      ContinuousLinearMap.finrank_spectralSubspaceBelow_eq_sum_finrank_ker hH_sa hgapH hfinH]
    have htoFin : hfinG.toFinset = hfinH.toFinset := by
      ext ν; simp [Set.Finite.mem_toFinset, hset_eq]
    rw [htoFin]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hνa : ν < a := (hfinH.mem_toFinset.mp hν).2
    have hne : -(ν : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hνa.trans ha).ne)
    rw [hker_neg ν, hker_neg ν]
    exact (hpart1 (-(ν : ℂ)) hne).2
  have hlt_iff : ∀ a : ℝ, a < 0 →
      (ContinuousLinearMap.courantMinimax (-G) n < a ↔
        ContinuousLinearMap.courantMinimax (-H) n < a) := fun a ha ↦ by
    rw [ContinuousLinearMap.courantMinimax_lt_iff_lt_finrank_spectralSubspaceBelow
        not_finiteDimensional_L2Nat hG_sa (hEssG ▸ ha) n,
      ContinuousLinearMap.courantMinimax_lt_iff_lt_finrank_spectralSubspaceBelow
        not_finiteDimensional_L2Nat hH_sa (hEssH ▸ ha) n,
      hfinrank_eq a ha]
  have hleG : ContinuousLinearMap.courantMinimax (-G) n ≤ 0 :=
    (ContinuousLinearMap.courantMinimax_le_essentialInf
      not_finiteDimensional_L2Nat hG_sa n).trans_eq hEssG
  have hleH : ContinuousLinearMap.courantMinimax (-H) n ≤ 0 :=
    (ContinuousLinearMap.courantMinimax_le_essentialInf
      not_finiteDimensional_L2Nat hH_sa n).trans_eq hEssH
  refine le_antisymm (by_contra fun hgt ↦ ?_) (by_contra fun hgt ↦ ?_)
  · push Not at hgt
    let mid := (ContinuousLinearMap.courantMinimax (-H) n +
      ContinuousLinearMap.courantMinimax (-G) n) / 2
    have hmid0 : mid < 0 := by dsimp [mid]; linarith
    have h1 := (hlt_iff mid hmid0).mpr (by dsimp [mid]; linarith)
    dsimp [mid] at h1; linarith
  · push Not at hgt
    let mid := (ContinuousLinearMap.courantMinimax (-G) n +
      ContinuousLinearMap.courantMinimax (-H) n) / 2
    have hmid0 : mid < 0 := by dsimp [mid]; linarith
    have h1 := (hlt_iff mid hmid0).mp (by dsimp [mid]; linarith)
    dsimp [mid] at h1; linarith

/-! ### Entries of the Gram block (`\label{lem:Gram-entry}`) -/

/-- Matrix entry `G^{(q)}_{j_1 j_2}(\zeta) = \langle \bm v^{(p_{j_1})}, \bm v^{(p_{j_2})} \rangle`
restricted to the `q`-th symmetry block (`\label{lem:Gram-entry}`). -/
def unweightedGramEntry (s q : ℕ) (ζ : ℝ) (j₁ j₂ : ℕ) : ℝ :=
  ∑' k : ℕ, gramVec s (blockIndex s q j₁) ζ (blockIndex s q k) *
    gramVec s (blockIndex s q j₂) ζ (blockIndex s q k)

theorem unweightedGramEntry_def (s q : ℕ) (ζ : ℝ) (j₁ j₂ : ℕ) :
    unweightedGramEntry s q ζ j₁ j₂ =
      ∑' k : ℕ, gramVec s (blockIndex s q j₁) ζ (blockIndex s q k) *
        gramVec s (blockIndex s q j₂) ζ (blockIndex s q k) :=
  rfl

/-- **Entry formula `\eqref{eq:app-Gram-entry}` (`\label{lem:Gram-entry}`):**
for `j₁ ≤ j₂` and `Δ := j₂ - j₁`,
`G^{(q)}_{j₁j₂}(ζ) = ∑' m, ((p_{j₂}+sm)^2 / √(p_{j₁}p_{j₂})) R(m+Δ) R(m) ζ^{2m+Δ}`. -/
theorem unweightedGramEntry_eq_tsum {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) (ζ : ℝ)
    {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) :
    unweightedGramEntry s q ζ j₁ j₂ =
      ∑' m : ℕ, ((blockIndex s q j₂ + s * m : ℕ) : ℝ) ^ 2 /
        Real.sqrt ((blockIndex s q j₁ : ℝ) * (blockIndex s q j₂ : ℝ)) *
        (raneyCoeff s (blockIndex s q j₁ : ℤ) (m + (j₂ - j₁)) : ℝ) *
        (raneyCoeff s (blockIndex s q j₂ : ℤ) m : ℝ) * ζ ^ (2 * m + (j₂ - j₁)) := by
  have hp1 : 1 ≤ blockIndex s q j₁ := blockIndex_pos s hq j₁
  have hp2 : 1 ≤ blockIndex s q j₂ := blockIndex_pos s hq j₂
  have hinj : Function.Injective (fun m : ℕ ↦ j₂ + m) := add_right_injective j₂
  rw [unweightedGramEntry]
  have hts : (∑' k : ℕ, gramVec s (blockIndex s q j₁) ζ (blockIndex s q k) *
        gramVec s (blockIndex s q j₂) ζ (blockIndex s q k)) =
      ∑' m : ℕ, gramVec s (blockIndex s q j₁) ζ (blockIndex s q (j₂ + m)) *
        gramVec s (blockIndex s q j₂) ζ (blockIndex s q (j₂ + m)) := by
    refine (Function.Injective.tsum_eq hinj ?_).symm
    intro k hk
    by_cases hjk : j₂ ≤ k
    · exact ⟨k - j₂, by dsimp only; omega⟩
    · exfalso
      apply hk
      simp only [gramVec_blockIndex_eq_zero_of_lt hs hq ζ (lt_of_not_ge hjk), mul_zero]
  rw [hts]
  refine tsum_congr fun m ↦ ?_
  have hidx1 : blockIndex s q (j₂ + m) = blockIndex s q j₁ + (m + (j₂ - j₁)) * s := by
    rw [blockIndex_def, blockIndex_def]
    have hj : j₂ = j₁ + (j₂ - j₁) := (Nat.add_sub_cancel' h12).symm
    conv_lhs => rw [hj]
    ring
  have hidx2 : blockIndex s q (j₂ + m) = blockIndex s q j₂ + m * s := by
    rw [blockIndex_def, blockIndex_def]; ring
  rw [hidx1, gramVec_blockIndex hs hp1 ζ (m + (j₂ - j₁)), ← hidx1, hidx2,
    gramVec_blockIndex hs hp2 ζ m]
  have hcast : ((blockIndex s q j₂ + m * s : ℕ) : ℝ) =
      ((blockIndex s q j₂ + s * m : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, Real.sqrt_mul (Nat.cast_nonneg _), pow_add]
  ring

/-- **Conjugated Gram matrix entry `\eqref{eq:app-Gtilde-entry-clean}` (`\label{lem:Gram-entry}`):**
`⟪e_{j₁}, \widetilde G^{(q)}(\zeta) e_{j₂}⟫_ℂ = (w_{j₁} w_{j₂})^{-1} G^{(q)}_{j₁j₂}(\zeta)`. -/
theorem weightedGramOp_matrixEntry {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β ζ : ℝ}
    (hβ : 0 < β) (hζ0 : 0 ≤ ζ) (hζ : ζ < zetaC s) (j₁ j₂ : ℕ) :
    ⟪l2Basis j₁, weightedGramOp s q β ζ (l2Basis j₂)⟫_ℂ =
      ((unweightedGramEntry s q ζ j₁ j₂ /
        (blockWeight s q β j₁ * blockWeight s q β j₂) : ℝ) : ℂ) := by
  rw [weightedGramOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    weightedSynthOp_apply_basis hs hq hβ hζ0 hζ j₁,
    weightedSynthOp_apply_basis hs hq hβ hζ0 hζ j₂,
    lp.inner_eq_tsum]
  have hterm : ∀ k : ℕ,
      ⟪weightedCol s q β ζ j₁ k, weightedCol s q β ζ j₂ k⟫_ℂ =
        (((gramVec s (blockIndex s q j₁) ζ (blockIndex s q k) *
          gramVec s (blockIndex s q j₂) ζ (blockIndex s q k)) /
          (blockWeight s q β j₁ * blockWeight s q β j₂) : ℝ) : ℂ) := fun k ↦ by
    rw [weightedCol_apply hs hq hζ0 hζ j₁ k, weightedCol_apply hs hq hζ0 hζ j₂ k,
      weightedColCoeff, weightedColCoeff, RCLike.inner_apply, Complex.conj_ofReal]
    push_cast
    ring
  simp_rw [hterm, ← Complex.ofRealCLM_apply]
  have hsum_inner := (lp.summable_inner (𝕜 := ℂ)
    (weightedCol s q β ζ j₁) (weightedCol s q β ζ j₂))
  have hsum_real : Summable fun k : ℕ ↦
      (gramVec s (blockIndex s q j₁) ζ (blockIndex s q k) *
        gramVec s (blockIndex s q j₂) ζ (blockIndex s q k)) /
        (blockWeight s q β j₁ * blockWeight s q β j₂) := by
    rw [← Complex.summable_ofReal]
    refine hsum_inner.congr fun k ↦ ?_
    simpa [Complex.ofRealCLM_apply] using hterm k
  have hts := Complex.ofRealCLM.map_tsum hsum_real
  rw [← hts, tsum_div_const, unweightedGramEntry]

end

end Papers.arxiv_2603_23424
