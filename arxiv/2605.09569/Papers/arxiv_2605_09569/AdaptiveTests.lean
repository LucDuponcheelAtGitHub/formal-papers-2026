module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Knight, Julien Chhor, "Minimax
   optimal submatrix detection: Sharp non-asymptotic rates", arXiv:2605.09569,
   https://arxiv.org/abs/2605.09569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2605_09569.AdaptiveConstituents
public import Papers.arxiv_2605_09569.AdaptiveMaxTrunc
public import Papers.arxiv_2605_09569.LowerBoundGeneral
public import Papers.arxiv_2605_09569.Model
public import Papers.arxiv_2605_09569.UpperBoundTests

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Optimal Adaptive Submatrix Detection Test and Proposition 2

Formalizes Section 3.1 (Proposition 2) and Appendix B.6.4 (Proof of
Proposition 2) of `arXiv:2605.09569v2` under standard Lean axioms, together with a concrete
intended-domain non-vacuity witness (`prop_ada_ub_nonvacuous`).

## Main declarations

* Sparsity-indexed adaptive constituent and aggregate tests:
  `deltaCAda`, `deltaDAda`, `deltaStarParam`, `deltaStarAda`.
* Proposition 2 sharp repair and non-vacuity:
  `prop_ada_ub`, `prop_ada_ub_nonvacuous`.

## Source correspondence

Corresponds to `arxiv-May182026.tex`: Section 3.1 (lines 426–457) and Appendix B.6.4 (lines
2316–2340).

## Formalization Notes

Proposition 2 (`\label{prop_ada_ub}`, line 451 of `arXiv:2605.09569v2`) inherits the additive
shape condition $s_i^* + \log \log d_j \ge C' \log \log d_i$ from Lemma 17
(`\label{lem_ub_ada_max}`, see `AdaptiveMaxTrunc.lean` and `AdaptiveCounterexamples.lean`).
Replacing it by $C' \log \log d_i \le \log d_j + \log(1 + d_i / (s_i^*)^2)$ for $i \neq j$ yields
the minimax-optimal risk bound `prop_ada_ub`.
-/

public section

namespace Papers.arxiv_2605_09569

open MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal

/-! ### 3. Optimal Adaptive Test $\Delta^{*,\mathrm{ada}}$ and Proposition 2 -/
section AdaptiveUpperBound

/-- Adjusted row-sparse aggregated test $\Delta_c(s_1, s_2)$ using equation (432) threshold
`tauAdaMax₁ C_τ s₁ s₂ d₁ d₂`. -/
noncomputable def deltaCAda (s₁ s₂ d₁ d₂ : ℕ) (C_τ h₃ h₄ : ℝ) :
    Matrix (Fin d₁) (Fin d₂) ℝ → ℝ :=
  if 1 ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁) then
    maxTruncChiSqTest₁ s₁ (tauAdaMax₁ C_τ s₁ s₂ d₁ d₂) h₃
  else maxLinTest₁ s₁ h₄

lemma deltaCAda_def (s₁ s₂ d₁ d₂ : ℕ) (C_τ h₃ h₄ : ℝ) : deltaCAda s₁ s₂ d₁ d₂ C_τ h₃ h₄ =
    if 1 ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁) then
      maxTruncChiSqTest₁ s₁ (tauAdaMax₁ C_τ s₁ s₂ d₁ d₂) h₃
    else maxLinTest₁ s₁ h₄ := (rfl)

lemma isBinaryTest_deltaCAda (s₁ s₂ d₁ d₂ : ℕ) (C_τ h₃ h₄ : ℝ) :
    IsBinaryTest (deltaCAda s₁ s₂ d₁ d₂ C_τ h₃ h₄) := by
  rw [deltaCAda_def]; split_ifs
  exacts [isBinaryTest_maxTruncChiSqTest₁ _ _ _, isBinaryTest_maxLinTest₁ _ _]

@[fun_prop] lemma measurable_deltaCAda (s₁ s₂ d₁ d₂ : ℕ) (C_τ h₃ h₄ : ℝ) :
    Measurable (deltaCAda s₁ s₂ d₁ d₂ C_τ h₃ h₄) :=
  (isBinaryTest_deltaCAda s₁ s₂ d₁ d₂ C_τ h₃ h₄).measurable

/-- Transpose-dual adjusted column-sparse aggregated test $\Delta_d(s_1, s_2)$. -/
noncomputable def deltaDAda (s₁ s₂ d₁ d₂ : ℕ) (C_τ h₃' h₄' : ℝ)
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  deltaCAda s₂ s₁ d₂ d₁ C_τ h₃' h₄' Yᵀ

lemma deltaDAda_def (s₁ s₂ d₁ d₂ : ℕ) (C_τ h₃' h₄' : ℝ) :
    deltaDAda s₁ s₂ d₁ d₂ C_τ h₃' h₄' = fun Y ↦ deltaCAda s₂ s₁ d₂ d₁ C_τ h₃' h₄' Yᵀ := (rfl)

lemma isBinaryTest_deltaDAda (s₁ s₂ d₁ d₂ : ℕ) (C_τ h₃' h₄' : ℝ) :
    IsBinaryTest (deltaDAda s₁ s₂ d₁ d₂ C_τ h₃' h₄') :=
  isBinaryTest_comp_transpose (isBinaryTest_deltaCAda s₂ s₁ d₂ d₁ C_τ h₃' h₄')

@[fun_prop] lemma measurable_deltaDAda (s₁ s₂ d₁ d₂ : ℕ) (C_τ h₃' h₄' : ℝ) :
    Measurable (deltaDAda s₁ s₂ d₁ d₂ C_τ h₃' h₄') :=
  (isBinaryTest_deltaDAda s₁ s₂ d₁ d₂ C_τ h₃' h₄').measurable

/-- Sparsity-indexed optimal constituent test $\Delta^*(s_1, s_2)$ from Section 3.1 (lines 430–438),
parameterized by cutoff constants $C_{h_1}, C_{h_1'}, C_{h_2}, C_{h_3}, C_{h_3'}, C_{h_4},
C_{h_4'}$. -/
noncomputable def deltaStarParam (s₁ s₂ d₁ d₂ : ℕ)
    (C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' : ℝ) : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ :=
  let C_τ := max (Real.log (1 + 1 / 2))⁻¹ 2
  if ubRate s₁ s₂ d₁ d₂ = phi s₁ s₂ d₁ d₂ then
    deltaA s₂ d₁ d₂ 2 (C_h₁ * s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2)) C_h₂
  else if ubRate s₁ s₂ d₁ d₂ = phi s₂ s₁ d₂ d₁ then
    deltaB s₁ d₁ d₂ 2 (C_h₁' * s₁ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2)) C_h₂
  else if ubRate s₁ s₂ d₁ d₂ = psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁ then
    deltaCAda s₁ s₂ d₁ d₂ C_τ (uAdaMax₁ C_h₃ C_τ s₁ s₂ d₁ d₂) (adaMaxLinCutoff C_h₄ s₁ d₁)
  else
    deltaDAda s₁ s₂ d₁ d₂ C_τ (uAdaMax₂ C_h₃' C_τ s₁ s₂ d₁ d₂) (adaMaxLinCutoff C_h₄' s₂ d₂)

lemma deltaStarParam_def (s₁ s₂ d₁ d₂ : ℕ) (C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' : ℝ) :
    deltaStarParam s₁ s₂ d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' =
      let C_τ := max (Real.log (1 + 1 / 2))⁻¹ 2
      if ubRate s₁ s₂ d₁ d₂ = phi s₁ s₂ d₁ d₂ then
        deltaA s₂ d₁ d₂ 2 (C_h₁ * s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2)) C_h₂
      else if ubRate s₁ s₂ d₁ d₂ = phi s₂ s₁ d₂ d₁ then
        deltaB s₁ d₁ d₂ 2 (C_h₁' * s₁ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2)) C_h₂
      else if ubRate s₁ s₂ d₁ d₂ = psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁ then
        deltaCAda s₁ s₂ d₁ d₂ C_τ (uAdaMax₁ C_h₃ C_τ s₁ s₂ d₁ d₂) (adaMaxLinCutoff C_h₄ s₁ d₁)
      else
        deltaDAda s₁ s₂ d₁ d₂ C_τ (uAdaMax₂ C_h₃' C_τ s₁ s₂ d₁ d₂)
          (adaMaxLinCutoff C_h₄' s₂ d₂) := (rfl)

lemma isBinaryTest_deltaStarParam (s₁ s₂ d₁ d₂ : ℕ) (C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' : ℝ) :
    IsBinaryTest (deltaStarParam s₁ s₂ d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄') := by
  rw [deltaStarParam_def]; split_ifs
  exacts [isBinaryTest_deltaA _ _ _ _ _ _, isBinaryTest_deltaB _ _ _ _ _ _,
    isBinaryTest_deltaCAda _ _ _ _ _ _ _, isBinaryTest_deltaDAda _ _ _ _ _ _ _]

@[fun_prop] lemma measurable_deltaStarParam (s₁ s₂ d₁ d₂ : ℕ)
    (C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' : ℝ) :
    Measurable (deltaStarParam s₁ s₂ d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄') :=
  (isBinaryTest_deltaStarParam s₁ s₂ d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄').measurable

/-- Proposed minimax-optimal adaptive test
$\Delta^{*,\mathrm{ada}} = \max_{(s_1, s_2) \in \Omega} \Delta^*(s_1, s_2)$ over the dyadic grid
$\Omega = \Omega(d_1) \times \Omega(d_2)$ from equations (436) and (440). -/
noncomputable def deltaStarAda (d₁ d₂ : ℕ) (C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' : ℝ) :
    Matrix (Fin d₁) (Fin d₂) ℝ → ℝ :=
  finsetMaxTest (dyadicGrid d₁ ×ˢ dyadicGrid d₂) fun p ↦
    deltaStarParam p.1 p.2 d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄'

lemma deltaStarAda_def (d₁ d₂ : ℕ) (C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' : ℝ) :
    deltaStarAda d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' =
      finsetMaxTest (dyadicGrid d₁ ×ˢ dyadicGrid d₂) fun p ↦
        deltaStarParam p.1 p.2 d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' := (rfl)

lemma isBinaryTest_deltaStarAda (d₁ d₂ : ℕ) (C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' : ℝ) :
    IsBinaryTest (deltaStarAda d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄') :=
  isBinaryTest_finsetMaxTest _ _ fun _ _ ↦ isBinaryTest_deltaStarParam _ _ _ _ _ _ _ _ _ _ _

@[fun_prop] lemma measurable_deltaStarAda (d₁ d₂ : ℕ)
    (C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' : ℝ) :
    Measurable (deltaStarAda d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄') :=
  (isBinaryTest_deltaStarAda d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄').measurable

private lemma psi_self_add_beta_eq_phi {d₁ d₂ s₂ : ℕ} (hd₁ : 1 ≤ d₁) :
    psi d₁ s₂ d₁ d₂ + beta s₂ d₁ d₂ d₁ = phi d₁ s₂ d₁ d₂ := by
  have hd₁p : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hb0 : beta s₂ d₁ d₂ d₁ = 0 := by
    rw [beta_def, Nat.choose_self, Nat.cast_one, Real.log_one, mul_zero, ite_self]
  rw [hb0, add_zero, psi_def, phi_def, Nat.choose_self, Nat.cast_one, mul_one, Real.log_exp,
    mul_one]
  congr 1; field_simp [hd₁p.ne']

private lemma half_le_div_mul_log_choose_of_lt {p₁ p₂ d₁ d₂ : ℕ} (hd₁ : 8 ≤ d₁) (hp₁ : 1 ≤ p₁)
    (hp₁_lt : p₁ < d₁)
    (hr1 : 1 ≤ (d₂ : ℝ) / (p₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose p₁)) :
    (1 / 2 : ℝ) ≤ (d₂ : ℝ) / (p₂ : ℝ) ^ 2 * Real.log (d₁.choose p₁ : ℝ) := by
  have hch_ge : d₁ ≤ d₁.choose p₁ := le_choose_of_lt hp₁ hp₁_lt
  have he8 : Real.exp 1 ≤ (d₁.choose p₁ : ℝ) :=
    (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 8)).le.trans
      (by exact_mod_cast hd₁.trans hch_ge)
  have hlog_ge1 : 1 ≤ Real.log (d₁.choose p₁ : ℝ) := by
    simpa using Real.log_le_log (Real.exp_pos 1) he8
  have hch_pos : (0 : ℝ) < d₁.choose p₁ := lt_of_lt_of_le (Real.exp_pos 1) he8
  have hle2 : Real.log (Real.exp 1 * d₁.choose p₁) ≤ 2 * Real.log (d₁.choose p₁ : ℝ) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hch_pos.ne', Real.log_exp]
    linarith only [hlog_ge1]
  have hmul := mul_le_mul_of_nonneg_left hle2 (by positivity : 0 ≤ (d₂ : ℝ) / (p₂ : ℝ) ^ 2)
  linarith only [hr1, hmul]

/-- Every rejection of `deltaStarAda` under $\mathbb{P}_0$ implies rejection by one of the seven
adaptive constituent tests (`linTest`, `adaTruncChiSqTest₁`, `adaTruncChiSqTest₂`,
`adaMaxTruncChiSqTest₁`, `adaMaxTruncChiSqTest₂`, `adaMaxLinTest₁`, `adaMaxLinTest₂`). -/
private lemma prob_deltaStarAda_null_le {d₁ d₂ : ℕ} (hd₁ : 8 ≤ d₁) (hd₂ : 8 ≤ d₂)
    (C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' : ℝ) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
      {Y | deltaStarAda d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' Y = 1} ≤
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | linTest C_h₂ Y = 1} +
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
        {Y | adaTruncChiSqTest₁ 1 C_h₁ d₁ d₂ Y = 1} +
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
        {Y | adaTruncChiSqTest₂ 1 C_h₁' d₁ d₂ Y = 1} +
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
        {Y | adaMaxTruncChiSqTest₁ C_h₃ (1 / 2) d₁ d₂ Y = 1} +
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
        {Y | adaMaxTruncChiSqTest₂ C_h₃' (1 / 2) d₁ d₂ Y = 1} +
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | adaMaxLinTest₁ d₁ d₂ C_h₄ Y = 1} +
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | adaMaxLinTest₂ d₁ d₂ C_h₄' Y = 1} := by
  let E1 : Set (Matrix (Fin d₁) (Fin d₂) ℝ) := {Y | linTest C_h₂ Y = 1}
  let E2 : Set (Matrix (Fin d₁) (Fin d₂) ℝ) := {Y | adaTruncChiSqTest₁ 1 C_h₁ d₁ d₂ Y = 1}
  let E3 : Set (Matrix (Fin d₁) (Fin d₂) ℝ) := {Y | adaTruncChiSqTest₂ 1 C_h₁' d₁ d₂ Y = 1}
  let E4 : Set (Matrix (Fin d₁) (Fin d₂) ℝ) :=
    {Y | adaMaxTruncChiSqTest₁ C_h₃ (1 / 2) d₁ d₂ Y = 1}
  let E5 : Set (Matrix (Fin d₁) (Fin d₂) ℝ) :=
    {Y | adaMaxTruncChiSqTest₂ C_h₃' (1 / 2) d₁ d₂ Y = 1}
  let E6 : Set (Matrix (Fin d₁) (Fin d₂) ℝ) := {Y | adaMaxLinTest₁ d₁ d₂ C_h₄ Y = 1}
  let E7 : Set (Matrix (Fin d₁) (Fin d₂) ℝ) := {Y | adaMaxLinTest₂ d₁ d₂ C_h₄' Y = 1}
  have hsub : {Y | deltaStarAda d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄' Y = 1} ⊆
      (((((E1 ∪ E2) ∪ E3) ∪ E4) ∪ E5) ∪ E6) ∪ E7 := by
    intro Y hY
    rw [Set.mem_ofPred_eq, deltaStarAda_def,
      finsetMaxTest_eq_one_iff (fun _ _ ↦ isBinaryTest_deltaStarParam _ _ _ _ _ _ _ _ _ _ _)] at hY
    obtain ⟨⟨p₁, p₂⟩, hp_mem, hp1⟩ := hY
    obtain ⟨hp₁_dyad, hp₂_dyad⟩ := Finset.mem_product.mp hp_mem
    have hp₁_1 : 1 ≤ p₁ := pos_of_mem_dyadicGrid (by omega) hp₁_dyad
    have hp₁_d : p₁ ≤ d₁ := le_of_mem_dyadicGrid hp₁_dyad
    have hp₂_1 : 1 ≤ p₂ := pos_of_mem_dyadicGrid (by omega) hp₂_dyad
    have hp₂_d : p₂ ≤ d₂ := le_of_mem_dyadicGrid hp₂_dyad
    dsimp only at hp1
    rw [deltaStarParam_def] at hp1
    dsimp only at hp1
    split_ifs at hp1 with h_phi12 h_phi21 h_psi12
    · rw [deltaA_def] at hp1
      split_ifs at hp1 with hr
      · have hp₂_grid : p₂ ∈ adaTruncChiSqGrid 1 d₂ := by
          have hp₂p : (0 : ℝ) < p₂ := Nat.cast_pos.mpr hp₂_1
          exact mem_adaTruncChiSqGrid_iff.mpr
            ⟨hp₂_dyad, by linarith [(le_div_iff₀ (sq_pos_of_pos hp₂p)).mp hr], hp₂_1⟩
        have hge1 : truncChiSqTest₁Ge (tauTruncChiSq₁ (max (Real.log (1 + 1))⁻¹ 2) p₂ d₂)
            (C_h₁ * p₂ * Real.log (1 + (d₂ : ℝ) / (p₂ : ℝ) ^ 2)) Y = 1 := by
          rw [max_inv_log_one_add_one_eq_two]
          exact truncChiSqTest₁Ge_eq_one_iff _ _ _ |>.mpr
            ((truncChiSqTest₁_eq_one_iff _ _ _).mp hp1).le
        have hE2 : Y ∈ E2 := by
          simp only [E2, Set.mem_ofPred_eq, adaTruncChiSqTest₁_def,
            finsetMaxTest_eq_one_iff (fun _ _ ↦ isBinaryTest_truncChiSqTest₁Ge _ _)]
          exact ⟨p₂, hp₂_grid, hge1⟩
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hE2)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hp1)))))
    · rw [deltaB_apply] at hp1
      split_ifs at hp1 with hr
      · have hp₁_grid : p₁ ∈ adaTruncChiSqGrid 1 d₁ := by
          have hp₁p : (0 : ℝ) < p₁ := Nat.cast_pos.mpr hp₁_1
          exact mem_adaTruncChiSqGrid_iff.mpr
            ⟨hp₁_dyad, by linarith [(le_div_iff₀ (sq_pos_of_pos hp₁p)).mp hr], hp₁_1⟩
        have hge1 : truncChiSqTest₁Ge (tauTruncChiSq₁ (max (Real.log (1 + 1))⁻¹ 2) p₁ d₁)
            (C_h₁' * p₁ * Real.log (1 + (d₁ : ℝ) / (p₁ : ℝ) ^ 2)) Yᵀ = 1 := by
          rw [max_inv_log_one_add_one_eq_two]
          rw [truncChiSqTest₂_def, tauTruncChiSq₂_def] at hp1
          exact truncChiSqTest₁Ge_eq_one_iff _ _ _ |>.mpr
            ((truncChiSqTest₁_eq_one_iff _ _ _).mp hp1).le
        have hE3 : Y ∈ E3 := by
          simp only [E3, Set.mem_ofPred_eq, adaTruncChiSqTest₂_def, adaTruncChiSqTest₁_def,
            finsetMaxTest_eq_one_iff (fun _ _ ↦ isBinaryTest_truncChiSqTest₁Ge _ _)]
          exact ⟨p₁, hp₁_grid, hge1⟩
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hE3))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hp1)))))
    · have hp₁_lt : p₁ < d₁ := by
        refine lt_of_le_of_ne hp₁_d ?_
        rintro rfl
        exact h_phi12 (h_psi12.trans (psi_self_add_beta_eq_phi (by omega)))
      rw [deltaCAda_def] at hp1
      split_ifs at hp1 with hr
      · have hp_om : (p₁, p₂) ∈ adaMaxOmegaGrid (1 / 2) d₁ d₂ :=
          mem_adaMaxOmegaGrid_iff.mpr
            ⟨hp₁_dyad, hp₂_dyad, half_le_div_mul_log_choose_of_lt hd₁ hp₁_1 hp₁_lt hr⟩
        have hge1 : maxTruncChiSqTest₁Ge p₁
            (tauAdaMax₁ (max (Real.log (1 + 1 / 2))⁻¹ 2) p₁ p₂ d₁ d₂)
            (uAdaMax₁ C_h₃ (max (Real.log (1 + 1 / 2))⁻¹ 2) p₁ p₂ d₁ d₂) Y = 1 :=
          maxTruncChiSqTest₁Ge_eq_one_iff _ _ _ _ |>.mpr
            ((maxTruncChiSqTest₁_eq_one_iff _ _ _ _).mp hp1).le
        have hE4 : Y ∈ E4 := by
          simp only [E4, Set.mem_ofPred_eq, adaMaxTruncChiSqTest₁_def,
            finsetMaxTest_eq_one_iff (fun _ _ ↦ isBinaryTest_maxTruncChiSqTest₁Ge _ _ _)]
          exact ⟨(p₁, p₂), hp_om, hge1⟩
        exact Or.inl (Or.inl (Or.inl (Or.inr hE4)))
      · have hE6 : Y ∈ E6 := by
          simp only [E6, Set.mem_ofPred_eq, adaMaxLinTest₁_def,
            finsetMaxTest_eq_one_iff (fun _ _ ↦ isBinaryTest_maxLinTest₁ _ _)]
          exact ⟨p₁, hp₁_dyad, hp1⟩
        exact Or.inl (Or.inr hE6)
    · have h_psi21 : ubRate p₁ p₂ d₁ d₂ = psi p₂ p₁ d₂ d₁ + beta p₁ p₂ d₁ d₂ :=
        ubRate_eq_of_ne p₁ p₂ d₁ d₂ h_phi12 h_phi21 h_psi12
      have hp₂_lt : p₂ < d₂ := by
        refine lt_of_le_of_ne hp₂_d ?_
        rintro rfl
        exact h_phi21 (h_psi21.trans (psi_self_add_beta_eq_phi (by omega)))
      rw [deltaDAda_def, deltaCAda_def] at hp1
      split_ifs at hp1 with hr
      · have hp_om : (p₂, p₁) ∈ adaMaxOmegaGrid (1 / 2) d₂ d₁ :=
          mem_adaMaxOmegaGrid_iff.mpr
            ⟨hp₂_dyad, hp₁_dyad, half_le_div_mul_log_choose_of_lt hd₂ hp₂_1 hp₂_lt hr⟩
        have hge1 : maxTruncChiSqTest₁Ge p₂
            (tauAdaMax₁ (max (Real.log (1 + 1 / 2))⁻¹ 2) p₂ p₁ d₂ d₁)
            (uAdaMax₁ C_h₃' (max (Real.log (1 + 1 / 2))⁻¹ 2) p₂ p₁ d₂ d₁) Yᵀ = 1 := by
          rw [uAdaMax₂_def] at hp1
          exact maxTruncChiSqTest₁Ge_eq_one_iff _ _ _ _ |>.mpr
            ((maxTruncChiSqTest₁_eq_one_iff _ _ _ _).mp hp1).le
        have hE5 : Y ∈ E5 := by
          simp only [E5, Set.mem_ofPred_eq, adaMaxTruncChiSqTest₂_def, adaMaxTruncChiSqTest₁_def,
            finsetMaxTest_eq_one_iff (fun _ _ ↦ isBinaryTest_maxTruncChiSqTest₁Ge _ _ _)]
          exact ⟨(p₂, p₁), hp_om, hge1⟩
        exact Or.inl (Or.inl (Or.inr hE5))
      · have hE7 : Y ∈ E7 := by
          simp only [E7, Set.mem_ofPred_eq, adaMaxLinTest₂_def, adaMaxLinTest₁_def,
            finsetMaxTest_eq_one_iff (fun _ _ ↦ isBinaryTest_maxLinTest₁ _ _)]
          exact ⟨p₂, hp₂_dyad, hp1⟩
        exact Or.inr hE7
  refine (measureReal_mono hsub).trans ?_
  have u1 := measureReal_union_le (μ := obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ))
    (((((E1 ∪ E2) ∪ E3) ∪ E4) ∪ E5) ∪ E6) E7
  have u2 := measureReal_union_le (μ := obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ))
    ((((E1 ∪ E2) ∪ E3) ∪ E4) ∪ E5) E6
  have u3 := measureReal_union_le (μ := obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ))
    (((E1 ∪ E2) ∪ E3) ∪ E4) E5
  have u4 := measureReal_union_le (μ := obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ))
    ((E1 ∪ E2) ∪ E3) E4
  have u5 := measureReal_union_le (μ := obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)) (E1 ∪ E2) E3
  have u6 := measureReal_union_le (μ := obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)) E1 E2
  linarith only [u1, u2, u3, u4, u5, u6]

/-- At the lower dyadic grid point $(p_1, p_2)$ satisfying $1 \le p_i \le s_i \le 2 p_i$, the
minimax rate is preserved up to a factor of $32$:
`mainRate p₁ p₂ d₁ d₂ ≤ 32 * mainRate s₁ s₂ d₁ d₂`. -/
private lemma mainRate_le_thirty_two_mul_of_dyadic_le {p₁ p₂ s₁ s₂ d₁ d₂ : ℕ}
    (hp₁ : 1 ≤ p₁) (hp₁_le : p₁ ≤ s₁) (hs₁_2 : s₁ ≤ 2 * p₁) (hs₁d : s₁ ≤ d₁)
    (hp₂ : 1 ≤ p₂) (hp₂_le : p₂ ≤ s₂) (hs₂_2 : s₂ ≤ 2 * p₂) (hs₂d : s₂ ≤ d₂) :
    mainRate p₁ p₂ d₁ d₂ ≤ 32 * mainRate s₁ s₂ d₁ d₂ := by
  have hs₁ : 1 ≤ s₁ := hp₁.trans hp₁_le
  have hs₂ : 1 ≤ s₂ := hp₂.trans hp₂_le
  have phi_bd : ∀ {q₁ q₂ r₁ r₂ m₁ m₂ : ℕ}, 1 ≤ q₁ → 1 ≤ r₁ → r₁ ≤ 2 * q₁ →
      1 ≤ q₂ → 1 ≤ r₂ → r₂ ≤ 2 * q₂ → phi q₁ q₂ m₁ m₂ ≤ 16 * phi r₁ r₂ m₁ m₂ := by
    intro q₁ q₂ r₁ r₂ m₁ m₂ hq₁ hr₁0 hr₁ hq₂ hr₂0 hr₂
    have hq₁p : (0 : ℝ) < q₁ := Nat.cast_pos.mpr hq₁
    have hq₂p : (0 : ℝ) < q₂ := Nat.cast_pos.mpr hq₂
    have hr₁p : (0 : ℝ) < r₁ := Nat.cast_pos.mpr hr₁0
    have hr₂p : (0 : ℝ) < r₂ := Nat.cast_pos.mpr hr₂0
    have hd1 : (m₁ : ℝ) / (q₁ : ℝ) ^ 2 ≤ 4 * ((m₁ : ℝ) / (r₁ : ℝ) ^ 2) := by
      have hsq : (r₁ : ℝ) ^ 2 ≤ 4 * (q₁ : ℝ) ^ 2 := by
        have hc : (r₁ : ℝ) ≤ 2 * q₁ := by exact_mod_cast hr₁
        nlinarith only [hc, hq₁p]
      rw [show 4 * ((m₁ : ℝ) / (r₁ : ℝ) ^ 2) = (m₁ : ℝ) / ((r₁ : ℝ) ^ 2 / 4) by field_simp]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg m₁) (by positivity) (by linarith only [hsq])
    have hd2 : (m₂ : ℝ) / (q₂ : ℝ) ^ 2 ≤ 4 * ((m₂ : ℝ) / (r₂ : ℝ) ^ 2) := by
      have hsq : (r₂ : ℝ) ^ 2 ≤ 4 * (q₂ : ℝ) ^ 2 := by
        have hc : (r₂ : ℝ) ≤ 2 * q₂ := by exact_mod_cast hr₂
        nlinarith only [hc, hq₂p]
      rw [show 4 * ((m₂ : ℝ) / (r₂ : ℝ) ^ 2) = (m₂ : ℝ) / ((r₂ : ℝ) ^ 2 / 4) by field_simp]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg m₂) (by positivity) (by linarith only [hsq])
    have hlog : Real.log (1 + (m₂ : ℝ) / (q₂ : ℝ) ^ 2) ≤
        4 * Real.log (1 + (m₂ : ℝ) / (r₂ : ℝ) ^ 2) :=
      (Real.log_le_log (by positivity) (by linarith only [hd2])).trans
        (log_one_add_mul_le_mul_log_one_add (by positivity) (by norm_num))
    rw [phi_def, phi_def]
    calc (m₁ : ℝ) / (q₁ : ℝ) ^ 2 * Real.log (1 + (m₂ : ℝ) / (q₂ : ℝ) ^ 2)
        ≤ (4 * ((m₁ : ℝ) / (r₁ : ℝ) ^ 2)) * (4 * Real.log (1 + (m₂ : ℝ) / (r₂ : ℝ) ^ 2)) :=
          mul_le_mul hd1 hlog (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
            (by positivity)
      _ = 16 * ((m₁ : ℝ) / (r₁ : ℝ) ^ 2 * Real.log (1 + (m₂ : ℝ) / (r₂ : ℝ) ^ 2)) := by ring
  have hphi12 := phi_bd (m₁ := d₁) (m₂ := d₂) hp₁ hs₁ hs₁_2 hp₂ hs₂ hs₂_2
  have hphi21 := phi_bd (m₁ := d₂) (m₂ := d₁) hp₂ hs₂ hs₂_2 hp₁ hs₁ hs₁_2
  have hmin_phi : min (phi p₁ p₂ d₁ d₂) (phi p₂ p₁ d₂ d₁) ≤
      16 * min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁) := by
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    exact min_le_min hphi12 hphi21
  by_cases h2_both : 2 * s₁ ≤ d₁ ∧ 2 * s₂ ≤ d₂
  · have psi_bd : ∀ {q₁ q₂ r₁ r₂ m₁ m₂ : ℕ}, 1 ≤ q₁ → q₁ ≤ r₁ → r₁ ≤ 2 * q₁ → 2 * r₁ ≤ m₁ →
        1 ≤ q₂ → 1 ≤ r₂ → r₂ ≤ 2 * q₂ → psi q₁ q₂ m₁ m₂ ≤ 8 * psi r₁ r₂ m₁ m₂ := by
      intro q₁ q₂ r₁ r₂ m₁ m₂ hq₁ hqr₁ hr₁ hm₁ hq₂ hr₂0 hr₂
      have hq₁p : (0 : ℝ) < q₁ := Nat.cast_pos.mpr hq₁
      have hq₂p : (0 : ℝ) < q₂ := Nat.cast_pos.mpr hq₂
      have hr₁p : (0 : ℝ) < r₁ := Nat.cast_pos.mpr (hq₁.trans hqr₁)
      have hr₂p : (0 : ℝ) < r₂ := Nat.cast_pos.mpr hr₂0
      have hinv : (q₁ : ℝ)⁻¹ ≤ 2 * (r₁ : ℝ)⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hq₁p hr₁p]
        have hc : (r₁ : ℝ) ≤ 2 * q₁ := by exact_mod_cast hr₁
        linarith only [hc]
      have hch_le : m₁.choose q₁ ≤ m₁.choose r₁ := choose_mono_left_of_two_mul_le hqr₁ hm₁
      have hch_q1_pos : (0 : ℝ) < m₁.choose q₁ := by exact_mod_cast Nat.choose_pos (by omega)
      have hlog_ch : Real.log (Real.exp 1 * m₁.choose q₁) ≤
          Real.log (Real.exp 1 * m₁.choose r₁) :=
        Real.log_le_log (by positivity)
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hch_le) (Real.exp_pos 1).le)
      have hd2 : (m₂ : ℝ) / (q₂ : ℝ) ^ 2 ≤ 4 * ((m₂ : ℝ) / (r₂ : ℝ) ^ 2) := by
        have hsq : (r₂ : ℝ) ^ 2 ≤ 4 * (q₂ : ℝ) ^ 2 := by
          have hc : (r₂ : ℝ) ≤ 2 * q₂ := by exact_mod_cast hr₂
          nlinarith only [hc, hq₂p]
        rw [show 4 * ((m₂ : ℝ) / (r₂ : ℝ) ^ 2) = (m₂ : ℝ) / ((r₂ : ℝ) ^ 2 / 4) by field_simp]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg m₂) (by positivity)
          (by linarith only [hsq])
      have hlog_ch_nn : 0 ≤ Real.log (Real.exp 1 * m₁.choose q₁) :=
        (Real.log_pos (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos)
          (le_mul_of_one_le_right (Real.exp_pos 1).le
            (by exact_mod_cast Nat.choose_pos (by omega))))).le
      have hprod : (m₂ : ℝ) / (q₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * m₁.choose q₁) ≤
          4 * ((m₂ : ℝ) / (r₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * m₁.choose r₁)) := by
        calc (m₂ : ℝ) / (q₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * m₁.choose q₁)
            ≤ (4 * ((m₂ : ℝ) / (r₂ : ℝ) ^ 2)) * Real.log (Real.exp 1 * m₁.choose r₁) :=
              mul_le_mul hd2 hlog_ch hlog_ch_nn (by positivity)
          _ = 4 * ((m₂ : ℝ) / (r₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * m₁.choose r₁)) := by ring
      have hlog1 : Real.log (1 + (m₂ : ℝ) / (q₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * m₁.choose q₁)) ≤
          4 * Real.log (1 + (m₂ : ℝ) / (r₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * m₁.choose r₁)) :=
        (Real.log_le_log (by positivity) (by linarith only [hprod])).trans
          (log_one_add_mul_le_mul_log_one_add
            (mul_nonneg (by positivity) (hlog_ch_nn.trans hlog_ch)) (by norm_num))
      rw [psi_def, psi_def]
      calc (q₁ : ℝ)⁻¹ *
            Real.log (1 + (m₂ : ℝ) / (q₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * m₁.choose q₁))
          ≤ (2 * (r₁ : ℝ)⁻¹) * (4 * Real.log (1 + (m₂ : ℝ) / (r₂ : ℝ) ^ 2 *
              Real.log (Real.exp 1 * m₁.choose r₁))) :=
            mul_le_mul hinv hlog1
              (Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg (by positivity) hlog_ch_nn)))
              (by positivity)
        _ = 8 * ((r₁ : ℝ)⁻¹ * Real.log (1 + (m₂ : ℝ) / (r₂ : ℝ) ^ 2 *
              Real.log (Real.exp 1 * m₁.choose r₁))) := by ring
    have hpsi12 := psi_bd (m₂ := d₂) hp₁ hp₁_le hs₁_2 h2_both.1 hp₂ hs₂ hs₂_2
    have hpsi21 := psi_bd (m₂ := d₁) hp₂ hp₂_le hs₂_2 h2_both.2 hp₁ hs₁ hs₁_2
    have h16 : mainRate p₁ p₂ d₁ d₂ ≤ 16 * mainRate s₁ s₂ d₁ d₂ := by
      rw [mainRate_def, mainRate_def, mul_min_of_nonneg _ _ (by norm_num)]
      refine min_le_min ?_ hmin_phi
      linarith only [hpsi12, hpsi21, psi_nonneg s₁ s₂ d₁ d₂, psi_nonneg s₂ s₁ d₂ d₁]
    linarith only [h16, mainRate_nonneg s₁ s₂ d₁ d₂]
  · have hdense : min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁) ≤ 2 * mainRate s₁ s₂ d₁ d₂ := by
      have dense_side : ∀ {r₁ r₂ m₁ m₂ : ℕ}, 1 ≤ r₁ → r₁ ≤ m₁ → m₁ < 2 * r₁ →
          phi r₁ r₂ m₁ m₂ ≤ 2 * psi r₁ r₂ m₁ m₂ := by
        intro r₁ r₂ m₁ m₂ hr₁ hr₁d hlt
        have hr₁p : (0 : ℝ) < r₁ := Nat.cast_pos.mpr hr₁
        have hdiv : (m₁ : ℝ) / r₁ ≤ 2 :=
          (div_le_iff₀ hr₁p).mpr (by exact_mod_cast (by omega : m₁ ≤ 2 * r₁))
        have hps := div_log_one_add_le_psi (s₂ := r₂) (d₂ := m₂) hr₁d
        calc phi r₁ r₂ m₁ m₂
            = ((m₁ : ℝ) / r₁) * ((r₁ : ℝ)⁻¹ * Real.log (1 + (m₂ : ℝ) / (r₂ : ℝ) ^ 2)) := by
              rw [phi_def]; ring
          _ ≤ 2 * psi r₁ r₂ m₁ m₂ :=
              mul_le_mul hdiv hps
                (mul_nonneg (inv_nonneg.mpr hr₁p.le)
                  (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))) zero_le_two
      have hphi_sum : min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁) ≤
          2 * (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) := by
        rcases lt_or_ge d₁ (2 * s₁) with hlt1 | hge1
        · exact (min_le_left _ _).trans
            ((dense_side hs₁ hs₁d hlt1).trans
              (by linarith [psi_nonneg s₂ s₁ d₂ d₁]))
        · have hlt2 : d₂ < 2 * s₂ := by omega
          exact (min_le_right _ _).trans
            ((dense_side hs₂ hs₂d hlt2).trans
              (by linarith [psi_nonneg s₁ s₂ d₁ d₂]))
      rw [mainRate_def, mul_min_of_nonneg _ _ zero_le_two]
      exact le_min hphi_sum
        (le_mul_of_one_le_left (le_min (phi_nonneg _ _ _ _) (phi_nonneg _ _ _ _)) one_le_two)
    calc mainRate p₁ p₂ d₁ d₂ ≤ min (phi p₁ p₂ d₁ d₂) (phi p₂ p₁ d₂ d₁) := by
          rw [mainRate_def]; exact min_le_right _ _
      _ ≤ 16 * min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁) := hmin_phi
      _ ≤ 16 * (2 * mainRate s₁ s₂ d₁ d₂) :=
          mul_le_mul_of_nonneg_left hdense (by norm_num)
      _ = 32 * mainRate s₁ s₂ d₁ d₂ := by ring

private lemma obsLaw_comp_transpose_real {d₁ d₂ : ℕ} (X : Matrix (Fin d₁) (Fin d₂) ℝ)
    {Δ : Matrix (Fin d₂) (Fin d₁) ℝ → ℝ} (hΔ : Measurable Δ) (v : ℝ) :
    (obsLaw X).real {Y | Δ Yᵀ = v} = (obsLaw Xᵀ).real {Y | Δ Y = v} := by
  have hE : MeasurableSet {Y | Δ Y = v} := hΔ (measurableSet_singleton v)
  have hm : Measurable (@Matrix.transpose (Fin d₁) (Fin d₂) ℝ) := by fun_prop
  change (obsLaw X).real (Matrix.transpose ⁻¹' {Y | Δ Y = v}) = _
  rw [← map_measureReal_apply hm hE, map_transpose_obsLaw]

private lemma prob_deltaA_param_alt_le {p₁ p₂ s₁ s₂ d₁ d₂ : ℕ} {η C_h₁ C_h₂ K μ : ℝ}
    {X : Matrix (Fin d₁) (Fin d₂) ℝ} (hη0 : 0 < η) (hCh₁ : 0 < C_h₁) (hCh₂ : 0 < C_h₂)
    (hp₁ : 1 ≤ p₁) (hp₁_le : p₁ ≤ s₁) (hs₁d : s₁ ≤ d₁)
    (hp₂ : 1 ≤ p₂) (hp₂_le : p₂ ≤ s₂) (hs₂d : s₂ ≤ d₂) (hμ : 0 < μ)
    (hK_1 : 1 ≤ K) (hK_τ : 18 ≤ K) (hK_h : 4 * C_h₁ ≤ K)
    (hK_t1 : 2304 / (η * Real.log 2) ≤ K) (hK_t2 : 4608 * √2 / (η * √(Real.log 2)) ≤ K)
    (hK_lin1 : 4 * C_h₂ ^ 2 / Real.log 2 ≤ K) (hK_lin2 : 8 / (η * Real.log 2) ≤ K)
    (hphi : K * phi p₁ p₂ d₁ d₂ ≤ μ ^ 2) (hX : X ∈ submatrixClass s₁ s₂ d₁ d₂ μ) :
    (obsLaw X).real
      {Y | deltaA p₂ d₁ d₂ 2 (C_h₁ * p₂ * Real.log (1 + (d₂ : ℝ) / (p₂ : ℝ) ^ 2)) C_h₂ Y = 0} ≤
      η / 2 := by
  have hs₁ : 1 ≤ s₁ := hp₁.trans hp₁_le
  have hs₂ : 1 ≤ s₂ := hp₂.trans hp₂_le
  have hp₁p : (0 : ℝ) < p₁ := Nat.cast_pos.mpr hp₁
  have hp₂p : (0 : ℝ) < p₂ := Nat.cast_pos.mpr hp₂
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₁p : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (hs₁.trans hs₁d)
  have hd₂p : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (hs₂.trans hs₂d)
  have hKp : 0 < K := zero_lt_one.trans_le hK_1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [deltaA_def]
  split_ifs with hr
  · obtain ⟨r, hr_eq⟩ : ∃ r : ℝ, r = (d₂ : ℝ) / (p₂ : ℝ) ^ 2 := ⟨_, rfl⟩
    have hr1 : 1 ≤ r := hr_eq ▸ hr
    obtain ⟨M, hM_eq⟩ : ∃ M : ℝ, M = Real.log (1 + r) := ⟨_, rfl⟩
    have hlog2_M : Real.log 2 ≤ M := by
      rw [hM_eq]; exact Real.log_le_log two_pos (by linarith only [hr1])
    have hMp : 0 < M := hlog2.trans_le hlog2_M
    obtain ⟨τ, hτ_eq⟩ : ∃ τ : ℝ, τ = tauTruncChiSq₁ 2 p₂ d₂ := ⟨_, rfl⟩
    have hτ_sq : τ ^ 2 = 2 * M := by
      rw [hτ_eq, tauTruncChiSq₁_def, ← hr_eq, ← hM_eq, Real.sq_sqrt (by positivity)]
    have hτ1 : 1 ≤ τ := by
      rw [hτ_eq, tauTruncChiSq₁_def, ← hr_eq, ← hM_eq, Real.le_sqrt' zero_lt_one, one_pow]
      linarith [two_mul_log_two_gt_one_ada, hlog2_M]
    have hτ0 : 0 ≤ τ := zero_le_one.trans hτ1
    have hexp_τ : Real.exp (-τ ^ 2 / 2) ≤ (1 + r)⁻¹ := by
      have h0 := exp_neg_half_sq_tauTruncChiSq₁_le (le_rfl : (2 : ℝ) ≤ 2) p₂ d₂
      rwa [← hτ_eq, ← hr_eq] at h0
    obtain ⟨q, hq_eq⟩ : ∃ q : ℝ, q = μ * ((s₁ : ℝ) / √(d₁ : ℝ)) := ⟨_, rfl⟩
    have hq_nn : 0 ≤ q := by rw [hq_eq]; positivity
    have hq_sq : K * M ≤ q ^ 2 := by
      have hp1_s1_sq : (p₁ : ℝ) ^ 2 ≤ (s₁ : ℝ) ^ 2 :=
        pow_le_pow_left₀ hp₁p.le (Nat.cast_le.mpr hp₁_le) 2
      have hm := mul_le_mul_of_nonneg_right hphi (by positivity : 0 ≤ (p₁ : ℝ) ^ 2 / d₁)
      rw [phi_def, ← hr_eq, ← hM_eq,
        show K * ((d₁ : ℝ) / (p₁ : ℝ) ^ 2 * M) * ((p₁ : ℝ) ^ 2 / d₁) = K * M from by
          field_simp [hp₁p.ne', hd₁p.ne']] at hm
      have hm2 : μ ^ 2 * ((p₁ : ℝ) ^ 2 / d₁) ≤ q ^ 2 := by
        rw [hq_eq, mul_pow, div_pow, Real.sq_sqrt hd₁p.le]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hp1_s1_sq hd₁p.le) (sq_nonneg μ)
      exact hm.trans hm2
    have hm_τ : 3 * τ ≤ q := by
      have h1 : (3 * τ) ^ 2 ≤ q ^ 2 := by
        rw [mul_pow, hτ_sq]; nlinarith only [hq_sq, hK_τ, hMp]
      nlinarith only [h1, hτ0, hq_nn]
    obtain ⟨h, hh_eq⟩ : ∃ h : ℝ, h = C_h₁ * p₂ * M := ⟨_, rfl⟩
    have hh_alt : 2 * h ≤ (s₂ : ℝ) * q ^ 2 / 2 := by
      have hp2_s2 : (p₂ : ℝ) ≤ s₂ := Nat.cast_le.mpr hp₂_le
      have hh_le : h ≤ C_h₁ * s₂ * M := by rw [hh_eq]; gcongr
      have hsq_s2 := mul_le_mul_of_nonneg_left hq_sq hs₂p.le
      have h4 := mul_le_mul_of_nonneg_right hK_h (mul_nonneg hs₂p.le hMp.le)
      linarith only [hh_le, hsq_s2, h4]
    have hterm1 : 576 / ((s₂ : ℝ) * q ^ 2) ≤ η / 4 := by
      have hs₂1 : (1 : ℝ) ≤ s₂ := by exact_mod_cast hs₂
      have hden : K * Real.log 2 ≤ (s₂ : ℝ) * q ^ 2 :=
        calc K * Real.log 2 = 1 * (K * Real.log 2) := (one_mul _).symm
          _ ≤ (s₂ : ℝ) * (K * M) := mul_le_mul hs₂1 (by gcongr) (by positivity) hs₂p.le
          _ ≤ (s₂ : ℝ) * q ^ 2 := mul_le_mul_of_nonneg_left hq_sq hs₂p.le
      refine (div_le_div_of_nonneg_left (by norm_num) (mul_pos hKp hlog2) hden).trans ?_
      rw [div_le_div_iff₀ (mul_pos hKp hlog2) (by norm_num)]
      have hm := mul_le_mul_of_nonneg_left hK_t1 (mul_pos hη0 hlog2).le
      rw [mul_div_cancel₀ _ (mul_pos hη0 hlog2).ne'] at hm
      linarith only [hm]
    have hterm2 : 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) / ((s₂ : ℝ) * q ^ 2) ^ 2 ≤
        η / 4 := by
      have hτ3 : τ ^ 3 = (2 * √2) * (M * √M) := by
        rw [pow_succ, hτ_sq, hτ_eq, tauTruncChiSq₁_def, ← hr_eq, ← hM_eq, Real.sqrt_mul zero_le_two]
        ring
      have hd₂_le : (d₂ : ℝ) ≤ r * (s₂ : ℝ) ^ 2 := by
        have hd_eq : (d₂ : ℝ) = r * (p₂ : ℝ) ^ 2 := by rw [hr_eq]; field_simp [hp₂p.ne']
        rw [hd_eq]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hp₂p.le (Nat.cast_le.mpr hp₂_le) 2) (by linarith only [hr1])
      have hnum : 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) ≤
          1152 * √2 * (M * √M) * (s₂ : ℝ) ^ 2 := by
        calc 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ)
            ≤ 576 * ((2 * √2) * (M * √M)) * (1 + r)⁻¹ * (r * (s₂ : ℝ) ^ 2) := by
              rw [hτ3]; gcongr
          _ = 1152 * √2 * (M * √M) * (s₂ : ℝ) ^ 2 * (r / (1 + r)) := by ring
          _ ≤ 1152 * √2 * (M * √M) * (s₂ : ℝ) ^ 2 * 1 := by
              gcongr; exact (div_le_one (by linarith only [hr1])).mpr (by linarith only [hr1])
          _ = _ := mul_one _
      have hden_lo : (K * (s₂ : ℝ) * M) ^ 2 ≤ ((s₂ : ℝ) * q ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (by linarith [mul_le_mul_of_nonneg_left hq_sq hs₂p.le]) 2
      have hsqM : √M ≠ 0 := (Real.sqrt_pos.mpr hMp).ne'
      have hstep1 : 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) / ((s₂ : ℝ) * q ^ 2) ^ 2 ≤
          1152 * √2 / (K ^ 2 * √M) := by
        refine (div_le_div₀ (by positivity) hnum (by positivity) hden_lo).trans_eq ?_
        field_simp [hs₂p.ne', hKp.ne', hMp.ne', hsqM]
        rw [Real.sq_sqrt hMp.le]
      have hden2 : K * √(Real.log 2) ≤ K ^ 2 * √M :=
        mul_le_mul (le_self_pow₀ hK_1 (by norm_num)) (Real.sqrt_le_sqrt hlog2_M)
          (Real.sqrt_nonneg _) (by positivity)
      have hηL : 0 < η * √(Real.log 2) := mul_pos hη0 (Real.sqrt_pos.mpr hlog2)
      refine hstep1.trans
        ((div_le_div_of_nonneg_left (by positivity)
          (mul_pos hKp (Real.sqrt_pos.mpr hlog2)) hden2).trans ?_)
      rw [div_le_div_iff₀ (mul_pos hKp (Real.sqrt_pos.mpr hlog2)) (by norm_num)]
      have hm := mul_le_mul_of_nonneg_left hK_t2 hηL.le
      rw [mul_div_cancel₀ _ hηL.ne'] at hm
      linarith only [hm]
    rw [← hr_eq, ← hM_eq, ← hτ_eq, ← hh_eq]
    have h1 := prob_truncChiSqTest₁_alt_le hs₁ hs₁d hs₂ hs₂d hμ hτ1 hX
      (by rwa [← hq_eq]) (by rwa [← hq_eq])
    rw [← hq_eq] at h1
    linarith only [h1, hterm1, hterm2]
  · push Not at hr
    let r := (d₂ : ℝ) / (p₂ : ℝ) ^ 2
    have hr_log : r * Real.log 2 ≤ Real.log (1 + r) := by
      simpa [mul_one, show (1 + 1 : ℝ) = 2 by norm_num] using
        mul_log_one_add_le_log_one_add_mul (x := 1) zero_le_one (by positivity) hr.le
    have hrat_phi : (d₁ : ℝ) * d₂ / ((p₁ : ℝ) ^ 2 * p₂ ^ 2) * Real.log 2 ≤ phi p₁ p₂ d₁ d₂ := by
      rw [phi_def, show (d₁ : ℝ) * d₂ / ((p₁ : ℝ) ^ 2 * p₂ ^ 2) * Real.log 2 =
        (d₁ : ℝ) / (p₁ : ℝ) ^ 2 * (r * Real.log 2) by dsimp [r]; ring]
      exact mul_le_mul_of_nonneg_left hr_log (by positivity)
    let m := μ * ((s₁ : ℝ) * s₂) / √((d₁ : ℝ) * d₂)
    have hm_pos : 0 < m := by positivity
    have hm_sq : K * Real.log 2 ≤ m ^ 2 := by
      have hp_le_s : (p₁ : ℝ) ^ 2 * p₂ ^ 2 ≤ (s₁ : ℝ) ^ 2 * s₂ ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ hp₁p.le (Nat.cast_le.mpr hp₁_le) 2)
          (pow_le_pow_left₀ hp₂p.le (Nat.cast_le.mpr hp₂_le) 2) (by positivity) (by positivity)
      have h1 : K * ((d₁ : ℝ) * d₂ / ((p₁ : ℝ) ^ 2 * p₂ ^ 2) * Real.log 2) ≤ μ ^ 2 :=
        (mul_le_mul_of_nonneg_left hrat_phi hKp.le).trans hphi
      have hm := mul_le_mul_of_nonneg_right h1
        (by positivity : 0 ≤ (p₁ : ℝ) ^ 2 * p₂ ^ 2 / ((d₁ : ℝ) * d₂))
      rw [show K * ((d₁ : ℝ) * d₂ / ((p₁ : ℝ) ^ 2 * p₂ ^ 2) * Real.log 2) *
          ((p₁ : ℝ) ^ 2 * p₂ ^ 2 / ((d₁ : ℝ) * d₂)) = K * Real.log 2 from by
            field_simp [hp₁p.ne', hp₂p.ne', hd₁p.ne', hd₂p.ne']] at hm
      refine hm.trans ?_
      rw [show m ^ 2 = μ ^ 2 * ((s₁ : ℝ) ^ 2 * s₂ ^ 2 / ((d₁ : ℝ) * d₂)) from by
        dsimp [m]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hp_le_s (by positivity)) (sq_nonneg μ)
    have hm_2ch : 2 * C_h₂ ≤ m := by
      have hsq : (2 * C_h₂) ^ 2 ≤ m ^ 2 := by
        have hm1 := mul_le_mul_of_nonneg_right hK_lin1 hlog2.le
        rw [div_mul_cancel₀ _ hlog2.ne'] at hm1
        nlinarith only [hm1, hm_sq]
      nlinarith only [hsq, hCh₂, hm_pos]
    refine (prob_linTest_alt_le hs₁ hs₁d hs₂ hs₂d hμ hX hm_2ch).trans ?_
    change 4 / m ^ 2 ≤ η / 2
    rw [div_le_div_iff₀ (sq_pos_of_pos hm_pos) two_pos]
    have hm2 := mul_le_mul_of_nonneg_left hK_lin2 (mul_pos hη0 hlog2).le
    rw [mul_div_cancel₀ _ (mul_pos hη0 hlog2).ne'] at hm2
    nlinarith only [hm2, hm_sq, hη0]

private lemma psi_add_inv_mul_log_le_local {p₁ p₂ d₁ d₂ : ℕ}
    (hp₁ : 1 ≤ p₁) (hp₁d : p₁ ≤ d₁) (hp₂ : 1 ≤ p₂) (hp₂d : p₂ ≤ d₂)
    (hr1 : 1 ≤ (d₂ : ℝ) / (p₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose p₁)) :
    (p₁ : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) / (p₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose p₁)) +
      ((p₁ : ℝ) * p₂)⁻¹ * Real.log (Real.exp 1 * d₁.choose p₁) ≤
        (1 + (Real.log 2)⁻¹) * (psi p₁ p₂ d₁ d₂ + beta p₂ p₁ d₂ d₁) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp₁p : (0 : ℝ) < p₁ := Nat.cast_pos.mpr hp₁
  have hp₂p : (0 : ℝ) < p₂ := Nat.cast_pos.mpr hp₂
  have hp₂1 : (1 : ℝ) ≤ p₂ := by exact_mod_cast hp₂
  have hd₂p : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (hp₂.trans hp₂d)
  let L : ℝ := Real.log (Real.exp 1 * d₁.choose p₁)
  let r : ℝ := (d₂ : ℝ) / (p₂ : ℝ) ^ 2 * L
  have hlog_bd : Real.log 2 ≤ Real.log (1 + r) := Real.log_le_log two_pos (by linarith)
  have hinv_p1 : (p₁ : ℝ)⁻¹ ≤ (Real.log 2)⁻¹ * psi p₁ p₂ d₁ d₂ := by
    rw [psi_def]
    calc (p₁ : ℝ)⁻¹ = (Real.log 2)⁻¹ * ((p₁ : ℝ)⁻¹ * Real.log 2) := by
          rw [mul_left_comm, inv_mul_cancel₀ hlog2.ne', mul_one]
      _ ≤ (Real.log 2)⁻¹ * ((p₁ : ℝ)⁻¹ * Real.log (1 + r)) := by gcongr
  have hbeta_nn : 0 ≤ beta p₂ p₁ d₂ d₁ := beta_nonneg _ _ _ _
  rcases hr1.eq_or_lt with hr_eq | hr_lt
  · have hL_eq : L = (p₂ : ℝ) ^ 2 / d₂ := by
      have hr_eq' : (d₂ : ℝ) / (p₂ : ℝ) ^ 2 * L = 1 := hr_eq.symm
      field_simp [hp₂p.ne', hd₂p.ne'] at hr_eq' ⊢; linarith
    have hterm2 : ((p₁ : ℝ) * p₂)⁻¹ * L ≤ (p₁ : ℝ)⁻¹ := by
      have hp₂d₂ : (p₂ : ℝ) / d₂ ≤ 1 := (div_le_one hd₂p).mpr (Nat.cast_le.mpr hp₂d)
      calc ((p₁ : ℝ) * p₂)⁻¹ * L = (p₁ : ℝ)⁻¹ * ((p₂ : ℝ) / d₂) := by
            rw [hL_eq, mul_inv]; field_simp [hp₁p.ne', hp₂p.ne', hd₂p.ne']
        _ ≤ (p₁ : ℝ)⁻¹ * 1 := by gcongr
        _ = (p₁ : ℝ)⁻¹ := mul_one _
    have h1 : (p₁ : ℝ)⁻¹ * Real.log (1 + r) + ((p₁ : ℝ) * p₂)⁻¹ * L ≤
        (1 + (Real.log 2)⁻¹) * psi p₁ p₂ d₁ d₂ := by rw [← psi_def]; linarith
    exact h1.trans (by nlinarith [inv_nonneg.mpr hlog2.le])
  · have hbeta_eq : beta p₂ p₁ d₂ d₁ = ((p₁ : ℝ) * p₂)⁻¹ * Real.log (d₁.choose p₁ : ℝ) := by
      rw [beta_def, ite_eq_left_iff.mpr fun hn ↦ absurd hr_lt hn, mul_comm (p₂ : ℝ) (p₁ : ℝ)]
    have hch_pos : (0 : ℝ) < d₁.choose p₁ := by exact_mod_cast Nat.choose_pos hp₁d
    have hL_eq : L = 1 + Real.log (d₁.choose p₁ : ℝ) := by
      dsimp [L]; rw [Real.log_mul (Real.exp_pos 1).ne' hch_pos.ne', Real.log_exp]
    have hinv_p12 : ((p₁ : ℝ) * p₂)⁻¹ ≤ (p₁ : ℝ)⁻¹ := by
      rw [mul_inv, mul_comm (p₁ : ℝ)⁻¹]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hp₁p.le) (inv_le_one_of_one_le₀ hp₂1)
    have h1 : (p₁ : ℝ)⁻¹ * Real.log (1 + r) + ((p₁ : ℝ) * p₂)⁻¹ * L ≤
        (1 + (Real.log 2)⁻¹) * psi p₁ p₂ d₁ d₂ + beta p₂ p₁ d₂ d₁ := by
      rw [hbeta_eq, hL_eq, mul_add, mul_one, ← psi_def]; linarith
    exact h1.trans (by nlinarith [inv_nonneg.mpr hlog2.le])

private lemma prob_deltaCAda_param_alt_le {p₁ p₂ s₁ s₂ d₁ d₂ : ℕ}
    {η C' C_h₃ C_h₄ K₁ C_u K μ : ℝ} {X : Matrix (Fin d₁) (Fin d₂) ℝ}
    (hη0 : 0 < η) (hC' : 0 < C') (hCh₃0 : 0 < C_h₃) (hCh₃1 : C_h₃ < 1)
    (hCh₄0 : 0 < C_h₄) (hCh₄_η : 2 / η ≤ C_h₄ ^ 2)
    (hd₁ : 8 ≤ d₁) (hd₂ : 8 ≤ d₂) (hp₁ : 1 ≤ p₁) (hp₁_le : p₁ ≤ s₁) (hp₁_lt : p₁ < d₁)
    (hs₁d : s₁ ≤ d₁) (hp₂ : 1 ≤ p₂) (hp₂_le : p₂ ≤ s₂) (hs₂_2 : s₂ ≤ 2 * p₂) (hs₂d : s₂ ≤ d₂)
    (hμ : 0 < μ) (hK₁_1 : 1 ≤ K₁) (hK₁_A : 3 + C'⁻¹ ≤ K₁) (hK₁_B : C'⁻¹ ≤ K₁ ^ 2)
    (hCu_m : 9 * √(1 + Real.log (2 / C_h₃)) / Real.log 2 + 9 * C'⁻¹ ≤ C_u)
    (hCu_b : 9 * Real.log (2 / C_h₃) + 9 * (3 + C'⁻¹) ≤ C_u)
    (hK_1 : 1 ≤ K) (hK_τ : 18 * K₁ * max (Real.log (1 + 1 / 2))⁻¹ 2 ≤ K)
    (hK_u : 8 * (1 + (Real.log 2)⁻¹) * C_u ≤ K)
    (hK_t1 : 4608 * (1 + (Real.log 2)⁻¹) / (η * Real.log 2) ≤ K)
    (hK_t2 : 9216 * K₁ ^ 2 *
      (max (Real.log (1 + 1 / 2))⁻¹ 2 * √(max (Real.log (1 + 1 / 2))⁻¹ 2)) /
      (η * √(Real.log 2)) ≤ K)
    (hK_ml : 16 * C_h₄ ^ 2 / Real.log 2 ≤ K)
    (hshape : C' * Real.log (Real.log d₂) ≤ Real.log d₁ + Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2))
    (hpsi : K * (psi p₁ p₂ d₁ d₂ + beta p₂ p₁ d₂ d₁) ≤ μ ^ 2)
    (hX : X ∈ submatrixClass s₁ s₂ d₁ d₂ μ) :
    (obsLaw X).real
      {Y | deltaCAda p₁ p₂ d₁ d₂ (max (Real.log (1 + 1 / 2))⁻¹ 2)
        (uAdaMax₁ C_h₃ (max (Real.log (1 + 1 / 2))⁻¹ 2) p₁ p₂ d₁ d₂)
        (adaMaxLinCutoff C_h₄ p₁ d₁) Y = 0} ≤ η / 2 := by
  have hs₂ : 1 ≤ s₂ := hp₂.trans hp₂_le
  have hp₁d : p₁ ≤ d₁ := hp₁_lt.le
  have hp₂d : p₂ ≤ d₂ := hp₂_le.trans hs₂d
  have hp₁p : (0 : ℝ) < p₁ := Nat.cast_pos.mpr hp₁
  have hp₂p : (0 : ℝ) < p₂ := Nat.cast_pos.mpr hp₂
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₂p : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (by omega)
  have hKp : 0 < K := zero_lt_one.trans_le hK_1
  have hK₁p : 0 < K₁ := zero_lt_one.trans_le hK₁_1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlb1 : 3 ≤ Real.logb 2 (d₁ : ℝ) := three_le_logb_two_of_eight_le hd₁
  have hlb2 : 3 ≤ Real.logb 2 (d₂ : ℝ) := three_le_logb_two_of_eight_le hd₂
  have hch_ge : d₁ ≤ d₁.choose p₁ := le_choose_of_lt hp₁ hp₁_lt
  have hch_pos : (0 : ℝ) < d₁.choose p₁ := by exact_mod_cast (by omega : 0 < d₁.choose p₁)
  obtain ⟨B_p, hBp_eq⟩ : ∃ B_p : ℝ, B_p = Real.log (Real.exp 1 * d₁.choose p₁) := ⟨_, rfl⟩
  have hlog_d1_ge1 : 1 ≤ Real.log (d₁ : ℝ) := by
    have he8 : Real.exp 1 ≤ (d₁ : ℝ) :=
      (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 8)).le.trans
        (by exact_mod_cast hd₁)
    simpa using Real.log_le_log (Real.exp_pos 1) he8
  have hlog_ch_Bp : Real.log (d₁.choose p₁ : ℝ) ≤ B_p := by
    rw [hBp_eq, Real.log_mul (Real.exp_pos 1).ne' hch_pos.ne', Real.log_exp]; linarith
  have hlog_d1_Bp : Real.log (d₁ : ℝ) ≤ B_p :=
    (Real.log_le_log (by positivity) (by exact_mod_cast hch_ge)).trans hlog_ch_Bp
  have hBp_ge1 : 1 ≤ B_p := hlog_d1_ge1.trans hlog_d1_Bp
  obtain ⟨C_τ, hCτ_eq⟩ : ∃ C_τ : ℝ, C_τ = max (Real.log (1 + 1 / 2))⁻¹ 2 := ⟨_, rfl⟩
  have hCτ2 : 2 ≤ C_τ := hCτ_eq ▸ le_max_right _ _
  have hCτ_inv : (Real.log (1 + 1 / 2))⁻¹ ≤ C_τ := hCτ_eq ▸ le_max_left _ _
  have hCτp : 0 < C_τ := by linarith only [hCτ2]
  rw [deltaCAda_def, ← hCτ_eq]
  split_ifs with hr1
  · obtain ⟨r_p, hrp_eq⟩ : ∃ r_p : ℝ, r_p = (d₂ : ℝ) / (p₂ : ℝ) ^ 2 * B_p := ⟨_, rfl⟩
    have hrp1 : 1 ≤ r_p := by rwa [hrp_eq, hBp_eq]
    obtain ⟨M_p, hMp_eq⟩ : ∃ M_p : ℝ, M_p = Real.log (1 + r_p) := ⟨_, rfl⟩
    have hlog2_Mp : Real.log 2 ≤ M_p := by
      rw [hMp_eq]; exact Real.log_le_log two_pos (by linarith only [hrp1])
    have hMp_pos : 0 < M_p := hlog2.trans_le hlog2_Mp
    have hMp_le_rp : M_p ≤ r_p := by
      rw [hMp_eq]; linarith [Real.log_le_sub_one_of_pos (by linarith only [hrp1] : 0 < 1 + r_p)]
    have hd₂s₂_le_rp : (d₂ : ℝ) / (s₂ : ℝ) ^ 2 ≤ r_p := by
      have hd2_le : (d₂ : ℝ) / (s₂ : ℝ) ^ 2 ≤ (d₂ : ℝ) / (p₂ : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg d₂) (sq_pos_of_pos hp₂p)
          (pow_le_pow_left₀ hp₂p.le (Nat.cast_le.mpr hp₂_le) 2)
      exact hd2_le.trans (hrp_eq ▸ le_mul_of_one_le_right (by positivity) hBp_ge1)
    have hlog1_le_Mp : Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) ≤ M_p := by
      rw [hMp_eq]; exact Real.log_le_log (by positivity) (by linarith only [hd₂s₂_le_rp])
    obtain ⟨L_grid, hLg_eq⟩ : ∃ L_grid : ℝ,
        L_grid = Real.log ((d₁.choose p₁ : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂) := ⟨_, rfl⟩
    have hBp_le_Lg : B_p ≤ L_grid := by
      have he9 : Real.exp 1 ≤ Real.logb 2 (d₁ : ℝ) * Real.logb 2 (d₂ : ℝ) :=
        (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 9)).le.trans
          (by nlinarith only [hlb1, hlb2])
      rw [hBp_eq, hLg_eq]
      refine Real.log_le_log (by positivity) ?_
      calc Real.exp 1 * (d₁.choose p₁ : ℝ)
          = (d₁.choose p₁ : ℝ) * Real.exp 1 := mul_comm _ _
        _ ≤ (d₁.choose p₁ : ℝ) * (Real.logb 2 d₁ * Real.logb 2 d₂) :=
            mul_le_mul_of_nonneg_left he9 hch_pos.le
        _ = (d₁.choose p₁ : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂ := (mul_assoc _ _ _).symm
    have hLg_ge1 : 1 ≤ L_grid := hBp_ge1.trans hBp_le_Lg
    have hLg_ub : L_grid ≤ (3 + C'⁻¹) * B_p + C'⁻¹ * M_p := by
      have hlog_lb1 : Real.log (Real.logb 2 (d₁ : ℝ)) ≤ B_p :=
        (Real.log_le_log (by linarith only [hlb1]) (logb_two_le_self_ada d₁)).trans hlog_d1_Bp
      have hlog_lb2 : Real.log (Real.logb 2 (d₂ : ℝ)) ≤ B_p + C'⁻¹ * (B_p + M_p) := by
        have hll : Real.log (Real.log (d₂ : ℝ)) ≤ C'⁻¹ * (B_p + M_p) := by
          have hm := mul_le_mul_of_nonneg_left
            (hshape.trans (add_le_add hlog_d1_Bp hlog1_le_Mp)) (inv_nonneg.mpr hC'.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hC'.ne', one_mul] at hm
        linarith only [log_logb_two_le_add_one hd₂, hll, hBp_ge1]
      rw [hLg_eq, Real.log_mul (by nlinarith only [hch_pos, hlb1]) (by linarith only [hlb2]),
        Real.log_mul hch_pos.ne' (by linarith only [hlb1])]
      linarith only [hlog_ch_Bp, hlog_lb1, hlog_lb2]
    obtain ⟨r_grid, hrg_eq⟩ : ∃ r_grid : ℝ, r_grid = (d₂ : ℝ) / (p₂ : ℝ) ^ 2 * L_grid := ⟨_, rfl⟩
    have hrp_le_rg : r_p ≤ r_grid := by
      rw [hrp_eq, hrg_eq]; exact mul_le_mul_of_nonneg_left hBp_le_Lg (by positivity)
    have hrg1 : 1 ≤ r_grid := hrp1.trans hrp_le_rg
    obtain ⟨M_grid, hMg_eq⟩ : ∃ M_grid : ℝ, M_grid = Real.log (1 + r_grid) := ⟨_, rfl⟩
    have hlog2_Mg : Real.log 2 ≤ M_grid := by
      rw [hMg_eq]; exact Real.log_le_log two_pos (by linarith only [hrg1])
    have hMg_pos : 0 < M_grid := hlog2.trans_le hlog2_Mg
    have hMg_ub : M_grid ≤ 2 * K₁ * M_p := by
      have hd2_rp : (d₂ : ℝ) / (p₂ : ℝ) ^ 2 ≤ r_p := by
        rw [hrp_eq]; exact le_mul_of_one_le_right (by positivity) hBp_ge1
      have hrg_le : r_grid ≤ (3 + C'⁻¹) * r_p + C'⁻¹ * r_p ^ 2 := by
        calc r_grid ≤ (d₂ : ℝ) / (p₂ : ℝ) ^ 2 * ((3 + C'⁻¹) * B_p + C'⁻¹ * M_p) := by
              rw [hrg_eq]; gcongr
          _ = (3 + C'⁻¹) * r_p + C'⁻¹ * ((d₂ : ℝ) / (p₂ : ℝ) ^ 2 * M_p) := by
              rw [hrp_eq]; ring
          _ ≤ (3 + C'⁻¹) * r_p + C'⁻¹ * (r_p * r_p) := by gcongr
          _ = (3 + C'⁻¹) * r_p + C'⁻¹ * r_p ^ 2 := by ring
      have h1_rg : 1 + r_grid ≤ (1 + K₁ * r_p) ^ 2 := by
        have h1 : (3 + C'⁻¹) * r_p ≤ 2 * K₁ * r_p :=
          mul_le_mul_of_nonneg_right (by linarith only [hK₁_A, hK₁_1]) (by linarith only [hrp1])
        have h2 : C'⁻¹ * r_p ^ 2 ≤ K₁ ^ 2 * r_p ^ 2 :=
          mul_le_mul_of_nonneg_right hK₁_B (sq_nonneg r_p)
        nlinarith only [hrg_le, h1, h2]
      have hlog_sq := Real.log_le_log (by linarith only [hrg1]) h1_rg
      rw [Real.log_pow, Nat.cast_ofNat] at hlog_sq
      rw [hMg_eq, hMp_eq]
      exact hlog_sq.trans ((mul_le_mul_of_nonneg_left
        (log_one_add_mul_le_mul_log_one_add (by linarith only [hrp1]) hK₁_1)
        zero_le_two).trans_eq (by ring))
    obtain ⟨τ, hτ_eq⟩ : ∃ τ : ℝ, τ = tauAdaMax₁ C_τ p₁ p₂ d₁ d₂ := ⟨_, rfl⟩
    have hτ1 : 1 ≤ τ := hτ_eq ▸ one_le_tauAdaMax₁ (by norm_num : (0 : ℝ) < 1 / 2) hp₁d hd₁ hd₂
      (half_le_div_mul_log_choose_of_lt hd₁ hp₁ hp₁_lt hr1) hCτ_inv
    have hτ0 : 0 ≤ τ := zero_le_one.trans hτ1
    have hτ_sq : τ ^ 2 = C_τ * M_grid := by
      rw [hτ_eq, tauAdaMax₁_def, ← hLg_eq, ← hrg_eq, ← hMg_eq,
        Real.sq_sqrt (mul_nonneg hCτp.le hMg_pos.le)]
    have hexp_τ : Real.exp (-τ ^ 2 / 2) ≤ (1 + r_grid)⁻¹ := by
      have h0 := exp_neg_half_sq_tauAdaMax₁_le hCτ2 (s₂ := p₂) hp₁d hd₁ hd₂
      rwa [← hτ_eq, ← hLg_eq, ← hrg_eq] at h0
    have hp₁_mu_sq : K * M_p ≤ (p₁ : ℝ) * μ ^ 2 := by
      have hbeta_nn : 0 ≤ beta p₂ p₁ d₂ d₁ := beta_nonneg _ _ _ _
      have hpsi_le : K * psi p₁ p₂ d₁ d₂ ≤ μ ^ 2 :=
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hbeta_nn) hKp.le).trans hpsi
      have hm := mul_le_mul_of_nonneg_left hpsi_le hp₁p.le
      rw [psi_def, ← hBp_eq, ← hrp_eq, ← hMp_eq,
        show (p₁ : ℝ) * (K * ((p₁ : ℝ)⁻¹ * M_p)) = K * M_p from by field_simp [hp₁p.ne']] at hm
      exact hm
    have hp₁_mu_Mg : K / (2 * K₁) * M_grid ≤ (p₁ : ℝ) * μ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hMg_ub
        (div_nonneg hKp.le (by positivity : 0 ≤ 2 * K₁))
      have h2 : K / (2 * K₁) * (2 * K₁ * M_p) = K * M_p := by field_simp [hK₁p.ne']
      linarith only [h1, h2, hp₁_mu_sq]
    have hm_τ : 3 * τ ≤ μ * √(p₁ : ℝ) := by
      have h1 : (3 * τ) ^ 2 ≤ (μ * √(p₁ : ℝ)) ^ 2 := by
        rw [mul_pow, hτ_sq, mul_pow, Real.sq_sqrt hp₁p.le, mul_comm (μ ^ 2)]
        have hcoef : 9 * C_τ ≤ K / (2 * K₁) := by
          rw [le_div_iff₀ (by positivity)]; rw [← hCτ_eq] at hK_τ; linarith only [hK_τ]
        have hm := mul_le_mul_of_nonneg_right hcoef hMg_pos.le
        linarith only [hm, hp₁_mu_Mg]
      have hμp1 : 0 ≤ μ * √(p₁ : ℝ) := by positivity
      nlinarith only [h1, hτ0, hμp1]
    obtain ⟨u, hu_eq⟩ : ∃ u : ℝ, u = uAdaMax₁ C_h₃ C_τ p₁ p₂ d₁ d₂ := ⟨_, rfl⟩
    have hu_ub : u ≤ C_u * ((s₂ : ℝ) * M_p + B_p) := by
      have hlog2c : 0 < Real.log (2 / C_h₃) :=
        Real.log_pos (by rw [one_lt_div hCh₃0]; linarith only [hCh₃1])
      let w := Real.log (2 / C_h₃ * (d₁.choose p₁ : ℝ) * Real.logb 2 d₁ * Real.logb 2 d₂)
      have hw_eq : w = Real.log (2 / C_h₃) + L_grid := by
        dsimp [w]; rw [hLg_eq, mul_assoc (2 / C_h₃), mul_assoc (2 / C_h₃),
          Real.log_mul (by positivity)
            (mul_ne_zero (mul_ne_zero hch_pos.ne' (by linarith only [hlb1]))
              (by linarith only [hlb2]))]
      have hw_nn : 0 ≤ w := by linarith only [hw_eq, hlog2c, hLg_ge1]
      have hw_le : w ≤ (1 + Real.log (2 / C_h₃)) * L_grid := by
        rw [hw_eq]; nlinarith only [hlog2c, hLg_ge1]
      have hd_exp_w : (d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * w ≤
          (√(1 + Real.log (2 / C_h₃)) * (s₂ : ℝ)) ^ 2 := by
        have hp2_s2 : (p₂ : ℝ) ≤ s₂ := Nat.cast_le.mpr hp₂_le
        calc (d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * w
            ≤ (d₂ : ℝ) * (1 + r_grid)⁻¹ * ((1 + Real.log (2 / C_h₃)) * L_grid) := by gcongr
          _ = (1 + Real.log (2 / C_h₃)) * (p₂ : ℝ) ^ 2 * (r_grid / (1 + r_grid)) := by
              rw [hrg_eq]; field_simp [hp₂p.ne']
          _ ≤ (1 + Real.log (2 / C_h₃)) * (s₂ : ℝ) ^ 2 * 1 := by
              gcongr; exact (div_le_one (by linarith only [hrg1])).mpr (by linarith only [hrg1])
          _ = (√(1 + Real.log (2 / C_h₃)) * (s₂ : ℝ)) ^ 2 := by
              rw [mul_one, mul_pow, Real.sq_sqrt (by linarith only [hlog2c])]
      have hsqrt_bd : √((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * w) ≤
          √(1 + Real.log (2 / C_h₃)) / Real.log 2 * ((s₂ : ℝ) * M_p) := by
        have h1 : √((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * w) ≤ √(1 + Real.log (2 / C_h₃)) * s₂ :=
          (Real.sqrt_le_sqrt hd_exp_w).trans_eq (Real.sqrt_sq (by positivity))
        have h1K : 1 ≤ M_p / Real.log 2 := (one_le_div hlog2).mpr hlog2_Mp
        calc √((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * w)
            ≤ (√(1 + Real.log (2 / C_h₃)) * s₂) * 1 := h1.trans_eq (mul_one _).symm
          _ ≤ (√(1 + Real.log (2 / C_h₃)) * s₂) * (M_p / Real.log 2) :=
              mul_le_mul_of_nonneg_left h1K (by positivity)
          _ = √(1 + Real.log (2 / C_h₃)) / Real.log 2 * ((s₂ : ℝ) * M_p) := by ring
      have hs₂1 : (1 : ℝ) ≤ s₂ := by exact_mod_cast hs₂
      have hM_le_s2M : M_p ≤ (s₂ : ℝ) * M_p := le_mul_of_one_le_left hMp_pos.le hs₂1
      have hw_bd : w ≤ (Real.log (2 / C_h₃) + (3 + C'⁻¹)) * B_p + C'⁻¹ * ((s₂ : ℝ) * M_p) := by
        rw [hw_eq]
        have h2a_B : Real.log (2 / C_h₃) ≤ Real.log (2 / C_h₃) * B_p :=
          le_mul_of_one_le_right hlog2c.le hBp_ge1
        have hcm : C'⁻¹ * M_p ≤ C'⁻¹ * ((s₂ : ℝ) * M_p) :=
          mul_le_mul_of_nonneg_left hM_le_s2M (inv_nonneg.mpr hC'.le)
        linarith only [hLg_ub, h2a_B, hcm]
      have hu_rew : u = 9 * (√((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * w) + w) := by
        rw [hu_eq, uAdaMax₁_def, ← hτ_eq]
      calc u = 9 * (√((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * w) + w) := hu_rew
        _ ≤ 9 * (√(1 + Real.log (2 / C_h₃)) / Real.log 2 * ((s₂ : ℝ) * M_p) +
              ((Real.log (2 / C_h₃) + (3 + C'⁻¹)) * B_p + C'⁻¹ * ((s₂ : ℝ) * M_p))) :=
            mul_le_mul_of_nonneg_left (add_le_add hsqrt_bd hw_bd) (by norm_num)
        _ = (9 * √(1 + Real.log (2 / C_h₃)) / Real.log 2 + 9 * C'⁻¹) * ((s₂ : ℝ) * M_p) +
              (9 * Real.log (2 / C_h₃) + 9 * (3 + C'⁻¹)) * B_p := by ring
        _ ≤ C_u * ((s₂ : ℝ) * M_p) + C_u * B_p :=
            add_le_add (mul_le_mul_of_nonneg_right hCu_m (mul_nonneg hs₂p.le hMp_pos.le))
              (mul_le_mul_of_nonneg_right hCu_b (by linarith only [hBp_ge1]))
        _ = C_u * ((s₂ : ℝ) * M_p + B_p) := by ring
    have hs₂_A₀ : K / (2 * (1 + (Real.log 2)⁻¹)) * ((s₂ : ℝ) * M_p + B_p) ≤
        (p₁ : ℝ) * s₂ * μ ^ 2 := by
      have hpb := psi_add_inv_mul_log_le_local hp₁ hp₁d hp₂ hp₂d hr1
      rw [← hBp_eq, ← hrp_eq, ← hMp_eq] at hpb
      have hm1 := mul_le_mul_of_nonneg_left hpb (mul_nonneg hp₁p.le hp₂p.le)
      rw [show (p₁ : ℝ) * p₂ * ((p₁ : ℝ)⁻¹ * M_p + ((p₁ : ℝ) * p₂)⁻¹ * B_p) =
          (p₂ : ℝ) * M_p + B_p from by field_simp [hp₁p.ne', hp₂p.ne']] at hm1
      have hs₂_2p₂ : (s₂ : ℝ) ≤ 2 * p₂ := by exact_mod_cast hs₂_2
      have hp₂_s₂ : (p₂ : ℝ) ≤ s₂ := Nat.cast_le.mpr hp₂_le
      have hsum_le : (s₂ : ℝ) * M_p + B_p ≤ 2 * ((p₂ : ℝ) * M_p + B_p) := by
        nlinarith only [hs₂_2p₂, hMp_pos, hBp_ge1]
      have h2_pos : 0 < 2 * (1 + (Real.log 2)⁻¹) := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ h2_pos]
      calc K * ((s₂ : ℝ) * M_p + B_p)
          ≤ K * (2 * ((p₂ : ℝ) * M_p + B_p)) := mul_le_mul_of_nonneg_left hsum_le hKp.le
        _ ≤ K * (2 * ((p₁ : ℝ) * p₂ * ((1 + (Real.log 2)⁻¹) *
              (psi p₁ p₂ d₁ d₂ + beta p₂ p₁ d₂ d₁)))) := by gcongr
        _ = 2 * (1 + (Real.log 2)⁻¹) * (p₁ : ℝ) * p₂ *
              (K * (psi p₁ p₂ d₁ d₂ + beta p₂ p₁ d₂ d₁)) := by ring
        _ ≤ 2 * (1 + (Real.log 2)⁻¹) * (p₁ : ℝ) * s₂ * μ ^ 2 := by
            have hnn : 0 ≤ psi p₁ p₂ d₁ d₂ + beta p₂ p₁ d₂ d₁ :=
              add_nonneg (psi_nonneg _ _ _ _) (beta_nonneg _ _ _ _)
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left hp₂_s₂ (by positivity))
              hpsi (mul_nonneg hKp.le hnn) (by positivity)
        _ = (p₁ : ℝ) * s₂ * μ ^ 2 * (2 * (1 + (Real.log 2)⁻¹)) := by ring
    have hh_alt : 2 * u ≤ (p₁ : ℝ) * s₂ * μ ^ 2 / 2 := by
      have h2_pos : 0 < 2 * (1 + (Real.log 2)⁻¹) := by positivity
      have h4Cu : 4 * C_u ≤ K / (2 * (1 + (Real.log 2)⁻¹)) := by
        rw [le_div_iff₀ h2_pos]; linarith only [hK_u]
      have hsum_nn : 0 ≤ (s₂ : ℝ) * M_p + B_p := by positivity
      have hm := mul_le_mul_of_nonneg_right h4Cu hsum_nn
      linarith only [hu_ub, hm, hs₂_A₀]
    have hterm1 : 576 / ((p₁ : ℝ) * s₂ * μ ^ 2) ≤ η / 4 := by
      have hs₂1 : (1 : ℝ) ≤ s₂ := by exact_mod_cast hs₂
      have h2_pos : 0 < 2 * (1 + (Real.log 2)⁻¹) := by positivity
      have hden : K / (2 * (1 + (Real.log 2)⁻¹)) * Real.log 2 ≤ (p₁ : ℝ) * s₂ * μ ^ 2 := by
        have h1 : Real.log 2 ≤ (s₂ : ℝ) * M_p + B_p :=
          hlog2_Mp.trans ((le_mul_of_one_le_left hMp_pos.le hs₂1).trans
            (le_add_of_nonneg_right (by linarith only [hBp_ge1])))
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hs₂_A₀
      refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hm := mul_le_mul_of_nonneg_left hK_t1 (mul_pos hη0 hlog2).le
      rw [mul_div_cancel₀ _ (mul_pos hη0 hlog2).ne'] at hm
      have hm2 : 2304 ≤ η * (K / (2 * (1 + (Real.log 2)⁻¹)) * Real.log 2) := by
        rw [show η * (K / (2 * (1 + (Real.log 2)⁻¹)) * Real.log 2) =
          (η * Real.log 2 * K) / (2 * (1 + (Real.log 2)⁻¹)) by ring, le_div_iff₀ h2_pos]
        linarith only [hm]
      linarith only [hm2]
    have hterm2 : 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) /
        ((p₁ : ℝ) * s₂ * μ ^ 2) ^ 2 ≤ η / 4 := by
      have hτ3 : τ ^ 3 = (C_τ * √C_τ) * (M_grid * √M_grid) := by
        rw [pow_succ, hτ_sq, hτ_eq, tauAdaMax₁_def, ← hLg_eq, ← hrg_eq, ← hMg_eq,
          Real.sqrt_mul hCτp.le]; ring
      have hd₂_le : (d₂ : ℝ) ≤ r_grid * (s₂ : ℝ) ^ 2 := by
        have hd_eq : (d₂ : ℝ) = (r_grid / L_grid) * (p₂ : ℝ) ^ 2 := by
          rw [hrg_eq]; field_simp [hp₂p.ne', (zero_lt_one.trans_le hLg_ge1).ne']
        rw [hd_eq]
        exact mul_le_mul (div_le_self (by linarith only [hrg1]) hLg_ge1)
          (pow_le_pow_left₀ hp₂p.le (Nat.cast_le.mpr hp₂_le) 2) (sq_nonneg _)
          (by linarith only [hrg1])
      have hnum : 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) ≤
          576 * (C_τ * √C_τ) * (M_grid * √M_grid) * (s₂ : ℝ) ^ 2 := by
        calc 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ)
            ≤ 576 * ((C_τ * √C_τ) * (M_grid * √M_grid)) * (1 + r_grid)⁻¹ *
                (r_grid * (s₂ : ℝ) ^ 2) := by rw [hτ3]; gcongr
          _ = 576 * (C_τ * √C_τ) * (M_grid * √M_grid) * (s₂ : ℝ) ^ 2 *
                (r_grid / (1 + r_grid)) := by ring
          _ ≤ 576 * (C_τ * √C_τ) * (M_grid * √M_grid) * (s₂ : ℝ) ^ 2 * 1 := by
              gcongr; exact (div_le_one (by linarith only [hrg1])).mpr (by linarith only [hrg1])
          _ = _ := mul_one _
      have hden_lo : (K / (2 * K₁) * (s₂ : ℝ) * M_grid) ^ 2 ≤ ((p₁ : ℝ) * s₂ * μ ^ 2) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        have hm := mul_le_mul_of_nonneg_left hp₁_mu_Mg hs₂p.le
        linarith only [hm]
      have hsqMg : √M_grid ≠ 0 := (Real.sqrt_pos.mpr hMg_pos).ne'
      have hstep1 : 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) /
          ((p₁ : ℝ) * s₂ * μ ^ 2) ^ 2 ≤
          2304 * K₁ ^ 2 * (C_τ * √C_τ) / (K ^ 2 * √M_grid) := by
        refine (div_le_div₀ (by positivity) hnum (by positivity) hden_lo).trans_eq ?_
        field_simp [hs₂p.ne', hKp.ne', hK₁p.ne', hMg_pos.ne', hsqMg]
        rw [Real.sq_sqrt hMg_pos.le]; ring
      have hden2 : K * √(Real.log 2) ≤ K ^ 2 * √M_grid :=
        mul_le_mul (le_self_pow₀ hK_1 (by norm_num)) (Real.sqrt_le_sqrt hlog2_Mg)
          (Real.sqrt_nonneg _) (by positivity)
      have hηL : 0 < η * √(Real.log 2) := mul_pos hη0 (Real.sqrt_pos.mpr hlog2)
      refine hstep1.trans
        ((div_le_div_of_nonneg_left (by positivity)
          (mul_pos hKp (Real.sqrt_pos.mpr hlog2)) hden2).trans ?_)
      rw [div_le_div_iff₀ (mul_pos hKp (Real.sqrt_pos.mpr hlog2)) (by norm_num)]
      rw [← hCτ_eq] at hK_t2
      have hm := mul_le_mul_of_nonneg_left hK_t2 hηL.le
      rw [mul_div_cancel₀ _ hηL.ne'] at hm
      linarith only [hm]
    rw [← hτ_eq, ← hu_eq]
    have h1 := prob_maxTruncChiSqTest₁_alt_le_of_subset hp₁ hp₁_le hs₁d hs₂ hs₂d hμ hτ1 hX
      hm_τ hh_alt
    linarith only [h1, hterm1, hterm2]
  · push Not at hr1
    let r_p := (d₂ : ℝ) / (p₂ : ℝ) ^ 2 * B_p
    have hrp_lt : r_p < 1 := by dsimp [r_p]; rwa [hBp_eq]
    have hrp_nn : 0 ≤ r_p := mul_nonneg (by positivity) (by linarith only [hBp_ge1])
    have hrp_log : r_p * Real.log 2 ≤ Real.log (1 + r_p) := by
      simpa [mul_one, show (1 + 1 : ℝ) = 2 by norm_num] using
        mul_log_one_add_le_log_one_add_mul (x := 1) zero_le_one hrp_nn hrp_lt.le
    have hrat_psi : (d₂ : ℝ) / ((p₁ : ℝ) * p₂ ^ 2) * B_p * Real.log 2 ≤
        psi p₁ p₂ d₁ d₂ + beta p₂ p₁ d₂ d₁ := by
      have h1 : (p₁ : ℝ)⁻¹ * (r_p * Real.log 2) ≤ psi p₁ p₂ d₁ d₂ := by
        rw [psi_def, ← hBp_eq]; exact mul_le_mul_of_nonneg_left hrp_log (by positivity)
      calc (d₂ : ℝ) / ((p₁ : ℝ) * p₂ ^ 2) * B_p * Real.log 2
          = (p₁ : ℝ)⁻¹ * (r_p * Real.log 2) := by dsimp [r_p]; ring
        _ ≤ psi p₁ p₂ d₁ d₂ := h1
        _ ≤ psi p₁ p₂ d₁ d₂ + beta p₂ p₁ d₂ d₁ := le_add_of_nonneg_right (beta_nonneg _ _ _ _)
    let m := μ * ((p₁ : ℝ) * s₂) / √((p₁ : ℝ) * d₂)
    have hm_pos : 0 < m := by positivity
    have hm_sq : K * Real.log 2 * B_p ≤ m ^ 2 := by
      have h1 : K * ((d₂ : ℝ) / ((p₁ : ℝ) * p₂ ^ 2) * B_p * Real.log 2) ≤ μ ^ 2 :=
        (mul_le_mul_of_nonneg_left hrat_psi hKp.le).trans hpsi
      have hm := mul_le_mul_of_nonneg_right h1
        (by positivity : 0 ≤ (p₁ : ℝ) * p₂ ^ 2 / d₂)
      rw [show K * ((d₂ : ℝ) / ((p₁ : ℝ) * p₂ ^ 2) * B_p * Real.log 2) *
          ((p₁ : ℝ) * p₂ ^ 2 / d₂) = K * Real.log 2 * B_p from by
            field_simp [hp₁p.ne', hp₂p.ne', hd₂p.ne']] at hm
      refine hm.trans ?_
      have hp2_s2 : (p₂ : ℝ) ^ 2 ≤ (s₂ : ℝ) ^ 2 :=
        pow_le_pow_left₀ hp₂p.le (Nat.cast_le.mpr hp₂_le) 2
      rw [show m ^ 2 = μ ^ 2 * ((p₁ : ℝ) * s₂ ^ 2 / d₂) from by
        dsimp [m]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hp₁p.ne',
          hd₂p.ne']]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp2_s2 hp₁p.le) hd₂p.le)
        (sq_nonneg μ)
    let h := adaMaxLinCutoff C_h₄ p₁ d₁
    have hprod_ge_e : Real.exp 1 ≤ Real.exp 1 * d₁.choose p₁ * Real.logb 2 d₁ := by
      rw [mul_assoc]
      exact le_mul_of_one_le_right (Real.exp_pos 1).le
        (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.choose_pos hp₁d)
          (by linarith only [hlb1]))
    have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * d₁.choose p₁ * Real.logb 2 d₁) := by
      simpa using Real.log_le_log (Real.exp_pos 1) hprod_ge_e
    have hh_pos : 0 < h := by
      dsimp [h]; rw [adaMaxLinCutoff_def]; exact mul_pos hCh₄0 (Real.sqrt_pos.mpr (by positivity))
    have hh_sq_ge : C_h₄ ^ 2 ≤ h ^ 2 := by
      dsimp [h]; rw [adaMaxLinCutoff_def, mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith only [hlog_ge1, hCh₄0]
    have hh_sq_le : h ^ 2 ≤ 4 * C_h₄ ^ 2 * B_p := by
      have hlb_le_ch : Real.logb 2 (d₁ : ℝ) ≤ Real.exp 1 * d₁.choose p₁ :=
        (logb_two_le_self_ada d₁).trans
          ((by exact_mod_cast hch_ge : (d₁ : ℝ) ≤ d₁.choose p₁).trans
            (le_mul_of_one_le_left hch_pos.le (Real.one_le_exp zero_le_one)))
      have hprod_le_sq : Real.exp 1 * d₁.choose p₁ * Real.logb 2 d₁ ≤
          (Real.exp 1 * d₁.choose p₁) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hlb_le_ch (by positivity)
      have hlog_le_2Bp : Real.log (Real.exp 1 * d₁.choose p₁ * Real.logb 2 d₁) ≤ 2 * B_p := by
        have hl := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 1) hprod_ge_e) hprod_le_sq
        rwa [Real.log_pow, Nat.cast_ofNat, ← hBp_eq] at hl
      dsimp [h]; rw [adaMaxLinCutoff_def, mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith only [hlog_le_2Bp, hCh₄0]
    have h2h_le_m : 2 * h ≤ m := by
      have hsq : (2 * h) ^ 2 ≤ m ^ 2 := by
        have hm1 := mul_le_mul_of_nonneg_right hK_ml hlog2.le
        rw [div_mul_cancel₀ _ hlog2.ne'] at hm1
        have hm2 := mul_le_mul_of_nonneg_right hm1 (by linarith only [hBp_ge1] : 0 ≤ B_p)
        nlinarith only [hh_sq_le, hm2, hm_sq]
      nlinarith only [hsq, hh_pos, hm_pos]
    refine (prob_maxLinTest₁_alt_le_inv_sq_of_subset hp₁ hp₁_le hs₁d hs₂ hs₂d hμ hX
      hh_pos h2h_le_m).trans ?_
    exact (one_div_le_one_div_of_le (by positivity) (hCh₄_η.trans hh_sq_ge)).trans_eq
      (by field_simp [hη0.ne'])

/-- **Minimax Optimal Adaptive Test Risk Bound** (`\ref{prop_ada_ub}`, sharp repair of
Proposition 2). For every $\eta \in (0, 1)$ and $C' > 0$, there exist a constant $C > 0$ and
cutoff parameters $C_{h_1}, C_{h_1'}, C_{h_2}, C_{h_3}, C_{h_3'}, C_{h_4}, C_{h_4'} > 0$ such
that whenever $d_1, d_2 \ge 8$, $1 \le s_1 \le d_1$, $1 \le s_2 \le d_2$, $\mu > 0$,
$C' \log \log d_2 \le \log d_1 + \log(1 + d_2 / s_2^2)$,
$C' \log \log d_1 \le \log d_2 + \log(1 + d_1 / s_1^2)$, and
$\mu^2 \ge C [(\psi_{12} + \psi_{21}) \land \phi_{12} \land \phi_{21}]$, the adaptive test
`deltaStarAda` satisfies `testRisk s₁ s₂ d₁ d₂ μ (deltaStarAda ...) ≤ η`. -/
theorem prop_ada_ub {η C' : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hC' : 0 < C') :
    ∃ C > (0 : ℝ), ∃ C_h₁ > (0 : ℝ), ∃ C_h₁' > (0 : ℝ), ∃ C_h₂ > (0 : ℝ),
      ∃ C_h₃ > (0 : ℝ), ∃ C_h₃' > (0 : ℝ), ∃ C_h₄ > (0 : ℝ), ∃ C_h₄' > (0 : ℝ),
      ∀ {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ},
        8 ≤ d₁ → 8 ≤ d₂ → 1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ → 0 < μ →
        C' * Real.log (Real.log d₂) ≤ Real.log d₁ + Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) →
        C' * Real.log (Real.log d₁) ≤ Real.log d₂ + Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2) →
        C * mainRate s₁ s₂ d₁ d₂ ≤ μ ^ 2 →
        testRisk s₁ s₂ d₁ d₂ μ
          (deltaStarAda d₁ d₂ C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄') ≤ η := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let β : ℝ := η / 14
  have hβ0 : 0 < β := by dsimp [β]; positivity
  have hβ1 : β < 1 := by dsimp [β]; linarith
  have hlog1β : 0 < Real.log (1 / β) := Real.log_pos ((one_lt_div hβ0).mpr hβ1)
  have hlog2β : 0 < Real.log (2 / β) := Real.log_pos (by rw [one_lt_div hβ0]; linarith)
  let C_h₁ : ℝ := 18 * max (Real.log 2)⁻¹ (Real.log (2 / β) / Real.log 2)
  have hCh₁_pos : 0 < C_h₁ := by
    dsimp [C_h₁]; exact mul_pos (by norm_num) (lt_of_lt_of_le (inv_pos.mpr hlog2) (le_max_left _ _))
  let C_h₂ : ℝ := √(2 * Real.log (1 / β))
  have hCh₂_pos : 0 < C_h₂ := Real.sqrt_pos.mpr (by positivity)
  let C_h₃ : ℝ := β
  let C_h₄ : ℝ := max √(1 + Real.log (1 / β)) √(2 / η)
  have hCh₄_pos : 0 < C_h₄ :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) (le_max_left _ _)
  have hCh₄_null : 1 + Real.log (1 / β) ≤ C_h₄ ^ 2 := by
    have hle : √(1 + Real.log (1 / β)) ≤ C_h₄ := le_max_left _ _
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hCh₄_η : 2 / η ≤ C_h₄ ^ 2 := by
    have hle : √(2 / η) ≤ C_h₄ := le_max_right _ _
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  let K₁ : ℝ := max 1 (max (3 + C'⁻¹) (√(C'⁻¹) + 1))
  have hK₁_1 : 1 ≤ K₁ := le_max_left _ _
  have hK₁_A : 3 + C'⁻¹ ≤ K₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hK₁_B : C'⁻¹ ≤ K₁ ^ 2 := by
    have hle : √(C'⁻¹) + 1 ≤ K₁ := (le_max_right _ _).trans (le_max_right _ _)
    have hsq : (√(C'⁻¹)) ^ 2 ≤ K₁ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  let C_u : ℝ := max (9 * √(1 + Real.log (2 / C_h₃)) / Real.log 2 + 9 * C'⁻¹)
    (9 * Real.log (2 / C_h₃) + 9 * (3 + C'⁻¹))
  let C_τ : ℝ := max (Real.log (1 + 1 / 2))⁻¹ 2
  let K_A : ℝ := max (max 18 (4 * C_h₁))
    (max (max (2304 / (η * Real.log 2)) (4608 * √2 / (η * √(Real.log 2))))
      (max (4 * C_h₂ ^ 2 / Real.log 2) (8 / (η * Real.log 2))))
  let K_C : ℝ := max (max (18 * K₁ * C_τ) (8 * (1 + (Real.log 2)⁻¹) * C_u))
    (max (4608 * (1 + (Real.log 2)⁻¹) / (η * Real.log 2))
      (max (9216 * K₁ ^ 2 * (C_τ * √C_τ) / (η * √(Real.log 2)))
        (16 * C_h₄ ^ 2 / Real.log 2)))
  let K : ℝ := max K_A K_C
  have hK_18 : 18 ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hK_1 : 1 ≤ K := by linarith only [hK_18]
  have hKp : 0 < K := zero_lt_one.trans_le hK_1
  obtain ⟨C_rate, hC_rate, hrate⟩ := lem_simplified_rate_for_UB
  refine ⟨32 * C_rate * K, by positivity, C_h₁, hCh₁_pos, C_h₁, hCh₁_pos, C_h₂, hCh₂_pos,
    C_h₃, hβ0, C_h₃, hβ0, C_h₄, hCh₄_pos, C_h₄, hCh₄_pos,
    fun {s₁ s₂ d₁ d₂ μ} hd₁ hd₂ hs₁ hs₁d hs₂ hs₂d hμ hsh12 hsh21 hcond ↦
      testRisk_le_of_sum_le hs₁d hs₂d fun X hX ↦ ?_⟩
  have hnull : (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
      {Y | deltaStarAda d₁ d₂ C_h₁ C_h₁ C_h₂ C_h₃ C_h₃ C_h₄ C_h₄ Y = 1} ≤ η / 2 := by
    have hn1 : (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | linTest C_h₂ Y = 1} ≤ β := by
      refine (prob_linTest_null_le (by omega) (by omega) hCh₂_pos.le).trans_eq ?_
      dsimp [C_h₂]
      rw [Real.sq_sqrt (by positivity),
        show -(2 * Real.log (1 / β)) / 2 = -Real.log (1 / β) by ring,
        Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
    have hCh₁_bound : 18 * max (Real.log (1 + min (1 : ℝ) 1))⁻¹
        (Real.log (2 / β) / Real.log (1 + min (1 : ℝ) 1)) ≤ C_h₁ := by
      rw [min_self, show (1 + 1 : ℝ) = 2 by norm_num]
    have hn2 : (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
        {Y | adaTruncChiSqTest₁ 1 C_h₁ d₁ d₂ Y = 1} ≤ β :=
      prob_adaTruncChiSqTest₁_null_le zero_lt_one (by omega) hβ0 hβ1 hCh₁_bound
    have hn3 : (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
        {Y | adaTruncChiSqTest₂ 1 C_h₁ d₁ d₂ Y = 1} ≤ β := by
      rw [adaTruncChiSqTest₂_def,
        obsLaw_comp_transpose_real 0 (measurable_adaTruncChiSqTest₁ 1 C_h₁ d₂ d₁) 1,
        Matrix.transpose_zero]
      exact prob_adaTruncChiSqTest₁_null_le zero_lt_one (by omega) hβ0 hβ1 hCh₁_bound
    have hn4 : (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
        {Y | adaMaxTruncChiSqTest₁ C_h₃ (1 / 2) d₁ d₂ Y = 1} ≤ β :=
      (prob_adaMaxTruncChiSqTest₁_null_le hβ0 (by linarith) (by norm_num) hd₁ hd₂).trans
        (by linarith)
    have hn5 : (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
        {Y | adaMaxTruncChiSqTest₂ C_h₃ (1 / 2) d₁ d₂ Y = 1} ≤ β := by
      rw [adaMaxTruncChiSqTest₂_def,
        obsLaw_comp_transpose_real 0 (measurable_adaMaxTruncChiSqTest₁ C_h₃ (1 / 2) d₂ d₁) 1,
        Matrix.transpose_zero]
      exact (prob_adaMaxTruncChiSqTest₁_null_le hβ0 (by linarith) (by norm_num) hd₂ hd₁).trans
        (by linarith)
    have hn6 : (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
        {Y | adaMaxLinTest₁ d₁ d₂ C_h₄ Y = 1} ≤ β :=
      prob_adaMaxLinTest₁_null_le (by omega) (by omega) hβ0 hβ1.le hCh₄_pos.le hCh₄_null
    have hn7 : (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
        {Y | adaMaxLinTest₂ d₁ d₂ C_h₄ Y = 1} ≤ β := by
      rw [adaMaxLinTest₂_def,
        obsLaw_comp_transpose_real 0 (measurable_adaMaxLinTest₁ d₂ d₁ C_h₄) 1,
        Matrix.transpose_zero]
      exact prob_adaMaxLinTest₁_null_le (by omega) (by omega) hβ0 hβ1.le hCh₄_pos.le hCh₄_null
    have hsum := prob_deltaStarAda_null_le hd₁ hd₂ C_h₁ C_h₁ C_h₂ C_h₃ C_h₃ C_h₄ C_h₄
    have h7β : 7 * β = η / 2 := by dsimp [β]; ring
    linarith only [hsum, hn1, hn2, hn3, hn4, hn5, hn6, hn7, h7β]
  obtain ⟨p₁, hp₁_dyad, hp₁_1, hp₁_le, hs₁_2⟩ := exists_mem_dyadicGrid_le hs₁ hs₁d
  obtain ⟨p₂, hp₂_dyad, hp₂_1, hp₂_le, hs₂_2⟩ := exists_mem_dyadicGrid_le hs₂ hs₂d
  have hp_mem : (p₁, p₂) ∈ dyadicGrid d₁ ×ˢ dyadicGrid d₂ :=
    Finset.mem_product.mpr ⟨hp₁_dyad, hp₂_dyad⟩
  have hub_p : K * ubRate p₁ p₂ d₁ d₂ ≤ μ ^ 2 := by
    have hmr := mainRate_le_thirty_two_mul_of_dyadic_le hp₁_1 hp₁_le hs₁_2 hs₁d
      hp₂_1 hp₂_le hs₂_2 hs₂d
    have hub := hrate hp₁_1 (hp₁_le.trans hs₁d) hp₂_1 (hp₂_le.trans hs₂d)
    calc K * ubRate p₁ p₂ d₁ d₂
        ≤ K * (C_rate * mainRate p₁ p₂ d₁ d₂) := mul_le_mul_of_nonneg_left hub hKp.le
      _ ≤ K * (C_rate * (32 * mainRate s₁ s₂ d₁ d₂)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmr hC_rate.le) hKp.le
      _ = 32 * C_rate * K * mainRate s₁ s₂ d₁ d₂ := by ring
      _ ≤ μ ^ 2 := hcond
  have halt : (obsLaw X).real
      {Y | deltaStarAda d₁ d₂ C_h₁ C_h₁ C_h₂ C_h₃ C_h₃ C_h₄ C_h₄ Y = 0} ≤ η / 2 := by
    rw [deltaStarAda_def]
    refine (prob_finsetMaxTest_alt_le
      (fun _ _ ↦ isBinaryTest_deltaStarParam _ _ _ _ _ _ _ _ _ _ _) hp_mem X).trans ?_
    dsimp only
    rw [deltaStarParam_def]
    dsimp only
    have hKA : K_A ≤ K := le_max_left _ _
    have hKC : K_C ≤ K := le_max_right _ _
    have hK_h : 4 * C_h₁ ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hKA
    have hK_At1 : 2304 / (η * Real.log 2) ≤ K :=
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hKA
    have hK_At2 : 4608 * √2 / (η * √(Real.log 2)) ≤ K :=
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hKA
    have hK_lin1 : 4 * C_h₂ ^ 2 / Real.log 2 ≤ K :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hKA
    have hK_lin2 : 8 / (η * Real.log 2) ≤ K :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hKA
    have hK_τ : 18 * K₁ * C_τ ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hKC
    have hK_u : 8 * (1 + (Real.log 2)⁻¹) * C_u ≤ K :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hKC
    have hK_Ct1 : 4608 * (1 + (Real.log 2)⁻¹) / (η * Real.log 2) ≤ K :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hKC
    have hK_Ct2 : 9216 * K₁ ^ 2 * (C_τ * √C_τ) / (η * √(Real.log 2)) ≤ K :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hKC
    have hK_ml : 16 * C_h₄ ^ 2 / Real.log 2 ≤ K :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hKC
    split_ifs with h_phi12 h_phi21 h_psi12
    · exact prob_deltaA_param_alt_le hη0 hCh₁_pos hCh₂_pos hp₁_1 hp₁_le hs₁d hp₂_1 hp₂_le hs₂d
        hμ hK_1 hK_18 hK_h hK_At1 hK_At2 hK_lin1 hK_lin2 (h_phi12 ▸ hub_p) hX
    · rw [deltaB_def, obsLaw_comp_transpose_real X (measurable_deltaA _ _ _ _ _ _) 0]
      exact prob_deltaA_param_alt_le hη0 hCh₁_pos hCh₂_pos hp₂_1 hp₂_le hs₂d hp₁_1 hp₁_le hs₁d
        hμ hK_1 hK_18 hK_h hK_At1 hK_At2 hK_lin1 hK_lin2 (h_phi21 ▸ hub_p)
        (mem_submatrixClass_transpose_iff.mpr hX)
    · have hp₁_lt : p₁ < d₁ := by
        refine lt_of_le_of_ne (hp₁_le.trans hs₁d) ?_
        rintro rfl
        exact h_phi12 (h_psi12.trans (psi_self_add_beta_eq_phi (by omega)))
      exact prob_deltaCAda_param_alt_le hη0 hC' hβ0 hβ1 hCh₄_pos hCh₄_η hd₁ hd₂ hp₁_1 hp₁_le
        hp₁_lt hs₁d hp₂_1 hp₂_le hs₂_2 hs₂d hμ hK₁_1 hK₁_A hK₁_B (le_max_left _ _)
        (le_max_right _ _) hK_1 hK_τ hK_u hK_Ct1 hK_Ct2 hK_ml hsh12 (h_psi12 ▸ hub_p) hX
    · have h_psi21 : ubRate p₁ p₂ d₁ d₂ = psi p₂ p₁ d₂ d₁ + beta p₁ p₂ d₁ d₂ :=
        ubRate_eq_of_ne p₁ p₂ d₁ d₂ h_phi12 h_phi21 h_psi12
      have hp₂_lt : p₂ < d₂ := by
        refine lt_of_le_of_ne (hp₂_le.trans hs₂d) ?_
        rintro rfl
        exact h_phi21 (h_psi21.trans (psi_self_add_beta_eq_phi (by omega)))
      rw [deltaDAda_def, uAdaMax₂_def,
        obsLaw_comp_transpose_real X (measurable_deltaCAda _ _ _ _ _ _ _) 0]
      exact prob_deltaCAda_param_alt_le hη0 hC' hβ0 hβ1 hCh₄_pos hCh₄_η hd₂ hd₁ hp₂_1 hp₂_le
        hp₂_lt hs₂d hp₁_1 hp₁_le hs₁_2 hs₁d hμ hK₁_1 hK₁_A hK₁_B (le_max_left _ _)
        (le_max_right _ _) hK_1 hK_τ hK_u hK_Ct1 hK_Ct2 hK_ml hsh21 (h_psi21 ▸ hub_p)
        (mem_submatrixClass_transpose_iff.mpr hX)
  linarith only [hnull, halt]

/-- Concrete intended-domain non-vacuity witness for Proposition 2 (`prop_ada_ub`): at
$d_1 = d_2 = 16$, $s_1 = s_2 = 3$, $\eta = 1 / 2$, and $C' = 1$, all hypotheses of `prop_ada_ub`
hold jointly and yield a concrete signal amplitude $\mu > 0$ at which `deltaStarAda` has worst-case
risk at most $1 / 2$. -/
theorem prop_ada_ub_nonvacuous :
    ∃ μ > (0 : ℝ), ∃ C_h₁ > (0 : ℝ), ∃ C_h₁' > (0 : ℝ), ∃ C_h₂ > (0 : ℝ),
      ∃ C_h₃ > (0 : ℝ), ∃ C_h₃' > (0 : ℝ), ∃ C_h₄ > (0 : ℝ), ∃ C_h₄' > (0 : ℝ),
        testRisk 3 3 16 16 μ
          (deltaStarAda 16 16 C_h₁ C_h₁' C_h₂ C_h₃ C_h₃' C_h₄ C_h₄') ≤ 1 / 2 := by
  obtain ⟨C, hC, C_h₁, h1, C_h₁', h1', C_h₂, h2, C_h₃, h3, C_h₃', h3', C_h₄, h4, C_h₄', h4',
    hmain⟩ := prop_ada_ub (η := 1 / 2) (C' := 1) (by norm_num) (by norm_num) zero_lt_one
  have hlog16 : 0 < Real.log (16 : ℝ) := Real.log_pos (by norm_num)
  have hsh : (1 : ℝ) * Real.log (Real.log (16 : ℝ)) ≤
      Real.log (16 : ℝ) + Real.log (1 + (16 : ℝ) / (3 : ℝ) ^ 2) := by
    have hll : Real.log (Real.log (16 : ℝ)) ≤ Real.log (16 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hlog16
    have hnn : 0 ≤ Real.log (1 + (16 : ℝ) / (3 : ℝ) ^ 2) :=
      Real.log_nonneg (by norm_num)
    linarith only [hll, hnn]
  let μ : ℝ := √(C * mainRate 3 3 16 16 + 1)
  have hmr_nn : 0 ≤ mainRate 3 3 16 16 := mainRate_nonneg 3 3 16 16
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (by positivity)
  have hμ_sq : C * mainRate 3 3 16 16 ≤ μ ^ 2 := by
    dsimp [μ]; rw [Real.sq_sqrt (by positivity)]; linarith
  exact ⟨μ, hμ_pos, C_h₁, h1, C_h₁', h1', C_h₂, h2, C_h₃, h3, C_h₃', h3', C_h₄, h4, C_h₄', h4',
    hmain (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hμ_pos hsh hsh hμ_sq⟩

end AdaptiveUpperBound

end Papers.arxiv_2605_09569
