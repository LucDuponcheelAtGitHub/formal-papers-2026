module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jichao Jiang, Cristian McGee, El Houcine
   Bergou, HanQin Cai, Aritra Dutta, "TACO: Ternary Absolute-max Column-wise One-sparse
   Optimizer for LLM Fine-Tuning", arXiv:2610.02199 (v2), https://arxiv.org/abs/2610.02199.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02199.Selector
public import Mathlib.Analysis.Asymptotics.Theta

/-!
# Spectral $\mu$P-Scaling (`thm:taco_mup`) and Zero-Column Counterexamples

This module formalizes balanced winner counts (`assum:winner_balance`), width-dependent $\mu$P
spectral scaling (`thm:taco_mup`), degenerate single-row concentration, and the zero-column
counterexamples of `arXiv:2610.02199v2`.

## Main declarations

* `winnerCountWith`, `winnerCount`, `activeWinnerCountWith`, `activeWinnerCount`: columnwise
  winner counts and active (nonzero-selected-entry) winner counts across rows.
* `tacoSelectorWith_mul_transpose_eq_diagonal`, `l2_opNorm_tacoDirectionWith_eq_active`,
  `taco_mup_scaling_active_iff`: unconditional active-count Gram identity, exact spectral norm
  formula `‖D‖₂ = (m / n) √(max_i c_act(i))`, and unconditional active-count $\mu$P equivalence.
* `l2_opNorm_tacoDirection_eq`, `taco_mup_scaling_iff`, `taco_mup_scaling_of_balanced`,
  `taco_mup_single_row_concentration`: spectral norm identity and $\mu$P equivalence
  `‖D‖₂ = Θ(√(m / n)) ↔ max_i c_i = Θ(n / m)` when columns are nonzero, plus the degenerate
  single-row concentration identity `‖D‖₂ = m / √n`.
* `erratum_mup_zero_matrix_counterexample`, `erratum_mup_zero_col_counterexample`,
  `erratum_mup_balanced_asymptotic_counterexample`: counterexamples witnessing the zero-column
  omission in `taco.tex` line 449 and `Appendix.tex` lines 360–371.

## Source correspondence

* `taco.tex` lines 444–461.
* `Appendix.tex` lines 346–380.

## Formalization Notes

In `taco.tex` (line 449) and `Appendix.tex` (lines 360–371 of `arXiv:2610.02199v2`), the
unconditional identity `S(G) S(G)ᵀ = diag(c_1, ..., c_m)` and `‖D‖₂ = (m / n) √(max_i c_i)` omit
the case where `G` contains identically zero columns, for which `S(G)` places `0` at the selected
row `i_j`. When any column is zero, `S(G) S(G)ᵀ = diag(c_act(1), ..., c_act(m))` counts only
nonzero-column winners (witnessed by `erratum_mup_zero_matrix_counterexample`,
`erratum_mup_zero_col_counterexample`, and `erratum_mup_balanced_asymptotic_counterexample`). The
displayed formula holds verbatim whenever every column of `G` has at least one nonzero entry.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2610_02199

section MuPScaling

/-- Number of columns `j` in `G` whose `pick`-selected winner is row `i`. -/
noncomputable def winnerCountWith {m n : Type*} [Fintype n] (pick : (m → ℝ) → m)
    (G : Matrix m n ℝ) (i : m) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : n ↦ pick (fun r ↦ G r j) = i).card

/-- Canonical TACO winner count `c_i` under row-index tie-breaking. -/
noncomputable def winnerCount {m n : Type*} [Fintype m] [Fintype n] [Nonempty m] [LinearOrder m]
    (G : Matrix m n ℝ) (i : m) : ℕ :=
  winnerCountWith rowIndexPick G i

theorem winnerCount_def {m n : Type*} [Fintype m] [Fintype n] [Nonempty m] [LinearOrder m]
    (G : Matrix m n ℝ) (i : m) :
    winnerCount G i = winnerCountWith rowIndexPick G i :=
  rfl

/-- Active winner count `c_act(i)`: number of columns `j` whose selected entry `G (pick_j) j` is
nonzero at row `i`. Coincides with `winnerCountWith` whenever every column is nonzero. -/
noncomputable def activeWinnerCountWith {m n : Type*} [Fintype n] (pick : (m → ℝ) → m)
    (G : Matrix m n ℝ) (i : m) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : n ↦ pick (fun r ↦ G r j) = i ∧ G i j ≠ 0).card

/-- Canonical active winner count under row-index tie-breaking. -/
noncomputable def activeWinnerCount {m n : Type*} [Fintype m] [Fintype n] [Nonempty m]
    [LinearOrder m] (G : Matrix m n ℝ) (i : m) : ℕ :=
  activeWinnerCountWith rowIndexPick G i

theorem activeWinnerCount_def {m n : Type*} [Fintype m] [Fintype n] [Nonempty m]
    [LinearOrder m] (G : Matrix m n ℝ) (i : m) :
    activeWinnerCount G i = activeWinnerCountWith rowIndexPick G i :=
  rfl

theorem activeWinnerCountWith_eq_winnerCountWith_of_cols_ne_zero {m n : Type*} [Fintype n]
    {pick : (m → ℝ) → m} (hpick : IsArgmaxAbs pick) {G : Matrix m n ℝ}
    (hcols : ∀ j : n, ∃ i : m, G i j ≠ 0) (i : m) :
    activeWinnerCountWith pick G i = winnerCountWith pick G i := by
  classical
  simp only [activeWinnerCountWith, winnerCountWith]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  rintro rfl
  obtain ⟨r, hr⟩ := hcols j
  have hmax : |G r j| ≤ |G (pick fun k ↦ G k j) j| := hpick (fun k ↦ G k j) r
  exact abs_pos.mp ((abs_pos.mpr hr).trans_le hmax)

/-- Unconditional active-count Gram identity:
`S(G) S(G)ᵀ = diag(c_act(1), ..., c_act(m))` for every matrix `G` and every selector `pick`. -/
theorem tacoSelectorWith_mul_transpose_eq_diagonal {m n : Type*} [Fintype n] [DecidableEq m]
    (pick : (m → ℝ) → m) (G : Matrix m n ℝ) :
    tacoSelectorWith pick G * (tacoSelectorWith pick G)ᵀ =
      Matrix.diagonal (fun i : m ↦ (activeWinnerCountWith pick G i : ℝ)) := by
  classical
  ext i₁ i₂
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.transpose_apply, tacoSelectorWith_def]
  by_cases h12 : i₁ = i₂
  · subst h12
    rw [ite_eq_left rfl, activeWinnerCountWith]
    trans ∑ j : n, if pick (fun r ↦ G r j) = i₁ ∧ G i₁ j ≠ 0 then (1 : ℝ) else 0
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hp : i₁ = pick (fun r ↦ G r j)
      · rw [ite_eq_left hp]
        by_cases hg : G i₁ j = 0
        · simp [hp.symm, hg]
        · have hne : pick (fun r ↦ G r j) = i₁ ∧ G i₁ j ≠ 0 := ⟨hp.symm, hg⟩
          rw [ite_eq_left hne]
          rcases Real.sign_apply_eq_of_ne_zero (G i₁ j) hg with hs | hs <;> rw [hs] <;> norm_num
      · have hne : ¬(pick (fun r ↦ G r j) = i₁ ∧ G i₁ j ≠ 0) := fun h ↦ hp h.1.symm
        rw [ite_eq_right hp, ite_eq_right hne, mul_zero]
    · simp only [Finset.sum_boole]
      congr 2
      ext j
      simp
  · rw [ite_eq_right h12]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hp1 : i₁ = pick (fun r ↦ G r j)
    · have hp2 : i₂ ≠ pick (fun r ↦ G r j) := fun h ↦ h12 (hp1.trans h.symm)
      rw [ite_eq_right hp2, mul_zero]
    · rw [ite_eq_right hp1, zero_mul]

/-- When every column of `G` has a nonzero entry and `pick` maximizes column entry magnitudes,
`S(G) S(G)ᵀ = diag(c_1, ..., c_m)`. -/
theorem tacoSelectorWith_mul_transpose_of_cols_ne_zero {m n : Type*} [Fintype n] [DecidableEq m]
    {pick : (m → ℝ) → m} (hpick : IsArgmaxAbs pick) {G : Matrix m n ℝ}
    (hcols : ∀ j : n, ∃ i : m, G i j ≠ 0) :
    tacoSelectorWith pick G * (tacoSelectorWith pick G)ᵀ =
      Matrix.diagonal (fun i : m ↦ (winnerCountWith pick G i : ℝ)) := by
  rw [tacoSelectorWith_mul_transpose_eq_diagonal]
  congr 1
  ext i
  rw [activeWinnerCountWith_eq_winnerCountWith_of_cols_ne_zero hpick hcols]

private lemma l2_opNorm_tacoSelectorWith_eq_active {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [DecidableEq n] (pick : (m → ℝ) → m) (G : Matrix m n ℝ) :
    (open scoped Matrix.Norms.L2Operator in ‖tacoSelectorWith pick G‖) =
      √(Finset.univ.sup' Finset.univ_nonempty
        (fun i : m ↦ (activeWinnerCountWith pick G i : ℝ))) := by
  classical
  open scoped Matrix.Norms.L2Operator in
  let S := tacoSelectorWith pick G
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : m ↦ (activeWinnerCountWith pick G i : ℝ))
  have hM_nonneg : 0 ≤ M :=
    Finset.le_sup'_of_le (fun i : m ↦ (activeWinnerCountWith pick G i : ℝ))
      (Finset.mem_univ (Classical.arbitrary m)) (Nat.cast_nonneg _)
  have hsq : ‖S‖ ^ 2 = M := by
    have hnormT : ‖S‖ = ‖Sᵀ‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.l2_opNorm_conjTranspose S).symm
    have hgram : ‖Sᵀ‖ * ‖Sᵀ‖ = ‖S * Sᵀ‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
        (Matrix.l2_opNorm_conjTranspose_mul_self (Sᵀ)).symm
    have hdiag : ‖S * Sᵀ‖ = ‖fun i : m ↦ (activeWinnerCountWith pick G i : ℝ)‖ := by
      rw [tacoSelectorWith_mul_transpose_eq_diagonal pick G, Matrix.l2_opNorm_diagonal]
    have hvec : ‖fun i : m ↦ (activeWinnerCountWith pick G i : ℝ)‖ = M := by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg hM_nonneg]
        intro i
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact Finset.le_sup' (fun r : m ↦ (activeWinnerCountWith pick G r : ℝ))
          (Finset.mem_univ i)
      · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
        have hle := norm_le_pi_norm (fun r : m ↦ (activeWinnerCountWith pick G r : ℝ)) i
        rwa [Real.norm_of_nonneg (Nat.cast_nonneg _)] at hle
    calc
      ‖S‖ ^ 2 = ‖S‖ * ‖S‖ := sq _
      _ = ‖Sᵀ‖ * ‖Sᵀ‖ := by rw [hnormT]
      _ = ‖S * Sᵀ‖ := hgram
      _ = M := hdiag.trans hvec
  rw [← Real.sqrt_sq (norm_nonneg S), hsq]

/-- Unconditional spectral norm identity for TACO direction `D = (m / n) * S(G)`:
`‖D‖₂ = (m / n) * √(max_i c_act(i))`. -/
theorem l2_opNorm_tacoDirectionWith_eq_active {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [DecidableEq n] (pick : (m → ℝ) → m) (G : Matrix m n ℝ) :
    (open scoped Matrix.Norms.L2Operator in ‖tacoDirectionWith pick G‖) =
      ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) *
        √(Finset.univ.sup' Finset.univ_nonempty
          (fun i : m ↦ (activeWinnerCountWith pick G i : ℝ))) := by
  open scoped Matrix.Norms.L2Operator in
  have hc : 0 ≤ (Fintype.card m : ℝ) / (Fintype.card n : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [tacoDirectionWith_def, norm_smul, Real.norm_of_nonneg hc,
    l2_opNorm_tacoSelectorWith_eq_active]

/-- Exact spectral norm identity under nonzero columns: when every column of `G` has a nonzero
entry and `pick` maximizes column entry magnitudes, `‖D‖₂ = (m / n) * √(max_i c_i)`. -/
theorem l2_opNorm_tacoDirection_eq {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [DecidableEq n] {pick : (m → ℝ) → m} (hpick : IsArgmaxAbs pick)
    {G : Matrix m n ℝ} (hcols : ∀ j : n, ∃ i : m, G i j ≠ 0) :
    (open scoped Matrix.Norms.L2Operator in ‖tacoDirectionWith pick G‖) =
      ((Fintype.card m : ℝ) / (Fintype.card n : ℝ)) *
        √(Finset.univ.sup' Finset.univ_nonempty (fun i : m ↦ (winnerCountWith pick G i : ℝ))) := by
  rw [l2_opNorm_tacoDirectionWith_eq_active]
  have hfn : (fun i : m ↦ (activeWinnerCountWith pick G i : ℝ)) =
      (fun i : m ↦ (winnerCountWith pick G i : ℝ)) :=
    funext fun i ↦ congrArg Nat.cast
      (activeWinnerCountWith_eq_winnerCountWith_of_cols_ne_zero hpick hcols i)
  rw [hfn]

private lemma isTheta_sqrt_iff_of_nonneg {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) :
    (fun k ↦ √(u k)) =Θ[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ↔
      u =Θ[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  constructor
  · intro h
    have hsq : (fun k ↦ √(u k) * √(u k)) =Θ[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ) * 1) := h.mul h
    refine Filter.EventuallyEq.trans_isTheta
      (Filter.Eventually.of_forall fun k ↦ (Real.mul_self_sqrt (hu k)).symm) ?_
    exact hsq.trans_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ mul_one 1)
  · rintro ⟨hO1, hO2⟩
    rw [Asymptotics.isBigO_iff] at hO1 hO2
    obtain ⟨c1, hc1⟩ := hO1
    obtain ⟨c2, hc2⟩ := hO2
    refine ⟨Asymptotics.isBigO_iff.mpr ⟨√c1, ?_⟩, Asymptotics.isBigO_iff.mpr ⟨√c2, ?_⟩⟩
    · filter_upwards [hc1] with k hk
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_one, mul_one]
      rw [Real.norm_of_nonneg (hu k), norm_one, mul_one] at hk
      exact Real.sqrt_le_sqrt hk
    · filter_upwards [hc2] with k hk
      rw [norm_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [norm_one, Real.norm_of_nonneg (hu k)] at hk
      have hc2_pos : 0 < c2 := by
        by_contra hle
        rw [not_lt] at hle
        have hle0 : c2 * u k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (hu k)
        linarith
      have hdiv : 1 / c2 ≤ u k := (div_le_iff₀' hc2_pos).mpr (by linarith)
      have hsq_le : 1 ≤ √c2 * √(u k) := by
        have h1 : 1 ≤ c2 * u k := by linarith
        calc
          1 = √(1 : ℝ) := Real.sqrt_one.symm
          _ ≤ √(c2 * u k) := Real.sqrt_le_sqrt h1
          _ = √c2 * √(u k) := Real.sqrt_mul hc2_pos.le (u k)
      exact hsq_le

/-- Spectral $\mu$P-scaling equivalence: for any sequence of nonzero-column gradients
`G_k ∈ ℝ^{m_k × n_k}` (`m_k, n_k > 0`), `‖D_k‖₂ = Θ(√(m_k / n_k))` if and only if
`max_i c_i(G_k) = Θ(n_k / m_k)`. -/
theorem taco_mup_scaling_iff {m n : ℕ → ℕ} (hm : ∀ k, 0 < m k) (hn : ∀ k, 0 < n k)
    (G : ∀ k, Matrix (Fin (m k)) (Fin (n k)) ℝ)
    (hcols : ∀ k (j : Fin (n k)), ∃ i : Fin (m k), G k i j ≠ 0) :
    let D := fun k ↦
      have : NeZero (m k) := ⟨(hm k).ne'⟩
      tacoDirection (G k)
    let maxC := fun k ↦
      have : NeZero (m k) := ⟨(hm k).ne'⟩
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m k) ↦ (winnerCount (G k) i : ℝ))
    (fun k ↦ open scoped Matrix.Norms.L2Operator in ‖D k‖) =Θ[Filter.atTop]
        (fun k ↦ √((m k : ℝ) / (n k : ℝ))) ↔
      maxC =Θ[Filter.atTop] (fun k ↦ (n k : ℝ) / (m k : ℝ)) := by
  intro D maxC
  have hr_pos : ∀ k, 0 < (m k : ℝ) / (n k : ℝ) := fun k ↦
    div_pos (Nat.cast_pos.mpr (hm k)) (Nat.cast_pos.mpr (hn k))
  have hsqrt_pos : ∀ k, 0 < √((m k : ℝ) / (n k : ℝ)) := fun k ↦ Real.sqrt_pos.mpr (hr_pos k)
  let u : ℕ → ℝ := fun k ↦ ((m k : ℝ) / (n k : ℝ)) * maxC k
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ by
    have : NeZero (m k) := ⟨(hm k).ne'⟩
    exact mul_nonneg (hr_pos k).le
      (Finset.le_sup'_of_le (fun i : Fin (m k) ↦ (winnerCount (G k) i : ℝ))
        (Finset.mem_univ 0) (Nat.cast_nonneg _))
  have hD_eq : ∀ k,
      (open scoped Matrix.Norms.L2Operator in ‖D k‖) = √(u k) * √((m k : ℝ) / (n k : ℝ)) := by
    intro k
    have : NeZero (m k) := ⟨(hm k).ne'⟩
    have : NeZero (n k) := ⟨(hn k).ne'⟩
    have hn_op := l2_opNorm_tacoDirection_eq (isArgmaxAbs_rowIndexPick (m := Fin (m k)))
      (hcols k)
    simp only [Fintype.card_fin] at hn_op
    have hD_norm : (open scoped Matrix.Norms.L2Operator in ‖D k‖) =
        ((m k : ℝ) / (n k : ℝ)) * √(maxC k) := by
      simpa only [D, maxC, tacoDirection_def, winnerCount_def] using hn_op
    rw [hD_norm]
    have hmaxC_nn : 0 ≤ maxC k :=
      Finset.le_sup'_of_le (fun i : Fin (m k) ↦ (winnerCount (G k) i : ℝ))
        (Finset.mem_univ 0) (Nat.cast_nonneg _)
    calc
      ((m k : ℝ) / (n k : ℝ)) * √(maxC k)
          = (√((m k : ℝ) / (n k : ℝ)) * √((m k : ℝ) / (n k : ℝ))) * √(maxC k) := by
              rw [Real.mul_self_sqrt (hr_pos k).le]
      _ = (√((m k : ℝ) / (n k : ℝ)) * √(maxC k)) * √((m k : ℝ) / (n k : ℝ)) := by ring
      _ = √(u k) * √((m k : ℝ) / (n k : ℝ)) := by
              rw [← Real.sqrt_mul (hr_pos k).le (maxC k)]
  have hleft :
      (fun k ↦ open scoped Matrix.Norms.L2Operator in ‖D k‖) =Θ[Filter.atTop]
          (fun k ↦ √((m k : ℝ) / (n k : ℝ))) ↔
        (fun k ↦ √(u k)) =Θ[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    constructor
    · intro h
      have hdiv := h.mul (Asymptotics.isTheta_refl (fun k ↦ (√((m k : ℝ) / (n k : ℝ)))⁻¹)
        Filter.atTop)
      refine Filter.EventuallyEq.trans_isTheta (Filter.Eventually.of_forall fun k ↦ ?_)
          (hdiv.trans_eventuallyEq (Filter.Eventually.of_forall fun k ↦ ?_))
      · rw [hD_eq k, mul_assoc, mul_inv_cancel₀ (hsqrt_pos k).ne', mul_one]
      · exact mul_inv_cancel₀ (hsqrt_pos k).ne'
    · intro h
      have hmul := h.mul (Asymptotics.isTheta_refl (fun k ↦ √((m k : ℝ) / (n k : ℝ)))
        Filter.atTop)
      refine Filter.EventuallyEq.trans_isTheta (Filter.Eventually.of_forall fun k ↦ hD_eq k)
          (hmul.trans_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ one_mul _))
  have hright :
      maxC =Θ[Filter.atTop] (fun k ↦ (n k : ℝ) / (m k : ℝ)) ↔
        u =Θ[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    constructor
    · intro h
      have hmul := (Asymptotics.isTheta_refl (fun k ↦ (m k : ℝ) / (n k : ℝ)) Filter.atTop).mul h
      exact hmul.trans_eventuallyEq (Filter.Eventually.of_forall fun k ↦ by
        have hm_ne : (m k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hm k)).ne'
        have hn_ne : (n k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn k)).ne'
        field_simp [hm_ne, hn_ne])
    · intro h
      have hmul := (Asymptotics.isTheta_refl (fun k ↦ (n k : ℝ) / (m k : ℝ)) Filter.atTop).mul h
      refine Filter.EventuallyEq.trans_isTheta (Filter.Eventually.of_forall fun k ↦ ?_)
          (hmul.trans_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ mul_one _))
      have hm_ne : (m k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hm k)).ne'
      have hn_ne : (n k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn k)).ne'
      dsimp [u]
      field_simp [hm_ne, hn_ne]
  exact Iff.trans hleft (Iff.trans (isTheta_sqrt_iff_of_nonneg hu_nn) hright.symm)

/-- Spectral $\mu$P-scaling under balanced TACO winners: when `max_i c_i = Θ(n / m)` and every
column is nonzero, `‖D‖₂ = Θ(√(m / n))`. -/
theorem taco_mup_scaling_of_balanced {m n : ℕ → ℕ} (hm : ∀ k, 0 < m k) (hn : ∀ k, 0 < n k)
    (G : ∀ k, Matrix (Fin (m k)) (Fin (n k)) ℝ)
    (hcols : ∀ k (j : Fin (n k)), ∃ i : Fin (m k), G k i j ≠ 0)
    (hbal : (fun k ↦
      have : NeZero (m k) := ⟨(hm k).ne'⟩
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m k) ↦ (winnerCount (G k) i : ℝ))) =Θ[
        Filter.atTop] (fun k ↦ (n k : ℝ) / (m k : ℝ))) :
    (fun k ↦
      have : NeZero (m k) := ⟨(hm k).ne'⟩
      open scoped Matrix.Norms.L2Operator in ‖tacoDirection (G k)‖) =Θ[Filter.atTop]
      (fun k ↦ √((m k : ℝ) / (n k : ℝ))) :=
  (taco_mup_scaling_iff hm hn G hcols).mpr hbal

/-- Degenerate single-row concentration witness: when every column of `G` is nonzero and
concentrates on a single winning row `i₀`, `max_i c_i = n` and `‖D‖₂ = m / √n`. -/
theorem taco_mup_single_row_concentration {m n : ℕ} [NeZero m] [NeZero n]
    {G : Matrix (Fin m) (Fin n) ℝ} (i₀ : Fin m)
    (hcols : ∀ j : Fin n, ∃ i : Fin m, G i j ≠ 0)
    (hwin : ∀ j : Fin n, rowIndexPick (fun r ↦ G r j) = i₀) :
    (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ (winnerCount G i : ℝ)) = (n : ℝ)) ∧
      ((open scoped Matrix.Norms.L2Operator in ‖tacoDirection G‖) = (m : ℝ) / √(n : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hc_eq : ∀ i : Fin m, winnerCount G i = if i = i₀ then n else 0 := by
    intro i
    classical
    simp only [winnerCount_def, winnerCountWith]
    by_cases hi : i = i₀
    · subst hi
      rw [ite_eq_left rfl]
      convert Finset.card_fin n
      ext j; simp [hwin j]
    · rw [ite_eq_right hi]
      convert Finset.card_empty
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h ↦ hi (h.symm.trans (hwin j))
  have hmax : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ (winnerCount G i : ℝ)) =
      (n : ℝ) := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      rw [hc_eq i]
      by_cases hi : i = i₀
      · simp [hi]
      · simp [hi]
    · have hmem := Finset.le_sup' (fun i : Fin m ↦ (winnerCount G i : ℝ)) (Finset.mem_univ i₀)
      rw [hc_eq i₀, ite_eq_left rfl] at hmem
      exact hmem
  refine ⟨hmax, ?_⟩
  have hnorm := l2_opNorm_tacoDirection_eq (isArgmaxAbs_rowIndexPick (m := Fin m)) hcols
  simp only [Fintype.card_fin] at hnorm
  have hnorm' : (open scoped Matrix.Norms.L2Operator in ‖tacoDirection G‖) =
      ((m : ℝ) / (n : ℝ)) * √(n : ℝ) := by
    rw [tacoDirection_def, hnorm, ← hmax]
    rfl
  rw [hnorm']
  have hsq : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  calc
    ((m : ℝ) / (n : ℝ)) * √(n : ℝ)
        = ((m : ℝ) / (√(n : ℝ) * √(n : ℝ))) * √(n : ℝ) := by
            rw [Real.mul_self_sqrt hn_pos.le]
    _ = (m : ℝ) / √(n : ℝ) := by field_simp [hsq]

/-- Zero-matrix counterexample to the unguarded `(m / n) √(max_i c_i)` spectral formula: for
`G = 0 ∈ ℝ^{2 × 2}`, every column selects row `0`, giving `max_i c_i = 2` and
`(m / n) √(max_i c_i) = √2`, whereas `‖D‖₂ = 0 ≠ √2`. -/
theorem erratum_mup_zero_matrix_counterexample :
    let G : Matrix (Fin 2) (Fin 2) ℝ := 0
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ (winnerCount G i : ℝ)) = 2 ∧
      ((2 : ℝ) / 2) * √(Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin 2 ↦ (winnerCount G i : ℝ))) = √2 ∧
      (open scoped Matrix.Norms.L2Operator in ‖tacoDirection G‖) = 0 ∧
      (open scoped Matrix.Norms.L2Operator in ‖tacoDirection G‖) ≠
        ((2 : ℝ) / 2) * √(Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin 2 ↦ (winnerCount G i : ℝ))) := by
  intro G
  have hpick : ∀ j : Fin 2, rowIndexPick (fun r : Fin 2 ↦ G r j) = 0 := by
    intro j
    have hmin := (rowIndexPick_spec (fun r : Fin 2 ↦ G r j)).2 0
    have h0 : |G 0 j| = |G (rowIndexPick fun r : Fin 2 ↦ G r j) j| := by simp [G]
    exact Fin.le_zero_iff.mp (hmin h0)
  have hc0 : winnerCount G 0 = 2 := by
    classical
    simp only [winnerCount_def, winnerCountWith]
    convert Finset.card_fin 2
    ext j; simp [hpick j]
  have hc1 : winnerCount G 1 = 0 := by
    classical
    simp only [winnerCount_def, winnerCountWith, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _; rw [hpick j]; decide
  have hmax :
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ (winnerCount G i : ℝ)) = 2 := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      fin_cases i
      · simp [hc0]
      · simp [hc1]
    · have hle := Finset.le_sup' (fun i : Fin 2 ↦ (winnerCount G i : ℝ))
        (Finset.mem_univ (0 : Fin 2))
      simp [hc0]
  have hD : (open scoped Matrix.Norms.L2Operator in ‖tacoDirection G‖) = 0 := by
    open scoped Matrix.Norms.L2Operator in
    have : tacoDirection G = 0 := by simp [G, tacoDirection_def]
    rw [this, norm_zero]
  have hrhs : ((2 : ℝ) / 2) * √2 = √2 := by norm_num
  have hne : (0 : ℝ) ≠ √2 := by
    have hp : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    exact hp.ne
  refine ⟨hmax, ?_, hD, ?_⟩
  · rw [hmax, hrhs]
  · rw [hD, hmax, hrhs]; exact hne

/-- Nonzero-matrix counterexample to the unguarded `(m / n) √(max_i c_i)` spectral formula: for
`G = ![![1, 0], ![0, 0]]`, `G ≠ 0`, `max_i c_i = 2`, and `(m / n) √(max_i c_i) = √2`, whereas
`tacoSelector G = G` and `‖D‖₂ = 1 ≠ √2`. -/
theorem erratum_mup_zero_col_counterexample :
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    G ≠ 0 ∧
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ (winnerCount G i : ℝ)) = 2 ∧
      (open scoped Matrix.Norms.L2Operator in ‖tacoDirection G‖) = 1 ∧
      (open scoped Matrix.Norms.L2Operator in ‖tacoDirection G‖) ≠
        ((2 : ℝ) / 2) * √(Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin 2 ↦ (winnerCount G i : ℝ))) := by
  intro G
  have hGne : G ≠ 0 := by
    intro h; have h00 := congrFun (congrFun h 0) 0; norm_num [G] at h00
  have hpick : ∀ j : Fin 2, rowIndexPick (fun r : Fin 2 ↦ G r j) = 0 := by
    intro j
    fin_cases j
    · by_contra hne
      have h1 : rowIndexPick (fun r : Fin 2 ↦ G r 0) = 1 := by
        ext
        have hlt : (rowIndexPick (fun r : Fin 2 ↦ G r 0)).val < 2 := Fin.isLt _
        have hne' : (rowIndexPick (fun r : Fin 2 ↦ G r 0)).val ≠ 0 := fun h ↦ hne (Fin.ext h)
        omega
      have hmax := (rowIndexPick_spec (fun r : Fin 2 ↦ G r 0)).1 0
      rw [h1] at hmax; norm_num [G] at hmax
    · have hmin := (rowIndexPick_spec (fun r : Fin 2 ↦ G r 1)).2 0
      have h0 : |G 0 1| = |G (rowIndexPick fun r : Fin 2 ↦ G r 1) 1| := by
        have hv0 : G 0 1 = 0 := by norm_num [G]
        have hvr : ∀ r : Fin 2, G r 1 = 0 := fun r ↦ by fin_cases r <;> norm_num [G]
        simp [hv0, hvr]
      exact Fin.le_zero_iff.mp (hmin h0)
  have hc0 : winnerCount G 0 = 2 := by
    classical
    simp only [winnerCount_def, winnerCountWith]
    convert Finset.card_fin 2
    ext j; simp [hpick j]
  have hc1 : winnerCount G 1 = 0 := by
    classical
    simp only [winnerCount_def, winnerCountWith, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _; rw [hpick j]; decide
  have hmax :
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ (winnerCount G i : ℝ)) = 2 := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      fin_cases i
      · simp [hc0]
      · simp [hc1]
    · have hle := Finset.le_sup' (fun i : Fin 2 ↦ (winnerCount G i : ℝ))
        (Finset.mem_univ (0 : Fin 2))
      simp [hc0]
  have hact0 : activeWinnerCount G 0 = 1 := by
    classical
    simp only [activeWinnerCount_def, activeWinnerCountWith]
    have hG00 : G 0 0 ≠ 0 := by norm_num [G]
    have hG01 : G 0 1 = 0 := by norm_num [G]
    convert Finset.card_singleton (0 : Fin 2)
    ext j
    fin_cases j
    · simp [hpick 0, hG00]
    · simp [hG01]
  have hact1 : activeWinnerCount G 1 = 0 := by
    classical
    simp only [activeWinnerCount_def, activeWinnerCountWith, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro j _ h
    have h0 := h.1
    rw [hpick j] at h0
    norm_num at h0
  have hmax_act : Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin 2 ↦ (activeWinnerCount G i : ℝ)) = 1 := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      fin_cases i <;> simp [hact0, hact1]
    · have hle := Finset.le_sup' (fun i : Fin 2 ↦ (activeWinnerCount G i : ℝ))
        (Finset.mem_univ (0 : Fin 2))
      simp [hact0]
  have hD : (open scoped Matrix.Norms.L2Operator in ‖tacoDirection G‖) = 1 := by
    have hn := l2_opNorm_tacoDirectionWith_eq_active rowIndexPick G
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hn
    have hD_eq : (open scoped Matrix.Norms.L2Operator in ‖tacoDirection G‖) =
        ((2 : ℝ) / 2) * √(Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin 2 ↦ (activeWinnerCount G i : ℝ))) := hn
    rw [hD_eq, hmax_act]
    norm_num
  have hne : (1 : ℝ) ≠ ((2 : ℝ) / 2) * √2 := by
    have hsq : √2 ≠ 1 := fun h ↦ by
      have : (√2) ^ 2 = (1 : ℝ) ^ 2 := congrArg (· ^ 2) h
      norm_num at this
    simpa using hsq.symm
  refine ⟨hGne, hmax, hD, ?_⟩
  rw [hD, hmax]
  exact hne

/-- Unconditional spectral $\mu$P-scaling equivalence in terms of active winner counts: for any
sequence of gradients `G_k ∈ ℝ^{m_k × n_k}` (`m_k, n_k > 0`, possibly containing zero columns),
`‖D_k‖₂ = Θ(√(m_k / n_k))` if and only if `max_i activeWinnerCount (G_k) i = Θ(n_k / m_k)`. -/
theorem taco_mup_scaling_active_iff {m n : ℕ → ℕ} (hm : ∀ k, 0 < m k) (hn : ∀ k, 0 < n k)
    (G : ∀ k, Matrix (Fin (m k)) (Fin (n k)) ℝ) :
    let D := fun k ↦
      have : NeZero (m k) := ⟨(hm k).ne'⟩
      tacoDirection (G k)
    let maxAct := fun k ↦
      have : NeZero (m k) := ⟨(hm k).ne'⟩
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (m k) ↦ (activeWinnerCount (G k) i : ℝ))
    (fun k ↦ open scoped Matrix.Norms.L2Operator in ‖D k‖) =Θ[Filter.atTop]
        (fun k ↦ √((m k : ℝ) / (n k : ℝ))) ↔
      maxAct =Θ[Filter.atTop] (fun k ↦ (n k : ℝ) / (m k : ℝ)) := by
  intro D maxAct
  have hr_pos : ∀ k, 0 < (m k : ℝ) / (n k : ℝ) := fun k ↦
    div_pos (Nat.cast_pos.mpr (hm k)) (Nat.cast_pos.mpr (hn k))
  have hsqrt_pos : ∀ k, 0 < √((m k : ℝ) / (n k : ℝ)) := fun k ↦ Real.sqrt_pos.mpr (hr_pos k)
  let u : ℕ → ℝ := fun k ↦ ((m k : ℝ) / (n k : ℝ)) * maxAct k
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ by
    have : NeZero (m k) := ⟨(hm k).ne'⟩
    exact mul_nonneg (hr_pos k).le
      (Finset.le_sup'_of_le (fun i : Fin (m k) ↦ (activeWinnerCount (G k) i : ℝ))
        (Finset.mem_univ 0) (Nat.cast_nonneg _))
  have hD_eq : ∀ k,
      (open scoped Matrix.Norms.L2Operator in ‖D k‖) = √(u k) * √((m k : ℝ) / (n k : ℝ)) := by
    intro k
    have : NeZero (m k) := ⟨(hm k).ne'⟩
    have hn_op := l2_opNorm_tacoDirectionWith_eq_active (rowIndexPick (m := Fin (m k))) (G k)
    simp only [Fintype.card_fin] at hn_op
    have hD_norm : (open scoped Matrix.Norms.L2Operator in ‖D k‖) =
        ((m k : ℝ) / (n k : ℝ)) * √(maxAct k) := by
      simpa only [D, maxAct, tacoDirection_def, activeWinnerCount_def] using hn_op
    rw [hD_norm]
    calc
      ((m k : ℝ) / (n k : ℝ)) * √(maxAct k)
          = (√((m k : ℝ) / (n k : ℝ)) * √((m k : ℝ) / (n k : ℝ))) * √(maxAct k) := by
              rw [Real.mul_self_sqrt (hr_pos k).le]
      _ = (√((m k : ℝ) / (n k : ℝ)) * √(maxAct k)) * √((m k : ℝ) / (n k : ℝ)) := by ring
      _ = √(u k) * √((m k : ℝ) / (n k : ℝ)) := by
              rw [← Real.sqrt_mul (hr_pos k).le (maxAct k)]
  have hleft :
      (fun k ↦ open scoped Matrix.Norms.L2Operator in ‖D k‖) =Θ[Filter.atTop]
          (fun k ↦ √((m k : ℝ) / (n k : ℝ))) ↔
        (fun k ↦ √(u k)) =Θ[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    constructor
    · intro h
      have hdiv := h.mul (Asymptotics.isTheta_refl (fun k ↦ (√((m k : ℝ) / (n k : ℝ)))⁻¹)
        Filter.atTop)
      refine Filter.EventuallyEq.trans_isTheta (Filter.Eventually.of_forall fun k ↦ ?_)
          (hdiv.trans_eventuallyEq (Filter.Eventually.of_forall fun k ↦ ?_))
      · rw [hD_eq k, mul_assoc, mul_inv_cancel₀ (hsqrt_pos k).ne', mul_one]
      · exact mul_inv_cancel₀ (hsqrt_pos k).ne'
    · intro h
      have hmul := h.mul (Asymptotics.isTheta_refl (fun k ↦ √((m k : ℝ) / (n k : ℝ)))
        Filter.atTop)
      refine Filter.EventuallyEq.trans_isTheta (Filter.Eventually.of_forall fun k ↦ hD_eq k)
          (hmul.trans_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ one_mul _))
  have hright :
      maxAct =Θ[Filter.atTop] (fun k ↦ (n k : ℝ) / (m k : ℝ)) ↔
        u =Θ[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    constructor
    · intro h
      have hmul := (Asymptotics.isTheta_refl (fun k ↦ (m k : ℝ) / (n k : ℝ)) Filter.atTop).mul h
      exact hmul.trans_eventuallyEq (Filter.Eventually.of_forall fun k ↦ by
        have hm_ne : (m k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hm k)).ne'
        have hn_ne : (n k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn k)).ne'
        field_simp [hm_ne, hn_ne])
    · intro h
      have hmul := (Asymptotics.isTheta_refl (fun k ↦ (n k : ℝ) / (m k : ℝ)) Filter.atTop).mul h
      refine Filter.EventuallyEq.trans_isTheta (Filter.Eventually.of_forall fun k ↦ ?_)
          (hmul.trans_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ mul_one _))
      have hm_ne : (m k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hm k)).ne'
      have hn_ne : (n k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn k)).ne'
      dsimp [u]
      field_simp [hm_ne, hn_ne]
  exact Iff.trans hleft (Iff.trans (isTheta_sqrt_iff_of_nonneg hu_nn) hright.symm)

/-- Asymptotic counterexample satisfying balanced raw winner counts (`max_i c_i = Θ(n / m)`):
on `2 × (2 * (k + 1))` nonzero matrices `G_k = single 0 0 1` with one nonzero column and
`2 * k + 1` zero columns, `max_i c_i(G_k) = 2 * (k + 1) = Θ(n_k / m_k)` holds, yet
`‖D_k‖₂ = (k + 1)⁻¹` violates both `(m_k / n_k) √(max_i c_i(G_k))` and `Θ(√(m_k / n_k))`. -/
theorem erratum_mup_balanced_asymptotic_counterexample :
    let m : ℕ → ℕ := fun _ ↦ 2
    let n : ℕ → ℕ := fun k ↦ 2 * (k + 1)
    let G : ∀ k, Matrix (Fin (m k)) (Fin (n k)) ℝ := fun _ ↦ Matrix.single 0 0 1
    (∀ k, G k ≠ 0) ∧
      ((fun k ↦ Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin (m k) ↦ (winnerCount (G k) i : ℝ))) =Θ[Filter.atTop]
        (fun k ↦ (n k : ℝ) / (m k : ℝ))) ∧
      (∀ k, (open scoped Matrix.Norms.L2Operator in ‖tacoDirection (G k)‖) ≠
        ((m k : ℝ) / (n k : ℝ)) * √(Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin (m k) ↦ (winnerCount (G k) i : ℝ)))) ∧
      ¬ ((fun k ↦ open scoped Matrix.Norms.L2Operator in ‖tacoDirection (G k)‖) =Θ[Filter.atTop]
          (fun k ↦ √((m k : ℝ) / (n k : ℝ)))) := by
  intro m n G
  have hGne : ∀ k, G k ≠ 0 := fun k h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [G] at h00
  have hpick : ∀ k (j : Fin (n k)), rowIndexPick (fun r : Fin (m k) ↦ G k r j) = 0 := by
    intro k j
    by_cases hj : j = 0
    · subst hj
      by_contra hne
      have h1 : rowIndexPick (fun r : Fin (m k) ↦ G k r 0) = 1 := by
        have hlt : (rowIndexPick (fun r : Fin (m k) ↦ G k r 0)).val < 2 := Fin.isLt _
        have hv : (rowIndexPick (fun r : Fin (m k) ↦ G k r 0)).val ≠ 0 := fun h ↦ hne (Fin.ext h)
        have hv1 : (rowIndexPick (fun r : Fin (m k) ↦ G k r 0)).val = 1 := by omega
        exact Fin.ext hv1
      have hmax := (rowIndexPick_spec (fun r : Fin (m k) ↦ G k r 0)).1 0
      rw [h1] at hmax
      have h00 : G k 0 0 = 1 := by simp [G]
      have h10 : G k 1 0 = 0 := by simp [G]
      rw [h00, h10] at hmax
      norm_num at hmax
    · have hmin := (rowIndexPick_spec (fun r : Fin (m k) ↦ G k r j)).2 0
      have hcol0 : ∀ r : Fin (m k), G k r j = 0 := fun r ↦ by
        simp [G, Ne.symm hj]
      have h0 : |G k 0 j| = |G k (rowIndexPick fun r : Fin (m k) ↦ G k r j) j| := by
        rw [hcol0, hcol0]
      exact Fin.le_zero_iff.mp (hmin h0)
  have hmaxC : ∀ k, Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (m k) ↦ (winnerCount (G k) i : ℝ)) = (2 * (k + 1) : ℝ) := by
    intro k
    have hc0 : winnerCount (G k) 0 = 2 * (k + 1) := by
      classical
      simp only [winnerCount_def, winnerCountWith]
      convert Finset.card_fin (2 * (k + 1))
      ext j
      simp [hpick k j]
    have hc1 : winnerCount (G k) 1 = 0 := by
      classical
      simp only [winnerCount_def, winnerCountWith, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro j _; rw [hpick k j]; decide
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      fin_cases i
      · simp [hc0]
      · simp only [Fin.mk_one, hc1, Nat.cast_zero]
        positivity
    · have hle := Finset.le_sup' (fun i : Fin (m k) ↦ (winnerCount (G k) i : ℝ))
        (Finset.mem_univ (0 : Fin (m k)))
      have hcast : ((winnerCount (G k) 0 : ℕ) : ℝ) = (2 * (k + 1) : ℝ) := by
        rw [hc0]; push_cast; rfl
      rwa [hcast] at hle
  have hactC : ∀ k, Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (m k) ↦ (activeWinnerCount (G k) i : ℝ)) = 1 := by
    intro k
    have ha0 : activeWinnerCount (G k) 0 = 1 := by
      classical
      simp only [activeWinnerCount_def, activeWinnerCountWith]
      convert Finset.card_singleton (0 : Fin (n k))
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hpick k j]
      by_cases hj : j = 0
      · subst hj; simp [G]
      · simp [G, Ne.symm hj, hj]
    have ha1 : activeWinnerCount (G k) 1 = 0 := by
      classical
      simp only [activeWinnerCount_def, activeWinnerCountWith, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro j _ h
      have h0 := h.1
      rw [hpick k j] at h0
      exact absurd h0 (by decide)
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      fin_cases i
      · simp [ha0]
      · simp [ha1]
    · have hle := Finset.le_sup' (fun i : Fin (m k) ↦ (activeWinnerCount (G k) i : ℝ))
        (Finset.mem_univ (0 : Fin (m k)))
      have hcast : ((activeWinnerCount (G k) 0 : ℕ) : ℝ) = 1 := by rw [ha0, Nat.cast_one]
      rwa [hcast] at hle
  have hD_norm : ∀ k, (open scoped Matrix.Norms.L2Operator in ‖tacoDirection (G k)‖) =
      ((k : ℝ) + 1)⁻¹ := by
    intro k
    have hn_op := l2_opNorm_tacoDirectionWith_eq_active (rowIndexPick (m := Fin (m k))) (G k)
    simp only [Fintype.card_fin] at hn_op
    have h1 : (open scoped Matrix.Norms.L2Operator in ‖tacoDirection (G k)‖) =
        ((m k : ℝ) / (n k : ℝ)) * √(Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin (m k) ↦ (activeWinnerCount (G k) i : ℝ))) := hn_op
    rw [h1, hactC k, Real.sqrt_one, mul_one]
    dsimp [m, n]
    push_cast
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    field_simp [hk_pos.ne']
  have hbal : ((fun k ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (m k) ↦ (winnerCount (G k) i : ℝ))) =Θ[Filter.atTop]
        (fun k ↦ (n k : ℝ) / (m k : ℝ))) := by
    refine ⟨Asymptotics.isBigO_iff.mpr ⟨2, Filter.Eventually.of_forall fun k ↦ ?_⟩,
      Asymptotics.isBigO_iff.mpr ⟨1 / 2, Filter.Eventually.of_forall fun k ↦ ?_⟩⟩
    · rw [hmaxC k, Real.norm_eq_abs, Real.norm_eq_abs]
      have hdiv : (n k : ℝ) / (m k : ℝ) = (k : ℝ) + 1 := by
        dsimp [m, n]; push_cast; ring
      rw [hdiv, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    · rw [hmaxC k, Real.norm_eq_abs, Real.norm_eq_abs]
      have hdiv : (n k : ℝ) / (m k : ℝ) = (k : ℝ) + 1 := by
        dsimp [m, n]; push_cast; ring
      rw [hdiv, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      linarith
  have hne_formula : ∀ k, (open scoped Matrix.Norms.L2Operator in ‖tacoDirection (G k)‖) ≠
      ((m k : ℝ) / (n k : ℝ)) * √(Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (m k) ↦ (winnerCount (G k) i : ℝ))) := by
    intro k heq
    rw [hD_norm k, hmaxC k] at heq
    dsimp [m, n] at heq
    push_cast at heq
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsq := congrArg (· ^ 2) heq
    have hrhs_sq : (((2 : ℝ) / (2 * ((k : ℝ) + 1))) * √(2 * ((k : ℝ) + 1))) ^ 2 =
        2 / ((k : ℝ) + 1) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hk_pos.ne']
    rw [hrhs_sq, inv_pow] at hsq
    have hmul := congrArg (· * ((k : ℝ) + 1) ^ 2) hsq
    have hl : (((k : ℝ) + 1) ^ 2)⁻¹ * ((k : ℝ) + 1) ^ 2 = 1 :=
      inv_mul_cancel₀ (pow_ne_zero 2 hk_pos.ne')
    have hr : (2 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) ^ 2 = 2 * ((k : ℝ) + 1) := by
      field_simp [hk_pos.ne']
    linarith
  have hnot_theta :
      ¬ ((fun k ↦ open scoped Matrix.Norms.L2Operator in ‖tacoDirection (G k)‖) =Θ[Filter.atTop]
          (fun k ↦ √((m k : ℝ) / (n k : ℝ)))) := by
    intro hΘ
    have hact_theta := (taco_mup_scaling_active_iff (fun _ ↦ by norm_num)
      (fun k ↦ by dsimp [n]; omega) G).mp hΘ
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hact_theta.2
    rw [Filter.eventually_atTop] at hC
    obtain ⟨N, hN⟩ := hC
    let K : ℕ := max N (Nat.ceil C + 1)
    have hKN := hN K (le_max_left _ _)
    rw [hactC K, Real.norm_eq_abs, norm_one, mul_one] at hKN
    have hdiv : (n K : ℝ) / (m K : ℝ) = (K : ℝ) + 1 := by
      dsimp [m, n]; push_cast; ring
    rw [hdiv, abs_of_nonneg (by positivity)] at hKN
    have hceil : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    have hK_gt : (Nat.ceil C : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast le_max_right N (Nat.ceil C + 1)
    linarith
  exact ⟨hGne, hbal, hne_formula, hnot_theta⟩

end MuPScaling

end Papers.arxiv_2610_02199
