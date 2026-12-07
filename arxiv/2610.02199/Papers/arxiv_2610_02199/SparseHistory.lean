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

/-!
# Sparse Gradient History Preservation (`thm:taco-exact-history`) and Workflow Example

This module formalizes winner-margin preservation (`thm:taco-exact-history`), the $8 \times 6$
illustrative $\mathcal{H}_2 \to \mathcal{S}$ workflow (`fig:hk-selector`), and a multi-step
non-vacuity witness with strictly positive compression error from `arXiv:2610.02199v2`.

## Main declarations

* `denseEMAHistory`, `sparseEMAHistory`, `historyApproxErr`, `winnerMargin`, `winnerMargin_eq_sup'`:
  dense and sparse heavy-hitter EMA gradient histories, columnwise $\ell_\infty$ approximation
  error $\varepsilon_{t,j}$, and dense-history winner margin $\gamma_{t,j}$.
* `taco_exact_history_preservation_with`, `taco_exact_history_preservation`: winner-margin
  preservation showing $\gamma_{t,j} > 2 \varepsilon_{t,j}$ guarantees
  $\mathcal{S}(M_t) = \mathcal{S}(\tilde{M}_t)$ for all $t \ge 0$.
* `fig2Gradient`, `fig2History`, `fig2Selector`, `fig2_heavyHitter_selector_eq`: exact $8 \times 6$
  rational workflow verification from `Figures/hk_then_selector_cleanlabels.pdf`.
* `sparse_history_strict_error_witness`: multi-step $3 \times 2$ witness with
  $0 < \varepsilon_{t,j}$ and $2 \varepsilon_{t,j} < \gamma_{t,j}$ for all $t \ge 0$.

## Source correspondence

* `taco.tex` lines 542–553, lines 620–629.
* `Appendix.tex` lines 381–460.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2610_02199

section SparseHistory

/-- Dense exponential moving average gradient history `M̃_t = μ M̃_{t-1} + (1 - μ) G_t`
(`M̃_{-1} = 0`, so `M̃_0 = (1 - μ) G_0`). -/
def denseEMAHistory {m n : Type*} (μ : ℝ) (G : ℕ → Matrix m n ℝ) : ℕ → Matrix m n ℝ
  | 0 => (1 - μ) • G 0
  | t + 1 => μ • denseEMAHistory μ G t + (1 - μ) • G (t + 1)

/-- Sparse heavy-hitter gradient history `M_t = H_k(μ M_{t-1} + (1 - μ) G_t)`
(`M_{-1} = 0`, so `M_0 = H_k((1 - μ) G_0)`). -/
noncomputable def sparseEMAHistory {m n : Type*} [Fintype m] [LinearOrder m] (k : ℕ) (μ : ℝ)
    (G : ℕ → Matrix m n ℝ) : ℕ → Matrix m n ℝ
  | 0 => heavyHitter k ((1 - μ) • G 0)
  | t + 1 => heavyHitter k (μ • sparseEMAHistory k μ G t + (1 - μ) • G (t + 1))

theorem denseEMAHistory_zero {m n : Type*} (μ : ℝ) (G : ℕ → Matrix m n ℝ) :
    denseEMAHistory μ G 0 = (1 - μ) • G 0 := rfl

theorem denseEMAHistory_succ {m n : Type*} (μ : ℝ) (G : ℕ → Matrix m n ℝ) (t : ℕ) :
    denseEMAHistory μ G (t + 1) = μ • denseEMAHistory μ G t + (1 - μ) • G (t + 1) := rfl

theorem sparseEMAHistory_zero {m n : Type*} [Fintype m] [LinearOrder m] (k : ℕ) (μ : ℝ)
    (G : ℕ → Matrix m n ℝ) :
    sparseEMAHistory k μ G 0 = heavyHitter k ((1 - μ) • G 0) := rfl

theorem sparseEMAHistory_succ {m n : Type*} [Fintype m] [LinearOrder m] (k : ℕ) (μ : ℝ)
    (G : ℕ → Matrix m n ℝ) (t : ℕ) :
    sparseEMAHistory k μ G (t + 1) =
      heavyHitter k (μ • sparseEMAHistory k μ G t + (1 - μ) • G (t + 1)) := rfl

/-- Columnwise `ℓ^∞` approximation error `ε_j = ‖M_{:,j} - M̃_{:,j}‖_∞`. -/
noncomputable def historyApproxErr {m n : Type*} [Fintype m] [Nonempty m]
    (M Mtilde : Matrix m n ℝ) (j : n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ |M i j - Mtilde i j|

theorem historyApproxErr_def {m n : Type*} [Fintype m] [Nonempty m]
    (M Mtilde : Matrix m n ℝ) (j : n) :
    historyApproxErr M Mtilde j =
      Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ |M i j - Mtilde i j| :=
  rfl

theorem abs_sub_le_historyApproxErr {m n : Type*} [Fintype m] [Nonempty m]
    (M Mtilde : Matrix m n ℝ) (i : m) (j : n) :
    |M i j - Mtilde i j| ≤ historyApproxErr M Mtilde j :=
  Finset.le_sup' (fun r : m ↦ |M r j - Mtilde r j|) (Finset.mem_univ i)

theorem historyApproxErr_nonneg {m n : Type*} [Fintype m] [Nonempty m]
    (M Mtilde : Matrix m n ℝ) (j : n) :
    0 ≤ historyApproxErr M Mtilde j :=
  (abs_nonneg _).trans (abs_sub_le_historyApproxErr M Mtilde (Classical.arbitrary m) j)

/-- Dense-history winner margin `γ_j = |M̃_{i★,j}| - max_{i ≠ i★} |M̃_{i,j}|` (equal to
`|M̃_{i★,j}|` when `card m = 1`). -/
noncomputable def winnerMargin {m n : Type*} [Fintype m] [DecidableEq m]
    (Mtilde : Matrix m n ℝ) (istar : m) (j : n) : ℝ :=
  |Mtilde istar j| - (((Finset.univ.erase istar).sup fun i : m ↦ ‖Mtilde i j‖₊ : NNReal) : ℝ)

theorem winnerMargin_def {m n : Type*} [Fintype m] [DecidableEq m]
    (Mtilde : Matrix m n ℝ) (istar : m) (j : n) :
    winnerMargin Mtilde istar j =
      |Mtilde istar j| -
        (((Finset.univ.erase istar).sup fun i : m ↦ ‖Mtilde i j‖₊ : NNReal) : ℝ) :=
  rfl

private lemma abs_le_runnerUp {m n : Type*} [Fintype m] [DecidableEq m]
    (Mtilde : Matrix m n ℝ) {istar i : m} (hi : i ≠ istar) (j : n) :
    |Mtilde i j| ≤
      (((Finset.univ.erase istar).sup fun r : m ↦ ‖Mtilde r j‖₊ : NNReal) : ℝ) := by
  have hmem : i ∈ Finset.univ.erase istar := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
  simpa [coe_nnNorm] using
    NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun r : m ↦ ‖Mtilde r j‖₊) hmem)

/-- Winner-margin preservation of the TACO selector for any valid `IsArgmaxAbs` tie-breaking rule:
if `γ_{t,j} > 2 ε_{t,j}` for every column `j` and iteration `t`, then `M_t` and `M̃_t` select the
same unique strict-maximum row and matching entry sign in every column, so `S(M_t) = S(M̃_t)` for
all `t ≥ 0`. -/
theorem taco_exact_history_preservation_with {m n : Type*} [Fintype m] [Nonempty m] [DecidableEq m]
    {pick : (m → ℝ) → m} (hpick : IsArgmaxAbs pick) (M Mtilde : ℕ → Matrix m n ℝ)
    (hmargin : ∀ t : ℕ, ∀ j : n,
      let istar := pick (fun r ↦ Mtilde t r j)
      2 * historyApproxErr (M t) (Mtilde t) j < winnerMargin (Mtilde t) istar j) :
    ∀ t : ℕ, tacoSelectorWith pick (M t) = tacoSelectorWith pick (Mtilde t) := by
  intro t
  have hcol : ∀ j : n,
      pick (fun r ↦ M t r j) = pick (fun r ↦ Mtilde t r j) ∧
        Real.sign (M t (pick fun r ↦ Mtilde t r j) j) =
          Real.sign (Mtilde t (pick fun r ↦ Mtilde t r j) j) := by
    intro j
    let istar := pick (fun r ↦ Mtilde t r j)
    let eps := historyApproxErr (M t) (Mtilde t) j
    let runnerUp : ℝ :=
      (((Finset.univ.erase istar).sup fun r : m ↦ ‖Mtilde t r j‖₊ : NNReal) : ℝ)
    have hgamma : 2 * eps < |Mtilde t istar j| - runnerUp := hmargin t j
    have heps_nn : 0 ≤ eps := historyApproxErr_nonneg (M t) (Mtilde t) j
    have hrun_nn : 0 ≤ runnerUp := NNReal.coe_nonneg _
    have hlower : |Mtilde t istar j| - eps ≤ |M t istar j| := by
      have htri := abs_sub_abs_le_abs_sub (Mtilde t istar j) (M t istar j)
      rw [abs_sub_comm] at htri
      have herr : |M t istar j - Mtilde t istar j| ≤ eps :=
        abs_sub_le_historyApproxErr (M t) (Mtilde t) istar j
      linarith
    have hstrict : ∀ i : m, i ≠ istar → |M t i j| < |M t istar j| := by
      intro i hi
      have hi_err : |M t i j - Mtilde t i j| ≤ eps :=
        abs_sub_le_historyApproxErr (M t) (Mtilde t) i j
      have htri : |M t i j| - |Mtilde t i j| ≤ |M t i j - Mtilde t i j| :=
        abs_sub_abs_le_abs_sub (M t i j) (Mtilde t i j)
      have hrun : |Mtilde t i j| ≤ runnerUp := abs_le_runnerUp (Mtilde t) hi j
      have hupper : |M t i j| ≤ runnerUp + eps := by linarith
      linarith
    have hpick_eq : pick (fun r ↦ M t r j) = istar := by
      by_contra hne
      have hlt := hstrict (pick fun r ↦ M t r j) hne
      have hle := hpick (fun r ↦ M t r j) istar
      linarith
    have herr_lt : |M t istar j - Mtilde t istar j| < |Mtilde t istar j| := by
      have herr : |M t istar j - Mtilde t istar j| ≤ eps :=
        abs_sub_le_historyApproxErr (M t) (Mtilde t) istar j
      linarith
    have hsign : Real.sign (M t istar j) = Real.sign (Mtilde t istar j) := by
      have hlt_neg : -( |Mtilde t istar j| ) < M t istar j - Mtilde t istar j :=
        (abs_lt.mp herr_lt).1
      have hlt_pos : M t istar j - Mtilde t istar j < |Mtilde t istar j| :=
        (abs_lt.mp herr_lt).2
      obtain hneg | hzero | hpos := lt_trichotomy (Mtilde t istar j) 0
      · rw [abs_of_neg hneg] at hlt_pos
        have hMneg : M t istar j < 0 := by linarith
        rw [Real.sign_of_neg hMneg, Real.sign_of_neg hneg]
      · simp [hzero] at herr_lt
        linarith [abs_nonneg (M t istar j)]
      · rw [abs_of_pos hpos] at hlt_neg
        have hMpos : 0 < M t istar j := by linarith
        rw [Real.sign_of_pos hMpos, Real.sign_of_pos hpos]
    exact ⟨hpick_eq, hsign⟩
  ext i j
  rw [tacoSelectorWith_def, tacoSelectorWith_def, (hcol j).1]
  split_ifs with hi
  · rw [hi]; exact (hcol j).2
  · rfl

/-- Winner-margin preservation instantiated on the dense EMA history `denseEMAHistory` and sparse
heavy-hitter EMA history `sparseEMAHistory` under canonical row-index tie-breaking. -/
theorem taco_exact_history_preservation {m n : Type*} [Fintype m] [Nonempty m] [LinearOrder m]
    (k : ℕ) (μ : ℝ) (G : ℕ → Matrix m n ℝ)
    (hmargin : ∀ t : ℕ, ∀ j : n,
      let Mtilde := denseEMAHistory μ G t
      let M := sparseEMAHistory k μ G t
      let istar := rowIndexPick (fun r ↦ Mtilde r j)
      2 * historyApproxErr M Mtilde j < winnerMargin Mtilde istar j) :
    ∀ t : ℕ, tacoSelector (sparseEMAHistory k μ G t) = tacoSelector (denseEMAHistory μ G t) :=
  taco_exact_history_preservation_with (isArgmaxAbs_rowIndexPick (m := m))
    (sparseEMAHistory k μ G) (denseEMAHistory μ G) hmargin

/-- Concrete `8 × 6` rational gradient matrix `G_t` for the illustrative `H_2 -> S` workflow. -/
noncomputable def fig2Gradient : Matrix (Fin 8) (Fin 6) ℝ :=
  Matrix.of
    ![ ![   2/10,  21/10,  -(4/10),    3/10,   17/10,  -(2/10) ],
       ![  32/10, -(5/10),   6/10,  -(24/10),   1/10,    9/10  ],
       ![-(11/10),  7/10, -(28/10),    5/10,  -(6/10),  26/10  ],
       ![   4/10, -(19/10), 12/10,    31/10, -(22/10), -(3/10) ],
       ![ -(8/10),  3/10,   20/10,  -(7/10),   4/10,   11/10  ],
       ![  16/10, -(2/10), -(5/10),   14/10,   29/10, -(18/10) ],
       ![ -(5/10), 13/10,    2/10, -(11/10), -(15/10),  6/10  ],
       ![   9/10, -(8/10),  15/10,    2/10,    7/10, -(21/10) ] ]

/-- Concrete `8 × 6` top-2 sparse history matrix `M_t = H_2(G_t)`. -/
noncomputable def fig2History : Matrix (Fin 8) (Fin 6) ℝ :=
  Matrix.of
    ![ ![    0,   21/10,     0,      0,      0,       0   ],
       ![  32/10,   0,       0,   -(24/10),  0,       0   ],
       ![    0,     0,   -(28/10),   0,      0,     26/10 ],
       ![    0,  -(19/10),   0,     31/10, -(22/10),  0   ],
       ![    0,     0,    20/10,     0,      0,       0   ],
       ![  16/10,   0,       0,      0,    29/10,    0   ],
       ![    0,     0,       0,      0,      0,       0   ],
       ![    0,     0,       0,      0,      0,   -(21/10)] ]

/-- Concrete `8 × 6` ternary TACO selector matrix `S(M_t)`. -/
def fig2Selector : Matrix (Fin 8) (Fin 6) ℝ :=
  Matrix.of
    ![ ![ 0,  1,  0,  0,  0,  0 ],
       ![ 1,  0,  0,  0,  0,  0 ],
       ![ 0,  0, -1,  0,  0,  1 ],
       ![ 0,  0,  0,  1,  0,  0 ],
       ![ 0,  0,  0,  0,  0,  0 ],
       ![ 0,  0,  0,  0,  1,  0 ],
       ![ 0,  0,  0,  0,  0,  0 ],
       ![ 0,  0,  0,  0,  0,  0 ] ]

/-- Verification of the `8 × 6` `H_2 -> S` workflow: `H_2(G_t) = M_t`, `S(M_t) = fig2Selector`,
and `S(M_t) = S(G_t)`. -/
theorem fig2_heavyHitter_selector_eq :
    heavyHitter 2 fig2Gradient = fig2History ∧
      tacoSelector fig2History = fig2Selector ∧
      tacoSelector fig2History = tacoSelector fig2Gradient := by
  have hH : heavyHitter 2 fig2Gradient = fig2History := by
    ext i j
    fin_cases j <;> dsimp
    · rw [heavyHitter_two_eq_of_strict_top2 (X := fig2Gradient) 0
        (by decide : (1 : Fin 8) ≠ 5) (fun r hr1 hr2 ↦ by
          fin_cases r <;> first | exact absurd rfl hr1 | exact absurd rfl hr2 |
            norm_num [fig2Gradient])]
      fin_cases i <;> norm_num [fig2Gradient, fig2History]
    · rw [heavyHitter_two_eq_of_strict_top2 (X := fig2Gradient) 1
        (by decide : (0 : Fin 8) ≠ 3) (fun r hr1 hr2 ↦ by
          fin_cases r <;> first | exact absurd rfl hr1 | exact absurd rfl hr2 |
            norm_num [fig2Gradient])]
      fin_cases i <;> norm_num [fig2Gradient, fig2History]
    · rw [heavyHitter_two_eq_of_strict_top2 (X := fig2Gradient) 2
        (by decide : (2 : Fin 8) ≠ 4) (fun r hr1 hr2 ↦ by
          fin_cases r <;> first | exact absurd rfl hr1 | exact absurd rfl hr2 |
            norm_num [fig2Gradient])]
      fin_cases i <;> norm_num [fig2Gradient, fig2History]
    · rw [heavyHitter_two_eq_of_strict_top2 (X := fig2Gradient) 3
        (by decide : (3 : Fin 8) ≠ 1) (fun r hr1 hr2 ↦ by
          fin_cases r <;> first | exact absurd rfl hr1 | exact absurd rfl hr2 |
            norm_num [fig2Gradient])]
      fin_cases i <;> norm_num [fig2Gradient, fig2History]
    · rw [heavyHitter_two_eq_of_strict_top2 (X := fig2Gradient) 4
        (by decide : (5 : Fin 8) ≠ 3) (fun r hr1 hr2 ↦ by
          fin_cases r <;> first | exact absurd rfl hr1 | exact absurd rfl hr2 |
            norm_num [fig2Gradient])]
      fin_cases i <;> norm_num [fig2Gradient, fig2History]
    · rw [heavyHitter_two_eq_of_strict_top2 (X := fig2Gradient) 5
        (by decide : (2 : Fin 8) ≠ 7) (fun r hr1 hr2 ↦ by
          fin_cases r <;> first | exact absurd rfl hr1 | exact absurd rfl hr2 |
            norm_num [fig2Gradient])]
      fin_cases i <;> norm_num [fig2Gradient, fig2History]
  have hwin : ∀ j : Fin 6, rowIndexPick (fun r : Fin 8 ↦ fig2History r j) =
      match j with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 2 := by
    intro j
    have check : ∀ r₀ : Fin 8,
        (∀ r : Fin 8, r ≠ r₀ → |fig2History r j| < |fig2History r₀ j|) →
        rowIndexPick (fun r : Fin 8 ↦ fig2History r j) = r₀ := by
      intro r₀ hlt
      by_contra hne
      exact absurd ((rowIndexPick_spec (fun r : Fin 8 ↦ fig2History r j)).1 r₀)
        (not_le_of_gt (hlt _ hne))
    fin_cases j
    · refine check 1 fun r hr ↦ by
        fin_cases r <;> first | exact absurd rfl hr | norm_num [fig2History]
    · refine check 0 fun r hr ↦ by
        fin_cases r <;> first | exact absurd rfl hr | norm_num [fig2History]
    · refine check 2 fun r hr ↦ by
        fin_cases r <;> first | exact absurd rfl hr | norm_num [fig2History]
    · refine check 3 fun r hr ↦ by
        fin_cases r <;> first | exact absurd rfl hr | norm_num [fig2History]
    · refine check 5 fun r hr ↦ by
        fin_cases r <;> first | exact absurd rfl hr | norm_num [fig2History]
    · refine check 2 fun r hr ↦ by
        fin_cases r <;> first | exact absurd rfl hr | norm_num [fig2History]
  have hS : tacoSelector fig2History = fig2Selector := by
    ext i j
    rw [tacoSelector_def, tacoSelectorWith_def, hwin j]
    fin_cases j <;> fin_cases i <;>
      dsimp only [fig2History, fig2Selector] <;>
      norm_num [Fin.isValue]
    · exact Real.sign_of_pos (by norm_num)
    · exact Real.sign_of_pos (by norm_num)
    · exact Real.sign_of_neg (by norm_num)
    · exact Real.sign_of_pos (by norm_num)
    · exact Real.sign_of_pos (by norm_num)
    · exact Real.sign_of_pos (by norm_num)
  have hpres : tacoSelector fig2History = tacoSelector fig2Gradient := by
    rw [← hH]
    exact tacoSelector_heavyHitter (by norm_num) fig2Gradient
  exact ⟨hH, hS, hpres⟩

/-- On nontrivial row dimensions (`card m ≥ 2`), `winnerMargin` coincides with the nonempty
`Finset.sup'` margin `|M̃_{i★,j}| - max_{i ≠ i★} |M̃_{i,j}|`. -/
theorem winnerMargin_eq_sup' {m n : Type*} [Fintype m] [Nontrivial m] [DecidableEq m]
    (Mtilde : Matrix m n ℝ) (istar : m) (j : n) :
    have hne : (Finset.univ.erase istar).Nonempty := by
      obtain ⟨r, hr⟩ := exists_ne istar
      exact ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩⟩
    winnerMargin Mtilde istar j =
      |Mtilde istar j| - (Finset.univ.erase istar).sup' hne (fun i : m ↦ |Mtilde i j|) := by
  have hne : (Finset.univ.erase istar).Nonempty := by
    obtain ⟨r, hr⟩ := exists_ne istar
    exact ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩⟩
  rw [winnerMargin_def]
  congr 1
  obtain ⟨i₀, hi₀_mem, hi₀⟩ := Finset.exists_mem_eq_sup (Finset.univ.erase istar) hne
    (fun i : m ↦ ‖Mtilde i j‖₊)
  apply le_antisymm
  · rw [hi₀, coe_nnNorm, Real.norm_eq_abs]
    exact Finset.le_sup' (fun i : m ↦ |Mtilde i j|) hi₀_mem
  · exact Finset.sup'_le hne _ fun i hi ↦ abs_le_runnerUp Mtilde (Finset.ne_of_mem_erase hi) j

/-- Multi-step non-vacuity witness for `taco_exact_history_preservation` on `3 × 2` matrices
with `k = 1 < 3` and `μ = 1 / 2`: at every step `t ≥ 0` and in every column `j`, the compression
error `ε_{t,j}` is strictly positive (`M_t ≠ M̃_t`), the margin hypothesis `2 ε_{t,j} < γ_{t,j}`
holds, and `S(M_t) = S(M̃_t)` is preserved across all iterations. -/
theorem sparse_history_strict_error_witness :
    let G₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![10, -8], ![1, 2], ![-1, 1]]
    let G : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ ↦ G₀
    let Mtilde := denseEMAHistory (1 / 2) G
    let M := sparseEMAHistory 1 (1 / 2) G
    (∀ t : ℕ, ∀ j : Fin 2, 0 < historyApproxErr (M t) (Mtilde t) j) ∧
      (∀ t : ℕ, ∀ j : Fin 2,
        2 * historyApproxErr (M t) (Mtilde t) j <
          winnerMargin (Mtilde t) (rowIndexPick fun r ↦ Mtilde t r j) j) ∧
      (∀ t : ℕ, tacoSelector (M t) = tacoSelector (Mtilde t)) := by
  intro G₀ G Mtilde M
  let c : ℕ → ℝ := fun t ↦ 1 - (1 / 2 : ℝ) ^ (t + 1)
  let Gtop : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![10, -8], ![0, 0], ![0, 0]]
  have hc_ge : ∀ t : ℕ, (1 / 2 : ℝ) ≤ c t := by
    intro t
    dsimp [c]
    have hpow : (1 / 2 : ℝ) ^ (t + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos t)
    linarith
  have hc_pos : ∀ t : ℕ, 0 < c t := fun t ↦ lt_of_lt_of_le (by norm_num) (hc_ge t)
  have hrec : ∀ t : ℕ, (1 / 2 : ℝ) * c t + (1 - 1 / 2 : ℝ) = c (t + 1) := by
    intro t; dsimp [c]; ring
  have hdense : ∀ t : ℕ, Mtilde t = c t • G₀ := by
    intro t
    induction t with
    | zero =>
      dsimp [Mtilde, denseEMAHistory, c, G]
      norm_num
    | succ t ih =>
      change (1 / 2 : ℝ) • Mtilde t + (1 - 1 / 2 : ℝ) • G₀ = c (t + 1) • G₀
      rw [ih, smul_smul, ← add_smul, hrec t]
  have fin2_cases : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j ↦ by omega
  have fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := fun i ↦ by omega
  have hH1_dom : ∀ X : Matrix (Fin 3) (Fin 2) ℝ,
      (∀ j : Fin 2, |X 1 j| < |X 0 j| ∧ |X 2 j| < |X 0 j|) →
      heavyHitter 1 X = Matrix.of fun i j ↦ if i = 0 then X 0 j else 0 := by
    intro X hdom
    ext i j
    rw [Matrix.of_apply, heavyHitter_one_eq_of_strict_top1 j (r₀ := 0) (fun r hr ↦ by
      rcases fin3_cases r with rfl | rfl | rfl
      · exact absurd rfl hr
      · exact (hdom j).1
      · exact (hdom j).2)]
    split_ifs with hi
    · subst hi; rfl
    · rfl
  have hsparse : ∀ t : ℕ, M t = c t • Gtop := by
    intro t
    induction t with
    | zero =>
      dsimp [M, sparseEMAHistory, G]
      rw [hH1_dom _ (fun j ↦ by rcases fin2_cases j with rfl | rfl <;> norm_num [G₀])]
      ext i j
      rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin2_cases j with rfl | rfl <;>
        norm_num [c, G₀, Gtop]
    | succ t ih =>
      change heavyHitter 1 ((1 / 2 : ℝ) • M t + (1 - 1 / 2 : ℝ) • G₀) = c (t + 1) • Gtop
      rw [ih]
      have hct := hc_ge t
      rw [hH1_dom _ (fun j ↦ by
        rcases fin2_cases j with rfl | rfl
        · have h0 : ((1 / 2 : ℝ) • (c t • Gtop) + (1 - 1 / 2 : ℝ) • G₀) 0 0 = 5 * c t + 5 := by
            simp [Gtop, G₀]; ring
          have h1 : ((1 / 2 : ℝ) • (c t • Gtop) + (1 - 1 / 2 : ℝ) • G₀) 1 0 = 1 / 2 := by
            simp [Gtop, G₀]; norm_num
          have h2 : ((1 / 2 : ℝ) • (c t • Gtop) + (1 - 1 / 2 : ℝ) • G₀) 2 0 = -(1 / 2) := by
            simp [Gtop, G₀]; norm_num
          have hpos0 : 0 < 5 * c t + 5 := by linarith
          rw [h0, h1, h2, abs_of_pos hpos0, abs_of_pos (by norm_num),
            abs_of_neg (by norm_num)]
          constructor <;> linarith
        · have h0 : ((1 / 2 : ℝ) • (c t • Gtop) + (1 - 1 / 2 : ℝ) • G₀) 0 1 = -(4 * c t + 4) := by
            simp [Gtop, G₀]; ring
          have h1 : ((1 / 2 : ℝ) • (c t • Gtop) + (1 - 1 / 2 : ℝ) • G₀) 1 1 = 1 := by
            simp [Gtop, G₀]; norm_num
          have h2 : ((1 / 2 : ℝ) • (c t • Gtop) + (1 - 1 / 2 : ℝ) • G₀) 2 1 = 1 / 2 := by
            simp [Gtop, G₀]; norm_num
          have hpos0 : 0 < 4 * c t + 4 := by linarith
          rw [h0, h1, h2, abs_neg, abs_of_pos hpos0, abs_of_pos (by norm_num),
            abs_of_pos (by norm_num)]
          constructor <;> linarith)]
      ext i j
      rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin2_cases j with rfl | rfl <;>
        simp [Gtop, G₀]
      · linarith [hrec t]
      · linarith [hrec t]
  have herr_val : ∀ t : ℕ, historyApproxErr (M t) (Mtilde t) 0 = c t ∧
      historyApproxErr (M t) (Mtilde t) 1 = 2 * c t := by
    intro t
    have hpos := hc_pos t
    rw [hdense t, hsparse t, historyApproxErr_def, historyApproxErr_def]
    constructor
    · apply le_antisymm
      · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
        rcases fin3_cases i with rfl | rfl | rfl
        · simp [Gtop, G₀, hpos.le]
        · have hv : (c t • Gtop) 1 0 - (c t • G₀) 1 0 = -c t := by simp [Gtop, G₀]
          rw [hv, abs_neg, abs_of_pos hpos]
        · have hv : (c t • Gtop) 2 0 - (c t • G₀) 2 0 = c t := by simp [Gtop, G₀]
          rw [hv, abs_of_pos hpos]
      · have hle := Finset.le_sup'
          (fun i : Fin 3 ↦ |(c t • Gtop) i 0 - (c t • G₀) i 0|) (Finset.mem_univ 2)
        have hv : |(c t • Gtop) 2 0 - (c t • G₀) 2 0| = c t := by
          have hsub : (c t • Gtop) 2 0 - (c t • G₀) 2 0 = c t := by simp [Gtop, G₀]
          rw [hsub, abs_of_pos hpos]
        exact le_of_eq_of_le hv.symm hle
    · apply le_antisymm
      · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
        rcases fin3_cases i with rfl | rfl | rfl
        · simp [Gtop, G₀, hpos.le]
        · have hv : (c t • Gtop) 1 1 - (c t • G₀) 1 1 = -(2 * c t) := by simp [Gtop, G₀]; ring
          rw [hv, abs_neg, abs_of_pos (by linarith)]
        · have hv : (c t • Gtop) 2 1 - (c t • G₀) 2 1 = -c t := by simp [Gtop, G₀]
          rw [hv, abs_neg, abs_of_pos hpos]; linarith
      · have hle := Finset.le_sup'
          (fun i : Fin 3 ↦ |(c t • Gtop) i 1 - (c t • G₀) i 1|) (Finset.mem_univ 1)
        have hv : |(c t • Gtop) 1 1 - (c t • G₀) 1 1| = 2 * c t := by
          have hsub : (c t • Gtop) 1 1 - (c t • G₀) 1 1 = -(2 * c t) := by simp [Gtop, G₀]; ring
          rw [hsub, abs_neg, abs_of_pos (by linarith)]
        exact le_of_eq_of_le hv.symm hle
  have hpick_G0 : ∀ j : Fin 2, rowIndexPick (fun r : Fin 3 ↦ G₀ r j) = 0 := by
    intro j
    by_contra hne
    have hle := (rowIndexPick_spec (fun r : Fin 3 ↦ G₀ r j)).1 0
    rcases fin3_cases (rowIndexPick fun r : Fin 3 ↦ G₀ r j) with h0 | h1 | h2
    · exact hne h0
    · rw [h1] at hle
      rcases fin2_cases j with rfl | rfl <;> norm_num [G₀] at hle
    · rw [h2] at hle
      rcases fin2_cases j with rfl | rfl <;> norm_num [G₀] at hle
  have hmargin : ∀ t : ℕ, ∀ j : Fin 2,
      2 * historyApproxErr (M t) (Mtilde t) j <
        winnerMargin (Mtilde t) (rowIndexPick fun r ↦ Mtilde t r j) j := by
    intro t j
    have hpos := hc_pos t
    have hpick0 : rowIndexPick (fun r : Fin 3 ↦ Mtilde t r j) = 0 := by
      rw [hdense t]
      have hscale := rowIndexPick_smul_of_ne_zero hpos.ne' (fun r : Fin 3 ↦ G₀ r j)
      have heq : (fun r : Fin 3 ↦ (c t • G₀) r j) = fun r ↦ c t * G₀ r j := rfl
      rw [heq, hscale, hpick_G0 j]
    rw [hpick0, winnerMargin_eq_sup']
    rcases fin2_cases j with rfl | rfl
    · rw [(herr_val t).1, hdense t]
      have hsup : (Finset.univ.erase (0 : Fin 3)).sup' (by decide)
          (fun i : Fin 3 ↦ |(c t • G₀) i 0|) = c t := by
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun i hi ↦ ?_
          rcases fin3_cases i with rfl | rfl | rfl
          · simp at hi
          · have hv : (c t • G₀) 1 0 = c t := by simp [G₀]
            rw [hv, abs_of_pos hpos]
          · have hv : (c t • G₀) 2 0 = -c t := by simp [G₀]
            rw [hv, abs_neg, abs_of_pos hpos]
        · have h1 : (1 : Fin 3) ∈ Finset.univ.erase 0 := by decide
          have hle := Finset.le_sup' (fun i : Fin 3 ↦ |(c t • G₀) i 0|) h1
          have hv : |(c t • G₀) 1 0| = c t := by
            have hsub : (c t • G₀) 1 0 = c t := by simp [G₀]
            rw [hsub, abs_of_pos hpos]
          exact le_of_eq_of_le hv.symm hle
      have h0 : |(c t • G₀) 0 0| = 10 * c t := by
        have hv : (c t • G₀) 0 0 = 10 * c t := by simp [G₀]; ring
        rw [hv, abs_of_pos (by linarith)]
      linarith
    · rw [(herr_val t).2, hdense t]
      have hsup : (Finset.univ.erase (0 : Fin 3)).sup' (by decide)
          (fun i : Fin 3 ↦ |(c t • G₀) i 1|) = 2 * c t := by
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun i hi ↦ ?_
          rcases fin3_cases i with rfl | rfl | rfl
          · simp at hi
          · have hv : (c t • G₀) 1 1 = 2 * c t := by simp [G₀]; ring
            rw [hv, abs_of_pos (by linarith)]
          · have hv : (c t • G₀) 2 1 = c t := by simp [G₀]
            rw [hv, abs_of_pos hpos]; linarith
        · have h1 : (1 : Fin 3) ∈ Finset.univ.erase 0 := by decide
          have hle := Finset.le_sup' (fun i : Fin 3 ↦ |(c t • G₀) i 1|) h1
          have hv : |(c t • G₀) 1 1| = 2 * c t := by
            have hsub : (c t • G₀) 1 1 = 2 * c t := by simp [G₀]; ring
            rw [hsub, abs_of_pos (by linarith)]
          exact le_of_eq_of_le hv.symm hle
      have h0 : |(c t • G₀) 0 1| = 8 * c t := by
        have hv : (c t • G₀) 0 1 = -(8 * c t) := by simp [G₀]; ring
        rw [hv, abs_neg, abs_of_pos (by linarith)]
      linarith
  have herr_pos : ∀ t : ℕ, ∀ j : Fin 2, 0 < historyApproxErr (M t) (Mtilde t) j := by
    intro t j
    have hpos := hc_pos t
    rcases fin2_cases j with rfl | rfl
    · rw [(herr_val t).1]; exact hpos
    · rw [(herr_val t).2]; linarith
  exact ⟨herr_pos, hmargin, taco_exact_history_preservation 1 (1 / 2) G hmargin⟩

end SparseHistory

end Papers.arxiv_2610_02199
