module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justo E. Karell, "Update-Magnitude State
   Redistribution (UM-SRD): A Shut-off Extension of Weighted SRD for Cut-Cell Methods",
   arXiv:2605.04863, https://arxiv.org/abs/2605.04863v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Justo E. Karell,
"Update-Magnitude State Redistribution (UM-SRD): A Shut-off Extension of Weighted SRD for
Cut-Cell Methods", arXiv:2605.04863 (v2), https://arxiv.org/abs/2605.04863v2.
Original paper copyright (c) 2026 Justo E. Karell, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md.
-/

public import Papers.arxiv_2605_04863.OneDimTVD

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Accuracy Analysis and Steady-State Preservation for UM-SRD

One-dimensional local consistency, higher-order unnormalized perturbation estimates, steady-state
preservation, Experiment 6 concrete verification, and steady-state error accumulation analysis for
Update-Magnitude State Redistribution (UM-SRD) (`arXiv:2605.04863v2`, Sections 4.2, 4.3, and 5.6):

1. **1D cut-cell partition and smooth cell averages**: exact cell edges `cutCellLeftEdge` /
   `cutCellRightEdge` matching `oneSmallCellVol`, exact integral cell averages `cutCellAvg`,
   constant preservation `cutCellAvg_const`, and the smooth adjacent-cell jump bound
   `abs_cutCellAvg_sub_pred_le` ($|\bar u_i - \bar u_{i-1}| \le 2 M h$).
2. **One-step local truncation errors and $\ell^\infty(\mathbb{Z})$ consistency**: discrete
   supremum norm `linfNormInt`, exact two-cell evaluation `linfNormInt_eq_max_pair`, base and
   UM-SRD truncation errors (`truncErrorBase`, `truncErrorUMMonotone`, `truncErrorUMDisjoint`),
   perturbation bounds, first-order consistency $\mathcal{O}(h)$ under normalized shut-off blending
   for merged-mesh and cut-cell upwind base schemes, and $\mathcal{O}(h^{p+1})$ higher-order
   perturbation bounds for unnormalized indicators $|s(h)| \le C_s h^p$.
3. **Steady-state perturbation and exact UM-SRD preservation**: non-preservation of non-constant
   steady states by both disjoint-neighborhood and Berger–Giuliani monotone-weight SRD, exact
   single-step and $k$-step steady-state preservation by UM-SRD, and Experiment 6 on `ZMod 50`.
4. **Steady-state error accumulation erratum and repaired theorems**: constancy of smooth advection
   steady states (`eq_of_advection_steady_state`), impossibility of conservative equal-state
   weights $(1 - \alpha, \alpha)$ (`no_conservative_equal_state_one_sub_alpha`), compiling
   counterexamples under all 1D model assumptions, and sharp repaired exact and asymptotic
   accumulation theorems for `srdDisjointLeftOp` and `srdMonotoneLeftOp`.

## Main declarations

- `Papers.arxiv_2605_04863`:
  - Cut-cell geometry and cell averages: `cutCellLeftEdge`, `cutCellLeftEdge_def`,
    `cutCellRightEdge`, `cutCellRightEdge_def`, `cutCellRightEdge_eq_succ_cutCellLeftEdge`,
    `cutCellRightEdge_sub_cutCellLeftEdge`, `cutCellLeftEdge_lt_cutCellRightEdge`, `cutCellAvg`,
    `cutCellAvg_def`, `cutCellAvg_const`, `abs_cutCellAvg_sub_pred_le`.
  - Truncation errors and local consistency: `linfNormInt`, `linfNormInt_def`,
    `bddAbove_abs_range_of_support_pair`, `linfNormInt_eq_max_pair`, `truncErrorBase`,
    `truncErrorBase_def`, `truncErrorUMMonotone`, `truncErrorUMMonotone_def`,
    `truncErrorUMDisjoint`, `truncErrorUMDisjoint_def`, `truncErrorUMMonotone_sub_base`,
    `truncErrorUMDisjoint_sub_base`, `linfNormInt_truncErrorUMMonotone_sub_base_le`,
    `linfNormInt_truncErrorUMDisjoint_sub_base_le`,
    `isBigO_linfNormInt_truncErrorUMMonotone_mergedUpwind`,
    `isBigO_linfNormInt_truncErrorUMDisjoint_mergedUpwind`,
    `isBigO_linfNormInt_truncErrorUMMonotone_cutCellUpwind`,
    `isBigO_linfNormInt_truncErrorUMDisjoint_cutCellUpwind`,
    `isBigO_linfNormInt_truncErrorUMMonotone_unnormalized`,
    `isBigO_linfNormInt_truncErrorUMDisjoint_unnormalized`.
  - Steady-state preservation and Experiment 6: `srdDisjointLeftOp_apply_left_ne_self`,
    `srdDisjointLeftOp_apply_cut_ne_self`, `srdDisjointLeftOp_ne_self_of_ne`,
    `srdMonotoneLeftOp_apply_left_ne_self`, `srdMonotoneLeftOp_apply_cut_ne_self`,
    `srdMonotoneLeftOp_ne_self_of_ne`, `umsrdMonotoneLeftBlendOp_neighborhoodBlend_self`,
    `umsrdDisjointLeftBlendOp_neighborhoodBlend_self`,
    `iterate_umsrdMonotoneLeftBlendOp_neighborhoodBlend_self`,
    `iterate_umsrdDisjointLeftBlendOp_neighborhoodBlend_self`, `exp6Init`, `exp6Init_def`,
    `exp6_steady_state_contrast`.
  - Steady-state accumulation erratum and repaired theorems: `eq_of_advection_steady_state`,
    `no_conservative_equal_state_one_sub_alpha`, `counterexample_cor_steady_accumulation_disjoint`,
    `counterexample_cor_steady_accumulation_monotone`, `srdDisjointLeftOp_iterate_error_general`,
    `srdDisjointLeftOp_iterate_error_steady`, `srdMonotoneLeftOp_iterate_apply`,
    `tendsto_srdMonotoneLeftOp_iterate_error_steady`.

## Source correspondence

- `umsrd_draft_v1.tex`:
  - `\eqref{eq:perturbation}`: `truncErrorUMMonotone_sub_base`, `truncErrorUMDisjoint_sub_base`.
  - `\label{prop:local-consistency}`: `linfNormInt_truncErrorUMMonotone_sub_base_le`,
    `linfNormInt_truncErrorUMDisjoint_sub_base_le`,
    `isBigO_linfNormInt_truncErrorUMMonotone_mergedUpwind`,
    `isBigO_linfNormInt_truncErrorUMDisjoint_mergedUpwind`,
    `isBigO_linfNormInt_truncErrorUMMonotone_cutCellUpwind`,
    `isBigO_linfNormInt_truncErrorUMDisjoint_cutCellUpwind`.
  - `\label{rem:unnormalized}`: `isBigO_linfNormInt_truncErrorUMMonotone_unnormalized`,
    `isBigO_linfNormInt_truncErrorUMDisjoint_unnormalized`.
  - `\label{prop:srd-steady}`: `srdDisjointLeftOp_ne_self_of_ne`,
    `srdMonotoneLeftOp_ne_self_of_ne`, `umsrdMonotoneLeftBlendOp_neighborhoodBlend_self`,
    `umsrdDisjointLeftBlendOp_neighborhoodBlend_self`,
    `iterate_umsrdMonotoneLeftBlendOp_neighborhoodBlend_self`,
    `iterate_umsrdDisjointLeftBlendOp_neighborhoodBlend_self`.
  - `\label{sec:exp-steady}` (Experiment 6): `exp6Init`, `exp6_steady_state_contrast`.
  - `\label{cor:steady-accumulation}`: `eq_of_advection_steady_state`,
    `no_conservative_equal_state_one_sub_alpha`,
    `counterexample_cor_steady_accumulation_disjoint`,
    `counterexample_cor_steady_accumulation_monotone`, `srdDisjointLeftOp_iterate_error_general`,
    `srdDisjointLeftOp_iterate_error_steady`, `srdMonotoneLeftOp_iterate_apply`,
    `tendsto_srdMonotoneLeftOp_iterate_error_steady`.

## Formalization Notes

1. **Weights and operator discrepancy in steady-state error accumulation**: In the proofs of
Proposition 3
   and Corollary 1, the paper simplifies $(h U_{j-1} + \alpha h U_j) / (h + \alpha h)$ to
   $(1 - \alpha) U_{j-1} + \alpha U_j$, whereas exact algebra yields
   $(1 / (1 + \alpha)) U_{j-1} + (\alpha / (1 + \alpha)) U_j$ (matching Experiment 6, where
   $(1.5 + 0.2 \cdot 2.5) / 1.2 = 5 / 3 = 1.6\overline{6} \ne 1.7$). No conservative equal-state
   assignment on volumes $(h, \alpha h)$ can have weights $(1 - \alpha, \alpha)$
   (`no_conservative_equal_state_one_sub_alpha`). Under repeated zero-flux application:
   - `srdDisjointLeftOp` reaches the exact conservative average
     $(1 / (1 + \alpha)) \varepsilon_{j-1} + (\alpha / (1 + \alpha)) \varepsilon_j$ in one step
     (`srdDisjointLeftOp_iterate_error_steady`; disproved for $(1 - \alpha, \alpha)$ in
     `counterexample_cor_steady_accumulation_disjoint`).
   - `srdMonotoneLeftOp` never equalizes the two cells in finitely many steps when
     $U_{j-1}^0 \ne U_j^0$ (`counterexample_cor_steady_accumulation_monotone`), contracting the
     difference by $\alpha^2$ per step (`srdMonotoneLeftOp_iterate_apply`), and both cell errors
     converge geometrically as $k \to \infty$ to the conservative average
     (`tendsto_srdMonotoneLeftOp_iterate_error_steady`).
2. **Smooth steady states of linear advection**: Every smooth
   steady state of $u_t + a u_x = 0$ ($a \ne 0$) is constant (`eq_of_advection_steady_state`), so
   $u(x_{j-1}) = u(x_j)$; for non-constant reference profiles, an explicit jump mismatch term
   appears (`srdDisjointLeftOp_iterate_error_general`).
-/

@[expose] public section

open scoped Asymptotics Topology

namespace Papers.arxiv_2605_04863

open NumericalAnalysis.FiniteVolume

/-! ### 1. One-Dimensional Cut-Cell Geometry and Smooth Cell Averages -/

section CutCellGeometry

/-- Left edge $x_{i - 1/2}$ of cell `i` on the 1D cut-cell mesh of background spacing `h` with a
single cut cell at index `j` of width $\alpha h$. -/
def cutCellLeftEdge (h α : ℝ) (j i : ℤ) : ℝ :=
  if i ≤ j then (i : ℝ) * h else ((i - 1 : ℤ) : ℝ) * h + α * h

/-- Definitional unfolding of `cutCellLeftEdge`. -/
theorem cutCellLeftEdge_def (h α : ℝ) (j i : ℤ) :
    cutCellLeftEdge h α j i =
      if i ≤ j then (i : ℝ) * h else ((i - 1 : ℤ) : ℝ) * h + α * h := rfl

/-- Right edge $x_{i + 1/2}$ of cell `i` on the 1D cut-cell mesh, defined as the left edge of
cell `i + 1`. -/
def cutCellRightEdge (h α : ℝ) (j i : ℤ) : ℝ := cutCellLeftEdge h α j (i + 1)

/-- Definitional unfolding of `cutCellRightEdge`. -/
theorem cutCellRightEdge_def (h α : ℝ) (j i : ℤ) :
    cutCellRightEdge h α j i = cutCellLeftEdge h α j (i + 1) := rfl

@[simp, grind =]
theorem cutCellRightEdge_eq_succ_cutCellLeftEdge (h α : ℝ) (j i : ℤ) :
    cutCellRightEdge h α j i = cutCellLeftEdge h α j (i + 1) := rfl

/-- The width of cell `i` on the 1D cut-cell partition equals `oneSmallCellVol α h j i`. -/
theorem cutCellRightEdge_sub_cutCellLeftEdge (h α : ℝ) (j i : ℤ) :
    cutCellRightEdge h α j i - cutCellLeftEdge h α j i = oneSmallCellVol α h j i := by
  rw [cutCellRightEdge_def, cutCellLeftEdge_def, cutCellLeftEdge_def, oneSmallCellVol_def]
  by_cases hij : i = j
  · subst hij
    simp only [le_refl, ↓reduceIte, show ¬ (i + 1 ≤ i) by omega, add_sub_cancel_right]; ring
  · by_cases hlt : i < j
    · simp only [show i + 1 ≤ j by omega, show i ≤ j by omega, hij, ↓reduceIte]; push_cast; ring
    · simp only [show ¬ (i + 1 ≤ j) by omega, show ¬ (i ≤ j) by omega, hij, ↓reduceIte]
      push_cast; ring

/-- Every cell on the 1D cut-cell partition has strictly positive length when `0 < h` and `0 < α`.
-/
theorem cutCellLeftEdge_lt_cutCellRightEdge {h α : ℝ} (hh : 0 < h) (hα : 0 < α) (j i : ℤ) :
    cutCellLeftEdge h α j i < cutCellRightEdge h α j i := by
  rw [← sub_pos, cutCellRightEdge_sub_cutCellLeftEdge, oneSmallCellVol_def]
  split_ifs
  · exact mul_pos hα hh
  · exact hh

/-- Exact cell average $\bar u_i = V_i^{-1} \int_{x_{i-1/2}}^{x_{i+1/2}} u(x)\,dx$ of a function
`u : ℝ → ℝ` over cell `i` of the 1D cut-cell mesh. -/
noncomputable def cutCellAvg (h α : ℝ) (j : ℤ) (u : ℝ → ℝ) (i : ℤ) : ℝ :=
  (oneSmallCellVol α h j i)⁻¹ * ∫ x in cutCellLeftEdge h α j i..cutCellRightEdge h α j i, u x

/-- Definitional unfolding of `cutCellAvg`. -/
theorem cutCellAvg_def (h α : ℝ) (j : ℤ) (u : ℝ → ℝ) (i : ℤ) :
    cutCellAvg h α j u i =
      (oneSmallCellVol α h j i)⁻¹ *
        ∫ x in cutCellLeftEdge h α j i..cutCellRightEdge h α j i, u x := rfl

/-- Exact cell averages preserve constant functions when `0 < h` and `0 < α`. -/
@[simp]
theorem cutCellAvg_const {h α : ℝ} (hh : 0 < h) (hα : 0 < α) (j : ℤ) (c : ℝ) (i : ℤ) :
    cutCellAvg h α j (fun _ ↦ c) i = c := by
  have hvol_pos : 0 < oneSmallCellVol α h j i :=
    cutCellRightEdge_sub_cutCellLeftEdge h α j i ▸
      sub_pos.mpr (cutCellLeftEdge_lt_cutCellRightEdge hh hα j i)
  rw [cutCellAvg_def, intervalIntegral.integral_const, smul_eq_mul,
    cutCellRightEdge_sub_cutCellLeftEdge, ← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul]

private lemma oneSmallCellVol_le_h {h α : ℝ} (hh : 0 < h) (hα1 : α ≤ 1) (j i : ℤ) :
    oneSmallCellVol α h j i ≤ h := by
  rw [oneSmallCellVol_def]; split_ifs <;> nlinarith

/-- Adjacent cell-average difference bound $|\bar u_i - \bar u_{i - 1}| \le 2 M h$ for any
differentiable profile `u : ℝ → ℝ` with globally bounded derivative `|deriv u x| ≤ M` on a 1D
cut-cell mesh with `0 < h`, `0 < α`, and `α ≤ 1`. -/
theorem abs_cutCellAvg_sub_pred_le {h α M : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hM : 0 ≤ M) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hderiv : ∀ x, |deriv u x| ≤ M)
    (j i : ℤ) :
    |cutCellAvg h α j u i - cutCellAvg h α j u (i - 1)| ≤ 2 * M * h := by
  let a : ℝ := cutCellLeftEdge h α j i
  let b : ℝ := cutCellRightEdge h α j i
  let c : ℝ := cutCellLeftEdge h α j (i - 1)
  have hca_right : cutCellRightEdge h α j (i - 1) = a := by simp [a]
  have hab_eq : b - a = oneSmallCellVol α h j i := cutCellRightEdge_sub_cutCellLeftEdge h α j i
  have hac_eq : a - c = oneSmallCellVol α h j (i - 1) := by
    simpa [hca_right, c] using cutCellRightEdge_sub_cutCellLeftEdge h α j (i - 1)
  have hVi_pos : 0 < oneSmallCellVol α h j i :=
    hab_eq ▸ sub_pos.mpr (cutCellLeftEdge_lt_cutCellRightEdge hh hα0 j i)
  have hVp_pos : 0 < oneSmallCellVol α h j (i - 1) :=
    hac_eq ▸ hca_right ▸ sub_pos.mpr (cutCellLeftEdge_lt_cutCellRightEdge hh hα0 j (i - 1))
  have hba_le : b - a ≤ h := hab_eq.trans_le (oneSmallCellVol_le_h hh hα1 j i)
  have hac_le : a - c ≤ h := hac_eq.trans_le (oneSmallCellVol_le_h hh hα1 j (i - 1))
  have hab : a ≤ b := by linarith [hVi_pos, hab_eq]
  have hca : c ≤ a := by linarith [hVp_pos, hac_eq]
  have hlip : ∀ x : ℝ, |u x - u a| ≤ M * |x - a| := fun x ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (f := u) (C := M) (fun z _ ↦ hu z)
      (fun z _ ↦ by simpa [Real.norm_eq_abs] using hderiv z) convex_univ
      (Set.mem_univ a) (Set.mem_univ x)
  have hcont : Continuous u := hu.continuous
  have hbound_int : ∀ {p q V : ℝ}, p ≤ q → q - p = V → 0 < V →
      (∀ x ∈ Set.uIoc p q, |x - a| ≤ h) → |V⁻¹ * ∫ x in p..q, u x - u a| ≤ M * h := by
    intro p q V hpq hqp hV hdist
    have hInt : ‖∫ x in p..q, (u x - u a)‖ ≤ (M * h) * |q - p| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ by
        rw [Real.norm_eq_abs]
        exact (hlip x).trans (mul_le_mul_of_nonneg_left (hdist x hx) hM)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hpq), hqp] at hInt
    rw [abs_mul, abs_of_pos (inv_pos.mpr hV)]
    calc
      V⁻¹ * |∫ x in p..q, (u x - u a)| ≤ V⁻¹ * (M * h * V) :=
        mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr hV.le)
      _ = M * h := by field_simp [hV.ne']
  have hshift : ∀ {p q V : ℝ}, q - p = V → 0 < V →
      V⁻¹ * (∫ x in p..q, u x) - u a = V⁻¹ * ∫ x in p..q, (u x - u a) := by
    intro p q V hqp hV
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable p q) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, hqp, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hV.ne', one_mul]
  have hbound_i : |cutCellAvg h α j u i - u a| ≤ M * h := by
    rw [cutCellAvg_def, hshift hab_eq hVi_pos]
    refine hbound_int hab hab_eq hVi_pos fun x hx ↦ ?_
    rw [Set.uIoc_of_le hab] at hx; rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le)]; linarith [hx.2]
  have hbound_p : |cutCellAvg h α j u (i - 1) - u a| ≤ M * h := by
    rw [cutCellAvg_def, hca_right, hshift hac_eq hVp_pos]
    refine hbound_int hca hac_eq hVp_pos fun y hy ↦ ?_
    rw [Set.uIoc_of_le hca] at hy
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.2)]; linarith [hy.1]
  rw [show cutCellAvg h α j u i - cutCellAvg h α j u (i - 1) =
    (cutCellAvg h α j u i - u a) - (cutCellAvg h α j u (i - 1) - u a) by ring]
  exact (abs_sub _ _).trans (by linarith [hbound_i, hbound_p])

end CutCellGeometry

/-! ### 2. One-Step Truncation Errors and Local Consistency -/

section TruncationErrorAndConsistency

/-- Discrete $\ell^\infty(\mathbb{Z})$ supremum norm $\|v\|_\infty = \sup_{i \in \mathbb{Z}} |v_i|$
on bi-infinite scalar sequences `ℤ → ℝ`. -/
noncomputable def linfNormInt (v : ℤ → ℝ) : ℝ := ⨆ i : ℤ, |v i|

/-- Definitional unfolding of `linfNormInt`. -/
theorem linfNormInt_def (v : ℤ → ℝ) : linfNormInt v = ⨆ i : ℤ, |v i| := rfl

private lemma abs_le_max_pair_of_support {j : ℤ} {v : ℤ → ℝ}
    (hsupp : ∀ i : ℤ, i ≠ j - 1 → i ≠ j → v i = 0) (i : ℤ) :
    |v i| ≤ max |v (j - 1)| |v j| := by
  by_cases h1 : i = j - 1
  · subst h1; exact le_max_left _ _
  · by_cases h2 : i = j
    · subst h2; exact le_max_right _ _
    · rw [hsupp i h1 h2, abs_zero]
      exact le_trans (abs_nonneg _) (le_max_left _ _)

/-- Any sequence `v : ℤ → ℝ` vanishing outside `{j - 1, j}` has bounded range of absolute values.
-/
theorem bddAbove_abs_range_of_support_pair {j : ℤ} {v : ℤ → ℝ}
    (hsupp : ∀ i : ℤ, i ≠ j - 1 → i ≠ j → v i = 0) :
    BddAbove (Set.range fun i : ℤ ↦ |v i|) :=
  ⟨max |v (j - 1)| |v j|, by rintro _ ⟨i, rfl⟩; exact abs_le_max_pair_of_support hsupp i⟩

/-- Exact evaluation of `linfNormInt` for a sequence `v : ℤ → ℝ` supported inside `{j - 1, j}`. -/
theorem linfNormInt_eq_max_pair {j : ℤ} {v : ℤ → ℝ}
    (hsupp : ∀ i : ℤ, i ≠ j - 1 → i ≠ j → v i = 0) :
    linfNormInt v = max |v (j - 1)| |v j| := by
  have hbdd := bddAbove_abs_range_of_support_pair hsupp
  rw [linfNormInt_def]
  exact le_antisymm (ciSup_le (abs_le_max_pair_of_support hsupp))
    (max_le (le_ciSup hbdd (j - 1)) (le_ciSup hbdd j))

/-- One-step local truncation error $\tau_i^{\mathrm{base}} = [B(\bar u^n)]_i - \bar u_i^{n+1}$
for a base scheme operator `B` evaluated on exact 1D cut-cell averages. -/
noncomputable def truncErrorBase (B : (ℤ → ℝ) → (ℤ → ℝ)) (h α : ℝ) (j : ℤ)
    (uNow uNext : ℝ → ℝ) (i : ℤ) : ℝ :=
  B (cutCellAvg h α j uNow) i - cutCellAvg h α j uNext i

/-- Definitional unfolding of `truncErrorBase`. -/
theorem truncErrorBase_def (B : (ℤ → ℝ) → (ℤ → ℝ)) (h α : ℝ) (j : ℤ)
    (uNow uNext : ℝ → ℝ) (i : ℤ) :
    truncErrorBase B h α j uNow uNext i =
      B (cutCellAvg h α j uNow) i - cutCellAvg h α j uNext i := rfl

/-- One-step local truncation error $\tau_i^{\mathrm{UM}} = [R_j(s) B(\bar u^n)]_i - \bar u_i^{n+1}$
for Berger–Giuliani monotone-weight blended redistribution applied after `B`. -/
noncomputable def truncErrorUMMonotone (B : (ℤ → ℝ) → (ℤ → ℝ)) (h α : ℝ) (j : ℤ) (s : ℝ)
    (uNow uNext : ℝ → ℝ) (i : ℤ) : ℝ :=
  umsrdMonotoneLeftBlendOp α h j s (B (cutCellAvg h α j uNow)) i - cutCellAvg h α j uNext i

/-- Definitional unfolding of `truncErrorUMMonotone`. -/
theorem truncErrorUMMonotone_def (B : (ℤ → ℝ) → (ℤ → ℝ)) (h α : ℝ) (j : ℤ) (s : ℝ)
    (uNow uNext : ℝ → ℝ) (i : ℤ) :
    truncErrorUMMonotone B h α j s uNow uNext i =
      umsrdMonotoneLeftBlendOp α h j s (B (cutCellAvg h α j uNow)) i -
        cutCellAvg h α j uNext i := rfl

/-- One-step local truncation error $\tau_i^{\mathrm{UM}} = [R_j(s) B(\bar u^n)]_i - \bar u_i^{n+1}$
for disjoint-neighborhood left-merging blended redistribution applied after `B`. -/
noncomputable def truncErrorUMDisjoint (B : (ℤ → ℝ) → (ℤ → ℝ)) (h α : ℝ) (j : ℤ) (s : ℝ)
    (uNow uNext : ℝ → ℝ) (i : ℤ) : ℝ :=
  umsrdDisjointLeftBlendOp α h j s (B (cutCellAvg h α j uNow)) i - cutCellAvg h α j uNext i

/-- Definitional unfolding of `truncErrorUMDisjoint`. -/
theorem truncErrorUMDisjoint_def (B : (ℤ → ℝ) → (ℤ → ℝ)) (h α : ℝ) (j : ℤ) (s : ℝ)
    (uNow uNext : ℝ → ℝ) (i : ℤ) :
    truncErrorUMDisjoint B h α j s uNow uNext i =
      umsrdDisjointLeftBlendOp α h j s (B (cutCellAvg h α j uNow)) i -
        cutCellAvg h α j uNext i := rfl

/-- Exact truncation-error perturbation identity
$\tau_i^{\mathrm{UM}} - \tau_i^{\mathrm{base}} = s [(S_j - \mathrm{Id}) B(\bar u^n)]_i$
for Berger–Giuliani monotone-weight blended redistribution. -/
theorem truncErrorUMMonotone_sub_base (B : (ℤ → ℝ) → (ℤ → ℝ)) (h α : ℝ) (j : ℤ) (s : ℝ)
    (uNow uNext : ℝ → ℝ) (i : ℤ) :
    truncErrorUMMonotone B h α j s uNow uNext i - truncErrorBase B h α j uNow uNext i =
      s * (srdMonotoneLeftOp α h j (B (cutCellAvg h α j uNow)) i -
        B (cutCellAvg h α j uNow) i) := by
  rw [truncErrorUMMonotone_def, truncErrorBase_def, umsrdMonotoneLeftBlendOp_eq_add_smul,
    smul_eq_mul]
  ring

/-- Exact truncation-error perturbation identity
$\tau_i^{\mathrm{UM}} - \tau_i^{\mathrm{base}} = s [(S_j - \mathrm{Id}) B(\bar u^n)]_i$
for disjoint-neighborhood left-merging blended redistribution. -/
theorem truncErrorUMDisjoint_sub_base (B : (ℤ → ℝ) → (ℤ → ℝ)) (h α : ℝ) (j : ℤ) (s : ℝ)
    (uNow uNext : ℝ → ℝ) (i : ℤ) :
    truncErrorUMDisjoint B h α j s uNow uNext i - truncErrorBase B h α j uNow uNext i =
      s * (srdDisjointLeftOp α h j (B (cutCellAvg h α j uNow)) i -
        B (cutCellAvg h α j uNow) i) := by
  rw [truncErrorUMDisjoint_def, truncErrorBase_def, umsrdDisjointLeftBlendOp_eq_add_smul,
    smul_eq_mul]
  ring

/-- Discrete $\ell^\infty(\mathbb{Z})$ perturbation bound
$\|\tau^{\mathrm{UM}} - \tau^{\mathrm{base}}\|_\infty \le |s| \cdot |[B(\bar u^n)]_j -
[B(\bar u^n)]_{j-1}|$ for Berger–Giuliani monotone-weight blended redistribution (`0 < h`,
`0 < α`, `α ≤ 1`). -/
theorem linfNormInt_truncErrorUMMonotone_sub_base_le (B : (ℤ → ℝ) → (ℤ → ℝ)) {h α : ℝ}
    (hh : 0 < h) (hα0 : 0 < α) (hα1 : α ≤ 1) (j : ℤ) (s : ℝ) (uNow uNext : ℝ → ℝ) :
    linfNormInt (fun i ↦ truncErrorUMMonotone B h α j s uNow uNext i -
        truncErrorBase B h α j uNow uNext i) ≤
      |s| * |B (cutCellAvg h α j uNow) j - B (cutCellAvg h α j uNow) (j - 1)| := by
  let V : ℤ → ℝ := B (cutCellAvg h α j uNow)
  have hne : j - 1 ≠ j := by omega
  have hsupp : ∀ i : ℤ, i ≠ j - 1 → i ≠ j →
      truncErrorUMMonotone B h α j s uNow uNext i - truncErrorBase B h α j uNow uNext i = 0 :=
    fun i hi1 hi2 ↦ by
      rw [truncErrorUMMonotone_sub_base, srdMonotoneLeftOp_apply_other α h hi1 hi2, sub_self,
        mul_zero]
  rw [linfNormInt_eq_max_pair hsupp]
  have hnn : 0 ≤ |s| * |V j - V (j - 1)| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  refine max_le ?_ ?_
  · rw [truncErrorUMMonotone_sub_base, srdMonotoneLeftOp_sub_apply_left hh hα0 hne, smul_eq_mul,
      abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hα0.le (sub_nonneg.mpr hα1))]
    nlinarith [show α * (1 - α) ≤ 1 by nlinarith]
  · rw [truncErrorUMMonotone_sub_base, srdMonotoneLeftOp_sub_apply_cut α hh hne, smul_eq_mul,
      abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_sub_comm (V (j - 1)) (V j)]
    nlinarith

/-- Discrete $\ell^\infty(\mathbb{Z})$ perturbation bound
$\|\tau^{\mathrm{UM}} - \tau^{\mathrm{base}}\|_\infty \le |s| \cdot |[B(\bar u^n)]_j -
[B(\bar u^n)]_{j-1}|$ for disjoint-neighborhood left-merging blended redistribution (`0 < h`,
`0 ≤ α`). -/
theorem linfNormInt_truncErrorUMDisjoint_sub_base_le (B : (ℤ → ℝ) → (ℤ → ℝ)) {h α : ℝ}
    (hh : 0 < h) (hα : 0 ≤ α) (j : ℤ) (s : ℝ) (uNow uNext : ℝ → ℝ) :
    linfNormInt (fun i ↦ truncErrorUMDisjoint B h α j s uNow uNext i -
        truncErrorBase B h α j uNow uNext i) ≤
      |s| * |B (cutCellAvg h α j uNow) j - B (cutCellAvg h α j uNow) (j - 1)| := by
  let V : ℤ → ℝ := B (cutCellAvg h α j uNow)
  have hne : j - 1 ≠ j := by omega
  have h1α : 0 < 1 + α := by linarith
  have hsupp : ∀ i : ℤ, i ≠ j - 1 → i ≠ j →
      truncErrorUMDisjoint B h α j s uNow uNext i - truncErrorBase B h α j uNow uNext i = 0 :=
    fun i hi1 hi2 ↦ by
      rw [truncErrorUMDisjoint_sub_base, srdDisjointLeftOp_apply_other α h hi1 hi2, sub_self,
        mul_zero]
  rw [linfNormInt_eq_max_pair hsupp]
  have hnn : 0 ≤ |s| * |V j - V (j - 1)| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  refine max_le ?_ ?_
  · rw [truncErrorUMDisjoint_sub_base, srdDisjointLeftOp_sub_apply_left hh hα hne, smul_eq_mul,
      abs_mul, abs_mul, abs_of_nonneg (div_nonneg hα h1α.le)]
    nlinarith [(div_le_one h1α).mpr (show α ≤ 1 + α by linarith)]
  · rw [truncErrorUMDisjoint_sub_base, srdDisjointLeftOp_sub_apply_cut hh hα hne, smul_eq_mul,
      abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr h1α.le), abs_sub_comm (V (j - 1)) (V j)]
    nlinarith [inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ 1 + α by linarith)]

private lemma abs_upwindMergedStep_mergedCellWidth_cutCellAvg_sub_pred_le {a dt h α M : ℝ}
    (ha : 0 < a) (hdt : 0 ≤ dt) (hh : 0 < h) (hα0 : 0 < α) (hα1 : α ≤ 1) (hM : 0 ≤ M)
    (hcfl : a * dt ≤ h) {uNow : ℝ → ℝ} (huNow : Differentiable ℝ uNow)
    (hderiv : ∀ x, |deriv uNow x| ≤ M) (j : ℤ) :
    |upwindMergedStep a dt (mergedCellWidth α h j) (cutCellAvg h α j uNow) j -
        upwindMergedStep a dt (mergedCellWidth α h j) (cutCellAvg h α j uNow) (j - 1)| ≤
      4 * M * h := by
  have hmcfl := merged_cfl_of_full_mesh_cfl ha.le hdt hh ((div_le_one hh).mpr hcfl)
    (fun i : ℤ ↦ le_mergedCellWidth hα0.le hh.le j i)
  let c : ℤ → ℝ := fun i ↦ a * (dt / mergedCellWidth α h j i)
  let Q : ℤ → ℝ := cutCellAvg h α j uNow
  have hQ1 := abs_cutCellAvg_sub_pred_le hh hα0 hα1 hM huNow hderiv j j
  have hQ2 := abs_cutCellAvg_sub_pred_le hh hα0 hα1 hM huNow hderiv j (j - 1)
  rw [show upwindMergedStep a dt (mergedCellWidth α h j) Q j -
      upwindMergedStep a dt (mergedCellWidth α h j) Q (j - 1) =
    (1 - c j) * (Q j - Q (j - 1)) + c (j - 1) * (Q (j - 1) - Q (j - 1 - 1)) by
    simp only [upwindMergedStep_apply, c]; ring]
  calc
    |(1 - c j) * (Q j - Q (j - 1)) + c (j - 1) * (Q (j - 1) - Q (j - 1 - 1))|
      ≤ (1 - c j) * |Q j - Q (j - 1)| + c (j - 1) * |Q (j - 1) - Q (j - 1 - 1)| :=
        (abs_add_le _ _).trans_eq (by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hmcfl j).2),
            abs_of_nonneg (hmcfl (j - 1)).1])
    _ ≤ (1 - c j) * (2 * M * h) + c (j - 1) * (2 * M * h) :=
        add_le_add (mul_le_mul_of_nonneg_left hQ1 (sub_nonneg.mpr (hmcfl j).2))
          (mul_le_mul_of_nonneg_left hQ2 (hmcfl (j - 1)).1)
    _ ≤ 4 * M * h := by
        have hMh : 0 ≤ 2 * M * h := by positivity
        nlinarith [(hmcfl j).1, (hmcfl (j - 1)).2]

private lemma abs_upwindMergedStep_cutCell_cutCellAvg_sub_pred_le {a dt h α M : ℝ}
    (ha : 0 < a) (hdt : 0 ≤ dt) (hh : 0 < h) (hα0 : 0 < α) (hα1 : α ≤ 1) (hM : 0 ≤ M)
    (hcfl : a * dt ≤ h) {uNow : ℝ → ℝ} (huNow : Differentiable ℝ uNow)
    (hderiv : ∀ x, |deriv uNow x| ≤ M) (j : ℤ) :
    |upwindMergedStep a dt (oneSmallCellVol α h j) (cutCellAvg h α j uNow) j -
        upwindMergedStep a dt (oneSmallCellVol α h j) (cutCellAvg h α j uNow) (j - 1)| ≤
      (2 + α⁻¹) * (2 * M) * h := by
  have hne : j - 1 ≠ j := by omega
  let c : ℤ → ℝ := fun i ↦ a * (dt / oneSmallCellVol α h j i)
  let Q : ℤ → ℝ := cutCellAvg h α j uNow
  have hcj_nonneg : 0 ≤ c j := by
    dsimp only [c]; rw [oneSmallCellVol_self]
    exact mul_nonneg ha.le (div_nonneg hdt (mul_pos hα0 hh).le)
  have hcj_le : c j ≤ α⁻¹ := by
    dsimp only [c]; rw [oneSmallCellVol_self, ← mul_div_assoc]
    exact (div_le_div_of_nonneg_right hcfl (mul_pos hα0 hh).le).trans_eq
      (by field_simp [hh.ne', hα0.ne'])
  have hcp_nonneg : 0 ≤ c (j - 1) := by
    dsimp only [c]; rw [oneSmallCellVol_of_ne hne]; exact mul_nonneg ha.le (div_nonneg hdt hh.le)
  have hcp_le : c (j - 1) ≤ 1 := by
    dsimp only [c]; rw [oneSmallCellVol_of_ne hne, ← mul_div_assoc]; exact (div_le_one hh).mpr hcfl
  have hQ1 := abs_cutCellAvg_sub_pred_le hh hα0 hα1 hM huNow hderiv j j
  have hQ2 := abs_cutCellAvg_sub_pred_le hh hα0 hα1 hM huNow hderiv j (j - 1)
  have h1cj : |1 - c j| ≤ 1 + α⁻¹ := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show upwindMergedStep a dt (oneSmallCellVol α h j) Q j -
      upwindMergedStep a dt (oneSmallCellVol α h j) Q (j - 1) =
    (1 - c j) * (Q j - Q (j - 1)) + c (j - 1) * (Q (j - 1) - Q (j - 1 - 1)) by
    simp only [upwindMergedStep_apply, c]; ring]
  calc
    |(1 - c j) * (Q j - Q (j - 1)) + c (j - 1) * (Q (j - 1) - Q (j - 1 - 1))|
      ≤ |1 - c j| * |Q j - Q (j - 1)| + c (j - 1) * |Q (j - 1) - Q (j - 1 - 1)| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hcp_nonneg])
    _ ≤ (1 + α⁻¹) * (2 * M * h) + 1 * (2 * M * h) :=
        add_le_add (mul_le_mul h1cj hQ1 (abs_nonneg _) (by positivity))
          (mul_le_mul hcp_le hQ2 (abs_nonneg _) zero_le_one)
    _ = (2 + α⁻¹) * (2 * M) * h := by ring

private lemma linfNormInt_nonneg_of_support_pair {j : ℤ} {v : ℤ → ℝ}
    (hsupp : ∀ i : ℤ, i ≠ j - 1 → i ≠ j → v i = 0) :
    0 ≤ linfNormInt v := by
  rw [linfNormInt_eq_max_pair hsupp]
  exact le_trans (abs_nonneg _) (le_max_left _ _)

private lemma isBigO_truncErrorUMMonotone_of_bounds {α C : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {uNow : ℝ → ℝ} (uNext : ℝ → ℝ → ℝ) {B : ℝ → (ℤ → ℝ) → (ℤ → ℝ)} {s g : ℝ → ℝ} (j : ℤ)
    (hg : ∀ h > 0, 0 < g h)
    (hbound : ∀ h > 0,
      |s h| * |B h (cutCellAvg h α j uNow) j - B h (cutCellAvg h α j uNow) (j - 1)| ≤ C * g h) :
    (fun h ↦ linfNormInt fun i ↦
      truncErrorUMMonotone (B h) h α j (s h) uNow (uNext h) i -
        truncErrorBase (B h) h α j uNow (uNext h) i) =O[𝓝[>] 0] g := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh_pos : 0 < h := hh
  have hnn : 0 ≤ linfNormInt (fun i ↦ truncErrorUMMonotone (B h) h α j (s h) uNow (uNext h) i -
      truncErrorBase (B h) h α j uNow (uNext h) i) :=
    linfNormInt_nonneg_of_support_pair fun i hi1 hi2 ↦ by
      rw [truncErrorUMMonotone_sub_base, srdMonotoneLeftOp_apply_other α h hi1 hi2, sub_self,
        mul_zero]
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs, abs_of_pos (hg h hh_pos)]
  exact (linfNormInt_truncErrorUMMonotone_sub_base_le (B h) hh_pos hα0 hα1 j (s h) uNow
    (uNext h)).trans (hbound h hh_pos)

private lemma isBigO_truncErrorUMDisjoint_of_bounds {α C : ℝ} (hα0 : 0 ≤ α)
    {uNow : ℝ → ℝ} (uNext : ℝ → ℝ → ℝ) {B : ℝ → (ℤ → ℝ) → (ℤ → ℝ)} {s g : ℝ → ℝ} (j : ℤ)
    (hg : ∀ h > 0, 0 < g h)
    (hbound : ∀ h > 0,
      |s h| * |B h (cutCellAvg h α j uNow) j - B h (cutCellAvg h α j uNow) (j - 1)| ≤ C * g h) :
    (fun h ↦ linfNormInt fun i ↦
      truncErrorUMDisjoint (B h) h α j (s h) uNow (uNext h) i -
        truncErrorBase (B h) h α j uNow (uNext h) i) =O[𝓝[>] 0] g := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh_pos : 0 < h := hh
  have hnn : 0 ≤ linfNormInt (fun i ↦ truncErrorUMDisjoint (B h) h α j (s h) uNow (uNext h) i -
      truncErrorBase (B h) h α j uNow (uNext h) i) :=
    linfNormInt_nonneg_of_support_pair fun i hi1 hi2 ↦ by
      rw [truncErrorUMDisjoint_sub_base, srdDisjointLeftOp_apply_other α h hi1 hi2, sub_self,
        mul_zero]
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs, abs_of_pos (hg h hh_pos)]
  exact (linfNormInt_truncErrorUMDisjoint_sub_base_le (B h) hh_pos hα0 j (s h) uNow
    (uNext h)).trans (hbound h hh_pos)

/-- First-order local consistency $\|\tau^{\mathrm{UM}} - \tau^{\mathrm{base}}\|_\infty =
\mathcal{O}(h)$ as $h \to 0^+$ for Berger–Giuliani monotone-weight UM-SRD with the normalized
update-magnitude blending parameter and merged-mesh upwind base scheme. -/
theorem isBigO_linfNormInt_truncErrorUMMonotone_mergedUpwind {a α M p τ ε : ℝ}
    (ha : 0 < a) (hα0 : 0 < α) (hα1 : α ≤ 1) (hM : 0 ≤ M) (hτ : 0 < τ) (hε : 0 < ε)
    {uNow : ℝ → ℝ} (huNow : Differentiable ℝ uNow) (hderiv : ∀ x, |deriv uNow x| ≤ M)
    (uNext : ℝ → ℝ → ℝ) {dt : ℝ → ℝ} (hcfl : ∀ h > 0, 0 ≤ dt h ∧ a * dt h ≤ h) (j : ℤ) :
    (fun h ↦ linfNormInt fun i ↦
      truncErrorUMMonotone (upwindMergedStep a (dt h) (mergedCellWidth α h j)) h α j
        (neighborhoodBlend (monotoneLeftMergingNhbd j) p τ ε (cutCellAvg h α j uNow)
          (upwindMergedStep a (dt h) (mergedCellWidth α h j) (cutCellAvg h α j uNow)) j)
        uNow (uNext h) i -
      truncErrorBase (upwindMergedStep a (dt h) (mergedCellWidth α h j)) h α j
        uNow (uNext h) i) =O[𝓝[>] 0] id :=
  isBigO_truncErrorUMMonotone_of_bounds (C := 4 * M) hα0 hα1 uNext j (fun _ hh ↦ hh) fun h hh ↦ by
    obtain ⟨hdt0, hcfl_h⟩ := hcfl h hh
    obtain ⟨hs0, hs1⟩ := neighborhoodBlend_mem_Icc (M := monotoneLeftMergingNhbd j) (p := p) hτ hε
      (cutCellAvg h α j uNow)
      (upwindMergedStep a (dt h) (mergedCellWidth α h j) (cutCellAvg h α j uNow)) j
    rw [abs_of_nonneg hs0, id_eq]
    exact (mul_le_mul hs1 (abs_upwindMergedStep_mergedCellWidth_cutCellAvg_sub_pred_le ha hdt0 hh
      hα0 hα1 hM hcfl_h huNow hderiv j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- First-order local consistency $\|\tau^{\mathrm{UM}} - \tau^{\mathrm{base}}\|_\infty =
\mathcal{O}(h)$ as $h \to 0^+$ for disjoint-neighborhood left-merging UM-SRD with the normalized
update-magnitude blending parameter and merged-mesh upwind base scheme. -/
theorem isBigO_linfNormInt_truncErrorUMDisjoint_mergedUpwind {a α M p τ ε : ℝ}
    (ha : 0 < a) (hα0 : 0 < α) (hα1 : α ≤ 1) (hM : 0 ≤ M) (hτ : 0 < τ) (hε : 0 < ε)
    {uNow : ℝ → ℝ} (huNow : Differentiable ℝ uNow) (hderiv : ∀ x, |deriv uNow x| ≤ M)
    (uNext : ℝ → ℝ → ℝ) {dt : ℝ → ℝ} (hcfl : ∀ h > 0, 0 ≤ dt h ∧ a * dt h ≤ h) (j : ℤ) :
    (fun h ↦ linfNormInt fun i ↦
      truncErrorUMDisjoint (upwindMergedStep a (dt h) (mergedCellWidth α h j)) h α j
        (neighborhoodBlend (disjointLeftMergingNhbd j) p τ ε (cutCellAvg h α j uNow)
          (upwindMergedStep a (dt h) (mergedCellWidth α h j) (cutCellAvg h α j uNow)) j)
        uNow (uNext h) i -
      truncErrorBase (upwindMergedStep a (dt h) (mergedCellWidth α h j)) h α j
        uNow (uNext h) i) =O[𝓝[>] 0] id :=
  isBigO_truncErrorUMDisjoint_of_bounds (C := 4 * M) hα0.le uNext j (fun _ hh ↦ hh) fun h hh ↦ by
    obtain ⟨hdt0, hcfl_h⟩ := hcfl h hh
    obtain ⟨hs0, hs1⟩ := neighborhoodBlend_mem_Icc (M := disjointLeftMergingNhbd j) (p := p) hτ hε
      (cutCellAvg h α j uNow)
      (upwindMergedStep a (dt h) (mergedCellWidth α h j) (cutCellAvg h α j uNow)) j
    rw [abs_of_nonneg hs0, id_eq]
    exact (mul_le_mul hs1 (abs_upwindMergedStep_mergedCellWidth_cutCellAvg_sub_pred_le ha hdt0 hh
      hα0 hα1 hM hcfl_h huNow hderiv j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- First-order local consistency $\|\tau^{\mathrm{UM}} - \tau^{\mathrm{base}}\|_\infty =
\mathcal{O}(h)$ as $h \to 0^+$ for Berger–Giuliani monotone-weight UM-SRD with the cut-cell upwind
base scheme `upwindMergedStep a (dt h) (oneSmallCellVol α h j)` under the full-mesh CFL bound. -/
theorem isBigO_linfNormInt_truncErrorUMMonotone_cutCellUpwind {a α M p τ ε : ℝ}
    (ha : 0 < a) (hα0 : 0 < α) (hα1 : α ≤ 1) (hM : 0 ≤ M) (hτ : 0 < τ) (hε : 0 < ε)
    {uNow : ℝ → ℝ} (huNow : Differentiable ℝ uNow) (hderiv : ∀ x, |deriv uNow x| ≤ M)
    (uNext : ℝ → ℝ → ℝ) {dt : ℝ → ℝ} (hcfl : ∀ h > 0, 0 ≤ dt h ∧ a * dt h ≤ h) (j : ℤ) :
    (fun h ↦ linfNormInt fun i ↦
      truncErrorUMMonotone (upwindMergedStep a (dt h) (oneSmallCellVol α h j)) h α j
        (neighborhoodBlend (monotoneLeftMergingNhbd j) p τ ε (cutCellAvg h α j uNow)
          (upwindMergedStep a (dt h) (oneSmallCellVol α h j) (cutCellAvg h α j uNow)) j)
        uNow (uNext h) i -
      truncErrorBase (upwindMergedStep a (dt h) (oneSmallCellVol α h j)) h α j
        uNow (uNext h) i) =O[𝓝[>] 0] id :=
  isBigO_truncErrorUMMonotone_of_bounds (C := (2 + α⁻¹) * (2 * M)) hα0 hα1 uNext j
    (fun _ hh ↦ hh) fun h hh ↦ by
    obtain ⟨hdt0, hcfl_h⟩ := hcfl h hh
    obtain ⟨hs0, hs1⟩ := neighborhoodBlend_mem_Icc (M := monotoneLeftMergingNhbd j) (p := p) hτ hε
      (cutCellAvg h α j uNow)
      (upwindMergedStep a (dt h) (oneSmallCellVol α h j) (cutCellAvg h α j uNow)) j
    rw [abs_of_nonneg hs0, id_eq]
    exact (mul_le_mul hs1 (abs_upwindMergedStep_cutCell_cutCellAvg_sub_pred_le ha hdt0 hh hα0 hα1
      hM hcfl_h huNow hderiv j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- First-order local consistency $\|\tau^{\mathrm{UM}} - \tau^{\mathrm{base}}\|_\infty =
\mathcal{O}(h)$ as $h \to 0^+$ for disjoint-neighborhood left-merging UM-SRD with the cut-cell
upwind base scheme `upwindMergedStep a (dt h) (oneSmallCellVol α h j)` under the full-mesh CFL
bound. -/
theorem isBigO_linfNormInt_truncErrorUMDisjoint_cutCellUpwind {a α M p τ ε : ℝ}
    (ha : 0 < a) (hα0 : 0 < α) (hα1 : α ≤ 1) (hM : 0 ≤ M) (hτ : 0 < τ) (hε : 0 < ε)
    {uNow : ℝ → ℝ} (huNow : Differentiable ℝ uNow) (hderiv : ∀ x, |deriv uNow x| ≤ M)
    (uNext : ℝ → ℝ → ℝ) {dt : ℝ → ℝ} (hcfl : ∀ h > 0, 0 ≤ dt h ∧ a * dt h ≤ h) (j : ℤ) :
    (fun h ↦ linfNormInt fun i ↦
      truncErrorUMDisjoint (upwindMergedStep a (dt h) (oneSmallCellVol α h j)) h α j
        (neighborhoodBlend (disjointLeftMergingNhbd j) p τ ε (cutCellAvg h α j uNow)
          (upwindMergedStep a (dt h) (oneSmallCellVol α h j) (cutCellAvg h α j uNow)) j)
        uNow (uNext h) i -
      truncErrorBase (upwindMergedStep a (dt h) (oneSmallCellVol α h j)) h α j
        uNow (uNext h) i) =O[𝓝[>] 0] id :=
  isBigO_truncErrorUMDisjoint_of_bounds (C := (2 + α⁻¹) * (2 * M)) hα0.le uNext j
    (fun _ hh ↦ hh) fun h hh ↦ by
    obtain ⟨hdt0, hcfl_h⟩ := hcfl h hh
    obtain ⟨hs0, hs1⟩ := neighborhoodBlend_mem_Icc (M := disjointLeftMergingNhbd j) (p := p) hτ hε
      (cutCellAvg h α j uNow)
      (upwindMergedStep a (dt h) (oneSmallCellVol α h j) (cutCellAvg h α j uNow)) j
    rw [abs_of_nonneg hs0, id_eq]
    exact (mul_le_mul hs1 (abs_upwindMergedStep_cutCell_cutCellAvg_sub_pred_le ha hdt0 hh hα0 hα1
      hM hcfl_h huNow hderiv j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Higher-order perturbation estimate $\|\tau^{\mathrm{UM}} - \tau^{\mathrm{base}}\|_\infty =
\mathcal{O}(h^{p+1})$ as $h \to 0^+$ for Berger–Giuliani monotone-weight UM-SRD with an
unnormalized blending schedule satisfying $|s(h)| \le C_s h^p$. -/
theorem isBigO_linfNormInt_truncErrorUMMonotone_unnormalized {a α M Cs p : ℝ}
    (ha : 0 < a) (hα0 : 0 < α) (hα1 : α ≤ 1) (hM : 0 ≤ M) (hCs : 0 ≤ Cs)
    {uNow : ℝ → ℝ} (huNow : Differentiable ℝ uNow) (hderiv : ∀ x, |deriv uNow x| ≤ M)
    (uNext : ℝ → ℝ → ℝ) {dt s : ℝ → ℝ} (hcfl : ∀ h > 0, 0 ≤ dt h ∧ a * dt h ≤ h)
    (hs : ∀ h > 0, |s h| ≤ Cs * h ^ p) (j : ℤ) :
    (fun h ↦ linfNormInt fun i ↦
      truncErrorUMMonotone (upwindMergedStep a (dt h) (mergedCellWidth α h j)) h α j (s h)
        uNow (uNext h) i -
      truncErrorBase (upwindMergedStep a (dt h) (mergedCellWidth α h j)) h α j
        uNow (uNext h) i) =O[𝓝[>] 0] (fun h ↦ h ^ (p + 1)) :=
  isBigO_truncErrorUMMonotone_of_bounds (C := 4 * Cs * M) hα0 hα1 uNext j
    (fun h hh ↦ Real.rpow_pos_of_pos hh (p + 1)) fun h hh ↦ by
    obtain ⟨hdt0, hcfl_h⟩ := hcfl h hh
    calc
      |s h| * |upwindMergedStep a (dt h) (mergedCellWidth α h j) (cutCellAvg h α j uNow) j -
          upwindMergedStep a (dt h) (mergedCellWidth α h j) (cutCellAvg h α j uNow) (j - 1)|
        ≤ (Cs * h ^ p) * (4 * M * h) :=
          mul_le_mul (hs h hh) (abs_upwindMergedStep_mergedCellWidth_cutCellAvg_sub_pred_le ha hdt0
            hh hα0 hα1 hM hcfl_h huNow hderiv j) (abs_nonneg _)
            (mul_nonneg hCs (Real.rpow_nonneg hh.le p))
      _ = 4 * Cs * M * (h ^ p * h) := by ring
      _ = 4 * Cs * M * h ^ (p + 1) := by rw [Real.rpow_add hh, Real.rpow_one]

/-- Higher-order perturbation estimate $\|\tau^{\mathrm{UM}} - \tau^{\mathrm{base}}\|_\infty =
\mathcal{O}(h^{p+1})$ as $h \to 0^+$ for disjoint-neighborhood left-merging UM-SRD with an
unnormalized blending schedule satisfying $|s(h)| \le C_s h^p$. -/
theorem isBigO_linfNormInt_truncErrorUMDisjoint_unnormalized {a α M Cs p : ℝ}
    (ha : 0 < a) (hα0 : 0 < α) (hα1 : α ≤ 1) (hM : 0 ≤ M) (hCs : 0 ≤ Cs)
    {uNow : ℝ → ℝ} (huNow : Differentiable ℝ uNow) (hderiv : ∀ x, |deriv uNow x| ≤ M)
    (uNext : ℝ → ℝ → ℝ) {dt s : ℝ → ℝ} (hcfl : ∀ h > 0, 0 ≤ dt h ∧ a * dt h ≤ h)
    (hs : ∀ h > 0, |s h| ≤ Cs * h ^ p) (j : ℤ) :
    (fun h ↦ linfNormInt fun i ↦
      truncErrorUMDisjoint (upwindMergedStep a (dt h) (mergedCellWidth α h j)) h α j (s h)
        uNow (uNext h) i -
      truncErrorBase (upwindMergedStep a (dt h) (mergedCellWidth α h j)) h α j
        uNow (uNext h) i) =O[𝓝[>] 0] (fun h ↦ h ^ (p + 1)) :=
  isBigO_truncErrorUMDisjoint_of_bounds (C := 4 * Cs * M) hα0.le uNext j
    (fun h hh ↦ Real.rpow_pos_of_pos hh (p + 1)) fun h hh ↦ by
    obtain ⟨hdt0, hcfl_h⟩ := hcfl h hh
    calc
      |s h| * |upwindMergedStep a (dt h) (mergedCellWidth α h j) (cutCellAvg h α j uNow) j -
          upwindMergedStep a (dt h) (mergedCellWidth α h j) (cutCellAvg h α j uNow) (j - 1)|
        ≤ (Cs * h ^ p) * (4 * M * h) :=
          mul_le_mul (hs h hh) (abs_upwindMergedStep_mergedCellWidth_cutCellAvg_sub_pred_le ha hdt0
            hh hα0 hα1 hM hcfl_h huNow hderiv j) (abs_nonneg _)
            (mul_nonneg hCs (Real.rpow_nonneg hh.le p))
      _ = 4 * Cs * M * (h ^ p * h) := by ring
      _ = 4 * Cs * M * h ^ (p + 1) := by rw [Real.rpow_add hh, Real.rpow_one]

end TruncationErrorAndConsistency

/-! ### 3. Steady-State Perturbation, UM-SRD Preservation, and Experiment 6 -/

section SteadyStatePreservation

variable {ι : Type*} [AddCommGroupWithOne ι] [DecidableEq ι]

/-- Disjoint-neighborhood SRD strictly perturbs cell `j - 1` whenever `Un (j - 1) ≠ Un j` (`0 < h`,
`0 < α`, `j - 1 ≠ j`). -/
theorem srdDisjointLeftOp_apply_left_ne_self {α h : ℝ} (hh : 0 < h) (hα : 0 < α) {j : ι}
    (hne : j - 1 ≠ j) {Un : ι → ℝ} (hdiff : Un (j - 1) ≠ Un j) :
    srdDisjointLeftOp α h j Un (j - 1) ≠ Un (j - 1) := fun heq ↦ by
  have hsub : srdDisjointLeftOp α h j Un (j - 1) - Un (j - 1) = 0 := sub_eq_zero.mpr heq
  rw [srdDisjointLeftOp_sub_apply_left hh hα.le hne, smul_eq_mul, mul_eq_zero] at hsub
  exact hdiff (sub_eq_zero.mp (hsub.resolve_left (div_ne_zero hα.ne' (by linarith)))).symm

/-- Disjoint-neighborhood SRD strictly perturbs the cut cell `j` whenever `Un (j - 1) ≠ Un j`
(`0 < h`, `0 ≤ α`, `j - 1 ≠ j`). -/
theorem srdDisjointLeftOp_apply_cut_ne_self {α h : ℝ} (hh : 0 < h) (hα : 0 ≤ α) {j : ι}
    (hne : j - 1 ≠ j) {Un : ι → ℝ} (hdiff : Un (j - 1) ≠ Un j) :
    srdDisjointLeftOp α h j Un j ≠ Un j := fun heq ↦ by
  have hsub : srdDisjointLeftOp α h j Un j - Un j = 0 := sub_eq_zero.mpr heq
  rw [srdDisjointLeftOp_sub_apply_cut hh hα hne, smul_eq_mul, mul_eq_zero] at hsub
  exact hdiff (sub_eq_zero.mp (hsub.resolve_left (inv_ne_zero (by linarith))))

/-- Disjoint-neighborhood SRD fails to preserve any non-constant two-cell steady state
(`Un (j - 1) ≠ Un j`) when `0 < h`, `0 < α`, and `j - 1 ≠ j`. -/
theorem srdDisjointLeftOp_ne_self_of_ne {α h : ℝ} (hh : 0 < h) (hα : 0 < α) {j : ι}
    (hne : j - 1 ≠ j) {Un : ι → ℝ} (hdiff : Un (j - 1) ≠ Un j) :
    srdDisjointLeftOp α h j Un ≠ Un :=
  fun heq ↦ srdDisjointLeftOp_apply_left_ne_self hh hα hne hdiff (congrFun heq (j - 1))

/-- Berger–Giuliani monotone-weight SRD strictly perturbs cell `j - 1` whenever `Un (j - 1) ≠ Un j`
(`0 < h`, `0 < α`, `α < 1`, `j - 1 ≠ j`). -/
theorem srdMonotoneLeftOp_apply_left_ne_self {α h : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    {j : ι} (hne : j - 1 ≠ j) {Un : ι → ℝ} (hdiff : Un (j - 1) ≠ Un j) :
    srdMonotoneLeftOp α h j Un (j - 1) ≠ Un (j - 1) := fun heq ↦ by
  have hsub : srdMonotoneLeftOp α h j Un (j - 1) - Un (j - 1) = 0 := sub_eq_zero.mpr heq
  rw [srdMonotoneLeftOp_sub_apply_left hh hα0 hne, smul_eq_mul, mul_eq_zero] at hsub
  exact hdiff
    (sub_eq_zero.mp (hsub.resolve_left (mul_ne_zero hα0.ne' (sub_ne_zero.mpr hα1.ne')))).symm

/-- Berger–Giuliani monotone-weight SRD strictly perturbs the cut cell `j` whenever
`Un (j - 1) ≠ Un j` (`0 < h`, `α < 1`, `j - 1 ≠ j`). -/
theorem srdMonotoneLeftOp_apply_cut_ne_self {α h : ℝ} (hh : 0 < h) (hα1 : α < 1)
    {j : ι} (hne : j - 1 ≠ j) {Un : ι → ℝ} (hdiff : Un (j - 1) ≠ Un j) :
    srdMonotoneLeftOp α h j Un j ≠ Un j := fun heq ↦ by
  have hsub : srdMonotoneLeftOp α h j Un j - Un j = 0 := sub_eq_zero.mpr heq
  rw [srdMonotoneLeftOp_sub_apply_cut α hh hne, smul_eq_mul, mul_eq_zero] at hsub
  exact hdiff (sub_eq_zero.mp (hsub.resolve_left (sub_ne_zero.mpr hα1.ne')))

/-- Berger–Giuliani monotone-weight SRD fails to preserve any non-constant two-cell steady state
(`Un (j - 1) ≠ Un j`) when `0 < h`, `0 < α`, `α < 1`, and `j - 1 ≠ j`. -/
theorem srdMonotoneLeftOp_ne_self_of_ne {α h : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    {j : ι} (hne : j - 1 ≠ j) {Un : ι → ℝ} (hdiff : Un (j - 1) ≠ Un j) :
    srdMonotoneLeftOp α h j Un ≠ Un :=
  fun heq ↦ srdMonotoneLeftOp_apply_left_ne_self hh hα0 hα1 hne hdiff (congrFun heq (j - 1))

/-- Exact single-step steady-state preservation of Berger–Giuliani monotone-weight UM-SRD when the
base finite-volume update vanishes (`UStar = Un`) and `0 < p`. -/
theorem umsrdMonotoneLeftBlendOp_neighborhoodBlend_self (α h : ℝ) (j : ι) {p : ℝ} (hp : 0 < p)
    (τ ε : ℝ) (Un : ι → ℝ) :
    umsrdMonotoneLeftBlendOp α h j
        (neighborhoodBlend (monotoneLeftMergingNhbd j) p τ ε Un Un j) Un = Un := by
  ext i
  rw [neighborhoodBlend_self hp, umsrdMonotoneLeftBlendOp_def, localBlendedRedistOp_zero_blend]

/-- Exact single-step steady-state preservation of disjoint-neighborhood UM-SRD when the base
finite-volume update vanishes (`UStar = Un`) and `0 < p`. -/
theorem umsrdDisjointLeftBlendOp_neighborhoodBlend_self (α h : ℝ) (j : ι) {p : ℝ} (hp : 0 < p)
    (τ ε : ℝ) (Un : ι → ℝ) :
    umsrdDisjointLeftBlendOp α h j
        (neighborhoodBlend (disjointLeftMergingNhbd j) p τ ε Un Un j) Un = Un := by
  ext i
  rw [neighborhoodBlend_self hp, umsrdDisjointLeftBlendOp_def, localBlendedRedistOp_zero_blend]

/-- Exact $k$-step steady-state preservation of Berger–Giuliani monotone-weight UM-SRD under
repeated zero-update redistribution steps (`0 < p`). -/
theorem iterate_umsrdMonotoneLeftBlendOp_neighborhoodBlend_self (α h : ℝ) (j : ι) {p : ℝ}
    (hp : 0 < p) (τ ε : ℝ) (U₀ : ι → ℝ) (k : ℕ) :
    (fun U ↦ umsrdMonotoneLeftBlendOp α h j
        (neighborhoodBlend (monotoneLeftMergingNhbd j) p τ ε U U j) U)^[k] U₀ = U₀ := by
  induction k with
  | zero => rfl
  | succ _ ih =>
    rw [Function.iterate_succ_apply', ih,
      umsrdMonotoneLeftBlendOp_neighborhoodBlend_self α h j hp τ ε U₀]

/-- Exact $k$-step steady-state preservation of disjoint-neighborhood UM-SRD under repeated
zero-update redistribution steps (`0 < p`). -/
theorem iterate_umsrdDisjointLeftBlendOp_neighborhoodBlend_self (α h : ℝ) (j : ι) {p : ℝ}
    (hp : 0 < p) (τ ε : ℝ) (U₀ : ι → ℝ) (k : ℕ) :
    (fun U ↦ umsrdDisjointLeftBlendOp α h j
        (neighborhoodBlend (disjointLeftMergingNhbd j) p τ ε U U j) U)^[k] U₀ = U₀ := by
  induction k with
  | zero => rfl
  | succ _ ih =>
    rw [Function.iterate_succ_apply', ih,
      umsrdDisjointLeftBlendOp_neighborhoodBlend_self α h j hp τ ε U₀]

/-- Initial profile on `ZMod 50` with $U_{24} = 3/2$, $U_{25} = 5/2$, and $0$ elsewhere. -/
noncomputable def exp6Init : ZMod 50 → ℝ :=
  fun i ↦ if i = 24 then 3 / 2 else if i = 25 then 5 / 2 else 0

/-- Definitional unfolding of `exp6Init`. -/
theorem exp6Init_def (i : ZMod 50) :
    exp6Init i = if i = 24 then 3 / 2 else if i = 25 then 5 / 2 else 0 := rfl

private lemma exp6Init_24 : exp6Init 24 = 3 / 2 := by simp [exp6Init_def]

private lemma exp6Init_25 : exp6Init 25 = 5 / 2 := by
  have hne : (25 : ZMod 50) ≠ 24 := by decide
  simp [exp6Init_def, hne]

private lemma srdDisjointLeftOp_iterate_apply_pair {α h : ℝ} (hh : 0 < h) (hα : 0 ≤ α)
    {j : ι} (hne : j - 1 ≠ j) (U₀ : ι → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((srdDisjointLeftOp α h j)^[k] U₀) (j - 1) = (U₀ (j - 1) + α * U₀ j) / (1 + α) ∧
      ((srdDisjointLeftOp α h j)^[k] U₀) j = (U₀ (j - 1) + α * U₀ j) / (1 + α) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero =>
    simp only [zero_add, Function.iterate_one]
    exact ⟨srdDisjointLeftOp_apply_left_real hh hα hne U₀,
      srdDisjointLeftOp_apply_cut_real hh hα hne U₀⟩
  | succ n ih =>
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, Function.iterate_succ_apply']
    have h1α : 1 + α ≠ 0 := by linarith
    exact ⟨by rw [srdDisjointLeftOp_apply_left_real hh hα hne, ih.1, ih.2]; field_simp [h1α],
      by rw [srdDisjointLeftOp_apply_cut_real hh hα hne, ih.1, ih.2]; field_simp [h1α]⟩

/-- Concrete steady-state contrast on `ZMod 50` (`α = 1 / 5`, `h = 1 / 50`, `j = 25`, `p = 2`,
`τ = 1 / 10`, `ε = 10⁻¹⁴`): for every `k ≥ 1`, iterated disjoint-neighborhood SRD flattens both
cells `24` and `25` of `exp6Init` to `5 / 3` with maximum perturbation `5 / 6`, whereas iterated
UM-SRD preserves `exp6Init` identically for all `k : ℕ`. -/
theorem exp6_steady_state_contrast :
    (∀ k : ℕ, 1 ≤ k →
      ((srdDisjointLeftOp (1 / 5) (1 / 50) (25 : ZMod 50))^[k] exp6Init) 24 = 5 / 3 ∧
      ((srdDisjointLeftOp (1 / 5) (1 / 50) (25 : ZMod 50))^[k] exp6Init) 25 = 5 / 3 ∧
      max |((srdDisjointLeftOp (1 / 5) (1 / 50) (25 : ZMod 50))^[k] exp6Init) 24 - exp6Init 24|
          |((srdDisjointLeftOp (1 / 5) (1 / 50) (25 : ZMod 50))^[k] exp6Init) 25 - exp6Init 25| =
        5 / 6) ∧
    (∀ k : ℕ,
      (fun U ↦ umsrdDisjointLeftBlendOp (1 / 5) (1 / 50) (25 : ZMod 50)
          (neighborhoodBlend (disjointLeftMergingNhbd (25 : ZMod 50)) 2 (1 / 10)
            ((10 : ℝ) ^ (-14 : ℤ)) U U (25 : ZMod 50)) U)^[k] exp6Init = exp6Init) := by
  refine ⟨fun k hk ↦ ?_, fun k ↦
    iterate_umsrdDisjointLeftBlendOp_neighborhoodBlend_self (1 / 5) (1 / 50) (25 : ZMod 50)
      (by norm_num) (1 / 10) ((10 : ℝ) ^ (-14 : ℤ)) exp6Init k⟩
  have h24 : (25 : ZMod 50) - 1 = 24 := by decide
  have hpair := srdDisjointLeftOp_iterate_apply_pair (α := 1 / 5) (h := 1 / 50)
    (by norm_num) (by norm_num) (by decide : (25 : ZMod 50) - 1 ≠ 25) exp6Init hk
  rw [h24, exp6Init_24, exp6Init_25] at hpair
  have havg : (3 / 2 + (1 / 5 : ℝ) * (5 / 2)) / (1 + 1 / 5 : ℝ) = 5 / 3 := by norm_num
  refine ⟨hpair.1.trans havg, hpair.2.trans havg, ?_⟩
  rw [hpair.1.trans havg, hpair.2.trans havg, exp6Init_24, exp6Init_25]; norm_num

end SteadyStatePreservation

/-! ### 4. Steady-State Error Accumulation Erratum and Repaired Theorems -/

section SteadyStateAccumulation

variable {ι : Type*} [AddCommGroupWithOne ι] [DecidableEq ι]

/-- Every differentiable steady state of linear advection $u_t + a u_x = 0$ with $a \ne 0$
(i.e. $a u'(x) = 0$ for all $x \in \mathbb{R}$) is globally constant. -/
theorem eq_of_advection_steady_state {a : ℝ} (ha : a ≠ 0) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hsteady : ∀ x, a * deriv u x = 0) (x y : ℝ) :
    u x = u y :=
  is_const_of_deriv_eq_zero hu (fun z ↦ (mul_eq_zero.mp (hsteady z)).resolve_left ha) x y

/-- No conservative equal-state assignment on two cells of volumes `h` and `α * h` (`0 < h`,
`0 < α`) can have weights `(1 - α, α)` when `uLeft ≠ uCut`. -/
theorem no_conservative_equal_state_one_sub_alpha {h α uLeft uCut : ℝ} (hh : 0 < h)
    (hα : 0 < α) (hdiff : uLeft ≠ uCut) :
    let q := (1 - α) * uLeft + α * uCut
    h * q + (α * h) * q ≠ h * uLeft + (α * h) * uCut := by
  dsimp only
  intro heq
  have hfac : h * α ^ 2 * (uCut - uLeft) = 0 := by linarith
  exact hdiff (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
    (mul_ne_zero hh.ne' (pow_ne_zero 2 hα.ne')))).symm

/-- Compiling counterexample showing that the `(1 - α, α)` steady-state accumulation weights fail
for `srdDisjointLeftOp` under all standing 1D model assumptions (`N = 50`, `h = 1 / 50`,
`α = 1 / 5 ∈ (0, 1 / 2)`, `a = 1`, `dt = 1 / 100`, `a * dt / h ≤ 1`, smooth steady state `u = 0`).
-/
theorem counterexample_cor_steady_accumulation_disjoint :
    ∃ (h α a dt : ℝ) (u : ℝ → ℝ) (j : ZMod 50) (U₀ : ZMod 50 → ℝ) (xLeft xCut : ℝ),
      0 < h ∧ 0 < α ∧ α < 1 / 2 ∧ 0 < a ∧ 0 ≤ dt ∧ a * dt / h ≤ 1 ∧
      ContDiff ℝ ⊤ u ∧ (∀ x, a * deriv u x = 0) ∧
      ∀ k : ℕ, 1 ≤ k →
        ((srdDisjointLeftOp α h j)^[k] U₀) (j - 1) - u xLeft ≠
          (1 - α) * (U₀ (j - 1) - u xLeft) + α * (U₀ j - u xCut) := by
  refine ⟨1 / 50, 1 / 5, 1, 1 / 100, fun _ ↦ 0, 25, exp6Init, 0, 1 / 50,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    contDiff_const, fun x ↦ by simp, fun k hk ↦ ?_⟩
  have h24 : (25 : ZMod 50) - 1 = 24 := by decide
  rw [h24, (exp6_steady_state_contrast.1 k hk).1, exp6Init_24, exp6Init_25]; norm_num

/-- Exact closed-form $k$-step iterates of Berger–Giuliani monotone-weight SRD `srdMonotoneLeftOp`
on the two-cell stencil `{j - 1, j}` for every `k : ℕ` (`0 < h`, `0 < α`, `j - 1 ≠ j`). -/
theorem srdMonotoneLeftOp_iterate_apply {α h : ℝ} (hh : 0 < h) (hα : 0 < α) {j : ι}
    (hne : j - 1 ≠ j) (U₀ : ι → ℝ) (k : ℕ) :
    ((srdMonotoneLeftOp α h j)^[k] U₀) (j - 1) =
        ((1 + α ^ (2 * k + 1)) / (1 + α)) * U₀ (j - 1) +
          (α * (1 - α ^ (2 * k)) / (1 + α)) * U₀ j ∧
      ((srdMonotoneLeftOp α h j)^[k] U₀) j =
        ((1 - α ^ (2 * k)) / (1 + α)) * U₀ (j - 1) +
          ((α + α ^ (2 * k)) / (1 + α)) * U₀ j := by
  have h1α : 1 + α ≠ 0 := by linarith
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, mul_zero, zero_add, pow_one, pow_zero, sub_self,
      zero_div, zero_mul, add_zero]
    exact ⟨by field_simp [h1α], by field_simp [h1α]; ring⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hp1 : α ^ (2 * (m + 1) + 1) = α ^ (2 * m + 1) * α ^ 2 := by rw [← pow_add]; congr 1
    have hp2 : α ^ (2 * (m + 1)) = α ^ (2 * m) * α ^ 2 := by rw [← pow_add]; congr 1
    have hp3 : α ^ (2 * m + 1) = α ^ (2 * m) * α := pow_succ _ _
    exact ⟨by rw [srdMonotoneLeftOp_apply_left_real hh hα hne, ih.1, ih.2, hp1, hp2, hp3]
              field_simp [h1α]; ring,
      by rw [srdMonotoneLeftOp_apply_cut_real α hh hne, ih.1, ih.2, hp2, hp3]
         field_simp [h1α]; ring⟩

/-- Compiling counterexample showing that for `srdMonotoneLeftOp` under all standing 1D model
assumptions, every finite iterate `k ≥ 1` leaves the two cells strictly unequal and disagrees with
the `(1 - α, α)` error formula. -/
theorem counterexample_cor_steady_accumulation_monotone :
    ∃ (h α a dt : ℝ) (u : ℝ → ℝ) (j : ZMod 50) (U₀ : ZMod 50 → ℝ) (xLeft xCut : ℝ),
      0 < h ∧ 0 < α ∧ α < 1 / 2 ∧ 0 < a ∧ 0 ≤ dt ∧ a * dt / h ≤ 1 ∧
      ContDiff ℝ ⊤ u ∧ (∀ x, a * deriv u x = 0) ∧
      ∀ k : ℕ, 1 ≤ k →
        ((srdMonotoneLeftOp α h j)^[k] U₀) (j - 1) - u xLeft ≠
          ((srdMonotoneLeftOp α h j)^[k] U₀) j - u xCut ∧
        ((srdMonotoneLeftOp α h j)^[k] U₀) (j - 1) - u xLeft ≠
          (1 - α) * (U₀ (j - 1) - u xLeft) + α * (U₀ j - u xCut) := by
  refine ⟨1 / 50, 1 / 5, 1, 1 / 100, fun _ ↦ 0, 25, exp6Init, 0, 1 / 50,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    contDiff_const, fun x ↦ by simp, fun k _ ↦ ?_⟩
  have h24 : (25 : ZMod 50) - 1 = 24 := by decide
  have hpair := srdMonotoneLeftOp_iterate_apply (α := 1 / 5) (h := 1 / 50)
    (by norm_num) (by norm_num) (by decide : (25 : ZMod 50) - 1 ≠ 25) exp6Init k
  have hpow_pos : (0 : ℝ) < (1 / 5 : ℝ) ^ (2 * k) := pow_pos (by norm_num) (2 * k)
  rw [h24, exp6Init_24, exp6Init_25, pow_succ] at hpair
  dsimp only
  rw [h24, hpair.1, hpair.2, exp6Init_24, exp6Init_25]
  exact ⟨by intro heq; linarith [show (1 / 5 : ℝ) ^ (2 * k) = 0 by linear_combination -heq],
    by intro heq; linarith [show (1 / 5 : ℝ) ^ (2 * k) = -1 / 5 by linear_combination -6 * heq]⟩

/-- General exact steady-state error accumulation formula for repeated `srdDisjointLeftOp`
(`0 < h`, `0 ≤ α`, `j - 1 ≠ j`, `1 ≤ k`) relative to an arbitrary reference profile `u`,
separating the weighted initial error from the reference jump `u xCut - u xLeft`. -/
theorem srdDisjointLeftOp_iterate_error_general {α h : ℝ} (hh : 0 < h) (hα : 0 ≤ α) {j : ι}
    (hne : j - 1 ≠ j) (U₀ : ι → ℝ) (u : ℝ → ℝ) (xLeft xCut : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((srdDisjointLeftOp α h j)^[k] U₀) (j - 1) - u xLeft =
        (1 / (1 + α)) * (U₀ (j - 1) - u xLeft) + (α / (1 + α)) * (U₀ j - u xCut) +
          (α / (1 + α)) * (u xCut - u xLeft) ∧
      ((srdDisjointLeftOp α h j)^[k] U₀) j - u xCut =
        (1 / (1 + α)) * (U₀ (j - 1) - u xLeft) + (α / (1 + α)) * (U₀ j - u xCut) -
          (1 / (1 + α)) * (u xCut - u xLeft) := by
  have h1α : 1 + α ≠ 0 := by linarith
  have hpair := srdDisjointLeftOp_iterate_apply_pair hh hα hne U₀ hk
  exact ⟨by rw [hpair.1]; field_simp [h1α]; ring, by rw [hpair.2]; field_simp [h1α]; ring⟩

/-- Repaired exact steady-state error accumulation formula for repeated `srdDisjointLeftOp`
(`0 < h`, `0 ≤ α`, `j - 1 ≠ j`, `1 ≤ k`) when `u xLeft = u xCut` (as holds for every smooth steady
state of linear advection $u_t + a u_x = 0$, $a \ne 0$). -/
theorem srdDisjointLeftOp_iterate_error_steady {α h : ℝ} (hh : 0 < h) (hα : 0 ≤ α) {j : ι}
    (hne : j - 1 ≠ j) (U₀ : ι → ℝ) {u : ℝ → ℝ} {xLeft xCut : ℝ} (hu : u xLeft = u xCut)
    {k : ℕ} (hk : 1 ≤ k) :
    ((srdDisjointLeftOp α h j)^[k] U₀) (j - 1) - u xLeft =
        ((srdDisjointLeftOp α h j)^[k] U₀) j - u xCut ∧
      ((srdDisjointLeftOp α h j)^[k] U₀) j - u xCut =
        (1 / (1 + α)) * (U₀ (j - 1) - u xLeft) + (α / (1 + α)) * (U₀ j - u xCut) := by
  have hgen := srdDisjointLeftOp_iterate_error_general hh hα hne U₀ u xLeft xCut hk
  simp only [sub_eq_zero.mpr hu.symm, mul_zero, add_zero, sub_zero] at hgen
  exact ⟨hgen.1.trans hgen.2.symm, hgen.2⟩

/-- Repaired asymptotic steady-state error accumulation theorem for repeated Berger–Giuliani
monotone-weight SRD (`srdMonotoneLeftOp`, `0 < h`, `0 < α`, `α < 1`, `j - 1 ≠ j`): when
`u xLeft = u xCut`, both cell errors converge geometrically along `Filter.atTop` to the
conservative weighted average
$(1 / (1 + \alpha)) \varepsilon_{j - 1} + (\alpha / (1 + \alpha)) \varepsilon_j$. -/
theorem tendsto_srdMonotoneLeftOp_iterate_error_steady {α h : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α < 1) {j : ι} (hne : j - 1 ≠ j) (U₀ : ι → ℝ) {u : ℝ → ℝ} {xLeft xCut : ℝ}
    (hu : u xLeft = u xCut) :
    let errLim : ℝ := (1 / (1 + α)) * (U₀ (j - 1) - u xLeft) + (α / (1 + α)) * (U₀ j - u xCut)
    Filter.Tendsto (fun k : ℕ ↦ ((srdMonotoneLeftOp α h j)^[k] U₀) (j - 1) - u xLeft)
        Filter.atTop (𝓝 errLim) ∧
      Filter.Tendsto (fun k : ℕ ↦ ((srdMonotoneLeftOp α h j)^[k] U₀) j - u xCut)
        Filter.atTop (𝓝 errLim) := by
  dsimp only
  have h1α : 1 + α ≠ 0 := by linarith
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (α ^ 2) ^ k) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg α) (by nlinarith)
  have hleft_eq : (fun k : ℕ ↦ ((srdMonotoneLeftOp α h j)^[k] U₀) (j - 1) - u xLeft) =
      fun k : ℕ ↦ ((1 / (1 + α)) * (U₀ (j - 1) - u xLeft) + (α / (1 + α)) * (U₀ j - u xCut)) +
        ((α / (1 + α)) * (U₀ (j - 1) - U₀ j)) * (α ^ 2) ^ k := by
    ext k
    rw [(srdMonotoneLeftOp_iterate_apply hh hα0 hne U₀ k).1, pow_succ, pow_mul α 2 k, hu]
    field_simp [h1α]; ring
  have hcut_eq : (fun k : ℕ ↦ ((srdMonotoneLeftOp α h j)^[k] U₀) j - u xCut) =
      fun k : ℕ ↦ ((1 / (1 + α)) * (U₀ (j - 1) - u xLeft) + (α / (1 + α)) * (U₀ j - u xCut)) +
        ((1 / (1 + α)) * (U₀ j - U₀ (j - 1))) * (α ^ 2) ^ k := by
    ext k
    rw [(srdMonotoneLeftOp_iterate_apply hh hα0 hne U₀ k).2, pow_mul α 2 k, hu]
    field_simp [h1α]; ring
  exact ⟨by rw [hleft_eq]; simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)),
    by rw [hcut_eq]; simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hpow))⟩

end SteadyStateAccumulation

end Papers.arxiv_2605_04863
