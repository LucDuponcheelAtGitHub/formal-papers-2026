module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Andrea Pinamonti, Dung The
   Tran, Boqing Xue, "Sharp refined-direction Kakeya estimates in finite Heisenberg groups",
   arXiv:2608.14059v1, https://arxiv.org/abs/2608.14059v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_14059.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin

/-!
# Rearrangement Bounds, Selector Corner Estimates, and Phase-Cell Geometry

This module develops the discrete rearrangement and series estimates, the elementary four-corner
selector operator bounds, and the piecewise-linear convex-cell decomposition of the critical phase
functional for refined-direction Kakeya estimates on the finite Heisenberg group
$\mathbb{H}_n(\mathbb{F}_q)$ under standard Lean axioms.

## Main declarations

- `nonincreasingEnum`, `antitone_nonincreasingEnum`, `sum_rpow_eq_sum_nonincreasingEnum`,
  `index_add_one_le_card_filter`: nonincreasing enumeration of a real-valued function on a finite
  type and level-set rank inequality.
- `sum_inv_Icc_le_one_add_log`, `exists_sum_rpow_neg_le_const`, `exists_sum_rpow_neg_le_rpow`:
  finite harmonic and negative-power partial-sum estimates in the critical, supercritical, and
  subcritical regimes.
- `selectorOp_infty_infty_le`, `selectorOp_one_infty_le`, `selectorOp_infty_one_le`,
  `selectorOp_one_one_le`: elementary $\ell^u \to \ell^v$ bounds for line selector operators
  $T_{\mathcal{S}}$ at $(u, v) \in \{(\infty, \infty), (1, \infty), (\infty, 1), (1, 1)\}$.
- `phi3_sub_phi1`, `phi4_sub_phi2`, `phi1_sub_phi2`, `phi4_sub_phi3`,
  `criticalPhase_critical_input_of_lt`, `criticalPhase_critical_input_of_gt`: affine dominance
  identities and critical input-line phase formulas.
- `vertO`, `vertA`, `vertB`, `vertC`, `vertP`, `vertR`, `cell1`–`cell4`: the six reciprocal
  exponent vertices and four convex phase cells in $[0, 1]^2$.
- `unitSquare_eq_union_cells`, `cell4_eq_union_triangles`, `criticalPhase_eq_phi2_on_cell2`,
  `criticalPhase_eq_phi1_on_cell1`, `criticalPhase_eq_phi4_on_cell4`,
  `criticalPhase_eq_phi3_on_cell3`: cell covering of $[0, 1]^2$ and affine identification of
  $\Phi_n$ on each cell.
- `exists_segment_interp_of_mem_convexHull_three_ne`, `mem_convexHull_quadrilateral_of_ne`:
  two-point segment interpolation and truncated-quadrilateral exhaustion of punctured triangles
  $\mathrm{conv}\{P, V_1, V_2\} \setminus \{P\}$.

## Source correspondence

- Section 8 (`thm:diagonal-estimate` proof, `prop:critical-input-line` proof,
  `eq:critical-input-rearrangement`): `nonincreasingEnum`, `antitone_nonincreasingEnum`,
  `sum_rpow_eq_sum_nonincreasingEnum`, `index_add_one_le_card_filter`,
  `sum_inv_Icc_le_one_add_log`, `exists_sum_rpow_neg_le_const`, `exists_sum_rpow_neg_le_rpow`,
  `criticalPhase_critical_input_of_lt`, `criticalPhase_critical_input_of_gt`.
- Section 9 (`lem:six-values` proof, `eq:value-infty-infty`–`eq:value-one-one`):
  `selectorOp_infty_infty_le`, `selectorOp_one_infty_le`, `selectorOp_infty_one_le`,
  `selectorOp_one_one_le`.
- Section 9 (`eq:dominance-identities`, `eq:four-cells`, `lem:four-cells`, `eq:Phi-on-cells`,
  `thm:main` cell-filling geometry): `phi3_sub_phi1`, `phi4_sub_phi2`, `phi1_sub_phi2`,
  `phi4_sub_phi3`, `vertO`–`vertR`, `cell1`–`cell4`, `unitSquare_eq_union_cells`,
  `cell4_eq_union_triangles`, `criticalPhase_eq_phi1_on_cell1`–`criticalPhase_eq_phi4_on_cell4`,
  `exists_segment_interp_of_mem_convexHull_three_ne`, `mem_convexHull_quadrilateral_of_ne`.
-/

public section

namespace Papers.arxiv_2608_14059

open scoped ENNReal LinearAlgebra.Projectivization

/-! ### Nonincreasing rearrangement and finite harmonic / power-series bounds -/

section Rearrangement

/-- Nonincreasing enumeration `Fin (Fintype.card α) ≃ α` of a real-valued function `g` on a
finite type `α`, obtained by sorting `(Fintype.equivFin α).symm` and reversing `Fin`. -/
noncomputable def nonincreasingEnum {α : Type*} [Fintype α] (g : α → ℝ) :
    Fin (Fintype.card α) ≃ α :=
  Fin.revPerm.trans <|
    (Tuple.sort (g ∘ (Fintype.equivFin α).symm)).trans (Fintype.equivFin α).symm

/-- `g ∘ nonincreasingEnum g` is antitone (nonincreasing). -/
theorem antitone_nonincreasingEnum {α : Type*} [Fintype α] (g : α → ℝ) :
    Antitone (fun j : Fin (Fintype.card α) ↦ g (nonincreasingEnum g j)) := by
  let e := (Fintype.equivFin α).symm
  have hmono : Monotone ((g ∘ e) ∘ Tuple.sort (g ∘ e)) := Tuple.monotone_sort (g ∘ e)
  exact hmono.comp_antitone Fin.rev_anti

/-- Summing `(g x) ^ p` over `α` coincides with summing along `nonincreasingEnum g`. -/
theorem sum_rpow_eq_sum_nonincreasingEnum {α : Type*} [Fintype α] (g : α → ℝ) (p : ℝ) :
    ∑ x : α, g x ^ p = ∑ j : Fin (Fintype.card α), g (nonincreasingEnum g j) ^ p :=
  (Equiv.sum_comp (nonincreasingEnum g) fun x ↦ g x ^ p).symm

/-- For every index `j`, at least `(j : ℕ) + 1` elements `x : α` satisfy
`g (nonincreasingEnum g j) ≤ g x`. -/
theorem index_add_one_le_card_filter {α : Type*} [Fintype α] (g : α → ℝ)
    (j : Fin (Fintype.card α)) :
    (j : ℕ) + 1 ≤ (Finset.univ.filter fun x : α ↦ g (nonincreasingEnum g j) ≤ g x).card := by
  have hsub : (Finset.Iic j).map (nonincreasingEnum g).toEmbedding ⊆
      Finset.univ.filter fun x : α ↦ g (nonincreasingEnum g j) ≤ g x := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      antitone_nonincreasingEnum g (Finset.mem_Iic.mp hi)⟩
  calc
    (j : ℕ) + 1 = (Finset.Iic j).card := (Fin.card_Iic j).symm
    _ = ((Finset.Iic j).map (nonincreasingEnum g).toEmbedding).card := (Finset.card_map _).symm
    _ ≤ (Finset.univ.filter fun x : α ↦ g (nonincreasingEnum g j) ≤ g x).card :=
      Finset.card_le_card hsub

/-- Finite harmonic sum bound $\sum_{j=1}^M \frac{1}{j} \le 1 + \log M$ for $M \ge 1$. -/
theorem sum_inv_Icc_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ j ∈ Finset.Icc 1 M, (1 / (j : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction m with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (1 + (k + 1)) = insert (1 + k + 1) (Finset.Icc 1 (1 + k)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    have hnotMem : 1 + k + 1 ∉ Finset.Icc 1 (1 + k) := by simp only [Finset.mem_Icc]; lia
    rw [hIcc, Finset.sum_insert hnotMem, add_comm (1 / ((1 + k + 1 : ℕ) : ℝ))]
    have hk_pos : (0 : ℝ) < ((1 + k : ℕ) : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((1 + k + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / ((1 + k + 1 : ℕ) : ℝ) ≤
        Real.log ((1 + (k + 1) : ℕ) : ℝ) - Real.log ((1 + k : ℕ) : ℝ) := by
      have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      rw [inv_div, Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog
      have hsub : 1 - ((1 + k : ℕ) : ℝ) / ((1 + k + 1 : ℕ) : ℝ) =
          1 / ((1 + k + 1 : ℕ) : ℝ) := by
        rw [one_sub_div hk1_pos.ne']
        push_cast
        ring
      have hcast : ((1 + (k + 1) : ℕ) : ℝ) = ((1 + k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, ← hsub]
      exact hlog
    linarith [ih (Nat.le_add_right 1 k)]

/-- Uniform upper bound $\sum_{j=1}^M j^{-s} \le C$ for $s > 1$. -/
theorem exists_sum_rpow_neg_le_const {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∑ j ∈ Finset.Icc 1 M, (j : ℝ) ^ (-s) ≤ C := by
  have hsum : Summable (fun j : ℕ ↦ (j : ℝ) ^ (-s)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine ⟨1 + ∑' j : ℕ, (j : ℝ) ^ (-s), ?_, fun M ↦ ?_⟩
  · have htsum : 0 ≤ ∑' j : ℕ, (j : ℝ) ^ (-s) :=
      tsum_nonneg fun j ↦ Real.rpow_nonneg (Nat.cast_nonneg j) (-s)
    linarith
  · have hle : ∑ j ∈ Finset.Icc 1 M, (j : ℝ) ^ (-s) ≤ ∑' j : ℕ, (j : ℝ) ^ (-s) :=
      hsum.sum_le_tsum (Finset.Icc 1 M) fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg j) (-s)
    linarith

/-- Subcritical partial-sum bound $\sum_{j=1}^M j^{-s} \le C M^{1-s}$ for $0 < s < 1$ and
$M \ge 1$. -/
theorem exists_sum_rpow_neg_le_rpow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      ∑ j ∈ Finset.Icc 1 M, (j : ℝ) ^ (-s) ≤ C * (M : ℝ) ^ (1 - s) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  refine ⟨1 / (1 - s), div_pos zero_lt_one h1s, fun M hM ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction m with
  | zero =>
    simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow,
      mul_one]
    exact (le_div_iff₀ h1s).mpr (by linarith)
  | succ k ih =>
    have hIcc : Finset.Icc 1 (1 + (k + 1)) = insert (1 + k + 1) (Finset.Icc 1 (1 + k)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    have hnotMem : 1 + k + 1 ∉ Finset.Icc 1 (1 + k) := by simp only [Finset.mem_Icc]; lia
    rw [hIcc, Finset.sum_insert hnotMem, add_comm (((1 + k + 1 : ℕ) : ℝ) ^ (-s))]
    set a : ℝ := ((1 + k + 1 : ℕ) : ℝ)
    have ha_pos : 0 < a := by positivity
    have hx : -1 ≤ -(1 / a) := by
      have ha1 : (1 : ℝ) ≤ a := by dsimp [a]; exact_mod_cast (by lia : 1 ≤ 1 + k + 1)
      have h1a : 1 / a ≤ 1 := div_le_one_of_le₀ ha1 ha_pos.le
      linarith
    have hbern := rpow_one_add_le_one_add_mul_self hx h1s.le (by linarith : 1 - s ≤ 1)
    have hbase : 1 + -(1 / a) = ((1 + k : ℕ) : ℝ) / a := by
      rw [← sub_eq_add_neg, one_sub_div ha_pos.ne']
      congr 1; dsimp [a]; push_cast; ring
    rw [hbase, Real.div_rpow (Nat.cast_nonneg _) ha_pos.le] at hbern
    have hmul := mul_le_mul_of_nonneg_right hbern (Real.rpow_nonneg ha_pos.le (1 - s))
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos ha_pos (1 - s)).ne'] at hmul
    have hrhs : (1 + (1 - s) * -(1 / a)) * a ^ (1 - s) =
        a ^ (1 - s) - (1 - s) * a ^ (-s) := by
      have hexp : a ^ (1 - s) / a = a ^ (-s) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one a, ← Real.rpow_add ha_pos]
        congr 1; ring
      calc
        (1 + (1 - s) * -(1 / a)) * a ^ (1 - s)
          = a ^ (1 - s) - (1 - s) * (a ^ (1 - s) / a) := by ring
        _ = a ^ (1 - s) - (1 - s) * a ^ (-s) := by rw [hexp]
    rw [hrhs] at hmul
    have hstep : a ^ (-s) ≤ 1 / (1 - s) * a ^ (1 - s) -
        1 / (1 - s) * ((1 + k : ℕ) : ℝ) ^ (1 - s) := by
      rw [← mul_sub, one_div, inv_mul_eq_div, le_div_iff₀ h1s]
      linarith
    have hcast : ((1 + (k + 1) : ℕ) : ℝ) = a := by dsimp [a]; push_cast; ring
    rw [hcast]
    linarith [ih (Nat.le_add_right 1 k)]

end Rearrangement

/-! ### Elementary four-corner selector operator bounds -/

section SelectorCornerEstimates
variable {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]

/-- The $\ell^\infty \to \ell^\infty$ selector bound
$\|T_{\mathcal{S}} f\|_{\ell^\infty(\mathcal{D}_n)} \le |\mathbb{F}| \,
\|f\|_{\ell^\infty(\mathbb{H}_n(\mathbb{F}))}$. -/
theorem selectorOp_infty_infty_le (𝒮 : Selector n 𝔽) (f : HeisenbergN n 𝔽 → ℂ) :
    ‖WithLp.toLp ∞ (selectorOp 𝒮 f)‖ ≤ (Fintype.card 𝔽 : ℝ) * ‖WithLp.toLp ∞ f‖ := by
  rw [PiLp.norm_toLp, PiLp.norm_toLp]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg f))).mpr fun ϑ ↦ ?_
  calc
    ‖selectorOp 𝒮 f ϑ‖ = ‖∑ p ∈ (𝒮 ϑ).1.1, f p‖ := by rw [selectorOp_apply]
    _ ≤ ∑ p ∈ (𝒮 ϑ).1.1, ‖f p‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ (𝒮 ϑ).1.1, ‖f‖ := Finset.sum_le_sum fun p _ ↦ norm_le_pi_norm f p
    _ = (Fintype.card 𝔽 : ℝ) * ‖f‖ := by
      rw [Finset.sum_const, card_horizontalLine (𝒮 ϑ).1, nsmul_eq_mul]

/-- The $\ell^1 \to \ell^\infty$ selector bound
$\|T_{\mathcal{S}} f\|_{\ell^\infty(\mathcal{D}_n)} \le
\|f\|_{\ell^1(\mathbb{H}_n(\mathbb{F}))}$. -/
theorem selectorOp_one_infty_le (𝒮 : Selector n 𝔽) (f : HeisenbergN n 𝔽 → ℂ) :
    ‖WithLp.toLp ∞ (selectorOp 𝒮 f)‖ ≤ ‖WithLp.toLp 1 f‖ := by
  rw [PiLp.norm_toLp, PiLp.norm_eq_of_L1]
  have hrhs : 0 ≤ ∑ p : HeisenbergN n 𝔽, ‖f p‖ := Finset.sum_nonneg fun p _ ↦ norm_nonneg (f p)
  refine (pi_norm_le_iff_of_nonneg hrhs).mpr fun ϑ ↦ ?_
  calc
    ‖selectorOp 𝒮 f ϑ‖ = ‖∑ p ∈ (𝒮 ϑ).1.1, f p‖ := by rw [selectorOp_apply]
    _ ≤ ∑ p ∈ (𝒮 ϑ).1.1, ‖f p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ Finset.univ, ‖f p‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ ↦ norm_nonneg (f p)

/-- The $\ell^\infty \to \ell^1$ selector bound
$\|T_{\mathcal{S}} f\|_{\ell^1(\mathcal{D}_n)} \le 2 |\mathbb{F}|^{2n + 1}
\|f\|_{\ell^\infty(\mathbb{H}_n(\mathbb{F}))}$ for $n \ge 1$. -/
theorem selectorOp_infty_one_le (hn : 1 ≤ n) (𝒮 : Selector n 𝔽) (f : HeisenbergN n 𝔽 → ℂ) :
    ‖WithLp.toLp 1 (selectorOp 𝒮 f)‖ ≤
      2 * (Fintype.card 𝔽 : ℝ) ^ (2 * n + 1) * ‖WithLp.toLp ∞ f‖ := by
  have hpt := selectorOp_infty_infty_le 𝒮 f
  rw [PiLp.norm_toLp] at hpt
  rw [PiLp.norm_eq_of_L1]
  have hcard : (Fintype.card (RefinedDirection n 𝔽) : ℝ) ≤
      2 * (Fintype.card 𝔽 : ℝ) ^ (2 * n) := by
    exact_mod_cast (card_refinedDirection_lt_two_mul (𝔽 := 𝔽) hn).le
  calc
    ∑ ϑ : RefinedDirection n 𝔽, ‖selectorOp 𝒮 f ϑ‖
      ≤ ∑ _ϑ : RefinedDirection n 𝔽, ‖selectorOp 𝒮 f‖ :=
        Finset.sum_le_sum fun ϑ _ ↦ norm_le_pi_norm (selectorOp 𝒮 f) ϑ
    _ = (Fintype.card (RefinedDirection n 𝔽) : ℝ) * ‖selectorOp 𝒮 f‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (2 * (Fintype.card 𝔽 : ℝ) ^ (2 * n)) *
          ((Fintype.card 𝔽 : ℝ) * ‖WithLp.toLp ∞ f‖) :=
        mul_le_mul hcard hpt (norm_nonneg _) (by positivity)
    _ = 2 * (Fintype.card 𝔽 : ℝ) ^ (2 * n + 1) * ‖WithLp.toLp ∞ f‖ := by
        rw [pow_succ]; ring

/-- The $\ell^1 \to \ell^1$ selector bound
$\|T_{\mathcal{S}} f\|_{\ell^1(\mathcal{D}_n)} \le 2 |\mathbb{F}|^{2n - 1}
\|f\|_{\ell^1(\mathbb{H}_n(\mathbb{F}))}$ for $n \ge 1$. -/
theorem selectorOp_one_one_le (hn : 1 ≤ n) (𝒮 : Selector n 𝔽) (f : HeisenbergN n 𝔽 → ℂ) :
    ‖WithLp.toLp 1 (selectorOp 𝒮 f)‖ ≤
      2 * (Fintype.card 𝔽 : ℝ) ^ (2 * n - 1) * ‖WithLp.toLp 1 f‖ := by
  classical
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  have hfiber : ∀ p : HeisenbergN n 𝔽,
      ((Finset.univ.filter fun ϑ : RefinedDirection n 𝔽 ↦ p ∈ (𝒮 ϑ).1.1).card : ℝ) ≤
        2 * (Fintype.card 𝔽 : ℝ) ^ (2 * n - 1) := fun p ↦ by
    let emb : (Finset.univ.filter fun ϑ : RefinedDirection n 𝔽 ↦ p ∈ (𝒮 ϑ).1.1) →
        {L : HorizontalLine n 𝔽 // p ∈ L.1} :=
      fun ϑ ↦ ⟨(𝒮 ϑ.1).1, (Finset.mem_filter.mp ϑ.2).2⟩
    have hinj : Function.Injective emb := by
      intro ϑ₁ ϑ₂ hEq
      apply Subtype.ext
      have hL : (𝒮 ϑ₁.1).1 = (𝒮 ϑ₂.1).1 := congrArg Subtype.val hEq
      calc
        ϑ₁.1 = refinedDir (𝒮 ϑ₁.1).1 := (𝒮 ϑ₁.1).2.symm
        _ = refinedDir (𝒮 ϑ₂.1).1 := congrArg refinedDir hL
        _ = ϑ₂.1 := (𝒮 ϑ₂.1).2
    have hle : (Finset.univ.filter fun ϑ : RefinedDirection n 𝔽 ↦ p ∈ (𝒮 ϑ).1.1).card ≤
        2 * Fintype.card 𝔽 ^ (2 * n - 1) := by
      calc
        (Finset.univ.filter fun ϑ : RefinedDirection n 𝔽 ↦ p ∈ (𝒮 ϑ).1.1).card
          = Fintype.card (Finset.univ.filter fun ϑ : RefinedDirection n 𝔽 ↦ p ∈ (𝒮 ϑ).1.1) :=
            (Fintype.card_coe _).symm
        _ ≤ Fintype.card {L : HorizontalLine n 𝔽 // p ∈ L.1} :=
            Fintype.card_le_of_injective emb hinj
        _ = Fintype.card (ℙ 𝔽 (HorizontalSpace n 𝔽)) := card_linesThroughPoint p
        _ ≤ 2 * Fintype.card 𝔽 ^ (2 * n - 1) := card_spatialDirections_le_two_mul hn
    exact_mod_cast hle
  calc
    ∑ ϑ : RefinedDirection n 𝔽, ‖selectorOp 𝒮 f ϑ‖
      ≤ ∑ ϑ : RefinedDirection n 𝔽, ∑ p ∈ (𝒮 ϑ).1.1, ‖f p‖ :=
        Finset.sum_le_sum fun ϑ _ ↦ by rw [selectorOp_apply]; exact norm_sum_le _ _
    _ = ∑ ϑ : RefinedDirection n 𝔽, ∑ p : HeisenbergN n 𝔽,
          if p ∈ (𝒮 ϑ).1.1 then ‖f p‖ else 0 := by
        refine Finset.sum_congr rfl fun ϑ _ ↦ ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ p : HeisenbergN n 𝔽, ∑ ϑ : RefinedDirection n 𝔽,
          if p ∈ (𝒮 ϑ).1.1 then ‖f p‖ else 0 := Finset.sum_comm
    _ = ∑ p : HeisenbergN n 𝔽,
          ((Finset.univ.filter fun ϑ : RefinedDirection n 𝔽 ↦ p ∈ (𝒮 ϑ).1.1).card : ℝ) *
            ‖f p‖ := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p : HeisenbergN n 𝔽, (2 * (Fintype.card 𝔽 : ℝ) ^ (2 * n - 1)) * ‖f p‖ :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hfiber p) (norm_nonneg (f p))
    _ = 2 * (Fintype.card 𝔽 : ℝ) ^ (2 * n - 1) * ∑ p : HeisenbergN n 𝔽, ‖f p‖ := by
        rw [← Finset.mul_sum]

end SelectorCornerEstimates

/-! ### Dominance identities, critical input-line phase, and four convex cells -/

/-- First affine dominance identity $\phi_3(\alpha, \beta) - \phi_1(\alpha, \beta) =
\beta - \alpha$. -/
theorem phi3_sub_phi1 (n : ℕ) (α β : ℝ) : phi3 n α β - phi1 n α β = β - α := by
  simp only [phi3_apply, phi1_apply]; ring

/-- Second affine dominance identity $\phi_4(\alpha, \beta) - \phi_2(\alpha, \beta) =
2n (\beta - \alpha)$. -/
theorem phi4_sub_phi2 (n : ℕ) (α β : ℝ) : phi4 n α β - phi2 n α β = 2 * (n : ℝ) * (β - α) := by
  simp only [phi4_apply, phi2_apply]; ring

/-- Third affine dominance identity $\phi_1(\alpha, \beta) - \phi_2(\alpha, \beta) =
\alpha + (2n - 1) \beta - 1$. -/
theorem phi1_sub_phi2 (n : ℕ) (α β : ℝ) :
    phi1 n α β - phi2 n α β = α + (2 * (n : ℝ) - 1) * β - 1 := by
  simp only [phi1_apply, phi2_apply]; ring

/-- Fourth affine dominance identity $\phi_4(\alpha, \beta) - \phi_3(\alpha, \beta) =
1 - 2n \alpha$. -/
theorem phi4_sub_phi3 (n : ℕ) (α β : ℝ) : phi4 n α β - phi3 n α β = 1 - 2 * (n : ℝ) * α := by
  simp only [phi4_apply, phi3_apply]; ring

/-- On the critical input line $\alpha = \frac{1}{2n}$ with $0 < v < 2n$,
$\Phi_n(\frac{1}{2n}, \frac{1}{v}) = \frac{2n}{v} - \frac{1}{2n}$. -/
theorem criticalPhase_critical_input_of_lt {n : ℕ} {v : ℝ} (hv0 : 0 < v)
    (hvr : v < 2 * (n : ℝ)) :
    criticalPhase n (1 / (2 * (n : ℝ))) (1 / v) = 2 * (n : ℝ) / v - 1 / (2 * (n : ℝ)) := by
  have hr_pos : (0 : ℝ) < 2 * (n : ℝ) := hv0.trans hvr
  have hab : 1 / (2 * (n : ℝ)) ≤ 1 / v := one_div_le_one_div_of_le hv0 hvr.le
  have hp13 : phi1 n (1 / (2 * (n : ℝ))) (1 / v) ≤ phi3 n (1 / (2 * (n : ℝ))) (1 / v) := by
    linarith [phi3_sub_phi1 n (1 / (2 * (n : ℝ))) (1 / v)]
  have hp24 : phi2 n (1 / (2 * (n : ℝ))) (1 / v) ≤ phi4 n (1 / (2 * (n : ℝ))) (1 / v) := by
    have h := phi4_sub_phi2 n (1 / (2 * (n : ℝ))) (1 / v)
    nlinarith
  have hp43 : phi4 n (1 / (2 * (n : ℝ))) (1 / v) = phi3 n (1 / (2 * (n : ℝ))) (1 / v) := by
    have h := phi4_sub_phi3 n (1 / (2 * (n : ℝ))) (1 / v)
    rw [mul_one_div_cancel hr_pos.ne', sub_self] at h
    linarith
  have hval : phi3 n (1 / (2 * (n : ℝ))) (1 / v) = 2 * (n : ℝ) / v - 1 / (2 * (n : ℝ)) := by
    simp only [phi3_apply, mul_one_div]
  apply le_antisymm
  · rw [criticalPhase_le_iff, ← hval]
    exact ⟨hp13, hp24.trans_eq hp43, le_rfl, hp43.le⟩
  · rw [criticalPhase_def, ← hval]
    exact (le_max_left _ _).trans (le_max_right _ _)

/-- On the critical input line $\alpha = \frac{1}{2n}$ with $\beta \le \frac{1}{2n}$
(covering both $2n < v < \infty$ with $\beta = 1/v$ and $v = \infty$ with $\beta = 0$),
$\Phi_n(\frac{1}{2n}, \beta) = \frac{2n - 1}{2n}$. -/
theorem criticalPhase_critical_input_of_le {n : ℕ} (hn : 1 ≤ n) {β : ℝ}
    (hβ : β ≤ 1 / (2 * (n : ℝ))) :
    criticalPhase n (1 / (2 * (n : ℝ))) β = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
  have hr_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hr1_nonneg : (0 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hp31 : phi3 n (1 / (2 * (n : ℝ))) β ≤ phi1 n (1 / (2 * (n : ℝ))) β := by
    linarith [phi3_sub_phi1 n (1 / (2 * (n : ℝ))) β]
  have hp42 : phi4 n (1 / (2 * (n : ℝ))) β ≤ phi2 n (1 / (2 * (n : ℝ))) β := by
    have h := phi4_sub_phi2 n (1 / (2 * (n : ℝ))) β
    nlinarith
  have hp12 : phi1 n (1 / (2 * (n : ℝ))) β ≤ phi2 n (1 / (2 * (n : ℝ))) β := by
    have h := phi1_sub_phi2 n (1 / (2 * (n : ℝ))) β
    have hprod : (2 * (n : ℝ) - 1) * β ≤ (2 * (n : ℝ) - 1) * (1 / (2 * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hβ hr1_nonneg
    have hsum : 1 / (2 * (n : ℝ)) + (2 * (n : ℝ) - 1) * (1 / (2 * (n : ℝ))) = 1 := by
      field_simp
      ring
    linarith
  have hval : phi2 n (1 / (2 * (n : ℝ))) β = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
    simp only [phi2_apply]
    field_simp
  apply le_antisymm
  · rw [criticalPhase_le_iff, ← hval]
    exact ⟨hp12, le_rfl, hp31.trans hp12, hp42⟩
  · rw [criticalPhase_def, ← hval]
    exact (le_max_right _ _).trans (le_max_left _ _)

/-- On the critical input line $\alpha = \frac{1}{2n}$ with $2n < v$,
$\Phi_n(\frac{1}{2n}, \frac{1}{v}) = \frac{2n - 1}{2n}$. -/
theorem criticalPhase_critical_input_of_gt {n : ℕ} (hn : 1 ≤ n) {v : ℝ}
    (hvr : 2 * (n : ℝ) < v) :
    criticalPhase n (1 / (2 * (n : ℝ))) (1 / v) = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
  have hr_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  exact criticalPhase_critical_input_of_le hn (one_div_le_one_div_of_le hr_pos hvr.le)

/-- Origin vertex $O = (0, 0)$ of the reciprocal exponent square $[0, 1]^2$. -/
def vertO : ℝ × ℝ := (0, 0)

/-- Bottom-right vertex $A = (1, 0)$ of the reciprocal exponent square $[0, 1]^2$. -/
def vertA : ℝ × ℝ := (1, 0)

/-- Top-right vertex $B = (1, 1)$ of the reciprocal exponent square $[0, 1]^2$. -/
def vertB : ℝ × ℝ := (1, 1)

/-- Top-left vertex $C = (0, 1)$ of the reciprocal exponent square $[0, 1]^2$. -/
def vertC : ℝ × ℝ := (0, 1)

/-- Critical diagonal point $P = (\frac{1}{2n}, \frac{1}{2n})$ in $[0, 1]^2$. -/
noncomputable def vertP (n : ℕ) : ℝ × ℝ := (1 / (2 * (n : ℝ)), 1 / (2 * (n : ℝ)))

/-- Critical top-edge point $R = (\frac{1}{2n}, 1)$ in $[0, 1]^2$. -/
noncomputable def vertR (n : ℕ) : ℝ × ℝ := (1 / (2 * (n : ℝ)), 1)

/-- Coordinate formula for `vertO`. -/
@[simp] theorem vertO_def : vertO = (0, 0) := by rfl

/-- Coordinate formula for `vertA`. -/
@[simp] theorem vertA_def : vertA = (1, 0) := by rfl

/-- Coordinate formula for `vertB`. -/
@[simp] theorem vertB_def : vertB = (1, 1) := by rfl

/-- Coordinate formula for `vertC`. -/
@[simp] theorem vertC_def : vertC = (0, 1) := by rfl

/-- Coordinate formula for `vertP`. -/
@[simp] theorem vertP_def (n : ℕ) : vertP n = (1 / (2 * (n : ℝ)), 1 / (2 * (n : ℝ))) := by rfl

/-- Coordinate formula for `vertR`. -/
@[simp] theorem vertR_def (n : ℕ) : vertR n = (1 / (2 * (n : ℝ)), 1) := by rfl

/-- Cell $\mathcal{C}_2 = \mathrm{conv}\{O, A, P\}$. -/
noncomputable def cell2 (n : ℕ) : Set (ℝ × ℝ) := convexHull ℝ {vertO, vertA, vertP n}

/-- Cell $\mathcal{C}_1 = \mathrm{conv}\{A, P, B\}$. -/
noncomputable def cell1 (n : ℕ) : Set (ℝ × ℝ) := convexHull ℝ {vertA, vertP n, vertB}

/-- Cell $\mathcal{C}_4 = \mathrm{conv}\{O, C, R, P\}$. -/
noncomputable def cell4 (n : ℕ) : Set (ℝ × ℝ) := convexHull ℝ {vertO, vertC, vertR n, vertP n}

/-- Cell $\mathcal{C}_3 = \mathrm{conv}\{P, R, B\}$. -/
noncomputable def cell3 (n : ℕ) : Set (ℝ × ℝ) := convexHull ℝ {vertP n, vertR n, vertB}

/-- Unfolding formula for `cell2`. -/
theorem cell2_def (n : ℕ) : cell2 n = convexHull ℝ {vertO, vertA, vertP n} := by rfl

/-- Unfolding formula for `cell1`. -/
theorem cell1_def (n : ℕ) : cell1 n = convexHull ℝ {vertA, vertP n, vertB} := by rfl

/-- Unfolding formula for `cell4`. -/
theorem cell4_def (n : ℕ) : cell4 n = convexHull ℝ {vertO, vertC, vertR n, vertP n} := by rfl

/-- Unfolding formula for `cell3`. -/
theorem cell3_def (n : ℕ) : cell3 n = convexHull ℝ {vertP n, vertR n, vertB} := by rfl

private theorem mem_convexHull_three_of_weights {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v₀ v₁ v₂ x : E} {w₀ w₁ w₂ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hsum : w₀ + w₁ + w₂ = 1) (hx : w₀ • v₀ + w₁ • v₁ + w₂ • v₂ = x) :
    x ∈ convexHull ℝ ({v₀, v₁, v₂} : Set E) := by
  refine mem_convexHull_of_exists_fintype ![w₀, w₁, w₂] ![v₀, v₁, v₂] ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> assumption
  · simpa [Fin.sum_univ_three, add_assoc] using hsum
  · intro i; fin_cases i <;> simp
  · simpa [Fin.sum_univ_three, add_assoc] using hx

private theorem mem_convexHull_four_of_weights {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v₀ v₁ v₂ v₃ x : E} {w₀ w₁ w₂ w₃ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw₃ : 0 ≤ w₃) (hsum : w₀ + w₁ + w₂ + w₃ = 1)
    (hx : w₀ • v₀ + w₁ • v₁ + w₂ • v₂ + w₃ • v₃ = x) :
    x ∈ convexHull ℝ ({v₀, v₁, v₂, v₃} : Set E) := by
  refine mem_convexHull_of_exists_fintype ![w₀, w₁, w₂, w₃] ![v₀, v₁, v₂, v₃] ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> assumption
  · simpa [Fin.sum_univ_four, add_assoc] using hsum
  · intro i; fin_cases i <;> simp
  · simpa [Fin.sum_univ_four, add_assoc] using hx

private theorem unitSquare_convex : Convex ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
  (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)

private theorem vertP_mem_unitSquare {n : ℕ} (hn : 1 ≤ n) :
    vertP n ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  have hn1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h0 : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
  have hle : 1 / (2 * (n : ℝ)) ≤ 1 := div_le_one_of_le₀ hn1 (by positivity)
  exact ⟨⟨h0, hle⟩, ⟨h0, hle⟩⟩

private theorem vertR_mem_unitSquare {n : ℕ} (hn : 1 ≤ n) :
    vertR n ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  have hn1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h0 : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
  have hle : 1 / (2 * (n : ℝ)) ≤ 1 := div_le_one_of_le₀ hn1 (by positivity)
  exact ⟨⟨h0, hle⟩, ⟨zero_le_one, le_rfl⟩⟩

private theorem mem_cell4_triangles_of_bounds {n : ℕ} (hn : 1 ≤ n) {x : ℝ × ℝ}
    (hx1 : 0 ≤ x.1) (hx2 : x.1 ≤ 1 / (2 * (n : ℝ))) (hx3 : x.1 ≤ x.2) (hx4 : x.2 ≤ 1) :
    x ∈ convexHull ℝ {vertP n, vertO, vertR n} ∪ convexHull ℝ {vertO, vertC, vertR n} := by
  have hr_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hr2 : (2 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hden : 0 < 2 * (n : ℝ) - 1 := by linarith
  by_cases hdiag : x.2 ≤ 2 * (n : ℝ) * x.1
  · left
    refine mem_convexHull_three_of_weights
      (w₀ := 2 * (n : ℝ) * (2 * (n : ℝ) * x.1 - x.2) / (2 * (n : ℝ) - 1))
      (w₁ := 1 - 2 * (n : ℝ) * x.1)
      (w₂ := 2 * (n : ℝ) * (x.2 - x.1) / (2 * (n : ℝ) - 1))
      (div_nonneg (mul_nonneg hr_pos.le (sub_nonneg.mpr hdiag)) hden.le)
      (by
        have : 2 * (n : ℝ) * x.1 ≤ 1 := by
          calc 2 * (n : ℝ) * x.1 ≤ 2 * (n : ℝ) * (1 / (2 * (n : ℝ))) :=
                mul_le_mul_of_nonneg_left hx2 hr_pos.le
            _ = 1 := mul_one_div_cancel hr_pos.ne'
        linarith)
      (div_nonneg (mul_nonneg hr_pos.le (sub_nonneg.mpr hx3)) hden.le)
      (by field_simp [hden.ne']; ring) ?_
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      vertP, vertO, vertR]
    · field_simp [hden.ne', hr_pos.ne']; ring
    · field_simp [hden.ne', hr_pos.ne']; ring
  · right
    push Not at hdiag
    refine mem_convexHull_three_of_weights
      (w₀ := 1 - x.2) (w₁ := x.2 - 2 * (n : ℝ) * x.1) (w₂ := 2 * (n : ℝ) * x.1)
      (sub_nonneg.mpr hx4) (sub_nonneg.mpr hdiag.le) (mul_nonneg hr_pos.le hx1) (by ring) ?_
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      vertO, vertC, vertR]
    · field_simp [hr_pos.ne']; ring
    · ring

/-- Decomposition of the quadrilateral cell $\mathcal{C}_4$ into the two triangles
$\mathrm{conv}\{P, O, R\}$ and $\mathrm{conv}\{O, C, R\}$ for $n \ge 1$. -/
theorem cell4_eq_union_triangles {n : ℕ} (hn : 1 ≤ n) :
    cell4 n = convexHull ℝ {vertP n, vertO, vertR n} ∪
      convexHull ℝ {vertO, vertC, vertR n} := by
  apply Set.Subset.antisymm
  · have hr_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    have h0 : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
    have hn1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hle1 : 1 / (2 * (n : ℝ)) ≤ 1 := div_le_one_of_le₀ hn1 hr_pos.le
    have hset : cell4 n ⊆ {x : ℝ × ℝ | 0 ≤ x.1 ∧ x.1 ≤ 1 / (2 * (n : ℝ)) ∧
        x.1 ≤ x.2 ∧ x.2 ≤ 1} := by
      refine convexHull_min ?_ ?_
      · rintro x (rfl | rfl | rfl | rfl)
        · exact ⟨le_rfl, h0, le_rfl, zero_le_one⟩
        · exact ⟨le_rfl, h0, zero_le_one, le_rfl⟩
        · exact ⟨h0, le_rfl, hle1, le_rfl⟩
        · exact ⟨h0, le_rfl, le_rfl, hle1⟩
      · intro x hx y hy a b ha hb hab
        refine ⟨by dsimp; nlinarith [hx.1, hy.1], ?_,
          by dsimp; nlinarith [hx.2.2.1, hy.2.2.1],
          by dsimp; nlinarith [hx.2.2.2, hy.2.2.2]⟩
        dsimp
        calc
          a * x.1 + b * y.1
            ≤ a * (1 / (2 * (n : ℝ))) + b * (1 / (2 * (n : ℝ))) :=
              add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha)
                (mul_le_mul_of_nonneg_left hy.2.1 hb)
          _ = 1 / (2 * (n : ℝ)) := by rw [← add_mul, hab, one_mul]
    intro x hx
    rcases hset hx with ⟨hx1, hx2, hx3, hx4⟩
    exact mem_cell4_triangles_of_bounds hn hx1 hx2 hx3 hx4
  · refine Set.union_subset (convexHull_mono ?_) (convexHull_mono ?_)
    · rintro x (rfl | rfl | rfl) <;> simp
    · rintro x (rfl | rfl | rfl) <;> simp

/-- The four convex cells $\mathcal{C}_2, \mathcal{C}_1, \mathcal{C}_4, \mathcal{C}_3$ cover the
unit square $[0, 1]^2$ for $n \ge 1$. -/
theorem unitSquare_eq_union_cells {n : ℕ} (hn : 1 ≤ n) :
    Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 = cell2 n ∪ cell1 n ∪ cell4 n ∪ cell3 n := by
  apply Set.Subset.antisymm
  · intro x ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    have hr_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    have hr2 : (2 : ℝ) ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hden : 0 < 2 * (n : ℝ) - 1 := by linarith
    by_cases hdiag : x.2 ≤ x.1
    · by_cases hsep : x.1 + (2 * (n : ℝ) - 1) * x.2 ≤ 1
      · left; left; left
        refine mem_convexHull_three_of_weights
          (w₀ := 1 - x.1 - (2 * (n : ℝ) - 1) * x.2)
          (w₁ := x.1 - x.2) (w₂ := 2 * (n : ℝ) * x.2)
          (by linarith) (sub_nonneg.mpr hdiag) (mul_nonneg hr_pos.le hy0) (by ring) ?_
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          vertO, vertA, vertP]
        · field_simp [hr_pos.ne']; ring
        · field_simp [hr_pos.ne']; ring
      · push Not at hsep
        left; left; right
        refine mem_convexHull_three_of_weights
          (w₀ := x.1 - x.2)
          (w₁ := 2 * (n : ℝ) * (1 - x.1) / (2 * (n : ℝ) - 1))
          (w₂ := (x.1 + (2 * (n : ℝ) - 1) * x.2 - 1) / (2 * (n : ℝ) - 1))
          (sub_nonneg.mpr hdiag)
          (div_nonneg (mul_nonneg hr_pos.le (sub_nonneg.mpr hx1)) hden.le)
          (div_nonneg (by linarith) hden.le)
          (by field_simp [hden.ne']; ring) ?_
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          vertA, vertP, vertB]
        · field_simp [hden.ne', hr_pos.ne']; ring
        · field_simp [hden.ne', hr_pos.ne']; ring
    · push Not at hdiag
      by_cases hsep : x.1 ≤ 1 / (2 * (n : ℝ))
      · left; right
        rw [cell4_eq_union_triangles hn]
        exact mem_cell4_triangles_of_bounds hn hx0 hsep hdiag.le hy1
      · push Not at hsep
        right
        have hrx1 : 1 ≤ 2 * (n : ℝ) * x.1 := by
          have := mul_lt_mul_of_pos_left hsep hr_pos
          rw [mul_one_div_cancel hr_pos.ne'] at this
          exact this.le
        refine mem_convexHull_three_of_weights
          (w₀ := 2 * (n : ℝ) * (1 - x.2) / (2 * (n : ℝ) - 1))
          (w₁ := 2 * (n : ℝ) * (x.2 - x.1) / (2 * (n : ℝ) - 1))
          (w₂ := (2 * (n : ℝ) * x.1 - 1) / (2 * (n : ℝ) - 1))
          (div_nonneg (mul_nonneg hr_pos.le (sub_nonneg.mpr hy1)) hden.le)
          (div_nonneg (mul_nonneg hr_pos.le (sub_nonneg.mpr hdiag.le)) hden.le)
          (div_nonneg (sub_nonneg.mpr hrx1) hden.le)
          (by field_simp [hden.ne']; ring) ?_
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          vertP, vertR, vertB]
        · field_simp [hden.ne', hr_pos.ne']; ring
        · field_simp [hden.ne', hr_pos.ne']; ring
  · have hO : vertO ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
    have hA : vertA ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
    have hB : vertB ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
    have hC : vertC ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩
    have hP := vertP_mem_unitSquare hn
    have hR := vertR_mem_unitSquare hn
    have hc2 : cell2 n ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      convexHull_min (by rintro x (rfl | rfl | rfl) <;> assumption) unitSquare_convex
    have hc1 : cell1 n ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      convexHull_min (by rintro x (rfl | rfl | rfl) <;> assumption) unitSquare_convex
    have hc4 : cell4 n ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      convexHull_min (by rintro x (rfl | rfl | rfl | rfl) <;> assumption) unitSquare_convex
    have hc3 : cell3 n ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      convexHull_min (by rintro x (rfl | rfl | rfl) <;> assumption) unitSquare_convex
    exact Set.union_subset (Set.union_subset (Set.union_subset hc2 hc1) hc4) hc3

/-! ### Phase agreement on cells and at vertices -/

/-- On $\mathcal{C}_2$, $\Phi_n(\alpha, \beta) = \phi_2(\alpha, \beta)$ for $n \ge 1$. -/
theorem criticalPhase_eq_phi2_on_cell2 {n : ℕ} (hn : 1 ≤ n) {x : ℝ × ℝ} (hx : x ∈ cell2 n) :
    criticalPhase n x.1 x.2 = phi2 n x.1 x.2 := by
  have hr_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hreg : cell2 n ⊆ {y : ℝ × ℝ | y.2 ≤ y.1 ∧ y.1 + (2 * (n : ℝ) - 1) * y.2 ≤ 1} := by
    refine convexHull_min ?_ ?_
    · rintro y (rfl | rfl | rfl)
      · exact ⟨le_rfl, by norm_num [vertO]⟩
      · exact ⟨by norm_num [vertA], by norm_num [vertA]⟩
      · refine ⟨le_rfl, ?_⟩
        dsimp [vertP]
        field_simp [hr_pos.ne']
        linarith
    · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      refine ⟨by dsimp; nlinarith [hy₁.1, hy₂.1], ?_⟩
      dsimp
      calc
        a * y₁.1 + b * y₂.1 + (2 * (n : ℝ) - 1) * (a * y₁.2 + b * y₂.2)
          = a * (y₁.1 + (2 * (n : ℝ) - 1) * y₁.2) +
              b * (y₂.1 + (2 * (n : ℝ) - 1) * y₂.2) := by ring
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hy₁.2 ha)
              (mul_le_mul_of_nonneg_left hy₂.2 hb)
        _ = 1 := by linarith
  rcases hreg hx with ⟨hdiag, hsep⟩
  have hp12 : phi1 n x.1 x.2 ≤ phi2 n x.1 x.2 := by linarith [phi1_sub_phi2 n x.1 x.2]
  have hp31 : phi3 n x.1 x.2 ≤ phi1 n x.1 x.2 := by linarith [phi3_sub_phi1 n x.1 x.2]
  have hp42 : phi4 n x.1 x.2 ≤ phi2 n x.1 x.2 := by
    have h := phi4_sub_phi2 n x.1 x.2
    nlinarith
  apply le_antisymm
  · exact criticalPhase_le_iff.mpr ⟨hp12, le_rfl, hp31.trans hp12, hp42⟩
  · rw [criticalPhase_def]
    exact (le_max_right _ _).trans (le_max_left _ _)

/-- On $\mathcal{C}_1$, $\Phi_n(\alpha, \beta) = \phi_1(\alpha, \beta)$ for $n \ge 1$. -/
theorem criticalPhase_eq_phi1_on_cell1 {n : ℕ} (hn : 1 ≤ n) {x : ℝ × ℝ} (hx : x ∈ cell1 n) :
    criticalPhase n x.1 x.2 = phi1 n x.1 x.2 := by
  have hr_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hr1 : (1 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hreg : cell1 n ⊆ {y : ℝ × ℝ | y.2 ≤ y.1 ∧ 1 ≤ y.1 + (2 * (n : ℝ) - 1) * y.2} := by
    refine convexHull_min ?_ ?_
    · rintro y (rfl | rfl | rfl)
      · exact ⟨by norm_num [vertA], by norm_num [vertA]⟩
      · refine ⟨le_rfl, ?_⟩
        dsimp [vertP]
        field_simp [hr_pos.ne']
        linarith
      · exact ⟨le_rfl, by dsimp [vertB]; linarith⟩
    · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      refine ⟨by dsimp; nlinarith [hy₁.1, hy₂.1], ?_⟩
      dsimp
      calc
        1 = a * 1 + b * 1 := by linarith
        _ ≤ a * (y₁.1 + (2 * (n : ℝ) - 1) * y₁.2) +
              b * (y₂.1 + (2 * (n : ℝ) - 1) * y₂.2) :=
            add_le_add (mul_le_mul_of_nonneg_left hy₁.2 ha)
              (mul_le_mul_of_nonneg_left hy₂.2 hb)
        _ = a * y₁.1 + b * y₂.1 + (2 * (n : ℝ) - 1) * (a * y₁.2 + b * y₂.2) := by ring
  rcases hreg hx with ⟨hdiag, hsep⟩
  have hp21 : phi2 n x.1 x.2 ≤ phi1 n x.1 x.2 := by linarith [phi1_sub_phi2 n x.1 x.2]
  have hp31 : phi3 n x.1 x.2 ≤ phi1 n x.1 x.2 := by linarith [phi3_sub_phi1 n x.1 x.2]
  have hp42 : phi4 n x.1 x.2 ≤ phi2 n x.1 x.2 := by
    have h := phi4_sub_phi2 n x.1 x.2
    nlinarith
  apply le_antisymm
  · exact criticalPhase_le_iff.mpr ⟨le_rfl, hp21, hp31, hp42.trans hp21⟩
  · rw [criticalPhase_def]
    exact (le_max_left _ _).trans (le_max_left _ _)

/-- On $\mathcal{C}_4$, $\Phi_n(\alpha, \beta) = \phi_4(\alpha, \beta)$ for $n \ge 1$. -/
theorem criticalPhase_eq_phi4_on_cell4 {n : ℕ} (hn : 1 ≤ n) {x : ℝ × ℝ} (hx : x ∈ cell4 n) :
    criticalPhase n x.1 x.2 = phi4 n x.1 x.2 := by
  have hr_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hreg : cell4 n ⊆ {y : ℝ × ℝ | y.1 ≤ y.2 ∧ 2 * (n : ℝ) * y.1 ≤ 1} := by
    refine convexHull_min ?_ ?_
    · rintro y (rfl | rfl | rfl | rfl)
      · exact ⟨le_rfl, by norm_num [vertO]⟩
      · exact ⟨zero_le_one, by norm_num [vertC]⟩
      · exact ⟨div_le_one_of_le₀ hn1 hr_pos.le,
          by dsimp [vertR]; rw [mul_one_div_cancel hr_pos.ne']⟩
      · exact ⟨le_rfl, by dsimp [vertP]; rw [mul_one_div_cancel hr_pos.ne']⟩
    · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      refine ⟨by dsimp; nlinarith [hy₁.1, hy₂.1], ?_⟩
      dsimp
      calc
        2 * (n : ℝ) * (a * y₁.1 + b * y₂.1)
          = a * (2 * (n : ℝ) * y₁.1) + b * (2 * (n : ℝ) * y₂.1) := by ring
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hy₁.2 ha)
              (mul_le_mul_of_nonneg_left hy₂.2 hb)
        _ = 1 := by linarith
  rcases hreg hx with ⟨hdiag, hsep⟩
  have hp13 : phi1 n x.1 x.2 ≤ phi3 n x.1 x.2 := by linarith [phi3_sub_phi1 n x.1 x.2]
  have hp24 : phi2 n x.1 x.2 ≤ phi4 n x.1 x.2 := by
    have h := phi4_sub_phi2 n x.1 x.2
    nlinarith
  have hp34 : phi3 n x.1 x.2 ≤ phi4 n x.1 x.2 := by linarith [phi4_sub_phi3 n x.1 x.2]
  apply le_antisymm
  · exact criticalPhase_le_iff.mpr ⟨hp13.trans hp34, hp24, hp34, le_rfl⟩
  · rw [criticalPhase_def]
    exact (le_max_right _ _).trans (le_max_right _ _)

/-- On $\mathcal{C}_3$, $\Phi_n(\alpha, \beta) = \phi_3(\alpha, \beta)$ for $n \ge 1$. -/
theorem criticalPhase_eq_phi3_on_cell3 {n : ℕ} (hn : 1 ≤ n) {x : ℝ × ℝ} (hx : x ∈ cell3 n) :
    criticalPhase n x.1 x.2 = phi3 n x.1 x.2 := by
  have hr_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hreg : cell3 n ⊆ {y : ℝ × ℝ | y.1 ≤ y.2 ∧ 1 ≤ 2 * (n : ℝ) * y.1} := by
    refine convexHull_min ?_ ?_
    · rintro y (rfl | rfl | rfl)
      · exact ⟨le_rfl, by dsimp [vertP]; rw [mul_one_div_cancel hr_pos.ne']⟩
      · exact ⟨div_le_one_of_le₀ hn1 hr_pos.le,
          by dsimp [vertR]; rw [mul_one_div_cancel hr_pos.ne']⟩
      · exact ⟨le_rfl, by dsimp [vertB]; linarith⟩
    · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      refine ⟨by dsimp; nlinarith [hy₁.1, hy₂.1], ?_⟩
      dsimp
      calc
        1 = a * 1 + b * 1 := by linarith
        _ ≤ a * (2 * (n : ℝ) * y₁.1) + b * (2 * (n : ℝ) * y₂.1) :=
            add_le_add (mul_le_mul_of_nonneg_left hy₁.2 ha)
              (mul_le_mul_of_nonneg_left hy₂.2 hb)
        _ = 2 * (n : ℝ) * (a * y₁.1 + b * y₂.1) := by ring
  rcases hreg hx with ⟨hdiag, hsep⟩
  have hp13 : phi1 n x.1 x.2 ≤ phi3 n x.1 x.2 := by linarith [phi3_sub_phi1 n x.1 x.2]
  have hp24 : phi2 n x.1 x.2 ≤ phi4 n x.1 x.2 := by
    have h := phi4_sub_phi2 n x.1 x.2
    nlinarith
  have hp43 : phi4 n x.1 x.2 ≤ phi3 n x.1 x.2 := by linarith [phi4_sub_phi3 n x.1 x.2]
  apply le_antisymm
  · exact criticalPhase_le_iff.mpr ⟨hp13, hp24.trans hp43, le_rfl, hp43⟩
  · rw [criticalPhase_def]
    exact (le_max_left _ _).trans (le_max_right _ _)

/-- Agreement of $\Phi_n$ with $\phi_2$ at the three vertices $O, A, P$ of $\mathcal{C}_2$
for $n \ge 1$. -/
theorem criticalPhase_eq_phi2_vertices {n : ℕ} (hn : 1 ≤ n) :
    criticalPhase n vertO.1 vertO.2 = phi2 n vertO.1 vertO.2 ∧
      criticalPhase n vertA.1 vertA.2 = phi2 n vertA.1 vertA.2 ∧
      criticalPhase n (vertP n).1 (vertP n).2 = phi2 n (vertP n).1 (vertP n).2 :=
  ⟨criticalPhase_eq_phi2_on_cell2 hn (subset_convexHull ℝ _ (by simp)),
   criticalPhase_eq_phi2_on_cell2 hn (subset_convexHull ℝ _ (by simp)),
   criticalPhase_eq_phi2_on_cell2 hn (subset_convexHull ℝ _ (by simp))⟩

/-- Agreement of $\Phi_n$ with $\phi_1$ at the three vertices $A, P, B$ of $\mathcal{C}_1$
for $n \ge 1$. -/
theorem criticalPhase_eq_phi1_vertices {n : ℕ} (hn : 1 ≤ n) :
    criticalPhase n vertA.1 vertA.2 = phi1 n vertA.1 vertA.2 ∧
      criticalPhase n (vertP n).1 (vertP n).2 = phi1 n (vertP n).1 (vertP n).2 ∧
      criticalPhase n vertB.1 vertB.2 = phi1 n vertB.1 vertB.2 :=
  ⟨criticalPhase_eq_phi1_on_cell1 hn (subset_convexHull ℝ _ (by simp)),
   criticalPhase_eq_phi1_on_cell1 hn (subset_convexHull ℝ _ (by simp)),
   criticalPhase_eq_phi1_on_cell1 hn (subset_convexHull ℝ _ (by simp))⟩

/-- Agreement of $\Phi_n$ with $\phi_4$ at the four vertices $O, C, R, P$ of $\mathcal{C}_4$
for $n \ge 1$. -/
theorem criticalPhase_eq_phi4_vertices {n : ℕ} (hn : 1 ≤ n) :
    criticalPhase n vertO.1 vertO.2 = phi4 n vertO.1 vertO.2 ∧
      criticalPhase n vertC.1 vertC.2 = phi4 n vertC.1 vertC.2 ∧
      criticalPhase n (vertR n).1 (vertR n).2 = phi4 n (vertR n).1 (vertR n).2 ∧
      criticalPhase n (vertP n).1 (vertP n).2 = phi4 n (vertP n).1 (vertP n).2 :=
  ⟨criticalPhase_eq_phi4_on_cell4 hn (subset_convexHull ℝ _ (by simp)),
   criticalPhase_eq_phi4_on_cell4 hn (subset_convexHull ℝ _ (by simp)),
   criticalPhase_eq_phi4_on_cell4 hn (subset_convexHull ℝ _ (by simp)),
   criticalPhase_eq_phi4_on_cell4 hn (subset_convexHull ℝ _ (by simp))⟩

/-- Agreement of $\Phi_n$ with $\phi_3$ at the three vertices $P, R, B$ of $\mathcal{C}_3$
for $n \ge 1$. -/
theorem criticalPhase_eq_phi3_vertices {n : ℕ} (hn : 1 ≤ n) :
    criticalPhase n (vertP n).1 (vertP n).2 = phi3 n (vertP n).1 (vertP n).2 ∧
      criticalPhase n (vertR n).1 (vertR n).2 = phi3 n (vertR n).1 (vertR n).2 ∧
      criticalPhase n vertB.1 vertB.2 = phi3 n vertB.1 vertB.2 :=
  ⟨criticalPhase_eq_phi3_on_cell3 hn (subset_convexHull ℝ _ (by simp)),
   criticalPhase_eq_phi3_on_cell3 hn (subset_convexHull ℝ _ (by simp)),
   criticalPhase_eq_phi3_on_cell3 hn (subset_convexHull ℝ _ (by simp))⟩

/-- Explicit values of $\Phi_n$ at the six vertices $O, A, C, B, P, R$ for $n \ge 1$. -/
theorem criticalPhase_six_vertices {n : ℕ} (hn : 1 ≤ n) :
    criticalPhase n vertO.1 vertO.2 = 1 ∧
      criticalPhase n vertA.1 vertA.2 = 0 ∧
      criticalPhase n vertC.1 vertC.2 = 2 * (n : ℝ) + 1 ∧
      criticalPhase n vertB.1 vertB.2 = 2 * (n : ℝ) - 1 ∧
      criticalPhase n (vertP n).1 (vertP n).2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) ∧
      criticalPhase n (vertR n).1 (vertR n).2 = 2 * (n : ℝ) - 1 / (2 * (n : ℝ)) := by
  have hr_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(criticalPhase_eq_phi2_vertices hn).1]; norm_num [vertO]
  · rw [(criticalPhase_eq_phi2_vertices hn).2.1]; norm_num [vertA]
  · rw [(criticalPhase_eq_phi4_vertices hn).2.1]; simp only [phi4_apply, vertC]; ring
  · rw [(criticalPhase_eq_phi1_vertices hn).2.2]; simp only [phi1_apply, vertB]; ring
  · rw [(criticalPhase_eq_phi2_vertices hn).2.2]; simp only [phi2_apply, vertP]
    field_simp [hr_pos.ne']
  · rw [(criticalPhase_eq_phi3_vertices hn).2.1]; simp only [phi3_apply, vertR]; ring

/-! ### Punctured-triangle segment interpolation and truncated quadrilaterals -/

/-- Every point $x \in \mathrm{conv}\{P, V_1, V_2\}$ with $x \neq P$ lies either on the base
segment $[V_1, V_2]$ or on a parallel cross-segment $[V_{1, t}, V_{2, t}]$ with
$V_{i, t} = (1 - t) P + t V_i$ for some $t \in (0, 1)$. -/
theorem exists_segment_interp_of_mem_convexHull_three_ne {P V₁ V₂ x : ℝ × ℝ}
    (hx : x ∈ convexHull ℝ {P, V₁, V₂}) (hne : x ≠ P) :
    (∃ s ∈ Set.Icc (0 : ℝ) 1, x = (1 - s) • V₁ + s • V₂) ∨
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ s ∈ Set.Icc (0 : ℝ) 1,
        x = (1 - s) • ((1 - t) • P + t • V₁) + s • ((1 - t) • P + t • V₂) := by
  rw [convexHull_insert (Set.insert_nonempty _ _), convexHull_pair,
    mem_convexJoin] at hx
  rcases hx with ⟨p, hp, y, hy, a, t, ha, ht, hat, rfl⟩
  rw [Set.mem_singleton_iff] at hp; subst hp
  rcases hy with ⟨u, v, hu, hv, huv, rfl⟩
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · exfalso
      have ha1 : a = 1 := by linarith
      subst ha1
      exact hne (by simp)
    · exact hpos
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · left
    have ht1 : t = 1 := by linarith
    subst ht1
    refine ⟨v, ⟨hv, by linarith⟩, ?_⟩
    have hu_eq : u = 1 - v := by linarith
    subst hu_eq
    simp
  · right
    have ht_lt : t < 1 := by linarith
    have ha_eq : a = 1 - t := by linarith
    subst ha_eq
    have hu_eq : u = 1 - v := by linarith
    subst hu_eq
    refine ⟨t, ⟨ht_pos, ht_lt⟩, v, ⟨hv, by linarith⟩, ?_⟩
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      ring

/-- Truncated-quadrilateral decomposition: for every $x \in \mathrm{conv}\{P, V_1, V_2\}$ with
$x \neq P$, there exist $t \in (0, 1)$ and nonnegative weights $w_0, w_1, w_2, w_3$ summing to $1$
expressing $x$ as a convex combination of $V_1, V_2, (1 - t) P + t V_1, (1 - t) P + t V_2$, so
$x \in \mathrm{conv}\{V_1, V_2, (1 - t) P + t V_1, (1 - t) P + t V_2\}$. -/
theorem mem_convexHull_quadrilateral_of_ne {P V₁ V₂ x : ℝ × ℝ}
    (hx : x ∈ convexHull ℝ {P, V₁, V₂}) (hne : x ≠ P) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      (∃ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₀ + w₁ + w₂ + w₃ = 1 ∧
        x = w₀ • V₁ + w₁ • V₂ + w₂ • ((1 - t) • P + t • V₁) +
          w₃ • ((1 - t) • P + t • V₂)) ∧
      x ∈ convexHull ℝ {V₁, V₂, (1 - t) • P + t • V₁, (1 - t) • P + t • V₂} := by
  rcases exists_segment_interp_of_mem_convexHull_three_ne hx hne with
    ⟨s, ⟨hs0, hs1⟩, hxs⟩ | ⟨t, ht, s, ⟨hs0, hs1⟩, hxs⟩
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      ⟨1 - s, s, 0, 0, sub_nonneg.mpr hs1, hs0, le_rfl, le_rfl, by ring, by simp [hxs]⟩, ?_⟩
    exact mem_convexHull_four_of_weights (sub_nonneg.mpr hs1) hs0 le_rfl le_rfl (by ring)
      (by simp [hxs])
  · refine ⟨t, ht,
      ⟨0, 0, 1 - s, s, le_rfl, le_rfl, sub_nonneg.mpr hs1, hs0, by ring, by simp [hxs]⟩, ?_⟩
    exact mem_convexHull_four_of_weights le_rfl le_rfl (sub_nonneg.mpr hs1) hs0 (by ring)
      (by simp [hxs])

/-- Every truncated quadrilateral $\mathrm{conv}\{V_1, V_2, (1 - t) P + t V_1, (1 - t) P + t V_2\}$
with $t \in [0, 1]$ is contained in $\mathrm{conv}\{P, V_1, V_2\}$. -/
theorem convexHull_quadrilateral_subset {P V₁ V₂ : ℝ × ℝ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    convexHull ℝ {V₁, V₂, (1 - t) • P + t • V₁, (1 - t) • P + t • V₂} ⊆
      convexHull ℝ {P, V₁, V₂} := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro y (rfl | rfl | rfl | rfl)
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact mem_convexHull_three_of_weights (sub_nonneg.mpr ht.2) ht.1 le_rfl (by ring) (by simp)
  · exact mem_convexHull_three_of_weights (sub_nonneg.mpr ht.2) le_rfl ht.1 (by ring) (by simp)

end Papers.arxiv_2608_14059
