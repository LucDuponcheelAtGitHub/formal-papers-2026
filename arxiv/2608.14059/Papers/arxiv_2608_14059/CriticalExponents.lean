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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2608_14059.PhaseGeometry

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_14059.DiagonalEstimate
import Papers.arxiv_2608_14059.Interpolation
import Papers.arxiv_2608_14059.LevelSetEstimates
import Papers.arxiv_2608_14059.LowerBounds
import Papers.arxiv_2608_14059.Marcinkiewicz

/-!
# Sharp Mixed-Norm Critical Exponents and Off-Diagonal Attainment

This module completes the determination of the mixed-norm critical exponent diagram for
$\mathcal{M}^{\mathrm{rd}}$ on $\mathbb{H}_n(\mathbb{F}_q)$ ($n \ge 2$) under standard Lean axioms.
Combining the four-cell convex decomposition of $[0, 1]^2$, convexity of
$\widetilde{A}_n^{\mathrm{rd}}$, the six canonical vertex evaluations, discrete Marcinkiewicz
interpolation from the $(2n, 2n)$ selector level-set bound, and Riesz-Thorin interpolation on
truncated quadrilaterals, we prove the piecewise-linear critical exponent formula on $[1, \infty]^2$
and pure-power strong bounds away from the critical diagonal $(2n, 2n)$.

## Main declarations

- `tildeCriticalExponent_le_criticalPhase`, `tildeCriticalExponent_eq_criticalPhase`:
  $\widetilde{A}_n^{\mathrm{rd}}(\alpha, \beta) = \Phi_n(\alpha, \beta)$ on $[0, 1]^2$ ($n \ge 2$).
- `criticalExponent_eq_criticalPhase`, `criticalExponent_eq_max`, `criticalExponent_ofReal_eq_max`:
  closed-form maximum formulas for $A_n^{\mathrm{rd}}(u, v)$ across $1 \le u, v \le \infty$.
- `selectorOp_segment_vertP_vertO`, `selectorOp_segment_vertP_vertA`,
  `selectorOp_segment_vertP_vertB`, `selectorOp_segment_vertP_vertR`: pure-power selector bounds
  along the four open segments emanating from $P = (\frac{1}{2n}, \frac{1}{2n})$.
- `selectorOp_strong_of_ne_vertP`, `refinedMaximalOp_strong_of_ne_vertP`,
  `refinedMaximalOp_strong_of_ne_diag`: pure-power selector and maximal operator bounds for all
  $(\alpha, \beta) \in [0, 1]^2 \setminus \{P\}$, equivalently $(u, v) \neq (2n, 2n)$.
- `notMem_admissibleExponents_of_lt_criticalExponent`, `refinedMaximalOp_exponent_sharp`,
  `criticalExponent_mem_admissibleExponents_of_ne`, `isLeast_admissibleExponents_of_ne`,
  `diagonal_admissibleExponents_gt`, `isGLB_diagonal_admissibleExponents`: sharpness, attainment
  away from $(2n, 2n)$, and critical diagonal admissible-power characterization.
- `odd_card_zmod_three`, `heisenbergN_two_zmod_three_noncomm`,
  `card_refinedDirection_two_zmod_three`, `criticalExponent_two_benchmarks`,
  `heisenbergN_two_zmod_three_joint_witness`: intended-domain non-vacuity and concrete benchmarks.

## Source correspondence

- Section 1.4 (`thm:main`, `eq:main-phase`, `eq:main-uv`, `eq:main-quantitative`,
  `eq:main-quantitative-diagonal`): `tildeCriticalExponent_eq_criticalPhase`,
  `criticalExponent_eq_criticalPhase`, `criticalExponent_eq_max`, `criticalExponent_ofReal_eq_max`,
  `refinedMaximalOp_strong_of_ne_vertP`, `refinedMaximalOp_strong_of_ne_diag`,
  `notMem_admissibleExponents_of_lt_criticalExponent`, `refinedMaximalOp_exponent_sharp`,
  `criticalExponent_mem_admissibleExponents_of_ne`, `isLeast_admissibleExponents_of_ne`.
- Section 9 (`lem:four-cells`, `eq:Phi-on-cells`, proof of `thm:main`,
  `eq:selector-critical-level-set`): `tildeCriticalExponent_le_criticalPhase`,
  `selectorOp_segment_vertP_vertO`–`selectorOp_segment_vertP_vertR`,
  `selectorOp_strong_of_ne_vertP`.
- Section 9 (`rem:exact-endpoint`): `diagonal_admissibleExponents_gt`,
  `diagonal_notMem_admissibleExponents_lt`, `isGLB_diagonal_admissibleExponents`.
-/

public section

namespace Papers.arxiv_2608_14059

open scoped ENNReal

/-! ### Internal unit-square, reciprocal, and six-vertex helpers -/

private theorem unitSquare_convex : Convex ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
  (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)

private theorem vertO_mem_unitSquare : vertO ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rw [vertO_def]; exact ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
private theorem vertA_mem_unitSquare : vertA ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rw [vertA_def]; exact ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
private theorem vertB_mem_unitSquare : vertB ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rw [vertB_def]; exact ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
private theorem vertC_mem_unitSquare : vertC ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rw [vertC_def]; exact ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩

private theorem one_div_two_mul_mem_Icc {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩

private theorem vertP_mem_unitSquare {n : ℕ} (hn : 1 ≤ n) :
    vertP n ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rw [vertP_def]; exact ⟨one_div_two_mul_mem_Icc hn, one_div_two_mul_mem_Icc hn⟩

private theorem vertR_mem_unitSquare {n : ℕ} (hn : 1 ≤ n) :
    vertR n ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rw [vertR_def]; exact ⟨one_div_two_mul_mem_Icc hn, ⟨zero_le_one, le_rfl⟩⟩

private theorem two_mul_nat_ge_one {n : ℕ} (hn : 1 ≤ n) : (1 : ℝ≥0∞) ≤ (2 * n : ℝ≥0∞) := by
  exact_mod_cast (by lia : 1 ≤ 2 * n)

private theorem two_mul_nat_ne_top (n : ℕ) : (2 * n : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top n)

private theorem inv_two_mul_toReal (n : ℕ) :
    (((2 * n : ℝ≥0∞))⁻¹).toReal = 1 / (2 * (n : ℝ)) := by simp [one_div]

private theorem two_mul_inv_eq_ofReal {n : ℕ} (hn : 1 ≤ n) :
    (2 * n : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (2 * (n : ℝ))) := by
  rw [← ofReal_inv_toReal_inv (two_mul_nat_ge_one hn), inv_two_mul_toReal, inv_inv]

private theorem tildeCriticalExponent_eq_criticalPhase_six_vertices {n : ℕ} (hn : 2 ≤ n) :
    tildeCriticalExponent n vertO.1 vertO.2 = criticalPhase n vertO.1 vertO.2 ∧
      tildeCriticalExponent n vertA.1 vertA.2 = criticalPhase n vertA.1 vertA.2 ∧
      tildeCriticalExponent n vertC.1 vertC.2 = criticalPhase n vertC.1 vertC.2 ∧
      tildeCriticalExponent n vertB.1 vertB.2 = criticalPhase n vertB.1 vertB.2 ∧
      tildeCriticalExponent n (vertP n).1 (vertP n).2 = criticalPhase n (vertP n).1 (vertP n).2 ∧
      tildeCriticalExponent n (vertR n).1 (vertR n).2 =
        criticalPhase n (vertR n).1 (vertR n).2 := by
  refine ⟨tildeCriticalExponent_five_vertices hn (by simp),
    tildeCriticalExponent_five_vertices hn (by simp),
    tildeCriticalExponent_five_vertices hn (by simp),
    tildeCriticalExponent_five_vertices hn (by simp), ?_,
    tildeCriticalExponent_five_vertices hn (by simp)⟩
  rw [(criticalPhase_six_vertices (by lia : 1 ≤ n)).2.2.2.2.1, vertP_def]
  exact tildeCriticalExponent_vertP hn

/-! ### Piecewise-linear critical exponent formulas across $[0, 1]^2$ and $[1, \infty]^2$ -/

/-- Upper bound $\widetilde{A}_n^{\mathrm{rd}}(\alpha, \beta) \le \Phi_n(\alpha, \beta)$ across the
reciprocal square $[0, 1]^2$ for $n \ge 2$, proved by convex-combination interpolation on the four
cells $\mathcal{C}_2, \mathcal{C}_1, \mathcal{C}_4, \mathcal{C}_3$. -/
theorem tildeCriticalExponent_le_criticalPhase {n : ℕ} (hn : 2 ≤ n)
    {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    tildeCriticalExponent n α β ≤ criticalPhase n α β := by
  have hn1 : 1 ≤ n := by lia
  have hP := vertP_mem_unitSquare hn1
  have hR := vertR_mem_unitSquare hn1
  rcases tildeCriticalExponent_eq_criticalPhase_six_vertices hn with
    ⟨htO, htA, htC, htB, htP, htR⟩
  have hx : (α, β) ∈ cell2 n ∪ cell1 n ∪ cell4 n ∪ cell3 n := by
    rw [← unitSquare_eq_union_cells hn1]
    exact ⟨hα, hβ⟩
  rcases hx with ((hx2 | hx1) | hx4) | hx3
  · rw [criticalPhase_eq_phi2_on_cell2 hn1 hx2]; rw [cell2_def] at hx2
    rcases criticalPhase_eq_phi2_vertices hn1 with ⟨hpO, hpA, hpP⟩
    refine tildeCriticalExponent_le_affine_on_convexHull (S := {vertO, vertA, vertP n})
      (by rintro y (rfl | rfl | rfl); exacts [vertO_mem_unitSquare, vertA_mem_unitSquare, hP])
      (ψ := fun y ↦ phi2 n y.1 y.2) (c₀ := 1) (c₁ := -1) (c₂ := 0)
      (fun y ↦ by simp only [phi2_apply]; ring) ?_ (x := (α, β)) hx2
    rintro y (rfl | rfl | rfl)
    exacts [(htO.trans hpO).le, (htA.trans hpA).le, (htP.trans hpP).le]
  · rw [criticalPhase_eq_phi1_on_cell1 hn1 hx1]; rw [cell1_def] at hx1
    rcases criticalPhase_eq_phi1_vertices hn1 with ⟨hpA, hpP, hpB⟩
    refine tildeCriticalExponent_le_affine_on_convexHull (S := {vertA, vertP n, vertB})
      (by rintro y (rfl | rfl | rfl); exacts [vertA_mem_unitSquare, hP, vertB_mem_unitSquare])
      (ψ := fun y ↦ phi1 n y.1 y.2) (c₀ := 0) (c₁ := 0) (c₂ := 2 * (n : ℝ) - 1)
      (fun y ↦ by simp only [phi1_apply]; ring) ?_ (x := (α, β)) hx1
    rintro y (rfl | rfl | rfl)
    exacts [(htA.trans hpA).le, (htP.trans hpP).le, (htB.trans hpB).le]
  · rw [criticalPhase_eq_phi4_on_cell4 hn1 hx4]; rw [cell4_def] at hx4
    rcases criticalPhase_eq_phi4_vertices hn1 with ⟨hpO, hpC, hpR, hpP⟩
    refine tildeCriticalExponent_le_affine_on_convexHull (S := {vertO, vertC, vertR n, vertP n})
      (by rintro y (rfl | rfl | rfl | rfl); exacts [vertO_mem_unitSquare, vertC_mem_unitSquare, hR,
        hP])
      (ψ := fun y ↦ phi4 n y.1 y.2) (c₀ := 1) (c₁ := -(2 * (n : ℝ) + 1)) (c₂ := 2 * (n : ℝ))
      (fun y ↦ by simp only [phi4_apply]; ring) ?_ (x := (α, β)) hx4
    rintro y (rfl | rfl | rfl | rfl)
    exacts [(htO.trans hpO).le, (htC.trans hpC).le, (htR.trans hpR).le, (htP.trans hpP).le]
  · rw [criticalPhase_eq_phi3_on_cell3 hn1 hx3]; rw [cell3_def] at hx3
    rcases criticalPhase_eq_phi3_vertices hn1 with ⟨hpP, hpR, hpB⟩
    refine tildeCriticalExponent_le_affine_on_convexHull (S := {vertP n, vertR n, vertB})
      (by rintro y (rfl | rfl | rfl); exacts [hP, hR, vertB_mem_unitSquare])
      (ψ := fun y ↦ phi3 n y.1 y.2) (c₀ := 0) (c₁ := -1) (c₂ := 2 * (n : ℝ))
      (fun y ↦ by simp only [phi3_apply]; ring) ?_ (x := (α, β)) hx3
    rintro y (rfl | rfl | rfl)
    exacts [(htP.trans hpP).le, (htR.trans hpR).le, (htB.trans hpB).le]

/-- Exact phase identity $\widetilde{A}_n^{\mathrm{rd}}(\alpha, \beta) = \Phi_n(\alpha, \beta)$ for
every $(\alpha, \beta) \in [0, 1]^2$ and $n \ge 2$. -/
theorem tildeCriticalExponent_eq_criticalPhase {n : ℕ} (hn : 2 ≤ n)
    {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    tildeCriticalExponent n α β = criticalPhase n α β :=
  le_antisymm (tildeCriticalExponent_le_criticalPhase hn hα hβ)
    (tildeCriticalExponent_ge_criticalPhase (by lia : 1 ≤ n) hα hβ)

/-- Exact identification $A_n^{\mathrm{rd}}(u, v) = \Phi_n(1/u, 1/v)$ for all $n \ge 2$ and
$1 \le u, v \le \infty$. -/
theorem criticalExponent_eq_criticalPhase {n : ℕ} (hn : 2 ≤ n) {u v : ℝ≥0∞}
    (hu : 1 ≤ u) (hv : 1 ≤ v) :
    criticalExponent n u v = criticalPhase n (u⁻¹).toReal (v⁻¹).toReal := by
  rw [criticalExponent_eq_tildeCriticalExponent hu hv,
    tildeCriticalExponent_eq_criticalPhase hn (inv_toReal_mem_Icc hu) (inv_toReal_mem_Icc hv)]

/-- Explicit four-functional maximum formula for $A_n^{\mathrm{rd}}(u, v)$ across all
$1 \le u, v \le \infty$ and $n \ge 2$. -/
theorem criticalExponent_eq_max {n : ℕ} (hn : 2 ≤ n) {u v : ℝ≥0∞}
    (hu : 1 ≤ u) (hv : 1 ≤ v) :
    criticalExponent n u v =
      max (max ((2 * (n : ℝ) - 1) * (v⁻¹).toReal) (1 - (u⁻¹).toReal))
        (max (2 * (n : ℝ) * (v⁻¹).toReal - (u⁻¹).toReal)
          (1 + 2 * (n : ℝ) * (v⁻¹).toReal - (2 * (n : ℝ) + 1) * (u⁻¹).toReal)) := by
  rw [criticalExponent_eq_criticalPhase hn hu hv, criticalPhase_def,
    phi1_apply, phi2_apply, phi3_apply, phi4_apply]

/-- Closed-form maximum formula for $A_n^{\mathrm{rd}}(u, v)$ in finite real exponent coordinates
$1 \le u, v < \infty$ for $n \ge 2$. -/
theorem criticalExponent_ofReal_eq_max {n : ℕ} (hn : 2 ≤ n) {u v : ℝ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) :
    criticalExponent n (ENNReal.ofReal u) (ENNReal.ofReal v) =
      max (max ((2 * (n : ℝ) - 1) / v) (1 - 1 / u))
        (max (2 * (n : ℝ) / v - 1 / u)
          (1 + 2 * (n : ℝ) / v - (2 * (n : ℝ) + 1) / u)) := by
  have hu' : 1 ≤ ENNReal.ofReal u := ENNReal.one_le_ofReal.mpr hu
  have hv' : 1 ≤ ENNReal.ofReal v := ENNReal.one_le_ofReal.mpr hv
  have hinv_u : ((ENNReal.ofReal u)⁻¹).toReal = 1 / u := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (zero_le_one.trans hu), one_div]
  have hinv_v : ((ENNReal.ofReal v)⁻¹).toReal = 1 / v := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (zero_le_one.trans hv), one_div]
  rw [criticalExponent_eq_max hn hu' hv', hinv_u, hinv_v]
  simp only [mul_one_div]

/-! ### Marcinkiewicz and critical-input segment bounds from $P$ -/

private abbrev selectorPureBound.{u} (n : ℕ) (x : ℝ × ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ {𝔽 : Type u} [Field 𝔽] [Fintype 𝔽] (𝒮 : Selector n 𝔽) (f : HeisenbergN n 𝔽 → ℂ),
      ‖WithLp.toLp (ENNReal.ofReal x.2)⁻¹ (selectorOp 𝒮 f)‖ ≤
        C * (Fintype.card 𝔽 : ℝ) ^ criticalPhase n x.1 x.2 *
          ‖WithLp.toLp (ENNReal.ofReal x.1)⁻¹ f‖

private theorem selectorOp_marcinkiewicz_segment.{u} {n : ℕ} (hn : 2 ≤ n) {V : ℝ × ℝ}
    (hV_sq : V ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (hV_diag : V.2 ≤ V.1)
    (hV_ne : V.2 ≠ 1 / (2 * (n : ℝ))) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hSelV : selectorPureBound.{u} n V)
    (hAff : criticalPhase n ((1 - t) • vertP n + t • V).1 ((1 - t) • vertP n + t • V).2 =
      (1 - t) * ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) + t * criticalPhase n V.1 V.2) :
    selectorPureBound.{u} n ((1 - t) • vertP n + t • V) := by
  have hn1 : 1 ≤ n := by lia
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  have ht0 : 0 ≤ t := ht.1.le
  set x : ℝ × ℝ := (1 - t) • vertP n + t • V
  have hp₀ : 1 ≤ (2 * n : ℝ≥0∞) := two_mul_nat_ge_one hn1
  have hp₁ : 1 ≤ (ENNReal.ofReal V.1)⁻¹ := one_le_ofReal_inv hV_sq.1
  have hq₁ : 1 ≤ (ENNReal.ofReal V.2)⁻¹ := one_le_ofReal_inv hV_sq.2
  have hqq : (2 * n : ℝ≥0∞) ≠ (ENNReal.ofReal V.2)⁻¹ := fun hEq ↦ hV_ne <| by
    rw [← toReal_inv_ofReal_inv hV_sq.2, ← hEq, inv_two_mul_toReal]
  have hP0 : 0 ≤ 1 / (2 * (n : ℝ)) := (one_div_two_mul_mem_Icc hn1).1
  have hinv_lin : ∀ {a : ℝ}, 0 ≤ a →
      ((ENNReal.ofReal ((1 - t) * (1 / (2 * (n : ℝ))) + t * a))⁻¹)⁻¹ =
        ENNReal.ofReal (1 - t) * (2 * n : ℝ≥0∞)⁻¹ + ENNReal.ofReal t * ((ENNReal.ofReal a)⁻¹)⁻¹ :=
    fun ha ↦ by
      simp only [inv_inv, two_mul_inv_eq_ofReal hn1]
      rw [ENNReal.ofReal_add (mul_nonneg h1t hP0) (mul_nonneg ht0 ha),
        ENNReal.ofReal_mul h1t, ENNReal.ofReal_mul ht0]
  have hp_inv : ((ENNReal.ofReal x.1)⁻¹)⁻¹ = ENNReal.ofReal (1 - t) * (2 * n : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal t * ((ENNReal.ofReal V.1)⁻¹)⁻¹ := by
    simpa only [x, vertP_def, Prod.fst_add, Prod.smul_fst, smul_eq_mul] using hinv_lin hV_sq.1.1
  have hq_inv : ((ENNReal.ofReal x.2)⁻¹)⁻¹ = ENNReal.ofReal (1 - t) * (2 * n : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal t * ((ENNReal.ofReal V.2)⁻¹)⁻¹ := by
    simpa only [x, vertP_def, Prod.snd_add, Prod.smul_snd, smul_eq_mul] using hinv_lin hV_sq.2.1
  have hpq : (ENNReal.ofReal x.1)⁻¹ ≤ (ENNReal.ofReal x.2)⁻¹ := by
    refine ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal ?_)
    simp only [x, vertP_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [hV_diag]
  obtain ⟨C_m, hC_m, hMarc⟩ := piLp_real_marcinkiewicz_le.{u, u} hp₀ hp₁ hp₀
    (two_mul_nat_ne_top n) hq₁ hqq ht hp_inv hq_inv hpq
  obtain ⟨M_n, hM_n, hWeak⟩ := selectorOp_level_set_estimate.{u} hn
  obtain ⟨C₁, hC₁, hStrong⟩ := hSelV
  refine ⟨C_m * M_n ^ (1 - t) * C₁ ^ t,
    mul_pos (mul_pos hC_m (Real.rpow_pos_of_pos hM_n _)) (Real.rpow_pos_of_pos hC₁ _),
    fun {𝔽} _ _ 𝒮 f ↦ ?_⟩
  set q : ℝ := (Fintype.card 𝔽 : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have htoReal_2n : ((2 * n : ℝ≥0∞)).toReal = 2 * (n : ℝ) := by simp
  have hEst := hMarc (selectorOp 𝒮) (mul_nonneg hM_n.le (Real.rpow_pos_of_pos hq_pos _).le)
    (mul_nonneg hC₁.le (Real.rpow_pos_of_pos hq_pos _).le)
    (fun g {lam} hlam ↦ by rw [htoReal_2n]; exact hWeak 𝒮 g hlam) (fun g ↦ hStrong 𝒮 g) f
  refine hEst.trans_eq ?_
  rw [hAff, Real.mul_rpow hM_n.le (Real.rpow_pos_of_pos hq_pos _).le,
    Real.mul_rpow hC₁.le (Real.rpow_pos_of_pos hq_pos _).le,
    ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le]
  have hexp : q ^ (((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) * (1 - t)) *
      q ^ (criticalPhase n V.1 V.2 * t) =
      q ^ ((1 - t) * ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) + t * criticalPhase n V.1 V.2) := by
    rw [← Real.rpow_add hq_pos]; congr 1; ring
  rw [← hexp]; ring

/-- Uniform pure-power selector estimate at every point of the open segment $(P, O)$ for
$n \ge 2$, obtained by Marcinkiewicz interpolation between $P$ and $O = (0, 0)$. -/
theorem selectorOp_segment_vertP_vertO {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (𝒮 : Selector n 𝔽) (f : HeisenbergN n 𝔽 → ℂ),
        ‖WithLp.toLp (ENNReal.ofReal ((1 - t) • vertP n + t • vertO).2)⁻¹ (selectorOp 𝒮 f)‖ ≤
          C * (Fintype.card 𝔽 : ℝ) ^
              criticalPhase n ((1 - t) • vertP n + t • vertO).1
                ((1 - t) • vertP n + t • vertO).2 *
            ‖WithLp.toLp (ENNReal.ofReal ((1 - t) • vertP n + t • vertO).1)⁻¹ f‖ := by
  have hn1 : 1 ≤ n := by lia
  have hr_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hx_cell : (1 - t) • vertP n + t • vertO ∈ cell2 n := by
    rw [cell2_def]; exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  refine selectorOp_marcinkiewicz_segment hn vertO_mem_unitSquare (by simp [vertO_def])
    (by rw [vertO_def]; positivity) ht (selectorOp_vertO hn1) ?_
  rw [criticalPhase_eq_phi2_on_cell2 hn1 hx_cell, (criticalPhase_six_vertices hn1).1]
  simp only [phi2_apply, vertP_def, vertO_def, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  field_simp [hr_pos.ne']; ring

/-- Uniform pure-power selector estimate at every point of the open segment $(P, A)$ for
$n \ge 2$, obtained by Marcinkiewicz interpolation between $P$ and $A = (1, 0)$ ($u < v$). -/
theorem selectorOp_segment_vertP_vertA {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (𝒮 : Selector n 𝔽) (f : HeisenbergN n 𝔽 → ℂ),
        ‖WithLp.toLp (ENNReal.ofReal ((1 - t) • vertP n + t • vertA).2)⁻¹ (selectorOp 𝒮 f)‖ ≤
          C * (Fintype.card 𝔽 : ℝ) ^
              criticalPhase n ((1 - t) • vertP n + t • vertA).1
                ((1 - t) • vertP n + t • vertA).2 *
            ‖WithLp.toLp (ENNReal.ofReal ((1 - t) • vertP n + t • vertA).1)⁻¹ f‖ := by
  have hn1 : 1 ≤ n := by lia
  have hr_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hx_cell : (1 - t) • vertP n + t • vertA ∈ cell2 n := by
    rw [cell2_def]; exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  refine selectorOp_marcinkiewicz_segment hn vertA_mem_unitSquare (by simp [vertA_def])
    (by rw [vertA_def]; positivity) ht (selectorOp_vertA hn1) ?_
  rw [criticalPhase_eq_phi2_on_cell2 hn1 hx_cell, (criticalPhase_six_vertices hn1).2.1]
  simp only [phi2_apply, vertP_def, vertA_def, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  field_simp [hr_pos.ne']; ring

/-- Uniform pure-power selector estimate at every point of the open segment $(P, B)$ for
$n \ge 2$, obtained by Marcinkiewicz interpolation between $P$ and $B = (1, 1)$. -/
theorem selectorOp_segment_vertP_vertB {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (𝒮 : Selector n 𝔽) (f : HeisenbergN n 𝔽 → ℂ),
        ‖WithLp.toLp (ENNReal.ofReal ((1 - t) • vertP n + t • vertB).2)⁻¹ (selectorOp 𝒮 f)‖ ≤
          C * (Fintype.card 𝔽 : ℝ) ^
              criticalPhase n ((1 - t) • vertP n + t • vertB).1
                ((1 - t) • vertP n + t • vertB).2 *
            ‖WithLp.toLp (ENNReal.ofReal ((1 - t) • vertP n + t • vertB).1)⁻¹ f‖ := by
  have hn1 : 1 ≤ n := by lia
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hB_ne : vertB.2 ≠ 1 / (2 * (n : ℝ)) := by
    rw [vertB_def]; exact ((div_lt_one hr_pos).mpr (by linarith)).ne'
  have hx_cell : (1 - t) • vertP n + t • vertB ∈ cell1 n := by
    rw [cell1_def]; exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  refine selectorOp_marcinkiewicz_segment hn vertB_mem_unitSquare (by simp [vertB_def])
    hB_ne ht (selectorOp_vertB hn1) ?_
  rw [criticalPhase_eq_phi1_on_cell1 hn1 hx_cell, (criticalPhase_six_vertices hn1).2.2.2.1]
  simp only [phi1_apply, vertP_def, vertB_def, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  field_simp [hr_pos.ne']

/-- Uniform pure-power selector estimate at every point of the open vertical segment $(P, R)$ for
$n \ge 2$, deduced from the punctured critical input-line bound at $\alpha = \frac{1}{2n}$. -/
theorem selectorOp_segment_vertP_vertR {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (𝒮 : Selector n 𝔽) (f : HeisenbergN n 𝔽 → ℂ),
        ‖WithLp.toLp (ENNReal.ofReal ((1 - t) • vertP n + t • vertR n).2)⁻¹ (selectorOp 𝒮 f)‖ ≤
          C * (Fintype.card 𝔽 : ℝ) ^
              criticalPhase n ((1 - t) • vertP n + t • vertR n).1
                ((1 - t) • vertP n + t • vertR n).2 *
            ‖WithLp.toLp (ENNReal.ofReal ((1 - t) • vertP n + t • vertR n).1)⁻¹ f‖ := by
  have hn1 : 1 ≤ n := by lia
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  set x : ℝ × ℝ := (1 - t) • vertP n + t • vertR n
  have hx1 : x.1 = 1 / (2 * (n : ℝ)) := by
    simp only [x, vertP_def, vertR_def, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
  have hx_sq := unitSquare_convex (vertP_mem_unitSquare hn1) (vertR_mem_unitSquare hn1)
    (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  have hx2_gt : 1 / (2 * (n : ℝ)) < x.2 := by
    have hlt1 : 1 / (2 * (n : ℝ)) < 1 := (div_lt_one hr_pos).mpr (by linarith)
    simp only [x, vertP_def, vertR_def, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    nlinarith [ht.1, ht.2]
  obtain ⟨C, hC, hCrit⟩ := selectorOp_critical_input_of_ne hn hx_sq.2 hx2_gt.ne'
  exact ⟨C, hC, fun 𝒮 f ↦ by rw [hx1]; exact hCrit 𝒮 f⟩

/-! ### Punctured-triangle Riesz-Thorin filling and off-diagonal pure-power bounds -/

private theorem selectorOp_punctured_triangle.{u} {n : ℕ} (hn : 1 ≤ n) {V₁ V₂ x : ℝ × ℝ}
    (hV₁_sq : V₁ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hV₂_sq : V₂ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ convexHull ℝ {vertP n, V₁, V₂}) (hne : x ≠ vertP n)
    {ψ : ℝ × ℝ → ℝ} {c₀ c₁ c₂ : ℝ} (hψ : ∀ y : ℝ × ℝ, ψ y = c₀ + c₁ * y.1 + c₂ * y.2)
    (hPhase : ∀ y ∈ convexHull ℝ {vertP n, V₁, V₂}, criticalPhase n y.1 y.2 = ψ y)
    (hSel₁ : selectorPureBound.{u} n V₁) (hSel₂ : selectorPureBound.{u} n V₂)
    (hSeg₁ : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
      selectorPureBound.{u} n ((1 - t) • vertP n + t • V₁))
    (hSeg₂ : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
      selectorPureBound.{u} n ((1 - t) • vertP n + t • V₂)) :
    selectorPureBound.{u} n x := by
  have hP_mem : vertP n ∈ convexHull ℝ {vertP n, V₁, V₂} := subset_convexHull ℝ _ (by simp)
  have hV₁_mem : V₁ ∈ convexHull ℝ {vertP n, V₁, V₂} := subset_convexHull ℝ _ (by simp)
  have hV₂_mem : V₂ ∈ convexHull ℝ {vertP n, V₁, V₂} := subset_convexHull ℝ _ (by simp)
  rcases exists_segment_interp_of_mem_convexHull_three_ne hx hne with
    ⟨s, hs, hxs⟩ | ⟨t, ht, s, hs, hxs⟩
  · obtain ⟨C₁, hC₁, hB₁⟩ := hSel₁; obtain ⟨C₂, hC₂, hB₂⟩ := hSel₂
    refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun {𝔽} _ _ 𝒮 f ↦ ?_⟩
    have hq : 0 < (Fintype.card 𝔽 : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [hPhase x hx, hxs]
    exact piLp_riesz_thorin_segment_affine (selectorOp 𝒮) hV₁_sq hV₂_sq hs hψ hC₁.le hC₂.le hq
      (fun g ↦ hPhase V₁ hV₁_mem ▸ hB₁ 𝒮 g) (fun g ↦ hPhase V₂ hV₂_mem ▸ hB₂ 𝒮 g) f
  · obtain ⟨C₁, hC₁, hB₁⟩ := hSeg₁ ht; obtain ⟨C₂, hC₂, hB₂⟩ := hSeg₂ ht
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have hsum : 1 - t + t = 1 := sub_add_cancel 1 t
    have hP_sq := vertP_mem_unitSquare hn
    have hy₁_sq := unitSquare_convex hP_sq hV₁_sq h1t ht.1.le hsum
    have hy₂_sq := unitSquare_convex hP_sq hV₂_sq h1t ht.1.le hsum
    have hy₁_mem := (convex_convexHull ℝ _) hP_mem hV₁_mem h1t ht.1.le hsum
    have hy₂_mem := (convex_convexHull ℝ _) hP_mem hV₂_mem h1t ht.1.le hsum
    refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun {𝔽} _ _ 𝒮 f ↦ ?_⟩
    have hq : 0 < (Fintype.card 𝔽 : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [hPhase x hx, hxs]
    exact piLp_riesz_thorin_segment_affine (selectorOp 𝒮) hy₁_sq hy₂_sq hs hψ hC₁.le hC₂.le hq
      (fun g ↦ hPhase _ hy₁_mem ▸ hB₁ 𝒮 g) (fun g ↦ hPhase _ hy₂_mem ▸ hB₂ 𝒮 g) f

private theorem selectorOp_cell4_ne_vertP.{u} {n : ℕ} (hn : 2 ≤ n) {x : ℝ × ℝ}
    (hx4 : x ∈ cell4 n) (hne : x ≠ vertP n) : selectorPureBound.{u} n x := by
  have hn1 : 1 ≤ n := by lia
  have hψ4 : ∀ y : ℝ × ℝ, phi4 n y.1 y.2 = 1 + (-(2 * (n : ℝ) + 1)) * y.1 + 2 * (n : ℝ) * y.2 :=
    fun y ↦ by simp only [phi4_apply]; ring
  rw [cell4_eq_union_triangles hn1] at hx4
  rcases hx4 with hxPOR | hxOCR
  · have hSub : convexHull ℝ {vertP n, vertO, vertR n} ⊆ cell4 n := by
      rw [cell4_eq_union_triangles hn1]; exact Set.subset_union_left
    exact selectorOp_punctured_triangle hn1 vertO_mem_unitSquare (vertR_mem_unitSquare hn1)
      hxPOR hne hψ4 (fun y hy ↦ criticalPhase_eq_phi4_on_cell4 hn1 (hSub hy))
      (selectorOp_vertO hn1) (selectorOp_vertR hn)
      (fun ht ↦ selectorOp_segment_vertP_vertO hn ht)
      (fun ht ↦ selectorOp_segment_vertP_vertR hn ht)
  · have hSub : convexHull ℝ {vertO, vertC, vertR n} ⊆ cell4 n := by
      rw [cell4_eq_union_triangles hn1]; exact Set.subset_union_right
    obtain ⟨C₀, hC₀, hB₀⟩ := selectorOp_vertO.{u} hn1
    obtain ⟨C₁, hC₁, hB₁⟩ := selectorOp_vertC.{u} hn1
    obtain ⟨C₂, hC₂, hB₂⟩ := selectorOp_vertR.{u} hn
    rcases criticalPhase_eq_phi4_vertices hn1 with ⟨hpO, hpC, hpR, _⟩
    refine ⟨max C₀ (max C₁ C₂), lt_max_of_lt_left hC₀, fun {𝔽} _ _ 𝒮 f ↦ ?_⟩
    have hq : 0 < (Fintype.card 𝔽 : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [criticalPhase_eq_phi4_on_cell4 hn1 (hSub hxOCR)]
    exact piLp_riesz_thorin_three_reciprocal (selectorOp 𝒮) vertO_mem_unitSquare
      vertC_mem_unitSquare (vertR_mem_unitSquare hn1) hxOCR hψ4 hC₀.le hC₁.le hC₂.le hq
      (fun g ↦ hpO ▸ hB₀ 𝒮 g) (fun g ↦ hpC ▸ hB₁ 𝒮 g) (fun g ↦ hpR ▸ hB₂ 𝒮 g) f

/-- Uniform pure-power selector operator estimate at every reciprocal pair
$x \in [0, 1]^2 \setminus \{P\}$ for $n \ge 2$. -/
theorem selectorOp_strong_of_ne_vertP {n : ℕ} (hn : 2 ≤ n) {x : ℝ × ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (hne : x ≠ vertP n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (𝒮 : Selector n 𝔽) (f : HeisenbergN n 𝔽 → ℂ),
        ‖WithLp.toLp (ENNReal.ofReal x.2)⁻¹ (selectorOp 𝒮 f)‖ ≤
          C * (Fintype.card 𝔽 : ℝ) ^ criticalPhase n x.1 x.2 *
            ‖WithLp.toLp (ENNReal.ofReal x.1)⁻¹ f‖ := by
  have hn1 : 1 ≤ n := by lia
  rw [unitSquare_eq_union_cells hn1] at hx
  rcases hx with ((hx2 | hx1) | hx4) | hx3
  · have hEq2 : ({vertO, vertA, vertP n} : Set (ℝ × ℝ)) = {vertP n, vertO, vertA} := by
      ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hx2' : x ∈ convexHull ℝ {vertP n, vertO, vertA} := by rwa [cell2_def, hEq2] at hx2
    exact selectorOp_punctured_triangle hn1 vertO_mem_unitSquare vertA_mem_unitSquare hx2' hne
      (ψ := fun y ↦ phi2 n y.1 y.2) (c₀ := 1) (c₁ := -1) (c₂ := 0)
      (fun y ↦ by simp only [phi2_apply]; ring)
      (fun y hy ↦ criticalPhase_eq_phi2_on_cell2 hn1 (by rwa [cell2_def, hEq2]))
      (selectorOp_vertO hn1) (selectorOp_vertA hn1)
      (fun ht ↦ selectorOp_segment_vertP_vertO hn ht)
      (fun ht ↦ selectorOp_segment_vertP_vertA hn ht)
  · have hEq1 : ({vertA, vertP n, vertB} : Set (ℝ × ℝ)) = {vertP n, vertA, vertB} := by
      ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hx1' : x ∈ convexHull ℝ {vertP n, vertA, vertB} := by rwa [cell1_def, hEq1] at hx1
    exact selectorOp_punctured_triangle hn1 vertA_mem_unitSquare vertB_mem_unitSquare hx1' hne
      (ψ := fun y ↦ phi1 n y.1 y.2) (c₀ := 0) (c₁ := 0) (c₂ := 2 * (n : ℝ) - 1)
      (fun y ↦ by simp only [phi1_apply]; ring)
      (fun y hy ↦ criticalPhase_eq_phi1_on_cell1 hn1 (by rwa [cell1_def, hEq1]))
      (selectorOp_vertA hn1) (selectorOp_vertB hn1)
      (fun ht ↦ selectorOp_segment_vertP_vertA hn ht)
      (fun ht ↦ selectorOp_segment_vertP_vertB hn ht)
  · exact selectorOp_cell4_ne_vertP hn hx4 hne
  · rw [cell3_def] at hx3
    exact selectorOp_punctured_triangle hn1 (vertR_mem_unitSquare hn1) vertB_mem_unitSquare hx3 hne
      (ψ := fun y ↦ phi3 n y.1 y.2) (c₀ := 0) (c₁ := -1) (c₂ := 2 * (n : ℝ))
      (fun y ↦ by simp only [phi3_apply]; ring)
      (fun y hy ↦ criticalPhase_eq_phi3_on_cell3 hn1 (by rwa [cell3_def]))
      (selectorOp_vertR hn) (selectorOp_vertB hn1)
      (fun ht ↦ selectorOp_segment_vertP_vertR hn ht)
      (fun ht ↦ selectorOp_segment_vertP_vertB hn ht)

/-- Quantitative pure-power mixed-norm estimate for $\mathcal{M}^{\mathrm{rd}}$ in reciprocal
coordinates $(\alpha, \beta) \in [0, 1]^2 \setminus \{(\frac{1}{2n}, \frac{1}{2n})\}$ for
$n \ge 2$:
$\|\mathcal{M}^{\mathrm{rd}} F\|_{\ell^{1/\beta}(\mathcal{D}_n)} \le C_{n, \alpha, \beta}
|\mathbb{F}|^{\Phi_n(\alpha, \beta)} \|F\|_{\ell^{1/\alpha}(\mathbb{H}_n(\mathbb{F}))}$. -/
theorem refinedMaximalOp_strong_of_ne_vertP {n : ℕ} (hn : 2 ≤ n)
    {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hne : (α, β) ≠ vertP n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (F : HeisenbergN n 𝔽 → ℂ),
        ‖WithLp.toLp (ENNReal.ofReal β)⁻¹ (refinedMaximalOp F)‖ ≤
          C * (Fintype.card 𝔽 : ℝ) ^ criticalPhase n α β *
            ‖WithLp.toLp (ENNReal.ofReal α)⁻¹ F‖ := by
  obtain ⟨C, hC, hSel⟩ := selectorOp_strong_of_ne_vertP hn ⟨hα, hβ⟩ hne
  exact ⟨C, hC, fun F ↦
    refinedMaximalOp_le_of_forall_selectorOp (one_le_ofReal_inv hβ) (fun 𝒮 f ↦ hSel 𝒮 f) F⟩

/-- Quantitative pure-power mixed-norm estimate for $\mathcal{M}^{\mathrm{rd}}$ at every exponent
pair $1 \le u, v \le \infty$ with $(u, v) \neq (2n, 2n)$ for $n \ge 2$:
$\|\mathcal{M}^{\mathrm{rd}} F\|_{\ell^v(\mathcal{D}_n)} \le C_{n, u, v}
|\mathbb{F}|^{A_n^{\mathrm{rd}}(u, v)} \|F\|_{\ell^u(\mathbb{H}_n(\mathbb{F}))}$. -/
theorem refinedMaximalOp_strong_of_ne_diag {n : ℕ} (hn : 2 ≤ n) {u v : ℝ≥0∞}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hne : (u, v) ≠ ((2 * n : ℝ≥0∞), (2 * n : ℝ≥0∞))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (F : HeisenbergN n 𝔽 → ℂ),
        ‖WithLp.toLp v (refinedMaximalOp F)‖ ≤
          C * (Fintype.card 𝔽 : ℝ) ^ criticalExponent n u v *
            ‖WithLp.toLp u F‖ := by
  have hn1 : 1 ≤ n := by lia
  have hne_P : ((u⁻¹).toReal, (v⁻¹).toReal) ≠ vertP n := fun hEq ↦ hne <| by
    have h1 : (u⁻¹).toReal = 1 / (2 * (n : ℝ)) := by
      simpa only [vertP_def] using congrArg Prod.fst hEq
    have h2 : (v⁻¹).toReal = 1 / (2 * (n : ℝ)) := by
      simpa only [vertP_def] using congrArg Prod.snd hEq
    have hu_eq : u = (2 * n : ℝ≥0∞) := by
      rw [← ofReal_inv_toReal_inv hu, h1, ← inv_two_mul_toReal,
        ofReal_inv_toReal_inv (two_mul_nat_ge_one hn1)]
    have hv_eq : v = (2 * n : ℝ≥0∞) := by
      rw [← ofReal_inv_toReal_inv hv, h2, ← inv_two_mul_toReal,
        ofReal_inv_toReal_inv (two_mul_nat_ge_one hn1)]
    exact Prod.ext hu_eq hv_eq
  obtain ⟨C, hC, hStrong⟩ :=
    refinedMaximalOp_strong_of_ne_vertP hn (inv_toReal_mem_Icc hu) (inv_toReal_mem_Icc hv) hne_P
  refine ⟨C, hC, fun F ↦ ?_⟩
  rw [criticalExponent_eq_criticalPhase hn hu hv]
  have hF := hStrong F
  rwa [ofReal_inv_toReal_inv hu, ofReal_inv_toReal_inv hv] at hF

/-! ### Sharpness, attainment away from $(2n, 2n)$, and diagonal endpoint dichotomy -/

/-- No power strictly smaller than $A_n^{\mathrm{rd}}(u, v)$ belongs to
$\mathrm{admissibleExponents}(n, u, v)$ for $n \ge 2$ and $1 \le u, v \le \infty$. -/
theorem notMem_admissibleExponents_of_lt_criticalExponent {n : ℕ} (hn : 2 ≤ n) {u v : ℝ≥0∞}
    (hu : 1 ≤ u) (hv : 1 ≤ v) {a : ℝ} (ha : a < criticalExponent n u v) :
    a ∉ admissibleExponents n u v := by
  rw [criticalExponent_eq_criticalPhase hn hu hv] at ha
  exact notMem_admissibleExponents_of_lt_criticalPhase (by lia : 1 ≤ n) hu hv ha

/-- Sharpness of $A_n^{\mathrm{rd}}(u, v)$ across all real exponents $a < A_n^{\mathrm{rd}}(u, v)$
(without assuming $a \ge 0$): no uniform $\ell^u \to \ell^v$ bound with power $|\mathbb{F}|^a$
holds over odd-cardinality finite fields. -/
theorem refinedMaximalOp_exponent_sharp {n : ℕ} (hn : 2 ≤ n) {u v : ℝ≥0∞}
    (hu : 1 ≤ u) (hv : 1 ≤ v) {a : ℝ} (ha : a < criticalExponent n u v) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (𝔽 : Type) [Field 𝔽] [Fintype 𝔽], Odd (Fintype.card 𝔽) →
        ∀ F : HeisenbergN n 𝔽 → ℂ,
          ‖WithLp.toLp v (refinedMaximalOp F)‖ ≤
            C * (Fintype.card 𝔽 : ℝ) ^ a * ‖WithLp.toLp u F‖ := by
  rintro ⟨C, hC, hBound⟩
  by_cases ha0 : 0 ≤ a
  · exact notMem_admissibleExponents_of_lt_criticalExponent hn hu hv ha
      (mem_admissibleExponents_iff.mpr ⟨ha0, C, hC, hBound⟩)
  · push Not at ha0
    have hneg_pos : 0 < -a := neg_pos.mpr ha0
    set M : ℝ := max 3 (C ^ (1 / (-a)))
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (Nat.ceil M + 1)
    let : Fact p.Prime := ⟨hp_prime⟩
    have hMp : M < (p : ℝ) := (Nat.le_ceil M).trans_lt <|
      (by push_cast; linarith : (Nat.ceil M : ℝ) < ((Nat.ceil M + 1 : ℕ) : ℝ)).trans_le
        (by exact_mod_cast hp_ge)
    have hp3 : 3 ≤ p := by
      have : 3 < p := by exact_mod_cast (le_max_left 3 _).trans_lt hMp
      exact this.le
    have hOdd : Odd (Fintype.card (ZMod p)) :=
      (ZMod.card p).symm ▸ hp_prime.odd_of_ne_two (by lia)
    let p₀ : HeisenbergN n (ZMod p) := 1
    have hF_norm : ‖WithLp.toLp u (charFun ({p₀} : Finset (HeisenbergN n (ZMod p))))‖ = 1 := by
      rw [norm_toLp_charFun hu (Finset.singleton_nonempty p₀), Finset.card_singleton,
        Nat.cast_one, Real.one_rpow]
    have hLow := pointMass_quotient_ge (by lia : 1 ≤ n) hu hv p₀
    have hUp := hBound (ZMod p) hOdd (charFun {p₀})
    rw [hF_norm, mul_one, ZMod.card p] at hLow hUp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by lia : 1 ≤ p)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hphi1_nn : 0 ≤ phi1 n (u⁻¹).toReal (v⁻¹).toReal := by
      rw [phi1_apply]
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by lia : 1 ≤ n)
      exact mul_nonneg (by linarith) ENNReal.toReal_nonneg
    have h1_le : (1 : ℝ) ≤ C * (p : ℝ) ^ a :=
      (Real.rpow_zero (p : ℝ)).symm.trans_le <|
        (Real.rpow_le_rpow_of_exponent_le hp1 hphi1_nn).trans (hLow.trans hUp)
    have hC_lt : C < (p : ℝ) ^ (-a) := by
      calc C = (C ^ (1 / (-a))) ^ (-a) := by
            rw [← Real.rpow_mul hC.le, one_div_mul_cancel hneg_pos.ne', Real.rpow_one]
        _ < (p : ℝ) ^ (-a) := Real.rpow_lt_rpow (Real.rpow_nonneg hC.le _)
            ((le_max_right 3 _).trans_lt hMp) hneg_pos
    have hmul_lt : C * (p : ℝ) ^ a < 1 := by
      calc C * (p : ℝ) ^ a < (p : ℝ) ^ (-a) * (p : ℝ) ^ a :=
            mul_lt_mul_of_pos_right hC_lt (Real.rpow_pos_of_pos hp_pos a)
        _ = 1 := by rw [← Real.rpow_add hp_pos, neg_add_cancel, Real.rpow_zero]
    linarith

/-- Attainment of $A_n^{\mathrm{rd}}(u, v) \in \mathrm{admissibleExponents}(n, u, v)$ at every
exponent pair $(u, v) \neq (2n, 2n)$ for $n \ge 2$ and $1 \le u, v \le \infty$. -/
theorem criticalExponent_mem_admissibleExponents_of_ne {n : ℕ} (hn : 2 ≤ n) {u v : ℝ≥0∞}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hne : (u, v) ≠ ((2 * n : ℝ≥0∞), (2 * n : ℝ≥0∞))) :
    criticalExponent n u v ∈ admissibleExponents n u v := by
  obtain ⟨C, hC, hStrong⟩ := refinedMaximalOp_strong_of_ne_diag.{0} hn hu hv hne
  exact mem_admissibleExponents_iff.mpr
    ⟨criticalExponent_nonneg n u v, C, hC, fun 𝔽 _ _ _ F ↦ hStrong F⟩

/-- The infimum defining $A_n^{\mathrm{rd}}(u, v)$ is a minimum (`IsLeast`) for every exponent pair
$1 \le u, v \le \infty$ with $(u, v) \neq (2n, 2n)$ and $n \ge 2$. -/
theorem isLeast_admissibleExponents_of_ne {n : ℕ} (hn : 2 ≤ n) {u v : ℝ≥0∞}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hne : (u, v) ≠ ((2 * n : ℝ≥0∞), (2 * n : ℝ≥0∞))) :
    IsLeast (admissibleExponents n u v) (criticalExponent n u v) :=
  ⟨criticalExponent_mem_admissibleExponents_of_ne hn hu hv hne, fun _ ha ↦ criticalExponent_le ha⟩

/-- At the critical diagonal $(2n, 2n)$ for $n \ge 2$, every power $a > \frac{2n - 1}{2n}$ belongs
to $\mathrm{admissibleExponents}(n, 2n, 2n)$ by absorbing $(1 + \log q)^{1/(2n)}$ into
$q^{a - (2n - 1)/(2n)}$. -/
theorem diagonal_admissibleExponents_gt {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) < a) :
    a ∈ admissibleExponents n (2 * n : ℝ≥0∞) (2 * n : ℝ≥0∞) := by
  have hu : 1 ≤ (2 * n : ℝ≥0∞) := two_mul_nat_ge_one (by lia : 1 ≤ n)
  rw [← criticalExponent_diag hn, criticalExponent_def] at ha
  obtain ⟨c, hc_mem, hc_lt⟩ := exists_lt_of_csInf_lt (admissibleExponents_nonempty hu hu) ha
  exact admissibleExponents_mono hc_mem hc_lt.le

/-- At the critical diagonal $(2n, 2n)$ for $n \ge 2$, no power $a < \frac{2n - 1}{2n}$ belongs to
$\mathrm{admissibleExponents}(n, 2n, 2n)$. -/
theorem diagonal_notMem_admissibleExponents_lt {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : a < (2 * (n : ℝ) - 1) / (2 * (n : ℝ))) :
    a ∉ admissibleExponents n (2 * n : ℝ≥0∞) (2 * n : ℝ≥0∞) := by
  have hu : 1 ≤ (2 * n : ℝ≥0∞) := two_mul_nat_ge_one (by lia : 1 ≤ n)
  rw [← criticalExponent_diag hn] at ha
  exact notMem_admissibleExponents_of_lt_criticalExponent hn hu hu ha

/-- Greatest-lower-bound characterization of the critical diagonal exponent $\frac{2n - 1}{2n}$ as
the infimum of $\mathrm{admissibleExponents}(n, 2n, 2n)$ for $n \ge 2$. -/
theorem isGLB_diagonal_admissibleExponents {n : ℕ} (hn : 2 ≤ n) :
    IsGLB (admissibleExponents n (2 * n : ℝ≥0∞) (2 * n : ℝ≥0∞))
      ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) := by
  have hu : 1 ≤ (2 * n : ℝ≥0∞) := two_mul_nat_ge_one (by lia : 1 ≤ n)
  rw [← criticalExponent_diag hn, criticalExponent_def]
  exact isGLB_csInf (admissibleExponents_nonempty hu hu) (admissibleExponents_bddBelow _ _ _)

/-! ### Intended-domain non-vacuity and concrete benchmarks on $\mathbb{H}_2(\mathbb{F}_3)$ -/

/-- The finite field $\mathbb{F}_3 = \mathrm{ZMod}\,3$ has odd cardinality $3$. -/
theorem odd_card_zmod_three : Odd (Fintype.card (ZMod 3)) := by
  rw [ZMod.card 3]; exact ⟨1, by ring⟩

/-- Explicit non-commuting elements in $\mathbb{H}_2(\mathbb{F}_3)$ witnessing that the finite
Heisenberg carrier is genuinely non-abelian. -/
theorem heisenbergN_two_zmod_three_noncomm :
    ∃ g₁ g₂ : HeisenbergN 2 (ZMod 3), g₁ * g₂ ≠ g₂ * g₁ := by
  let g₁ : HeisenbergN 2 (ZMod 3) := ⟨(![1, 0], ![0, 0]), 0⟩
  let g₂ : HeisenbergN 2 (ZMod 3) := ⟨(![0, 0], ![1, 0]), 0⟩
  refine ⟨g₁, g₂, fun hEq ↦ ?_⟩
  have ht : (g₁ * g₂).t = (g₂ * g₁).t := congrArg HeisenbergN.t hEq
  have h1 : (g₁ * g₂).t = 1 := by simp [g₁, g₂, dotProduct, Fin.sum_univ_two]
  have h2 : (g₂ * g₁).t = -1 := by simp [g₁, g₂, dotProduct, Fin.sum_univ_two]
  rw [h1, h2] at ht
  exact (by decide : (1 : ZMod 3) ≠ -1) ht

/-- Exact cardinality $|\mathcal{D}_2(\mathbb{F}_3)| = 3 + 3^2 + 3^3 + 3^4 = 120$ of the refined
direction space over $\mathbb{F}_3$ for $n = 2$. -/
theorem card_refinedDirection_two_zmod_three :
    Fintype.card (RefinedDirection 2 (ZMod 3)) = 120 := by
  rw [card_refinedDirection, ZMod.card 3]; decide

/-- Concrete evaluations and `IsLeast` attainment of $A_2^{\mathrm{rd}}(u, v)$ at four off-diagonal
benchmark pairs sampling all four affine phase regimes:
$(2, 6) \in \mathcal{C}_2$ ($\phi_2 = \frac{1}{2}$),
$(\frac{3}{2}, 2) \in \mathcal{C}_1$ ($\phi_1 = \frac{3}{2}$),
$(2, 1) \in \mathcal{C}_3$ ($\phi_3 = \frac{7}{2}$), and
$(6, 2) \in \mathcal{C}_4$ ($\phi_4 = \frac{13}{6}$). -/
theorem criticalExponent_two_benchmarks :
    (criticalExponent 2 2 6 = 1 / 2 ∧ IsLeast (admissibleExponents 2 2 6) (1 / 2)) ∧
    (criticalExponent 2 (ENNReal.ofReal (3 / 2)) 2 = 3 / 2 ∧
      IsLeast (admissibleExponents 2 (ENNReal.ofReal (3 / 2)) 2) (3 / 2)) ∧
    (criticalExponent 2 2 1 = 7 / 2 ∧ IsLeast (admissibleExponents 2 2 1) (7 / 2)) ∧
    (criticalExponent 2 6 2 = 13 / 6 ∧ IsLeast (admissibleExponents 2 6 2) (13 / 6)) := by
  have hn : 2 ≤ 2 := le_rfl
  have h26 : criticalExponent 2 2 6 = 1 / 2 := by
    have h := criticalExponent_ofReal_eq_max hn (u := 2) (v := 6) (by norm_num) (by norm_num)
    norm_num at h ⊢; exact h
  have h32_2 : criticalExponent 2 (ENNReal.ofReal (3 / 2)) 2 = 3 / 2 := by
    have h := criticalExponent_ofReal_eq_max hn (u := 3 / 2) (v := 2) (by norm_num) (by norm_num)
    norm_num at h ⊢; exact h
  have h21 : criticalExponent 2 2 1 = 7 / 2 := by
    have h := criticalExponent_ofReal_eq_max hn (u := 2) (v := 1) (by norm_num) (by norm_num)
    norm_num at h ⊢; exact h
  have h62 : criticalExponent 2 6 2 = 13 / 6 := by
    have h := criticalExponent_ofReal_eq_max hn (u := 6) (v := 2) (by norm_num) (by norm_num)
    norm_num at h ⊢; exact h
  have hne : ∀ {u v : ℝ≥0∞}, (u ≠ 4 ∨ v ≠ 4) →
      (u, v) ≠ ((2 * (2 : ℕ) : ℝ≥0∞), (2 * (2 : ℕ) : ℝ≥0∞)) := by
    rintro u v (hu | hv) h
    · exact hu (by have := congrArg Prod.fst h; norm_num at this; exact this)
    · exact hv (by have := congrArg Prod.snd h; norm_num at this; exact this)
  have hL32 := isLeast_admissibleExponents_of_ne hn (u := ENNReal.ofReal (3 / 2)) (v := 2)
    (ENNReal.one_le_ofReal.mpr (by norm_num)) (by norm_num) (hne (Or.inr (by norm_num)))
  rw [h32_2] at hL32
  refine ⟨⟨h26, h26 ▸ isLeast_admissibleExponents_of_ne hn (u := 2) (v := 6)
      (by norm_num) (by norm_num) (hne (Or.inl (by norm_num)))⟩,
    ⟨h32_2, hL32⟩,
    ⟨h21, h21 ▸ isLeast_admissibleExponents_of_ne hn (u := 2) (v := 1)
      (by norm_num) le_rfl (hne (Or.inr (by norm_num)))⟩,
    ⟨h62, h62 ▸ isLeast_admissibleExponents_of_ne hn (u := 6) (v := 2)
      (by norm_num) (by norm_num) (hne (Or.inr (by norm_num)))⟩⟩

/-- Joint intended-domain witness on $\mathbb{H}_2(\mathbb{F}_3)$ simultaneously exhibiting odd
field cardinality, group non-commutativity, $120$ refined directions, a nonzero test function
$F = \mathbf{1}_{\{1\}}$, and the attained sharp $\ell^6 \to \ell^2$ bound with exponent
$A_2^{\mathrm{rd}}(6, 2) = \frac{13}{6}$. -/
theorem heisenbergN_two_zmod_three_joint_witness :
    Odd (Fintype.card (ZMod 3)) ∧
      (∃ g₁ g₂ : HeisenbergN 2 (ZMod 3), g₁ * g₂ ≠ g₂ * g₁) ∧
      Fintype.card (RefinedDirection 2 (ZMod 3)) = 120 ∧
      ∃ (C : ℝ) (F : HeisenbergN 2 (ZMod 3) → ℂ),
        0 < C ∧ 0 < ‖WithLp.toLp (6 : ℝ≥0∞) F‖ ∧
        ‖WithLp.toLp (2 : ℝ≥0∞) (refinedMaximalOp F)‖ ≤
          C * (3 : ℝ) ^ ((13 : ℝ) / 6) * ‖WithLp.toLp (6 : ℝ≥0∞) F‖ := by
  refine ⟨odd_card_zmod_three, heisenbergN_two_zmod_three_noncomm,
    card_refinedDirection_two_zmod_three, ?_⟩
  have hLeast := criticalExponent_two_benchmarks.2.2.2.2
  rcases (mem_admissibleExponents_iff.mp hLeast.1).2 with ⟨C, hC, hBound⟩
  let F : HeisenbergN 2 (ZMod 3) → ℂ := charFun {(1 : HeisenbergN 2 (ZMod 3))}
  have hF_norm : ‖WithLp.toLp (6 : ℝ≥0∞) F‖ = 1 := by
    rw [norm_toLp_charFun (by norm_num : (1 : ℝ≥0∞) ≤ 6) (Finset.singleton_nonempty 1),
      Finset.card_singleton, Nat.cast_one, Real.one_rpow]
  refine ⟨C, F, hC, by rw [hF_norm]; exact zero_lt_one, ?_⟩
  have hEst := hBound (ZMod 3) odd_card_zmod_three F
  rwa [ZMod.card 3, Nat.cast_ofNat] at hEst

end Papers.arxiv_2608_14059
