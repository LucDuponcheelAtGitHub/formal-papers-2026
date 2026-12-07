module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Díaz, Esmeralda Mainar, "Total
   Positivity of Analytic Bases through Symmetric Functions", arXiv:2601.19998v1,
   https://arxiv.org/abs/2601.19998v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2601_19998.CauchyIdentities

import PaperLib.LinearAlgebra.Determinant.Condensation
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2601_19998.InitialMinors
import TauCeti.Combinatorics.Young.BetaNumbers
import TauCeti.Combinatorics.Young.Diagram

/-!
# Wronskian Total Positivity Criterion, Center-`a` Extensions, and Non-Vacuity Benchmarks

Full characterization of total nonnegativity of the infinite Wronskian matrix via total
positivity of all derivative systems, center-`a` translations, symmetric-interval specializations
for scaled analytic systems, and non-vacuity benchmarks for Díaz and Mainar,
*Total Positivity of Analytic Bases through Symmetric Functions* (`arXiv:2601.19998`), under
standard Lean axioms.

## Main declarations

* Small-node Schur limit & leading-minor nonnegativity:
  `infinitePartitionMinor_nonneg_of_minimal_weight`,
  `isTotallyNonnegRect_contiguous_infiniteWronskian_of_iteratedDeriv`.
* Three-term Plücker minor identity and full derivative-system Wronskian equivalence:
  `det_submatrix_plucker_three_term`,
  `isTotallyNonnegRect_infiniteWronskian_of_iteratedDeriv`,
  `isTotallyNonnegRect_infiniteWronskian_iff_iteratedDeriv`,
  `isTotallyNonnegRect_infiniteWronskian_iff_iteratedDeriv_Ioo`,
  `isTotallyNonnegRect_infiniteWronskian_iff_iteratedDeriv_Ioi`.
* Center-`a` extensions and symmetric-interval specializations:
  `isTPSystemOn_at_of_isTotallyNonnegRect_infiniteWronskianAt`,
  `isTotallyNonnegRect_infiniteWronskianAt_iff_iteratedDeriv`,
  `mul_mem_eball_of_mem_Ioo_div`,
  `initialMinor_scaledSystem_div_tsum_Ioo`,
  `initialTransposeMinor_scaledSystem_div_tsum_Ioo`,
  `det_collocationMatrix_scaledSystem_div_tsum_Ioo`.
* Non-vacuity benchmarks: `erratum_corollary1_basis_det_ne_zero`,
  `benchmark_exp_system_fin_two`, `benchmark_cauchy_system_fin_two`.

## Source correspondence

* Section 3 (center-`a` remark and derivative-system Wronskian equivalence):
  `isTPSystemOn_at_of_isTotallyNonnegRect_infiniteWronskianAt`,
  `isTotallyNonnegRect_infiniteWronskianAt_iff_iteratedDeriv`,
  `isTotallyNonnegRect_infiniteWronskian_iff_iteratedDeriv`,
  `isTotallyNonnegRect_infiniteWronskian_iff_iteratedDeriv_Ioo`,
  `isTotallyNonnegRect_infiniteWronskian_iff_iteratedDeriv_Ioi`.
* Section 4 (symmetric interval `(-R / a_n, R / a_n)` specializations):
  `mul_mem_eball_of_mem_Ioo_div`, `initialMinor_scaledSystem_div_tsum_Ioo`,
  `initialTransposeMinor_scaledSystem_div_tsum_Ioo`,
  `det_collocationMatrix_scaledSystem_div_tsum_Ioo`.

## Formalization notes

* On an arbitrary interval `I`, total positivity of all derivative systems `f_k` does not
  determine total nonnegativity of `W_f` at `0` (`erratum_thm3_converse_counterexample` in
  `InitialMinors.lean`). The repaired equivalence proved here holds on `{y | 0 < y ∧ y ∈ eball 0 r}`
  (and on `(0, R)` or `(0, ∞)` matching the Maclaurin convergence ball), and analogously around any
  center `a` on `{y | a < y ∧ y ∈ eball a r}`.
-/

public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2601_19998

/-! ### 1. Small-node Schur limit and leading-minor nonnegativity -/

section SmallNodeSchurLimit

private theorem exists_real_pos_ofReal_lt {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ENNReal.ofReal R₀ < r := by
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · exact ⟨1, zero_lt_one, by simp⟩
  · have hpos : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hr_top
    refine ⟨r.toReal / 2, half_pos hpos, ?_⟩
    conv_rhs => rw [← ENNReal.ofReal_toReal hr_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)

private theorem exists_strictMono_extend_eball {j n : ℕ} (hjn : j ≤ n) {r : ℝ≥0∞} (hr : 0 < r)
    {y : Fin j → ℝ} (hy_mem : ∀ s, 0 < y s ∧ y s ∈ Metric.eball 0 r) (hy_mono : StrictMono y) :
    ∃ x : Fin n → ℝ, (∀ i, 0 < x i ∧ x i ∈ Metric.eball 0 r) ∧ StrictMono x ∧
      ∀ s : Fin j, x ⟨s.1, s.isLt.trans_le hjn⟩ = y s := by
  let y_base : ℝ := if hj : 0 < j then y ⟨j - 1, Nat.sub_lt hj zero_lt_one⟩ else 0
  have hy_nonneg : 0 ≤ y_base := by
    by_cases hj : 0 < j
    · simpa [y_base, hj] using (hy_mem ⟨j - 1, Nat.sub_lt hj zero_lt_one⟩).1.le
    · simp [y_base, hj]
  have hy_ball : y_base ∈ Metric.eball 0 r := by
    by_cases hj : 0 < j
    · simpa [y_base, hj] using (hy_mem ⟨j - 1, Nat.sub_lt hj zero_lt_one⟩).2
    · simp [y_base, hj, Metric.mem_eball, hr]
  obtain ⟨R₁, hR₁_gt, hR₁_lt⟩ : ∃ R₁ : ℝ, y_base < R₁ ∧ ENNReal.ofReal R₁ < r := by
    rcases eq_or_ne r ⊤ with rfl | hr_top
    · exact ⟨y_base + 1, by linarith, by simp⟩
    · have hr_pos := ENNReal.toReal_pos hr.ne' hr_top
      have hy_lt : y_base < r.toReal := by
        rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg hy_nonneg] at hy_ball
        conv_rhs at hy_ball => rw [← ENNReal.ofReal_toReal hr_top]
        exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hy_ball
      exact ⟨(y_base + r.toReal) / 2, by linarith, by
        conv_rhs => rw [← ENNReal.ofReal_toReal hr_top]
        exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by linarith)⟩
  let δ : ℝ := (R₁ - y_base) / (n + 1 : ℝ)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hR₁_gt) (by positivity)
  let x : Fin n → ℝ := fun i ↦
    if hi : i.1 < j then y ⟨i.1, hi⟩ else y_base + ((i.1 - j + 1 : ℕ) : ℝ) * δ
  refine ⟨x, fun i ↦ ?_, fun a b hab ↦ ?_, fun s ↦ by simp [x, s.isLt]⟩
  · by_cases hi : i.1 < j
    · simp only [x, dite_eq_left hi]; exact hy_mem _
    · simp only [x, dite_eq_right hi]
      have hpos : 0 < y_base + ((i.1 - j + 1 : ℕ) : ℝ) * δ := by positivity
      have hle : ((i.1 - j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        have := i.isLt; exact_mod_cast (by omega : i.1 - j + 1 ≤ n)
      have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
      have hlt_R₁ : y_base + ((i.1 - j + 1 : ℕ) : ℝ) * δ < R₁ := calc
        y_base + ((i.1 - j + 1 : ℕ) : ℝ) * δ ≤ y_base + (n : ℝ) * δ := by gcongr
        _ < y_base + (n + 1 : ℝ) * δ := by gcongr; linarith
        _ = R₁ := by dsimp only [δ]; field_simp [hn1]; ring
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_of_pos hpos]
      exact ⟨hpos,
        ((ENNReal.ofReal_lt_ofReal_iff (hy_nonneg.trans_lt hR₁_gt)).mpr hlt_R₁).trans hR₁_lt⟩
  · by_cases ha : a.1 < j <;> by_cases hb : b.1 < j
    · simp only [x, dite_eq_left ha, dite_eq_left hb]
      exact hy_mono (show (⟨a.1, ha⟩ : Fin j) < ⟨b.1, hb⟩ from hab)
    · simp only [x, dite_eq_left ha, dite_eq_right hb]
      have ha_le : y ⟨a.1, ha⟩ ≤ y_base := by
        simp only [y_base, dite_eq_left (Nat.lt_of_le_of_lt (Nat.zero_le _) ha)]
        exact hy_mono.monotone (Nat.le_pred_of_lt ha)
      have hstep : 0 < ((b.1 - j + 1 : ℕ) : ℝ) * δ := by positivity
      linarith
    · have : a.1 < b.1 := hab; omega
    · simp only [x, dite_eq_right ha, dite_eq_right hb]
      have hlt : ((a.1 - j + 1 : ℕ) : ℝ) < ((b.1 - j + 1 : ℕ) : ℝ) := by
        have : a.1 < b.1 := hab; exact_mod_cast (by omega : a.1 - j + 1 < b.1 - j + 1)
      gcongr

private theorem isTPSystemOn_comp_strictMono_eball {n j : ℕ} {F : Fin n → ℝ → ℝ}
    {r : ℝ≥0∞} (hr : 0 < r) (hF : IsTPSystemOn F {y : ℝ | 0 < y ∧ y ∈ Metric.eball 0 r})
    {cols : Fin j → Fin n} (hcols : StrictMono cols) :
    IsTPSystemOn (F ∘ cols) {y : ℝ | 0 < y ∧ y ∈ Metric.eball 0 r} := by
  have hjn : j ≤ n := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective cols hcols.injective
  intro y hy hmono k r' c' hr' hc'
  obtain ⟨x, hx_mem, hx_mono, hx_eq⟩ := exists_strictMono_extend_eball hjn hr hy hmono
  have hsub : (collocationMatrix (F ∘ cols) y).submatrix r' c' =
      (collocationMatrix F x).submatrix (fun s ↦ ⟨(r' s).1, (r' s).isLt.trans_le hjn⟩)
        (cols ∘ c') := by
    ext u v; simp only [Matrix.submatrix_apply, collocationMatrix_apply, Function.comp_apply, hx_eq]
  rw [hsub]
  exact hF x hx_mem hx_mono (fun a b hab ↦ show (r' a).1 < (r' b).1 from hr' hab) (hcols.comp hc')

/-- Small-node `ε → 0⁺` Schur limit: if `g : Fin j → ℝ → ℝ` is analytic on `Metric.eball 0 r`
(`0 < r`), TP on `{y | 0 < y ∧ y ∈ Metric.eball 0 r}`, and every partition minor strictly lighter
than `μ₀` (or of equal weight and distinct from `μ₀`) vanishes, then the `μ₀`-partition minor of
`W_g^t` is nonnegative. -/
theorem infinitePartitionMinor_nonneg_of_minimal_weight {j : ℕ} {g : Fin j → ℝ → ℝ}
    {r : ℝ≥0∞} (hr : 0 < r)
    (hg_ps : ∀ m : Fin j,
      ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (g m) p 0 r)
    (hg_tp : IsTPSystemOn g {y : ℝ | 0 < y ∧ y ∈ Metric.eball 0 r})
    {μ₀ : YoungDiagram} (hμ₀ : μ₀.colLen 0 ≤ j)
    (hmin : ∀ μ : YoungDiagram, μ.colLen 0 ≤ j →
      μ.card < μ₀.card ∨ (μ.card = μ₀.card ∧ μ ≠ μ₀) →
      infinitePartitionMinor (infiniteWronskian g)ᵀ j j le_rfl le_rfl μ = 0) :
    0 ≤ infinitePartitionMinor (infiniteWronskian g)ᵀ j j le_rfl le_rfl μ₀ := by
  classical
  rcases j with _ | j; · simp [infinitePartitionMinor_zero]
  let t : Fin (j + 1) → ℝ := fun s ↦ (s.1 + 1 : ℝ)
  have ht_pos : ∀ s : Fin (j + 1), 0 < t s := fun s ↦ by dsimp [t]; positivity
  have ht_mono : StrictMono t := fun a b hab ↦ by
    dsimp [t]; exact_mod_cast Nat.add_lt_add_right (Fin.lt_def.mp hab) 1
  obtain ⟨R₀, hR₀_pos, hR₀_lt⟩ := exists_real_pos_ofReal_lt hr
  let ε₀ : ℝ := R₀ / (j + 2 : ℝ)
  have hε₀_pos : 0 < ε₀ := div_pos hR₀_pos (by positivity)
  have hmem_of_le : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ s : Fin (j + 1), 0 < ε * t s ∧ ε * t s ∈ Metric.eball 0 r := fun ε hε hε_le s ↦ by
    have hmul_pos := mul_pos hε (ht_pos s)
    have hts : t s ≤ (j + 1 : ℝ) := by dsimp [t]; exact_mod_cast (s.isLt : s.1 + 1 ≤ j + 1)
    have hlt_R₀ : ε * t s < R₀ := calc
      ε * t s ≤ ε₀ * (j + 1 : ℝ) := mul_le_mul hε_le hts (ht_pos s).le hε₀_pos.le
      _ < ε₀ * (j + 2 : ℝ) := mul_lt_mul_of_pos_left (by linarith) hε₀_pos
      _ = R₀ := by dsimp only [ε₀]; field_simp [(by positivity : (j + 2 : ℝ) ≠ 0)]
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_of_pos hmul_pos]
    exact ⟨hmul_pos, ((ENNReal.ofReal_lt_ofReal_iff hR₀_pos).mpr hlt_R₀).trans hR₀_lt⟩
  let c : YoungDiagram → ℝ := fun μ ↦ (partitionFactorialProd (j + 1) μ : ℝ)⁻¹ *
    infinitePartitionMinor (infiniteWronskian g)ᵀ (j + 1) (j + 1) le_rfl le_rfl μ * schurEval μ t
  have hexp_of_le : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      HasSum (fun μ : YoungDiagram ↦ c μ * ε ^ μ.card)
        ((collocationMatrix g (fun s ↦ ε * t s)).det / vandermondeDet (fun s ↦ ε * t s)) ∧
      Summable (fun μ : YoungDiagram ↦ ‖c μ * ε ^ μ.card‖) := fun ε hε hε_le ↦ by
    let y : Fin (j + 1) → ℝ := fun s ↦ ε * t s
    have hy_mono : StrictMono y := fun _ _ hab ↦ mul_lt_mul_of_pos_left (ht_mono hab) hε
    have hV_pos := vandermondeDet_pos_of_strictMono hy_mono
    obtain ⟨hS, hA⟩ := det_collocationMatrix_hasSum (fun m ↦
      let ⟨p, hp⟩ := hg_ps m; ⟨p, r, hp, fun k ↦ (hmem_of_le ε hε hε_le k).2⟩) (y := y)
    have hterm_eq : ∀ μ : YoungDiagram, vandermondeDet y *
        ((partitionFactorialProd (j + 1) μ : ℝ)⁻¹ *
          infinitePartitionMinor (infiniteWronskianAt g 0)ᵀ (j + 1) (j + 1) le_rfl le_rfl μ *
          schurEval μ (fun l ↦ y l - 0)) = vandermondeDet y * (c μ * ε ^ μ.card) := fun μ ↦ by
      simp only [sub_zero, ← infiniteWronskian_def]; dsimp only [y, c]; rw [schurEval_smul]; ring
    have hS_div := (hS.congr_fun fun μ ↦ (hterm_eq μ).symm).mul_left (vandermondeDet y)⁻¹
    simp_rw [inv_mul_cancel_left₀ hV_pos.ne'] at hS_div
    have hA_div := (hA.congr fun μ ↦ congrArg norm (hterm_eq μ)).mul_left ‖(vandermondeDet y)⁻¹‖
    exact ⟨by simpa only [div_eq_inv_mul, mul_comm] using hS_div, hA_div.congr fun μ ↦ by
      rw [← norm_mul, ← mul_assoc, inv_mul_cancel₀ hV_pos.ne', one_mul]⟩
  have hS0 := (hexp_of_le ε₀ hε₀_pos le_rfl).2
  let S : ℝ := ∑' μ : YoungDiagram, ‖c μ * ε₀ ^ μ.card‖
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ ↦ norm_nonneg _
  have hc_nonneg : 0 ≤ c μ₀ := by
    by_contra hc_lt; push Not at hc_lt
    have hneg_pos := neg_pos.mpr hc_lt
    let δ : ℝ := min ε₀ ((-c μ₀) * ε₀ ^ (μ₀.card + 1) / (2 * (S + 1)))
    have hδ_pos : 0 < δ := lt_min hε₀_pos (by positivity)
    have hδ_le : δ ≤ ε₀ := min_le_left _ _
    obtain ⟨hSδ, hAδ⟩ := hexp_of_le δ hδ_pos hδ_le
    let y : Fin (j + 1) → ℝ := fun s ↦ δ * t s
    have hy_mono : StrictMono y := fun _ _ hab ↦ mul_lt_mul_of_pos_left (ht_mono hab) hδ_pos
    have hdet_nn : 0 ≤ (collocationMatrix g y).det := by
      have htn := hg_tp y (fun s ↦ hmem_of_le δ hδ_pos hδ_le s) hy_mono
      simpa [Matrix.submatrix_id_id] using htn (rows := id) (cols := id) strictMono_id strictMono_id
    have hsum_nn : 0 ≤ ∑' μ : YoungDiagram, c μ * δ ^ μ.card := by
      rw [hSδ.tsum_eq]; exact div_nonneg hdet_nn (vandermondeDet_pos_of_strictMono hy_mono).le
    let head : YoungDiagram → ℝ := fun μ ↦ if μ = μ₀ then c μ₀ * δ ^ μ₀.card else 0
    let tail : YoungDiagram → ℝ := fun μ ↦ if μ = μ₀ then 0 else c μ * δ ^ μ.card
    have hhead_sum : Summable head := summable_of_ne_finset_zero (s := {μ₀}) fun μ hμ ↦
      ite_eq_right (Finset.mem_singleton.not.mp hμ)
    have htail_sum : Summable tail := by
      rw [show tail = (fun μ ↦ c μ * δ ^ μ.card) - head from funext fun μ ↦ by
        dsimp only [Pi.sub_apply, head, tail]; split_ifs with h <;> [subst h; skip] <;> ring]
      exact hSδ.summable.sub hhead_sum
    have htail_norm_sum : Summable (fun μ ↦ ‖tail μ‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun μ ↦ by
        dsimp only [tail]; split_ifs
        · rw [norm_zero]; exact norm_nonneg _
        · exact le_rfl) hAδ
    rw [show (∑' μ, c μ * δ ^ μ.card) = c μ₀ * δ ^ μ₀.card + ∑' μ, tail μ by
      rw [show (fun μ ↦ c μ * δ ^ μ.card) = fun μ ↦ head μ + tail μ from funext fun μ ↦ by
        dsimp only [head, tail]; split_ifs with h <;> [subst h; skip] <;> ring,
        hhead_sum.tsum_add htail_sum]
      congr 1; exact tsum_ite_eq μ₀ _] at hsum_nn
    have htail_le : ∀ μ : YoungDiagram,
        ‖tail μ‖ ≤ (δ / ε₀) ^ (μ₀.card + 1) * ‖c μ * ε₀ ^ μ.card‖ := fun μ ↦ by
      by_cases hμ : μ = μ₀
      · simp only [tail, ite_eq_left hμ, norm_zero]; positivity
      · by_cases hlt : μ.card ≤ μ₀.card
        · have hc0 : c μ = 0 := by
            by_cases hcol : μ.colLen 0 ≤ j + 1
            · rcases lt_or_eq_of_le hlt with h1 | h1 <;>
                [simp [c, hmin μ hcol (Or.inl h1)]; simp [c, hmin μ hcol (Or.inr ⟨h1, hμ⟩)]]
            · simp [c, schurEval_eq_zero_of_lt_colLen (not_le.mp hcol) t]
          simp only [tail, ite_eq_right hμ, hc0, zero_mul, norm_zero]; positivity
        · have hpow_le := pow_le_pow_of_le_one (div_nonneg hδ_pos.le hε₀_pos.le)
            ((div_le_one hε₀_pos).mpr hδ_le) (not_le.mp hlt)
          rw [show ‖tail μ‖ = (δ / ε₀) ^ μ.card * ‖c μ * ε₀ ^ μ.card‖ by
            simp only [tail, ite_eq_right hμ, norm_mul, Real.norm_eq_abs, abs_pow,
              abs_of_pos hδ_pos, abs_of_pos hε₀_pos, div_pow]; field_simp [hε₀_pos.ne']]
          exact mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
    have htsum_tail : ‖∑' μ, tail μ‖ ≤ (δ / ε₀) ^ (μ₀.card + 1) * S := by
      refine (norm_tsum_le_tsum_norm htail_norm_sum).trans ?_
      have hs' := htail_norm_sum.tsum_le_tsum htail_le (hS0.mul_left ((δ / ε₀) ^ (μ₀.card + 1)))
      rwa [tsum_mul_left] at hs'
    have hfinal : -c μ₀ ≤ (δ / ε₀ ^ (μ₀.card + 1)) * S := by
      have h1 : -c μ₀ * δ ^ μ₀.card ≤ (δ / ε₀) ^ (μ₀.card + 1) * S :=
        ((by linarith : -c μ₀ * δ ^ μ₀.card ≤ ∑' μ, tail μ).trans (Real.le_norm_self _)).trans
          htsum_tail
      rw [show (δ / ε₀) ^ (μ₀.card + 1) * S = ((δ / ε₀ ^ (μ₀.card + 1)) * S) * δ ^ μ₀.card
        by rw [div_pow, pow_succ]; ring] at h1
      exact le_of_mul_le_mul_right h1 (pow_pos hδ_pos _)
    have h1a : δ / ε₀ ^ (μ₀.card + 1) ≤ (-c μ₀) / (2 * (S + 1)) := by
      rw [div_le_div_iff₀ (pow_pos hε₀_pos _) (by positivity)]
      calc δ * (2 * (S + 1))
          ≤ ((-c μ₀) * ε₀ ^ (μ₀.card + 1) / (2 * (S + 1))) * (2 * (S + 1)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = (-c μ₀) * ε₀ ^ (μ₀.card + 1) := by field_simp [(by positivity : 2 * (S + 1) ≠ 0)]
    linarith [((mul_le_mul_of_nonneg_right h1a hS_nonneg).trans_lt (by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith :
        ((-c μ₀) / (2 * (S + 1))) * S < -c μ₀))]
  exact nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_left hc_nonneg (schurEval_pos_of_pos hμ₀ ht_pos))
    (inv_pos.mpr (partitionFactorialProd_cast_pos (j + 1) μ₀))

/-- Contiguous Wronskian minor nonnegativity: if each `f m` admits a Maclaurin power series on
`Metric.eball 0 r` (`0 < r`) and every derivative system `fun m ↦ iteratedDeriv k (f m)` is TP
on `{y : ℝ | 0 < y ∧ y ∈ Metric.eball 0 r}`, then every contiguous minor of `infiniteWronskian f`
is nonnegative. -/
theorem isTotallyNonnegRect_contiguous_infiniteWronskian_of_iteratedDeriv {n : ℕ}
    {f : Fin n → ℝ → ℝ} {r : ℝ≥0∞} (hr : 0 < r)
    (hf_ps : ∀ m : Fin n,
      ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (f m) p 0 r)
    (hf_tp : ∀ k : ℕ,
      IsTPSystemOn (fun m ↦ iteratedDeriv k (f m)) {y : ℝ | 0 < y ∧ y ∈ Metric.eball 0 r})
    (k j : ℕ) {cols : Fin j → Fin n} (hcols : StrictMono cols) :
    0 ≤ ((infiniteWronskian f).submatrix (fun s : Fin j ↦ k + s.1) cols).det := by
  let g : Fin j → ℝ → ℝ := fun c ↦ iteratedDeriv k (f (cols c))
  have hg_ps : ∀ m : Fin j,
      ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (g m) p 0 r := fun m ↦
    let ⟨p, hp⟩ := hf_ps (cols m); hasFPowerSeriesOnBall_iteratedDeriv hp k
  have hmin : ∀ μ : YoungDiagram, μ.colLen 0 ≤ j →
      μ.card < (⊥ : YoungDiagram).card ∨ (μ.card = (⊥ : YoungDiagram).card ∧ μ ≠ ⊥) →
      infinitePartitionMinor (infiniteWronskian g)ᵀ j j le_rfl le_rfl μ = 0 := fun μ _ h ↦ by
    rcases h with hlt | ⟨hcard, hne⟩
    · change μ.cells.card < (⊥ : YoungDiagram).cells.card at hlt
      rw [YoungDiagram.cells_bot, Finset.card_empty] at hlt; omega
    · exfalso; change μ.cells.card = (⊥ : YoungDiagram).cells.card at hcard
      rw [YoungDiagram.cells_bot, Finset.card_empty] at hcard
      exact hne (YoungDiagram.ext (Finset.card_eq_zero.mp hcard))
  have hnn := infinitePartitionMinor_nonneg_of_minimal_weight hr hg_ps
    (isTPSystemOn_comp_strictMono_eball hr (hf_tp k) hcols)
    (by simp : (⊥ : YoungDiagram).colLen 0 ≤ j) hmin
  have hdet_eq : infinitePartitionMinor (infiniteWronskian g)ᵀ j j le_rfl le_rfl ⊥ =
      ((infiniteWronskian f).submatrix (fun s : Fin j ↦ k + s.1) cols).det := by
    rw [infinitePartitionMinor_def, ← Matrix.det_transpose, Matrix.transpose_submatrix,
      Matrix.transpose_transpose]
    congr 1; ext s c
    simp only [Matrix.submatrix_apply, infiniteWronskian_apply, partitionColEmb_bot,
      initialRowEmb_apply, Nat.sub_self, zero_add, Fin.eta, g, iteratedDeriv_eq_iterate,
      ← Function.iterate_add_apply, add_comm k s.1]
  rwa [hdet_eq] at hnn

end SmallNodeSchurLimit

/-! ### 2. General `(m + 3) × (m + 2)` Plücker identity and full converse -/

section WronskianConverse

private theorem det_appendSingleLastCol {R : Type*} [CommRing R] {t : ℕ}
    (C : Matrix (Fin (t + 1)) (Fin t) R) (p : Fin (t + 1)) :
    (Matrix.of fun i : Fin (t + 1) ↦ Fin.snoc (C i) (if i = p then (1 : R) else 0)).det =
      (-1 : R) ^ (p.1 + t) * (C.submatrix p.succAbove id).det := by
  let M : Matrix (Fin (t + 1)) (Fin (t + 1)) R :=
    Matrix.of fun i ↦ Fin.snoc (C i) (if i = p then (1 : R) else 0)
  change M.det = _
  rw [Matrix.det_succ_column M (Fin.last t), Finset.sum_eq_single p]
  · have hsub : M.submatrix p.succAbove (Fin.last t).succAbove = C.submatrix p.succAbove id := by
      ext i j; simp [M, Fin.succAbove_last, Fin.snoc_castSucc]
    rw [hsub]; simp [M, Fin.snoc_last]
  · intro i _ hip; simp [M, Fin.snoc_last, hip]
  · intro hp; exact (hp (Finset.mem_univ p)).elim

private theorem submatrix_appendSingle_dropFirstCol {R : Type*} [CommRing R] {s : ℕ}
    (B : Matrix (Fin (s + 3)) (Fin (s + 2)) R) (p : Fin (s + 3))
    (f : Fin (s + 2) → Fin (s + 3)) (q' : Fin (s + 2)) (hiff : ∀ i, f i = p ↔ i = q') :
    (Matrix.of fun i : Fin (s + 3) ↦ Fin.snoc (B i) (if i = p then (1 : R) else 0)).submatrix
        f (0 : Fin (s + 3)).succAbove =
      Matrix.of fun i : Fin (s + 2) ↦
        Fin.snoc ((B.submatrix f Fin.succ) i) (if i = q' then (1 : R) else 0) := by
  ext i j; simp only [Matrix.submatrix_apply, Fin.zero_succAbove, Matrix.of_apply]
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · have hlast : (Fin.last (s + 1)).succ = Fin.last (s + 2) := rfl
    rw [hlast, Fin.snoc_last, Fin.snoc_last]; simp [hiff]
  · change Fin.snoc (α := fun _ ↦ R) (B (f i)) _ j'.castSucc.succ =
      Fin.snoc (α := fun _ ↦ R) (B.submatrix f Fin.succ i) _ j'.castSucc
    rw [Fin.succ_castSucc j', Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl

private theorem sign_sq_cancel {R : Type*} [CommRing R] {s a x r : R}
    (hs : s * s = 1) (h : a * (s * x) = s * r) : a * x = r := by
  calc a * x = (s * s) * (a * x) := by rw [hs, one_mul]
    _ = s * (a * (s * x)) := by ring
    _ = (s * s) * r := by rw [h]; ring
    _ = r := by rw [hs, one_mul]

private theorem det_submatrix_plucker_three_term_succ {R : Type*} [CommRing R] {m : ℕ}
    (B : Matrix (Fin (m + 3)) (Fin (m + 2)) R) (q : Fin (m + 1)) :
    (B.submatrix (fun i : Fin (m + 1) ↦ i.castSucc.succ) Fin.succ).det *
        (B.submatrix q.castSucc.succ.succAbove id).det =
      (B.submatrix Fin.castSucc id).det *
          ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det +
        (B.submatrix Fin.succ id).det *
          ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det := by
  let p : Fin (m + 3) := q.castSucc.succ
  let M : Matrix (Fin (m + 3)) (Fin (m + 3)) R :=
    Matrix.of fun i ↦ Fin.snoc (B i) (if i = p then (1 : R) else 0)
  have hDJ := Matrix.det_interiorCore_mul_det M
  have hcore : Matrix.interiorCore M =
      B.submatrix (fun i : Fin (m + 1) ↦ i.castSucc.succ) Fin.succ := by
    ext i j; simp only [Matrix.interiorCore_apply, M, Matrix.of_apply, Matrix.submatrix_apply]
    change Fin.snoc (α := fun _ ↦ R) (B i.castSucc.succ) _ j.castSucc.succ = _
    rw [Fin.succ_castSucc j, Fin.snoc_castSucc]
  have hdetM : M.det = (-1 : R) ^ (q.1 + 1 + (m + 2)) * (B.submatrix p.succAbove id).det := by
    simpa [M, p] using det_appendSingleLastCol B p
  have hTL : M.submatrix (Fin.last (m + 2)).succAbove (Fin.last (m + 2)).succAbove =
      B.submatrix Fin.castSucc id := by ext i j; simp [M, Fin.succAbove_last, Fin.snoc_castSucc]
  have hBL : M.submatrix (0 : Fin (m + 3)).succAbove (Fin.last (m + 2)).succAbove =
      B.submatrix Fin.succ id := by ext i j; simp [M, Fin.succAbove_last, Fin.snoc_castSucc]
  have hBR : (M.submatrix (0 : Fin (m + 3)).succAbove (0 : Fin (m + 3)).succAbove).det =
      (-1 : R) ^ (q.1 + (m + 1)) *
        ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det := by
    rw [show M.submatrix (0 : Fin (m + 3)).succAbove (0 : Fin (m + 3)).succAbove =
        M.submatrix Fin.succ (0 : Fin (m + 3)).succAbove from rfl,
      submatrix_appendSingle_dropFirstCol B p Fin.succ q.castSucc (fun _ ↦ by simp [p])]
    simpa using det_appendSingleLastCol (B.submatrix Fin.succ Fin.succ) q.castSucc
  have hTR : (M.submatrix (Fin.last (m + 2)).succAbove (0 : Fin (m + 3)).succAbove).det =
      (-1 : R) ^ (q.1 + 1 + (m + 1)) *
        ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det := by
    rw [show M.submatrix (Fin.last (m + 2)).succAbove (0 : Fin (m + 3)).succAbove =
        M.submatrix Fin.castSucc (0 : Fin (m + 3)).succAbove by ext i j; simp [Fin.succAbove_last],
      submatrix_appendSingle_dropFirstCol B p Fin.castSucc q.succ
        (fun _ ↦ by simp [p, Fin.ext_iff])]
    simpa using det_appendSingleLastCol (B.submatrix Fin.castSucc Fin.succ) q.succ
  rw [hcore, hdetM, hTL, hBL, hBR, hTR] at hDJ
  set σ : R := (-1 : R) ^ (q.1 + (m + 1))
  have hσ_sq : σ * σ = 1 := by dsimp [σ]; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h1 : (-1 : R) ^ (q.1 + 1 + (m + 2)) = σ := by
    dsimp [σ]
    rw [show q.1 + 1 + (m + 2) = q.1 + (m + 1) + 2 by omega, pow_add, neg_one_sq, mul_one]
  have h2 : (-1 : R) ^ (q.1 + 1 + (m + 1)) = -σ := by
    dsimp [σ]
    rw [show q.1 + 1 + (m + 1) = q.1 + (m + 1) + 1 by omega, pow_add, pow_one, mul_neg_one]
  rw [h1, h2] at hDJ
  exact sign_sq_cancel hσ_sq (by rw [hDJ]; ring)

/-- General `(m + 3) × (m + 2)` three-term Plücker identity over any commutative ring `R`,
deleting an arbitrary column `c : Fin (m + 2)` and interior row `q.castSucc.succ`. -/
theorem det_submatrix_plucker_three_term {R : Type*} [CommRing R] {m : ℕ}
    (B : Matrix (Fin (m + 3)) (Fin (m + 2)) R) (q : Fin (m + 1)) (c : Fin (m + 2)) :
    (B.submatrix (fun i : Fin (m + 1) ↦ i.castSucc.succ) c.succAbove).det *
        (B.submatrix q.castSucc.succ.succAbove id).det =
      (B.submatrix Fin.castSucc id).det *
          ((B.submatrix Fin.succ c.succAbove).submatrix q.castSucc.succAbove id).det +
        (B.submatrix Fin.succ id).det *
          ((B.submatrix Fin.castSucc c.succAbove).submatrix q.succ.succAbove id).det := by
  let f : Fin (m + 2) → Fin (m + 2) := Fin.cases c c.succAbove
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    refine Fin.cases (motive := fun x ↦ f x = f b → x = b) ?_ (fun a' ↦ ?_) a hab
    · refine Fin.cases (fun _ ↦ rfl) (fun b' h ↦ absurd h.symm (Fin.succAbove_ne c b')) b
    · refine Fin.cases (fun h ↦ absurd h (Fin.succAbove_ne c a'))
        (fun b' h ↦ congrArg Fin.succ (Fin.succAbove_right_injective h)) b
  let e : Equiv.Perm (Fin (m + 2)) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  have he_succ : e ∘ Fin.succ = c.succAbove := by ext j; simp [e, f]
  let B' : Matrix (Fin (m + 3)) (Fin (m + 2)) R := B.submatrix id e
  have hid := det_submatrix_plucker_three_term_succ B' q
  have hcol {k : ℕ} (r : Fin k → Fin (m + 3)) :
      B'.submatrix r Fin.succ = B.submatrix r c.succAbove := by
    ext i j; simp only [Matrix.submatrix_apply, B', id_eq]
    rw [← Function.comp_apply (f := e), he_succ]
  have hperm (r : Fin (m + 2) → Fin (m + 3)) :
      (B'.submatrix r id).det = ((Equiv.Perm.sign e : ℤ) : R) * (B.submatrix r id).det := by
    change ((B.submatrix r id).submatrix id e).det = _; rw [Matrix.det_permute']
  rw [hcol, show (B'.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id =
      (B.submatrix Fin.succ c.succAbove).submatrix q.castSucc.succAbove id by rw [hcol],
    show (B'.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id =
      (B.submatrix Fin.castSucc c.succAbove).submatrix q.succ.succAbove id by rw [hcol],
    hperm, hperm, hperm] at hid
  set s : R := ((Equiv.Perm.sign e : ℤ) : R)
  have hs : s * s = 1 := by
    dsimp [s]; rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  exact sign_sq_cancel hs (by rw [hid]; ring)

private theorem exists_strictMono_det_ne_zero_of_linearIndependent {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ) (hrow : LinearIndependent ℝ M.row) :
    ∃ cols : Fin k → Fin n, StrictMono cols ∧ (M.submatrix id cols).det ≠ 0 := by
  classical
  have hS_top : Submodule.span ℝ (Set.range M.col) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have hinj : Function.Injective Mᵀ.mulVecLin := LinearMap.ker_eq_bot.mp
      (LinearMap.ker_eq_bot'.mpr fun α hα ↦ funext (Fintype.linearIndependent_iff.mp hrow α (by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hα
        ext j; simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          using congrFun hα j)))
    have hrk : Mᵀ.rank = k := by
      change Module.finrank ℝ Mᵀ.mulVecLin.range = k
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
    rw [← Matrix.range_mulVecLin]; change M.rank = Module.finrank ℝ (Fin k → ℝ)
    rw [← M.rank_transpose, hrk, Module.finrank_fin_fun]
  obtain ⟨b, -, -, hspan, hli⟩ :=
    exists_linearIndepOn_extension (K := ℝ) (v := M.col) (s := ∅) (t := Set.univ)
      (linearIndepOn_empty ℝ M.col) (Set.empty_subset _)
  have hspan_top : Submodule.span ℝ (Set.range (fun x : b ↦ M.col x.1)) = ⊤ := by
    rw [show Set.range (fun x : b ↦ M.col x.1) = M.col '' b by ext y; simp]
    exact top_unique (hS_top ▸ Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦
      hj ▸ hspan ⟨j, Set.mem_univ j, rfl⟩)
  have hcard : b.toFinset.card = k := by
    have h1 := finrank_span_eq_card hli
    rw [hspan_top, finrank_top, Module.finrank_fin_fun] at h1
    simpa [Set.toFinset_card] using h1.symm
  let cols : Fin k ↪o Fin n := b.toFinset.orderEmbOfFin hcard
  refine ⟨cols, cols.strictMono, ?_⟩
  have hli_cols : LinearIndependent ℝ (M.submatrix id cols).col := by
    let g : Fin k → b := fun j ↦ ⟨cols j, Set.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ hcard j)⟩
    have hcol_eq : (M.submatrix id cols).col = (fun x : b ↦ M.col x.1) ∘ g := by ext j i; rfl
    rw [hcol_eq]; exact hli.comp g fun a b' hab ↦ cols.injective (Subtype.mk.inj hab)
  exact Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.Nonsingular.of_linearIndependent_col hli_cols)

private theorem exists_succAbove_of_strictMono_fin {m : ℕ} {cols : Fin (m + 1) → Fin (m + 2)}
    (hcols : StrictMono cols) : ∃ c : Fin (m + 2), cols = c.succAbove := by
  let S : Finset (Fin (m + 2)) := Finset.univ \ Finset.univ.image cols
  have hcard : S.card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ hcols.injective, Finset.card_fin, Finset.card_fin]; omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
  refine ⟨c, hcols.eq_of_range_eq (Fin.strictMono_succAbove c) ?_⟩
  ext x; have hmem : x ∈ S ↔ x = c := by rw [hc, Finset.mem_singleton]
  simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists] at hmem
  rw [Set.mem_range, Fin.range_succAbove]
  exact ⟨fun ⟨j, hj⟩ hxc ↦ (hmem.mpr hxc) j hj,
    fun hne ↦ by_contra fun hnot ↦ hne (hmem.mp fun j hj ↦ hnot ⟨j, hj⟩)⟩

private theorem exists_insert_strictMono_nat {m : ℕ} {rows : Fin (m + 2) → ℕ}
    (hrows : StrictMono rows) {k_miss : ℕ} (hk0 : rows 0 < k_miss)
    (hklast : k_miss < rows (Fin.last (m + 1))) (hk_not : k_miss ∉ Set.range rows) :
    ∃ (rows' : Fin (m + 3) → ℕ) (q : Fin (m + 1)),
      StrictMono rows' ∧ rows' 0 = rows 0 ∧
      rows' (Fin.last (m + 2)) = rows (Fin.last (m + 1)) ∧
      rows' ∘ q.castSucc.succ.succAbove = rows ∧
      rows' q.castSucc.succ = k_miss ∧
      (∀ i : Fin (m + 1), rows' i.castSucc.succ =
        @Fin.insertNth m (fun _ ↦ ℕ) q k_miss (fun j : Fin m ↦ rows j.castSucc.succ) i) := by
  classical
  let S : Finset ℕ := insert k_miss (Finset.univ.image rows)
  have hS_not : k_miss ∉ Finset.univ.image rows := by
    rw [Finset.mem_image]; rintro ⟨a, _, h⟩; exact hk_not ⟨a, h⟩
  have hS_card : S.card = m + 3 := by
    rw [Finset.card_insert_of_notMem hS_not, Finset.card_image_of_injective _ hrows.injective,
      Finset.card_fin]
  let emb : Fin (m + 3) ↪o ℕ := S.orderEmbOfFin hS_card
  let rows' : Fin (m + 3) → ℕ := emb
  have hmono : StrictMono rows' := emb.strictMono
  have hrange_S : ∀ x, x ∈ Set.range rows' ↔ x ∈ S := fun x ↦
    ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem S hS_card i,
      fun hx ↦ ⟨(S.orderIsoOfFin hS_card).symm ⟨x, hx⟩, by
        change ((S.orderIsoOfFin hS_card) ((S.orderIsoOfFin hS_card).symm ⟨x, hx⟩)).1 = x; simp⟩⟩
  have h0 : rows' 0 = rows 0 := by
    obtain ⟨i, hi⟩ := (hrange_S (rows 0)).mpr
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))
    have hle := hi ▸ hmono.monotone (Fin.zero_le i)
    rcases Finset.mem_insert.mp ((hrange_S (rows' 0)).mp ⟨0, rfl⟩) with hkm | himg
    · exfalso; linarith
    · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp himg
      exact le_antisymm hle (ha ▸ hrows.monotone (Fin.zero_le a))
  have hlast : rows' (Fin.last (m + 2)) = rows (Fin.last (m + 1)) := by
    obtain ⟨i, hi⟩ := (hrange_S (rows (Fin.last (m + 1)))).mpr
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hge := hi ▸ hmono.monotone (Fin.le_last i)
    rcases Finset.mem_insert.mp ((hrange_S (rows' (Fin.last (m + 2)))).mp ⟨Fin.last _, rfl⟩) with
        hkm | himg
    · exfalso; linarith
    · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp himg
      exact le_antisymm (ha ▸ hrows.monotone (Fin.le_last a)) hge
  obtain ⟨p, hp⟩ := (hrange_S k_miss).mpr (Finset.mem_insert_self _ _)
  have hp0 : p ≠ 0 := fun h ↦ by rw [h, h0] at hp; linarith
  have hpL : p ≠ Fin.last (m + 2) := fun h ↦ by rw [h, hlast] at hp; linarith
  let q : Fin (m + 1) := ⟨p.1 - 1, by
    have := Fin.val_lt_last hpL; have := Fin.pos_of_ne_zero hp0; omega⟩
  rw [show p = q.castSucc.succ from Fin.ext (by
    change p.1 = p.1 - 1 + 1; have := Fin.pos_of_ne_zero hp0; omega)] at hp
  have hcomp : rows' ∘ q.castSucc.succ.succAbove = rows := by
    refine (hmono.comp (Fin.strictMono_succAbove q.castSucc.succ)).eq_of_range_eq hrows ?_
    ext x; rw [Set.mem_range, Set.mem_range]; constructor
    · rintro ⟨j, rfl⟩
      rcases Finset.mem_insert.mp ((hrange_S _).mp ⟨_, rfl⟩) with hkm | himg
      · exact absurd hkm (hp ▸ fun heq ↦ Fin.succAbove_ne _ j (hmono.injective heq))
      · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp himg; exact ⟨a, ha⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨y, hy⟩ := (hrange_S (rows a)).mpr
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      have hyp : y ≠ q.castSucc.succ := fun heq ↦ hk_not ⟨a, by rw [← hy, heq, hp]⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hyp; exact ⟨j, hy⟩
  have hinter : ∀ i : Fin (m + 1), rows' i.castSucc.succ =
      @Fin.insertNth m (fun _ ↦ ℕ) q k_miss (fun j : Fin m ↦ rows j.castSucc.succ) i := fun i ↦ by
    rcases lt_trichotomy i q with hiq | rfl | hqi
    · have hsucc : q.castSucc.succ.succAbove i.succ = i.castSucc.succ := by
        rw [Fin.succAbove_of_castSucc_lt _ i.succ
          (show i.succ.castSucc < q.castSucc.succ by change i.1 + 1 < q.1 + 1; omega)]; rfl
      rw [← hsucc]; change (rows' ∘ q.castSucc.succ.succAbove) i.succ = _; rw [hcomp]
      conv_rhs => rw [← Fin.succAbove_castPred_of_lt q i hiq, Fin.insertNth_apply_succAbove]
      rfl
    · rw [hp, Fin.insertNth_apply_same]
    · have hsucc : q.castSucc.succ.succAbove i.castSucc = i.castSucc.succ :=
        Fin.succAbove_of_le_castSucc _ i.castSucc (by change q.1 + 1 ≤ i.1; exact hqi)
      rw [← hsucc]; change (rows' ∘ q.castSucc.succ.succAbove) i.castSucc = _; rw [hcomp]
      conv_rhs => rw [← Fin.succAbove_pred_of_lt q i hqi, Fin.insertNth_apply_succAbove]
      congr 1; ext; change i.1 = i.1 - 1 + 1; have : q.1 < i.1 := hqi; omega
  exact ⟨rows', q, hmono, h0, hlast, hcomp, hp, hinter⟩

private theorem strictMono_fin_add_sub_le {N : ℕ} {f : Fin N → ℕ} (hf : StrictMono f)
    {a b : Fin N} (hab : a ≤ b) : f a + (b.1 - a.1) ≤ f b := by
  have hind : ∀ d : ℕ, ∀ (a b : Fin N), a.1 + d = b.1 → f a + d ≤ f b := fun d ↦ by
    induction d with
    | zero => intro a b h; simp [Fin.ext (by omega : a.1 = b.1)]
    | succ d ih =>
      intro a b h; have ha1 : a.1 + 1 < N := by have := b.isLt; omega
      have h1 := hf (show a < ⟨a.1 + 1, ha1⟩ from by change a.1 < a.1 + 1; omega)
      have h2 := ih ⟨a.1 + 1, ha1⟩ b (by dsimp; omega); omega
  exact hind (b.1 - a.1) a b (Nat.add_sub_of_le hab)

private theorem linearIndependent_succAbove_insert {m : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℝ V] (q : Fin (m + 1)) (u : V) {w : Fin m → V}
    (hw : LinearIndependent ℝ w) (hu : u ∉ Submodule.span ℝ (Set.range w)) :
    LinearIndependent ℝ (q.insertNth u w) := by
  refine Fintype.linearIndependent_iff.mpr fun a ha i ↦ ?_
  rw [Fin.sum_univ_succAbove _ q] at ha
  have haq : a q = 0 := by
    by_contra hne
    have h1 : a q • u = -∑ j : Fin m, a (q.succAbove j) • w j := by
      simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
        eq_neg_of_add_eq_zero_left ha
    exact hu ((show u = (a q)⁻¹ • (-∑ j : Fin m, a (q.succAbove j) • w j) by
      rw [← h1, smul_smul, inv_mul_cancel₀ hne, one_smul]) ▸
      Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))))
  have hrest := Fintype.linearIndependent_iff.mp hw (fun j ↦ a (q.succAbove j)) (by
    simpa [haq, Fin.insertNth_apply_succAbove] using ha)
  rcases eq_or_ne i q with rfl | hiq
  · exact haq
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hiq; exact hrest j

private theorem exists_greedy_earliest_basis {m d : ℕ} {v : ℕ → Fin d → ℝ}
    {k₀ k_last : ℕ} (P : Submodule ℝ (Fin d → ℝ)) (hP_dim : Module.finrank ℝ P = m)
    (hP_span : P ≤ Submodule.span ℝ (Set.range fun k : Set.Ioo k₀ k_last ↦ v k.1)) :
    ∃ t : Fin m → ℕ, StrictMono t ∧ (∀ i : Fin m, t i ∈ Set.Ioo k₀ k_last) ∧
      LinearIndependent ℝ (v ∘ t) ∧
      (∀ (i : Fin m) (k : ℕ), k ∈ Set.Ioo k₀ k_last → k < t i →
        v k ∈ Submodule.span ℝ (Set.range fun j : Fin i.1 ↦
          v (t ⟨j.1, j.isLt.trans i.isLt⟩))) := by
  classical
  have hrec : ∀ r : ℕ, r ≤ m →
      ∃ t : Fin r → ℕ, StrictMono t ∧ (∀ i : Fin r, t i ∈ Set.Ioo k₀ k_last) ∧
        LinearIndependent ℝ (v ∘ t) ∧
        (∀ (i : Fin r) (k : ℕ), k ∈ Set.Ioo k₀ k_last → k < t i →
          v k ∈ Submodule.span ℝ (Set.range fun j : Fin i.1 ↦
            v (t ⟨j.1, j.isLt.trans i.isLt⟩))) := fun r hr ↦ by
    induction r with
    | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        linearIndependent_empty_type, fun i ↦ Fin.elim0 i⟩
    | succ r ih =>
      obtain ⟨t_prev, ht_mono, ht_mem, ht_li, ht_min⟩ := ih (Nat.le_of_succ_le hr)
      let Q : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (Set.range (v ∘ t_prev))
      have hQ_dim : Module.finrank ℝ Q = r := by rw [finrank_span_eq_card ht_li, Fintype.card_fin]
      have hnot_sub : ¬ P ≤ Q := fun hle ↦ by
        have h1 := Submodule.finrank_mono hle; rw [hP_dim, hQ_dim] at h1; omega
      have hex_k : ∃ k ∈ Set.Ioo k₀ k_last, v k ∉ Q := by
        by_contra hall; push Not at hall
        exact hnot_sub (hP_span.trans (Submodule.span_le.mpr
          (Set.range_subset_iff.mpr fun ⟨k, hk⟩ ↦ hall k hk)))
      let S : Finset ℕ := (Finset.Ioo k₀ k_last).filter fun k ↦ v k ∉ Q
      have hS_ne : S.Nonempty := let ⟨k, hk, hnk⟩ := hex_k
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk.1, hk.2⟩, hnk⟩⟩
      let k_new : ℕ := S.min' hS_ne
      have hk_new_Ioo : k_new ∈ Set.Ioo k₀ k_last :=
        Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).1
      have hk_new_notQ : v k_new ∉ Q := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
      have hk_gt : ∀ j : Fin r, t_prev j < k_new := fun j ↦ by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact hk_new_notQ (heq ▸ Submodule.subset_span ⟨j, rfl⟩)
        · have hsubQ : Submodule.span ℝ (Set.range fun l : Fin j.1 ↦
              v (t_prev ⟨l.1, l.isLt.trans j.isLt⟩)) ≤ Q :=
            Submodule.span_mono fun _ ⟨l, hl⟩ ↦ hl ▸ ⟨⟨l.1, l.isLt.trans j.isLt⟩, rfl⟩
          exact hk_new_notQ (hsubQ (ht_min j k_new hk_new_Ioo hlt))
      let t : Fin (r + 1) → ℕ := Fin.snoc t_prev k_new
      have ht'_mono : StrictMono t := fun a b hab ↦ by
        refine Fin.lastCases (fun hlt ↦ ?_) (fun b' hlt ↦ ?_) b hab
        · obtain ⟨a', rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hlt)
          simp only [t, Fin.snoc_castSucc, Fin.snoc_last]; exact hk_gt a'
        · have hba : a.1 < b'.1 := hlt
          rw [show a = (⟨a.1, hba.trans b'.isLt⟩ : Fin r).castSucc from Fin.ext rfl]
          simp only [t, Fin.snoc_castSucc]
          exact ht_mono (show (⟨a.1, hba.trans b'.isLt⟩ : Fin r) < b' from hba)
      have ht'_mem : ∀ i : Fin (r + 1), t i ∈ Set.Ioo k₀ k_last :=
        Fin.lastCases (by simpa [t] using hk_new_Ioo) (fun j ↦ by simpa [t] using ht_mem j)
      have ht'_li : LinearIndependent ℝ (v ∘ t) := by
        rw [show v ∘ t = (Fin.last r).insertNth (v k_new) (v ∘ t_prev) from
          funext (Fin.lastCases (by simp [t]) fun j ↦ by simp [t, Fin.snoc_castSucc])]
        exact linearIndependent_succAbove_insert (Fin.last r) (v k_new) ht_li hk_new_notQ
      have ht'_min : ∀ (i : Fin (r + 1)) (k : ℕ), k ∈ Set.Ioo k₀ k_last → k < t i →
          v k ∈ Submodule.span ℝ (Set.range fun j : Fin i.1 ↦
            v (t ⟨j.1, j.isLt.trans i.isLt⟩)) := fun i k hk hlt ↦ by
        refine Fin.lastCases (motive := fun x ↦ k < t x → v k ∈ Submodule.span ℝ
          (Set.range fun j : Fin x.1 ↦ v (t ⟨j.1, j.isLt.trans x.isLt⟩)))
          (fun hlt' ↦ ?_) (fun j hlt' ↦ ?_) i hlt
        · have hnot_S : k ∉ S := fun hkS ↦ (Finset.min'_le S k hkS).not_gt (by simpa [t] using hlt')
          have hkQ : v k ∈ Q := by_contra fun hnotQ ↦
            hnot_S (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk.1, hk.2⟩, hnotQ⟩)
          dsimp only [Q] at hkQ
          rwa [← show (fun j : Fin (Fin.last r).1 ↦
              v (t ⟨j.1, j.isLt.trans (Fin.last r).isLt⟩)) = v ∘ t_prev from funext fun j ↦
            congrArg v (by rw [show (⟨j.1, j.isLt.trans (Fin.last r).isLt⟩ : Fin (r + 1)) =
              (⟨j.1, j.isLt⟩ : Fin r).castSucc from rfl]; exact Fin.snoc_castSucc _ _ _)] at hkQ
        · have hmem := ht_min j k hk (by simpa [t] using hlt')
          rwa [show (fun l : Fin j.castSucc.1 ↦ v (t ⟨l.1, l.isLt.trans j.castSucc.isLt⟩)) =
              fun l : Fin j.1 ↦ v (t_prev ⟨l.1, l.isLt.trans j.isLt⟩) from funext fun l ↦
            congrArg v (by
              rw [show (⟨l.1, l.isLt.trans j.castSucc.isLt⟩ : Fin (r + 1)) =
                (⟨l.1, l.isLt.trans j.isLt⟩ : Fin r).castSucc from rfl]
              exact Fin.snoc_castSucc _ _ _)]
      exact ⟨t, ht'_mono, ht'_mem, ht'_li, ht'_min⟩
  exact hrec m le_rfl

private theorem det_changeOfBasis_interior {m : ℕ} (W : Matrix ℕ (Fin (m + 2)) ℝ)
    (rows t_ext : Fin (m + 2) → ℕ) (ht_0 : t_ext 0 = rows 0)
    (ht_last : t_ext (Fin.last (m + 1)) = rows (Fin.last (m + 1)))
    (C : Matrix (Fin m) (Fin m) ℝ)
    (hC_repr : ∀ (i : Fin m) (c : Fin (m + 2)),
      W (rows i.castSucc.succ) c = ∑ j : Fin m, C i j * W (t_ext j.castSucc.succ) c) :
    (W.submatrix rows id).det = C.det * (W.submatrix t_ext id).det := by
  let e : Fin 1 ⊕ (Fin m ⊕ Fin 1) ≃ Fin (m + 2) :=
    ((Equiv.refl (Fin 1)).sumCongr (finSumFinEquiv (m := m) (n := 1))).trans
      ((finSumFinEquiv (m := 1) (n := m + 1)).trans (finCongr (by omega)))
  let B : Matrix (Fin 1 ⊕ (Fin m ⊕ Fin 1)) (Fin 1 ⊕ (Fin m ⊕ Fin 1)) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
  let C_ext : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Matrix.reindex e e B
  have he_0 : e (Sum.inl 0) = 0 := by ext; simp [e]
  have he_mid (i : Fin m) : e (Sum.inr (Sum.inl i)) = i.castSucc.succ := by
    ext; simp [e, Fin.val_succ]
  have he_last : e (Sum.inr (Sum.inr 0)) = Fin.last (m + 1) := by ext; simp [e]
  have hC_ext_det : C_ext.det = C.det := by rw [Matrix.det_reindex_self]; simp [B]
  have hmul : C_ext * W.submatrix t_ext id = W.submatrix rows id := by
    ext a c; rw [Matrix.mul_apply, ← Equiv.sum_comp e]
    simp only [C_ext, Matrix.reindex_apply, Equiv.symm_apply_apply, Matrix.submatrix_apply, id_eq]
    obtain ⟨u, rfl⟩ := e.surjective a; rw [Equiv.symm_apply_apply]
    rcases u with u | (i | u)
    · rw [Fin.eq_zero u]; simp [B, Fintype.sum_sum_type, he_0, ht_0]
    · simp [B, Fintype.sum_sum_type, he_mid, hC_repr i]
    · rw [Fin.eq_zero u]; simp [B, Fintype.sum_sum_type, he_last, ht_last]
  rw [← hmul, Matrix.det_mul, hC_ext_det]

private theorem det_greedy_ext_nonneg_aux {n m : ℕ} {f : Fin n → ℝ → ℝ} {r : ℝ≥0∞} (hr : 0 < r)
    (hf_ps : ∀ m' : Fin n,
      ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (f m') p 0 r)
    (hf_tp : ∀ k : ℕ,
      IsTPSystemOn (fun m' ↦ iteratedDeriv k (f m')) {y : ℝ | 0 < y ∧ y ∈ Metric.eball 0 r})
    {cols : Fin (m + 2) → Fin n} (hcols : StrictMono cols) (k₀ k_last : ℕ)
    (P : Submodule ℝ (Fin (m + 2) → ℝ)) (hP_dim : Module.finrank ℝ P = m)
    (hall_Ioo : ∀ k ∈ Set.Ioo k₀ k_last, ((infiniteWronskian f).submatrix id cols) k ∈ P)
    {t : Fin m → ℕ} {t_ext : Fin (m + 2) → ℕ} (ht_ext_mono : StrictMono t_ext)
    (ht_ext_0 : t_ext 0 = k₀) (ht_ext_succ : ∀ i : Fin m, t_ext i.castSucc.succ = t i)
    (ht_ext_last : t_ext (Fin.last (m + 1)) = k_last)
    (ht_mem : ∀ i : Fin m, t i ∈ Set.Ioo k₀ k_last)
    (ht_min : ∀ (i : Fin m) (k : ℕ), k ∈ Set.Ioo k₀ k_last → k < t i →
      ((infiniteWronskian f).submatrix id cols) k ∈
        Submodule.span ℝ (Set.range fun j : Fin i.1 ↦
          ((infiniteWronskian f).submatrix id cols) (t ⟨j.1, j.isLt.trans i.isLt⟩))) :
    0 ≤ (((infiniteWronskian f).submatrix id cols).submatrix t_ext id).det := by
  let W : Matrix ℕ (Fin (m + 2)) ℝ := (infiniteWronskian f).submatrix id cols
  let v : ℕ → Fin (m + 2) → ℝ := fun k ↦ W k
  have ht_ext_le : ∀ s : Fin (m + 2) → ℕ, StrictMono s → k₀ ≤ s 0 →
      LinearIndependent ℝ (v ∘ s) → ∀ r' : Fin (m + 2), t_ext r' ≤ s r' := by
    intro s hs_mono hs0 hs_li r'
    refine Fin.cases (ht_ext_0 ▸ hs0) (Fin.lastCases ?_ fun i ↦ ?_) r'
    · rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl, ht_ext_last]
      by_contra hlt; push Not at hlt
      have h1 := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦
        hall_Ioo (s j.succ) ⟨lt_of_le_of_lt hs0 (hs_mono (Fin.succ_pos j)),
          lt_of_le_of_lt (hs_mono.monotone (Fin.le_last _)) hlt⟩))
      have h2 : Module.finrank ℝ
          (Submodule.span ℝ (Set.range fun j : Fin (m + 1) ↦ v (s j.succ))) = m + 1 := by
        have h3 := finrank_span_eq_card (hs_li.comp Fin.succ (Fin.succ_injective (m + 1)))
        rwa [Fintype.card_fin] at h3
      rw [h2, hP_dim] at h1; omega
    · rw [ht_ext_succ]; by_cases hbig : k_last ≤ s i.castSucc.succ
      · exact (ht_mem i).2.le.trans hbig
      · have hs_lt_last : s i.castSucc.succ < k_last := not_le.mp hbig
        by_contra hlt; push Not at hlt
        let u : Fin (i.1 + 1) → (Fin (m + 2) → ℝ) := fun l ↦ v (s ⟨l.1 + 1, by omega⟩)
        have hu_li : LinearIndependent ℝ u :=
          hs_li.comp (fun l : Fin (i.1 + 1) ↦ ⟨l.1 + 1, by omega⟩)
            fun _ _ hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
        let w : Fin i.1 → (Fin (m + 2) → ℝ) := fun j ↦ v (t ⟨j.1, j.isLt.trans i.isLt⟩)
        have hu_in : ∀ l : Fin (i.1 + 1), u l ∈ Submodule.span ℝ (Set.range w) := fun l ↦ by
          have hl_le : s ⟨l.1 + 1, by omega⟩ ≤ s i.castSucc.succ := hs_mono.monotone
            (show (⟨l.1 + 1, by omega⟩ : Fin (m + 2)) ≤ i.castSucc.succ by
              change l.1 + 1 ≤ i.1 + 1; omega)
          exact ht_min i (s ⟨l.1 + 1, by omega⟩)
            ⟨lt_of_le_of_lt hs0 (hs_mono (Fin.succ_pos ⟨l.1, by omega⟩)),
              lt_of_le_of_lt hl_le hs_lt_last⟩ (lt_of_le_of_lt hl_le hlt)
        have h1 := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hu_in))
        rw [finrank_span_eq_card hu_li, Fintype.card_fin] at h1
        have h2 := (finrank_span_le_card (R := ℝ) (Set.range w)).trans
          (by convert Fintype.card_range_le w; rw [Set.toFinset_card])
        rw [Fintype.card_fin] at h2; omega
  let g : Fin (m + 2) → ℝ → ℝ := fun c ↦ iteratedDeriv k₀ (f (cols c))
  have hg_ps : ∀ j : Fin (m + 2), ∃ p, HasFPowerSeriesOnBall (g j) p 0 r := fun j ↦
    let ⟨p, hp⟩ := hf_ps (cols j); hasFPowerSeriesOnBall_iteratedDeriv hp k₀
  have hshift_anti : StrictAnti fun r' : Fin (m + 2) ↦ t_ext r'.rev - k₀ := fun a b hab ↦ by
    have ha_ge := ht_ext_0 ▸ ht_ext_mono.monotone (Fin.zero_le a.rev)
    have hb_ge := ht_ext_0 ▸ ht_ext_mono.monotone (Fin.zero_le b.rev)
    have hlt := ht_ext_mono (Fin.rev_lt_rev.mpr hab)
    change t_ext b.rev - k₀ < t_ext a.rev - k₀; omega
  obtain ⟨μ₀, hμ₀_col, hμ₀_beta⟩ := YoungDiagram.exists_eq_betaNumber_of_strictAnti hshift_anti
  have ht_ext_eq_part : ∀ r' : Fin (m + 2), k₀ + partitionColEmb (m + 2) μ₀ r' = t_ext r' := by
    intro r'; rw [partitionColEmb_eq_betaNumber]
    have hidx : μ₀.betaNumber (m + 2) (m + 2 - 1 - r'.1) =
        μ₀.betaNumber (m + 2) (⟨m + 2 - 1 - r'.1, by omega⟩ : Fin (m + 2)).1 := rfl
    rw [hidx, hμ₀_beta, show (⟨m + 2 - 1 - r'.1, by omega⟩ : Fin (m + 2)).rev = r' from
      Fin.ext (by simp only [Fin.val_rev]; omega)]
    have hge := ht_ext_0 ▸ ht_ext_mono.monotone (Fin.zero_le r'); omega
  have hdet_part (ν : YoungDiagram) :
      infinitePartitionMinor (infiniteWronskian g)ᵀ (m + 2) (m + 2) le_rfl le_rfl ν =
        (W.submatrix (fun r' ↦ k₀ + partitionColEmb (m + 2) ν r') id).det := by
    rw [infinitePartitionMinor_def, ← Matrix.det_transpose, Matrix.transpose_submatrix,
      Matrix.transpose_transpose]
    congr 1; ext r' c
    simp only [Matrix.submatrix_apply, infiniteWronskian_apply, initialRowEmb_apply, Nat.sub_self,
      zero_add, Fin.eta, g, W, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply, add_comm k₀]
    rfl
  have hmin_μ : ∀ μ : YoungDiagram, μ.colLen 0 ≤ m + 2 →
      μ.card < μ₀.card ∨ (μ.card = μ₀.card ∧ μ ≠ μ₀) →
      infinitePartitionMinor (infiniteWronskian g)ᵀ (m + 2) (m + 2) le_rfl le_rfl μ = 0 := by
    intro μ hμ_col hcmp; by_contra hne0
    let s : Fin (m + 2) → ℕ := fun r' ↦ k₀ + partitionColEmb (m + 2) μ r'
    rw [hdet_part] at hne0
    have hs_li : LinearIndependent ℝ (v ∘ s) := by
      have hdet_tr : (Matrix.of (fun j r' ↦ (v ∘ s) r' j)).det ≠ 0 := by
        rwa [← show (W.submatrix s id)ᵀ = Matrix.of (fun j r' ↦ (v ∘ s) r' j) from rfl,
          Matrix.det_transpose]
      exact Matrix.linearIndependent_cols_of_det_ne_zero hdet_tr
    have hle_pt := ht_ext_le s
      (fun _ _ hab ↦ Nat.add_lt_add_left ((partitionColEmb (m + 2) μ).strictMono hab) k₀)
      (Nat.le_add_right _ _) hs_li
    have hsum_eq_card (ν : YoungDiagram) (hν : ν.colLen 0 ≤ m + 2) :
        (∑ r' : Fin (m + 2), (k₀ + partitionColEmb (m + 2) ν r')) =
          (m + 2) * k₀ + ν.card + ∑ j : Fin (m + 2), (m + 2 - 1 - j.1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
        show (∑ r' : Fin (m + 2), partitionColEmb (m + 2) ν r') =
          ∑ j : Fin (m + 2), ν.betaNumber (m + 2) j.1 from Fintype.sum_equiv Fin.revPerm _ _
            fun r' ↦ by
              rw [partitionColEmb_eq_betaNumber]; simp only [Fin.revPerm_apply, Fin.val_rev]
              congr 1; omega,
        YoungDiagram.sum_betaNumber ν hν]; ring
    have hsum_t : (∑ r' : Fin (m + 2), t_ext r') =
        (m + 2) * k₀ + μ₀.card + ∑ j : Fin (m + 2), (m + 2 - 1 - j.1) := by
      simpa only [ht_ext_eq_part] using hsum_eq_card μ₀ hμ₀_col
    have hsum_s := hsum_eq_card μ hμ_col
    have hcard_le : μ₀.card ≤ μ.card := by
      have h1 : ∑ r' : Fin (m + 2), t_ext r' ≤ ∑ r' : Fin (m + 2), s r' :=
        Finset.sum_le_sum fun r' _ ↦ hle_pt r'
      rw [hsum_t, hsum_s] at h1; omega
    rcases hcmp with hlt | ⟨hcard, hne_μ⟩; · omega
    · have hpt_eq : ∀ r' : Fin (m + 2), t_ext r' = s r' := fun r' ↦ by
        by_contra hne_r
        have hlt_sum := Finset.sum_lt_sum (fun x _ ↦ hle_pt x)
          ⟨r', Finset.mem_univ r', lt_of_le_of_ne (hle_pt r') hne_r⟩
        rw [hsum_t, hsum_s, hcard] at hlt_sum; omega
      exact hne_μ (YoungDiagram.eq_of_betaNumber_eq hμ_col hμ₀_col fun idx hidx ↦ by
        let r' : Fin (m + 2) := ⟨m + 2 - 1 - idx, by omega⟩
        have hr_eq := hpt_eq r'; dsimp only [s] at hr_eq; rw [← ht_ext_eq_part r'] at hr_eq
        simpa only [partitionColEmb_eq_betaNumber, r',
          show m + 2 - 1 - (m + 2 - 1 - idx) = idx by omega] using (by omega :
            partitionColEmb (m + 2) μ r' = partitionColEmb (m + 2) μ₀ r'))
  have hnn := infinitePartitionMinor_nonneg_of_minimal_weight hr hg_ps
    (isTPSystemOn_comp_strictMono_eball hr (hf_tp k₀) hcols) hμ₀_col hmin_μ
  rw [hdet_part] at hnn
  simpa only [W, show (fun r' ↦ k₀ + partitionColEmb (m + 2) μ₀ r') = t_ext from
    funext ht_ext_eq_part] using hnn

private theorem det_submatrix_plucker_insert_nonneg {m : ℕ} (W : Matrix ℕ (Fin (m + 2)) ℝ)
    (hW_small : ∀ {k : ℕ}, k < m + 2 → ∀ (r' : Fin k → ℕ) (c' : Fin k → Fin (m + 2)),
      StrictMono r' → StrictMono c' → 0 ≤ (W.submatrix r' c').det)
    {rows : Fin (m + 2) → ℕ} (hrows : StrictMono rows)
    (hinter_li : LinearIndependent ℝ (fun i : Fin m ↦ W (rows i.castSucc.succ)))
    {k_miss : ℕ} (hk_Ioo : k_miss ∈ Set.Ioo (rows 0) (rows (Fin.last (m + 1))))
    (hk_not_range : k_miss ∉ Set.range rows)
    (hk_not_P : W k_miss ∉ Submodule.span ℝ
      (Set.range (fun i : Fin m ↦ W (rows i.castSucc.succ))))
    (hrec : ∀ rows' : Fin (m + 2) → ℕ, StrictMono rows' →
      rows' (Fin.last (m + 1)) - rows' 0 < rows (Fin.last (m + 1)) - rows 0 →
      0 ≤ (W.submatrix rows' id).det) :
    0 ≤ (W.submatrix rows id).det := by
  let v : ℕ → Fin (m + 2) → ℝ := fun k ↦ W k
  let interiorRows : Fin m → ℕ := fun i ↦ rows i.castSucc.succ
  obtain ⟨rows', q, hrows', h0', hlast', hcomp, _, hinter⟩ :=
    exists_insert_strictMono_nat hrows hk_Ioo.1 hk_Ioo.2 hk_not_range
  let midRows : Fin (m + 1) → ℕ := fun i ↦ rows' i.castSucc.succ
  have hmid_eq : v ∘ midRows =
      @Fin.insertNth m (fun _ ↦ Fin (m + 2) → ℝ) q (v k_miss) (v ∘ interiorRows) := by
    ext i; dsimp only [Function.comp_apply, midRows]; rw [hinter i]
    rcases lt_trichotomy i q with hlt | rfl | hgt
    · rw [← Fin.succAbove_castPred_of_lt q i hlt,
        Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]; rfl
    · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · rw [← Fin.succAbove_pred_of_lt q i hgt,
        Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]; rfl
  have hmid_li : LinearIndependent ℝ (v ∘ midRows) :=
    hmid_eq ▸ linearIndependent_succAbove_insert q (v k_miss) hinter_li hk_not_P
  let M_mid : Matrix (Fin (m + 1)) (Fin (m + 2)) ℝ := W.submatrix midRows id
  obtain ⟨cols', hcols', hdet_ne⟩ :=
    exists_strictMono_det_ne_zero_of_linearIndependent M_mid hmid_li
  obtain ⟨c, hc_eq⟩ := exists_succAbove_of_strictMono_fin hcols'
  let B : Matrix (Fin (m + 3)) (Fin (m + 2)) ℝ := W.submatrix rows' id
  have hLHS_core_pos :
      0 < (B.submatrix (fun i : Fin (m + 1) ↦ i.castSucc.succ) c.succAbove).det :=
    lt_of_le_of_ne (hW_small (by omega) (rows' ∘ fun i ↦ i.castSucc.succ)
        c.succAbove (hrows'.comp (Fin.strictMono_succ.comp Fin.strictMono_castSucc))
        (Fin.strictMono_succAbove c))
      (by rw [show B.submatrix (fun i : Fin (m + 1) ↦ i.castSucc.succ) c.succAbove =
            M_mid.submatrix id c.succAbove from rfl, ← hc_eq]; exact hdet_ne.symm)
  have hLHS_rows : B.submatrix q.castSucc.succ.succAbove id = W.submatrix rows id := by
    ext i j; simp only [B, Matrix.submatrix_apply, id_eq]
    rw [← Function.comp_apply (f := rows'), hcomp]
  have hTL_nn : 0 ≤ (B.submatrix Fin.castSucc id).det := by
    have h1 := hrows' (show (Fin.last (m + 1)).castSucc < Fin.last (m + 2) by
      change m + 1 < m + 2; omega)
    have h0le := h0' ▸ hrows'.monotone (Fin.zero_le (Fin.last (m + 1)).castSucc)
    exact hrec (rows' ∘ Fin.castSucc) (hrows'.comp Fin.strictMono_castSucc) (by
      change rows' (Fin.last (m + 1)).castSucc - rows' 0 < rows (Fin.last (m + 1)) - rows 0
      rw [h0', hlast'] at *; omega)
  have hBL_nn : 0 ≤ (B.submatrix Fin.succ id).det := by
    have h1 := hrows' (Fin.succ_pos (0 : Fin (m + 2)))
    have hle_last := hlast' ▸ hrows'.monotone (Fin.le_last (0 : Fin (m + 2)).succ)
    exact hrec (rows' ∘ Fin.succ) (hrows'.comp Fin.strictMono_succ) (by
      change rows' (Fin.last (m + 2)) - rows' (0 : Fin (m + 2)).succ <
        rows (Fin.last (m + 1)) - rows 0
      rw [h0'] at h1; rw [hlast']; omega)
  have hBR_nn := hW_small (by omega) (rows' ∘ Fin.succ ∘ q.castSucc.succAbove) c.succAbove
    (hrows'.comp (Fin.strictMono_succ.comp (Fin.strictMono_succAbove q.castSucc)))
    (Fin.strictMono_succAbove c)
  have hTR_nn := hW_small (by omega) (rows' ∘ Fin.castSucc ∘ q.succ.succAbove) c.succAbove
    (hrows'.comp (Fin.strictMono_castSucc.comp (Fin.strictMono_succAbove q.succ)))
    (Fin.strictMono_succAbove c)
  have hplucker := det_submatrix_plucker_three_term B q c
  rw [hLHS_rows] at hplucker
  exact nonneg_of_mul_nonneg_right (hplucker ▸
    add_nonneg (mul_nonneg hTL_nn hBR_nn) (mul_nonneg hBL_nn hTR_nn)) hLHS_core_pos

private theorem det_submatrix_greedy_basis_nonneg {n m : ℕ} {f : Fin n → ℝ → ℝ} {r : ℝ≥0∞}
    (hr : 0 < r)
    (hf_ps : ∀ m' : Fin n,
      ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (f m') p 0 r)
    (hf_tp : ∀ k : ℕ,
      IsTPSystemOn (fun m' ↦ iteratedDeriv k (f m')) {y : ℝ | 0 < y ∧ y ∈ Metric.eball 0 r})
    {cols : Fin (m + 2) → Fin n} (hcols : StrictMono cols)
    (hW_small : ∀ {k : ℕ}, k < m + 2 →
      ∀ (r' : Fin k → ℕ) (c' : Fin k → Fin (m + 2)),
      StrictMono r' → StrictMono c' →
      0 ≤ (((infiniteWronskian f).submatrix id cols).submatrix r' c').det)
    {rows : Fin (m + 2) → ℕ} (hrows : StrictMono rows)
    (hinter_li : LinearIndependent ℝ
      (fun i : Fin m ↦ ((infiniteWronskian f).submatrix id cols) (rows i.castSucc.succ)))
    (hno_miss : ∀ k ∈ Set.Ioo (rows 0) (rows (Fin.last (m + 1))),
      k ∉ Set.range rows → ((infiniteWronskian f).submatrix id cols) k ∈
        Submodule.span ℝ (Set.range (fun i : Fin m ↦
          ((infiniteWronskian f).submatrix id cols) (rows i.castSucc.succ)))) :
    0 ≤ (((infiniteWronskian f).submatrix id cols).submatrix rows id).det := by
  let W : Matrix ℕ (Fin (m + 2)) ℝ := (infiniteWronskian f).submatrix id cols
  let v : ℕ → Fin (m + 2) → ℝ := fun k ↦ W k
  let interiorRows : Fin m → ℕ := fun i ↦ rows i.castSucc.succ
  let P : Submodule ℝ (Fin (m + 2) → ℝ) := Submodule.span ℝ (Set.range (v ∘ interiorRows))
  have hall_Ioo : ∀ k ∈ Set.Ioo (rows 0) (rows (Fin.last (m + 1))), v k ∈ P := by
    intro k hk; by_cases hkr : k ∈ Set.range rows
    · obtain ⟨s, rfl⟩ := hkr
      have hs0 : 0 < s.1 := Nat.pos_of_ne_zero fun h ↦
        lt_irrefl _ (by rw [show s = 0 from Fin.ext h] at hk; exact hk.1)
      have hslast : s.1 < m + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ s.isLt) fun h ↦ by
        rw [show s = Fin.last (m + 1) from Fin.ext h] at hk; exact lt_irrefl _ hk.2
      let i : Fin m := ⟨s.1 - 1, by omega⟩
      rw [show rows s = interiorRows i from by
        dsimp only [interiorRows, i]; congr 1; ext; change s.1 = s.1 - 1 + 1; omega]
      exact Submodule.subset_span ⟨i, rfl⟩
    · exact hno_miss k hk hkr
  have hP_dim : Module.finrank ℝ P = m := by
    have hinter_li' : LinearIndependent ℝ (v ∘ interiorRows) := hinter_li
    rw [finrank_span_eq_card hinter_li', Fintype.card_fin]
  have hP_span : P ≤ Submodule.span ℝ (Set.range fun k :
      Set.Ioo (rows 0) (rows (Fin.last (m + 1))) ↦ v k.1) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ Submodule.subset_span
      ⟨⟨interiorRows i, hrows (Fin.succ_pos _),
        hrows (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_last i))⟩, rfl⟩)
  obtain ⟨t, ht_mono, ht_mem, ht_li, ht_min⟩ := exists_greedy_earliest_basis P hP_dim hP_span
  let t_ext : Fin (m + 2) → ℕ :=
    Fin.cases (motive := fun _ ↦ ℕ) (rows 0) (Fin.snoc t (rows (Fin.last (m + 1))))
  have ht_ext_0 : t_ext 0 = rows 0 := rfl
  have ht_ext_succ : ∀ i : Fin m, t_ext i.castSucc.succ = t i := fun i ↦ by
    simp [t_ext, Fin.snoc_castSucc]
  have ht_ext_last : t_ext (Fin.last (m + 1)) = rows (Fin.last (m + 1)) := by
    conv_lhs => rw [show (Fin.last (m + 1) : Fin (m + 2)) = (Fin.last m).succ from rfl]
    dsimp only [t_ext]; rw [Fin.cases_succ, Fin.snoc_last]
  have ht_ext_mono : StrictMono t_ext := fun a b hab ↦ by
    refine Fin.cases (motive := fun x ↦ ∀ y, x < y → t_ext x < t_ext y)
      (fun y hy ↦ ?_) (fun a' y hy ↦ ?_) a b hab
    · refine Fin.cases (fun h ↦ absurd h (lt_irrefl _)) (fun y' _ ↦ ?_) y hy
      refine Fin.lastCases ?_ (fun j ↦ ?_) y'
      · rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl, ht_ext_0, ht_ext_last]
        exact hrows (Fin.succ_pos (Fin.last m))
      · simp only [t_ext, Fin.cases_zero, Fin.cases_succ, Fin.snoc_castSucc]; exact (ht_mem j).1
    · refine Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _)) (fun y' hlt ↦ ?_) y hy
      have hy'_gt : a' < y' := Fin.succ_lt_succ_iff.mp hlt
      simp only [t_ext, Fin.cases_succ]
      refine Fin.lastCases (fun _ ↦ ?_) (fun j hj ↦ ?_) y' hy'_gt
      · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hy'_gt)
        simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact (ht_mem j).2
      · have hval : a'.1 < j.1 := hj
        rw [show a' = (⟨a'.1, hval.trans j.isLt⟩ : Fin m).castSucc from Fin.ext rfl]
        simp only [Fin.snoc_castSucc]
        exact ht_mono (show (⟨a'.1, hval.trans j.isLt⟩ : Fin m) < j from hval)
  have ht_ext_nn := det_greedy_ext_nonneg_aux hr hf_ps hf_tp hcols (rows 0)
    (rows (Fin.last (m + 1))) P hP_dim hall_Ioo ht_ext_mono ht_ext_0 ht_ext_succ
    ht_ext_last ht_mem ht_min
  have hspan_t : Submodule.span ℝ (Set.range (v ∘ t)) = P :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr
      (Set.range_subset_iff.mpr fun j ↦ hall_Ioo (t j) (ht_mem j)))
      (by rw [finrank_span_eq_card ht_li, Fintype.card_fin, hP_dim])
  let bt := (Module.Basis.span ht_li).map (LinearEquiv.ofEq _ _ hspan_t)
  let C : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦
    bt.repr ⟨v (interiorRows i), Submodule.subset_span ⟨i, rfl⟩⟩ j
  have hC_repr (i : Fin m) : v (interiorRows i) = ∑ j : Fin m, C i j • v (t j) := by
    simpa [C, bt, Submodule.coe_sum, Submodule.coe_smul, Module.Basis.span_apply]
      using congrArg Subtype.val
        (bt.sum_repr ⟨v (interiorRows i), Submodule.subset_span ⟨i, rfl⟩⟩).symm
  let M_t : Matrix (Fin m) (Fin (m + 2)) ℝ := W.submatrix t id
  obtain ⟨cols_m, hcols_m, hdet_t_ne⟩ :=
    exists_strictMono_det_ne_zero_of_linearIndependent M_t ht_li
  have hdet_t_pos := lt_of_le_of_ne (hW_small (by omega) t cols_m ht_mono hcols_m) hdet_t_ne.symm
  have hinter_nn : 0 ≤ (C * M_t.submatrix id cols_m).det := by
    rw [show C * M_t.submatrix id cols_m = W.submatrix interiorRows cols_m from by
      ext i j; rw [Matrix.mul_apply]
      simpa [v, M_t] using (congrFun (hC_repr i) (cols_m j)).symm]
    exact hW_small (by omega) interiorRows cols_m
      (hrows.comp (Fin.strictMono_castSucc.comp Fin.strictMono_succ)) hcols_m
  rw [Matrix.det_mul] at hinter_nn
  rw [det_changeOfBasis_interior W rows t_ext ht_ext_0 ht_ext_last C
    fun i c ↦ by simpa [v, interiorRows, ht_ext_succ] using congrFun (hC_repr i) c]
  exact mul_nonneg (nonneg_of_mul_nonneg_left hinter_nn hdet_t_pos) ht_ext_nn

/-- Sufficient condition for infinite Wronskian total nonnegativity on
`{y : ℝ | 0 < y ∧ y ∈ Metric.eball 0 r}` (`0 < r`): if each `f m` admits a Maclaurin power series
on `Metric.eball 0 r` and every derivative system `fun m ↦ iteratedDeriv k (f m)` is totally
positive on `{y | 0 < y ∧ y ∈ Metric.eball 0 r}`, then `infiniteWronskian f` is totally
nonnegative. -/
theorem isTotallyNonnegRect_infiniteWronskian_of_iteratedDeriv {n : ℕ}
    {f : Fin n → ℝ → ℝ} {r : ℝ≥0∞} (hr : 0 < r)
    (hf_ps : ∀ m : Fin n,
      ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (f m) p 0 r)
    (hf_tp : ∀ k : ℕ,
      IsTPSystemOn (fun m ↦ iteratedDeriv k (f m)) {y : ℝ | 0 < y ∧ y ∈ Metric.eball 0 r}) :
    (infiniteWronskian f).IsTotallyNonnegRect := by
  classical
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih_sz =>
    intro rows cols hrows hcols
    rcases sz with _ | _ | m
    · simp
    · rw [show rows = fun s : Fin 1 ↦ rows 0 + s.1 from by ext s; rw [Fin.eq_zero s]; simp]
      exact isTotallyNonnegRect_contiguous_infiniteWronskian_of_iteratedDeriv hr hf_ps hf_tp
        (rows 0) 1 hcols
    · let W : Matrix ℕ (Fin (m + 2)) ℝ := (infiniteWronskian f).submatrix id cols
      have hW_small : ∀ {k : ℕ}, k < m + 2 → ∀ (r' : Fin k → ℕ) (c' : Fin k → Fin (m + 2)),
          StrictMono r' → StrictMono c' → 0 ≤ (W.submatrix r' c').det := fun hk r' c' hr' hc' ↦
        ih_sz _ hk hr' (hcols.comp hc')
      have hspan_ind : ∀ (D : ℕ) (rows : Fin (m + 2) → ℕ),
          StrictMono rows → rows (Fin.last (m + 1)) - rows 0 = D →
          0 ≤ (W.submatrix rows id).det := fun D ↦ by
        induction D using Nat.strong_induction_on with
        | ind D ih_D =>
          intro rows hrows hD
          by_cases hD_eq : D = m + 1
          · have hrows_eq : rows = fun s : Fin (m + 2) ↦ rows 0 + s.1 := by
              ext s; have h1 := strictMono_fin_add_sub_le hrows (Fin.zero_le s)
              have h2 := strictMono_fin_add_sub_le hrows (Fin.le_last s)
              simp only [Fin.val_zero, tsub_zero, Fin.val_last] at h1 h2; omega
            rw [show W.submatrix rows id =
                (infiniteWronskian f).submatrix (fun s : Fin (m + 2) ↦ rows 0 + s.1) cols from by
              ext s c; change W (rows s) (id c) = infiniteWronskian f (rows 0 + s.1) (cols c)
              rw [hrows_eq]; rfl]
            exact isTotallyNonnegRect_contiguous_infiniteWronskian_of_iteratedDeriv
              hr hf_ps hf_tp (rows 0) (m + 2) hcols
          · by_cases hinter_li :
                LinearIndependent ℝ (fun i : Fin m ↦ W (rows i.castSucc.succ))
            · by_cases hmiss : ∃ k_miss ∈ Set.Ioo (rows 0) (rows (Fin.last (m + 1))),
                  k_miss ∉ Set.range rows ∧ W k_miss ∉ Submodule.span ℝ
                    (Set.range (fun i : Fin m ↦ W (rows i.castSucc.succ)))
              · obtain ⟨k_miss, hk_Ioo, hk_not_range, hk_not_P⟩ := hmiss
                exact det_submatrix_plucker_insert_nonneg W hW_small hrows hinter_li hk_Ioo
                  hk_not_range hk_not_P fun rows' hrows' hlt ↦ ih_D _ (hD ▸ hlt) rows' hrows' rfl
              · push Not at hmiss
                exact det_submatrix_greedy_basis_nonneg hr hf_ps hf_tp hcols hW_small hrows
                  hinter_li hmiss
            · have hnot_li : ¬ LinearIndependent ℝ (W.submatrix rows id).row := fun hli ↦
                hinter_li (hli.comp (fun i : Fin m ↦ i.castSucc.succ)
                  fun _ _ hab ↦ Fin.castSucc_inj.mp (Fin.succ_inj.mp hab))
              exact (Matrix.det_eq_zero_of_not_linearIndependent_rows hnot_li).ge
      exact hspan_ind _ rows hrows rfl

/-- Characterization of infinite Wronskian total nonnegativity on
`{y : ℝ | 0 < y ∧ y ∈ Metric.eball 0 r}` (`0 < r`): if every `f m` admits a Maclaurin power series
on `Metric.eball 0 r`, then `infiniteWronskian f` is totally nonnegative if and only if every
derivative system `fun m ↦ iteratedDeriv k (f m)` is totally positive on
`{y : ℝ | 0 < y ∧ y ∈ Metric.eball 0 r}`. -/
theorem isTotallyNonnegRect_infiniteWronskian_iff_iteratedDeriv {n : ℕ}
    {f : Fin n → ℝ → ℝ} {r : ℝ≥0∞} (hr : 0 < r)
    (hf_ps : ∀ m : Fin n,
      ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (f m) p 0 r) :
    (infiniteWronskian f).IsTotallyNonnegRect ↔
      ∀ k : ℕ,
        IsTPSystemOn (fun m ↦ iteratedDeriv k (f m)) {y : ℝ | 0 < y ∧ y ∈ Metric.eball 0 r} :=
  ⟨isTPSystemOn_iteratedDeriv_of_isTotallyNonnegRect_infiniteWronskian hf_ps,
    isTotallyNonnegRect_infiniteWronskian_of_iteratedDeriv hr hf_ps⟩

/-- Bounded-interval `(0, R)` specialization of the derivative-system Wronskian equivalence for
`0 < R`. -/
theorem isTotallyNonnegRect_infiniteWronskian_iff_iteratedDeriv_Ioo {n : ℕ}
    {f : Fin n → ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf_ps : ∀ m : Fin n,
      ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (f m) p 0 (ENNReal.ofReal R)) :
    (infiniteWronskian f).IsTotallyNonnegRect ↔
      ∀ k : ℕ, IsTPSystemOn (fun m ↦ iteratedDeriv k (f m)) (Set.Ioo 0 R) := by
  have hset : {y : ℝ | 0 < y ∧ y ∈ Metric.eball 0 (ENNReal.ofReal R)} = Set.Ioo 0 R := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Metric.mem_eball, edist_zero_right,
      Real.eNorm_eq_ofReal_abs]
    exact ⟨fun ⟨h0, hR'⟩ ↦ ⟨h0, by rwa [abs_of_pos h0, ENNReal.ofReal_lt_ofReal_iff hR] at hR'⟩,
      fun ⟨h0, hR'⟩ ↦ ⟨h0, by rwa [abs_of_pos h0, ENNReal.ofReal_lt_ofReal_iff hR]⟩⟩
  rw [← hset]
  exact isTotallyNonnegRect_infiniteWronskian_iff_iteratedDeriv (ENNReal.ofReal_pos.mpr hR) hf_ps

/-- Global `(0, ∞)` specialization of the derivative-system Wronskian equivalence when every `f m`
has infinite Maclaurin convergence radius (`r = ⊤`). -/
theorem isTotallyNonnegRect_infiniteWronskian_iff_iteratedDeriv_Ioi {n : ℕ}
    {f : Fin n → ℝ → ℝ}
    (hf_ps : ∀ m : Fin n,
      ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (f m) p 0 ⊤) :
    (infiniteWronskian f).IsTotallyNonnegRect ↔
      ∀ k : ℕ, IsTPSystemOn (fun m ↦ iteratedDeriv k (f m)) (Set.Ioi 0) := by
  have hset : {y : ℝ | 0 < y ∧ y ∈ Metric.eball 0 ⊤} = Set.Ioi 0 := by ext y; simp
  rw [← hset]
  exact isTotallyNonnegRect_infiniteWronskian_iff_iteratedDeriv (by simp) hf_ps

end WronskianConverse

/-! ### 3. Center-`a` extensions, symmetric-interval scaled systems, and benchmarks -/

section CenterAAndSymmetricIntervals

private theorem hasFPowerSeriesOnBall_shift_zero {g : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {a : ℝ} {r : ℝ≥0∞}
    (hg : HasFPowerSeriesOnBall g p a r) :
    HasFPowerSeriesOnBall (fun z ↦ g (z + a)) p 0 r :=
  ⟨hg.r_le, hg.r_pos, fun hy ↦ by convert hg.hasSum hy using 2; ring⟩

private theorem isTPSystemOn_shift_iff {n : ℕ} (g : Fin n → ℝ → ℝ) (a : ℝ) (r : ℝ≥0∞) :
    IsTPSystemOn (fun m z ↦ g m (z + a)) {y : ℝ | 0 < y ∧ y ∈ Metric.eball 0 r} ↔
      IsTPSystemOn g {y : ℝ | a < y ∧ y ∈ Metric.eball a r} := by
  refine ⟨fun h x hx hmono k rows cols hrows hcols ↦ ?_,
    fun h x hx hmono k rows cols hrows hcols ↦ ?_⟩
  · have hmat : collocationMatrix (fun m z ↦ g m (z + a)) (fun i ↦ x i - a) =
        collocationMatrix g x := by ext i m; simp [collocationMatrix_apply]
    simpa only [hmat] using h (fun i ↦ x i - a) (fun i ↦ ⟨sub_pos.mpr (hx i).1, by
      simpa [Metric.mem_eball, eDist_eq_eNorm_sub] using (hx i).2⟩)
      (fun _ _ hij ↦ sub_lt_sub_right (hmono hij) a) hrows hcols
  · have hmat : collocationMatrix (fun m z ↦ g m (z + a)) x =
        collocationMatrix g (fun i ↦ x i + a) := by ext i m; simp [collocationMatrix_apply]
    simpa only [hmat] using h (fun i ↦ x i + a) (fun i ↦ ⟨lt_add_of_pos_left a (hx i).1, by
      simpa [Metric.mem_eball, eDist_eq_eNorm_sub] using (hx i).2⟩)
      (fun _ _ hij ↦ add_lt_add_left (hmono hij) a) hrows hcols

/-- Center-`a` total positivity criterion: if every `f m` admits a Taylor power series around `a`
on `Metric.eball a r` and the infinite Wronskian `W_{f, a}` is totally nonnegative, then `f` is
totally positive on `{y : ℝ | a < y ∧ y ∈ Metric.eball a r}`. -/
theorem isTPSystemOn_at_of_isTotallyNonnegRect_infiniteWronskianAt {n : ℕ}
    {f : Fin n → ℝ → ℝ} {a : ℝ} {r : ℝ≥0∞}
    (hf_ps : ∀ m : Fin n,
      ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (f m) p a r)
    (hf_tp : (infiniteWronskianAt f a).IsTotallyNonnegRect) :
    IsTPSystemOn f {y : ℝ | a < y ∧ y ∈ Metric.eball a r} := by
  have hshift_ps : ∀ m : Fin n, ∃ p, HasFPowerSeriesOnBall (fun z ↦ f m (z + a)) p 0 r :=
    fun m ↦ let ⟨p, hp⟩ := hf_ps m; ⟨p, hasFPowerSeriesOnBall_shift_zero hp⟩
  have hshift_W : infiniteWronskian (fun m z ↦ f m (z + a)) = infiniteWronskianAt f a := by
    ext k m; simp [infiniteWronskian_apply, infiniteWronskianAt_apply, iteratedDeriv_comp_add_const]
  exact (isTPSystemOn_shift_iff f a r).mp
    (isTPSystemOn_of_isTotallyNonnegRect_infiniteWronskian hshift_ps (hshift_W ▸ hf_tp))

/-- Center-`a` derivative-system Wronskian equivalence: if every `f m` admits a Taylor power
series around `a` on `Metric.eball a r` (`0 < r`), then `infiniteWronskianAt f a` is totally
nonnegative if and only if every derivative system `fun m ↦ iteratedDeriv k (f m)` is totally
positive on `{y : ℝ | a < y ∧ y ∈ Metric.eball a r}`. -/
theorem isTotallyNonnegRect_infiniteWronskianAt_iff_iteratedDeriv {n : ℕ}
    {f : Fin n → ℝ → ℝ} {a : ℝ} {r : ℝ≥0∞} (hr : 0 < r)
    (hf_ps : ∀ m : Fin n,
      ∃ p : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (f m) p a r) :
    (infiniteWronskianAt f a).IsTotallyNonnegRect ↔
      ∀ k : ℕ,
        IsTPSystemOn (fun m ↦ iteratedDeriv k (f m)) {y : ℝ | a < y ∧ y ∈ Metric.eball a r} := by
  have hshift_ps : ∀ m : Fin n, ∃ p, HasFPowerSeriesOnBall (fun z ↦ f m (z + a)) p 0 r :=
    fun m ↦ let ⟨p, hp⟩ := hf_ps m; ⟨p, hasFPowerSeriesOnBall_shift_zero hp⟩
  have hshift_W : infiniteWronskian (fun m z ↦ f m (z + a)) = infiniteWronskianAt f a := by
    ext k m; simp [infiniteWronskian_apply, infiniteWronskianAt_apply, iteratedDeriv_comp_add_const]
  rw [← hshift_W, isTotallyNonnegRect_infiniteWronskian_iff_iteratedDeriv hr hshift_ps]
  refine forall_congr' fun k ↦ ?_
  rw [show (fun m ↦ iteratedDeriv k (fun z ↦ f m (z + a))) =
    fun m z ↦ iteratedDeriv k (f m) (z + a) from
      funext fun m ↦ funext fun z ↦ by simp [iteratedDeriv_comp_add_const]]
  exact isTPSystemOn_shift_iff (fun m ↦ iteratedDeriv k (f m)) a r

/-- If `0 < a_0 < … < a_{n-1}` and `y ∈ (-R / a_{n-1}, R / a_{n-1})`, then
`a_m * y ∈ Metric.eball 0 (ENNReal.ofReal R)` for every `m : Fin n`. -/
theorem mul_mem_eball_of_mem_Ioo_div {n : ℕ} (hn : 0 < n) {R : ℝ} {a : Fin n → ℝ}
    (ha_pos : ∀ m : Fin n, 0 < a m) (ha_mono : StrictMono a)
    {y : ℝ}
    (hy : y ∈ Set.Ioo (-R / a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
      (R / a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩))
    (m : Fin n) : a m * y ∈ Metric.eball 0 (ENNReal.ofReal R) := by
  let a_last := a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have ha_last_pos : 0 < a_last := ha_pos _
  have hm_le := ha_mono.monotone (show m ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ from
    Nat.le_pred_of_lt m.isLt)
  have hy_abs : |y| < R / a_last := abs_lt.mpr ⟨by simpa only [neg_div] using hy.1, hy.2⟩
  have hR_pos : 0 < R := (div_pos_iff_of_pos_right ha_last_pos).mp ((abs_nonneg y).trans_lt hy_abs)
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_lt_ofReal_iff hR_pos, abs_mul, abs_of_pos (ha_pos m)]
  calc a m * |y| ≤ a_last * |y| := mul_le_mul_of_nonneg_right hm_le (abs_nonneg y)
    _ < a_last * (R / a_last) := mul_lt_mul_of_pos_left hy_abs ha_last_pos
    _ = R := mul_div_cancel₀ R ha_last_pos.ne'

/-- Symmetric-interval `(-R / a_{n-1}, R / a_{n-1})` initial minor expansion for a scaled analytic
system. -/
theorem initialMinor_scaledSystem_div_tsum_Ioo {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {R : ℝ}
    (hf : HasFPowerSeriesOnBall f p 0 (ENNReal.ofReal R))
    {a x : Fin n → ℝ} (ha_pos : ∀ m : Fin n, 0 < a m) (ha : StrictMono a)
    (hx_mono : StrictMono x) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (hx : ∀ k : Fin n,
      x k ∈ Set.Ioo (-R / a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
        (R / a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) :
    initialMinor (collocationMatrix (scaledSystem f a) x) j i hji hin /
        (vandermondeDet (leadingNodes a j (hji.trans hin)) *
          vandermondeDet (initialNodes x j i hji hin)) =
      ∑' μ : YoungDiagram,
        (derivPartitionProd f j μ / (partitionFactorialProd j μ : ℝ)) *
          schurEval μ (leadingNodes a j (hji.trans hin)) *
          schurEval μ (initialNodes x j i hji hin) :=
  initialMinor_scaledSystem_div_tsum hf ha hx_mono j i hji hin fun m k ↦
    mul_mem_eball_of_mem_Ioo_div hn ha_pos ha (hx k) m

/-- Symmetric-interval `(-R / a_{n-1}, R / a_{n-1})` transpose initial minor expansion for a scaled
analytic system. -/
theorem initialTransposeMinor_scaledSystem_div_tsum_Ioo {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {R : ℝ}
    (hf : HasFPowerSeriesOnBall f p 0 (ENNReal.ofReal R))
    {a x : Fin n → ℝ} (ha_pos : ∀ m : Fin n, 0 < a m) (ha : StrictMono a)
    (hx_mono : StrictMono x) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (hx : ∀ k : Fin n,
      x k ∈ Set.Ioo (-R / a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
        (R / a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) :
    initialTransposeMinor (collocationMatrix (scaledSystem f a) x) j i hji hin /
        (vandermondeDet (initialNodes a j i hji hin) *
          vandermondeDet (leadingNodes x j (hji.trans hin))) =
      ∑' μ : YoungDiagram,
        (derivPartitionProd f j μ / (partitionFactorialProd j μ : ℝ)) *
          schurEval μ (initialNodes a j i hji hin) *
          schurEval μ (leadingNodes x j (hji.trans hin)) :=
  initialTransposeMinor_scaledSystem_div_tsum hf ha hx_mono j i hji hin fun m k ↦
    mul_mem_eball_of_mem_Ioo_div hn ha_pos ha (hx k) m

/-- Symmetric-interval `(-R / a_{n-1}, R / a_{n-1})` full-matrix Cauchy-type identity for a
scaled analytic system. -/
theorem det_collocationMatrix_scaledSystem_div_tsum_Ioo {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {R : ℝ}
    (hf : HasFPowerSeriesOnBall f p 0 (ENNReal.ofReal R))
    {a x : Fin n → ℝ} (ha_pos : ∀ m : Fin n, 0 < a m) (ha : StrictMono a)
    (hx_mono : StrictMono x)
    (hx : ∀ k : Fin n,
      x k ∈ Set.Ioo (-R / a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
        (R / a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) :
    (∑' μ : YoungDiagram,
        (derivPartitionProd f n μ / (partitionFactorialProd n μ : ℝ)) *
          schurEval μ a * schurEval μ x) =
      (collocationMatrix (scaledSystem f a) x).det / (vandermondeDet a * vandermondeDet x) :=
  det_collocationMatrix_scaledSystem_div_tsum hf ha hx_mono fun m k ↦
    mul_mem_eball_of_mem_Ioo_div hn ha_pos ha (hx k) m

/-! #### Non-vacuity benchmarks -/

/-- Verification that the coefficient matrix `Matrix.of ![![1, 1], ![0, 1]]` used in
`erratum_corollary1_initialtransP_counterexample` is nonsingular (`det = 1`), confirming that
`(1 + t, t)` is a genuine basis of `P¹`. -/
theorem erratum_corollary1_basis_det_ne_zero :
    (Matrix.of ![![1, 1], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  rw [Matrix.det_fin_two]; norm_num

/-- Non-vacuity benchmark for `n = 2`, `a = ![1, 2]`, and `f(x) = Real.exp x`:
`Real.exp` has global Maclaurin series `NormedSpace.expSeries ℝ ℝ`, every derivative system of
`scaledSystem Real.exp a` is TP on `(0, ∞)` via `isTPSystemOn_Ioi_scaledSystem`, its infinite
Wronskian is totally nonnegative via `isTotallyNonnegRect_infiniteWronskian_iff_iteratedDeriv_Ioi`,
and the collocation determinant at `x = ![1, 2]` is strictly positive (`exp 5 - exp 4 > 0`). -/
theorem benchmark_exp_system_fin_two :
    let a : Fin 2 → ℝ := ![1, 2]
    let x : Fin 2 → ℝ := ![1, 2]
    HasFPowerSeriesOnBall Real.exp (NormedSpace.expSeries ℝ ℝ) 0 ⊤ ∧
      (infiniteWronskian (scaledSystem Real.exp a)).IsTotallyNonnegRect ∧
      0 < (collocationMatrix (scaledSystem Real.exp a) x).det := by
  intro a x
  have hexp_ps : HasFPowerSeriesOnBall Real.exp (NormedSpace.expSeries ℝ ℝ) 0 ⊤ :=
    Real.exp_eq_exp_ℝ ▸ NormedSpace.exp_hasFPowerSeriesOnBall
  have hscaled_ps : ∀ m : Fin 2, ∃ p, HasFPowerSeriesOnBall (scaledSystem Real.exp a m) p 0 ⊤ :=
    fun m ↦ by
      let u : ℝ →L[ℝ] ℝ := a m • ContinuousLinearMap.id ℝ ℝ
      have hcomp := (show HasFPowerSeriesOnBall Real.exp (NormedSpace.expSeries ℝ ℝ) (u 0) ⊤ by
        simpa using hexp_ps).compContinuousLinearMap
      rw [ENNReal.top_div_of_ne_top eNorm_ne_top] at hcomp
      exact ⟨_, by simpa [scaledSystem_def, Function.comp_def, u, smul_eq_mul] using hcomp⟩
  have ha_pos : ∀ m : Fin 2, 0 < a m := fun m ↦ by fin_cases m <;> norm_num [a]
  have ha_mono : StrictMono a := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [a]
  have htp_base := isTPSystemOn_Ioi_scaledSystem hexp_ps (fun k ↦ by
    rw [show iteratedDeriv k Real.exp 0 = 1 by
      simpa using congrFun (iteratedDeriv_exp_const_mul k (1 : ℝ)) 0]; exact zero_le_one)
    ha_pos ha_mono
  have htp_all : ∀ k : ℕ,
      IsTPSystemOn (fun m ↦ iteratedDeriv k (scaledSystem Real.exp a m)) (Set.Ioi 0) := by
    intro k y hy hmono r rows cols hrows hcols
    have hiter_eq (m : Fin 2) : iteratedDeriv k (scaledSystem Real.exp a m) =
        fun z ↦ (a m) ^ k * scaledSystem Real.exp a m z := by
      simp [scaledSystem_def, iteratedDeriv_exp_const_mul]
    have hsub : (collocationMatrix (fun m ↦ iteratedDeriv k (scaledSystem Real.exp a m))
          y).submatrix rows cols =
        (collocationMatrix (scaledSystem Real.exp a) y).submatrix rows cols *
          Matrix.diagonal (fun c : Fin r ↦ (a (cols c)) ^ k) := by
      ext i j; simp [Matrix.mul_diagonal, collocationMatrix_apply, hiter_eq, mul_comm]
    rw [hsub, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_nonneg (htp_base y hy hmono hrows hcols)
      (Finset.prod_nonneg fun c _ ↦ pow_nonneg (ha_pos (cols c)).le k)
  refine ⟨hexp_ps,
    (isTotallyNonnegRect_infiniteWronskian_iff_iteratedDeriv_Ioi hscaled_ps).mpr htp_all, ?_⟩
  rw [Matrix.det_fin_two]
  simp only [collocationMatrix_apply, scaledSystem_apply, a, x, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, one_mul]
  rw [← Real.exp_add, ← Real.exp_add]; norm_num

/-- Non-vacuity benchmark for `n = 2`, `a = ![1, 2]`, `x = ![1/8, 1/4]`:
`isTPSystemOn_Ioo_inv_one_sub_mul` and `det_cauchy_one_sub` hold jointly on `Set.Ioo 0 (1 / 2)`,
with explicit positive collocation determinant `32 / 63`. -/
theorem benchmark_cauchy_system_fin_two :
    let a : Fin 2 → ℝ := ![1, 2]
    let x : Fin 2 → ℝ := ![1 / 8, 1 / 4]
    let f : Fin 2 → ℝ → ℝ := fun i z ↦ (1 - a i * z)⁻¹
    IsTPSystemOn f (Set.Ioo 0 (1 / 2)) ∧
      (collocationMatrix f x).det =
        (vandermondeDet a * vandermondeDet x) / ∏ i : Fin 2, ∏ j : Fin 2, (1 - a j * x i) ∧
      (collocationMatrix f x).det = 32 / 63 ∧
      0 < (collocationMatrix f x).det := by
  intro a x f
  have htp := isTPSystemOn_Ioo_inv_one_sub_mul (n := 2) (a := a) (by decide)
    (fun m ↦ by fin_cases m <;> norm_num [a])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [a])
  rw [show a ⟨2 - 1, by decide⟩ = 2 from by simp [a]] at htp
  have hval : (collocationMatrix f x).det = 32 / 63 := by
    rw [Matrix.det_fin_two]; norm_num [f, a, x]
  refine ⟨htp, ?_, hval, by rw [hval]; norm_num⟩
  change (Matrix.of fun i j : Fin 2 ↦ (1 - a j * x i)⁻¹).det = _
  exact det_cauchy_one_sub a x fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [a, x]

end CenterAAndSymmetricIntervals

end Papers.arxiv_2601_19998
