module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the dependence of
   the zero-free region of a partition function on the external field", arXiv:2608.03687 (v2),
   https://arxiv.org/abs/2608.03687v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DistinguishedLog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_03687.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Homotopy Log-Ratio, Multilinear Cube Extension, and Consistent Logarithms

Core inductive perturbation machinery on finite Boolean cubes $\{0, 1\}^\iota$ and solid cubes
$[0, 1]^J$ used to establish zero-freeness and logarithmic ratio bounds for partition functions.

## Main declarations

* `Papers.arxiv_2608_03687.homotopyField`,
  `Papers.arxiv_2608_03687.homotopy_log_ratio_integral`,
  `Papers.arxiv_2608_03687.homotopy_exp_ratio`: linear homotopy between two Boolean-cube
  potentials, fundamental-theorem-of-calculus logarithmic derivative identity, and the resulting
  exponential ratio bound $\tau / c$ from a uniform phase lower bound $c > 0$.
* `Papers.arxiv_2608_03687.perturbation_of_dependsOnlyOn_empty`: zero-coordinate base step for
  potentials depending on the empty coordinate set.
* `Papers.arxiv_2608_03687.hybridFamily`, `Papers.arxiv_2608_03687.hybridRest`,
  `Papers.arxiv_2608_03687.hybridFamily_exp_ratio`: single-coordinate-at-a-time hybrid
  interpolation between two potential families and telescoping exponential ratio bound over an
  active index subset.
* `Papers.arxiv_2608_03687.bernsteinWeight`, `Papers.arxiv_2608_03687.boolToCube`,
  `Papers.arxiv_2608_03687.clampCube`, `Papers.arxiv_2608_03687.condCubeExt`,
  `Papers.arxiv_2608_03687.cubeEdgePath`: multilinear Bernstein extension from $\{0, 1\}^J$ to
  $[0, 1]^J$, preservation of Hamming-Lipschitz constants and coordinate supports, and affine
  single-coordinate edge variation bounds.
* `Papers.arxiv_2608_03687.solidCubeLog`, `Papers.arxiv_2608_03687.boolCubeLog`,
  `Papers.arxiv_2608_03687.boolCubeLog_norm_sub_le`,
  `Papers.arxiv_2608_03687.isHammingLipschitz_boolCubeLog`: global consistent logarithm on
  $\{0, 1\}^J$ obtained by restricting `Complex.continuousLog` on $[0, 1]^J$ and subdividing
  coordinate edges.
* `Papers.arxiv_2608_03687.condCubePartition`, `Papers.arxiv_2608_03687.projSetFun`,
  `Papers.arxiv_2608_03687.integral_bernoulliHomMeasure_exp_add_cond`: solid-cube conditional
  partition function, restriction of a $J$-dependent potential to $J \to \mathrm{Bool}$, and
  conditional expectation factorization.

## Source correspondence

* `fields.tex` (`\head 4. Proof of Theorem 1.2`, `(4.1)–(4.3)`,
  `(4.2.1)–(4.2.2)`, `(4.3.1)–(4.3.7)`, and `\head 5. Proof of Theorem 1.3`, `(5.1)`),
  `arXiv:2608.03687v2`.
-/

public section

namespace Papers.arxiv_2608_03687

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval

/-! ### Differentiability of continuous complex logarithms and linear homotopy ratio bounds -/

private lemma hasDerivAt_of_continuous_exp_eq {L G : ℝ → ℂ} {G' : ℂ} {s : ℝ}
    (hL : Continuous L) (hexp : ∀ t : ℝ, Complex.exp (L t) = G t) (hG' : HasDerivAt G G' s) :
    HasDerivAt L (G' / G s) s := by
  have hGs_ne : G s ≠ 0 := by
    rw [← hexp s]
    exact Complex.exp_ne_zero (L s)
  have hG_cont : Continuous G := by
    have hG_eq : G = fun t ↦ Complex.exp (L t) := funext fun t ↦ (hexp t).symm
    rw [hG_eq]
    exact Complex.continuous_exp.comp hL
  let q : ℝ → ℂ := fun t ↦ G t / G s
  have hq_cont : Continuous q := hG_cont.div_const (G s)
  have hq_deriv : HasDerivAt q (G' / G s) s := hG'.div_const (G s)
  have hq_s : q s = 1 := div_self hGs_ne
  have hopen : IsOpen (q ⁻¹' Complex.slitPlane) := Complex.isOpen_slitPlane.preimage hq_cont
  have hs_mem : s ∈ q ⁻¹' Complex.slitPlane := by
    simp only [Set.mem_preimage, hq_s]
    exact Complex.one_mem_slitPlane
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen s hs_mem
  let B : Set ℝ := Metric.ball s δ
  let u : ℝ → ℂ := fun t ↦ L t - (L s + Complex.log (q t))
  have hu_cont : ContinuousOn u B :=
    hL.continuousOn.sub (continuousOn_const.add (hq_cont.continuousOn.clog fun t ht ↦ hball ht))
  have hu_exp : ∀ w ∈ u '' B, Complex.exp w = 1 := by
    rintro _ ⟨t, ht, rfl⟩
    have hqt_ne : q t ≠ 0 := Complex.slitPlane_ne_zero (hball ht)
    have hGt_ne : G t ≠ 0 := by
      rw [← hexp t]
      exact Complex.exp_ne_zero (L t)
    dsimp only [u]
    rw [Complex.exp_sub, Complex.exp_add, hexp t, hexp s, Complex.exp_log hqt_ne]
    dsimp only [q]
    rw [mul_div_cancel₀ _ hGs_ne, div_self hGt_ne]
  have hsB : s ∈ B := Metric.mem_ball_self hδ
  have hu_s : u s = 0 := by
    dsimp only [u]
    rw [hq_s, Complex.log_one, add_zero, sub_self]
  have hpre : IsPreconnected (u '' B) := (convex_ball s δ).isPreconnected.image u hu_cont
  have heq_on : ∀ t ∈ B, L t = L s + Complex.log (q t) := by
    intro t ht
    have hut : u t = u s :=
      TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one hpre hu_exp ⟨t, ht, rfl⟩ ⟨s, hsB, rfl⟩
    rw [hu_s] at hut
    exact sub_eq_zero.mp hut
  have hev : L =ᶠ[nhds s] fun t ↦ L s + Complex.log (q t) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨B, Metric.ball_mem_nhds s hδ, heq_on⟩
  have hlog_deriv : HasDerivAt (fun t ↦ Complex.log (q t)) ((G' / G s) / q s) s :=
    hq_deriv.clog_real (by rw [hq_s]; exact Complex.one_mem_slitPlane)
  rw [hq_s, div_one] at hlog_deriv
  exact (hlog_deriv.const_add (L s)).congr_of_eventuallyEq hev

/-- Affine homotopy `(1 - s) φ + s φHat + base` between two complex potentials above `base`. -/
noncomputable def homotopyField {α : Type*} (φ φHat base : α → ℂ) (s : ℝ) (x : α) : ℂ :=
  ((1 - s : ℝ) : ℂ) * φ x + ((s : ℝ) : ℂ) * φHat x + base x

/-- Unapplied definitional equation for `homotopyField`. -/
theorem homotopyField_def {α : Type*} (φ φHat base : α → ℂ) :
    homotopyField φ φHat base =
      fun s x ↦ ((1 - s : ℝ) : ℂ) * φ x + ((s : ℝ) : ℂ) * φHat x + base x := by
  rfl

/-- Pointwise evaluation of `homotopyField`. -/
@[simp, grind =]
theorem homotopyField_apply {α : Type*} (φ φHat base : α → ℂ) (s : ℝ) (x : α) :
    homotopyField φ φHat base s x =
      ((1 - s : ℝ) : ℂ) * φ x + ((s : ℝ) : ℂ) * φHat x + base x := by
  rfl

theorem homotopyField_zero {α : Type*} (φ φHat base : α → ℂ) (x : α) :
    homotopyField φ φHat base 0 x = φ x + base x := by
  simp

theorem homotopyField_one {α : Type*} (φ φHat base : α → ℂ) (x : α) :
    homotopyField φ φHat base 1 x = φHat x + base x := by
  simp

/-- Convex combinations in `homotopyField` preserve Hamming-Lipschitz bounds for `s ∈ [0, 1]`. -/
theorem isHammingLipschitz_homotopyField {ι : Type*} [Fintype ι] {L₁ L₂ : ℝ}
    {φ φHat base : (ι → Bool) → ℂ} (hφ : IsHammingLipschitz L₁ φ)
    (hφHat : IsHammingLipschitz L₁ φHat) (hbase : IsHammingLipschitz L₂ base)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsHammingLipschitz (L₁ + L₂) (homotopyField φ φHat base s) := by
  have hconv := hφ.convex_comb hφHat hs.1 hs.2
  have heq : (fun x ↦ (1 - s) • φ x + s • φHat x + base x) = homotopyField φ φHat base s := by
    ext x
    simp [homotopyField, Complex.real_smul]
  rw [← heq]
  exact hconv.add hbase

/-- `homotopyField` preserves coordinate support `DependsOnlyOn`. -/
theorem dependsOnlyOn_homotopyField {ι α : Type*} {J : Set ι} {φ φHat base : (ι → α) → ℂ}
    (hφ : DependsOnlyOn φ J) (hφHat : DependsOnlyOn φHat J) (hbase : DependsOnlyOn base J)
    (s : ℝ) : DependsOnlyOn (homotopyField φ φHat base s) J := by
  rw [dependsOnlyOn_iff]
  intro x y hxy
  simp only [homotopyField_apply, hφ.eq_of_eqOn hxy, hφHat.eq_of_eqOn hxy, hbase.eq_of_eqOn hxy]

private lemma hasDerivAt_integral_cexp_homotopyField {ι : Type*} [Finite ι] (p : unitInterval)
    (φ φHat base : (ι → Bool) → ℂ) (s : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ x, Complex.exp (homotopyField φ φHat base t x) ∂bernoulliHomMeasure ι p)
      (∫ x, (φHat x - φ x) * Complex.exp (homotopyField φ φHat base s x)
        ∂bernoulliHomMeasure ι p) s := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype (ι → Bool) := Fintype.ofFinite (ι → Bool)
  let w : (ι → Bool) → ℝ := fun x ↦
    ∏ j : ι, (p : ℝ) ^ (x j).toNat * (1 - (p : ℝ)) ^ (1 - (x j).toNat)
  have hZ_eq : (fun t : ℝ ↦
      ∫ x, Complex.exp (homotopyField φ φHat base t x) ∂bernoulliHomMeasure ι p) =
      fun t : ℝ ↦ ∑ x : ι → Bool, (w x : ℂ) * Complex.exp (homotopyField φ φHat base t x) := by
    ext t
    rw [integral_bernoulliHomMeasure_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [w, Complex.real_smul]
  have hZ'_eq : ∫ x, (φHat x - φ x) * Complex.exp (homotopyField φ φHat base s x)
        ∂bernoulliHomMeasure ι p =
      ∑ x : ι → Bool,
        (w x : ℂ) * ((φHat x - φ x) * Complex.exp (homotopyField φ φHat base s x)) := by
    rw [integral_bernoulliHomMeasure_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [w, Complex.real_smul]
  rw [hZ_eq, hZ'_eq]
  refine HasDerivAt.fun_sum fun x _ ↦ ?_
  have hlin : HasDerivAt (fun t : ℝ ↦ homotopyField φ φHat base t x) (φHat x - φ x) s := by
    have haff : HasDerivAt (fun t : ℝ ↦ (φ x + base x) + (t : ℂ) * (φHat x - φ x))
        (φHat x - φ x) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.mul_const (φHat x - φ x)).const_add
        (φ x + base x)
    refine haff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [homotopyField]
    push_cast
    ring
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (homotopyField φ φHat base t x))
      ((φHat x - φ x) * Complex.exp (homotopyField φ φHat base s x)) s := by
    simpa [mul_comm] using hlin.cexp
  exact hexp.const_mul (w x : ℂ)

/-- Fundamental-theorem-of-calculus logarithmic ratio identity along the linear homotopy
`homotopyField φ φHat base`: when a uniform phase lower bound with constant `c > 0` holds on
`[0, 1]`, there exists a continuous logarithm `L` on `[0, 1]` whose increment equals the integral
of the logarithmic derivative and has norm at most `τ / c`. -/
theorem homotopy_log_ratio_integral {ι : Type*} [Finite ι] (p : unitInterval)
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) {φ φHat base : (ι → Bool) → ℂ}
    (hdiff : ∀ x : ι → Bool, ‖φHat x - φ x‖ ≤ τ)
    (hphase : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      c * ∫ x, ‖Complex.exp (homotopyField φ φHat base s x)‖ ∂bernoulliHomMeasure ι p ≤
        ‖∫ x, Complex.exp (homotopyField φ φHat base s x) ∂bernoulliHomMeasure ι p‖) :
    ∃ L : ℝ → ℂ, Continuous L ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        Complex.exp (L s) =
          ∫ x, Complex.exp (homotopyField φ φHat base s x) ∂bernoulliHomMeasure ι p) ∧
      L 1 - L 0 =
        ∫ s in (0 : ℝ)..1,
          (∫ x, (φHat x - φ x) * Complex.exp (homotopyField φ φHat base s x)
              ∂bernoulliHomMeasure ι p) /
            (∫ x, Complex.exp (homotopyField φ φHat base s x) ∂bernoulliHomMeasure ι p) ∧
      ‖L 1 - L 0‖ ≤ τ / c := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype (ι → Bool) := Fintype.ofFinite (ι → Bool)
  let Z : ℝ → ℂ := fun s ↦
    ∫ x, Complex.exp (homotopyField φ φHat base s x) ∂bernoulliHomMeasure ι p
  let Z' : ℝ → ℂ := fun s ↦
    ∫ x, (φHat x - φ x) * Complex.exp (homotopyField φ φHat base s x) ∂bernoulliHomMeasure ι p
  have hZ_deriv : ∀ s : ℝ, HasDerivAt Z (Z' s) s :=
    hasDerivAt_integral_cexp_homotopyField p φ φHat base
  have hZ_cont : Continuous Z := continuous_iff_continuousAt.mpr fun s ↦
    (hZ_deriv s).continuousAt
  have hZ'_cont : Continuous Z' := by
    let w : (ι → Bool) → ℝ := fun x ↦
      ∏ j : ι, (p : ℝ) ^ (x j).toNat * (1 - (p : ℝ)) ^ (1 - (x j).toNat)
    have hZ'_eq : Z' = fun s : ℝ ↦ ∑ x : ι → Bool,
        (w x : ℂ) * ((φHat x - φ x) * Complex.exp (homotopyField φ φHat base s x)) := by
      ext s
      dsimp only [Z']
      rw [integral_bernoulliHomMeasure_tsum, tsum_fintype]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [w, Complex.real_smul]
    rw [hZ'_eq]
    refine continuous_finsetSum Finset.univ fun x _ ↦ ?_
    refine continuous_const.mul (continuous_const.mul (Complex.continuous_exp.comp ?_))
    dsimp only [homotopyField]
    exact (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)).add continuous_const
  have hZ_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, Z s ≠ 0 := fun s hs ↦
    norm_pos_iff.mp <| lt_of_lt_of_le
      (mul_pos hc (integral_bernoulliHomMeasure_norm_cexp_pos p (homotopyField φ φHat base s)))
      (hphase s hs)
  let clamp01 : ℝ → ℝ := fun s ↦ max 0 (min 1 s)
  have hclamp_cont : Continuous clamp01 :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, clamp01 s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 s)⟩
  have hclamp_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, clamp01 s = s := fun s hs ↦ by
    simp [clamp01, min_eq_right hs.2, max_eq_right hs.1]
  let G : ℝ → ℂ := fun s ↦ Z (clamp01 s)
  have hG_cont : Continuous G := hZ_cont.comp hclamp_cont
  have hG_ne : ∀ s : ℝ, G s ≠ 0 := fun s ↦ hZ_ne (clamp01 s) (hclamp_mem s)
  let L : ℝ → ℂ := PaperLib.Complex.continuousLog G
  have hL_cont : Continuous L := PaperLib.Complex.continuous_continuousLog hG_cont hG_ne
  have hL_exp : ∀ s : ℝ, Complex.exp (L s) = G s :=
    PaperLib.Complex.exp_continuousLog hG_cont hG_ne
  have hL_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt L (Z' s / Z s) s := by
    intro s hs
    have hevG : G =ᶠ[nhds s] Z := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      exact congrArg Z (hclamp_eq t ⟨ht.1.le, ht.2.le⟩)
    have hGs_eq : G s = Z s := congrArg Z (hclamp_eq s ⟨hs.1.le, hs.2.le⟩)
    rw [← hGs_eq]
    exact hasDerivAt_of_continuous_exp_eq hL_cont hL_exp ((hZ_deriv s).congr_of_eventuallyEq hevG)
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hquot_contOn : ContinuousOn (fun s ↦ Z' s / Z s) (Set.Icc (0 : ℝ) 1) :=
    hZ'_cont.continuousOn.div hZ_cont.continuousOn hZ_ne
  have hint : IntervalIntegrable (fun s ↦ Z' s / Z s) volume 0 1 := by
    have hquot_uIcc : ContinuousOn (fun s ↦ Z' s / Z s) (Set.uIcc (0 : ℝ) 1) := by
      rwa [Set.uIcc_of_le h01]
    exact hquot_uIcc.intervalIntegrable
  have hftc : ∫ s in (0 : ℝ)..1, Z' s / Z s = L 1 - L 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h01 hL_cont.continuousOn hL_deriv hint
  have hquot_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖Z' s / Z s‖ ≤ τ / c := by
    intro s hs
    let E_norm : ℝ :=
      ∫ x, ‖Complex.exp (homotopyField φ φHat base s x)‖ ∂bernoulliHomMeasure ι p
    have hE_pos : 0 < E_norm :=
      integral_bernoulliHomMeasure_norm_cexp_pos p (homotopyField φ φHat base s)
    have hZ'_le : ‖Z' s‖ ≤ τ * E_norm := by
      calc ‖Z' s‖
          ≤ ∫ x, ‖(φHat x - φ x) * Complex.exp (homotopyField φ φHat base s x)‖
              ∂bernoulliHomMeasure ι p := norm_integral_le_integral_norm _
        _ ≤ ∫ x, τ * ‖Complex.exp (homotopyField φ φHat base s x)‖
              ∂bernoulliHomMeasure ι p :=
            integral_mono Integrable.of_finite Integrable.of_finite fun x ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hdiff x) (norm_nonneg _)
        _ = τ * E_norm := integral_const_mul τ _
    calc ‖Z' s / Z s‖
        = ‖Z' s‖ / ‖Z s‖ := norm_div (Z' s) (Z s)
      _ ≤ (τ * E_norm) / (c * E_norm) :=
          div_le_div₀ (mul_nonneg hτ hE_pos.le) hZ'_le (mul_pos hc hE_pos) (hphase s hs)
      _ = τ / c := mul_div_mul_right τ c hE_pos.ne'
  have hnorm_le : ‖L 1 - L 0‖ ≤ τ / c := by
    rw [← hftc]
    have hbound_uIoc : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖Z' s / Z s‖ ≤ τ / c := by
      rw [Set.uIoc_of_le h01]
      exact fun s hs ↦ hquot_bound s (Set.Ioc_subset_Icc_self hs)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound_uIoc
  exact ⟨L, hL_cont, fun s hs ↦ (hL_exp s).trans (congrArg Z (hclamp_eq s hs)),
    hftc.symm, hnorm_le⟩

/-- Exponential ratio bound between `φ + base` and `φHat + base` from a uniform phase lower bound
with constant `c > 0` along the linear homotopy `[0, 1]`. -/
theorem homotopy_exp_ratio {ι : Type*} [Finite ι] (p : unitInterval)
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) {φ φHat base : (ι → Bool) → ℂ}
    (hdiff : ∀ x : ι → Bool, ‖φHat x - φ x‖ ≤ τ)
    (hphase : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      c * ∫ x, ‖Complex.exp (homotopyField φ φHat base s x)‖ ∂bernoulliHomMeasure ι p ≤
        ‖∫ x, Complex.exp (homotopyField φ φHat base s x) ∂bernoulliHomMeasure ι p‖) :
    ∫ x, Complex.exp (φ x + base x) ∂bernoulliHomMeasure ι p ≠ 0 ∧
      ∫ x, Complex.exp (φHat x + base x) ∂bernoulliHomMeasure ι p ≠ 0 ∧
      ∃ α : ℂ, ‖α‖ ≤ τ / c ∧
        (∫ x, Complex.exp (φHat x + base x) ∂bernoulliHomMeasure ι p) /
          (∫ x, Complex.exp (φ x + base x) ∂bernoulliHomMeasure ι p) = Complex.exp α := by
  obtain ⟨L, -, hL_exp, -, hnorm⟩ :=
    homotopy_log_ratio_integral p hc hτ hdiff hphase
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hZ0 : Complex.exp (L 0) =
      ∫ x, Complex.exp (φ x + base x) ∂bernoulliHomMeasure ι p := by
    simpa [homotopyField_zero] using hL_exp 0 h0_mem
  have hZ1 : Complex.exp (L 1) =
      ∫ x, Complex.exp (φHat x + base x) ∂bernoulliHomMeasure ι p := by
    simpa [homotopyField_one] using hL_exp 1 h1_mem
  have hZ0_ne : ∫ x, Complex.exp (φ x + base x) ∂bernoulliHomMeasure ι p ≠ 0 := by
    rw [← hZ0]
    exact Complex.exp_ne_zero (L 0)
  have hZ1_ne : ∫ x, Complex.exp (φHat x + base x) ∂bernoulliHomMeasure ι p ≠ 0 := by
    rw [← hZ1]
    exact Complex.exp_ne_zero (L 1)
  refine ⟨hZ0_ne, hZ1_ne, L 1 - L 0, hnorm, ?_⟩
  rw [← hZ1, ← hZ0, ← Complex.exp_sub]

/-- Empty-support perturbation step: when `φ` and `φHat` depend on no coordinates (`∅`), they are
constant on the Boolean cube, so adding them multiplies a nonzero base expectation by nonzero
exponentials whose ratio has log-norm at most `τ`. -/
theorem perturbation_of_dependsOnlyOn_empty {ι : Type*} (p : unitInterval) {τ : ℝ}
    {φ φHat base : (ι → Bool) → ℂ} (hφ : DependsOnlyOn φ ∅) (hφHat : DependsOnlyOn φHat ∅)
    (hdiff : ∀ x : ι → Bool, ‖φHat x - φ x‖ ≤ τ)
    (hbase_ne : ∫ x, Complex.exp (base x) ∂bernoulliHomMeasure ι p ≠ 0) :
    ∫ x, Complex.exp (φ x + base x) ∂bernoulliHomMeasure ι p ≠ 0 ∧
      ∫ x, Complex.exp (φHat x + base x) ∂bernoulliHomMeasure ι p ≠ 0 ∧
      ∃ α : ℂ, ‖α‖ ≤ τ ∧
        (∫ x, Complex.exp (φHat x + base x) ∂bernoulliHomMeasure ι p) /
          (∫ x, Complex.exp (φ x + base x) ∂bernoulliHomMeasure ι p) = Complex.exp α := by
  let x₀ : ι → Bool := fun _ ↦ false
  have hφ_eq : ∀ x : ι → Bool, φ x = φ x₀ :=
    fun x ↦ hφ.eq_of_eqOn fun _ hj ↦ absurd hj (Set.notMem_empty _)
  have hφHat_eq : ∀ x : ι → Bool, φHat x = φHat x₀ :=
    fun x ↦ hφHat.eq_of_eqOn fun _ hj ↦ absurd hj (Set.notMem_empty _)
  have hint_φ : ∫ x, Complex.exp (φ x + base x) ∂bernoulliHomMeasure ι p =
      Complex.exp (φ x₀) * ∫ x, Complex.exp (base x) ∂bernoulliHomMeasure ι p := by
    have hcongr : (fun x ↦ Complex.exp (φ x + base x)) =
        fun x ↦ Complex.exp (φ x₀) * Complex.exp (base x) := by
      ext x
      rw [hφ_eq x, Complex.exp_add]
    rw [hcongr, integral_const_mul]
  have hint_φHat : ∫ x, Complex.exp (φHat x + base x) ∂bernoulliHomMeasure ι p =
      Complex.exp (φHat x₀) * ∫ x, Complex.exp (base x) ∂bernoulliHomMeasure ι p := by
    have hcongr : (fun x ↦ Complex.exp (φHat x + base x)) =
        fun x ↦ Complex.exp (φHat x₀) * Complex.exp (base x) := by
      ext x
      rw [hφHat_eq x, Complex.exp_add]
    rw [hcongr, integral_const_mul]
  rw [hint_φ, hint_φHat]
  refine ⟨mul_ne_zero (Complex.exp_ne_zero _) hbase_ne,
    mul_ne_zero (Complex.exp_ne_zero _) hbase_ne, φHat x₀ - φ x₀, hdiff x₀, ?_⟩
  rw [mul_div_mul_right _ _ hbase_ne, ← Complex.exp_sub]

/-! ### Telescoping hybrid replacement over a finite family of potentials -/

/-- Hybrid interpolation family replacing `φ₀ i` by `φ₁ i` for indices `(i : ℕ) < k`. -/
def hybridFamily {Ω : Type*} {m : ℕ} (φ₀ φ₁ : Fin m → Ω → ℂ) (k : ℕ) (i : Fin m) (x : Ω) : ℂ :=
  if (i : ℕ) < k then φ₁ i x else φ₀ i x

/-- Unapplied definitional equation for `hybridFamily`. -/
theorem hybridFamily_def {Ω : Type*} {m : ℕ} (φ₀ φ₁ : Fin m → Ω → ℂ) :
    hybridFamily φ₀ φ₁ = fun (k : ℕ) (i : Fin m) (x : Ω) ↦
      if (i : ℕ) < k then φ₁ i x else φ₀ i x := by
  rfl

/-- Pointwise evaluation of `hybridFamily`. -/
@[simp, grind =]
theorem hybridFamily_apply {Ω : Type*} {m : ℕ} (φ₀ φ₁ : Fin m → Ω → ℂ) (k : ℕ) (i : Fin m)
    (x : Ω) : hybridFamily φ₀ φ₁ k i x = if (i : ℕ) < k then φ₁ i x else φ₀ i x := by
  rfl

@[simp]
theorem hybridFamily_zero {Ω : Type*} {m : ℕ} (φ₀ φ₁ : Fin m → Ω → ℂ) :
    hybridFamily φ₀ φ₁ 0 = φ₀ := by
  ext i x
  simp [hybridFamily]

@[simp]
theorem hybridFamily_self {Ω : Type*} {m : ℕ} (φ₀ φ₁ : Fin m → Ω → ℂ) :
    hybridFamily φ₀ φ₁ m = φ₁ := by
  ext i x
  simp [hybridFamily, i.isLt]

/-- If `φ₀` and `φ₁` agree at `⟨k, hk⟩`, step `k + 1` of `hybridFamily` equals step `k`. -/
theorem hybridFamily_succ_of_eq {Ω : Type*} {m : ℕ} {φ₀ φ₁ : Fin m → Ω → ℂ} {k : ℕ}
    (hk : k < m) (heq : φ₀ ⟨k, hk⟩ = φ₁ ⟨k, hk⟩) :
    hybridFamily φ₀ φ₁ (k + 1) = hybridFamily φ₀ φ₁ k := by
  ext i x
  simp only [hybridFamily_apply]
  by_cases hik : (i : ℕ) = k
  · have hi_eq : i = ⟨k, hk⟩ := Fin.ext hik
    subst hi_eq
    have hval := congrFun heq x
    simp [hval]
  · have hlt_iff : (i : ℕ) < k + 1 ↔ (i : ℕ) < k := by omega
    simp [hlt_iff]

/-- Background family of the remaining `n` potentials at step `i₀ : Fin (n + 1)` of a hybrid
replacement. -/
def hybridRest {Ω : Type*} {n : ℕ} (φ₀ φ₁ : Fin (n + 1) → Ω → ℂ) (i₀ : Fin (n + 1))
    (r : Fin n) (x : Ω) : ℂ :=
  hybridFamily φ₀ φ₁ (i₀ : ℕ) (i₀.succAbove r) x

/-- Unapplied definitional equation for `hybridRest`. -/
theorem hybridRest_def {Ω : Type*} {n : ℕ} (φ₀ φ₁ : Fin (n + 1) → Ω → ℂ) (i₀ : Fin (n + 1)) :
    hybridRest φ₀ φ₁ i₀ = fun r x ↦ hybridFamily φ₀ φ₁ (i₀ : ℕ) (i₀.succAbove r) x := by
  rfl

/-- Pointwise evaluation of `hybridRest`. -/
@[simp, grind =]
theorem hybridRest_apply {Ω : Type*} {n : ℕ} (φ₀ φ₁ : Fin (n + 1) → Ω → ℂ) (i₀ : Fin (n + 1))
    (r : Fin n) (x : Ω) :
    hybridRest φ₀ φ₁ i₀ r x = hybridFamily φ₀ φ₁ (i₀ : ℕ) (i₀.succAbove r) x := by
  rfl

/-- Decomposition of the sum at step `i₀` into `φ₀ i₀` plus `hybridRest`. -/
theorem sum_hybridFamily_eq_add_hybridRest {Ω : Type*} {n : ℕ}
    (φ₀ φ₁ : Fin (n + 1) → Ω → ℂ) (i₀ : Fin (n + 1)) (x : Ω) :
    ∑ j : Fin (n + 1), hybridFamily φ₀ φ₁ (i₀ : ℕ) j x =
      φ₀ i₀ x + ∑ r : Fin n, hybridRest φ₀ φ₁ i₀ r x := by
  rw [Fin.sum_univ_succAbove _ i₀]
  simp [hybridFamily, hybridRest]

/-- Decomposition of the sum at step `i₀ + 1` into `φ₁ i₀` plus the same `hybridRest`. -/
theorem sum_hybridFamily_succ_eq_add_hybridRest {Ω : Type*} {n : ℕ}
    (φ₀ φ₁ : Fin (n + 1) → Ω → ℂ) (i₀ : Fin (n + 1)) (x : Ω) :
    ∑ j : Fin (n + 1), hybridFamily φ₀ φ₁ ((i₀ : ℕ) + 1) j x =
      φ₁ i₀ x + ∑ r : Fin n, hybridRest φ₀ φ₁ i₀ r x := by
  rw [Fin.sum_univ_succAbove _ i₀]
  congr 1
  · simp [hybridFamily]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hne : ((i₀.succAbove r : Fin (n + 1)) : ℕ) ≠ (i₀ : ℕ) :=
      fun h ↦ Fin.succAbove_ne i₀ r (Fin.ext h)
    have hlt_iff : ((i₀.succAbove r : Fin (n + 1)) : ℕ) < (i₀ : ℕ) + 1 ↔
        ((i₀.succAbove r : Fin (n + 1)) : ℕ) < (i₀ : ℕ) := by
      omega
    simp [hybridFamily, hybridRest, hlt_iff]

/-- Each entry of `hybridRest` inherits the Hamming-Lipschitz constant of the corresponding pair
`(φ₀ j, φ₁ j)`. -/
theorem isHammingLipschitz_hybridRest {ι : Type*} [Fintype ι] {n : ℕ} {L : Fin (n + 1) → ℝ}
    {φ₀ φ₁ : Fin (n + 1) → (ι → Bool) → ℂ} (i₀ : Fin (n + 1)) (r : Fin n)
    (h₀ : IsHammingLipschitz (L (i₀.succAbove r)) (φ₀ (i₀.succAbove r)))
    (h₁ : IsHammingLipschitz (L (i₀.succAbove r)) (φ₁ (i₀.succAbove r))) :
    IsHammingLipschitz (L (i₀.succAbove r)) (hybridRest φ₀ φ₁ i₀ r) := by
  by_cases hlt : ((i₀.succAbove r : Fin (n + 1)) : ℕ) < (i₀ : ℕ)
  · have heq : hybridRest φ₀ φ₁ i₀ r = φ₁ (i₀.succAbove r) := by
      ext x
      simp [hybridRest, hybridFamily, hlt]
    rwa [heq]
  · have heq : hybridRest φ₀ φ₁ i₀ r = φ₀ (i₀.succAbove r) := by
      ext x
      simp [hybridRest, hybridFamily, hlt]
    rwa [heq]

/-- Each entry of `hybridRest` inherits coordinate support `DependsOnlyOn` from `(φ₀ j, φ₁ j)`. -/
theorem dependsOnlyOn_hybridRest {ι α : Type*} {n : ℕ} {K : Fin (n + 1) → Set ι}
    {φ₀ φ₁ : Fin (n + 1) → (ι → α) → ℂ} (i₀ : Fin (n + 1)) (r : Fin n)
    (h₀ : DependsOnlyOn (φ₀ (i₀.succAbove r)) (K (i₀.succAbove r)))
    (h₁ : DependsOnlyOn (φ₁ (i₀.succAbove r)) (K (i₀.succAbove r))) :
    DependsOnlyOn (hybridRest φ₀ φ₁ i₀ r) (K (i₀.succAbove r)) := by
  by_cases hlt : ((i₀.succAbove r : Fin (n + 1)) : ℕ) < (i₀ : ℕ)
  · have heq : hybridRest φ₀ φ₁ i₀ r = φ₁ (i₀.succAbove r) := by
      ext x
      simp [hybridRest, hybridFamily, hlt]
    rwa [heq]
  · have heq : hybridRest φ₀ φ₁ i₀ r = φ₀ (i₀.succAbove r) := by
      ext x
      simp [hybridRest, hybridFamily, hlt]
    rwa [heq]

/-- Telescoping hybrid replacement lemma: if `φ₀` and `φ₁` agree outside `S`, the initial
expectation is nonzero, and each single-index replacement for `i ∈ S` changes the expectation by
`Complex.exp α_i` with `‖α_i‖ ≤ B i`, then both endpoint expectations are nonzero and their ratio
is `Complex.exp α` for some `α : ℂ` with `‖α‖ ≤ ∑ i ∈ S, B i`. -/
theorem hybridFamily_exp_ratio {Ω : Type*} {m : ℕ} (E : (Fin m → Ω → ℂ) → ℂ)
    {φ₀ φ₁ : Fin m → Ω → ℂ} (S : Finset (Fin m)) (B : Fin m → ℝ)
    (hE0 : E φ₀ ≠ 0)
    (hoff : ∀ i : Fin m, i ∉ S → φ₀ i = φ₁ i)
    (hstep : ∀ i ∈ S, ∃ α : ℂ, ‖α‖ ≤ B i ∧
      E (hybridFamily φ₀ φ₁ ((i : ℕ) + 1)) / E (hybridFamily φ₀ φ₁ (i : ℕ)) = Complex.exp α) :
    E φ₁ ≠ 0 ∧ ∃ α : ℂ, ‖α‖ ≤ ∑ i ∈ S, B i ∧ E φ₁ / E φ₀ = Complex.exp α := by
  suffices hrec : ∀ k ≤ m, E (hybridFamily φ₀ φ₁ k) ≠ 0 ∧
      ∃ α : ℂ, ‖α‖ ≤ ∑ i ∈ S.filter (fun i : Fin m ↦ (i : ℕ) < k), B i ∧
        E (hybridFamily φ₀ φ₁ k) / E φ₀ = Complex.exp α by
    obtain ⟨hne, α, hα, hdiv⟩ := hrec m le_rfl
    rw [hybridFamily_self] at hne hdiv
    have hfilt : S.filter (fun i : Fin m ↦ (i : ℕ) < m) = S :=
      Finset.filter_true_of_mem fun i _ ↦ i.isLt
    rw [hfilt] at hα
    exact ⟨hne, α, hα, hdiv⟩
  intro k
  induction k with
  | zero =>
    intro _
    rw [hybridFamily_zero]
    refine ⟨hE0, 0, ?_, ?_⟩
    · simp
    · rw [div_self hE0, Complex.exp_zero]
  | succ k ih =>
    intro hk_succ
    have hk : k < m := Nat.lt_of_succ_le hk_succ
    obtain ⟨hk_ne, α₀, hα₀, hdiv₀⟩ := ih hk.le
    let i₀ : Fin m := ⟨k, hk⟩
    by_cases hi₀ : i₀ ∈ S
    · obtain ⟨β, hβ, hdiv_step⟩ := hstep i₀ hi₀
      have hnext_eq : E (hybridFamily φ₀ φ₁ (k + 1)) =
          Complex.exp β * E (hybridFamily φ₀ φ₁ k) := by
        have h := congrArg (· * E (hybridFamily φ₀ φ₁ k)) hdiv_step
        dsimp only [i₀] at h
        rwa [div_mul_cancel₀ _ hk_ne] at h
      have hnext_ne : E (hybridFamily φ₀ φ₁ (k + 1)) ≠ 0 := by
        rw [hnext_eq]
        exact mul_ne_zero (Complex.exp_ne_zero β) hk_ne
      have hfilt_eq : S.filter (fun i : Fin m ↦ (i : ℕ) < k + 1) =
          insert i₀ (S.filter (fun i : Fin m ↦ (i : ℕ) < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hiS, hilt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with hlt | heq
          · exact Or.inr ⟨hiS, hlt⟩
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | ⟨hiS, hlt⟩)
          · exact ⟨hi₀, Nat.lt_succ_self k⟩
          · exact ⟨hiS, Nat.lt_succ_of_lt hlt⟩
      have hi₀_notMem : i₀ ∉ S.filter (fun i : Fin m ↦ (i : ℕ) < k) := by
        simp [i₀]
      refine ⟨hnext_ne, α₀ + β, ?_, ?_⟩
      · rw [hfilt_eq, Finset.sum_insert hi₀_notMem]
        calc ‖α₀ + β‖ ≤ ‖α₀‖ + ‖β‖ := norm_add_le α₀ β
          _ ≤ (∑ i ∈ S.filter (fun i : Fin m ↦ (i : ℕ) < k), B i) + B i₀ := add_le_add hα₀ hβ
          _ = B i₀ + ∑ i ∈ S.filter (fun i : Fin m ↦ (i : ℕ) < k), B i := add_comm _ _
      · rw [hnext_eq, mul_div_assoc, hdiv₀, ← Complex.exp_add, add_comm]
    · have hfam_eq : hybridFamily φ₀ φ₁ (k + 1) = hybridFamily φ₀ φ₁ k :=
        hybridFamily_succ_of_eq hk (hoff i₀ hi₀)
      have hfilt_eq : S.filter (fun i : Fin m ↦ (i : ℕ) < k + 1) =
          S.filter (fun i : Fin m ↦ (i : ℕ) < k) := by
        ext i
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hiS, hilt⟩ ↦ ⟨hiS, ?_⟩, fun ⟨hiS, hlt⟩ ↦ ⟨hiS, Nat.lt_succ_of_lt hlt⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with hlt | heq
        · exact hlt
        · exfalso
          have hi_eq : i = i₀ := Fin.ext heq
          exact hi₀ (hi_eq ▸ hiS)
      rw [hfam_eq, hfilt_eq]
      exact ⟨hk_ne, α₀, hα₀, hdiv₀⟩

/-! ### Multilinear Bernstein extension to the solid cube `[0, 1]^J` -/

/-- Multilinear Bernstein product weight on `y : κ → ℝ` and `x : κ → Bool`, using the convention
`0 ^ 0 = 1`. -/
noncomputable def bernsteinWeight {κ : Type*} [Fintype κ] (y : κ → ℝ) (x : κ → Bool) : ℝ :=
  ∏ j : κ, (y j) ^ (x j).toNat * (1 - y j) ^ (1 - (x j).toNat)

/-- Unapplied definitional equation for `bernsteinWeight`. -/
theorem bernsteinWeight_def {κ : Type*} [Fintype κ] :
    bernsteinWeight (κ := κ) =
      fun y x ↦ ∏ j : κ, (y j) ^ (x j).toNat * (1 - y j) ^ (1 - (x j).toNat) := by
  rfl

/-- Pointwise evaluation of `bernsteinWeight`. -/
@[grind =]
theorem bernsteinWeight_apply {κ : Type*} [Fintype κ] (y : κ → ℝ) (x : κ → Bool) :
    bernsteinWeight y x = ∏ j : κ, (y j) ^ (x j).toNat * (1 - y j) ^ (1 - (x j).toNat) := by
  rfl

/-- Product-of-conditionals representation of `bernsteinWeight`. -/
theorem bernsteinWeight_eq_prod_ite {κ : Type*} [Fintype κ] (y : κ → ℝ) (x : κ → Bool) :
    bernsteinWeight y x = ∏ j : κ, if x j then y j else 1 - y j := by
  rw [bernsteinWeight_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  cases x j <;> simp

/-- For `y ∈ [0, 1]^κ`, all Bernstein weights `bernsteinWeight y x` are nonnegative. -/
theorem bernsteinWeight_nonneg {κ : Type*} [Fintype κ] {y : κ → ℝ}
    (hy : y ∈ Set.pi Set.univ (fun _ : κ ↦ Set.Icc (0 : ℝ) 1)) (x : κ → Bool) :
    0 ≤ bernsteinWeight y x := by
  rw [bernsteinWeight_eq_prod_ite]
  refine Finset.prod_nonneg fun j _ ↦ ?_
  have hj : y j ∈ Set.Icc (0 : ℝ) 1 := hy j trivial
  split_ifs
  · exact hj.1
  · linarith [hj.2]

/-- Partition-of-unity identity in `tsum` form: the Bernstein weights sum to `1` over
`x : κ → Bool` for every `y : κ → ℝ` (requiring no `DecidableEq` instance on `κ`). -/
@[simp]
theorem tsum_bernsteinWeight {κ : Type*} [Fintype κ] (y : κ → ℝ) :
    ∑' x : κ → Bool, bernsteinWeight y x = 1 := by
  classical
  rw [tsum_fintype]
  simp_rw [bernsteinWeight_eq_prod_ite]
  rw [← Fintype.prod_sum (fun (j : κ) (b : Bool) ↦ if b then y j else 1 - y j)]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  simp

/-- Finite-sum partition-of-unity identity for `bernsteinWeight`. -/
@[simp]
theorem sum_bernsteinWeight {κ : Type*} [Fintype κ] [Fintype (κ → Bool)] (y : κ → ℝ) :
    ∑ x : κ → Bool, bernsteinWeight y x = 1 :=
  (tsum_fintype _).symm.trans (tsum_bernsteinWeight y)

/-- Continuity of `y ↦ bernsteinWeight y x` on `κ → ℝ`. -/
theorem continuous_bernsteinWeight {κ : Type*} [Fintype κ] (x : κ → Bool) :
    Continuous (fun y : κ → ℝ ↦ bernsteinWeight y x) := by
  simp_rw [bernsteinWeight_eq_prod_ite]
  refine continuous_finsetProd Finset.univ fun j _ ↦ ?_
  cases x j
  · exact continuous_const.sub (continuous_apply j)
  · exact continuous_apply j

/-- Canonical inclusion `{0, 1}^κ → ℝ^κ` sending `false ↦ 0` and `true ↦ 1`. -/
noncomputable def boolToCube {κ : Type*} (x : κ → Bool) : κ → ℝ :=
  fun j ↦ if x j then 1 else 0

/-- Unapplied definitional equation for `boolToCube`. -/
theorem boolToCube_def {κ : Type*} :
    boolToCube (κ := κ) = fun x j ↦ if x j then 1 else 0 := by
  rfl

/-- Coordinatewise evaluation of `boolToCube`. -/
@[simp, grind =]
theorem boolToCube_apply {κ : Type*} (x : κ → Bool) (j : κ) :
    boolToCube x j = if x j then 1 else 0 := by
  rfl

/-- Every Boolean vertex embeds into the solid cube `[0, 1]^κ`. -/
theorem boolToCube_mem_Icc {κ : Type*} (x : κ → Bool) :
    boolToCube x ∈ Set.pi Set.univ (fun _ : κ ↦ Set.Icc (0 : ℝ) 1) := by
  intro j _
  rw [boolToCube_apply]
  cases x j <;> simp

@[simp]
theorem bernsteinWeight_boolToCube_self {κ : Type*} [Fintype κ] (x₀ : κ → Bool) :
    bernsteinWeight (boolToCube x₀) x₀ = 1 := by
  rw [bernsteinWeight_eq_prod_ite]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [boolToCube_apply]
  cases x₀ j <;> simp

theorem bernsteinWeight_boolToCube_of_ne {κ : Type*} [Fintype κ] {x₀ x : κ → Bool}
    (hne : x ≠ x₀) : bernsteinWeight (boolToCube x₀) x = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  rw [bernsteinWeight_eq_prod_ite]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [boolToCube_apply]
  cases hx : x j <;> cases hx₀ : x₀ j
  · exact absurd (hx.trans hx₀.symm) hj
  · simp
  · simp
  · exact absurd (hx.trans hx₀.symm) hj

/-- Vertex interpolation property of `bernsteinWeight` at `boolToCube x₀`. -/
theorem bernsteinWeight_boolToCube {κ : Type*} [Fintype κ] (x₀ x : κ → Bool) :
    bernsteinWeight (boolToCube x₀) x =
      @ite ℝ (x = x₀) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases h : x = x₀
  · subst h
    rw [bernsteinWeight_boolToCube_self]
    simp
  · rw [bernsteinWeight_boolToCube_of_ne h]
    simp [h]

/-- Fixing coordinates on `S : Set ι` yields an `L`-Lipschitz function on the complementary cube
`(Sᶜ : Set ι) → Bool`. -/
theorem isHammingLipschitz_restrict_compl {ι F : Type*} [Fintype ι] [SeminormedAddCommGroup F]
    {L : ℝ} {φ : (ι → Bool) → F} (h : IsHammingLipschitz L φ) (S : Set ι)
    [Fintype (Sᶜ : Set ι)] (x : S → Bool) :
    IsHammingLipschitz L (fun z : (Sᶜ : Set ι) → Bool ↦ φ (joinSetConfig S (x, z))) := by
  classical
  rw [isHammingLipschitz_iff]
  refine ⟨h.nonneg, fun z₁ z₂ ↦ (h.norm_sub_le _ _).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ h.nonneg
  norm_cast
  simp only [hammingDist]
  have hnotMem : ∀ i : ι, joinSetConfig S (x, z₁) i ≠ joinSetConfig S (x, z₂) i → i ∉ S := by
    intro i hne hiS
    rw [joinSetConfig_of_mem S _ hiS, joinSetConfig_of_mem S _ hiS] at hne
    exact hne rfl
  calc (Finset.univ.filter
          (fun i : ι ↦ joinSetConfig S (x, z₁) i ≠ joinSetConfig S (x, z₂) i)).card
      ≤ (Finset.image (fun u : (Sᶜ : Set ι) ↦ (u : ι))
          (Finset.univ.filter (fun u : (Sᶜ : Set ι) ↦ z₁ u ≠ z₂ u))).card := by
        refine Finset.card_le_card fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hiSc : i ∉ S := hnotMem i hi
        rw [Finset.mem_image]
        refine ⟨⟨i, hiSc⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rwa [joinSetConfig_of_notMem S _ hiSc, joinSetConfig_of_notMem S _ hiSc] at hi
    _ ≤ (Finset.univ.filter (fun u : (Sᶜ : Set ι) ↦ z₁ u ≠ z₂ u)).card := Finset.card_image_le

/-- Multilinearly extended conditional function `φ(· | y)` on `(Jᶜ : Set ι) → Bool` for
`y : J → ℝ`. -/
noncomputable def condCubeExt {ι : Type*} (J : Set ι) [Fintype J]
    (φ : (ι → Bool) → ℂ) (y : J → ℝ) (z : (Jᶜ : Set ι) → Bool) : ℂ :=
  ∑' x : J → Bool, (bernsteinWeight y x : ℂ) * φ (joinSetConfig J (x, z))

/-- Unapplied definitional equation for `condCubeExt`. -/
theorem condCubeExt_def {ι : Type*} (J : Set ι) [Fintype J] (φ : (ι → Bool) → ℂ) :
    condCubeExt J φ =
      fun y z ↦ ∑' x : J → Bool, (bernsteinWeight y x : ℂ) * φ (joinSetConfig J (x, z)) := by
  rfl

/-- Pointwise evaluation of `condCubeExt`. -/
@[grind =]
theorem condCubeExt_apply {ι : Type*} (J : Set ι) [Fintype J] (φ : (ι → Bool) → ℂ)
    (y : J → ℝ) (z : (Jᶜ : Set ι) → Bool) :
    condCubeExt J φ y z =
      ∑' x : J → Bool, (bernsteinWeight y x : ℂ) * φ (joinSetConfig J (x, z)) := by
  rfl

/-- Finite-sum formula for `condCubeExt` under any `Fintype (J → Bool)` instance. -/
theorem condCubeExt_eq_sum {ι : Type*} (J : Set ι) [Fintype J] [Fintype (J → Bool)]
    (φ : (ι → Bool) → ℂ) (y : J → ℝ) (z : (Jᶜ : Set ι) → Bool) :
    condCubeExt J φ y z =
      ∑ x : J → Bool, (bernsteinWeight y x : ℂ) * φ (joinSetConfig J (x, z)) :=
  tsum_fintype _

/-- At Boolean vertices `y = boolToCube x₀`, `condCubeExt` recovers
`z ↦ φ (joinSetConfig J (x₀, z))`. -/
@[simp]
theorem condCubeExt_boolToCube {ι : Type*} (J : Set ι) [Fintype J] (φ : (ι → Bool) → ℂ)
    (x₀ : J → Bool) (z : (Jᶜ : Set ι) → Bool) :
    condCubeExt J φ (boolToCube x₀) z = φ (joinSetConfig J (x₀, z)) := by
  classical
  let _ : Fintype (J → Bool) := Fintype.ofFinite (J → Bool)
  rw [condCubeExt_eq_sum, Finset.sum_eq_single x₀]
  · rw [bernsteinWeight_boolToCube_self]
    simp
  · intro x _ hne
    rw [bernsteinWeight_boolToCube_of_ne hne]
    simp
  · intro hnotMem
    exact absurd (Finset.mem_univ x₀) hnotMem

/-- Continuity of `y ↦ condCubeExt J φ y z` on `J → ℝ`. -/
theorem continuous_condCubeExt_apply {ι : Type*} (J : Set ι) [Fintype J]
    (φ : (ι → Bool) → ℂ) (z : (Jᶜ : Set ι) → Bool) :
    Continuous (fun y : J → ℝ ↦ condCubeExt J φ y z) := by
  classical
  let _ : Fintype (J → Bool) := Fintype.ofFinite (J → Bool)
  simp_rw [condCubeExt_eq_sum]
  refine continuous_finsetSum Finset.univ fun x _ ↦ ?_
  exact (Complex.continuous_ofReal.comp (continuous_bernsteinWeight x)).mul continuous_const

/-- If `φ` depends only on `Jᶜ`, then `condCubeExt J φ y` is independent of `y` and equals the
restriction of `φ` to `(Jᶜ : Set ι) → Bool`. -/
theorem condCubeExt_eq_of_dependsOnlyOn_compl {ι : Type*} (J : Set ι) [Fintype J]
    {φ : (ι → Bool) → ℂ} (hφ : DependsOnlyOn φ (Jᶜ : Set ι)) (y : J → ℝ)
    (x₀ : J → Bool) (z : (Jᶜ : Set ι) → Bool) :
    condCubeExt J φ y z = φ (joinSetConfig J (x₀, z)) := by
  classical
  let _ : Fintype (J → Bool) := Fintype.ofFinite (J → Bool)
  rw [condCubeExt_eq_sum]
  have heq : ∀ x : J → Bool, φ (joinSetConfig J (x, z)) = φ (joinSetConfig J (x₀, z)) := by
    intro x
    refine hφ.eq_of_eqOn fun i hi ↦ ?_
    rw [joinSetConfig_of_notMem J _ hi, joinSetConfig_of_notMem J _ hi]
  simp_rw [heq, ← Finset.sum_mul]
  have hsum : (∑ x : J → Bool, (bernsteinWeight y x : ℂ)) = 1 := by
    exact_mod_cast sum_bernsteinWeight y
  rw [hsum, one_mul]

/-- Convex-combination Lipschitz preservation: for `y ∈ [0, 1]^J`, if `φ` is `L`-Lipschitz on
`ι → Bool`, then `condCubeExt J φ y` is `L`-Lipschitz on `(Jᶜ : Set ι) → Bool`. -/
theorem isHammingLipschitz_condCubeExt {ι : Type*} [Fintype ι] {L : ℝ} {φ : (ι → Bool) → ℂ}
    (hφ : IsHammingLipschitz L φ) (J : Set ι) [Fintype J] [Fintype (Jᶜ : Set ι)]
    {y : J → ℝ} (hy : y ∈ Set.pi Set.univ (fun _ : J ↦ Set.Icc (0 : ℝ) 1)) :
    IsHammingLipschitz L (condCubeExt J φ y) := by
  classical
  let _ : Fintype (J → Bool) := Fintype.ofFinite (J → Bool)
  rw [isHammingLipschitz_iff]
  refine ⟨hφ.nonneg, fun z₁ z₂ ↦ ?_⟩
  have hsub : condCubeExt J φ y z₁ - condCubeExt J φ y z₂ =
      ∑ x : J → Bool, (bernsteinWeight y x : ℂ) *
        (φ (joinSetConfig J (x, z₁)) - φ (joinSetConfig J (x, z₂))) := by
    simp only [condCubeExt_eq_sum, ← Finset.sum_sub_distrib, mul_sub]
  rw [hsub]
  calc ‖∑ x : J → Bool, (bernsteinWeight y x : ℂ) *
          (φ (joinSetConfig J (x, z₁)) - φ (joinSetConfig J (x, z₂)))‖
      ≤ ∑ x : J → Bool, ‖(bernsteinWeight y x : ℂ) *
          (φ (joinSetConfig J (x, z₁)) - φ (joinSetConfig J (x, z₂)))‖ :=
        norm_sum_le Finset.univ _
    _ ≤ ∑ x : J → Bool, bernsteinWeight y x * (L * (hammingDist z₁ z₂ : ℝ)) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have hw_nonneg : 0 ≤ bernsteinWeight y x := bernsteinWeight_nonneg hy x
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nonneg]
        exact mul_le_mul_of_nonneg_left
          ((isHammingLipschitz_restrict_compl hφ J x).norm_sub_le z₁ z₂) hw_nonneg
    _ = (∑ x : J → Bool, bernsteinWeight y x) * (L * (hammingDist z₁ z₂ : ℝ)) := by
        rw [← Finset.sum_mul]
    _ = L * (hammingDist z₁ z₂ : ℝ) := by
        rw [sum_bernsteinWeight, one_mul]

/-- Coordinate support of `condCubeExt`: if `φ` depends only on `K : Set ι`, then
`condCubeExt J φ y` depends only on the trace `(Subtype.val : (Jᶜ : Set ι) → ι) ⁻¹' K`. -/
theorem dependsOnlyOn_condCubeExt {ι : Type*} {K : Set ι} {φ : (ι → Bool) → ℂ}
    (hφ : DependsOnlyOn φ K) (J : Set ι) [Fintype J] (y : J → ℝ) :
    DependsOnlyOn (condCubeExt J φ y) ((Subtype.val : (Jᶜ : Set ι) → ι) ⁻¹' K) := by
  classical
  let _ : Fintype (J → Bool) := Fintype.ofFinite (J → Bool)
  rw [dependsOnlyOn_iff]
  intro z₁ z₂ hz
  simp only [condCubeExt_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  refine hφ.eq_of_eqOn fun i hiK ↦ ?_
  by_cases hiJ : i ∈ J
  · rw [joinSetConfig_of_mem J _ hiJ, joinSetConfig_of_mem J _ hiJ]
  · rw [joinSetConfig_of_notMem J _ hiJ, joinSetConfig_of_notMem J _ hiJ]
    exact hz ⟨i, hiJ⟩ hiK

/-- Finite-cardinality coordinate support of `condCubeExt`: if `φ` depends on `K : Finset ι`,
then `condCubeExt J φ y` depends on a `Finset (Jᶜ : Set ι)` of cardinality at most `K.card` and
whose coercion equals `Subtype.val ⁻¹' (K : Set ι)`. -/
theorem exists_finset_dependsOnlyOn_condCubeExt {ι : Type*} [Finite ι] {J : Set ι} [Fintype J]
    {K : Finset ι} {φ : (ι → Bool) → ℂ}
    (hφ : DependsOnlyOn φ (K : Set ι)) (y : J → ℝ) :
    ∃ K' : Finset (Jᶜ : Set ι),
      (K' : Set (Jᶜ : Set ι)) = (Subtype.val : (Jᶜ : Set ι) → ι) ⁻¹' (K : Set ι) ∧
      K'.card ≤ K.card ∧
      DependsOnlyOn (condCubeExt J φ y) (K' : Set (Jᶜ : Set ι)) := by
  classical
  let _ : Fintype (Jᶜ : Set ι) := Fintype.ofFinite (Jᶜ : Set ι)
  let K' : Finset (Jᶜ : Set ι) := Finset.univ.filter (fun u : (Jᶜ : Set ι) ↦ (u : ι) ∈ K)
  have hcoe : (K' : Set (Jᶜ : Set ι)) = (Subtype.val : (Jᶜ : Set ι) → ι) ⁻¹' (K : Set ι) := by
    ext u
    simp [K']
  have hcard : K'.card ≤ K.card := by
    refine Finset.card_le_card_of_injOn (fun u : (Jᶜ : Set ι) ↦ (u : ι)) ?_ ?_
    · intro u hu
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    · intro u₁ _ u₂ _ hval
      exact Subtype.ext hval
  refine ⟨K', hcoe, hcard, ?_⟩
  rw [hcoe]
  exact dependsOnlyOn_condCubeExt hφ J y

/-! ### Affine edge paths in `[0, 1]^J` and single-coordinate variation bounds -/

/-- Affine segment in `ℝ^κ` from `boolToCube x''` at `t = 0` to `boolToCube x'` at `t = 1`. -/
noncomputable def cubeEdgePath {κ : Type*} (x'' x' : κ → Bool) (t : ℝ) (j : κ) : ℝ :=
  (1 - t) * boolToCube x'' j + t * boolToCube x' j

/-- Unapplied definitional equation for `cubeEdgePath`. -/
theorem cubeEdgePath_def {κ : Type*} (x'' x' : κ → Bool) :
    cubeEdgePath x'' x' = fun t j ↦ (1 - t) * boolToCube x'' j + t * boolToCube x' j := by
  rfl

/-- Coordinatewise evaluation of `cubeEdgePath`. -/
@[simp, grind =]
theorem cubeEdgePath_apply {κ : Type*} (x'' x' : κ → Bool) (t : ℝ) (j : κ) :
    cubeEdgePath x'' x' t j = (1 - t) * boolToCube x'' j + t * boolToCube x' j := by
  rfl

@[simp]
theorem cubeEdgePath_zero {κ : Type*} (x'' x' : κ → Bool) :
    cubeEdgePath x'' x' 0 = boolToCube x'' := by
  ext j
  simp [cubeEdgePath]

@[simp]
theorem cubeEdgePath_one {κ : Type*} (x'' x' : κ → Bool) :
    cubeEdgePath x'' x' 1 = boolToCube x' := by
  ext j
  simp [cubeEdgePath]

theorem continuous_cubeEdgePath {κ : Type*} (x'' x' : κ → Bool) :
    Continuous (cubeEdgePath x'' x') := by
  refine continuous_pi fun j ↦ ?_
  exact ((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)

theorem cubeEdgePath_mem_Icc {κ : Type*} (x'' x' : κ → Bool) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    cubeEdgePath x'' x' t ∈ Set.pi Set.univ (fun _ : κ ↦ Set.Icc (0 : ℝ) 1) := by
  intro j _
  have h0 : boolToCube x'' j ∈ Set.Icc (0 : ℝ) 1 := boolToCube_mem_Icc x'' j trivial
  have h1 : boolToCube x' j ∈ Set.Icc (0 : ℝ) 1 := boolToCube_mem_Icc x' j trivial
  simp only [cubeEdgePath_apply, Set.mem_Icc]
  constructor
  · nlinarith [ht.1, ht.2, h0.1, h1.1]
  · nlinarith [ht.1, ht.2, h0.2, h1.2]

private lemma bernsteinWeight_cubeEdgePath_of_ne_off {κ : Type*} [Fintype κ]
    {x'' x' : κ → Bool} {k : κ} (hoff : ∀ j : κ, j ≠ k → x' j = x'' j) (t : ℝ)
    {x : κ → Bool} {j₀ : κ} (hj₀ : j₀ ≠ k) (hxj₀ : x j₀ ≠ x'' j₀) :
    bernsteinWeight (cubeEdgePath x'' x' t) x = 0 := by
  rw [bernsteinWeight_eq_prod_ite]
  refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
  have hpath : cubeEdgePath x'' x' t j₀ = boolToCube x'' j₀ := by
    simp only [cubeEdgePath_apply, boolToCube_apply, hoff j₀ hj₀]
    ring
  rw [hpath, boolToCube_apply]
  cases hx : x j₀ <;> cases hx'' : x'' j₀
  · exact absurd (hx.trans hx''.symm) hxj₀
  · simp
  · simp
  · exact absurd (hx.trans hx''.symm) hxj₀

/-- Explicit two-term affine formula for `condCubeExt` along an edge `cubeEdgePath x'' x'` whose
endpoints agree outside coordinate `k : J`. -/
theorem condCubeExt_cubeEdgePath_eq {ι : Type*} (J : Set ι) [Fintype J]
    (φ : (ι → Bool) → ℂ) {x'' x' : J → Bool} {k : J}
    (hoff : ∀ j : J, j ≠ k → x' j = x'' j) (t : ℝ) (z : (Jᶜ : Set ι) → Bool) :
    condCubeExt J φ (cubeEdgePath x'' x' t) z =
      ((1 - cubeEdgePath x'' x' t k : ℝ) : ℂ) * φ (joinSetConfig J (setCoord x'' k false, z)) +
        ((cubeEdgePath x'' x' t k : ℝ) : ℂ) * φ (joinSetConfig J (setCoord x'' k true, z)) := by
  classical
  let _ : Fintype (J → Bool) := Fintype.ofFinite (J → Bool)
  let xF : J → Bool := setCoord x'' k false
  let xT : J → Bool := setCoord x'' k true
  have hxFT_ne : xF ≠ xT := by
    intro heq
    have h := congrFun heq k
    simp [xF, xT] at h
  have hpair_sum : condCubeExt J φ (cubeEdgePath x'' x' t) z =
      (bernsteinWeight (cubeEdgePath x'' x' t) xF : ℂ) * φ (joinSetConfig J (xF, z)) +
        (bernsteinWeight (cubeEdgePath x'' x' t) xT : ℂ) * φ (joinSetConfig J (xT, z)) := by
    have hp : ∑ x ∈ ({xF, xT} : Finset (J → Bool)),
        (bernsteinWeight (cubeEdgePath x'' x' t) x : ℂ) * φ (joinSetConfig J (x, z)) =
        (bernsteinWeight (cubeEdgePath x'' x' t) xF : ℂ) * φ (joinSetConfig J (xF, z)) +
          (bernsteinWeight (cubeEdgePath x'' x' t) xT : ℂ) * φ (joinSetConfig J (xT, z)) :=
      Finset.sum_pair hxFT_ne
    rw [condCubeExt_eq_sum, ← hp]
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx_not ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not
    have hex_ne : ∃ j : J, j ≠ k ∧ x j ≠ x'' j := by
      by_contra h_all
      push Not at h_all
      cases hxk : x k
      · refine hx_not.1 (funext fun j ↦ ?_)
        by_cases hjk : j = k
        · subst hjk
          simp [xF, hxk]
        · simp [xF, setCoord_of_ne _ _ hjk, h_all j hjk]
      · refine hx_not.2 (funext fun j ↦ ?_)
        by_cases hjk : j = k
        · subst hjk
          simp [xT, hxk]
        · simp [xT, setCoord_of_ne _ _ hjk, h_all j hjk]
    obtain ⟨j₀, hj₀k, hxj₀⟩ := hex_ne
    rw [bernsteinWeight_cubeEdgePath_of_ne_off hoff t hj₀k hxj₀]
    simp
  have hw_setCoord : ∀ b : Bool, bernsteinWeight (cubeEdgePath x'' x' t) (setCoord x'' k b) =
      if b then cubeEdgePath x'' x' t k else 1 - cubeEdgePath x'' x' t k := by
    intro b
    rw [bernsteinWeight_eq_prod_ite, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hrest : ∏ j ∈ Finset.univ.erase k,
        (if setCoord x'' k b j then cubeEdgePath x'' x' t j
          else 1 - cubeEdgePath x'' x' t j) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hjk : j ≠ k := Finset.ne_of_mem_erase hj
      have hpath : cubeEdgePath x'' x' t j = boolToCube x'' j := by
        simp only [cubeEdgePath_apply, boolToCube_apply, hoff j hjk]
        ring
      rw [setCoord_of_ne x'' b hjk, hpath, boolToCube_apply]
      cases x'' j <;> simp
    rw [setCoord_same, hrest, mul_one]
  rw [hpair_sum, show xF = setCoord x'' k false from rfl,
    show xT = setCoord x'' k true from rfl, hw_setCoord false, hw_setCoord true]
  simp

/-- Along an edge `cubeEdgePath x'' x'` varying only in `k : J`, if `φ` depends on `K : Set ι`
with `(k : ι) ∉ K`, then `condCubeExt J φ (cubeEdgePath x'' x' t)` is independent of `t`. -/
theorem condCubeExt_cubeEdgePath_eq_of_notMem {ι : Type*} (J : Set ι) [Fintype J]
    {K : Set ι} {φ : (ι → Bool) → ℂ} (hφ : DependsOnlyOn φ K) {x'' x' : J → Bool} {k : J}
    (hoff : ∀ j : J, j ≠ k → x' j = x'' j) (hk : (k : ι) ∉ K) (t s : ℝ) :
    condCubeExt J φ (cubeEdgePath x'' x' t) = condCubeExt J φ (cubeEdgePath x'' x' s) := by
  ext z
  rw [condCubeExt_cubeEdgePath_eq J φ hoff t z, condCubeExt_cubeEdgePath_eq J φ hoff s z]
  have hTF : φ (joinSetConfig J (setCoord x'' k true, z)) =
      φ (joinSetConfig J (setCoord x'' k false, z)) := by
    refine hφ.eq_of_eqOn fun i hiK ↦ ?_
    by_cases hiJ : i ∈ J
    · rw [joinSetConfig_of_mem J _ hiJ, joinSetConfig_of_mem J _ hiJ]
      dsimp only
      have hik : (⟨i, hiJ⟩ : J) ≠ k := fun heq ↦ hk (congrArg Subtype.val heq ▸ hiK)
      rw [setCoord_of_ne x'' true hik, setCoord_of_ne x'' false hik]
    · rw [joinSetConfig_of_notMem J _ hiJ, joinSetConfig_of_notMem J _ hiJ]
  rw [hTF]
  push_cast
  ring

/-- Along an edge `cubeEdgePath x'' x'` varying only in `k : J`, an `L`-Lipschitz potential `φ`
changes by at most `|t - s| * L` in supremum norm over `z : (Jᶜ : Set ι) → Bool`. -/
theorem norm_condCubeExt_cubeEdgePath_sub_le {ι : Type*} [Fintype ι] (J : Set ι) [Fintype J]
    {L : ℝ} {φ : (ι → Bool) → ℂ} (hφ : IsHammingLipschitz L φ) {x'' x' : J → Bool} {k : J}
    (hoff : ∀ j : J, j ≠ k → x' j = x'' j) (t s : ℝ) (z : (Jᶜ : Set ι) → Bool) :
    ‖condCubeExt J φ (cubeEdgePath x'' x' t) z -
        condCubeExt J φ (cubeEdgePath x'' x' s) z‖ ≤ |t - s| * L := by
  rw [condCubeExt_cubeEdgePath_eq J φ hoff t z, condCubeExt_cubeEdgePath_eq J φ hoff s z]
  have hfactor :
      (((1 - cubeEdgePath x'' x' t k : ℝ) : ℂ) * φ (joinSetConfig J (setCoord x'' k false, z)) +
          ((cubeEdgePath x'' x' t k : ℝ) : ℂ) * φ (joinSetConfig J (setCoord x'' k true, z))) -
        (((1 - cubeEdgePath x'' x' s k : ℝ) : ℂ) * φ (joinSetConfig J (setCoord x'' k false, z)) +
          ((cubeEdgePath x'' x' s k : ℝ) : ℂ) * φ (joinSetConfig J (setCoord x'' k true, z))) =
      ((cubeEdgePath x'' x' t k - cubeEdgePath x'' x' s k : ℝ) : ℂ) *
        (φ (joinSetConfig J (setCoord x'' k true, z)) -
          φ (joinSetConfig J (setCoord x'' k false, z))) := by
    push_cast
    ring
  rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hcoord : |cubeEdgePath x'' x' t k - cubeEdgePath x'' x' s k| ≤ |t - s| := by
    have hdiff : cubeEdgePath x'' x' t k - cubeEdgePath x'' x' s k =
        (t - s) * (boolToCube x' k - boolToCube x'' k) := by
      simp only [cubeEdgePath_apply]
      ring
    rw [hdiff, abs_mul]
    have h01 : |boolToCube x' k - boolToCube x'' k| ≤ 1 := by
      simp only [boolToCube_apply]
      cases x' k <;> cases x'' k <;> norm_num
    exact mul_le_of_le_one_right (abs_nonneg (t - s)) h01
  have hlip_step : ‖φ (joinSetConfig J (setCoord x'' k true, z)) -
      φ (joinSetConfig J (setCoord x'' k false, z))‖ ≤ L := by
    have hstep := (isHammingLipschitz_iff_setCoord.mp (hφ.restrict_set J z)).2
      (setCoord x'' k false) k
    simpa only [setCoord_idem] using hstep
  exact mul_le_mul hcoord hlip_step (norm_nonneg _) (abs_nonneg (t - s))

/-! ### Global consistent logarithm on `[0, 1]^J` and `{0, 1}^J` -/

/-- Coordinatewise clamping map projecting `ℝ^κ` onto the solid cube `[0, 1]^κ`. -/
noncomputable def clampCube {κ : Type*} (y : κ → ℝ) (j : κ) : ℝ :=
  max 0 (min 1 (y j))

/-- Unapplied definitional equation for `clampCube`. -/
theorem clampCube_def {κ : Type*} :
    clampCube (κ := κ) = fun y j ↦ max 0 (min 1 (y j)) := by
  rfl

/-- Coordinatewise evaluation of `clampCube`. -/
@[simp, grind =]
theorem clampCube_apply {κ : Type*} (y : κ → ℝ) (j : κ) :
    clampCube y j = max 0 (min 1 (y j)) := by
  rfl

theorem continuous_clampCube {κ : Type*} : Continuous (clampCube (κ := κ)) :=
  continuous_pi fun j ↦ continuous_const.max (continuous_const.min (continuous_apply j))

theorem clampCube_mem_Icc {κ : Type*} (y : κ → ℝ) :
    clampCube y ∈ Set.pi Set.univ (fun _ : κ ↦ Set.Icc (0 : ℝ) 1) :=
  fun j _ ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 (y j))⟩

theorem clampCube_eq_self {κ : Type*} {y : κ → ℝ}
    (hy : y ∈ Set.pi Set.univ (fun _ : κ ↦ Set.Icc (0 : ℝ) 1)) : clampCube y = y := by
  ext j
  have hj := hy j trivial
  simp [clampCube, min_eq_right hj.2, max_eq_right hj.1]

@[simp]
theorem clampCube_boolToCube {κ : Type*} (x : κ → Bool) :
    clampCube (boolToCube x) = boolToCube x :=
  clampCube_eq_self (boolToCube_mem_Icc x)

/-- Canonical continuous logarithm on `ℝ^κ` attached to a zero-free function `Ψ` on `[0, 1]^κ` via
`clampCube` and `Complex.continuousLog`. -/
noncomputable def solidCubeLog {κ : Type*} (Ψ : (κ → ℝ) → ℂ) (y : κ → ℝ) : ℂ :=
  PaperLib.Complex.continuousLog (fun u ↦ Ψ (clampCube u)) y

/-- Unapplied definitional equation for `solidCubeLog`. -/
theorem solidCubeLog_def {κ : Type*} (Ψ : (κ → ℝ) → ℂ) :
    solidCubeLog Ψ = fun y ↦ PaperLib.Complex.continuousLog (fun u ↦ Ψ (clampCube u)) y := by
  rfl

/-- Pointwise evaluation of `solidCubeLog`. -/
@[simp, grind =]
theorem solidCubeLog_apply {κ : Type*} (Ψ : (κ → ℝ) → ℂ) (y : κ → ℝ) :
    solidCubeLog Ψ y = PaperLib.Complex.continuousLog (fun u ↦ Ψ (clampCube u)) y := by
  rfl

/-- Restriction of `solidCubeLog Ψ` to the Boolean vertices `{0, 1}^κ`. -/
noncomputable def boolCubeLog {κ : Type*} (Ψ : (κ → ℝ) → ℂ) (x : κ → Bool) : ℂ :=
  solidCubeLog Ψ (boolToCube x)

/-- Unapplied definitional equation for `boolCubeLog`. -/
theorem boolCubeLog_def {κ : Type*} (Ψ : (κ → ℝ) → ℂ) :
    boolCubeLog Ψ = fun x ↦ solidCubeLog Ψ (boolToCube x) := by
  rfl

/-- Pointwise evaluation of `boolCubeLog`. -/
@[simp, grind =]
theorem boolCubeLog_apply {κ : Type*} (Ψ : (κ → ℝ) → ℂ) (x : κ → Bool) :
    boolCubeLog Ψ x = solidCubeLog Ψ (boolToCube x) := by
  rfl

/-- Continuity of `solidCubeLog Ψ` when `Ψ` is continuous and zero-free on `[0, 1]^κ`. -/
theorem continuous_solidCubeLog {κ : Type*} {Ψ : (κ → ℝ) → ℂ}
    (hcont : ContinuousOn Ψ (Set.pi Set.univ (fun _ : κ ↦ Set.Icc (0 : ℝ) 1)))
    (hne : ∀ y ∈ Set.pi Set.univ (fun _ : κ ↦ Set.Icc (0 : ℝ) 1), Ψ y ≠ 0) :
    Continuous (solidCubeLog Ψ) := by
  have hcomp_cont : Continuous (fun u : κ → ℝ ↦ Ψ (clampCube u)) :=
    hcont.comp_continuous continuous_clampCube clampCube_mem_Icc
  have hcomp_ne : ∀ u : κ → ℝ, Ψ (clampCube u) ≠ 0 :=
    fun u ↦ hne (clampCube u) (clampCube_mem_Icc u)
  exact PaperLib.Complex.continuous_continuousLog hcomp_cont hcomp_ne

/-- Exponential recovery `Complex.exp (solidCubeLog Ψ y) = Ψ y` on `[0, 1]^κ`. -/
theorem exp_solidCubeLog {κ : Type*} {Ψ : (κ → ℝ) → ℂ}
    (hcont : ContinuousOn Ψ (Set.pi Set.univ (fun _ : κ ↦ Set.Icc (0 : ℝ) 1)))
    (hne : ∀ y ∈ Set.pi Set.univ (fun _ : κ ↦ Set.Icc (0 : ℝ) 1), Ψ y ≠ 0)
    {y : κ → ℝ} (hy : y ∈ Set.pi Set.univ (fun _ : κ ↦ Set.Icc (0 : ℝ) 1)) :
    Complex.exp (solidCubeLog Ψ y) = Ψ y := by
  have hcomp_cont : Continuous (fun u : κ → ℝ ↦ Ψ (clampCube u)) :=
    hcont.comp_continuous continuous_clampCube clampCube_mem_Icc
  have hcomp_ne : ∀ u : κ → ℝ, Ψ (clampCube u) ≠ 0 :=
    fun u ↦ hne (clampCube u) (clampCube_mem_Icc u)
  rw [solidCubeLog_apply, PaperLib.Complex.exp_continuousLog hcomp_cont hcomp_ne y,
    clampCube_eq_self hy]

/-- Exponential recovery `Complex.exp (boolCubeLog Ψ x) = Ψ (boolToCube x)` on `{0, 1}^κ`. -/
theorem exp_boolCubeLog {κ : Type*} {Ψ : (κ → ℝ) → ℂ}
    (hcont : ContinuousOn Ψ (Set.pi Set.univ (fun _ : κ ↦ Set.Icc (0 : ℝ) 1)))
    (hne : ∀ y ∈ Set.pi Set.univ (fun _ : κ ↦ Set.Icc (0 : ℝ) 1), Ψ y ≠ 0)
    (x : κ → Bool) :
    Complex.exp (boolCubeLog Ψ x) = Ψ (boolToCube x) :=
  exp_solidCubeLog hcont hne (boolToCube_mem_Icc x)

private lemma exp_mem_slitPlane_and_log_exp_of_norm_le_half {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    Complex.exp w ∈ Complex.slitPlane ∧ Complex.log (Complex.exp w) = w := by
  have him_abs : |w.im| ≤ 1 / 2 := (Complex.abs_im_le_norm w).trans hw
  obtain ⟨him_lo, him_hi⟩ := abs_le.mp him_abs
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcos : 0 < Real.cos w.im :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hre : 0 < (Complex.exp w).re := by
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos w.re) hcos
  refine ⟨Complex.mem_slitPlane_iff.mpr (Or.inl hre), ?_⟩
  exact Complex.log_exp (by linarith) (by linarith)

/-- Micro-step subdivision estimate along any continuous path in `[0, 1]^κ`: if local ratios
`Ψ (γ t) / Ψ (γ s)` admit logarithms bounded by `B * (t - s)` for `0 ≤ s ≤ t ≤ 1`, then the global
branch `solidCubeLog Ψ` changes by at most `B` between `γ 0` and `γ 1`. -/
theorem norm_solidCubeLog_path_sub_le {κ : Type*} {Ψ : (κ → ℝ) → ℂ}
    (hcont : ContinuousOn Ψ (Set.pi Set.univ (fun _ : κ ↦ Set.Icc (0 : ℝ) 1)))
    (hne : ∀ y ∈ Set.pi Set.univ (fun _ : κ ↦ Set.Icc (0 : ℝ) 1), Ψ y ≠ 0)
    {γ : ℝ → κ → ℝ} (hγ_cont : Continuous γ)
    (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.pi Set.univ (fun _ : κ ↦ Set.Icc (0 : ℝ) 1))
    {B : ℝ}
    (hratio : ∀ {s t : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 → s ≤ t →
      ∃ α : ℂ, ‖α‖ ≤ B * (t - s) ∧ Ψ (γ t) / Ψ (γ s) = Complex.exp α) :
    ‖solidCubeLog Ψ (γ 1) - solidCubeLog Ψ (γ 0)‖ ≤ B := by
  have hB_nonneg : 0 ≤ B := by
    obtain ⟨α, hα, -⟩ :=
      hratio ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    linarith [norm_nonneg α]
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * B + 1)
  have hN_pos_real : (0 : ℝ) < N := by linarith
  have hBN_half : B / (N : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hN_pos_real]
    linarith
  have hψ_cont : Continuous (solidCubeLog Ψ) := continuous_solidCubeLog hcont hne
  have hstep_le : ∀ r < N,
      ‖solidCubeLog Ψ (γ (((r : ℝ) + 1) / N)) - solidCubeLog Ψ (γ ((r : ℝ) / N))‖ ≤
        B / (N : ℝ) := by
    intro r hr
    set s₀ : ℝ := (r : ℝ) / N
    set s₁ : ℝ := ((r : ℝ) + 1) / N
    have hs₀_mem : s₀ ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (Nat.cast_nonneg r) hN_pos_real.le, (div_le_one hN_pos_real).mpr ?_⟩
      exact_mod_cast hr.le
    have hs₁_mem : s₁ ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by positivity) hN_pos_real.le, (div_le_one hN_pos_real).mpr ?_⟩
      exact_mod_cast hr
    have hs₀₁ : s₀ ≤ s₁ := div_le_div_of_nonneg_right (by linarith) hN_pos_real.le
    have hslit_on : ∀ t ∈ Set.Icc s₀ s₁, Ψ (γ t) / Ψ (γ s₀) ∈ Complex.slitPlane := by
      intro t ht
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hs₀_mem.1.trans ht.1, ht.2.trans hs₁_mem.2⟩
      obtain ⟨α, hα, hdiv⟩ := hratio hs₀_mem ht_mem ht.1
      have hlen : t - s₀ ≤ 1 / (N : ℝ) := by
        have hdiff : s₁ - s₀ = 1 / (N : ℝ) := by
          dsimp only [s₀, s₁]
          ring
        linarith [ht.2]
      have hα_half : ‖α‖ ≤ 1 / 2 := by
        calc ‖α‖ ≤ B * (t - s₀) := hα
          _ ≤ B * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hlen hB_nonneg
          _ = B / (N : ℝ) := mul_one_div B (N : ℝ)
          _ ≤ 1 / 2 := hBN_half
      rw [hdiv]
      exact (exp_mem_slitPlane_and_log_exp_of_norm_le_half hα_half).1
    let u : ℝ → ℂ := fun t ↦
      (solidCubeLog Ψ (γ t) - solidCubeLog Ψ (γ s₀)) - Complex.log (Ψ (γ t) / Ψ (γ s₀))
    have hΨγ_contOn : ContinuousOn (fun t ↦ Ψ (γ t)) (Set.Icc s₀ s₁) :=
      hcont.comp hγ_cont.continuousOn fun t ht ↦
        hγ_mem t ⟨hs₀_mem.1.trans ht.1, ht.2.trans hs₁_mem.2⟩
    have hquot_contOn : ContinuousOn (fun t ↦ Ψ (γ t) / Ψ (γ s₀)) (Set.Icc s₀ s₁) :=
      hΨγ_contOn.div continuousOn_const fun _ _ ↦ hne (γ s₀) (hγ_mem s₀ hs₀_mem)
    have hu_contOn : ContinuousOn u (Set.Icc s₀ s₁) :=
      ((hψ_cont.comp hγ_cont).continuousOn.sub continuousOn_const).sub
        (hquot_contOn.clog hslit_on)
    have hu_exp : ∀ w ∈ u '' Set.Icc s₀ s₁, Complex.exp w = 1 := by
      rintro _ ⟨t, ht, rfl⟩
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hs₀_mem.1.trans ht.1, ht.2.trans hs₁_mem.2⟩
      have hqt_ne : Ψ (γ t) / Ψ (γ s₀) ≠ 0 := Complex.slitPlane_ne_zero (hslit_on t ht)
      dsimp only [u]
      rw [Complex.exp_sub, Complex.exp_sub, exp_solidCubeLog hcont hne (hγ_mem t ht_mem),
        exp_solidCubeLog hcont hne (hγ_mem s₀ hs₀_mem), Complex.exp_log hqt_ne, div_self hqt_ne]
    have hs₀_Icc : s₀ ∈ Set.Icc s₀ s₁ := ⟨le_rfl, hs₀₁⟩
    have hs₁_Icc : s₁ ∈ Set.Icc s₀ s₁ := ⟨hs₀₁, le_rfl⟩
    have hu_s₀ : u s₀ = 0 := by
      dsimp only [u]
      rw [sub_self, div_self (hne (γ s₀) (hγ_mem s₀ hs₀_mem)), Complex.log_one, sub_self]
    have hpre : IsPreconnected (u '' Set.Icc s₀ s₁) :=
      (convex_Icc s₀ s₁).isPreconnected.image u hu_contOn
    have hu_s₁ : u s₁ = 0 := by
      rw [← hu_s₀]
      exact TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one hpre hu_exp
        ⟨s₁, hs₁_Icc, rfl⟩ ⟨s₀, hs₀_Icc, rfl⟩
    have hinc_eq : solidCubeLog Ψ (γ s₁) - solidCubeLog Ψ (γ s₀) =
        Complex.log (Ψ (γ s₁) / Ψ (γ s₀)) :=
      sub_eq_zero.mp hu_s₁
    obtain ⟨α_r, hα_r, hdiv_r⟩ := hratio hs₀_mem hs₁_mem hs₀₁
    have hdiff_s : s₁ - s₀ = 1 / (N : ℝ) := by
      dsimp only [s₀, s₁]
      ring
    have hα_r_BN : ‖α_r‖ ≤ B / (N : ℝ) := by
      calc ‖α_r‖ ≤ B * (s₁ - s₀) := hα_r
        _ = B / (N : ℝ) := by rw [hdiff_s, mul_one_div]
    have hlog_eq : Complex.log (Ψ (γ s₁) / Ψ (γ s₀)) = α_r := by
      rw [hdiv_r]
      exact (exp_mem_slitPlane_and_log_exp_of_norm_le_half (hα_r_BN.trans hBN_half)).2
    rw [hinc_eq, hlog_eq]
    exact hα_r_BN
  have htele : solidCubeLog Ψ (γ 1) - solidCubeLog Ψ (γ 0) =
      ∑ r ∈ Finset.range N,
        (solidCubeLog Ψ (γ (((r : ℝ) + 1) / N)) - solidCubeLog Ψ (γ ((r : ℝ) / N))) := by
    have hsum := Finset.sum_range_sub (fun r : ℕ ↦ solidCubeLog Ψ (γ ((r : ℝ) / N))) N
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div,
      div_self hN_pos_real.ne'] at hsum
    exact hsum.symm
  rw [htele]
  calc ‖∑ r ∈ Finset.range N,
          (solidCubeLog Ψ (γ (((r : ℝ) + 1) / N)) - solidCubeLog Ψ (γ ((r : ℝ) / N)))‖
      ≤ ∑ r ∈ Finset.range N,
          ‖solidCubeLog Ψ (γ (((r : ℝ) + 1) / N)) - solidCubeLog Ψ (γ ((r : ℝ) / N))‖ :=
        norm_sum_le (Finset.range N) _
    _ ≤ ∑ _ ∈ Finset.range N, (B / (N : ℝ)) :=
        Finset.sum_le_sum fun r hr ↦ hstep_le r (Finset.mem_range.mp hr)
    _ = (N : ℝ) * (B / (N : ℝ)) := by simp
    _ = B := mul_div_cancel₀ B hN_pos_real.ne'

/-- Single-coordinate difference bound for `boolCubeLog Ψ` between Boolean vertices `x'', x'`. -/
theorem boolCubeLog_norm_sub_le {κ : Type*} {Ψ : (κ → ℝ) → ℂ}
    (hcont : ContinuousOn Ψ (Set.pi Set.univ (fun _ : κ ↦ Set.Icc (0 : ℝ) 1)))
    (hne : ∀ y ∈ Set.pi Set.univ (fun _ : κ ↦ Set.Icc (0 : ℝ) 1), Ψ y ≠ 0)
    {x'' x' : κ → Bool} {B : ℝ}
    (hratio : ∀ {s t : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 → s ≤ t →
      ∃ α : ℂ, ‖α‖ ≤ B * (t - s) ∧
        Ψ (cubeEdgePath x'' x' t) / Ψ (cubeEdgePath x'' x' s) = Complex.exp α) :
    ‖boolCubeLog Ψ x' - boolCubeLog Ψ x''‖ ≤ B := by
  have h := norm_solidCubeLog_path_sub_le hcont hne (continuous_cubeEdgePath x'' x')
    (fun _ ht ↦ cubeEdgePath_mem_Icc x'' x' ht) hratio
  rw [boolCubeLog_apply, boolCubeLog_apply, ← cubeEdgePath_one x'' x', ← cubeEdgePath_zero x'' x']
  exact h

/-- Hamming-Lipschitz bound for `boolCubeLog Ψ` on `κ → Bool` from coordinatewise edge ratio
bounds bounded by `M`. -/
theorem isHammingLipschitz_boolCubeLog {κ : Type*} [Fintype κ] {Ψ : (κ → ℝ) → ℂ}
    (hcont : ContinuousOn Ψ (Set.pi Set.univ (fun _ : κ ↦ Set.Icc (0 : ℝ) 1)))
    (hne : ∀ y ∈ Set.pi Set.univ (fun _ : κ ↦ Set.Icc (0 : ℝ) 1), Ψ y ≠ 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hedges : ∀ (x : κ → Bool) (k : κ) {s t : ℝ},
      s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 → s ≤ t →
      ∃ α : ℂ, ‖α‖ ≤ M * (t - s) ∧
        Ψ (cubeEdgePath x (setCoord x k true) t) /
          Ψ (cubeEdgePath x (setCoord x k true) s) = Complex.exp α) :
    IsHammingLipschitz M (boolCubeLog Ψ) := by
  rw [isHammingLipschitz_iff_setCoord]
  refine ⟨hM, fun x k ↦ ?_⟩
  exact boolCubeLog_norm_sub_le hcont hne (fun hs ht hst ↦ hedges x k hs ht hst)

/-! ### Conditional partition function on `[0, 1]^J` and expectation factorization -/

/-- Solid-cube conditional partition function `Ψ(y) = E_{Jᶜ} [exp (∑_i φ_i(· | y))]` extending
the conditional expectation from `{0, 1}^J` to `ℝ^J`. -/
noncomputable def condCubePartition {ι : Type*} (J : Set ι) [Fintype J]
    (p : unitInterval) {m : ℕ}
    (φ : Fin m → (ι → Bool) → ℂ) (y : J → ℝ) : ℂ :=
  ∫ z : (Jᶜ : Set ι) → Bool,
    Complex.exp (∑ i : Fin m, condCubeExt J (φ i) y z) ∂bernoulliHomMeasure (Jᶜ : Set ι) p

/-- Unapplied definitional equation for `condCubePartition`. -/
theorem condCubePartition_def {ι : Type*} (J : Set ι) [Fintype J]
    (p : unitInterval) {m : ℕ} (φ : Fin m → (ι → Bool) → ℂ) :
    condCubePartition J p φ = fun y ↦
      ∫ z : (Jᶜ : Set ι) → Bool,
        Complex.exp (∑ i : Fin m, condCubeExt J (φ i) y z)
        ∂bernoulliHomMeasure (Jᶜ : Set ι) p := by
  rfl

/-- Pointwise evaluation of `condCubePartition`. -/
@[grind =]
theorem condCubePartition_apply {ι : Type*} (J : Set ι) [Fintype J]
    (p : unitInterval) {m : ℕ} (φ : Fin m → (ι → Bool) → ℂ) (y : J → ℝ) :
    condCubePartition J p φ y =
      ∫ z : (Jᶜ : Set ι) → Bool,
        Complex.exp (∑ i : Fin m, condCubeExt J (φ i) y z)
        ∂bernoulliHomMeasure (Jᶜ : Set ι) p := by
  rfl

/-- At Boolean vertices `y = boolToCube x`, `condCubePartition` equals the conditional expectation
given `x : J → Bool`. -/
@[simp]
theorem condCubePartition_boolToCube {ι : Type*} (J : Set ι) [Fintype J]
    (p : unitInterval) {m : ℕ} (φ : Fin m → (ι → Bool) → ℂ) (x : J → Bool) :
    condCubePartition J p φ (boolToCube x) =
      ∫ z : (Jᶜ : Set ι) → Bool,
        Complex.exp (∑ i : Fin m, φ i (joinSetConfig J (x, z)))
        ∂bernoulliHomMeasure (Jᶜ : Set ι) p := by
  simp only [condCubePartition_apply, condCubeExt_boolToCube]

/-- Continuity of `condCubePartition J p φ` on `J → ℝ`. -/
theorem continuous_condCubePartition {ι : Type*} [Finite ι] (J : Set ι) [Fintype J]
    (p : unitInterval) {m : ℕ} (φ : Fin m → (ι → Bool) → ℂ) :
    Continuous (condCubePartition J p φ) := by
  classical
  let _ : Fintype (Jᶜ : Set ι) := Fintype.ofFinite (Jᶜ : Set ι)
  let _ : Fintype ((Jᶜ : Set ι) → Bool) := Fintype.ofFinite ((Jᶜ : Set ι) → Bool)
  let w : ((Jᶜ : Set ι) → Bool) → ℝ := fun z ↦
    ∏ j : (Jᶜ : Set ι), (p : ℝ) ^ (z j).toNat * (1 - (p : ℝ)) ^ (1 - (z j).toNat)
  have heq : condCubePartition J p φ = fun y : J → ℝ ↦
      ∑ z : (Jᶜ : Set ι) → Bool,
        (w z : ℂ) * Complex.exp (∑ i : Fin m, condCubeExt J (φ i) y z) := by
    ext y
    rw [condCubePartition_apply, integral_bernoulliHomMeasure_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp [w, Complex.real_smul]
  rw [heq]
  refine continuous_finsetSum Finset.univ fun z _ ↦ ?_
  refine continuous_const.mul (Complex.continuous_exp.comp ?_)
  exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_condCubeExt_apply J (φ i) z

/-- Canonical restriction of `φ : (ι → Bool) → β` to `J → Bool` obtained by padding outside `J`
with `false`. -/
noncomputable def projSetFun {ι β : Type*} (J : Set ι) (φ : (ι → Bool) → β)
    (x₁ : J → Bool) : β :=
  φ (joinSetConfig J (x₁, fun _ ↦ false))

/-- Unapplied definitional equation for `projSetFun`. -/
theorem projSetFun_def {ι β : Type*} (J : Set ι) (φ : (ι → Bool) → β) :
    projSetFun J φ = fun x₁ ↦ φ (joinSetConfig J (x₁, fun _ ↦ false)) := by
  rfl

/-- Pointwise evaluation of `projSetFun`. -/
@[simp, grind =]
theorem projSetFun_apply {ι β : Type*} (J : Set ι) (φ : (ι → Bool) → β) (x₁ : J → Bool) :
    projSetFun J φ x₁ = φ (joinSetConfig J (x₁, fun _ ↦ false)) := by
  rfl

/-- When `φ` depends only on `J`, `projSetFun J φ x₁` agrees with `φ (joinSetConfig J (x₁, x₂))`
for every `x₂ : (Jᶜ : Set ι) → Bool`. -/
theorem projSetFun_eq_joinSetConfig_of_dependsOnlyOn {ι β : Type*} {J : Set ι}
    {φ : (ι → Bool) → β} (hφ : DependsOnlyOn φ J) (x₁ : J → Bool)
    (x₂ : (Jᶜ : Set ι) → Bool) :
    projSetFun J φ x₁ = φ (joinSetConfig J (x₁, x₂)) := by
  rw [projSetFun_apply]
  refine hφ.eq_of_eqOn fun j hj ↦ ?_
  rw [joinSetConfig_of_mem J _ hj, joinSetConfig_of_mem J _ hj]

/-- `projSetFun` preserves Hamming-Lipschitz constants. -/
theorem isHammingLipschitz_projSetFun {ι F : Type*} [Fintype ι] [SeminormedAddCommGroup F]
    {L : ℝ} {φ : (ι → Bool) → F} (hφ : IsHammingLipschitz L φ) (J : Set ι) [Fintype J] :
    IsHammingLipschitz L (projSetFun J φ) :=
  hφ.restrict_set J (fun _ ↦ false)

/-- Pointwise difference bounds transfer from `ι → Bool` to `J → Bool` under `projSetFun`. -/
theorem norm_projSetFun_sub_le {ι F : Type*} [SeminormedAddCommGroup F] (J : Set ι)
    {φ φHat : (ι → Bool) → F} {τ : ℝ} (hdiff : ∀ x : ι → Bool, ‖φHat x - φ x‖ ≤ τ)
    (x₁ : J → Bool) :
    ‖projSetFun J φHat x₁ - projSetFun J φ x₁‖ ≤ τ :=
  hdiff (joinSetConfig J (x₁, fun _ ↦ false))

/-- Expectation reduction for a function depending only on `J : Set ι`: integrating over
`ι → Bool` equals integrating `projSetFun J φ` over `J → Bool`. -/
theorem integral_bernoulliHomMeasure_of_dependsOnlyOn {ι : Type*} [Finite ι]
    (J : Set ι) (p : unitInterval) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : (ι → Bool) → E} (hφ : DependsOnlyOn φ J) :
    ∫ x : ι → Bool, φ x ∂bernoulliHomMeasure ι p =
      ∫ x₁ : J → Bool, projSetFun J φ x₁ ∂bernoulliHomMeasure J p := by
  rw [integral_bernoulliHomMeasure_split J p φ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ ↦ ?_)
  dsimp only
  have hconst : (fun x₂ : (Jᶜ : Set ι) → Bool ↦ φ (joinSetConfig J (x₁, x₂))) =
      fun _ ↦ projSetFun J φ x₁ :=
    funext fun x₂ ↦ (projSetFun_eq_joinSetConfig_of_dependsOnlyOn hφ x₁ x₂).symm
  rw [hconst, integral_const]
  simp

/-- Conditional expectation factorization: if `φ_m` depends only on `J` and `Complex.exp (ψ x₁)`
equals the conditional expectation of `Complex.exp (g (joinSetConfig J (x₁, ·)))` given `x₁`, then
`E_ι [exp (φ_m + g)] = E_J [exp (projSetFun J φ_m + ψ)]`. -/
theorem integral_bernoulliHomMeasure_exp_add_cond {ι : Type*} [Finite ι]
    (J : Set ι) (p : unitInterval) {φ_m g : (ι → Bool) → ℂ} {ψ : (J → Bool) → ℂ}
    (hφ_m : DependsOnlyOn φ_m J)
    (hψ : ∀ x₁ : J → Bool, Complex.exp (ψ x₁) =
      ∫ x₂ : (Jᶜ : Set ι) → Bool,
        Complex.exp (g (joinSetConfig J (x₁, x₂))) ∂bernoulliHomMeasure (Jᶜ : Set ι) p) :
    ∫ x : ι → Bool, Complex.exp (φ_m x + g x) ∂bernoulliHomMeasure ι p =
      ∫ x₁ : J → Bool, Complex.exp (projSetFun J φ_m x₁ + ψ x₁) ∂bernoulliHomMeasure J p := by
  rw [integral_bernoulliHomMeasure_split J p]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ ↦ ?_)
  dsimp only
  have hinner : (fun x₂ : (Jᶜ : Set ι) → Bool ↦
        Complex.exp (φ_m (joinSetConfig J (x₁, x₂)) + g (joinSetConfig J (x₁, x₂)))) =
      fun x₂ ↦ Complex.exp (projSetFun J φ_m x₁) *
        Complex.exp (g (joinSetConfig J (x₁, x₂))) := by
    ext x₂
    rw [← projSetFun_eq_joinSetConfig_of_dependsOnlyOn hφ_m x₁ x₂, Complex.exp_add]
  rw [hinner, integral_const_mul, ← hψ x₁, ← Complex.exp_add]

end Papers.arxiv_2608_03687
