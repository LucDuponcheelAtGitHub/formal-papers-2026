module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2609_16481.AnnulusSpaces
public import Papers.arxiv_2609_16481.RadialH10Deriv
public import Papers.arxiv_2609_16481.SubintervalSpaces
public import TauCeti.Analysis.Sobolev.W1p.ChainRule
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Annulus Ground-State Positivity and Hopf Boundary Signs (`arXiv:2609.16481`)

Away-from-origin weighted Sturm--Liouville ground-state positivity, eigenvalue simplicity, and
Hopf boundary derivative signs on $(a, b)$ ($0 < a < b \le R$), together with shared Carathéodory
uniqueness and 1D weak-to-classical ODE regularity helpers under standard Lean axioms for Zhibo
Cheng, Yuchao He, Sunan Wang, and Yonghui Xia, *Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching*
(`arXiv:2609.16481v2`, `radial_inverse_nodal260916.tex`).

## Main declarations

- **Shared variational & 1D ODE helpers**: `eq_mul_inner_of_rayleigh_eq`,
  `gradient_posPart_add_neg_sq_ae`, `sl_eq_zero_on_Icc`, `weak_sl_regularity_Icc`,
  `strict_sign_of_continuousOn_Ioo`.
- **Annulus ground states & Hopf signs**: `annulusRep`, `annulusEigDerivRep`,
  `annulus_eigfun_regularity`, `annulus_eigenvalue_simple`, `annulusGroundState`,
  `annulusGroundState_pos`, `annulusGroundState_deriv_left_pos`,
  `annulusGroundState_deriv_right_neg`, `eq_annulusFirstEig_of_eigfun_ne_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Bornology Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Variational Euler--Lagrange, Carathéodory Uniqueness, and 1D Weak-to-Classical ODE -/

/-- Any vector achieving the Rayleigh lower bound `a u u = lam * ‖J u‖²` of a symmetric bilinear
form satisfies the weak Euler--Lagrange equation `a u v = lam * ⟪J u, J v⟫` for all `v`. -/
theorem eq_mul_inner_of_rayleigh_eq {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    (hsymm : ∀ u v, a u v = a v u) {lam : ℝ} (hlow : ∀ w : V, lam * ‖J w‖ ^ 2 ≤ a w w)
    {u : V} (hu : a u u = lam * ‖J u‖ ^ 2) (v : V) :
    a u v = lam * ⟪J u, J v⟫_ℝ := by
  let Δ : ℝ := a u v - lam * ⟪J u, J v⟫_ℝ
  let C : ℝ := a v v - lam * ‖J v‖ ^ 2
  let D : ℝ := |C| + 1
  have hD : 0 < D := by positivity
  let t : ℝ := -Δ / D
  have hquad : 0 ≤ 2 * t * Δ + t ^ 2 * C := by
    have h1 := hlow (u + t • v)
    have hJ : ‖J (u + t • v)‖ ^ 2 = ‖J u‖ ^ 2 + 2 * t * ⟪J u, J v⟫_ℝ + t ^ 2 * ‖J v‖ ^ 2 := by
      rw [map_add, map_smul, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      ring
    have ha : a (u + t • v) (u + t • v) = a u u + 2 * t * a u v + t ^ 2 * a v v := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm v u]
      ring
    rw [hJ, ha, hu] at h1
    dsimp [Δ, C]; linarith
  have hcalc : 2 * t * Δ + t ^ 2 * C = (Δ ^ 2 / D ^ 2) * (C - 2 * D) := by
    dsimp [t]; field_simp [hD.ne']; ring
  have hCD : C - 2 * D < 0 := by dsimp [D]; linarith [le_abs_self C]
  have hΔ0 : Δ ^ 2 ≤ 0 := by
    by_contra hpos
    have hpos' : 0 < Δ ^ 2 / D ^ 2 := div_pos (lt_of_not_ge hpos) (sq_pos_of_pos hD)
    linarith [mul_neg_of_pos_of_neg hpos' hCD]
  have hΔ : Δ = 0 := sq_eq_zero_iff.mp (le_antisymm hΔ0 (sq_nonneg Δ))
  linarith [show Δ = a u v - lam * ⟪J u, J v⟫_ℝ from rfl]

/-- Pointwise gradient norm identity `‖∇(|u|) x‖² = ‖∇u x‖²` almost everywhere on `Ω`. -/
theorem gradient_posPart_add_neg_sq_ae {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} (u : TauCeti.W1p μ Ω 2) :
    ∀ᵐ x ∂μ.restrict Ω,
      ‖TauCeti.W1p.gradient (TauCeti.W1p.posPart ENNReal.ofNat_ne_top u +
          TauCeti.W1p.posPart ENNReal.ofNat_ne_top (-u)) x‖ ^ 2 =
        ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  have hp : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := ENNReal.ofNat_ne_top
  rw [TauCeti.W1p.gradient_add]
  filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient (TauCeti.W1p.posPart hp u))
      (TauCeti.W1p.gradient (TauCeti.W1p.posPart hp (-u))),
    TauCeti.W1p.gradient_posPart_ae hp u, TauCeti.W1p.gradient_posPart_ae hp (-u),
    TauCeti.W1p.value_neg_ae u,
    Lp.coeFn_neg (TauCeti.W1p.gradient u),
    TauCeti.W1p.gradient_ae_eq_zero_on_level_set hp u 0] with x hadd hgp hgn hvn hgn_neg hlev
  rw [hadd, Pi.add_apply, hgp, hgn]
  rcases lt_trichotomy 0 (TauCeti.W1p.value u x) with hpos | heq | hneg
  · have hn0 : ¬ (0 < TauCeti.W1p.value (-u) x) := by rw [hvn, Pi.neg_apply]; linarith
    rw [Set.indicator_of_mem (show x ∈ {y | 0 < TauCeti.W1p.value u y} from hpos),
      Set.indicator_of_notMem (show x ∉ {y | 0 < TauCeti.W1p.value (-u) y} from hn0), add_zero]
  · have hp0 : ¬ (0 < TauCeti.W1p.value u x) := by linarith
    have hn0 : ¬ (0 < TauCeti.W1p.value (-u) x) := by rw [hvn, Pi.neg_apply]; linarith
    rw [Set.indicator_of_notMem (show x ∉ {y | 0 < TauCeti.W1p.value u y} from hp0),
      Set.indicator_of_notMem (show x ∉ {y | 0 < TauCeti.W1p.value (-u) y} from hn0),
      add_zero, hlev heq.symm]
  · have hp0 : ¬ (0 < TauCeti.W1p.value u x) := by linarith
    have hn0 : 0 < TauCeti.W1p.value (-u) x := by rw [hvn, Pi.neg_apply]; linarith
    rw [Set.indicator_of_notMem (show x ∉ {y | 0 < TauCeti.W1p.value u y} from hp0),
      Set.indicator_of_mem (show x ∈ {y | 0 < TauCeti.W1p.value (-u) y} from hn0), zero_add,
      TauCeti.W1p.gradient_neg, hgn_neg, Pi.neg_apply, norm_neg]

/-- **Carathéodory uniqueness for 1D Sturm--Liouville systems with `L¹` coefficients**: if
`(u, u₁)` is continuous on `[a, b]` and satisfies the integral Volterra bound with nonnegative
integrable rate `K`, then vanishing at a single point `r₀ ∈ [a, b]` forces `u = 0` and `u₁ = 0`
on all of `[a, b]`. -/
private lemma caratheodory_eq_zero_on_Icc {a b r₀ : ℝ} {u u₁ K : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b)) (hu₁ : ContinuousOn u₁ (Icc a b))
    (hK_int : IntegrableOn K (Icc a b) volume) (hK_nn : ∀ r ∈ Icc a b, 0 ≤ K r)
    (hvol : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |u t - u s| + |u₁ t - u₁ s| ≤ |∫ τ in s..t, K τ * (|u τ| + |u₁ τ|)|)
    (hr₀ : r₀ ∈ Icc a b) (hu0 : u r₀ = 0) (hu₁0 : u₁ r₀ = 0) :
    ∀ r ∈ Icc a b, u r = 0 ∧ u₁ r = 0 := by
  have hab : a ≤ b := hr₀.1.trans hr₀.2
  let φ : ℝ → ℝ := fun τ ↦ |u τ| + |u₁ τ|
  have hφ_cont : ContinuousOn φ (Icc a b) := hu.abs.add hu₁.abs
  have hK_ii : IntervalIntegrable K volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hK_int
  let F : ℝ → ℝ := fun t ↦ ∫ τ in a..t, K τ
  have hF_cont : ContinuousOn F (Icc a b) := by
    simpa only [F, uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' hK_ii left_mem_uIcc
  obtain ⟨δ, hδ, hF_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hF_cont) (1 / 2) (by norm_num)
  have hstep : ∀ {s : ℝ}, s ∈ Icc a b → u s = 0 → u₁ s = 0 →
      ∀ t ∈ Icc a b, |t - s| ≤ δ / 2 → u t = 0 ∧ u₁ t = 0 := by
    intro s hs hus hu₁s t ht hts
    let c := max a (s - δ / 2); let d := min b (s + δ / 2)
    have hcs : c ≤ s := max_le hs.1 (by linarith)
    have hsd : s ≤ d := le_min hs.2 (by linarith)
    have hcd_sub : Icc c d ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    obtain ⟨tM, htM_mem, htM_max⟩ := isCompact_Icc.exists_isMaxOn ⟨s, hcs, hsd⟩
      (hφ_cont.mono hcd_sub)
    have htM_ab : tM ∈ Icc a b := hcd_sub htM_mem
    have hdist : dist tM s < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : s - δ / 2 ≤ tM := (le_max_right a _).trans htM_mem.1
      have h2 : tM ≤ s + δ / 2 := htM_mem.2.trans (min_le_right b _)
      exact ⟨by linarith, by linarith⟩
    have hF_le : |∫ τ in s..tM, K τ| ≤ 1 / 2 := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals (a := a) (b := s) (c := tM)
        (hK_ii.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab) hs))
        (hK_ii.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc hs htM_ab))
      have heq : ∫ τ in s..tM, K τ = F tM - F s := by dsimp [F]; linarith
      rw [heq, ← Real.dist_eq]; exact (hF_uc tM htM_ab s hs hdist).le
    have hφ_max_le : φ tM ≤ (1 / 2) * φ tM := by
      have hv := hvol s hs tM htM_ab
      rw [hus, hu₁s, sub_zero, sub_zero] at hv
      have hint_Kφ : IntervalIntegrable (fun τ ↦ K τ * φ τ) volume s tM := by
        refine (IntegrableOn.mul_continuousOn (hK_int.mono_set ?_) (hφ_cont.mono ?_)
          isCompact_uIcc).intervalIntegrable
        all_goals exact uIcc_subset_Icc hs htM_ab
      have hint_KM : IntervalIntegrable (fun τ ↦ K τ * φ tM) volume s tM :=
        (hK_ii.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc hs htM_ab)).mul_const _
      have hmono_int : |∫ τ in s..tM, K τ * φ τ| ≤ φ tM * |∫ τ in s..tM, K τ| := by
        rcases le_total s tM with hstM | htMs
        · rw [abs_of_nonneg (integral_nonneg hstM fun τ hτ ↦ mul_nonneg
              (hK_nn τ (uIcc_subset_Icc hs htM_ab (uIcc_of_le hstM ▸ hτ)))
              (by dsimp [φ]; positivity)),
            abs_of_nonneg (integral_nonneg hstM fun τ hτ ↦
              hK_nn τ (uIcc_subset_Icc hs htM_ab (uIcc_of_le hstM ▸ hτ))),
            mul_comm, ← intervalIntegral.integral_mul_const]
          exact intervalIntegral.integral_mono_on hstM hint_Kφ hint_KM fun τ hτ ↦
            mul_le_mul_of_nonneg_left (isMaxOn_iff.mp htM_max τ
              (Icc_subset_Icc (by linarith [hcs]) (by linarith [htM_mem.2]) hτ))
              (hK_nn τ (uIcc_subset_Icc hs htM_ab (uIcc_of_le hstM ▸ hτ)))
        · rw [intervalIntegral.integral_symm tM s,
            intervalIntegral.integral_symm tM s (μ := volume) (f := K), abs_neg, abs_neg,
            abs_of_nonneg (integral_nonneg htMs fun τ hτ ↦ mul_nonneg
              (hK_nn τ (uIcc_subset_Icc hs htM_ab (uIcc_of_ge htMs ▸ hτ)))
              (by positivity)),
            abs_of_nonneg (integral_nonneg htMs fun τ hτ ↦
              hK_nn τ (uIcc_subset_Icc hs htM_ab (uIcc_of_ge htMs ▸ hτ))),
            mul_comm, ← intervalIntegral.integral_mul_const]
          exact intervalIntegral.integral_mono_on htMs hint_Kφ.symm hint_KM.symm fun τ hτ ↦
            mul_le_mul_of_nonneg_left (isMaxOn_iff.mp htM_max τ
              (Icc_subset_Icc (by linarith [htM_mem.1]) (by linarith [hsd]) hτ))
              (hK_nn τ (uIcc_subset_Icc hs htM_ab (uIcc_of_ge htMs ▸ hτ)))
      calc φ tM ≤ |∫ τ in s..tM, K τ * φ τ| := hv
        _ ≤ φ tM * |∫ τ in s..tM, K τ| := hmono_int
        _ ≤ φ tM * (1 / 2) := mul_le_mul_of_nonneg_left hF_le (by dsimp [φ]; positivity)
        _ = (1 / 2) * φ tM := by ring
    have ht_cd : t ∈ Icc c d := by
      obtain ⟨h1, h2⟩ := abs_le.mp hts
      exact ⟨max_le ht.1 (by linarith), le_min ht.2 (by linarith)⟩
    have hφt_le : φ t ≤ 0 := by linarith [isMaxOn_iff.mp htM_max t ht_cd, hφ_max_le]
    have h1 : 0 ≤ |u t| := abs_nonneg _
    have h2 : 0 ≤ |u₁ t| := abs_nonneg _
    dsimp [φ] at hφt_le
    exact ⟨abs_eq_zero.mp (by linarith), abs_eq_zero.mp (by linarith)⟩
  have hind : ∀ m : ℕ, ∀ t ∈ Icc a b, |t - r₀| ≤ (m : ℝ) * (δ / 2) → u t = 0 ∧ u₁ t = 0 := by
    intro m; induction m with
    | zero =>
      intro t _ h0
      obtain rfl : t = r₀ := sub_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm (by simpa using h0) (abs_nonneg _)))
      exact ⟨hu0, hu₁0⟩
    | succ m ih =>
      intro t ht hm
      let c : ℝ := (m : ℝ) * (δ / 2)
      let s : ℝ := max (r₀ - c) (min (r₀ + c) t)
      have hc : 0 ≤ c := by positivity
      have hs_mem : s ∈ Icc a b := ⟨le_max_of_le_right (le_min (by linarith [hr₀.1]) ht.1),
        max_le (by linarith [hr₀.2]) (min_le_of_right_le ht.2)⟩
      have hs_m : |s - r₀| ≤ c := abs_le.mpr
        ⟨by have := le_max_left (r₀ - c) (min (r₀ + c) t); dsimp [s]; linarith,
         by have := max_le (by linarith : r₀ - c ≤ r₀ + c) (min_le_left (r₀ + c) t)
            dsimp [s]; linarith⟩
      have hts : |t - s| ≤ δ / 2 := by
        obtain ⟨h1, h2⟩ := abs_le.mp hm
        rw [Nat.cast_succ] at h1 h2; dsimp [s]
        rcases le_total (r₀ + c) t with hrt | hrt
        · rw [min_eq_left hrt, max_eq_right (by linarith), abs_le]
          exact ⟨by dsimp [c] at *; linarith, by dsimp [c] at *; linarith⟩
        · rw [min_eq_right hrt]
          rcases le_total (r₀ - c) t with hlt | hlt
          · rw [max_eq_right hlt, sub_self, abs_zero]; positivity
          · rw [max_eq_left hlt, abs_le]
            exact ⟨by dsimp [c] at *; linarith, by dsimp [c] at *; linarith⟩
      obtain ⟨hus, hu₁s⟩ := ih s hs_mem hs_m
      exact hstep hs_mem hus hu₁s t ht hts
  obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / (δ / 2))
  exact fun r hr ↦ hind m r hr ((abs_le.mpr ⟨by linarith [hr.1, hr₀.2],
    by linarith [hr.2, hr₀.1]⟩).trans ((div_lt_iff₀ (half_pos hδ)).mp hm).le)

/-- Initial-value uniqueness `(u r₀, d r₀) = (0, 0) → u = 0 ∧ d = 0` on `[a, b]` (`0 < a < b`)
for the integrated Sturm--Liouville system with `L¹` potential `q_fn`. -/
theorem sl_eq_zero_on_Icc {n : ℕ} {a b r₀ lam : ℝ} {q_fn u d : ℝ → ℝ}
    (ha : 0 < a) (hu : ContinuousOn u (Icc a b)) (hd : ContinuousOn d (Icc a b))
    (hq_int : IntegrableOn (fun r ↦ radialWeight n r * q_fn r) (Ioo a b) volume)
    (hu_ftc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, u t - u s = ∫ τ in s..t, d τ)
    (hd_ftc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      radialWeight n t * d t - radialWeight n s * d s =
        ∫ τ in s..t, radialWeight n τ * (q_fn τ - lam) * u τ)
    (hr₀ : r₀ ∈ Icc a b) (hu0 : u r₀ = 0) (hd0 : d r₀ = 0) :
    ∀ r ∈ Icc a b, u r = 0 ∧ d r = 0 := by
  have hw_cont : ContinuousOn (radialWeight n) (Icc a b) := by
    rw [show radialWeight n = fun r ↦ r ^ (n - 1) from funext (radialWeight_def n)]
    exact continuousOn_pow (n - 1)
  have hw_pos : ∀ r ∈ Icc a b, 0 < radialWeight n r := fun r hr ↦
    radialWeight_pos (ha.trans_le hr.1)
  let u₁ : ℝ → ℝ := fun r ↦ radialWeight n r * d r
  have hu₁_cont : ContinuousOn u₁ (Icc a b) := hw_cont.mul hd
  have hqlam_int : IntegrableOn (fun r ↦ |radialWeight n r * (q_fn r - lam)|) (Icc a b) volume := by
    have h1 : IntegrableOn (fun r ↦ radialWeight n r * q_fn r) (Icc a b) volume := by
      rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    have h2 : IntegrableOn (fun r ↦ radialWeight n r * lam) (Icc a b) volume :=
      (hw_cont.mul continuousOn_const).integrableOn_Icc
    have h3 : IntegrableOn (fun r ↦ radialWeight n r * (q_fn r - lam)) (Icc a b) volume :=
      (h1.sub h2).congr_fun (fun r _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Icc
    exact IntegrableOn.congr_fun h3.norm (fun r _ ↦ Real.norm_eq_abs _) measurableSet_Icc
  let K : ℝ → ℝ := fun r ↦ (radialWeight n r)⁻¹ + |radialWeight n r * (q_fn r - lam)|
  have hK_int : IntegrableOn K (Icc a b) volume :=
    (hw_cont.inv₀ fun r hr ↦ (hw_pos r hr).ne').integrableOn_Icc.add hqlam_int
  have hK_nn : ∀ r ∈ Icc a b, 0 ≤ K r := fun r hr ↦
    add_nonneg (inv_nonneg.mpr (hw_pos r hr).le) (abs_nonneg _)
  have hvol : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |u t - u s| + |u₁ t - u₁ s| ≤ |∫ τ in s..t, K τ * (|u τ| + |u₁ τ|)| := by
    intro s hs t ht
    wlog hst : s ≤ t generalizing s t
    · rw [abs_sub_comm (u t), abs_sub_comm (u₁ t), intervalIntegral.integral_symm t s, abs_neg]
      exact this t ht s hs (le_of_not_ge hst)
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    have hi1 : IntervalIntegrable (fun τ ↦ |d τ|) volume s t :=
      ((continuous_abs.comp_continuousOn hd).mono hsub).intervalIntegrable_of_Icc hst
    have hi2 : IntervalIntegrable (fun τ ↦ |radialWeight n τ * (q_fn τ - lam) * u τ|)
        volume s t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
      exact ((hqlam_int.mono_set hsub).mul_continuousOn
        ((continuous_abs.comp_continuousOn hu).mono hsub) isCompact_Icc).congr_fun
          (fun τ _ ↦ by dsimp only [Pi.mul_apply, Function.comp_apply]; rw [← abs_mul])
          measurableSet_Icc
    have hiK : IntervalIntegrable (fun τ ↦ K τ * (|u τ| + |u₁ τ|)) volume s t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
      exact (hK_int.mono_set hsub).mul_continuousOn
        (((continuous_abs.comp_continuousOn hu).add
          (continuous_abs.comp_continuousOn hu₁_cont)).mono hsub) isCompact_Icc
    rw [hu_ftc s hs t ht, show u₁ t - u₁ s = radialWeight n t * d t - radialWeight n s * d s
      from rfl, hd_ftc s hs t ht]
    have hle1 : |∫ τ in s..t, d τ| ≤ ∫ τ in s..t, |d τ| :=
      intervalIntegral.abs_integral_le_integral_abs hst
    have hle2 : |∫ τ in s..t, radialWeight n τ * (q_fn τ - lam) * u τ| ≤
        ∫ τ in s..t, |radialWeight n τ * (q_fn τ - lam) * u τ| :=
      intervalIntegral.abs_integral_le_integral_abs hst
    have hle3 : (∫ τ in s..t, |d τ|) +
        (∫ τ in s..t, |radialWeight n τ * (q_fn τ - lam) * u τ|) ≤
        ∫ τ in s..t, K τ * (|u τ| + |u₁ τ|) := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_mono_on hst (hi1.add hi2) hiK fun τ hτ ↦ ?_
      have hwτ : 0 < radialWeight n τ := hw_pos τ (hsub hτ)
      have hd_eq : |d τ| = (radialWeight n τ)⁻¹ * |u₁ τ| := by
        dsimp [u₁]; rw [abs_mul, abs_of_pos hwτ, ← mul_assoc, inv_mul_cancel₀ hwτ.ne', one_mul]
      set U₁ : ℝ := |u₁ τ|
      have hU₁ : 0 ≤ U₁ := abs_nonneg _
      change |d τ| + |radialWeight n τ * (q_fn τ - lam) * u τ| ≤
        ((radialWeight n τ)⁻¹ + |radialWeight n τ * (q_fn τ - lam)|) * (|u τ| + U₁)
      rw [hd_eq, abs_mul]
      nlinarith [inv_nonneg.mpr hwτ.le, abs_nonneg (u τ), hU₁,
        abs_nonneg (radialWeight n τ * (q_fn τ - lam))]
    have hpos_int : 0 ≤ ∫ τ in s..t, K τ * (|u τ| + |u₁ τ|) :=
      integral_nonneg hst fun τ hτ ↦ mul_nonneg (hK_nn τ (hsub hτ)) (by positivity)
    rw [abs_of_nonneg hpos_int]
    linarith
  have hzero := caratheodory_eq_zero_on_Icc hu hu₁_cont hK_int hK_nn hvol hr₀ hu0
    (by dsimp [u₁]; rw [hd0, mul_zero])
  intro r hr
  obtain ⟨hur, hu₁r⟩ := hzero r hr
  exact ⟨hur, (mul_eq_zero.mp hu₁r).resolve_left (hw_pos r hr).ne'⟩

/-- Shared 1D weak-to-classical Sturm--Liouville regularity on `[a, b]` (`0 < a < b`): upgrades a
weak solution `(u_rep, u_deriv)` of `(w u_deriv)' = w (q - lam) u_rep` on `(a, b)` to `C¹([a, b])`
regularity of `u_rep` with continuous derivative `derivWithin u_rep (Icc a b)` and AC
quasi-derivative `w * derivWithin u_rep (Icc a b)`. -/
theorem weak_sl_regularity_Icc {n : ℕ} {a b lam : ℝ} {q_fn u_rep u_deriv : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (hu_cont : ContinuousOn u_rep (Icc a b))
    (hu_ftc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∫ τ in s..t, u_deriv τ = u_rep t - u_rep s)
    (hq_int : IntegrableOn (fun r ↦ radialWeight n r * q_fn r) (Ioo a b) volume)
    (hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun r ↦ radialWeight n r * u_deriv r)
      (fun r ↦ radialWeight n r * (q_fn r - lam) * u_rep r) 1) :
    let d := derivWithin u_rep (Icc a b)
    ContinuousOn d (Icc a b) ∧
    (u_deriv =ᵐ[volume.restrict (Ioo a b)] d) ∧
    (∀ r ∈ Icc a b, HasDerivWithinAt u_rep (d r) (Icc a b) r) ∧
    AbsolutelyContinuousOnInterval (fun r ↦ radialWeight n r * d r) a b ∧
    (∀ᵐ r, r ∈ uIoc a b → HasDerivAt (fun s ↦ radialWeight n s * d s)
      (radialWeight n r * (q_fn r - lam) * u_rep r) r) ∧
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      radialWeight n t * d t - radialWeight n s * d s =
        ∫ τ in s..t, radialWeight n τ * (q_fn τ - lam) * u_rep τ) := by
  intro d
  have hw_cont : ContinuousOn (radialWeight n) (Icc a b) := by
    rw [show radialWeight n = fun r ↦ r ^ (n - 1) from funext (radialWeight_def n)]
    exact continuousOn_pow (n - 1)
  have hw_pos : ∀ r ∈ Icc a b, 0 < radialWeight n r := fun r hr ↦
    radialWeight_pos (ha.trans_le hr.1)
  have hqlam_int : IntegrableOn (fun r ↦ radialWeight n r * (q_fn r - lam)) (Icc a b) volume := by
    have h1 : IntegrableOn (fun r ↦ radialWeight n r * q_fn r) (Icc a b) volume := by
      rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    have h2 : IntegrableOn (fun r ↦ radialWeight n r * lam) (Icc a b) volume :=
      (hw_cont.mul continuousOn_const).integrableOn_Icc
    exact (h1.sub h2).congr_fun (fun r _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Icc
  let g : ℝ → ℝ := fun r ↦ radialWeight n r * (q_fn r - lam) * u_rep r
  have hg_int_Icc : IntegrableOn g (Icc a b) volume :=
    hqlam_int.mul_continuousOn hu_cont isCompact_Icc
  have hg_int : IntegrableOn g (Ioo a b) volume := hg_int_Icc.mono_set Ioo_subset_Icc_self
  obtain ⟨W, hW_cont, hW_ae⟩ := hweak.exists_continuousOn_ae_eq hg_int
  let D : ℝ → ℝ := fun r ↦ (radialWeight n r)⁻¹ * W r
  have hD_cont : ContinuousOn D (Icc a b) :=
    (hw_cont.inv₀ fun r hr ↦ (hw_pos r hr).ne').mul hW_cont
  have hWD : ∀ r ∈ Icc a b, radialWeight n r * D r = W r := fun r hr ↦ by
    dsimp [D]; rw [← mul_assoc, mul_inv_cancel₀ (hw_pos r hr).ne', one_mul]
  have hud_ae : u_deriv =ᵐ[volume.restrict (Ioo a b)] D := by
    filter_upwards [hW_ae, ae_restrict_mem measurableSet_Ioo] with r hr hrI
    dsimp [D]; rw [← hr, ← mul_assoc, inv_mul_cancel₀ (hw_pos r (Ioo_subset_Icc_self hrI)).ne',
      one_mul]
  have hu_eq_prim : ∀ t ∈ Icc a b, u_rep t = u_rep a + ∫ τ in a..t, D τ := fun t ht ↦ by
    have hftc := hu_ftc a (left_mem_Icc.mpr hab.le) t ht
    have hcongr : ∫ τ in a..t, u_deriv τ = ∫ τ in a..t, D τ := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_ae measurableSet_Ioo
        ((ae_restrict_iff' measurableSet_Ioo).mp
          (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hud_ae))
    linarith
  have hD_ii : IntervalIntegrable D volume a b := hD_cont.intervalIntegrable_of_Icc hab.le
  have hderiv_D : ∀ r ∈ Icc a b, HasDerivWithinAt u_rep (D r) (Icc a b) r := fun r hr ↦ by
    let _ : Fact (r ∈ Icc a b) := ⟨hr⟩
    have hp : HasDerivWithinAt (fun t ↦ u_rep a + ∫ τ in a..t, D τ) (D r) (Icc a b) r := by
      have h1 : HasDerivWithinAt (fun t ↦ ∫ τ in a..t, D τ) (D r) (Icc a b) r :=
        intervalIntegral.integral_hasDerivWithinAt_right
          (hD_ii.mono_set (by
            rw [uIcc_of_le hab.le, uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2))
          (hD_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
          (hD_cont r hr)
      simpa using h1.const_add (u_rep a)
    exact hp.congr hu_eq_prim (hu_eq_prim r hr)
  have hd_eq : EqOn d D (Icc a b) := fun r hr ↦
    (hderiv_D r hr).derivWithin (uniqueDiffOn_Icc hab r hr)
  have hWd_eq : EqOn W (fun r ↦ radialWeight n r * d r) (Icc a b) := fun r hr ↦ by
    dsimp only; rw [hd_eq hr, hWD r hr]
  have hW_ac := (hweak.absolutelyContinuousOnInterval hg_int hW_cont hW_ae hab.le).congr
    (by rw [uIcc_of_le hab.le]; exact hWd_eq)
  have hW_ftc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      radialWeight n t * d t - radialWeight n s * d s = ∫ τ in s..t, g τ := fun s hs t ht ↦ by
    have h1 : radialWeight n t * d t = W t := (hWd_eq ht).symm
    have h2 : radialWeight n s * d s = W s := (hWd_eq hs).symm
    rw [h1, h2]
    exact (hweak.integral_eq_sub hg_int hW_cont hW_ae hs ht).symm
  have hW_ae_deriv : ∀ᵐ r, r ∈ uIoc a b →
      HasDerivAt (fun s ↦ radialWeight n s * d s) (g r) r := by
    have hne_b : ∀ᵐ r : ℝ ∂volume, r ≠ b := by rw [ae_iff]; simp [measure_singleton b]
    filter_upwards [hweak.ae_hasDerivAt (hW_cont.mono Ioo_subset_Icc_self) hW_ae hab.le,
      hne_b] with r hr hrb hmem
    have hmem' : r ∈ Ioc a b := uIoc_of_le hab.le ▸ hmem
    have hrIoo : r ∈ Ioo a b := ⟨hmem'.1, lt_of_le_of_ne hmem'.2 hrb⟩
    exact (hr hmem).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hrIoo.1 hrIoo.2)
        fun s hs ↦ (hWd_eq (Ioo_subset_Icc_self hs)).symm)
  exact ⟨hD_cont.congr hd_eq,
    hud_ae.trans ((ae_restrict_iff' measurableSet_Ioo).mpr
      (ae_of_all _ fun r hr ↦ (hd_eq (Ioo_subset_Icc_self hr)).symm)),
    fun r hr ↦ hd_eq hr ▸ hderiv_D r hr, hW_ac, hW_ae_deriv, hW_ftc⟩

/-! ### 2. Annulus Principal Eigenfunction Positivity and Hopf Boundary Signs (`0 < a < b`) -/

/-- Canonical continuous representative on `ℝ` of `u ∈ AnnulusH10 a b` (`a < b`), extended by `0`
outside `(a, b)` via `projIcc a b`. -/
def annulusRep {a b : ℝ} (hab : a < b) (u : AnnulusH10 a b) (r : ℝ) : ℝ :=
  TauCeti.W1p.intervalRepresentativeL hab
    (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (projIcc a b hab.le r)

/-- Definitional formula for `annulusRep`. -/
theorem annulusRep_def {a b : ℝ} (hab : a < b) (u : AnnulusH10 a b) (r : ℝ) :
    annulusRep hab u r =
      TauCeti.W1p.intervalRepresentativeL hab
        (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (projIcc a b hab.le r) := by
  rw [annulusRep]

/-- Continuity of `annulusRep hab u` on all of `ℝ`. -/
theorem continuous_annulusRep {a b : ℝ} (hab : a < b) (u : AnnulusH10 a b) :
    Continuous (annulusRep hab u) := by
  rw [funext (annulusRep_def hab u)]
  exact (ContinuousMap.continuous _).comp continuous_projIcc

/-- `annulusRep hab u r = 0` for all `r ≤ a`. -/
theorem annulusRep_eq_zero_of_le {a b : ℝ} (hab : a < b) (u : AnnulusH10 a b) {r : ℝ}
    (hr : r ≤ a) : annulusRep hab u r = 0 := by
  have htr := congrArg Prod.fst (TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab u.2)
  rw [TauCeti.W1p.intervalTraceL_apply] at htr
  rw [annulusRep_def, projIcc_of_le_left hab.le hr]; exact htr

/-- `annulusRep hab u r = 0` for all `b ≤ r`. -/
theorem annulusRep_eq_zero_of_ge {a b : ℝ} (hab : a < b) (u : AnnulusH10 a b) {r : ℝ}
    (hr : b ≤ r) : annulusRep hab u r = 0 := by
  have htr := congrArg Prod.snd (TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab u.2)
  rw [TauCeti.W1p.intervalTraceL_apply] at htr
  rw [annulusRep_def, projIcc_of_right_le hab.le hr]; exact htr

/-- `annulusRep hab u a = 0`. -/
@[simp]
theorem annulusRep_left {a b : ℝ} (hab : a < b) (u : AnnulusH10 a b) :
    annulusRep hab u a = 0 := annulusRep_eq_zero_of_le hab u le_rfl

/-- `annulusRep hab u b = 0`. -/
@[simp]
theorem annulusRep_right {a b : ℝ} (hab : a < b) (u : AnnulusH10 a b) :
    annulusRep hab u b = 0 := annulusRep_eq_zero_of_ge hab u le_rfl

/-- Linearity of `annulusRep` under addition. -/
theorem annulusRep_add {a b : ℝ} (hab : a < b) (u v : AnnulusH10 a b) (r : ℝ) :
    annulusRep hab (u + v) r = annulusRep hab u r + annulusRep hab v r := by
  simp [annulusRep_def]

/-- Linearity of `annulusRep` under scalar multiplication. -/
theorem annulusRep_smul {a b : ℝ} (hab : a < b) (c : ℝ) (u : AnnulusH10 a b) (r : ℝ) :
    annulusRep hab (c • u) r = c * annulusRep hab u r := by
  simp [annulusRep_def]

/-- `annulusRep hab 0 r = 0`. -/
@[simp]
theorem annulusRep_zero {a b : ℝ} (hab : a < b) (r : ℝ) :
    annulusRep hab 0 r = 0 := by
  rw [← zero_smul ℝ (0 : AnnulusH10 a b), annulusRep_smul, zero_mul]

/-- Almost-everywhere agreement of `annulusRep` with `W1p.value` on `(a, b)`. -/
theorem annulusRep_ae_volume {a b : ℝ} (hab : a < b) (u : AnnulusH10 a b) :
    annulusRep hab u =ᵐ[volume.restrict (Ioo a b)]
      TauCeti.W1p.value (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :=
  Filter.EventuallyEq.trans (ae_of_all _ fun r ↦ annulusRep_def hab u r)
    (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab
      (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)).symm

/-- Almost-everywhere agreement of `annulusRep` with `annulusValL` under `radialMeasureOn`. -/
theorem annulusRep_ae {n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (u : AnnulusH10 a b) :
    annulusRep hab u =ᵐ[radialMeasureOn n a b] annulusValL n a b ha hab u :=
  ((Measure.absolutelyContinuous_of_le_smul
    (radialMeasureOn_le_smul_volume (n := n) ha)).ae_eq (annulusRep_ae_volume hab u)).trans
    (annulusValL_ae ha hab u).symm

/-- Extending `u ∈ AnnulusH10 a b` by zero to `(0, R)` yields `radialRep = annulusRep`. -/
theorem radialRep_annulusExtendL {n : ℕ} {a b R : ℝ} (hn : 1 ≤ n) (ha : 0 < a) (hab : a < b)
    (hbR : b ≤ R) (u : AnnulusH10 a b) (r : ℝ) :
    radialRep n R hn (annulusExtendL hn ha hab hbR u) r = annulusRep hab u r := by
  by_cases hr : r ∈ Ioc 0 R
  · have hae : radialRep n R hn (annulusExtendL hn ha hab hbR u) =ᵐ[volume.restrict (Ioo 0 R)]
        annulusRep hab u := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [ae_radialMeasure_iff.mp
          (radialRep_ae_eq_radialValL (annulusExtendL hn ha hab hbR u)),
        ae_radialMeasure_iff.mp (radialValL_annulusExtendL_ae hn ha hab hbR u),
        (ae_radialMeasureOn_iff ha.le).mp (annulusRep_ae (n := n) ha hab u)]
        with s h1 h2 h3 hs
      rw [h1 hs, h2 hs]
      by_cases hsab : s ∈ Ioo a b
      · rw [Set.indicator_of_mem hsab, h3 hsab]
      · rw [Set.indicator_of_notMem hsab]
        rcases le_or_gt s a with hsa | hsa
        · exact (annulusRep_eq_zero_of_le hab u hsa).symm
        · exact (annulusRep_eq_zero_of_ge hab u (le_of_not_gt fun hsb ↦ hsab ⟨hsa, hsb⟩)).symm
    have hc1 := continuousOn_radialRep (hn := hn) (annulusExtendL hn ha hab hbR u)
    have hc2 := (continuous_annulusRep hab u).continuousOn (s := Ioc 0 R)
    exact ((Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hc1.mono Ioo_subset_Ioc_self)
      (hc2.mono Ioo_subset_Ioc_self)).of_subset_closure hc1 hc2 Ioo_subset_Ioc_self
      (Ioc_subset_Icc_self.trans (closure_Ioo (hr.1.trans_le hr.2).ne).ge)) hr
  · rw [radialRep_of_notMem _ hr]
    rcases le_or_gt r 0 with hr0 | hr0
    · exact (annulusRep_eq_zero_of_le hab u (hr0.trans ha.le)).symm
    · exact (annulusRep_eq_zero_of_ge hab u
        (hbR.trans (le_of_not_gt fun hrR ↦ hr ⟨hr0, hrR.le⟩))).symm

/-- Classical 1D derivative `derivWithin (annulusRep hab u) (Icc a b)` on `[a, b]`. -/
def annulusEigDerivRep {a b : ℝ} (hab : a < b) (u : AnnulusH10 a b) (r : ℝ) : ℝ :=
  derivWithin (annulusRep hab u) (Icc a b) r

/-- Definitional formula for `annulusEigDerivRep`. -/
theorem annulusEigDerivRep_def {a b : ℝ} (hab : a < b) (u : AnnulusH10 a b) (r : ℝ) :
    annulusEigDerivRep hab u r = derivWithin (annulusRep hab u) (Icc a b) r := by
  rw [annulusEigDerivRep]

/-- Weak-to-classical ODE regularity on `[a, b]` for any eigenfunction `u ∈ AnnulusH10 a b` of
`annulusForm ha hab q`. -/
theorem annulus_eigfun_regularity {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) {lam : ℝ} {u : AnnulusH10 a b}
    (heig : ∀ v : AnnulusH10 a b, annulusForm ha hab q u v =
      lam * ⟪annulusValL n a b ha hab u, annulusValL n a b ha hab v⟫_ℝ) :
    ContinuousOn (annulusEigDerivRep hab u) (Icc a b) ∧
    (TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) =ᵐ[
      volume.restrict (Ioo a b)] annulusEigDerivRep hab u) ∧
    (∀ r ∈ Icc a b, HasDerivWithinAt (annulusRep hab u) (annulusEigDerivRep hab u r)
      (Icc a b) r) ∧
    AbsolutelyContinuousOnInterval (fun r ↦ radialWeight n r * annulusEigDerivRep hab u r) a b ∧
    (∀ᵐ r, r ∈ uIoc a b → HasDerivAt (fun s ↦ radialWeight n s * annulusEigDerivRep hab u s)
      (radialWeight n r * (q r - lam) * annulusRep hab u r) r) ∧
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      radialWeight n t * annulusEigDerivRep hab u t -
        radialWeight n s * annulusEigDerivRep hab u s =
        ∫ τ in s..t, radialWeight n τ * (q τ - lam) * annulusRep hab u τ) := by
  let uw : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := u
  have hu_ftc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ∫ τ in s..t, TauCeti.W1p.gradient uw τ = annulusRep hab u t - annulusRep hab u s := by
    intro s hs t ht
    simpa [annulusRep_def, projIcc_of_mem hab.le hs, projIcc_of_mem hab.le ht] using
      TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab uw ⟨s, hs⟩ ⟨t, ht⟩
  have hq_int : IntegrableOn (fun r ↦ radialWeight n r * q r) (Ioo a b) volume := by
    simpa [radialWeight_def, smul_eq_mul] using
      (integrable_radialMeasureOn_iff (n := n) ha.le).mp ((Lp.memLp q).integrable Fact.out)
  have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun r ↦ radialWeight n r * TauCeti.W1p.gradient uw r)
      (fun r ↦ radialWeight n r * (q r - lam) * annulusRep hab u r) 1 := by
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    have hw_cont : ContinuousOn (radialWeight n) (Icc a b) := by
      rw [show radialWeight n = fun r ↦ r ^ (n - 1) from funext (radialWeight_def n)]
      exact continuousOn_pow (n - 1)
    have hgrad_int : IntegrableOn (fun r ↦ radialWeight n r * TauCeti.W1p.gradient uw r)
        (Ioo a b) volume := by
      let _ : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
      have h1 : IntegrableOn (TauCeti.W1p.gradient uw) (Icc a b) volume := by
        rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
        exact (Lp.memLp (TauCeti.W1p.gradient uw)).integrable one_le_two
      exact ((h1.mul_continuousOn hw_cont isCompact_Icc).congr_fun
        (fun r _ ↦ mul_comm _ _) measurableSet_Icc).mono_set Ioo_subset_Icc_self
    have hrhs_int : IntegrableOn (fun r ↦ radialWeight n r * (q r - lam) * annulusRep hab u r)
        (Ioo a b) volume := by
      have h1 : IntegrableOn (fun r ↦ radialWeight n r * q r) (Icc a b) volume := by
        rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      have h2 : IntegrableOn (fun r ↦ radialWeight n r * lam) (Icc a b) volume :=
        (hw_cont.mul continuousOn_const).integrableOn_Icc
      exact (((h1.sub h2).congr_fun
        (fun r _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Icc).mul_continuousOn
          (continuous_annulusRep hab u).continuousOn isCompact_Icc).mono_set Ioo_subset_Icc_self
    refine ⟨inferInstance, hgrad_int.locallyIntegrableOn, hrhs_int.locallyIntegrableOn, fun φ ↦ ?_⟩
    let v : AnnulusH10 a b := ⟨TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 φ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    have hv_val : (annulusValL n a b ha hab v : ℝ → ℝ) =ᵐ[radialMeasureOn n a b] φ :=
      (annulusValL_ae ha hab v).trans ((Measure.absolutelyContinuous_of_le_smul
        (radialMeasureOn_le_smul_volume (n := n) ha)).ae_eq
        (TauCeti.W1p.value_ofTestFunctionₗ_ae φ))
    have hv_grad : TauCeti.W1p.gradient (v : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) =ᵐ[
        volume.restrict (Ioo a b)] deriv (φ : ℝ → ℝ) := by
      change TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ _ _ _ φ) =ᵐ[_] _
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
        (Omega := ⟨Ioo a b, isOpen_Ioo⟩) 2 φ).mono fun r hr ↦ by rw [hr, gradient_eq_deriv']
    have hline : ∀ r, lineDeriv ℝ (φ : ℝ → ℝ) r 1 = deriv (φ : ℝ → ℝ) r := fun r ↦ by
      rw [(φ.contDiff.differentiable (by simp) r).lineDeriv_eq_fderiv,
        (φ.contDiff.differentiable (by simp) r).hasDerivAt.hasFDerivAt.fderiv]; simp
    have hL : (∫ r, lineDeriv ℝ (φ : ℝ → ℝ) r 1 •
        (radialWeight n r * TauCeti.W1p.gradient uw r)) = annulusDirichletForm n a b u v := by
      have hsupp : ∀ r ∉ Ioo a b, lineDeriv ℝ (φ : ℝ → ℝ) r 1 •
          (radialWeight n r * TauCeti.W1p.gradient uw r) = 0 := fun r hr ↦ by
        rw [hline r, Function.notMem_support.mp fun h ↦
          hr (φ.tsupport_subset (support_deriv_subset h)), zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, annulusDirichletForm_apply]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hv_grad] with r hvg hrI
      rw [hline r, hvg hrI, smul_eq_mul]; ring
    have hR : (∫ r, (φ : ℝ → ℝ) r • (radialWeight n r * (q r - lam) * annulusRep hab u r)) =
        (∫ r, q r * (annulusValL n a b ha hab u r * annulusValL n a b ha hab v r)
          ∂(radialMeasureOn n a b)) -
        lam * ⟪annulusValL n a b ha hab u, annulusValL n a b ha hab v⟫_ℝ := by
      have hsupp : ∀ r ∉ Ioo a b, (φ : ℝ → ℝ) r •
          (radialWeight n r * (q r - lam) * annulusRep hab u r) = 0 := fun r hr ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hr (φ.tsupport_subset h), zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, L2.inner_def]
      have hpot : ∫ r, q r * (annulusValL n a b ha hab u r * annulusValL n a b ha hab v r)
          ∂(radialMeasureOn n a b) =
          ∫ r in Ioo a b, (φ : ℝ → ℝ) r * (radialWeight n r * q r * annulusRep hab u r) := by
        have hc : (fun r ↦ q r * (annulusValL n a b ha hab u r * annulusValL n a b ha hab v r)) =ᵐ[
            radialMeasureOn n a b] fun r ↦ φ r * (q r * annulusRep hab u r) := by
          filter_upwards [(annulusRep_ae (n := n) ha hab u).symm, hv_val] with r hu' hv'
          rw [hu', hv']; ring
        rw [MeasureTheory.integral_congr_ae hc, integral_radialMeasureOn ha.le]
        exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
          rw [smul_eq_mul, radialWeight_def]; ring
      have hmass : lam * (∫ r, ⟪annulusValL n a b ha hab u r, annulusValL n a b ha hab v r⟫_ℝ
          ∂(radialMeasureOn n a b)) =
          ∫ r in Ioo a b, (φ : ℝ → ℝ) r * (radialWeight n r * lam * annulusRep hab u r) := by
        rw [← MeasureTheory.integral_const_mul]
        have hc : (fun r ↦ lam * ⟪annulusValL n a b ha hab u r, annulusValL n a b ha hab v r⟫_ℝ) =ᵐ[
            radialMeasureOn n a b] fun r ↦ φ r * (lam * annulusRep hab u r) := by
          filter_upwards [(annulusRep_ae (n := n) ha hab u).symm, hv_val] with r hu' hv'
          rw [RCLike.inner_apply, conj_trivial, hu', hv']; ring
        rw [MeasureTheory.integral_congr_ae hc, integral_radialMeasureOn ha.le]
        exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
          rw [smul_eq_mul, radialWeight_def]; ring
      have hi1 : IntegrableOn
          (fun r ↦ (φ : ℝ → ℝ) r * (radialWeight n r * q r * annulusRep hab u r)) (Ioo a b) := by
        have h1 : IntegrableOn (fun r ↦ radialWeight n r * q r) (Icc a b) volume := by
          rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
        exact ((h1.mul_continuousOn ((φ.continuous.mul (continuous_annulusRep hab u)).continuousOn)
          isCompact_Icc).congr_fun (fun r _ ↦ by dsimp only [Pi.mul_apply]; ring)
            measurableSet_Icc).mono_set Ioo_subset_Icc_self
      have hi2 : IntegrableOn
          (fun r ↦ (φ : ℝ → ℝ) r * (radialWeight n r * lam * annulusRep hab u r)) (Ioo a b) :=
        (φ.continuous.continuousOn.mul ((hw_cont.mul continuousOn_const).mul
          (continuous_annulusRep hab u).continuousOn)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      rw [hpot, hmass, ← integral_sub hi1 hi2]
      exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
        dsimp only [Pi.sub_apply, smul_eq_mul]; ring
    have heq := heig v
    rw [annulusForm_apply] at heq
    rw [hL, hR]; linarith
  simpa only [← funext (annulusEigDerivRep_def hab u)] using
    weak_sl_regularity_Icc ha hab (continuous_annulusRep hab u).continuousOn hu_ftc hq_int hweak

private lemma eq_zero_of_annulusRep_eq_zero {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {u : AnnulusH10 a b} (h0 : ∀ r ∈ Ioo a b, annulusRep hab u r = 0) : u = 0 := by
  apply annulusValL_injective (n := 1) ha hab
  rw [map_zero (annulusValL 1 a b ha hab)]
  refine Lp.ext (Filter.EventuallyEq.trans (annulusRep_ae (n := 1) ha hab u).symm ?_)
  exact Filter.EventuallyEq.trans
    ((ae_radialMeasureOn_iff (n := 1) ha.le).mpr (ae_of_all volume h0))
    (Lp.coeFn_zero ℝ 2 (radialMeasureOn 1 a b)).symm

/-- Every zero in `[a, b]` of a nonzero eigenfunction `u ∈ AnnulusH10 a b` is simple. -/
theorem annulusEigDerivRep_ne_zero_of_eq_zero {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 < a) (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) {lam : ℝ} {u : AnnulusH10 a b}
    (hu_ne : u ≠ 0)
    (heig : ∀ v : AnnulusH10 a b, annulusForm ha hab q u v =
      lam * ⟪annulusValL n a b ha hab u, annulusValL n a b ha hab v⟫_ℝ)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Icc a b) (hu0 : annulusRep hab u r₀ = 0) :
    annulusEigDerivRep hab u r₀ ≠ 0 := by
  intro hd0
  obtain ⟨hd_cont, _, hd_deriv, _, _, hd_ftc⟩ := annulus_eigfun_regularity ha hab q heig
  have hq_int : IntegrableOn (fun r ↦ radialWeight n r * q r) (Ioo a b) volume := by
    simpa [radialWeight_def, smul_eq_mul] using
      (integrable_radialMeasureOn_iff (n := n) ha.le).mp ((Lp.memLp q).integrable Fact.out)
  have hu_ftc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      annulusRep hab u t - annulusRep hab u s = ∫ τ in s..t, annulusEigDerivRep hab u τ := by
    intro s hs t ht
    wlog hst : s ≤ t generalizing s t
    · rw [intervalIntegral.integral_symm t s, ← this t ht s hs (le_of_not_ge hst)]; ring
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
      (continuous_annulusRep hab u).continuousOn
      (fun τ hτ ↦ (hd_deriv τ ⟨hs.1.trans (le_of_lt hτ.1), (le_of_lt hτ.2).trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt hs.1 hτ.1) (lt_of_lt_of_le hτ.2 ht.2)))
      ((hd_cont.mono (Icc_subset_Icc hs.1 ht.2)).intervalIntegrable_of_Icc hst)).symm
  have hzero := sl_eq_zero_on_Icc ha (continuous_annulusRep hab u).continuousOn hd_cont hq_int
    hu_ftc hd_ftc hr₀ hu0 hd0
  exact hu_ne (eq_zero_of_annulusRep_eq_zero ha hab fun r hr ↦ (hzero r (Ioo_subset_Icc_self hr)).1)

/-- **Simplicity of Dirichlet eigenvalues on `(a, b)`**: any two eigenfunctions in `AnnulusH10 a b`
with the same eigenvalue are proportional. -/
theorem annulus_eigenvalue_simple {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) {lam : ℝ} {u₁ u₂ : AnnulusH10 a b}
    (hu₁ : u₁ ≠ 0)
    (heig₁ : ∀ v : AnnulusH10 a b, annulusForm ha hab q u₁ v =
      lam * ⟪annulusValL n a b ha hab u₁, annulusValL n a b ha hab v⟫_ℝ)
    (heig₂ : ∀ v : AnnulusH10 a b, annulusForm ha hab q u₂ v =
      lam * ⟪annulusValL n a b ha hab u₂, annulusValL n a b ha hab v⟫_ℝ) :
    ∃ c : ℝ, u₂ = c • u₁ := by
  have hd₁_ne : annulusEigDerivRep hab u₁ a ≠ 0 :=
    annulusEigDerivRep_ne_zero_of_eq_zero ha hab q hu₁ heig₁ (left_mem_Icc.mpr hab.le)
      (annulusRep_left hab u₁)
  let c : ℝ := annulusEigDerivRep hab u₂ a / annulusEigDerivRep hab u₁ a
  refine ⟨c, ?_⟩
  have heig_sub : ∀ v : AnnulusH10 a b, annulusForm ha hab q (u₂ - c • u₁) v =
      lam * ⟪annulusValL n a b ha hab (u₂ - c • u₁), annulusValL n a b ha hab v⟫_ℝ := fun v ↦ by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, inner_sub_left,
      real_inner_smul_left, heig₁ v, heig₂ v]
    ring
  by_contra hne
  have hw_ne : u₂ - c • u₁ ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨_, _, hd₁_der, _, _, _⟩ := annulus_eigfun_regularity ha hab q heig₁
  obtain ⟨_, _, hd₂_der, _, _, _⟩ := annulus_eigfun_regularity ha hab q heig₂
  have hw_der_a : annulusEigDerivRep hab (u₂ - c • u₁) a = 0 := by
    have hsub_rep : ∀ r, annulusRep hab (u₂ - c • u₁) r =
        annulusRep hab u₂ r - c * annulusRep hab u₁ r := fun r ↦ by
      rw [sub_eq_add_neg, annulusRep_add, ← neg_one_smul ℝ (c • u₁), smul_smul, annulusRep_smul]
      ring
    have h1 := ((hd₂_der a (left_mem_Icc.mpr hab.le)).sub
      ((hd₁_der a (left_mem_Icc.mpr hab.le)).const_mul c)).congr
      (fun r _ ↦ hsub_rep r) (hsub_rep a)
    rw [annulusEigDerivRep_def, h1.derivWithin (uniqueDiffOn_Icc hab a (left_mem_Icc.mpr hab.le))]
    dsimp [c]; field_simp [hd₁_ne]; ring
  exact annulusEigDerivRep_ne_zero_of_eq_zero ha hab q hw_ne heig_sub
    (left_mem_Icc.mpr hab.le) (annulusRep_left hab _) hw_der_a

private lemma exists_annulusAbs {n : ℕ} {a b : ℝ} (hab : a < b) (u : AnnulusH10 a b) :
    ∃ uAbs : AnnulusH10 a b,
      (annulusRep hab uAbs =ᵐ[volume.restrict (Ioo a b)] fun r ↦ |annulusRep hab u r|) ∧
      annulusDirichletForm n a b uAbs uAbs = annulusDirichletForm n a b u u := by
  let hp2 : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := ENNReal.ofNat_ne_top
  let uw : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := u
  let vAbs : AnnulusH10 a b :=
    ⟨TauCeti.W1p.posPart hp2 uw, TauCeti.W1p.posPart_mem_w1p0Submodule hp2 u.2⟩ +
    ⟨TauCeti.W1p.posPart hp2 (-uw), TauCeti.W1p.posPart_mem_w1p0Submodule hp2 ((-u).2)⟩
  refine ⟨vAbs, ?_, ?_⟩
  · have hv : TauCeti.W1p.value (vAbs : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) =ᵐ[
        volume.restrict (Ioo a b)] fun r ↦ |TauCeti.W1p.value uw r| := by
      change TauCeti.W1p.value (TauCeti.W1p.posPart hp2 uw + TauCeti.W1p.posPart hp2 (-uw)) =ᵐ[
        volume.restrict (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ)] _
      filter_upwards [TauCeti.W1p.value_add_ae (TauCeti.W1p.posPart hp2 uw)
          (TauCeti.W1p.posPart hp2 (-uw)),
        TauCeti.W1p.value_posPart hp2 uw ▸ Lp.coeFn_posPart (TauCeti.W1p.value uw),
        TauCeti.W1p.value_posPart hp2 (-uw) ▸ Lp.coeFn_posPart (TauCeti.W1p.value (-uw)),
        TauCeti.W1p.value_neg_ae uw] with r hadd hp1 hp2' hneg
      rw [hadd, Pi.add_apply, hp1, hp2', hneg, Pi.neg_apply]
      rcases le_total 0 (TauCeti.W1p.value uw r) with h0 | h0
      · rw [max_eq_left h0, max_eq_right (by linarith), add_zero, abs_of_nonneg h0]
      · rw [max_eq_right h0, max_eq_left (by linarith), zero_add, abs_of_nonpos h0]
    filter_upwards [annulusRep_ae_volume hab vAbs, hv, annulusRep_ae_volume hab u]
      with r h1 h2 h3
    rw [h1, h2, h3]
  · rw [annulusDirichletForm_apply, annulusDirichletForm_apply]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [gradient_posPart_add_neg_sq_ae uw] with r hr
    change (TauCeti.W1p.gradient (TauCeti.W1p.posPart hp2 uw + TauCeti.W1p.posPart hp2 (-uw)) r *
      TauCeti.W1p.gradient (TauCeti.W1p.posPart hp2 uw + TauCeti.W1p.posPart hp2 (-uw)) r) *
      radialWeight n r = _
    simp only [Real.norm_eq_abs, sq_abs] at hr
    simp only [← sq, hr]; rfl

private lemma annulus_firstEig_strict_sign {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 < a) (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) {u : AnnulusH10 a b}
    (hu_ne : u ≠ 0)
    (heig : ∀ v : AnnulusH10 a b, annulusForm ha hab q u v =
      annulusFirstEig ha hab q * ⟪annulusValL n a b ha hab u, annulusValL n a b ha hab v⟫_ℝ) :
    (∀ r ∈ Ioo a b, 0 < annulusRep hab u r) ∨ (∀ r ∈ Ioo a b, annulusRep hab u r < 0) := by
  obtain ⟨uAbs, hval_abs_vol, hdir_eq⟩ := exists_annulusAbs (n := n) hab u
  have hval_abs : (annulusValL n a b ha hab uAbs : ℝ → ℝ) =ᵐ[radialMeasureOn n a b]
      fun r ↦ |annulusValL n a b ha hab u r| := by
    filter_upwards [(annulusRep_ae ha hab uAbs).symm,
      (Measure.absolutelyContinuous_of_le_smul (radialMeasureOn_le_smul_volume (n := n) ha)).ae_eq
        hval_abs_vol,
      annulusRep_ae ha hab u] with r h1 h2 h3
    rw [h1, h2, h3]
  have hnorm_sq : ‖annulusValL n a b ha hab uAbs‖ ^ 2 = ‖annulusValL n a b ha hab u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    exact MeasureTheory.integral_congr_ae (hval_abs.mono fun r hr ↦ by
      simp only [RCLike.inner_apply, conj_trivial, hr, ← sq, sq_abs])
  have hpot_eq : (∫ r, q r * (annulusValL n a b ha hab uAbs r * annulusValL n a b ha hab uAbs r)
      ∂(radialMeasureOn n a b)) =
      ∫ r, q r * (annulusValL n a b ha hab u r * annulusValL n a b ha hab u r)
        ∂(radialMeasureOn n a b) :=
    MeasureTheory.integral_congr_ae (hval_abs.mono fun r hr ↦ by
      dsimp only; rw [hr, ← sq, sq_abs, sq])
  have hform_eq : annulusForm ha hab q uAbs uAbs =
      annulusFirstEig ha hab q * ‖annulusValL n a b ha hab uAbs‖ ^ 2 := by
    rw [annulusForm_apply, hdir_eq, hpot_eq, ← annulusForm_apply, heig u,
      real_inner_self_eq_norm_sq, hnorm_sq]
  have heig_abs := eq_mul_inner_of_rayleigh_eq (annulusForm_symm ha hab q)
    (annulusFirstEig_mul_norm_annulusValL_sq_le ha hab q) hform_eq
  obtain ⟨c, hc⟩ := annulus_eigenvalue_simple ha hab q hu_ne heig heig_abs
  have hrep_abs : ∀ r ∈ Ioo a b, annulusRep hab uAbs r = |annulusRep hab u r| :=
    Measure.eqOn_open_of_ae_eq (μ := volume) hval_abs_vol isOpen_Ioo
      (continuous_annulusRep hab uAbs).continuousOn
      (continuous_abs.comp (continuous_annulusRep hab u)).continuousOn
  have hex_nz : ∃ r₁ ∈ Ioo a b, annulusRep hab u r₁ ≠ 0 := by
    by_contra! hall0
    exact hu_ne (eq_zero_of_annulusRep_eq_zero ha hab hall0)
  obtain ⟨r₁, hr₁, hnz₁⟩ := hex_nz
  have hc_val : c = 1 ∨ c = -1 := by
    have hev := hrep_abs r₁ hr₁
    rw [hc, annulusRep_smul] at hev
    rcases lt_or_gt_of_ne hnz₁ with hneg | hpos
    · right; rw [abs_of_neg hneg] at hev
      exact mul_right_cancel₀ hnz₁ (hev.trans (neg_one_mul _).symm)
    · left; rw [abs_of_pos hpos] at hev
      exact mul_right_cancel₀ hnz₁ (hev.trans (one_mul _).symm)
  have hno_zero : ∀ r₀ ∈ Ioo a b, annulusRep hab u r₀ ≠ 0 := by
    intro r₀ hr₀ hz
    have hder := ((annulus_eigfun_regularity ha hab q heig).2.2.1 r₀
      (Ioo_subset_Icc_self hr₀)).hasDerivAt (Icc_mem_nhds hr₀.1 hr₀.2)
    have hd0 : annulusEigDerivRep hab u r₀ = 0 := by
      rcases hc_val with rfl | rfl
      · refine IsLocalMin.hasDerivAt_eq_zero ?_ hder
        filter_upwards [Ioo_mem_nhds hr₀.1 hr₀.2] with r hr
        have h1 := hrep_abs r hr; rw [hc, one_smul] at h1
        rw [hz, h1]; exact abs_nonneg _
      · refine IsLocalMax.hasDerivAt_eq_zero ?_ hder
        filter_upwards [Ioo_mem_nhds hr₀.1 hr₀.2] with r hr
        have h1 := hrep_abs r hr; rw [hc, annulusRep_smul] at h1
        have h2 := abs_nonneg (annulusRep hab u r)
        linarith only [hz, h1, h2]
    exact annulusEigDerivRep_ne_zero_of_eq_zero ha hab q hu_ne heig
      (Ioo_subset_Icc_self hr₀) hz hd0
  rcases hc_val with rfl | rfl
  · left; intro r hr
    have h1 := hrep_abs r hr; rw [hc, one_smul] at h1
    exact lt_of_le_of_ne (h1.symm ▸ abs_nonneg _) (hno_zero r hr).symm
  · right; intro r hr
    have h1 := hrep_abs r hr; rw [hc, annulusRep_smul] at h1
    have h2 := abs_nonneg (annulusRep hab u r)
    have hle : annulusRep hab u r ≤ 0 := by linarith only [h1, h2]
    exact lt_of_le_of_ne hle (hno_zero r hr)

/-- Canonical `L²_w`-normalized positive principal eigenfunction on `(a, b)` (`0 < a < b`). -/
def annulusGroundState {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a) (hab : a < b)
    (q : Lp ℝ p (radialMeasureOn n a b)) : AnnulusH10 a b :=
  let u₀ := (exists_annulusFirstEig_eigfun ha hab q).choose
  let sgn : ℝ := if 0 < annulusRep hab u₀ ((a + b) / 2) then 1 else -1
  (sgn * ‖annulusValL n a b ha hab u₀‖⁻¹) • u₀

/-- Definitional formula for `annulusGroundState`. -/
theorem annulusGroundState_def {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) :
    annulusGroundState ha hab q =
      let u₀ := (exists_annulusFirstEig_eigfun ha hab q).choose
      let sgn : ℝ := if 0 < annulusRep hab u₀ ((a + b) / 2) then 1 else -1
      (sgn * ‖annulusValL n a b ha hab u₀‖⁻¹) • u₀ := by
  rw [annulusGroundState]

/-- `annulusGroundState` has unit `L²_w(a, b)` norm. -/
theorem norm_annulusValL_annulusGroundState {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 < a) (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) :
    ‖annulusValL n a b ha hab (annulusGroundState ha hab q)‖ = 1 := by
  rw [annulusGroundState_def]
  set u₀ := (exists_annulusFirstEig_eigfun ha hab q).choose
  have hu₀_ne : u₀ ≠ 0 := (exists_annulusFirstEig_eigfun ha hab q).choose_spec.1
  have hn0 : ‖annulusValL n a b ha hab u₀‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦
    hu₀_ne (annulusValL_injective (n := n) ha hab (h.trans (map_zero _).symm))
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv,
    abs_of_nonneg (norm_nonneg _)]
  have hsgn : |if 0 < annulusRep hab u₀ ((a + b) / 2) then (1 : ℝ) else -1| = 1 := by
    split_ifs <;> simp
  rw [hsgn, one_mul, inv_mul_cancel₀ hn0]

/-- `annulusGroundState` is nonzero. -/
theorem annulusGroundState_ne_zero {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) :
    annulusGroundState ha hab q ≠ 0 := fun h ↦ by
  simpa [h] using norm_annulusValL_annulusGroundState ha hab q

/-- `annulusGroundState` solves the weak principal eigenvalue equation on `(a, b)`. -/
theorem annulusForm_annulusGroundState {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) (v : AnnulusH10 a b) :
    annulusForm ha hab q (annulusGroundState ha hab q) v =
      annulusFirstEig ha hab q *
        ⟪annulusValL n a b ha hab (annulusGroundState ha hab q), annulusValL n a b ha hab v⟫_ℝ := by
  rw [annulusGroundState_def]
  have heig := (exists_annulusFirstEig_eigfun ha hab q).choose_spec.2
  simp only [map_smul, smul_apply, smul_eq_mul, real_inner_smul_left, heig v]
  ring

/-- `annulusGroundState` is strictly positive on `(a, b)`. -/
theorem annulusGroundState_pos {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) {r : ℝ} (hr : r ∈ Ioo a b) :
    0 < annulusRep hab (annulusGroundState ha hab q) r := by
  rw [annulusGroundState_def]
  set u₀ := (exists_annulusFirstEig_eigfun ha hab q).choose
  obtain ⟨hu₀_ne, heig₀⟩ := (exists_annulusFirstEig_eigfun ha hab q).choose_spec
  have hnorm_pos : 0 < ‖annulusValL n a b ha hab u₀‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr fun h ↦
    hu₀_ne (annulusValL_injective (n := n) ha hab (h.trans (map_zero _).symm)))
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  rw [annulusRep_smul]
  rcases annulus_firstEig_strict_sign ha hab q hu₀_ne heig₀ with hpos | hneg
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hpos _ hmid) h, one_mul]
    exact mul_pos hnorm_pos (hpos r hr)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt (hneg _ hmid))]
    nlinarith [hneg r hr]

/-- If a continuous function on `Ioo a b` (`a < b`) never vanishes on `Ioo a b`, it is either
strictly positive on `Ioo a b` or strictly negative on `Ioo a b`. -/
theorem strict_sign_of_continuousOn_Ioo {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo a b)) (hnz : ∀ r ∈ Ioo a b, f r ≠ 0) :
    (∀ r ∈ Ioo a b, 0 < f r) ∨ (∀ r ∈ Ioo a b, f r < 0) := by
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne (hnz _ hmid) with hneg | hpos
  · right; intro r hr; by_contra hge
    have hgt : 0 < f r := lt_of_le_of_ne (not_lt.mp hge) (hnz r hr).symm
    have hsub : uIcc ((a + b) / 2) r ⊆ Ioo a b := fun x hx ↦
      ⟨(lt_min hmid.1 hr.1).trans_le hx.1, hx.2.trans_lt (max_lt hmid.2 hr.2)⟩
    have h0 : (0 : ℝ) ∈ uIcc (f ((a + b) / 2)) (f r) := by
      rw [uIcc_of_le (hneg.trans hgt).le]; exact ⟨hneg.le, hgt.le⟩
    obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_uIcc (hf.mono hsub) h0
    exact hnz c (hsub hc_mem) hc0
  · left; intro r hr; by_contra hle
    have hlt : f r < 0 := lt_of_le_of_ne (not_lt.mp hle) (hnz r hr)
    have hsub : uIcc r ((a + b) / 2) ⊆ Ioo a b := fun x hx ↦
      ⟨(lt_min hr.1 hmid.1).trans_le hx.1, hx.2.trans_lt (max_lt hr.2 hmid.2)⟩
    have h0 : (0 : ℝ) ∈ uIcc (f r) (f ((a + b) / 2)) := by
      rw [uIcc_of_le (hlt.trans hpos).le]; exact ⟨hlt.le, hpos.le⟩
    obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_uIcc (hf.mono hsub) h0
    exact hnz c (hsub hc_mem) hc0

/-- **Left Hopf boundary derivative sign on `(a, b)`**: `φ'(a⁺) > 0`. -/
theorem annulusGroundState_deriv_left_pos {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 < a) (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) :
    0 < annulusEigDerivRep hab (annulusGroundState ha hab q) a := by
  let φ := annulusGroundState ha hab q
  have hne := annulusEigDerivRep_ne_zero_of_eq_zero ha hab q
    (annulusGroundState_ne_zero ha hab q) (annulusForm_annulusGroundState ha hab q)
    (left_mem_Icc.mpr hab.le) (annulusRep_left hab φ)
  have hder := (annulus_eigfun_regularity ha hab q
    (annulusForm_annulusGroundState ha hab q)).2.2.1 a (left_mem_Icc.mpr hab.le)
  let _ : (𝓝[Ioo a b] a).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hab]; infer_instance
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hder).mono_left
    (nhdsWithin_mono a fun r hr ↦ ⟨Ioo_subset_Icc_self hr, hr.1.ne'⟩)
  refine lt_of_le_of_ne (ge_of_tendsto hslope (eventually_nhdsWithin_of_forall fun r hr ↦ ?_))
    hne.symm
  dsimp [slope]; rw [annulusRep_left hab φ, sub_zero]
  exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hr.1).le) (annulusGroundState_pos ha hab q hr).le

/-- **Right Hopf boundary derivative sign on `(a, b)`**: `φ'(b⁻) < 0`. -/
theorem annulusGroundState_deriv_right_neg {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 < a) (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) :
    annulusEigDerivRep hab (annulusGroundState ha hab q) b < 0 := by
  let φ := annulusGroundState ha hab q
  have hne := annulusEigDerivRep_ne_zero_of_eq_zero ha hab q
    (annulusGroundState_ne_zero ha hab q) (annulusForm_annulusGroundState ha hab q)
    (right_mem_Icc.mpr hab.le) (annulusRep_right hab φ)
  have hder := (annulus_eigfun_regularity ha hab q
    (annulusForm_annulusGroundState ha hab q)).2.2.1 b (right_mem_Icc.mpr hab.le)
  let _ : (𝓝[Ioo a b] b).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hab]; infer_instance
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hder).mono_left
    (nhdsWithin_mono b fun r hr ↦ ⟨Ioo_subset_Icc_self hr, hr.2.ne⟩)
  refine lt_of_le_of_ne (le_of_tendsto hslope (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)) hne
  dsimp [slope]; rw [annulusRep_right hab φ, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (sub_neg.mpr hr.2).le)
    (annulusGroundState_pos ha hab q hr).le

/-- Any eigenfunction on `(a, b)` that never vanishes on `Ioo a b` has eigenvalue equal to
`annulusFirstEig ha hab q`. -/
theorem eq_annulusFirstEig_of_eigfun_ne_zero {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 < a) (hab : a < b) (q : Lp ℝ p (radialMeasureOn n a b)) {lam : ℝ} {u : AnnulusH10 a b}
    (heig : ∀ v : AnnulusH10 a b, annulusForm ha hab q u v =
      lam * ⟪annulusValL n a b ha hab u, annulusValL n a b ha hab v⟫_ℝ)
    (hnz : ∀ r ∈ Ioo a b, annulusRep hab u r ≠ 0) :
    lam = annulusFirstEig ha hab q := by
  let φ := annulusGroundState ha hab q
  have h1 := heig φ
  have h2 := annulusForm_annulusGroundState ha hab q u
  rw [annulusForm_symm ha hab q φ u, real_inner_comm] at h2
  have hdiff : (lam - annulusFirstEig ha hab q) *
      ⟪annulusValL n a b ha hab u, annulusValL n a b ha hab φ⟫_ℝ = 0 := by linarith
  refine sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right ?_)
  have hint_pos : 0 < ∫ r, |annulusValL n a b ha hab u r| * annulusValL n a b ha hab φ r
      ∂(radialMeasureOn n a b) := by
    have hint : Integrable (fun r ↦ |annulusValL n a b ha hab u r| * annulusValL n a b ha hab φ r)
        (radialMeasureOn n a b) :=
      ((Lp.memLp (annulusValL n a b ha hab u)).norm.integrable_mul
        (Lp.memLp (annulusValL n a b ha hab φ))).congr
          (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs])
    have hae_pos : ∀ᵐ r ∂(radialMeasureOn n a b),
        0 < |annulusValL n a b ha hab u r| * annulusValL n a b ha hab φ r := by
      filter_upwards [(annulusRep_ae ha hab u).symm, (annulusRep_ae ha hab φ).symm,
        (ae_radialMeasureOn_iff ha.le).mpr (ae_of_all _ fun _ hr ↦ hr)] with r hu hφ hr
      rw [hu, hφ]
      exact mul_pos (abs_pos.mpr (hnz r hr)) (annulusGroundState_pos ha hab q hr)
    rw [integral_pos_iff_support_of_nonneg_ae (hae_pos.mono fun _ h ↦ h.le) hint]
    have hne : (radialMeasureOn n a b) Set.univ ≠ 0 :=
      Measure.measure_univ_ne_zero.mpr (neZero_radialMeasureOn ha.le hab).out
    exact pos_iff_ne_zero.mpr fun h0 ↦ hne (measure_mono_null_ae
      (hae_pos.mono fun _ hr _ ↦ hr.ne') h0)
  rw [L2.inner_def]
  rcases strict_sign_of_continuousOn_Ioo hab (continuous_annulusRep hab u).continuousOn hnz
    with hpos | hneg
  · refine (hint_pos.trans_eq ?_).ne'
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [(annulusRep_ae ha hab u).symm,
      (ae_radialMeasureOn_iff ha.le).mpr (ae_of_all _ hpos)] with r hu hr
    simp only [RCLike.inner_apply, conj_trivial, hu, abs_of_pos hr, mul_comm]
  · refine (neg_pos.mp (hint_pos.trans_eq ?_)).ne
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [(annulusRep_ae ha hab u).symm,
      (ae_radialMeasureOn_iff ha.le).mpr (ae_of_all _ hneg)] with r hu hr
    simp only [RCLike.inner_apply, conj_trivial, hu, abs_of_neg hr]
    ring


end Papers.arxiv_2609_16481

end
