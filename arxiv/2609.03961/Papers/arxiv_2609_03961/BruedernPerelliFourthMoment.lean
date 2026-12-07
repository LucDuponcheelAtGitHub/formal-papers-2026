module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, Alexandru Zaharescu, Dirk
   Zeindler, "On the exponential sum over squarefree integers", arXiv:2609.03961v1,
   https://arxiv.org/abs/2609.03961. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03961.BruedernPerelliDefs

import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
import PaperLib.NumberTheory.Farey.Dissection
import PaperLib.NumberTheory.Farey.Mediant
import PaperLib.NumberTheory.Farey.Sequence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Fourth-Moment Estimates for the Brüdern–Perelli Major-Arc Approximation

This module establishes measurability of `majorArcs`/`minorArcs`, fourth-power integrability of
`majorArcApprox` ($\tilde S^*(\alpha; N)$), and the fourth-moment bounds on $[0, 1]$ and
$\mathfrak{m}(Q)$ used in Section 6 (`sec:three`) of Nicolas Robles, Alexandru Zaharescu, and Dirk
Zeindler, *On the exponential sum over squarefree integers* (`arXiv:2609.03961v1`), in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2609_03961.measurableSet_majorArcs`,
  `Papers.arxiv_2609_03961.measurableSet_minorArcs`
- `Papers.arxiv_2609_03961.integrableOn_majorArcApprox_norm_pow_four`,
  `Papers.arxiv_2609_03961.intervalIntegrable_majorArcApprox_norm_pow_four`
- `Papers.arxiv_2609_03961.exists_integral_zero_one_majorArcApprox_pow_four_le`,
  `Papers.arxiv_2609_03961.exists_integral_minorArcs_majorArcApprox_pow_four_le`

## Source correspondence

- `squarefree_rzz_arxiv.tex` (Section 6, `sec:three`,
  `eq:S-star`, `eq:G-bound`, `[BP, (42)]`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_03961

open Complex Filter MeasureTheory Real Set
open scoped BigOperators Topology

/-! ### Measurability of major and minor arcs and fourth-power integrability -/

/-- The Hardy–Littlewood major-arc set `majorArcs Q N` is measurable. -/
theorem measurableSet_majorArcs (Q N : ℝ) : MeasurableSet (majorArcs Q N) := by
  have heq : majorArcs Q N = Set.Icc (0 : ℝ) 1 ∩
      ⋃ r : ℕ, ⋃ (_ : 1 ≤ (r : ℝ) ∧ (r : ℝ) ≤ Q),
        ⋃ b : ℤ, ⋃ (_ : IsCoprime b (r : ℤ)), {α : ℝ | |(r : ℝ) * α - (b : ℝ)| ≤ Q / N} := by
    ext α
    simp only [mem_majorArcs_iff, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      exists_prop]
    tauto
  rw [heq]
  refine measurableSet_Icc.inter (MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun _ ↦ ?_)
  exact measurableSet_le
    ((continuous_abs.comp ((continuous_const.mul continuous_id).sub continuous_const)).measurable)
    measurable_const

/-- The Hardy–Littlewood minor-arc set `minorArcs Q N` is measurable. -/
theorem measurableSet_minorArcs (Q N : ℝ) : MeasurableSet (minorArcs Q N) := by
  rw [funext (minorArcs_def Q)]
  exact measurableSet_Icc.diff (measurableSet_majorArcs Q N)

private lemma norm_majorArcApprox_le_two_mul {N : ℝ} (hN : 1 ≤ N) (α : ℝ) :
    ‖majorArcApprox N α‖ ≤ 2 * N := by
  have hN_pos : 0 < N := by linarith only [hN]
  have hq : (1 : ℝ) ≤ (fareyCenter N α).den := by exact_mod_cast (fareyCenter N α).den_pos
  have hden : (1 : ℝ) ≤ 1 + N * |Int.fract α - (fareyCenter N α : ℝ)| := by
    linarith [mul_nonneg hN_pos.le (abs_nonneg (Int.fract α - (fareyCenter N α : ℝ)))]
  exact (norm_majorArcApprox_le_on_arc hN α).trans <| by
    calc 2 * (N / (fareyCenter N α).den) / (1 + N * |Int.fract α - (fareyCenter N α : ℝ)|)
        ≤ 2 * (N / 1) / 1 := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hN_pos.le zero_lt_one hq)
            zero_le_two)
          zero_lt_one hden
      _ = 2 * N := by ring

/-- For $N \ge 1$, $\|\tilde S^*(\alpha; N)\|^4$ is integrable on $[0, 1]$. -/
theorem integrableOn_majorArcApprox_norm_pow_four {N : ℝ} (hN : 1 ≤ N) :
    IntegrableOn (fun α : ℝ ↦ ‖majorArcApprox N α‖ ^ 4) (Set.Icc 0 1) := by
  have hS := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegrable_majorArcApprox hN)).aestronglyMeasurable
  have hIoc : IntegrableOn (fun α : ℝ ↦ ‖majorArcApprox N α‖ ^ 4) (Set.Ioc 0 1) := by
    refine (integrableOn_const (C := (2 * N) ^ 4) (hs := measure_Ioc_lt_top.ne)).mono'
      (hS.norm.pow 4) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α _
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_majorArcApprox_le_two_mul hN α) 4
  exact hIoc.congr_set_ae Ioc_ae_eq_Icc.symm

/-- For $N \ge 1$, $\|\tilde S^*(\alpha; N)\|^4$ is interval integrable on $[0, 1]$. -/
theorem intervalIntegrable_majorArcApprox_norm_pow_four {N : ℝ} (hN : 1 ≤ N) :
    IntervalIntegrable (fun α : ℝ ↦ ‖majorArcApprox N α‖ ^ 4) MeasureTheory.volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    ((integrableOn_majorArcApprox_norm_pow_four hN).mono_set Set.Ioc_subset_Icc_self)

/-! ### Pointwise kernel bounds and 1D tail integrals -/

private noncomputable def fourthKernel (N β : ℝ) : ℝ :=
  ‖((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ))⁻¹‖ ^ 4

private lemma fourthKernel_nonneg (N β : ℝ) : 0 ≤ fourthKernel N β := by
  dsimp [fourthKernel]; positivity

private lemma fourthKernel_eq (N β : ℝ) :
    fourthKernel N β = (((1 / N) ^ 2 + (2 * Real.pi * β) ^ 2) ^ 2)⁻¹ := by
  have hnsq : ‖(1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ)‖ ^ 2 =
      (1 / N) ^ 2 + (2 * Real.pi * β) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; ring
  dsimp [fourthKernel]
  rw [norm_inv, inv_pow,
    show ‖1 / (N : ℂ) - 2 * Real.pi * Complex.I * (β : ℂ)‖ ^ 4 =
      (‖1 / (N : ℂ) - 2 * Real.pi * Complex.I * (β : ℂ)‖ ^ 2) ^ 2 by ring, hnsq]

private lemma fourthKernel_le_pow_four {N : ℝ} (hN : 0 < N) (β : ℝ) :
    fourthKernel N β ≤ N ^ 4 := by
  rw [fourthKernel_eq]
  have hge : (1 / N) ^ 2 ≤ (1 / N) ^ 2 + (2 * Real.pi * β) ^ 2 :=
    le_add_of_nonneg_right (sq_nonneg _)
  exact (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hge 2)).trans_eq
    (by field_simp [hN.ne'])

private lemma fourthKernel_le_rpow_neg_four (N : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    fourthKernel N β ≤ (1 / (2 * Real.pi) ^ 4) * |β| ^ (-4 : ℝ) := by
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  rw [fourthKernel_eq]
  have hge : (2 * Real.pi * |β|) ^ 2 ≤ (1 / N) ^ 2 + (2 * Real.pi * β) ^ 2 := by
    rw [mul_pow, sq_abs, ← mul_pow]; exact le_add_of_nonneg_left (sq_nonneg _)
  refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hge 2)).trans_eq ?_
  rw [Real.rpow_neg hβ_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

private lemma continuous_fourthKernel {N : ℝ} (hN : 0 < N) : Continuous (fourthKernel N) := by
  refine Continuous.pow (Continuous.norm (Continuous.inv₀ (by fun_prop) fun β h ↦ ?_)) 4
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, one_div, Complex.inv_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.normSq_ofReal, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re,
    mul_zero, Complex.I_im, mul_one, sub_zero, mul_im, Complex.zero_re, zero_mul] at hre
  exact (one_div_pos.mpr hN).ne' (by simpa using hre)

private lemma integrable_fourthKernel {N : ℝ} (hN : 0 < N) : Integrable (fourthKernel N) := by
  let c : ℝ := min (1 / N) (2 * Real.pi)
  have hc : 0 < c := lt_min (one_div_pos.mpr hN) (by positivity)
  refine (integrable_inv_one_add_sq.const_mul (c⁻¹ ^ 4)).mono'
    (continuous_fourthKernel hN).aestronglyMeasurable (Eventually.of_forall fun β ↦ ?_)
  rw [Real.norm_of_nonneg (fourthKernel_nonneg N β), fourthKernel_eq]
  have h1 : c ^ 2 ≤ (1 / N) ^ 2 := pow_le_pow_left₀ hc.le (min_le_left _ _) 2
  have h2 : c ^ 2 ≤ (2 * Real.pi) ^ 2 := pow_le_pow_left₀ hc.le (min_le_right _ _) 2
  have hc_sq : c ^ 2 * (1 + β ^ 2) ≤ (1 / N) ^ 2 + (2 * Real.pi * β) ^ 2 := by
    rw [mul_pow]; nlinarith [sq_nonneg β]
  have hsq : c ^ 4 * (1 + β ^ 2) ≤ ((1 / N) ^ 2 + (2 * Real.pi * β) ^ 2) ^ 2 :=
    calc c ^ 4 * (1 + β ^ 2) ≤ c ^ 4 * (1 + β ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg β]) (by positivity)
      _ = (c ^ 2 * (1 + β ^ 2)) ^ 2 := by ring
      _ ≤ ((1 / N) ^ 2 + (2 * Real.pi * β) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hc_sq 2
  exact (inv_anti₀ (by positivity) hsq).trans_eq (by rw [mul_inv, inv_pow, ← div_eq_mul_inv])

private lemma setIntegral_Ioi_fourthKernel_le {N A : ℝ} (hN : 0 < N) (hA : 0 < A) :
    ∫ β in Set.Ioi A, fourthKernel N β ≤ (1 / (3 * (2 * Real.pi) ^ 4)) * A ^ (-3 : ℝ) := by
  have hle := setIntegral_mono_on (integrable_fourthKernel hN).integrableOn
    ((integrableOn_Ioi_rpow_of_lt (a := -4) (by norm_num) hA).const_mul (1 / (2 * Real.pi) ^ 4))
    measurableSet_Ioi fun β hβ ↦ by
      have hpos := lt_trans hA hβ
      simpa [abs_of_pos hpos] using fourthKernel_le_rpow_neg_four N hpos.ne'
  refine hle.trans_eq ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hA,
    show (-4 : ℝ) + 1 = -3 by norm_num]
  ring

private lemma setIntegral_Iic_neg_fourthKernel_le {N A : ℝ} (hN : 0 < N) (hA : 0 < A) :
    ∫ β in Set.Iic (-A), fourthKernel N β ≤ (1 / (3 * (2 * Real.pi) ^ 4)) * A ^ (-3 : ℝ) := by
  have hflip : ∫ β in Set.Iic (-A), fourthKernel N β = ∫ t in Set.Ioi A, fourthKernel N t := by
    rw [← integral_indicator measurableSet_Iic, ← MeasureTheory.integral_neg_eq_self]
    have hind : (fun t : ℝ ↦ Set.indicator (Set.Iic (-A)) (fourthKernel N) (-t)) =
        Set.indicator (Set.Ici A) (fourthKernel N) := by
      ext t; by_cases ht : -t ≤ -A
      · simp [Set.indicator_of_mem, Set.mem_Iic.mpr ht, Set.mem_Ici.mpr (by linarith : A ≤ t),
          fourthKernel_eq]
      · simp [Set.indicator_of_notMem, ht, (by linarith : ¬ (A ≤ t))]
    rw [hind, integral_indicator measurableSet_Ici]
    exact setIntegral_congr_set Ioi_ae_eq_Ici.symm
  exact hflip ▸ setIntegral_Ioi_fourthKernel_le hN hA

private lemma integral_fourthKernel_le {N : ℝ} (hN : 0 < N) :
    ∫ β : ℝ, fourthKernel N β ≤ N ^ 3 := by
  set a : ℝ := 1 / (2 * Real.pi * N)
  have ha : 0 < a := by positivity
  have hint := integrable_fourthKernel hN
  have hsplit : ∫ β : ℝ, fourthKernel N β =
      (∫ β in Set.Iic (-a), fourthKernel N β) + (∫ β in Set.Ioc (-a) a, fourthKernel N β) +
        ∫ β in Set.Ioi a, fourthKernel N β := by
    rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn,
      ← Set.Ioc_union_Ioi_eq_Ioi (by linarith : -a ≤ a),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        hint.integrableOn hint.integrableOn]
    ring
  have hmid : ∫ β in Set.Ioc (-a) a, fourthKernel N β ≤ (1 / Real.pi) * N ^ 3 := by
    have hconst : ∫ _ in Set.Ioc (-a) a, (N ^ 4 : ℝ) = (1 / Real.pi) * N ^ 3 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith : -a ≤ a)]
      dsimp [a]; field_simp [Real.pi_ne_zero, hN.ne']; ring
    exact (setIntegral_mono_on hint.integrableOn
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      fun β _ ↦ fourthKernel_le_pow_four hN β).trans_eq hconst
  have htail : (1 / (3 * (2 * Real.pi) ^ 4)) * a ^ (-3 : ℝ) = (1 / (6 * Real.pi)) * N ^ 3 := by
    rw [show a = (2 * Real.pi * N)⁻¹ from one_div _, Real.inv_rpow (by positivity),
      Real.rpow_neg (by positivity), inv_inv, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    field_simp [Real.pi_ne_zero, hN.ne']; ring
  have hpi : 4 / (3 * Real.pi) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
  have h1 := (setIntegral_Iic_neg_fourthKernel_le hN ha).trans_eq htail
  have h2 := (setIntegral_Ioi_fourthKernel_le hN ha).trans_eq htail
  have hbd : ∫ β : ℝ, fourthKernel N β ≤ (4 / (3 * Real.pi)) * N ^ 3 := by
    have hadd : (1 / (6 * Real.pi)) * N ^ 3 + (1 / Real.pi) * N ^ 3 +
        (1 / (6 * Real.pi)) * N ^ 3 = (4 / (3 * Real.pi)) * N ^ 3 := by
      field_simp [Real.pi_ne_zero]; ring
    linarith
  exact hbd.trans (mul_le_of_le_one_left (by positivity) hpi)

private lemma setIntegral_abs_ge_fourthKernel_le {N A : ℝ} (hN : 0 < N) (hA : 0 < A) :
    ∫ β in {β : ℝ | A ≤ |β|}, fourthKernel N β ≤ A ^ (-3 : ℝ) := by
  have hint := integrable_fourthKernel hN
  have hset : {β : ℝ | A ≤ |β|} = Set.Iic (-A) ∪ Set.Ici A := by
    ext β; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
    exact ⟨fun h ↦ h.elim Or.inr (fun h' ↦ Or.inl (by linarith)),
      fun h ↦ h.elim (fun h' ↦ Or.inr (by linarith)) Or.inl⟩
  have hdisj : Disjoint (Set.Iic (-A)) (Set.Ici A) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [Set.mem_Iic.mp h1, Set.mem_Ici.mp h2]
  have hconst : 2 / (3 * (2 * Real.pi) ^ 4) ≤ 1 := by
    have hpow : 1 ≤ (2 * Real.pi) ^ 4 := one_le_pow₀ (by linarith [Real.pi_gt_three])
    rw [div_le_one (by positivity)]; linarith
  have hright := (setIntegral_congr_set Ioi_ae_eq_Ici).symm.trans_le
    (setIntegral_Ioi_fourthKernel_le hN hA)
  have hleft := setIntegral_Iic_neg_fourthKernel_le hN hA
  rw [hset, setIntegral_union hdisj measurableSet_Ici hint.integrableOn hint.integrableOn]
  have hsum : (1 / (3 * (2 * Real.pi) ^ 4)) * A ^ (-3 : ℝ) +
      (1 / (3 * (2 * Real.pi) ^ 4)) * A ^ (-3 : ℝ) =
      (2 / (3 * (2 * Real.pi) ^ 4)) * A ^ (-3 : ℝ) := by ring
  exact (add_le_add hleft hright).trans (hsum ▸ mul_le_of_le_one_left (by positivity) hconst)

/-! ### Finite-sum and telescoping bounds over cube-free denominators -/

private lemma eq_cubeFree_of_bpMultG_ne_zero {q : ℕ} (hq : bpMultG q ≠ 0) :
    q = cubeFreePart₁ q * cubeFreePart₂ q ^ 2 ∧
      |bpMultG q| ≤ (Real.pi ^ 2 / 6) / ((cubeFreePart₁ q : ℝ) * cubeFreePart₂ q) ^ 2 :=
  (abs_bpMultG_le_cubeFree (by rintro rfl; exact hq (by simp))).resolve_left hq

private lemma cubeFreePair_injOn {S : Finset ℕ} (hS : ∀ q ∈ S, bpMultG q ≠ 0) :
    Set.InjOn (fun q ↦ (cubeFreePart₁ q, cubeFreePart₂ q)) S := fun a ha b hb hab ↦ by
  obtain ⟨h1, h2⟩ := Prod.mk.inj hab
  rw [(eq_cubeFree_of_bpMultG_ne_zero (hS a ha)).1,
    (eq_cubeFree_of_bpMultG_ne_zero (hS b hb)).1, h1, h2]

private lemma cubeFreeParts_le {q M₀ : ℕ} (hq : bpMultG q ≠ 0) (hqM : q ≤ M₀) :
    cubeFreePart₁ q ≤ M₀ ∧ cubeFreePart₂ q ≤ M₀ := by
  have hq_eq := (eq_cubeFree_of_bpMultG_ne_zero hq).1
  have h1 := Nat.le_mul_of_pos_right (cubeFreePart₁ q) (pow_pos (cubeFreePart₂_pos q) 2)
  have h2 := Nat.le_mul_of_pos_left (cubeFreePart₂ q ^ 2) (cubeFreePart₁_pos q)
  rw [← hq_eq] at h1 h2
  have hsq : cubeFreePart₂ q ≤ cubeFreePart₂ q ^ 2 := by nlinarith
  exact ⟨h1.trans hqM, (hsq.trans h2).trans hqM⟩

private lemma mul_bpMultG_pow_four_le_cubeFree {q : ℕ} (hq : bpMultG q ≠ 0) :
    (q : ℝ) * |bpMultG q| ^ 4 ≤
      (Real.pi ^ 2 / 6) ^ 4 / ((cubeFreePart₁ q : ℝ) ^ 7 * (cubeFreePart₂ q : ℝ) ^ 6) := by
  obtain ⟨hq_eq, hbd⟩ := eq_cubeFree_of_bpMultG_ne_zero hq
  have hq₁_ne : (cubeFreePart₁ q : ℝ) ≠ 0 := by have := cubeFreePart₁_pos q; positivity
  have hq₂_ne : (cubeFreePart₂ q : ℝ) ≠ 0 := by have := cubeFreePart₂_pos q; positivity
  have hqR : (q : ℝ) = (cubeFreePart₁ q : ℝ) * (cubeFreePart₂ q : ℝ) ^ 2 := by
    exact_mod_cast hq_eq
  calc (q : ℝ) * |bpMultG q| ^ 4
      ≤ ((cubeFreePart₁ q : ℝ) * (cubeFreePart₂ q : ℝ) ^ 2) *
          ((Real.pi ^ 2 / 6) / ((cubeFreePart₁ q : ℝ) * cubeFreePart₂ q) ^ 2) ^ 4 := by
        rw [← hqR]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hbd 4)
          (Nat.cast_nonneg q)
    _ = (Real.pi ^ 2 / 6) ^ 4 / ((cubeFreePart₁ q : ℝ) ^ 7 * (cubeFreePart₂ q : ℝ) ^ 6) := by
        field_simp [hq₁_ne, hq₂_ne]

private lemma sum_filter_bpMultG_ne_zero (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ q, bpMultG q = 0 → f q = 0) :
    ∑ q ∈ s, f q = ∑ q ∈ s.filter (fun q ↦ bpMultG q ≠ 0), f q := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases h0 : bpMultG q = 0 <;> simp [h0, hf]

private lemma den_natCast_div_eq {q a : ℕ} (hq : 1 ≤ q) (hcop : a.Coprime q) :
    ((a : ℚ) / (q : ℚ)).den = q := Int.ofNat_inj.mp <| by
  simpa using Rat.den_div_eq_of_isCoprime (a := (a : ℤ)) (b := (q : ℤ)) (by exact_mod_cast hq)
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop))

private lemma sum_fareyHalfOpen_den_le (M₀ : ℕ) {g : ℕ → ℝ} (hg : ∀ q, 0 ≤ g q) :
    ∑ r ∈ Rat.fareyHalfOpenFinset M₀, g r.den ≤ ∑ q ∈ Finset.Icc 1 M₀, (q : ℝ) * g q := by
  rw [Rat.fareyHalfOpenFinset_def, Finset.sum_biUnion]
  · refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq1 := (Finset.mem_Icc.mp hq).1
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq1)
    rw [Finset.sum_image fun a₁ _ a₂ _ h ↦ Nat.cast_inj.mp ((div_left_inj₀ hq_ne).mp h)]
    have hcard : (((Finset.range q).filter (Nat.Coprime · q)).card : ℝ) ≤ q := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)
    have hcongr : ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q), g ((a : ℚ) / (q : ℚ)).den =
        ∑ _a ∈ (Finset.range q).filter (Nat.Coprime · q), g q :=
      Finset.sum_congr rfl fun a ha ↦ by rw [den_natCast_div_eq hq1 (Finset.mem_filter.mp ha).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (hg q)
  · intro q₁ hq₁ q₂ hq₂ hne; refine Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦ hne ?_
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hr₁
    obtain ⟨a₂, ha₂, heq⟩ := Finset.mem_image.mp hr₂
    have hd₁ := den_natCast_div_eq (Finset.mem_Icc.mp hq₁).1 (Finset.mem_filter.mp ha₁).2
    have hd₂ := den_natCast_div_eq (Finset.mem_Icc.mp hq₂).1 (Finset.mem_filter.mp ha₂).2
    rw [heq] at hd₂; exact hd₁.symm.trans hd₂

private lemma sum_le_of_injOn {α β : Type*} {S : Finset α} {T : Finset β}
    {f : α → ℝ} {g : β → ℝ} (φ : α → β) (hinj : Set.InjOn φ S)
    (hg : ∀ y ∈ T, 0 ≤ g y) (h : ∀ x ∈ S, φ x ∈ T ∧ f x ≤ g (φ x)) :
    ∑ x ∈ S, f x ≤ ∑ y ∈ T, g y := by
  classical
  exact (Finset.sum_le_sum fun x hx ↦ (h x hx).2).trans <|
    (Finset.sum_image (f := g) hinj).symm.trans_le <| Finset.sum_le_sum_of_subset_of_nonneg
      (fun y hy ↦ by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact (h x hx).1)
      fun y hy _ ↦ hg y hy

private lemma pow_pred_le_succ_sub_self (p : ℕ) (hp : 1 ≤ p) {x : ℝ} (hx : 0 ≤ x) :
    x ^ (p - 1) ≤ (x + 1) ^ p - x ^ p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : 0 ≤ (x + 1) ^ (k + 1) - x ^ (k + 1) :=
      (pow_nonneg hx _).trans (ih (by omega))
    rw [Nat.add_sub_cancel, pow_succ' (x + 1) (k + 1), pow_succ' x (k + 1)]
    nlinarith

private lemma sum_Icc_inv_pow_succ_le (p a b : ℕ) (hp : 1 ≤ p) (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc (a + 1) b, (1 : ℝ) / (k : ℝ) ^ (p + 1) ≤ 1 / (a : ℝ) ^ p := by
  have hstep : ∀ m : ℕ, 1 ≤ m →
      (1 : ℝ) / ((m : ℝ) + 1) ^ (p + 1) ≤ 1 / (m : ℝ) ^ p - 1 / ((m : ℝ) + 1) ^ p := fun m hm ↦ by
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    rw [div_sub_div _ _ (pow_ne_zero p hm_pos.ne') (pow_ne_zero p hm1_pos.ne'),
      div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [one_mul, mul_one]
    have hpow_le : (m : ℝ) ^ p ≤ (((m : ℝ) + 1) ^ p - (m : ℝ) ^ p) * ((m : ℝ) + 1) := by
      have hp1 := pow_pred_le_succ_sub_self p hp hm_nn
      have hmp : (m : ℝ) ^ p = (m : ℝ) ^ (p - 1) * (m : ℝ) := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
      nlinarith [pow_nonneg hm_nn (p - 1)]
    have hsucc : ((m : ℝ) + 1) ^ (p + 1) = ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ p := pow_succ' _ _
    rw [hsucc]
    exact (mul_le_mul_of_nonneg_right hpow_le (by positivity)).trans_eq (by ring)
  rcases le_or_gt b a with hba | hab
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab.le; clear hab
    suffices h : ∑ k ∈ Finset.Icc (a + 1) (a + n), (1 : ℝ) / (k : ℝ) ^ (p + 1) ≤
        1 / (a : ℝ) ^ p - 1 / ((a + n : ℕ) : ℝ) ^ p from
      h.trans (sub_le_self _ (by positivity))
    induction n with
    | zero => simp
    | succ k ih =>
      rw [show a + (k + 1) = a + k + 1 by omega,
        show Finset.Icc (a + 1) (a + k + 1) =
          insert (a + k + 1) (Finset.Icc (a + 1) (a + k)) by ext m; simp; omega,
        Finset.sum_insert (by simp)]
      have hs := hstep (a + k) (by omega)
      rw [Nat.cast_add] at ih hs ⊢; push_cast at ih hs ⊢; linarith

private lemma sum_Icc_inv_sq_le_two (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 := by
  rcases K with _ | n
  · simp
  · rw [show Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) by ext m; simp; omega,
      Finset.sum_insert (by simp)]
    have htail := sum_Icc_inv_pow_succ_le 1 1 (n + 1) le_rfl le_rfl
    norm_num at htail ⊢; linarith

private lemma sum_bpMultG_pow_four_mul_le (M₀ : ℕ) :
    ∑ q ∈ Finset.Icc 1 M₀, (q : ℝ) * |bpMultG q| ^ 4 ≤ 4 * (Real.pi ^ 2 / 6) ^ 4 := by
  rw [sum_filter_bpMultG_ne_zero _ _ fun q hq ↦ by simp [hq]]
  let S := (Finset.Icc 1 M₀).filter (fun q ↦ bpMultG q ≠ 0)
  let φ : ℕ → ℕ × ℕ := fun q ↦ (cubeFreePart₁ q, cubeFreePart₂ q)
  have hS_prop : ∀ q ∈ S, φ q ∈ Finset.Icc 1 M₀ ×ˢ Finset.Icc 1 M₀ ∧
      (q : ℝ) * |bpMultG q| ^ 4 ≤
        (Real.pi ^ 2 / 6) ^ 4 * ((1 / ((φ q).1 : ℝ) ^ 2) * (1 / ((φ q).2 : ℝ) ^ 2)) :=
    fun q hqS ↦ by
      obtain ⟨hqI, hqnz⟩ := Finset.mem_filter.mp hqS
      have hq₁_pos := cubeFreePart₁_pos q
      have hq₂_pos := cubeFreePart₂_pos q
      obtain ⟨hq₁_le, hq₂_le⟩ := cubeFreeParts_le hqnz (Finset.mem_Icc.mp hqI).2
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq₁_pos, hq₁_le⟩,
        Finset.mem_Icc.mpr ⟨hq₂_pos, hq₂_le⟩⟩,
        (mul_bpMultG_pow_four_le_cubeFree hqnz).trans ?_⟩
      rw [one_div_mul_one_div, mul_one_div]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul
        (pow_le_pow_right₀ (by exact_mod_cast hq₁_pos) (by norm_num))
        (pow_le_pow_right₀ (by exact_mod_cast hq₂_pos) (by norm_num))
        (by positivity) (by positivity))
  calc ∑ q ∈ S, (q : ℝ) * |bpMultG q| ^ 4
      ≤ ∑ p ∈ Finset.Icc 1 M₀ ×ˢ Finset.Icc 1 M₀,
          (Real.pi ^ 2 / 6) ^ 4 * ((1 / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2)) :=
        sum_le_of_injOn φ (cubeFreePair_injOn fun _ hq ↦ (Finset.mem_filter.mp hq).2)
          (fun _ _ ↦ by positivity) hS_prop
    _ = (Real.pi ^ 2 / 6) ^ 4 * (∑ q₁ ∈ Finset.Icc 1 M₀, (1 : ℝ) / (q₁ : ℝ) ^ 2) *
          ∑ q₂ ∈ Finset.Icc 1 M₀, (1 : ℝ) / (q₂ : ℝ) ^ 2 := by
        rw [Finset.sum_product]; dsimp only
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
    _ ≤ 4 * (Real.pi ^ 2 / 6) ^ 4 := by
        have h2 := sum_Icc_inv_sq_le_two M₀
        exact (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h2
          (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans_eq (by ring)

/-! ### Full $[0, 1]$ and minor-arc fourth-moment bounds -/

private lemma norm_majorArcApprox_pow_four_eq_of_mem_Ioo {N : ℝ} (hN : 1 ≤ N) {r : ℚ}
    (hr : r ∈ Rat.fareyFinset ⌊Real.sqrt N⌋₊) {α : ℝ}
    (hα : α ∈ Set.Ioo (Rat.fareyLeftCut ⌊Real.sqrt N⌋₊ r : ℝ)
      (Rat.fareyRightCut ⌊Real.sqrt N⌋₊ r : ℝ)) :
    ‖majorArcApprox N α‖ ^ 4 =
      ((6 / Real.pi ^ 2) ^ 4 * |bpMultG r.den| ^ 4) * fourthKernel N (α - (r : ℝ)) := by
  have hIcc := Rat.fareyArc_subset_Icc hr (Rat.mem_fareyArc.mpr (Set.Ioo_subset_Icc_self hα))
  have hab : (Rat.fareyLeftCut ⌊Real.sqrt N⌋₊ r : ℝ) ≤
      (Rat.fareyRightCut ⌊Real.sqrt N⌋₊ r : ℝ) := Rat.cast_le.mpr
    ((Rat.fareyLeftCut_le_self hr).trans (Rat.self_le_fareyRightCut hr))
  have hb_le1 : (Rat.fareyRightCut ⌊Real.sqrt N⌋₊ r : ℝ) ≤ 1 :=
    (Rat.fareyArc_subset_Icc hr (Rat.mem_fareyArc.mpr ⟨hab, le_rfl⟩)).2
  have hcent := fareyCenter_eq_of_mem_Ioo hN hr hα
  have hfract := Int.fract_eq_self.mpr ⟨hIcc.1, lt_of_lt_of_le hα.2 hb_le1⟩
  simp only [majorArcApprox_def, hN, ↓reduceIte, hcent, hfract, fourthKernel]
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 6 / Real.pi ^ 2), mul_pow, mul_pow]

/-- Full fourth-moment bound: $\int_0^1 \|\tilde S^*(\alpha; N)\|^4\,d\alpha \le C N^3$ for
all $N \ge 2$. -/
theorem exists_integral_zero_one_majorArcApprox_pow_four_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℝ}, 2 ≤ N →
      ∫ α in (0 : ℝ)..1, ‖majorArcApprox N α‖ ^ 4 ≤ C * N ^ 3 := by
  refine ⟨5, by norm_num, fun {N} hN ↦ ?_⟩
  have hN₁ : 1 ≤ N := by linarith only [hN]
  have hN_pos : 0 < N := by linarith only [hN]
  set M₀ : ℕ := ⌊Real.sqrt N⌋₊
  have hM₀ : 1 ≤ M₀ := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr hN₁)
  have harc : ∀ r ∈ Rat.fareyFinset M₀,
      ∫ α in (Rat.fareyLeftCut M₀ r : ℝ)..(Rat.fareyRightCut M₀ r : ℝ),
          ‖majorArcApprox N α‖ ^ 4 ≤
        ((6 / Real.pi ^ 2) ^ 4 * |bpMultG r.den| ^ 4) * N ^ 3 := fun r hr ↦ by
    set a : ℝ := (Rat.fareyLeftCut M₀ r : ℝ)
    set b : ℝ := (Rat.fareyRightCut M₀ r : ℝ)
    have hab : a ≤ b := Rat.cast_le.mpr
      ((Rat.fareyLeftCut_le_self hr).trans (Rat.self_le_fareyRightCut hr))
    have hneb : ∀ᵐ α ∂MeasureTheory.volume, α ≠ b := by
      rw [ae_iff, show {α : ℝ | ¬ α ≠ b} = {b} by ext α; simp]; exact measure_singleton _
    have hcongr : ∫ α in a..b, ‖majorArcApprox N α‖ ^ 4 =
        ∫ α in a..b, ((6 / Real.pi ^ 2) ^ 4 * |bpMultG r.den| ^ 4) *
          fourthKernel N (α - (r : ℝ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hneb] with α hαb hαI
      rw [Set.uIoc_of_le hab] at hαI
      exact norm_majorArcApprox_pow_four_eq_of_mem_Ioo hN₁ hr ⟨hαI.1, lt_of_le_of_ne hαI.2 hαb⟩
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fourthKernel N) (r : ℝ),
      intervalIntegral.integral_of_le (by linarith)]
    exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral (integrable_fourthKernel hN_pos)
      (Eventually.of_forall (fourthKernel_nonneg N))).trans (integral_fourthKernel_le hN_pos))
      (by positivity)
  have hpi_cancel : (6 / Real.pi ^ 2) ^ 4 * (Real.pi ^ 2 / 6) ^ 4 = 1 := by
    rw [← mul_pow]; field_simp [Real.pi_ne_zero]
  have hpi_le : (6 / Real.pi ^ 2) ^ 4 ≤ 1 := pow_le_one₀ (by positivity)
    ((div_le_one (by positivity)).mpr (by nlinarith [Real.pi_gt_three]))
  calc ∫ α in (0 : ℝ)..1, ‖majorArcApprox N α‖ ^ 4
      = ∑ r ∈ Rat.fareyFinset M₀,
          ∫ α in (Rat.fareyLeftCut M₀ r : ℝ)..(Rat.fareyRightCut M₀ r : ℝ),
            ‖majorArcApprox N α‖ ^ 4 :=
        Rat.intervalIntegral_volume_zero_one_eq_sum_fareyCut hM₀
          (intervalIntegrable_majorArcApprox_norm_pow_four hN₁)
    _ ≤ ∑ r ∈ Rat.fareyFinset M₀, ((6 / Real.pi ^ 2) ^ 4 * |bpMultG r.den| ^ 4) * N ^ 3 :=
        Finset.sum_le_sum harc
    _ = (6 / Real.pi ^ 2) ^ 4 * N ^ 3 *
          (1 + ∑ r ∈ Rat.fareyHalfOpenFinset M₀, |bpMultG r.den| ^ 4) := by
        rw [Rat.fareyFinset_eq_insert_one hM₀,
          Finset.sum_insert (Rat.not_one_mem_fareyHalfOpenFinset M₀),
          show (1 : ℚ).den = 1 from rfl, bpMultG_one]
        have hsum : ∑ x ∈ Rat.fareyHalfOpenFinset M₀,
              (6 / Real.pi ^ 2) ^ 4 * |bpMultG x.den| ^ 4 * N ^ 3 =
            (6 / Real.pi ^ 2) ^ 4 * N ^ 3 *
              ∑ r ∈ Rat.fareyHalfOpenFinset M₀, |bpMultG r.den| ^ 4 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum]; norm_num; ring
    _ ≤ (6 / Real.pi ^ 2) ^ 4 * N ^ 3 *
          (1 + ∑ q ∈ Finset.Icc 1 M₀, (q : ℝ) * |bpMultG q| ^ 4) := by
        gcongr; exact sum_fareyHalfOpen_den_le M₀ fun q ↦ (by positivity : 0 ≤ |bpMultG q| ^ 4)
    _ ≤ (6 / Real.pi ^ 2) ^ 4 * N ^ 3 * (1 + 4 * (Real.pi ^ 2 / 6) ^ 4) := by
        gcongr; exact sum_bpMultG_pow_four_mul_le M₀
    _ = ((6 / Real.pi ^ 2) ^ 4 + 4 * ((6 / Real.pi ^ 2) ^ 4 * (Real.pi ^ 2 / 6) ^ 4)) *
          N ^ 3 := by ring
    _ ≤ 5 * N ^ 3 := by rw [hpi_cancel]; nlinarith [hpi_le, pow_nonneg hN_pos.le 3]

private lemma setIntegral_minorArcs_inter_fareyArc_le {N Q : ℝ} (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    {r : ℚ} (hr : r ∈ Rat.fareyFinset ⌊Real.sqrt N⌋₊) :
    ∫ α in minorArcs Q N ∩
        Set.Ioo (Rat.fareyLeftCut ⌊Real.sqrt N⌋₊ r : ℝ) (Rat.fareyRightCut ⌊Real.sqrt N⌋₊ r : ℝ),
        ‖majorArcApprox N α‖ ^ 4 ≤
      (6 / Real.pi ^ 2) ^ 4 * N ^ 3 *
        (if (r.den : ℝ) ≤ Q then |bpMultG r.den| ^ 4 * (r.den : ℝ) ^ 3 / Q ^ 3
         else |bpMultG r.den| ^ 4) := by
  have hN_pos : 0 < N := by linarith only [hN]
  have hQ_pos : 0 < Q := by linarith only [hQ]
  set S := minorArcs Q N ∩
    Set.Ioo (Rat.fareyLeftCut ⌊Real.sqrt N⌋₊ r : ℝ) (Rat.fareyRightCut ⌊Real.sqrt N⌋₊ r : ℝ)
  have hS_meas : MeasurableSet S := (measurableSet_minorArcs Q N).inter measurableSet_Ioo
  have hcongr : ∫ α in S, ‖majorArcApprox N α‖ ^ 4 =
      ((6 / Real.pi ^ 2) ^ 4 * |bpMultG r.den| ^ 4) *
        ∫ α in S, fourthKernel N (α - (r : ℝ)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun hS_meas fun α hα ↦
      norm_majorArcApprox_pow_four_eq_of_mem_Ioo hN hr hα.2
  rw [hcongr]
  split_ifs with hqQ
  · have hbound : ∫ α in S, fourthKernel N (α - (r : ℝ)) ≤ N ^ 3 * (r.den : ℝ) ^ 3 / Q ^ 3 := by
      set q : ℕ := r.den
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr r.den_pos
      set A : ℝ := Q / ((q : ℝ) * N)
      have hA_pos : 0 < A := by positivity
      set T : Set ℝ := {β : ℝ | A ≤ |β|}
      have hT_meas : MeasurableSet T :=
        measurableSet_le measurable_const continuous_abs.measurable
      have ha_nn : 0 ≤ r.num := Rat.num_nonneg.mpr (Rat.mem_fareyFinset.mp hr).1.1
      have hcop : IsCoprime r.num (q : ℤ) := by
        have h1 := r.reduced.symm.isCoprime.symm
        rwa [Int.natAbs_of_nonneg ha_nn] at h1
      have hsub : ∀ α ∈ S, α - (r : ℝ) ∈ T := fun α hα ↦ by
        rcases mem_minorArcs_iff.mp hα.1 with ⟨hα_Icc, hnot⟩
        have hgt : Q / N < |(q : ℝ) * α - (r.num : ℝ)| := by
          by_contra hle; push Not at hle
          exact hnot (mem_majorArcs_iff.mpr
            ⟨hα_Icc, q, by exact_mod_cast r.den_pos, hqQ, r.num, hcop, hle⟩)
        have heq : |(q : ℝ) * α - (r.num : ℝ)| = (q : ℝ) * |α - (r : ℝ)| := by
          rw [Rat.cast_def, ← abs_of_pos hq_pos, ← abs_mul]; congr 1
          rw [abs_of_pos hq_pos]; field_simp [hq_pos.ne']
        rw [heq] at hgt
        change A ≤ |α - (r : ℝ)|
        dsimp [A]; rw [div_le_iff₀ (by positivity)]
        calc Q = (Q / N) * N := by field_simp [hN_pos.ne']
          _ ≤ ((q : ℝ) * |α - (r : ℝ)|) * N := mul_le_mul_of_nonneg_right hgt.le hN_pos.le
          _ = |α - (r : ℝ)| * ((q : ℝ) * N) := by ring
      have hArpow : A ^ (-3 : ℝ) = N ^ 3 * (q : ℝ) ^ 3 / Q ^ 3 := by
        rw [Real.rpow_neg hA_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show A = Q / ((q : ℝ) * N) from rfl]
        field_simp [hN_pos.ne', hQ_pos.ne', hq_pos.ne']
      calc ∫ α in S, fourthKernel N (α - (r : ℝ))
          = ∫ α : ℝ, Set.indicator S (fun α ↦ fourthKernel N (α - (r : ℝ))) α :=
            (integral_indicator hS_meas).symm
        _ ≤ ∫ α : ℝ, Set.indicator T (fourthKernel N) (α - (r : ℝ)) :=
            integral_mono (((integrable_fourthKernel hN_pos).comp_sub_right (r : ℝ)).indicator
              hS_meas) (((integrable_fourthKernel hN_pos).indicator hT_meas).comp_sub_right _)
              fun α ↦ by
                by_cases hα : α ∈ S
                · rw [Set.indicator_of_mem hα, Set.indicator_of_mem (hsub α hα)]
                · rw [Set.indicator_of_notMem hα]
                  exact Set.indicator_apply_nonneg fun _ ↦ fourthKernel_nonneg N _
        _ = ∫ β in T, fourthKernel N β := by
            rw [integral_sub_right_eq_self, integral_indicator hT_meas]
        _ ≤ N ^ 3 * (q : ℝ) ^ 3 / Q ^ 3 :=
            (setIntegral_abs_ge_fourthKernel_le hN_pos hA_pos).trans_eq hArpow
    exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by ring)
  · have hbound : ∫ α in S, fourthKernel N (α - (r : ℝ)) ≤ N ^ 3 := by
      refine (setIntegral_le_integral ((integrable_fourthKernel hN_pos).comp_sub_right (r : ℝ))
        (Eventually.of_forall fun _ ↦ fourthKernel_nonneg N _)).trans ?_
      rw [integral_sub_right_eq_self]
      exact integral_fourthKernel_le hN_pos
    exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by ring)

private lemma sqrt_div_cube_eq {Q : ℝ} (hQ : 0 < Q) :
    Real.sqrt Q / Q ^ 3 = Q ^ (-5 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, show Q ^ (3 : ℕ) = Q ^ (3 : ℝ) by norm_num, ← Real.rpow_sub hQ]
  norm_num

private lemma sum_S_le_minorArcs_bound {M₀ : ℕ} {Q : ℝ} (hQ : 1 ≤ Q) :
    ∑ q ∈ (Finset.Icc 1 M₀).filter (fun q : ℕ ↦ (q : ℝ) ≤ Q),
        (q : ℝ) ^ 4 * |bpMultG q| ^ 4 / Q ^ 3 ≤
      2 * (Real.pi ^ 2 / 6) ^ 4 * Q ^ (-5 / 2 : ℝ) := by
  have hQ_pos : 0 < Q := by linarith only [hQ]
  rw [sum_filter_bpMultG_ne_zero _ _ fun q hq ↦ by simp [hq]]
  let S := ((Finset.Icc 1 M₀).filter (fun q : ℕ ↦ (q : ℝ) ≤ Q)).filter (fun q ↦ bpMultG q ≠ 0)
  set M₁ : ℕ := ⌊Q⌋₊
  set M₂ : ℕ := ⌊Real.sqrt Q⌋₊
  let φ : ℕ → ℕ × ℕ := fun q ↦ (cubeFreePart₁ q, cubeFreePart₂ q)
  have hS_prop : ∀ q ∈ S, φ q ∈ Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂ ∧
      (q : ℝ) ^ 4 * |bpMultG q| ^ 4 / Q ^ 3 ≤
        ((Real.pi ^ 2 / 6) ^ 4 / Q ^ 3) * (1 / ((φ q).1 : ℝ) ^ 2) := fun q hqS ↦ by
    obtain ⟨hqIQ, hqnz⟩ := Finset.mem_filter.mp hqS
    have hqQ := (Finset.mem_filter.mp hqIQ).2
    have hq_eq := (eq_cubeFree_of_bpMultG_ne_zero hqnz).1
    have hq₁_pos := cubeFreePart₁_pos q
    have hq₂_pos := cubeFreePart₂_pos q
    have hq₁_le : cubeFreePart₁ q ≤ M₁ := Nat.le_floor <| by
      have h1 := Nat.le_mul_of_pos_right (cubeFreePart₁ q) (pow_pos hq₂_pos 2)
      rw [← hq_eq] at h1; exact (Nat.cast_le.mpr h1).trans hqQ
    have hq₂_le : cubeFreePart₂ q ≤ M₂ := Nat.le_floor <| by
      have h1 := Nat.le_mul_of_pos_left (cubeFreePart₂ q ^ 2) hq₁_pos
      rw [← hq_eq] at h1
      have hsq : (cubeFreePart₂ q : ℝ) ^ 2 ≤ Q := by
        have h1R : ((cubeFreePart₂ q ^ 2 : ℕ) : ℝ) ≤ Q := (Nat.cast_le.mpr h1).trans hqQ
        simpa using h1R
      exact (abs_le_of_sq_le_sq' (hsq.trans_eq (Real.sq_sqrt hQ_pos.le).symm)
        (Real.sqrt_nonneg Q)).2
    have hq₁_ne : (cubeFreePart₁ q : ℝ) ≠ 0 := by positivity
    have hq₂_ne : (cubeFreePart₂ q : ℝ) ≠ 0 := by positivity
    have hqR : (q : ℝ) = (cubeFreePart₁ q : ℝ) * (cubeFreePart₂ q : ℝ) ^ 2 := by
      exact_mod_cast hq_eq
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq₁_pos, hq₁_le⟩,
      Finset.mem_Icc.mpr ⟨hq₂_pos, hq₂_le⟩⟩, ?_⟩
    have hmul4 : (q : ℝ) ^ 4 * |bpMultG q| ^ 4 ≤
        (Real.pi ^ 2 / 6) ^ 4 / (cubeFreePart₁ q : ℝ) ^ 4 :=
      calc (q : ℝ) ^ 4 * |bpMultG q| ^ 4 = ((q : ℝ) * |bpMultG q| ^ 4) * (q : ℝ) ^ 3 := by ring
        _ ≤ ((Real.pi ^ 2 / 6) ^ 4 /
              ((cubeFreePart₁ q : ℝ) ^ 7 * (cubeFreePart₂ q : ℝ) ^ 6)) *
              ((cubeFreePart₁ q : ℝ) * (cubeFreePart₂ q : ℝ) ^ 2) ^ 3 :=
            mul_le_mul (mul_bpMultG_pow_four_le_cubeFree hqnz) (by rw [hqR])
              (by positivity) (by positivity)
        _ = (Real.pi ^ 2 / 6) ^ 4 / (cubeFreePart₁ q : ℝ) ^ 4 := by
            field_simp [hq₁_ne, hq₂_ne]
    calc (q : ℝ) ^ 4 * |bpMultG q| ^ 4 / Q ^ 3
        ≤ ((Real.pi ^ 2 / 6) ^ 4 / Q ^ 3) * (1 / (cubeFreePart₁ q : ℝ) ^ 4) :=
          (div_le_div_of_nonneg_right hmul4 (by positivity)).trans_eq (by ring)
      _ ≤ ((Real.pi ^ 2 / 6) ^ 4 / Q ^ 3) * (1 / (cubeFreePart₁ q : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_right₀ (by exact_mod_cast hq₁_pos) (by norm_num))) (by positivity)
  calc ∑ q ∈ S, (q : ℝ) ^ 4 * |bpMultG q| ^ 4 / Q ^ 3
      ≤ ∑ p ∈ Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂,
          ((Real.pi ^ 2 / 6) ^ 4 / Q ^ 3) * (1 / (p.1 : ℝ) ^ 2) :=
        sum_le_of_injOn φ (cubeFreePair_injOn fun _ hq ↦ (Finset.mem_filter.mp hq).2)
          (fun _ _ ↦ by positivity) hS_prop
    _ = ((Real.pi ^ 2 / 6) ^ 4 / Q ^ 3) * (M₂ : ℝ) *
          ∑ q₁ ∈ Finset.Icc 1 M₁, (1 : ℝ) / (q₁ : ℝ) ^ 2 := by
        rw [Finset.sum_product]; dsimp only
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        simp_rw [← mul_assoc]; rw [← Finset.mul_sum]; ring
    _ ≤ ((Real.pi ^ 2 / 6) ^ 4 / Q ^ 3) * Real.sqrt Q * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.sqrt_nonneg Q)) (by positivity))
          (sum_Icc_inv_sq_le_two M₁) (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = 2 * (Real.pi ^ 2 / 6) ^ 4 * Q ^ (-5 / 2 : ℝ) := by
        rw [← sqrt_div_cube_eq hQ_pos]; ring

private lemma sum_S_gt_minorArcs_bound {M₀ : ℕ} {Q : ℝ} (hQ : 1 ≤ Q) :
    ∑ q ∈ (Finset.Icc 1 M₀).filter (fun q : ℕ ↦ Q < (q : ℝ)), (q : ℝ) * |bpMultG q| ^ 4 ≤
      128 * (Real.pi ^ 2 / 6) ^ 4 * Q ^ (-5 / 2 : ℝ) := by
  have hQ_pos : 0 < Q := by linarith only [hQ]
  set M₂ : ℕ := ⌊Real.sqrt Q⌋₊
  have hM₂_pos : 1 ≤ M₂ := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr hQ)
  have hsqrt_inv5 : (1 : ℝ) / (M₂ : ℝ) ^ 5 ≤ 32 * Q ^ (-5 / 2 : ℝ) := by
    have hM₂_ge : Real.sqrt Q / 2 ≤ (M₂ : ℝ) := by
      have hlt := Nat.lt_floor_add_one (Real.sqrt Q)
      have h1 : (1 : ℝ) ≤ M₂ := by exact_mod_cast hM₂_pos
      linarith
    refine (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) hM₂_ge 5)).trans_eq ?_
    rw [div_pow, one_div_div, show (2 : ℝ) ^ 5 = 32 by norm_num, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le, div_eq_mul_inv, ← Real.rpow_neg hQ_pos.le]
    congr 2; norm_num
  let S₁ := (Finset.Icc 1 M₀).filter
    (fun q : ℕ ↦ Q < (q : ℝ) ∧ bpMultG q ≠ 0 ∧ M₂ < cubeFreePart₂ q)
  let S₂ := (Finset.Icc 1 M₀).filter
    (fun q : ℕ ↦ Q < (q : ℝ) ∧ bpMultG q ≠ 0 ∧ cubeFreePart₂ q ≤ M₂)
  have hsplit : ∑ q ∈ (Finset.Icc 1 M₀).filter (fun q : ℕ ↦ Q < (q : ℝ)),
        (q : ℝ) * |bpMultG q| ^ 4 =
      (∑ q ∈ S₁, (q : ℝ) * |bpMultG q| ^ 4) + (∑ q ∈ S₂, (q : ℝ) * |bpMultG q| ^ 4) := by
    dsimp only [S₁, S₂]
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases h1 : Q < (q : ℝ) <;> by_cases h2 : bpMultG q = 0 <;>
      by_cases h3 : M₂ < cubeFreePart₂ q <;> simp [h1, h2, h3, Nat.not_le.mpr, Nat.not_lt.mp]
  have hS₁_bd : ∑ q ∈ S₁, (q : ℝ) * |bpMultG q| ^ 4 ≤
      64 * (Real.pi ^ 2 / 6) ^ 4 * Q ^ (-5 / 2 : ℝ) := by
    let φ₁ : ℕ → ℕ × ℕ := fun q ↦ (cubeFreePart₁ q, cubeFreePart₂ q)
    have hS₁_prop : ∀ q ∈ S₁, φ₁ q ∈ Finset.Icc 1 M₀ ×ˢ Finset.Icc (M₂ + 1) M₀ ∧
        (q : ℝ) * |bpMultG q| ^ 4 ≤
          (Real.pi ^ 2 / 6) ^ 4 * ((1 / ((φ₁ q).1 : ℝ) ^ 2) * (1 / ((φ₁ q).2 : ℝ) ^ 6)) :=
      fun q hqS ↦ by
        obtain ⟨hqI, _, hqnz, hq₂_gt⟩ := Finset.mem_filter.mp hqS
        have hq₁_pos := cubeFreePart₁_pos q
        have hq₂_pos := cubeFreePart₂_pos q
        obtain ⟨hq₁_le, hq₂_le⟩ := cubeFreeParts_le hqnz (Finset.mem_Icc.mp hqI).2
        refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq₁_pos, hq₁_le⟩,
          Finset.mem_Icc.mpr ⟨hq₂_gt, hq₂_le⟩⟩,
          (mul_bpMultG_pow_four_le_cubeFree hqnz).trans ?_⟩
        rw [one_div_mul_one_div, mul_one_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by exact_mod_cast hq₁_pos) (by norm_num)) (by positivity))
    calc ∑ q ∈ S₁, (q : ℝ) * |bpMultG q| ^ 4
        ≤ ∑ p ∈ Finset.Icc 1 M₀ ×ˢ Finset.Icc (M₂ + 1) M₀,
            (Real.pi ^ 2 / 6) ^ 4 * ((1 / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 6)) :=
          sum_le_of_injOn φ₁ (cubeFreePair_injOn fun _ hq ↦ (Finset.mem_filter.mp hq).2.2.1)
            (fun _ _ ↦ by positivity) hS₁_prop
      _ = (Real.pi ^ 2 / 6) ^ 4 * (∑ q₁ ∈ Finset.Icc 1 M₀, (1 : ℝ) / (q₁ : ℝ) ^ 2) *
            ∑ q₂ ∈ Finset.Icc (M₂ + 1) M₀, (1 : ℝ) / (q₂ : ℝ) ^ 6 := by
          rw [Finset.sum_product]; dsimp only
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
      _ ≤ (Real.pi ^ 2 / 6) ^ 4 * 2 * (32 * Q ^ (-5 / 2 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_two M₀) (by positivity))
            ((sum_Icc_inv_pow_succ_le 5 M₂ M₀ (by norm_num) hM₂_pos).trans hsqrt_inv5)
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = 64 * (Real.pi ^ 2 / 6) ^ 4 * Q ^ (-5 / 2 : ℝ) := by ring
  have hS₂_bd : ∑ q ∈ S₂, (q : ℝ) * |bpMultG q| ^ 4 ≤
      64 * (Real.pi ^ 2 / 6) ^ 4 * Q ^ (-5 / 2 : ℝ) := by
    let T₂ : Finset ((q₂ : ℕ) × ℕ) :=
      (Finset.Icc 1 M₂).sigma fun q₂ ↦ Finset.Icc (⌊Q / (q₂ : ℝ) ^ 2⌋₊ + 1) M₀
    let φ₂ : ℕ → (q₂ : ℕ) × ℕ := fun q ↦ ⟨cubeFreePart₂ q, cubeFreePart₁ q⟩
    have hφ₂_inj : Set.InjOn φ₂ S₂ := fun a ha b hb hab ↦ by
      have h2 : cubeFreePart₂ a = cubeFreePart₂ b := congrArg Sigma.fst hab
      have h1 : cubeFreePart₁ a = cubeFreePart₁ b := by
        simpa [φ₂, h2] using congrArg Sigma.snd hab
      rw [(eq_cubeFree_of_bpMultG_ne_zero (Finset.mem_filter.mp ha).2.2.1).1,
        (eq_cubeFree_of_bpMultG_ne_zero (Finset.mem_filter.mp hb).2.2.1).1, h1, h2]
    have hS₂_prop : ∀ q ∈ S₂, φ₂ q ∈ T₂ ∧
        (q : ℝ) * |bpMultG q| ^ 4 ≤
          (Real.pi ^ 2 / 6) ^ 4 * (1 / (((φ₂ q).2 : ℝ) ^ 7 * ((φ₂ q).1 : ℝ) ^ 6)) :=
      fun q hqS ↦ by
        obtain ⟨hqI, hqQ, hqnz, hq₂_le⟩ := Finset.mem_filter.mp hqS
        have hq₂_pos := cubeFreePart₂_pos q
        have hq₂_Rpos : (0 : ℝ) < cubeFreePart₂ q := Nat.cast_pos.mpr hq₂_pos
        obtain ⟨hq₁_le, _⟩ := cubeFreeParts_le hqnz (Finset.mem_Icc.mp hqI).2
        have hqR : (q : ℝ) = (cubeFreePart₁ q : ℝ) * (cubeFreePart₂ q : ℝ) ^ 2 := by
          exact_mod_cast (eq_cubeFree_of_bpMultG_ne_zero hqnz).1
        have hq₁_gt : ⌊Q / (cubeFreePart₂ q : ℝ) ^ 2⌋₊ + 1 ≤ cubeFreePart₁ q :=
          (Nat.floor_lt (by positivity)).mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith))
        refine ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hq₂_pos, hq₂_le⟩,
          Finset.mem_Icc.mpr ⟨hq₁_gt, hq₁_le⟩⟩,
          (mul_bpMultG_pow_four_le_cubeFree hqnz).trans_eq (by dsimp [φ₂]; ring)⟩
    have hinner_bd : ∀ q₂ ∈ Finset.Icc 1 M₂,
        (1 / (q₂ : ℝ) ^ 6) *
          (∑ q₁ ∈ Finset.Icc (⌊Q / (q₂ : ℝ) ^ 2⌋₊ + 1) M₀, (1 : ℝ) / (q₁ : ℝ) ^ 7) ≤
        64 / Q ^ 3 := fun q₂ hq₂ ↦ by
      obtain ⟨hq₂_pos, hq₂_le⟩ := Finset.mem_Icc.mp hq₂
      have hq₂_sq_le : (q₂ : ℝ) ^ 2 ≤ Q := by
        have h1 := (Nat.cast_le (α := ℝ).mpr hq₂_le).trans (Nat.floor_le (Real.sqrt_nonneg Q))
        exact (pow_le_pow_left₀ (Nat.cast_nonneg q₂) h1 2).trans_eq (Real.sq_sqrt hQ_pos.le)
      have hq₂_Rpos : (0 : ℝ) < q₂ := Nat.cast_pos.mpr hq₂_pos
      set a := ⌊Q / (q₂ : ℝ) ^ 2⌋₊
      have ha_pos : 1 ≤ a := Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr hq₂_sq_le)
      have ha_ge : Q / (2 * (q₂ : ℝ) ^ 2) ≤ (a : ℝ) := by
        have hlt := Nat.lt_floor_add_one (Q / (q₂ : ℝ) ^ 2)
        have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha_pos
        rw [show Q / (2 * (q₂ : ℝ) ^ 2) = (Q / (q₂ : ℝ) ^ 2) / 2 by ring]; linarith
      have hinv6 : 1 / (a : ℝ) ^ 6 ≤ 64 * (q₂ : ℝ) ^ 12 / Q ^ 6 :=
        (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ (by positivity) ha_ge 6)).trans_eq
          (by field_simp [hQ_pos.ne', hq₂_Rpos.ne']; ring)
      calc (1 / (q₂ : ℝ) ^ 6) * (∑ q₁ ∈ Finset.Icc (a + 1) M₀, (1 : ℝ) / (q₁ : ℝ) ^ 7)
          ≤ (1 / (q₂ : ℝ) ^ 6) * (64 * (q₂ : ℝ) ^ 12 / Q ^ 6) :=
            mul_le_mul_of_nonneg_left
              ((sum_Icc_inv_pow_succ_le 6 a M₀ (by norm_num) ha_pos).trans hinv6) (by positivity)
        _ = 64 * ((q₂ : ℝ) ^ 2) ^ 3 / Q ^ 6 := by field_simp [hq₂_Rpos.ne', hQ_pos.ne']
        _ ≤ 64 * Q ^ 3 / Q ^ 6 := by gcongr
        _ = 64 / Q ^ 3 := by field_simp [hQ_pos.ne']
    calc ∑ q ∈ S₂, (q : ℝ) * |bpMultG q| ^ 4
        ≤ ∑ x ∈ T₂, (Real.pi ^ 2 / 6) ^ 4 * (1 / ((x.2 : ℝ) ^ 7 * (x.1 : ℝ) ^ 6)) :=
          sum_le_of_injOn φ₂ hφ₂_inj (fun _ _ ↦ by positivity) hS₂_prop
      _ = (Real.pi ^ 2 / 6) ^ 4 * ∑ q₂ ∈ Finset.Icc 1 M₂, (1 / (q₂ : ℝ) ^ 6) *
            ∑ q₁ ∈ Finset.Icc (⌊Q / (q₂ : ℝ) ^ 2⌋₊ + 1) M₀, (1 : ℝ) / (q₁ : ℝ) ^ 7 := by
          rw [Finset.sum_sigma, Finset.mul_sum]; refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun q₁ _ ↦ by ring
      _ ≤ (Real.pi ^ 2 / 6) ^ 4 * ∑ _q₂ ∈ Finset.Icc 1 M₂, (64 / Q ^ 3) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner_bd) (by positivity)
      _ = 64 * (Real.pi ^ 2 / 6) ^ 4 * ((M₂ : ℝ) / Q ^ 3) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
      _ ≤ 64 * (Real.pi ^ 2 / 6) ^ 4 * Q ^ (-5 / 2 : ℝ) := by
          rw [← sqrt_div_cube_eq hQ_pos]; gcongr; exact Nat.floor_le (Real.sqrt_nonneg Q)
  rw [hsplit]; linarith

/-- Minor-arc fourth-moment bound: there exists an absolute constant $C > 0$ such that for all
$N \ge 2$ and $1 \le Q \le \frac{1}{2} N^{1/2}$,
$$\int_{\mathfrak{m}(Q)} \|\tilde S^*(\alpha; N)\|^4\,d\alpha \le C N^3 Q^{-5/2}.$$ -/
theorem exists_integral_minorArcs_majorArcApprox_pow_four_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {N Q : ℝ}, 2 ≤ N → 1 ≤ Q → Q ≤ (1 / 2) * Real.sqrt N →
      ∫ α in minorArcs Q N, ‖majorArcApprox N α‖ ^ 4 ≤ C * N ^ 3 * Q ^ (-5 / 2 : ℝ) := by
  refine ⟨131, by norm_num, fun {N Q} hN hQ _ ↦ ?_⟩
  have hN₁ : 1 ≤ N := by linarith only [hN]
  have hN_pos : 0 < N := by linarith only [hN]
  have hQ_pos : 0 < Q := by linarith only [hQ]
  set M₀ : ℕ := ⌊Real.sqrt N⌋₊
  have hM₀ : 1 ≤ M₀ := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr hN₁)
  let I_r : ℚ → Set ℝ := fun r ↦
    Set.Ioo (Rat.fareyLeftCut M₀ r : ℝ) (Rat.fareyRightCut M₀ r : ℝ)
  let U : Set ℝ := ⋃ r ∈ Rat.fareyFinset M₀, I_r r
  let F : Set ℝ :=
    ((Rat.fareyFinset M₀).image (fun r ↦ (Rat.fareyLeftCut M₀ r : ℝ)) : Set ℝ) ∪
      ((Rat.fareyFinset M₀).image (fun r ↦ (Rat.fareyRightCut M₀ r : ℝ)) : Set ℝ) ∪ {0, 1}
  have hF_meas : MeasureTheory.volume F = 0 :=
    (((Finset.finite_toSet _).union (Finset.finite_toSet _)).union
      (Set.finite_insert.mpr (Set.finite_singleton _))).measure_zero _
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ U ∪ F := fun x hx ↦ by
    have hx_mem : x ∈ ⋃ r ∈ Rat.fareyFinset M₀, Rat.fareyArc M₀ r := by
      rw [Rat.biUnion_fareyArc hM₀]; exact hx
    rcases Set.mem_iUnion₂.mp hx_mem with ⟨r, hr, hxr⟩
    rw [Rat.mem_fareyArc] at hxr
    by_cases hL : x = (Rat.fareyLeftCut M₀ r : ℝ)
    · right; left; left; exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, hr, hL.symm⟩)
    · by_cases hR : x = (Rat.fareyRightCut M₀ r : ℝ)
      · right; left; right; exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, hr, hR.symm⟩)
      · left; exact Set.mem_iUnion₂.mpr
          ⟨r, hr, lt_of_le_of_ne hxr.1 (Ne.symm hL), lt_of_le_of_ne hxr.2 hR⟩
  have hminor_ae : minorArcs Q N =ᵐ[MeasureTheory.volume] minorArcs Q N ∩ U := by
    refine MeasureTheory.ae_eq_set.mpr ⟨measure_mono_null (fun x hx ↦ ?_) hF_meas, ?_⟩
    · rcases hIcc_sub (minorArcs_subset_Icc Q N hx.1) with h1 | h2
      · exact (hx.2 ⟨hx.1, h1⟩).elim
      · exact h2
    · simp [Set.sdiff_eq_empty.mpr Set.inter_subset_left]
  have hU_eq : minorArcs Q N ∩ U = ⋃ r ∈ Rat.fareyFinset M₀, (minorArcs Q N ∩ I_r r) := by
    ext x; simp only [U, Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨hx, r, hr, hxr⟩ ↦ ⟨r, hr, hx, hxr⟩, fun ⟨r, hr, hx, hxr⟩ ↦ ⟨hx, r, hr, hxr⟩⟩
  have hdisj : (Rat.fareyFinset M₀ : Set ℚ).Pairwise
      (Function.onFun Disjoint fun r ↦ minorArcs Q N ∩ I_r r) :=
    (Rat.pairwiseDisjoint_Ioo_fareyCut M₀).mono' fun _ _ h ↦
      h.mono Set.inter_subset_right Set.inter_subset_right
  have hint_piece : ∀ r ∈ Rat.fareyFinset M₀,
      IntegrableOn (fun α : ℝ ↦ ‖majorArcApprox N α‖ ^ 4) (minorArcs Q N ∩ I_r r) := fun r _ ↦
    (integrableOn_majorArcApprox_norm_pow_four hN₁).mono_set
      (Set.inter_subset_left.trans (minorArcs_subset_Icc Q N))
  let g : ℕ → ℝ := fun q ↦
    if (q : ℝ) ≤ Q then |bpMultG q| ^ 4 * (q : ℝ) ^ 3 / Q ^ 3 else |bpMultG q| ^ 4
  have hg_sum : ∫ α in minorArcs Q N, ‖majorArcApprox N α‖ ^ 4 ≤
      (6 / Real.pi ^ 2) ^ 4 * N ^ 3 * (g 1 + ∑ q ∈ Finset.Icc 1 M₀, (q : ℝ) * g q) := by
    rw [setIntegral_congr_set hminor_ae, hU_eq,
      integral_biUnion_finset (Rat.fareyFinset M₀)
        (fun r _ ↦ (measurableSet_minorArcs Q N).inter measurableSet_Ioo) hdisj hint_piece]
    calc ∑ r ∈ Rat.fareyFinset M₀, ∫ α in minorArcs Q N ∩ I_r r, ‖majorArcApprox N α‖ ^ 4
        ≤ ∑ r ∈ Rat.fareyFinset M₀, (6 / Real.pi ^ 2) ^ 4 * N ^ 3 * g r.den :=
          Finset.sum_le_sum fun r hr ↦ setIntegral_minorArcs_inter_fareyArc_le hN₁ hQ hr
      _ = (6 / Real.pi ^ 2) ^ 4 * N ^ 3 *
            (g 1 + ∑ r ∈ Rat.fareyHalfOpenFinset M₀, g r.den) := by
          rw [← Finset.mul_sum, Rat.fareyFinset_eq_insert_one hM₀,
            Finset.sum_insert (Rat.not_one_mem_fareyHalfOpenFinset M₀)]
          rfl
      _ ≤ (6 / Real.pi ^ 2) ^ 4 * N ^ 3 * (g 1 + ∑ q ∈ Finset.Icc 1 M₀, (q : ℝ) * g q) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl
            (sum_fareyHalfOpen_den_le M₀ fun q ↦ by dsimp [g]; split_ifs <;> positivity))
            (by positivity)
  have hg1_bd : g 1 ≤ Q ^ (-5 / 2 : ℝ) := by
    dsimp [g]
    rw [ite_eq_left (by simpa using hQ), bpMultG_one, abs_one, one_pow, Nat.cast_one, one_pow,
      one_mul, show (1 / Q ^ 3 : ℝ) = Q ^ (-3 : ℝ) by
        rw [Real.rpow_neg hQ_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, one_div]]
    exact Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
  have hsplit_q : ∑ q ∈ Finset.Icc 1 M₀, (q : ℝ) * g q =
      (∑ q ∈ (Finset.Icc 1 M₀).filter (fun q : ℕ ↦ (q : ℝ) ≤ Q),
        (q : ℝ) ^ 4 * |bpMultG q| ^ 4 / Q ^ 3) +
      (∑ q ∈ (Finset.Icc 1 M₀).filter (fun q : ℕ ↦ Q < (q : ℝ)), (q : ℝ) * |bpMultG q| ^ 4) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp [g]; by_cases hq : (q : ℝ) ≤ Q <;> simp [hq, not_lt.mpr, lt_of_not_ge]; ring
  have hpi_cancel : (6 / Real.pi ^ 2) ^ 4 * (Real.pi ^ 2 / 6) ^ 4 = 1 := by
    rw [← mul_pow]; field_simp [Real.pi_ne_zero]
  have hpi_le : (6 / Real.pi ^ 2) ^ 4 ≤ 1 := pow_le_one₀ (by positivity)
    ((div_le_one (by positivity)).mpr (by nlinarith [Real.pi_gt_three]))
  have hinner : g 1 + ∑ q ∈ Finset.Icc 1 M₀, (q : ℝ) * g q ≤
      (1 + 130 * (Real.pi ^ 2 / 6) ^ 4) * Q ^ (-5 / 2 : ℝ) := by
    linarith [hg1_bd, hsplit_q, sum_S_le_minorArcs_bound (M₀ := M₀) hQ,
      sum_S_gt_minorArcs_bound (M₀ := M₀) hQ]
  have hNQ : 0 ≤ N ^ 3 * Q ^ (-5 / 2 : ℝ) := by positivity
  calc ∫ α in minorArcs Q N, ‖majorArcApprox N α‖ ^ 4
      ≤ (6 / Real.pi ^ 2) ^ 4 * N ^ 3 *
          ((1 + 130 * (Real.pi ^ 2 / 6) ^ 4) * Q ^ (-5 / 2 : ℝ)) :=
        hg_sum.trans (mul_le_mul_of_nonneg_left hinner (by positivity))
    _ = ((6 / Real.pi ^ 2) ^ 4 + 130 * ((6 / Real.pi ^ 2) ^ 4 * (Real.pi ^ 2 / 6) ^ 4)) *
          (N ^ 3 * Q ^ (-5 / 2 : ℝ)) := by ring
    _ ≤ 131 * N ^ 3 * Q ^ (-5 / 2 : ℝ) := by rw [hpi_cancel]; nlinarith

end Papers.arxiv_2609_03961
