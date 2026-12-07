module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Pellegrino, Anselmo Raposo Junior,
   "Subexponential Bohnenblust-Hille Inequalities on Finite Cyclic Groups", arXiv:2608.05366v2,
   https://arxiv.org/abs/2608.05366v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05366.BlockRecurrence

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Coarse Exponential Bound and Exact Recurrence

This module formalizes Section 4.3 (`subsec:coarse-start`) and Proposition `prop:exact-recursion`
of Pellegrino and Raposo (`arXiv:2608.05366`), proving the interaction-order-one estimate
`BH^{int}_{1,q} ≤ 1 + 2π(q - 1)`, the endpoint `L_1`--`L_2` inequality, unconditional
boundedness `BddAbove (bhIntRatios d q)` and `BddAbove (bhDegRatios d q)`, the coarse
exponential upper bound `log BH^{int}_{r,q} = O_q(r)`, and the unconditional exact recurrence.

## Main declarations

* `interaction_one_bound`: `BH^{int}_{1,q} ≤ 1 + 2π(q - 1)` (`\label{lem:interaction-one}`).
* `endpoint_l1_l2`: `‖g‖_2 ≤ 2^{3 γ_q k} ‖g‖_1` (`\label{lem:endpoint-L1-L2}`).
* `bddAbove_bhIntRatios`, `bddAbove_bhDegRatios`: unconditional finiteness of the BH ratios.
* `coarse_exponential_bound`: `BH^{int}_{r,q} ≤ BH^{int}_{1,q} 2^{3γ_q(r-1)} C(2r,2)` and
  `log BH^{int}_{r,q} = O_q(r)` (`\label{prop:coarse-bound}`).
* `one_block_estimate`: unconditional one-block estimate (`\label{lem:one-block-estimate}`).
* `exact_recursion`: unconditional recurrence (`\label{prop:exact-recursion}`).

## Source correspondence

* `DOC-20260820-WA0036_final_black_no_ref_thanks.tex`:
  `\label{lem:interaction-one}`, `\label{eq:B1-elementary}`, `\label{lem:endpoint-L1-L2}`,
  `\label{eq:L1-L2-coarse}`, `\label{prop:coarse-bound}`, `\label{eq:coarse-exponential}`,
  `\label{eq:coarse-bound-log}`, `\label{lem:one-block-estimate}`, `\label{eq:QS-final}`,
  `\label{prop:exact-recursion}`, `\label{eq:exact-recursion}`.
-/

namespace Papers.arxiv_2608_05366

public section

noncomputable section

open Finset Filter
open scoped BigOperators Topology Interval Papers.arxiv_2608_05366

/-! ### Interaction order one (`lem:interaction-one`) -/

private lemma cyclicEmbed_none_prod_zero {q : ℕ} [NeZero q]
    (u : ZMod q) (hu : u ≠ 0) :
    ∑ b : CyclicGroup q, toComplex b ^ u.val = 0 := by
  have h1 := cyclicExpect_cyclicChar_eq_ite (N := 1) (q := q) (fun _ ↦ u)
  rw [cyclicExpect_def, pow_one] at h1
  let e1 : CyclicGroup q ≃ (Fin 1 → CyclicGroup q) :=
    { toFun := fun b _ ↦ b
      invFun := fun x ↦ x 0
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ funext fun i ↦ congrArg x (Fin.fin_one_eq_zero i).symm }
  have hsum : (∑ x : Fin 1 → CyclicGroup q, cyclicChar (fun _ ↦ u) x) =
      ∑ b : CyclicGroup q, toComplex b ^ u.val := by
    rw [← Equiv.sum_comp e1]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [e1, cyclicChar_def]
  rw [hsum] at h1
  have hfn : (fun _ : Fin 1 ↦ u) ≠ 0 := fun h ↦ hu (congrFun h 0)
  simp only [hfn, ↓reduceIte] at h1
  exact (div_eq_zero_iff.mp h1).resolve_right (Nat.cast_ne_zero.mpr (NeZero.ne q))

private lemma integral_max_zero_cos :
    ∫ θ in (0 : ℝ)..2 * Real.pi, max (0 : ℝ) (Real.cos θ) = 2 := by
  let f : ℝ → ℝ := fun θ ↦ max 0 (Real.cos θ)
  have hf_cont : Continuous f := continuous_const.max Real.continuous_cos
  have hint : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b ↦ hf_cont.intervalIntegrable a b
  have hp1 : ∫ θ in (0 : ℝ)..Real.pi / 2, f θ = 1 := by
    have hcongr : Set.EqOn f Real.cos (Set.uIcc 0 (Real.pi / 2)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      exact max_eq_right (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    rw [intervalIntegral.integral_congr hcongr, integral_cos, Real.sin_pi_div_two, Real.sin_zero,
      sub_zero]
  have hp2 : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), f θ = 0 := by
    have hcongr : Set.EqOn f (fun _ ↦ (0 : ℝ)) (Set.uIcc (Real.pi / 2) (3 * Real.pi / 2)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ 3 * Real.pi / 2)] at hθ
      exact max_eq_left (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2]))
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hp3 : ∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), f θ = 1 := by
    have hcongr : Set.EqOn f Real.cos (Set.uIcc (3 * Real.pi / 2) (2 * Real.pi)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : 3 * Real.pi / 2 ≤ 2 * Real.pi)] at hθ
      have hnn : 0 ≤ Real.cos θ := by
        rw [← Real.cos_sub_two_pi θ]
        exact Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
      exact max_eq_right hnn
    rw [intervalIntegral.integral_congr hcongr, integral_cos, Real.sin_two_pi]
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    rw [hsin3]
    norm_num
  have h12 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (Real.pi / 2)) (hint (Real.pi / 2) (3 * Real.pi / 2))
  have h123 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (3 * Real.pi / 2)) (hint (3 * Real.pi / 2) (2 * Real.pi))
  linarith

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (F : ι → α → ℝ) (hcont : ∀ i ∈ s, Continuous (F i)) :
    Continuous (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hcont i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hcont j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_interval {ι : Type*} (s : Finset ι)
    (F : ι → ℝ → ℝ) (hcont : ∀ i ∈ s, Continuous (F i)) (a b : ℝ) :
    (∫ x in a..b, ∑ i ∈ s, F i x) = ∑ i ∈ s, ∫ x in a..b, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsum_cont : Continuous (fun x ↦ ∑ j ∈ s, F j x) :=
      continuous_sum_finset s F fun j hj ↦ hcont j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add
      ((hcont i (Finset.mem_insert_self i s)).intervalIntegrable a b)
      (hsum_cont.intervalIntegrable a b),
      ih (fun j hj ↦ hcont j (Finset.mem_insert_of_mem hj))]

private lemma bhInt_one_bound_for_function {N q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {f : (Fin N → CyclicGroup q) → ℂ} (hf : HasInteractionOrderLE 1 f) :
    fourierLpNorm (bhExponent 1) f ≤ (1 + 2 * Real.pi * ((q : ℝ) - 1)) * cyclicSupNorm f := by
  classical
  rw [bhExponent_one, fourierLpNorm_def, one_div_one, Real.rpow_one]
  let c : ℂ := fourierCoeff f 0
  let g : Fin N → CyclicGroup q → ℂ := fun j a ↦
    ∑ u ∈ Finset.univ.filter (fun u : ZMod q ↦ u ≠ 0),
      fourierCoeff f (fun k ↦ if k = j then u else 0) * toComplex a ^ u.val
  let S₁ := Finset.univ.filter (fun α : Fin N → ZMod q ↦ interactionOrder α ≤ 1)
  let P : Fin N → Finset (Fin N → ZMod q) := fun j ↦
    (Finset.univ.filter (fun u : ZMod q ↦ u ≠ 0)).image (fun u k ↦ if k = j then u else 0)
  have hS₁_erase : S₁.erase 0 = Finset.univ.biUnion P := by
    ext α
    simp only [Finset.mem_erase, S₁, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, P, Finset.mem_image]
    constructor
    · rintro ⟨hα0, hord⟩
      have hpos : 0 < (charSupp α).card := by
        rw [Finset.card_pos]
        by_contra hempty
        apply hα0; ext k
        have hnot : k ∉ charSupp α := fun hk ↦ hempty ⟨k, hk⟩
        simpa [mem_charSupp] using hnot
      have h1 : (charSupp α).card = 1 := by rw [interactionOrder_def] at hord; omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
      refine ⟨j, α j, (by rw [← mem_charSupp, hj]; simp), ?_⟩
      ext k
      by_cases hkj : k = j
      · subst hkj; simp
      · have hnot : k ∉ charSupp α := by rw [hj, Finset.mem_singleton]; exact hkj
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkj)]
        symm
        simpa [mem_charSupp] using hnot
    · rintro ⟨j, u, hu, rfl⟩
      have hsupp : charSupp (fun k ↦ if k = j then u else 0) = {j} := by
        ext k; simp only [mem_charSupp, Finset.mem_singleton]; split_ifs with h <;> simp [h, hu]
      refine ⟨fun h0 ↦ hu (by simpa using congrFun h0 j), ?_⟩
      rw [interactionOrder_def, hsupp, Finset.card_singleton]
  have hdisj : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint P := by
    intro j₁ _ j₂ _ hne
    change Disjoint (P j₁) (P j₂)
    rw [Finset.disjoint_left]
    intro α h₁ h₂
    rcases Finset.mem_image.mp h₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨u₂, _hu₂, heq⟩
    have h0 := congrFun heq j₁
    simp only [ite_true] at h0
    split_ifs at h0 with h
    · exact absurd h hne
    · exact (Finset.mem_filter.mp hu₁).2 h0.symm
  have hf_decomp : ∀ x : Fin N → CyclicGroup q, f x = c + ∑ j : Fin N, g j (x j) := by
    intro x
    rw [fourier_inversion f x]
    have hsum_sub : (∑ α : Fin N → ZMod q, fourierCoeff f α * cyclicChar α x) =
        ∑ α ∈ S₁, fourierCoeff f α * cyclicChar α x := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun α _ hnot ↦ ?_
      have hgt : 1 < interactionOrder α := Nat.lt_of_not_le fun h ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [(HasInteractionOrderLE_def 1 f).mp hf α hgt, zero_mul]
    have h0_mem : (0 : Fin N → ZMod q) ∈ S₁ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [interactionOrder_zero]
    rw [hsum_sub, ← Finset.add_sum_erase _ _ h0_mem]
    have hc_eq : fourierCoeff f 0 * cyclicChar 0 x = c := by simp [c]
    rw [hc_eq, hS₁_erase, Finset.sum_biUnion hdisj]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g, P]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      congr 1
      rw [cyclicChar_def, Finset.prod_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro u₁ _ u₂ _ heq
      simpa using congrFun heq j
  have hc_le : ‖c‖ ≤ cyclicSupNorm f := by
    dsimp only [c]
    rw [fourierCoeff_def, cyclicExpect_def, norm_div, norm_pow, Complex.norm_natCast]
    have hq_pos : (0 : ℝ) < (q : ℝ) ^ N := pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) N
    rw [div_le_iff₀ hq_pos]
    calc ‖∑ x : Fin N → CyclicGroup q, f x * star (cyclicChar 0 x)‖
        ≤ ∑ x : Fin N → CyclicGroup q, ‖f x * star (cyclicChar 0 x)‖ := norm_sum_le _ _
      _ = ∑ x : Fin N → CyclicGroup q, ‖f x‖ := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp
      _ ≤ ∑ _x : Fin N → CyclicGroup q, cyclicSupNorm f :=
          Finset.sum_le_sum fun x _ ↦ norm_apply_le_cyclicSupNorm f x
      _ = cyclicSupNorm f * (q : ℝ) ^ N := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            card_cyclicGroup, nsmul_eq_mul, mul_comm, Nat.cast_pow]
  have hg_mean_zero : ∀ j : Fin N, ∑ a : CyclicGroup q, g j a = 0 := by
    intro j
    dsimp only [g]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [← Finset.mul_sum, cyclicEmbed_none_prod_zero u (Finset.mem_filter.mp hu).2, mul_zero]
  let gSup (j : Fin N) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ‖g j a‖)
  have hg_norm_le : ∀ j a, ‖g j a‖ ≤ gSup j := fun j a ↦
    Finset.le_sup' (fun b ↦ ‖g j b‖) (Finset.mem_univ a)
  let Ψ : Fin N → ℝ → ℝ := fun j θ ↦
    Finset.univ.sup' Finset.univ_nonempty
      (fun a : CyclicGroup q ↦ (Complex.exp (-(θ : ℂ) * Complex.I) * g j a).re)
  have hΨ_nn : ∀ j θ, 0 ≤ Ψ j θ := by
    intro j θ
    have hsum0 : ∑ a : CyclicGroup q, (Complex.exp (-(θ : ℂ) * Complex.I) * g j a).re = 0 := by
      have h1 : (∑ a : CyclicGroup q, Complex.exp (-(θ : ℂ) * Complex.I) * g j a) = 0 := by
        rw [← Finset.mul_sum, hg_mean_zero j, mul_zero]
      have hre := congrArg Complex.re h1
      rwa [Complex.re_sum, Complex.zero_re] at hre
    by_contra hlt
    push Not at hlt
    have hall_neg : ∀ a ∈ (Finset.univ : Finset (CyclicGroup q)),
        (Complex.exp (-(θ : ℂ) * Complex.I) * g j a).re < 0 := fun a _ ↦
      lt_of_le_of_lt
        (Finset.le_sup' (fun b ↦ (Complex.exp (-(θ : ℂ) * Complex.I) * g j b).re)
          (Finset.mem_univ a)) hlt
    have hsum_neg : ∑ a : CyclicGroup q, (Complex.exp (-(θ : ℂ) * Complex.I) * g j a).re < 0 := by
      have hlt' := Finset.sum_lt_sum (s := Finset.univ)
        (f := fun a : CyclicGroup q ↦ (Complex.exp (-(θ : ℂ) * Complex.I) * g j a).re)
        (g := fun _ : CyclicGroup q ↦ (0 : ℝ))
        (fun a ha ↦ (hall_neg a ha).le) ⟨1, Finset.mem_univ _, hall_neg 1 (Finset.mem_univ _)⟩
      simpa using hlt'
    linarith
  have hΨ_bound : ∀ j : Fin N, ∃ φj : ℝ, ∀ θ : ℝ,
      gSup j * max 0 (Real.cos (θ - φj)) ≤ Ψ j θ := by
    intro j
    obtain ⟨aj, _, haj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a : CyclicGroup q ↦ ‖g j a‖)
    have hgj_eq : ‖g j aj‖ = gSup j := haj.symm
    refine ⟨(g j aj).arg, fun θ ↦ ?_⟩
    have hle_Ψ : (Complex.exp (-(θ : ℂ) * Complex.I) * g j aj).re ≤ Ψ j θ :=
      Finset.le_sup' (fun a : CyclicGroup q ↦ (Complex.exp (-(θ : ℂ) * Complex.I) * g j a).re)
        (Finset.mem_univ aj)
    have hre_eq : (Complex.exp (-(θ : ℂ) * Complex.I) * g j aj).re =
        gSup j * Real.cos (θ - (g j aj).arg) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (g j aj), hgj_eq]
      have hmul : Complex.exp (-(θ : ℂ) * Complex.I) *
          ((gSup j : ℂ) * Complex.exp (((g j aj).arg : ℂ) * Complex.I)) =
          (gSup j : ℂ) * Complex.exp (((((g j aj).arg - θ : ℝ) : ℂ)) * Complex.I) := by
        rw [← mul_left_comm, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hmul, Complex.exp_mul_I]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, Complex.I_im,
        Complex.sin_ofReal_im]
      rw [show (g j aj).arg - θ = -(θ - (g j aj).arg) by ring, Real.cos_neg]
      ring
    by_cases hcos : 0 ≤ Real.cos (θ - (g j aj).arg)
    · rw [max_eq_right hcos, ← hre_eq]
      exact hle_Ψ
    · rw [max_eq_left (le_of_not_ge hcos), mul_zero]
      exact hΨ_nn j θ
  have hΨ_cont : ∀ j : Fin N, Continuous (Ψ j) := by
    intro j
    have hcont_fn : ∀ (s : Finset (CyclicGroup q)) (hs : s.Nonempty),
        Continuous (fun θ : ℝ ↦ s.sup' hs
          (fun a : CyclicGroup q ↦ (Complex.exp (-(θ : ℂ) * Complex.I) * g j a).re)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
      | @insert a s ha ih =>
        intro _
        rcases Finset.eq_empty_or_nonempty s with rfl | hs_ne
        · simp only [Finset.insert_empty, Finset.sup'_singleton]
          exact Complex.continuous_re.comp
            ((Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.neg).mul continuous_const)).mul continuous_const)
        · have h_eq : (fun θ : ℝ ↦ (insert a s).sup' (Finset.insert_nonempty a s)
              (fun b ↦ (Complex.exp (-(θ : ℂ) * Complex.I) * g j b).re)) =
              fun θ : ℝ ↦ max ((Complex.exp (-(θ : ℂ) * Complex.I) * g j a).re)
                (s.sup' hs_ne (fun b ↦ (Complex.exp (-(θ : ℂ) * Complex.I) * g j b).re)) := by
            ext θ; exact Finset.sup'_insert hs_ne _
          rw [h_eq]
          refine Continuous.max ?_ (ih hs_ne)
          exact Complex.continuous_re.comp
            ((Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.neg).mul continuous_const)).mul continuous_const)
    exact hcont_fn Finset.univ Finset.univ_nonempty
  have havg_j : ∀ j : Fin N,
      2 * gSup j ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, Ψ j θ := by
    intro j
    obtain ⟨φj, hφj⟩ := hΨ_bound j
    have hcont_cos : Continuous (fun θ : ℝ ↦ gSup j * max 0 (Real.cos (θ - φj))) :=
      continuous_const.mul
        (continuous_const.max (Real.continuous_cos.comp (continuous_id.sub continuous_const)))
    have hle_int := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (hcont_cos.intervalIntegrable 0 (2 * Real.pi))
      ((hΨ_cont j).intervalIntegrable 0 (2 * Real.pi))
      (fun θ _ ↦ hφj θ)
    have hcomp_int : ∫ θ in (0 : ℝ)..2 * Real.pi, gSup j * max 0 (Real.cos (θ - φj)) =
        2 * gSup j := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun u ↦ max (0 : ℝ) (Real.cos u)) φj]
      have hper : Function.Periodic (fun u : ℝ ↦ max (0 : ℝ) (Real.cos u)) (2 * Real.pi) :=
        fun u ↦ by simp [Real.cos_periodic u]
      have hint_per := hper.intervalIntegral_add_eq (-φj) 0
      simp only [zero_add] at hint_per
      have hsub_eq : 2 * Real.pi - φj = -φj + 2 * Real.pi := by ring
      rw [zero_sub, hsub_eq, hint_per, integral_max_zero_cos, mul_comm]
    linarith
  have hsum_int :
      2 * ∑ j : Fin N, gSup j ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, ∑ j : Fin N, Ψ j θ := by
    rw [Finset.mul_sum,
      integral_finset_sum_interval Finset.univ Ψ (fun j _ ↦ hΨ_cont j) 0 (2 * Real.pi)]
    exact Finset.sum_le_sum fun j _ ↦ havg_j j
  have hθ₀_ex : ∃ θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (1 / Real.pi) * ∑ j : Fin N, gSup j ≤ ∑ j : Fin N, Ψ j θ₀ := by
    by_contra hnot
    push Not at hnot
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hsum_cont : Continuous (fun θ ↦ ∑ j : Fin N, Ψ j θ) :=
      continuous_sum_finset Finset.univ Ψ fun j _ ↦ hΨ_cont j
    have hlt_int : ∫ θ in (0 : ℝ)..2 * Real.pi, ∑ j : Fin N, Ψ j θ <
        ∫ _θ in (0 : ℝ)..2 * Real.pi, (1 / Real.pi) * ∑ j : Fin N, gSup j := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        h2pi_pos hsum_cont.continuousOn continuousOn_const
        (fun θ hθ ↦ (hnot θ ⟨hθ.1.le, hθ.2⟩).le) ⟨0, ⟨le_rfl, h2pi_pos.le⟩,
          hnot 0 ⟨le_rfl, h2pi_pos.le⟩⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlt_int
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hval : 2 * Real.pi * ((1 / Real.pi) * ∑ j : Fin N, gSup j) = 2 * ∑ j : Fin N, gSup j := by
      field_simp [hpi_ne]
    linarith
  obtain ⟨θ₀, _, hθ₀⟩ := hθ₀_ex
  let x₀ : Fin N → CyclicGroup q := fun j ↦
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a : CyclicGroup q ↦ (Complex.exp (-(θ₀ : ℂ) * Complex.I) * g j a).re)).choose
  have hx₀_spec : ∀ j : Fin N,
      (Complex.exp (-(θ₀ : ℂ) * Complex.I) * g j (x₀ j)).re = Ψ j θ₀ := fun j ↦
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a : CyclicGroup q ↦ (Complex.exp (-(θ₀ : ℂ) * Complex.I) * g j a).re)).choose_spec.2.symm
  have hsum_g_bound : ∑ j : Fin N, gSup j ≤ 2 * Real.pi * cyclicSupNorm f := by
    have hnorm_sum_x₀ :
        (1 / Real.pi) * ∑ j : Fin N, gSup j ≤ ‖∑ j : Fin N, g j (x₀ j)‖ := by
      have hre_sum : (∑ j : Fin N, Ψ j θ₀) =
          (Complex.exp (-(θ₀ : ℂ) * Complex.I) * ∑ j : Fin N, g j (x₀ j)).re := by
        rw [Finset.mul_sum, Complex.re_sum]
        exact Finset.sum_congr rfl fun j _ ↦ (hx₀_spec j).symm
      refine hθ₀.trans ?_
      rw [hre_sum]
      calc (Complex.exp (-(θ₀ : ℂ) * Complex.I) * ∑ j : Fin N, g j (x₀ j)).re
          ≤ ‖Complex.exp (-(θ₀ : ℂ) * Complex.I) * ∑ j : Fin N, g j (x₀ j)‖ :=
            Complex.re_le_norm _
        _ = ‖∑ j : Fin N, g j (x₀ j)‖ := by
            rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hdiff_eq : ∑ j : Fin N, g j (x₀ j) = f x₀ - c := by
      have := hf_decomp x₀
      linear_combination -this
    have hnorm_fc : ‖∑ j : Fin N, g j (x₀ j)‖ ≤ 2 * cyclicSupNorm f := by
      rw [hdiff_eq]
      calc ‖f x₀ - c‖ ≤ ‖f x₀‖ + ‖c‖ := norm_sub_le _ _
        _ ≤ cyclicSupNorm f + cyclicSupNorm f :=
            add_le_add (norm_apply_le_cyclicSupNorm f x₀) hc_le
        _ = 2 * cyclicSupNorm f := by ring
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hle := hnorm_sum_x₀.trans hnorm_fc
    calc ∑ j : Fin N, gSup j = Real.pi * ((1 / Real.pi) * ∑ j : Fin N, gSup j) := by
          field_simp [hpi_pos.ne']
      _ ≤ Real.pi * (2 * cyclicSupNorm f) := mul_le_mul_of_nonneg_left hle hpi_pos.le
      _ = 2 * Real.pi * cyclicSupNorm f := by ring
  have hcoeff_ju : ∀ (j : Fin N) (u : ZMod q), u ≠ 0 →
      ‖fourierCoeff f (fun k ↦ if k = j then u else 0)‖ ≤ gSup j := by
    intro j u hu
    let gj : (Fin 1 → CyclicGroup q) → ℂ := fun y ↦ g j (y 0)
    have hgj_coeff : fourierCoeff gj (fun _ ↦ u) =
        fourierCoeff f (fun k ↦ if k = j then u else 0) := by
      rw [fourierCoeff_def, cyclicExpect_def, pow_one]
      let e1 : CyclicGroup q ≃ (Fin 1 → CyclicGroup q) :=
        { toFun := fun a _ ↦ a
          invFun := fun y ↦ y 0
          left_inv := fun _ ↦ rfl
          right_inv := fun y ↦ funext fun i ↦ congrArg y (Fin.fin_one_eq_zero i).symm }
      rw [← Equiv.sum_comp e1]
      have hterm : ∑ a : CyclicGroup q,
          gj (e1 a) * star (cyclicChar (fun _ ↦ u) (e1 a)) =
          ∑ v ∈ Finset.univ.filter (fun v : ZMod q ↦ v ≠ 0),
            fourierCoeff f (fun k ↦ if k = j then v else 0) *
              ∑ a : CyclicGroup q, toComplex a ^ v.val * star (toComplex a ^ u.val) := by
        have hg_exp : ∀ a : CyclicGroup q,
            gj (e1 a) * star (cyclicChar (fun _ ↦ u) (e1 a)) =
              ∑ v ∈ Finset.univ.filter (fun v : ZMod q ↦ v ≠ 0),
                fourierCoeff f (fun k ↦ if k = j then v else 0) *
                  (toComplex a ^ v.val * star (toComplex a ^ u.val)) := by
          intro a
          dsimp only [gj, e1, g]
          rw [cyclicChar_def, Fintype.prod_unique]
          simp only [Fin.default_eq_zero, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have he1 : e1 a 0 = a := rfl
          rw [he1]
          ring
        simp_rw [hg_exp]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.mul_sum]
      have horth : ∀ v : ZMod q,
          ∑ a : CyclicGroup q, toComplex a ^ v.val * star (toComplex a ^ u.val) =
            if v = u then (q : ℂ) else 0 := by
        intro v
        have h1 := cyclicChar_orthogonality (N := 1) (q := q) (fun _ ↦ v) (fun _ ↦ u)
        rw [cyclicExpect_def, pow_one] at h1
        have hsum1 : ∑ y : Fin 1 → CyclicGroup q,
            cyclicChar (fun _ ↦ v) y * star (cyclicChar (fun _ ↦ u) y) =
            ∑ a : CyclicGroup q, toComplex a ^ v.val * star (toComplex a ^ u.val) := by
          rw [← Equiv.sum_comp e1]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [e1, cyclicChar_def]
        rw [hsum1] at h1
        have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
        by_cases hvu : v = u
        · subst hvu
          have hfn : (fun _ : Fin 1 ↦ v) = (fun _ ↦ v) := rfl
          simp only [↓reduceIte] at h1 ⊢
          exact (div_eq_one_iff_eq hq_ne).mp h1
        · have hfn : (fun _ : Fin 1 ↦ v) ≠ (fun _ ↦ u) := fun h ↦ hvu (congrFun h 0)
          simp only [hfn, ↓reduceIte] at h1
          simp only [hvu, ↓reduceIte]
          exact (div_eq_zero_iff.mp h1).resolve_right hq_ne
      rw [hterm]
      simp_rw [horth]
      rw [Finset.sum_eq_single u]
      · simp [Nat.cast_ne_zero.mpr (NeZero.ne q)]
      · intro v _ hvu; simp [hvu]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩) hnot
    rw [← hgj_coeff, fourierCoeff_def, cyclicExpect_def, pow_one, norm_div, Complex.norm_natCast]
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    rw [div_le_iff₀ hq_pos]
    calc ‖∑ y : Fin 1 → CyclicGroup q, gj y * star (cyclicChar (fun _ ↦ u) y)‖
        ≤ ∑ y : Fin 1 → CyclicGroup q, ‖gj y * star (cyclicChar (fun _ ↦ u) y)‖ :=
          norm_sum_le _ _
      _ = ∑ y : Fin 1 → CyclicGroup q, ‖gj y‖ := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [norm_mul, star_cyclicChar, norm_cyclicChar, mul_one]
      _ ≤ ∑ _y : Fin 1 → CyclicGroup q, gSup j :=
          Finset.sum_le_sum fun y _ ↦ hg_norm_le j (y 0)
      _ = gSup j * (q : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_one,
            card_cyclicGroup, nsmul_eq_mul, mul_comm]
  have hsum_all : (∑ α : Fin N → ZMod q, ‖fourierCoeff f α‖ ^ (1 : ℝ)) =
      ∑ α ∈ S₁, ‖fourierCoeff f α‖ := by
    simp_rw [Real.rpow_one]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun α _ hnot ↦ ?_
    have hgt : 1 < interactionOrder α := Nat.lt_of_not_le fun h ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [(HasInteractionOrderLE_def 1 f).mp hf α hgt, norm_zero]
  have h0_mem : (0 : Fin N → ZMod q) ∈ S₁ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp [interactionOrder_zero]
  rw [hsum_all, ← Finset.add_sum_erase _ _ h0_mem, hS₁_erase, Finset.sum_biUnion hdisj]
  have hsum_j_le : ∀ j : Fin N,
      ∑ α ∈ P j, ‖fourierCoeff f α‖ ≤ ((q : ℝ) - 1) * gSup j := by
    intro j
    dsimp only [P]
    rw [Finset.sum_image (fun u₁ _ u₂ _ heq ↦ by simpa using congrFun heq j)]
    have hcard_u : (Finset.univ.filter (fun u : ZMod q ↦ u ≠ 0)).card = q - 1 := by
      have h1 : Finset.univ.filter (fun u : ZMod q ↦ u ≠ 0) =
          (Finset.univ : Finset (ZMod q)).erase 0 := by
        ext u; simp [Finset.mem_erase, and_comm]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    calc ∑ u ∈ Finset.univ.filter (fun u : ZMod q ↦ u ≠ 0),
            ‖fourierCoeff f (fun k ↦ if k = j then u else 0)‖
        ≤ ∑ _u ∈ Finset.univ.filter (fun u : ZMod q ↦ u ≠ 0), gSup j :=
          Finset.sum_le_sum fun u hu ↦ hcoeff_ju j u (Finset.mem_filter.mp hu).2
      _ = ((q - 1 : ℕ) : ℝ) * gSup j := by
          rw [Finset.sum_const, hcard_u, nsmul_eq_mul]
      _ = ((q : ℝ) - 1) * gSup j := by
          rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  calc ‖fourierCoeff f 0‖ + ∑ j : Fin N, ∑ α ∈ P j, ‖fourierCoeff f α‖
      ≤ cyclicSupNorm f + ∑ j : Fin N, ((q : ℝ) - 1) * gSup j :=
        add_le_add hc_le (Finset.sum_le_sum fun j _ ↦ hsum_j_le j)
    _ = cyclicSupNorm f + ((q : ℝ) - 1) * ∑ j : Fin N, gSup j := by
        rw [← Finset.mul_sum]
    _ ≤ cyclicSupNorm f + ((q : ℝ) - 1) * (2 * Real.pi * cyclicSupNorm f) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hsum_g_bound
          (by have : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq; linarith)) _
    _ = (1 + 2 * Real.pi * ((q : ℝ) - 1)) * cyclicSupNorm f := by ring

lemma bddAbove_bhIntRatios_one {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    BddAbove (bhIntRatios 1 q) := by
  refine ⟨1 + 2 * Real.pi * ((q : ℝ) - 1), ?_⟩
  intro C hC
  rcases (mem_bhIntRatios_iff).mp hC with ⟨N, f, _hN, hf0, hf, rfl⟩
  have hsup_pos : 0 < cyclicSupNorm f :=
    lt_of_le_of_ne (cyclicSupNorm_nonneg f) (Ne.symm (mt (cyclicSupNorm_eq_zero_iff f).mp hf0))
  exact (div_le_iff₀ hsup_pos).mpr (bhInt_one_bound_for_function hq hf)

/-- **Interaction order one** (`\label{lem:interaction-one}`, `\label{eq:B1-elementary}`):
for every `q ≥ 2`, `BH^{int}_{1,q} ≤ 1 + 2π(q - 1)`. -/
theorem interaction_one_bound {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    bhInt 1 q ≤ 1 + 2 * Real.pi * ((q : ℝ) - 1) := by
  rw [bhInt_def]
  refine csSup_le ⟨1, one_mem_bhIntRatios le_rfl⟩ ?_
  intro C hC
  rcases (mem_bhIntRatios_iff).mp hC with ⟨N, f, _hN, hf0, hf, rfl⟩
  have hsup_pos : 0 < cyclicSupNorm f :=
    lt_of_le_of_ne (cyclicSupNorm_nonneg f) (Ne.symm (mt (cyclicSupNorm_eq_zero_iff f).mp hf0))
  exact (div_le_iff₀ hsup_pos).mpr (bhInt_one_bound_for_function hq hf)

/-! ### Endpoint L1-L2 estimate (`lem:endpoint-L1-L2`) and coarse bound (`prop:coarse-bound`) -/

/-- **Endpoint `L_1`--`L_2` estimate** (`\label{lem:endpoint-L1-L2}`, `\label{eq:L1-L2-coarse}`):
for `q ≥ 2` and `g ∈ V_{≤ k}(C_q^N)`, `‖g‖_2 ≤ 2^{3 γ_q k} ‖g‖_1`. -/
theorem endpoint_l1_l2 {N q k : ℕ} [NeZero q] (hq : 2 ≤ q)
    {g : (Fin N → CyclicGroup q) → ℂ} (hg : HasInteractionOrderLE k g) :
    cyclicLpNorm 2 g ≤ (2 : ℝ) ^ (3 * pottsExp q * (k : ℝ)) * cyclicLpNorm 1 g := by
  have hlow := low_interaction_lp_l2 hq (p := (3 : ℝ) / 2) (by norm_num) (by norm_num) hg
  have hsub : (3 : ℝ) / 2 - 1 = (2 : ℝ)⁻¹ := by norm_num
  have hpow_simp : ((3 : ℝ) / 2 - 1) ^ (-pottsExp q * (k : ℝ)) =
      (2 : ℝ) ^ (pottsExp q * (k : ℝ)) := by
    rw [hsub, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1; ring
  rw [hpow_simp] at hlow
  have hq_pos : (0 : ℝ) < (q : ℝ) ^ N := pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) N
  have hl1_nn : 0 ≤ cyclicLpNorm 1 g := by
    rw [cyclicLpNorm_def, cyclicExpectReal_def]
    exact Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) hq_pos.le) _
  have hl2_nn : 0 ≤ cyclicLpNorm 2 g := by
    rw [cyclicLpNorm_def, cyclicExpectReal_def]
    exact Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) hq_pos.le) _
  rcases eq_or_lt_of_le hl2_nn with hl2_0 | hl2_pos
  · rw [← hl2_0]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) hl1_nn
  · have hsum_lhs : (∑ x : Fin N → CyclicGroup q, ‖g x‖ ^ ((1 : ℝ) / 2) * ‖g x‖) =
        ∑ x : Fin N → CyclicGroup q, ‖g x‖ ^ ((3 : ℝ) / 2) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx0 : ‖g x‖ = 0
      · simp [hx0]
      · have hx_pos : 0 < ‖g x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
        calc ‖g x‖ ^ ((1 : ℝ) / 2) * ‖g x‖
            = ‖g x‖ ^ ((1 : ℝ) / 2) * ‖g x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ‖g x‖ ^ ((1 : ℝ) / 2 + 1) := (Real.rpow_add hx_pos _ _).symm
          _ = ‖g x‖ ^ ((3 : ℝ) / 2) := by norm_num
    have hlog_holder :
        cyclicLpNorm ((3 : ℝ) / 2) g ≤
          cyclicLpNorm 1 g ^ ((1 : ℝ) / 3) * cyclicLpNorm 2 g ^ ((2 : ℝ) / 3) := by
      have hsum_interp :
          ∑ x : Fin N → CyclicGroup q, ‖g x‖ ^ ((3 : ℝ) / 2) ≤
            (∑ x : Fin N → CyclicGroup q, ‖g x‖) ^ ((1 : ℝ) / 2) *
              (∑ x : Fin N → CyclicGroup q, ‖g x‖ ^ 2) ^ ((1 : ℝ) / 2) := by
        have hcs := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
          (f := fun x : Fin N → CyclicGroup q ↦ ‖g x‖ ^ ((1 : ℝ) / 2))
          (g := fun x : Fin N → CyclicGroup q ↦ ‖g x‖)
          Real.HolderConjugate.two_two (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (fun _ _ ↦ norm_nonneg _)
        rw [hsum_lhs] at hcs
        refine hcs.trans_eq ?_
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
        · congr 1
          refine Finset.sum_congr rfl fun x _ ↦ by rw [Real.rpow_two]
      have hdiv :
          cyclicExpectReal (fun x ↦ ‖g x‖ ^ ((3 : ℝ) / 2)) ≤
            cyclicExpectReal (fun x ↦ ‖g x‖ ^ (1 : ℝ)) ^ ((1 : ℝ) / 2) *
              cyclicExpectReal (fun x ↦ ‖g x‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
        rw [cyclicExpectReal_def, cyclicExpectReal_def, cyclicExpectReal_def,
          Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hq_pos.le,
          Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hq_pos.le,
          div_mul_div_comm, ← Real.rpow_add hq_pos]
        norm_num
        refine div_le_div_of_nonneg_right ?_ hq_pos.le
        simpa [Real.rpow_one, Real.rpow_two] using hsum_interp
      have h32_nn : 0 ≤ cyclicExpectReal (fun x ↦ ‖g x‖ ^ ((3 : ℝ) / 2)) := by
        rw [cyclicExpectReal_def]
        exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hq_pos.le
      have hrpow := Real.rpow_le_rpow h32_nn hdiv (by positivity : (0 : ℝ) ≤ 2 / 3)
      have h32_inv : (1 : ℝ) / ((3 : ℝ) / 2) = 2 / 3 := by norm_num
      rw [cyclicLpNorm_def, h32_inv]
      refine hrpow.trans_eq ?_
      have hnn1 : 0 ≤ cyclicExpectReal (fun x ↦ ‖g x‖ ^ (1 : ℝ)) := by
        rw [cyclicExpectReal_def]
        exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hq_pos.le
      have hnn2 : 0 ≤ cyclicExpectReal (fun x ↦ ‖g x‖ ^ (2 : ℝ)) := by
        rw [cyclicExpectReal_def]
        exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hq_pos.le
      rw [Real.mul_rpow (Real.rpow_nonneg hnn1 _) (Real.rpow_nonneg hnn2 _),
        ← Real.rpow_mul hnn1, ← Real.rpow_mul hnn2, cyclicLpNorm_def, cyclicLpNorm_def,
        ← Real.rpow_mul hnn1, ← Real.rpow_mul hnn2]
      congr 1; congr 1; norm_num
    have hcomb : cyclicLpNorm 2 g ≤
        (2 : ℝ) ^ (pottsExp q * (k : ℝ)) *
          (cyclicLpNorm 1 g ^ ((1 : ℝ) / 3) * cyclicLpNorm 2 g ^ ((2 : ℝ) / 3)) :=
      hlow.trans (mul_le_mul_of_nonneg_left hlog_holder (Real.rpow_nonneg (by norm_num) _))
    have hl2_13 : cyclicLpNorm 2 g ^ ((1 : ℝ) / 3) =
        cyclicLpNorm 2 g * (cyclicLpNorm 2 g ^ ((2 : ℝ) / 3))⁻¹ := by
      have h23_pos : 0 < cyclicLpNorm 2 g ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hl2_pos _
      rw [eq_mul_inv_iff_mul_eq₀ h23_pos.ne', ← Real.rpow_add hl2_pos]
      norm_num
    have h13_le : cyclicLpNorm 2 g ^ ((1 : ℝ) / 3) ≤
        (2 : ℝ) ^ (pottsExp q * (k : ℝ)) * cyclicLpNorm 1 g ^ ((1 : ℝ) / 3) := by
      rw [hl2_13]
      have h23_pos : 0 < cyclicLpNorm 2 g ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hl2_pos _
      rw [mul_inv_le_iff₀ h23_pos]
      linarith [hcomb]
    have hcube := Real.rpow_le_rpow (Real.rpow_nonneg hl2_nn _) h13_le (by norm_num : (0 : ℝ) ≤ 3)
    have hcube' : cyclicLpNorm 2 g ≤
        ((2 : ℝ) ^ (pottsExp q * (k : ℝ)) * cyclicLpNorm 1 g ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) := by
      refine hcube.trans_eq' ?_
      rw [← Real.rpow_mul hl2_nn]
      norm_num
    refine hcube'.trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hl1_nn _),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hl1_nn]
    congr 1
    · congr 1; ring
    · norm_num

private def singletonBlockCharComb {N q r : ℕ} [NeZero q]
    (S : Finset (Fin r)) (f : (Fin N → CyclicGroup q) → ℂ)
    (iS : {i : OrderedIndex S N q // IsNondecreasingIndex i})
    (y : Fin N → CyclicGroup q) : ℂ :=
  ∑ jSc : {j : OrderedIndex {k : Fin r // k ∉ S} N q // IsNondecreasingIndex j},
    twoBlockCoeff S f iS.1 jSc.1 * ∏ k : {k : Fin r // k ∉ S}, cyclicEmbed y (jSc.1 k)

private def singletonBlockHalfEval {N q r : ℕ}
    (S : Finset (Fin r)) (g : {i : OrderedIndex S N q // IsNondecreasingIndex i} → ℂ)
    (x : Fin N → CyclicGroup q) : ℂ :=
  ∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
    g iS * ∏ k : S, cyclicEmbed x (iS.1 k)

private lemma singleton_block_pointwise {N q r : ℕ} [NeZero q] (hq : 2 ≤ q) (hN : 1 ≤ N)
    (hr1 : 1 ≤ r) (S : Finset (Fin r)) (hS : S.card = 1)
    {f : (Fin N → CyclicGroup q) → ℂ} (hf : HasInteractionOrderLE r f)
    (y : Fin N → CyclicGroup q) :
    ∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
        ‖singletonBlockCharComb S f iS y‖ ≤
      bhInt 1 q * polarizationConst r 1 * cyclicSupNorm f := by
  have hbdd1 := bddAbove_bhIntRatios_one (q := q) hq
  let c : {i : OrderedIndex S N q // IsNondecreasingIndex i} → ℂ := fun iS ↦
    singletonBlockCharComb S f iS y
  have hhy_eq : ∀ x : Fin N → CyclicGroup q,
      singletonBlockHalfEval S c x = symmMultilinearForm r f
        (fun k : Fin r ↦ if k ∈ S then cyclicEmbed x else cyclicEmbed y) := by
    intro x
    rw [mixed_evaluation_identity S f x y]
    refine Finset.sum_congr rfl fun iS _ ↦ ?_
    dsimp only [singletonBlockHalfEval, c, singletonBlockCharComb]
    rw [Finset.sum_mul, blockChar_def]
    refine Finset.sum_congr rfl fun jSc _ ↦ ?_
    rw [compBlockChar_def]
    ring
  have hhy_symm : ∀ x : Fin N → CyclicGroup q,
      singletonBlockHalfEval S c x = symmMultilinearForm r f
        (fun k : Fin r ↦ if k.val < 1 then cyclicEmbed x else cyclicEmbed y) := by
    intro x
    rw [hhy_eq x]
    obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hS
    let τ : Equiv.Perm (Fin r) := Equiv.swap k₀ ⟨0, by omega⟩
    rw [← symmMultilinearForm_symm r f _ τ]
    congr 1
    ext k
    by_cases hk : k = ⟨0, by omega⟩
    · subst hk
      have hτ0 : τ ⟨0, by omega⟩ = k₀ := Equiv.swap_apply_right k₀ ⟨0, by omega⟩
      have hk₀_mem : k₀ ∈ S := by rw [hk₀]; exact Finset.mem_singleton_self k₀
      simp [hτ0, hk₀_mem]
    · have hne0 : ¬ k.val < 1 := fun hlt ↦ hk (Fin.ext (by dsimp; omega))
      have hτ_ne : τ k ≠ k₀ := by
        intro heq
        have : k = τ.symm k₀ := by rw [← heq, Equiv.symm_apply_apply]
        rw [Equiv.symm_swap, Equiv.swap_apply_left] at this
        exact hk this
      have hτ_not : τ k ∉ S := by rw [hk₀, Finset.mem_singleton]; exact hτ_ne
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hτ_not),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne0)]
  have hhy_props := parseval_and_order_for_linear_comb_on_block
    (A := S) (N := N) (q := q) c (fun iS hne ↦ by
      by_contra hnot
      apply hne
      dsimp only [c, singletonBlockCharComb]
      refine Finset.sum_eq_zero fun jSc _ ↦ ?_
      have h0 : twoBlockCoeff S f iS.1 jSc.1 = 0 := by
        by_contra hne2
        exact hnot (isBlockAffine_of_twoBlockCoeff_ne_zero hne2).1
      rw [h0, zero_mul])
  change HasInteractionOrderLE (Fintype.card S) (singletonBlockHalfEval S c) ∧
      cyclicExpectReal (fun x ↦ ‖singletonBlockHalfEval S c x‖ ^ 2) =
        ∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i}, ‖c iS‖ ^ 2 ∧
      (∀ (p : ℝ), 0 < p →
        (∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i}, ‖c iS‖ ^ p) ^ (1 / p) ≤
          fourierLpNorm p (singletonBlockHalfEval S c)) at hhy_props
  have hcard_S : Fintype.card S = 1 := by rw [Fintype.card_coe, hS]
  have hhy_ord : HasInteractionOrderLE 1 (singletonBlockHalfEval S c) := hcard_S ▸ hhy_props.1
  have hlp_le : ∑ iS, ‖c iS‖ ≤ fourierLpNorm (bhExponent 1) (singletonBlockHalfEval S c) := by
    have h := hhy_props.2.2 (bhExponent 1) (bhExponent_pos le_rfl)
    refine le_trans ?_ h
    rw [bhExponent_one, one_div_one, Real.rpow_one]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ ↦ (Real.rpow_one _).symm)
  have hbh := fourierLpNorm_le_bhInt_mul le_rfl hN hbdd1 hhy_ord
  have hpol : cyclicSupNorm (singletonBlockHalfEval S c) ≤
      polarizationConst r 1 * cyclicSupNorm f := by
    rw [cyclicSupNorm_def]
    refine Finset.sup'_le _ _ fun x _ ↦ ?_
    rw [hhy_symm x]
    exact qary_mixed_polarization hr1 hf x y
  have hBH_nn : 0 ≤ bhInt 1 q := by
    rw [bhInt_def]; exact le_trans zero_le_one (le_csSup hbdd1 (one_mem_bhIntRatios le_rfl))
  calc ∑ iS, ‖c iS‖
      ≤ fourierLpNorm (bhExponent 1) (singletonBlockHalfEval S c) := hlp_le
    _ ≤ bhInt 1 q * cyclicSupNorm (singletonBlockHalfEval S c) := hbh
    _ ≤ bhInt 1 q * (polarizationConst r 1 * cyclicSupNorm f) :=
        mul_le_mul_of_nonneg_left hpol hBH_nn
    _ = bhInt 1 q * polarizationConst r 1 * cyclicSupNorm f := by ring

private lemma singleton_block_char_comb_props {N q r : ℕ} [NeZero q]
    (S : Finset (Fin r)) (hS : S.card = 1)
    (f : (Fin N → CyclicGroup q) → ℂ)
    (iS : {i : OrderedIndex S N q // IsNondecreasingIndex i}) :
    HasInteractionOrderLE (r - 1) (singletonBlockCharComb S f iS) ∧
      cyclicLpNorm 2 (singletonBlockCharComb S f iS) =
        (∑ jSc : {j : OrderedIndex {k : Fin r // k ∉ S} N q // IsNondecreasingIndex j},
          ‖twoBlockCoeff S f iS.1 jSc.1‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  have hcard_Sc : Fintype.card {k : Fin r // k ∉ S} = r - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS]
  have hp := parseval_and_order_for_linear_comb_on_block
    (A := {k : Fin r // k ∉ S}) (N := N) (q := q)
    (fun jSc ↦ twoBlockCoeff S f iS.1 jSc.1)
    (fun jSc hne ↦ (isBlockAffine_of_twoBlockCoeff_ne_zero hne).2)
  change HasInteractionOrderLE (Fintype.card {k : Fin r // k ∉ S})
        (singletonBlockCharComb S f iS) ∧
      cyclicExpectReal (fun y ↦ ‖singletonBlockCharComb S f iS y‖ ^ 2) =
        ∑ jSc : {j : OrderedIndex {k : Fin r // k ∉ S} N q // IsNondecreasingIndex j},
          ‖twoBlockCoeff S f iS.1 jSc.1‖ ^ 2 ∧
      _ at hp
  refine ⟨hcard_Sc ▸ hp.1, ?_⟩
  have hl2_nn : 0 ≤ cyclicLpNorm 2 (singletonBlockCharComb S f iS) := by
    rw [cyclicLpNorm_def, cyclicExpectReal_def]
    exact Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) (by positivity)) _
  have hsq := hp.2.1
  rw [← cyclicLpNorm_sq_eq_cyclicExpectReal] at hsq
  rw [← hsq, ← Real.rpow_natCast (cyclicLpNorm 2 (singletonBlockCharComb S f iS)) 2,
    ← Real.rpow_mul hl2_nn]
  norm_num

private lemma singleton_block_QS_le_Q0 {N q r : ℕ} [NeZero q]
    (hr1 : 1 ≤ r) (S : Finset (Fin r)) (hScard : S.card = 1)
    (f : (Fin N → CyclicGroup q) → ℂ) :
    (∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
      (∑ jSc : {j : OrderedIndex {k : Fin r // k ∉ S} N q // IsNondecreasingIndex j},
        ‖orbitConstantCoeff r f (combineOrderedIndex S iS.1 jSc.1)‖ ^ 2) ^
        ((1 : ℝ) / 2)) ≤
      (r : ℝ) *
        ∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
          (∑ jSc : {j : OrderedIndex {k : Fin r // k ∉ S} N q // IsNondecreasingIndex j},
            ‖twoBlockCoeff S f iS.1 jSc.1‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hch_eq : (r.choose 1 : ℝ) = (r : ℝ) := by simp
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun iS _ ↦ ?_
  have hinner :
      ∑ jSc : {j : OrderedIndex {k : Fin r // k ∉ S} N q // IsNondecreasingIndex j},
        ‖orbitConstantCoeff r f (combineOrderedIndex S iS.1 jSc.1)‖ ^ 2 ≤
      (r : ℝ) ^ 2 *
        ∑ jSc : {j : OrderedIndex {k : Fin r // k ∉ S} N q // IsNondecreasingIndex j},
          ‖twoBlockCoeff S f iS.1 jSc.1‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun jSc _ ↦ ?_
    have hb := norm_orbitConstantCoeff_le_choose_mul_twoBlockCoeff S hScard f iS.1 jSc.1
    rw [hch_eq] at hb
    rw [← mul_pow]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (mul_nonneg hr_pos.le (norm_nonneg _))]
      exact hb)
  have hrpow := Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hinner (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine hrpow.trans_eq ?_
  rw [Real.mul_rpow (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_mul hr_pos.le]
  norm_num

private lemma singleton_block_l2_bound {N q r : ℕ} [NeZero q] (hq : 2 ≤ q) (hN : 1 ≤ N)
    (hr1 : 1 ≤ r) (S : Finset (Fin r)) (hScard : S.card = 1)
    {f : (Fin N → CyclicGroup q) → ℂ} (hf : HasInteractionOrderLE r f) :
    blockOrbitL2Norm 1 S f ≤
      (r : ℝ) * (2 : ℝ) ^ (3 * pottsExp q * ((r : ℝ) - 1)) *
        bhInt 1 q * polarizationConst r 1 * cyclicSupNorm f := by
  rw [blockOrbitL2Norm_def, bhExponent_one, one_div_one, Real.rpow_one]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  let F : ℝ := (2 : ℝ) ^ (3 * pottsExp q * ((r : ℝ) - 1))
  have hF_nn : 0 ≤ F := Real.rpow_nonneg (by norm_num) _
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub hr1, Nat.cast_one]
  have hsum_iS :
      (∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
        (∑ jSc : {j : OrderedIndex {k : Fin r // k ∉ S} N q // IsNondecreasingIndex j},
          ‖twoBlockCoeff S f iS.1 jSc.1‖ ^ 2) ^ ((1 : ℝ) / 2)) ≤
        F * cyclicExpectReal (fun y ↦ ∑ iS, ‖singletonBlockCharComb S f iS y‖) := by
    have hstep1 :
        (∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
          (∑ jSc : {j : OrderedIndex {k : Fin r // k ∉ S} N q // IsNondecreasingIndex j},
            ‖twoBlockCoeff S f iS.1 jSc.1‖ ^ 2) ^ ((1 : ℝ) / 2)) ≤
          ∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
            F * cyclicLpNorm 1 (singletonBlockCharComb S f iS) := by
      refine Finset.sum_le_sum fun iS _ ↦ ?_
      have hprop := singleton_block_char_comb_props S hScard f iS
      rw [← hprop.2]
      have h := endpoint_l1_l2 hq hprop.1
      rwa [hcast] at h
    have hstep2 :
        (∑ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
            F * cyclicLpNorm 1 (singletonBlockCharComb S f iS)) =
          F * cyclicExpectReal (fun y ↦ ∑ iS, ‖singletonBlockCharComb S f iS y‖) := by
      rw [← Finset.mul_sum]
      congr 1
      have hl1 : ∀ iS : {i : OrderedIndex S N q // IsNondecreasingIndex i},
          cyclicLpNorm 1 (singletonBlockCharComb S f iS) =
            cyclicExpectReal (fun y ↦ ‖singletonBlockCharComb S f iS y‖) := fun iS ↦ by
        rw [cyclicLpNorm_def, one_div_one, Real.rpow_one]
        simp_rw [Real.rpow_one]
      simp_rw [hl1, cyclicExpectReal_def, div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_comm]
    exact hstep1.trans_eq hstep2
  have hexp_pt :
      cyclicExpectReal (fun y ↦ ∑ iS, ‖singletonBlockCharComb S f iS y‖) ≤
        bhInt 1 q * polarizationConst r 1 * cyclicSupNorm f := by
    rw [cyclicExpectReal_def]
    have hq_pos : (0 : ℝ) < (q : ℝ) ^ N := pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) N
    rw [div_le_iff₀ hq_pos]
    calc ∑ y : Fin N → CyclicGroup q, ∑ iS, ‖singletonBlockCharComb S f iS y‖
        ≤ ∑ _y : Fin N → CyclicGroup q,
            bhInt 1 q * polarizationConst r 1 * cyclicSupNorm f :=
          Finset.sum_le_sum fun y _ ↦ singleton_block_pointwise hq hN hr1 S hScard hf y
      _ = (bhInt 1 q * polarizationConst r 1 * cyclicSupNorm f) * (q : ℝ) ^ N := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            card_cyclicGroup, nsmul_eq_mul, mul_comm, Nat.cast_pow]
  have hQS := singleton_block_QS_le_Q0 hr1 S hScard f
  have h1 := hQS.trans (mul_le_mul_of_nonneg_left hsum_iS hr_pos.le)
  have h2 := h1.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hexp_pt hF_nn) hr_pos.le)
  exact h2.trans_eq (by ring)

private lemma singleton_block_bound {N q r : ℕ} [NeZero q] (hq : 2 ≤ q) (hN : 1 ≤ N)
    (hr2 : 2 ≤ r) {f : (Fin N → CyclicGroup q) → ℂ} (hf : HasInteractionOrderLE r f) :
    fourierLpNorm (bhExponent r) f ≤
      bhInt 1 q * (2 : ℝ) ^ (3 * pottsExp q * ((r : ℝ) - 1)) *
        ((2 * r).choose 2 : ℝ) * cyclicSupNorm f := by
  have hr1 : 1 ≤ r := by omega
  have hbdd1 := bddAbove_bhIntRatios_one (q := q) hq
  have hblei := blei_reduction_recurrence (d := r) (m := 1) (N := N) (q := q) le_rfl hr1 hf
  let Bsets : Finset (Finset (Fin r)) := Finset.univ.filter (fun S : Finset (Fin r) ↦ S.card = 1)
  have hBsets_card : Bsets.card = r := by
    have heq : Bsets = Finset.powersetCard 1 Finset.univ := by
      ext S; simp [Bsets, Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_one_right]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  let B : ℝ :=
    (r : ℝ) * (2 : ℝ) ^ (3 * pottsExp q * ((r : ℝ) - 1)) *
      bhInt 1 q * polarizationConst r 1 * cyclicSupNorm f
  have hpol_id := (qary_combinatorial_identity (d := r) (m := 1) hr1).2
  have hB_eq : B =
      bhInt 1 q * (2 : ℝ) ^ (3 * pottsExp q * ((r : ℝ) - 1)) *
        ((2 * r).choose 2 : ℝ) * cyclicSupNorm f := by
    dsimp only [B]
    rw [hpol_id, Nat.choose_one_right]
    field_simp [hr_pos.ne']
  have hBH_nn : 0 ≤ bhInt 1 q := by
    rw [bhInt_def]; exact le_trans zero_le_one (le_csSup hbdd1 (one_mem_bhIntRatios le_rfl))
  have hB_nn : 0 ≤ B := by
    rw [hB_eq]
    exact mul_nonneg (mul_nonneg (mul_nonneg hBH_nn (Real.rpow_nonneg (by norm_num) _))
      (Nat.cast_nonneg _)) (cyclicSupNorm_nonneg f)
  have hprod_le : ∏ S ∈ Bsets, blockOrbitL2Norm 1 S f ≤ B ^ Bsets.card := by
    calc ∏ S ∈ Bsets, blockOrbitL2Norm 1 S f
        ≤ ∏ _S ∈ Bsets, B :=
          Finset.prod_le_prod₀ (fun S _ ↦ blockOrbitL2Norm_nonneg 1 S f)
            (fun S hS ↦ singleton_block_l2_bound hq hN hr1 S (Finset.mem_filter.mp hS).2 hf)
      _ = B ^ Bsets.card := Finset.prod_const _
  refine hblei.trans ?_
  have hrpow := Real.rpow_le_rpow (Finset.prod_nonneg fun S _ ↦ blockOrbitL2Norm_nonneg 1 S f)
    hprod_le (by positivity : 0 ≤ 1 / (r.choose 1 : ℝ))
  refine hrpow.trans_eq ?_
  rw [Nat.choose_one_right, hBsets_card, ← Real.rpow_natCast B r, ← Real.rpow_mul hB_nn,
    mul_one_div_cancel hr_pos.ne', Real.rpow_one, hB_eq]

/-- Unconditional boundedness of `bhIntRatios d q` for `d ≥ 1` and `q ≥ 2`. -/
theorem bddAbove_bhIntRatios {d q : ℕ} [NeZero q] (hq : 2 ≤ q) (hd : 1 ≤ d) :
    BddAbove (bhIntRatios d q) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · exact bddAbove_bhIntRatios_one hq
  · refine ⟨bhInt 1 q * (2 : ℝ) ^ (3 * pottsExp q * ((d : ℝ) - 1)) * ((2 * d).choose 2 : ℝ), ?_⟩
    intro C hC
    rcases (mem_bhIntRatios_iff).mp hC with ⟨N, f, hN, hf0, hf, rfl⟩
    have hsup_pos : 0 < cyclicSupNorm f :=
      lt_of_le_of_ne (cyclicSupNorm_nonneg f) (Ne.symm (mt (cyclicSupNorm_eq_zero_iff f).mp hf0))
    exact (div_le_iff₀ hsup_pos).mpr (singleton_block_bound hq hN hd2 hf)

/-- Unconditional boundedness of `bhDegRatios d q` for `d ≥ 1` and `q ≥ 2`. -/
theorem bddAbove_bhDegRatios {d q : ℕ} [NeZero q] (hq : 2 ≤ q) (hd : 1 ≤ d) :
    BddAbove (bhDegRatios d q) :=
  (bddAbove_bhIntRatios hq hd).mono (bhDegRatios_subset_bhIntRatios d q)

/-- **Coarse exponential control** (`\label{prop:coarse-bound}`, `\label{eq:coarse-exponential}`,
`\label{eq:coarse-bound-log}`): for `q ≥ 2` and `r ≥ 2`,
`BH^{int}_{r,q} ≤ BH^{int}_{1,q} * 2^{3γ_q(r-1)} * choose (2r) 2`, and consequently
`log BH^{int}_{r,q} = O_q(r)`. -/
theorem coarse_exponential_bound {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    (∀ r : ℕ, 2 ≤ r →
      bhInt r q ≤
        bhInt 1 q * (2 : ℝ) ^ (3 * pottsExp q * ((r : ℝ) - 1)) * ((2 * r).choose 2 : ℝ)) ∧
    ((fun r : ℕ ↦ Real.log (bhInt r q)) =O[atTop] (fun r : ℕ ↦ (r : ℝ))) := by
  have hmain : ∀ r : ℕ, 2 ≤ r →
      bhInt r q ≤
        bhInt 1 q * (2 : ℝ) ^ (3 * pottsExp q * ((r : ℝ) - 1)) * ((2 * r).choose 2 : ℝ) := by
    intro r hr2
    rw [bhInt_def]
    refine csSup_le ⟨1, one_mem_bhIntRatios (by omega)⟩ ?_
    intro C hC
    rcases (mem_bhIntRatios_iff).mp hC with ⟨N, f, hN, hf0, hf, rfl⟩
    have hsup_pos : 0 < cyclicSupNorm f :=
      lt_of_le_of_ne (cyclicSupNorm_nonneg f) (Ne.symm (mt (cyclicSupNorm_eq_zero_iff f).mp hf0))
    exact (div_le_iff₀ hsup_pos).mpr (singleton_block_bound hq hN hr2 hf)
  refine ⟨hmain, ?_⟩
  have hB1_pos : 0 < bhInt 1 q := by
    rw [bhInt_def]
    exact lt_of_lt_of_le zero_lt_one
      (le_csSup (bddAbove_bhIntRatios_one hq) (one_mem_bhIntRatios le_rfl))
  have hB1_le : bhInt 1 q ≤ 1 + 2 * Real.pi * ((q : ℝ) - 1) := interaction_one_bound hq
  let Cq : ℝ := Real.log (1 + 2 * Real.pi * ((q : ℝ) - 1)) + 3 * pottsExp q * Real.log 2 + 2
  have hCq_nn : 0 ≤ Cq := by
    have hq_real : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
    have h1 : 1 ≤ 1 + 2 * Real.pi * ((q : ℝ) - 1) := by
      have : 0 ≤ 2 * Real.pi * ((q : ℝ) - 1) :=
        mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (by linarith)
      linarith
    have hlog1 : 0 ≤ Real.log (1 + 2 * Real.pi * ((q : ℝ) - 1)) := Real.log_nonneg h1
    have hpotts : 0 < pottsExp q := pottsExp_pos hq
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp only [Cq]; linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hpotts.le) hlog2]
  refine Asymptotics.IsBigO.of_bound Cq ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with r hr2
  have hBr_ge1 : 1 ≤ bhInt r q := by
    rw [bhInt_def]
    exact le_csSup (bddAbove_bhIntRatios hq (by omega)) (one_mem_bhIntRatios (by omega))
  have hlog_nn : 0 ≤ Real.log (bhInt r q) := Real.log_nonneg hBr_ge1
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < ((2 * r).choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ 2 * r)
  have hch_le : ((2 * r).choose 2 : ℝ) ≤ (2 * (r : ℝ)) ^ 2 := by
    have h1 : ((2 * r).choose 2 : ℝ) ≤ ((2 * r : ℕ) : ℝ) ^ 2 / (Nat.factorial 2 : ℝ) :=
      Nat.choose_le_pow_div 2 (2 * r)
    rw [Nat.factorial_two, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat] at h1
    have hnn : (0 : ℝ) ≤ (2 * (r : ℝ)) ^ 2 := sq_nonneg _
    linarith
  have hlog_ch : Real.log ((2 * r).choose 2 : ℝ) ≤ 2 * (r : ℝ) := by
    have hle : ((2 * r).choose 2 : ℝ) ≤ Real.exp (2 * (r : ℝ)) := by
      have h2 : 2 * (r : ℝ) ≤ Real.exp (r : ℝ) := by
        have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr2
        have hexp_ge : 1 + (r : ℝ) + (r : ℝ) ^ 2 / 2 ≤ Real.exp (r : ℝ) := by
          have := Real.sum_le_exp_of_nonneg hr_pos.le 3
          simpa [Finset.sum_range_succ, Nat.factorial, pow_two] using this
        nlinarith
      calc ((2 * r).choose 2 : ℝ) ≤ (2 * (r : ℝ)) ^ 2 := hch_le
        _ ≤ Real.exp (r : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
        _ = Real.exp (2 * (r : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    exact (Real.log_le_log hch_pos hle).trans_eq (Real.log_exp _)
  have hlog_prod : Real.log (bhInt r q) ≤ Cq * (r : ℝ) := by
    have hB := hmain r hr2
    have hlog_le := Real.log_le_log (lt_of_lt_of_le zero_lt_one hBr_ge1) hB
    rw [Real.log_mul (mul_pos hB1_pos (Real.rpow_pos_of_pos (by norm_num) _)).ne' hch_pos.ne',
      Real.log_mul hB1_pos.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_rpow (by norm_num)] at hlog_le
    have hB1_log : Real.log (bhInt 1 q) ≤ Real.log (1 + 2 * Real.pi * ((q : ℝ) - 1)) :=
      Real.log_le_log hB1_pos hB1_le
    have hr1_le : (r : ℝ) - 1 ≤ (r : ℝ) := by linarith
    have hpotts_nn : 0 ≤ pottsExp q := (pottsExp_pos hq).le
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hmid_le :
        3 * pottsExp q * ((r : ℝ) - 1) * Real.log 2 ≤ 3 * pottsExp q * Real.log 2 * (r : ℝ) := by
      have : 3 * pottsExp q * ((r : ℝ) - 1) * Real.log 2 =
          3 * pottsExp q * Real.log 2 * ((r : ℝ) - 1) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hr1_le (by positivity)
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hlog_B1_mul : Real.log (1 + 2 * Real.pi * ((q : ℝ) - 1)) ≤
        Real.log (1 + 2 * Real.pi * ((q : ℝ) - 1)) * (r : ℝ) := by
      have hnn : 0 ≤ Real.log (1 + 2 * Real.pi * ((q : ℝ) - 1)) := by
        have hq_real : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
        have h2pi : 0 ≤ 2 * Real.pi * ((q : ℝ) - 1) :=
          mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (by linarith)
        exact Real.log_nonneg (by linarith)
      exact le_mul_of_one_le_right hnn hr_ge1
    calc Real.log (bhInt r q)
        ≤ Real.log (bhInt 1 q) + 3 * pottsExp q * ((r : ℝ) - 1) * Real.log 2 +
            Real.log ((2 * r).choose 2 : ℝ) := hlog_le
      _ ≤ Real.log (1 + 2 * Real.pi * ((q : ℝ) - 1)) * (r : ℝ) +
            3 * pottsExp q * Real.log 2 * (r : ℝ) + 2 * (r : ℝ) :=
          add_le_add (add_le_add (hB1_log.trans hlog_B1_mul) hmid_le) hlog_ch
      _ = Cq * (r : ℝ) := by dsimp only [Cq]; ring
  rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hr_pos.le]
  exact hlog_prod

/-- **Estimate of one block** (`\label{lem:one-block-estimate}`, `\label{eq:QS-final}`):
for `q ≥ 2`, `1 ≤ N`, `2 ≤ m < d`, `|S| = m`, and `f ∈ V_{≤ d}(C_q^N)`,
`Q_S ≤ choose d m * ((m+1)/(m-1))^{γ_q (d - m)} * BH^{int}_{m,q} * A_{d,m} * ‖f‖_∞`. -/
theorem one_block_estimate {N q d m : ℕ} [NeZero q] (hq : 2 ≤ q) (hN : 1 ≤ N)
    (hm2 : 2 ≤ m) (hmd : m < d) (S : Finset (Fin d)) (hS : S.card = m)
    {f : (Fin N → CyclicGroup q) → ℂ} (hf : HasInteractionOrderLE d f) :
    blockOrbitL2Norm m S f ≤
      (d.choose m : ℝ) *
        (((m : ℝ) + 1) / ((m : ℝ) - 1)) ^ (pottsExp q * ((d : ℝ) - (m : ℝ))) *
        bhInt m q * polarizationConst d m * cyclicSupNorm f :=
  one_block_estimate_of_bddAbove hq hN hm2 hmd (bddAbove_bhIntRatios hq (by omega)) S hS hf

/-- **Exact recurrence** (`\label{prop:exact-recursion}`, `\label{eq:exact-recursion}`):
for `q ≥ 2` and `2 ≤ m ≤ d / 2`,
`BH^{int}_{d,q} ≤ BH^{int}_{m,q} * ((m+1)/(m-1))^{γ_q (d - m)} * choose (2d) (2m)`. -/
theorem exact_recursion {q d m : ℕ} [NeZero q] (hq : 2 ≤ q) (hm2 : 2 ≤ m) (hmd : 2 * m ≤ d) :
    bhInt d q ≤
      bhInt m q * (((m : ℝ) + 1) / ((m : ℝ) - 1)) ^ (pottsExp q * ((d : ℝ) - (m : ℝ))) *
        ((2 * d).choose (2 * m) : ℝ) :=
  (exact_recursion_of_bddAbove hq hm2 hmd (bddAbove_bhIntRatios hq (by omega))).2

end

end

end Papers.arxiv_2608_05366
