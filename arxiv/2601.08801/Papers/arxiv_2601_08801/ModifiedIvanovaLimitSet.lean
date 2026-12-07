module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranav Agarwal, Gheorghe Craciun, Abhishek
   Deshpande, Jiaxin Jin, "Extinction in Reaction Network Models", arXiv:2601.08801,
   https://arxiv.org/abs/2601.08801. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08801.MassActionDynamics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PaperLib.Analysis.ODE.PoincareBendixson.LimitSet
import Papers.arxiv_2601_08801.ModifiedIvanovaInterior

/-!
# Boundary Limit-Set Characterization for Example 3.9

Proves unconditionally that the omega-limit set of the trajectory of `modifiedIvanovaNetwork`
starting at `x₀ = (0.4, 0.3, 0.3)` equals `∂𝒮_{x₀} = cl(𝒮_{x₀}) \ 𝒮_{x₀}`, combining the
interior exclusion from `ModifiedIvanovaInterior` with heteroclinic edge sweeping and saddle
vertex corner-passage along the boundary of the 2-simplex.
-/

public section

namespace Papers.arxiv_2601_08801

open Filter MeasureTheory Metric Set Topology
open scoped NNReal Topology

section ModifiedIvanovaLimitSetProof

/-! ### Cycle Closure on the Triangular Boundary -/

private noncomputable def miLogistic (c t : ℝ) : ℝ := (1 + Real.exp (t + c))⁻¹

private lemma miLogistic_pos (c t : ℝ) : 0 < miLogistic c t := by
  unfold miLogistic; positivity

private lemma miLogistic_lt_one (c t : ℝ) : miLogistic c t < 1 := by
  unfold miLogistic
  rw [inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos (t + c)]

private lemma miLogistic_hasDerivAt (c t : ℝ) :
    HasDerivAt (miLogistic c) (-miLogistic c t * (1 - miLogistic c t)) t := by
  have hden : 1 + Real.exp (t + c) ≠ 0 := by positivity
  have hd_in : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (s + c)) (Real.exp (t + c)) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).add (((hasDerivAt_id t).add_const c).exp)
    dsimp at h
    rwa [zero_add, mul_one] at h
  have heq : -miLogistic c t * (1 - miLogistic c t) =
      -Real.exp (t + c) / (1 + Real.exp (t + c)) ^ 2 := by
    simp only [miLogistic]; field_simp [hden]; ring
  rw [heq]
  unfold miLogistic
  exact hd_in.inv hden

private lemma miLogistic_tendsto_atTop (c : ℝ) :
    Tendsto (miLogistic c) atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ 1 + Real.exp (t + c)) atTop atTop :=
    tendsto_const_nhds.add_atTop
      (Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ c tendsto_id))
  exact tendsto_inv_atTop_zero.comp hexp

private lemma miLogistic_tendsto_atBot (c : ℝ) :
    Tendsto (miLogistic c) atBot (𝓝 1) := by
  have hexp : Tendsto (fun t : ℝ ↦ 1 + Real.exp (t + c)) atBot (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add
      (Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ c tendsto_id))
  rw [add_zero] at hexp
  unfold miLogistic
  simpa using hexp.inv₀ one_ne_zero

private lemma miLogistic_surj (c : ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∃ t : ℝ, miLogistic c t = y := by
  refine ⟨Real.log ((1 - y) / y) - c, ?_⟩
  have hr : 0 < (1 - y) / y := div_pos (sub_pos.mpr hy.2) hy.1
  simp only [miLogistic, sub_add_cancel, Real.exp_log hr]
  field_simp [hy.1.ne']
  ring

private lemma mi_vertex_exit {u v u' v' : ℝ → ℝ}
    (hu_cont : Continuous u) (hv_cont : Continuous v)
    (hu_nn : ∀ t, 0 ≤ u t) (hv_pos : ∀ t, 0 < v t) (hv_le : ∀ t, v t ≤ 1)
    (hu_d : ∀ t, HasDerivAt u (u' t) t) (hv_d : ∀ t, HasDerivAt v (v' t) t)
    (hu'_le : ∀ t, u t ≤ 1 / 4 → v t ≤ 1 / 4 → u' t ≤ 0)
    (hv'_ge : ∀ t, u t ≤ 1 / 4 → v t ≤ 1 / 4 → (3 / 16 : ℝ) * v t ≤ v' t)
    (hfreq : ∀ k : ℕ,
      ∃ t ≥ (k : ℝ), u t < 1 / ((k : ℝ) + 16) ∧ v t < 1 / ((k : ℝ) + 16)) :
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧
      Tendsto (fun k ↦ u (T k)) atTop (𝓝 0) ∧ ∀ k, v (T k) = 1 / 4 := by
  choose t_k ht_ge hu_lt hv_lt using hfreq
  let E : ℕ → Set ℝ := fun k ↦ {t : ℝ | t_k k ≤ t ∧ (1 / 4 ≤ u t ∨ 1 / 4 ≤ v t)}
  have hE_closed : ∀ k, IsClosed (E k) := fun k ↦
    isClosed_Ici.inter ((isClosed_le continuous_const hu_cont).union
      (isClosed_le continuous_const hv_cont))
  have hE_ne : ∀ k, (E k).Nonempty := fun k ↦ by
    by_contra hE_emp; rw [Set.not_nonempty_iff_eq_empty] at hE_emp
    have hstay : ∀ t ≥ t_k k, u t < 1 / 4 ∧ v t < 1 / 4 := fun t ht ↦ by
      by_contra hnot
      exact hE_emp.subset ⟨ht, by rw [not_and_or, not_lt, not_lt] at hnot; exact hnot⟩
    let h : ℝ → ℝ := fun t ↦ v t * Real.exp (-(3 / 16 : ℝ) * t)
    have hh_mono : MonotoneOn h (Ici (t_k k)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (t_k k))
        (hv_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
        (f' := fun t ↦ (v' t - (3 / 16 : ℝ) * v t) * Real.exp (-(3 / 16 : ℝ) * t)) ?_ ?_
      · intro t _
        have hmul : HasDerivAt (fun x : ℝ ↦ -(3 / 16 : ℝ) * x) (-(3 / 16 : ℝ)) t := by
          simpa using (hasDerivAt_id t).const_mul (-(3 / 16 : ℝ))
        have hprod := (hv_d t).mul hmul.exp
        exact (hprod.congr_deriv (by ring)).hasDerivWithinAt
      · intro t ht
        have hst := hstay t (interior_subset ht)
        exact mul_nonneg (sub_nonneg.mpr (hv'_ge t hst.1.le hst.2.le))
          (Real.exp_pos _).le
    have hv_t0 : 0 < v (t_k k) := hv_pos (t_k k)
    have hgrow : Tendsto (fun t ↦ v (t_k k) * Real.exp ((3 / 16 : ℝ) * (t - t_k k)))
        atTop atTop :=
      (Real.tendsto_exp_atTop.comp
        ((tendsto_atTop_add_const_right _ (-t_k k) tendsto_id).const_mul_atTop
          (by norm_num : (0 : ℝ) < 3 / 16))).const_mul_atTop hv_t0
    obtain ⟨T, hT_lt⟩ := (hgrow.eventually (eventually_gt_atTop (1 : ℝ))).exists
    let T' := max T (t_k k)
    have h1 : (1 : ℝ) < v (t_k k) * Real.exp ((3 / 16 : ℝ) * (T' - t_k k)) := by
      rcases le_total T (t_k k) with hle | hge
      · have h2 := hT_lt
        have hexp : Real.exp ((3 / 16 : ℝ) * (T - t_k k)) ≤
            Real.exp ((3 / 16 : ℝ) * (T' - t_k k)) :=
          Real.exp_le_exp.mpr (by nlinarith [le_max_left T (t_k k)])
        nlinarith
      · simpa [T', max_eq_left hge] using hT_lt
    have h2 := hh_mono self_mem_Ici (le_max_right T (t_k k)) (le_max_right T (t_k k))
    have h3 : v (t_k k) * Real.exp ((3 / 16 : ℝ) * (T' - t_k k)) ≤ v T' := by
      have hexp : v (t_k k) * Real.exp (-(3 / 16 : ℝ) * t_k k) * Real.exp ((3 / 16 : ℝ) * T') =
          v (t_k k) * Real.exp ((3 / 16 : ℝ) * (T' - t_k k)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [← hexp]
      calc v (t_k k) * Real.exp (-(3 / 16 : ℝ) * t_k k) * Real.exp ((3 / 16 : ℝ) * T')
          ≤ (v T' * Real.exp (-(3 / 16 : ℝ) * T')) * Real.exp ((3 / 16 : ℝ) * T') :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = v T' := by
          rw [mul_assoc, ← Real.exp_add,
            show -(3 / 16 : ℝ) * T' + (3 / 16 : ℝ) * T' = 0 by ring, Real.exp_zero, mul_one]
    linarith [hv_le T']
  let T : ℕ → ℝ := fun k ↦ sInf (E k)
  have hT_prop : ∀ k : ℕ, (k : ℝ) ≤ T k ∧ u (T k) < 1 / ((k : ℝ) + 16) ∧ v (T k) = 1 / 4 := by
    intro k
    have hbdd : BddBelow (E k) := ⟨t_k k, fun _ ht ↦ ht.1⟩
    have hT_mem : T k ∈ E k := (hE_closed k).csInf_mem (hE_ne k) hbdd
    have hT_gt : t_k k < T k := lt_of_le_of_ne hT_mem.1 fun heq ↦ by
      have h16 : (1 : ℝ) / ((k : ℝ) + 16) ≤ 1 / 16 := by
        gcongr; linarith [Nat.cast_nonneg (α := ℝ) k]
      rcases hT_mem.2 with h | h
      · rw [← heq] at h; linarith [hu_lt k]
      · rw [← heq] at h; linarith [hv_lt k]
    have hstay_lt : ∀ t ∈ Ico (t_k k) (T k), u t < 1 / 4 ∧ v t < 1 / 4 := fun t ht ↦ by
      by_contra hnot
      have htE : t ∈ E k := ⟨ht.1, by rw [not_and_or, not_lt, not_lt] at hnot; exact hnot⟩
      exact (csInf_le hbdd htE).not_gt ht.2
    have huT_le4 : u (T k) ≤ 1 / 4 := by
      by_contra hgt; push Not at hgt
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hu_cont.continuousAt
        (u (T k) - 1 / 4) (sub_pos.mpr hgt)
      let t' := max (t_k k) (T k - δ / 2)
      have ht'_lt : t' < T k := max_lt hT_gt (by linarith)
      have ht'_mem : t' ∈ Ico (t_k k) (T k) := ⟨le_max_left _ _, ht'_lt⟩
      have hdist : dist t' (T k) < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt)]
        linarith [le_max_right (t_k k) (T k - δ / 2)]
      have h1 := hball hdist; rw [Real.dist_eq, abs_lt] at h1
      linarith [(hstay_lt t' ht'_mem).1]
    have hvT_le4 : v (T k) ≤ 1 / 4 := by
      by_contra hgt; push Not at hgt
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hv_cont.continuousAt
        (v (T k) - 1 / 4) (sub_pos.mpr hgt)
      let t' := max (t_k k) (T k - δ / 2)
      have ht'_lt : t' < T k := max_lt hT_gt (by linarith)
      have ht'_mem : t' ∈ Ico (t_k k) (T k) := ⟨le_max_left _ _, ht'_lt⟩
      have hdist : dist t' (T k) < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt)]
        linarith [le_max_right (t_k k) (T k - δ / 2)]
      have h1 := hball hdist; rw [Real.dist_eq, abs_lt] at h1
      linarith [(hstay_lt t' ht'_mem).2]
    have hu_anti : AntitoneOn u (Icc (t_k k) (T k)) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (t_k k) (T k)) hu_cont.continuousOn
        (fun t _ ↦ (hu_d t).hasDerivWithinAt) fun t ht ↦ by
          rw [interior_Icc] at ht
          have hst := hstay_lt t ⟨ht.1.le, ht.2⟩
          exact hu'_le t hst.1.le hst.2.le
    have huT_lt : u (T k) < 1 / ((k : ℝ) + 16) :=
      (hu_anti (left_mem_Icc.mpr hT_gt.le) (right_mem_Icc.mpr hT_gt.le) hT_gt.le).trans_lt
        (hu_lt k)
    have h16 : (1 : ℝ) / ((k : ℝ) + 16) ≤ 1 / 16 := by
      gcongr; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hvT_ge4 : 1 / 4 ≤ v (T k) := hT_mem.2.resolve_left (by linarith)
    exact ⟨(ht_ge k).trans hT_mem.1, huT_lt, le_antisymm hvT_le4 hvT_ge4⟩
  refine ⟨T, tendsto_atTop_mono (fun k ↦ (hT_prop k).1) tendsto_natCast_atTop_atTop, ?_,
    fun k ↦ (hT_prop k).2.2⟩
  have hzero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 16)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun k ↦ hu_nn (T k)) fun k ↦ (hT_prop k).2.1.le

private lemma mi_freq_near {γ : ℝ → ℝ × ℝ} {q : ℝ × ℝ} (hq : q ∈ _root_.ODE.omegaLimitSet γ)
    {p₁ p₂ : ℝ × ℝ → ℝ} (hp₁ : Continuous p₁) (hp₂ : Continuous p₂)
    (hq₁ : p₁ q = 0) (hq₂ : p₂ q = 0) :
    ∀ k : ℕ, ∃ t ≥ (k : ℝ), p₁ (γ t) < 1 / ((k : ℝ) + 16) ∧ p₂ (γ t) < 1 / ((k : ℝ) + 16) := by
  intro k
  have h1 : Tendsto p₁ (𝓝 q) (𝓝 0) := hq₁ ▸ hp₁.continuousAt.tendsto
  have h2 : Tendsto p₂ (𝓝 q) (𝓝 0) := hq₂ ▸ hp₂.continuousAt.tendsto
  have hev : {w : ℝ × ℝ | p₁ w < 1 / ((k : ℝ) + 16) ∧ p₂ w < 1 / ((k : ℝ) + 16)} ∈ 𝓝 q :=
    (h1.eventually (Iio_mem_nhds (by positivity))).and
      (h2.eventually (Iio_mem_nhds (by positivity)))
  rw [_root_.ODE.mem_omegaLimitSet_iff_exists_seq_ge (k : ℝ)] at hq
  obtain ⟨tseq, ht_ge, -, ht_lim⟩ := hq
  obtain ⟨N, hN⟩ := (ht_lim.eventually hev).exists
  exact ⟨tseq N, ht_ge N, hN.1, hN.2⟩

private lemma mi_vertex_Y_to_edge0 {γ : ℝ → ℝ × ℝ}
    (hγ : PaperLib.ODE.IsTwoSidedODESol miV Set.univ (0.4, 0.3) γ)
    (hγ_mem : ∀ t : ℝ, γ t ∈ miSimplex) (hY : (0, 1) ∈ _root_.ODE.omegaLimitSet γ) :
    (0, 3 / 4) ∈ _root_.ODE.omegaLimitSet γ := by
  let u : ℝ → ℝ := fun t ↦ (γ t).1
  let v : ℝ → ℝ := fun t ↦ 1 - (γ t).1 - (γ t).2
  let u' : ℝ → ℝ := fun t ↦ (miV (γ t)).1
  let v' : ℝ → ℝ := fun t ↦ -(miV (γ t)).1 - (miV (γ t)).2
  have hfreq := mi_freq_near hY continuous_fst
    (((continuous_const (y := (1 : ℝ))).sub continuous_fst).sub continuous_snd) rfl (by norm_num)
  obtain ⟨T, hT_top, hu_lim, hv_eq⟩ := mi_vertex_exit (u := u) (v := v) (u' := u') (v' := v')
    (continuous_fst.comp hγ.continuous)
    ((continuous_const.sub (continuous_fst.comp hγ.continuous)).sub
      (continuous_snd.comp hγ.continuous))
    (fun t ↦ (hγ_mem t).1.le) (fun t ↦ by linarith [(hγ_mem t).2.2])
    (fun t ↦ by linarith [(hγ_mem t).1, (hγ_mem t).2.1])
    (fun t ↦ (hγ.hasDerivAt t).fst)
    (fun t ↦ by
      have h : HasDerivAt v (0 - (miV (γ t)).1 - (miV (γ t)).2) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hγ.hasDerivAt t).fst).sub (hγ.hasDerivAt t).snd
      rwa [zero_sub] at h)
    (fun t hu4 hv4 ↦ by
      have hp := hγ_mem t
      have hy_ge : 1 / 2 ≤ (γ t).2 := by linarith
      have hy_le : (γ t).2 ≤ 1 := by linarith [hp.1, hp.2.2]
      have hxy_le : (γ t).1 * (γ t).2 ≤ 1 / 4 := by nlinarith [hp.1, hp.2.1, hy_le, hu4]
      have hxyz_le : (γ t).1 * (γ t).2 * (1 - (γ t).1 - (γ t).2) ≤ 1 / 16 := by
        nlinarith [mul_nonneg hp.1.le hp.2.1.le, hp.2.2, hv4]
      have hfac : -(γ t).2 + (1 - (γ t).1 - (γ t).2) +
          (γ t).1 * (γ t).2 * (1 - (γ t).1 - (γ t).2) ≤ 0 := by
        dsimp [v] at hv4; linarith
      have heq : u' t = (γ t).1 * (-(γ t).2 + (1 - (γ t).1 - (γ t).2) +
          (γ t).1 * (γ t).2 * (1 - (γ t).1 - (γ t).2)) := by
        dsimp [u']; rw [miV_apply]; ring
      rw [heq]; exact mul_nonpos_of_nonneg_of_nonpos hp.1.le hfac)
    (fun t hu4 hv4 ↦ by
      have hp := hγ_mem t
      have hy_ge : 1 / 2 ≤ (γ t).2 := by linarith
      have hy_le : (γ t).2 ≤ 1 := by linarith [hp.1, hp.2.2]
      have hx2_le : (γ t).1 ^ 2 ≤ 1 / 16 := by nlinarith [hp.1, hu4]
      have hfac : 3 / 16 ≤ (γ t).2 - (γ t).1 - (γ t).1 ^ 2 * (γ t).2 := by
        nlinarith [hp.1, hp.2.1, hy_ge, hy_le, hu4, hv4, hx2_le]
      have heq : v' t = v t * ((γ t).2 - (γ t).1 - (γ t).1 ^ 2 * (γ t).2) := by
        dsimp [v', v]; rw [miV_apply]; ring
      rw [heq, mul_comm (3 / 16 : ℝ) (v t)]
      exact mul_le_mul_of_nonneg_left hfac (by linarith [hp.2.2])) hfreq
  rw [_root_.ODE.mem_omegaLimitSet_iff_exists_seq]
  refine ⟨T, hT_top, ?_⟩
  have hlim2 : Tendsto (fun k ↦ (γ (T k)).2) atTop (𝓝 (3 / 4 : ℝ)) := by
    have heq : (fun k ↦ (γ (T k)).2) = fun k ↦ 3 / 4 - u (T k) := by
      ext k; have := hv_eq k; dsimp [u, v] at this ⊢; linarith
    rw [heq]; simpa using tendsto_const_nhds.sub hu_lim
  exact hu_lim.prodMk_nhds hlim2

private lemma mi_vertex_Z_to_edge1 {γ : ℝ → ℝ × ℝ}
    (hγ : PaperLib.ODE.IsTwoSidedODESol miV Set.univ (0.4, 0.3) γ)
    (hγ_mem : ∀ t : ℝ, γ t ∈ miSimplex) (hZ : (0, 0) ∈ _root_.ODE.omegaLimitSet γ) :
    (1 / 4, 0) ∈ _root_.ODE.omegaLimitSet γ := by
  let u : ℝ → ℝ := fun t ↦ (γ t).2
  let v : ℝ → ℝ := fun t ↦ (γ t).1
  let u' : ℝ → ℝ := fun t ↦ (miV (γ t)).2
  let v' : ℝ → ℝ := fun t ↦ (miV (γ t)).1
  have hfreq := mi_freq_near hZ continuous_snd continuous_fst rfl rfl
  obtain ⟨T, hT_top, hu_lim, hv_eq⟩ := mi_vertex_exit (u := u) (v := v) (u' := u') (v' := v')
    (continuous_snd.comp hγ.continuous) (continuous_fst.comp hγ.continuous)
    (fun t ↦ (hγ_mem t).2.1.le) (fun t ↦ (hγ_mem t).1)
    (fun t ↦ by linarith [(hγ_mem t).2.1, (hγ_mem t).2.2])
    (fun t ↦ (hγ.hasDerivAt t).snd) (fun t ↦ (hγ.hasDerivAt t).fst)
    (fun t hu4 hv4 ↦ by
      have hp := hγ_mem t
      have hz_ge : 1 / 2 ≤ 1 - (γ t).1 - (γ t).2 := by linarith
      have heq : u' t = (γ t).2 * ((γ t).1 - (1 - (γ t).1 - (γ t).2)) := by
        dsimp [u']; rw [miV_apply]; ring
      rw [heq]; exact mul_nonpos_of_nonneg_of_nonpos hp.2.1.le (by linarith))
    (fun t hu4 hv4 ↦ by
      have hp := hγ_mem t
      have hz_ge : 1 / 2 ≤ 1 - (γ t).1 - (γ t).2 := by linarith
      have hxyz : 0 ≤ (γ t).1 * (γ t).2 * (1 - (γ t).1 - (γ t).2) :=
        mul_nonneg (mul_nonneg hp.1.le hp.2.1.le) (by linarith [hp.2.2])
      have hfac : 3 / 16 ≤ -(γ t).2 + (1 - (γ t).1 - (γ t).2) +
          (γ t).1 * (γ t).2 * (1 - (γ t).1 - (γ t).2) := by linarith
      have heq : v' t = v t * (-(γ t).2 + (1 - (γ t).1 - (γ t).2) +
          (γ t).1 * (γ t).2 * (1 - (γ t).1 - (γ t).2)) := by
        dsimp [v', v]; rw [miV_apply]; ring
      rw [heq, mul_comm (3 / 16 : ℝ) (v t)]
      exact mul_le_mul_of_nonneg_left hfac hp.1.le) hfreq
  rw [_root_.ODE.mem_omegaLimitSet_iff_exists_seq]
  exact ⟨T, hT_top, (tendsto_const_nhds.congr fun k ↦ (hv_eq k).symm).prodMk_nhds hu_lim⟩

private lemma mi_vertex_X_to_edge2 {γ : ℝ → ℝ × ℝ}
    (hγ : PaperLib.ODE.IsTwoSidedODESol miV Set.univ (0.4, 0.3) γ)
    (hγ_mem : ∀ t : ℝ, γ t ∈ miSimplex) (hX : (1, 0) ∈ _root_.ODE.omegaLimitSet γ) :
    (3 / 4, 1 / 4) ∈ _root_.ODE.omegaLimitSet γ := by
  let u : ℝ → ℝ := fun t ↦ 1 - (γ t).1 - (γ t).2
  let v : ℝ → ℝ := fun t ↦ (γ t).2
  let u' : ℝ → ℝ := fun t ↦ -(miV (γ t)).1 - (miV (γ t)).2
  let v' : ℝ → ℝ := fun t ↦ (miV (γ t)).2
  have hfreq := mi_freq_near hX
    (((continuous_const (y := (1 : ℝ))).sub continuous_fst).sub continuous_snd)
    continuous_snd (by norm_num) rfl
  obtain ⟨T, hT_top, hu_lim, hv_eq⟩ := mi_vertex_exit (u := u) (v := v) (u' := u') (v' := v')
    ((continuous_const.sub (continuous_fst.comp hγ.continuous)).sub
      (continuous_snd.comp hγ.continuous))
    (continuous_snd.comp hγ.continuous)
    (fun t ↦ by linarith [(hγ_mem t).2.2]) (fun t ↦ (hγ_mem t).2.1)
    (fun t ↦ by linarith [(hγ_mem t).1, (hγ_mem t).2.2])
    (fun t ↦ by
      have h : HasDerivAt u (0 - (miV (γ t)).1 - (miV (γ t)).2) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hγ.hasDerivAt t).fst).sub (hγ.hasDerivAt t).snd
      rwa [zero_sub] at h)
    (fun t ↦ (hγ.hasDerivAt t).snd)
    (fun t hu4 hv4 ↦ by
      have hp := hγ_mem t
      have hx_ge : 1 / 2 ≤ (γ t).1 := by linarith
      have hx2y : 0 ≤ (γ t).1 ^ 2 * (γ t).2 := mul_nonneg (sq_nonneg _) hp.2.1.le
      have heq : u' t = u t * ((γ t).2 - (γ t).1 - (γ t).1 ^ 2 * (γ t).2) := by
        dsimp [u', u]; rw [miV_apply]; ring
      rw [heq]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hp.2.2]) (by linarith))
    (fun t hu4 hv4 ↦ by
      have hp := hγ_mem t
      have hx_ge : 1 / 2 ≤ (γ t).1 := by linarith
      have heq : v' t = v t * ((γ t).1 - (1 - (γ t).1 - (γ t).2)) := by
        dsimp [v', v]; rw [miV_apply]; ring
      rw [heq, mul_comm (3 / 16 : ℝ) (v t)]
      exact mul_le_mul_of_nonneg_left (by linarith) hp.2.1.le) hfreq
  rw [_root_.ODE.mem_omegaLimitSet_iff_exists_seq]
  refine ⟨T, hT_top, ?_⟩
  have hlim1 : Tendsto (fun k ↦ (γ (T k)).1) atTop (𝓝 (3 / 4 : ℝ)) := by
    have heq : (fun k ↦ (γ (T k)).1) = fun k ↦ 3 / 4 - u (T k) := by
      ext k; have := hv_eq k; dsimp [u, v] at this ⊢; linarith
    rw [heq]; simpa using tendsto_const_nhds.sub hu_lim
  exact hlim1.prodMk_nhds (tendsto_const_nhds.congr fun k ↦ (hv_eq k).symm)

private lemma mi_omega_twoSided {γ : ℝ → ℝ × ℝ}
    (hγ : PaperLib.ODE.IsTwoSidedODESol miV Set.univ (0.4, 0.3) γ)
    (hγ_mem : ∀ t : ℝ, γ t ∈ miSimplex) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ _root_.ODE.omegaLimitSet γ)
    {η₀ : ℝ → ℝ × ℝ} (hη₀_0 : η₀ 0 = p₀) (hη₀_d : ∀ t : ℝ, HasDerivAt η₀ (miV (η₀ t)) t) :
    ∀ t : ℝ, η₀ t ∈ _root_.ODE.omegaLimitSet γ := by
  obtain ⟨η, hη_sol, hη_ω⟩ := PaperLib.ODE.exists_isTwoSidedODESol_omegaLimitSet
    isCompact_miClosure contDiff_miV.continuous.continuousOn
    (fun t _ ↦ ⟨(hγ_mem t).1.le, (hγ_mem t).2.1.le, (hγ_mem t).2.2.le⟩)
    (fun t _ ↦ (hγ.hasDerivAt t).hasDerivWithinAt) hp₀
  have hη_univ : PaperLib.ODE.IsTwoSidedODESol miV Set.univ p₀ η :=
    hη_sol.mono_domain (subset_univ _)
  have hη₀_univ : PaperLib.ODE.IsTwoSidedODESol miV Set.univ p₀ η₀ :=
    ⟨hη₀_0, fun _ ↦ mem_univ _, hη₀_d⟩
  have heq := PaperLib.ODE.eqOn_univ_of_isTwoSidedODESol
    (locallyLipschitzOn_miV Set.univ) hη₀_univ hη_univ
  exact fun t ↦ (heq (mem_univ t)).symm ▸ hη_ω t

private lemma mi_edge0_sweep {γ : ℝ → ℝ × ℝ}
    (hγ : PaperLib.ODE.IsTwoSidedODESol miV Set.univ (0.4, 0.3) γ)
    (hγ_mem : ∀ t : ℝ, γ t ∈ miSimplex)
    {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo (0 : ℝ) 1) (hp₀ : (0, y₀) ∈ _root_.ODE.omegaLimitSet γ) :
    ∀ y ∈ Icc (0 : ℝ) 1, (0, y) ∈ _root_.ODE.omegaLimitSet γ := by
  let c := Real.log ((1 - y₀) / y₀)
  let η : ℝ → ℝ × ℝ := fun t ↦ (0, miLogistic c t)
  have hη0 : η 0 = (0, y₀) := by
    ext <;> simp only [η, miLogistic, zero_add, c]
    rw [Real.exp_log (div_pos (sub_pos.mpr hy₀.2) hy₀.1)]
    field_simp [hy₀.1.ne']; ring
  have hηd : ∀ t : ℝ, HasDerivAt η (miV (η t)) t := fun t ↦ by
    have heq : miV (η t) = (0, -miLogistic c t * (1 - miLogistic c t)) := by
      simp only [η, miV_apply]; ext <;> simp
    rw [heq]
    exact (hasDerivAt_const t (0 : ℝ)).prodMk (miLogistic_hasDerivAt c t)
  have hη_ω := mi_omega_twoSided hγ hγ_mem hp₀ hη0 hηd
  have h0_mem : (0, (0 : ℝ)) ∈ _root_.ODE.omegaLimitSet γ :=
    (_root_.ODE.isClosed_omegaLimitSet γ).mem_of_tendsto
      (tendsto_const_nhds.prodMk_nhds (miLogistic_tendsto_atTop c)) (Eventually.of_forall hη_ω)
  have h1_mem : (0, (1 : ℝ)) ∈ _root_.ODE.omegaLimitSet γ :=
    (_root_.ODE.isClosed_omegaLimitSet γ).mem_of_tendsto
      (tendsto_const_nhds.prodMk_nhds (miLogistic_tendsto_atBot c)) (Eventually.of_forall hη_ω)
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
  · exact h0_mem
  · rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
    · exact h1_mem
    · obtain ⟨t, ht⟩ := miLogistic_surj c ⟨hy_pos, hy_lt⟩
      simpa [η, ht] using hη_ω t

private lemma mi_edge1_sweep {γ : ℝ → ℝ × ℝ}
    (hγ : PaperLib.ODE.IsTwoSidedODESol miV Set.univ (0.4, 0.3) γ)
    (hγ_mem : ∀ t : ℝ, γ t ∈ miSimplex)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hp₀ : (x₀, 0) ∈ _root_.ODE.omegaLimitSet γ) :
    ∀ x ∈ Icc (0 : ℝ) 1, (x, 0) ∈ _root_.ODE.omegaLimitSet γ := by
  let c := Real.log ((1 - x₀) / x₀)
  let η : ℝ → ℝ × ℝ := fun t ↦ (miLogistic c (-t), 0)
  have hη0 : η 0 = (x₀, 0) := by
    ext <;> simp only [η, miLogistic, neg_zero, zero_add, c]
    rw [Real.exp_log (div_pos (sub_pos.mpr hx₀.2) hx₀.1)]
    field_simp [hx₀.1.ne']; ring
  have hηd : ∀ t : ℝ, HasDerivAt η (miV (η t)) t := fun t ↦ by
    have heq : miV (η t) = (-miLogistic c (-t) * (1 - miLogistic c (-t)) * -1, 0) := by
      simp only [η, miV_apply]; ext <;> simp
    rw [heq]
    exact ((miLogistic_hasDerivAt c (-t)).comp t (hasDerivAt_neg t)).prodMk
      (hasDerivAt_const t (0 : ℝ))
  have hη_ω := mi_omega_twoSided hγ hγ_mem hp₀ hη0 hηd
  have h0_mem : ((0 : ℝ), 0) ∈ _root_.ODE.omegaLimitSet γ :=
    (_root_.ODE.isClosed_omegaLimitSet γ).mem_of_tendsto
      (((miLogistic_tendsto_atTop c).comp tendsto_neg_atBot_atTop).prodMk_nhds tendsto_const_nhds)
      (Eventually.of_forall hη_ω)
  have h1_mem : ((1 : ℝ), 0) ∈ _root_.ODE.omegaLimitSet γ :=
    (_root_.ODE.isClosed_omegaLimitSet γ).mem_of_tendsto
      (((miLogistic_tendsto_atBot c).comp tendsto_neg_atTop_atBot).prodMk_nhds tendsto_const_nhds)
      (Eventually.of_forall hη_ω)
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · exact h0_mem
  · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
    · exact h1_mem
    · obtain ⟨t, ht⟩ := miLogistic_surj c ⟨hx_pos, hx_lt⟩
      simpa [η, ht] using hη_ω (-t)

private lemma mi_edge2_sweep {γ : ℝ → ℝ × ℝ}
    (hγ : PaperLib.ODE.IsTwoSidedODESol miV Set.univ (0.4, 0.3) γ)
    (hγ_mem : ∀ t : ℝ, γ t ∈ miSimplex)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hp₀ : (x₀, 1 - x₀) ∈ _root_.ODE.omegaLimitSet γ) :
    ∀ x ∈ Icc (0 : ℝ) 1, (x, 1 - x) ∈ _root_.ODE.omegaLimitSet γ := by
  let c := Real.log ((1 - x₀) / x₀)
  let η : ℝ → ℝ × ℝ := fun t ↦ (miLogistic c t, 1 - miLogistic c t)
  have hη0 : η 0 = (x₀, 1 - x₀) := by
    have hv : miLogistic c 0 = x₀ := by
      simp only [miLogistic, zero_add, c]
      rw [Real.exp_log (div_pos (sub_pos.mpr hx₀.2) hx₀.1)]
      field_simp [hx₀.1.ne']; ring
    simp [η, hv]
  have hηd : ∀ t : ℝ, HasDerivAt η (miV (η t)) t := fun t ↦ by
    have hd1 := miLogistic_hasDerivAt c t
    have hd2 := (hasDerivAt_const t (1 : ℝ)).sub hd1
    have heq : miV (η t) = (-miLogistic c t * (1 - miLogistic c t),
        0 - -miLogistic c t * (1 - miLogistic c t)) := by
      simp only [η, miV_apply]; ext <;> simp
    rw [heq]
    exact hd1.prodMk hd2
  have hη_ω := mi_omega_twoSided hγ hγ_mem hp₀ hη0 hηd
  have h0_mem : ((0 : ℝ), 1) ∈ _root_.ODE.omegaLimitSet γ := by
    have hlim : Tendsto η atTop (𝓝 (0, 1)) := by
      simpa [η] using (miLogistic_tendsto_atTop c).prodMk_nhds
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (miLogistic_tendsto_atTop c))
    exact (_root_.ODE.isClosed_omegaLimitSet γ).mem_of_tendsto hlim (Eventually.of_forall hη_ω)
  have h1_mem : ((1 : ℝ), 0) ∈ _root_.ODE.omegaLimitSet γ := by
    have hlim : Tendsto η atBot (𝓝 (1, 0)) := by
      simpa [η] using (miLogistic_tendsto_atBot c).prodMk_nhds
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (miLogistic_tendsto_atBot c))
    exact (_root_.ODE.isClosed_omegaLimitSet γ).mem_of_tendsto hlim (Eventually.of_forall hη_ω)
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simpa using h0_mem
  · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
    · simpa using h1_mem
    · obtain ⟨t, ht⟩ := miLogistic_surj c ⟨hx_pos, hx_lt⟩
      simpa [η, ht] using hη_ω t

private lemma miBdry2_subset_omegaLimitSet {γ : ℝ → ℝ × ℝ}
    (hγ : PaperLib.ODE.IsTwoSidedODESol miV Set.univ (0.4, 0.3) γ)
    (hγ_mem : ∀ t : ℝ, γ t ∈ miSimplex)
    (hemp : _root_.ODE.omegaLimitSet γ ∩ miSimplex = ∅) :
    miClosure \ miSimplex ⊆ _root_.ODE.omegaLimitSet γ := by
  obtain ⟨⟨p, hp_ω⟩, -, -, hω_sub, -⟩ := PaperLib.ODE.omegaLimitSet_isCompact_isConnected_invariant
    isCompact_miClosure contDiff_miV.continuous.continuousOn
    (fun t _ ↦ ⟨(hγ_mem t).1.le, (hγ_mem t).2.1.le, (hγ_mem t).2.2.le⟩)
    (fun t _ ↦ (hγ.hasDerivAt t).hasDerivWithinAt)
  have hp_not : p ∉ miSimplex := fun h ↦ by
    have : p ∈ _root_.ODE.omegaLimitSet γ ∩ miSimplex := ⟨hp_ω, h⟩
    rw [hemp] at this; exact this
  have hp_cl : p ∈ miClosure := hω_sub hp_ω
  have hY_to_Z : (0, 1) ∈ _root_.ODE.omegaLimitSet γ → (0, 0) ∈ _root_.ODE.omegaLimitSet γ :=
    fun hY ↦ mi_edge0_sweep hγ hγ_mem (by norm_num) (mi_vertex_Y_to_edge0 hγ hγ_mem hY) 0
      ⟨le_rfl, zero_le_one⟩
  have hX_to_Y : (1, 0) ∈ _root_.ODE.omegaLimitSet γ → (0, 1) ∈ _root_.ODE.omegaLimitSet γ :=
    fun hX ↦ by
      simpa using mi_edge2_sweep hγ hγ_mem (x₀ := 3 / 4) (by norm_num)
        (by simpa [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] using
          mi_vertex_X_to_edge2 hγ hγ_mem hX)
        0 ⟨le_rfl, zero_le_one⟩
  have hZ_mem : (0, 0) ∈ _root_.ODE.omegaLimitSet γ := by
    have hcase : p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = 1 := by
      by_contra hnot
      push Not at hnot
      exact hp_not ⟨lt_of_le_of_ne hp_cl.1 hnot.1.symm, lt_of_le_of_ne hp_cl.2.1 hnot.2.1.symm,
        lt_of_le_of_ne hp_cl.2.2 hnot.2.2⟩
    rcases hcase with hx0 | hy0 | hs1
    · have hp_eq : p = (0, p.2) := Prod.ext hx0 rfl
      rw [hp_eq] at hp_ω
      rcases eq_or_lt_of_le hp_cl.2.1 with hy | hy_pos
      · simpa [← hy] using hp_ω
      · have hy_le : p.2 ≤ 1 := by linarith [hp_cl.2.2, hx0]
        rcases eq_or_lt_of_le hy_le with hy1 | hy_lt
        · exact hY_to_Z (by simpa [hy1] using hp_ω)
        · exact mi_edge0_sweep hγ hγ_mem ⟨hy_pos, hy_lt⟩ hp_ω 0 ⟨le_rfl, zero_le_one⟩
    · have hp_eq : p = (p.1, 0) := Prod.ext rfl hy0
      rw [hp_eq] at hp_ω
      rcases eq_or_lt_of_le hp_cl.1 with hx | hx_pos
      · simpa [← hx] using hp_ω
      · have hx_le : p.1 ≤ 1 := by linarith [hp_cl.2.2, hy0]
        rcases eq_or_lt_of_le hx_le with hx1 | hx_lt
        · exact hY_to_Z (hX_to_Y (by simpa [hx1] using hp_ω))
        · exact mi_edge1_sweep hγ hγ_mem ⟨hx_pos, hx_lt⟩ hp_ω 0 ⟨le_rfl, zero_le_one⟩
    · have hp_eq : p = (p.1, 1 - p.1) := Prod.ext rfl (by linarith)
      rw [hp_eq] at hp_ω
      rcases eq_or_lt_of_le hp_cl.1 with hx | hx_pos
      · exact hY_to_Z (by simpa [← hx] using hp_ω)
      · have hx_le : p.1 ≤ 1 := by linarith [hp_cl.2.1, hs1]
        rcases eq_or_lt_of_le hx_le with hx1 | hx_lt
        · exact hY_to_Z (hX_to_Y (by simpa [hx1] using hp_ω))
        · exact hY_to_Z (by
            simpa using mi_edge2_sweep hγ hγ_mem ⟨hx_pos, hx_lt⟩ hp_ω 0 ⟨le_rfl, zero_le_one⟩)
  have hE1 := mi_edge1_sweep hγ hγ_mem (by norm_num) (mi_vertex_Z_to_edge1 hγ hγ_mem hZ_mem)
  have hX_mem : (1, 0) ∈ _root_.ODE.omegaLimitSet γ := hE1 1 ⟨zero_le_one, le_rfl⟩
  have hE2 := mi_edge2_sweep hγ hγ_mem (x₀ := 3 / 4) (by norm_num)
    (by simpa [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] using
      mi_vertex_X_to_edge2 hγ hγ_mem hX_mem)
  have hY_mem : (0, 1) ∈ _root_.ODE.omegaLimitSet γ := by simpa using hE2 0 ⟨le_rfl, zero_le_one⟩
  have hE0 := mi_edge0_sweep hγ hγ_mem (by norm_num) (mi_vertex_Y_to_edge0 hγ hγ_mem hY_mem)
  intro q hq
  rcases hq with ⟨hq_cl, hq_not⟩
  have hcase : q.1 = 0 ∨ q.2 = 0 ∨ q.1 + q.2 = 1 := by
    by_contra hnot; push Not at hnot
    exact hq_not ⟨lt_of_le_of_ne hq_cl.1 hnot.1.symm, lt_of_le_of_ne hq_cl.2.1 hnot.2.1.symm,
      lt_of_le_of_ne hq_cl.2.2 hnot.2.2⟩
  rcases hcase with hx0 | hy0 | hs1
  · have hq_eq : q = (0, q.2) := Prod.ext hx0 rfl
    rw [hq_eq]; exact hE0 q.2 ⟨hq_cl.2.1, by linarith [hq_cl.2.2, hx0]⟩
  · have hq_eq : q = (q.1, 0) := Prod.ext rfl hy0
    rw [hq_eq]; exact hE1 q.1 ⟨hq_cl.1, by linarith [hq_cl.2.2, hy0]⟩
  · have hq_eq : q = (q.1, 1 - q.1) := Prod.ext rfl (by linarith)
    rw [hq_eq]; exact hE2 q.1 ⟨hq_cl.1, by linarith [hq_cl.2.1, hs1]⟩

/-! ### Exported 3D Omega-Limit Set Identity -/

/-- Unconditional characterization of the omega-limit set of the trajectory of the modified Ivanova
network starting at `x₀ = (0.4, 0.3, 0.3)`: `ω(x₀) = ∂𝒮_{x₀} = cl(𝒮_{x₀}) \ 𝒮_{x₀}`. -/
theorem modifiedIvanova_omegaLimitSet_eq_aux
    {drift : (Fin 3 → ℝ) → Fin 3 → ℝ} {x₀ : Fin 3 → ℝ}
    (hdrift : ∀ z, drift z =
      ![-z 0 * z 1 + z 0 * z 2 + z 0 ^ 2 * z 1 * z 2,
        z 0 * z 1 - z 1 * z 2,
        z 1 * z 2 - z 0 * z 2 - z 0 ^ 2 * z 1 * z 2])
    (hx₀ : x₀ = ![0.4, 0.3, 0.3])
    {x : ℝ → Fin 3 → ℝ} (hx : IsGlobalForwardTrajectory drift x₀ x) :
    omegaLimitSet x =
      {z : Fin 3 → ℝ | (∀ i, 0 ≤ z i) ∧ z 0 + z 1 + z 2 = 1} \
      {z : Fin 3 → ℝ | (∀ i, 0 < z i) ∧ z 0 + z 1 + z 2 = 1} := by
  let miDrift : (Fin 3 → ℝ) → Fin 3 → ℝ := fun z ↦
    ![-z 0 * z 1 + z 0 * z 2 + z 0 ^ 2 * z 1 * z 2,
      z 0 * z 1 - z 1 * z 2,
      z 1 * z 2 - z 0 * z 2 - z 0 ^ 2 * z 1 * z 2]
  let miX0 : Fin 3 → ℝ := ![0.4, 0.3, 0.3]
  have hdrift_fun : drift = miDrift := funext hdrift
  rw [hdrift_fun, hx₀] at hx
  obtain ⟨γ, hγ_two, hγ_mem, -, hemp, hγ_eq⟩ := mi_planar_orbit_and_omega_disjoint
  have hbdry := miBdry2_subset_omegaLimitSet hγ_two hγ_mem hemp
  have hsum : ∀ t ≥ 0, x t 0 + x t 1 + x t 2 = 1 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [hx.1]; simp; norm_num
    · have h0 : x 0 0 + x 0 1 + x 0 2 = 1 := by rw [hx.1]; simp; norm_num
      let s : ℝ → ℝ := fun r ↦ x r 0 + x r 1 + x r 2
      have hsc : ContinuousOn s (Icc 0 t) :=
        ((continuous_apply 0).comp_continuousOn (hx.2.continuousOn.mono Icc_subset_Ici_self)).add
          ((continuous_apply 1).comp_continuousOn
            (hx.2.continuousOn.mono Icc_subset_Ici_self)) |>.add
          ((continuous_apply 2).comp_continuousOn (hx.2.continuousOn.mono Icc_subset_Ici_self))
      have hsd : ∀ r ∈ Ioo 0 t, HasDerivAt s 0 r := fun r hr ↦ by
        have hd := hx.hasDerivAt hr.1
        have hp : ∀ i : Fin 3, HasDerivAt (fun u ↦ x u i) (miDrift (x r) i) r := fun i ↦ by
          simpa [Function.comp_def] using
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt
              (x := x r)).comp_hasDerivAt r hd
        convert ((hp 0).add (hp 1)).add (hp 2) using 1
        dsimp [miDrift]; ring
      have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hsc
        (fun r hr ↦ (hsd r (by simpa [interior_Icc] using hr)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
      have ha := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hsc
        (fun r hr ↦ (hsd r (by simpa [interior_Icc] using hr)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
      have heq := le_antisymm (ha (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht)
        (hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht)
      exact heq.trans h0
  ext z; constructor
  · intro hz
    rw [mem_omegaLimitSet_iff_exists_seq] at hz
    obtain ⟨hz_nn, tseq, ht_top, ht_lim⟩ := hz
    obtain ⟨M, hM⟩ := eventually_atTop.mp (ht_top.eventually (eventually_ge_atTop (0 : ℝ)))
    have hz_sum : z 0 + z 1 + z 2 = 1 := by
      have hlim_sum : Tendsto (fun k ↦ x (tseq k) 0 + x (tseq k) 1 + x (tseq k) 2) atTop
          (𝓝 (z 0 + z 1 + z 2)) :=
        (((continuous_apply 0).continuousAt.tendsto.comp ht_lim).add
          ((continuous_apply 1).continuousAt.tendsto.comp ht_lim)).add
          ((continuous_apply 2).continuousAt.tendsto.comp ht_lim)
      exact tendsto_nhds_unique hlim_sum
        (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M, fun k hk ↦ (hsum _ (hM k hk)).symm⟩))
    have hγ_lim : Tendsto (fun k ↦ γ (tseq k)) atTop (𝓝 (z 0, z 1)) := by
      have hxy : Tendsto (fun k ↦ (x (tseq k) 0, x (tseq k) 1)) atTop (𝓝 (z 0, z 1)) :=
        ((continuous_apply 0).continuousAt.tendsto.comp ht_lim).prodMk_nhds
          ((continuous_apply 1).continuousAt.tendsto.comp ht_lim)
      exact hxy.congr' (eventually_atTop.mpr ⟨M, fun k hk ↦ hγ_eq x hx _ (hM k hk)⟩)
    have hz_ω2 : (z 0, z 1) ∈ _root_.ODE.omegaLimitSet γ :=
      _root_.ODE.mem_omegaLimitSet_iff_exists_seq.mpr ⟨tseq, ht_top, hγ_lim⟩
    refine ⟨⟨hz_nn, hz_sum⟩, fun ⟨hz_pos, _⟩ ↦ ?_⟩
    have hz_sim : (z 0, z 1) ∈ miSimplex := ⟨hz_pos 0, hz_pos 1, by linarith [hz_pos 2]⟩
    have : (z 0, z 1) ∈ _root_.ODE.omegaLimitSet γ ∩ miSimplex := ⟨hz_ω2, hz_sim⟩
    rw [hemp] at this; exact this
  · rintro ⟨⟨hz_nn, hz_sum⟩, hz_not⟩
    have hp_cl : (z 0, z 1) ∈ miClosure := ⟨hz_nn 0, hz_nn 1, by linarith [hz_nn 2]⟩
    have hp_not : (z 0, z 1) ∉ miSimplex := fun h ↦ hz_not ⟨fun i ↦ by
      fin_cases i <;> dsimp <;> [exact h.1; exact h.2.1; linarith [h.2.2, hz_sum]], hz_sum⟩
    have hp_ω2 : (z 0, z 1) ∈ _root_.ODE.omegaLimitSet γ := hbdry ⟨hp_cl, hp_not⟩
    rw [_root_.ODE.mem_omegaLimitSet_iff_exists_seq] at hp_ω2
    obtain ⟨tseq, ht_top, ht_lim⟩ := hp_ω2
    rw [mem_omegaLimitSet_iff_exists_seq]
    refine ⟨hz_nn, tseq, ht_top, ?_⟩
    obtain ⟨M, hM⟩ := eventually_atTop.mp (ht_top.eventually (eventually_ge_atTop (0 : ℝ)))
    rw [tendsto_pi_nhds]
    intro i
    have h1 : Tendsto (fun k ↦ (γ (tseq k)).1) atTop (𝓝 (z 0)) :=
      continuous_fst.continuousAt.tendsto.comp ht_lim
    have h2 : Tendsto (fun k ↦ (γ (tseq k)).2) atTop (𝓝 (z 1)) :=
      continuous_snd.continuousAt.tendsto.comp ht_lim
    fin_cases i
    · exact h1.congr' (eventually_atTop.mpr ⟨M, fun k hk ↦
        congrArg Prod.fst (hγ_eq x hx _ (hM k hk)).symm⟩)
    · exact h2.congr' (eventually_atTop.mpr ⟨M, fun k hk ↦
        congrArg Prod.snd (hγ_eq x hx _ (hM k hk)).symm⟩)
    · have h3 : Tendsto (fun k ↦ 1 - (γ (tseq k)).1 - (γ (tseq k)).2) atTop (𝓝 (1 - z 0 - z 1)) :=
        (tendsto_const_nhds.sub h1).sub h2
      rw [show 1 - z 0 - z 1 = z 2 by linarith] at h3
      exact h3.congr' (eventually_atTop.mpr ⟨M, fun k hk ↦ by
        have hxy := hγ_eq x hx _ (hM k hk)
        have hs := hsum (tseq k) (hM k hk)
        have hf := congrArg Prod.fst hxy
        have hsn := congrArg Prod.snd hxy
        dsimp
        linarith⟩)

end ModifiedIvanovaLimitSetProof

end Papers.arxiv_2601_08801
