module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Wu, S. Lu, X. Dong, "A sharp upper bound
   on the number of spanning forests of regular graphs", arXiv:2610.05722v1,
   https://arxiv.org/abs/2610.05722v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05722.BlockedSeqCount
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Matching-Polynomial Excess Bound Over the Bethe Tree Limit

Formalization of the matching-polynomial excess bound over the Bethe tree limit from Tingzeng Wu,
Shuxin Lu, and Xiangshuai Dong, *A sharp upper bound on the number of spanning forests of regular
graphs* (`arXiv:2610.05722`), Section 2: for an $r$-regular graph $G$ on $n$ vertices ($r \ge 3$)
and $x > 2\sqrt{2(r - 1)}$,
$$
  0 \le \ln M_G(x) - n \ln \mathcal{A}_r(x)
    \le \sum_{C \in \mathcal{C}(G)} |C| \int_0^{q(x)} \frac{t^{|C| - 1}}{1 - t} \, \mathrm{d}t
    \le \frac{1}{1 - q(x)} \sum_{C \in \mathcal{C}(G)} q(x)^{|C|}.
$$

## Main declarations

- `Papers.«arxiv-2610.05722».log_modMatchingPoly_sub_card_mul_log_treeLimitA_bounds`:
  the two-sided cycle-series integral and geometric bounds on
  $\ln M_G(x) - |V| \ln \mathcal{A}_r(x)$.
- `Papers.«arxiv-2610.05722».matchingExcess_top_fin_four`:
  concrete non-vacuity witness on $K_4$ (`⊤ : SimpleGraph (Fin 4)`) at `r = 3`, `x = 5`.

## Source correspondence

`arXiv:2610.05722`
(`A_sharp_upper_bound_on_the_number_of_spanning_forests_of_regular_graphs.tex`,
`arXiv:2610.05722`), Section 2:
- lines 1062–1142 (`\label{lemma:matching-excess}`, `\label{eq:matching-excess}`,
  `\label{eq:matching-log-derivative}`, `\label{eq:tree-log-derivative}`):
  `Papers.«arxiv-2610.05722».log_modMatchingPoly_sub_card_mul_log_treeLimitA_bounds`.

-/

public section

namespace Papers.arxiv_2610_05722

open SimpleGraph
open scoped Finset Interval

section MatchingExcess

private lemma modMatchingPoly_pos_of_isRegular {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 3 ≤ r) (hreg : G.IsRegularOfDegree r) {x : ℝ}
    (hx : spectralDomainConst r < x) : 0 < modMatchingPoly G x :=
  modMatchingPoly_pos_of_maxDegree_le hr hx
    (maxDegree_le_of_forall_degree_le G r fun v ↦ (hreg.degree_eq v).le)

private lemma hasDerivAt_log_modMatchingPoly {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 3 ≤ r)
    (hreg : G.IsRegularOfDegree r) {x : ℝ} (hx : spectralDomainConst r < x) :
    HasDerivAt (fun s : ℝ ↦ Real.log (modMatchingPoly G s))
      (∑ v : V, cavityRootG G v x) x := by
  classical
  have hpos := modMatchingPoly_pos_of_isRegular G hr hreg hx
  have hlog := (hasDerivAt_modMatchingPoly G x).log hpos.ne'
  have hsum : (∑ v : V, modMatchingPoly (G.induce {w : V | w ≠ v}) x) / modMatchingPoly G x =
      ∑ v : V, cavityRootG G v x := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun v _ ↦ (cavityRootG_eq_modMatchingPoly_div G v hr hreg hx).symm
  exact hsum ▸ hlog

private lemma continuousOn_cavityY {z : ℕ} (hz : 3 ≤ z) {x : ℝ}
    (hx : spectralDomainConst z < x) : ContinuousOn (cavityY z) (Set.Ici x) := fun _ hs ↦
  (hasDerivAt_cavityY hz (lt_of_lt_of_le hx hs)).continuousAt.continuousWithinAt

private lemma continuousOn_cavityQ {z : ℕ} (hz : 3 ≤ z) {x : ℝ}
    (hx : spectralDomainConst z < x) : ContinuousOn (cavityQ z) (Set.Ici x) := fun _ hs ↦
  (hasDerivAt_cavityQ hz (lt_of_lt_of_le hx hs)).continuousAt.continuousWithinAt

private lemma continuousOn_cavityG {z : ℕ} (hz : 3 ≤ z) {x : ℝ}
    (hx : spectralDomainConst z < x) : ContinuousOn (cavityG z) (Set.Ici x) := by
  have heq : cavityG z = fun s ↦ cavityY z s / ((cavityY z s) ^ 2 - 2) :=
    funext fun s ↦ cavityG_def z s
  rw [heq]
  exact (continuousOn_cavityY hz hx).div
    (((continuousOn_cavityY hz hx).pow 2).sub continuousOn_const)
    fun s hs ↦ (cavityY_sq_sub_two_pos hz (lt_of_lt_of_le hx hs)).ne'

private lemma continuousOn_cavityQ_deriv {z : ℕ} (hz : 3 ≤ z) {x : ℝ}
    (hx : spectralDomainConst z < x) :
    ContinuousOn (fun s : ℝ ↦ -4 / ((cavityY z s) ^ 3 * (1 - ((z : ℝ) - 1) * cavityQ z s)))
      (Set.Ici x) := by
  refine ContinuousOn.div continuousOn_const ?_ fun s hs ↦ ?_
  · exact ((continuousOn_cavityY hz hx).pow 3).mul
      (continuousOn_const.sub (continuousOn_const.mul (continuousOn_cavityQ hz hx)))
  · have hlt := lt_of_lt_of_le hx hs
    have hy := cavityY_pos hz hlt
    have hden := sub_pos.mpr (mul_cavityQ_lt_one hz hlt)
    exact mul_ne_zero (pow_ne_zero 3 hy.ne') hden.ne'

private lemma antitoneOn_cavityQ {z : ℕ} (hz : 3 ≤ z) {x : ℝ} (hx : spectralDomainConst z < x) :
    AntitoneOn (cavityQ z) (Set.Ici x) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici x) (continuousOn_cavityQ hz hx) ?_ ?_
  · intro s hs
    have hsx : x < s := by simpa [interior_Ici] using hs
    exact (hasDerivAt_cavityQ hz (hx.trans hsx)).differentiableAt.differentiableWithinAt
  · intro s hs
    have hsx : x < s := by simpa [interior_Ici] using hs
    have hlt := hx.trans hsx
    rw [(hasDerivAt_cavityQ hz hlt).deriv]
    have hy := cavityY_pos hz hlt
    have hden := sub_pos.mpr (mul_cavityQ_lt_one hz hlt)
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg (pow_nonneg hy.le 3) hden.le)

private lemma cavityQ_le_of_le {z : ℕ} (hz : 3 ≤ z) {x s : ℝ} (hx : spectralDomainConst z < x)
    (hxs : x ≤ s) : cavityQ z s ≤ cavityQ z x :=
  (antitoneOn_cavityQ hz hx) (le_rfl : x ∈ Set.Ici x) hxs hxs

private lemma cavity_change_var_integrand {r : ℕ} (hr : 3 ≤ r) {s : ℝ}
    (hs : spectralDomainConst r < s) (L : ℕ) (hL : 3 ≤ L) :
    cavityY r s * (cavityG r s) ^ 2 *
        (2 * (L : ℝ) * (cavityQ r s) ^ L *
          ((1 - cavityQ r s) / (1 - ((r : ℝ) - 1) * cavityQ r s))) =
      -((L : ℝ) * (cavityQ r s) ^ (L - 1) / (1 - cavityQ r s) *
        (-4 / ((cavityY r s) ^ 3 * (1 - ((r : ℝ) - 1) * cavityQ r s)))) := by
  have hy := cavityY_pos hr hs
  have hy2 := cavityY_sq_sub_two_pos hr hs
  have h1q : 1 - cavityQ r s ≠ 0 := (sub_pos.mpr (cavityQ_lt_one hr hs)).ne'
  have h1rq : 1 - ((r : ℝ) - 1) * cavityQ r s ≠ 0 := (sub_pos.mpr (mul_cavityQ_lt_one hr hs)).ne'
  have hpow : (cavityQ r s) ^ L = (cavityQ r s) ^ (L - 1) * cavityQ r s := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ L)]
  have h1q_eq : 1 - cavityQ r s = ((cavityY r s) ^ 2 - 2) / (cavityY r s) ^ 2 := by
    rw [cavityQ_def]; field_simp [hy.ne']
  have hg_eq : cavityG r s = 1 / (cavityY r s * (1 - cavityQ r s)) := by
    rw [cavityG_def, h1q_eq]; field_simp [hy.ne', hy2.ne']
  rw [hpow, hg_eq, cavityQ_def]
  field_simp [hy.ne', h1q, h1rq]
  ring

private lemma tendsto_excess_atTop {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 3 ≤ r) (hreg : G.IsRegularOfDegree r) :
    Filter.Tendsto (fun B : ℝ ↦
        Real.log (modMatchingPoly G B) - (Fintype.card V : ℝ) * Real.log (treeLimitA r B))
      Filter.atTop (nhds 0) := by
  have hlogG : Filter.Tendsto (fun B : ℝ ↦ Real.log (modMatchingPoly G B / B ^ Fintype.card V))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_modMatchingPoly_div_pow_atTop G)
  have hlogA : Filter.Tendsto (fun B : ℝ ↦ Real.log (treeLimitA r B / B))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_treeLimitA_div_atTop hr)
  have hdiff : Filter.Tendsto (fun B : ℝ ↦
        Real.log (modMatchingPoly G B / B ^ Fintype.card V) -
          (Fintype.card V : ℝ) * Real.log (treeLimitA r B / B))
      Filter.atTop (nhds 0) := by
    simpa using hlogG.sub (tendsto_const_nhds.mul hlogA)
  have hev : (fun B : ℝ ↦ Real.log (modMatchingPoly G B / B ^ Fintype.card V) -
        (Fintype.card V : ℝ) * Real.log (treeLimitA r B / B)) =ᶠ[Filter.atTop]
      fun B : ℝ ↦
        Real.log (modMatchingPoly G B) - (Fintype.card V : ℝ) * Real.log (treeLimitA r B) := by
    refine ((Filter.eventually_gt_atTop (spectralDomainConst r)).and
      (Filter.eventually_gt_atTop (0 : ℝ))).mono fun B ⟨hB_sp, hB_pos⟩ ↦ ?_
    have hM := (modMatchingPoly_pos_of_isRegular G hr hreg hB_sp).ne'
    have hA := (treeLimitA_pos hr hB_sp).ne'
    have hBpow : B ^ Fintype.card V ≠ 0 := pow_ne_zero _ hB_pos.ne'
    dsimp only
    rw [Real.log_div hM hBpow, Real.log_pow, Real.log_div hA hB_pos.ne']
    ring
  exact hdiff.congr' hev

private lemma continuousOn_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {S : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert a' s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a' (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a' s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add (hf a' (Finset.mem_insert_self _ _))
      (intervalIntegrable_sum_aux _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_pow_aux (k : ℕ) (b : ℝ) :
    ∫ t in (0 : ℝ)..b, t ^ k = b ^ (k + 1) / ((k : ℝ) + 1) := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt (fun x : ℝ ↦ x ^ (k + 1) / ((k : ℝ) + 1)) (t ^ k) t := fun t _ ↦ by
    have h1 := (hasDerivAt_pow (k + 1) t).div_const ((k : ℝ) + 1)
    have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
    simpa [Nat.cast_add, mul_div_cancel_left₀ _ hk0] using h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_pow k).intervalIntegrable 0 b)]
  simp

/-- Two-sided cycle-series integral and geometric bounds on the matching-polynomial excess
`log M_G(x) - n * log \mathcal{A}_r(x)` for an `r`-regular graph `G` (`3 ≤ r`) on
`n = Fintype.card V` vertices and `x > 2√(2(r - 1))`. -/
theorem log_modMatchingPoly_sub_card_mul_log_treeLimitA_bounds {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 3 ≤ r)
    (hreg : G.IsRegularOfDegree r) {x : ℝ} (hx : spectralDomainConst r < x) :
    0 ≤ Real.log (modMatchingPoly G x) - (Fintype.card V : ℝ) * Real.log (treeLimitA r x) ∧
      Real.log (modMatchingPoly G x) - (Fintype.card V : ℝ) * Real.log (treeLimitA r x) ≤
        ∑ C ∈ G.allSimpleCycles,
          (C.length : ℝ) * ∫ t in (0 : ℝ)..cavityQ r x, t ^ (C.length - 1) / (1 - t) ∧
      ∑ C ∈ G.allSimpleCycles,
          (C.length : ℝ) * ∫ t in (0 : ℝ)..cavityQ r x, t ^ (C.length - 1) / (1 - t) ≤
        1 / (1 - cavityQ r x) * ∑ C ∈ G.allSimpleCycles, (cavityQ r x) ^ C.length := by
  classical
  let f : ℝ → ℝ := fun s ↦
    Real.log (modMatchingPoly G s) - (Fintype.card V : ℝ) * Real.log (treeLimitA r s)
  let qx := cavityQ r x
  have hqx_pos := cavityQ_pos hr hx
  have hqx_lt1 := cavityQ_lt_one hr hx
  have h1qx_pos : 0 < 1 - qx := sub_pos.mpr hqx_lt1
  have hf_sub : ∀ B : ℝ, x ≤ B →
      f x - f B = ∫ s in x..B, ∑ v : V, (cavityG r s - cavityRootG G v s) := by
    intro B hB
    have hderiv : ∀ s ∈ Set.uIcc x B,
        HasDerivAt f (∑ v : V, (cavityRootG G v s - cavityG r s)) s := fun s hs ↦ by
      have hsx : spectralDomainConst r < s :=
        lt_of_lt_of_le hx (by rw [Set.uIcc_of_le hB] at hs; exact hs.1)
      have hG := hasDerivAt_log_modMatchingPoly G hr hreg hsx
      have hA := (hasDerivAt_log_treeLimitA hr hsx).const_mul (Fintype.card V : ℝ)
      have heq : ∑ v : V, cavityRootG G v s - (Fintype.card V : ℝ) * cavityG r s =
          ∑ v : V, (cavityRootG G v s - cavityG r s) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact heq ▸ hG.sub hA
    have hcont_root : ∀ v : V, ContinuousOn (fun s ↦ cavityRootG G v s) (Set.uIcc x B) := by
      intro v s hs
      have hsx : spectralDomainConst r < s :=
        lt_of_lt_of_le hx (by rw [Set.uIcc_of_le hB] at hs; exact hs.1)
      have hev : (fun t ↦ cavityRootG G v t) =ᶠ[nhds s]
          fun t ↦ modMatchingPoly (G.induce {w : V | w ≠ v}) t / modMatchingPoly G t :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds hsx) fun t ht ↦
          cavityRootG_eq_modMatchingPoly_div G v hr hreg ht
      have hnum : ContinuousAt (fun t ↦ modMatchingPoly (G.induce {w : V | w ≠ v}) t) s :=
        (hasDerivAt_modMatchingPoly (G.induce {w : V | w ≠ v}) s).continuousAt
      have hden : ContinuousAt (modMatchingPoly G) s :=
        (hasDerivAt_modMatchingPoly G s).continuousAt
      have hca := (hnum.div hden (modMatchingPoly_pos_of_isRegular G hr hreg hsx).ne').congr
        hev.symm
      exact hca.continuousWithinAt
    have hcont_cG : ContinuousOn (cavityG r) (Set.uIcc x B) :=
      (continuousOn_cavityG hr hx).mono (by rw [Set.uIcc_of_le hB]; exact Set.Icc_subset_Ici_self)
    have hint : IntervalIntegrable
        (fun s ↦ ∑ v : V, (cavityRootG G v s - cavityG r s)) MeasureTheory.volume x B :=
      (continuousOn_sum_aux Finset.univ fun v _ ↦ (hcont_root v).sub hcont_cG).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hneg : ∫ s in x..B, ∑ v : V, (cavityG r s - cavityRootG G v s) =
        -(∫ s in x..B, ∑ v : V, (cavityRootG G v s - cavityG r s)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp
    rw [hneg, hftc]; ring
  have hB_nonneg : ∀ B : ℝ, x ≤ B → 0 ≤ f x - f B := fun B hB ↦ by
    rw [hf_sub B hB]
    refine intervalIntegral.integral_nonneg hB fun s hs ↦ Finset.sum_nonneg fun v _ ↦ ?_
    exact (cavityG_sub_cavityRootG_bounds G v hr hreg (lt_of_lt_of_le hx hs.1)).1
  have hcyc_cont : ∀ (L : ℕ), ContinuousOn (fun t : ℝ ↦ (L : ℝ) * t ^ (L - 1) / (1 - t))
      (Set.Icc 0 qx) := fun L ↦ by
    refine ContinuousOn.div (continuousOn_const.mul (continuousOn_pow _))
      (continuousOn_const.sub continuousOn_id) fun t ht ↦ ?_
    linarith [ht.2]
  have hB_upper : ∀ B : ℝ, x ≤ B →
      f x - f B ≤ ∑ C ∈ G.allSimpleCycles,
        (C.length : ℝ) * ∫ t in (0 : ℝ)..qx, t ^ (C.length - 1) / (1 - t) := by
    intro B hB
    rw [hf_sub B hB]
    let gC : SimpleCycle G → ℝ → ℝ := fun C s ↦
      cavityY r s * (cavityG r s) ^ 2 *
        (2 * (C.length : ℝ) * (cavityQ r s) ^ C.length *
          ((1 - cavityQ r s) / (1 - ((r : ℝ) - 1) * cavityQ r s)))
    have hgC_cont : ∀ C : SimpleCycle G, ContinuousOn (gC C) (Set.uIcc x B) := by
      intro C
      have hsub : Set.uIcc x B ⊆ Set.Ici x := by
        rw [Set.uIcc_of_le hB]; exact Set.Icc_subset_Ici_self
      refine (((continuousOn_cavityY hr hx).mono hsub).mul ?_).mul ?_
      · exact ((continuousOn_cavityG hr hx).mono hsub).pow 2
      · refine (continuousOn_const.mul
            (((continuousOn_cavityQ hr hx).mono hsub).pow C.length)).mul ?_
        refine ContinuousOn.div (continuousOn_const.sub ((continuousOn_cavityQ hr hx).mono hsub))
          (continuousOn_const.sub (continuousOn_const.mul ((continuousOn_cavityQ hr hx).mono hsub)))
          fun s hs ↦ (sub_pos.mpr (mul_cavityQ_lt_one hr (lt_of_lt_of_le hx (hsub hs)))).ne'
    have hgC_int : ∀ C ∈ G.allSimpleCycles, IntervalIntegrable (gC C) MeasureTheory.volume x B :=
      fun C _ ↦ (hgC_cont C).intervalIntegrable
    have hpt_le : ∀ s ∈ Set.uIcc x B,
        ∑ v : V, (cavityG r s - cavityRootG G v s) ≤ ∑ C ∈ G.allSimpleCycles, gC C s := by
      intro s hs
      have hsx : spectralDomainConst r < s :=
        lt_of_lt_of_le hx (by rw [Set.uIcc_of_le hB] at hs; exact hs.1)
      calc ∑ v : V, (cavityG r s - cavityRootG G v s)
          ≤ ∑ v : V, cavityY r s * (cavityG r s) ^ 2 *
              ∑ β ∈ blockedSeqs G v, (cavityQ r s) ^ β.length :=
            Finset.sum_le_sum fun v _ ↦ (cavityG_sub_cavityRootG_bounds G v hr hreg hsx).2
        _ = cavityY r s * (cavityG r s) ^ 2 *
              ∑ v : V, ∑ β ∈ blockedSeqs G v, (cavityQ r s) ^ β.length := by
            rw [← Finset.mul_sum]
        _ ≤ cavityY r s * (cavityG r s) ^ 2 *
              ∑ C ∈ G.allSimpleCycles,
                2 * (C.length : ℝ) * (cavityQ r s) ^ C.length *
                  ((1 - cavityQ r s) / (1 - ((r : ℝ) - 1) * cavityQ r s)) :=
            mul_le_mul_of_nonneg_left (sum_blockedSeqs_le_sum_cycles G hr hreg hsx)
              (mul_nonneg (cavityY_pos hr hsx).le (sq_nonneg _))
        _ = ∑ C ∈ G.allSimpleCycles, gC C s := by rw [Finset.mul_sum]
    have hcont_lhs : ContinuousOn (fun s ↦ ∑ v : V, (cavityG r s - cavityRootG G v s))
        (Set.uIcc x B) := by
      refine continuousOn_sum_aux Finset.univ fun v _ ↦ ?_
      have hsub : Set.uIcc x B ⊆ Set.Ici x := by
        rw [Set.uIcc_of_le hB]; exact Set.Icc_subset_Ici_self
      have hcG : ContinuousOn (cavityG r) (Set.uIcc x B) :=
        (continuousOn_cavityG hr hx).mono hsub
      have hcr : ContinuousOn (fun s ↦ cavityRootG G v s) (Set.uIcc x B) := fun s hs ↦ by
        have hsx : spectralDomainConst r < s := lt_of_lt_of_le hx (hsub hs)
        have hev : (fun t ↦ cavityRootG G v t) =ᶠ[nhds s]
            fun t ↦ modMatchingPoly (G.induce {w : V | w ≠ v}) t / modMatchingPoly G t :=
          Filter.Eventually.mono (isOpen_Ioi.mem_nhds hsx) fun t ht ↦
            cavityRootG_eq_modMatchingPoly_div G v hr hreg ht
        exact ((((hasDerivAt_modMatchingPoly (G.induce {w : V | w ≠ v}) s).continuousAt.div
          (hasDerivAt_modMatchingPoly G s).continuousAt
          (modMatchingPoly_pos_of_isRegular G hr hreg hsx).ne').congr
          hev.symm)).continuousWithinAt
      exact hcG.sub hcr
    have hint_lhs : IntervalIntegrable
        (fun s ↦ ∑ v : V, (cavityG r s - cavityRootG G v s)) MeasureTheory.volume x B :=
      hcont_lhs.intervalIntegrable
    have hint_rhs : IntervalIntegrable
        (fun s ↦ ∑ C ∈ G.allSimpleCycles, gC C s) MeasureTheory.volume x B :=
      intervalIntegrable_sum_aux G.allSimpleCycles hgC_int
    have hmono := intervalIntegral.integral_mono_on hB hint_lhs hint_rhs (fun s hs ↦ hpt_le s (by
      rw [Set.uIcc_of_le hB]; exact hs))
    rw [integral_finset_sum_aux G.allSimpleCycles hgC_int] at hmono
    refine hmono.trans (Finset.sum_le_sum fun C _ ↦ ?_)
    let q' : ℝ → ℝ := fun s ↦ -4 / ((cavityY r s) ^ 3 * (1 - ((r : ℝ) - 1) * cavityQ r s))
    let integrand : ℝ → ℝ := fun t ↦ (C.length : ℝ) * t ^ (C.length - 1) / (1 - t)
    have hsub : Set.uIcc x B ⊆ Set.Ici x := by
      rw [Set.uIcc_of_le hB]; exact Set.Icc_subset_Ici_self
    have himg : cavityQ r '' Set.uIcc x B ⊆ Set.Icc 0 qx := by
      rintro _ ⟨s, hs, rfl⟩
      have hsx : x ≤ s := hsub hs
      exact ⟨(cavityQ_pos hr (lt_of_lt_of_le hx hsx)).le, cavityQ_le_of_le hr hx hsx⟩
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (fun s hs ↦ hasDerivAt_cavityQ hr (lt_of_lt_of_le hx (hsub hs)))
      ((continuousOn_cavityQ_deriv hr hx).mono hsub)
      ((hcyc_cont C.length).mono himg)
    have hcongr : ∫ s in x..B, gC C s = -∫ s in x..B, (integrand ∘ cavityQ r) s * q' s := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hsx : spectralDomainConst r < s := lt_of_lt_of_le hx (hsub hs)
      exact cavity_change_var_integrand hr hsx C.length C.three_le_length
    have hqb_pos : 0 ≤ cavityQ r B := (cavityQ_pos hr (lt_of_lt_of_le hx hB)).le
    have hqb_le : cavityQ r B ≤ qx := cavityQ_le_of_le hr hx hB
    have hinterval_le : ∫ t in cavityQ r B..qx, integrand t ≤ ∫ t in (0 : ℝ)..qx, integrand t := by
      refine intervalIntegral.integral_mono_interval hqb_pos hqb_le le_rfl ?_
        ((hcyc_cont C.length).intervalIntegrable_of_Icc hqx_pos.le)
      refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun t ht ↦ ?_)
      have h1t : 0 < 1 - t := by linarith [ht.2]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1.le _)) h1t.le
    calc ∫ s in x..B, gC C s
        = -∫ s in x..B, (integrand ∘ cavityQ r) s * q' s := hcongr
      _ = -(∫ t in qx..cavityQ r B, integrand t) := by rw [hcomp]
      _ = ∫ t in cavityQ r B..qx, integrand t := by rw [intervalIntegral.integral_symm, neg_neg]
      _ ≤ ∫ t in (0 : ℝ)..qx, integrand t := hinterval_le
      _ = (C.length : ℝ) * ∫ t in (0 : ℝ)..qx, t ^ (C.length - 1) / (1 - t) := by
          simp only [integrand, mul_div_assoc, intervalIntegral.integral_const_mul]
  have h1 : 0 ≤ f x := by
    have htend : Filter.Tendsto (fun B : ℝ ↦ f x - f B) Filter.atTop (nhds (f x - 0)) :=
      tendsto_const_nhds.sub (tendsto_excess_atTop G hr hreg)
    rw [sub_zero] at htend
    exact ge_of_tendsto htend (Filter.eventually_ge_atTop x |>.mono fun B hB ↦ hB_nonneg B hB)
  have h2 : f x ≤ ∑ C ∈ G.allSimpleCycles,
      (C.length : ℝ) * ∫ t in (0 : ℝ)..qx, t ^ (C.length - 1) / (1 - t) := by
    have htend : Filter.Tendsto (fun B : ℝ ↦ f x - f B) Filter.atTop (nhds (f x - 0)) :=
      tendsto_const_nhds.sub (tendsto_excess_atTop G hr hreg)
    rw [sub_zero] at htend
    exact le_of_tendsto htend (Filter.eventually_ge_atTop x |>.mono fun B hB ↦ hB_upper B hB)
  have h3 : ∑ C ∈ G.allSimpleCycles,
        (C.length : ℝ) * ∫ t in (0 : ℝ)..qx, t ^ (C.length - 1) / (1 - t) ≤
      1 / (1 - qx) * ∑ C ∈ G.allSimpleCycles, qx ^ C.length := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun C _ ↦ ?_
    have hL := C.three_le_length
    have hpow_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (C.length - 1))
        MeasureTheory.volume 0 qx := (continuous_pow (C.length - 1)).intervalIntegrable 0 qx
    have hint_div : IntervalIntegrable (fun t : ℝ ↦ t ^ (C.length - 1) / (1 - t))
        MeasureTheory.volume 0 qx := by
      have hc : ContinuousOn (fun t : ℝ ↦ t ^ (C.length - 1) / (1 - t)) (Set.Icc 0 qx) :=
        ContinuousOn.div (continuousOn_pow _) (continuousOn_const.sub continuousOn_id)
          fun t ht ↦ by linarith [ht.2]
      exact hc.intervalIntegrable_of_Icc hqx_pos.le
    have hle_pt : ∀ t ∈ Set.Icc (0 : ℝ) qx,
        t ^ (C.length - 1) / (1 - t) ≤ (1 / (1 - qx)) * t ^ (C.length - 1) := fun t ht ↦ by
      have h1t : 0 < 1 - t := by linarith [ht.2]
      rw [one_div, inv_mul_eq_div, div_le_div_iff₀ h1t h1qx_pos]
      exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) (pow_nonneg ht.1 _)
    have hmono := intervalIntegral.integral_mono_on hqx_pos.le hint_div
      (hpow_int.const_mul (1 / (1 - qx))) hle_pt
    rw [intervalIntegral.integral_const_mul, integral_pow_aux] at hmono
    have heval_pow : qx ^ (C.length - 1 + 1) / ((C.length - 1 : ℕ) + 1) =
        qx ^ C.length / (C.length : ℝ) := by
      have hL1 : C.length - 1 + 1 = C.length := Nat.sub_add_cancel (by omega)
      rw [hL1]; congr 1; exact_mod_cast hL1
    rw [heval_pow] at hmono
    have hL0 : (C.length : ℝ) ≠ 0 := by exact_mod_cast (by omega : C.length ≠ 0)
    calc (C.length : ℝ) * ∫ t in (0 : ℝ)..qx, t ^ (C.length - 1) / (1 - t)
        ≤ (C.length : ℝ) * (1 / (1 - qx) * (qx ^ C.length / (C.length : ℝ))) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = 1 / (1 - qx) * qx ^ C.length := by field_simp [hL0]
  exact ⟨h1, h2, h3⟩

/-- Concrete non-vacuity witness on `K_4 = (⊤ : SimpleGraph (Fin 4))` at `r = 3` and
`x = 5 > 2√4 = 4`. -/
theorem matchingExcess_top_fin_four :
    0 ≤ Real.log (modMatchingPoly (⊤ : SimpleGraph (Fin 4)) 5) -
          (Fintype.card (Fin 4) : ℝ) * Real.log (treeLimitA 3 5) ∧
      Real.log (modMatchingPoly (⊤ : SimpleGraph (Fin 4)) 5) -
          (Fintype.card (Fin 4) : ℝ) * Real.log (treeLimitA 3 5) ≤
        1 / (1 - cavityQ 3 5) *
          ∑ C ∈ (⊤ : SimpleGraph (Fin 4)).allSimpleCycles, (cavityQ 3 5) ^ C.length := by
  have hx : spectralDomainConst 3 < 5 := by
    rw [spectralDomainConst_def, Nat.cast_ofNat,
      show (2 * ((3 : ℝ) - 1) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hreg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree]; fin_cases v <;> decide
  obtain ⟨h1, h2, h3⟩ :=
    log_modMatchingPoly_sub_card_mul_log_treeLimitA_bounds (⊤ : SimpleGraph (Fin 4))
      (le_refl 3) hreg hx
  exact ⟨h1, h2.trans h3⟩

end MatchingExcess

end Papers.arxiv_2610_05722
