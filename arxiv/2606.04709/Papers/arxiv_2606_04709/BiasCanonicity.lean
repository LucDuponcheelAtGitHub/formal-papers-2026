module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "A Bias-Corrected Weighted
   Logistic Model for Gene Regulatory Networks: Functional Equivalence with the
   Product-of-Logistics and Comparison with Weighted-Sum Formulations", arXiv:2606.04709,
   https://arxiv.org/abs/2606.04709. Original paper copyright (c) 2026 Ismail Belgacem, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2606_04709.Formulation

import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Critical-Point Mismatch, Reference Limits, and Bias Canonicity (§2.5)

Formalization of Section 2.5 (`lem:critical_values`, `lem:limits`, `def:bcw_model`,
`prop:bias_canonicity`) of Ismail Belgacem, *A Bias-Corrected Weighted Logistic Model for Gene
Regulatory Networks: Functional Equivalence with the Product-of-Logistics and Comparison with
Weighted-Sum Formulations* (`arXiv:2606.04709`).

## Main declarations

- `RegulatoryNetwork.wgtReg_at_criticalPoint`,
  `RegulatoryNetwork.prodReg_eq_wgtReg_at_criticalPoint_iff`
- `RegulatoryNetwork.tendstoUniformlyOn_prodReg_nhdsGT_zero`,
  `RegulatoryNetwork.tendstoUniformlyOn_wgtReg_nhdsGT_zero`,
  `RegulatoryNetwork.tendsto_prodReg_of_tendsto_atTop`,
  `RegulatoryNetwork.tendsto_wgtReg_of_tendsto_atTop`,
  `RegulatoryNetwork.tendsto_prodReg_of_tendsto_atBot`,
  `RegulatoryNetwork.tendsto_wgtReg_of_tendsto_atBot`,
  `RegulatoryNetwork.non_joint_saturation_counterexample`
- `RegulatoryNetwork.bcwReg_eq_sigmoid_sub_log`, `RegulatoryNetwork.bcwReg_eq_one_div`,
  `RegulatoryNetwork.bcwReg_eq_exp_div`, `RegulatoryNetwork.bcwBias_of_inDegree_eq_one`,
  `RegulatoryNetwork.bcwReg_eq_wgtReg_of_inDegree_eq_one`,
  `RegulatoryNetwork.bcwReg_at_criticalPoint`, `RegulatoryNetwork.bcwReg_eq_shiftedWgtReg`
- `RegulatoryNetwork.shiftedWgtReg_eq_prodReg_at_criticalPoint_iff`,
  `RegulatoryNetwork.shiftedWgtVecField_canonicalEquilibrium_eq_zero_iff`,
  `RegulatoryNetwork.bcwBias_congr`

## Source correspondence

From `journal_paper.tex` (`arXiv:2606.04709`):

- Lemma 1 (`journal_paper.tex:724–740`): `RegulatoryNetwork.wgtReg_at_criticalPoint`,
  `RegulatoryNetwork.prodReg_eq_wgtReg_at_criticalPoint_iff`.
- Lemma 2 (`journal_paper.tex:742–782`): `RegulatoryNetwork.tendstoUniformlyOn_prodReg_nhdsGT_zero`,
  `RegulatoryNetwork.tendstoUniformlyOn_wgtReg_nhdsGT_zero`,
  `RegulatoryNetwork.tendsto_prodReg_of_tendsto_atTop`,
  `RegulatoryNetwork.tendsto_wgtReg_of_tendsto_atTop`,
  `RegulatoryNetwork.tendsto_prodReg_of_tendsto_atBot`,
  `RegulatoryNetwork.tendsto_wgtReg_of_tendsto_atBot`,
  `RegulatoryNetwork.non_joint_saturation_counterexample`.
- Definition 2, Eq. (14) (`journal_paper.tex:799–819`):
  `RegulatoryNetwork.bcwReg_eq_sigmoid_sub_log`,
  `RegulatoryNetwork.bcwReg_eq_one_div`, `RegulatoryNetwork.bcwReg_eq_exp_div`,
  `RegulatoryNetwork.bcwBias_of_inDegree_eq_one`,
  `RegulatoryNetwork.bcwReg_eq_wgtReg_of_inDegree_eq_one`,
  `RegulatoryNetwork.bcwReg_at_criticalPoint`.
- Proposition 2, Eq. (15)–(16) (`journal_paper.tex:834–905`):
  `RegulatoryNetwork.shiftedWgtReg_eq_prodReg_at_criticalPoint_iff`,
  `RegulatoryNetwork.shiftedWgtVecField_canonicalEquilibrium_eq_zero_iff`,
  `RegulatoryNetwork.bcwBias_congr`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2606_04709

namespace RegulatoryNetwork

section BcwCanonicity

variable {n : ℕ} (G : RegulatoryNetwork n)

/-- At any critical point of gene `i`, the unbiased weighted regulatory function equals `1 / 2`. -/
theorem wgtReg_at_criticalPoint {i : Fin n} {x : Fin n → ℝ} (hx : G.IsCriticalPointAt i x) :
    G.wgtReg i x = 1 / 2 := by
  rw [wgtReg_def, G.weightedSum_at_criticalPoint hx, mul_zero, Real.sigmoid_zero]; norm_num

/-- Critical-point mismatch: at a critical point of gene `i`, `f_i^{prod}(x) = f_i^{wgt}(x)` if
and only if `m_i = 1`. -/
theorem prodReg_eq_wgtReg_at_criticalPoint_iff {i : Fin n} {x : Fin n → ℝ}
    (hx : G.IsCriticalPointAt i x) :
    G.prodReg i x = G.wgtReg i x ↔ G.inDegree i = 1 := by
  rw [G.prodReg_at_criticalPoint hx, G.wgtReg_at_criticalPoint hx]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, pow_one]⟩
  rcases Nat.eq_zero_or_pos (G.inDegree i) with hm0 | hmpos
  · rw [hm0] at h; norm_num at h
  · rcases lt_trichotomy (G.inDegree i) 1 with hlt | heq | hgt
    · omega
    · exact heq
    · linarith [pow_lt_pow_right_of_lt_one₀ (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hgt]

private lemma sigmoid_mul_one_sub_le_quarter' (z : ℝ) :
    Real.sigmoid z * (1 - Real.sigmoid z) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (Real.sigmoid z - 1 / 2)]

private lemma abs_sigmoid_sub_le (a b : ℝ) :
    |Real.sigmoid a - Real.sigmoid b| ≤ |a - b| / 4 := by
  have hlip : LipschitzWith (1 / 4 : ℝ≥0) Real.sigmoid := by
    refine lipschitzWith_of_nnNorm_deriv_le differentiable_sigmoid fun z ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, congrFun Real.deriv_sigmoid z,
      abs_of_pos (mul_pos (Real.sigmoid_pos z) (sub_pos.mpr (Real.sigmoid_lt_one z)))]
    exact_mod_cast sigmoid_mul_one_sub_le_quarter' z
  simpa [Real.dist_eq, div_eq_inv_mul] using hlip.dist_le_mul a b

private lemma prod_sub_prod_abs_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf0 : ∀ j ∈ s, 0 ≤ f j) (hf1 : ∀ j ∈ s, f j ≤ 1)
    (hg0 : ∀ j ∈ s, 0 ≤ g j) (hg1 : ∀ j ∈ s, g j ≤ 1) :
    |(∏ j ∈ s, f j) - ∏ j ∈ s, g j| ≤ ∑ j ∈ s, |f j - g j| := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    simp only [Finset.prod_insert hat, Finset.sum_insert hat]
    have htf0 : 0 ≤ ∏ j ∈ t, f j :=
      Finset.prod_nonneg fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj)
    have htf1 : (∏ j ∈ t, f j) ≤ 1 := Finset.prod_le_one₀
      (fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj))
      fun j hj ↦ hf1 j (Finset.mem_insert_of_mem hj)
    have hga0 : 0 ≤ g a := hg0 a (Finset.mem_insert_self a t)
    have hga1 : g a ≤ 1 := hg1 a (Finset.mem_insert_self a t)
    have hih := ih (fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hf1 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hg0 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hg1 j (Finset.mem_insert_of_mem hj))
    calc |(f a * ∏ j ∈ t, f j) - g a * ∏ j ∈ t, g j|
        = |(f a - g a) * (∏ j ∈ t, f j) + g a * ((∏ j ∈ t, f j) - ∏ j ∈ t, g j)| := by ring_nf
      _ ≤ |(f a - g a) * (∏ j ∈ t, f j)| + |g a * ((∏ j ∈ t, f j) - ∏ j ∈ t, g j)| :=
          abs_add_le _ _
      _ = |f a - g a| * (∏ j ∈ t, f j) + g a * |(∏ j ∈ t, f j) - ∏ j ∈ t, g j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg htf0, abs_of_nonneg hga0]
      _ ≤ |f a - g a| * 1 + 1 * ∑ j ∈ t, |f j - g j| := by gcongr
      _ = |f a - g a| + ∑ j ∈ t, |f j - g j| := by ring

private lemma tendsto_finset_prod_nhds {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ j ∈ s, Tendsto (f j) l (𝓝 (g j))) :
    Tendsto (fun a ↦ ∏ j ∈ s, f j a) l (𝓝 (∏ j ∈ s, g j)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds (x := (1 : ℝ))
  | insert j₀ t hj₀ ih =>
    simp only [Finset.prod_insert hj₀]
    exact (hf j₀ (Finset.mem_insert_self j₀ t)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Low-steepness limit (product form): as `λ → 0⁺`, `f_i^{prod}` converges uniformly on every
compact set `K ⊆ ℝ^n` to `(1 / 2)^{m_i}`. -/
theorem tendstoUniformlyOn_prodReg_nhdsGT_zero {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (i : Fin n) :
    TendstoUniformlyOn (fun lam x ↦ (G.withSteepness lam).prodReg i x)
      (fun _ ↦ (1 / 2 : ℝ) ^ G.inDegree i) (𝓝[>] 0) K := by
  have hcont : Continuous fun x : Fin n → ℝ ↦ ∑ j ∈ G.regulators i, |x j - G.θ i j| := by fun_prop
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  let M : ℝ := max C 1
  have hMpos : 0 < M := by positivity
  have hMb : ∀ x ∈ K, ∑ j ∈ G.regulators i, |x j - G.θ i j| ≤ M := fun x hx ↦
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC x hx)).trans (le_max_left C 1)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 4 * ε / M by positivity)] with lam hlam x hx
  rw [Real.dist_eq, abs_sub_comm, (G.withSteepness lam).prodReg_eq_prod_sigmoid_sign i x]
  simp only [lam_withSteepness, w_withSteepness, θ_withSteepness, regulators_withSteepness]
  rw [show ((1 / 2 : ℝ) ^ G.inDegree i) = ∏ _j ∈ G.regulators i, (1 / 2 : ℝ) by
    rw [Finset.prod_const, inDegree_def]]
  have hstep := prod_sub_prod_abs_le (G.regulators i)
    (f := fun j ↦ Real.sigmoid (lam * (if 0 < G.w i j then 1 else -1) * (x j - G.θ i j)))
    (g := fun _ ↦ (1 / 2 : ℝ))
    (fun _ _ ↦ Real.sigmoid_nonneg _) (fun _ _ ↦ Real.sigmoid_le_one _)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
  have hsum : (∑ j ∈ G.regulators i,
      |Real.sigmoid (lam * (if 0 < G.w i j then 1 else -1) * (x j - G.θ i j)) - 1 / 2|) ≤
        lam * M / 4 := by
    calc ∑ j ∈ G.regulators i,
          |Real.sigmoid (lam * (if 0 < G.w i j then 1 else -1) * (x j - G.θ i j)) - 1 / 2|
        ≤ ∑ j ∈ G.regulators i,
            |lam * (if 0 < G.w i j then 1 else -1) * (x j - G.θ i j)| / 4 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [show (1 / 2 : ℝ) = Real.sigmoid 0 by rw [Real.sigmoid_zero]; norm_num]
          simpa using abs_sigmoid_sub_le
            (lam * (if 0 < G.w i j then 1 else -1) * (x j - G.θ i j)) 0
      _ = (lam / 4) * ∑ j ∈ G.regulators i, |x j - G.θ i j| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hsign : |(if 0 < G.w i j then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
          rw [abs_mul, abs_mul, abs_of_pos hlam.1, hsign, mul_one]; ring
      _ ≤ (lam / 4) * M := mul_le_mul_of_nonneg_left (hMb x hx) (div_nonneg hlam.1.le (by norm_num))
      _ = lam * M / 4 := by ring
  exact (hstep.trans hsum).trans_lt (by linarith [(lt_div_iff₀ hMpos).mp hlam.2])

/-- Low-steepness limit (unbiased weighted form): as `λ → 0⁺`, `f_i^{wgt}` converges uniformly on
every compact set `K ⊆ ℝ^n` to `1 / 2`. -/
theorem tendstoUniformlyOn_wgtReg_nhdsGT_zero {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (i : Fin n) :
    TendstoUniformlyOn (fun lam x ↦ (G.withSteepness lam).wgtReg i x)
      (fun _ ↦ (1 / 2 : ℝ)) (𝓝[>] 0) K := by
  have hcont : Continuous fun x : Fin n → ℝ ↦ |G.weightedSum i x| := by
    rw [funext (G.weightedSum_def i)]; fun_prop
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  let M : ℝ := max C 1
  have hMpos : 0 < M := by positivity
  have hMb : ∀ x ∈ K, |G.weightedSum i x| ≤ M := fun x hx ↦
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC x hx)).trans (le_max_left C 1)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 4 * ε / M by positivity)] with lam hlam x hx
  rw [Real.dist_eq, abs_sub_comm, wgtReg_def]
  simp only [lam_withSteepness, weightedSum_withSteepness]
  rw [show (1 / 2 : ℝ) = Real.sigmoid 0 by rw [Real.sigmoid_zero]; norm_num]
  have hstep := abs_sigmoid_sub_le (lam * G.weightedSum i x) 0
  rw [sub_zero, abs_mul, abs_of_pos hlam.1] at hstep
  exact (hstep.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hMb x hx) hlam.1.le) (by norm_num))).trans_lt
      (by linarith [(lt_div_iff₀ hMpos).mp hlam.2])

private lemma tendsto_sum_atTop_of_nonempty {α ι : Type*} {l : Filter α} {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ j ∈ s, Tendsto (f j) l atTop) :
    Tendsto (fun a ↦ ∑ j ∈ s, f j a) l atTop := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert j₀ t hj₀ ih =>
    simp only [Finset.sum_insert hj₀]
    rcases t.eq_empty_or_nonempty with rfl | hne
    · simpa using hf j₀ (Finset.mem_insert_self j₀ _)
    · exact (hf j₀ (Finset.mem_insert_self j₀ _)).atTop_add_atTop
        (ih hne fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_sum_atBot_of_nonempty {α ι : Type*} {l : Filter α} {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ j ∈ s, Tendsto (f j) l atBot) :
    Tendsto (fun a ↦ ∑ j ∈ s, f j a) l atBot := by
  have hsum := tendsto_sum_atTop_of_nonempty hs fun j hj ↦ tendsto_neg_atBot_atTop.comp (hf j hj)
  rw [show (fun a ↦ ∑ j ∈ s, f j a) = fun a ↦ -∑ j ∈ s, -f j a by
    ext a; simp [Finset.sum_neg_distrib]]
  exact tendsto_neg_atTop_atBot.comp hsum

/-- Joint positive saturation (product form): if `u_j = w_{ij} λ (x_j - θ_{ij})` tends to `+∞` for
every regulator `j` of gene `i`, then `f_i^{prod} → 1`. -/
theorem tendsto_prodReg_of_tendsto_atTop {α : Type*} {l : Filter α} {x : α → Fin n → ℝ}
    {i : Fin n}
    (hu : ∀ j ∈ G.regulators i, Tendsto (fun a ↦ G.scaledInput i j (x a)) l atTop) :
    Tendsto (fun a ↦ G.prodReg i (x a)) l (𝓝 1) := by
  have hfac : ∀ j ∈ G.regulators i,
      Tendsto (fun a ↦
        Real.sigmoid (G.lam * (if 0 < G.w i j then 1 else -1) * (x a j - G.θ i j))) l (𝓝 1) := by
    intro j hj
    rcases lt_or_gt_of_ne (G.mem_regulators_iff.mp hj) with hneg | hpos
    · have hif : (if 0 < G.w i j then (1 : ℝ) else -1) = -1 := by split_ifs <;> linarith
      refine Real.tendsto_sigmoid_atTop.comp
        (((hu j hj).atTop_mul_const (inv_pos.mpr (neg_pos.mpr hneg))).congr fun a ↦ ?_)
      rw [hif, scaledInput_apply]; field_simp [hneg.ne]
    · have hif : (if 0 < G.w i j then (1 : ℝ) else -1) = 1 := by split_ifs <;> linarith
      refine Real.tendsto_sigmoid_atTop.comp
        (((hu j hj).atTop_mul_const (inv_pos.mpr hpos)).congr fun a ↦ ?_)
      rw [hif, scaledInput_apply]; field_simp [hpos.ne']
  have hprod := tendsto_finset_prod_nhds (G.regulators i) hfac
  rw [Finset.prod_const_one] at hprod
  exact hprod.congr fun a ↦ (G.prodReg_eq_prod_sigmoid_sign i (x a)).symm

/-- Joint positive saturation (unbiased weighted form): if `m_i ≥ 1` and `u_j → +∞` for all
`j ∈ regulators i`, then `λ S_i → +∞` and `f_i^{wgt} → 1`. -/
theorem tendsto_wgtReg_of_tendsto_atTop {α : Type*} {l : Filter α} {x : α → Fin n → ℝ}
    {i : Fin n} (hm : 1 ≤ G.inDegree i)
    (hu : ∀ j ∈ G.regulators i, Tendsto (fun a ↦ G.scaledInput i j (x a)) l atTop) :
    Tendsto (fun a ↦ G.wgtReg i (x a)) l (𝓝 1) := by
  rw [inDegree_def] at hm
  refine (Real.tendsto_sigmoid_atTop.comp
    (tendsto_sum_atTop_of_nonempty (Finset.card_pos.mp (by omega)) hu)).congr fun a ↦ ?_
  simp only [Function.comp_apply, wgtReg_def, G.lam_mul_weightedSum_eq_sum_scaledInput i (x a)]

/-- Joint negative saturation (product form): if `m_i ≥ 1` and `u_j → -∞` for every regulator `j`
of gene `i`, then `f_i^{prod} → 0`. -/
theorem tendsto_prodReg_of_tendsto_atBot {α : Type*} {l : Filter α} {x : α → Fin n → ℝ}
    {i : Fin n} (hm : 1 ≤ G.inDegree i)
    (hu : ∀ j ∈ G.regulators i, Tendsto (fun a ↦ G.scaledInput i j (x a)) l atBot) :
    Tendsto (fun a ↦ G.prodReg i (x a)) l (𝓝 0) := by
  have hfac : ∀ j ∈ G.regulators i,
      Tendsto (fun a ↦
        Real.sigmoid (G.lam * (if 0 < G.w i j then 1 else -1) * (x a j - G.θ i j))) l (𝓝 0) := by
    intro j hj
    rcases lt_or_gt_of_ne (G.mem_regulators_iff.mp hj) with hneg | hpos
    · have hif : (if 0 < G.w i j then (1 : ℝ) else -1) = -1 := by split_ifs <;> linarith
      refine Real.tendsto_sigmoid_atBot.comp
        (((hu j hj).atBot_mul_const (inv_pos.mpr (neg_pos.mpr hneg))).congr fun a ↦ ?_)
      rw [hif, scaledInput_apply]; field_simp [hneg.ne]
    · have hif : (if 0 < G.w i j then (1 : ℝ) else -1) = 1 := by split_ifs <;> linarith
      refine Real.tendsto_sigmoid_atBot.comp
        (((hu j hj).atBot_mul_const (inv_pos.mpr hpos)).congr fun a ↦ ?_)
      rw [hif, scaledInput_apply]; field_simp [hpos.ne']
  have hprod := tendsto_finset_prod_nhds (G.regulators i) hfac
  rw [Finset.prod_const, ← inDegree_def, zero_pow (by omega)] at hprod
  exact hprod.congr fun a ↦ (G.prodReg_eq_prod_sigmoid_sign i (x a)).symm

/-- Joint negative saturation (unbiased weighted form): if `m_i ≥ 1` and `u_j → -∞` for all
`j ∈ regulators i`, then `λ S_i → -∞` and `f_i^{wgt} → 0`. -/
theorem tendsto_wgtReg_of_tendsto_atBot {α : Type*} {l : Filter α} {x : α → Fin n → ℝ}
    {i : Fin n} (hm : 1 ≤ G.inDegree i)
    (hu : ∀ j ∈ G.regulators i, Tendsto (fun a ↦ G.scaledInput i j (x a)) l atBot) :
    Tendsto (fun a ↦ G.wgtReg i (x a)) l (𝓝 0) := by
  rw [inDegree_def] at hm
  refine (Real.tendsto_sigmoid_atBot.comp
    (tendsto_sum_atBot_of_nonempty (Finset.card_pos.mp (by omega)) hu)).congr fun a ↦ ?_
  simp only [Function.comp_apply, wgtReg_def, G.lam_mul_weightedSum_eq_sum_scaledInput i (x a)]

/-- Necessity of the joint-saturation hypothesis: along a curve where one activator grows fast
while another regulator saturates negatively, `λ S_i → +∞` (so `wgtReg → 1` and `bcwReg → 1`)
even while `prodReg → 0`. -/
theorem non_joint_saturation_counterexample (hlam : 0 < G.lam) (hunit : G.IsUnitMagnitude)
    {i j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (hreg : G.regulators i = {j₁, j₂}) :
    let x : ℝ → Fin n → ℝ := fun t k ↦
      if k = j₁ then G.θ i j₁ + (if 0 < G.w i j₁ then 2 * t else -(2 * t))
      else if k = j₂ then G.θ i j₂ + (if 0 < G.w i j₂ then -t else t)
      else 0
    Tendsto (fun t ↦ G.lam * G.weightedSum i (x t)) atTop atTop ∧
      Tendsto (fun t ↦ G.wgtReg i (x t)) atTop (𝓝 1) ∧
      Tendsto (fun t ↦ G.bcwReg i (x t)) atTop (𝓝 1) ∧
      Tendsto (fun t ↦ G.prodReg i (x t)) atTop (𝓝 0) := by
  intro x
  have hj1 : j₁ ∈ G.regulators i := by rw [hreg]; simp
  have hj2 : j₂ ∈ G.regulators i := by rw [hreg]; simp
  have hw1 : G.w i j₁ = 1 ∨ G.w i j₁ = -1 :=
    (isUnitMagnitude_iff_eq_one_or_neg_one G).mp hunit i j₁ (G.mem_regulators_iff.mp hj1)
  have hw2 : G.w i j₂ = 1 ∨ G.w i j₂ = -1 :=
    (isUnitMagnitude_iff_eq_one_or_neg_one G).mp hunit i j₂ (G.mem_regulators_iff.mp hj2)
  have hu1 : ∀ t, G.scaledInput i j₁ (x t) = 2 * G.lam * t := fun t ↦ by
    simp only [scaledInput_apply, x, ↓reduceIte]
    rcases hw1 with h | h <;> rw [h] <;> norm_num <;> ring
  have hu2 : ∀ t, G.scaledInput i j₂ (x t) = -(G.lam * t) := fun t ↦ by
    simp only [scaledInput_apply, x, hne.symm, ↓reduceIte]
    rcases hw2 with h | h <;> rw [h] <;> norm_num
  have hS : ∀ t, G.lam * G.weightedSum i (x t) = G.lam * t := fun t ↦ by
    rw [G.lam_mul_weightedSum_eq_sum_scaledInput, hreg, Finset.sum_pair hne, hu1 t, hu2 t]; ring
  have hStop : Tendsto (fun t ↦ G.lam * G.weightedSum i (x t)) atTop atTop :=
    (tendsto_id.const_mul_atTop hlam).congr fun t ↦ (hS t).symm
  refine ⟨hStop, (Real.tendsto_sigmoid_atTop.comp hStop).congr fun t ↦ (G.wgtReg_def i (x t)).symm,
    ?_, ?_⟩
  · have harg : Tendsto (fun t ↦ G.lam * (G.weightedSum i (x t) + G.bcwBias i)) atTop atTop :=
      (hStop.atTop_add (tendsto_const_nhds (x := G.lam * G.bcwBias i))).congr fun t ↦ by
        rw [mul_add]
    exact (Real.tendsto_sigmoid_atTop.comp harg).congr fun t ↦ by
      rw [Function.comp_apply, G.bcwReg_def i (x t)]
  · have hfac1 : Tendsto (fun t ↦ Real.sigmoid (G.scaledInput i j₁ (x t))) atTop (𝓝 1) :=
      (Real.tendsto_sigmoid_atTop.comp
        (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * G.lam))).congr fun t ↦ by
        rw [Function.comp_apply, hu1 t]; rfl
    have hfac2 : Tendsto (fun t ↦ Real.sigmoid (G.scaledInput i j₂ (x t))) atTop (𝓝 0) :=
      (Real.tendsto_sigmoid_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hlam))).congr fun t ↦ by
        rw [Function.comp_apply, Function.comp_apply, hu2 t]; rfl
    have hprod : Tendsto (fun t ↦ G.prodReg i (x t)) atTop (𝓝 (1 * 0)) :=
      (hfac1.mul hfac2).congr fun t ↦ by
        rw [G.prodReg_eq_prod_sigmoid_scaledInput hunit i (x t), hreg, Finset.prod_pair hne]
    simpa using hprod

/-- For `λ ≠ 0`, `bcwReg` simplifies to `σ(λ S_i(x) - log(2^{m_i} - 1))`. -/
theorem bcwReg_eq_sigmoid_sub_log {i : Fin n} (hlam : G.lam ≠ 0) (x : Fin n → ℝ) :
    G.bcwReg i x =
      Real.sigmoid (G.lam * G.weightedSum i x - Real.log ((2 : ℝ) ^ G.inDegree i - 1)) := by
  rw [bcwReg_def, bcwBias_def, mul_add, mul_div_cancel₀ _ hlam, ← sub_eq_add_neg]

private lemma two_pow_sub_one_pos {m : ℕ} (hm : 1 ≤ m) : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by
  linarith [pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) hm]

/-- First compact rational-exponential form: for `m_i ≥ 1` and `λ ≠ 0`,
`f_i^{wgt,bc}(x) = 1 / (1 + (2^{m_i} - 1) exp (-λ S_i(x)))`. -/
theorem bcwReg_eq_one_div {i : Fin n} (hm : 1 ≤ G.inDegree i) (hlam : G.lam ≠ 0)
    (x : Fin n → ℝ) :
    G.bcwReg i x =
      1 / (1 + ((2 : ℝ) ^ G.inDegree i - 1) * Real.exp (-G.lam * G.weightedSum i x)) := by
  rw [G.bcwReg_eq_sigmoid_sub_log hlam x, Real.sigmoid_def, neg_sub, Real.exp_sub,
    Real.exp_log (two_pow_sub_one_pos hm), one_div]
  congr 2; rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]

/-- Second compact rational-exponential form: for `m_i ≥ 1` and `λ ≠ 0`,
`f_i^{wgt,bc}(x) = exp (λ S_i(x)) / ((2^{m_i} - 1) + exp (λ S_i(x)))`. -/
theorem bcwReg_eq_exp_div {i : Fin n} (hm : 1 ≤ G.inDegree i) (hlam : G.lam ≠ 0)
    (x : Fin n → ℝ) :
    G.bcwReg i x =
      Real.exp (G.lam * G.weightedSum i x) /
        (((2 : ℝ) ^ G.inDegree i - 1) + Real.exp (G.lam * G.weightedSum i x)) := by
  have hpos := two_pow_sub_one_pos hm
  have hexp : 0 < Real.exp (G.lam * G.weightedSum i x) := Real.exp_pos _
  rw [G.bcwReg_eq_one_div hm hlam x, show -G.lam * G.weightedSum i x =
    -(G.lam * G.weightedSum i x) by ring, Real.exp_neg]
  field_simp [hexp.ne', (add_pos hpos hexp).ne']; ring

/-- When `m_i = 1`, the combinatorial bias vanishes: `b_i = 0`. -/
theorem bcwBias_of_inDegree_eq_one {i : Fin n} (hm : G.inDegree i = 1) :
    G.bcwBias i = 0 := by rw [bcwBias_def, hm]; norm_num

/-- When `m_i = 1`, the bias-corrected weighted model coincides with the unbiased weighted model. -/
theorem bcwReg_eq_wgtReg_of_inDegree_eq_one {i : Fin n} (hm : G.inDegree i = 1)
    (x : Fin n → ℝ) : G.bcwReg i x = G.wgtReg i x := by
  rw [bcwReg_def, G.bcwBias_of_inDegree_eq_one hm, add_zero, wgtReg_def]

/-- At any critical point of gene `i` with `m_i ≥ 1` and `λ ≠ 0`, `bcwReg` equals
`(1 / 2)^{m_i}`. -/
theorem bcwReg_at_criticalPoint {i : Fin n} (hm : 1 ≤ G.inDegree i) (hlam : G.lam ≠ 0)
    {x : Fin n → ℝ} (hx : G.IsCriticalPointAt i x) :
    G.bcwReg i x = (1 / 2 : ℝ) ^ G.inDegree i := by
  rw [G.bcwReg_eq_one_div hm hlam x, G.weightedSum_at_criticalPoint hx, mul_zero, Real.exp_zero,
    mul_one, add_sub_cancel, one_div, ← inv_pow, one_div]

/-- For `λ ≠ 0`, `bcwReg` is `shiftedWgtReg` at the canonical logit shift `bcwLogitShift m_i`. -/
theorem bcwReg_eq_shiftedWgtReg {i : Fin n} (hlam : G.lam ≠ 0) (x : Fin n → ℝ) :
    G.bcwReg i x = G.shiftedWgtReg i (bcwLogitShift (G.inDegree i)) x := by
  rw [G.bcwReg_eq_sigmoid_sub_log hlam x, shiftedWgtReg_def, bcwLogitShift_def, sub_eq_add_neg]

private lemma sigmoid_eq_inv_two_pow_iff {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    Real.sigmoid c = 1 / (2 : ℝ) ^ m ↔ c = -Real.log ((2 : ℝ) ^ m - 1) := by
  have hpos := two_pow_sub_one_pos hm
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hu0 : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
  have hu1 : 1 / (2 : ℝ) ^ m < 1 := by rw [div_lt_iff₀ h2pos, one_mul]; linarith
  have hlogit : Real.log ((1 / (2 : ℝ) ^ m) / (1 - 1 / (2 : ℝ) ^ m)) =
      -Real.log ((2 : ℝ) ^ m - 1) := by
    rw [show (1 / (2 : ℝ) ^ m) / (1 - 1 / (2 : ℝ) ^ m) = ((2 : ℝ) ^ m - 1)⁻¹ by
      field_simp [h2pos.ne', hpos.ne'], Real.log_inv]
  have hsig : Real.sigmoid (-Real.log ((2 : ℝ) ^ m - 1)) = 1 / (2 : ℝ) ^ m := by
    rw [← hlogit, Real.sigmoid_log_div_one_sub hu0 hu1]
  rw [← hsig, Real.sigmoid_inj]

/-- Canonicity of the bias correction (critical-point matching): for `m_i ≥ 1` and any critical
point `x` of gene `i`, `f̃_i(x; c) = f_i^{prod}(x)` holds if and only if
`c = -log(2^{m_i} - 1)` (at which value both equal `1 / 2^{m_i}`). -/
theorem shiftedWgtReg_eq_prodReg_at_criticalPoint_iff {i : Fin n} (hm : 1 ≤ G.inDegree i)
    {x : Fin n → ℝ} (hx : G.IsCriticalPointAt i x) (c : ℝ) :
    G.shiftedWgtReg i c x = G.prodReg i x ↔ c = -Real.log ((2 : ℝ) ^ G.inDegree i - 1) := by
  rw [shiftedWgtReg_def, G.weightedSum_at_criticalPoint hx, mul_zero, zero_add,
    G.prodReg_at_criticalPoint hx, one_div, inv_pow, ← one_div]
  exact sigmoid_eq_inv_two_pow_iff hm c

/-- Canonicity of the bias correction (self-consistent equilibrium): under `G.IsSelfConsistent`,
`m_i ≥ 1`, `κ_i > 0`, and `γ_i > 0`, the canonical equilibrium `x_i^* = κ_i / (γ_i 2^{m_i})` is an
equilibrium of `κ_i f̃_i(x; c_i) - γ_i x_i = 0` if and only if `c_i = -log(2^{m_i} - 1)` for every
gene `i`. -/
theorem shiftedWgtVecField_canonicalEquilibrium_eq_zero_iff (hSC : G.IsSelfConsistent)
    (hm : ∀ i, 1 ≤ G.inDegree i) (hκ : ∀ i, 0 < G.κ i) (hγ : ∀ i, 0 < G.γ i)
    (c : Fin n → ℝ) :
    (∀ i, G.κ i * G.shiftedWgtReg i (c i) G.canonicalEquilibrium -
        G.γ i * G.canonicalEquilibrium i = 0) ↔
      ∀ i, c i = -Real.log ((2 : ℝ) ^ G.inDegree i - 1) := by
  refine forall_congr' fun i ↦ ?_
  have hcp := G.isCriticalPointAt_canonicalEquilibrium hSC i
  rw [shiftedWgtReg_def, G.weightedSum_at_criticalPoint hcp, mul_zero, zero_add,
    canonicalEquilibrium_apply]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ G.inDegree i := by positivity
  rw [show G.γ i * (G.κ i / (G.γ i * (2 : ℝ) ^ G.inDegree i)) =
      G.κ i * (1 / (2 : ℝ) ^ G.inDegree i) by field_simp [(hγ i).ne', h2pos.ne'],
    ← mul_sub, mul_eq_zero, or_iff_right (hκ i).ne', sub_eq_zero]
  exact sigmoid_eq_inv_two_pow_iff (hm i) (c i)

/-- Parameter independence of the combinatorial logit shift: `bcwLogitShift` depends only on
`inDegree`, and `bcwBias` depends on `(κ, γ, θ, w)` solely through `(inDegree, lam)`. -/
theorem bcwBias_congr {m : ℕ} (G' : RegulatoryNetwork m) {i : Fin n} {i' : Fin m}
    (hdeg : G.inDegree i = G'.inDegree i') (hlam : G.lam = G'.lam) :
    bcwLogitShift (G.inDegree i) = bcwLogitShift (G'.inDegree i') ∧
      G.bcwBias i = G'.bcwBias i' :=
  ⟨congrArg bcwLogitShift hdeg, by rw [bcwBias_def, bcwBias_def, hdeg, hlam]⟩

end BcwCanonicity

end RegulatoryNetwork

end Papers.arxiv_2606_04709
