module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Eduardo Nakano, Cecilia
   Castro, "Tail representations for absolute, signed-power, inverse, and logarithmic moments",
   arXiv:2606.14019 (v2), https://arxiv.org/abs/2606.14019. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14019.SignedPower
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Ordered Nonnegative Support Tail Sums

This module formalizes Section 3.1 (Proposition 3.1, `\label{prop:ordered-support}`, and the
accompanying two-sided decomposition remark) of Roberto Vila, Eduardo Nakano, and Cecilia Castro,
*Tail representations for absolute, signed-power, inverse, and logarithmic moments*
(`arXiv:2606.14019v2`).

## Main results

* `lintegral_rpow_ordered_support`, `integral_rpow_ordered_support`: ordered nonnegative support
  tail-sum representation in the countably infinite case $0 < a_0 < a_1 < \cdots$ with
  $a_j \uparrow \infty$ (Proposition 3.1, `eq:general-discrete`).
* `lintegral_rpow_finite_ordered_support`, `integral_rpow_finite_ordered_support`: ordered
  nonnegative support tail-sum representation in the finite case $0 < a_0 < \cdots < a_{m-1}$
  (Proposition 3.1, `eq:finite-discrete`, where the sum is empty when $m = 1$).
* `absMoment_finite_ordered_support`, `signedMoment_finite_ordered_support`,
  `absMomentENNReal_ordered_support`, `signedMoment_ordered_support`: two-sided ordered discrete
  support formulas obtained by applying Proposition 3.1 separately to $X_+$ and $X_-$.

All proofs are complete under standard Lean axioms.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_14019

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma ofReal_mul_measure_eq {P : Measure Ω} [IsFiniteMeasure P]
    {c : ℝ} (hc : 0 ≤ c) (s : Set Ω) :
    ENNReal.ofReal c * P s = ENNReal.ofReal (c * P.real s) := by
  rw [measureReal_def, ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal (measure_ne_top P s)]

/-! ### Section 3.1: Ordered nonnegative support (Proposition 3.1, `prop:ordered-support`) -/

private theorem mul_lintegral_rpow_Ioc {b c p : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hp : 0 < p) :
    ENNReal.ofReal p * (∫⁻ t in Ioc b c, ENNReal.ofReal (t ^ (p - 1))) =
      ENNReal.ofReal (c ^ p - b ^ p) := by
  have hc : 0 ≤ c := hb.trans hbc
  have hp1 : -1 < p - 1 := by linarith
  have hIoc (a : ℝ) (ha : 0 ≤ a) :
      ENNReal.ofReal p * (∫⁻ t in Ioc (0 : ℝ) a, ENNReal.ofReal (t ^ (p - 1))) =
        ENNReal.ofReal (a ^ p) := by
    rw [← setLIntegral_congr Ioo_ae_eq_Ioc, TauCeti.lintegral_ofReal_rpow_Ioo hp1 ha,
      sub_add_cancel, ← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne']
  have hunion :
      (∫⁻ t in Ioc (0 : ℝ) b, ENNReal.ofReal (t ^ (p - 1))) +
        (∫⁻ t in Ioc b c, ENNReal.ofReal (t ^ (p - 1))) =
      ∫⁻ t in Ioc (0 : ℝ) c, ENNReal.ofReal (t ^ (p - 1)) := by
    rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc hb hbc]
  have hmul :
      ENNReal.ofReal p * (∫⁻ t in Ioc (0 : ℝ) b, ENNReal.ofReal (t ^ (p - 1))) +
        ENNReal.ofReal p * (∫⁻ t in Ioc b c, ENNReal.ofReal (t ^ (p - 1))) =
      ENNReal.ofReal p * (∫⁻ t in Ioc (0 : ℝ) c, ENNReal.ofReal (t ^ (p - 1))) := by
    rw [← mul_add, hunion]
  rw [hIoc b hb, hIoc c hc] at hmul
  have hle : b ^ p ≤ c ^ p := Real.rpow_le_rpow hb hbc hp.le
  have hsub : ENNReal.ofReal (b ^ p) + ENNReal.ofReal (c ^ p - b ^ p) = ENNReal.ofReal (c ^ p) := by
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg hb p) (sub_nonneg.mpr hle), add_sub_cancel]
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (hmul.trans hsub.symm)

private theorem mul_lintegral_rpow_tail_Ioc {P : Measure Ω} {Y : Ω → ℝ} {b c p : ℝ}
    (hb : 0 ≤ b) (hbc : b ≤ c) (hp : 0 < p)
    (hconst : ∀ t ∈ Ioo b c, P {ω | t < Y ω} = P {ω | b < Y ω}) :
    ENNReal.ofReal p *
        (∫⁻ t in Ioc b c, ENNReal.ofReal (t ^ (p - 1)) * P {ω | t < Y ω}) =
      ENNReal.ofReal (c ^ p - b ^ p) * P {ω | b < Y ω} := by
  have hcongr :
      (∫⁻ t in Ioc b c, ENNReal.ofReal (t ^ (p - 1)) * P {ω | t < Y ω}) =
        (∫⁻ t in Ioc b c, ENNReal.ofReal (t ^ (p - 1))) * P {ω | b < Y ω} := by
    rw [← setLIntegral_congr Ioo_ae_eq_Ioc, ← setLIntegral_congr Ioo_ae_eq_Ioc,
      ← lintegral_mul_const _ (by fun_prop)]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hconst t ht]
  rw [hcongr, ← mul_assoc, mul_lintegral_rpow_Ioc hb hbc hp]

private theorem Ioi_eq_Ioc_union_iUnion_of_strictMono {a : ℕ → ℝ}
    (ha_pos : 0 < a 0) (ha_mono : StrictMono a) (ha_top : Tendsto a atTop atTop) :
    Ioi (0 : ℝ) = Ioc 0 (a 0) ∪ ⋃ j : ℕ, Ioc (a j) (a (j + 1)) := by
  classical
  ext t
  simp only [mem_Ioi, mem_union, mem_Ioc, mem_iUnion]
  constructor
  · intro ht
    by_cases ht0 : t ≤ a 0
    · exact Or.inl ⟨ht, ht0⟩
    · right
      have hex : ∃ n : ℕ, t ≤ a n := (tendsto_atTop.mp ha_top t).exists
      let n : ℕ := Nat.find hex
      have hn_le : t ≤ a n := Nat.find_spec hex
      have hn_ne : n ≠ 0 := fun h0 ↦ ht0 (by simpa [n, h0] using hn_le)
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
      have hj_lt : a j < t := lt_of_not_ge (Nat.find_min hex (by omega : j < n))
      rw [hj] at hn_le
      exact ⟨j, hj_lt, hn_le⟩
  · rintro (⟨ht, _⟩ | ⟨j, htj, _⟩)
    · exact ht
    · exact lt_of_le_of_lt (ha_pos.le.trans (ha_mono.monotone (Nat.zero_le j))) htj

/-- **Proposition 3.1 (`prop:ordered-support`, countably infinite case in `[0, ∞]`).**
Let $Y \ge 0$ a.s. have a possible atom at zero and countably many positive support points
$0 < a_0 < a_1 < \cdots$ with $a_j \uparrow \infty$. For $p > 0$,
$$\mathbb{E}[Y^p] = a_0^p \mathbb{P}(Y > 0) +
  \sum_{j=0}^\infty (a_{j+1}^p - a_j^p)\mathbb{P}(Y > a_j).$$ -/
theorem lintegral_rpow_ordered_support {P : Measure Ω} {Y : Ω → ℝ} {a : ℕ → ℝ} {p : ℝ}
    (hY : AEMeasurable Y P) (ha_pos : 0 < a 0) (ha_mono : StrictMono a)
    (ha_top : Tendsto a atTop atTop)
    (hsupp : ∀ᵐ ω ∂P, Y ω = 0 ∨ ∃ j : ℕ, Y ω = a j) (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂P =
      ENNReal.ofReal (a 0 ^ p) * P {ω | 0 < Y ω} +
        ∑' j : ℕ, ENNReal.ofReal (a (j + 1) ^ p - a j ^ p) * P {ω | a j < Y ω} := by
  have hY_nn : 0 ≤ᵐ[P] Y := by
    filter_upwards [hsupp] with ω hω
    rcases hω with hY0 | ⟨j, hYj⟩
    · simp [hY0]
    · exact hYj ▸ (ha_pos.trans_le (ha_mono.monotone (Nat.zero_le j))).le
  rw [lintegral_rpow_eq_tail_integral hY_nn hY hp,
    Ioi_eq_Ioc_union_iUnion_of_strictMono ha_pos ha_mono ha_top]
  have hdisj_union : Disjoint (Ioc 0 (a 0)) (⋃ j : ℕ, Ioc (a j) (a (j + 1))) := by
    rw [disjoint_iUnion_right]
    intro j
    exact Ioc_disjoint_Ioc_of_le (ha_mono.monotone (Nat.zero_le j))
  have hpair : Pairwise (Disjoint on fun j : ℕ ↦ Ioc (a j) (a (j + 1))) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · exact Ioc_disjoint_Ioc_of_le (ha_mono.monotone (Nat.succ_le_of_lt hlt))
    · exact absurd rfl hij
    · exact (Ioc_disjoint_Ioc_of_le (ha_mono.monotone (Nat.succ_le_of_lt hlt))).symm
  rw [lintegral_union (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc) hdisj_union,
    lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hpair, mul_add, ← ENNReal.tsum_mul_left]
  have h0 : ∀ t ∈ Ioo 0 (a 0), P {ω | t < Y ω} = P {ω | 0 < Y ω} := by
    intro t ht
    refine measure_congr ?_
    filter_upwards [hsupp] with ω hω
    rcases hω with hY0 | ⟨j, hYj⟩
    · simp [hY0, not_lt.mpr ht.1.le]
    · have haj : a 0 ≤ a j := ha_mono.monotone (Nat.zero_le j)
      simp [hYj, ht.2.trans_le haj, ha_pos.trans_le haj]
  have hj (j : ℕ) : ∀ t ∈ Ioo (a j) (a (j + 1)), P {ω | t < Y ω} = P {ω | a j < Y ω} := by
    intro t ht
    refine measure_congr ?_
    filter_upwards [hsupp] with ω hω
    rcases hω with hY0 | ⟨k, hYk⟩
    · have haj : 0 < a j := ha_pos.trans_le (ha_mono.monotone (Nat.zero_le j))
      simp [hY0, not_lt.mpr haj.le, not_lt.mpr (haj.trans ht.1).le]
    · simp only [hYk]
      rcases le_or_gt k j with hkj | hkj
      · have hle : a k ≤ a j := ha_mono.monotone hkj
        exact ⟨fun h ↦ absurd (hle.trans_lt (ht.1.trans h)) (lt_irrefl _),
          fun h ↦ absurd (hle.trans_lt h) (lt_irrefl _)⟩
      · have hle : a (j + 1) ≤ a k := ha_mono.monotone (Nat.succ_le_of_lt hkj)
        exact ⟨fun _ ↦ (ha_mono (Nat.lt_succ_self j)).trans_le hle,
          fun _ ↦ ht.2.trans_le hle⟩
  rw [mul_lintegral_rpow_tail_Ioc le_rfl ha_pos.le hp h0]
  simp only [Real.zero_rpow hp.ne', sub_zero]
  congr 1
  refine tsum_congr fun j ↦ ?_
  exact mul_lintegral_rpow_tail_Ioc (ha_pos.trans_le (ha_mono.monotone (Nat.zero_le j))).le
    (ha_mono (Nat.lt_succ_self j)).le hp (hj j)

/-- Summability and Bochner expectation identity for Proposition 3.1 (`eq:general-discrete`). -/
theorem integral_rpow_ordered_support {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ℝ} {a : ℕ → ℝ} {p : ℝ}
    (hY : AEMeasurable Y P) (ha_pos : 0 < a 0) (ha_mono : StrictMono a)
    (ha_top : Tendsto a atTop atTop)
    (hsupp : ∀ᵐ ω ∂P, Y ω = 0 ∨ ∃ j : ℕ, Y ω = a j) (hp : 0 < p)
    (hInt : Integrable (fun ω ↦ Y ω ^ p) P) :
    Summable (fun j : ℕ ↦ (a (j + 1) ^ p - a j ^ p) * P.real {ω | a j < Y ω}) ∧
      ∫ ω, Y ω ^ p ∂P =
        a 0 ^ p * P.real {ω | 0 < Y ω} +
          ∑' j : ℕ, (a (j + 1) ^ p - a j ^ p) * P.real {ω | a j < Y ω} := by
  have hY_nn : 0 ≤ᵐ[P] Y := by
    filter_upwards [hsupp] with ω hω
    rcases hω with hY0 | ⟨j, hYj⟩
    · simp [hY0]
    · exact hYj ▸ (ha_pos.trans_le (ha_mono.monotone (Nat.zero_le j))).le
  have hpow_nn : 0 ≤ᵐ[P] fun ω ↦ Y ω ^ p := hY_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p
  have hlhs_lt : ∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂P < ⊤ :=
    (hasFiniteIntegral_iff_ofReal hpow_nn).mp hInt.hasFiniteIntegral
  have hlin := lintegral_rpow_ordered_support hY ha_pos ha_mono ha_top hsupp hp
  have hdiff_nn (j : ℕ) : 0 ≤ a (j + 1) ^ p - a j ^ p :=
    sub_nonneg.mpr (Real.rpow_le_rpow
      (ha_pos.trans_le (ha_mono.monotone (Nat.zero_le j))).le
      (ha_mono (Nat.lt_succ_self j)).le hp.le)
  have hterm (j : ℕ) :
      ENNReal.ofReal (a (j + 1) ^ p - a j ^ p) * P {ω | a j < Y ω} =
        ENNReal.ofReal ((a (j + 1) ^ p - a j ^ p) * P.real {ω | a j < Y ω}) :=
    ofReal_mul_measure_eq (hdiff_nn j) _
  have hterm_nn (j : ℕ) : 0 ≤ (a (j + 1) ^ p - a j ^ p) * P.real {ω | a j < Y ω} :=
    mul_nonneg (hdiff_nn j) measureReal_nonneg
  have htsum_ne :
      ∑' j : ℕ, ENNReal.ofReal ((a (j + 1) ^ p - a j ^ p) * P.real {ω | a j < Y ω}) ≠ ⊤ := by
    intro htop
    simp_rw [← hterm] at htop
    rw [hlin, htop] at hlhs_lt
    simp at hlhs_lt
  have hsum : Summable (fun j : ℕ ↦ (a (j + 1) ^ p - a j ^ p) * P.real {ω | a j < Y ω}) :=
    (ENNReal.summable_toReal htsum_ne).congr fun j ↦ ENNReal.toReal_ofReal (hterm_nn j)
  refine ⟨hsum, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hpow_nn hInt.aestronglyMeasurable, hlin]
  simp_rw [hterm]
  rw [ofReal_mul_measure_eq (Real.rpow_nonneg ha_pos.le p),
    ← ENNReal.ofReal_tsum_of_nonneg hterm_nn hsum,
    ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg ha_pos.le p) measureReal_nonneg)
      (tsum_nonneg hterm_nn),
    ENNReal.toReal_ofReal (add_nonneg
      (mul_nonneg (Real.rpow_nonneg ha_pos.le p) measureReal_nonneg) (tsum_nonneg hterm_nn))]

private theorem Ioi_eq_finite_partition {m : ℕ} (hm : 0 < m) {a : Fin m → ℝ}
    (ha_pos : 0 < a ⟨0, hm⟩) (ha_mono : StrictMono a) :
    Ioi (0 : ℝ) = Ioc 0 (a ⟨0, hm⟩) ∪
      ((⋃ j : Fin (m - 1),
          Ioc (a (j.castLE (Nat.sub_le m 1))) (a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩)) ∪
        Ioi (a ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)) := by
  classical
  ext t
  simp only [mem_Ioi, mem_union, mem_Ioc, mem_iUnion]
  constructor
  · intro ht
    by_cases ht0 : t ≤ a ⟨0, hm⟩
    · exact Or.inl ⟨ht, ht0⟩
    · right
      by_cases htm : a ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ < t
      · exact Or.inr htm
      · left
        have hex : ∃ k : ℕ, ∃ hk : k < m, t ≤ a ⟨k, hk⟩ :=
          ⟨m - 1, Nat.sub_lt hm Nat.one_pos, not_lt.mp htm⟩
        let k : ℕ := Nat.find hex
        have hk_lt : k < m := (Nat.find_spec hex).1
        have hk_le : t ≤ a ⟨k, hk_lt⟩ := (Nat.find_spec hex).2
        have hk_ne : k ≠ 0 := fun h0 ↦ ht0 (by simpa [k, h0] using hk_le)
        have hkm1 : k - 1 < m - 1 := Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr hk_ne) hk_lt
        have hlt_find : a ((⟨k - 1, hkm1⟩ : Fin (m - 1)).castLE (Nat.sub_le m 1)) < t := by
          refine lt_of_not_ge fun hle ↦ ?_
          exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk_ne) Nat.one_pos)
            ⟨Nat.lt_of_lt_of_le hkm1 (Nat.sub_le m 1), hle⟩
        have hidx : (⟨(⟨k - 1, hkm1⟩ : Fin (m - 1)).1 + 1,
            Nat.add_lt_of_lt_sub hkm1⟩ : Fin m) = ⟨k, hk_lt⟩ :=
          Fin.ext (by dsimp; exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk_ne))
        exact ⟨⟨k - 1, hkm1⟩, hlt_find, hidx ▸ hk_le⟩
  · rintro (⟨ht, _⟩ | (⟨j, htj, _⟩ | htm))
    · exact ht
    · exact lt_of_le_of_lt (ha_pos.le.trans (ha_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))))
        htj
    · exact lt_of_le_of_lt (ha_pos.le.trans (ha_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))))
        htm

/-- **Proposition 3.1 (`prop:ordered-support`, finite case in `[0, ∞]`).**
Let $Y \ge 0$ a.s. have a possible atom at zero and finitely many positive support points
$0 < a_0 < \cdots < a_{m-1}$. For $p > 0$,
$$\mathbb{E}[Y^p] = a_0^p \mathbb{P}(Y > 0) +
  \sum_{j=0}^{m-2} (a_{j+1}^p - a_j^p)\mathbb{P}(Y > a_j),$$
where the sum is empty when $m = 1$. -/
theorem lintegral_rpow_finite_ordered_support {P : Measure Ω} {Y : Ω → ℝ}
    {m : ℕ} (hm : 0 < m) {a : Fin m → ℝ} {p : ℝ}
    (hY : AEMeasurable Y P) (ha_pos : 0 < a ⟨0, hm⟩) (ha_mono : StrictMono a)
    (hsupp : ∀ᵐ ω ∂P, Y ω = 0 ∨ ∃ j : Fin m, Y ω = a j) (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂P =
      ENNReal.ofReal (a ⟨0, hm⟩ ^ p) * P {ω | 0 < Y ω} +
        ∑ j : Fin (m - 1),
          ENNReal.ofReal (a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ ^ p -
              a (j.castLE (Nat.sub_le m 1)) ^ p) *
            P {ω | a (j.castLE (Nat.sub_le m 1)) < Y ω} := by
  have ha_ge0 (k : Fin m) : 0 < a k :=
    ha_pos.trans_le (ha_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.1)))
  have hY_nn : 0 ≤ᵐ[P] Y := by
    filter_upwards [hsupp] with ω hω
    rcases hω with hY0 | ⟨j, hYj⟩
    · simp [hY0]
    · exact hYj ▸ (ha_ge0 j).le
  rw [lintegral_rpow_eq_tail_integral hY_nn hY hp,
    Ioi_eq_finite_partition hm ha_pos ha_mono]
  have hdisj1 : Disjoint (Ioc 0 (a ⟨0, hm⟩))
      ((⋃ j : Fin (m - 1),
          Ioc (a (j.castLE (Nat.sub_le m 1))) (a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩)) ∪
        Ioi (a ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)) := by
    rw [disjoint_union_right, disjoint_iUnion_right]
    refine ⟨fun j ↦ Ioc_disjoint_Ioc_of_le (ha_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))),
      ?_⟩
    rw [Set.disjoint_iff]
    intro t ⟨ht1, ht2⟩
    exact absurd (ht1.2.trans (ha_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))))
      (not_le.mpr ht2)
  have hdisj2 : Disjoint
      (⋃ j : Fin (m - 1),
        Ioc (a (j.castLE (Nat.sub_le m 1))) (a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩))
      (Ioi (a ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)) := by
    rw [disjoint_iUnion_left]
    intro j
    rw [Set.disjoint_iff]
    intro t ⟨ht1, ht2⟩
    have hle : a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ ≤
        a ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
      ha_mono.monotone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt (Nat.add_lt_of_lt_sub j.isLt)))
    exact absurd (ht1.2.trans hle) (not_le.mpr ht2)
  have hpair : Pairwise (Disjoint on fun j : Fin (m - 1) ↦
      Ioc (a (j.castLE (Nat.sub_le m 1))) (a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩)) := by
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hlt
    · exact Ioc_disjoint_Ioc_of_le (ha_mono.monotone (Fin.mk_le_mk.mpr hlt))
    · exact absurd (Fin.ext heq) hij
    · exact (Ioc_disjoint_Ioc_of_le (ha_mono.monotone (Fin.mk_le_mk.mpr hlt))).symm
  rw [lintegral_union ((MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc).union measurableSet_Ioi)
      hdisj1,
    lintegral_union measurableSet_Ioi hdisj2,
    lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hpair]
  have htail_top :
      ∫⁻ t in Ioi (a ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩),
        ENNReal.ofReal (t ^ (p - 1)) * P {ω | t < Y ω} = 0 := by
    have hzero : (fun t : ℝ ↦ ENNReal.ofReal (t ^ (p - 1)) * P {ω | t < Y ω}) =ᵐ[
        volume.restrict (Ioi (a ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩))] fun _ ↦ 0 := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
      have hnull : P {ω | t < Y ω} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hsupp)
        intro hmem
        rcases hmem with hY0 | ⟨j, hYj⟩
        · exact absurd ((ha_ge0 ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).trans ht)
            (not_lt.mpr (hY0 ▸ hω.le))
        · have hle : a j ≤ a ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
            ha_mono.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))
          exact absurd (hle.trans_lt ht) (not_lt.mpr (hYj ▸ hω.le))
      simp [hnull]
    rw [lintegral_congr_ae hzero, lintegral_zero]
  rw [htail_top, add_zero, mul_add, ← ENNReal.tsum_mul_left, tsum_fintype]
  have h0 : ∀ t ∈ Ioo 0 (a ⟨0, hm⟩), P {ω | t < Y ω} = P {ω | 0 < Y ω} := by
    intro t ht
    refine measure_congr ?_
    filter_upwards [hsupp] with ω hω
    rcases hω with hY0 | ⟨j, hYj⟩
    · simp [hY0, not_lt.mpr ht.1.le]
    · have haj : a ⟨0, hm⟩ ≤ a j := ha_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
      simp [hYj, ht.2.trans_le haj, ha_pos.trans_le haj]
  have hj (j : Fin (m - 1)) :
      ∀ t ∈ Ioo (a (j.castLE (Nat.sub_le m 1))) (a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩),
        P {ω | t < Y ω} = P {ω | a (j.castLE (Nat.sub_le m 1)) < Y ω} := by
    intro t ht
    refine measure_congr ?_
    filter_upwards [hsupp] with ω hω
    rcases hω with hY0 | ⟨k, hYk⟩
    · have haj : 0 < a (j.castLE (Nat.sub_le m 1)) := ha_ge0 _
      simp [hY0, not_lt.mpr haj.le, not_lt.mpr (haj.trans ht.1).le]
    · simp only [hYk]
      rcases le_or_gt k.1 j.1 with hkj | hkj
      · have hle : a k ≤ a (j.castLE (Nat.sub_le m 1)) :=
          ha_mono.monotone (Fin.mk_le_mk.mpr hkj)
        exact ⟨fun h ↦ absurd (hle.trans_lt (ht.1.trans h)) (lt_irrefl _),
          fun h ↦ absurd (hle.trans_lt h) (lt_irrefl _)⟩
      · have hle : a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ ≤ a k :=
          ha_mono.monotone (Fin.mk_le_mk.mpr hkj)
        have hlt : a (j.castLE (Nat.sub_le m 1)) <
            a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ :=
          ha_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))
        exact ⟨fun _ ↦ hlt.trans_le hle, fun _ ↦ ht.2.trans_le hle⟩
  rw [mul_lintegral_rpow_tail_Ioc le_rfl ha_pos.le hp h0]
  simp only [Real.zero_rpow hp.ne', sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hstep : a (j.castLE (Nat.sub_le m 1)) < a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ :=
    ha_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))
  exact mul_lintegral_rpow_tail_Ioc (ha_ge0 _).le hstep.le hp (hj j)

/-- **Proposition 3.1 (`prop:ordered-support`, finite case in `ℝ`).**
On a finite measure space, if $Y$ has finite ordered nonnegative support
$0 < a_0 < \cdots < a_{m-1}$ and possible atom at zero, then $Y^p$ is automatically integrable and
$$\mathbb{E}[Y^p] = a_0^p \mathbb{P}(Y > 0) +
  \sum_{j=0}^{m-2} (a_{j+1}^p - a_j^p)\mathbb{P}(Y > a_j).$$ -/
theorem integral_rpow_finite_ordered_support {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ℝ} {m : ℕ} (hm : 0 < m) {a : Fin m → ℝ} {p : ℝ}
    (hY : AEMeasurable Y P) (ha_pos : 0 < a ⟨0, hm⟩) (ha_mono : StrictMono a)
    (hsupp : ∀ᵐ ω ∂P, Y ω = 0 ∨ ∃ j : Fin m, Y ω = a j) (hp : 0 < p) :
    ∫ ω, Y ω ^ p ∂P =
      a ⟨0, hm⟩ ^ p * P.real {ω | 0 < Y ω} +
        ∑ j : Fin (m - 1),
          (a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ ^ p -
              a (j.castLE (Nat.sub_le m 1)) ^ p) *
            P.real {ω | a (j.castLE (Nat.sub_le m 1)) < Y ω} := by
  have ha_ge0 (k : Fin m) : 0 < a k :=
    ha_pos.trans_le (ha_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.1)))
  have hY_nn : 0 ≤ᵐ[P] Y := by
    filter_upwards [hsupp] with ω hω
    rcases hω with hY0 | ⟨j, hYj⟩
    · simp [hY0]
    · exact hYj ▸ (ha_ge0 j).le
  have hpow_nn : 0 ≤ᵐ[P] fun ω ↦ Y ω ^ p := hY_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p
  have hbound : Integrable (fun ω ↦ Y ω ^ p) P := by
    refine Integrable.of_bound (hY.pow_const p).aestronglyMeasurable
      (a ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ^ p) ?_
    filter_upwards [hsupp] with ω hω
    rcases hω with hY0 | ⟨j, hYj⟩
    · rw [hY0, Real.zero_rpow hp.ne', norm_zero]
      exact Real.rpow_nonneg (ha_ge0 _).le p
    · have hle : a j ≤ a ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
        ha_mono.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))
      rw [hYj, Real.norm_of_nonneg (Real.rpow_nonneg (ha_ge0 j).le p)]
      exact Real.rpow_le_rpow (ha_ge0 j).le hle hp.le
  have hstep_nn (j : Fin (m - 1)) :
      0 ≤ a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ ^ p -
          a (j.castLE (Nat.sub_le m 1)) ^ p := by
    have hlt : a (j.castLE (Nat.sub_le m 1)) < a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ :=
      ha_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))
    exact sub_nonneg.mpr (Real.rpow_le_rpow (ha_ge0 _).le hlt.le hp.le)
  have hj (j : Fin (m - 1)) :
      ENNReal.ofReal (a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ ^ p -
            a (j.castLE (Nat.sub_le m 1)) ^ p) *
          P {ω | a (j.castLE (Nat.sub_le m 1)) < Y ω} =
        ENNReal.ofReal ((a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ ^ p -
            a (j.castLE (Nat.sub_le m 1)) ^ p) *
          P.real {ω | a (j.castLE (Nat.sub_le m 1)) < Y ω}) :=
    ofReal_mul_measure_eq (hstep_nn j) _
  have hsum_eq :
      ∑ j : Fin (m - 1),
        ENNReal.ofReal ((a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ ^ p -
            a (j.castLE (Nat.sub_le m 1)) ^ p) *
          P.real {ω | a (j.castLE (Nat.sub_le m 1)) < Y ω}) =
        ENNReal.ofReal (∑ j : Fin (m - 1),
          (a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ ^ p -
              a (j.castLE (Nat.sub_le m 1)) ^ p) *
            P.real {ω | a (j.castLE (Nat.sub_le m 1)) < Y ω}) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    exact fun j _ ↦ mul_nonneg (hstep_nn j) measureReal_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae hpow_nn hbound.aestronglyMeasurable,
    lintegral_rpow_finite_ordered_support hm hY ha_pos ha_mono hsupp hp,
    ofReal_mul_measure_eq (Real.rpow_nonneg ha_pos.le p)]
  simp_rw [hj, hsum_eq]
  rw [← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg ha_pos.le p) measureReal_nonneg)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hstep_nn j) measureReal_nonneg),
    ENNReal.toReal_ofReal (add_nonneg
      (mul_nonneg (Real.rpow_nonneg ha_pos.le p) measureReal_nonneg)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hstep_nn j) measureReal_nonneg))]

/-! ### Two-sided ordered support decomposition (Section 3.1 remark, lines 409–413) -/

private lemma integrable_rpow_of_finite_ordered_support {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ℝ} {m : ℕ} (hm : 0 < m) {a : Fin m → ℝ} {p : ℝ}
    (hY : AEMeasurable Y P) (ha_pos : 0 < a ⟨0, hm⟩) (ha_mono : StrictMono a)
    (hsupp : ∀ᵐ ω ∂P, Y ω = 0 ∨ ∃ j : Fin m, Y ω = a j) (hp : 0 < p) :
    Integrable (fun ω ↦ Y ω ^ p) P := by
  have ha_ge0 (k : Fin m) : 0 < a k :=
    ha_pos.trans_le (ha_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.1)))
  refine Integrable.of_bound (hY.pow_const p).aestronglyMeasurable
    (a ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ^ p) ?_
  filter_upwards [hsupp] with ω hω
  rcases hω with hY0 | ⟨j, hYj⟩
  · rw [hY0, Real.zero_rpow hp.ne', norm_zero]
    exact Real.rpow_nonneg (ha_ge0 _).le p
  · have hle : a j ≤ a ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
      ha_mono.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))
    rw [hYj, Real.norm_of_nonneg (Real.rpow_nonneg (ha_ge0 j).le p)]
    exact Real.rpow_le_rpow (ha_ge0 j).le hle hp.le

/-- Two-sided absolute moment on finite ordered positive and negative supports, obtained by
applying Proposition 3.1 separately to $X_+$ and $X_-$ without taking real powers of negative
numbers (Section 3.1, lines 409–413). -/
theorem absMoment_finite_ordered_support {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {a : Fin m₁ → ℝ} {b : Fin m₂ → ℝ} {p : ℝ}
    (hX : AEMeasurable X P)
    (ha_pos : 0 < a ⟨0, hm₁⟩) (ha_mono : StrictMono a)
    (hb_pos : 0 < b ⟨0, hm₂⟩) (hb_mono : StrictMono b)
    (hpos_supp : ∀ᵐ ω ∂P, (X ω)⁺ = 0 ∨ ∃ j : Fin m₁, (X ω)⁺ = a j)
    (hneg_supp : ∀ᵐ ω ∂P, (X ω)⁻ = 0 ∨ ∃ j : Fin m₂, (X ω)⁻ = b j)
    (hp : 0 < p) :
    absMoment P X p =
      (a ⟨0, hm₁⟩ ^ p * P.real {ω | 0 < (X ω)⁺} +
        ∑ j : Fin (m₁ - 1),
          (a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ ^ p -
              a (j.castLE (Nat.sub_le m₁ 1)) ^ p) *
            P.real {ω | a (j.castLE (Nat.sub_le m₁ 1)) < (X ω)⁺}) +
      (b ⟨0, hm₂⟩ ^ p * P.real {ω | 0 < (X ω)⁻} +
        ∑ j : Fin (m₂ - 1),
          (b ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ ^ p -
              b (j.castLE (Nat.sub_le m₂ 1)) ^ p) *
            P.real {ω | b (j.castLE (Nat.sub_le m₂ 1)) < (X ω)⁻}) := by
  have hint_pos := integrable_rpow_of_finite_ordered_support hm₁ (aemeasurable_posPart hX)
    ha_pos ha_mono hpos_supp hp
  have hint_neg := integrable_rpow_of_finite_ordered_support hm₂ (aemeasurable_negPart hX)
    hb_pos hb_mono hneg_supp hp
  have hint_abs : Integrable (fun ω ↦ |X ω| ^ p) P :=
    (integrable_abs_rpow_iff hX hp).mpr ⟨hint_pos, hint_neg⟩
  rw [absMoment_eq_add hX hp hint_abs, posMoment_def, negMoment_def,
    integral_rpow_finite_ordered_support hm₁ (aemeasurable_posPart hX) ha_pos ha_mono hpos_supp hp,
    integral_rpow_finite_ordered_support hm₂ (aemeasurable_negPart hX) hb_pos hb_mono hneg_supp hp]

/-- Two-sided signed-power moment on finite ordered positive and negative supports, obtained by
applying Proposition 3.1 separately to $X_+$ and $X_-$ (Section 3.1, lines 409–413). -/
theorem signedMoment_finite_ordered_support {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {a : Fin m₁ → ℝ} {b : Fin m₂ → ℝ} {p : ℝ}
    (hX : AEMeasurable X P)
    (ha_pos : 0 < a ⟨0, hm₁⟩) (ha_mono : StrictMono a)
    (hb_pos : 0 < b ⟨0, hm₂⟩) (hb_mono : StrictMono b)
    (hpos_supp : ∀ᵐ ω ∂P, (X ω)⁺ = 0 ∨ ∃ j : Fin m₁, (X ω)⁺ = a j)
    (hneg_supp : ∀ᵐ ω ∂P, (X ω)⁻ = 0 ∨ ∃ j : Fin m₂, (X ω)⁻ = b j)
    (hp : 0 < p) :
    signedMoment P X p =
      (a ⟨0, hm₁⟩ ^ p * P.real {ω | 0 < (X ω)⁺} +
        ∑ j : Fin (m₁ - 1),
          (a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ ^ p -
              a (j.castLE (Nat.sub_le m₁ 1)) ^ p) *
            P.real {ω | a (j.castLE (Nat.sub_le m₁ 1)) < (X ω)⁺}) -
      (b ⟨0, hm₂⟩ ^ p * P.real {ω | 0 < (X ω)⁻} +
        ∑ j : Fin (m₂ - 1),
          (b ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ ^ p -
              b (j.castLE (Nat.sub_le m₂ 1)) ^ p) *
            P.real {ω | b (j.castLE (Nat.sub_le m₂ 1)) < (X ω)⁻}) := by
  have hint_pos := integrable_rpow_of_finite_ordered_support hm₁ (aemeasurable_posPart hX)
    ha_pos ha_mono hpos_supp hp
  have hint_neg := integrable_rpow_of_finite_ordered_support hm₂ (aemeasurable_negPart hX)
    hb_pos hb_mono hneg_supp hp
  have hint_abs : Integrable (fun ω ↦ |X ω| ^ p) P :=
    (integrable_abs_rpow_iff hX hp).mpr ⟨hint_pos, hint_neg⟩
  rw [signedMoment_eq_sub hX hp hint_abs, posMoment_def, negMoment_def,
    integral_rpow_finite_ordered_support hm₁ (aemeasurable_posPart hX) ha_pos ha_mono hpos_supp hp,
    integral_rpow_finite_ordered_support hm₂ (aemeasurable_negPart hX) hb_pos hb_mono hneg_supp hp]

/-- Two-sided extended-valued absolute moment on countably infinite ordered positive and negative
supports, obtained by applying Proposition 3.1 separately to $X_+$ and $X_-$
(Section 3.1, lines 409–413). -/
theorem absMomentENNReal_ordered_support {P : Measure Ω}
    {X : Ω → ℝ} {a b : ℕ → ℝ} {p : ℝ}
    (hX : AEMeasurable X P)
    (ha_pos : 0 < a 0) (ha_mono : StrictMono a) (ha_top : Tendsto a atTop atTop)
    (hb_pos : 0 < b 0) (hb_mono : StrictMono b) (hb_top : Tendsto b atTop atTop)
    (hpos_supp : ∀ᵐ ω ∂P, (X ω)⁺ = 0 ∨ ∃ j : ℕ, (X ω)⁺ = a j)
    (hneg_supp : ∀ᵐ ω ∂P, (X ω)⁻ = 0 ∨ ∃ j : ℕ, (X ω)⁻ = b j)
    (hp : 0 < p) :
    absMomentENNReal P X p =
      (ENNReal.ofReal (a 0 ^ p) * P {ω | 0 < (X ω)⁺} +
        ∑' j : ℕ, ENNReal.ofReal (a (j + 1) ^ p - a j ^ p) * P {ω | a j < (X ω)⁺}) +
      (ENNReal.ofReal (b 0 ^ p) * P {ω | 0 < (X ω)⁻} +
        ∑' j : ℕ, ENNReal.ofReal (b (j + 1) ^ p - b j ^ p) * P {ω | b j < (X ω)⁻}) := by
  rw [absMomentENNReal_eq_add hX hp, posMomentENNReal_def, negMomentENNReal_def,
    lintegral_rpow_ordered_support (aemeasurable_posPart hX) ha_pos ha_mono ha_top hpos_supp hp,
    lintegral_rpow_ordered_support (aemeasurable_negPart hX) hb_pos hb_mono hb_top hneg_supp hp]

/-- Two-sided signed-power moment and tail-series summability on countably infinite ordered
positive and negative supports when $\mathbb{E}[|X|^p] < \infty$ (Section 3.1, lines 409–413). -/
theorem signedMoment_ordered_support {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {a b : ℕ → ℝ} {p : ℝ}
    (hX : AEMeasurable X P)
    (ha_pos : 0 < a 0) (ha_mono : StrictMono a) (ha_top : Tendsto a atTop atTop)
    (hb_pos : 0 < b 0) (hb_mono : StrictMono b) (hb_top : Tendsto b atTop atTop)
    (hpos_supp : ∀ᵐ ω ∂P, (X ω)⁺ = 0 ∨ ∃ j : ℕ, (X ω)⁺ = a j)
    (hneg_supp : ∀ᵐ ω ∂P, (X ω)⁻ = 0 ∨ ∃ j : ℕ, (X ω)⁻ = b j)
    (hp : 0 < p) (hInt : Integrable (fun ω ↦ |X ω| ^ p) P) :
    Summable (fun j : ℕ ↦ (a (j + 1) ^ p - a j ^ p) * P.real {ω | a j < (X ω)⁺}) ∧
      Summable (fun j : ℕ ↦ (b (j + 1) ^ p - b j ^ p) * P.real {ω | b j < (X ω)⁻}) ∧
      signedMoment P X p =
        (a 0 ^ p * P.real {ω | 0 < (X ω)⁺} +
          ∑' j : ℕ, (a (j + 1) ^ p - a j ^ p) * P.real {ω | a j < (X ω)⁺}) -
        (b 0 ^ p * P.real {ω | 0 < (X ω)⁻} +
          ∑' j : ℕ, (b (j + 1) ^ p - b j ^ p) * P.real {ω | b j < (X ω)⁻}) := by
  have hpos := integral_rpow_ordered_support (aemeasurable_posPart hX) ha_pos ha_mono ha_top
    hpos_supp hp (integrable_posPart_rpow hX hp hInt)
  have hneg := integral_rpow_ordered_support (aemeasurable_negPart hX) hb_pos hb_mono hb_top
    hneg_supp hp (integrable_negPart_rpow hX hp hInt)
  refine ⟨hpos.1, hneg.1, ?_⟩
  rw [signedMoment_eq_sub hX hp hInt, posMoment_def, negMoment_def, hpos.2, hneg.2]

end Papers.arxiv_2606_14019

end
