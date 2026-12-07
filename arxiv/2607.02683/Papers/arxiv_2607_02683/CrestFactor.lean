module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonino Favano, Mohammadamin Baniasadi,
   Ian Zieder, Luca Barletta, Alex Dytso, "The Binomial Channel: On Capacity, Optimal Inputs,
   and Beta-Binomial Approximation", arXiv:2607.02683 (v2), https://arxiv.org/abs/2607.02683v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02683.Defs
public import Papers.arxiv_2607_02683.Structure

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Crest-Factor, KL Chain Rule, and Exact Support Cardinality

Non-strict concavity of mutual information over all input distributions on `[0, 1]` for `n = 1`
(Section VI-B remark), KL chain-rule identity (Eq. (114)), posterior crest-factor $\mathcal{D}(x)$,
point-mass characterization (Lemma 5 and Eqs. (124)–(125)), crest-factor lower bounds (Proposition
`\label{prop:crest_factor_bounds}`, Eqs. (128)–(129)), exact support-cardinality formula
(Proposition `\label{prop:ExactNumSup}`), and $\exp(C(n))$ lower bound
(Eq. `\label{eq:sqrt(n) lower bound}`) for Favano, Baniasadi, Zieder, Barletta, and Dytso
(`arXiv:2607.02683v2`, Sections VI-B, VI-E, and VI-F), formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_02683

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology unitInterval

private lemma binomialKernel_real_pos {n y : ℕ} (hy : y ≤ n) {x : I}
    (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) < 1) : 0 < (binomialKernel n x).real {y} := by
  rw [binomialKernel_real_singleton]
  exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hy)) (pow_pos hx0 y))
    (pow_pos (sub_pos.mpr hx1) (n - y))

private lemma measure_dirac_eq_of_singleton_one {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure α} [IsProbabilityMeasure μ] {x : α}
    (hx : μ {x} = 1) : μ = Measure.dirac x := by
  have hcompl : μ ({x} : Set α)ᶜ = 0 := by
    rw [measure_compl (measurableSet_singleton x) (measure_ne_top μ _), measure_univ, hx,
      tsub_self]
  ext s hs
  rw [Measure.dirac_apply' _ hs]
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs, Pi.one_apply]
    refine le_antisymm (prob_le_one) ?_
    rw [← hx]
    exact measure_mono (Set.singleton_subset_iff.mpr hxs)
  · rw [Set.indicator_of_notMem hxs]
    exact measure_mono_null
      (show s ⊆ ({x} : Set α)ᶜ from fun z hz hzx ↦ hxs (Set.mem_singleton_iff.mp hzx ▸ hz))
      hcompl

/-! ### 1. KL chain rule, crest-factor, and Lemma 5 -/

/-- **Equation (114)**: KL chain rule for the binomial channel,
$D(P_X \Vert Q_X) = D(P_Y \Vert Q_Y) + D(P_{X \mid Y} \Vert Q_{X \mid Y} \mid P_Y)$. -/
theorem klDiv_eq_klDiv_binomialOutput_add_lintegral_binomialPosterior
    (n : ℕ) (μ ν : Measure I) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv μ ν = klDiv (binomialOutput n μ) (binomialOutput n ν) +
      ∫⁻ y, klDiv (binomialPosterior n μ y) (binomialPosterior n ν y) ∂binomialOutput n μ := by
  have hL : klDiv μ ν = klDiv (μ ⊗ₘ binomialKernel n) (ν ⊗ₘ binomialKernel n) := by
    rw [TauCeti.klDiv_compProd_eq_add_lintegral]
    simp
  have hswap : klDiv (μ ⊗ₘ binomialKernel n) (ν ⊗ₘ binomialKernel n) =
      klDiv ((μ ⊗ₘ binomialKernel n).map Prod.swap)
        ((ν ⊗ₘ binomialKernel n).map Prod.swap) := by
    refine le_antisymm ?_ (klDiv_map_le _ _ measurable_swap)
    have hback := klDiv_map_le ((μ ⊗ₘ binomialKernel n).map Prod.swap)
      ((ν ⊗ₘ binomialKernel n).map Prod.swap) measurable_swap
    rwa [Measure.map_map measurable_swap measurable_swap,
      Measure.map_map measurable_swap measurable_swap,
      show Prod.swap ∘ Prod.swap = (id : I × ℕ → I × ℕ) by ext p <;> rfl,
      Measure.map_id, Measure.map_id] at hback
  rw [hL, hswap, map_swap_compProd_binomialPosterior, map_swap_compProd_binomialPosterior,
    TauCeti.klDiv_compProd_eq_add_lintegral]

/-- Crest-factor $\mathcal{D}(x) =
D(\delta_x \Vert P_{X^\star \mid Y} \mid P_{Y \mid X}(\cdot \mid x))$
in `ℝ≥0∞` (Section VI-E). -/
noncomputable def crestFactorENNReal (n : ℕ) (x : I) : ℝ≥0∞ :=
  ∫⁻ y, klDiv (Measure.dirac x) (binomialPosterior n (optimalInput n) y) ∂binomialKernel n x

theorem crestFactorENNReal_def (n : ℕ) (x : I) : crestFactorENNReal n x =
    ∫⁻ y, klDiv (Measure.dirac x) (binomialPosterior n (optimalInput n) y)
      ∂binomialKernel n x := by rfl

/-- Real-valued crest-factor `(crestFactorENNReal n x).toReal` (Section VI-E). -/
noncomputable def crestFactor (n : ℕ) (x : I) : ℝ :=
  (crestFactorENNReal n x).toReal

theorem crestFactor_def (n : ℕ) (x : I) : crestFactor n x = (crestFactorENNReal n x).toReal := by
  rfl

theorem crestFactor_nonneg (n : ℕ) (x : I) : 0 ≤ crestFactor n x := ENNReal.toReal_nonneg

private lemma binomialPosterior_dirac_eq_dirac {n y : ℕ} {x : I}
    (hy : binomialKernel n x {y} ≠ 0) :
    binomialPosterior n (Measure.dirac x) y = Measure.dirac x := by
  have hy_out : binomialOutput n (Measure.dirac x) {y} ≠ 0 := by rwa [binomialOutput_dirac]
  have hy_pos : 0 < (binomialKernel n x).real {y} := ENNReal.toReal_pos hy (measure_ne_top _ _)
  refine measure_dirac_eq_of_singleton_one ?_
  have hr : (binomialPosterior n (Measure.dirac x) y).real {x} = 1 := by
    rw [binomialPosterior_real_singleton _ hy_out x, binomialOutput_dirac,
      measureReal_def (Measure.dirac x) {x}, Measure.dirac_apply_of_mem (Set.mem_singleton x),
      ENNReal.toReal_one, mul_one, div_self]
    simpa [Measure.real] using hy_pos.ne'
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real, hr, ENNReal.ofReal_one]

private lemma klDiv_dirac_eq_of_ne_zero {μ : Measure I} [IsProbabilityMeasure μ] {x : I}
    (hx : μ {x} ≠ 0) :
    klDiv (Measure.dirac x) μ = ENNReal.ofReal (-Real.log (μ.real {x})) := by
  have hprob : μ.real {x} > 0 := ENNReal.toReal_pos hx (measure_ne_top μ _)
  have hac : Measure.dirac x ≪ μ := Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ by
    rw [Measure.dirac_apply' _ hs]; by_cases hxs : x ∈ s
    · exact False.elim (hx (measure_mono_null (Set.singleton_subset_iff.mpr hxs) hμs))
    · simp [Set.indicator_of_notMem hxs]
  have hint : Integrable (MeasureTheory.llr (Measure.dirac x) μ) (Measure.dirac x) :=
    integrable_dirac (by simp)
  rw [klDiv_of_ac_of_integrable hac hint, integral_dirac,
    Measure.llr_eq_log_real_div_real_singleton _ _ x hx (measure_ne_top μ _),
    probReal_univ, probReal_univ]
  simp [Measure.real, Real.log_inv]

private lemma optimalInput_singleton_ne_zero_of_mem_support {n : ℕ} (hn : 1 ≤ n) {x : I}
    (hx : x ∈ (optimalInput n).support) : (optimalInput n) {x} ≠ 0 := by
  have hpos : 0 < (optimalInput n).real {x} := by
    have hfin := finite_support_optimalInput hn
    by_contra hle
    have hr0 : (optimalInput n).real {x} = 0 := le_antisymm (not_lt.mp hle) measureReal_nonneg
    have h0 : (optimalInput n) {x} = 0 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real, hr0, ENNReal.ofReal_zero]
    let F : Finset I := hfin.toFinset.erase x
    have hclosed : IsClosed (F : Set I) := F.finite_toSet.isClosed
    have hF_compl : optimalInput n (F : Set I)ᶜ = 0 := by
      rw [eq_sum_dirac_of_finite_support hfin, sum_apply]
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hclosed.isOpen_compl.measurableSet]
      rcases eq_or_ne z x with rfl | hzx
      · simp [h0]
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Finset.mem_coe.mpr
          (Finset.mem_erase.mpr ⟨hzx, hz⟩))), mul_zero]
    exact (Finset.mem_erase.mp (Finset.mem_coe.mp
      (Measure.support_subset_of_isClosed hclosed (ae_iff.mpr hF_compl) hx))).1 rfl
  intro h0
  exact hpos.ne' (by simp [Measure.real, h0])

private lemma optimalInput_real_singleton_pos_of_mem_support {n : ℕ} (hn : 1 ≤ n) {x : I}
    (hx : x ∈ (optimalInput n).support) : 0 < (optimalInput n).real {x} :=
  ENNReal.toReal_pos (optimalInput_singleton_ne_zero_of_mem_support hn hx) (measure_ne_top _ _)

private lemma crestFactorENNReal_add_capacity_eq {n : ℕ} (hn : 1 ≤ n) {x : I}
    (hx : x ∈ (optimalInput n).support) :
    ENNReal.ofReal (binomialCapacity n) + crestFactorENNReal n x =
      ENNReal.ofReal (-Real.log ((optimalInput n).real {x})) := by
  have hchain := klDiv_eq_klDiv_binomialOutput_add_lintegral_binomialPosterior n
    (Measure.dirac x) (optimalInput n)
  rw [binomialOutput_dirac, binomialOutput_optimalInput] at hchain
  have hdirac_kl := klDiv_dirac_eq_of_ne_zero (optimalInput_singleton_ne_zero_of_mem_support hn hx)
  have hkkt :
      klDiv (binomialKernel n x) (optimalOutput n) = ENNReal.ofReal (binomialCapacity n) := by
    rw [← binomialOutput_optimalInput]
    have h := (isCAID_iff_kkt_ennreal.mp (isCAID_optimalInput n)).2 x hx
    simpa [infoDensityENNReal_def] using h
  have hlin : ∫⁻ y, klDiv (binomialPosterior n (Measure.dirac x) y)
      (binomialPosterior n (optimalInput n) y) ∂binomialKernel n x = crestFactorENNReal n x := by
    rw [crestFactorENNReal_def]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_iff_of_countable.mpr fun y hy ↦ hy] with y hy
    rw [binomialPosterior_dirac_eq_dirac hy]
  rw [hdirac_kl, hkkt, hlin] at hchain
  exact hchain.symm

theorem crestFactorENNReal_ne_top_of_mem_support {n : ℕ} (hn : 1 ≤ n) {x : I}
    (hx : x ∈ (optimalInput n).support) : crestFactorENNReal n x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((crestFactorENNReal_add_capacity_eq hn hx) ▸ le_add_self)

theorem binomialCapacity_add_crestFactor_eq {n : ℕ} (hn : 1 ≤ n) {x : I}
    (hx : x ∈ (optimalInput n).support) :
    binomialCapacity n + crestFactor n x = -Real.log ((optimalInput n).real {x}) := by
  have heq := congrArg ENNReal.toReal (crestFactorENNReal_add_capacity_eq hn hx)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (crestFactorENNReal_ne_top_of_mem_support hn hx),
    ENNReal.toReal_ofReal (binomialCapacity_nonneg n), ← crestFactor_def,
    ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg
      measureReal_le_one))] at heq
  exact heq

/-- **Lemma 5**: for `1 ≤ n` and `x ∈ supp(P_{X^\star})`,
$P_{X^\star}(x) = \exp(-C(n) - \mathcal{D}(x))$. -/
theorem optimalInput_real_singleton_eq_exp {n : ℕ} (hn : 1 ≤ n) {x : I}
    (hx : x ∈ (optimalInput n).support) :
    (optimalInput n).real {x} = Real.exp (-binomialCapacity n - crestFactor n x) := by
  have hpos := optimalInput_real_singleton_pos_of_mem_support hn hx
  have hneg : -binomialCapacity n - crestFactor n x = Real.log ((optimalInput n).real {x}) := by
    linarith [binomialCapacity_add_crestFactor_eq hn hx]
  rw [hneg, Real.exp_log hpos]

/-- **Equation (124)**: for `1 ≤ n` and every `x : unitInterval`,
$P_{X^\star}(x) \le \exp(-C(n))$. -/
theorem optimalInput_real_singleton_le_exp {n : ℕ} (hn : 1 ≤ n) (x : I) :
    (optimalInput n).real {x} ≤ Real.exp (-binomialCapacity n) := by
  by_cases hx : x ∈ (optimalInput n).support
  · rw [optimalInput_real_singleton_eq_exp hn hx]
    exact Real.exp_le_exp.mpr (by linarith [crestFactor_nonneg n x])
  · have h0 : (optimalInput n) {x} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hx) (ae_iff.mp Measure.support_mem_ae)
    rw [Measure.real, h0, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le

/-- **Equation (125)**: for `1 ≤ n`, every input law `μ`, and every `x : unitInterval`,
$P_{X^\star}(x) \le \exp(-I(X; Y))$. -/
theorem optimalInput_real_singleton_le_exp_neg_mutualInfo {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure I) [IsProbabilityMeasure μ] (x : I) :
    (optimalInput n).real {x} ≤ Real.exp (-binomialMutualInfo n μ) :=
  (optimalInput_real_singleton_le_exp hn x).trans
    (Real.exp_le_exp.mpr (neg_le_neg (le_binomialCapacity n μ)))

/-- **Equation (127)**: for `1 ≤ n` and `x ∈ supp(P_{X^\star})`,
$-\mathcal{D}(x) = \sum_{y=0}^n P_{Y \mid X}(y \mid x) \log P_{X^\star \mid Y}(x \mid y)$. -/
theorem neg_crestFactor_eq_sum {n : ℕ} (hn : 1 ≤ n) {x : I}
    (hx : x ∈ (optimalInput n).support) :
    -crestFactor n x = ∑ y ∈ Finset.Iic n, (binomialKernel n x).real {y} *
      Real.log ((binomialPosterior n (optimalInput n) y).real {x}) := by
  have hx_pos : 0 < (optimalInput n).real {x} :=
    optimalInput_real_singleton_pos_of_mem_support hn hx
  have hlog_eq {y : ℕ} (hy : y ≤ n) (hky : (binomialKernel n x).real {y} ≠ 0) :
      (binomialPosterior n (optimalInput n) y).real {x} ≠ 0 ∧
        (klDiv (Measure.dirac x) (binomialPosterior n (optimalInput n) y)).toReal =
          -Real.log ((binomialPosterior n (optimalInput n) y).real {x}) := by
    have hp_pos : 0 < (binomialPosterior n (optimalInput n) y).real {x} := by
      rw [binomialPosterior_real_singleton _ (by
          rw [binomialOutput_optimalInput]; exact optimalOutput_singleton_ne_zero hy) x,
        binomialOutput_optimalInput]
      exact div_pos (mul_pos (lt_of_le_of_ne measureReal_nonneg hky.symm) hx_pos)
        (optimalOutput_real_singleton_pos hy)
    have hp_ne : binomialPosterior n (optimalInput n) y {x} ≠ 0 := fun h0 ↦
      hp_pos.ne' (by simp [Measure.real, h0])
    refine ⟨hp_pos.ne', ?_⟩
    rw [klDiv_dirac_eq_of_ne_zero hp_ne, ENNReal.toReal_ofReal
      (neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg measureReal_le_one))]
  have h_eq_sum : crestFactor n x = ∑ y ∈ Finset.Iic n, (binomialKernel n x).real {y} *
      (klDiv (Measure.dirac x) (binomialPosterior n (optimalInput n) y)).toReal := by
    have htop := crestFactorENNReal_ne_top_of_mem_support hn hx
    rw [crestFactor_def, crestFactorENNReal_def]
    rw [crestFactorENNReal_def] at htop
    have hsum_enn : ∫⁻ y, klDiv (Measure.dirac x) (binomialPosterior n (optimalInput n) y)
        ∂binomialKernel n x = ∑ y ∈ Finset.Iic n, (binomialKernel n x) {y} *
        klDiv (Measure.dirac x) (binomialPosterior n (optimalInput n) y) := by
      rw [lintegral_countable', tsum_eq_sum fun y hy ↦ ?_]
      · refine Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
      · have hny : n < y := Nat.lt_of_not_ge (Finset.mem_Iic.not.mp hy)
        have h0 : binomialKernel n x {y} = 0 := by
          rw [binomialKernel_singleton, Nat.choose_eq_zero_of_lt hny]; simp
        rw [h0, mul_zero]
    rw [hsum_enn] at htop ⊢
    rw [ENNReal.toReal_sum fun y _ ↦ ?_]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [ENNReal.toReal_mul, ← Measure.real]
    · by_cases h0 : binomialKernel n x {y} = 0
      · rw [h0, zero_mul]
        exact ENNReal.zero_ne_top
      · exact ENNReal.mul_ne_top (measure_ne_top _ _) (fun htop_y ↦
          htop (ENNReal.sum_eq_top.mpr ⟨y, Finset.mem_Iic.mpr (by
            by_contra hnle
            exact h0 (by rw [binomialKernel_singleton,
              Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hnle)]; simp)),
            by rw [htop_y, ENNReal.mul_top h0]⟩))
  rw [h_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  by_cases hk0 : (binomialKernel n x).real {y} = 0
  · rw [hk0]; ring
  · rw [(hlog_eq (Finset.mem_Iic.mp hy) hk0).2]; ring

/-! ### 2. Proposition (`prop:crest_factor_bounds`, Eqs. (128)–(129)) -/

/-- **Proposition (`\label{prop:crest_factor_bounds}`, First Bound, Eq. (128))**: for `1 ≤ n` and
$x \in \mathrm{supp}(P_{X^\star}) \setminus \{0, 1\}$,
$\frac{(1 - x)^n \log((1 - x)^n) + x^n \log(x^n)}{(1 - x)^n + x^n - 1} \le \mathcal{D}(x)$. -/
theorem crestFactor_ge_first {n : ℕ} (hn : 1 ≤ n) {x : I}
    (hx : x ∈ (optimalInput n).support) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    ((1 - (x : ℝ)) ^ n * Real.log ((1 - (x : ℝ)) ^ n) +
        (x : ℝ) ^ n * Real.log ((x : ℝ) ^ n)) /
      ((1 - (x : ℝ)) ^ n + (x : ℝ) ^ n - 1) ≤ crestFactor n x := by
  have hx0' : 0 < (x : ℝ) := lt_of_le_of_ne (unitInterval.nonneg x)
    (fun h ↦ hx0 (Subtype.ext h.symm))
  have hx1' : (x : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one x)
    (fun h ↦ hx1 (Subtype.ext h))
  have hn2 : 2 ≤ n := by
    by_contra hlt; obtain rfl : n = 1 := by omega
    rw [support_optimalInput_one] at hx
    rcases hx with rfl | rfl <;> contradiction
  have hsub : -crestFactor n x ≤
      (binomialKernel n x).real {0} *
          Real.log ((binomialPosterior n (optimalInput n) 0).real {x}) +
        (binomialKernel n x).real {n} *
          Real.log ((binomialPosterior n (optimalInput n) n).real {x}) := by
    rw [neg_crestFactor_eq_sum hn hx]
    have hsplit : Finset.Iic n = insert 0 (insert n (Finset.Icc 1 (n - 1))) := by
      ext y; simp; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
    have hmid_np : ∑ y ∈ Finset.Icc 1 (n - 1), (binomialKernel n x).real {y} *
        Real.log ((binomialPosterior n (optimalInput n) y).real {x}) ≤ 0 :=
      Finset.sum_nonpos fun y hy ↦ mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg
        (Real.log_nonpos measureReal_nonneg measureReal_le_one)
    linarith
  have hlog_px : Real.log ((optimalInput n).real {x}) + binomialCapacity n = -crestFactor n x := by
    linarith [binomialCapacity_add_crestFactor_eq hn hx]
  have h0_eq : (binomialKernel n x).real {0} = (1 - (x : ℝ)) ^ n := by
    rw [binomialKernel_real_singleton]; simp
  have hn_eq : (binomialKernel n x).real {n} = (x : ℝ) ^ n := by
    rw [binomialKernel_real_singleton]; simp
  have hp0_eq : Real.log ((binomialPosterior n (optimalInput n) 0).real {x}) =
      Real.log ((1 - (x : ℝ)) ^ n) - crestFactor n x := by
    rw [binomialPosterior_real_singleton _ (by
          rw [binomialOutput_optimalInput]
          exact optimalOutput_singleton_ne_zero (Nat.zero_le n)) x,
      binomialOutput_optimalInput, optimalOutput_real_zero_eq_exp_neg hn, h0_eq]
    have hx_prob := optimalInput_real_singleton_pos_of_mem_support hn hx
    have h1x_pow : 0 < (1 - (x : ℝ)) ^ n := pow_pos (sub_pos.mpr hx1') n
    rw [Real.log_div (mul_pos h1x_pow hx_prob).ne' (Real.exp_pos _).ne',
      Real.log_mul h1x_pow.ne' hx_prob.ne', Real.log_exp]
    linarith [hlog_px]
  have hpn_eq : Real.log ((binomialPosterior n (optimalInput n) n).real {x}) =
      Real.log ((x : ℝ) ^ n) - crestFactor n x := by
    rw [binomialPosterior_real_singleton _ (by
          rw [binomialOutput_optimalInput]; exact optimalOutput_singleton_ne_zero le_rfl) x,
      binomialOutput_optimalInput, optimalOutput_real_self_eq_exp_neg hn, hn_eq]
    have hx_prob := optimalInput_real_singleton_pos_of_mem_support hn hx
    have hx_pow : 0 < (x : ℝ) ^ n := pow_pos hx0' n
    rw [Real.log_div (mul_pos hx_pow hx_prob).ne' (Real.exp_pos _).ne',
      Real.log_mul hx_pow.ne' hx_prob.ne', Real.log_exp]
    linarith [hlog_px]
  rw [h0_eq, hn_eq, hp0_eq, hpn_eq] at hsub
  have hden : (1 - (x : ℝ)) ^ n + (x : ℝ) ^ n - 1 < 0 := by
    have hbin : (1 - (x : ℝ)) ^ n + (x : ℝ) ^ n <
        ((1 - (x : ℝ)) + (x : ℝ)) ^ n := by
      have hx_pow_pos : 0 < (1 - (x : ℝ)) ^ (n - 1) * (x : ℝ) :=
        mul_pos (pow_pos (sub_pos.mpr hx1') _) hx0'
      rw [add_pow]
      have hsub_sum : ({0, n} : Finset ℕ) ⊆ Finset.range (n + 1) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      have hterm1 : (0 : ℝ) <
          (n.choose 1 : ℝ) * (1 - (x : ℝ)) ^ 1 * (x : ℝ) ^ (n - 1) :=
        mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
          (pow_pos (sub_pos.mpr hx1') 1)) (pow_pos hx0' _)
      have hsum_eq := Finset.sum_sdiff hsub_sum
        (f := fun m ↦ (1 - (x : ℝ)) ^ m * (x : ℝ) ^ (n - m) * (n.choose m : ℝ))
      have hpair : ∑ m ∈ ({0, n} : Finset ℕ),
          (1 - (x : ℝ)) ^ m * (x : ℝ) ^ (n - m) * (n.choose m : ℝ) =
          (x : ℝ) ^ n + (1 - (x : ℝ)) ^ n := by
        rw [Finset.sum_pair (by omega)]; simp
      have hmem1 : 1 ∈ Finset.range (n + 1) \ ({0, n} : Finset ℕ) := by
        simp; omega
      have hrest : 0 < ∑ m ∈ Finset.range (n + 1) \ ({0, n} : Finset ℕ),
          (1 - (x : ℝ)) ^ m * (x : ℝ) ^ (n - m) * (n.choose m : ℝ) := by
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun m _ ↦
          mul_nonneg (mul_nonneg (pow_nonneg (unitInterval.one_sub_nonneg x) _)
            (pow_nonneg (unitInterval.nonneg x) _)) (Nat.cast_nonneg _)) hmem1)
        exact mul_pos (mul_pos (pow_pos (sub_pos.mpr hx1') 1) (pow_pos hx0' _))
          (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      linarith
    linarith [show (1 - (x : ℝ) + (x : ℝ)) ^ n = 1 by ring]
  rw [div_le_iff_of_neg hden]
  linarith

/-- **Proposition (`\label{prop:crest_factor_bounds}`, Second Bound, ratio form)**: for `1 ≤ n` and
$x \in \mathrm{supp}(P_{X^\star}) \setminus \{1/2\}$,
$\mathbb{E}[\log(1 + P_{Y \mid X}(Y \mid 1 - x) / P_{Y \mid X}(Y \mid x)) \mid X = x]
\le \mathcal{D}(x)$. -/
theorem crestFactor_ge_second_ratio {n : ℕ} (hn : 1 ≤ n) {x : I}
    (hx : x ∈ (optimalInput n).support) (hx_mid : x ≠ midpointUnitInterval) :
    ∑ y ∈ Finset.Iic n, (binomialKernel n x).real {y} *
        Real.log ((binomialKernel n x).real {y} +
          (binomialKernel n (unitInterval.symm x)).real {y}) -
      ∑ y ∈ Finset.Iic n, (binomialKernel n x).real {y} *
        Real.log ((binomialKernel n x).real {y}) ≤ crestFactor n x := by
  have hx_pos := optimalInput_real_singleton_pos_of_mem_support hn hx
  have h1x_pos : (optimalInput n).real {unitInterval.symm x} = (optimalInput n).real {x} :=
    (isCAID_optimalInput n).measureReal_singleton_symm hn x
  have hne : x ≠ unitInterval.symm x := fun h ↦ hx_mid <| Subtype.ext <| by
    have hval := congrArg Subtype.val h
    rw [unitInterval.coe_symm_eq] at hval
    rw [coe_midpointUnitInterval]; linarith
  have hpt (y : ℕ) (hy : y ≤ n) (hk0 : (binomialKernel n x).real {y} ≠ 0) :
      Real.log ((binomialPosterior n (optimalInput n) y).real {x}) ≤
        Real.log ((binomialKernel n x).real {y}) -
          Real.log ((binomialKernel n x).real {y} +
            (binomialKernel n (unitInterval.symm x)).real {y}) := by
    have hk_pos : 0 < (binomialKernel n x).real {y} :=
      lt_of_le_of_ne measureReal_nonneg hk0.symm
    have hs_pos : 0 < (binomialKernel n x).real {y} +
        (binomialKernel n (unitInterval.symm x)).real {y} :=
      add_pos_of_pos_of_nonneg hk_pos measureReal_nonneg
    have hnum_pos : 0 < (optimalInput n).real {x} * (binomialKernel n x).real {y} :=
      mul_pos hx_pos hk_pos
    have hout_ge : (optimalInput n).real {x} *
        ((binomialKernel n x).real {y} +
          (binomialKernel n (unitInterval.symm x)).real {y}) ≤
        (optimalOutput n).real {y} := by
      have hfin := finite_support_optimalInput hn
      have hpair : ({x, unitInterval.symm x} : Finset I) ⊆ hfin.toFinset := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [hfin.mem_toFinset]
        rcases hz with rfl | rfl
        exacts [hx, ((isCAID_optimalInput n).symm_mem_support_iff hn).mpr hx]
      have hint (z : I) : Integrable (fun w : I ↦ (n.choose y : ℝ) * (w : ℝ) ^ y *
          (1 - (w : ℝ)) ^ (n - y)) ((optimalInput n) {z} • Measure.dirac z) :=
        ((by fun_prop : Continuous fun w : I ↦ (n.choose y : ℝ) * (w : ℝ) ^ y *
          (1 - (w : ℝ)) ^ (n - y)).integrable_of_hasCompactSupport
          (.of_compactSpace _)).smul_measure (measure_ne_top _ _)
      conv_rhs =>
        rw [← binomialOutput_optimalInput, binomialOutput_real_singleton,
          eq_sum_dirac_of_finite_support hfin, integral_finsetSum_measure fun z _ ↦ hint z]
      have hterm (z : I) : (∫ w : I, (n.choose y : ℝ) * (w : ℝ) ^ y *
          (1 - (w : ℝ)) ^ (n - y) ∂((optimalInput n) {z} • Measure.dirac z)) =
          (optimalInput n).real {z} * (binomialKernel n z).real {y} := by
        rw [integral_smul_measure, integral_dirac, smul_eq_mul, ← Measure.real,
          ← binomialKernel_real_singleton]
      simp_rw [hterm]
      have hsum_ge : ∑ z ∈ ({x, unitInterval.symm x} : Finset I),
          (optimalInput n).real {z} * (binomialKernel n z).real {y} ≤
          ∑ z ∈ hfin.toFinset, (optimalInput n).real {z} * (binomialKernel n z).real {y} :=
        Finset.sum_le_sum_of_subset_of_nonneg hpair fun _ _ _ ↦
          mul_nonneg measureReal_nonneg measureReal_nonneg
      rw [Finset.sum_pair hne, h1x_pos, ← mul_add] at hsum_ge
      exact hsum_ge
    rw [binomialPosterior_real_singleton _ (by
          rw [binomialOutput_optimalInput]; exact optimalOutput_singleton_ne_zero hy) x,
      binomialOutput_optimalInput]
    have hpost_le : (binomialKernel n x).real {y} * (optimalInput n).real {x} /
        (optimalOutput n).real {y} ≤ (binomialKernel n x).real {y} /
          ((binomialKernel n x).real {y} +
            (binomialKernel n (unitInterval.symm x)).real {y}) := by
      rw [div_le_div_iff₀ (optimalOutput_real_singleton_pos hy) hs_pos]
      nlinarith
    have hpost_pos : 0 < (binomialKernel n x).real {y} * (optimalInput n).real {x} /
        (optimalOutput n).real {y} :=
      div_pos (mul_pos hk_pos hx_pos) (optimalOutput_real_singleton_pos hy)
    exact (Real.log_le_log hpost_pos hpost_le).trans_eq (Real.log_div hk_pos.ne' hs_pos.ne')
  have hneg_le : -crestFactor n x ≤
      ∑ y ∈ Finset.Iic n, (binomialKernel n x).real {y} *
        (Real.log ((binomialKernel n x).real {y}) -
          Real.log ((binomialKernel n x).real {y} +
            (binomialKernel n (unitInterval.symm x)).real {y})) := by
    rw [neg_crestFactor_eq_sum hn hx]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    by_cases hk0 : (binomialKernel n x).real {y} = 0
    · rw [hk0]; simp
    · exact mul_le_mul_of_nonneg_left (hpt y (Finset.mem_Iic.mp hy) hk0) measureReal_nonneg
  simp_rw [mul_sub, Finset.sum_sub_distrib] at hneg_le
  linarith

/-- **Proposition (`\label{prop:crest_factor_bounds}`, Second Bound, Eq. (129))**: for `1 ≤ n`
and $x \in \mathrm{supp}(P_{X^\star}) \setminus \{1/2\}$,
$\mathbb{E}\!\left[\log\left(1 + \left(\frac{x}{1 - x}\right)^{n - 2Y}\right) \middle| X = x\right]
\le \mathcal{D}(x)$. -/
theorem crestFactor_ge_second {n : ℕ} (hn : 1 ≤ n) {x : I}
    (hx : x ∈ (optimalInput n).support) (hx_mid : x ≠ midpointUnitInterval) :
    ∑ y ∈ Finset.Iic n, (binomialKernel n x).real {y} *
        Real.log (1 + ((x : ℝ) / (1 - (x : ℝ))) ^ ((n : ℤ) - 2 * (y : ℤ))) ≤
      crestFactor n x := by
  refine le_trans ?_ (crestFactor_ge_second_ratio hn hx hx_mid)
  refine le_of_eq ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy_le := Finset.mem_Iic.mp hy
  by_cases hx0 : x = 0
  · subst hx0
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [binomialKernel_real_singleton, binomialKernel_real_singleton]
      simp [zpow_natCast, zero_pow (by omega : n ≠ 0)]
    · rw [binomialKernel_real_singleton]
      simp [zero_pow hy0]
  · by_cases hx1 : x = 1
    · subst hx1
      rcases eq_or_ne y n with hy_eq | hyn
      · rw [hy_eq, binomialKernel_real_singleton, binomialKernel_real_singleton]
        simp only [Set.Icc.coe_one, div_zero, Nat.choose_self, Nat.cast_one, one_pow, one_mul,
          sub_self, tsub_self, pow_zero, mul_one, unitInterval.coe_symm_eq, zero_pow (by omega :
          n ≠ 0), add_zero, Real.log_one, sub_self]
        rw [show (n : ℤ) - 2 * (n : ℤ) = -(n : ℤ) by ring, zpow_neg, zpow_natCast,
          zero_pow (by omega : n ≠ 0), inv_zero, add_zero, Real.log_one]
      · rw [binomialKernel_real_singleton]
        simp [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hy_le hyn))]
    · have hx0' : 0 < (x : ℝ) := lt_of_le_of_ne (unitInterval.nonneg x)
        (fun h ↦ hx0 (Subtype.ext h.symm))
      have hx1' : (x : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one x)
        (fun h ↦ hx1 (Subtype.ext h))
      have hk_pos : 0 < (binomialKernel n x).real {y} := binomialKernel_real_pos hy_le hx0' hx1'
      have hsymm_eq : (binomialKernel n (unitInterval.symm x)).real {y} =
          (binomialKernel n x).real {y} *
            ((x : ℝ) / (1 - (x : ℝ))) ^ ((n : ℤ) - 2 * (y : ℤ)) := by
        rw [binomialKernel_real_singleton, binomialKernel_real_singleton, unitInterval.coe_symm_eq,
          sub_sub_cancel]
        have hzpow : ((x : ℝ) / (1 - (x : ℝ))) ^ ((n : ℤ) - 2 * (y : ℤ)) =
            (1 - (x : ℝ)) ^ y * (x : ℝ) ^ (n - y) / ((x : ℝ) ^ y * (1 - (x : ℝ)) ^ (n - y)) := by
          rw [show (n : ℤ) - 2 * (y : ℤ) = ((n - y : ℕ) : ℤ) - (y : ℤ) by omega,
            zpow_sub₀ (div_pos hx0' (sub_pos.mpr hx1')).ne', zpow_natCast, zpow_natCast,
            div_pow, div_pow, div_div_div_eq]
          ring
        rw [hzpow]
        field_simp [hx0'.ne', (sub_pos.mpr hx1').ne']
      rw [hsymm_eq]
      have h1add : 0 < 1 + ((x : ℝ) / (1 - (x : ℝ))) ^ ((n : ℤ) - 2 * (y : ℤ)) := by positivity
      rw [show (binomialKernel n x).real {y} + (binomialKernel n x).real {y} *
          ((x : ℝ) / (1 - (x : ℝ))) ^ ((n : ℤ) - 2 * (y : ℤ)) =
          (binomialKernel n x).real {y} *
            (1 + ((x : ℝ) / (1 - (x : ℝ))) ^ ((n : ℤ) - 2 * (y : ℤ))) by ring,
        Real.log_mul hk_pos.ne' h1add.ne']
      ring

/-! ### 3. Section VI-B remark: non-strict concavity over all distributions on `[0, 1]` -/

/-- **Section VI-B Remark (`main.tex:1408–1412`)**: for `n = 1`, `μ ↦ binomialMutualInfo 1 μ` is
not strictly concave over all probability measures on `unitInterval`: any symmetric input induces
`optimalOutput 1`, so mixing `optimalInput 1` with `(1/2) δ_{1/4} + (1/2) δ_{3/4}` is affine. -/
theorem binomialMutualInfo_not_strictConcave_unitInterval :
    ∃ μ₁ μ₂ : Measure I, IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧ μ₁ ≠ μ₂ ∧
      binomialOutput 1 μ₂ = optimalOutput 1 ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        binomialMutualInfo 1 (ENNReal.ofReal (1 - t) • μ₁ + ENNReal.ofReal t • μ₂) =
          (1 - t) * binomialMutualInfo 1 μ₁ + t * binomialMutualInfo 1 μ₂ := by
  let xq : I := ⟨1 / 4, by norm_num⟩
  let xr : I := ⟨3 / 4, by norm_num⟩
  let μ₁ : Measure I := optimalInput 1
  let μ₂ : Measure I := (2⁻¹ : ℝ≥0∞) • Measure.dirac xq + (2⁻¹ : ℝ≥0∞) • Measure.dirac xr
  have hprob₂ : IsProbabilityMeasure μ₂ := ⟨by
    simp only [μ₂, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [ENNReal.inv_two_add_inv_two]⟩
  have hne : μ₁ ≠ μ₂ := fun heq ↦ by
    have h0 := congrArg (fun ν : Measure I ↦ ν {0}) heq
    have hμ₁0 : μ₁ {0} = 2⁻¹ := by
      rw [show μ₁ = optimalInput 1 from rfl, optimalInput_one, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_singleton 0),
        Measure.dirac_apply' _ (measurableSet_singleton 0),
        Set.indicator_of_notMem (by simp)]
      simp
    have hμ₂0 : μ₂ {0} = 0 := by
      have hx0 : (0 : I) ≠ xq := fun h ↦ by have := congrArg Subtype.val h; norm_num [xq] at this
      have hy0 : (0 : I) ≠ xr := fun h ↦ by have := congrArg Subtype.val h; norm_num [xr] at this
      simp [μ₂, hx0, hy0]
    rw [hμ₁0, hμ₂0] at h0
    exact absurd h0 (by simp)
  have hout₂ : binomialOutput 1 μ₂ = optimalOutput 1 := by
    rw [optimalOutput_one]
    refine Measure.ext_of_singleton fun y ↦ ?_
    rcases eq_or_ne y 0 with rfl | hy0
    · have hr0 : (binomialOutput 1 μ₂).real {0} = 1 / 2 := by
        rw [binomialOutput_add, binomialOutput_smul, binomialOutput_smul, binomialOutput_dirac,
          binomialOutput_dirac, Measure.real, add_apply, smul_apply, smul_apply, smul_eq_mul,
          smul_eq_mul, ENNReal.toReal_add
            (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by norm_num)) (measure_ne_top _ _))
            (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by norm_num)) (measure_ne_top _ _)),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
          binomialKernel_real_singleton, binomialKernel_real_singleton]
        norm_num [xq, xr]
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real, hr0]
      simp [ENNReal.ofReal_inv_of_pos]
    · rcases eq_or_ne y 1 with rfl | hy1
      · have hr1 : (binomialOutput 1 μ₂).real {1} = 1 / 2 := by
          rw [binomialOutput_add, binomialOutput_smul, binomialOutput_smul, binomialOutput_dirac,
            binomialOutput_dirac, Measure.real, add_apply, smul_apply, smul_apply, smul_eq_mul,
            smul_eq_mul, ENNReal.toReal_add
              (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by norm_num)) (measure_ne_top _ _))
              (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by norm_num)) (measure_ne_top _ _)),
            ENNReal.toReal_mul, ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
            binomialKernel_real_singleton, binomialKernel_real_singleton]
          norm_num [xq, xr]
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real, hr1]
        simp [ENNReal.ofReal_inv_of_pos]
      · have hgt : 1 < y := by omega
        rw [binomialOutput_singleton_of_lt _ hgt]
        simp [hy0, hy1]
  refine ⟨μ₁, μ₂, instIsProbabilityMeasureOptimalInput 1, hprob₂, hne, hout₂, fun t ht ↦ ?_⟩
  have hmix := binomialMutualInfo_mixture_sub 1 μ₁ μ₂ ht
  have hout₁ : binomialOutput 1 μ₁ = optimalOutput 1 := binomialOutput_optimalInput 1
  have hout_t : binomialOutput 1 (ENNReal.ofReal (1 - t) • μ₁ + ENNReal.ofReal t • μ₂) =
      optimalOutput 1 := by
    rw [binomialOutput_add, binomialOutput_smul, binomialOutput_smul, hout₁, hout₂, ← add_smul,
      ← ENNReal.ofReal_add (sub_pos.mpr ht.2).le ht.1.le, sub_add_cancel, ENNReal.ofReal_one,
      one_smul]
  rw [hout₁, hout₂, hout_t, klDiv_self, ENNReal.toReal_zero, mul_zero, mul_zero,
    add_zero] at hmix
  linarith

/-! ### 4. Section VI-F: Exact support cardinality formula (`prop:ExactNumSup`) -/

/-- Uniform probability measure on `supp(optimalInput n)` (for `1 ≤ n`; defaults to `δ_0` at
`n = 0`). -/
noncomputable def uniformSupportMeasure (n : ℕ) : Measure I :=
  if hn : 1 ≤ n then
    (((finite_support_optimalInput hn).toFinset.card : ℝ≥0∞)⁻¹) •
      ∑ x ∈ (finite_support_optimalInput hn).toFinset, Measure.dirac x
  else Measure.dirac 0

theorem isProbabilityMeasure_uniformSupportMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformSupportMeasure n) := by
  by_cases hn : 1 ≤ n
  · rw [uniformSupportMeasure, dite_eq_left hn]
    have hcard : (finite_support_optimalInput hn).toFinset.card ≠ 0 := by
      have h0 : (0 : I) ∈ (finite_support_optimalInput hn).toFinset :=
        (finite_support_optimalInput hn).mem_toFinset.mpr
          ((isCAID_optimalInput n).zero_mem_support hn)
      exact (Finset.card_pos.mpr ⟨0, h0⟩).ne'
    refine ⟨?_⟩
    rw [smul_apply, sum_apply]
    simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hcard) (ENNReal.natCast_ne_top _)]
  · rw [uniformSupportMeasure, dite_eq_right hn]
    infer_instance

theorem integral_uniformSupportMeasure {n : ℕ} (hn : 1 ≤ n) (f : I → ℝ) :
    ∫ x, f x ∂uniformSupportMeasure n =
      (∑ x ∈ (finite_support_optimalInput hn).toFinset, f x) /
        ((optimalInput n).support.ncard : ℝ) := by
  rw [uniformSupportMeasure, dite_eq_left hn, integral_smul_measure, integral_finsetSum_measure
    fun _ _ ↦ integrable_dirac (by simp)]
  simp_rw [integral_dirac]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ (finite_support_optimalInput hn), inv_mul_eq_div]

/-- **Proposition**: for `1 ≤ n`,
$|\mathrm{supp}(P_{X^\star})| = \exp(C(n)) / \mathbb{E}[\exp(-\mathcal{D}(U^\star))]$
where `U⋆ ~ uniformSupportMeasure n` on `supp(P_{X⋆})`. -/
theorem optimalInput_support_ncard_eq_exp_div_integral {n : ℕ} (hn : 1 ≤ n) :
    ((optimalInput n).support.ncard : ℝ) =
      Real.exp (binomialCapacity n) /
        ∫ x, Real.exp (-crestFactor n x) ∂uniformSupportMeasure n := by
  have hfin := finite_support_optimalInput hn
  have hcard_pos : (0 : ℝ) < (optimalInput n).support.ncard := by
    have h0 : (0 : I) ∈ hfin.toFinset :=
      hfin.mem_toFinset.mpr ((isCAID_optimalInput n).zero_mem_support hn)
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
  have hsum1 : ∑ x ∈ hfin.toFinset, (optimalInput n).real {x} = 1 := by
    have h1 := measure_univ (μ := optimalInput n)
    have hr := congrArg ENNReal.toReal h1
    rw [← Measure.real, ENNReal.toReal_one] at hr
    conv_lhs at hr => rw [eq_sum_dirac_of_finite_support hfin]
    rw [Measure.real, sum_apply] at hr
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one] at hr
    rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _] at hr
    exact hr
  have hsum_exp : ∑ x ∈ hfin.toFinset, Real.exp (-crestFactor n x) =
      Real.exp (binomialCapacity n) := by
    have hexp : ∑ x ∈ hfin.toFinset, Real.exp (-binomialCapacity n - crestFactor n x) = 1 := by
      rw [← hsum1]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact (optimalInput_real_singleton_eq_exp hn (hfin.mem_toFinset.mp hx)).symm
    have hfac : ∑ x ∈ hfin.toFinset, Real.exp (-binomialCapacity n - crestFactor n x) =
        Real.exp (-binomialCapacity n) * ∑ x ∈ hfin.toFinset, Real.exp (-crestFactor n x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [sub_eq_add_neg, Real.exp_add]
    rw [hfac, Real.exp_neg] at hexp
    have he := congrArg (fun z ↦ Real.exp (binomialCapacity n) * z) hexp
    simp only [mul_one] at he
    rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul] at he
    exact he
  rw [integral_uniformSupportMeasure hn, hsum_exp,
    div_div_eq_mul_div, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

/-- **Equation**: for `1 ≤ n`,
$\exp(C(n)) \le |\mathrm{supp}(P_{X^\star})|$. -/
theorem exp_binomialCapacity_le_support_ncard {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (binomialCapacity n) ≤ ((optimalInput n).support.ncard : ℝ) := by
  have hint_pos : 0 < ∫ x, Real.exp (-crestFactor n x) ∂uniformSupportMeasure n := by
    rw [integral_uniformSupportMeasure hn]
    have hfin := finite_support_optimalInput hn
    have h0 : (0 : I) ∈ hfin.toFinset :=
      hfin.mem_toFinset.mpr ((isCAID_optimalInput n).zero_mem_support hn)
    have hsum_pos : 0 < ∑ x ∈ hfin.toFinset, Real.exp (-crestFactor n x) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, h0⟩
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact div_pos hsum_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩))
  have hint_le_one : ∫ x, Real.exp (-crestFactor n x) ∂uniformSupportMeasure n ≤ 1 := by
    let _ := isProbabilityMeasure_uniformSupportMeasure n
    have hfin := finite_support_optimalInput hn
    have h0 : (0 : I) ∈ hfin.toFinset :=
      hfin.mem_toFinset.mpr ((isCAID_optimalInput n).zero_mem_support hn)
    rw [integral_uniformSupportMeasure hn, Set.ncard_eq_toFinset_card _ hfin,
      div_le_one (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩))]
    have hle : ∑ x ∈ hfin.toFinset, Real.exp (-crestFactor n x) ≤
        ∑ _ ∈ hfin.toFinset, (1 : ℝ) :=
      Finset.sum_le_sum fun x _ ↦ Real.exp_le_one_iff.mpr (by linarith [crestFactor_nonneg n x])
    simpa using hle
  rw [optimalInput_support_ncard_eq_exp_div_integral hn]
  exact (le_div_iff₀ hint_pos).mpr (by nlinarith [Real.exp_pos (binomialCapacity n)])

end Papers.arxiv_2607_02683
