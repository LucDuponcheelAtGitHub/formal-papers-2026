module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Tobias J. Oechtering,
   Mikael Skoglund, "Generalizing the Fano inequality further", arXiv:2601.12027 (v1),
   https://arxiv.org/abs/2601.12027. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.FDivergence.Bernoulli
public import PaperLib.InformationTheory.FDivergence.Csiszar
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity

import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Polyanskiy–Wu Csiszár Binary $f$-Divergences and General Kernel-Mixture Bounds

This module provides local helper infrastructure for the Polyanskiy–Wu recession-completed
Csiszár $f$-divergence `InformationTheory.csiszarFDiv`:

* `Papers.arxiv_2601_12027.csiszarBinaryFDiv`: binary Csiszár $f$-divergence between Bernoulli
  distributions on `unitInterval`, with KL / Pearson $\chi^2$ bridges, Bernoulli monotonicity and
  antitonicity, and joint lower semicontinuity on `unitInterval × unitInterval`.
* `Papers.arxiv_2601_12027.csiszarBinaryFDivSublevelInf`,
  `Papers.arxiv_2601_12027.csiszarBinaryFDivSublevelSup`: closed sublevel endpoints on `[0, 1]`,
  full lower semicontinuity of `q ↦ csiszarBinaryFDivSublevelInf f B q` on all of `unitInterval`
  (including `q = 1`), and antitonicity in the divergence budget `B`.
* `Papers.arxiv_2601_12027.csiszarThresholdFDiv`: one-sided threshold divergence and inversion.
* `Papers.arxiv_2601_12027.csiszarFDiv_compProd_prod_le` and
  `Papers.arxiv_2601_12027.channelMutualInfo_le_lintegral_klDiv_general`: general prior-mixture
  upper bounds `csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) ≤ ∫⁻ m, csiszarFDiv f (κ m) Q ∂μ` and
  `channelMutualInfo μ κ ≤ ∫⁻ m, klDiv (κ m) (κ ∘ₘ μ) ∂μ` on arbitrary measurable spaces without
  `CountableOrCountablyGenerated`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2601_12027

/-! ### Binary Csiszár $f$-divergence on `unitInterval` -/

section CsiszarBinaryFDiv

/-- The binary Polyanskiy–Wu Csiszár $f$-divergence between parameters `p, q : unitInterval`. -/
noncomputable def csiszarBinaryFDiv (f : ℝ → ℝ) (p q : unitInterval) : ℝ≥0∞ :=
  csiszarFDiv f (bernoulliMeasure true false p) (bernoulliMeasure true false q)

/-- Definitional unfolding of `csiszarBinaryFDiv`. -/
theorem csiszarBinaryFDiv_def (f : ℝ → ℝ) (p q : unitInterval) :
    csiszarBinaryFDiv f p q =
      csiszarFDiv f (bernoulliMeasure true false p) (bernoulliMeasure true false q) := by
  rfl

/-- Self-divergence vanishes when `f 1 = 0`. -/
@[simp, grind =]
theorem csiszarBinaryFDiv_self {f : ℝ → ℝ} (hf1 : f 1 = 0) (p : unitInterval) :
    csiszarBinaryFDiv f p p = 0 := by
  rw [csiszarBinaryFDiv_def, csiszarFDiv_self hf1]

private lemma bernoulliMeasure_map_not (p : unitInterval) :
    (bernoulliMeasure true false p).map not =
      bernoulliMeasure true false (unitInterval.symm p) := by
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton b)]
  cases b
  · have hpre : not ⁻¹' ({false} : Set Bool) = {true} := by ext x; cases x <;> simp
    rw [hpre, ← ofReal_measureReal, ← ofReal_measureReal,
      bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp),
      bernoulliMeasure_real_apply_of_notMem_of_mem (unitInterval.symm p)
        (measurableSet_singleton false) (by simp) rfl,
      unitInterval.coe_symm_eq, sub_sub_cancel]
  · have hpre : not ⁻¹' ({true} : Set Bool) = {false} := by ext x; cases x <;> simp
    rw [hpre, ← ofReal_measureReal, ← ofReal_measureReal,
      bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl,
      bernoulliMeasure_real_apply_of_mem_of_notMem (unitInterval.symm p)
        (measurableSet_singleton true) rfl (by simp),
      unitInterval.coe_symm_eq]

/-- Reflection symmetry of `csiszarBinaryFDiv` under `p ↦ 1 - p`. -/
theorem csiszarBinaryFDiv_symm {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (p q : unitInterval) :
    csiszarBinaryFDiv f (unitInterval.symm p) (unitInterval.symm q) =
      csiszarBinaryFDiv f p q := by
  rw [csiszarBinaryFDiv_def, csiszarBinaryFDiv_def, ← bernoulliMeasure_map_not p,
    ← bernoulliMeasure_map_not q]
  refine le_antisymm
    (csiszarFDiv_map_le hf hf1 _ _ Measurable.of_discrete) ?_
  have hback (u : unitInterval) :
      ((bernoulliMeasure true false u).map not).map not = bernoulliMeasure true false u := by
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    simp
  conv_lhs => rw [← hback p, ← hback q]
  exact csiszarFDiv_map_le hf hf1 _ _ Measurable.of_discrete

/-- For interior `q ∈ (0, 1)`, `csiszarBinaryFDiv f p q` coincides with `binaryFDiv f p q`. -/
theorem csiszarBinaryFDiv_eq_binaryFDiv_of_pos_of_lt_one (f : ℝ → ℝ) (p : unitInterval)
    {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    csiszarBinaryFDiv f p q = binaryFDiv f p q := by
  have hQ_pos : ∀ x : Bool, bernoulliMeasure true false q {x} ≠ 0 := fun x ↦ by
    cases x
    · rw [← ofReal_measureReal,
        bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false)
          (by simp) rfl]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hq1)).ne'
    · rw [← ofReal_measureReal,
        bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true)
          rfl (by simp)]
      exact (ENNReal.ofReal_pos.mpr hq0).ne'
  rw [csiszarBinaryFDiv_def,
    csiszarFDiv_of_ac f (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hQ_pos),
    binaryFDiv_def]

/-- **Kullback–Leibler specialization**: `csiszarBinaryFDiv (fun t ↦ t * Real.log t) p q`
coincides unconditionally with `binaryFDiv (fun t ↦ t * Real.log t) p q` (and `binaryKL p q`). -/
@[simp, grind =]
theorem csiszarBinaryFDiv_mul_log (p q : unitInterval) :
    csiszarBinaryFDiv (fun t ↦ t * Real.log t) p q =
      binaryFDiv (fun t ↦ t * Real.log t) p q := by
  rw [csiszarBinaryFDiv_def, csiszarFDiv_mul_log, binaryFDiv_mul_log, binaryKL_def]

/-- **Pearson `χ²` specialization**: `csiszarBinaryFDiv (fun t ↦ (t - 1) ^ 2) p q` coincides
unconditionally with `binaryFDiv (fun t ↦ (t - 1) ^ 2) p q`. -/
@[simp, grind =]
theorem csiszarBinaryFDiv_sub_one_sq (p q : unitInterval) :
    csiszarBinaryFDiv (fun t ↦ (t - 1) ^ 2) p q =
      binaryFDiv (fun t ↦ (t - 1) ^ 2) p q := by
  rw [csiszarBinaryFDiv_def, csiszarFDiv_sub_one_sq, binaryFDiv_sub_one_sq]

private lemma boolKernel_bernoulliMeasure_comp (a₀ a₁ r y : unitInterval)
    (hy : (y : ℝ) = (r : ℝ) * (a₁ : ℝ) + (1 - (r : ℝ)) * (a₀ : ℝ)) :
    Kernel.boolKernel (bernoulliMeasure true false a₀) (bernoulliMeasure true false a₁) ∘ₘ
        bernoulliMeasure true false r =
      bernoulliMeasure true false y := by
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  rw [boolKernel_comp_measure]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hrt : bernoulliMeasure true false r {true} = ENNReal.ofReal (r : ℝ) := by
    rw [← ofReal_measureReal]
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem r (measurableSet_singleton true) rfl (by simp)]
  have hrf : bernoulliMeasure true false r {false} = ENNReal.ofReal (1 - (r : ℝ)) := by
    rw [← ofReal_measureReal]
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem r (measurableSet_singleton false)
      (by simp) rfl]
  cases b
  · have ha₀ : bernoulliMeasure true false a₀ {false} = ENNReal.ofReal (1 - (a₀ : ℝ)) := by
      rw [← ofReal_measureReal,
        bernoulliMeasure_real_apply_of_notMem_of_mem a₀ (measurableSet_singleton false)
          (by simp) rfl]
    have ha₁ : bernoulliMeasure true false a₁ {false} = ENNReal.ofReal (1 - (a₁ : ℝ)) := by
      rw [← ofReal_measureReal,
        bernoulliMeasure_real_apply_of_notMem_of_mem a₁ (measurableSet_singleton false)
          (by simp) rfl]
    have hyf : bernoulliMeasure true false y {false} = ENNReal.ofReal (1 - (y : ℝ)) := by
      rw [← ofReal_measureReal,
        bernoulliMeasure_real_apply_of_notMem_of_mem y (measurableSet_singleton false)
          (by simp) rfl]
    rw [hrt, hrf, ha₀, ha₁, hyf,
      ← ENNReal.ofReal_mul r.2.1,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr r.2.2),
      ← ENNReal.ofReal_add (mul_nonneg r.2.1 (sub_nonneg.mpr a₁.2.2))
        (mul_nonneg (sub_nonneg.mpr r.2.2) (sub_nonneg.mpr a₀.2.2))]
    congr 1
    linarith
  · have ha₀ : bernoulliMeasure true false a₀ {true} = ENNReal.ofReal (a₀ : ℝ) := by
      rw [← ofReal_measureReal,
        bernoulliMeasure_real_apply_of_mem_of_notMem a₀ (measurableSet_singleton true) rfl
          (by simp)]
    have ha₁ : bernoulliMeasure true false a₁ {true} = ENNReal.ofReal (a₁ : ℝ) := by
      rw [← ofReal_measureReal,
        bernoulliMeasure_real_apply_of_mem_of_notMem a₁ (measurableSet_singleton true) rfl
          (by simp)]
    have hyt : bernoulliMeasure true false y {true} = ENNReal.ofReal (y : ℝ) := by
      rw [← ofReal_measureReal,
        bernoulliMeasure_real_apply_of_mem_of_notMem y (measurableSet_singleton true) rfl
          (by simp)]
    rw [hrt, hrf, ha₀, ha₁, hyt,
      ← ENNReal.ofReal_mul r.2.1,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr r.2.2),
      ← ENNReal.ofReal_add (mul_nonneg r.2.1 a₁.2.1)
        (mul_nonneg (sub_nonneg.mpr r.2.2) a₀.2.1)]
    congr 1
    linarith

/-- **Bernoulli monotonicity on `[q, 1]`** for `csiszarBinaryFDiv`. -/
theorem csiszarBinaryFDiv_le_of_le_of_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {p₁ p₂ q : unitInterval} (hq : q ≤ p₁) (hp : p₁ ≤ p₂) :
    csiszarBinaryFDiv f p₁ q ≤ csiszarBinaryFDiv f p₂ q := by
  rcases eq_or_lt_of_le hp with rfl | hp_lt
  · exact le_rfl
  have hq_le : (q : ℝ) ≤ (p₁ : ℝ) := hq
  have hp_lt' : (p₁ : ℝ) < (p₂ : ℝ) := hp_lt
  have hden : 0 < (p₂ : ℝ) - (q : ℝ) := sub_pos.mpr (hq_le.trans_lt hp_lt')
  let θ : ℝ := ((p₁ : ℝ) - q) / ((p₂ : ℝ) - q)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hq_le) hden.le
  have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hp_lt'.le (q : ℝ))
  have ha₀_mem : (1 - θ) * (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (sub_nonneg.mpr hθ1) q.2.1,
      (mul_le_of_le_one_right (sub_nonneg.mpr hθ1) q.2.2).trans (sub_le_self 1 hθ0)⟩
  have ha₁_mem : (1 - θ) * (q : ℝ) + θ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) q.2.1) hθ0, by nlinarith [q.2.2]⟩
  let a₀ : unitInterval := ⟨(1 - θ) * (q : ℝ), ha₀_mem⟩
  let a₁ : unitInterval := ⟨(1 - θ) * (q : ℝ) + θ, ha₁_mem⟩
  let κ : Kernel Bool Bool :=
    Kernel.boolKernel (bernoulliMeasure true false a₀) (bernoulliMeasure true false a₁)
  have hκq : κ ∘ₘ bernoulliMeasure true false q = bernoulliMeasure true false q := by
    refine boolKernel_bernoulliMeasure_comp a₀ a₁ q q ?_
    dsimp [a₀, a₁]
    ring
  have hκp₂ : κ ∘ₘ bernoulliMeasure true false p₂ = bernoulliMeasure true false p₁ := by
    refine boolKernel_bernoulliMeasure_comp a₀ a₁ p₂ p₁ ?_
    dsimp [a₀, a₁, θ]
    field_simp [hden.ne']
    ring
  rw [csiszarBinaryFDiv_def, csiszarBinaryFDiv_def]
  conv_lhs => rw [← hκp₂, ← hκq]
  exact csiszarFDiv_comp_right_le hf hf1
    (bernoulliMeasure true false p₂) (bernoulliMeasure true false q) κ

/-- **Bernoulli antitonicity on `[0, q]`** for `csiszarBinaryFDiv`. -/
theorem csiszarBinaryFDiv_le_of_le_of_le' {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {p₁ p₂ q : unitInterval} (hp : p₁ ≤ p₂) (hq : p₂ ≤ q) :
    csiszarBinaryFDiv f p₂ q ≤ csiszarBinaryFDiv f p₁ q := by
  rw [← csiszarBinaryFDiv_symm hf hf1 p₂ q, ← csiszarBinaryFDiv_symm hf hf1 p₁ q]
  exact csiszarBinaryFDiv_le_of_le_of_le hf hf1 (unitInterval.symm_le_symm.mpr hq)
    (unitInterval.symm_le_symm.mpr hp)

/-- For `f` convex on `(0, ∞)` with `f 1 = 0` and fixed `q : unitInterval`,
`p ↦ csiszarBinaryFDiv f p q` is monotone on `Set.Ici q`. -/
theorem monotoneOn_csiszarBinaryFDiv_Ici {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (q : unitInterval) :
    MonotoneOn (fun p ↦ csiszarBinaryFDiv f p q) (Set.Ici q) :=
  fun _ hp₁ _ _ hp ↦ csiszarBinaryFDiv_le_of_le_of_le hf hf1 hp₁ hp

/-- For `f` convex on `(0, ∞)` with `f 1 = 0` and fixed `q : unitInterval`,
`p ↦ csiszarBinaryFDiv f p q` is antitone on `Set.Iic q`. -/
theorem antitoneOn_csiszarBinaryFDiv_Iic {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (q : unitInterval) :
    AntitoneOn (fun p ↦ csiszarBinaryFDiv f p q) (Set.Iic q) :=
  fun _ _ _ hp₂ hp ↦ csiszarBinaryFDiv_le_of_le_of_le' hf hf1 hp hp₂

private lemma csiszarBinaryFDiv_eq_perspective {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (p q : unitInterval) :
    csiszarBinaryFDiv f p q =
      csiszarPerspective f (p : ℝ) (q : ℝ) + csiszarPerspective f (1 - (p : ℝ)) (1 - (q : ℝ)) := by
  let ξ : Measure Bool := Measure.count
  have hξ_fin : IsFiniteMeasure ξ := ⟨by simp [ξ]⟩
  have hξ_pos : ∀ x : Bool, ξ {x} ≠ 0 := fun x ↦ by simp [ξ]
  have hp_ac : bernoulliMeasure true false p ≪ ξ :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hξ_pos
  have hq_ac : bernoulliMeasure true false q ≪ ξ :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hξ_pos
  rw [csiszarBinaryFDiv_def, csiszarFDiv_eq_lintegral_of_ac hf hp_ac hq_ac,
    lintegral_fintype, Fintype.sum_bool]
  have hrn_true (u : unitInterval) :
      ((bernoulliMeasure true false u).rnDeriv ξ true).toReal = (u : ℝ) := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hξ_pos true) (measure_ne_top ξ {true}),
      ENNReal.toReal_div, ← Measure.real_def, ← Measure.real_def]
    have hξ_real : ξ.real {true} = 1 := by simp [ξ, Measure.real_def]
    rw [hξ_real, div_one]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem u
      (measurableSet_singleton true) rfl (by simp)
  have hrn_false (u : unitInterval) :
      ((bernoulliMeasure true false u).rnDeriv ξ false).toReal = 1 - (u : ℝ) := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hξ_pos false) (measure_ne_top ξ {false}),
      ENNReal.toReal_div, ← Measure.real_def, ← Measure.real_def]
    have hξ_real : ξ.real {false} = 1 := by simp [ξ, Measure.real_def]
    rw [hξ_real, div_one]
    exact bernoulliMeasure_real_apply_of_notMem_of_mem u (measurableSet_singleton false)
      (by simp) rfl
  have hξt : ξ {true} = 1 := by simp [ξ]
  have hξf : ξ {false} = 1 := by simp [ξ]
  rw [hrn_false p, hrn_false q, hrn_true p, hrn_true q, hξf, hξt]
  simp only [mul_one]

/-- **Joint lower semicontinuity** of `(p, q) ↦ csiszarBinaryFDiv f p q` on
`unitInterval × unitInterval`. -/
theorem lowerSemicontinuous_csiszarBinaryFDiv_prod {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) :
    LowerSemicontinuous (fun z : unitInterval × unitInterval ↦ csiszarBinaryFDiv f z.1 z.2) := by
  have hcongr : (fun z : unitInterval × unitInterval ↦ csiszarBinaryFDiv f z.1 z.2) =
      fun z : unitInterval × unitInterval ↦
        (⨆ r : {r : ℚ // (0 : ℝ) < r},
          ENNReal.ofReal (max 0 (fDivRightSlope f (fDivSubgrad f) r * (z.1 : ℝ) +
            (f r - fDivSubgrad f * ((r : ℝ) - 1) -
              fDivRightSlope f (fDivSubgrad f) r * r) * (z.2 : ℝ)))) +
        (⨆ r : {r : ℚ // (0 : ℝ) < r},
          ENNReal.ofReal (max 0 (fDivRightSlope f (fDivSubgrad f) r * (1 - (z.1 : ℝ)) +
            (f r - fDivSubgrad f * ((r : ℝ) - 1) -
              fDivRightSlope f (fDivSubgrad f) r * r) * (1 - (z.2 : ℝ))))) := by
    ext z
    rw [csiszarBinaryFDiv_eq_perspective hf z.1 z.2,
      csiszarPerspective_eq_iSup_affine hf hf1 z.1.2.1 z.2.2.1,
      csiszarPerspective_eq_iSup_affine hf hf1 (sub_nonneg.mpr z.1.2.2) (sub_nonneg.mpr z.2.2.2)]
  rw [hcongr]
  refine LowerSemicontinuous.add (lowerSemicontinuous_iSup fun r ↦ ?_)
    (lowerSemicontinuous_iSup fun r ↦ ?_)
  · exact (ENNReal.continuous_ofReal.comp (Continuous.max continuous_const
      ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).add
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))).lowerSemicontinuous
  · exact (ENNReal.continuous_ofReal.comp (Continuous.max continuous_const
      ((continuous_const.mul (continuous_const.sub
        (continuous_subtype_val.comp continuous_fst))).add
        (continuous_const.mul (continuous_const.sub
          (continuous_subtype_val.comp continuous_snd)))))).lowerSemicontinuous

/-- Lower semicontinuity in the first argument `p ↦ csiszarBinaryFDiv f p q`. -/
theorem lowerSemicontinuous_csiszarBinaryFDiv {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (q : unitInterval) :
    LowerSemicontinuous (fun p ↦ csiszarBinaryFDiv f p q) :=
  (lowerSemicontinuous_csiszarBinaryFDiv_prod hf hf1).comp (continuous_id.prodMk continuous_const)

end CsiszarBinaryFDiv

/-! ### Sublevel interval endpoints, full lower semicontinuity, and threshold inversion -/

section CsiszarSublevel

/-- Lower endpoint of the `B`-sublevel interval of `p ↦ csiszarBinaryFDiv f p q` in `[0, 1]`. -/
noncomputable def csiszarBinaryFDivSublevelInf (f : ℝ → ℝ) (B : ℝ≥0∞) (q : unitInterval) : ℝ :=
  sInf {a : ℝ | ∃ ha : a ∈ Set.Icc (0 : ℝ) 1, csiszarBinaryFDiv f ⟨a, ha⟩ q ≤ B}

/-- Upper endpoint of the `B`-sublevel interval of `p ↦ csiszarBinaryFDiv f p q` in `[0, 1]`. -/
noncomputable def csiszarBinaryFDivSublevelSup (f : ℝ → ℝ) (B : ℝ≥0∞) (q : unitInterval) : ℝ :=
  sSup {a : ℝ | ∃ ha : a ∈ Set.Icc (0 : ℝ) 1, csiszarBinaryFDiv f ⟨a, ha⟩ q ≤ B}

/-- Definitional unfolding of `csiszarBinaryFDivSublevelInf`. -/
theorem csiszarBinaryFDivSublevelInf_def (f : ℝ → ℝ) (B : ℝ≥0∞) (q : unitInterval) :
    csiszarBinaryFDivSublevelInf f B q =
      sInf {a : ℝ | ∃ ha : a ∈ Set.Icc (0 : ℝ) 1, csiszarBinaryFDiv f ⟨a, ha⟩ q ≤ B} := by rfl

/-- Definitional unfolding of `csiszarBinaryFDivSublevelSup`. -/
theorem csiszarBinaryFDivSublevelSup_def (f : ℝ → ℝ) (B : ℝ≥0∞) (q : unitInterval) :
    csiszarBinaryFDivSublevelSup f B q =
      sSup {a : ℝ | ∃ ha : a ∈ Set.Icc (0 : ℝ) 1, csiszarBinaryFDiv f ⟨a, ha⟩ q ≤ B} := by rfl

/-- `csiszarBinaryFDivSublevelInf f B q` always lies in `[0, 1]`. -/
theorem csiszarBinaryFDivSublevelInf_mem_Icc (f : ℝ → ℝ) (B : ℝ≥0∞) (q : unitInterval) :
    csiszarBinaryFDivSublevelInf f B q ∈ Set.Icc (0 : ℝ) 1 := by
  rw [csiszarBinaryFDivSublevelInf_def]
  set S : Set ℝ := {a : ℝ | ∃ ha : a ∈ Set.Icc (0 : ℝ) 1, csiszarBinaryFDiv f ⟨a, ha⟩ q ≤ B}
  have hbdd : BddBelow S := ⟨0, fun _ ⟨hb, _⟩ ↦ hb.1⟩
  rcases S.eq_empty_or_nonempty with hS | hSne
  · simp [hS]
  · refine ⟨le_csInf hSne fun _ ⟨hb, _⟩ ↦ hb.1, ?_⟩
    rcases hSne with ⟨a, ha⟩
    exact (csInf_le hbdd ha).trans ha.1.2

/-- `csiszarBinaryFDivSublevelSup f B q` always lies in `[0, 1]`. -/
theorem csiszarBinaryFDivSublevelSup_mem_Icc (f : ℝ → ℝ) (B : ℝ≥0∞) (q : unitInterval) :
    csiszarBinaryFDivSublevelSup f B q ∈ Set.Icc (0 : ℝ) 1 := by
  rw [csiszarBinaryFDivSublevelSup_def]
  set S : Set ℝ := {a : ℝ | ∃ ha : a ∈ Set.Icc (0 : ℝ) 1, csiszarBinaryFDiv f ⟨a, ha⟩ q ≤ B}
  have hbdd : BddAbove S := ⟨1, fun _ ⟨hb, _⟩ ↦ hb.2⟩
  rcases S.eq_empty_or_nonempty with hS | hSne
  · simp [hS]
  · refine ⟨?_, csSup_le hSne fun _ ⟨hb, _⟩ ↦ hb.2⟩
    rcases hSne with ⟨a, ha⟩
    exact ha.1.1.trans (le_csSup hbdd ha)

/-- Any `p` satisfying `csiszarBinaryFDiv f p q ≤ B` bounds `csiszarBinaryFDivSublevelInf f B q`
from above. -/
theorem csiszarBinaryFDivSublevelInf_le_of_le (f : ℝ → ℝ) (B : ℝ≥0∞) {p q : unitInterval}
    (hp : csiszarBinaryFDiv f p q ≤ B) :
    csiszarBinaryFDivSublevelInf f B q ≤ (p : ℝ) := by
  rw [csiszarBinaryFDivSublevelInf_def]
  exact csInf_le ⟨0, fun _ ha ↦ ha.1.1⟩ ⟨p.2, hp⟩

/-- Any `p` satisfying `csiszarBinaryFDiv f p q ≤ B` bounds `csiszarBinaryFDivSublevelSup f B q`
from below. -/
theorem le_csiszarBinaryFDivSublevelSup_of_le (f : ℝ → ℝ) (B : ℝ≥0∞) {p q : unitInterval}
    (hp : csiszarBinaryFDiv f p q ≤ B) :
    (p : ℝ) ≤ csiszarBinaryFDivSublevelSup f B q := by
  rw [csiszarBinaryFDivSublevelSup_def]
  exact le_csSup ⟨1, fun _ ha ↦ ha.1.2⟩ ⟨p.2, hp⟩

/-- When `f 1 = 0`, `csiszarBinaryFDivSublevelInf f B q ≤ q`. -/
theorem csiszarBinaryFDivSublevelInf_le_self {f : ℝ → ℝ} (hf1 : f 1 = 0) (B : ℝ≥0∞)
    (q : unitInterval) :
    csiszarBinaryFDivSublevelInf f B q ≤ (q : ℝ) :=
  csiszarBinaryFDivSublevelInf_le_of_le f B (by simp [hf1])

/-- When `f 1 = 0`, `q ≤ csiszarBinaryFDivSublevelSup f B q`. -/
theorem self_le_csiszarBinaryFDivSublevelSup {f : ℝ → ℝ} (hf1 : f 1 = 0) (B : ℝ≥0∞)
    (q : unitInterval) :
    (q : ℝ) ≤ csiszarBinaryFDivSublevelSup f B q :=
  le_csiszarBinaryFDivSublevelSup_of_le f B (by simp [hf1])

/-- Antitonicity of `csiszarBinaryFDivSublevelInf` in the divergence budget `B`. -/
theorem csiszarBinaryFDivSublevelInf_anti {f : ℝ → ℝ} (hf1 : f 1 = 0) {B₁ B₂ : ℝ≥0∞}
    (hB : B₁ ≤ B₂) (q : unitInterval) :
    csiszarBinaryFDivSublevelInf f B₂ q ≤ csiszarBinaryFDivSublevelInf f B₁ q := by
  rw [csiszarBinaryFDivSublevelInf_def, csiszarBinaryFDivSublevelInf_def]
  exact csInf_le_csInf ⟨0, fun _ ha ↦ ha.1.1⟩
    ⟨(q : ℝ), q.2, by simp [hf1]⟩
    fun a ⟨ha, hle⟩ ↦ ⟨ha, hle.trans hB⟩

/-- Monotonicity of `csiszarBinaryFDivSublevelSup` in the divergence budget `B`. -/
theorem csiszarBinaryFDivSublevelSup_mono {f : ℝ → ℝ} (hf1 : f 1 = 0) {B₁ B₂ : ℝ≥0∞}
    (hB : B₁ ≤ B₂) (q : unitInterval) :
    csiszarBinaryFDivSublevelSup f B₁ q ≤ csiszarBinaryFDivSublevelSup f B₂ q := by
  rw [csiszarBinaryFDivSublevelSup_def, csiszarBinaryFDivSublevelSup_def]
  exact csSup_le_csSup ⟨1, fun _ ha ↦ ha.1.2⟩
    ⟨(q : ℝ), q.2, by simp [hf1]⟩
    fun a ⟨ha, hle⟩ ↦ ⟨ha, hle.trans hB⟩

private lemma isClosed_csiszarSublevel_image {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (B : ℝ≥0∞) (q : unitInterval) :
    IsClosed {a : ℝ | ∃ ha : a ∈ Set.Icc (0 : ℝ) 1, csiszarBinaryFDiv f ⟨a, ha⟩ q ≤ B} := by
  have hcl : IsClosed {p : unitInterval | csiszarBinaryFDiv f p q ≤ B} :=
    (lowerSemicontinuous_csiszarBinaryFDiv hf hf1 q).isClosed_preimage B
  have himg : {a : ℝ | ∃ ha : a ∈ Set.Icc (0 : ℝ) 1, csiszarBinaryFDiv f ⟨a, ha⟩ q ≤ B} =
      Subtype.val '' {p : unitInterval | csiszarBinaryFDiv f p q ≤ B} := by
    ext a
    constructor
    · rintro ⟨ha, hle⟩; exact ⟨⟨a, ha⟩, hle, rfl⟩
    · rintro ⟨⟨a, ha⟩, hle, rfl⟩; exact ⟨ha, hle⟩
  rw [himg]
  exact (hcl.isCompact.image continuous_subtype_val).isClosed

/-- For `f` convex on `(0, ∞)` with `f 1 = 0`, `csiszarBinaryFDivSublevelInf f B q` attains the
divergence bound `B`. -/
theorem csiszarBinaryFDiv_csiszarBinaryFDivSublevelInf_le {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (B : ℝ≥0∞) (q : unitInterval) :
    csiszarBinaryFDiv f
      ⟨csiszarBinaryFDivSublevelInf f B q, csiszarBinaryFDivSublevelInf_mem_Icc f B q⟩ q ≤ B := by
  have hmem : csiszarBinaryFDivSublevelInf f B q ∈
      {a : ℝ | ∃ ha : a ∈ Set.Icc (0 : ℝ) 1, csiszarBinaryFDiv f ⟨a, ha⟩ q ≤ B} :=
    (isClosed_csiszarSublevel_image hf hf1 B q).csInf_mem
      ⟨(q : ℝ), q.2, by simp [hf1]⟩ ⟨0, fun _ ha ↦ ha.1.1⟩
  exact hmem.2

/-- For `f` convex on `(0, ∞)` with `f 1 = 0`, `csiszarBinaryFDivSublevelSup f B q` attains the
divergence bound `B`. -/
theorem csiszarBinaryFDiv_csiszarBinaryFDivSublevelSup_le {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (B : ℝ≥0∞) (q : unitInterval) :
    csiszarBinaryFDiv f
      ⟨csiszarBinaryFDivSublevelSup f B q, csiszarBinaryFDivSublevelSup_mem_Icc f B q⟩ q ≤ B := by
  have hmem : csiszarBinaryFDivSublevelSup f B q ∈
      {a : ℝ | ∃ ha : a ∈ Set.Icc (0 : ℝ) 1, csiszarBinaryFDiv f ⟨a, ha⟩ q ≤ B} :=
    (isClosed_csiszarSublevel_image hf hf1 B q).csSup_mem
      ⟨(q : ℝ), q.2, by simp [hf1]⟩ ⟨1, fun _ ha ↦ ha.1.2⟩
  exact hmem.2

/-- **Closed sublevel interval characterization** for `csiszarBinaryFDiv`. -/
theorem mem_Icc_csiszarBinaryFDivSublevel_iff {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (B : ℝ≥0∞) (p q : unitInterval) :
    (p : ℝ) ∈ Set.Icc (csiszarBinaryFDivSublevelInf f B q)
        (csiszarBinaryFDivSublevelSup f B q) ↔
      csiszarBinaryFDiv f p q ≤ B := by
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun hp ↦ ⟨csiszarBinaryFDivSublevelInf_le_of_le f B hp,
    le_csiszarBinaryFDivSublevelSup_of_le f B hp⟩⟩
  let pInf : unitInterval :=
    ⟨csiszarBinaryFDivSublevelInf f B q, csiszarBinaryFDivSublevelInf_mem_Icc f B q⟩
  let pSup : unitInterval :=
    ⟨csiszarBinaryFDivSublevelSup f B q, csiszarBinaryFDivSublevelSup_mem_Icc f B q⟩
  rcases le_total p q with hpq | hqp
  · exact (csiszarBinaryFDiv_le_of_le_of_le' hf hf1 (show pInf ≤ p from hlo) hpq).trans
      (csiszarBinaryFDiv_csiszarBinaryFDivSublevelInf_le hf hf1 B q)
  · exact (csiszarBinaryFDiv_le_of_le_of_le hf hf1 hqp (show p ≤ pSup from hhi)).trans
      (csiszarBinaryFDiv_csiszarBinaryFDivSublevelSup_le hf hf1 B q)

/-- **Full lower semicontinuity** of `q ↦ csiszarBinaryFDivSublevelInf f B q` on all of
`unitInterval` (including `q = 0` and `q = 1`). -/
theorem lowerSemicontinuous_csiszarBinaryFDivSublevelInf {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (B : ℝ≥0∞) :
    LowerSemicontinuous (fun q : unitInterval ↦ csiszarBinaryFDivSublevelInf f B q) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  rw [← isSeqClosed_iff_isClosed]
  intro qseq q hqseq hqtend
  let aseq : ℕ → unitInterval := fun n ↦
    ⟨csiszarBinaryFDivSublevelInf f B (qseq n), csiszarBinaryFDivSublevelInf_mem_Icc f B (qseq n)⟩
  obtain ⟨a, _, φ, hφ, hatend⟩ := isCompact_univ.tendsto_subseq (x := aseq) (fun _ ↦ Set.mem_univ _)
  have ha_le : (a : ℝ) ≤ r :=
    le_of_tendsto (continuous_subtype_val.continuousAt.tendsto.comp hatend)
      (Eventually.of_forall fun n ↦ hqseq (φ n))
  have hpair_tend : Tendsto (fun n ↦ (aseq (φ n), qseq (φ n))) atTop (𝓝 (a, q)) := by
    rw [nhds_prod_eq]
    exact hatend.prodMk (hqtend.comp hφ.tendsto_atTop)
  have hcl : IsClosed {z : unitInterval × unitInterval | csiszarBinaryFDiv f z.1 z.2 ≤ B} :=
    (lowerSemicontinuous_csiszarBinaryFDiv_prod hf hf1).isClosed_preimage B
  have haq_mem : csiszarBinaryFDiv f a q ≤ B :=
    hcl.mem_of_tendsto hpair_tend (Eventually.of_forall fun n ↦
      csiszarBinaryFDiv_csiszarBinaryFDivSublevelInf_le hf hf1 B (qseq (φ n)))
  exact (csiszarBinaryFDivSublevelInf_le_of_le f B haq_mem).trans ha_le

/-- One-sided threshold Csiszár binary $f$-divergence `csiszarThresholdFDiv f θ p`, equal to
`csiszarBinaryFDiv f θ p` when `p ≤ θ` and `0` otherwise. -/
noncomputable def csiszarThresholdFDiv (f : ℝ → ℝ) (θ p : unitInterval) : ℝ≥0∞ :=
  if p ≤ θ then csiszarBinaryFDiv f θ p else 0

/-- Definitional unfolding of `csiszarThresholdFDiv`. -/
theorem csiszarThresholdFDiv_def (f : ℝ → ℝ) (θ p : unitInterval) :
    csiszarThresholdFDiv f θ p = if p ≤ θ then csiszarBinaryFDiv f θ p else 0 := by rfl

/-- Evaluation of `csiszarThresholdFDiv f θ p` when `p ≤ θ`. -/
theorem csiszarThresholdFDiv_of_le (f : ℝ → ℝ) {θ p : unitInterval} (hp : p ≤ θ) :
    csiszarThresholdFDiv f θ p = csiszarBinaryFDiv f θ p := by
  rw [csiszarThresholdFDiv_def, ite_eq_left hp]

/-- Evaluation of `csiszarThresholdFDiv f θ p` when `θ < p`. -/
theorem csiszarThresholdFDiv_of_gt (f : ℝ → ℝ) {θ p : unitInterval} (hp : θ < p) :
    csiszarThresholdFDiv f θ p = 0 := by
  rw [csiszarThresholdFDiv_def, ite_eq_right (not_le.mpr hp)]

/-- **One-sided threshold inversion** for `csiszarBinaryFDiv`. -/
theorem le_of_csiszarBinaryFDiv_le_of_lt_csiszarThresholdFDiv {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {p q θ : unitInterval} {B : ℝ≥0∞}
    (hpq : csiszarBinaryFDiv f p q ≤ B) (hB : B < csiszarThresholdFDiv f θ q) : p ≤ θ := by
  have hpos : 0 < csiszarThresholdFDiv f θ q := bot_le.trans_lt hB
  have hqθ : q ≤ θ := by
    by_contra hnot
    rw [csiszarThresholdFDiv_of_gt f (lt_of_not_ge hnot)] at hpos
    exact lt_irrefl 0 hpos
  rw [csiszarThresholdFDiv_of_le f hqθ] at hB
  by_contra hnot
  have hθp : θ < p := lt_of_not_ge hnot
  exact (hpq.trans_lt hB).not_ge (csiszarBinaryFDiv_le_of_le_of_le hf hf1 hqθ hθp.le)

/-- **Explicit KL sublevel infimum lower bound** for `csiszarBinaryFDivSublevelInf`. -/
theorem sub_sqrt_le_csiszarBinaryFDivSublevelInf_mul_log (B : ℝ) (q : unitInterval) :
    max 0 ((q : ℝ) - √(B / 2)) ≤
      csiszarBinaryFDivSublevelInf (fun t ↦ t * Real.log t) (ENNReal.ofReal B) q := by
  have heq : csiszarBinaryFDivSublevelInf (fun t ↦ t * Real.log t) (ENNReal.ofReal B) q =
      binaryFDivSublevelInf (fun t ↦ t * Real.log t) (ENNReal.ofReal B) q := by
    simp [csiszarBinaryFDivSublevelInf_def, binaryFDivSublevelInf_def, csiszarBinaryFDiv_mul_log]
  rw [heq]
  exact sub_sqrt_le_binaryFDivSublevelInf_mul_log B q

end CsiszarSublevel

/-! ### General prior-mixture inequality without `CountableOrCountablyGenerated` -/

section GeneralKernelMixture

private lemma measurableSet_prod_empty {ℳ 𝒳 : Type*}
    [mℳ : MeasurableSpace ℳ] [m𝒳₀ : MeasurableSpace 𝒳] :
    MeasurableSet (∅ : Set (ℳ × 𝒳)) :=
  MeasurableSet.empty

private lemma measurableSet_prod_compl {ℳ 𝒳 : Type*}
    [mℳ : MeasurableSpace ℳ] [m𝒳₀ : MeasurableSpace 𝒳] {F : Set (ℳ × 𝒳)}
    (h : MeasurableSet F) : MeasurableSet Fᶜ :=
  h.compl

private lemma measurableSet_prod_iUnion {ℳ 𝒳 : Type*}
    [mℳ : MeasurableSpace ℳ] [m𝒳₀ : MeasurableSpace 𝒳] {f : ℕ → Set (ℳ × 𝒳)}
    (h : ∀ n, MeasurableSet (f n)) : MeasurableSet (⋃ n, f n) :=
  MeasurableSet.iUnion h

private lemma measurableSet_prod_fst {ℳ 𝒳 : Type*}
    [mℳ : MeasurableSpace ℳ] [m𝒳₀ : MeasurableSpace 𝒳] {A : Set ℳ}
    (h : MeasurableSet A) : MeasurableSet (Prod.fst ⁻¹' A : Set (ℳ × 𝒳)) :=
  measurable_fst h

private lemma measurableSet_prod_snd {ℳ 𝒳 : Type*}
    [mℳ : MeasurableSpace ℳ] [m𝒳₀ : MeasurableSpace 𝒳] {B : Set 𝒳}
    (h : MeasurableSet B) : MeasurableSet (Prod.snd ⁻¹' B : Set (ℳ × 𝒳)) :=
  measurable_snd h

private lemma exists_countable_factor_measurableSet {ℳ 𝒳 : Type*}
    [mℳ : MeasurableSpace ℳ] (m𝒳 : MeasurableSpace 𝒳) {E : Set (ℳ × 𝒳)}
    (hE : @MeasurableSet (ℳ × 𝒳) (mℳ.prod m𝒳) E) :
    ∃ 𝒞 : Set (Set 𝒳), 𝒞.Countable ∧ (∀ s ∈ 𝒞, @MeasurableSet 𝒳 m𝒳 s) ∧
      @MeasurableSet (ℳ × 𝒳) (mℳ.prod (MeasurableSpace.generateFrom 𝒞)) E := by
  let P : Set (ℳ × 𝒳) → Prop := fun F ↦
    ∃ 𝒞 : Set (Set 𝒳), 𝒞.Countable ∧ (∀ s ∈ 𝒞, @MeasurableSet 𝒳 m𝒳 s) ∧
      @MeasurableSet (ℳ × 𝒳) (mℳ.prod (MeasurableSpace.generateFrom 𝒞)) F
  let mP : MeasurableSpace (ℳ × 𝒳) := {
    MeasurableSet' := P
    measurableSet_empty :=
      ⟨∅, Set.countable_empty, fun _ h ↦ h.elim,
        @measurableSet_prod_empty ℳ 𝒳 mℳ (MeasurableSpace.generateFrom ∅)⟩
    measurableSet_compl := by
      rintro F ⟨𝒞, h𝒞c, h𝒞m, hFm⟩
      exact ⟨𝒞, h𝒞c, h𝒞m,
        @measurableSet_prod_compl ℳ 𝒳 mℳ (MeasurableSpace.generateFrom 𝒞) F hFm⟩
    measurableSet_iUnion := by
      intro f hf
      choose 𝒞 h𝒞c h𝒞m hFm using hf
      refine ⟨⋃ n, 𝒞 n, Set.countable_iUnion h𝒞c, ?_, ?_⟩
      · intro s hs
        rcases Set.mem_iUnion.mp hs with ⟨n, hn⟩
        exact h𝒞m n s hn
      · refine @measurableSet_prod_iUnion ℳ 𝒳 mℳ
            (MeasurableSpace.generateFrom (⋃ n, 𝒞 n)) f fun n ↦ ?_
        have hle : MeasurableSpace.generateFrom (𝒞 n) ≤
            MeasurableSpace.generateFrom (⋃ k, 𝒞 k) :=
          MeasurableSpace.generateFrom_mono (Set.subset_iUnion 𝒞 n)
        exact MeasurableSpace.prod_mono le_rfl hle _ (hFm n)
  }
  have hm_le : mℳ.prod m𝒳 ≤ mP := by
    refine sup_le ?_ ?_
    · intro F hF
      rcases hF with ⟨A, hAm, rfl⟩
      exact ⟨∅, Set.countable_empty, fun _ h ↦ h.elim,
        @measurableSet_prod_fst ℳ 𝒳 mℳ (MeasurableSpace.generateFrom ∅) A hAm⟩
    · intro F hF
      rcases hF with ⟨B, hBm, rfl⟩
      refine ⟨{B}, Set.countable_singleton B, fun s hs ↦ ?_, ?_⟩
      · rw [Set.mem_singleton_iff.mp hs]
        exact hBm
      · exact @measurableSet_prod_snd ℳ 𝒳 mℳ (MeasurableSpace.generateFrom {B}) B
          (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton B))
  exact hm_le E hE

private lemma measurable_generateFrom_explicit {α β : Type*}
    (mα : MeasurableSpace α) (ℬ : Set (Set β)) (f : α → β)
    (h : ∀ s ∈ ℬ, @MeasurableSet α mα (f ⁻¹' s)) :
    @Measurable α β mα (MeasurableSpace.generateFrom ℬ) f :=
  @measurable_generateFrom α β mα ℬ f h

private lemma exists_countable_factor_measurable {ℳ 𝒳 : Type*}
    [mℳ : MeasurableSpace ℳ] (m𝒳 : MeasurableSpace 𝒳) {g : ℳ × 𝒳 → ℝ}
    (hg : @Measurable (ℳ × 𝒳) ℝ (mℳ.prod m𝒳) _ g) :
    ∃ 𝒞 : Set (Set 𝒳), 𝒞.Countable ∧ (∀ s ∈ 𝒞, @MeasurableSet 𝒳 m𝒳 s) ∧
      @Measurable (ℳ × 𝒳) ℝ (mℳ.prod (MeasurableSpace.generateFrom 𝒞)) _ g := by
  obtain ⟨ℬ, hℬc, hℬeq⟩ :=
    @MeasurableSpace.CountablyGenerated.isCountablyGenerated ℝ inferInstance inferInstance
  have h_sets : ∀ s ∈ ℬ, ∃ 𝒞 : Set (Set 𝒳), 𝒞.Countable ∧ (∀ t ∈ 𝒞, @MeasurableSet 𝒳 m𝒳 t) ∧
      @MeasurableSet (ℳ × 𝒳) (mℳ.prod (MeasurableSpace.generateFrom 𝒞)) (g ⁻¹' s) := by
    intro s hs
    have hms' : @MeasurableSet ℝ (MeasurableSpace.generateFrom ℬ) s :=
      MeasurableSpace.measurableSet_generateFrom hs
    rw [← hℬeq] at hms'
    exact exists_countable_factor_measurableSet m𝒳 (hg hms')
  choose! 𝒞 h𝒞c h𝒞m h𝒞pre using h_sets
  refine ⟨⋃ s ∈ ℬ, 𝒞 s, hℬc.biUnion h𝒞c, ?_, ?_⟩
  · intro t ht
    rcases Set.mem_iUnion₂.mp ht with ⟨s, hs, hts⟩
    exact h𝒞m s hs t hts
  · have hm' : @Measurable (ℳ × 𝒳) ℝ
        (mℳ.prod (MeasurableSpace.generateFrom (⋃ s ∈ ℬ, 𝒞 s)))
        (MeasurableSpace.generateFrom ℬ) g := by
      refine measurable_generateFrom_explicit _ ℬ g fun s hs ↦ ?_
      have hle : MeasurableSpace.generateFrom (𝒞 s) ≤
          MeasurableSpace.generateFrom (⋃ s' ∈ ℬ, 𝒞 s') :=
        MeasurableSpace.generateFrom_mono (Set.subset_biUnion_of_mem hs)
      exact MeasurableSpace.prod_mono le_rfl hle _ (h𝒞pre s hs)
    rwa [← hℬeq] at hm'

private lemma rnDeriv_trim_ae_eq_of_measurable {α : Type*} {m m₀ : MeasurableSpace α}
    (hm : m ≤ m₀) (P ξ : @Measure α m₀) [IsFiniteMeasure P] [IsFiniteMeasure ξ]
    (hPξ : P ≤ ξ)
    (hmeas : @Measurable α ℝ m _ (fun x ↦ (P.rnDeriv ξ x).toReal)) :
    (fun x ↦ (@Measure.rnDeriv α m (P.trim hm) (ξ.trim hm) x).toReal) =ᵐ[ξ.trim hm]
      fun x ↦ (P.rnDeriv ξ x).toReal := by
  let g : α → ℝ := fun x ↦ (P.rnDeriv ξ x).toReal
  have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦ ENNReal.toReal_nonneg
  have hle_ae : P.rnDeriv ξ ≤ᵐ[ξ] 1 := Measure.rnDeriv_le_one_of_le hPξ
  have hofReal_ae : (fun x ↦ ENNReal.ofReal (g x)) =ᵐ[ξ] P.rnDeriv ξ := by
    filter_upwards [hle_ae] with x hx
    exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hx)
  have hofReal_m : @Measurable α ℝ≥0∞ m _ (fun x ↦ ENNReal.ofReal (g x)) :=
    ENNReal.continuous_ofReal.measurable.comp hmeas
  have hP_ac : P.trim hm ≪ ξ.trim hm := (Measure.absolutelyContinuous_of_le hPξ).trim hm
  have hset : ∀ s : Set α, @MeasurableSet α m s →
      ∫⁻ x in s, @Measure.rnDeriv α m (P.trim hm) (ξ.trim hm) x ∂(ξ.trim hm) =
        ∫⁻ x in s, ENNReal.ofReal (g x) ∂(ξ.trim hm) := by
    intro s hs
    rw [Measure.setLIntegral_rnDeriv hP_ac, trim_measurableSet_eq hm hs]
    have hset_eq : ∫⁻ x in s, ENNReal.ofReal (g x) ∂(ξ.trim hm) =
        ∫⁻ x in s, ENNReal.ofReal (g x) ∂ξ :=
      @setLIntegral_trim α m m₀ ξ hm _ hofReal_m s hs
    rw [hset_eq, lintegral_congr_ae (ae_restrict_of_ae hofReal_ae),
      Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le hPξ)]
  have h_rn_ae : @Measure.rnDeriv α m (P.trim hm) (ξ.trim hm) =ᵐ[ξ.trim hm]
      fun x ↦ ENNReal.ofReal (g x) :=
    @ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite α m (ξ.trim hm) _ _ _
      (@Measure.measurable_rnDeriv α m (P.trim hm) (ξ.trim hm)) hofReal_m
      (fun s hs _ ↦ hset s hs)
  filter_upwards [h_rn_ae] with x hx
  rw [hx, ENNReal.toReal_ofReal (hg_nn x)]

private lemma csiszarFDiv_trim_eq {α : Type*} {m m₀ : MeasurableSpace α}
    (hm : m ≤ m₀) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (P₀ P₁ : @Measure α m₀) [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]
    (hg₁m : @Measurable α ℝ m _ (fun x ↦ (P₀.rnDeriv (P₀ + P₁) x).toReal))
    (hg₂m : @Measurable α ℝ m _ (fun x ↦ (P₁.rnDeriv (P₀ + P₁) x).toReal)) :
    @csiszarFDiv α m₀ f P₀ P₁ = @csiszarFDiv α m f (P₀.trim hm) (P₁.trim hm) := by
  let ξ : @Measure α m₀ := P₀ + P₁
  let g₁ : α → ℝ := fun z ↦ (P₀.rnDeriv ξ z).toReal
  let g₂ : α → ℝ := fun z ↦ (P₁.rnDeriv ξ z).toReal
  have htrim_add : @HAdd.hAdd (@Measure α m) (@Measure α m) (@Measure α m) _
      (P₀.trim hm) (P₁.trim hm) = ξ.trim hm := by
    refine @Measure.ext α m _ _ fun s hs ↦ ?_
    rw [FunLike.coe_add, Pi.add_apply, trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs,
      trim_measurableSet_eq hm hs, FunLike.coe_add, Pi.add_apply]
  have hP₀_fin : @IsFiniteMeasure α m (P₀.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm (@MeasurableSet.univ α m)]; exact measure_lt_top P₀ _⟩
  have hP₁_fin : @IsFiniteMeasure α m (P₁.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm (@MeasurableSet.univ α m)]; exact measure_lt_top P₁ _⟩
  have hξ_fin : @IsFiniteMeasure α m (ξ.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm (@MeasurableSet.univ α m)]; exact measure_lt_top ξ _⟩
  have hrn₁ := rnDeriv_trim_ae_eq_of_measurable hm P₀ ξ (le_add_of_nonneg_right bot_le) hg₁m
  have hrn₂ := rnDeriv_trim_ae_eq_of_measurable hm P₁ ξ (le_add_of_nonneg_left bot_le) hg₂m
  have hmeas_persp : Measurable[m] (fun z ↦ csiszarPerspective f (g₁ z) (g₂ z)) :=
    (measurable_csiszarPerspective hf).comp (hg₁m.prodMk hg₂m)
  have hcongr : (fun z ↦ csiszarPerspective f
      ((@Measure.rnDeriv α m (P₀.trim hm) (ξ.trim hm) z).toReal)
      ((@Measure.rnDeriv α m (P₁.trim hm) (ξ.trim hm) z).toReal)) =ᵐ[ξ.trim hm]
      fun z ↦ csiszarPerspective f (g₁ z) (g₂ z) := by
    filter_upwards [hrn₁, hrn₂] with z hz₁ hz₂
    rw [hz₁, hz₂]
  rw [@csiszarFDiv_eq_lintegral_add α m₀ f hf P₀ P₁,
    @csiszarFDiv_eq_lintegral_add α m f hf (P₀.trim hm) (P₁.trim hm), htrim_add,
    lintegral_congr_ae hcongr, @lintegral_trim α m m₀ ξ hm _ hmeas_persp]

private lemma csiszarFDiv_compProd_const_right_pure {ℳ 𝒳 : Type*}
    [mℳ : MeasurableSpace ℳ] [m𝒳₀ : MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ₀ : Kernel ℳ 𝒳) [IsMarkovKernel κ₀]
    (Q₀ : Measure 𝒳) [IsProbabilityMeasure Q₀]
    (hcg₀ : MeasurableSpace.CountablyGenerated 𝒳) :
    csiszarFDiv f (μ ⊗ₘ κ₀) (μ.prod Q₀) = ∫⁻ m, csiszarFDiv f (κ₀ m) Q₀ ∂μ :=
  let _ : MeasurableSpace.CountableOrCountablyGenerated ℳ 𝒳 := ⟨Or.inr hcg₀⟩
  csiszarFDiv_compProd_const_right hf μ κ₀ Q₀

private lemma measurable_of_measurable_coe_pure {ℳ 𝒳 : Type*}
    [mℳ : MeasurableSpace ℳ] [m𝒳₀ : MeasurableSpace 𝒳]
    (μ : ℳ → Measure 𝒳) (h : ∀ s : Set 𝒳, MeasurableSet s → Measurable (fun m ↦ μ m s)) :
    Measurable μ :=
  Measure.measurable_of_measurable_coe μ h

private lemma ext_prod_pure {ℳ 𝒳 : Type*}
    [mℳ : MeasurableSpace ℳ] [m𝒳₀ : MeasurableSpace 𝒳]
    {μ ν : Measure (ℳ × 𝒳)} [IsFiniteMeasure μ]
    (h : ∀ {s : Set ℳ} {t : Set 𝒳}, MeasurableSet s → MeasurableSet t →
      μ (s ×ˢ t) = ν (s ×ˢ t)) :
    μ = ν :=
  Measure.ext_prod h

private noncomputable def trimKernel {ℳ 𝒳 : Type*}
    [mℳ : MeasurableSpace ℳ] {m𝒳₀ m𝒳 : MeasurableSpace 𝒳} (hm𝒳 : m𝒳₀ ≤ m𝒳)
    (κ : @Kernel ℳ 𝒳 mℳ m𝒳) : @Kernel ℳ 𝒳 mℳ m𝒳₀ :=
  @Kernel.mk ℳ 𝒳 mℳ m𝒳₀ (fun m ↦ (κ m).trim hm𝒳)
    (@measurable_of_measurable_coe_pure ℳ 𝒳 mℳ m𝒳₀ (fun m ↦ (κ m).trim hm𝒳) fun s hs ↦ by
      have heq : (fun m ↦ ((κ m).trim hm𝒳) s) = fun m ↦ κ m s :=
        funext fun m ↦ trim_measurableSet_eq hm𝒳 hs
      rw [heq]
      exact @Kernel.measurable_coe ℳ 𝒳 mℳ m𝒳 κ s (hm𝒳 s hs))

private lemma trimKernel_apply {ℳ 𝒳 : Type*}
    [mℳ : MeasurableSpace ℳ] {m𝒳₀ m𝒳 : MeasurableSpace 𝒳} (hm𝒳 : m𝒳₀ ≤ m𝒳)
    (κ : @Kernel ℳ 𝒳 mℳ m𝒳) (m : ℳ) :
    trimKernel hm𝒳 κ m = (κ m).trim hm𝒳 := rfl

private lemma isMarkovKernel_trimKernel {ℳ 𝒳 : Type*}
    [mℳ : MeasurableSpace ℳ] {m𝒳₀ m𝒳 : MeasurableSpace 𝒳} (hm𝒳 : m𝒳₀ ≤ m𝒳)
    (κ : @Kernel ℳ 𝒳 mℳ m𝒳) [IsMarkovKernel κ] :
    @IsMarkovKernel ℳ 𝒳 mℳ m𝒳₀ (trimKernel hm𝒳 κ) :=
  ⟨fun m ↦ ⟨by
    rw [trimKernel_apply, trim_measurableSet_eq hm𝒳 (@MeasurableSet.univ 𝒳 m𝒳₀)]
    exact @measure_univ 𝒳 m𝒳 (κ m) (@IsMarkovKernel.isProbabilityMeasure ℳ 𝒳 mℳ m𝒳 κ _ m)⟩⟩

private lemma isProbabilityMeasure_trim_of_le {𝒳 : Type*}
    {m𝒳₀ m𝒳 : MeasurableSpace 𝒳} (hm𝒳 : m𝒳₀ ≤ m𝒳)
    (Q : @Measure 𝒳 m𝒳) [IsProbabilityMeasure Q] :
    @IsProbabilityMeasure 𝒳 m𝒳₀ (Q.trim hm𝒳) :=
  ⟨by rw [trim_measurableSet_eq hm𝒳 (@MeasurableSet.univ 𝒳 m𝒳₀)]; exact @measure_univ 𝒳 m𝒳 Q _⟩

private lemma isFiniteMeasure_compProd_pure {ℳ 𝒳 : Type*}
    [mℳ : MeasurableSpace ℳ] [m𝒳 : MeasurableSpace 𝒳]
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ] :
    IsFiniteMeasure (μ ⊗ₘ κ) := inferInstance

private lemma isFiniteMeasure_prod_pure {ℳ 𝒳 : Type*}
    [mℳ : MeasurableSpace ℳ] [m𝒳 : MeasurableSpace 𝒳]
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] :
    IsFiniteMeasure (μ.prod Q) := inferInstance

private lemma compProd_apply_prod_pure {ℳ 𝒳 : Type*}
    [mℳ : MeasurableSpace ℳ] [m𝒳 : MeasurableSpace 𝒳]
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    {s : Set ℳ} {t : Set 𝒳} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (μ ⊗ₘ κ) (s ×ˢ t) = ∫⁻ m in s, κ m t ∂μ :=
  Measure.compProd_apply_prod hs ht

private lemma isFiniteMeasure_trim_compProd {ℳ 𝒳 : Type*}
    [mℳ : MeasurableSpace ℳ] {m𝒳₀ m𝒳 : MeasurableSpace 𝒳} (hm𝒳 : m𝒳₀ ≤ m𝒳)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : @Kernel ℳ 𝒳 mℳ m𝒳) [IsMarkovKernel κ] :
    @IsFiniteMeasure (ℳ × 𝒳) (mℳ.prod m𝒳₀)
      ((@Measure.compProd ℳ 𝒳 mℳ m𝒳 μ κ).trim (MeasurableSpace.prod_mono le_rfl hm𝒳)) :=
  ⟨by
    rw [trim_measurableSet_eq (MeasurableSpace.prod_mono le_rfl hm𝒳)
      (@MeasurableSet.univ (ℳ × 𝒳) (mℳ.prod m𝒳₀))]
    exact @measure_lt_top (ℳ × 𝒳) (mℳ.prod m𝒳) (@Measure.compProd ℳ 𝒳 mℳ m𝒳 μ κ)
      (@isFiniteMeasure_compProd_pure ℳ 𝒳 mℳ m𝒳 μ _ κ _) _⟩

private lemma isFiniteMeasure_trim_prod {ℳ 𝒳 : Type*}
    [mℳ : MeasurableSpace ℳ] {m𝒳₀ m𝒳 : MeasurableSpace 𝒳} (hm𝒳 : m𝒳₀ ≤ m𝒳)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (Q : @Measure 𝒳 m𝒳) [IsProbabilityMeasure Q] :
    @IsFiniteMeasure (ℳ × 𝒳) (mℳ.prod m𝒳₀)
      ((@Measure.prod ℳ 𝒳 mℳ m𝒳 μ Q).trim (MeasurableSpace.prod_mono le_rfl hm𝒳)) :=
  ⟨by
    rw [trim_measurableSet_eq (MeasurableSpace.prod_mono le_rfl hm𝒳)
      (@MeasurableSet.univ (ℳ × 𝒳) (mℳ.prod m𝒳₀))]
    exact @measure_lt_top (ℳ × 𝒳) (mℳ.prod m𝒳) (@Measure.prod ℳ 𝒳 mℳ m𝒳 μ Q)
      (@isFiniteMeasure_prod_pure ℳ 𝒳 mℳ m𝒳 μ _ Q _) _⟩

private lemma trim_compProd_eq {ℳ 𝒳 : Type*}
    [mℳ : MeasurableSpace ℳ] {m𝒳₀ m𝒳 : MeasurableSpace 𝒳} (hm𝒳 : m𝒳₀ ≤ m𝒳)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : @Kernel ℳ 𝒳 mℳ m𝒳) [IsMarkovKernel κ] :
    (@Measure.compProd ℳ 𝒳 mℳ m𝒳 μ κ).trim (MeasurableSpace.prod_mono le_rfl hm𝒳) =
      @Measure.compProd ℳ 𝒳 mℳ m𝒳₀ μ (trimKernel hm𝒳 κ) := by
  have hκ₀ : @IsMarkovKernel ℳ 𝒳 mℳ m𝒳₀ (trimKernel hm𝒳 κ) := isMarkovKernel_trimKernel hm𝒳 κ
  have hfin₁ := isFiniteMeasure_trim_compProd hm𝒳 μ κ
  refine @ext_prod_pure ℳ 𝒳 mℳ m𝒳₀ _ _ hfin₁ fun {s t} hs ht ↦ ?_
  rw [trim_measurableSet_eq (MeasurableSpace.prod_mono le_rfl hm𝒳)
      (@MeasurableSet.prod ℳ 𝒳 mℳ m𝒳₀ s t hs ht),
    @compProd_apply_prod_pure ℳ 𝒳 mℳ m𝒳 μ _ κ _ s t hs (hm𝒳 t ht),
    @compProd_apply_prod_pure ℳ 𝒳 mℳ m𝒳₀ μ _ (trimKernel hm𝒳 κ) hκ₀ s t hs ht]
  refine lintegral_congr_ae (ae_of_all _ fun m ↦ ?_)
  dsimp only
  rw [trimKernel_apply, trim_measurableSet_eq hm𝒳 ht]

private lemma trim_prod_eq {ℳ 𝒳 : Type*}
    [mℳ : MeasurableSpace ℳ] {m𝒳₀ m𝒳 : MeasurableSpace 𝒳} (hm𝒳 : m𝒳₀ ≤ m𝒳)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (Q : @Measure 𝒳 m𝒳) [IsProbabilityMeasure Q] :
    (@Measure.prod ℳ 𝒳 mℳ m𝒳 μ Q).trim (MeasurableSpace.prod_mono le_rfl hm𝒳) =
      @Measure.prod ℳ 𝒳 mℳ m𝒳₀ μ (Q.trim hm𝒳) := by
  have hQ₀ : @IsProbabilityMeasure 𝒳 m𝒳₀ (Q.trim hm𝒳) := isProbabilityMeasure_trim_of_le hm𝒳 Q
  have hfin₁ := isFiniteMeasure_trim_prod hm𝒳 μ Q
  refine @ext_prod_pure ℳ 𝒳 mℳ m𝒳₀ _ _ hfin₁ fun {s t} hs ht ↦ ?_
  rw [trim_measurableSet_eq (MeasurableSpace.prod_mono le_rfl hm𝒳)
      (@MeasurableSet.prod ℳ 𝒳 mℳ m𝒳₀ s t hs ht),
    @Measure.prod_prod ℳ 𝒳 mℳ m𝒳 μ Q _ s t,
    @Measure.prod_prod ℳ 𝒳 mℳ m𝒳₀ μ (Q.trim hm𝒳) _ s t,
    trim_measurableSet_eq hm𝒳 ht]

private lemma csiszarFDiv_trim_compProd_prod_le {ℳ 𝒳 : Type*}
    [mℳ : MeasurableSpace ℳ] {m𝒳₀ m𝒳 : MeasurableSpace 𝒳} (hm𝒳 : m𝒳₀ ≤ m𝒳)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : @Kernel ℳ 𝒳 mℳ m𝒳) [IsMarkovKernel κ]
    (Q : @Measure 𝒳 m𝒳) [IsProbabilityMeasure Q]
    (hcg₀ : @MeasurableSpace.CountablyGenerated 𝒳 m𝒳₀)
    (P₀ P₁ : @Measure (ℳ × 𝒳) (mℳ.prod m𝒳))
    (hP₀ : P₀ = @Measure.compProd ℳ 𝒳 mℳ m𝒳 μ κ)
    (hP₁ : P₁ = @Measure.prod ℳ 𝒳 mℳ m𝒳 μ Q)
    (hg₁m : @Measurable (ℳ × 𝒳) ℝ (mℳ.prod m𝒳₀) _
      (fun z ↦ (@Measure.rnDeriv (ℳ × 𝒳) (mℳ.prod m𝒳) P₀ (P₀ + P₁) z).toReal))
    (hg₂m : @Measurable (ℳ × 𝒳) ℝ (mℳ.prod m𝒳₀) _
      (fun z ↦ (@Measure.rnDeriv (ℳ × 𝒳) (mℳ.prod m𝒳) P₁ (P₀ + P₁) z).toReal)) :
    @csiszarFDiv (ℳ × 𝒳) (mℳ.prod m𝒳) f P₀ P₁ ≤
      ∫⁻ m, @csiszarFDiv 𝒳 m𝒳 f (κ m) Q ∂μ := by
  have hP₀_fin : @IsFiniteMeasure (ℳ × 𝒳) (mℳ.prod m𝒳) P₀ := by
    rw [hP₀]
    exact @isFiniteMeasure_compProd_pure ℳ 𝒳 mℳ m𝒳 μ _ κ _
  have hP₁_fin : @IsFiniteMeasure (ℳ × 𝒳) (mℳ.prod m𝒳) P₁ := by
    rw [hP₁]
    exact @isFiniteMeasure_prod_pure ℳ 𝒳 mℳ m𝒳 μ _ Q _
  have hm : mℳ.prod m𝒳₀ ≤ mℳ.prod m𝒳 := MeasurableSpace.prod_mono le_rfl hm𝒳
  have hdiv : @csiszarFDiv (ℳ × 𝒳) (mℳ.prod m𝒳) f P₀ P₁ =
      @csiszarFDiv (ℳ × 𝒳) (mℳ.prod m𝒳₀) f (P₀.trim hm) (P₁.trim hm) :=
    @csiszarFDiv_trim_eq (ℳ × 𝒳) (mℳ.prod m𝒳₀) (mℳ.prod m𝒳) hm f hf
      P₀ P₁ hP₀_fin hP₁_fin hg₁m hg₂m
  have hκ₀ : @IsMarkovKernel ℳ 𝒳 mℳ m𝒳₀ (trimKernel hm𝒳 κ) := isMarkovKernel_trimKernel hm𝒳 κ
  have hQ₀ : @IsProbabilityMeasure 𝒳 m𝒳₀ (Q.trim hm𝒳) := isProbabilityMeasure_trim_of_le hm𝒳 Q
  rw [hdiv, hP₀, hP₁, trim_compProd_eq hm𝒳 μ κ, trim_prod_eq hm𝒳 μ Q,
    @csiszarFDiv_compProd_const_right_pure ℳ 𝒳 mℳ m𝒳₀ f hf μ _ (trimKernel hm𝒳 κ) hκ₀
      (Q.trim hm𝒳) hQ₀ hcg₀]
  refine lintegral_mono fun m ↦ ?_
  rw [trimKernel_apply]
  have hm_fin : @IsFiniteMeasure 𝒳 m𝒳 (κ m) :=
    ⟨by rw [@measure_univ 𝒳 m𝒳 (κ m) (@IsMarkovKernel.isProbabilityMeasure ℳ 𝒳 mℳ m𝒳 κ _ m)]
        exact ENNReal.one_lt_top⟩
  have hQ_fin : @IsFiniteMeasure 𝒳 m𝒳 Q :=
    ⟨by rw [@measure_univ 𝒳 m𝒳 Q _]; exact ENNReal.one_lt_top⟩
  exact @csiszarFDiv_trim_le 𝒳 m𝒳₀ m𝒳 f hf hf1 (κ m) Q hm_fin hQ_fin hm𝒳

/-- **Prior-mixture upper bound for Csiszár $f$-divergences on arbitrary measurable spaces**:
without assuming `CountableOrCountablyGenerated ℳ 𝒳`,
`csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) ≤ ∫⁻ m, csiszarFDiv f (κ m) Q ∂μ`. -/
theorem csiszarFDiv_compProd_prod_le {ℳ 𝒳 : Type*}
    [mℳ : MeasurableSpace ℳ] [m𝒳 : MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] :
    csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) ≤ ∫⁻ m, csiszarFDiv f (κ m) Q ∂μ := by
  let P₀ : Measure (ℳ × 𝒳) := μ ⊗ₘ κ
  let P₁ : Measure (ℳ × 𝒳) := μ.prod Q
  let ξ : Measure (ℳ × 𝒳) := P₀ + P₁
  let g₁ : ℳ × 𝒳 → ℝ := fun z ↦ (P₀.rnDeriv ξ z).toReal
  let g₂ : ℳ × 𝒳 → ℝ := fun z ↦ (P₁.rnDeriv ξ z).toReal
  obtain ⟨𝒞₁, h𝒞₁c, h𝒞₁m, hg₁m⟩ := exists_countable_factor_measurable m𝒳
    (Measurable.ennreal_toReal (Measure.measurable_rnDeriv P₀ ξ))
  obtain ⟨𝒞₂, h𝒞₂c, h𝒞₂m, hg₂m⟩ := exists_countable_factor_measurable m𝒳
    (Measurable.ennreal_toReal (Measure.measurable_rnDeriv P₁ ξ))
  let 𝒞 : Set (Set 𝒳) := 𝒞₁ ∪ 𝒞₂
  have h𝒞c : 𝒞.Countable := h𝒞₁c.union h𝒞₂c
  have h𝒞m : ∀ s ∈ 𝒞, MeasurableSet s := fun s hs ↦ hs.elim (h𝒞₁m s) (h𝒞₂m s)
  have hg₁m' : @Measurable (ℳ × 𝒳) ℝ (mℳ.prod (MeasurableSpace.generateFrom 𝒞)) _ g₁ :=
    hg₁m.mono (MeasurableSpace.prod_mono le_rfl
      (MeasurableSpace.generateFrom_mono Set.subset_union_left)) le_rfl
  have hg₂m' : @Measurable (ℳ × 𝒳) ℝ (mℳ.prod (MeasurableSpace.generateFrom 𝒞)) _ g₂ :=
    hg₂m.mono (MeasurableSpace.prod_mono le_rfl
      (MeasurableSpace.generateFrom_mono Set.subset_union_right)) le_rfl
  exact @csiszarFDiv_trim_compProd_prod_le ℳ 𝒳 mℳ (MeasurableSpace.generateFrom 𝒞) m𝒳
    (MeasurableSpace.generateFrom_le h𝒞m) f hf hf1 μ _ κ _ Q _
    (@MeasurableSpace.CountablyGenerated.mk 𝒳 (MeasurableSpace.generateFrom 𝒞) ⟨𝒞, h𝒞c, rfl⟩)
    P₀ P₁ rfl rfl hg₁m' hg₂m'

/-- **General channel mutual information integral upper bound**: without assuming
`CountableOrCountablyGenerated ℳ 𝒳`,
`channelMutualInfo μ κ ≤ ∫⁻ m, klDiv (κ m) (κ ∘ₘ μ) ∂μ`. -/
theorem channelMutualInfo_le_lintegral_klDiv_general {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ] :
    channelMutualInfo μ κ ≤ ∫⁻ m, klDiv (κ m) (κ ∘ₘ μ) ∂μ := by
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t * Real.log t) :=
    convexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  have hle := csiszarFDiv_compProd_prod_le hcvx (by simp) μ κ (κ ∘ₘ μ)
  rw [csiszarFDiv_mul_log, ← channelMutualInfo_eq_klDiv_compProd_prod] at hle
  refine hle.trans (lintegral_mono fun m ↦ ?_)
  rw [csiszarFDiv_mul_log]

end GeneralKernelMixture

end Papers.arxiv_2601_12027
