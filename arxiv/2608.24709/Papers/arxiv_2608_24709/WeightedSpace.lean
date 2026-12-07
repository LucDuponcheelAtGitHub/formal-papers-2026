module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Martinelli, Lucia Pezzetti, Niklas
   Schmid, Florian Dorfler, John Lygeros, "Bounded Linear Programs for Data-Driven Optimal
   Control via Moment-Matching", arXiv:2608.24709 (v1), https://arxiv.org/abs/2608.24709, DOI:
   https://doi.org/10.1109/LCSYS.2026.3706924. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Weighted Sup-Norm Banach Space $\mathcal{S}(\mathbf{Z})$ and $\mathcal{M}_+(\mathbf{Z})$

This module formalizes the background Banach space $\mathcal{S}(\mathbf{Z})$ of real-valued
measurable functions with finite $w$-weighted sup-norm and the cone $\mathcal{M}_+(\mathbf{Z})$ of
positive finite measures with finite weighted total variation (Hernández-Lerma & Lasserre, Lemma
2.20 and Assumptions 4.2.1–4.2.2), as used in Section II (`L-CSS_Final_Version.tex`, line 138) of
Martinelli et al. (`arXiv:2608.24709v1`).

## Main declarations

- `WeightFunction`, `WeightedBoundedFun`, `WeightedMeasurableFun`.
- `IsFiniteWeightedTV`, `isFiniteMeasure_of_isFiniteWeightedTV`, `WeightedMeasurableFun.integrable`.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2608_24709

section WeightedSupNormBanachSpace

/-- Positive weight function `w : Z → [1, ∞)` defining the weighted sup-norm Banach space
`𝒮(Z)` and finite weighted total variation measures `ℳ_+(Z)` (Hernández-Lerma & Lasserre,
Lemma 2.20; `L-CSS_Final_Version.tex`, line 138). -/
structure WeightFunction (Z : Type*) where
  /-- Underlying weight function. -/
  toFun : Z → ℝ
  /-- Lower bound `1 ≤ w(z)` ensuring bounded functions have finite weighted norm and finite
  weighted total variation implies finite measure. -/
  one_le : ∀ z : Z, 1 ≤ toFun z

instance {Z : Type*} : FunLike (WeightFunction Z) Z ℝ where
  coe := WeightFunction.toFun
  coe_injective f g h := by cases f; cases g; congr

lemma WeightFunction.pos {Z : Type*} (w : WeightFunction Z) (z : Z) : 0 < w z :=
  lt_of_lt_of_le zero_lt_one (w.one_le z)

/-- Real-valued functions `q : Z → ℝ` with finite `w`-weighted sup-norm
`‖q‖_w := sup_{z ∈ Z} |q(z)| / w(z) < ∞`. -/
structure WeightedBoundedFun {Z : Type*} (w : WeightFunction Z) where
  /-- Underlying function. -/
  toFun : Z → ℝ
  /-- Weighted boundedness witness `|q(z)| ≤ M · w(z)`. -/
  weighted_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Z, |toFun z| ≤ M * w z

namespace WeightedBoundedFun

variable {Z : Type*} {w : WeightFunction Z}

instance : FunLike (WeightedBoundedFun w) Z ℝ where
  coe := WeightedBoundedFun.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : WeightedBoundedFun w} (h : ∀ z : Z, f z = g z) : f = g :=
  DFunLike.ext f g h

instance : Zero (WeightedBoundedFun w) where
  zero := ⟨0, ⟨0, le_rfl, fun _ ↦ by simp⟩⟩

@[simp]
lemma zero_apply (z : Z) : (0 : WeightedBoundedFun w) z = 0 := rfl

instance : Add (WeightedBoundedFun w) where
  add f g := ⟨fun z ↦ f z + g z, by
    obtain ⟨M₁, hM₁, hf⟩ := f.weighted_bdd
    obtain ⟨M₂, hM₂, hg⟩ := g.weighted_bdd
    refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, fun z ↦ ?_⟩
    calc |f z + g z| ≤ |f z| + |g z| := abs_add_le _ _
      _ ≤ M₁ * w z + M₂ * w z := add_le_add (hf z) (hg z)
      _ = (M₁ + M₂) * w z := by ring⟩

@[simp]
lemma add_apply (f g : WeightedBoundedFun w) (z : Z) : (f + g) z = f z + g z := rfl

instance : Neg (WeightedBoundedFun w) where
  neg f := ⟨fun z ↦ -(f z), by
    obtain ⟨M, hM, hf⟩ := f.weighted_bdd
    refine ⟨M, hM, fun z ↦ ?_⟩
    show |-(f z)| ≤ M * w z
    rw [abs_neg]
    exact hf z⟩

@[simp]
lemma neg_apply (f : WeightedBoundedFun w) (z : Z) : (-f) z = -(f z) := rfl

instance : Sub (WeightedBoundedFun w) where
  sub f g := ⟨fun z ↦ f z - g z, by
    obtain ⟨M₁, hM₁, hf⟩ := f.weighted_bdd
    obtain ⟨M₂, hM₂, hg⟩ := g.weighted_bdd
    refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, fun z ↦ ?_⟩
    calc |f z - g z| ≤ |f z| + |g z| := abs_sub _ _
      _ ≤ M₁ * w z + M₂ * w z := add_le_add (hf z) (hg z)
      _ = (M₁ + M₂) * w z := by ring⟩

@[simp]
lemma sub_apply (f g : WeightedBoundedFun w) (z : Z) : (f - g) z = f z - g z := rfl

instance : SMul ℝ (WeightedBoundedFun w) where
  smul a f := ⟨fun z ↦ a * f z, by
    obtain ⟨M, hM, hf⟩ := f.weighted_bdd
    refine ⟨|a| * M, mul_nonneg (abs_nonneg a) hM, fun z ↦ ?_⟩
    show |a * f z| ≤ |a| * M * w z
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf z) (abs_nonneg a)⟩

@[simp]
lemma smul_apply (a : ℝ) (f : WeightedBoundedFun w) (z : Z) : (a • f) z = a * f z := rfl

instance : AddCommGroup (WeightedBoundedFun w) where
  add_assoc a b c := by ext z; simp [add_assoc]
  zero_add a := by ext z; simp
  add_zero a := by ext z; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext z; simp
  add_comm a b := by ext z; simp [add_comm]
  sub_eq_add_neg a b := by ext z; simp [sub_eq_add_neg]

instance : Module ℝ (WeightedBoundedFun w) where
  one_smul a := by ext z; simp
  mul_smul a b f := by ext z; simp [mul_assoc]
  smul_zero a := by ext z; simp
  smul_add a f g := by ext z; simp [mul_add]
  add_smul a b f := by ext z; simp [add_mul]
  zero_smul f := by ext z; simp

noncomputable instance : Norm (WeightedBoundedFun w) where
  norm f := sInf { M : ℝ | 0 ≤ M ∧ ∀ z : Z, |f z| ≤ M * w z }

lemma norm_def (f : WeightedBoundedFun w) :
    ‖f‖ = sInf { M : ℝ | 0 ≤ M ∧ ∀ z : Z, |f z| ≤ M * w z } := rfl

lemma norm_nonneg' (f : WeightedBoundedFun w) : 0 ≤ ‖f‖ :=
  le_csInf f.weighted_bdd fun _ h ↦ h.1

lemma abs_apply_le_norm_mul (f : WeightedBoundedFun w) (z : Z) : |f z| ≤ ‖f‖ * w z := by
  have hw_pos : 0 < w z := w.pos z
  have hle : |f z| / w z ≤ ‖f‖ := by
    refine le_csInf f.weighted_bdd fun M hM ↦ ?_
    exact (div_le_iff₀ hw_pos).mpr (hM.2 z)
  exact (div_le_iff₀ hw_pos).mp hle

lemma norm_le_of_bound (f : WeightedBoundedFun w) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ z : Z, |f z| ≤ M * w z) : ‖f‖ ≤ M :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hM₀, hM⟩

lemma norm_le_iff (f : WeightedBoundedFun w) {M : ℝ} (hM₀ : 0 ≤ M) :
    ‖f‖ ≤ M ↔ ∀ z : Z, |f z| ≤ M * w z :=
  ⟨fun h z ↦ (f.abs_apply_le_norm_mul z).trans
    (mul_le_mul_of_nonneg_right h (w.pos z).le), f.norm_le_of_bound hM₀⟩

noncomputable instance : Dist (WeightedBoundedFun w) where
  dist f g := ‖f - g‖

lemma dist_eq_norm' (f g : WeightedBoundedFun w) : dist f g = ‖f - g‖ := rfl

noncomputable instance : NormedAddCommGroup (WeightedBoundedFun w) where
  dist_self f := by
    change ‖f - f‖ = 0
    simp only [sub_self]
    exact le_antisymm (norm_le_of_bound _ le_rfl fun _ ↦ by simp) (norm_nonneg' _)
  dist_comm f g := by
    change ‖f - g‖ = ‖g - f‖
    apply le_antisymm
    · refine norm_le_of_bound _ (norm_nonneg' _) fun z ↦ ?_
      rw [sub_apply, abs_sub_comm, ← sub_apply]
      exact abs_apply_le_norm_mul (g - f) z
    · refine norm_le_of_bound _ (norm_nonneg' _) fun z ↦ ?_
      rw [sub_apply, abs_sub_comm, ← sub_apply]
      exact abs_apply_le_norm_mul (f - g) z
  dist_triangle f g h := by
    change ‖f - h‖ ≤ ‖f - g‖ + ‖g - h‖
    refine norm_le_of_bound _ (add_nonneg (norm_nonneg' _) (norm_nonneg' _)) fun z ↦ ?_
    calc |(f - h) z| = |f z - g z + (g z - h z)| := by simp [sub_apply]
      _ ≤ |f z - g z| + |g z - h z| := abs_add_le _ _
      _ = |(f - g) z| + |(g - h) z| := rfl
      _ ≤ ‖f - g‖ * w z + ‖g - h‖ * w z :=
        add_le_add (abs_apply_le_norm_mul (f - g) z) (abs_apply_le_norm_mul (g - h) z)
      _ = (‖f - g‖ + ‖g - h‖) * w z := by ring
  edist_dist f g := (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg' (f - g))).symm
  eq_of_dist_eq_zero {f g} h := by
    ext z
    have hle := abs_apply_le_norm_mul (f - g) z
    rw [← dist_eq_norm', h, zero_mul] at hle
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  dist_eq f g := by
    rw [dist_eq_norm']
    have hneg : -f + g = -(f - g) := by abel
    rw [hneg]
    apply le_antisymm
    · refine norm_le_of_bound _ (norm_nonneg' _) fun z ↦ ?_
      have hz := abs_apply_le_norm_mul (-(f - g)) z
      rw [neg_apply, abs_neg] at hz
      exact hz
    · refine norm_le_of_bound _ (norm_nonneg' _) fun z ↦ ?_
      have hz := abs_apply_le_norm_mul (f - g) z
      rw [← abs_neg, ← neg_apply] at hz
      exact hz

instance : NormedSpace ℝ (WeightedBoundedFun w) where
  norm_smul_le a f := by
    refine norm_le_of_bound _ (mul_nonneg (norm_nonneg a) (norm_nonneg' f)) fun z ↦ ?_
    rw [smul_apply, abs_mul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_norm_mul f z) (abs_nonneg a)

lemma dist_apply_le_dist_mul (f g : WeightedBoundedFun w) (z : Z) :
    |f z - g z| ≤ dist f g * w z :=
  abs_apply_le_norm_mul (f - g) z

lemma dist_le_iff (f g : WeightedBoundedFun w) {M : ℝ} (hM₀ : 0 ≤ M) :
    dist f g ≤ M ↔ ∀ z : Z, |f z - g z| ≤ M * w z :=
  (f - g).norm_le_iff hM₀

instance : CompleteSpace (WeightedBoundedFun w) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt_cauchy : ∀ z : Z, CauchySeq fun n ↦ u n z := by
    intro z
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / w z) (div_pos hε (w.pos z))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    calc |u m z - u n z| ≤ dist (u m) (u n) * w z := dist_apply_le_dist_mul (u m) (u n) z
      _ < (ε / w z) * w z := mul_lt_mul_of_pos_right (hN m hm n hn) (w.pos z)
      _ = ε := div_mul_cancel₀ ε (w.pos z).ne'
  have hpt_lim : ∀ z : Z, ∃ l : ℝ, Tendsto (fun n ↦ u n z) atTop (𝓝 l) :=
    fun z ↦ cauchySeq_tendsto_of_complete (hpt_cauchy z)
  let fLim : Z → ℝ := fun z ↦ (hpt_lim z).choose
  have hfLim_tend : ∀ z : Z, Tendsto (fun n ↦ u n z) atTop (𝓝 (fLim z)) :=
    fun z ↦ (hpt_lim z).choose_spec
  have htail : ∀ {ε : ℝ}, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ z : Z, |fLim z - u n z| ≤ ε * w z := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun n hn z ↦ ?_⟩
    have hle : ∀ m ≥ N, |u m z - u n z| ≤ ε * w z := fun m hm ↦
      (dist_apply_le_dist_mul (u m) (u n) z).trans
        (mul_le_mul_of_nonneg_right (hN m hm n hn).le (w.pos z).le)
    have htend_abs : Tendsto (fun m ↦ |u m z - u n z|) atTop (𝓝 |fLim z - u n z|) :=
      ((hfLim_tend z).sub_const (u n z)).abs
    exact le_of_tendsto htend_abs (eventually_atTop.mpr ⟨N, hle⟩)
  obtain ⟨N₁, hN₁⟩ := htail zero_lt_one
  let uLim : WeightedBoundedFun w :=
    ⟨fLim, ⟨1 + ‖u N₁‖, add_nonneg zero_le_one (norm_nonneg' _), fun z ↦ by
      calc |fLim z| = |(fLim z - u N₁ z) + u N₁ z| := by ring_nf
        _ ≤ |fLim z - u N₁ z| + |u N₁ z| := abs_add_le _ _
        _ ≤ 1 * w z + ‖u N₁‖ * w z := add_le_add (hN₁ N₁ le_rfl z) (abs_apply_le_norm_mul _ z)
        _ = (1 + ‖u N₁‖) * w z := by ring⟩⟩
  refine ⟨uLim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_comm]
  exact ((dist_le_iff uLim (u n) (half_pos hε).le).mpr (hN n hn)).trans_lt (half_lt_self hε)

end WeightedBoundedFun

/-- **Weighted sup-norm Banach space `𝒮(Z)`** of real-valued measurable functions with finite
weighted sup-norm (Hernández-Lerma & Lasserre, Lemma 2.20; `L-CSS_Final_Version.tex`, line 138). -/
structure WeightedMeasurableFun {Z : Type*} [MeasurableSpace Z]
    (w : WeightFunction Z) where
  /-- Underlying `w`-bounded function. -/
  toWeightedBoundedFun : WeightedBoundedFun w
  /-- Measurability of the function. -/
  measurable_toFun : Measurable toWeightedBoundedFun

namespace WeightedMeasurableFun

variable {Z : Type*} [MeasurableSpace Z] {w : WeightFunction Z}

instance : FunLike (WeightedMeasurableFun w) Z ℝ where
  coe f z := f.toWeightedBoundedFun z
  coe_injective f g h := by
    cases f with
    | mk f₁ hf₁ =>
      cases g with
      | mk g₁ hg₁ =>
        congr 1
        exact DFunLike.coe_injective h

@[ext]
theorem ext {f g : WeightedMeasurableFun w} (h : ∀ z : Z, f z = g z) : f = g :=
  DFunLike.ext f g h

instance : Zero (WeightedMeasurableFun w) where
  zero := ⟨0, measurable_const⟩

@[simp]
lemma zero_apply (z : Z) : (0 : WeightedMeasurableFun w) z = 0 := rfl

instance : Add (WeightedMeasurableFun w) where
  add f g := ⟨f.toWeightedBoundedFun + g.toWeightedBoundedFun,
    f.measurable_toFun.add g.measurable_toFun⟩

@[simp]
lemma add_apply (f g : WeightedMeasurableFun w) (z : Z) : (f + g) z = f z + g z := rfl

instance : Neg (WeightedMeasurableFun w) where
  neg f := ⟨-f.toWeightedBoundedFun, f.measurable_toFun.neg⟩

@[simp]
lemma neg_apply (f : WeightedMeasurableFun w) (z : Z) : (-f) z = -(f z) := rfl

instance : Sub (WeightedMeasurableFun w) where
  sub f g := ⟨f.toWeightedBoundedFun - g.toWeightedBoundedFun,
    f.measurable_toFun.sub g.measurable_toFun⟩

@[simp]
lemma sub_apply (f g : WeightedMeasurableFun w) (z : Z) : (f - g) z = f z - g z := rfl

instance : SMul ℝ (WeightedMeasurableFun w) where
  smul a f := ⟨a • f.toWeightedBoundedFun, f.measurable_toFun.const_smul a⟩

@[simp]
lemma smul_apply (a : ℝ) (f : WeightedMeasurableFun w) (z : Z) : (a • f) z = a * f z := rfl

instance : AddCommGroup (WeightedMeasurableFun w) where
  add_assoc a b c := by ext z; simp [add_assoc]
  zero_add a := by ext z; simp
  add_zero a := by ext z; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext z; simp
  add_comm a b := by ext z; simp [add_comm]
  sub_eq_add_neg a b := by ext z; simp [sub_eq_add_neg]

instance : Module ℝ (WeightedMeasurableFun w) where
  one_smul a := by ext z; simp
  mul_smul a b f := by ext z; simp [mul_assoc]
  smul_zero a := by ext z; simp
  smul_add a f g := by ext z; simp [mul_add]
  add_smul a b f := by ext z; simp [add_mul]
  zero_smul f := by ext z; simp

noncomputable instance : Norm (WeightedMeasurableFun w) where
  norm f := ‖f.toWeightedBoundedFun‖

noncomputable instance : Dist (WeightedMeasurableFun w) where
  dist f g := dist f.toWeightedBoundedFun g.toWeightedBoundedFun

lemma norm_def (f : WeightedMeasurableFun w) : ‖f‖ = ‖f.toWeightedBoundedFun‖ := rfl

lemma dist_def (f g : WeightedMeasurableFun w) :
    dist f g = dist f.toWeightedBoundedFun g.toWeightedBoundedFun := rfl

noncomputable instance : NormedAddCommGroup (WeightedMeasurableFun w) where
  dist_self f := by rw [dist_def, dist_self]
  dist_comm f g := by rw [dist_def, dist_def, dist_comm]
  dist_triangle f g h := by
    rw [dist_def, dist_def, dist_def]
    exact dist_triangle f.toWeightedBoundedFun g.toWeightedBoundedFun h.toWeightedBoundedFun
  edist_dist f g :=
    (ENNReal.ofReal_eq_coe_nnreal (by rw [dist_def]; exact dist_nonneg)).symm
  eq_of_dist_eq_zero {f g} h := by
    rw [dist_def] at h
    have h' : f.toWeightedBoundedFun = g.toWeightedBoundedFun := eq_of_dist_eq_zero h
    ext z
    exact congrArg (fun q : WeightedBoundedFun w ↦ q z) h'
  dist_eq f g := by
    rw [dist_def]
    exact NormedAddCommGroup.dist_eq f.toWeightedBoundedFun g.toWeightedBoundedFun

instance : NormedSpace ℝ (WeightedMeasurableFun w) where
  norm_smul_le a f := by
    rw [norm_def, norm_def]
    exact norm_smul_le a f.toWeightedBoundedFun

instance : CompleteSpace (WeightedMeasurableFun w) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq fun n ↦ (u n).toWeightedBoundedFun :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      simpa only [dist_def] using Metric.cauchySeq_iff.mp hu ε hε
  obtain ⟨fLim, hfLim⟩ := cauchySeq_tendsto_of_complete hu'
  have hpt : ∀ z : Z, Tendsto (fun n ↦ (u n) z) atTop (𝓝 (fLim z)) := by
    intro z
    rw [Metric.tendsto_atTop] at hfLim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hfLim (ε / w z) (div_pos hε (w.pos z))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    calc |(u n) z - fLim z| ≤ dist (u n).toWeightedBoundedFun fLim * w z :=
          WeightedBoundedFun.dist_apply_le_dist_mul _ _ z
      _ < (ε / w z) * w z := mul_lt_mul_of_pos_right (hN n hn) (w.pos z)
      _ = ε := div_mul_cancel₀ ε (w.pos z).ne'
  have hmeas : Measurable fLim :=
    measurable_of_tendsto_metrizable (fun n ↦ (u n).measurable_toFun) (tendsto_pi_nhds.mpr hpt)
  refine ⟨⟨fLim, hmeas⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  simpa only [dist_def] using Metric.tendsto_atTop.mp hfLim ε hε

lemma abs_apply_le_norm_mul (f : WeightedMeasurableFun w) (z : Z) : |f z| ≤ ‖f‖ * w z :=
  f.toWeightedBoundedFun.abs_apply_le_norm_mul z

lemma dist_apply_le_dist_mul (f g : WeightedMeasurableFun w) (z : Z) :
    |f z - g z| ≤ dist f g * w z :=
  WeightedBoundedFun.dist_apply_le_dist_mul _ _ z

lemma integrable {c : MeasureTheory.Measure Z} (hc : MeasureTheory.Integrable w c)
    (f : WeightedMeasurableFun w) : MeasureTheory.Integrable f c := by
  refine MeasureTheory.Integrable.mono' (hc.const_mul ‖f‖)
    f.measurable_toFun.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact f.abs_apply_le_norm_mul z

end WeightedMeasurableFun

/-- Positive finite measures `ℳ_+(Z)` with finite weighted total variation
(`L-CSS_Final_Version.tex`, line 138): `∫ w(z) c(dz) < ∞` and `c(Z) > 0`. -/
@[expose] def IsFiniteWeightedTV {Z : Type*} [MeasurableSpace Z]
    (c : MeasureTheory.Measure Z) (w : WeightFunction Z) : Prop :=
  MeasureTheory.Integrable w c ∧ 0 < c Set.univ

/-- Any measure in `ℳ_+(Z)` (`w ≥ 1` integrable) is a finite measure. -/
theorem isFiniteMeasure_of_isFiniteWeightedTV {Z : Type*} [MeasurableSpace Z]
    {c : MeasureTheory.Measure Z} {w : WeightFunction Z} (hc : IsFiniteWeightedTV c w) :
    MeasureTheory.IsFiniteMeasure c := by
  refine ⟨?_⟩
  have hle : c Set.univ ≤ ∫⁻ z, ‖w z‖ₑ ∂c := by
    calc c Set.univ = ∫⁻ _, (1 : ENNReal) ∂c := by simp
      _ ≤ ∫⁻ z, ‖w z‖ₑ ∂c := MeasureTheory.lintegral_mono fun z ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (w.pos z)]
        exact ENNReal.one_le_ofReal.mpr (w.one_le z)
  exact hle.trans_lt hc.1.hasFiniteIntegral

end WeightedSupNormBanachSpace

end Papers.arxiv_2608_24709
