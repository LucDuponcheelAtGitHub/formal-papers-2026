module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Spectral.CompactCoercive
public import Mathlib.Analysis.Distribution.TestFunction
public import Papers.arxiv_2609_16481.RadialSpaces
public import Papers.arxiv_2609_16481.RadialSobolev
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.Variational.Rayleigh
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weighted Subinterval Sobolev Spaces, Embeddings, and Principal Eigenvalues (`arXiv:2609.16481`)

Weighted Sobolev spaces, zero-extension operators into $H^1_{w,R}(0, R)$, quadratic forms,
compact resolvents, principal eigenvalues ($\lambda_L$, $\lambda_R$, $\lambda_k$), and Rayleigh
variational characterizations on $(0, b)$ and $(a, b)$ ($0 < a < b \le R$), from Zhibo Cheng,
Yuchao He, Sunan Wang, and Yonghui Xia, *Finite inverse nodal problems for singular weighted
Sturm--Liouville equations: variational selection and spectral matching* (`arXiv:2609.16481v2`).

## Main declarations

- **Subinterval measures & restriction**: `radialMeasureOn_eq_restrict`, `radialRestrictLp`,
  `radialRestrictMeasure`, `integral_radialMeasure_split`, `annulusLpEquiv`.
- **Left subinterval `(0, b)`**: `ballExtendL`, `radialValL_ballExtendL_ae`,
  `radialDirichletForm_ballExtendL`, `radialForm_ballExtendL`, `radialFirstEig`,
  `isLeast_rayleighQuotient_radialFirstEig`, `exists_radialFirstEig_eigfun`,
  `radialFirstEig_mul_norm_radialValL_sq_le`, `radialFirstEig_add_const`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Bornology Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma coeFn_add_ae {p : ℝ≥0∞} {μ : Measure ℝ} (f g : Lp ℝ p μ) :
    ∀ᵐ r ∂μ, (f + g : Lp ℝ p μ) r = f r + g r := Lp.coeFn_add f g

private lemma coeFn_smul_ae {p : ℝ≥0∞} {μ : Measure ℝ} (c : ℝ) (f : Lp ℝ p μ) :
    ∀ᵐ r ∂μ, (c • f : Lp ℝ p μ) r = c * f r := Lp.coeFn_smul c f

/-! ### 1. Subinterval Radial Measures and Weighted `Lᵖ` Restriction -/

/-- `radialMeasureOn n a b` is a finite measure for all `a b : ℝ`. -/
instance instIsFiniteMeasureRadialMeasureOn (n : ℕ) (a b : ℝ) :
    IsFiniteMeasure (radialMeasureOn n a b) := isFiniteMeasure_radialMeasureOn n a b

/-- Restricting `radialMeasureOn n a b` to `(c, d) ⊆ (a, b)` recovers `radialMeasureOn n c d`. -/
theorem radialMeasureOn_eq_restrict {n : ℕ} {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    radialMeasureOn n c d = (radialMeasureOn n a b).restrict (Ioo c d) := by
  rw [radialMeasureOn_def, radialMeasureOn_def, restrict_withDensity measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioo hac hdb)]

/-- `radialMeasureOn n a b` equals `(radialMeasure n R).restrict (Ioo a b)`. -/
theorem radialMeasureOn_eq_restrict_radialMeasure {n : ℕ} {a b R : ℝ} (ha : 0 ≤ a)
    (hbR : b ≤ R) : radialMeasureOn n a b = (radialMeasure n R).restrict (Ioo a b) :=
  radialMeasureOn_eq_restrict ha hbR

/-- `radialMeasure n b` equals `(radialMeasure n R).restrict (Iio b)` for `b ≤ R`. -/
theorem radialMeasure_eq_restrict_Iio {n : ℕ} {b R : ℝ} (hbR : b ≤ R) :
    radialMeasure n b = (radialMeasure n R).restrict (Iio b) := by
  have hinter : Iio b ∩ Ioo 0 R = Ioo 0 b := by
    ext r; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_le hbR⟩⟩
  rw [radialMeasure_def, radialMeasure_def, radialMeasureOn_def, radialMeasureOn_def,
    restrict_withDensity measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hinter]

/-- Monotonicity of `radialMeasureOn` under interval inclusion. -/
theorem radialMeasureOn_le_radialMeasureOn {n : ℕ} {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    radialMeasureOn n c d ≤ radialMeasureOn n a b := by
  rw [radialMeasureOn_eq_restrict hac hdb]; exact Measure.restrict_le_self

/-- `radialMeasureOn n a b ≤ radialMeasure n R` whenever `0 ≤ a` and `b ≤ R`. -/
theorem radialMeasureOn_le_radialMeasure {n : ℕ} {a b R : ℝ} (ha : 0 ≤ a) (hbR : b ≤ R) :
    radialMeasureOn n a b ≤ radialMeasure n R := radialMeasureOn_le_radialMeasureOn ha hbR

/-- `radialMeasure n b ≤ radialMeasure n R` whenever `b ≤ R`. -/
theorem radialMeasure_le_radialMeasure {n : ℕ} {b R : ℝ} (hbR : b ≤ R) :
    radialMeasure n b ≤ radialMeasure n R := radialMeasureOn_le_radialMeasure le_rfl hbR

/-- Almost everywhere wrt `radialMeasureOn n a b` (`0 ≤ a`) equals a.e. on `Ioo a b`. -/
theorem ae_radialMeasureOn_iff {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) {P : ℝ → Prop} :
    (∀ᵐ r ∂(radialMeasureOn n a b), P r) ↔ ∀ᵐ r, r ∈ Ioo a b → P r := by
  rw [radialMeasureOn_def, ae_withDensity_iff (by fun_prop), ae_restrict_iff' measurableSet_Ioo]
  exact ⟨fun h ↦ h.mono fun r hr hrI ↦
      hr hrI (ENNReal.ofReal_pos.mpr (pow_pos (ha.trans_lt hrI.1) _)).ne',
    fun h ↦ h.mono fun r hr hrI _ ↦ hr hrI⟩

/-- For `0 ≤ a < b`, `radialMeasureOn n a b` is a nonzero measure. -/
theorem neZero_radialMeasureOn {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    NeZero (radialMeasureOn n a b) := by
  refine ⟨fun h0 ↦ ?_⟩
  have hmeas : radialMeasureOn n a b univ = 0 := by simp [h0]
  rw [← lintegral_one, lintegral_radialMeasureOn] at hmeas
  have hsub : Ioo a b ⊆ Function.support (fun r ↦ ENNReal.ofReal (r ^ (n - 1)) * 1) :=
    fun r hr ↦ by
      simp only [Function.mem_support, mul_one, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact pow_pos (ha.trans_lt hr.1) _
  have hpos : 0 < ∫⁻ r in Ioo a b, ENNReal.ofReal (r ^ (n - 1)) * 1 ∂volume := by
    rw [lintegral_pos_iff_support (by fun_prop), Measure.restrict_apply' measurableSet_Ioo]
    exact lt_of_lt_of_le (by rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith)
      (measure_mono (Set.subset_inter hsub Subset.rfl))
  exact hpos.ne' hmeas

/-- `Lᵖ_w(a, b)` is infinite-dimensional whenever `0 ≤ a < b` and `1 ≤ p ≤ ∞`. -/
theorem radialLpOn_not_finiteDimensional {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} (ha : 0 ≤ a)
    (hab : a < b) : ¬ FiniteDimensional ℝ (Lp ℝ p (radialMeasureOn n a b)) := by
  intro hfin; have hlen : 0 < b - a := sub_pos.mpr hab
  let A : ℕ → Set ℝ := fun k ↦ Ioo (a + (b - a) / ((k : ℝ) + 2)) (a + (b - a) / ((k : ℝ) + 1))
  have hAsub (k : ℕ) : A k ⊆ Ioo a b := fun r hr ↦
    ⟨lt_of_le_of_lt (by linarith [show 0 ≤ (b - a) / ((k : ℝ) + 2) by positivity]) hr.1,
      hr.2.trans_le (by linarith [div_le_self hlen.le (le_add_of_nonneg_left (Nat.cast_nonneg k))])⟩
  have hApos (k : ℕ) : radialMeasureOn n a b (A k) ≠ 0 := by
    intro h0
    have hlt : (b - a) / ((k : ℝ) + 2) < (b - a) / ((k : ℝ) + 1) := by gcongr; linarith
    have h1 := ae_iff.mp ((ae_radialMeasureOn_iff ha (n := n) (a := a) (b := b)
      (P := fun r ↦ r ∉ A k)).mp (measure_eq_zero_iff_ae_notMem.mp h0))
    refine (by rw [Real.volume_Ioo]; simpa [A] using hlt : volume (A k) ≠ 0)
      (measure_mono_null ?_ h1)
    exact fun r hr h ↦ h (hAsub k hr) hr
  have hdisj : Pairwise (fun j k ↦ Disjoint (A j) (A k)) := by
    intro j k hjk; wlog hlt : j < k generalizing j k
    · exact (this hjk.symm ((Nat.lt_or_gt_of_ne hjk).resolve_left hlt)).symm
    refine Set.disjoint_left.2 fun r hrj hrk ↦ ?_
    have hjk' : (j : ℝ) + 2 ≤ (k : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt hlt) 1
    linarith [hrj.1, hrk.2, div_le_div_of_nonneg_left hlen.le (by positivity) hjk']
  let f : ℕ → Lp ℝ p (radialMeasureOn n a b) :=
    fun k ↦ indicatorConstLp (s := A k) p measurableSet_Ioo (measure_ne_top _ _) (1 : ℝ)
  have hli : LinearIndependent ℝ f := by
    rw [linearIndependent_iff']; intro s c hsum j hj
    have h0 : ((∑ k ∈ s, c k • f k : Lp ℝ p (radialMeasureOn n a b)) : ℝ → ℝ) =ᵐ[
        radialMeasureOn n a b] 0 := hsum ▸ Lp.coeFn_zero ℝ p (radialMeasureOn n a b)
    have hae : ∀ᵐ r ∂(radialMeasureOn n a b), r ∈ A j → c j = 0 := by
      filter_upwards [h0, Lp.coeFn_fun_finsetSum s (fun k ↦ c k • f k),
        ae_all_iff.2 fun k : s ↦ coeFn_smul_ae (c k) (f k),
        ae_all_iff.2 fun k : s ↦ (indicatorConstLp_coeFn :
          (f k : ℝ → ℝ) =ᵐ[radialMeasureOn n a b] (A k).indicator fun _ ↦ (1 : ℝ))] with
          r hr0 hrsum hrsm hrInd hrAj
      have hterm : ∑ k ∈ s, (c k • f k : Lp ℝ p (radialMeasureOn n a b)) r = c j := by
        have h1 : ∀ k ∈ s, (c k • f k : Lp ℝ p (radialMeasureOn n a b)) r =
            if k = j then c j else 0 := fun k hk ↦ by
          rw [hrsm ⟨k, hk⟩, hrInd ⟨k, hk⟩]
          by_cases hkj : k = j
          · subst hkj; simp [indicator_of_mem hrAj]
          · simp [indicator_of_notMem (Set.disjoint_right.mp (hdisj hkj) hrAj), hkj]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', ite_eq_left hj]
      have hc0 : c j = 0 := by rw [← hterm, ← hrsum]; exact hr0
      exact hc0
    by_contra hcj
    refine hApos j (measure_mono_null ?_ (ae_iff.mp hae))
    exact fun r hr h ↦ hcj (h hr)
  exact Module.Finite.not_linearIndependent_of_infinite f hli

/-- Splitting a radial integral over `(0, R)` at an interior point `b ∈ [0, R]`. -/
theorem integral_radialMeasure_split {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {b R : ℝ} (hb0 : 0 ≤ b) (hbR : b ≤ R) {f : ℝ → F}
    (hf : Integrable f (radialMeasure n R)) :
    ∫ r, f r ∂(radialMeasure n R) =
      ∫ r, f r ∂(radialMeasure n b) + ∫ r, f r ∂(radialMeasureOn n b R) := by
  have hR : 0 ≤ R := hb0.trans hbR
  have hic : IntervalIntegrable (fun r ↦ r ^ (n - 1) • f r) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hR).mpr
      ((integrable_radialMeasureOn_iff le_rfl).mp hf)
  have hbmem : b ∈ uIcc 0 R := by rw [uIcc_of_le hR]; exact ⟨hb0, hbR⟩
  rw [integral_radialMeasure, integral_radialMeasure, integral_radialMeasureOn hb0,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR,
    ← intervalIntegral.integral_of_le hb0, ← intervalIntegral.integral_of_le hbR]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hic.mono_set (uIcc_subset_uIcc_left hbmem))
    (hic.mono_set (uIcc_subset_uIcc_right hbmem))).symm

/-- Continuous linear restriction `Lᵖ_w(0, R) →L[ℝ] Lᵖ_w(a, b)` for `0 ≤ a` and `b ≤ R`. -/
def radialRestrictLp {n : ℕ} {a b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 ≤ a)
    (hbR : b ≤ R) : Lp ℝ p (radialMeasure n R) →L[ℝ] Lp ℝ p (radialMeasureOn n a b) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
    (by simpa only [one_smul] using radialMeasureOn_le_radialMeasure ha hbR)

/-- Definitional formula for `radialRestrictLp`. -/
theorem radialRestrictLp_def {n : ℕ} {a b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 ≤ a)
    (hbR : b ≤ R) : radialRestrictLp (n := n) (p := p) ha hbR =
      Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
        (by simpa only [one_smul] using radialMeasureOn_le_radialMeasure ha hbR) := by
  rw [radialRestrictLp]

/-- `radialRestrictLp` agrees `radialMeasureOn n a b`-a.e. with the original function. -/
theorem radialRestrictLp_ae {n : ℕ} {a b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 ≤ a)
    (hbR : b ≤ R) (q : Lp ℝ p (radialMeasure n R)) :
    (radialRestrictLp ha hbR q : ℝ → ℝ) =ᵐ[radialMeasureOn n a b] q :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ q

/-- `radialRestrictLp` is a contraction on `Lᵖ_w`. -/
theorem norm_radialRestrictLp_le {n : ℕ} {a b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 ≤ a)
    (hbR : b ≤ R) (q : Lp ℝ p (radialMeasure n R)) : ‖radialRestrictLp ha hbR q‖ ≤ ‖q‖ := by
  have hop := Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := p) (c := 1) ENNReal.one_ne_top
    (by simpa only [one_smul] using radialMeasureOn_le_radialMeasure (n := n) ha hbR)
  simp only [ENNReal.toReal_one, Real.one_rpow] at hop
  exact (ContinuousLinearMap.le_opNorm _ q).trans (mul_le_of_le_one_left (norm_nonneg q) hop)

/-- Restricting a constant potential via `radialRestrictLp` yields a constant potential. -/
@[simp]
theorem radialRestrictLp_const {n : ℕ} {a b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 ≤ a)
    (hbR : b ≤ R) (c : ℝ) :
    radialRestrictLp ha hbR (Lp.const p (radialMeasure n R) c) =
      Lp.const p (radialMeasureOn n a b) c :=
  Lp.ext ((radialRestrictLp_ae ha hbR _).trans
    (((Measure.absolutelyContinuous_of_le (radialMeasureOn_le_radialMeasure ha hbR)).ae_eq
      (Lp.coeFn_const p _ c)).trans (Lp.coeFn_const p _ c).symm))

/-- Continuous linear restriction `Lᵖ_w(0, R) →L[ℝ] Lᵖ_w(0, b)` for `b ≤ R`. -/
def radialRestrictMeasure {n : ℕ} {b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hbR : b ≤ R) :
    Lp ℝ p (radialMeasure n R) →L[ℝ] Lp ℝ p (radialMeasure n b) := radialRestrictLp le_rfl hbR

/-- Definitional formula for `radialRestrictMeasure`. -/
theorem radialRestrictMeasure_def {n : ℕ} {b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hbR : b ≤ R) :
    radialRestrictMeasure (n := n) (p := p) hbR = radialRestrictLp le_rfl hbR := by
  rw [radialRestrictMeasure]

/-- `radialRestrictMeasure` agrees `radialMeasure n b`-a.e. with the original function. -/
theorem radialRestrictMeasure_ae {n : ℕ} {b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hbR : b ≤ R)
    (q : Lp ℝ p (radialMeasure n R)) :
    (radialRestrictMeasure hbR q : ℝ → ℝ) =ᵐ[radialMeasure n b] q :=
  radialRestrictLp_ae le_rfl hbR q

/-- `radialRestrictMeasure` is a contraction on `Lᵖ_w`. -/
theorem norm_radialRestrictMeasure_le {n : ℕ} {b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hbR : b ≤ R)
    (q : Lp ℝ p (radialMeasure n R)) : ‖radialRestrictMeasure hbR q‖ ≤ ‖q‖ :=
  norm_radialRestrictLp_le le_rfl hbR q

/-- Restricting a constant potential via `radialRestrictMeasure` yields a constant potential. -/
@[simp]
theorem radialRestrictMeasure_const {n : ℕ} {b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hbR : b ≤ R)
    (c : ℝ) : radialRestrictMeasure hbR (Lp.const p (radialMeasure n R) c) =
      Lp.const p (radialMeasure n b) c := radialRestrictLp_const le_rfl hbR c

/-- On `(a, b)` with `0 < a`, `radialMeasureOn n a b ≤ b^(n - 1) • volume.restrict (Ioo a b)`. -/
theorem radialMeasureOn_le_smul_volume {n : ℕ} {a b : ℝ} (ha : 0 < a) :
    radialMeasureOn n a b ≤ ENNReal.ofReal (b ^ (n - 1)) • volume.restrict (Ioo a b) := by
  rw [radialMeasureOn_def]; nth_rw 2 [← withDensity_one (μ := volume.restrict (Ioo a b))]
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]; refine withDensity_mono ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (ha.trans hr.1).le hr.2.le _)

/-- On `(a, b)` with `0 < a`, `volume.restrict (Ioo a b) ≤ (a^(n - 1))⁻¹ • radialMeasureOn`. -/
theorem volume_le_smul_radialMeasureOn {n : ℕ} {a b : ℝ} (ha : 0 < a) :
    volume.restrict (Ioo a b) ≤ ENNReal.ofReal ((a ^ (n - 1))⁻¹) • radialMeasureOn n a b := by
  rw [radialMeasureOn_def, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  nth_rw 1 [← withDensity_one (μ := volume.restrict (Ioo a b))]; refine withDensity_mono ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg ha.le _)), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by
    rw [inv_mul_eq_div, one_le_div (pow_pos ha _)]; exact pow_le_pow_left₀ ha.le hr.1.le _)

/-- Continuous linear equivalence between `Lᵖ(a, b)` and `Lᵖ_w(a, b)` for `0 < a`. -/
def annulusLpEquiv (n : ℕ) (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (ha : 0 < a) :
    Lp ℝ p (volume.restrict (Ioo a b)) ≃L[ℝ] Lp ℝ p (radialMeasureOn n a b) where
  toLinearMap := (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
    (radialMeasureOn_le_smul_volume ha)).toLinearMap
  invFun := Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (volume_le_smul_radialMeasureOn ha)
  left_inv f := Lp.ext ((Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).trans
    ((Measure.absolutelyContinuous_of_le_smul (volume_le_smul_radialMeasureOn ha)).ae_eq
      (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ f)))
  right_inv g := Lp.ext ((Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).trans
    ((Measure.absolutelyContinuous_of_le_smul (radialMeasureOn_le_smul_volume ha)).ae_eq
      (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ g)))
  continuous_toFun := ContinuousLinearMap.continuous _
  continuous_invFun := ContinuousLinearMap.continuous _

/-- Almost-everywhere agreement of `annulusLpEquiv` with the input `Lᵖ(a, b)` function. -/
theorem annulusLpEquiv_ae {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (f : Lp ℝ p (volume.restrict (Ioo a b))) :
    (annulusLpEquiv n a b p ha f : ℝ → ℝ) =ᵐ[radialMeasureOn n a b] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ f

/-- Almost-everywhere agreement of `(annulusLpEquiv ...).symm` with the input `Lᵖ_w(a, b)` fn. -/
theorem annulusLpEquiv_symm_ae {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (g : Lp ℝ p (radialMeasureOn n a b)) :
    ((annulusLpEquiv n a b p ha).symm g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ g

/-! ### 2. Abstract Shifted Rayleigh Helpers and Left Singular Subinterval `(0, b)` -/

section RayleighHelpers

/-- Shifted Rayleigh quotient minimum for a symmetric coercive perturbation `B = a + μ ⟪J·, J·⟫`. -/
theorem shifted_isLeast_rayleigh {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a B : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    (hJ_comp : IsCompactOperator J) (hJ_inj : Function.Injective J) (hJ_ne : J ≠ 0)
    (hB_symm : ∀ u v, B u v = B v u) {μ : ℝ} (hB_eq : ∀ u v, B u v = a u v + μ * ⟪J u, J v⟫_ℝ)
    (hcoerc : IsCoercive B) :
    IsLeast {r : ℝ | ∃ v : V, v ≠ 0 ∧ a v v / ‖J v‖ ^ 2 = r}
      (‖hcoerc.formSolutionOperator J‖⁻¹ - μ) := by
  have hleast := hcoerc.isLeast_rayleighQuotient hJ_comp hB_symm hJ_ne
  have hJ0 : ∀ v : V, J v ≠ 0 ↔ v ≠ 0 := fun v ↦
    ⟨fun hv he ↦ hv (by rw [he, map_zero]), fun hv he ↦ hv (hJ_inj (he.trans (map_zero _).symm))⟩
  have hdiv : ∀ {v : V}, v ≠ 0 → B v v / ‖J v‖ ^ 2 = a v v / ‖J v‖ ^ 2 + μ := fun {v} hv ↦ by
    have hn0 : ‖J v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ((hJ0 v).mpr hv))
    rw [hB_eq v v, real_inner_self_eq_norm_sq, add_div, mul_div_cancel_right₀ _ hn0]
  refine ⟨?_, fun r ⟨v, hv, hr⟩ ↦ by
    subst hr; linarith [hleast.2 ⟨v, (hJ0 v).mpr hv, rfl⟩, hdiv hv]⟩
  obtain ⟨v, hv, heq⟩ := hleast.1
  exact ⟨v, (hJ0 v).mp hv, by linarith [hdiv ((hJ0 v).mp hv), heq]⟩

/-- Attainment of the shifted Rayleigh minimum by a nonzero ground-state eigenfunction. -/
theorem shifted_exists_eigfun {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a B : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H}
    (hJ_comp : IsCompactOperator J) (hJ_ne : J ≠ 0) (hB_symm : ∀ u v, B u v = B v u)
    {μ : ℝ} (hB_eq : ∀ u v, B u v = a u v + μ * ⟪J u, J v⟫_ℝ) (hcoerc : IsCoercive B) :
    ∃ u : V, u ≠ 0 ∧
      ∀ v : V, a u v = (‖hcoerc.formSolutionOperator J‖⁻¹ - μ) * ⟪J u, J v⟫_ℝ := by
  obtain ⟨u, hu, heig⟩ :=
    hcoerc.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner hJ_comp hB_symm hJ_ne
  exact ⟨u, hu, fun v ↦ by linarith [heig v, hB_eq u v]⟩

/-- Shift of the minimum Rayleigh quotient when adding `c * ‖J v‖²` to a bilinear form. -/
theorem rayleigh_add_const_eq {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a a' : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H} (hJ_inj : Function.Injective J)
    {l₀ l₁ c : ℝ} (h0 : IsLeast {r : ℝ | ∃ v : V, v ≠ 0 ∧ a v v / ‖J v‖ ^ 2 = r} l₀)
    (h1 : IsLeast {r : ℝ | ∃ v : V, v ≠ 0 ∧ a' v v / ‖J v‖ ^ 2 = r} l₁)
    (hform : ∀ v : V, a' v v = a v v + c * ‖J v‖ ^ 2) : l₁ = l₀ + c := by
  have hdiv : ∀ {v : V}, v ≠ 0 → a' v v / ‖J v‖ ^ 2 = a v v / ‖J v‖ ^ 2 + c := fun {v} hv ↦ by
    have hn0 : ‖J v‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h ↦ hv (hJ_inj (h.trans (map_zero _).symm)))
    rw [hform v, add_div, mul_div_cancel_right₀ _ hn0]
  refine h1.unique ⟨?_, fun r ⟨v, hv, hr⟩ ↦ by
    subst hr; rw [hdiv hv]; exact add_le_add_left (h0.2 ⟨v, hv, rfl⟩) c⟩
  obtain ⟨v, hv, heq⟩ := h0.1; exact ⟨v, hv, by rw [hdiv hv, heq]⟩

end RayleighHelpers

/-- Inclusion `radialBall n b ≤ radialBall n R` for `b ≤ R`. -/
theorem radialBall_le_radialBall {n : ℕ} {b R : ℝ} (hbR : b ≤ R) :
    radialBall n b ≤ radialBall n R := fun _ h ↦
  mem_radialBall_iff.mpr ((mem_radialBall_iff.mp h).trans_le hbR)

private lemma indicator_radialBall_eq_indicator_Iio {n : ℕ} (b : ℝ) (f : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (radialBall n b : Set (EuclideanSpace ℝ (Fin n))).indicator (fun y ↦ f ‖y‖) x =
      (Iio b).indicator f ‖x‖ := by
  by_cases hxb : ‖x‖ < b
  · rw [indicator_of_mem (mem_radialBall_iff.mpr hxb), indicator_of_mem (mem_Iio.mpr hxb)]
  · rw [indicator_of_notMem (mt mem_radialBall_iff.mp hxb),
      indicator_of_notMem (mt mem_Iio.mp hxb)]

private lemma extendByZeroL_mem_radialH10 {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hbR : b ≤ R)
    (u : RadialH10 n b) :
    TauCeti.W1p0.extendByZeroL (radialBall_le_radialBall hbR : radialBall n b ≤ radialBall n R)
        (RadialH10.subtypeL n b u) ∈ (radialH10Submodule n R).toSubmodule := by
  rw [ClosedSubmodule.mem_toSubmodule_iff, radialH10Submodule_def, ClosedSubmodule.mem_comap,
    TauCeti.W1p0.valueL_apply, TauCeti.W1p0.value_extendByZeroL,
    mem_radialLpSubspace_iff_exists_radial_ae hn]
  refine ⟨(Iio b).indicator (radialValL n b hn u : ℝ → ℝ), ?_⟩
  have hcoe := TauCeti.coeFn_extendByZeroLpₗᵢ ℝ (radialBall n b).isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr (radialBall_le_radialBall hbR : radialBall n b ≤ radialBall n R))
    (TauCeti.W1p.value ((RadialH10.subtypeL n b u : TauCeti.W1p0 volume (radialBall n b) 2) :
      TauCeti.W1p volume (radialBall n b) 2))
  have hind := ae_restrict_of_ae (s := (radialBall n R : Set (EuclideanSpace ℝ (Fin n))))
    ((ae_eq_restrict_iff_indicator_ae_eq (radialBall n b).isOpen.measurableSet).mp
      (radialValL_ae (hn := hn) u))
  filter_upwards [hcoe, hind] with x hx1 hx2
  rw [← RadialH10.subtypeL_apply] at hx2
  exact hx1.trans (hx2.trans (indicator_radialBall_eq_indicator_Iio b _ x))

/-- Zero extension `H¹_{w,R}(0, b) →L[ℝ] H¹_{w,R}(0, R)` for `1 ≤ n` and `b ≤ R`. -/
def ballExtendL {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hbR : b ≤ R) :
    RadialH10 n b →L[ℝ] RadialH10 n R :=
  ((TauCeti.W1p0.extendByZeroL
      (radialBall_le_radialBall hbR : radialBall n b ≤ radialBall n R)).comp
    (RadialH10.subtypeL n b)).codRestrict
    (radialH10Submodule n R).toSubmodule (fun u ↦ by
      rw [ContinuousLinearMap.comp_apply]; exact extendByZeroL_mem_radialH10 hn hbR u)

/-- Underlying `H¹₀(B_R)` element of `ballExtendL hn hbR u`. -/
@[simp, grind =]
theorem coe_ballExtendL {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hbR : b ≤ R) (u : RadialH10 n b) :
    ((ballExtendL hn hbR u : RadialH10 n R) : TauCeti.W1p0 volume (radialBall n R) 2) =
      TauCeti.W1p0.extendByZeroL (radialBall_le_radialBall hbR)
        (u : TauCeti.W1p0 volume (radialBall n b) 2) := by
  rw [ballExtendL]
  change TauCeti.W1p0.extendByZeroL (radialBall_le_radialBall hbR) (RadialH10.subtypeL n b u) = _
  rw [RadialH10.subtypeL_apply]

/-- `ballExtendL` preserves the `H¹` norm. -/
theorem norm_ballExtendL {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hbR : b ≤ R) (u : RadialH10 n b) :
    ‖ballExtendL hn hbR u‖ = ‖u‖ := by
  change ‖((ballExtendL hn hbR u : RadialH10 n R) : TauCeti.W1p0 volume (radialBall n R) 2)‖ =
    ‖(u : TauCeti.W1p0 volume (radialBall n b) 2)‖
  rw [coe_ballExtendL, TauCeti.W1p0.norm_extendByZeroL]

/-- `radialValL (ballExtendL hn hbR u)` equals `(Iio b).indicator (radialValL u)` a.e. -/
theorem radialValL_ballExtendL_ae {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hbR : b ≤ R)
    (u : RadialH10 n b) :
    (radialValL n R hn (ballExtendL hn hbR u) : ℝ → ℝ) =ᵐ[radialMeasure n R]
      (Iio b).indicator (radialValL n b hn u : ℝ → ℝ) := by
  rw [Filter.EventuallyEq, ← ae_comp_norm_ball_iff hn R]
  let uR : TauCeti.W1p0 volume (radialBall n R) 2 := ballExtendL hn hbR u
  let ub : TauCeti.W1p0 volume (radialBall n b) 2 := u
  have h2 : (TauCeti.W1p.value (uR : TauCeti.W1p volume (radialBall n R) 2) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
      (radialBall n b : Set (EuclideanSpace ℝ (Fin n))).indicator
        (TauCeti.W1p.value (ub : TauCeti.W1p volume (radialBall n b) 2) :
          EuclideanSpace ℝ (Fin n) → ℝ) := by
    dsimp only [uR]; rw [coe_ballExtendL, TauCeti.W1p0.value_extendByZeroL]
    exact TauCeti.coeFn_extendByZeroLpₗᵢ ℝ (radialBall n b).isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (radialBall_le_radialBall hbR)) _
  have hind := ae_restrict_of_ae (s := (radialBall n R : Set (EuclideanSpace ℝ (Fin n))))
    ((ae_eq_restrict_iff_indicator_ae_eq (radialBall n b).isOpen.measurableSet).mp
      (radialValL_ae (hn := hn) u))
  filter_upwards [radialValL_ae (hn := hn) (ballExtendL hn hbR u), h2, hind] with x hx1 hx2 hx3
  exact hx1.symm.trans (hx2.trans (hx3.trans (indicator_radialBall_eq_indicator_Iio b _ x)))

/-- On `(0, b)`, `radialValL (ballExtendL hn hbR u)` agrees a.e. with `radialValL u`. -/
theorem radialValL_ballExtendL_ae_on_ball {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hbR : b ≤ R)
    (u : RadialH10 n b) :
    (radialValL n R hn (ballExtendL hn hbR u) : ℝ → ℝ) =ᵐ[radialMeasure n b]
      radialValL n b hn u := by
  have h1 := ae_mono (radialMeasure_le_radialMeasure hbR) (radialValL_ballExtendL_ae hn hbR u)
  have h2 : ∀ᵐ r ∂(radialMeasure n b), r ∈ Iio b := by
    rw [ae_radialMeasure_iff]; exact ae_of_all _ fun _ hr ↦ hr.2
  filter_upwards [h1, h2] with r hr1 hr2; rw [hr1, indicator_of_mem hr2]

/-- Outside `(0, b)`, `radialValL (ballExtendL hn hbR u)` vanishes `radialMeasure n R`-a.e. -/
theorem radialValL_ballExtendL_ae_zero_of_ge {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hbR : b ≤ R)
    (u : RadialH10 n b) :
    ∀ᵐ r ∂(radialMeasure n R), b ≤ r → radialValL n R hn (ballExtendL hn hbR u) r = 0 := by
  filter_upwards [radialValL_ballExtendL_ae hn hbR u] with r hr hbr
  rw [hr, indicator_of_notMem (not_lt.mpr hbr)]

/-- `ballExtendL` preserves `L²_w` inner products. -/
theorem inner_radialValL_ballExtendL {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hbR : b ≤ R)
    (u v : RadialH10 n b) :
    ⟪radialValL n R hn (ballExtendL hn hbR u), radialValL n R hn (ballExtendL hn hbR v)⟫_ℝ =
      ⟪radialValL n b hn u, radialValL n b hn v⟫_ℝ := by
  have h1 := inner_value_eq_sphereArea_mul_inner_radialValL (hn := hn)
    (ballExtendL hn hbR u) (ballExtendL hn hbR v)
  have h2 := inner_value_eq_sphereArea_mul_inner_radialValL (hn := hn) u v
  rw [coe_ballExtendL, coe_ballExtendL, TauCeti.W1p0.value_extendByZeroL,
    TauCeti.W1p0.value_extendByZeroL, LinearIsometry.inner_map_map] at h1
  exact mul_left_cancel₀ (sphereArea_pos hn).ne' (h1.symm.trans h2)

/-- `ballExtendL` preserves the `L²_w` norm of `radialValL`. -/
theorem norm_radialValL_ballExtendL {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hbR : b ≤ R)
    (u : RadialH10 n b) :
    ‖radialValL n R hn (ballExtendL hn hbR u)‖ = ‖radialValL n b hn u‖ := by
  have hsq : ‖radialValL n R hn (ballExtendL hn hbR u)‖ ^ 2 = ‖radialValL n b hn u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_radialValL_ballExtendL hn hbR u u]
  nlinarith [norm_nonneg (radialValL n R hn (ballExtendL hn hbR u)),
    norm_nonneg (radialValL n b hn u)]

/-- `ballExtendL` preserves `radialDirichletForm`. -/
theorem radialDirichletForm_ballExtendL {n : ℕ} {b R : ℝ} (hn : 1 ≤ n) (hbR : b ≤ R)
    (u v : RadialH10 n b) :
    radialDirichletForm n R (ballExtendL hn hbR u) (ballExtendL hn hbR v) =
      radialDirichletForm n b u v := by
  have hgrad (w : RadialH10 n b) :
      radialGradL n R (ballExtendL hn hbR w) =
        TauCeti.extendByZeroLpₗᵢ ℝ volume (radialBall n b).isOpen.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr (radialBall_le_radialBall hbR)) (radialGradL n b w) := by
    rw [radialGradL_apply, radialGradL_apply, coe_ballExtendL, TauCeti.W1p0.gradient_extendByZeroL]
  rw [radialDirichletForm_def, radialDirichletForm_def, hgrad u, hgrad v,
    LinearIsometry.inner_map_map]

/-- Potential form identity for `ballExtendL` via `radialRestrictMeasure`. -/
theorem radialPotentialForm_ballExtendL {n : ℕ} {b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) (hb : 0 < b) (hbR : b ≤ R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (u v : RadialH10 n b) :
    radialPotentialForm hn (hb.trans_le hbR) hp hpn q
        (ballExtendL (by omega) hbR u) (ballExtendL (by omega) hbR v) =
      radialPotentialForm hn hb hp hpn (radialRestrictMeasure hbR q) u v := by
  rw [radialPotentialForm_apply, radialPotentialForm_apply]
  have hae : ∀ᵐ r ∂(radialMeasure n R),
      q r * (radialValL n R (by omega) (ballExtendL (by omega) hbR u) r *
        radialValL n R (by omega) (ballExtendL (by omega) hbR v) r) =
      (Iio b).indicator (fun r ↦ q r * (radialValL n b (by omega) u r *
        radialValL n b (by omega) v r)) r := by
    filter_upwards [radialValL_ballExtendL_ae (by omega) hbR u,
      radialValL_ballExtendL_ae (by omega) hbR v] with r hu hv
    rw [hu, hv]; by_cases hr : r ∈ Iio b <;> simp [hr]
  rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Iio,
    ← radialMeasure_eq_restrict_Iio hbR]
  exact MeasureTheory.integral_congr_ae
    ((radialRestrictMeasure_ae hbR q).mono fun r hr ↦ congrArg (· * _) hr.symm)

/-- Quadratic form identity for `ballExtendL` via `radialRestrictMeasure`. -/
theorem radialForm_ballExtendL {n : ℕ} {b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) (hb : 0 < b) (hbR : b ≤ R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (u v : RadialH10 n b) :
    radialForm hn (hb.trans_le hbR) hp hpn q
        (ballExtendL (by omega) hbR u) (ballExtendL (by omega) hbR v) =
      radialForm hn hb hp hpn (radialRestrictMeasure hbR q) u v := by
  rw [radialForm_apply, radialForm_apply, radialDirichletForm_ballExtendL (by omega) hbR u v,
    ← radialPotentialForm_apply hn (hb.trans_le hbR) hp hpn q,
    ← radialPotentialForm_apply hn hb hp hpn (radialRestrictMeasure hbR q),
    radialPotentialForm_ballExtendL hn hb hbR hp hpn q u v]

/-- `radialValL n R hn` is nonzero whenever `1 ≤ n` and `0 < R`. -/
theorem radialValL_ne_zero {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (hR : 0 < R) :
    radialValL n R hn ≠ 0 := by
  intro h0
  have hbot : Lp.const 2 (radialMeasure n R) (1 : ℝ) = 0 := by
    have hmem := denseRange_radialValL n R hn (Lp.const 2 (radialMeasure n R) (1 : ℝ))
    have hsub : Set.range (radialValL n R hn) ⊆ {(0 : Lp ℝ 2 (radialMeasure n R))} := by
      rintro _ ⟨u, rfl⟩; simp [h0]
    exact Set.mem_singleton_iff.mp ((closure_mono hsub).trans_eq isClosed_singleton.closure_eq hmem)
  have hne : NeZero (radialMeasure n R) := neZero_radialMeasure hR
  have hnorm : ‖Lp.const 2 (radialMeasure n R) (1 : ℝ)‖ = 0 := by simp [hbot]
  rw [Lp.norm_const 2 (radialMeasure n R) (1 : ℝ) (by norm_num)] at hnorm
  have hpos : 0 < (radialMeasure n R).real Set.univ := measureReal_nonneg.lt_of_ne'
    (Iff.mpr measureReal_ne_zero_iff (Measure.measure_univ_ne_zero.mpr hne.out))
  linarith [mul_pos (by simp : (0 : ℝ) < ‖(1 : ℝ)‖)
    (Real.rpow_pos_of_pos hpos (1 / (2 : ℝ≥0∞).toReal))]

/-- Principal eigenvalue `λ_L(q; b)` of `-w⁻¹(w y')' + q y = λ y` on `(0, b)`. -/
def radialFirstEig {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n b)) : ℝ :=
  ‖(isCoercive_radialShiftedForm hn hb hp hpn (le_refl ‖q‖)
    (le_refl (radialFormBoundConst n b p (1 / 2) ‖q‖ + 1 / 2))).formSolutionOperator
      (radialValL n b (by omega))‖⁻¹ - (radialFormBoundConst n b p (1 / 2) ‖q‖ + 1 / 2)

/-- Definitional formula for `radialFirstEig`. -/
theorem radialFirstEig_def {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n b)) :
    radialFirstEig hn hb hp hpn q =
      ‖(isCoercive_radialShiftedForm hn hb hp hpn (le_refl ‖q‖)
        (le_refl (radialFormBoundConst n b p (1 / 2) ‖q‖ + 1 / 2))).formSolutionOperator
          (radialValL n b (by omega))‖⁻¹ -
        (radialFormBoundConst n b p (1 / 2) ‖q‖ + 1 / 2) := by rw [radialFirstEig]

/-- **Rayleigh principle for `radialFirstEig`**: minimum of `a_q(v, v) / ‖v‖²_{L²_w}`. -/
theorem isLeast_rayleighQuotient_radialFirstEig {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hb : 0 < b) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n b)) :
    IsLeast {r : ℝ | ∃ v : RadialH10 n b, v ≠ 0 ∧
        radialForm hn hb hp hpn q v v / ‖radialValL n b (by omega) v‖ ^ 2 = r}
      (radialFirstEig hn hb hp hpn q) := by
  rw [radialFirstEig_def]
  exact shifted_isLeast_rayleigh (isCompactOperator_radialValL n b (by omega))
    (radialValL_injective (by omega)) (radialValL_ne_zero (by omega) hb)
    (radialShiftedForm_symm hn hb hp hpn q _) (radialShiftedForm_apply hn hb hp hpn q _)
    (isCoercive_radialShiftedForm hn hb hp hpn (le_refl ‖q‖) (le_refl _))

/-- `radialFirstEig` equals the infimum of the Rayleigh quotients on `RadialH10 n b \ {0}`. -/
theorem radialFirstEig_eq_sInf {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n b)) :
    radialFirstEig hn hb hp hpn q =
      sInf {r : ℝ | ∃ v : RadialH10 n b, v ≠ 0 ∧
        radialForm hn hb hp hpn q v v / ‖radialValL n b (by omega) v‖ ^ 2 = r} :=
  (isLeast_rayleighQuotient_radialFirstEig hn hb hp hpn q).csInf_eq.symm

/-- Attainment of `radialFirstEig` by a nonzero principal eigenfunction in `RadialH10 n b`. -/
theorem exists_radialFirstEig_eigfun {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n b)) :
    ∃ u : RadialH10 n b, u ≠ 0 ∧
      ∀ v : RadialH10 n b, radialForm hn hb hp hpn q u v =
        radialFirstEig hn hb hp hpn q *
          ⟪radialValL n b (by omega) u, radialValL n b (by omega) v⟫_ℝ := by
  rw [radialFirstEig_def]
  exact shifted_exists_eigfun (isCompactOperator_radialValL n b (by omega))
    (radialValL_ne_zero (by omega) hb) (radialShiftedForm_symm hn hb hp hpn q _)
    (radialShiftedForm_apply hn hb hp hpn q _)
    (isCoercive_radialShiftedForm hn hb hp hpn (le_refl ‖q‖) (le_refl _))

/-- **Rayleigh lower bound**: `λ_L(q; b) ‖v‖²_{L²_w} ≤ a_q(v, v)` for all `v ∈ H¹_{w,R}(0, b)`. -/
theorem radialFirstEig_mul_norm_radialValL_sq_le {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hb : 0 < b) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n b))
    (v : RadialH10 n b) :
    radialFirstEig hn hb hp hpn q * ‖radialValL n b (by omega) v‖ ^ 2 ≤
      radialForm hn hb hp hpn q v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hpos : 0 < ‖radialValL n b (by omega) v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h ↦
      hv (radialValL_injective (by omega) (h.trans (map_zero _).symm)))
    exact (le_div_iff₀ hpos).mp
      ((isLeast_rayleighQuotient_radialFirstEig hn hb hp hpn q).2 ⟨v, hv, rfl⟩)

/-- Translation invariance of `radialFirstEig`: adding `c` to `q` shifts `λ_L(q; b)` by `c`. -/
theorem radialFirstEig_add_const {n : ℕ} {b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hb : 0 < b) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n b)) (c : ℝ) :
    radialFirstEig hn hb hp hpn (q + Lp.const p (radialMeasure n b) c) =
      radialFirstEig hn hb hp hpn q + c := by
  refine rayleigh_add_const_eq (a := radialForm hn hb hp hpn q)
    (a' := radialForm hn hb hp hpn (q + Lp.const p (radialMeasure n b) c))
    (radialValL_injective (by omega)) (isLeast_rayleighQuotient_radialFirstEig hn hb hp hpn q)
    (isLeast_rayleighQuotient_radialFirstEig hn hb hp hpn
      (q + Lp.const p (radialMeasure n b) c)) fun v ↦ ?_
  rw [radialForm_apply, radialForm_apply, ← radialPotentialForm_apply hn hb hp hpn q,
    ← radialPotentialForm_apply hn hb hp hpn (q + Lp.const p (radialMeasure n b) c),
    ← radialPotentialFormOp_apply hn hb hp hpn q,
    ← radialPotentialFormOp_apply hn hb hp hpn (q + Lp.const p (radialMeasure n b) c),
    map_add, add_apply, add_apply, radialPotentialFormOp_apply, radialPotentialFormOp_apply,
    radialPotentialForm_apply, radialPotentialForm_apply, add_assoc]
  refine congrArg (_ + ·) (congrArg (_ + ·) ?_)
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const p (radialMeasure n b) c] with r hc
  rw [hc, Function.const_apply, Real.norm_eq_abs, sq_abs, sq]


end Papers.arxiv_2609_16481

end
