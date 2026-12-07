module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2604_00714.MultidimRLCont

import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Multidimensional Riemann–Liouville Operators on $\mathrm{L}^p((a, T))$

This module constructs the canonical dense embedding `contToLp` from $C([a, T], \mathbb{R})$ into
$\mathrm{L}^p((a, T))$ ($1 \le p < \infty$) and the continuous linear extension `multidimRLLp`
of `multidimRLCont` for *Characterizations of fractional operators via integral transforms*
(`arXiv:2604.00714v2`) by Daniel Cao Labora and Marc Jornet, proved in Lean with standard axioms.
-/

@[expose] public section

namespace Papers.arxiv_2604_00714

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

/-! ### 2. Continuous Embedding into $\mathrm{L}^p((a, T))$ and $\mathrm{L}^p$ Operator Bounds -/

lemma openBox_ae_eq_closedBox {n : ℕ} (a T : Fin n → ℝ) :
    openBox a T =ᵐ[volume] closedBox a T := by
  rw [openBox_def, closedBox_def, volume_pi]
  exact MeasureTheory.Measure.pi_Ioo_ae_eq_pi_Icc

instance isFiniteMeasure_restrict_openBox {n : ℕ} (a T : Fin n → ℝ) :
    IsFiniteMeasure (volume.restrict (openBox a T)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  refine lt_of_le_of_lt (measure_mono fun x hx ↦ mem_closedBox_iff.mpr fun i ↦
    ⟨(mem_openBox_iff.mp hx i).1.le, (mem_openBox_iff.mp hx i).2.le⟩) ?_
  exact (isCompact_closedBox a T).measure_lt_top

/-- Continuous extension of $f \in C([a, T], \mathbb{R})$ to a bounded continuous function on
$\mathbb{R}^n$ via coordinatewise clamping, bundled as a linear isometry. -/
noncomputable def clampExtendBounded {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j) :
    C(closedBox a T, ℝ) →ₗᵢ[ℝ] ((Fin n → ℝ) →ᵇ ℝ) where
  toFun f := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ f (clampToClosedBox (fun j ↦ (haT j).le) x))
    (f.continuous.comp (continuous_clampToClosedBox (fun j ↦ (haT j).le)))
    ‖f‖ (fun _ ↦ f.norm_coe_le_norm _)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' f := by
    let bf := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ f (clampToClosedBox (fun j ↦ (haT j).le) x))
      (f.continuous.comp (continuous_clampToClosedBox (fun j ↦ (haT j).le)))
      ‖f‖ (fun _ ↦ f.norm_coe_le_norm _)
    change ‖bf‖ = ‖f‖
    refine le_antisymm
      (BoundedContinuousFunction.norm_le (norm_nonneg f) |>.mpr fun _ ↦ f.norm_coe_le_norm _) ?_
    refine ContinuousMap.norm_le f (norm_nonneg bf) |>.mpr fun y ↦ ?_
    have heval : bf y.1 = f y :=
      congrArg f (Subtype.ext (clampToClosedBox_eq_self (fun j ↦ (haT j).le) y.2))
    rw [← heval]
    exact BoundedContinuousFunction.norm_coe_le_norm bf y.1

@[simp, grind =]
lemma clampExtendBounded_apply {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (f : C(closedBox a T, ℝ)) (x : Fin n → ℝ) :
    clampExtendBounded haT f x = f (clampToClosedBox (fun j ↦ (haT j).le) x) := rfl

lemma clampExtendBounded_eq_on_closedBox {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (f : C(closedBox a T, ℝ)) (y : closedBox a T) :
    clampExtendBounded haT f y.1 = f y :=
  congrArg f (Subtype.ext (clampToClosedBox_eq_self (fun j ↦ (haT j).le) y.2))

/-- Canonical continuous linear embedding of $C([a, T], \mathbb{R})$ into
$\mathrm{L}^p(\text{openBox } a\ T)$ for $1 \le p \le \infty$. -/
noncomputable def contToLp {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    C(closedBox a T, ℝ) →L[ℝ] Lp ℝ p (volume.restrict (openBox a T)) :=
  (BoundedContinuousFunction.toLp (E := ℝ) p (volume.restrict (openBox a T)) ℝ).comp
    (clampExtendBounded haT).toContinuousLinearMap

/-- Almost-everywhere evaluation of `contToLp`: on `openBox a T`, `contToLp haT p f` agrees
almost everywhere with $x \mapsto f(x)$. -/
lemma coeFn_contToLp {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : C(closedBox a T, ℝ)) :
    ∀ᵐ x ∂(volume.restrict (openBox a T)),
      contToLp haT p f x = f (clampToClosedBox (fun j ↦ (haT j).le) x) :=
  BoundedContinuousFunction.coeFn_toLp (E := ℝ) p (volume.restrict (openBox a T)) ℝ
    (clampExtendBounded haT f)

/-- Dense range of `contToLp` in $\mathrm{L}^p(\text{openBox } a\ T)$ for $1 \le p < \infty$. -/
theorem denseRange_contToLp {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    DenseRange (contToLp haT p) := by
  refine (BoundedContinuousFunction.toLp_denseRange ℝ
    (volume.restrict (openBox a T)) ℝ hp).mono ?_
  rintro _ ⟨g, rfl⟩
  let gRestr : C(closedBox a T, ℝ) := ⟨fun y ↦ g y.1, g.continuous.comp continuous_subtype_val⟩
  refine ⟨gRestr, ?_⟩
  apply Lp.ext
  refine (BoundedContinuousFunction.coeFn_toLp (E := ℝ) p
    (volume.restrict (openBox a T)) ℝ (clampExtendBounded haT gRestr)).trans ?_
  refine EventuallyEq.trans ?_
    (BoundedContinuousFunction.coeFn_toLp (E := ℝ) p (volume.restrict (openBox a T)) ℝ g).symm
  filter_upwards [ae_restrict_mem (measurableSet_openBox a T)] with x hx
  have hx_cl : x ∈ closedBox a T := mem_closedBox_iff.mpr fun j ↦
    ⟨(mem_openBox_iff.mp hx j).1.le, (mem_openBox_iff.mp hx j).2.le⟩
  exact clampExtendBounded_eq_on_closedBox haT gRestr ⟨x, hx_cl⟩

/-- Injectivity of `contToLp`: two continuous functions on `closedBox a T` with equal $\mathrm{L}^p$
classes on `openBox a T` are equal everywhere on `closedBox a T`. -/
theorem contToLp_injective {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (contToLp haT p) := by
  intro f₁ f₂ hfg
  have hae : ∀ᵐ x ∂(volume.restrict (openBox a T)),
      clampExtendBounded haT f₁ x = clampExtendBounded haT f₂ x := by
    filter_upwards [coeFn_contToLp haT p f₁, coeFn_contToLp haT p f₂] with x h1 h2
    simp only [clampExtendBounded_apply]
    rw [← h1, ← h2, hfg]
  have hcl_sub : closedBox a T ⊆ closure (openBox a T) := by
    rw [openBox_def, closure_pi_set, closedBox_def]
    intro x hx j hj
    dsimp only
    rw [closure_Ioo (haT j).ne]
    exact hx j hj
  have heq_open : Set.EqOn (clampExtendBounded haT f₁) (clampExtendBounded haT f₂)
      (openBox a T) := by
    intro x hx
    by_contra hne
    have hop : IsOpen {y : Fin n → ℝ | clampExtendBounded haT f₁ y ≠ clampExtendBounded haT f₂ y} :=
      isOpen_ne_fun (map_continuous _) (map_continuous _)
    let U := openBox a T ∩
      {y : Fin n → ℝ | clampExtendBounded haT f₁ y ≠ clampExtendBounded haT f₂ y}
    have hU_open : IsOpen U := (isOpen_openBox a T).inter hop
    have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x, hx, hne⟩
    have hU_zero : volume U = 0 := by
      have h0 : (volume.restrict (openBox a T))
          {y : Fin n → ℝ | clampExtendBounded haT f₁ y ≠ clampExtendBounded haT f₂ y} = 0 :=
        ae_iff.mp hae
      rwa [Measure.restrict_apply' (measurableSet_openBox a T), inter_comm] at h0
    exact hU_pos.ne' hU_zero
  have heq_cl : Set.EqOn (clampExtendBounded haT f₁) (clampExtendBounded haT f₂)
      (closedBox a T) :=
    (heq_open.closure (map_continuous _) (map_continuous _)).mono hcl_sub
  ext y
  have hy := heq_cl y.2
  rwa [clampExtendBounded_eq_on_closedBox haT f₁ y,
    clampExtendBounded_eq_on_closedBox haT f₂ y] at hy

/-- At $p = \infty$, `contToLp haT ⊤` is an isometry from $C([a, T], \mathbb{R})$ into
$\mathrm{L}^\infty(\text{openBox } a\ T)$. -/
theorem norm_contToLp_top_eq {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    (f : C(closedBox a T, ℝ)) :
    ‖contToLp haT ⊤ f‖ = ‖f‖ := by
  let μ := volume.restrict (openBox a T)
  have hae := coeFn_contToLp haT ⊤ f
  have hsm : AEStronglyMeasurable (fun x ↦ f (clampToClosedBox (fun j ↦ (haT j).le) x)) μ :=
    (f.continuous.comp (continuous_clampToClosedBox _)).aestronglyMeasurable
  rw [Lp.norm_def, eLpNorm_congr_ae hae, eLpNorm_exponent_top hsm]
  refine le_antisymm ?_ ?_
  · have hle : eLpNormEssSup (fun x ↦ f (clampToClosedBox (fun j ↦ (haT j).le) x)) μ ≤
        ENNReal.ofReal ‖f‖ :=
      eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg f))
  · refine ContinuousMap.norm_le f ENNReal.toReal_nonneg |>.mpr fun y ↦ ?_
    by_contra! hgt
    have hae_le : ∀ᵐ x ∂μ,
        ‖f (clampToClosedBox (fun j ↦ (haT j).le) x)‖ ≤
          (eLpNormEssSup (fun x ↦ f (clampToClosedBox (fun j ↦ (haT j).le) x)) μ).toReal := by
      have hlt_top : eLpNormEssSup (fun x ↦ f (clampToClosedBox (fun j ↦ (haT j).le) x)) μ < ⊤ :=
        eLpNormEssSup_lt_top_of_ae_bound (Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)
      filter_upwards [ae_le_eLpNormEssSup (μ := μ)
        (f := fun x ↦ f (clampToClosedBox (fun j ↦ (haT j).le) x))] with x hx
      rw [Real.norm_eq_abs, ← ENNReal.ofReal_le_iff_le_toReal hlt_top.ne,
        ← Real.eNorm_eq_ofReal_abs]
      exact hx
    let V := {x : Fin n → ℝ |
      (eLpNormEssSup (fun x ↦ f (clampToClosedBox (fun j ↦ (haT j).le) x)) μ).toReal <
        ‖f (clampToClosedBox (fun j ↦ (haT j).le) x)‖}
    have hV_open : IsOpen V :=
      isOpen_lt continuous_const (f.continuous.comp (continuous_clampToClosedBox _)).norm
    have hy_V : y.1 ∈ V := by
      dsimp [V]
      rwa [congrArg f (Subtype.ext (clampToClosedBox_eq_self (fun j ↦ (haT j).le) y.2))]
    have hcl_sub : closedBox a T ⊆ closure (openBox a T) := by
      rw [openBox_def, closure_pi_set, closedBox_def]
      intro x hx j hj; dsimp only; rw [closure_Ioo (haT j).ne]; exact hx j hj
    obtain ⟨z, hz_V, hz_open⟩ := mem_closure_iff.mp (hcl_sub y.2) V hV_open hy_V
    have hW_pos : 0 < volume (openBox a T ∩ V) :=
      ((isOpen_openBox a T).inter hV_open).measure_pos volume ⟨z, hz_open, hz_V⟩
    have hW_zero : volume (openBox a T ∩ V) = 0 := by
      have h0 : μ V = 0 := by
        have hsub : V ⊆ {x | ¬ ‖f (clampToClosedBox (fun j ↦ (haT j).le) x)‖ ≤
            (eLpNormEssSup (fun x ↦ f (clampToClosedBox (fun j ↦ (haT j).le) x)) μ).toReal} :=
          fun _ hx ↦ not_le_of_gt hx
        exact measure_mono_null hsub (ae_iff.mp hae_le)
      rwa [Measure.restrict_apply' (measurableSet_openBox a T), inter_comm] at h0
    exact hW_pos.ne' hW_zero

/-- The span of normalized monomials `contToLp hT p (multidimMonomialCont T m)` is dense in
$\mathrm{L}^p(\text{openBox } 0\ T)$ for $1 \le p < \infty$. -/
theorem multidimMonomialLp_span_topologicalClosure {n : ℕ} {T : Fin n → ℝ} (hT : ∀ j, 0 < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (Submodule.span ℝ
      (Set.range fun m : Fin n → ℕ ↦ contToLp hT p (multidimMonomialCont T m))).topologicalClosure =
      ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hdense : Dense (Set.range (contToLp hT p)) := denseRange_contToLp hT hp
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  rcases eq_or_lt_of_le (norm_nonneg (contToLp hT p)) with hnorm0 | hnorm_pos
  · have hg0 : g = 0 := by
      have hrange0 : Set.range (contToLp hT p) ⊆
          {(0 : Lp ℝ p (volume.restrict (openBox 0 T)))} := by
        rintro _ ⟨f, rfl⟩
        rw [Set.mem_singleton_iff, ← norm_le_zero_iff]
        exact (ContinuousLinearMap.le_opNorm _ f).trans (by rw [← hnorm0, zero_mul])
      exact Set.mem_singleton_iff.mp (closure_minimal hrange0 isClosed_singleton (hdense g))
    exact ⟨0, Submodule.zero_mem _, by simpa [hg0] using hε⟩
  · obtain ⟨_, ⟨f, rfl⟩, hf_dist⟩ := Metric.mem_closure_iff.mp (hdense g) (ε / 2) (half_pos hε)
    have hf_mem : (f : C(closedBox 0 T, ℝ)) ∈
        ((Submodule.span ℝ (Set.range (multidimMonomialCont T))).topologicalClosure :
          Set C(closedBox 0 T, ℝ)) := by
      rw [multidimMonomialCont_span_topologicalClosure T]; trivial
    rw [Submodule.topologicalClosure_coe] at hf_mem
    obtain ⟨q, hq_mem, hfq_dist⟩ := Metric.mem_closure_iff.mp hf_mem
      (ε / (2 * ‖contToLp hT p‖)) (div_pos hε (mul_pos two_pos hnorm_pos))
    have hmap_mem : contToLp hT p q ∈
        Submodule.span ℝ (Set.range fun m ↦ contToLp hT p (multidimMonomialCont T m)) := by
      have hsub := Submodule.apply_mem_span_image_of_mem_span (contToLp hT p).toLinearMap hq_mem
      rwa [← Set.range_comp] at hsub
    refine ⟨contToLp hT p q, hmap_mem, ?_⟩
    calc dist g (contToLp hT p q)
        ≤ dist g (contToLp hT p f) + dist (contToLp hT p f) (contToLp hT p q) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          refine add_lt_add_of_lt_of_le hf_dist ?_
          rw [dist_eq_norm, ← map_sub]
          calc ‖contToLp hT p (f - q)‖
              ≤ ‖contToLp hT p‖ * ‖f - q‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖contToLp hT p‖ * (ε / (2 * ‖contToLp hT p‖)) := by
                rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_left hfq_dist.le hnorm_pos.le
            _ = ε / 2 := by field_simp [hnorm_pos.ne']
      _ = ε := add_halves ε

/-- Key 1D Hölder/Jensen power estimate for Riemann–Liouville integrals: for $1 \le r$, $\beta > 0$,
and $g$ continuous on $[a, b]$,
$\int_a^b |(I_{a^+}^\beta g)(t)|^r \, dt \le ((b - a)^\beta / \Gamma(\beta + 1))^r
\int_a^b |g(u)|^r \, du$. -/
private lemma integral_rpow_coordRL_le_oneDim {a b β r : ℝ} (hab : a < b) (hβ : 0 < β)
    (hr : 1 ≤ r) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ t in Ioo a b, |∫ u in Ioo a t, ((t - u) ^ (β - 1) / Real.Gamma β) * g u| ^ r ≤
      ((b - a) ^ β / Real.Gamma (β + 1)) ^ r * ∫ u in Ioo a b, |g u| ^ r := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hG1 : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  let K : ℝ → ℝ := fun w ↦ w ^ (β - 1) / Real.Gamma β
  have hK_pos : ∀ {w : ℝ}, 0 < w → 0 < K w :=
    fun hw ↦ div_pos (Real.rpow_pos_of_pos hw _) hG
  have hK_int_len : ∀ {x : ℝ}, a < x →
      ∫ u in Ioo a x, K (x - u) = (x - a) ^ β / Real.Gamma (β + 1) := by
    intro x hax
    have h1 := riemannLiouvilleIntegral_const (c := (1 : ℝ)) hβ hax.le
    simpa [riemannLiouvilleIntegral_def, K, smul_eq_mul] using h1
  have hpointwise : ∀ t ∈ Ioo a b,
      |∫ u in Ioo a t, K (t - u) * g u| ^ r ≤
        ((b - a) ^ β / Real.Gamma (β + 1)) ^ (r - 1) *
          ∫ u in Ioo a t, K (t - u) * |g u| ^ r := by
    intro t ht
    have hKg_int : IntegrableOn (fun u ↦ K (t - u) * |g u| ^ r) (Ioo a t) volume := by
      have hcont_pow : Continuous (fun u ↦ |g u| ^ r) :=
        (continuous_abs.comp hg).rpow_const fun _ ↦ Or.inr hr_pos.le
      simpa [K, smul_eq_mul] using
        ContinuousOn.riemannLiouvilleIntegrable hβ hcont_pow.continuousOn (x := t)
    have hK_int_t : IntegrableOn (fun u ↦ K (t - u)) (Ioo a t) volume := by
      simpa [K, smul_eq_mul] using
        ContinuousOn.riemannLiouvilleIntegrable hβ (continuousOn_const (c := (1 : ℝ))) (x := t)
    have hKgu_int : IntegrableOn (fun u ↦ K (t - u) * |g u|) (Ioo a t) volume := by
      simpa [K, smul_eq_mul] using
        ContinuousOn.riemannLiouvilleIntegrable hβ (continuous_abs.comp hg).continuousOn (x := t)
    have habs_int : |∫ u in Ioo a t, K (t - u) * g u| ≤ ∫ u in Ioo a t, K (t - u) * |g u| := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hKgu_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [norm_mul, Real.norm_of_nonneg (hK_pos (sub_pos.mpr hu.2)).le, Real.norm_eq_abs]
    rcases eq_or_lt_of_le hr with rfl | hr_gt
    · simp only [Real.rpow_one, sub_self, Real.rpow_zero, one_mul]
      exact habs_int
    · let q : ℝ := r / (r - 1)
      have hpq : r.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨hr_gt, ?_⟩
        dsimp [q]
        have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_gt.ne'
        field_simp [hr_pos.ne', hr1]
        ring
      let μt : Measure ℝ := volume.restrict (Ioo a t)
      let f₁ : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (K (t - u) ^ (1 / r) * |g u|)
      let f₂ : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (K (t - u) ^ (1 / q))
      have hf₁_meas : AEMeasurable f₁ μt :=
        ((((measurable_const.sub measurable_id).pow_const (β - 1)).div_const _).pow_const
          (1 / r) |>.mul (continuous_abs.comp hg).measurable).ennreal_ofReal.aemeasurable
      have hf₂_meas : AEMeasurable f₂ μt :=
        ((((measurable_const.sub measurable_id).pow_const (β - 1)).div_const _).pow_const
          (1 / q)).ennreal_ofReal.aemeasurable
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μt hpq hf₁_meas hf₂_meas
      have hprod_eq : ∫⁻ u, (f₁ * f₂) u ∂μt =
          ENNReal.ofReal (∫ u in Ioo a t, K (t - u) * |g u|) := by
        dsimp only [μt]
        rw [ofReal_integral_eq_lintegral_ofReal hKgu_int]
        · refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
          have hKu : 0 < K (t - u) := hK_pos (sub_pos.mpr hu.2)
          dsimp [f₁, f₂]
          rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hKu.le _) (abs_nonneg _))]
          congr 1
          calc K (t - u) ^ (1 / r) * |g u| * K (t - u) ^ (1 / q)
              = (K (t - u) ^ (1 / r) * K (t - u) ^ (1 / q)) * |g u| := by ring
            _ = K (t - u) * |g u| := by
                rw [← Real.rpow_add hKu, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          exact mul_nonneg (hK_pos (sub_pos.mpr hu.2)).le (abs_nonneg _)
      have hf₁_pow : ∫⁻ u, f₁ u ^ r ∂μt =
          ENNReal.ofReal (∫ u in Ioo a t, K (t - u) * |g u| ^ r) := by
        dsimp only [μt]
        rw [ofReal_integral_eq_lintegral_ofReal hKg_int]
        · refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
          have hKu : 0 < K (t - u) := hK_pos (sub_pos.mpr hu.2)
          dsimp [f₁]
          rw [ENNReal.ofReal_rpow_of_nonneg
            (mul_nonneg (Real.rpow_nonneg hKu.le _) (abs_nonneg _)) hr_pos.le,
            Real.mul_rpow (Real.rpow_nonneg hKu.le _) (abs_nonneg _),
            ← Real.rpow_mul hKu.le, one_div_mul_cancel hr_pos.ne', Real.rpow_one]
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          exact mul_nonneg (hK_pos (sub_pos.mpr hu.2)).le (Real.rpow_nonneg (abs_nonneg _) _)
      have hf₂_pow : ∫⁻ u, f₂ u ^ q ∂μt =
          ENNReal.ofReal ((t - a) ^ β / Real.Gamma (β + 1)) := by
        dsimp only [μt]
        rw [← hK_int_len ht.1, ofReal_integral_eq_lintegral_ofReal hK_int_t]
        · refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
          have hKu : 0 < K (t - u) := hK_pos (sub_pos.mpr hu.2)
          dsimp [f₂]
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hKu.le _) hpq.symm.pos.le,
            ← Real.rpow_mul hKu.le, one_div_mul_cancel hpq.symm.pos.ne', Real.rpow_one]
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          exact (hK_pos (sub_pos.mpr hu.2)).le
      rw [hprod_eq, hf₁_pow, hf₂_pow] at hholder
      have hpow_r := ENNReal.rpow_le_rpow hholder hr_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one] at hpow_r
      have h1qr : 1 / q * r = r - 1 := by
        dsimp [q]; field_simp [(sub_pos.mpr hr_gt).ne']
      rw [h1qr, ENNReal.ofReal_rpow_of_nonneg
        (setIntegral_nonneg measurableSet_Ioo fun u hu ↦
          mul_nonneg (hK_pos (sub_pos.mpr hu.2)).le (abs_nonneg _)) hr_pos.le,
        ENNReal.ofReal_rpow_of_nonneg
          (div_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.1).le _) hG1.le)
          (sub_pos.mpr hr_gt).le,
        mul_comm (ENNReal.ofReal (∫ u in Ioo a t, K (t - u) * |g u| ^ r)),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg
          (div_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.1).le _) hG1.le) _),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg
          (Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.1).le _) hG1.le) _)
          (setIntegral_nonneg measurableSet_Ioo fun u hu ↦
            mul_nonneg (hK_pos (sub_pos.mpr hu.2)).le (Real.rpow_nonneg (abs_nonneg _) _)))]
        at hpow_r
      have hmono_tb : ((t - a) ^ β / Real.Gamma (β + 1)) ^ (r - 1) ≤
          ((b - a) ^ β / Real.Gamma (β + 1)) ^ (r - 1) :=
        Real.rpow_le_rpow
          (div_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.1).le _) hG1.le)
          (div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (sub_pos.mpr ht.1).le (sub_le_sub_right ht.2.le a) hβ.le) hG1.le)
          (sub_pos.mpr hr_gt).le
      calc |∫ u in Ioo a t, K (t - u) * g u| ^ r
          ≤ (∫ u in Ioo a t, K (t - u) * |g u|) ^ r :=
            Real.rpow_le_rpow (abs_nonneg _) habs_int hr_pos.le
        _ ≤ ((t - a) ^ β / Real.Gamma (β + 1)) ^ (r - 1) *
              ∫ u in Ioo a t, K (t - u) * |g u| ^ r := hpow_r
        _ ≤ ((b - a) ^ β / Real.Gamma (β + 1)) ^ (r - 1) *
              ∫ u in Ioo a t, K (t - u) * |g u| ^ r :=
            mul_le_mul_of_nonneg_right hmono_tb
              (setIntegral_nonneg measurableSet_Ioo fun u hu ↦
                mul_nonneg (hK_pos (sub_pos.mpr hu.2)).le (Real.rpow_nonneg (abs_nonneg _) _))
  let Φ : ℝ × ℝ → ℝ := fun p ↦
    if p.2 < p.1 then K (p.1 - p.2) * |g p.2| ^ r else 0
  have hcont_pow : Continuous (fun u ↦ |g u| ^ r) :=
    (continuous_abs.comp hg).rpow_const fun _ ↦ Or.inr hr_pos.le
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc a b) hcont_pow.continuousOn
  let μ_ab : Measure ℝ := volume.restrict (Ioo a b)
  have hΦ_meas : Measurable Φ :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((((measurable_fst.sub measurable_snd).pow_const (β - 1)).div_const _).mul
        (hcont_pow.measurable.comp measurable_snd)) measurable_const
  have hΦ_slice_u : ∀ u ∈ Ioo a b,
      ∫ t in Ioo a b, Φ (t, u) = ∫ t in Ioo u b, K (t - u) * |g u| ^ r := by
    intro u hu
    have hind_eq : EqOn (fun t ↦ (Ioo u b).indicator (fun t ↦ K (t - u) * |g u| ^ r) t)
        (fun t ↦ Φ (t, u)) (Ioo a b) := by
      intro t ht
      dsimp only [Φ]
      by_cases htu : u < t
      · rw [ite_eq_left htu, indicator_of_mem (s := Ioo u b) ⟨htu, ht.2⟩]
      · rw [ite_eq_right htu, indicator_of_notMem (s := Ioo u b) fun hm ↦ htu hm.1]
    have hsub : Ioo u b ⊆ Ioo a b := fun t ht ↦ ⟨hu.1.trans ht.1, ht.2⟩
    rw [← setIntegral_congr_fun measurableSet_Ioo hind_eq,
      setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right hsub]
  have hΦ_slice_t : ∀ t ∈ Ioo a b,
      ∫ u in Ioo a b, Φ (t, u) = ∫ u in Ioo a t, K (t - u) * |g u| ^ r := by
    intro t ht
    have hind_eq : EqOn (fun u ↦ (Ioo a t).indicator (fun u ↦ K (t - u) * |g u| ^ r) u)
        (fun u ↦ Φ (t, u)) (Ioo a b) := by
      intro u hu
      dsimp only [Φ]
      by_cases hut : u < t
      · rw [ite_eq_left hut, indicator_of_mem (s := Ioo a t) ⟨hu.1, hut⟩]
      · rw [ite_eq_right hut, indicator_of_notMem (s := Ioo a t) fun hm ↦ hut hm.2]
    have hsub : Ioo a t ⊆ Ioo a b := fun u hu ↦ ⟨hu.1, hu.2.trans ht.2⟩
    rw [← setIntegral_congr_fun measurableSet_Ioo hind_eq,
      setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right hsub]
  have hK_shift_int : ∀ u ∈ Ioo a b,
      ∫ t in Ioo u b, K (t - u) ≤ (b - a) ^ β / Real.Gamma (β + 1) := by
    intro u hu
    have hub : 0 < b - u := sub_pos.mpr hu.2
    have h1 : ∫ t in Ioo u b, K (t - u) = (b - u) ^ β / Real.Gamma (β + 1) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2.le]
      have hsub := intervalIntegral.integral_comp_sub_right K u (a := u) (b := b)
      rw [sub_self] at hsub
      rw [hsub, intervalIntegral.integral_of_le hub.le, integral_Ioc_eq_integral_Ioo]
      dsimp only [K]
      rw [integral_div, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hub.le,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hβ.ne', sub_zero,
        Real.Gamma_add_one hβ.ne']
      field_simp [hβ.ne', hG.ne']
    rw [h1]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow hub.le (sub_le_sub_left hu.1.le b) hβ.le) hG1.le
  have hΦ_int : Integrable Φ (μ_ab.prod μ_ab) := by
    rw [integrable_prod_iff' hΦ_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hind_eq : EqOn (fun t ↦ (Ioo u b).indicator (fun t ↦ K (t - u) * |g u| ^ r) t)
          (fun t ↦ Φ (t, u)) (Ioo a b) := by
        intro t ht; dsimp only [Φ]
        by_cases htu : u < t
        · rw [ite_eq_left htu, indicator_of_mem (s := Ioo u b) ⟨htu, ht.2⟩]
        · rw [ite_eq_right htu, indicator_of_notMem (s := Ioo u b) fun hm ↦ htu hm.1]
      have hsub : Ioo u b ⊆ Ioo a b := fun t ht ↦ ⟨hu.1.trans ht.1, ht.2⟩
      have hKt_int : IntegrableOn (fun t ↦ K (t - u) * |g u| ^ r) (Ioo u b) volume := by
        have h0 : IntervalIntegrable (fun w : ℝ ↦ w ^ (β - 1)) volume 0 (b - u) :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have h1 : IntervalIntegrable (fun t : ℝ ↦ (t - u) ^ (β - 1)) volume u b := by
          simpa [sub_self] using h0.comp_sub_right u
        exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2.le).mp
          h1).div_const _).mul_const _
      refine ((integrable_indicator_iff measurableSet_Ioo).mpr ?_).congr
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hind_eq))
      dsimp only [IntegrableOn, μ_ab]
      rwa [Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left hsub]
    · have hdom_u : Integrable (fun _ : ℝ ↦ ((b - a) ^ β / Real.Gamma (β + 1)) * Mg) μ_ab :=
        integrable_const _
      refine hdom_u.mono' ?_ ?_
      · exact ((hΦ_meas.comp
          measurable_swap).norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hnonneg_t : ∀ t ∈ Ioo a b, 0 ≤ Φ (t, u) := fun t _ ↦ by
          dsimp [Φ]; split_ifs with htu
          · exact mul_nonneg (hK_pos (sub_pos.mpr htu)).le (Real.rpow_nonneg (abs_nonneg _) _)
          · exact le_rfl
        have hnorm_eq : ∫ t, ‖Φ (t, u)‖ ∂μ_ab = ∫ t in Ioo a b, Φ (t, u) :=
          setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ Real.norm_of_nonneg (hnonneg_t t ht)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq,
          hΦ_slice_u u hu, integral_mul_const]
        exact mul_le_mul (hK_shift_int u hu)
          (by simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using
            hMg u ⟨hu.1.le, hu.2.le⟩)
          (Real.rpow_nonneg (abs_nonneg _) _)
          (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hab).le _) hG1.le)
  have hlhs_int : IntegrableOn
      (fun t ↦ |∫ u in Ioo a t, K (t - u) * g u| ^ r) (Ioo a b) volume := by
    let fBox : C(closedBox (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b), ℝ) :=
      ⟨fun y ↦ g (y.1 0), hg.comp ((continuous_apply 0).comp continuous_subtype_val)⟩
    have hc := (coordRLCont (n := 1) (a := fun _ ↦ a) (T := fun _ ↦ b)
      (fun _ ↦ hab) 0 β hβ.le fBox).continuous
    let emb : Icc a b → closedBox (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) :=
      fun x ↦ ⟨fun _ ↦ x.1, mem_closedBox_iff.mpr fun _ ↦ x.2⟩
    have hemb_cont : Continuous emb :=
      Continuous.subtype_mk (continuous_pi fun _ ↦ continuous_subtype_val) _
    have hc_dom : Continuous ((Icc a b).domRestrict
        (fun x : ℝ ↦ ∫ u in Ioo a x, K (x - u) * g u)) := by
      refine (hc.comp hemb_cont).congr fun x ↦ ?_
      change coordRLCont (fun _ : Fin 1 ↦ hab) 0 β hβ.le fBox (emb x) = _
      rw [coordRLCont_apply_of_pos _ 0 hβ]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hu_mem : u ∈ Icc a b := ⟨hu.1.le, (hu.2.trans_le x.2.2).le⟩
      simp [K, emb, fBox, clampCoord_eq_self hu_mem]
    have hc_on : ContinuousOn (fun x : ℝ ↦ |∫ u in Ioo a x, K (x - u) * g u| ^ r) (Icc a b) := by
      have hc1 : ContinuousOn (fun x : ℝ ↦ ∫ u in Ioo a x, K (x - u) * g u) (Icc a b) := by
        rwa [continuousOn_iff_continuous_domRestrict]
      exact (continuous_abs.comp_continuousOn hc1).rpow_const fun _ _ ↦ Or.inr hr_pos.le
    exact (hc_on.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hrhs_t_int : IntegrableOn
      (fun t ↦ ((b - a) ^ β / Real.Gamma (β + 1)) ^ (r - 1) *
        ∫ u in Ioo a t, K (t - u) * |g u| ^ r) (Ioo a b) volume := by
    have hslice_int : Integrable (fun t ↦ ∫ u, Φ (t, u) ∂μ_ab) μ_ab := hΦ_int.integral_prod_left
    exact (hslice_int.const_mul _).congr
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦ by
        dsimp only [μ_ab]; rw [hΦ_slice_t t ht]))
  calc ∫ t in Ioo a b, |∫ u in Ioo a t, K (t - u) * g u| ^ r
      ≤ ∫ t in Ioo a b, ((b - a) ^ β / Real.Gamma (β + 1)) ^ (r - 1) *
          ∫ u in Ioo a t, K (t - u) * |g u| ^ r :=
        setIntegral_mono_on hlhs_int hrhs_t_int measurableSet_Ioo hpointwise
    _ = ((b - a) ^ β / Real.Gamma (β + 1)) ^ (r - 1) *
          ∫ t, ∫ u, Φ (t, u) ∂μ_ab ∂μ_ab := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        dsimp only [μ_ab]; rw [hΦ_slice_t t ht]
    _ = ((b - a) ^ β / Real.Gamma (β + 1)) ^ (r - 1) *
          ∫ u, ∫ t, Φ (t, u) ∂μ_ab ∂μ_ab := by
        rw [integral_integral_swap hΦ_int]
    _ = ((b - a) ^ β / Real.Gamma (β + 1)) ^ (r - 1) *
          ∫ u in Ioo a b, (∫ t in Ioo u b, K (t - u)) * |g u| ^ r := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        dsimp only [μ_ab]; rw [hΦ_slice_u u hu, integral_mul_const]
    _ ≤ ((b - a) ^ β / Real.Gamma (β + 1)) ^ (r - 1) *
          ∫ u in Ioo a b, ((b - a) ^ β / Real.Gamma (β + 1)) * |g u| ^ r := by
        refine mul_le_mul_of_nonneg_left ?_
          (Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hab).le _) hG1.le) _)
        have hint_lhs : IntegrableOn
            (fun u ↦ (∫ t in Ioo u b, K (t - u)) * |g u| ^ r) (Ioo a b) volume := by
          refine hΦ_int.integral_prod_right.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          dsimp only [μ_ab]; rw [hΦ_slice_u u hu, integral_mul_const]
        have hint_rhs : IntegrableOn
            (fun u ↦ ((b - a) ^ β / Real.Gamma (β + 1)) * |g u| ^ r) (Ioo a b) volume :=
          ((hcont_pow.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self).const_mul _
        exact setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun u hu ↦
          mul_le_mul_of_nonneg_right (hK_shift_int u hu) (Real.rpow_nonneg (abs_nonneg _) _)
    _ = ((b - a) ^ β / Real.Gamma (β + 1)) ^ r * ∫ u in Ioo a b, |g u| ^ r := by
        rw [integral_const_mul, ← mul_assoc,
          ← Real.rpow_add_one (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hab) _) hG1).ne',
          sub_add_cancel]

/-- $\mathrm{L}^p$ norm bound for coordinatewise Riemann–Liouville operators on continuous
functions ($1 \le p < \infty$, $\beta \ge 0$):
$\|\text{contToLp}(I_i^\beta f)\|_{\mathrm{L}^p((a, T))} \le
\frac{(T_i - a_i)^\beta}{\Gamma(\beta + 1)} \|\text{contToLp}(f)\|_{\mathrm{L}^p((a, T))}$. -/
theorem norm_contToLp_coordRLCont_le {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (i : Fin n) {β : ℝ} (hβ : 0 ≤ β)
    (f : C(closedBox a T, ℝ)) :
    ‖contToLp haT p (coordRLCont haT i β hβ f)‖ ≤
      ((T i - a i) ^ β / Real.Gamma (β + 1)) * ‖contToLp haT p f‖ := by
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · simp [Real.Gamma_one]
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  let r : ℝ := p.toReal
  have hr : 1 ≤ r := by simpa [r] using ENNReal.toReal_mono hp hp1
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  let Cβ : ℝ := (T i - a i) ^ β / Real.Gamma (β + 1)
  have hCβ_pos : 0 < Cβ :=
    div_pos (Real.rpow_pos_of_pos (sub_pos.mpr (haT i)) _) (Real.Gamma_pos_of_pos (by linarith))
  let μ : Measure (Fin n → ℝ) := volume.restrict (openBox a T)
  have hnorm_pow : ∀ g : C(closedBox a T, ℝ),
      ‖contToLp haT p g‖ ^ r =
        ∫ x in openBox a T, |g (clampToClosedBox (fun j ↦ (haT j).le) x)| ^ r := by
    intro g
    rw [Lp.norm_def]
    have hae := coeFn_contToLp haT p g
    have hsm : AEStronglyMeasurable
        (fun x ↦ g (clampToClosedBox (fun j ↦ (haT j).le) x)) μ :=
      (g.continuous.comp (continuous_clampToClosedBox _)).aestronglyMeasurable
    rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hsm]
    have hint_g : IntegrableOn
        (fun x ↦ |g (clampToClosedBox (fun j ↦ (haT j).le) x)| ^ r) (openBox a T) volume := by
      have hc : Continuous (fun x ↦ |g (clampToClosedBox (fun j ↦ (haT j).le) x)| ^ r) :=
        (continuous_abs.comp (g.continuous.comp (continuous_clampToClosedBox _))).rpow_const
          fun _ ↦ Or.inr hr_pos.le
      exact hc.continuousOn.integrableOn_compact (isCompact_closedBox a T) |>.mono_set fun x hx ↦
        mem_closedBox_iff.mpr fun j ↦
          ⟨(mem_openBox_iff.mp hx j).1.le, (mem_openBox_iff.mp hx j).2.le⟩
    have hlin_eq : (∫⁻ x, ‖g (clampToClosedBox (fun j ↦ (haT j).le) x)‖ₑ ^ r ∂μ) =
        ENNReal.ofReal (∫ x in openBox a T, |g (clampToClosedBox (fun j ↦ (haT j).le) x)| ^ r) := by
      dsimp only [μ]
      rw [ofReal_integral_eq_lintegral_ofReal hint_g
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le]
    rw [show p.toReal = r from rfl, hlin_eq,
      ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_openBox a T)
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (setIntegral_nonneg (measurableSet_openBox a T)
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hr_pos.ne', Real.rpow_one]
  suffices hpow_le : ‖contToLp haT p (coordRLCont haT i β hβpos.le f)‖ ^ r ≤
      (Cβ * ‖contToLp haT p f‖) ^ r by
    have h1 := Real.rpow_le_rpow
      (Real.rpow_nonneg (norm_nonneg _) _) hpow_le (inv_nonneg.mpr hr_pos.le)
    rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (mul_nonneg hCβ_pos.le (norm_nonneg _)),
      mul_inv_cancel₀ hr_pos.ne', Real.rpow_one, Real.rpow_one] at h1
  rw [Real.mul_rpow hCβ_pos.le (norm_nonneg _), hnorm_pow, hnorm_pow]
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    let ν : Fin (k + 1) → Measure ℝ := fun j ↦ volume.restrict (Ioo (a j) (T j))
    let μ_rest : Measure (Fin k → ℝ) := Measure.pi fun j ↦ ν (i.succAbove j)
    let eSplit : ℝ × (Fin k → ℝ) ≃ᵐ (Fin (k + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i).symm
    have hμ_eq : μ = Measure.pi ν := by
      dsimp only [μ, ν]; rw [openBox_def, volume_pi, Measure.restrict_pi_pi]
    have hmp : MeasurePreserving eSplit ((ν i).prod μ_rest) μ := by
      rw [hμ_eq]
      exact (measurePreserving_piFinSuccAbove ν i).symm
    have he_i : ∀ (t : ℝ) (y : Fin k → ℝ), eSplit (t, y) i = t := fun t y ↦ by
      simp [eSplit, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have he_succ : ∀ (t : ℝ) (y : Fin k → ℝ) (j : Fin k),
        eSplit (t, y) (i.succAbove j) = y j := fun t y j ↦ by
      simp [eSplit, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hint_F : ∀ g : C(closedBox a T, ℝ), Integrable
        (fun p : ℝ × (Fin k → ℝ) ↦
          |g (clampToClosedBox (fun j ↦ (haT j).le) (eSplit p))| ^ r) ((ν i).prod μ_rest) := by
      intro g
      have hc : Continuous (fun x ↦ |g (clampToClosedBox (fun j ↦ (haT j).le) x)| ^ r) :=
        (continuous_abs.comp (g.continuous.comp (continuous_clampToClosedBox _))).rpow_const
          fun _ ↦ Or.inr hr_pos.le
      have hμ_int : Integrable (fun x ↦ |g (clampToClosedBox (fun j ↦ (haT j).le) x)| ^ r) μ :=
        hc.continuousOn.integrableOn_compact (isCompact_closedBox a T) |>.mono_set fun x hx ↦
          mem_closedBox_iff.mpr fun j ↦
            ⟨(mem_openBox_iff.mp hx j).1.le, (mem_openBox_iff.mp hx j).2.le⟩
      exact (hmp.integrable_comp_emb eSplit.measurableEmbedding).mpr hμ_int
    have hpull_eq : ∀ g : C(closedBox a T, ℝ),
        (∫ x in openBox a T, |g (clampToClosedBox (fun j ↦ (haT j).le) x)| ^ r) =
          ∫ y : (Fin k → ℝ),
            (∫ t in Ioo (a i) (T i),
              |g (clampToClosedBox (fun j ↦ (haT j).le) (eSplit (t, y)))| ^ r) ∂μ_rest := by
      intro g
      change (∫ x, |g (clampToClosedBox (fun j ↦ (haT j).le) x)| ^ r ∂μ) = _
      rw [← hmp.integral_comp eSplit.measurableEmbedding, integral_prod_symm _ (hint_F g)]
    rw [hpull_eq, hpull_eq, ← integral_const_mul]
    have hslice_lhs_int : Integrable
        (fun y : Fin k → ℝ ↦ ∫ t in Ioo (a i) (T i),
          |coordRLCont haT i β hβpos.le f
            (clampToClosedBox (fun j ↦ (haT j).le) (eSplit (t, y)))| ^ r) μ_rest :=
      (hint_F (coordRLCont haT i β hβpos.le f)).integral_prod_right
    have hslice_rhs_int : Integrable
        (fun y : Fin k → ℝ ↦ Cβ ^ r * ∫ t in Ioo (a i) (T i),
          |f (clampToClosedBox (fun j ↦ (haT j).le) (eSplit (t, y)))| ^ r) μ_rest :=
      (hint_F f).integral_prod_right.const_mul _
    have hμ_rest_ae : ∀ᵐ y ∂μ_rest,
        ∀ j : Fin k, y j ∈ Ioo (a (i.succAbove j)) (T (i.succAbove j)) := by
      have hset : μ_rest
          (Set.pi Set.univ fun j : Fin k ↦ Ioo (a (i.succAbove j)) (T (i.succAbove j)))ᶜ = 0 := by
        have h1 : μ_rest = volume.restrict
            (Set.pi Set.univ fun j : Fin k ↦ Ioo (a (i.succAbove j)) (T (i.succAbove j))) := by
          dsimp [μ_rest, ν]; rw [volume_pi, Measure.restrict_pi_pi]
        rw [h1, Measure.restrict_apply (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).compl,
          compl_inter_self, measure_empty]
      filter_upwards [ae_iff.mpr hset] with y hy j
      exact hy j trivial
    refine integral_mono_ae hslice_lhs_int hslice_rhs_int ?_
    filter_upwards [hμ_rest_ae] with y hy
    have heSplit_cont : Continuous eSplit :=
      continuous_pi fun m ↦ by
        by_cases hmi : m = i
        · subst hmi
          simp_rw [show ∀ p : ℝ × (Fin k → ℝ), eSplit p m = p.1 from fun p ↦ he_i p.1 p.2]
          exact continuous_fst
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hmi
          simp_rw [show ∀ p : ℝ × (Fin k → ℝ), eSplit p (i.succAbove j) = p.2 j from
            fun p ↦ he_succ p.1 p.2 j]
          exact (continuous_apply j).comp continuous_snd
    let gy : ℝ → ℝ := fun u ↦ f (clampToClosedBox (fun j ↦ (haT j).le) (eSplit (u, y)))
    have hgy_cont : Continuous gy :=
      f.continuous.comp ((continuous_clampToClosedBox _).comp
        (heSplit_cont.comp (continuous_id.prodMk continuous_const)))
    have hlhs_congr : ∫ t in Ioo (a i) (T i),
          |coordRLCont haT i β hβpos.le f
            (clampToClosedBox (fun j ↦ (haT j).le) (eSplit (t, y)))| ^ r =
        ∫ t in Ioo (a i) (T i),
          |∫ u in Ioo (a i) t, ((t - u) ^ (β - 1) / Real.Gamma β) * gy u| ^ r := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hty_cl : eSplit (t, y) ∈ closedBox a T := by
        rw [mem_closedBox_iff]; intro m
        by_cases hmi : m = i
        · subst hmi; rw [he_i]; exact ⟨ht.1.le, ht.2.le⟩
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hmi
          rw [he_succ]; exact ⟨(hy j).1.le, (hy j).2.le⟩
      have hclamp_ty : (clampToClosedBox (fun j ↦ (haT j).le) (eSplit (t, y))).1 i = t := by
        rw [clampToClosedBox_eq_self (fun j ↦ (haT j).le) hty_cl, he_i]
      rw [coordRLCont_apply_of_pos haT i hβpos]
      congr 2
      rw [hclamp_ty]
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      dsimp only [gy]
      congr 1; apply congrArg f; ext m
      change Function.update (clampToClosedBox (fun j ↦ (haT j).le) (eSplit (t, y))).1
        i (clampCoord (a := a i) (b := T i) u) m =
        (clampToClosedBox (fun j ↦ (haT j).le) (eSplit (u, y))).1 m
      rw [clampToClosedBox_eq_self (fun j ↦ (haT j).le) hty_cl]
      simp only [clampToClosedBox_apply]
      by_cases hmi : m = i
      · subst hmi; simp [he_i]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hmi
        simp [Fin.succAbove_ne, he_succ, clampCoord_eq_self ⟨(hy j).1.le, (hy j).2.le⟩]
    rw [hlhs_congr]
    exact integral_rpow_coordRL_le_oneDim (haT i) hβpos hr hgy_cont

/-- $\mathrm{L}^p$ norm bound for the full multidimensional Riemann–Liouville operator
`multidimRLCont` on continuous functions ($1 \le p < \infty$, $\alpha \in [0, \infty)^n$). -/
theorem norm_contToLp_multidimRLCont_le {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j)
    (f : C(closedBox a T, ℝ)) :
    ‖contToLp haT p (multidimRLCont haT α hα f)‖ ≤
      (∏ i : Fin n, (T i - a i) ^ (α i) / Real.Gamma (α i + 1)) * ‖contToLp haT p f‖ := by
  have h_list : ∀ (l : List (Fin n)) (g : C(closedBox a T, ℝ)),
      ‖contToLp haT p (coordRLContList haT α hα l g)‖ ≤
        (l.map fun i ↦ (T i - a i) ^ (α i) / Real.Gamma (α i + 1)).prod * ‖contToLp haT p g‖ := by
    intro l
    induction l with
    | nil => intro g; simp
    | cons i l ih =>
      intro g
      simp only [coordRLContList_cons, ContinuousLinearMap.comp_apply, List.map_cons,
        List.prod_cons, mul_assoc]
      have hCi_nn : 0 ≤ (T i - a i) ^ (α i) / Real.Gamma (α i + 1) :=
        div_nonneg (Real.rpow_nonneg (sub_pos.mpr (haT i)).le _)
          (Real.Gamma_pos_of_pos (by linarith [hα i])).le
      exact (norm_contToLp_coordRLCont_le haT hp i (hα i) _).trans
        (mul_le_mul_of_nonneg_left (ih g) hCi_nn)
  rw [multidimRLCont_def]
  refine (h_list (List.finRange n) f).trans_eq ?_
  rw [← List.ofFn_eq_map, Fin.prod_ofFn]

/-! ### 3. Extension to $\mathrm{L}^p((a, T))$, Semigroup Laws, and Spectral Non-Eigenvalue Lemma -/

/-- Multidimensional Riemann–Liouville fractional integral operator on
$\mathrm{L}^p(\text{openBox } a\ T)$ ($1 \le p < \infty$, $\alpha \in [0, \infty)^n$),
defined as the unique continuous linear extension of `multidimRLCont haT α hα` from the dense
subspace $C([a, T], \mathbb{R})$. -/
noncomputable def multidimRLLp {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (_hp : p ≠ ∞) (α : Fin n → ℝ) (hα : ∀ j, 0 ≤ α j) :
    Lp ℝ p (volume.restrict (openBox a T)) →L[ℝ] Lp ℝ p (volume.restrict (openBox a T)) :=
  ((contToLp haT p).comp (multidimRLCont haT α hα)).toLinearMap.extendOfNorm
    (contToLp haT p).toLinearMap

/-- Unfolding equality for `multidimRLLp`. -/
lemma multidimRLLp_def {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (α : Fin n → ℝ) (hα : ∀ j, 0 ≤ α j) :
    multidimRLLp haT hp α hα =
      ((contToLp haT p).comp (multidimRLCont haT α hα)).toLinearMap.extendOfNorm
        (contToLp haT p).toLinearMap := rfl

/-- Compatibility of `multidimRLLp` with `multidimRLCont` on $C([a, T], \mathbb{R})$. -/
@[simp, grind =]
theorem multidimRLLp_contToLp {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j)
    (f : C(closedBox a T, ℝ)) :
    multidimRLLp haT hp α hα (contToLp haT p f) =
      contToLp haT p (multidimRLCont haT α hα f) :=
  LinearMap.extendOfNorm_eq (denseRange_contToLp haT hp)
    ⟨∏ i : Fin n, (T i - a i) ^ (α i) / Real.Gamma (α i + 1),
      norm_contToLp_multidimRLCont_le haT hp hα⟩ f

/-- Operator-norm bound for `multidimRLLp` on $\mathrm{L}^p(\text{openBox } a\ T)$:
$\|I^\alpha\|_{\mathcal{L}(\mathrm{L}^p)} \le \prod_{i=1}^n \frac{(T_i - a_i)^{\alpha_i}}
{\Gamma(\alpha_i + 1)}$. -/
theorem opNorm_multidimRLLp_le {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) :
    ‖multidimRLLp haT hp α hα‖ ≤
      ∏ i : Fin n, (T i - a i) ^ (α i) / Real.Gamma (α i + 1) :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_contToLp haT hp)
    (Finset.prod_nonneg fun i _ ↦ div_nonneg (Real.rpow_nonneg (sub_pos.mpr (haT i)).le _)
      (Real.Gamma_pos_of_pos (by linarith [hα i])).le)
    (norm_contToLp_multidimRLCont_le haT hp hα)

/-- Uniqueness of continuous linear extension from `contToLp`: if two bounded operators on
$\mathrm{L}^p(\text{openBox } a\ T)$ agree on `contToLp haT p f` for every $f \in C([a, T])$,
they are equal. -/
theorem clm_eq_of_eq_on_contToLp {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {A B : Lp ℝ p (volume.restrict (openBox a T)) →L[ℝ] Lp ℝ p (volume.restrict (openBox a T))}
    (hAB : ∀ f : C(closedBox a T, ℝ), A (contToLp haT p f) = B (contToLp haT p f)) :
    A = B := by
  apply ContinuousLinearMap.ext
  intro x
  exact congrFun ((denseRange_contToLp haT hp).equalizer A.continuous B.continuous (funext hAB)) x

/-- At $\alpha = 0$, `multidimRLLp` is the identity operator on
$\mathrm{L}^p(\text{openBox } a\ T)$. -/
@[simp, grind =]
theorem multidimRLLp_zero {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    multidimRLLp haT hp 0 (fun _ ↦ le_rfl) =
      ContinuousLinearMap.id ℝ (Lp ℝ p (volume.restrict (openBox a T))) :=
  clm_eq_of_eq_on_contToLp haT hp fun f ↦ by simp

/-- Semigroup law for `multidimRLLp` on $\mathrm{L}^p(\text{openBox } a\ T)$ ($1 \le p < \infty$):
$I^\alpha \circ I^\beta = I^{\alpha + \beta}$ for $\alpha, \beta \in [0, \infty)^n$. -/
theorem multidimRLLp_comp {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {α β : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j) :
    (multidimRLLp haT hp α hα).comp (multidimRLLp haT hp β hβ) =
      multidimRLLp haT hp (α + β) (fun j ↦ add_nonneg (hα j) (hβ j)) :=
  clm_eq_of_eq_on_contToLp haT hp fun f ↦ by
    simp only [ContinuousLinearMap.comp_apply, multidimRLLp_contToLp]
    congr 1
    rw [← ContinuousLinearMap.comp_apply, multidimRLCont_comp haT hα hβ]

/-- Order-congruence lemma for `multidimRLLp`. -/
lemma multidimRLLp_congr_order {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {α β : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j) (h : α = β) :
    multidimRLLp haT hp α hα = multidimRLLp haT hp β hβ := by
  subst h; rfl

/-- Natural-number power of `multidimRLLp`: $(I^\alpha)^k = I^{k \cdot \alpha}$ on
$\mathrm{L}^p(\text{openBox } a\ T)$. -/
theorem multidimRLLp_pow {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (k : ℕ) :
    (multidimRLLp haT hp α hα) ^ k =
      multidimRLLp haT hp ((k : ℝ) • α) (fun j ↦ mul_nonneg (Nat.cast_nonneg k) (hα j)) := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine (multidimRLLp_zero haT hp).symm.trans ?_
    exact multidimRLLp_congr_order haT hp _ _ (by ext j; simp)
  | succ k ih =>
    rw [pow_succ, ih]
    change (multidimRLLp haT hp ((k : ℝ) • α) _).comp (multidimRLLp haT hp α hα) = _
    rw [multidimRLLp_comp haT hp]
    refine multidimRLLp_congr_order haT hp _ _ ?_
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

/-- Coordinatewise `L^p` difference bound between `coordRLCont haT i β` and `coordRLCont haT i β₀`:
$\|\text{contToLp}(I_i^\beta f - I_i^{\beta_0} f)\|_{\mathrm{L}^p} \le
(\int_0^{T_i - a_i} |g_\beta(w) - g_{\beta_0}(w)| \, dw)
\cdot \|\text{contToLp}(f)\|_{\mathrm{L}^p}$. -/
theorem norm_contToLp_coordRLCont_sub_le {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (i : Fin n)
    {β β₀ : ℝ} (hβ : 0 < β) (hβ₀ : 0 < β₀) (f : C(closedBox a T, ℝ)) :
    ‖contToLp haT p (coordRLCont haT i β hβ.le f - coordRLCont haT i β₀ hβ₀.le f)‖ ≤
      (∫ w in Ioo 0 (T i - a i),
        |w ^ (β - 1) / Real.Gamma β - w ^ (β₀ - 1) / Real.Gamma β₀|) *
        ‖contToLp haT p f‖ := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  let r : ℝ := p.toReal
  have hr : 1 ≤ r := by simpa [r] using ENNReal.toReal_mono hp hp1
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  let kDiff : ℝ → ℝ := fun w ↦ |w ^ (β - 1) / Real.Gamma β - w ^ (β₀ - 1) / Real.Gamma β₀|
  let b : ℝ := T i - a i
  have hb : 0 < b := sub_pos.mpr (haT i)
  have hkDiff_int : IntegrableOn kDiff (Ioo 0 b) volume := by
    have h0 : IntervalIntegrable (fun w : ℝ ↦ w ^ (β - 1)) volume 0 b :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h0' : IntervalIntegrable (fun w : ℝ ↦ w ^ (β₀ - 1)) volume 0 b :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact ((((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp h0).div_const _).sub
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp h0').div_const _)).norm
  let L : ℝ := ∫ w in Ioo 0 b, kDiff w
  have hL_nn : 0 ≤ L := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · have hβ_eq : β = β₀ := by
      by_contra hne
      have hne_pt : kDiff (min (b / 2) (1 / 2)) ≠ 0 ∨
          kDiff (min (b / 2) (1 / 2) / 2) ≠ 0 := by
        let w₁ : ℝ := min (b / 2) (1 / 2)
        have hw₁ : 0 < w₁ := lt_min (half_pos hb) (by norm_num)
        have hw₂ : 0 < w₁ / 2 := half_pos hw₁
        by_contra hboth
        push Not at hboth
        rcases hboth with ⟨h1, h2⟩
        dsimp [kDiff] at h1 h2
        rw [abs_eq_zero, sub_eq_zero] at h1 h2
        have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
        have hGβ₀ : 0 < Real.Gamma β₀ := Real.Gamma_pos_of_pos hβ₀
        have hrat : (w₁ / 2) ^ (β - 1) / w₁ ^ (β - 1) = (w₁ / 2) ^ (β₀ - 1) / w₁ ^ (β₀ - 1) := by
          have h1' : w₁ ^ (β - 1) / w₁ ^ (β₀ - 1) = Real.Gamma β / Real.Gamma β₀ := by
            rw [div_eq_div_iff (Real.rpow_pos_of_pos hw₁ _).ne' hGβ₀.ne']
            have := (div_eq_div_iff hGβ.ne' hGβ₀.ne').mp h1
            linarith
          have h2' : (w₁ / 2) ^ (β - 1) / (w₁ / 2) ^ (β₀ - 1) = Real.Gamma β / Real.Gamma β₀ := by
            rw [div_eq_div_iff (Real.rpow_pos_of_pos hw₂ _).ne' hGβ₀.ne']
            have := (div_eq_div_iff hGβ.ne' hGβ₀.ne').mp h2
            linarith
          have heq := h2'.trans h1'.symm
          rw [div_eq_div_iff (Real.rpow_pos_of_pos hw₁ _).ne' (Real.rpow_pos_of_pos hw₁ _).ne']
          have := (div_eq_div_iff (Real.rpow_pos_of_pos hw₂ _).ne'
            (Real.rpow_pos_of_pos hw₁ _).ne').mp heq
          linarith
        rw [← Real.div_rpow hw₂.le hw₁.le, ← Real.div_rpow hw₂.le hw₁.le,
          show w₁ / 2 / w₁ = (2 : ℝ)⁻¹ by field_simp [hw₁.ne']] at hrat
        have hinj : β - 1 = β₀ - 1 := by
          have hlog := congrArg Real.log hrat
          rw [Real.log_rpow (by positivity), Real.log_rpow (by positivity)] at hlog
          have hlog_ne : Real.log (2 : ℝ)⁻¹ ≠ 0 := by
            rw [Real.log_inv, neg_ne_zero]; exact (Real.log_pos one_lt_two).ne'
          exact mul_right_cancel₀ hlog_ne hlog
        exact hne (by linarith)
      have hcont_k : ContinuousOn kDiff (Ioo 0 b) := by
        refine (((ContinuousOn.rpow_const continuousOn_id
          fun w (hw : w ∈ Ioo 0 b) ↦ Or.inl hw.1.ne').div_const _).sub
          ((ContinuousOn.rpow_const continuousOn_id
            fun w (hw : w ∈ Ioo 0 b) ↦ Or.inl hw.1.ne').div_const _)).abs
      have hae0 : ∀ᵐ w ∂(volume.restrict (Ioo 0 b)), kDiff w = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hkDiff_int).mp hL0.symm
      have heq0 : ∀ w ∈ Ioo 0 b, kDiff w = 0 := fun w hw ↦ by
        by_contra hne0
        have hpos : 0 < kDiff w := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne0)
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousOn_iff.mp hcont_k
          w hw (kDiff w / 2) (half_pos hpos)
        let δ' := min δ (min w (b - w))
        have hδ'_pos : 0 < δ' := lt_min hδ (lt_min hw.1 (sub_pos.mpr hw.2))
        have hsub : Ioo (w - δ' / 2) (w + δ' / 2) ⊆ Ioo 0 b ∩ {u | kDiff u ≠ 0} := by
          intro u hu
          have hwu : dist u w < δ := by
            rw [Real.dist_eq, abs_lt]
            have hle : δ' ≤ δ := min_le_left _ _
            constructor <;> linarith [hu.1, hu.2]
          have hu_in : u ∈ Ioo 0 b := by
            have hle1 : δ' ≤ w := (min_le_right _ _).trans (min_le_left _ _)
            have hle2 : δ' ≤ b - w := (min_le_right _ _).trans (min_le_right _ _)
            exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have hdist := hδ_sub u hu_in hwu
          rw [Real.dist_eq, abs_lt] at hdist
          refine ⟨hu_in, ?_⟩
          intro hu0; rw [hu0] at hdist; linarith
        have hvol_pos : 0 < volume (Ioo (w - δ' / 2) (w + δ' / 2)) := by
          rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
        have hvol_zero : volume (Ioo 0 b ∩ {u | kDiff u ≠ 0}) = 0 := by
          have h0 := ae_iff.mp hae0
          rwa [Measure.restrict_apply' measurableSet_Ioo, inter_comm] at h0
        exact hvol_pos.ne' (measure_mono_null hsub hvol_zero)
      let w₁ : ℝ := min (b / 2) (1 / 2)
      have hw₁_in : w₁ ∈ Ioo 0 b := ⟨lt_min (half_pos hb) (by norm_num),
        (min_le_left _ _).trans_lt (half_lt_self hb)⟩
      have hw₂_in : w₁ / 2 ∈ Ioo 0 b := ⟨half_pos hw₁_in.1, (half_lt_self hw₁_in.1).trans hw₁_in.2⟩
      rcases hne_pt with h1 | h2
      · exact h1 (heq0 w₁ hw₁_in)
      · exact h2 (heq0 (w₁ / 2) hw₂_in)
    subst hβ_eq
    simp only [sub_self, map_zero, norm_zero]
    exact mul_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _) (norm_nonneg _)
  have h1d : ∀ g : ℝ → ℝ, Continuous g →
      ∫ t in Ioo (a i) (T i),
        |∫ u in Ioo (a i) t,
          ((t - u) ^ (β - 1) / Real.Gamma β - (t - u) ^ (β₀ - 1) / Real.Gamma β₀) * g u| ^ r ≤
        L ^ r * ∫ u in Ioo (a i) (T i), |g u| ^ r := by
    intro g hg
    have hkDiff_shift : ∀ {x : ℝ}, a i < x → x ≤ T i →
        IntegrableOn (fun u ↦ kDiff (x - u)) (Ioo (a i) x) volume := by
      intro x hax _
      have h0 : IntervalIntegrable (fun w : ℝ ↦ w ^ (β - 1)) volume 0 (x - a i) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h1 : IntervalIntegrable (fun u : ℝ ↦ (x - u) ^ (β - 1)) volume (a i) x := by
        simpa [sub_self] using (h0.comp_sub_left x).symm
      have h0' : IntervalIntegrable (fun w : ℝ ↦ w ^ (β₀ - 1)) volume 0 (x - a i) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h1' : IntervalIntegrable (fun u : ℝ ↦ (x - u) ^ (β₀ - 1)) volume (a i) x := by
        simpa [sub_self] using (h0'.comp_sub_left x).symm
      exact ((((intervalIntegrable_iff_integrableOn_Ioo_of_le hax.le).mp h1).div_const _).sub
        (((intervalIntegrable_iff_integrableOn_Ioo_of_le hax.le).mp h1').div_const _)).norm
    have hkDiff_int_le : ∀ {x : ℝ}, a i < x → x ≤ T i →
        ∫ u in Ioo (a i) x, kDiff (x - u) ≤ L := by
      intro x hax hxT
      have hsub : ∫ u in Ioo (a i) x, kDiff (x - u) = ∫ w in Ioo 0 (x - a i), kDiff w := by
        rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hax.le,
          ← intervalIntegral.integral_of_le (sub_pos.mpr hax).le]
        have hs := intervalIntegral.integral_comp_sub_left kDiff x (a := a i) (b := x)
        rwa [sub_self] at hs
      rw [hsub]
      exact setIntegral_mono_set hkDiff_int (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun w hw ↦ ⟨hw.1, hw.2.trans_le (sub_le_sub_right hxT _)⟩)
    have hcont_pow : Continuous (fun u ↦ |g u| ^ r) :=
      (continuous_abs.comp hg).rpow_const fun _ ↦ Or.inr hr_pos.le
    have hpointwise : ∀ t ∈ Ioo (a i) (T i),
        |∫ u in Ioo (a i) t,
            ((t - u) ^ (β - 1) / Real.Gamma β - (t - u) ^ (β₀ - 1) / Real.Gamma β₀) * g u| ^ r ≤
          L ^ (r - 1) * ∫ u in Ioo (a i) t, kDiff (t - u) * |g u| ^ r := by
      intro t ht
      have hdom_mul : ∀ {φ : ℝ → ℝ}, Continuous φ →
          IntegrableOn (fun u ↦ kDiff (t - u) * |φ u|) (Ioo (a i) t) volume := by
        intro φ hφ
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (s := Icc (a i) t) hφ.continuousOn
        refine ((hkDiff_shift ht.1 ht.2.le).mul_const M).mono'
          ((hkDiff_shift ht.1 ht.2.le).aestronglyMeasurable.mul
            (continuous_abs.comp hφ).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        rw [norm_mul, Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (abs_nonneg _)]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using hM u ⟨hu.1.le, hu.2.le⟩) (abs_nonneg _)
      have hKgu_int : IntegrableOn (fun u ↦ kDiff (t - u) * |g u|) (Ioo (a i) t) volume :=
        hdom_mul hg
      have hKg_int : IntegrableOn (fun u ↦ kDiff (t - u) * |g u| ^ r) (Ioo (a i) t) volume := by
        simpa [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using hdom_mul hcont_pow
      have habs_int : |∫ u in Ioo (a i) t,
          ((t - u) ^ (β - 1) / Real.Gamma β - (t - u) ^ (β₀ - 1) / Real.Gamma β₀) * g u| ≤
          ∫ u in Ioo (a i) t, kDiff (t - u) * |g u| := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hKgu_int ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases eq_or_lt_of_le hr with hr1_eq | hr_gt
      · rw [← hr1_eq]; simp only [Real.rpow_one, sub_self, Real.rpow_zero, one_mul]
        exact habs_int
      · let q : ℝ := r / (r - 1)
        have hpq : r.HolderConjugate q := by
          rw [Real.holderConjugate_iff]
          refine ⟨hr_gt, ?_⟩
          dsimp [q]; have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_gt.ne'
          field_simp [hr_pos.ne', hr1]; ring
        let μt : Measure ℝ := volume.restrict (Ioo (a i) t)
        let f₁ : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (kDiff (t - u) ^ (1 / r) * |g u|)
        let f₂ : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (kDiff (t - u) ^ (1 / q))
        have hk_meas : Measurable (fun u ↦ kDiff (t - u)) :=
          ((((measurable_const.sub measurable_id).pow_const (β - 1)).div_const _).sub
            (((measurable_const.sub measurable_id).pow_const (β₀ - 1)).div_const _)).norm
        have hf₁_meas : AEMeasurable f₁ μt :=
          ((hk_meas.pow_const (1 / r)).mul
            (continuous_abs.comp hg).measurable).ennreal_ofReal.aemeasurable
        have hf₂_meas : AEMeasurable f₂ μt :=
          (hk_meas.pow_const (1 / q)).ennreal_ofReal.aemeasurable
        have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μt hpq hf₁_meas hf₂_meas
        have hprod_eq : ∫⁻ u, (f₁ * f₂) u ∂μt =
            ENNReal.ofReal (∫ u in Ioo (a i) t, kDiff (t - u) * |g u|) := by
          dsimp only [μt]
          rw [ofReal_integral_eq_lintegral_ofReal hKgu_int
            (Eventually.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))]
          refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
          dsimp [f₁, f₂]
          rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))]
          congr 1
          rcases eq_or_lt_of_le (abs_nonneg (kDiff (t - u))) with h0 | hpos
          · have hk0 : kDiff (t - u) = 0 := abs_eq_zero.mp h0.symm
            dsimp [kDiff] at hk0 ⊢
            rw [hk0, Real.zero_rpow (one_div_pos.mpr hr_pos).ne',
              Real.zero_rpow (one_div_pos.mpr hpq.symm.pos).ne', zero_mul, zero_mul]
          · have hkpos : 0 < kDiff (t - u) := lt_of_le_of_ne (abs_nonneg _)
              fun h ↦ (abs_pos.mp hpos) h.symm
            calc kDiff (t - u) ^ (1 / r) * |g u| * kDiff (t - u) ^ (1 / q)
                = (kDiff (t - u) ^ (1 / r) * kDiff (t - u) ^ (1 / q)) * |g u| := by ring
              _ = kDiff (t - u) * |g u| := by
                  rw [← Real.rpow_add hkpos, one_div, one_div, hpq.inv_add_inv_eq_one,
                    Real.rpow_one]
        have hf₁_pow : ∫⁻ u, f₁ u ^ r ∂μt =
            ENNReal.ofReal (∫ u in Ioo (a i) t, kDiff (t - u) * |g u| ^ r) := by
          dsimp only [μt]
          rw [ofReal_integral_eq_lintegral_ofReal hKg_int
            (Eventually.of_forall fun _ ↦ mul_nonneg (abs_nonneg _)
              (Real.rpow_nonneg (abs_nonneg _) _))]
          refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
          dsimp [f₁]
          rw [ENNReal.ofReal_rpow_of_nonneg
            (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)) hr_pos.le,
            Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _),
            ← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hr_pos.ne', Real.rpow_one]
        have hf₂_pow : ∫⁻ u, f₂ u ^ q ∂μt =
            ENNReal.ofReal (∫ u in Ioo (a i) t, kDiff (t - u)) := by
          dsimp only [μt]
          rw [ofReal_integral_eq_lintegral_ofReal (hkDiff_shift ht.1 ht.2.le)
            (Eventually.of_forall fun _ ↦ abs_nonneg _)]
          refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
          dsimp [f₂]
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hpq.symm.pos.le,
            ← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hpq.symm.pos.ne', Real.rpow_one]
        rw [hprod_eq, hf₁_pow, hf₂_pow] at hholder
        have hpow_r := ENNReal.rpow_le_rpow hholder hr_pos.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one] at hpow_r
        have h1qr : 1 / q * r = r - 1 := by
          dsimp [q]; field_simp [(sub_pos.mpr hr_gt).ne']
        have hkt_nn : 0 ≤ ∫ u in Ioo (a i) t, kDiff (t - u) :=
          setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _
        have hKg_nn : 0 ≤ ∫ u in Ioo (a i) t, kDiff (t - u) * |g u| ^ r :=
          setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
            mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
        rw [h1qr, ENNReal.ofReal_rpow_of_nonneg
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
          hr_pos.le,
          ENNReal.ofReal_rpow_of_nonneg hkt_nn (sub_pos.mpr hr_gt).le,
          mul_comm (ENNReal.ofReal (∫ u in Ioo (a i) t, kDiff (t - u) * |g u| ^ r)),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hkt_nn _),
          ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hkt_nn _) hKg_nn)] at hpow_r
        calc |∫ u in Ioo (a i) t,
              ((t - u) ^ (β - 1) / Real.Gamma β - (t - u) ^ (β₀ - 1) / Real.Gamma β₀) * g u| ^ r
            ≤ (∫ u in Ioo (a i) t, kDiff (t - u) * |g u|) ^ r :=
              Real.rpow_le_rpow (abs_nonneg _) habs_int hr_pos.le
          _ ≤ (∫ u in Ioo (a i) t, kDiff (t - u)) ^ (r - 1) *
                ∫ u in Ioo (a i) t, kDiff (t - u) * |g u| ^ r := hpow_r
          _ ≤ L ^ (r - 1) * ∫ u in Ioo (a i) t, kDiff (t - u) * |g u| ^ r :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hkt_nn (hkDiff_int_le ht.1 ht.2.le)
                  (sub_pos.mpr hr_gt).le) hKg_nn
    let Φ : ℝ × ℝ → ℝ := fun p ↦ if p.2 < p.1 then kDiff (p.1 - p.2) * |g p.2| ^ r else 0
    obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (a i) (T i)) hcont_pow.continuousOn
    let μ_ab : Measure ℝ := volume.restrict (Ioo (a i) (T i))
    have hΦ_meas : Measurable Φ :=
      Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
        ((((((measurable_fst.sub measurable_snd).pow_const (β - 1)).div_const _).sub
          (((measurable_fst.sub measurable_snd).pow_const (β₀ - 1)).div_const _)).norm).mul
          (hcont_pow.measurable.comp measurable_snd)) measurable_const
    have hΦ_slice_u : ∀ u ∈ Ioo (a i) (T i),
        ∫ t in Ioo (a i) (T i), Φ (t, u) = ∫ t in Ioo u (T i), kDiff (t - u) * |g u| ^ r := by
      intro u hu
      have hind_eq : EqOn (fun t ↦ (Ioo u (T i)).indicator (fun t ↦ kDiff (t - u) * |g u| ^ r) t)
          (fun t ↦ Φ (t, u)) (Ioo (a i) (T i)) := by
        intro t ht; dsimp only [Φ]
        by_cases htu : u < t
        · rw [ite_eq_left htu, indicator_of_mem (s := Ioo u (T i)) ⟨htu, ht.2⟩]
        · rw [ite_eq_right htu, indicator_of_notMem (s := Ioo u (T i)) fun hm ↦ htu hm.1]
      have hsub : Ioo u (T i) ⊆ Ioo (a i) (T i) := fun t ht ↦ ⟨hu.1.trans ht.1, ht.2⟩
      rw [← setIntegral_congr_fun measurableSet_Ioo hind_eq,
        setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub]
    have hΦ_slice_t : ∀ t ∈ Ioo (a i) (T i),
        ∫ u in Ioo (a i) (T i), Φ (t, u) = ∫ u in Ioo (a i) t, kDiff (t - u) * |g u| ^ r := by
      intro t ht
      have hind_eq : EqOn (fun u ↦ (Ioo (a i) t).indicator (fun u ↦ kDiff (t - u) * |g u| ^ r) u)
          (fun u ↦ Φ (t, u)) (Ioo (a i) (T i)) := by
        intro u hu; dsimp only [Φ]
        by_cases hut : u < t
        · rw [ite_eq_left hut, indicator_of_mem (s := Ioo (a i) t) ⟨hu.1, hut⟩]
        · rw [ite_eq_right hut, indicator_of_notMem (s := Ioo (a i) t) fun hm ↦ hut hm.2]
      have hsub : Ioo (a i) t ⊆ Ioo (a i) (T i) := fun u hu ↦ ⟨hu.1, hu.2.trans ht.2⟩
      rw [← setIntegral_congr_fun measurableSet_Ioo hind_eq,
        setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub]
    have hK_shift_int : ∀ u ∈ Ioo (a i) (T i), ∫ t in Ioo u (T i), kDiff (t - u) ≤ L := by
      intro u hu
      have hsub : ∫ t in Ioo u (T i), kDiff (t - u) = ∫ w in Ioo 0 (T i - u), kDiff w := by
        rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hu.2.le,
          ← intervalIntegral.integral_of_le (sub_pos.mpr hu.2).le]
        have hs := intervalIntegral.integral_comp_sub_right kDiff u (a := u) (b := T i)
        rwa [sub_self] at hs
      rw [hsub]
      exact setIntegral_mono_set hkDiff_int (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun w hw ↦ ⟨hw.1, hw.2.trans_le (sub_le_sub_left hu.1.le _)⟩)
    have hΦ_int : Integrable Φ (μ_ab.prod μ_ab) := by
      rw [integrable_prod_iff' hΦ_meas.aestronglyMeasurable]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hind_eq : EqOn (fun t ↦ (Ioo u (T i)).indicator (fun t ↦ kDiff (t - u) * |g u| ^ r) t)
            (fun t ↦ Φ (t, u)) (Ioo (a i) (T i)) := by
          intro t ht; dsimp only [Φ]
          by_cases htu : u < t
          · rw [ite_eq_left htu, indicator_of_mem (s := Ioo u (T i)) ⟨htu, ht.2⟩]
          · rw [ite_eq_right htu, indicator_of_notMem (s := Ioo u (T i)) fun hm ↦ htu hm.1]
        have hsub : Ioo u (T i) ⊆ Ioo (a i) (T i) := fun t ht ↦ ⟨hu.1.trans ht.1, ht.2⟩
        have hKt_int : IntegrableOn (fun t ↦ kDiff (t - u) * |g u| ^ r) (Ioo u (T i)) volume := by
          have h0 : IntervalIntegrable (fun w : ℝ ↦ w ^ (β - 1)) volume 0 (T i - u) :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith)
          have h1 : IntervalIntegrable (fun t : ℝ ↦ (t - u) ^ (β - 1)) volume u (T i) := by
            simpa [sub_self] using h0.comp_sub_right u
          have h0' : IntervalIntegrable (fun w : ℝ ↦ w ^ (β₀ - 1)) volume 0 (T i - u) :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith)
          have h1' : IntervalIntegrable (fun t : ℝ ↦ (t - u) ^ (β₀ - 1)) volume u (T i) := by
            simpa [sub_self] using h0'.comp_sub_right u
          exact (((((intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2.le).mp h1).div_const _).sub
            (((intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2.le).mp
              h1').div_const _)).norm).mul_const _
        refine ((integrable_indicator_iff measurableSet_Ioo).mpr ?_).congr
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hind_eq))
        dsimp only [IntegrableOn, μ_ab]
        rwa [Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left hsub]
      · refine (integrable_const (L * Mg) (μ := μ_ab)).mono'
          ((hΦ_meas.comp
            measurable_swap).norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
            ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hnonneg_t : ∀ t ∈ Ioo (a i) (T i), 0 ≤ Φ (t, u) := fun t _ ↦ by
          dsimp [Φ]; split_ifs
          · exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
          · exact le_rfl
        have hnorm_eq : ∫ t, ‖Φ (t, u)‖ ∂μ_ab = ∫ t in Ioo (a i) (T i), Φ (t, u) :=
          setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ Real.norm_of_nonneg (hnonneg_t t ht)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq,
          hΦ_slice_u u hu, integral_mul_const]
        exact mul_le_mul (hK_shift_int u hu)
          (by simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using
            hMg u ⟨hu.1.le, hu.2.le⟩)
          (Real.rpow_nonneg (abs_nonneg _) _) hL_nn
    have hlhs_int : IntegrableOn
        (fun t ↦ |∫ u in Ioo (a i) t,
          ((t - u) ^ (β - 1) / Real.Gamma β - (t - u) ^ (β₀ - 1) / Real.Gamma β₀) * g u| ^ r)
        (Ioo (a i) (T i)) volume := by
      let fBox : C(closedBox (fun _ : Fin 1 ↦ a i) (fun _ : Fin 1 ↦ T i), ℝ) :=
        ⟨fun y ↦ g (y.1 0), hg.comp ((continuous_apply 0).comp continuous_subtype_val)⟩
      have hc := (coordRLCont (n := 1) (a := fun _ ↦ a i) (T := fun _ ↦ T i)
        (fun _ ↦ haT i) 0 β hβ.le fBox -
        coordRLCont (n := 1) (a := fun _ ↦ a i) (T := fun _ ↦ T i)
          (fun _ ↦ haT i) 0 β₀ hβ₀.le fBox).continuous
      let emb : Icc (a i) (T i) → closedBox (fun _ : Fin 1 ↦ a i) (fun _ : Fin 1 ↦ T i) :=
        fun x ↦ ⟨fun _ ↦ x.1, mem_closedBox_iff.mpr fun _ ↦ x.2⟩
      have hemb_cont : Continuous emb :=
        Continuous.subtype_mk (continuous_pi fun _ ↦ continuous_subtype_val) _
      have hc_dom : Continuous ((Icc (a i) (T i)).domRestrict
          (fun x : ℝ ↦ ∫ u in Ioo (a i) x,
            ((x - u) ^ (β - 1) / Real.Gamma β - (x - u) ^ (β₀ - 1) / Real.Gamma β₀) * g u)) := by
        refine (hc.comp hemb_cont).congr fun x ↦ ?_
        change coordRLCont (fun _ : Fin 1 ↦ haT i) 0 β hβ.le fBox (emb x) -
            coordRLCont (fun _ : Fin 1 ↦ haT i) 0 β₀ hβ₀.le fBox (emb x) = _
        rw [coordRLCont_apply_of_pos _ 0 hβ, coordRLCont_apply_of_pos _ 0 hβ₀]
        have hint1 : IntegrableOn (fun u ↦ ((x.1 - u) ^ (β - 1) / Real.Gamma β) * g u)
            (Ioo (a i) x.1) volume := by
          simpa [smul_eq_mul] using
            ContinuousOn.riemannLiouvilleIntegrable hβ hg.continuousOn (x := x.1)
        have hint2 : IntegrableOn (fun u ↦ ((x.1 - u) ^ (β₀ - 1) / Real.Gamma β₀) * g u)
            (Ioo (a i) x.1) volume := by
          simpa [smul_eq_mul] using
            ContinuousOn.riemannLiouvilleIntegrable hβ₀ hg.continuousOn (x := x.1)
        have h1 : (∫ u in Ioo (a i) x.1, ((x.1 - u) ^ (β - 1) / Real.Gamma β) *
            fBox ⟨Function.update (emb x).1 0 (clampCoord (a := a i) (b := T i) u),
              clampBox_mem_closedBox (fun _ ↦ (haT i).le) (emb x) 0 u⟩) =
            ∫ u in Ioo (a i) x.1, ((x.1 - u) ^ (β - 1) / Real.Gamma β) * g u :=
          setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
            simp [fBox, emb, clampCoord_eq_self ⟨hu.1.le, (hu.2.trans_le x.2.2).le⟩]
        have h2 : (∫ u in Ioo (a i) x.1, ((x.1 - u) ^ (β₀ - 1) / Real.Gamma β₀) *
            fBox ⟨Function.update (emb x).1 0 (clampCoord (a := a i) (b := T i) u),
              clampBox_mem_closedBox (fun _ ↦ (haT i).le) (emb x) 0 u⟩) =
            ∫ u in Ioo (a i) x.1, ((x.1 - u) ^ (β₀ - 1) / Real.Gamma β₀) * g u :=
          setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
            simp [fBox, emb, clampCoord_eq_self ⟨hu.1.le, (hu.2.trans_le x.2.2).le⟩]
        change (∫ u in Ioo (a i) x.1, _) - (∫ u in Ioo (a i) x.1, _) = _
        rw [h1, h2, ← integral_sub hint1 hint2]
        refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by ring
      have hc_on : ContinuousOn
          (fun x : ℝ ↦ |∫ u in Ioo (a i) x,
            ((x - u) ^ (β - 1) / Real.Gamma β - (x - u) ^ (β₀ - 1) / Real.Gamma β₀) * g u| ^ r)
          (Icc (a i) (T i)) := by
        have hc1 : ContinuousOn (fun x : ℝ ↦ ∫ u in Ioo (a i) x,
            ((x - u) ^ (β - 1) / Real.Gamma β - (x - u) ^ (β₀ - 1) / Real.Gamma β₀) * g u)
            (Icc (a i) (T i)) := by rwa [continuousOn_iff_continuous_domRestrict]
        exact (continuous_abs.comp_continuousOn hc1).rpow_const fun _ _ ↦ Or.inr hr_pos.le
      exact (hc_on.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hrhs_t_int : IntegrableOn
        (fun t ↦ L ^ (r - 1) * ∫ u in Ioo (a i) t, kDiff (t - u) * |g u| ^ r)
        (Ioo (a i) (T i)) volume := by
      exact (hΦ_int.integral_prod_left.const_mul _).congr
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦ by
          dsimp only [μ_ab]; rw [hΦ_slice_t t ht]))
    calc ∫ t in Ioo (a i) (T i),
          |∫ u in Ioo (a i) t,
            ((t - u) ^ (β - 1) / Real.Gamma β - (t - u) ^ (β₀ - 1) / Real.Gamma β₀) * g u| ^ r
        ≤ ∫ t in Ioo (a i) (T i), L ^ (r - 1) * ∫ u in Ioo (a i) t, kDiff (t - u) * |g u| ^ r :=
          setIntegral_mono_on hlhs_int hrhs_t_int measurableSet_Ioo hpointwise
      _ = L ^ (r - 1) * ∫ t, ∫ u, Φ (t, u) ∂μ_ab ∂μ_ab := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          dsimp only [μ_ab]; rw [hΦ_slice_t t ht]
      _ = L ^ (r - 1) * ∫ u, ∫ t, Φ (t, u) ∂μ_ab ∂μ_ab := by rw [integral_integral_swap hΦ_int]
      _ = L ^ (r - 1) * ∫ u in Ioo (a i) (T i),
          (∫ t in Ioo u (T i), kDiff (t - u)) * |g u| ^ r := by
          congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
          dsimp only [μ_ab]; rw [hΦ_slice_u u hu, integral_mul_const]
      _ ≤ L ^ (r - 1) * ∫ u in Ioo (a i) (T i), L * |g u| ^ r := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hL_nn _)
          have hint_lhs : IntegrableOn
              (fun u ↦ (∫ t in Ioo u (T i), kDiff (t - u)) * |g u| ^ r) (Ioo (a i) (T i)) volume :=
            hΦ_int.integral_prod_right.congr
              ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ by
                dsimp only [μ_ab]; rw [hΦ_slice_u u hu, integral_mul_const]))
          have hint_rhs : IntegrableOn (fun u ↦ L * |g u| ^ r) (Ioo (a i) (T i)) volume :=
            ((hcont_pow.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self).const_mul _
          exact setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun u hu ↦
            mul_le_mul_of_nonneg_right (hK_shift_int u hu) (Real.rpow_nonneg (abs_nonneg _) _)
      _ = L ^ r * ∫ u in Ioo (a i) (T i), |g u| ^ r := by
          rw [integral_const_mul, ← mul_assoc, ← Real.rpow_add_one hL_pos.ne', sub_add_cancel]
  -- Lift the 1D difference estimate to `Fin n → ℝ` via `MeasurableEquiv.piFinSuccAbove`:
  let μ : Measure (Fin n → ℝ) := volume.restrict (openBox a T)
  have hnorm_pow : ∀ g : C(closedBox a T, ℝ),
      ‖contToLp haT p g‖ ^ r =
        ∫ x in openBox a T, |g (clampToClosedBox (fun j ↦ (haT j).le) x)| ^ r := by
    intro g
    rw [Lp.norm_def]
    have hae := coeFn_contToLp haT p g
    have hsm : AEStronglyMeasurable (fun x ↦ g (clampToClosedBox (fun j ↦ (haT j).le) x)) μ :=
      (g.continuous.comp (continuous_clampToClosedBox _)).aestronglyMeasurable
    rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hsm]
    have hint_g : IntegrableOn
        (fun x ↦ |g (clampToClosedBox (fun j ↦ (haT j).le) x)| ^ r) (openBox a T) volume := by
      have hc : Continuous (fun x ↦ |g (clampToClosedBox (fun j ↦ (haT j).le) x)| ^ r) :=
        (continuous_abs.comp (g.continuous.comp (continuous_clampToClosedBox _))).rpow_const
          fun _ ↦ Or.inr hr_pos.le
      exact hc.continuousOn.integrableOn_compact (isCompact_closedBox a T) |>.mono_set fun x hx ↦
        mem_closedBox_iff.mpr fun j ↦
          ⟨(mem_openBox_iff.mp hx j).1.le, (mem_openBox_iff.mp hx j).2.le⟩
    have hlin_eq : (∫⁻ x, ‖g (clampToClosedBox (fun j ↦ (haT j).le) x)‖ₑ ^ r ∂μ) =
        ENNReal.ofReal (∫ x in openBox a T, |g (clampToClosedBox (fun j ↦ (haT j).le) x)| ^ r) := by
      dsimp only [μ]
      rw [ofReal_integral_eq_lintegral_ofReal hint_g
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le]
    rw [show p.toReal = r from rfl, hlin_eq, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal
        (setIntegral_nonneg (measurableSet_openBox a T)
          fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul
        (setIntegral_nonneg (measurableSet_openBox a T)
          fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hr_pos.ne', Real.rpow_one]
  suffices hpow_le :
      ‖contToLp haT p (coordRLCont haT i β hβ.le f - coordRLCont haT i β₀ hβ₀.le f)‖ ^ r ≤
        (L * ‖contToLp haT p f‖) ^ r by
    have h1 := Real.rpow_le_rpow
      (Real.rpow_nonneg (norm_nonneg _) _) hpow_le (inv_nonneg.mpr hr_pos.le)
    rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (mul_nonneg hL_nn (norm_nonneg _)),
      mul_inv_cancel₀ hr_pos.ne', Real.rpow_one, Real.rpow_one] at h1
  rw [Real.mul_rpow hL_nn (norm_nonneg _), hnorm_pow, hnorm_pow]
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    let ν : Fin (k + 1) → Measure ℝ := fun j ↦ volume.restrict (Ioo (a j) (T j))
    let μ_rest : Measure (Fin k → ℝ) := Measure.pi fun j ↦ ν (i.succAbove j)
    let eSplit : ℝ × (Fin k → ℝ) ≃ᵐ (Fin (k + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i).symm
    have hμ_eq : μ = Measure.pi ν := by
      dsimp only [μ, ν]; rw [openBox_def, volume_pi, Measure.restrict_pi_pi]
    have hmp : MeasurePreserving eSplit ((ν i).prod μ_rest) μ := by
      rw [hμ_eq]; exact (measurePreserving_piFinSuccAbove ν i).symm
    have he_i : ∀ (t : ℝ) (y : Fin k → ℝ), eSplit (t, y) i = t := fun t y ↦ by
      simp [eSplit, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have he_succ : ∀ (t : ℝ) (y : Fin k → ℝ) (j : Fin k),
        eSplit (t, y) (i.succAbove j) = y j := fun t y j ↦ by
      simp [eSplit, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hint_F : ∀ g : C(closedBox a T, ℝ), Integrable
        (fun p : ℝ × (Fin k → ℝ) ↦
          |g (clampToClosedBox (fun j ↦ (haT j).le) (eSplit p))| ^ r) ((ν i).prod μ_rest) := by
      intro g
      have hc : Continuous (fun x ↦ |g (clampToClosedBox (fun j ↦ (haT j).le) x)| ^ r) :=
        (continuous_abs.comp (g.continuous.comp (continuous_clampToClosedBox _))).rpow_const
          fun _ ↦ Or.inr hr_pos.le
      have hμ_int : Integrable (fun x ↦ |g (clampToClosedBox (fun j ↦ (haT j).le) x)| ^ r) μ :=
        hc.continuousOn.integrableOn_compact (isCompact_closedBox a T) |>.mono_set fun x hx ↦
          mem_closedBox_iff.mpr fun j ↦
            ⟨(mem_openBox_iff.mp hx j).1.le, (mem_openBox_iff.mp hx j).2.le⟩
      exact (hmp.integrable_comp_emb eSplit.measurableEmbedding).mpr hμ_int
    have hpull_eq : ∀ g : C(closedBox a T, ℝ),
        (∫ x in openBox a T, |g (clampToClosedBox (fun j ↦ (haT j).le) x)| ^ r) =
          ∫ y : (Fin k → ℝ),
            (∫ t in Ioo (a i) (T i),
              |g (clampToClosedBox (fun j ↦ (haT j).le) (eSplit (t, y)))| ^ r) ∂μ_rest := by
      intro g
      change (∫ x, |g (clampToClosedBox (fun j ↦ (haT j).le) x)| ^ r ∂μ) = _
      rw [← hmp.integral_comp eSplit.measurableEmbedding, integral_prod_symm _ (hint_F g)]
    rw [hpull_eq, hpull_eq, ← integral_const_mul]
    have hμ_rest_ae : ∀ᵐ y ∂μ_rest,
        ∀ j : Fin k, y j ∈ Ioo (a (i.succAbove j)) (T (i.succAbove j)) := by
      have hset : μ_rest
          (Set.pi Set.univ fun j : Fin k ↦ Ioo (a (i.succAbove j)) (T (i.succAbove j)))ᶜ = 0 := by
        have h1 : μ_rest = volume.restrict
            (Set.pi Set.univ fun j : Fin k ↦ Ioo (a (i.succAbove j)) (T (i.succAbove j))) := by
          dsimp [μ_rest, ν]; rw [volume_pi, Measure.restrict_pi_pi]
        rw [h1, Measure.restrict_apply (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).compl,
          compl_inter_self, measure_empty]
      filter_upwards [ae_iff.mpr hset] with y hy j
      exact hy j trivial
    refine integral_mono_ae
      (hint_F (coordRLCont haT i β hβ.le f - coordRLCont haT i β₀ hβ₀.le f)).integral_prod_right
      ((hint_F f).integral_prod_right.const_mul _) ?_
    filter_upwards [hμ_rest_ae] with y hy
    have heSplit_cont : Continuous eSplit :=
      continuous_pi fun m ↦ by
        by_cases hmi : m = i
        · subst hmi
          simp_rw [show ∀ p : ℝ × (Fin k → ℝ), eSplit p m = p.1 from fun p ↦ he_i p.1 p.2]
          exact continuous_fst
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hmi
          simp_rw [show ∀ p : ℝ × (Fin k → ℝ), eSplit p (i.succAbove j) = p.2 j from
            fun p ↦ he_succ p.1 p.2 j]
          exact (continuous_apply j).comp continuous_snd
    let gy : ℝ → ℝ := fun u ↦ f (clampToClosedBox (fun j ↦ (haT j).le) (eSplit (u, y)))
    have hgy_cont : Continuous gy :=
      f.continuous.comp ((continuous_clampToClosedBox _).comp
        (heSplit_cont.comp (continuous_id.prodMk continuous_const)))
    have hlhs_congr : ∫ t in Ioo (a i) (T i),
          |(coordRLCont haT i β hβ.le f - coordRLCont haT i β₀ hβ₀.le f)
            (clampToClosedBox (fun j ↦ (haT j).le) (eSplit (t, y)))| ^ r =
        ∫ t in Ioo (a i) (T i),
          |∫ u in Ioo (a i) t,
            ((t - u) ^ (β - 1) / Real.Gamma β -
              (t - u) ^ (β₀ - 1) / Real.Gamma β₀) * gy u| ^ r := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hty_cl : eSplit (t, y) ∈ closedBox a T := by
        rw [mem_closedBox_iff]; intro m
        by_cases hmi : m = i
        · subst hmi; rw [he_i]; exact ⟨ht.1.le, ht.2.le⟩
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hmi
          rw [he_succ]; exact ⟨(hy j).1.le, (hy j).2.le⟩
      have hclamp_ty : (clampToClosedBox (fun j ↦ (haT j).le) (eSplit (t, y))).1 i = t := by
        rw [clampToClosedBox_eq_self (fun j ↦ (haT j).le) hty_cl, he_i]
      rw [ContinuousMap.sub_apply, coordRLCont_apply_of_pos haT i hβ,
        coordRLCont_apply_of_pos haT i hβ₀]
      have hpt_eq : ∀ u : ℝ,
          f ⟨Function.update (clampToClosedBox (fun j ↦ (haT j).le) (eSplit (t, y))).1
              i (clampCoord (a := a i) (b := T i) u),
            clampBox_mem_closedBox (fun j ↦ (haT j).le)
              (clampToClosedBox (fun j ↦ (haT j).le) (eSplit (t, y))) i u⟩ = gy u := fun u ↦ by
        dsimp only [gy]; apply congrArg f; ext m
        change Function.update (clampToClosedBox (fun j ↦ (haT j).le) (eSplit (t, y))).1
          i (clampCoord (a := a i) (b := T i) u) m =
          (clampToClosedBox (fun j ↦ (haT j).le) (eSplit (u, y))).1 m
        rw [clampToClosedBox_eq_self (fun j ↦ (haT j).le) hty_cl]
        simp only [clampToClosedBox_apply]
        by_cases hmi : m = i
        · subst hmi; simp [he_i]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hmi
          simp [Fin.succAbove_ne, he_succ, clampCoord_eq_self ⟨(hy j).1.le, (hy j).2.le⟩]
      have hint1 : IntegrableOn (fun u ↦ ((t - u) ^ (β - 1) / Real.Gamma β) * gy u)
          (Ioo (a i) t) volume := by
        simpa [smul_eq_mul] using
          ContinuousOn.riemannLiouvilleIntegrable hβ hgy_cont.continuousOn (x := t)
      have hint2 : IntegrableOn (fun u ↦ ((t - u) ^ (β₀ - 1) / Real.Gamma β₀) * gy u)
          (Ioo (a i) t) volume := by
        simpa [smul_eq_mul] using
          ContinuousOn.riemannLiouvilleIntegrable hβ₀ hgy_cont.continuousOn (x := t)
      congr 2
      rw [hclamp_ty]
      have h1 : (∫ u in Ioo (a i) t, ((t - u) ^ (β - 1) / Real.Gamma β) *
          f ⟨Function.update (clampToClosedBox (fun j ↦ (haT j).le) (eSplit (t, y))).1
              i (clampCoord (a := a i) (b := T i) u),
            clampBox_mem_closedBox (fun j ↦ (haT j).le)
              (clampToClosedBox (fun j ↦ (haT j).le) (eSplit (t, y))) i u⟩) =
          ∫ u in Ioo (a i) t, ((t - u) ^ (β - 1) / Real.Gamma β) * gy u :=
        setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by rw [hpt_eq]
      have h2 : (∫ u in Ioo (a i) t, ((t - u) ^ (β₀ - 1) / Real.Gamma β₀) *
          f ⟨Function.update (clampToClosedBox (fun j ↦ (haT j).le) (eSplit (t, y))).1
              i (clampCoord (a := a i) (b := T i) u),
            clampBox_mem_closedBox (fun j ↦ (haT j).le)
              (clampToClosedBox (fun j ↦ (haT j).le) (eSplit (t, y))) i u⟩) =
          ∫ u in Ioo (a i) t, ((t - u) ^ (β₀ - 1) / Real.Gamma β₀) * gy u :=
        setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by rw [hpt_eq]
      rw [h1, h2, ← integral_sub hint1 hint2]
      exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by ring
    rw [hlhs_congr]
    exact h1d gy hgy_cont

end Papers.arxiv_2604_00714
