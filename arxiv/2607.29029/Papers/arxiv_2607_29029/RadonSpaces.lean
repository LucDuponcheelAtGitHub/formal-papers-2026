module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard De la cruz, Rakib Mondal, Wladimir
   Neves, "Wave interactions and stability of Riemann solutions for a nonautonomous
   Chromatography-type system of Langmuir isotherm", arXiv:2607.29029v1,
   https://arxiv.org/abs/2607.29029v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.LocallyFiniteRadon
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Order.Real

/-!
# Radon Measure Spaces, Split-Delta Measures, and Convergence Engines

Building on `MeasureTheory.LocallyFiniteRadonMeasure`
(`PaperLib.MeasureTheory.Measure.LocallyFiniteRadon`), this module constructs concrete regular
and curve-Dirac Radon measures on the closed upper half-plane $\overline{\mathbb{R}_+^2}$, the
split-delta product spaces $\mathcal{C}_\Gamma$ and $\mathcal{M}_\Gamma$ with total-sum map $m(D)$,
and dominated-convergence stability engines as $\epsilon \to 0^+$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_29029.upperHalfPlane`, `Papers.arxiv_2607_29029.ClosedUpperHalfPlane`:
  open and closed spacetime upper half-planes $\mathbb{R} \times (0, \infty)$ and
  $\mathbb{R} \times [0, \infty)$.
* `Papers.arxiv_2607_29029.radonOfSpacetimeFun`,
  `Papers.arxiv_2607_29029.radonOfSpacetimeCurve`:
  spacetime densities and weighted curve-Dirac Radon measures on $\overline{\mathbb{R}_+^2}$
  (valued in `MeasureTheory.LocallyFiniteRadonMeasure`).
* `Papers.arxiv_2607_29029.SplitContinuousSpace`, `Papers.arxiv_2607_29029.SplitMeasureSpace`,
  `Papers.arxiv_2607_29029.splitMul`, `Papers.arxiv_2607_29029.splitSum`:
  Nedeljkov split-delta spaces $\mathcal{C}_\Gamma$, $\mathcal{M}_\Gamma$, product $G \cdot D$, and
  total measure sum $m(D) = \sum_{i=1}^n D_i$, with curve splitting across $x = \Upsilon(t)$.
* `Papers.arxiv_2607_29029.tendsto_L1_compact_of_uniformBound_and_ae`,
  `Papers.arxiv_2607_29029.tendsto_radonOfSpacetimeCurve_of_pointwise`:
  reusable $L^1_{\mathrm{loc}}(\overline{\mathbb{R}_+^2})$ and $\mathcal{M}_{\mathrm{loc}}$
  stability engines for $\epsilon \to 0^+$.

## Source correspondence

* Spacetime half-planes, split-delta spaces $\mathcal{C}_\Gamma$, $\mathcal{M}_\Gamma$, $m(D)$, and
  two-sided curve splitting: Section 2 (`main.tex`, lines 240–254).
* Distributional pairing and Radon-measure / $L^1_{\mathrm{loc}}$ stability as $\epsilon \to 0$:
  Theorem 3.1, Eqs. (30a)–(30b) (`main.tex`, lines 281–287, 814–820).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_29029

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal Topology

/-! ### 1. Spacetime Domains -/

/-- The open upper half-plane $\mathbb{R}_+^2 = \mathbb{R} \times (0, \infty)$. -/
def upperHalfPlane : Opens (ℝ × ℝ) :=
  ⟨{p : ℝ × ℝ | 0 < p.2}, isOpen_lt continuous_const continuous_snd⟩
@[simp] theorem mem_upperHalfPlane {p : ℝ × ℝ} : p ∈ upperHalfPlane ↔ 0 < p.2 := Iff.rfl

/-- The closed upper half-plane $\overline{\mathbb{R}_+^2} = \mathbb{R} \times [0, \infty)$. -/
abbrev ClosedUpperHalfPlane : Type := {p : ℝ × ℝ // 0 ≤ p.2}
theorem isClosed_closedUpperHalfPlaneSet : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} :=
  isClosed_le continuous_const continuous_snd
/-- Local compactness of `ClosedUpperHalfPlane`, scoped to `Papers.arxiv_2607_29029` so it
does not pollute global Mathlib subtype typeclass search. -/
scoped instance instLocallyCompactSpaceClosedUpperHalfPlane :
    LocallyCompactSpace ClosedUpperHalfPlane :=
  isClosed_closedUpperHalfPlaneSet.locallyCompactSpace

/-- Zero extension of a function on $\overline{\mathbb{R}_+^2}$ to all of $\mathbb{R}^2$. -/
def extendClosedHalfPlane (g : ClosedUpperHalfPlane → ℝ) (p : ℝ × ℝ) : ℝ :=
  if hp : 0 ≤ p.2 then g ⟨p, hp⟩ else 0
@[simp] theorem extendClosedHalfPlane_of_nonneg (g : ClosedUpperHalfPlane → ℝ) {p : ℝ × ℝ}
    (hp : 0 ≤ p.2) : extendClosedHalfPlane g p = g ⟨p, hp⟩ := dite_eq_left hp
theorem extendClosedHalfPlane_of_neg (g : ClosedUpperHalfPlane → ℝ) {p : ℝ × ℝ} (hp : p.2 < 0) :
    extendClosedHalfPlane g p = 0 := dite_eq_right (not_le_of_gt hp)
@[simp] theorem extendClosedHalfPlane_coe (g : ClosedUpperHalfPlane → ℝ)
    (q : ClosedUpperHalfPlane) : extendClosedHalfPlane g q.1 = g q :=
  extendClosedHalfPlane_of_nonneg g q.2

private def projClosedUpperHalfPlane (p : ℝ × ℝ) : ClosedUpperHalfPlane :=
  ⟨(p.1, max p.2 0), le_max_right _ _⟩
private theorem projClosedUpperHalfPlane_of_nonneg {p : ℝ × ℝ} (hp : 0 ≤ p.2) :
    projClosedUpperHalfPlane p = ⟨p, hp⟩ := Subtype.ext (Prod.ext rfl (max_eq_left hp))
private theorem continuous_projClosedUpperHalfPlane : Continuous projClosedUpperHalfPlane :=
  Continuous.subtype_mk (continuous_fst.prodMk (continuous_snd.max continuous_const)) _

theorem measurable_extendClosedHalfPlane {g : ClosedUpperHalfPlane → ℝ} (hg : Measurable g) :
    Measurable (extendClosedHalfPlane g) := by
  have heq : extendClosedHalfPlane g =
      {p : ℝ × ℝ | 0 ≤ p.2}.indicator (fun p ↦ g (projClosedUpperHalfPlane p)) := by
    ext p; by_cases hp : 0 ≤ p.2
    · rw [extendClosedHalfPlane_of_nonneg g hp, indicator_of_mem hp,
        projClosedUpperHalfPlane_of_nonneg hp]
    · rw [extendClosedHalfPlane_of_neg g (lt_of_not_ge hp), indicator_of_notMem hp]
  rw [heq]; exact (hg.comp continuous_projClosedUpperHalfPlane.measurable).indicator
    isClosed_closedUpperHalfPlaneSet.measurableSet

theorem abs_extendClosedHalfPlane_le {g : ClosedUpperHalfPlane → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ q, |g q| ≤ B) (p : ℝ × ℝ) : |extendClosedHalfPlane g p| ≤ B := by
  unfold extendClosedHalfPlane; split_ifs with hp
  · exact hg ⟨p, hp⟩
  · simpa using hB

private theorem exists_box_of_compact_subtype
    {P : ℝ × ℝ → Prop} {K : Set {p : ℝ × ℝ // P p}} (hK : IsCompact K) :
    ∃ R T : ℝ, 0 ≤ R ∧ 0 ≤ T ∧ ∀ q ∈ K, q.1.1 ∈ Icc (-R) R ∧ q.1.2 ≤ T := by
  have hK_im : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
  obtain ⟨a, ha⟩ := (hK_im.image continuous_fst).bddBelow
  obtain ⟨b, hb⟩ := (hK_im.image continuous_fst).bddAbove
  obtain ⟨T₀, hT₀⟩ := (hK_im.image continuous_snd).bddAbove
  refine ⟨max 0 (max (-a) b), max 0 T₀, le_max_left _ _, le_max_left _ _, fun q hq ↦ ?_⟩
  have hq_im : q.1 ∈ Subtype.val '' K := ⟨q, hq, rfl⟩
  refine ⟨⟨?_, (hb ⟨q.1, hq_im, rfl⟩).trans ((le_max_right (-a) b).trans (le_max_right 0 _))⟩,
    (hT₀ ⟨q.1, hq_im, rfl⟩).trans (le_max_right 0 T₀)⟩
  linarith [ha ⟨q.1, hq_im, rfl⟩, (le_max_left (-a) b).trans (le_max_right 0 (max (-a) b))]

theorem exists_box_of_hasCompactSupport_closedUpperHalfPlane {g : ClosedUpperHalfPlane → ℝ}
    (hg : HasCompactSupport g) : ∃ R T : ℝ, 0 ≤ R ∧ 0 ≤ T ∧
      ∀ p : ℝ × ℝ, p.1 ∉ Icc (-R) R ∨ p.2 ∉ Icc 0 T → extendClosedHalfPlane g p = 0 := by
  obtain ⟨R, T, hR, hT, hK⟩ := exists_box_of_compact_subtype (K := tsupport g) hg
  refine ⟨R, T, hR, hT, fun p hp ↦ ?_⟩; by_cases hp2 : 0 ≤ p.2
  · rw [extendClosedHalfPlane_of_nonneg g hp2]; by_contra hne
    obtain ⟨hx, ht⟩ := hK ⟨p, hp2⟩ (subset_tsupport g hne)
    exact hp.elim (fun hnx ↦ hnx hx) (fun hnt ↦ hnt ⟨hp2, ht⟩)
  · exact extendClosedHalfPlane_of_neg g (lt_of_not_ge hp2)

/-! ### 2. Concrete Spacetime Radon Measure Constructors on `ClosedUpperHalfPlane` -/

/-- A spacetime function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is locally bounded on the
closed upper half-plane if $(x, t) \mapsto u(x, t)$ is Borel measurable and bounded on every
compact box $[-R, R] \times [0, T]$. -/
@[expose] def IsLocallyBoundedOnHalfPlane (u : ℝ → ℝ → ℝ) : Prop :=
  Measurable (uncurry u) ∧ ∀ R T : ℝ, 0 ≤ R → 0 ≤ T →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (-R) R, ∀ t ∈ Icc 0 T, |u x t| ≤ M

private theorem volume_box_lt_top (a b c d : ℝ) :
    (volume : Measure (ℝ × ℝ)) (Icc a b ×ˢ Icc c d) < ∞ := by
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
  exact ENNReal.mul_lt_top isCompact_Icc.measure_lt_top isCompact_Icc.measure_lt_top


private theorem supBound_of_setIntegral {A X : Type*} [MeasurableSpace A] [TopologicalSpace X]
    (μ : Measure A) {F : C_c(X, ℝ) → ℝ} {K : Set X}
    (h_loc : ∃ S : Set A, MeasurableSet S ∧ μ S < ∞ ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ f : C_c(X, ℝ), tsupport (f : X → ℝ) ⊆ K → ∃ Φ : A → ℝ, F f = ∫ a in S, Φ a ∂μ ∧
        ∀ a ∈ S, |Φ a| ≤ M * ‖f.toBoundedContinuousFunction‖) :
    ∃ C ≥ 0, ∀ f : C_c(X, ℝ), tsupport (f : X → ℝ) ⊆ K →
      |F f| ≤ C * ‖f.toBoundedContinuousFunction‖ := by
  obtain ⟨S, _, hSf, M, hM0, hS⟩ := h_loc
  refine ⟨M * μ.real S, mul_nonneg hM0 measureReal_nonneg, fun f hfK ↦ ?_⟩
  obtain ⟨Φ, hFeq, hΦ⟩ := hS f hfK; rw [hFeq, ← Real.norm_eq_abs]
  exact (norm_setIntegral_le_of_norm_le_const hSf fun a ha ↦
    (Real.norm_eq_abs _).trans_le (hΦ a ha)).trans_eq (by ring)

private theorem cc_bounded {X : Type*} [TopologicalSpace X] (f : C_c(X, ℝ)) :
    ∃ B : ℝ, ∀ q, |f q| ≤ B :=
  ⟨‖f.toBoundedContinuousFunction‖, fun q ↦ f.toBoundedContinuousFunction.norm_coe_le_norm q⟩

private theorem integrable_spacetimeFun_mul_extend {u : ℝ → ℝ → ℝ}
    (hu : IsLocallyBoundedOnHalfPlane u) {g : ClosedUpperHalfPlane → ℝ}
    (hg_meas : Measurable g) (hg_supp : HasCompactSupport g)
    (hg_bdd : ∃ B : ℝ, ∀ q, |g q| ≤ B) :
    Integrable (fun p : ℝ × ℝ ↦ u p.1 p.2 * extendClosedHalfPlane g p)
      (volume.restrict {p : ℝ × ℝ | 0 < p.2}) := by
  obtain ⟨B₀, hB₀⟩ := hg_bdd
  obtain ⟨R, T, hR, hT, hbox⟩ := exists_box_of_hasCompactSupport_closedUpperHalfPlane hg_supp
  obtain ⟨M, hM_nn, hM⟩ := hu.2 R T hR hT
  let box : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 T
  have hbox_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  have hbox_fin : ((volume : Measure (ℝ × ℝ)).restrict {p : ℝ × ℝ | 0 < p.2}) box < ∞ :=
    (Measure.restrict_apply_le _ box).trans_lt (volume_box_lt_top (-R) R 0 T)
  have h_ind : box.indicator (fun p : ℝ × ℝ ↦ u p.1 p.2 * extendClosedHalfPlane g p) =
      fun p : ℝ × ℝ ↦ u p.1 p.2 * extendClosedHalfPlane g p := by
    ext p; by_cases hp : p ∈ box
    · exact indicator_of_mem hp _
    · have h_or : p.1 ∉ Icc (-R) R ∨ p.2 ∉ Icc 0 T := by
        by_contra hnot; push Not at hnot; exact hp hnot
      simp [indicator_of_notMem hp, hbox p h_or]
  rw [← h_ind, integrable_indicator_iff hbox_meas]
  refine (integrableOn_const (C := M * max B₀ 0) hbox_fin.ne).mono'
    (hu.1.mul (measurable_extendClosedHalfPlane hg_meas)).aestronglyMeasurable.restrict ?_
  rw [ae_restrict_iff' hbox_meas]; refine Eventually.of_forall fun p hp ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hM p.1 hp.1 p.2 hp.2)
    (abs_extendClosedHalfPlane_le (le_max_right _ _) (fun q ↦ (hB₀ q).trans (le_max_left _ _)) p)
    (abs_nonneg _) hM_nn

private theorem iteratedIntegral_spacetimeFun_eq {u : ℝ → ℝ → ℝ}
    (hu : IsLocallyBoundedOnHalfPlane u) {g : ClosedUpperHalfPlane → ℝ}
    (hg_meas : Measurable g) (hg_supp : HasCompactSupport g)
    (hg_bdd : ∃ B : ℝ, ∀ q, |g q| ≤ B) :
    ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u x t * extendClosedHalfPlane g (x, t) =
      ∫ p in {p : ℝ × ℝ | 0 < p.2}, u p.1 p.2 * extendClosedHalfPlane g p := by
  have hset : {p : ℝ × ℝ | 0 < p.2} = (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := by ext ⟨x, t⟩; simp
  have hvol := Measure.volume_eq_prod ℝ ℝ
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ u p.1 p.2 * extendClosedHalfPlane g p)
      ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← hvol, ← hset]; exact integrable_spacetimeFun_mul_extend hu hg_meas hg_supp hg_bdd
  have hswap := setIntegral_prod_swap (univ : Set ℝ) (Ioi (0 : ℝ))
    (fun p : ℝ × ℝ ↦ u p.1 p.2 * extendClosedHalfPlane g p)
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have hint_swap : IntegrableOn
      (fun z : ℝ × ℝ ↦ u z.swap.1 z.swap.2 * extendClosedHalfPlane g z.swap)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := hint.swap
  rw [hset, hvol, ← hswap, setIntegral_prod _ hint_swap]
  congr 1 with t; rw [Measure.restrict_univ]; rfl

/-- Regular locally finite signed Radon measure on $\overline{\mathbb{R}_+^2}$ induced by a
locally bounded measurable spacetime density $u(x, t)$. -/
def radonOfSpacetimeFun (u : ℝ → ℝ → ℝ) (hu : IsLocallyBoundedOnHalfPlane u) :
    LocallyFiniteRadonMeasure ClosedUpperHalfPlane :=
  LocallyFiniteRadonMeasure.ofCompactSupBound
    { toFun := fun f ↦ ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u x t * extendClosedHalfPlane f (x, t)
      map_add' := by
        intro f₁ f₂
        rw [iteratedIntegral_spacetimeFun_eq hu (map_continuous (f₁ + f₂)).measurable
            (f₁ + f₂).hasCompactSupport (cc_bounded (f₁ + f₂)),
          iteratedIntegral_spacetimeFun_eq hu (map_continuous f₁).measurable
            f₁.hasCompactSupport (cc_bounded f₁),
          iteratedIntegral_spacetimeFun_eq hu (map_continuous f₂).measurable
            f₂.hasCompactSupport (cc_bounded f₂),
          ← integral_add
            (integrable_spacetimeFun_mul_extend hu (map_continuous f₁).measurable
              f₁.hasCompactSupport (cc_bounded f₁))
            (integrable_spacetimeFun_mul_extend hu (map_continuous f₂).measurable
              f₂.hasCompactSupport (cc_bounded f₂))]
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_); by_cases hp : 0 ≤ p.2
        · simp [extendClosedHalfPlane_of_nonneg _ hp, mul_add]
        · simp [extendClosedHalfPlane_of_neg _ (lt_of_not_ge hp)]
      map_smul' := by
        intro c f; rw [RingHom.id_apply, smul_eq_mul,
          iteratedIntegral_spacetimeFun_eq hu (map_continuous (c • f)).measurable
            (c • f).hasCompactSupport (cc_bounded (c • f)),
          iteratedIntegral_spacetimeFun_eq hu (map_continuous f).measurable
            f.hasCompactSupport (cc_bounded f), ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_); by_cases hp : 0 ≤ p.2
        · simp [extendClosedHalfPlane_of_nonneg _ hp, smul_eq_mul]; ring
        · simp [extendClosedHalfPlane_of_neg _ (lt_of_not_ge hp)] }
    (by
      intro K hK; refine supBound_of_setIntegral (volume.restrict {p : ℝ × ℝ | 0 < p.2}) ?_
      obtain ⟨R, T, hR, hT, hK_box⟩ := exists_box_of_compact_subtype hK
      obtain ⟨M, hM0, hM⟩ := hu.2 R T hR hT; let box : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 T
      refine ⟨box, measurableSet_Icc.prod measurableSet_Icc,
        (Measure.restrict_apply_le _ box).trans_lt (volume_box_lt_top (-R) R 0 T),
        M, hM0, fun f hfK ↦ ⟨fun p ↦ u p.1 p.2 * extendClosedHalfPlane (⇑f) p, ?_, ?_⟩⟩
      · change ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u x t * extendClosedHalfPlane (⇑f) (x, t) = _
        rw [iteratedIntegral_spacetimeFun_eq hu (map_continuous f).measurable
          f.hasCompactSupport (cc_bounded f)]
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_).symm
        by_cases hp2 : 0 ≤ p.2
        · have hf0 : f ⟨p, hp2⟩ = 0 := by
            by_contra hne; obtain ⟨hx, ht⟩ := hK_box ⟨p, hp2⟩ (hfK (subset_tsupport f hne))
            exact hp ⟨hx, ⟨hp2, ht⟩⟩
          rw [extendClosedHalfPlane_of_nonneg (⇑f) hp2, hf0, mul_zero]
        · rw [extendClosedHalfPlane_of_neg (⇑f) (lt_of_not_ge hp2), mul_zero]
      · intro p hp; rw [abs_mul]; exact mul_le_mul (hM p.1 hp.1 p.2 hp.2)
          (abs_extendClosedHalfPlane_le (norm_nonneg _)
            (fun q ↦ f.toBoundedContinuousFunction.norm_coe_le_norm q) p)
          (abs_nonneg _) hM0)
@[simp] theorem radonOfSpacetimeFun_apply (u : ℝ → ℝ → ℝ) (hu : IsLocallyBoundedOnHalfPlane u)
    (f : C_c(ClosedUpperHalfPlane, ℝ)) :
    radonOfSpacetimeFun u hu f =
      ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u x t * extendClosedHalfPlane f (x, t) :=
  LocallyFiniteRadonMeasure.ofCompactSupBound_apply _ _ f

private theorem isLocallyFiniteMeasure_spacetimeDensity {w : ℝ → ℝ → ℝ}
    (hw : IsLocallyBoundedOnHalfPlane w) :
    IsLocallyFiniteMeasure
      (((volume.restrict {p : ℝ × ℝ | 0 < p.2}).withDensity
        (fun p ↦ ENNReal.ofReal (w p.1 p.2))).map projClosedUpperHalfPlane) := by
  refine ⟨fun q ↦ ?_⟩; set R := |q.1.1| + 1; set T := q.1.2 + 1
  obtain ⟨M, _, hM⟩ := hw.2 R T (by positivity) (by have := q.2; positivity)
  let U : Set ClosedUpperHalfPlane := {r | r.1.1 ∈ Ioo (-R) R ∧ r.1.2 < T}
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)
  have hqU : q ∈ U := ⟨⟨by dsimp [R]; linarith [neg_abs_le q.1.1],
    by dsimp [R]; linarith [le_abs_self q.1.1]⟩, by dsimp [T]; linarith⟩
  refine ⟨U, hU_open.mem_nhds hqU, ?_⟩
  have hm := continuous_projClosedUpperHalfPlane.measurable
  rw [Measure.map_apply hm hU_open.measurableSet, withDensity_apply _ (hm hU_open.measurableSet)]
  let box : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 T
  have hsub : (projClosedUpperHalfPlane ⁻¹' U) ∩ {p : ℝ × ℝ | 0 < p.2} ⊆ box := by
    rintro ⟨x, t⟩ ⟨h1, h2 : 0 < t⟩
    have hU' : (⟨(x, t), h2.le⟩ : ClosedUpperHalfPlane) ∈ U := by
      have hp : projClosedUpperHalfPlane (x, t) ∈ U := h1
      rwa [projClosedUpperHalfPlane_of_nonneg (p := (x, t)) h2.le] at hp
    exact ⟨Ioo_subset_Icc_self hU'.1, ⟨h2.le, hU'.2.le⟩⟩
  calc
    ∫⁻ p in projClosedUpperHalfPlane ⁻¹' U, ENNReal.ofReal (w p.1 p.2)
        ∂volume.restrict {p : ℝ × ℝ | 0 < p.2}
      = ∫⁻ p in (projClosedUpperHalfPlane ⁻¹' U) ∩ {p : ℝ × ℝ | 0 < p.2},
          ENNReal.ofReal (w p.1 p.2) := by rw [Measure.restrict_restrict (hm hU_open.measurableSet)]
    _ ≤ ∫⁻ p in box, ENNReal.ofReal (w p.1 p.2) := lintegral_mono_set hsub
    _ ≤ ∫⁻ _ in box, ENNReal.ofReal M := setLIntegral_mono'
        (measurableSet_Icc.prod measurableSet_Icc) fun p hp ↦
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM p.1 hp.1 p.2 hp.2))
    _ = ENNReal.ofReal M * volume box := by rw [setLIntegral_const, mul_comm]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_box_lt_top (-R) R 0 T)

/-- Borel-integral formula for `radonOfSpacetimeFun`: for every Borel-measurable bounded compactly
supported function $g$ on $\overline{\mathbb{R}_+^2}$, its Borel integral equals the iterated
Lebesgue integral over $t > 0$ and $x \in \mathbb{R}$. -/
theorem borelIntegral_radonOfSpacetimeFun (u : ℝ → ℝ → ℝ) (hu : IsLocallyBoundedOnHalfPlane u)
    {g : ClosedUpperHalfPlane → ℝ} (hg_meas : Measurable g) (hg_supp : HasCompactSupport g)
    (hg_bdd : ∃ B : ℝ, ∀ q, |g q| ≤ B) :
    (radonOfSpacetimeFun u hu).borelIntegral g =
      ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u x t * extendClosedHalfPlane g (x, t) := by
  let up : ℝ → ℝ → ℝ := fun x t ↦ max (u x t) 0
  let un : ℝ → ℝ → ℝ := fun x t ↦ max (-u x t) 0
  have hup : IsLocallyBoundedOnHalfPlane up := ⟨hu.1.max measurable_const, fun R T hR hT ↦ by
    obtain ⟨M, hM0, hM⟩ := hu.2 R T hR hT; refine ⟨M, hM0, fun x hx t ht ↦ ?_⟩
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le ((le_abs_self _).trans (hM x hx t ht)) hM0⟩
  have hun : IsLocallyBoundedOnHalfPlane un := ⟨hu.1.neg.max measurable_const, fun R T hR hT ↦ by
    obtain ⟨M, hM0, hM⟩ := hu.2 R T hR hT; refine ⟨M, hM0, fun x hx t ht ↦ ?_⟩
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le ((neg_le_abs _).trans (hM x hx t ht)) hM0⟩
  let μ₀ := (volume : Measure (ℝ × ℝ)).restrict {p : ℝ × ℝ | 0 < p.2}
  let ν₁ := (μ₀.withDensity (fun p ↦ ENNReal.ofReal (up p.1 p.2))).map projClosedUpperHalfPlane
  let ν₂ := (μ₀.withDensity (fun p ↦ ENNReal.ofReal (un p.1 p.2))).map projClosedUpperHalfPlane
  have : IsLocallyFiniteMeasure ν₁ := isLocallyFiniteMeasure_spacetimeDensity hup
  have : IsLocallyFiniteMeasure ν₂ := isLocallyFiniteMeasure_spacetimeDensity hun
  have hm := continuous_projClosedUpperHalfPlane.measurable
  have h_eval {h : ClosedUpperHalfPlane → ℝ} (hh_m : Measurable h) (hh_s : HasCompactSupport h)
      (hh_b : ∃ B : ℝ, ∀ q, |h q| ≤ B) : ∫ q, h q ∂ν₁ - ∫ q, h q ∂ν₂ =
        ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u x t * extendClosedHalfPlane h (x, t) := by
    have hwd {w : ℝ → ℝ → ℝ} (hw : Measurable (uncurry w)) (hnn : ∀ p : ℝ × ℝ, 0 ≤ w p.1 p.2) :
        ∫ p, h (projClosedUpperHalfPlane p) ∂(μ₀.withDensity (fun p ↦ ENNReal.ofReal (w p.1 p.2))) =
          ∫ p, w p.1 p.2 * extendClosedHalfPlane h p ∂μ₀ := by
      rw [integral_withDensity_eq_integral_toReal_smul
        (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (w p.1 p.2)) hw.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_restrict_iff'
        (isOpen_lt continuous_const continuous_snd).measurableSet |>.2
        (Eventually.of_forall fun p (hp : 0 < p.2) ↦ ?_))
      dsimp only
      rw [ENNReal.toReal_ofReal (hnn p), smul_eq_mul, projClosedUpperHalfPlane_of_nonneg hp.le,
        extendClosedHalfPlane_of_nonneg h hp.le]
    rw [integral_map hm.aemeasurable hh_m.aestronglyMeasurable,
      integral_map hm.aemeasurable hh_m.aestronglyMeasurable,
      hwd hup.1 (fun _ ↦ le_max_right _ _), hwd hun.1 (fun _ ↦ le_max_right _ _),
      ← integral_sub (integrable_spacetimeFun_mul_extend hup hh_m hh_s hh_b)
        (integrable_spacetimeFun_mul_extend hun hh_m hh_s hh_b),
      iteratedIntegral_spacetimeFun_eq hu hh_m hh_s hh_b]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp [up, un]; rcases le_total 0 (u p.1 p.2) with h0 | h0
    · simp [max_eq_left h0, max_eq_right (neg_nonpos.2 h0)]
    · simp [max_eq_right h0, max_eq_left (neg_nonneg.2 h0)]
  rw [(radonOfSpacetimeFun u hu).borelIntegral_eq_of_representing_measures ν₁ ν₂
    (fun f ↦ (radonOfSpacetimeFun_apply u hu f).trans
      (h_eval (map_continuous f).measurable f.hasCompactSupport (cc_bounded f)).symm)
    hg_meas hg_supp hg_bdd]
  exact h_eval hg_meas hg_supp hg_bdd

/-- Local boundedness condition for a weighted curve Dirac measure supported on
$\{(\gamma(t), t) : t \in I\} \subseteq \overline{\mathbb{R}_+^2}$. -/
@[expose] def IsLocallyBoundedCurveWeight (I : Set ℝ) (γ α : ℝ → ℝ) : Prop :=
  MeasurableSet I ∧ I ⊆ Ici 0 ∧ Measurable γ ∧ Measurable α ∧
    ∀ T : ℝ, 0 ≤ T → ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ I ∩ Icc 0 T, |α t| ≤ M

private theorem integrable_curveWeight_mul_extend {I : Set ℝ} {γ α : ℝ → ℝ}
    (h : IsLocallyBoundedCurveWeight I γ α) {g : ClosedUpperHalfPlane → ℝ}
    (hg_meas : Measurable g) (hg_supp : HasCompactSupport g)
    (hg_bdd : ∃ B : ℝ, ∀ q, |g q| ≤ B) :
    IntegrableOn (fun t : ℝ ↦ α t * extendClosedHalfPlane g (γ t, t)) I := by
  obtain ⟨B₀, hB₀⟩ := hg_bdd
  obtain ⟨_, T, _, hT, hbox⟩ := exists_box_of_hasCompactSupport_closedUpperHalfPlane hg_supp
  obtain ⟨M, hM0, hM⟩ := h.2.2.2.2 T hT
  have h_ind : (Icc 0 T).indicator (fun t : ℝ ↦ α t * extendClosedHalfPlane g (γ t, t)) =
      fun t : ℝ ↦ α t * extendClosedHalfPlane g (γ t, t) := by
    ext t; by_cases ht : t ∈ Icc 0 T
    · exact indicator_of_mem ht _
    · rw [indicator_of_notMem ht, hbox (γ t, t) (Or.inr ht), mul_zero]
  rw [IntegrableOn, ← h_ind, integrable_indicator_iff measurableSet_Icc]
  have hfin : ((volume : Measure ℝ).restrict I) (Icc 0 T) < ∞ :=
    (Measure.restrict_apply_le I (Icc 0 T)).trans_lt (isCompact_Icc.measure_lt_top (μ := volume))
  refine (integrableOn_const (C := M * max B₀ 0) hfin.ne).mono'
    (h.2.2.2.1.mul ((measurable_extendClosedHalfPlane hg_meas).comp
      (h.2.2.1.prodMk measurable_id))).aestronglyMeasurable.restrict ?_
  rw [Measure.restrict_restrict measurableSet_Icc, ae_restrict_iff' (measurableSet_Icc.inter h.1)]
  refine Eventually.of_forall fun t ht ↦ ?_; rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hM t ⟨ht.2, ht.1⟩) (abs_extendClosedHalfPlane_le (le_max_right _ _)
    (fun q ↦ (hB₀ q).trans (le_max_left _ _)) (γ t, t)) (abs_nonneg _) hM0

/-- Weighted curve Dirac Radon measure on $\overline{\mathbb{R}_+^2}$ sending $f \in C_c$ to
$\int_{t \in I} \alpha(t) f(\gamma(t), t)\,dt$. -/
def radonOfSpacetimeCurve (I : Set ℝ) (γ α : ℝ → ℝ) (h : IsLocallyBoundedCurveWeight I γ α) :
    LocallyFiniteRadonMeasure ClosedUpperHalfPlane :=
  LocallyFiniteRadonMeasure.ofCompactSupBound
    { toFun := fun f ↦ ∫ t in I, α t * extendClosedHalfPlane f (γ t, t)
      map_add' := by
        intro f₁ f₂; rw [← integral_add
          (integrable_curveWeight_mul_extend h (map_continuous f₁).measurable
            f₁.hasCompactSupport (cc_bounded f₁))
          (integrable_curveWeight_mul_extend h (map_continuous f₂).measurable
            f₂.hasCompactSupport (cc_bounded f₂))]
        refine setIntegral_congr_fun h.1 fun t ht ↦ ?_; have ht0 : 0 ≤ (γ t, t).2 := h.2.1 ht
        rw [extendClosedHalfPlane_of_nonneg (⇑(f₁ + f₂)) ht0,
          extendClosedHalfPlane_of_nonneg (⇑f₁) ht0, extendClosedHalfPlane_of_nonneg (⇑f₂) ht0]
        simp [mul_add]
      map_smul' := by
        intro c f; rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine setIntegral_congr_fun h.1 fun t ht ↦ ?_; have ht0 : 0 ≤ (γ t, t).2 := h.2.1 ht
        rw [extendClosedHalfPlane_of_nonneg (⇑(c • f)) ht0,
          extendClosedHalfPlane_of_nonneg (⇑f) ht0]
        simp only [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul]; ring }
    (by
      intro K hK; refine supBound_of_setIntegral ((volume : Measure ℝ).restrict I) ?_
      obtain ⟨_, T, _, hT, hK_box⟩ := exists_box_of_compact_subtype hK
      obtain ⟨M, hM0, hM⟩ := h.2.2.2.2 T hT
      refine ⟨I ∩ Icc 0 T, h.1.inter measurableSet_Icc,
        (Measure.restrict_apply_le I _).trans_lt
          ((measure_mono inter_subset_right).trans_lt isCompact_Icc.measure_lt_top),
        M, hM0, fun f hfK ↦ ⟨fun t ↦ α t * extendClosedHalfPlane (⇑f) (γ t, t), ?_, ?_⟩⟩
      · change ∫ t in I, α t * extendClosedHalfPlane (⇑f) (γ t, t) = _
        rw [Measure.restrict_restrict (h.1.inter measurableSet_Icc)]
        have hinter : (I ∩ Icc 0 T) ∩ I = Icc 0 T ∩ I := by ext t; simp [and_comm, and_left_comm]
        rw [hinter, ← Measure.restrict_restrict measurableSet_Icc]
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
        by_cases ht0 : 0 ≤ t
        · have hf0 : f ⟨(γ t, t), ht0⟩ = 0 := by
            by_contra hne
            exact ht ⟨ht0, (hK_box ⟨(γ t, t), ht0⟩ (hfK (subset_tsupport f hne))).2⟩
          have ht0' : 0 ≤ (γ t, t).2 := ht0
          rw [extendClosedHalfPlane_of_nonneg (⇑f) ht0', hf0, mul_zero]
        · rw [extendClosedHalfPlane_of_neg (⇑f) (lt_of_not_ge ht0), mul_zero]
      · intro t ht; rw [abs_mul]; exact mul_le_mul (hM t ht)
          (abs_extendClosedHalfPlane_le (norm_nonneg _)
            (fun q ↦ f.toBoundedContinuousFunction.norm_coe_le_norm q) (γ t, t))
          (abs_nonneg _) hM0)
@[simp] theorem radonOfSpacetimeCurve_apply (I : Set ℝ) (γ α : ℝ → ℝ)
    (h : IsLocallyBoundedCurveWeight I γ α) (f : C_c(ClosedUpperHalfPlane, ℝ)) :
    radonOfSpacetimeCurve I γ α h f = ∫ t in I, α t * extendClosedHalfPlane f (γ t, t) :=
  LocallyFiniteRadonMeasure.ofCompactSupBound_apply _ _ f

private def curveMapToHalfPlane (γ : ℝ → ℝ) (t : ℝ) : ClosedUpperHalfPlane :=
  projClosedUpperHalfPlane (γ t, t)
private theorem measurable_curveMapToHalfPlane {γ : ℝ → ℝ} (hγ : Measurable γ) :
    Measurable (curveMapToHalfPlane γ) :=
  continuous_projClosedUpperHalfPlane.measurable.comp (hγ.prodMk measurable_id)

private theorem isLocallyFiniteMeasure_curveDensity {I : Set ℝ} {γ w : ℝ → ℝ}
    (h : IsLocallyBoundedCurveWeight I γ w) :
    IsLocallyFiniteMeasure
      (((volume.restrict I).withDensity (fun t ↦ ENNReal.ofReal (w t))).map
        (curveMapToHalfPlane γ)) := by
  refine ⟨fun q ↦ ?_⟩; set T := q.1.2 + 1
  obtain ⟨M, _, hM⟩ := h.2.2.2.2 T (by have := q.2; positivity)
  let U : Set ClosedUpperHalfPlane := {r | r.1.2 < T}
  have hU_open : IsOpen U := isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const
  refine ⟨U, hU_open.mem_nhds (by dsimp [U, T]; linarith), ?_⟩
  have hm := measurable_curveMapToHalfPlane h.2.2.1
  rw [Measure.map_apply hm hU_open.measurableSet, withDensity_apply _ (hm hU_open.measurableSet)]
  have hsub : (curveMapToHalfPlane γ ⁻¹' U) ∩ I ⊆ I ∩ Icc 0 T := by
    intro t ⟨htU, htI⟩; have ht0 : 0 ≤ t := h.2.1 htI
    have hU' : (⟨(γ t, t), ht0⟩ : ClosedUpperHalfPlane) ∈ U := by
      have hp : curveMapToHalfPlane γ t ∈ U := htU
      rwa [curveMapToHalfPlane, projClosedUpperHalfPlane_of_nonneg (p := (γ t, t)) ht0] at hp
    exact ⟨htI, ⟨ht0, hU'.le⟩⟩
  calc
    ∫⁻ t in curveMapToHalfPlane γ ⁻¹' U, ENNReal.ofReal (w t) ∂volume.restrict I
      = ∫⁻ t in (curveMapToHalfPlane γ ⁻¹' U) ∩ I, ENNReal.ofReal (w t) := by
        rw [Measure.restrict_restrict (hm hU_open.measurableSet)]
    _ ≤ ∫⁻ t in I ∩ Icc 0 T, ENNReal.ofReal (w t) := lintegral_mono_set hsub
    _ ≤ ∫⁻ _ in I ∩ Icc 0 T, ENNReal.ofReal M := setLIntegral_mono'
        (h.1.inter measurableSet_Icc) fun t ht ↦
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM t ht))
    _ = ENNReal.ofReal M * volume (I ∩ Icc 0 T) := by rw [setLIntegral_const, mul_comm]
    _ ≤ ENNReal.ofReal M * volume (Icc 0 T) := by gcongr; exact inter_subset_right
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top isCompact_Icc.measure_lt_top

/-- Borel-integral formula for `radonOfSpacetimeCurve`: for every Borel-measurable bounded
compactly supported function $g$ on $\overline{\mathbb{R}_+^2}$, its Borel integral equals
$\int_{t \in I} \alpha(t) g(\gamma(t), t)\,dt$. -/
theorem borelIntegral_radonOfSpacetimeCurve (I : Set ℝ) (γ α : ℝ → ℝ)
    (h : IsLocallyBoundedCurveWeight I γ α)
    {g : ClosedUpperHalfPlane → ℝ} (hg_meas : Measurable g) (hg_supp : HasCompactSupport g)
    (hg_bdd : ∃ B : ℝ, ∀ q, |g q| ≤ B) :
    (radonOfSpacetimeCurve I γ α h).borelIntegral g =
      ∫ t in I, α t * extendClosedHalfPlane g (γ t, t) := by
  let αp : ℝ → ℝ := fun t ↦ max (α t) 0
  let αn : ℝ → ℝ := fun t ↦ max (-α t) 0
  have hαp : IsLocallyBoundedCurveWeight I γ αp :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.max measurable_const, fun T hT ↦ by
      obtain ⟨M, hM0, hM⟩ := h.2.2.2.2 T hT; refine ⟨M, hM0, fun t ht ↦ ?_⟩
      rw [abs_of_nonneg (le_max_right _ _)]; exact max_le ((le_abs_self _).trans (hM t ht)) hM0⟩
  have hαn : IsLocallyBoundedCurveWeight I γ αn :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.neg.max measurable_const, fun T hT ↦ by
      obtain ⟨M, hM0, hM⟩ := h.2.2.2.2 T hT; refine ⟨M, hM0, fun t ht ↦ ?_⟩
      rw [abs_of_nonneg (le_max_right _ _)]; exact max_le ((neg_le_abs _).trans (hM t ht)) hM0⟩
  let μ₀ := (volume : Measure ℝ).restrict I
  let ν₁ := (μ₀.withDensity (fun t ↦ ENNReal.ofReal (αp t))).map (curveMapToHalfPlane γ)
  let ν₂ := (μ₀.withDensity (fun t ↦ ENNReal.ofReal (αn t))).map (curveMapToHalfPlane γ)
  have : IsLocallyFiniteMeasure ν₁ := isLocallyFiniteMeasure_curveDensity hαp
  have : IsLocallyFiniteMeasure ν₂ := isLocallyFiniteMeasure_curveDensity hαn
  have hm := measurable_curveMapToHalfPlane h.2.2.1
  have h_eval {k : ClosedUpperHalfPlane → ℝ} (hk_m : Measurable k) (hk_s : HasCompactSupport k)
      (hk_b : ∃ B : ℝ, ∀ q, |k q| ≤ B) : ∫ q, k q ∂ν₁ - ∫ q, k q ∂ν₂ =
        ∫ t in I, α t * extendClosedHalfPlane k (γ t, t) := by
    have hwd {w : ℝ → ℝ} (hw : Measurable w) (hnn : ∀ t, 0 ≤ w t) :
        ∫ t, k (curveMapToHalfPlane γ t) ∂(μ₀.withDensity (fun t ↦ ENNReal.ofReal (w t))) =
          ∫ t in I, w t * extendClosedHalfPlane k (γ t, t) := by
      rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_restrict_iff' h.1 |>.2 (Eventually.of_forall fun t htI ↦ ?_))
      have ht0 : 0 ≤ (γ t, t).2 := h.2.1 htI
      dsimp only
      rw [ENNReal.toReal_ofReal (hnn t), smul_eq_mul, curveMapToHalfPlane,
        projClosedUpperHalfPlane_of_nonneg ht0, extendClosedHalfPlane_of_nonneg k ht0]
    rw [integral_map hm.aemeasurable hk_m.aestronglyMeasurable,
      integral_map hm.aemeasurable hk_m.aestronglyMeasurable,
      hwd hαp.2.2.2.1 (fun _ ↦ le_max_right _ _), hwd hαn.2.2.2.1 (fun _ ↦ le_max_right _ _),
      ← integral_sub (integrable_curveWeight_mul_extend hαp hk_m hk_s hk_b)
        (integrable_curveWeight_mul_extend hαn hk_m hk_s hk_b)]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp [αp, αn]; rcases le_total 0 (α t) with h0 | h0
    · simp [max_eq_left h0, max_eq_right (neg_nonpos.2 h0)]
    · simp [max_eq_right h0, max_eq_left (neg_nonneg.2 h0)]
  rw [(radonOfSpacetimeCurve I γ α h).borelIntegral_eq_of_representing_measures ν₁ ν₂
    (fun f ↦ (radonOfSpacetimeCurve_apply I γ α h f).trans
      (h_eval (map_continuous f).measurable f.hasCompactSupport (cc_bounded f)).symm)
    hg_meas hg_supp hg_bdd]
  exact h_eval hg_meas hg_supp hg_bdd

/-! ### 3. Split-Delta Spaces $\mathcal{C}_\Gamma$, $\mathcal{M}_\Gamma$, and $m(D)$ -/

/-- A finite open partition $\{\Omega_i\}_{i=1}^n$ of $\mathbb{R}_+^2$ whose closures cover
$\overline{\mathbb{R}_+^2}$. -/
def IsHalfPlanePartition {n : ℕ} (Ω : Fin n → Set (ℝ × ℝ)) : Prop :=
  (∀ i, IsOpen (Ω i) ∧ (Ω i).Nonempty ∧ Ω i ⊆ {p | 0 < p.2}) ∧
    Pairwise (Disjoint on Ω) ∧ (⋃ i, closure (Ω i)) = {p | 0 ≤ p.2}

/-- Subspace carrier for a closed spacetime subregion $S \subseteq \mathbb{R}^2$. -/
abbrev ClosedSubregion (S : Set (ℝ × ℝ)) : Type := {p : ℝ × ℝ // p ∈ S}
/-- Product space $\mathcal{C}_\Gamma = \prod_{i=1}^n \mathcal{C}(\overline{\Omega_i})$. -/
abbrev SplitContinuousSpace {n : ℕ} (Ω : Fin n → Set (ℝ × ℝ)) : Type :=
  ∀ i : Fin n, BoundedContinuousFunction (ClosedSubregion (closure (Ω i))) ℝ
/-- Product space $\mathcal{M}_\Gamma = \prod_{i=1}^n \mathcal{M}(\overline{\Omega_i})$. -/
abbrev SplitMeasureSpace {n : ℕ} (Ω : Fin n → Set (ℝ × ℝ)) : Type :=
  ∀ i : Fin n, LocallyFiniteRadonMeasure (ClosedSubregion (closure (Ω i)))

/-- Product $G \cdot D \in \mathcal{M}_{\mathrm{loc}}(X)$ of $G \in \mathcal{C}_b(X)$ with $D$. -/
@[expose] def mulBoundedContinuous {X : Type*} [TopologicalSpace X] (G : X →ᵇ ℝ)
    (D : LocallyFiniteRadonMeasure X) : LocallyFiniteRadonMeasure X where
  toLinearMap :=
    { toFun := fun f ↦ D (G.toContinuousMap • f)
      map_add' := by
        intro f₁ f₂; have h_eq : G.toContinuousMap • (f₁ + f₂) =
            G.toContinuousMap • f₁ + G.toContinuousMap • f₂ := by
          ext x; simp [CompactlySupportedContinuousMap.smulc_apply, smul_eq_mul, mul_add]
        rw [h_eq, map_add]
      map_smul' := by
        intro c f; have h_eq : G.toContinuousMap • (c • f) = c • (G.toContinuousMap • f) := by
          ext x; simp [CompactlySupportedContinuousMap.smulc_apply,
            CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, mul_left_comm]
        rw [RingHom.id_apply, h_eq, map_smul] }
  bddAbove_image_Icc' := by
    intro f; let f_pos : C_c(X, ℝ) := f ⊔ 0; let M_c : C(X, ℝ) := ContinuousMap.const X ‖G‖
    obtain ⟨C, hC⟩ := D.bddAbove_image_Icc' ((2 * ‖G‖) • f_pos)
    refine ⟨C - D (M_c • f_pos), ?_⟩; rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
    have h_mem : G.toContinuousMap • g + M_c • f_pos ∈ Icc 0 ((2 * ‖G‖) • f_pos) :=
      ⟨fun x ↦ by
        change 0 ≤ G x * g x + ‖G‖ * max (f x) 0
        linarith [mul_le_mul_of_nonneg_right (neg_le_of_abs_le (G.norm_coe_le_norm x)) (hg0 x),
          mul_le_mul_of_nonneg_left ((hgf x).trans (le_max_left (f x) 0)) (norm_nonneg G)],
       fun x ↦ by
        change G x * g x + ‖G‖ * max (f x) 0 ≤ 2 * ‖G‖ * max (f x) 0
        linarith [mul_le_mul_of_nonneg_right ((le_abs_self _).trans (G.norm_coe_le_norm x)) (hg0 x),
          mul_le_mul_of_nonneg_left ((hgf x).trans (le_max_left (f x) 0)) (norm_nonneg G)]⟩
    have hbound : D (G.toContinuousMap • g + M_c • f_pos) ≤ C := hC ⟨_, h_mem, rfl⟩
    rw [map_add] at hbound; change D (G.toContinuousMap • g) ≤ C - D (M_c • f_pos); linarith
@[simp] theorem mulBoundedContinuous_apply {X : Type*} [TopologicalSpace X] (G : X →ᵇ ℝ)
    (D : LocallyFiniteRadonMeasure X) (f : C_c(X, ℝ)) :
    mulBoundedContinuous G D f = D (G.toContinuousMap • f) := rfl

/-- Componentwise product $G \cdot D = (G_1 D_1, \dots, G_n D_n)$. -/
@[expose] def splitMul {n : ℕ} {Ω : Fin n → Set (ℝ × ℝ)} (G : SplitContinuousSpace Ω)
    (D : SplitMeasureSpace Ω) : SplitMeasureSpace Ω := fun i ↦ mulBoundedContinuous (G i) (D i)
@[simp] theorem splitMul_apply {n : ℕ} {Ω : Fin n → Set (ℝ × ℝ)} (G : SplitContinuousSpace Ω)
    (D : SplitMeasureSpace Ω) (i : Fin n) (f : C_c(ClosedSubregion (closure (Ω i)), ℝ)) :
    splitMul G D i f = D i ((G i).toContinuousMap • f) := rfl

/-- Proper inclusion map from a closed subregion $S \subseteq \overline{\mathbb{R}_+^2}$ into
$\overline{\mathbb{R}_+^2}$ as a cocompact continuous map. -/
@[expose] def closedSubregionInclusion {S : Set (ℝ × ℝ)} (hS_closed : IsClosed S)
    (hS_sub : S ⊆ {p : ℝ × ℝ | 0 ≤ p.2}) :
    CocompactMap (ClosedSubregion S) ClosedUpperHalfPlane where
  toFun q := ⟨q.1, hS_sub q.2⟩
  continuous_toFun := by exact Continuous.subtype_mk continuous_subtype_val _
  cocompact_tendsto' := by
    refine CocompactMap.tendsto_of_forall_preimage fun K hK ↦ ?_
    have h_pre : (fun q : ClosedSubregion S ↦ (⟨q.1, hS_sub q.2⟩ : ClosedUpperHalfPlane)) ⁻¹' K =
        (Subtype.val : ClosedSubregion S → ℝ × ℝ) ⁻¹'
          ((Subtype.val : ClosedUpperHalfPlane → ℝ × ℝ) '' K) := by
      ext q; refine ⟨fun hq ↦ ⟨⟨q.1, hS_sub q.2⟩, hq, rfl⟩, ?_⟩; rintro ⟨r, hrK, hreq⟩
      have hqr : (⟨q.1, hS_sub q.2⟩ : ClosedUpperHalfPlane) = r := Subtype.ext hreq.symm
      change (⟨q.1, hS_sub q.2⟩ : ClosedUpperHalfPlane) ∈ K; rwa [hqr]
    rw [h_pre]
    exact hS_closed.isClosedEmbedding_subtypeVal.isCompact_preimage
      (hK.image continuous_subtype_val)
@[simp] theorem closedSubregionInclusion_apply {S : Set (ℝ × ℝ)} (hS_closed : IsClosed S)
    (hS_sub : S ⊆ {p : ℝ × ℝ | 0 ≤ p.2}) (q : ClosedSubregion S) :
    closedSubregionInclusion hS_closed hS_sub q = ⟨q.1, hS_sub q.2⟩ := rfl
theorem closure_subset_closedUpperHalfPlane {A : Set (ℝ × ℝ)}
    (hA : A ⊆ {p : ℝ × ℝ | 0 ≤ p.2}) : closure A ⊆ {p : ℝ × ℝ | 0 ≤ p.2} :=
  isClosed_closedUpperHalfPlaneSet.closure_subset_iff.2 hA

/-- Pushforward of a Radon measure on $\overline{\Omega}$ to $\overline{\mathbb{R}_+^2}$. -/
def pushforwardSubregionMeasure {A : Set (ℝ × ℝ)} (hA : A ⊆ {p : ℝ × ℝ | 0 ≤ p.2}) :
    LocallyFiniteRadonMeasure (ClosedSubregion (closure A)) →ₗ[ℝ]
      LocallyFiniteRadonMeasure ClosedUpperHalfPlane :=
  LocallyFiniteRadonMeasure.mapLinearMap
    (closedSubregionInclusion isClosed_closure (closure_subset_closedUpperHalfPlane hA))
@[simp] theorem pushforwardSubregionMeasure_apply {A : Set (ℝ × ℝ)} (hA : A ⊆ {p : ℝ × ℝ | 0 ≤ p.2})
    (D : LocallyFiniteRadonMeasure (ClosedSubregion (closure A)))
    (f : C_c(ClosedUpperHalfPlane, ℝ)) :
    pushforwardSubregionMeasure hA D f = D (f.comp (closedSubregionInclusion isClosed_closure
      (closure_subset_closedUpperHalfPlane hA))) := by
  rw [pushforwardSubregionMeasure, LocallyFiniteRadonMeasure.mapLinearMap_apply,
    LocallyFiniteRadonMeasure.map_apply]

/-- Total-sum mapping $m : \mathcal{M}_\Gamma \to
\mathcal{M}_{\mathrm{loc}}(\overline{\mathbb{R}_+^2})$ given by $m(D) = \sum_{i=1}^n D_i$. -/
def splitSum {n : ℕ} {Ω : Fin n → Set (ℝ × ℝ)} (hΩ : ∀ i, Ω i ⊆ {p : ℝ × ℝ | 0 ≤ p.2}) :
    SplitMeasureSpace Ω →ₗ[ℝ] LocallyFiniteRadonMeasure ClosedUpperHalfPlane where
  toFun D := ∑ i : Fin n, pushforwardSubregionMeasure (hΩ i) (D i)
  map_add' := by intro _ _; simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' := by intro _ _; simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
@[simp] theorem splitSum_apply {n : ℕ} {Ω : Fin n → Set (ℝ × ℝ)}
    (hΩ : ∀ i, Ω i ⊆ {p : ℝ × ℝ | 0 ≤ p.2})
    (D : SplitMeasureSpace Ω) (f : C_c(ClosedUpperHalfPlane, ℝ)) :
    splitSum hΩ D f = ∑ i : Fin n, pushforwardSubregionMeasure (hΩ i) (D i) f :=
  LocallyFiniteRadonMeasure.sum_apply Finset.univ _ f

/-! #### Two-Sided Curve Splitting Across $x = \Upsilon(t)$ -/

/-- Left open subregion $\Omega_1 = \{(x, t) \in \mathbb{R}_+^2 : x < \Upsilon(t)\}$. -/
@[expose] def curveLeftSubregion (Υ : ℝ → ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.1 < Υ p.2}
/-- Right open subregion $\Omega_2 = \{(x, t) \in \mathbb{R}_+^2 : \Upsilon(t) < x\}$. -/
@[expose] def curveRightSubregion (Υ : ℝ → ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ Υ p.2 < p.1}
/-- Explicit 2-element partition family for a curve $x = \Upsilon(t)$. -/
@[expose] def curvePartition (Υ : ℝ → ℝ) : Fin 2 → Set (ℝ × ℝ)
  | 0 => curveLeftSubregion Υ
  | 1 => curveRightSubregion Υ
@[simp] theorem curvePartition_zero (Υ : ℝ → ℝ) : curvePartition Υ 0 = curveLeftSubregion Υ := rfl
@[simp] theorem curvePartition_one (Υ : ℝ → ℝ) : curvePartition Υ 1 = curveRightSubregion Υ := rfl

private theorem mem_closure_curveSide {Υ : ℝ → ℝ} (hΥ : Continuous Υ) {s : ℝ} (hs : 0 < |s|)
    {P : ℝ → ℝ → Prop} (hP : ∀ x y, s * (y - x) > 0 → P x y)
    {p : ℝ × ℝ} (ht : 0 ≤ p.2) (hx : 0 ≤ s * (Υ p.2 - p.1)) :
    p ∈ closure {q : ℝ × ℝ | 0 < q.2 ∧ P q.1 (Υ q.2)} := by
  rw [Metric.mem_closure_iff]; intro ε hε
  let η₁ := ε / (3 * |s|); have hη₁ : 0 < η₁ := div_pos hε (mul_pos (by norm_num) hs)
  let x₀ := p.1 - s * η₁
  have hdiff : 0 < s * (Υ p.2 - x₀) := by
    have : s * (Υ p.2 - x₀) = s * (Υ p.2 - p.1) + s ^ 2 * η₁ := by dsimp [x₀]; ring
    rw [this]; exact add_pos_of_nonneg_of_pos hx (mul_pos (sq_pos_of_ne_zero (abs_pos.1 hs)) hη₁)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hΥ.continuousAt
    ((s * (Υ p.2 - x₀)) / (2 * |s|)) (div_pos hdiff (mul_pos two_pos hs))
  let τ := min (ε / 3) (δ / 2); have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  refine ⟨(x₀, p.2 + τ), ⟨by linarith, hP _ _ ?_⟩, ?_⟩
  · have hdist : dist (p.2 + τ) p.2 < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hτ]
      exact (min_le_right _ _).trans_lt (by linarith)
    have hval := hδ hdist; rw [Real.dist_eq] at hval
    have habs : |s * (Υ (p.2 + τ) - Υ p.2)| < (s * (Υ p.2 - x₀)) / 2 := by
      rw [abs_mul]; calc
        |s| * |Υ (p.2 + τ) - Υ p.2| < |s| * ((s * (Υ p.2 - x₀)) / (2 * |s|)) :=
          mul_lt_mul_of_pos_left hval hs
        _ = (s * (Υ p.2 - x₀)) / 2 := by field_simp [ne_of_gt hs]
    have hlo := (abs_lt.1 habs).1
    linarith [show s * (Υ (p.2 + τ) - x₀) = s * (Υ p.2 - x₀) + s * (Υ (p.2 + τ) - Υ p.2) by ring]
  · rw [Prod.dist_eq]; refine max_lt ?_ ?_
    · change dist p.1 x₀ < ε
      rw [Real.dist_eq, show p.1 - x₀ = s * η₁ by dsimp [x₀]; ring, abs_mul, abs_of_pos hη₁]
      dsimp [η₁]; field_simp [ne_of_gt hs]; linarith
    · change dist p.2 (p.2 + τ) < ε
      rw [dist_comm, Real.dist_eq, add_sub_cancel_left, abs_of_pos hτ]
      exact (min_le_left _ _).trans_lt (by linarith)

theorem mem_closure_curveLeftSubregion (Υ : ℝ → ℝ) (hΥ : Continuous Υ)
    {p : ℝ × ℝ} (ht : 0 ≤ p.2) (hx : p.1 ≤ Υ p.2) : p ∈ closure (curveLeftSubregion Υ) :=
  mem_closure_curveSide hΥ (s := 1) (by norm_num) (P := (· < ·))
    (fun _ _ h ↦ by linarith) ht (by linarith)
theorem mem_closure_curveRightSubregion (Υ : ℝ → ℝ) (hΥ : Continuous Υ)
    {p : ℝ × ℝ} (ht : 0 ≤ p.2) (hx : Υ p.2 ≤ p.1) : p ∈ closure (curveRightSubregion Υ) :=
  mem_closure_curveSide hΥ (s := -1) (by norm_num) (P := fun x y ↦ y < x)
    (fun _ _ h ↦ by linarith) ht (by linarith)

/-- Every point $(\Upsilon(t), t)$ with $t \ge 0$ lies in $\overline{\Omega_1} \cap
\overline{\Omega_2}$ for a continuous curve $x = \Upsilon(t)$. -/
theorem curveGraph_subset_closure_inter (Υ : ℝ → ℝ) (hΥ : Continuous Υ) :
    {p : ℝ × ℝ | ∃ t : ℝ, 0 ≤ t ∧ p = (Υ t, t)} ⊆
      closure (curveLeftSubregion Υ) ∩ closure (curveRightSubregion Υ) := by
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨mem_closure_curveLeftSubregion Υ hΥ ht le_rfl,
    mem_closure_curveRightSubregion Υ hΥ ht le_rfl⟩

/-- The two open subregions divided by a continuous curve $x = \Upsilon(t)$ form a genuine
partition of $\mathbb{R}_+^2$ whose closures cover $\overline{\mathbb{R}_+^2}$. -/
theorem isHalfPlanePartition_curve (Υ : ℝ → ℝ) (hΥ : Continuous Υ) :
    IsHalfPlanePartition (curvePartition Υ) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_,
    Subset.antisymm (iUnion_subset fun i ↦ ?_) fun p (hp : 0 ≤ p.2) ↦ ?_⟩
  · fin_cases i
    · exact ⟨(isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_fst (hΥ.comp continuous_snd)),
        ⟨(Υ 1 - 1, 1), zero_lt_one, by linarith⟩, fun _ hp ↦ hp.1⟩
    · exact ⟨(isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (hΥ.comp continuous_snd) continuous_fst),
        ⟨(Υ 1 + 1, 1), zero_lt_one, by linarith⟩, fun _ hp ↦ hp.1⟩
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · rw [Function.onFun, disjoint_left]; exact fun _ hp1 hp2 ↦ lt_asymm hp1.2 hp2.2
    · rw [Function.onFun, disjoint_left]; exact fun _ hp1 hp2 ↦ lt_asymm hp2.2 hp1.2
    · exact (hij rfl).elim
  · fin_cases i <;> exact closure_subset_closedUpperHalfPlane fun _ hq ↦ hq.1.le
  · rcases le_total p.1 (Υ p.2) with hle | hge
    · exact mem_iUnion.2 ⟨0, mem_closure_curveLeftSubregion Υ hΥ hp hle⟩
    · exact mem_iUnion.2 ⟨1, mem_closure_curveRightSubregion Υ hΥ hp hge⟩

/-- Zero-extended evaluation of a function on $\overline{\Omega}$ along $(\Upsilon(t), t)$. -/
def evalOnSubregionCurve {A : Set (ℝ × ℝ)} (Υ : ℝ → ℝ)
    (h_mem : ∀ t : ℝ, 0 ≤ t → (Υ t, t) ∈ closure A)
    (f : ClosedSubregion (closure A) → ℝ) (t : ℝ) : ℝ :=
  if ht : 0 ≤ t then f ⟨(Υ t, t), h_mem t ht⟩ else 0
@[simp] theorem evalOnSubregionCurve_of_nonneg {A : Set (ℝ × ℝ)} (Υ : ℝ → ℝ)
    (h_mem : ∀ t : ℝ, 0 ≤ t → (Υ t, t) ∈ closure A)
    (f : ClosedSubregion (closure A) → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    evalOnSubregionCurve Υ h_mem f t = f ⟨(Υ t, t), h_mem t ht⟩ := dite_eq_left ht
theorem evalOnSubregionCurve_of_neg {A : Set (ℝ × ℝ)} (Υ : ℝ → ℝ)
    (h_mem : ∀ t : ℝ, 0 ≤ t → (Υ t, t) ∈ closure A)
    (f : ClosedSubregion (closure A) → ℝ) {t : ℝ} (ht : ¬ 0 ≤ t) :
    evalOnSubregionCurve Υ h_mem f t = 0 := dite_eq_right ht

private theorem measurable_evalOnSubregionCurve {A : Set (ℝ × ℝ)} {Υ : ℝ → ℝ} (hΥ : Measurable Υ)
    (h_mem : ∀ t : ℝ, 0 ≤ t → (Υ t, t) ∈ closure A)
    {f : ClosedSubregion (closure A) → ℝ} (hf : Measurable f) :
    Measurable (evalOnSubregionCurve Υ h_mem f) := by
  let emb : ℝ → ClosedSubregion (closure A) := fun t ↦
    ⟨(Υ (max t 0), max t 0), h_mem (max t 0) (le_max_right _ _)⟩
  have hemb : Measurable emb := Measurable.subtype_mk
    ((hΥ.comp (measurable_id.max measurable_const)).prodMk (measurable_id.max measurable_const))
  have heq : evalOnSubregionCurve Υ h_mem f = (Ici 0).indicator (fun t ↦ f (emb t)) := by
    ext t; by_cases ht : 0 ≤ t
    · have he : emb t = ⟨(Υ t, t), h_mem t ht⟩ := Subtype.ext (Prod.ext
        (congr_arg Υ (max_eq_left ht)) (max_eq_left ht))
      rw [evalOnSubregionCurve_of_nonneg _ _ _ ht, indicator_of_mem ht, he]
    · rw [evalOnSubregionCurve_of_neg _ _ _ ht, indicator_of_notMem ht]
  rw [heq]; exact (hf.comp hemb).indicator measurableSet_Ici

private theorem integrableOn_subregionCurve {A : Set (ℝ × ℝ)} {Υ α : ℝ → ℝ}
    (h_mem : ∀ t : ℝ, 0 ≤ t → (Υ t, t) ∈ closure A)
    (hα : IsLocallyBoundedCurveWeight (Ici 0) Υ α)
    (f : C_c(ClosedSubregion (closure A), ℝ)) :
    IntegrableOn (fun t : ℝ ↦ α t * evalOnSubregionCurve Υ h_mem f t) (Ici 0) := by
  obtain ⟨_, T, _, hT, hK_box⟩ := exists_box_of_compact_subtype f.hasCompactSupport
  obtain ⟨M, hM0, hM⟩ := hα.2.2.2.2 T hT
  have h_ind : (Icc 0 T).indicator (fun t : ℝ ↦ α t * evalOnSubregionCurve Υ h_mem f t) =
      fun t : ℝ ↦ α t * evalOnSubregionCurve Υ h_mem f t := by
    ext t; by_cases ht : t ∈ Icc 0 T
    · exact indicator_of_mem ht _
    · rw [indicator_of_notMem ht]; by_cases ht0 : 0 ≤ t
      · have hf0 : f ⟨(Υ t, t), h_mem t ht0⟩ = 0 := by
          by_contra hne
          exact ht ⟨ht0, (hK_box ⟨(Υ t, t), h_mem t ht0⟩ (subset_tsupport f hne)).2⟩
        rw [evalOnSubregionCurve_of_nonneg _ _ _ ht0, hf0, mul_zero]
      · rw [evalOnSubregionCurve_of_neg _ _ _ ht0, mul_zero]
  rw [IntegrableOn, ← h_ind, integrable_indicator_iff measurableSet_Icc]
  have hfin : ((volume : Measure ℝ).restrict (Ici (0 : ℝ))) (Icc 0 T) < ∞ :=
    (Measure.restrict_apply_le (Ici (0 : ℝ)) (Icc 0 T)).trans_lt
      (isCompact_Icc.measure_lt_top (μ := volume))
  refine (integrableOn_const (C := M * ‖f.toBoundedContinuousFunction‖) hfin.ne).mono'
    (hα.2.2.2.1.mul (measurable_evalOnSubregionCurve hα.2.2.1 h_mem
      (map_continuous f).measurable)).aestronglyMeasurable.restrict ?_
  rw [Measure.restrict_restrict measurableSet_Icc,
    ae_restrict_iff' (measurableSet_Icc.inter measurableSet_Ici)]
  refine Eventually.of_forall fun t ht ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, evalOnSubregionCurve_of_nonneg _ _ _ ht.2]
  exact mul_le_mul (hM t ⟨ht.2, ht.1⟩)
    (f.toBoundedContinuousFunction.norm_coe_le_norm _) (abs_nonneg _) hM0

/-- Weighted Dirac measure supported on $x = \Upsilon(t)$ inside $\overline{\Omega}$. -/
def subregionCurveMeasure {A : Set (ℝ × ℝ)} (Υ α : ℝ → ℝ)
    (h_mem : ∀ t : ℝ, 0 ≤ t → (Υ t, t) ∈ closure A)
    (hα : IsLocallyBoundedCurveWeight (Ici 0) Υ α) :
    LocallyFiniteRadonMeasure (ClosedSubregion (closure A)) :=
  LocallyFiniteRadonMeasure.ofCompactSupBound
    { toFun := fun f ↦ ∫ t in Ici (0 : ℝ), α t * evalOnSubregionCurve Υ h_mem f t
      map_add' := by
        intro f₁ f₂; rw [← integral_add (integrableOn_subregionCurve h_mem hα f₁)
          (integrableOn_subregionCurve h_mem hα f₂)]
        refine setIntegral_congr_fun measurableSet_Ici fun t (ht : 0 ≤ t) ↦ ?_
        rw [evalOnSubregionCurve_of_nonneg _ _ _ ht, evalOnSubregionCurve_of_nonneg _ _ _ ht,
          evalOnSubregionCurve_of_nonneg _ _ _ ht]; simp [mul_add]
      map_smul' := by
        intro c f; rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ici fun t (ht : 0 ≤ t) ↦ ?_
        rw [evalOnSubregionCurve_of_nonneg _ _ _ ht, evalOnSubregionCurve_of_nonneg _ _ _ ht]
        simp only [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul]; ring }
    (by
      intro K hK; refine supBound_of_setIntegral ((volume : Measure ℝ).restrict (Ici (0 : ℝ))) ?_
      obtain ⟨_, T, _, hT, hK_box⟩ := exists_box_of_compact_subtype hK
      obtain ⟨M, hM0, hM⟩ := hα.2.2.2.2 T hT
      refine ⟨Icc (0 : ℝ) T, measurableSet_Icc,
        (Measure.restrict_apply_le (Ici (0 : ℝ)) (Icc 0 T)).trans_lt
          (isCompact_Icc.measure_lt_top (μ := volume)),
        M, hM0, fun f hfK ↦ ⟨fun t ↦ α t * evalOnSubregionCurve Υ h_mem f t, ?_, ?_⟩⟩
      · change ∫ t in Ici (0 : ℝ), α t * evalOnSubregionCurve Υ h_mem (⇑f) t = _
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
        by_cases ht0 : 0 ≤ t
        · have hf0 : f ⟨(Υ t, t), h_mem t ht0⟩ = 0 := by
            by_contra hne
            exact ht ⟨ht0, (hK_box ⟨(Υ t, t), h_mem t ht0⟩ (hfK (subset_tsupport f hne))).2⟩
          rw [evalOnSubregionCurve_of_nonneg _ _ _ ht0, hf0, mul_zero]
        · rw [evalOnSubregionCurve_of_neg _ _ _ ht0, mul_zero]
      · intro t ht; rw [abs_mul, evalOnSubregionCurve_of_nonneg _ _ _ ht.1]
        exact mul_le_mul (hM t ⟨ht.1, ht⟩)
          (f.toBoundedContinuousFunction.norm_coe_le_norm _) (abs_nonneg _) hM0)
@[simp] theorem subregionCurveMeasure_apply {A : Set (ℝ × ℝ)} (Υ α : ℝ → ℝ)
    (h_mem : ∀ t : ℝ, 0 ≤ t → (Υ t, t) ∈ closure A)
    (hα : IsLocallyBoundedCurveWeight (Ici 0) Υ α)
    (f : C_c(ClosedSubregion (closure A), ℝ)) :
    subregionCurveMeasure Υ α h_mem hα f =
      ∫ t in Ici (0 : ℝ), α t * evalOnSubregionCurve Υ h_mem f t :=
  LocallyFiniteRadonMeasure.ofCompactSupBound_apply _ _ f

theorem isLocallyBoundedCurveWeight_const (Υ : ℝ → ℝ) (hΥ : Measurable Υ) (c : ℝ) :
    IsLocallyBoundedCurveWeight (Ici 0) Υ (fun _ ↦ c) :=
  ⟨measurableSet_Ici, Subset.rfl, hΥ, measurable_const,
    fun _ _ ↦ ⟨|c|, abs_nonneg c, fun _ _ ↦ le_rfl⟩⟩
theorem mem_closure_curvePartition_zero (Υ : ℝ → ℝ) (hΥ : Continuous Υ) {t : ℝ} (ht : 0 ≤ t) :
    (Υ t, t) ∈ closure (curvePartition Υ 0) := mem_closure_curveLeftSubregion Υ hΥ ht le_rfl
theorem mem_closure_curvePartition_one (Υ : ℝ → ℝ) (hΥ : Continuous Υ) {t : ℝ} (ht : 0 ≤ t) :
    (Υ t, t) ∈ closure (curvePartition Υ 1) := mem_closure_curveRightSubregion Υ hΥ ht le_rfl

/-- Left-hand Dirac delta $D^- \in \mathcal{M}(\overline{\Omega_1})$ on $x = \Upsilon(t)$. -/
def leftCurveDelta (Υ : ℝ → ℝ) (hΥ : Continuous Υ) :
    LocallyFiniteRadonMeasure (ClosedSubregion (closure (curveLeftSubregion Υ))) :=
  subregionCurveMeasure Υ (fun _ ↦ 1)
    (fun _ ht ↦ mem_closure_curveLeftSubregion Υ hΥ ht le_rfl)
    (isLocallyBoundedCurveWeight_const Υ hΥ.measurable 1)
/-- Right-hand Dirac delta $D^+ \in \mathcal{M}(\overline{\Omega_2})$ on $x = \Upsilon(t)$. -/
def rightCurveDelta (Υ : ℝ → ℝ) (hΥ : Continuous Υ) :
    LocallyFiniteRadonMeasure (ClosedSubregion (closure (curveRightSubregion Υ))) :=
  subregionCurveMeasure Υ (fun _ ↦ 1)
    (fun _ ht ↦ mem_closure_curveRightSubregion Υ hΥ ht le_rfl)
    (isLocallyBoundedCurveWeight_const Υ hΥ.measurable 1)

/-- Weighted split-delta pair $(\alpha^-(t) D^-, \alpha^+(t) D^+) \in \mathcal{M}_\Gamma$. -/
def splitCurveDelta (Υ : ℝ → ℝ) (hΥ : Continuous Υ) (αMinus αPlus : ℝ → ℝ)
    (hαMinus : IsLocallyBoundedCurveWeight (Ici 0) Υ αMinus)
    (hαPlus : IsLocallyBoundedCurveWeight (Ici 0) Υ αPlus) :
    SplitMeasureSpace (curvePartition Υ)
  | 0 => subregionCurveMeasure (A := curvePartition Υ 0) Υ αMinus
      (fun _ ht ↦ mem_closure_curvePartition_zero Υ hΥ ht) hαMinus
  | 1 => subregionCurveMeasure (A := curvePartition Υ 1) Υ αPlus
      (fun _ ht ↦ mem_closure_curvePartition_one Υ hΥ ht) hαPlus
theorem curvePartition_subset_closedUpperHalfPlane (Υ : ℝ → ℝ) :
    ∀ i : Fin 2, curvePartition Υ i ⊆ {p : ℝ × ℝ | 0 ≤ p.2} := by
  intro i; fin_cases i <;> exact fun _ hp ↦ hp.1.le

/-- Combined curve weight $\alpha^-(t) G_1(\Upsilon(t), t) + \alpha^+(t) G_2(\Upsilon(t), t)$. -/
def splitMulCurveWeight (Υ : ℝ → ℝ) (hΥ : Continuous Υ) (αMinus αPlus : ℝ → ℝ)
    (G : SplitContinuousSpace (curvePartition Υ)) (t : ℝ) : ℝ :=
  αMinus t * evalOnSubregionCurve (A := curvePartition Υ 0) Υ
      (fun _ ht ↦ mem_closure_curvePartition_zero Υ hΥ ht) (G 0) t +
    αPlus t * evalOnSubregionCurve (A := curvePartition Υ 1) Υ
      (fun _ ht ↦ mem_closure_curvePartition_one Υ hΥ ht) (G 1) t
@[simp] theorem splitMulCurveWeight_of_nonneg (Υ : ℝ → ℝ) (hΥ : Continuous Υ)
    (αMinus αPlus : ℝ → ℝ) (G : SplitContinuousSpace (curvePartition Υ)) {t : ℝ} (ht : 0 ≤ t) :
    splitMulCurveWeight Υ hΥ αMinus αPlus G t =
      αMinus t * G 0 ⟨(Υ t, t), mem_closure_curvePartition_zero Υ hΥ ht⟩ +
        αPlus t * G 1 ⟨(Υ t, t), mem_closure_curvePartition_one Υ hΥ ht⟩ := by
  unfold splitMulCurveWeight
  rw [evalOnSubregionCurve_of_nonneg (A := curvePartition Υ 0) _ _ _ ht,
    evalOnSubregionCurve_of_nonneg (A := curvePartition Υ 1) _ _ _ ht]

theorem isLocallyBoundedCurveWeight_splitMul (Υ : ℝ → ℝ) (hΥ : Continuous Υ)
    (αMinus αPlus : ℝ → ℝ)
    (hαMinus : IsLocallyBoundedCurveWeight (Ici 0) Υ αMinus)
    (hαPlus : IsLocallyBoundedCurveWeight (Ici 0) Υ αPlus)
    (G : SplitContinuousSpace (curvePartition Υ)) :
    IsLocallyBoundedCurveWeight (Ici 0) Υ (splitMulCurveWeight Υ hΥ αMinus αPlus G) := by
  refine ⟨measurableSet_Ici, Subset.rfl, hΥ.measurable, ?_, fun T hT ↦ ?_⟩
  · exact Measurable.add
      (Measurable.mul hαMinus.2.2.2.1 (measurable_evalOnSubregionCurve hΥ.measurable _
        (G 0).continuous.measurable))
      (Measurable.mul hαPlus.2.2.2.1 (measurable_evalOnSubregionCurve hΥ.measurable _
        (G 1).continuous.measurable))
  · obtain ⟨M₁, hM₁0, hM₁⟩ := hαMinus.2.2.2.2 T hT
    obtain ⟨M₂, hM₂0, hM₂⟩ := hαPlus.2.2.2.2 T hT
    refine ⟨M₁ * ‖G 0‖ + M₂ * ‖G 1‖, by positivity, fun t ht ↦ ?_⟩
    rw [splitMulCurveWeight_of_nonneg Υ hΥ αMinus αPlus G ht.1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul (hM₁ t ht) ((G 0).norm_coe_le_norm _) (abs_nonneg _) hM₁0
    · rw [abs_mul]; exact mul_le_mul (hM₂ t ht) ((G 1).norm_coe_le_norm _) (abs_nonneg _) hM₂0

/-- **Split-Delta Curve Theorem** (product evaluation): multiplying
$D = (\alpha^-(t) D^-, \alpha^+(t) D^+)$ by $G = (G_1, G_2) \in \mathcal{C}_\Gamma$ and taking
$m(G \cdot D)$ yields the curve Dirac measure with weight
$\alpha^-(t) G_1(\Upsilon(t), t) + \alpha^+(t) G_2(\Upsilon(t), t)$. -/
theorem splitSum_splitMul_splitCurveDelta (Υ : ℝ → ℝ) (hΥ : Continuous Υ)
    (αMinus αPlus : ℝ → ℝ)
    (hαMinus : IsLocallyBoundedCurveWeight (Ici 0) Υ αMinus)
    (hαPlus : IsLocallyBoundedCurveWeight (Ici 0) Υ αPlus)
    (G : SplitContinuousSpace (curvePartition Υ)) :
    splitSum (curvePartition_subset_closedUpperHalfPlane Υ)
        (splitMul G (splitCurveDelta Υ hΥ αMinus αPlus hαMinus hαPlus)) =
      radonOfSpacetimeCurve (Ici 0) Υ (splitMulCurveWeight Υ hΥ αMinus αPlus G)
        (isLocallyBoundedCurveWeight_splitMul Υ hΥ αMinus αPlus hαMinus hαPlus G) := by
  ext f
  rw [splitSum_apply, Fin.sum_univ_two, pushforwardSubregionMeasure_apply,
    pushforwardSubregionMeasure_apply, splitMul_apply, splitMul_apply, radonOfSpacetimeCurve_apply]
  let inc0 := closedSubregionInclusion isClosed_closure
    (closure_subset_closedUpperHalfPlane (curvePartition_subset_closedUpperHalfPlane Υ 0))
  let inc1 := closedSubregionInclusion isClosed_closure
    (closure_subset_closedUpperHalfPlane (curvePartition_subset_closedUpperHalfPlane Υ 1))
  let fL : C_c(ClosedSubregion (closure (curvePartition Υ 0)), ℝ) :=
    (G 0).toContinuousMap • f.comp inc0
  let fR : C_c(ClosedSubregion (closure (curvePartition Υ 1)), ℝ) :=
    (G 1).toContinuousMap • f.comp inc1
  change subregionCurveMeasure (A := curvePartition Υ 0) Υ αMinus
        (fun _ ht ↦ mem_closure_curvePartition_zero Υ hΥ ht) hαMinus fL +
      subregionCurveMeasure (A := curvePartition Υ 1) Υ αPlus
        (fun _ ht ↦ mem_closure_curvePartition_one Υ hΥ ht) hαPlus fR = _
  rw [subregionCurveMeasure_apply, subregionCurveMeasure_apply,
    ← integral_add (integrableOn_subregionCurve _ hαMinus fL)
      (integrableOn_subregionCurve _ hαPlus fR)]
  refine setIntegral_congr_fun measurableSet_Ici fun t (ht : 0 ≤ t) ↦ ?_
  have ht' : 0 ≤ (Υ t, t).2 := ht
  rw [evalOnSubregionCurve_of_nonneg (A := curvePartition Υ 0) _ _ _ ht,
    evalOnSubregionCurve_of_nonneg (A := curvePartition Υ 1) _ _ _ ht,
    splitMulCurveWeight_of_nonneg Υ hΥ αMinus αPlus G ht, extendClosedHalfPlane_of_nonneg (⇑f) ht']
  change αMinus t * (G 0 ⟨(Υ t, t), _⟩ * f ⟨(Υ t, t), ht'⟩) +
      αPlus t * (G 1 ⟨(Υ t, t), _⟩ * f ⟨(Υ t, t), ht'⟩) = _
  ring

/-- **Split-Delta Curve Theorem** (sum identity): if $\alpha^-(t) + \alpha^+(t) = 1$ for all
$t \ge 0$, then $m(\alpha^-(t) D^-, \alpha^+(t) D^+) = \delta(x - \Upsilon(t))$ in
$\mathcal{M}_{\mathrm{loc}}(\overline{\mathbb{R}_+^2})$. -/
theorem splitSum_splitCurveDelta_eq_unitCurve (Υ : ℝ → ℝ) (hΥ : Continuous Υ)
    (αMinus αPlus : ℝ → ℝ)
    (hαMinus : IsLocallyBoundedCurveWeight (Ici 0) Υ αMinus)
    (hαPlus : IsLocallyBoundedCurveWeight (Ici 0) Υ αPlus)
    (hsum : ∀ t : ℝ, 0 ≤ t → αMinus t + αPlus t = 1) :
    splitSum (curvePartition_subset_closedUpperHalfPlane Υ)
        (splitCurveDelta Υ hΥ αMinus αPlus hαMinus hαPlus) =
      radonOfSpacetimeCurve (Ici 0) Υ (fun _ ↦ 1)
        (isLocallyBoundedCurveWeight_const Υ hΥ.measurable 1) := by
  let G1 : SplitContinuousSpace (curvePartition Υ) := fun _ ↦ BoundedContinuousFunction.const _ 1
  have hmul : splitMul G1 (splitCurveDelta Υ hΥ αMinus αPlus hαMinus hαPlus) =
      splitCurveDelta Υ hΥ αMinus αPlus hαMinus hαPlus := by
    ext i f; rw [splitMul_apply]; congr 1; ext q
    simp [G1, CompactlySupportedContinuousMap.smulc_apply]
  rw [← hmul, splitSum_splitMul_splitCurveDelta]
  ext f; rw [radonOfSpacetimeCurve_apply, radonOfSpacetimeCurve_apply]
  refine setIntegral_congr_fun measurableSet_Ici fun t (ht : 0 ≤ t) ↦ ?_
  rw [splitMulCurveWeight_of_nonneg _ _ _ _ _ ht]
  have hG0 : G1 0 ⟨(Υ t, t), mem_closure_curvePartition_zero Υ hΥ ht⟩ = 1 := rfl
  have hG1 : G1 1 ⟨(Υ t, t), mem_closure_curvePartition_one Υ hΥ ht⟩ = 1 := rfl
  rw [hG0, hG1, mul_one, mul_one, hsum t ht]

/-! ### 4. Reusable Convergence Engines for $\epsilon \to 0^+$ Stability -/

/-- The graph $\{(x, t) \in \mathbb{R}^2 : x = \gamma(t)\}$ of any measurable curve has 2D
Lebesgue measure zero. -/
theorem volume_spacetimeCurveGraph_eq_zero {γ : ℝ → ℝ} (hγ : Measurable γ) :
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = γ p.2} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = γ p.2} :=
    measurableSet_eq_fun measurable_fst (hγ.comp measurable_snd)
  rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_swap, Measure.map_apply measurable_swap hmeas,
    Measure.prod_apply (measurable_swap hmeas)]
  have hslice : ∀ t : ℝ, (volume : Measure ℝ)
      (Prod.mk t ⁻¹' (Prod.swap ⁻¹' {p : ℝ × ℝ | p.1 = γ p.2})) = 0 := fun t ↦ by
    have heq : Prod.mk t ⁻¹' (Prod.swap ⁻¹' {p : ℝ × ℝ | p.1 = γ p.2}) = {γ t} := by ext x; simp
    rw [heq, measure_singleton]
  simp_rw [hslice, lintegral_zero]

/-- Pointwise convergence at every $(x, t)$ with $t > 0$ outside a finite family of measurable
curves $x = \gamma_k(t)$ implies almost-everywhere convergence on $\mathbb{R}_+^2$. -/
theorem ae_tendsto_of_pointwise_off_curves {n : ℕ} (γ : Fin n → ℝ → ℝ)
    (hγ : ∀ k, Measurable (γ k)) {u_ε : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ → ℝ}
    (hpt : ∀ x t : ℝ, 0 < t → (∀ k : Fin n, x ≠ γ k t) →
      Tendsto (fun ε ↦ u_ε ε x t) (𝓝[>] 0) (𝓝 (u₀ x t))) :
    ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.2 →
      Tendsto (fun ε ↦ u_ε ε p.1 p.2) (𝓝[>] 0) (𝓝 (u₀ p.1 p.2)) := by
  have hnull : (volume : Measure (ℝ × ℝ)) (⋃ k : Fin n, {p : ℝ × ℝ | p.1 = γ k p.2}) = 0 :=
    measure_iUnion_null fun k ↦ volume_spacetimeCurveGraph_eq_zero (hγ k)
  rw [← compl_mem_ae_iff] at hnull; filter_upwards [hnull] with p hp ht
  exact hpt p.1 p.2 ht fun k hxk ↦ hp (mem_iUnion.2 ⟨k, hxk⟩)

/-- **$L^1_{\mathrm{loc}}(\overline{\mathbb{R}_+^2})$ and $\mathcal{M}_{\mathrm{loc}}$ Stability
Engine**: if $u_\epsilon$ and $u_0$ are locally bounded on $[-R, R] \times [0, T]$ uniformly for
$\epsilon \in (0, \epsilon_0]$ and $u_\epsilon(x, t) \to u_0(x, t)$ almost everywhere on $t > 0$
as $\epsilon \to 0^+$, then $u_\epsilon \to u_0$ both in $L^1([-R, R] \times [0, T])$ for every
$R, T \ge 0$ and in $\mathcal{M}_{\mathrm{loc}}(\overline{\mathbb{R}_+^2})$. -/
theorem tendsto_L1_compact_of_uniformBound_and_ae {u_ε : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ → ℝ}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hu_ε : ∀ ε : ℝ, IsLocallyBoundedOnHalfPlane (u_ε ε))
    (hu₀ : IsLocallyBoundedOnHalfPlane u₀)
    (hunif : ∀ R T : ℝ, 0 ≤ R → 0 ≤ T → ∃ M : ℝ, 0 ≤ M ∧
      ∀ ε ∈ Ioc 0 ε₀, ∀ x ∈ Icc (-R) R, ∀ t ∈ Icc 0 T, |u_ε ε x t| ≤ M)
    (hae : ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.2 →
      Tendsto (fun ε ↦ u_ε ε p.1 p.2) (𝓝[>] 0) (𝓝 (u₀ p.1 p.2))) :
    (∀ R T : ℝ, 0 ≤ R → 0 ≤ T →
      Tendsto (fun ε ↦ ∫ t in Icc 0 T, ∫ x in Icc (-R) R, |u_ε ε x t - u₀ x t|) (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε ↦ radonOfSpacetimeFun (u_ε ε) (hu_ε ε))
      (𝓝[>] 0) (𝓝 (radonOfSpacetimeFun u₀ hu₀)) := by
  have hev_Ioc : Ioc 0 ε₀ ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT hε₀
  refine ⟨fun R T hR hT ↦ ?_, ?_⟩
  · obtain ⟨M₁, _, hM₁⟩ := hunif R T hR hT; obtain ⟨M₀, _, hM₀⟩ := hu₀.2 R T hR hT
    let box : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 T
    have hbox_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
    have hvol := Measure.volume_eq_prod ℝ ℝ
    have h_abs_meas : ∀ ε : ℝ, Measurable (fun p : ℝ × ℝ ↦ |u_ε ε p.1 p.2 - u₀ p.1 p.2|) :=
      fun ε ↦ continuous_abs.measurable.comp ((hu_ε ε).1.sub hu₀.1)
    have h_iter : ∀ ε : ℝ, ∫ t in Icc 0 T, ∫ x in Icc (-R) R, |u_ε ε x t - u₀ x t| =
        ∫ p in box, |u_ε ε p.1 p.2 - u₀ p.1 p.2| := fun ε ↦ by
      obtain ⟨Mε, _, hMε⟩ := (hu_ε ε).2 R T hR hT
      have hint_box : IntegrableOn (fun p : ℝ × ℝ ↦ |u_ε ε p.1 p.2 - u₀ p.1 p.2|) box := by
        refine (integrableOn_const (C := Mε + M₀) (volume_box_lt_top (-R) R 0 T).ne).mono'
          (h_abs_meas ε).aestronglyMeasurable.restrict ?_
        rw [ae_restrict_iff' hbox_meas]; exact Eventually.of_forall fun p hp ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          exact (abs_sub _ _).trans (add_le_add (hMε p.1 hp.1 p.2 hp.2) (hM₀ p.1 hp.1 p.2 hp.2))
      have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ |u_ε ε p.1 p.2 - u₀ p.1 p.2|) box
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) := hvol ▸ hint_box
      rw [hvol, ← setIntegral_prod_swap (Icc (-R) R) (Icc 0 T)
        (fun p : ℝ × ℝ ↦ |u_ε ε p.1 p.2 - u₀ p.1 p.2|)]
      exact (setIntegral_prod _ hint_prod.swap).symm
    simp_rw [h_iter]
    have hzero_slice : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.2 = 0} = 0 := by
      rw [hvol, Measure.prod_apply (measurableSet_eq_fun measurable_snd measurable_const)]
      have h_eq (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = 0} = {0} := by ext t; simp
      simp_rw [h_eq, measure_singleton, lintegral_zero]
    rw [← compl_mem_ae_iff] at hzero_slice
    have hlim_box : ∀ᵐ p : ℝ × ℝ ∂volume.restrict box,
        Tendsto (fun ε ↦ |u_ε ε p.1 p.2 - u₀ p.1 p.2|) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
      rw [ae_restrict_iff' hbox_meas]; filter_upwards [hae, hzero_slice] with p hp hp0 hp_box
      simpa [sub_self] using ((hp (lt_of_le_of_ne hp_box.2.1 (Ne.symm hp0))).sub
        (tendsto_const_nhds (x := u₀ p.1 p.2))).abs
    have h_bdd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ p : ℝ × ℝ ∂volume.restrict box,
        ‖|u_ε ε p.1 p.2 - u₀ p.1 p.2|‖ ≤ M₁ + M₀ := by
      filter_upwards [hev_Ioc] with ε hε; rw [ae_restrict_iff' hbox_meas]
      exact Eventually.of_forall fun p hp ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (add_le_add (hM₁ ε hε p.1 hp.1 p.2 hp.2) (hM₀ p.1 hp.1 p.2 hp.2))
    simpa using tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M₁ + M₀)
      (Eventually.of_forall fun ε ↦ (h_abs_meas ε).aestronglyMeasurable) h_bdd
      (integrableOn_const (volume_box_lt_top (-R) R 0 T).ne) hlim_box
  · rw [LocallyFiniteRadonMeasure.tendsto_iff_forall_apply_tendsto]; intro f
    simp_rw [radonOfSpacetimeFun_apply, fun ε ↦ iteratedIntegral_spacetimeFun_eq (hu_ε ε)
      (map_continuous f).measurable f.hasCompactSupport (cc_bounded f),
      iteratedIntegral_spacetimeFun_eq hu₀ (map_continuous f).measurable f.hasCompactSupport
        (cc_bounded f)]
    obtain ⟨R, T, hR, hT, hbox⟩ :=
      exists_box_of_hasCompactSupport_closedUpperHalfPlane f.hasCompactSupport
    obtain ⟨M₁, hM₁0, hM₁⟩ := hunif R T hR hT; let box : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 T
    let bound : ℝ × ℝ → ℝ := box.indicator (fun _ ↦ M₁ * ‖f.toBoundedContinuousFunction‖)
    have hbound_int : Integrable bound (volume.restrict {p : ℝ × ℝ | 0 < p.2}) := by
      rw [integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)]
      exact integrableOn_const
        ((Measure.restrict_apply_le _ box).trans_lt (volume_box_lt_top (-R) R 0 T)).ne
    have h_bdd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ p : ℝ × ℝ ∂volume.restrict {p : ℝ × ℝ | 0 < p.2},
        ‖u_ε ε p.1 p.2 * extendClosedHalfPlane (⇑f) p‖ ≤ bound p := by
      filter_upwards [hev_Ioc] with ε hε; refine Eventually.of_forall fun p ↦ ?_
      by_cases hp : p ∈ box
      · rw [Real.norm_eq_abs, abs_mul]; dsimp [bound]; rw [indicator_of_mem hp]
        exact mul_le_mul (hM₁ ε hε p.1 hp.1 p.2 hp.2) (abs_extendClosedHalfPlane_le
          (norm_nonneg _) (fun q ↦ f.toBoundedContinuousFunction.norm_coe_le_norm q) p)
          (abs_nonneg _) hM₁0
      · have h_or : p.1 ∉ Icc (-R) R ∨ p.2 ∉ Icc 0 T := by
          by_contra hnot; push Not at hnot; exact hp hnot
        simp [bound, indicator_of_notMem hp, hbox p h_or]
    have h_lim : ∀ᵐ p : ℝ × ℝ ∂volume.restrict {p : ℝ × ℝ | 0 < p.2},
        Tendsto (fun ε ↦ u_ε ε p.1 p.2 * extendClosedHalfPlane (⇑f) p) (𝓝[>] 0)
          (𝓝 (u₀ p.1 p.2 * extendClosedHalfPlane (⇑f) p)) := by
      rw [ae_restrict_iff' (isOpen_lt continuous_const continuous_snd).measurableSet]
      filter_upwards [hae] with p hp ht; exact (hp ht).mul tendsto_const_nhds
    exact tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun ε ↦ ((hu_ε ε).1.mul
        (measurable_extendClosedHalfPlane (map_continuous f).measurable)).aestronglyMeasurable)
      h_bdd hbound_int h_lim

/-- **Curve-Dirac $\mathcal{M}_{\mathrm{loc}}$ Stability Engine**: if $\gamma_\epsilon(t) \to
\gamma_0(t)$ and $\alpha_\epsilon(t) \to \alpha_0(t)$ almost everywhere on $t > 0$ as
$\epsilon \to 0^+$, with $|\alpha_\epsilon(t)|$ uniformly bounded on $(0, T]$ for
$\epsilon \in (0, \epsilon_0]$, then the weighted curve Dirac Radon measures converge in
$\mathcal{M}_{\mathrm{loc}}(\overline{\mathbb{R}_+^2})$. -/
theorem tendsto_radonOfSpacetimeCurve_of_pointwise {γ_ε α_ε : ℝ → ℝ → ℝ} {γ₀ α₀ : ℝ → ℝ}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (h_ε : ∀ ε : ℝ, IsLocallyBoundedCurveWeight (Ioi 0) (γ_ε ε) (α_ε ε))
    (h₀ : IsLocallyBoundedCurveWeight (Ioi 0) γ₀ α₀)
    (hunif : ∀ T : ℝ, 0 ≤ T → ∃ M : ℝ, 0 ≤ M ∧
      ∀ ε ∈ Ioc 0 ε₀, ∀ t ∈ Ioi 0 ∩ Icc 0 T, |α_ε ε t| ≤ M)
    (hγ_lim : ∀ᵐ t : ℝ ∂volume, 0 < t → Tendsto (fun ε ↦ γ_ε ε t) (𝓝[>] 0) (𝓝 (γ₀ t)))
    (hα_lim : ∀ᵐ t : ℝ ∂volume, 0 < t → Tendsto (fun ε ↦ α_ε ε t) (𝓝[>] 0) (𝓝 (α₀ t))) :
    Tendsto (fun ε ↦ radonOfSpacetimeCurve (Ioi 0) (γ_ε ε) (α_ε ε) (h_ε ε))
      (𝓝[>] 0) (𝓝 (radonOfSpacetimeCurve (Ioi 0) γ₀ α₀ h₀)) := by
  rw [LocallyFiniteRadonMeasure.tendsto_iff_forall_apply_tendsto]; intro f
  simp_rw [radonOfSpacetimeCurve_apply]
  obtain ⟨_, T, _, hT, hbox⟩ :=
    exists_box_of_hasCompactSupport_closedUpperHalfPlane f.hasCompactSupport
  obtain ⟨M, hM0, hM⟩ := hunif T hT
  let bound : ℝ → ℝ := (Icc 0 T).indicator (fun _ ↦ M * ‖f.toBoundedContinuousFunction‖)
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const ((Measure.restrict_apply_le (Ioi (0 : ℝ)) (Icc 0 T)).trans_lt
      (isCompact_Icc.measure_lt_top (μ := volume))).ne
  have h_bdd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      ‖α_ε ε t * extendClosedHalfPlane (⇑f) (γ_ε ε t, t)‖ ≤ bound t := by
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε; rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t (ht : 0 < t) ↦ ?_; by_cases htT : t ∈ Icc 0 T
    · rw [Real.norm_eq_abs, abs_mul]; dsimp [bound]; rw [indicator_of_mem htT]
      exact mul_le_mul (hM ε hε t ⟨ht, htT⟩) (abs_extendClosedHalfPlane_le (norm_nonneg _)
        (fun q ↦ f.toBoundedContinuousFunction.norm_coe_le_norm q) (γ_ε ε t, t)) (abs_nonneg _) hM0
    · simp [bound, indicator_of_notMem htT, hbox (γ_ε ε t, t) (Or.inr htT)]
  have h_lim : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      Tendsto (fun ε ↦ α_ε ε t * extendClosedHalfPlane (⇑f) (γ_ε ε t, t)) (𝓝[>] 0)
        (𝓝 (α₀ t * extendClosedHalfPlane (⇑f) (γ₀ t, t))) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hγ_lim, hα_lim] with t hγt hαt (ht : 0 < t)
    have h_eq (x : ℝ) :
        extendClosedHalfPlane (⇑f) (x, t) = f (projClosedUpperHalfPlane (x, t)) := by
      have ht0' : 0 ≤ (x, t).2 := ht.le
      rw [extendClosedHalfPlane_of_nonneg (⇑f) ht0', projClosedUpperHalfPlane_of_nonneg ht0']
    simp_rw [h_eq]
    exact (hαt ht).mul (((map_continuous f).tendsto _).comp
      ((continuous_projClosedUpperHalfPlane.tendsto _).comp
        ((hγt ht).prodMk_nhds tendsto_const_nhds)))
  exact tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun ε ↦ ((h_ε ε).2.2.2.1.mul
      ((measurable_extendClosedHalfPlane (map_continuous f).measurable).comp
        ((h_ε ε).2.2.1.prodMk measurable_id))).aestronglyMeasurable)
    h_bdd hbound_int h_lim

/-- Vanishing-weight specialization of `tendsto_radonOfSpacetimeCurve_of_pointwise`: when
$\alpha_\epsilon(t) \to 0$ almost everywhere on $t > 0$, the curve Dirac Radon measures converge
to $0$ in $\mathcal{M}_{\mathrm{loc}}(\overline{\mathbb{R}_+^2})$. -/
theorem tendsto_radonOfSpacetimeCurve_zero_of_pointwise {γ_ε α_ε : ℝ → ℝ → ℝ} {γ₀ : ℝ → ℝ}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (h_ε : ∀ ε : ℝ, IsLocallyBoundedCurveWeight (Ioi 0) (γ_ε ε) (α_ε ε))
    (hγ₀ : Measurable γ₀)
    (hunif : ∀ T : ℝ, 0 ≤ T → ∃ M : ℝ, 0 ≤ M ∧
      ∀ ε ∈ Ioc 0 ε₀, ∀ t ∈ Ioi 0 ∩ Icc 0 T, |α_ε ε t| ≤ M)
    (hγ_lim : ∀ᵐ t : ℝ ∂volume, 0 < t → Tendsto (fun ε ↦ γ_ε ε t) (𝓝[>] 0) (𝓝 (γ₀ t)))
    (hα_lim : ∀ᵐ t : ℝ ∂volume, 0 < t → Tendsto (fun ε ↦ α_ε ε t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ radonOfSpacetimeCurve (Ioi 0) (γ_ε ε) (α_ε ε) (h_ε ε)) (𝓝[>] 0) (𝓝 0) := by
  have h₀ : IsLocallyBoundedCurveWeight (Ioi 0) γ₀ (fun _ ↦ 0) :=
    ⟨measurableSet_Ioi, Ioi_subset_Ici_self, hγ₀, measurable_const,
      fun _ _ ↦ ⟨0, le_rfl, fun _ _ ↦ by simp⟩⟩
  have hzero : radonOfSpacetimeCurve (Ioi 0) γ₀ (fun _ ↦ 0) h₀ = 0 := by
    apply LocallyFiniteRadonMeasure.ext_apply; intro f
    rw [radonOfSpacetimeCurve_apply, LocallyFiniteRadonMeasure.zero_apply]; simp
  rw [← hzero]; exact tendsto_radonOfSpacetimeCurve_of_pointwise hε₀ h_ε h₀ hunif hγ_lim hα_lim

end Papers.arxiv_2607_29029
