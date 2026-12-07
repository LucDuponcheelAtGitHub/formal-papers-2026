module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Kaiser, Tobias Sutter, "A Recursive
   Domain- and Objective-Adaptive Frank-Wolfe Algorithm", arXiv:2606.03383 (v2),
   https://arxiv.org/abs/2606.03383. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03383.AnalysisTools
public import Papers.arxiv_2606_03383.Assumptions
public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Convex.MixedIntegerVolume.Lattice

/-!
# Morphology, Strong-Convexity Measurability, and Domain Extension/Contraction (Sections 4.3 & B.3)

Formalizes morphological dilation and erosion (`DEF:dilationErosion`), their compactness,
convexity, and strong-convexity nonemptiness (`LEM:dilationErosionProperties`), measurability of
strong-convexity events (`LEM:measurableEvent`, `LEM:measurableEventExtended`), measurability of
ball dilation and erosion correspondences (`LEM:dilationErosionMeasurable`), the domain extension
and contraction maps with Hausdorff error bounds (`LEM:hausdorffExtensionBounds`), and practical
surrogate schedules (`REM:practicalSetting`) from Kaiser–Sutter (`arXiv:2606.03383`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_03383

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology Pointwise RealInnerProductSpace ENNReal

section DilationErosion

variable {H : Type*}

/-- `DEF:dilationErosion` (dilation): $X \oplus Y = \{x + y \mid x \in X,\ y \in Y\}$. -/
def setDilation [Add H] (X Y : Set H) : Set H := {z : H | ∃ x ∈ X, ∃ y ∈ Y, z = x + y}
/-- Definitional unfolding of `setDilation`. -/
theorem setDilation_def [Add H] (X Y : Set H) :
    setDilation X Y = {z : H | ∃ x ∈ X, ∃ y ∈ Y, z = x + y} := by rfl
/-- Membership characterization for `setDilation`. -/
@[simp] theorem mem_setDilation_iff [Add H] {X Y : Set H} {z : H} :
    z ∈ setDilation X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, z = x + y := by rfl
/-- `setDilation` coincides with pointwise Minkowski addition `X + Y`. -/
theorem setDilation_eq_add [Add H] (X Y : Set H) : setDilation X Y = X + Y := by
  ext z; simp only [mem_setDilation_iff, Set.mem_add]
  exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x, hx, y, hy, h.symm⟩,
    fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x, hx, y, hy, h.symm⟩⟩
/-- `DEF:dilationErosion` (erosion): $X \ominus Y = \{z \in H \mid z + Y \subseteq X\}$
via canonical `Set.minkowskiErosion`. -/
abbrev setErosion [Add H] (X Y : Set H) : Set H := PaperLib.Set.minkowskiErosion X Y
/-- Definitional unfolding of `setErosion`. -/
theorem setErosion_def [Add H] (X Y : Set H) :
    setErosion X Y = {z : H | ∀ y ∈ Y, z + y ∈ X} := PaperLib.Set.minkowskiErosion_def X Y
/-- Membership characterization for `setErosion`. -/
theorem mem_setErosion_iff [Add H] {X Y : Set H} {z : H} :
    z ∈ setErosion X Y ↔ ∀ y ∈ Y, z + y ∈ X := PaperLib.Set.mem_minkowskiErosion_iff
/-- `LEM:dilationErosionProperties`: dilation preserves nonemptiness. -/
theorem nonempty_setDilation [Add H] {X Y : Set H} (hX : X.Nonempty) (hY : Y.Nonempty) :
    (setDilation X Y).Nonempty := by
  obtain ⟨x, hx⟩ := hX; obtain ⟨y, hy⟩ := hY; exact ⟨x + y, x, hx, y, hy, rfl⟩
/-- `LEM:dilationErosionProperties`: dilation of compact sets is compact. -/
theorem isCompact_setDilation [NormedAddCommGroup H] {X Y : Set H}
    (hX : IsCompact X) (hY : IsCompact Y) : IsCompact (setDilation X Y) := by
  rw [setDilation_eq_add]; exact hX.add hY
/-- `LEM:dilationErosionProperties`: dilation of convex sets is convex. -/
theorem convex_setDilation [NormedAddCommGroup H] [NormedSpace ℝ H] {X Y : Set H}
    (hX : Convex ℝ X) (hY : Convex ℝ Y) : Convex ℝ (setDilation X Y) := by
  rw [setDilation_eq_add]; exact hX.add hY
/-- Morphological dilation $X \oplus Y$ of two convex bodies (`LEM:dilationErosionProperties`). -/
def dilationBody [NormedAddCommGroup H] [NormedSpace ℝ H] (X Y : ConvexBody H) : ConvexBody H :=
  ⟨setDilation X Y, convex_setDilation X.convex Y.convex,
    isCompact_setDilation X.isCompact Y.isCompact, nonempty_setDilation X.nonempty Y.nonempty⟩
/-- Carrier of `dilationBody`. -/
@[simp] theorem coe_dilationBody [NormedAddCommGroup H] [NormedSpace ℝ H] (X Y : ConvexBody H) :
    (dilationBody X Y : Set H) = setDilation (X : Set H) (Y : Set H) := by rfl
/-- `LEM:dilationErosionProperties`: erosion of a compact set by a nonempty set is compact. -/
theorem isCompact_setErosion [NormedAddCommGroup H] {X Y : Set H}
    (hX : IsCompact X) (hY : Y.Nonempty) : IsCompact (setErosion X Y) := by
  obtain ⟨y₀, hy₀⟩ := hY
  have hcl : IsClosed (setErosion X Y) := by
    rw [setErosion, PaperLib.Set.minkowskiErosion_eq_iInter]
    exact isClosed_biInter fun _ _ ↦ hX.isClosed.preimage (continuous_id.add continuous_const)
  exact (hX.image (continuous_id.sub continuous_const)).of_isClosed_subset hcl fun z hz ↦
    ⟨z + y₀, (mem_setErosion_iff.mp hz) y₀ hy₀, add_sub_cancel_right z y₀⟩
/-- `LEM:dilationErosionProperties`: erosion of a convex set by any set is convex. -/
theorem convex_setErosion [NormedAddCommGroup H] [NormedSpace ℝ H] {X Y : Set H}
    (hX : Convex ℝ X) : Convex ℝ (setErosion X Y) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_setErosion_iff] at hz₁ hz₂ ⊢
  intro y hy
  rw [show a • z₁ + b • z₂ + y = a • (z₁ + y) + b • (z₂ + y) by
    calc a • z₁ + b • z₂ + y = a • z₁ + b • z₂ + (a + b) • y := by rw [hab, one_smul]
      _ = a • (z₁ + y) + b • (z₂ + y) := by module]
  exact hX (hz₁ y hy) (hz₂ y hy) ha hb hab
/-- `EQ:property1`: in a convex $\alpha$-strongly convex set $X$, the closed ball of radius
$\frac{\alpha}{8}\|x - y\|^2$ centered at $\frac{1}{2}(x + y)$ lies in $X$ for all $x, y \in X$. -/
theorem closedBall_midpoint_subset_of_isStronglyConvexSet [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {α : ℝ} {X : Set H} (hXconv : Convex ℝ X)
    (hXsc : IsStronglyConvexSet α X) {x y : H} (hx : x ∈ X) (hy : y ∈ X) :
    Metric.closedBall ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ((α / 8) * ‖x - y‖ ^ 2) ⊆ X := by
  intro w hw; set m := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y; set r := (α / 8) * ‖x - y‖ ^ 2
  have hmX : m ∈ X := hXconv hx hy (by norm_num) (by norm_num) (by norm_num)
  have hwm : ‖w - m‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  by_cases h0 : w - m = 0
  · rwa [sub_eq_zero.mp h0]
  · have hpos : 0 < ‖w - m‖ := norm_pos_iff.mpr h0; have hrpos : 0 < r := hpos.trans_le hwm
    set z := ‖w - m‖⁻¹ • (w - m); set t := ‖w - m‖ / r
    have hbdry : m + r • z ∈ X := by
      have hsc := (isStronglyConvexSet_iff.mp hXsc).2 x hx y hy (1 / 2 : ℝ) (by norm_num) z
        (by simp [z, norm_smul, inv_mul_cancel₀ hpos.ne'])
      rwa [show (1 / 2 : ℝ) * (1 - 1 / 2) * (α / 2) * ‖x - y‖ ^ 2 = r by dsimp [r]; ring,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsc
    rw [show w = (1 - t) • m + t • (m + r • z) by
      symm; calc (1 - t) • m + t • (m + r • z) = m + (t * r) • z := by module
        _ = m + ‖w - m‖ • (‖w - m‖⁻¹ • (w - m)) := by dsimp [t, z]; rw [div_mul_cancel₀ _ hrpos.ne']
        _ = w := by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]]
    exact hXconv hmX hbdry (sub_nonneg.mpr ((div_le_one hrpos).mpr hwm)) (by positivity)
      (sub_add_cancel 1 t)
/-- `LEM:dilationErosionProperties`: if $X$ is $\alpha$-strongly convex and
$\frac{8}{\alpha}\mathrm{diam}(Y) \le \mathrm{diam}(X)^2$, then $X \ominus Y$ is nonempty. -/
theorem nonempty_setErosion_of_isStronglyConvexSet [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X Y : ConvexBody H) {α : ℝ} (hXsc : IsStronglyConvexSet α (X : Set H))
    (hdiam : (8 / α) * Metric.diam (Y : Set H) ≤ Metric.diam (X : Set H) ^ 2) :
    (setErosion (X : Set H) (Y : Set H)).Nonempty := by
  have hα : 0 < α := (isStronglyConvexSet_iff.mp hXsc).1
  obtain ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, hmx⟩ := (X.isCompact.prod X.isCompact).exists_isMaxOn
    (X.nonempty.prod X.nonempty) continuous_dist.continuousOn
  obtain ⟨y₁, hy₁⟩ := Y.nonempty
  have hx_diam : dist x₁ x₂ = Metric.diam (X : Set H) := le_antisymm
    (Metric.dist_le_diam_of_mem X.isBounded hx₁ hx₂) (Metric.diam_le_of_forall_dist_le
      dist_nonneg fun u hu v hv ↦ isMaxOn_iff.mp hmx (u, v) ⟨hu, hv⟩)
  have hrad : Metric.diam (Y : Set H) ≤ (α / 8) * ‖x₁ - x₂‖ ^ 2 := by
    rw [← dist_eq_norm, hx_diam]
    have hm := mul_le_mul_of_nonneg_left hdiam (by positivity : 0 ≤ α / 8)
    rwa [show (α / 8) * ((8 / α) * Metric.diam (Y : Set H)) = Metric.diam (Y : Set H) by
      field_simp] at hm
  refine ⟨(1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ - y₁, mem_setErosion_iff.mpr fun y hy ↦
    closedBall_midpoint_subset_of_isStronglyConvexSet X.convex hXsc hx₁ hx₂ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm,
    show (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ - y₁ + y -
      ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) = y - y₁ by abel, ← dist_eq_norm]
  exact (Metric.dist_le_diam_of_mem Y.isBounded hy hy₁).trans hrad
/-- Morphological erosion $X \ominus Y$ bundled as a `ConvexBody H` when nonempty. -/
def erosionBody [NormedAddCommGroup H] [NormedSpace ℝ H] (X Y : ConvexBody H)
    (hne : (setErosion (X : Set H) (Y : Set H)).Nonempty) : ConvexBody H :=
  ⟨setErosion X Y, convex_setErosion X.convex, isCompact_setErosion X.isCompact Y.nonempty, hne⟩
/-- Carrier of `erosionBody`. -/
@[simp] theorem coe_erosionBody [NormedAddCommGroup H] [NormedSpace ℝ H] (X Y : ConvexBody H)
    (hne : (setErosion (X : Set H) (Y : Set H)).Nonempty) :
    (erosionBody X Y hne : Set H) = setErosion (X : Set H) (Y : Set H) := by rfl

end DilationErosion

section StrongConvexityMeasurability

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

private lemma isWeaklyMeasurable_const {S X : Type*} [MeasurableSpace S] [TopologicalSpace X]
    (K : Set X) : IsWeaklyMeasurable (fun _ : S ↦ K) := by
  rw [isWeaklyMeasurable_iff]; intro U _
  by_cases hne : (K ∩ U).Nonempty
  · convert MeasurableSet.univ; ext s; simp [hne]
  · convert MeasurableSet.empty; ext s; simp [hne]

/-- `LEM:measurableEvent`: $\{\omega \mid \varphi(\omega)\text{ is }\alpha\text{-strongly convex}\}$
is measurable for nonempty compact-valued weakly measurable $\varphi$ and $\alpha > 0$. -/
theorem measurableSet_isStronglyConvexSet {φ : Ω → Set H} (hne : ∀ ω, (φ ω).Nonempty)
    (hcomp : ∀ ω, IsCompact (φ ω)) (hφ : IsWeaklyMeasurable φ) {α : ℝ} (hα : 0 < α) :
    MeasurableSet {ω : Ω | IsStronglyConvexSet α (φ ω)} := by
  by_cases hsub : Subsingleton H
  · rw [show {ω : Ω | IsStronglyConvexSet α (φ ω)} = Set.univ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, isStronglyConvexSet_iff]
      exact ⟨hα, fun _ _ _ _ _ _ z hz ↦ by simp [Subsingleton.elim z 0] at hz⟩]
    exact MeasurableSet.univ
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
    have hsph : (Metric.sphere (0 : H) 1).Nonempty :=
      ⟨‖v₀‖⁻¹ • v₀, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]⟩
    let ψ : Ω → Set ((H × H) × (H × ℝ)) := fun ω ↦
      (φ ω ×ˢ φ ω) ×ˢ (Metric.sphere (0 : H) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    have hψ_ne : ∀ ω, (ψ ω).Nonempty := fun ω ↦
      ((hne ω).prod (hne ω)).prod (hsph.prod ⟨0, le_rfl, zero_le_one⟩)
    have hψ_comp : ∀ ω, IsCompact (ψ ω) := fun ω ↦
      ((hcomp ω).prod (hcomp ω)).prod ((isCompact_sphere (0 : H) 1).prod isCompact_Icc)
    let fα : (H × H) × (H × ℝ) → H := fun p ↦ p.2.2 • p.1.1 + (1 - p.2.2) • p.1.2 +
      (p.2.2 * (1 - p.2.2) * (α / 2) * ‖p.1.1 - p.1.2‖ ^ 2) • p.2.1
    let g : Ω → (H × H) × (H × ℝ) → ℝ := fun ω p ↦ Metric.infDist (fα p) (φ ω)
    have hg_car : IsCaratheodory g := isCaratheodory_iff.mpr
      ⟨fun p ↦ (isCaratheodory_iff.mp ((isWeaklyMeasurable_iff_isCaratheodory_infDist hne).mp hφ)).1
          (fα p), fun ω ↦ (Metric.continuous_infDist_pt (φ ω)).comp (by fun_prop)⟩
    have hm := (measurableMaximumTheorem hψ_ne hψ_comp
      (isWeaklyMeasurable_prod (isWeaklyMeasurable_prod hφ hφ) (isWeaklyMeasurable_const _))
      hg_car).1 (measurableSet_singleton 0)
    rwa [show correspondenceSup ψ g ⁻¹' {0} = {ω : Ω | IsStronglyConvexSet α (φ ω)} by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        isStronglyConvexSet_iff]
      refine ⟨fun hm0 ↦ ⟨hα, fun x hx y hy l hl z hz ↦ ?_⟩, fun ⟨_, hsc⟩ ↦ le_antisymm
        (correspondenceSup_le_of_forall_le (hψ_ne ω) fun ⟨⟨x, y⟩, ⟨z, l⟩⟩ ⟨⟨hx, hy⟩, ⟨hz, hl⟩⟩ ↦
          (Metric.infDist_zero_of_mem (hsc x hx y hy l hl z
            (by simpa [Metric.mem_sphere, dist_zero_right] using hz))).le)
        (by obtain ⟨p, hp⟩ := hψ_ne ω
            exact Metric.infDist_nonneg.trans (le_correspondenceSup_of_mem (hψ_comp ω)
              ((isCaratheodory_iff.mp hg_car).2 ω).continuousOn hp))⟩
      have hle := le_correspondenceSup_of_mem (hψ_comp ω)
        ((isCaratheodory_iff.mp hg_car).2 ω).continuousOn (show ((x, y), (z, l)) ∈ ψ ω from
          ⟨⟨hx, hy⟩, ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hz, hl⟩⟩)
      exact ((hcomp ω).isClosed.mem_iff_infDist_zero (hne ω)).mpr
        (le_antisymm (hm0 ▸ hle) Metric.infDist_nonneg)] at hm

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
/-- Every strongly convex set is convex. -/
theorem isStronglyConvexSet_imp_convex {K : Set H} {α : ℝ} (hK : IsStronglyConvexSet α K) :
    Convex ℝ K := by
  obtain ⟨_, hsc⟩ := isStronglyConvexSet_iff.mp hK
  intro x hx y hy a b ha hb hab
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  rcases eq_or_ne x y with rfl | hxy
  · simpa [show a • x + (1 - a) • x = x by rw [← add_smul, add_sub_cancel, one_smul]] using hx
  · have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let g : ℝ → ℝ := fun l ↦ l - l * (1 - l) * (α / 2) * ‖x - y‖
    have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := (by fun_prop : Continuous g).continuousOn
    have ha_mem : a ∈ Set.Icc (g 0) (g 1) := by simpa [g] using ⟨ha, by linarith⟩
    obtain ⟨l, hl, hgl⟩ := intermediate_value_Icc zero_le_one hg_cont ha_mem
    let z : H := -(‖x - y‖⁻¹ • (x - y))
    have hz : ‖z‖ = 1 := by
      simp [z, norm_smul, inv_mul_cancel₀ hnorm.ne']
    have hmem := hsc x hx y hy l hl z hz
    have heq : l • x + (1 - l) • y + (l * (1 - l) * (α / 2) * ‖x - y‖ ^ 2) • z =
        a • x + (1 - a) • y := by
      have hcoef : (l * (1 - l) * (α / 2) * ‖x - y‖ ^ 2) • z =
          -(l * (1 - l) * (α / 2) * ‖x - y‖) • (x - y) := by
        simp only [z, smul_neg, smul_smul, neg_smul]
        congr 2; field_simp [hnorm.ne']
      rw [hcoef, ← hgl]; simp only [g]; module
    rwa [← heq]

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
/-- Strong convexity of a set is downward monotone in the parameter $\alpha > 0$. -/
theorem isStronglyConvexSet_mono {K : Set H} {α β : ℝ}
    (hβ : 0 < β) (hβα : β ≤ α) (hα : IsStronglyConvexSet α K) : IsStronglyConvexSet β K := by
  have hconv : Convex ℝ K := isStronglyConvexSet_imp_convex hα
  obtain ⟨hα0, hαsc⟩ := isStronglyConvexSet_iff.mp hα
  rw [isStronglyConvexSet_iff]; refine ⟨hβ, fun x hx y hy l hl z hz ↦ ?_⟩
  set t := β / α
  rw [show l • x + (1 - l) • y + (l * (1 - l) * (β / 2) * ‖x - y‖ ^ 2) • z =
      (1 - t) • (l • x + (1 - l) • y) +
      t • (l • x + (1 - l) • y + (l * (1 - l) * (α / 2) * ‖x - y‖ ^ 2) • z) by
    rw [show l * (1 - l) * (β / 2) * ‖x - y‖ ^ 2 = t * (l * (1 - l) * (α / 2) * ‖x - y‖ ^ 2) by
      dsimp [t]; field_simp [hα0.ne']]; module]
  exact hconv (hconv hx hy hl.1 (sub_nonneg.mpr hl.2) (add_sub_cancel l 1))
    (hαsc x hx y hy l hl z hz) (sub_nonneg.mpr ((div_le_one hα0).mpr hβα)) (by positivity)
    (sub_add_cancel 1 t)

/-- `LEM:measurableEventExtended`: $\{\omega \mid \varphi(\omega)\text{ is }
\boldsymbol{\alpha}(\omega)\text{-strongly convex}\}$ is measurable for random $\alpha$. -/
theorem measurableSet_isStronglyConvexSet_rand {φ : Ω → Set H} {α : Ω → ℝ}
    (hne : ∀ ω, (φ ω).Nonempty) (hcomp : ∀ ω, IsCompact (φ ω))
    (hφ : IsWeaklyMeasurable φ) (hα : Measurable α) :
    MeasurableSet {ω : Ω | IsStronglyConvexSet (α ω) (φ ω)} := by
  classical
  let α₀ : Ω → ℝ≥0∞ := fun ω ↦ ⨆ (q : {q : ℚ // 0 < q}),
    if IsStronglyConvexSet (q.1 : ℝ) (φ ω) then ENNReal.ofReal (q.1 : ℝ) else 0
  have hα₀_meas : Measurable α₀ := Measurable.iSup fun q ↦ Measurable.ite
    (measurableSet_isStronglyConvexSet hne hcomp hφ (Rat.cast_pos.mpr q.2))
    measurable_const measurable_const
  rw [show {ω : Ω | IsStronglyConvexSet (α ω) (φ ω)} =
      {ω : Ω | 0 < α ω} ∩ {ω : Ω | ENNReal.ofReal (α ω) ≤ α₀ ω} by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    refine ⟨fun hsc ↦ ?_, fun ⟨hpos, hle⟩ ↦ ?_⟩
    · have hαpos := (isStronglyConvexSet_iff.mp hsc).1
      refine ⟨hαpos, le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_⟩
      have hr_fin : r ≠ ⊤ := ne_top_of_lt (hr.trans_le le_top)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hαpos
        ((ENNReal.ofReal_lt_ofReal_iff hαpos).mp (by rwa [ENNReal.ofReal_toReal hr_fin])))
      have hq_pos : 0 < q := Rat.cast_pos.mp ((le_max_left 0 r.toReal).trans_lt hq1)
      have hq_sc := isStronglyConvexSet_mono (Rat.cast_pos.mpr hq_pos) hq2.le hsc
      have hsup : (if IsStronglyConvexSet (q : ℝ) (φ ω) then ENNReal.ofReal (q : ℝ) else 0) ≤
          α₀ ω := le_iSup (fun p : {p : ℚ // 0 < p} ↦
        if IsStronglyConvexSet (p.1 : ℝ) (φ ω) then ENNReal.ofReal (p.1 : ℝ) else 0) ⟨q, hq_pos⟩
      simp only [hq_sc, ↓reduceIte] at hsup
      exact (ENNReal.ofReal_toReal hr_fin ▸
        ENNReal.ofReal_le_ofReal ((le_max_right 0 r.toReal).trans hq1.le)).trans hsup
    · rw [isStronglyConvexSet_iff]; refine ⟨hpos, fun x hx y hy l hl z hz ↦ ?_⟩
      let aSeq : ℕ → ℝ := fun n ↦ α ω * (1 - ((n : ℝ) + 2)⁻¹)
      have hlim : Tendsto aSeq atTop (𝓝 (α ω)) := by
        have h1 := tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
        simpa [aSeq] using (tendsto_const_nhds (x := α ω)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
      refine (hcomp ω).isClosed.mem_of_tendsto ((by fun_prop : Continuous fun a : ℝ ↦ l • x +
        (1 - l) • y + (l * (1 - l) * (a / 2) * ‖x - y‖ ^ 2) • z).continuousAt.tendsto.comp hlim)
        (Eventually.of_forall fun n ↦ ?_)
      have hinv : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
      have ha : 0 < aSeq n := mul_pos hpos
        (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])))
      have hlt : aSeq n < α ω := by dsimp [aSeq]; nlinarith
      obtain ⟨q, hq⟩ := lt_iSup_iff.mp (((ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt).trans_le hle)
      have hq_sc : IsStronglyConvexSet (q.1 : ℝ) (φ ω) := by
        by_contra hnot; simp only [hnot, ↓reduceIte] at hq; exact not_lt_zero hq
      simp only [hq_sc, ↓reduceIte] at hq
      exact (isStronglyConvexSet_iff.mp (isStronglyConvexSet_mono ha
        ((ENNReal.ofReal_lt_ofReal_iff (Rat.cast_pos.mpr q.2)).mp hq).le hq_sc)).2
        x hx y hy l hl z hz]
  exact (measurableSet_lt measurable_const hα).inter
    (measurableSet_le (ENNReal.measurable_ofReal.comp hα) hα₀_meas)

end StrongConvexityMeasurability

section DilationErosionMeasurability

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [NormedSpace ℝ H] in
/-- `EQ:representationDilationBall`: $K \oplus \overline{B}(0, r) = \{x \mid h(x, K) \le r\}$. -/
theorem setDilation_closedBall_eq_infDist_le [ProperSpace H] {K : Set H}
    (hne : K.Nonempty) (hcl : IsClosed K) (r : ℝ) :
    setDilation K (Metric.closedBall (0 : H) r) = {x : H | Metric.infDist x K ≤ r} := by
  ext x; simp only [mem_setDilation_iff, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq]
  refine ⟨fun ⟨y, hyK, u, hu, h⟩ ↦ h ▸ (Metric.infDist_le_dist_of_mem hyK).trans
    (by simpa [dist_eq_norm] using hu), fun hinf ↦ ?_⟩
  obtain ⟨y, hyK, hxy⟩ := hcl.exists_infDist_eq_dist hne x
  exact ⟨y, hyK, x - y, by rwa [← dist_eq_norm, ← hxy], (add_sub_cancel y x).symm⟩
/-- `EQ:representationDistanceAsMax`: $h(x, K \oplus \overline{B}(0, r)) = \max(h(x, K) - r, 0)$. -/
theorem infDist_setDilation_closedBall [ProperSpace H] {K : Set H}
    (hne : K.Nonempty) (hcl : IsClosed K) {r : ℝ} (hr : 0 ≤ r) (x : H) :
    Metric.infDist x (setDilation K (Metric.closedBall (0 : H) r)) =
      max (Metric.infDist x K - r) 0 := by
  have hne_dil : (setDilation K (Metric.closedBall (0 : H) r)).Nonempty :=
    nonempty_setDilation hne (Metric.nonempty_closedBall.mpr hr)
  rw [setDilation_closedBall_eq_infDist_le hne hcl r] at hne_dil ⊢
  refine le_antisymm ?_ (max_le ((Metric.le_infDist hne_dil).mpr fun z hz ↦ by
    linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := z) (s := K),
      show Metric.infDist z K ≤ r from hz]) Metric.infDist_nonneg)
  by_cases hle : Metric.infDist x K ≤ r
  · rw [Metric.infDist_zero_of_mem (show x ∈ {z : H | Metric.infDist z K ≤ r} from hle)]
    exact le_max_right _ _
  · push Not at hle; obtain ⟨y, hyK, hxy⟩ := hcl.exists_infDist_eq_dist hne x
    have hd_pos : 0 < dist x y := by linarith
    set t := r / dist x y; let z : H := y + t • (x - y)
    have hz_mem : z ∈ {w : H | Metric.infDist w K ≤ r} :=
      (Metric.infDist_le_dist_of_mem hyK).trans (by
        rw [dist_eq_norm, show z - y = t • (x - y) by dsimp [z]; abel, norm_smul,
          Real.norm_of_nonneg (by positivity), ← dist_eq_norm, div_mul_cancel₀ r hd_pos.ne'])
    have hxz : dist x z = Metric.infDist x K - r := by
      rw [dist_eq_norm, show x - z = (1 - t) • (x - y) by dsimp [z]; module, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hd_pos).mpr (by linarith))),
        ← dist_eq_norm, sub_mul, one_mul, div_mul_cancel₀ r hd_pos.ne', hxy]
    exact (Metric.infDist_le_dist_of_mem hz_mem).trans (hxz ▸ le_max_left _ _)
/-- In a finite-dimensional real normed space, every closed-valued weakly measurable correspondence
is closed-measurable. -/
theorem isClosedMeasurable_of_isWeaklyMeasurable_finiteDimensional [FiniteDimensional ℝ H]
    {ψ : Ω → Set H} (hcl : ∀ ω, IsClosed (ψ ω)) (hψ : IsWeaklyMeasurable ψ) :
    IsClosedMeasurable ψ :=
  isClosedMeasurable_of_isWeaklyMeasurable_of_isClosed_properSpace hcl hψ
/-- `LEM:dilationErosionMeasurable` (dilation): $\varphi \oplus \overline{B}(0, \rho)$ is
closed-measurable. -/
theorem isClosedMeasurable_dilation_closedBall [FiniteDimensional ℝ H]
    {φ : Ω → Set H} {ρ : Ω → ℝ} (hne : ∀ ω, (φ ω).Nonempty) (hcl : ∀ ω, IsClosed (φ ω))
    (hφ : IsWeaklyMeasurable φ) (hρ_nn : ∀ ω, 0 ≤ ρ ω) (hρ_meas : Measurable ρ) :
    IsClosedMeasurable (fun ω ↦ setDilation (φ ω) (Metric.closedBall (0 : H) (ρ ω))) := by
  have hcl_dil : ∀ ω, IsClosed (setDilation (φ ω) (Metric.closedBall (0 : H) (ρ ω))) := fun ω ↦ by
    rw [setDilation_closedBall_eq_infDist_le (hne ω) (hcl ω) (ρ ω)]
    exact isClosed_le (Metric.continuous_infDist_pt (φ ω)) continuous_const
  have hne_dil : ∀ ω, (setDilation (φ ω) (Metric.closedBall (0 : H) (ρ ω))).Nonempty := fun ω ↦
    nonempty_setDilation (hne ω) (Metric.nonempty_closedBall.mpr (hρ_nn ω))
  have hφ_car := (isWeaklyMeasurable_iff_isCaratheodory_infDist hne).mp hφ
  refine isClosedMeasurable_of_isWeaklyMeasurable_finiteDimensional hcl_dil
    ((isWeaklyMeasurable_iff_isCaratheodory_infDist hne_dil).mpr ?_)
  rw [show (fun ω x ↦ Metric.infDist x (setDilation (φ ω) (Metric.closedBall (0 : H) (ρ ω)))) =
      fun ω x ↦ max (Metric.infDist x (φ ω) - ρ ω) 0 from
    funext fun ω ↦ funext fun x ↦ infDist_setDilation_closedBall (hne ω) (hcl ω) (hρ_nn ω) x]
  exact isCaratheodory_iff.mpr
    ⟨fun x ↦ (((isCaratheodory_iff.mp hφ_car).1 x).sub hρ_meas).max measurable_const,
      fun ω ↦ ((Metric.continuous_infDist_pt (φ ω)).sub continuous_const).max continuous_const⟩
/-- `LEM:dilationErosionMeasurable` (erosion): $\varphi \ominus \overline{B}(0, \rho)$ is
closed-measurable. -/
theorem isClosedMeasurable_erosion_closedBall [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H] {φ : Ω → Set H} {ρ : Ω → ℝ}
    (hne : ∀ ω, (φ ω).Nonempty) (hcl : ∀ ω, IsClosed (φ ω))
    (hφ : IsWeaklyMeasurable φ) (hρ_nn : ∀ ω, 0 ≤ ρ ω) (hρ_meas : Measurable ρ) :
    IsClosedMeasurable (fun ω ↦ setErosion (φ ω) (Metric.closedBall (0 : H) (ρ ω))) := by
  have hφ_car := (isWeaklyMeasurable_iff_isCaratheodory_infDist hne).mp hφ
  let B : Ω → Set H := fun ω ↦ Metric.closedBall (0 : H) (ρ ω)
  have hB_ne : ∀ ω, (B ω).Nonempty := fun ω ↦ Metric.nonempty_closedBall.mpr (hρ_nn ω)
  have hB_comp : ∀ ω, IsCompact (B ω) := fun ω ↦ isCompact_closedBall (0 : H) (ρ ω)
  have hB_weak : IsWeaklyMeasurable B := by
    rw [show B = fun ω ↦ setDilation ({0} : Set H) (Metric.closedBall (0 : H) (ρ ω)) from
      funext fun ω ↦ by ext x; simp [B]]
    exact isWeaklyMeasurable_of_isClosedMeasurable (isClosedMeasurable_dilation_closedBall
      (fun _ ↦ singleton_nonempty 0) (fun _ ↦ isClosed_singleton) (isWeaklyMeasurable_const {0})
      hρ_nn hρ_meas)
  let g₀ : H → Ω → H → ℝ := fun x ω u ↦ Metric.infDist (x + u) (φ ω)
  have hg₀_cont : ∀ x ω, Continuous (g₀ x ω) := fun x ω ↦
    (Metric.continuous_infDist_pt (φ ω)).comp (continuous_const.add continuous_id)
  let g₁ : Ω → H → ℝ := fun ω x ↦ correspondenceSup B (g₀ x) ω
  have hg₁_car : IsCaratheodory g₁ := isCaratheodory_iff.mpr
    ⟨fun x ↦ (measurableMaximumTheorem hB_ne hB_comp hB_weak (isCaratheodory_iff.mpr
      ⟨fun u ↦ (isCaratheodory_iff.mp hφ_car).1 (x + u), fun ω ↦ hg₀_cont x ω⟩)).1,
    fun ω ↦ Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun x' hx' ↦ by
      have hlip : ∀ a b : H, g₁ ω a ≤ g₁ ω b + dist a b := fun a b ↦
        correspondenceSup_le_of_forall_le (hB_ne ω) fun u hu ↦ by
          have h1 : g₀ a ω u ≤ g₀ b ω u + dist a b := by
            simpa [g₀, dist_eq_norm] using
              Metric.infDist_le_infDist_add_dist (x := a + u) (y := b + u) (s := φ ω)
          linarith [le_correspondenceSup_of_mem (hB_comp ω) (hg₀_cont b ω).continuousOn hu]
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hlip x x', dist_comm x' x], by linarith [hlip x' x]⟩⟩⟩
  rw [isClosedMeasurable_iff]; intro F hF
  rw [show lowerInverse (fun ω ↦ setErosion (φ ω) (B ω)) F =
      ⋃ n : ℕ, lowerInverse (fun ω ↦ setErosion (φ ω) (B ω)) (F ∩ Metric.closedBall (0 : H) n) by
    ext ω; simp only [mem_lowerInverse_iff, Set.mem_iUnion, Set.Nonempty, Set.mem_inter_iff,
      Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun ⟨x, hxE, hxF⟩ ↦ ⟨⌈‖x‖⌉₊, x, hxE, hxF, Nat.le_ceil _⟩,
      fun ⟨_, x, hxE, hxF, _⟩ ↦ ⟨x, hxE, hxF⟩⟩]
  refine MeasurableSet.iUnion fun n ↦ ?_
  set K := F ∩ Metric.closedBall (0 : H) n
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : H) n).inter_left hF
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · rw [hKe]; simp [lowerInverse_def]
  · let gneg : Ω → H → ℝ := fun ω x ↦ -g₁ ω x; let cK : Ω → Set H := fun _ ↦ K
    have hgneg_car : IsCaratheodory gneg := isCaratheodory_iff.mpr
      ⟨fun x ↦ ((isCaratheodory_iff.mp hg₁_car).1 x).neg,
        fun ω ↦ ((isCaratheodory_iff.mp hg₁_car).2 ω).neg⟩
    have hm₁ := (measurableMaximumTheorem (fun _ ↦ hKne) (fun _ ↦ hK_comp)
      (isWeaklyMeasurable_const K) hgneg_car).1 (measurableSet_singleton 0)
    rwa [show correspondenceSup cK gneg ⁻¹' {0} = lowerInverse (fun ω ↦ setErosion (φ ω) (B ω)) K
      by ext ω; simp only [mem_lowerInverse_iff, Set.mem_preimage, Set.mem_singleton_iff]
         have hg₁_nn : ∀ x : H, 0 ≤ g₁ ω x := fun x ↦ by
           obtain ⟨u, hu⟩ := hB_ne ω
           exact Metric.infDist_nonneg.trans
             (le_correspondenceSup_of_mem (hB_comp ω) (hg₀_cont x ω).continuousOn hu)
         have hg₁_zero : ∀ x : H, g₁ ω x = 0 ↔ x ∈ setErosion (φ ω) (B ω) := fun x ↦ by
           rw [mem_setErosion_iff]
           exact ⟨fun hx0 u hu ↦ ((hcl ω).mem_iff_infDist_zero (hne ω)).mpr (le_antisymm
               (hx0 ▸ le_correspondenceSup_of_mem (hB_comp ω) (hg₀_cont x ω).continuousOn hu)
               Metric.infDist_nonneg),
             fun hx ↦ le_antisymm (correspondenceSup_le_of_forall_le (hB_ne ω) fun u hu ↦
               (Metric.infDist_zero_of_mem (hx u hu)).le) (hg₁_nn x)⟩
         refine ⟨fun hm0 ↦ ?_, fun ⟨x, hxE, hxK⟩ ↦ le_antisymm
           (correspondenceSup_le_of_forall_le hKne fun y _ ↦ neg_nonpos.mpr (hg₁_nn y)) ?_⟩
         · obtain ⟨x, hxK, hmax⟩ := hK_comp.exists_isMaxOn hKne
             ((isCaratheodory_iff.mp hgneg_car).2 ω).continuousOn
           have hx_eq := eq_correspondenceSup_of_mem_argmaxCorrespondence (Γ := cK) hK_comp
             ((isCaratheodory_iff.mp hgneg_car).2 ω).continuousOn ⟨hxK, hmax⟩
           exact ⟨x, (hg₁_zero x).mp (neg_eq_zero.mp (hm0 ▸ hx_eq)), hxK⟩
         · have hle := le_correspondenceSup_of_mem (Γ := cK) hK_comp
             ((isCaratheodory_iff.mp hgneg_car).2 ω).continuousOn hxK
           change -g₁ ω x ≤ _ at hle; rwa [(hg₁_zero x).mpr hxE, neg_zero] at hle] at hm₁

end DilationErosionMeasurability

section DomainExtensionAndContraction

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- `EQ:extensionMap`: $\mathbf{D}^+_n(\omega) = \mathbf{D}_n(\omega) \oplus
\overline{B}(0, d_H(\mathbf{D}_n(\omega), D))$. -/
def domainExtension (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H) (n : ℕ) (ω : Ω) :
    ConvexBody H :=
  dilationBody (Dproc n ω) (ConvexBody.closedBall (0 : H) _ (dist_nonneg (x := Dproc n ω) (y := D)))
/-- Carrier of `domainExtension`. -/
@[simp] theorem coe_domainExtension (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H) (n : ℕ)
    (ω : Ω) : (domainExtension Dproc D n ω : Set H) =
      setDilation (Dproc n ω : Set H) (Metric.closedBall (0 : H) (dist (Dproc n ω) D)) := by
  simp [domainExtension]
/-- `LEM:hausdorffExtensionBounds` (measurability of $\mathbf{D}^+$). -/
theorem measurable_domainExtension [MeasurableSpace Ω] [MeasurableSpace (ConvexBody H)]
    [BorelSpace (ConvexBody H)] {Dproc : ℕ → Ω → ConvexBody H} (D : ConvexBody H)
    (hDproc : ∀ n, Measurable (Dproc n)) (n : ℕ) : Measurable (domainExtension Dproc D n) := by
  rw [measurable_convexBody_iff_isClosedMeasurable,
    show (fun ω ↦ (domainExtension Dproc D n ω : Set H)) =
      fun ω ↦ setDilation (Dproc n ω : Set H) (Metric.closedBall (0 : H) (dist (Dproc n ω) D)) from
    funext fun ω ↦ coe_domainExtension Dproc D n ω]
  exact isClosedMeasurable_dilation_closedBall (fun ω ↦ (Dproc n ω).nonempty)
    (fun ω ↦ (Dproc n ω).isClosed)
    ((measurable_convexBody_iff_isWeaklyMeasurable (Dproc n)).mp (hDproc n))
    (fun _ ↦ dist_nonneg) ((continuous_id.dist continuous_const).measurable.comp (hDproc n))
private lemma subset_dilation_closedBall_of_dist_le (K D : ConvexBody H) {r : ℝ}
    (hdr : dist K D ≤ r) : (D : Set H) ⊆ setDilation (K : Set H) (Metric.closedBall (0 : H) r) :=
  fun x hx ↦ by
    rw [setDilation_closedBall_eq_infDist_le K.nonempty K.isClosed r]
    exact (show Metric.infDist x (K : Set H) ≤ dist K D by
      rw [dist_comm, ← hausdorffDist_convexBody_eq_dist]
      exact Metric.infDist_le_hausdorffDist_of_mem hx ConvexBody.hausdorffEDist_ne_top).trans hdr
/-- `LEM:hausdorffExtensionBounds` (outer containment): $D \subseteq \mathbf{D}^+_n(\omega)$. -/
theorem subset_domainExtension (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H) (n : ℕ) (ω : Ω) :
    (D : Set H) ⊆ (domainExtension Dproc D n ω : Set H) := by
  rw [coe_domainExtension]; exact subset_dilation_closedBall_of_dist_le (Dproc n ω) D le_rfl
/-- `LEM:hausdorffExtensionBounds`: $\mathbf{D}^+$ satisfies Assumption 5 with $\delta = 0$. -/
theorem assumpOuterDomain_domainExtension [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H) :
    AssumpOuterDomain P (domainExtension Dproc D) D 0 := by
  rw [assumpOuterDomain_iff]; refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
  rw [show eventOuterContainment (domainExtension Dproc D) D = Set.univ by
    ext ω; rw [mem_eventOuterContainment_iff]
    exact ⟨fun _ ↦ mem_univ ω, fun _ n ↦ subset_domainExtension Dproc D (n + 1) ω⟩,
    measure_univ, sub_zero, ENNReal.ofReal_one]
/-- Dilating a `ConvexBody H` by $\overline{B}(0, r)$ ($r \ge 0$) shifts Hausdorff distance by
at most $r$. -/
theorem dist_dilationBody_closedBall_le (K : ConvexBody H) {r : ℝ} (hr : 0 ≤ r) :
    dist (dilationBody K (ConvexBody.closedBall (0 : H) _ hr)) K ≤ r := by
  rw [← hausdorffDist_convexBody_eq_dist]
  refine Metric.hausdorffDist_le_of_infDist hr (fun y hy ↦ by
    rwa [coe_dilationBody, ConvexBody.coe_closedBall,
      setDilation_closedBall_eq_infDist_le K.nonempty K.isClosed r] at hy) fun x hx ↦ by
    have hxmem : x ∈ (dilationBody K (ConvexBody.closedBall (0 : H) _ hr) : Set H) :=
      ⟨x, hx, 0, by rw [ConvexBody.coe_closedBall]; exact Metric.mem_closedBall_self hr,
        (add_zero x).symm⟩
    rwa [Metric.infDist_zero_of_mem hxmem]
/-- `LEM:hausdorffExtensionBounds`: $d_H(\mathbf{D}^+_n, D) \le 2 d_H(\mathbf{D}_n, D)$. -/
theorem dist_domainExtension_le (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H) (n : ℕ) (ω : Ω) :
    dist (domainExtension Dproc D n ω) D ≤ 2 * dist (Dproc n ω) D := by
  linarith [dist_triangle (domainExtension Dproc D n ω) (Dproc n ω) D,
    show dist (domainExtension Dproc D n ω) (Dproc n ω) ≤ dist (Dproc n ω) D from
      dist_dilationBody_closedBall_le (Dproc n ω) (dist_nonneg (x := Dproc n ω) (y := D))]
/-- `LEM:hausdorffExtensionBounds` (probabilistic extension bound): probability $1$. -/
theorem prob_dist_domainExtension_le [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H) :
    P {ω : Ω | ∀ n : ℕ, dist (domainExtension Dproc D (n + 1) ω) D ≤
      2 * dist (Dproc (n + 1) ω) D} = 1 := by
  rw [show {ω : Ω | ∀ n : ℕ, dist (domainExtension Dproc D (n + 1) ω) D ≤
      2 * dist (Dproc (n + 1) ω) D} = Set.univ by ext ω; simp [dist_domainExtension_le],
    measure_univ]
omit [FiniteDimensional ℝ H] in
/-- Event $A$ from `\eqref{EQ:diameterBound}`. -/
def eventDiameterBound (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H)
    (αProc : ℕ → Ω → ℝ) : Set Ω :=
  ⋂ n : ℕ, {ω : Ω | IsStronglyConvexSet (αProc (n + 1) ω) (Dproc (n + 1) ω : Set H) ∧
    (16 / αProc (n + 1) ω) * dist (Dproc (n + 1) ω) D ≤ Metric.diam (Dproc (n + 1) ω : Set H) ^ 2}
omit [FiniteDimensional ℝ H] in
/-- Definitional unfolding of `eventDiameterBound`. -/
theorem eventDiameterBound_def (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H)
    (αProc : ℕ → Ω → ℝ) : eventDiameterBound Dproc D αProc =
      ⋂ n : ℕ, {ω : Ω | IsStronglyConvexSet (αProc (n + 1) ω) (Dproc (n + 1) ω : Set H) ∧
        (16 / αProc (n + 1) ω) * dist (Dproc (n + 1) ω) D ≤
          Metric.diam (Dproc (n + 1) ω : Set H) ^ 2} := by rfl
omit [FiniteDimensional ℝ H] in
/-- Membership characterization for `eventDiameterBound`. -/
@[simp] theorem mem_eventDiameterBound_iff {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H}
    {αProc : ℕ → Ω → ℝ} {ω : Ω} : ω ∈ eventDiameterBound Dproc D αProc ↔
      ∀ n : ℕ, IsStronglyConvexSet (αProc (n + 1) ω) (Dproc (n + 1) ω : Set H) ∧
        (16 / αProc (n + 1) ω) * dist (Dproc (n + 1) ω) D ≤
          Metric.diam (Dproc (n + 1) ω : Set H) ^ 2 := by simp [eventDiameterBound]
omit [FiniteDimensional ℝ H] in
/-- Continuity of `K ↦ Metric.diam (K : Set H)` on `ConvexBody H` (2-Lipschitz). -/
theorem continuous_diam_convexBody :
    Continuous (fun K : ConvexBody H ↦ Metric.diam (K : Set H)) := by
  refine Metric.continuous_iff.mpr fun K ε hε ↦ ⟨ε / 2, half_pos hε, fun L hL ↦ ?_⟩
  have hle : ∀ A B : ConvexBody H,
      Metric.diam (A : Set H) ≤ Metric.diam (B : Set H) + 2 * dist A B := fun A B ↦
    Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ by
      obtain ⟨x', hx', hxx'⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
      obtain ⟨y', hy', hyy'⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty y
      have hdx : dist x x' ≤ dist A B := hxx' ▸ hausdorffDist_convexBody_eq_dist A B ▸
        Metric.infDist_le_hausdorffDist_of_mem hx ConvexBody.hausdorffEDist_ne_top
      have hdy : dist y y' ≤ dist A B := hyy' ▸ hausdorffDist_convexBody_eq_dist A B ▸
        Metric.infDist_le_hausdorffDist_of_mem hy ConvexBody.hausdorffEDist_ne_top
      linarith [dist_triangle x x' y, dist_triangle x' y' y, dist_comm y' y,
        Metric.dist_le_diam_of_mem B.isBounded hx' hy']
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hle K L, dist_comm L K], by linarith [hle L K]⟩
/-- Measurability of `eventDiameterBound` (Appendix B.3). -/
theorem measurableSet_eventDiameterBound [MeasurableSpace Ω] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (ConvexBody H)] [BorelSpace (ConvexBody H)]
    {Dproc : ℕ → Ω → ConvexBody H} (D : ConvexBody H) {αProc : ℕ → Ω → ℝ}
    (hDproc : ∀ n, Measurable (Dproc n)) (hα : ∀ n, Measurable (αProc n)) :
    MeasurableSet (eventDiameterBound Dproc D αProc) :=
  MeasurableSet.iInter fun n ↦
    (measurableSet_isStronglyConvexSet_rand (fun ω ↦ (Dproc (n + 1) ω).nonempty)
      (fun ω ↦ (Dproc (n + 1) ω).isCompact)
      ((measurable_convexBody_iff_isWeaklyMeasurable (Dproc (n + 1))).mp (hDproc (n + 1)))
      (hα (n + 1))).inter
    (measurableSet_le ((measurable_const.div (hα (n + 1))).mul
      ((continuous_id.dist continuous_const).measurable.comp (hDproc (n + 1))))
      ((continuous_diam_convexBody.measurable.comp (hDproc (n + 1))).pow_const 2))
private lemma nonempty_erosion_closedBall_of_diam_bound {K : ConvexBody H} {α r : ℝ}
    (hr : 0 ≤ r) (hsc : IsStronglyConvexSet α (K : Set H))
    (hdiam : (16 / α) * r ≤ Metric.diam (K : Set H) ^ 2) :
    (setErosion (K : Set H) (ConvexBody.closedBall (0 : H) _ hr : Set H)).Nonempty := by
  refine nonempty_setErosion_of_isStronglyConvexSet K (ConvexBody.closedBall (0 : H) _ hr) hsc ?_
  rw [ConvexBody.coe_closedBall]
  calc (8 / α) * Metric.diam (Metric.closedBall (0 : H) r)
      ≤ (8 / α) * (2 * r) := mul_le_mul_of_nonneg_left (Metric.diam_closedBall hr)
        (div_nonneg (by norm_num) (isStronglyConvexSet_iff.mp hsc).1.le)
    _ = (16 / α) * r := by ring
    _ ≤ Metric.diam (K : Set H) ^ 2 := hdiam
/-- `EQ:contractionMap`: $\mathbf{D}^-_n(\omega) = \mathbf{1}_A(\omega) \cdot
(\mathbf{D}_n(\omega) \ominus \overline{B}(0, d_H(\mathbf{D}_n(\omega), D)))$ for $n \ge 1$. -/
def domainContraction (Dproc : ℕ → Ω → ConvexBody H) (D : ConvexBody H)
    (αProc : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ConvexBody H := by
  classical
  exact match n with
  | 0 => 0
  | k + 1 => if hω : ω ∈ eventDiameterBound Dproc D αProc then
      erosionBody (Dproc (k + 1) ω) (ConvexBody.closedBall (0 : H) _ dist_nonneg)
        (nonempty_erosion_closedBall_of_diam_bound dist_nonneg
          ((mem_eventDiameterBound_iff.mp hω) k).1 ((mem_eventDiameterBound_iff.mp hω) k).2)
    else 0
/-- Carrier of `domainContraction` on `eventDiameterBound` for $n + 1$. -/
theorem coe_domainContraction_of_mem {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H}
    {αProc : ℕ → Ω → ℝ} {ω : Ω} (hω : ω ∈ eventDiameterBound Dproc D αProc) (n : ℕ) :
    (domainContraction Dproc D αProc (n + 1) ω : Set H) =
      setErosion (Dproc (n + 1) ω : Set H)
        (Metric.closedBall (0 : H) (dist (Dproc (n + 1) ω) D)) := by
  classical
  simp only [domainContraction, hω, ↓reduceDIte, coe_erosionBody, ConvexBody.coe_closedBall]
/-- `LEM:hausdorffExtensionBounds` (measurability of $\mathbf{D}^-$). -/
theorem measurable_domainContraction [MeasurableSpace Ω] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (ConvexBody H)] [BorelSpace (ConvexBody H)]
    {Dproc : ℕ → Ω → ConvexBody H} (D : ConvexBody H) {αProc : ℕ → Ω → ℝ}
    (hDproc : ∀ n, Measurable (Dproc n)) (hα : ∀ n, Measurable (αProc n)) (n : ℕ) :
    Measurable (domainContraction Dproc D αProc n) := by
  classical
  cases n with
  | zero => exact measurable_const
  | succ k =>
    rw [measurable_convexBody_iff_isClosedMeasurable]
    have hdist : Measurable (fun ω ↦ dist (Dproc (k + 1) ω) D) :=
      (continuous_id.dist continuous_const).measurable.comp (hDproc (k + 1))
    have heros := isClosedMeasurable_erosion_closedBall (fun ω ↦ (Dproc (k + 1) ω).nonempty)
      (fun ω ↦ (Dproc (k + 1) ω).isClosed)
      ((measurable_convexBody_iff_isWeaklyMeasurable (Dproc (k + 1))).mp (hDproc (k + 1)))
      (fun _ ↦ dist_nonneg) hdist
    rw [show (fun ω ↦ (domainContraction Dproc D αProc (k + 1) ω : Set H)) =
        fun ω ↦ if ω ∈ eventDiameterBound Dproc D αProc then
          setErosion (Dproc (k + 1) ω : Set H)
            (Metric.closedBall (0 : H) (dist (Dproc (k + 1) ω) D))
        else ({0} : Set H) by
      funext ω; by_cases hω : ω ∈ eventDiameterBound Dproc D αProc
      · simp only [hω, ↓reduceIte, coe_domainContraction_of_mem hω]
      · simp only [domainContraction, hω, ↓reduceDIte, ↓reduceIte, ConvexBody.coe_zero]; rfl]
    exact isClosedMeasurable_ite_const heros (measurableSet_eventDiameterBound D hDproc hα) {0}
omit [FiniteDimensional ℝ H] in
/-- Hilbert-space erosion inclusion: $d_H(K, D) \le r \implies K \ominus \overline{B}(0, r)
\subseteq D$. -/
theorem setErosion_closedBall_subset_of_dist_le (K D : ConvexBody H) {r : ℝ}
    (hdr : dist K D ≤ r) : setErosion (K : Set H) (Metric.closedBall (0 : H) r) ⊆ (D : Set H) := by
  intro x hx; obtain ⟨y, hyD, hxy⟩ := D.isCompact.exists_infDist_eq_dist D.nonempty x
  by_cases hxy0 : x = y
  · rwa [hxy0]
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy0)
    have hr_nn : 0 ≤ r := dist_nonneg.trans hdr; set u := ‖x - y‖⁻¹ • (x - y)
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
    let z : H := x + r • u
    have hz_inf : Metric.infDist z (D : Set H) ≤ r :=
      (hausdorffDist_convexBody_eq_dist K D ▸ Metric.infDist_le_hausdorffDist_of_mem
        (mem_setErosion_iff.mp hx (r • u) (by rw [Metric.mem_closedBall, dist_zero_right,
          norm_smul, Real.norm_of_nonneg hr_nn, hu, mul_one]))
        ConvexBody.hausdorffEDist_ne_top).trans hdr
    have hz_ge : r + ‖x - y‖ ≤ Metric.infDist z (D : Set H) :=
      (Metric.le_infDist D.nonempty).mpr fun w hwD ↦ by
        have hzy : z - y = (r + ‖x - y‖) • u := by
          have hxy_u : ‖x - y‖ • u = x - y := by
            dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
          calc z - y = (x - y) + r • u := by dsimp [z]; abel
            _ = ‖x - y‖ • u + r • u := by rw [hxy_u]
            _ = (r + ‖x - y‖) • u := by module
        have hwu : ⟪w - y, u⟫ ≤ 0 := by
          dsimp [u]; rw [real_inner_smul_right]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le)
            (inner_sub_le_zero_of_infDist_eq_dist D.convex hyD hxy hwD)
        have hinner : r + ‖x - y‖ ≤ ⟪z - w, u⟫ := by
          rw [show z - w = (z - y) - (w - y) by abel, inner_sub_left, hzy, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hu, one_pow, mul_one]; linarith
        have hcs : ⟪z - w, u⟫ ≤ ‖z - w‖ := by simpa [hu] using real_inner_le_norm (z - w) u
        rw [dist_eq_norm]; linarith
    linarith
/-- `LEM:hausdorffExtensionBounds` (inner containment on $A$). -/
theorem domainContraction_subset {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H}
    {αProc : ℕ → Ω → ℝ} {ω : Ω} (hω : ω ∈ eventDiameterBound Dproc D αProc) (n : ℕ) :
    (domainContraction Dproc D αProc (n + 1) ω : Set H) ⊆ (D : Set H) := by
  rw [coe_domainContraction_of_mem hω n]
  exact setErosion_closedBall_subset_of_dist_le (Dproc (n + 1) ω) D le_rfl
/-- `LEM:hausdorffExtensionBounds`: $\mathbf{D}^-$ satisfies Assumption 6 with $\delta = \gamma$. -/
theorem assumpInnerDomain_domainContraction [MeasurableSpace Ω] (P : Measure Ω)
    {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H} {αProc : ℕ → Ω → ℝ} {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hA : ENNReal.ofReal (1 - γ) ≤ P (eventDiameterBound Dproc D αProc)) :
    AssumpInnerDomain P (domainContraction Dproc D αProc) D γ := by
  rw [assumpInnerDomain_iff]
  exact ⟨hγ, hA.trans (measure_mono fun _ hω ↦ mem_eventInnerContainment_iff.mpr
    (domainContraction_subset hω))⟩
/-- Hausdorff distance bound for strong-convex erosion:
$d_H(K \ominus \overline{B}(0, r), K) \le \sqrt{\frac{8}{\alpha} r}$. -/
theorem dist_erosionBody_closedBall_le (K : ConvexBody H) {α r : ℝ}
    (hKsc : IsStronglyConvexSet α (K : Set H)) (hr : 0 ≤ r)
    (hne : (setErosion (K : Set H) (ConvexBody.closedBall (0 : H) _ hr : Set H)).Nonempty) :
    dist (erosionBody K (ConvexBody.closedBall (0 : H) _ hr) hne) K ≤ Real.sqrt ((8 / α) * r) := by
  let E := erosionBody K (ConvexBody.closedBall (0 : H) _ hr) hne
  have hEK : (E : Set H) ⊆ (K : Set H) := fun z hz ↦ by
    rw [coe_erosionBody, mem_setErosion_iff] at hz
    simpa using hz 0 (by rw [ConvexBody.coe_closedBall]; exact Metric.mem_closedBall_self hr)
  rw [← hausdorffDist_convexBody_eq_dist]
  refine Metric.hausdorffDist_le_of_infDist (Real.sqrt_nonneg _)
    (fun z hz ↦ by rw [Metric.infDist_zero_of_mem (hEK hz)]; exact Real.sqrt_nonneg _)
    fun x hxK ↦ ?_
  obtain ⟨y, hyE, hxy⟩ := E.isCompact.exists_infDist_eq_dist E.nonempty x
  rw [hxy]; by_contra hgt; push Not at hgt
  have hα := (isStronglyConvexSet_iff.mp hKsc).1
  have hsq : (8 / α) * r < dist x y ^ 2 := by
    have h1 := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hball_le : r ≤ (α / 8) * ‖x - y‖ ^ 2 := by
    rw [← dist_eq_norm]
    have hm := mul_le_mul_of_nonneg_left hsq.le (by positivity : 0 ≤ α / 8)
    rwa [show (α / 8) * ((8 / α) * r) = r by field_simp] at hm
  set m := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hmE : m ∈ (E : Set H) := by
    rw [coe_erosionBody, mem_setErosion_iff]
    intro u hu
    rw [ConvexBody.coe_closedBall, Metric.mem_closedBall, dist_zero_right] at hu
    apply closedBall_midpoint_subset_of_isStronglyConvexSet K.convex hKsc hxK (hEK hyE)
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hu.trans hball_le
  have hdist_m : dist x m = (1 / 2 : ℝ) * dist x y := by
    rw [dist_eq_norm, dist_eq_norm,
      show x - m = (1 / 2 : ℝ) • (x - y) by dsimp [m]; module, norm_smul]; norm_num
  have hpos : 0 < dist x y := (Real.sqrt_nonneg _).trans_lt hgt
  linarith [show dist x y ≤ dist x m from hxy ▸ Metric.infDist_le_dist_of_mem hmE]
/-- `LEM:hausdorffExtensionBounds` (pointwise contraction bound on $A$). -/
theorem dist_domainContraction_le {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H}
    {αProc : ℕ → Ω → ℝ} {ω : Ω} (hω : ω ∈ eventDiameterBound Dproc D αProc) (n : ℕ) :
    dist (domainContraction Dproc D αProc (n + 1) ω) D ≤
      dist (Dproc (n + 1) ω) D +
        Real.sqrt ((8 / αProc (n + 1) ω) * dist (Dproc (n + 1) ω) D) := by
  have hne := nonempty_erosion_closedBall_of_diam_bound
    (dist_nonneg (x := Dproc (n + 1) ω) (y := D))
    ((mem_eventDiameterBound_iff.mp hω) n).1 ((mem_eventDiameterBound_iff.mp hω) n).2
  rw [show domainContraction Dproc D αProc (n + 1) ω =
      erosionBody (Dproc (n + 1) ω) (ConvexBody.closedBall (0 : H) _ dist_nonneg) hne by
    ext x; rw [coe_domainContraction_of_mem hω n, coe_erosionBody, ConvexBody.coe_closedBall]]
  linarith [dist_triangle (erosionBody (Dproc (n + 1) ω)
      (ConvexBody.closedBall (0 : H) _ dist_nonneg) hne) (Dproc (n + 1) ω) D,
    dist_erosionBody_closedBall_le (Dproc (n + 1) ω) ((mem_eventDiameterBound_iff.mp hω) n).1
      (dist_nonneg (x := Dproc (n + 1) ω) (y := D)) hne]
/-- `LEM:hausdorffExtensionBounds` (probabilistic contraction bound, prob $\ge 1 - \gamma$). -/
theorem prob_dist_domainContraction_le [MeasurableSpace Ω] (P : Measure Ω)
    {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H} {αProc : ℕ → Ω → ℝ} {γ : ℝ}
    (hA : ENNReal.ofReal (1 - γ) ≤ P (eventDiameterBound Dproc D αProc)) :
    ENNReal.ofReal (1 - γ) ≤
      P {ω : Ω | ∀ n : ℕ, dist (domainContraction Dproc D αProc (n + 1) ω) D ≤
        dist (Dproc (n + 1) ω) D +
          Real.sqrt ((8 / αProc (n + 1) ω) * dist (Dproc (n + 1) ω) D)} :=
  hA.trans (measure_mono fun _ hω n ↦ dist_domainContraction_le hω n)

end DomainExtensionAndContraction

section PracticalSetting

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- `REM:practicalSetting`: surrogate extension with deterministic radius schedule $r_n \ge 0$. -/
def surrogateExtension (Dproc : ℕ → Ω → ConvexBody H) {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n)
    (n : ℕ) (ω : Ω) : ConvexBody H :=
  dilationBody (Dproc n ω) (ConvexBody.closedBall (0 : H) _ (hr n))
/-- Carrier of `surrogateExtension`. -/
@[simp] theorem coe_surrogateExtension (Dproc : ℕ → Ω → ConvexBody H) {r : ℕ → ℝ}
    (hr : ∀ n, 0 ≤ r n) (n : ℕ) (ω : Ω) : (surrogateExtension Dproc hr n ω : Set H) =
      setDilation (Dproc n ω : Set H) (Metric.closedBall (0 : H) (r n)) := by
  simp [surrogateExtension]
/-- `REM:practicalSetting` (surrogate extension): outer containment and Hausdorff error bounds
whenever $d_H(\mathbf{D}_{n+1}(\omega), D) \le r_{n+1}$. -/
theorem surrogateExtension_subset_and_dist_le {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H}
    {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) {n : ℕ} {ω : Ω}
    (hbd : dist (Dproc (n + 1) ω) D ≤ r (n + 1)) :
    (D : Set H) ⊆ (surrogateExtension Dproc hr (n + 1) ω : Set H) ∧
    dist (surrogateExtension Dproc hr (n + 1) ω) D ≤ dist (Dproc (n + 1) ω) D + r (n + 1) ∧
    dist (surrogateExtension Dproc hr (n + 1) ω) D ≤ 2 * r (n + 1) := by
  have htri := dist_triangle (surrogateExtension Dproc hr (n + 1) ω) (Dproc (n + 1) ω) D
  have hdil : dist (surrogateExtension Dproc hr (n + 1) ω) (Dproc (n + 1) ω) ≤ r (n + 1) :=
    dist_dilationBody_closedBall_le (Dproc (n + 1) ω) (hr (n + 1))
  exact ⟨by rw [coe_surrogateExtension]; exact subset_dilation_closedBall_of_dist_le _ D hbd,
    by linarith, by linarith⟩
omit [FiniteDimensional ℝ H] in
/-- Event for the surrogate contraction schedule $r : \mathbb{N} \to \mathbb{R}_{\ge 0}$. -/
def eventSurrogateDiameterBound (Dproc : ℕ → Ω → ConvexBody H) (αProc : ℕ → Ω → ℝ)
    (r : ℕ → ℝ) : Set Ω :=
  ⋂ n : ℕ, {ω : Ω | IsStronglyConvexSet (αProc (n + 1) ω) (Dproc (n + 1) ω : Set H) ∧
    (16 / αProc (n + 1) ω) * r (n + 1) ≤ Metric.diam (Dproc (n + 1) ω : Set H) ^ 2}
omit [FiniteDimensional ℝ H] in
/-- Membership characterization for `eventSurrogateDiameterBound`. -/
@[simp] theorem mem_eventSurrogateDiameterBound_iff {Dproc : ℕ → Ω → ConvexBody H}
    {αProc : ℕ → Ω → ℝ} {r : ℕ → ℝ} {ω : Ω} : ω ∈ eventSurrogateDiameterBound Dproc αProc r ↔
      ∀ n : ℕ, IsStronglyConvexSet (αProc (n + 1) ω) (Dproc (n + 1) ω : Set H) ∧
        (16 / αProc (n + 1) ω) * r (n + 1) ≤ Metric.diam (Dproc (n + 1) ω : Set H) ^ 2 := by
  simp [eventSurrogateDiameterBound]
/-- `REM:practicalSetting`: surrogate contraction with deterministic radius schedule $r_n \ge 0$. -/
def surrogateContraction (Dproc : ℕ → Ω → ConvexBody H) (αProc : ℕ → Ω → ℝ)
    {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) (n : ℕ) (ω : Ω) : ConvexBody H := by
  classical
  exact match n with
  | 0 => 0
  | k + 1 => if hω : ω ∈ eventSurrogateDiameterBound Dproc αProc r then
      erosionBody (Dproc (k + 1) ω) (ConvexBody.closedBall (0 : H) _ (hr (k + 1)))
        (nonempty_erosion_closedBall_of_diam_bound (hr (k + 1))
          ((mem_eventSurrogateDiameterBound_iff.mp hω) k).1
          ((mem_eventSurrogateDiameterBound_iff.mp hω) k).2)
    else 0
/-- `REM:practicalSetting` (surrogate contraction): inner containment and Hausdorff error bound
whenever $d_H(\mathbf{D}_{n+1}(\omega), D) \le r_{n+1}$. -/
theorem surrogateContraction_subset_and_dist_le {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H}
    {αProc : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) {n : ℕ} {ω : Ω}
    (hω : ω ∈ eventSurrogateDiameterBound Dproc αProc r)
    (hbd : dist (Dproc (n + 1) ω) D ≤ r (n + 1)) :
    (surrogateContraction Dproc αProc hr (n + 1) ω : Set H) ⊆ (D : Set H) ∧
    dist (surrogateContraction Dproc αProc hr (n + 1) ω) D ≤
      dist (Dproc (n + 1) ω) D + Real.sqrt ((8 / αProc (n + 1) ω) * r (n + 1)) := by
  classical
  have hne := nonempty_erosion_closedBall_of_diam_bound (hr (n + 1))
    ((mem_eventSurrogateDiameterBound_iff.mp hω) n).1
    ((mem_eventSurrogateDiameterBound_iff.mp hω) n).2
  rw [show surrogateContraction Dproc αProc hr (n + 1) ω =
      erosionBody (Dproc (n + 1) ω) (ConvexBody.closedBall (0 : H) _ (hr (n + 1))) hne by
    simp only [surrogateContraction, hω, ↓reduceDIte]]
  exact ⟨by rw [coe_erosionBody, ConvexBody.coe_closedBall]
            exact setErosion_closedBall_subset_of_dist_le _ D hbd,
    by linarith [dist_triangle (erosionBody (Dproc (n + 1) ω)
          (ConvexBody.closedBall (0 : H) _ (hr (n + 1))) hne) (Dproc (n + 1) ω) D,
        dist_erosionBody_closedBall_le (Dproc (n + 1) ω)
          ((mem_eventSurrogateDiameterBound_iff.mp hω) n).1 (hr (n + 1)) hne]⟩

end PracticalSetting

end Papers.arxiv_2606_03383
