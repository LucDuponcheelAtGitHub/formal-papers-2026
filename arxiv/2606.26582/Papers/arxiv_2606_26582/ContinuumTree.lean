module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Luckraz, "Time Structure in
   Infinite Extensive Games", arXiv:2606.26582 (v3), https://arxiv.org/abs/2606.26582v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricGraph.ContourTree
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2606_26582.Defs

/-!
# Continuum Rooted Real Trees from Excursion Functions

Formalization of Section 7 and the Appendix continuum-tree
proposition of Shravan Luckraz, "Time Structure in Infinite Extensive Games" (`arXiv:2606.26582v3`),
built directly on canonical `Metric.ContourTree` (`PaperLib.Analysis.MetricGraph.ContourTree`),
`PolishSpace`, `TauCeti.IsGeodesicSpace`, `Metric.IsRealTree`, and `Metric.metricSegment`.
Section 7 Examples 1–4 are in `Papers/arxiv_2606_26582/ContinuumTreeExamples.lean`.

## Main declarations

- `ExcursionFn`, `ExcursionFn.toContinuousMap`, `excursionExt`, `excursionMin`, `excursionDist`,
  `continuous_excursionDist`, `excursionDist_four_point`: excursion functions, real-line clamped
  extensions, interval minima, and $0$-hyperbolic contour pseudometric via `Metric.contourInf` /
  `Metric.contourDist`.
- `ExcursionTree`, `excursionTreeEquivContourTree`, `excursionProj`, `ExcursionTree.lift`,
  `excursionRoot`, `isQuotientMap_excursionProj`, `instCompactSpaceExcursionTree`,
  `instPolishSpaceExcursionTree`, `instIsGeodesicSpaceExcursionTree`,
  `instIsRealTreeExcursionTree`, `excursionTree_geodesicSegment_unique`,
  `appendix_prop_excursionTree_properties`: compact Polish quotient real tree $T_g$ delegated to
  `Metric.ContourTree`, and the Appendix proposition summarizing its properties.
- `TreePrefix`, `instIsStrictOrderTreePrefix`, `instPartialOrderExcursionTree`,
  `instOrderClosedTopologyExcursionTree`, `treePrefix_iff_exists_geodesic`,
  `treePrefix_iff_forall_geodesic`, `treeHeight`, `continuous_treeHeight`,
  `treeHeight_strictMono`: rooted prefix order and height clock.

## Source correspondence & notes

- `newtreeinfinite.tex` Section 7
  and Appendix (`Properties of continuum tree construction`).
- None in the core definitions of this file; see `ContinuumTreeExamples.lean` and
  `README.md` (`## Formalization Notes`) for Section 7 Example 3.
-/

public section

namespace Papers.arxiv_2606_26582

open Filter Metric Set Topology

section ExcursionMetric

/-- Continuous nonnegative excursion $g : [0, 1] \to \mathbb{R}_{\ge 0}$ with $g(0)=g(1)=0$. -/
@[ext]
structure ExcursionFn where
  /-- Underlying real-valued height function on `[0, 1]`. -/
  toFun : Icc (0 : ℝ) 1 → ℝ
  /-- Continuity on `[0, 1]`. -/
  continuous_toFun : Continuous toFun
  /-- Nonnegativity on `[0, 1]`. -/
  nonneg : ∀ t : Icc (0 : ℝ) 1, 0 ≤ toFun t
  /-- Left endpoint vanishes: $g(0) = 0$. -/
  map_zero : toFun 0 = 0
  /-- Right endpoint vanishes: $g(1) = 0$. -/
  map_one : toFun 1 = 0

namespace ExcursionFn

instance instFunLike : FunLike ExcursionFn (Icc (0 : ℝ) 1) ℝ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

instance instContinuousMapClass : ContinuousMapClass ExcursionFn (Icc (0 : ℝ) 1) ℝ where
  map_continuous g := g.continuous_toFun

/-- View an `ExcursionFn` as a bundled continuous map `C(Icc (0 : ℝ) 1, ℝ)`. -/
def toContinuousMap (g : ExcursionFn) : C(Icc (0 : ℝ) 1, ℝ) :=
  ⟨g.toFun, g.continuous_toFun⟩

/-- Evaluation of `ExcursionFn.toContinuousMap`. -/
@[simp, grind =] theorem toContinuousMap_apply (g : ExcursionFn) (t : Icc (0 : ℝ) 1) :
    g.toContinuousMap t = g t := by
  unfold toContinuousMap; rfl

/-- Coercion to `Icc (0 : ℝ) 1 → ℝ` agrees with `toFun`. -/
@[simp] theorem toFun_eq_coe (g : ExcursionFn) : g.toFun = g := rfl

/-- Evaluation of `ExcursionFn.mk`. -/
@[simp, grind =] theorem mk_apply (f : Icc (0 : ℝ) 1 → ℝ) (hc : Continuous f) (hn : ∀ t, 0 ≤ f t)
    (h0 : f 0 = 0) (h1 : f 1 = 0) (t : Icc (0 : ℝ) 1) :
    ExcursionFn.mk f hc hn h0 h1 t = f t := rfl

/-- Continuity of an `ExcursionFn`. -/
protected theorem continuous (g : ExcursionFn) : Continuous g := g.continuous_toFun

/-- Nonnegativity of an `ExcursionFn`. -/
theorem apply_nonneg (g : ExcursionFn) (t : Icc (0 : ℝ) 1) : 0 ≤ g t := g.nonneg t

/-- Left boundary evaluation $g(0) = 0$. -/
@[simp, grind =] theorem apply_zero (g : ExcursionFn) : g 0 = 0 := g.map_zero

/-- Right boundary evaluation $g(1) = 0$. -/
@[simp, grind =] theorem apply_one (g : ExcursionFn) : g 1 = 0 := g.map_one

end ExcursionFn

/-- Continuous extension of an `ExcursionFn` to `ℝ` obtained by clamping to `[0, 1]`. -/
noncomputable def excursionExt (g : ExcursionFn) (t : ℝ) : ℝ :=
  g ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Definitional expansion of `excursionExt`. -/
theorem excursionExt_def (g : ExcursionFn) (t : ℝ) :
    excursionExt g t =
      g ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ := by
  unfold excursionExt; rfl

/-- On `[0, 1]`, `excursionExt g t.1` agrees with `g t`. -/
@[simp, grind =]
theorem excursionExt_apply (g : ExcursionFn) (t : Icc (0 : ℝ) 1) :
    excursionExt g t.1 = g t := by
  rw [excursionExt_def]
  congr 1
  ext
  dsimp only
  rw [min_eq_right t.2.2, max_eq_right t.2.1]

/-- Global continuity of `excursionExt g`. -/
theorem continuous_excursionExt (g : ExcursionFn) : Continuous (excursionExt g) := by
  have hclamp : Continuous (fun t : ℝ ↦
      (⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ :
        Icc (0 : ℝ) 1)) :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  exact g.continuous.comp hclamp

/-- Continuity of `excursionExt g` on `[0, 1]`. -/
theorem continuousOn_excursionExt (g : ExcursionFn) :
    ContinuousOn (excursionExt g) (Icc (0 : ℝ) 1) :=
  (continuous_excursionExt g).continuousOn

private lemma mem_uIcc_val {s t u : Icc (0 : ℝ) 1} (hu : u ∈ uIcc s t) :
    min s.1 t.1 ≤ u.1 ∧ u.1 ≤ max s.1 t.1 := by
  rcases le_total s t with h | h
  · rw [uIcc_of_le h] at hu; exact ⟨(min_le_left _ _).trans hu.1, hu.2.trans (le_max_right _ _)⟩
  · rw [uIcc_of_ge h] at hu; exact ⟨(min_le_right _ _).trans hu.1, hu.2.trans (le_max_left _ _)⟩

private lemma uIcc_val_eq_Icc (s t : Icc (0 : ℝ) 1) :
    Subtype.val '' uIcc s t = Icc (min s.1 t.1) (max s.1 t.1) := by
  ext r
  refine ⟨?_, fun hr ↦ ?_⟩
  · rintro ⟨u, hu, rfl⟩; exact mem_uIcc_val hu
  · have hr01 : r ∈ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc (le_min s.2.1 t.2.1) (max_le s.2.2 t.2.2) hr
    refine ⟨⟨r, hr01⟩, ?_, rfl⟩
    rcases le_total s t with h | h
    · rw [uIcc_of_le h]; exact ⟨(min_eq_left h).symm ▸ hr.1, (max_eq_right h).symm ▸ hr.2⟩
    · rw [uIcc_of_ge h]; exact ⟨(min_eq_right h).symm ▸ hr.1, (max_eq_left h).symm ▸ hr.2⟩

/-- Interval minimum $m_g(s, t) := \inf_{u \in [s \wedge t, s \vee t]} g(u)$, defined via canonical
`Metric.contourInf`. -/
noncomputable def excursionMin (g : ExcursionFn) (s t : Icc (0 : ℝ) 1) : ℝ :=
  Metric.contourInf (excursionExt g) s.1 t.1

/-- Definitional expansion of `excursionMin`. -/
theorem excursionMin_def (g : ExcursionFn) (s t : Icc (0 : ℝ) 1) :
    excursionMin g s t = Metric.contourInf (excursionExt g) s.1 t.1 := by
  unfold excursionMin; rfl

/-- Characterization of `excursionMin` in terms of `g '' uIcc s t`. -/
theorem excursionMin_eq_sInf_uIcc (g : ExcursionFn) (s t : Icc (0 : ℝ) 1) :
    excursionMin g s t = sInf (g '' uIcc s t) := by
  rw [excursionMin_def, Metric.contourInf_def, ← uIcc_val_eq_Icc, Set.image_image]
  congr 1
  ext y
  simp [excursionExt_apply]

/-- Symmetry $m_g(s, t) = m_g(t, s)$ of `excursionMin`. -/
theorem excursionMin_comm (g : ExcursionFn) (s t : Icc (0 : ℝ) 1) :
    excursionMin g s t = excursionMin g t s :=
  Metric.contourInf_comm (excursionExt g) s.1 t.1

/-- Diagonal evaluation $m_g(s, s) = g(s)$. -/
@[simp, grind =]
theorem excursionMin_self (g : ExcursionFn) (s : Icc (0 : ℝ) 1) :
    excursionMin g s s = g s := by
  rw [excursionMin_def, Metric.contourInf_self, excursionExt_apply]

/-- `excursionMin g s t` is bounded above by $g(u)$ for every $u \in [s \wedge t, s \vee t]$. -/
theorem excursionMin_le_of_mem_uIcc (g : ExcursionFn) {s t u : Icc (0 : ℝ) 1}
    (hu : u ∈ uIcc s t) : excursionMin g s t ≤ g u := by
  rw [excursionMin_def, ← excursionExt_apply g u]
  exact Metric.contourInf_le_of_mem_Icc (continuousOn_excursionExt g) s.2 t.2 (mem_uIcc_val hu)

/-- `excursionMin g s t ≤ g s`. -/
theorem excursionMin_le_left (g : ExcursionFn) (s t : Icc (0 : ℝ) 1) :
    excursionMin g s t ≤ g s := excursionMin_le_of_mem_uIcc g left_mem_uIcc

/-- `excursionMin g s t ≤ g t`. -/
theorem excursionMin_le_right (g : ExcursionFn) (s t : Icc (0 : ℝ) 1) :
    excursionMin g s t ≤ g t := excursionMin_le_of_mem_uIcc g right_mem_uIcc

/-- Lower-bound characterization for `excursionMin`. -/
theorem le_excursionMin (g : ExcursionFn) {s t : Icc (0 : ℝ) 1} {c : ℝ}
    (hc : ∀ u ∈ uIcc s t, c ≤ g u) : c ≤ excursionMin g s t := by
  refine Metric.le_contourInf fun r hr ↦ ?_
  have hr01 : r ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc (le_min s.2.1 t.2.1) (max_le s.2.2 t.2.2) hr
  have hmem : (⟨r, hr01⟩ : Icc (0 : ℝ) 1) ∈ uIcc s t := by
    have hr' : r ∈ Subtype.val '' uIcc s t := (uIcc_val_eq_Icc s t).symm ▸ hr
    rcases hr' with ⟨u, hu, rfl⟩; exact hu
  simpa only [excursionExt_apply g ⟨r, hr01⟩] using hc ⟨r, hr01⟩ hmem

/-- Nonnegativity $0 \le m_g(s, t)$. -/
theorem excursionMin_nonneg (g : ExcursionFn) (s t : Icc (0 : ℝ) 1) :
    0 ≤ excursionMin g s t := le_excursionMin g fun u _ ↦ g.apply_nonneg u

/-- Antitonicity of `excursionMin` under interval inclusion. -/
theorem excursionMin_le_of_subset (g : ExcursionFn) {s₁ t₁ s₂ t₂ : Icc (0 : ℝ) 1}
    (hsub : uIcc s₂ t₂ ⊆ uIcc s₁ t₁) : excursionMin g s₁ t₁ ≤ excursionMin g s₂ t₂ :=
  le_excursionMin g fun _ hu ↦ excursionMin_le_of_mem_uIcc g (hsub hu)

/-- Attainment of `excursionMin g s t` by some $u \in [s \wedge t, s \vee t]$. -/
theorem exists_mem_uIcc_excursionMin (g : ExcursionFn) (s t : Icc (0 : ℝ) 1) :
    ∃ u ∈ uIcc s t, g u = excursionMin g s t ∧ IsMinOn g (uIcc s t) u := by
  obtain ⟨r, hr, hfr⟩ :=
    Metric.exists_mem_Icc_eq_contourInf (continuousOn_excursionExt g) s.2 t.2
  have hr01 : r ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc (le_min s.2.1 t.2.1) (max_le s.2.2 t.2.2) hr
  have hmem : (⟨r, hr01⟩ : Icc (0 : ℝ) 1) ∈ uIcc s t := by
    have hr' : r ∈ Subtype.val '' uIcc s t := (uIcc_val_eq_Icc s t).symm ▸ hr
    rcases hr' with ⟨u, hu, rfl⟩; exact hu
  have hval : g ⟨r, hr01⟩ = excursionMin g s t := by
    rw [excursionMin_def, ← hfr, ← excursionExt_apply g ⟨r, hr01⟩]
  refine ⟨⟨r, hr01⟩, hmem, hval, fun w hw ↦ ?_⟩
  rw [hval]
  exact excursionMin_le_of_mem_uIcc g hw

/-- Interval minimum from `0` vanishes: $m_g(0, t) = 0$. -/
@[simp, grind =]
theorem excursionMin_zero_left (g : ExcursionFn) (t : Icc (0 : ℝ) 1) :
    excursionMin g 0 t = 0 :=
  le_antisymm (by simpa using excursionMin_le_left g 0 t) (excursionMin_nonneg g 0 t)

/-- Tree-minimum inequality $\min(m_g(s, t), m_g(t, u)) \le m_g(s, u)$. -/
theorem min_excursionMin_le (g : ExcursionFn) (s t u : Icc (0 : ℝ) 1) :
    min (excursionMin g s t) (excursionMin g t u) ≤ excursionMin g s u :=
  Metric.min_contourInf_le (continuousOn_excursionExt g) s.2 t.2 u.2

/-- Excursion pseudometric $d_g(s, t) := g(s) + g(t) - 2 m_g(s, t)$ for $s, t \in [0, 1]$, defined
via canonical `Metric.contourDist`. -/
noncomputable def excursionDist (g : ExcursionFn) (s t : Icc (0 : ℝ) 1) : ℝ :=
  Metric.contourDist (excursionExt g) s.1 t.1

/-- Definitional expansion of `excursionDist`. -/
theorem excursionDist_def (g : ExcursionFn) (s t : Icc (0 : ℝ) 1) :
    excursionDist g s t = g s + g t - 2 * excursionMin g s t := by
  rw [excursionDist, Metric.contourDist_def, excursionExt_apply, excursionExt_apply,
    excursionMin_def]

/-- Zero self-distance $d_g(s, s) = 0$. -/
@[simp, grind =]
theorem excursionDist_self (g : ExcursionFn) (s : Icc (0 : ℝ) 1) :
    excursionDist g s s = 0 :=
  Metric.contourDist_self (excursionExt g) s.1

/-- Symmetry $d_g(s, t) = d_g(t, s)$. -/
theorem excursionDist_comm (g : ExcursionFn) (s t : Icc (0 : ℝ) 1) :
    excursionDist g s t = excursionDist g t s :=
  Metric.contourDist_comm (excursionExt g) s.1 t.1

/-- Distance from `0` equals height: $d_g(0, t) = g(t)$. -/
@[simp, grind =]
theorem excursionDist_zero_left (g : ExcursionFn) (t : Icc (0 : ℝ) 1) :
    excursionDist g 0 t = g t := by
  simp [excursionDist_def]

/-- Nonnegativity $0 \le d_g(s, t)$. -/
theorem excursionDist_nonneg (g : ExcursionFn) (s t : Icc (0 : ℝ) 1) :
    0 ≤ excursionDist g s t :=
  Metric.contourDist_nonneg (continuousOn_excursionExt g) s.2 t.2

/-- Triangle inequality $d_g(s, u) \le d_g(s, t) + d_g(t, u)$. -/
theorem excursionDist_triangle (g : ExcursionFn) (s t u : Icc (0 : ℝ) 1) :
    excursionDist g s u ≤ excursionDist g s t + excursionDist g t u :=
  Metric.contourDist_triangle (continuousOn_excursionExt g) s.2 t.2 u.2

/-- Four-point $0$-hyperbolic inequality for `excursionDist`. -/
theorem excursionDist_four_point (g : ExcursionFn) (x y z w : Icc (0 : ℝ) 1) :
    excursionDist g x y + excursionDist g z w ≤
      max (excursionDist g x z + excursionDist g y w)
        (excursionDist g x w + excursionDist g y z) :=
  Metric.contourDist_four_point (continuousOn_excursionExt g) x.2 y.2 z.2 w.2

end ExcursionMetric

section QuotientRealTree

/-- The continuum rooted real tree $T_g := [0, 1] / \{d_g = 0\}$ encoded by `g`, instantiated on
the canonical `Metric.ContourTree` carrier. -/
def ExcursionTree (g : ExcursionFn) : Type :=
  Metric.ContourTree (excursionExt g) (continuousOn_excursionExt g)

/-- Definitional expansion of `ExcursionTree`. -/
theorem excursionTree_def (g : ExcursionFn) :
    ExcursionTree g = Metric.ContourTree (excursionExt g) (continuousOn_excursionExt g) := by
  unfold ExcursionTree; rfl

/-- Canonical `MetricSpace` structure on `ExcursionTree g` inherited from `Metric.ContourTree`. -/
noncomputable instance instMetricSpaceExcursionTree (g : ExcursionFn) :
    MetricSpace (ExcursionTree g) :=
  inferInstanceAs <|
    MetricSpace (Metric.ContourTree (excursionExt g) (continuousOn_excursionExt g))

/-- Canonical isometric equivalence identifying `ExcursionTree g` with
`Metric.ContourTree (excursionExt g) (continuousOn_excursionExt g)`. -/
noncomputable def excursionTreeEquivContourTree (g : ExcursionFn) :
    ExcursionTree g ≃ᵢ Metric.ContourTree (excursionExt g) (continuousOn_excursionExt g) :=
  IsometryEquiv.refl _

/-- Canonical projection $\pi : [0, 1] \to T_g$ sending $t \in [0, 1]$ to its class $[t]$ via
`Metric.contourTreeMk`. -/
noncomputable def excursionProj (g : ExcursionFn) (t : Icc (0 : ℝ) 1) : ExcursionTree g :=
  Metric.contourTreeMk (continuousOn_excursionExt g) t

/-- The distinguished root $r = [0] \in T_g$. -/
noncomputable def excursionRoot (g : ExcursionFn) : ExcursionTree g := excursionProj g 0

/-- Definitional expansion of `excursionRoot`. -/
theorem excursionRoot_def (g : ExcursionFn) : excursionRoot g = excursionProj g 0 := by
  unfold excursionRoot; rfl

instance instNonemptyExcursionTree (g : ExcursionFn) : Nonempty (ExcursionTree g) :=
  ⟨excursionRoot g⟩

/-- Surjectivity of `excursionProj g`. -/
theorem surjective_excursionProj (g : ExcursionFn) : Function.Surjective (excursionProj g) :=
  Metric.surjective_contourTreeMk (continuousOn_excursionExt g)

/-- Induction principle on `ExcursionTree g` via representatives in `[0, 1]`. -/
theorem ExcursionTree.ind {g : ExcursionFn} {motive : ExcursionTree g → Prop}
    (h : ∀ t : Icc (0 : ℝ) 1, motive (excursionProj g t)) (x : ExcursionTree g) : motive x := by
  obtain ⟨t, rfl⟩ := surjective_excursionProj g x
  exact h t

/-- Lift a function `f : Icc (0 : ℝ) 1 → β` respecting `excursionDist g s t = 0` to
`ExcursionTree g`. -/
noncomputable def ExcursionTree.lift {g : ExcursionFn} {β : Type*} (f : Icc (0 : ℝ) 1 → β)
    (hf : ∀ s t : Icc (0 : ℝ) 1, excursionDist g s t = 0 → f s = f t) : ExcursionTree g → β :=
  SeparationQuotient.lift
    (fun x : Metric.ContourDomain (excursionExt g) (continuousOn_excursionExt g) ↦ f x.toIcc)
    fun x y h ↦ hf x.toIcc y.toIcc (Metric.inseparable_iff.mp h)

/-- Evaluation of `ExcursionTree.lift` on a projected class `excursionProj g t`. -/
@[simp, grind =]
theorem ExcursionTree.lift_excursionProj {g : ExcursionFn} {β : Type*}
    (f : Icc (0 : ℝ) 1 → β) (hf : ∀ s t : Icc (0 : ℝ) 1, excursionDist g s t = 0 → f s = f t)
    (t : Icc (0 : ℝ) 1) :
    ExcursionTree.lift f hf (excursionProj g t) = f t := by
  dsimp only [ExcursionTree.lift, excursionProj]
  rw [Metric.contourTreeMk_def]
  rfl

/-- Distance between projected classes equals `excursionDist g`. -/
@[simp, grind =] theorem dist_excursionProj (g : ExcursionFn) (s t : Icc (0 : ℝ) 1) :
    dist (excursionProj g s) (excursionProj g t) = excursionDist g s t :=
  Metric.dist_contourTreeMk (continuousOn_excursionExt g) s t

/-- Equality of projected classes $[s] = [t]$ holds iff $d_g(s, t) = 0$. -/
@[simp, grind =] theorem excursionProj_eq_iff (g : ExcursionFn) {s t : Icc (0 : ℝ) 1} :
    excursionProj g s = excursionProj g t ↔ excursionDist g s t = 0 :=
  Metric.contourTreeMk_eq_iff (continuousOn_excursionExt g)

/-- The right endpoint `1` projects to the root `excursionRoot g`. -/
@[simp, grind =] theorem excursionProj_one (g : ExcursionFn) :
    excursionProj g 1 = excursionRoot g := by
  rw [excursionRoot_def, excursionProj_eq_iff, excursionDist_comm, excursionDist_zero_left]
  exact g.apply_one

/-- Distance from the root `excursionRoot g` to `[t]` equals $g(t)$. -/
@[simp, grind =] theorem dist_excursionRoot_excursionProj (g : ExcursionFn) (t : Icc (0 : ℝ) 1) :
    dist (excursionRoot g) (excursionProj g t) = g t := by
  rw [excursionRoot_def, dist_excursionProj, excursionDist_zero_left]

/-- Continuity of the canonical projection $\pi : [0, 1] \to T_g$. -/
theorem continuous_excursionProj (g : ExcursionFn) : Continuous (excursionProj g) :=
  Metric.continuous_contourTreeMk (continuousOn_excursionExt g)

/-- Joint continuity of `excursionDist g` on `[0, 1] × [0, 1]`. -/
theorem continuous_excursionDist (g : ExcursionFn) :
    Continuous (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 ↦ excursionDist g p.1 p.2) := by
  have heq : (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 ↦ excursionDist g p.1 p.2) =
      fun p ↦ dist (excursionProj g p.1) (excursionProj g p.2) := by
    ext p; exact (dist_excursionProj g p.1 p.2).symm
  rw [heq]
  exact ((continuous_excursionProj g).comp continuous_fst).dist
    ((continuous_excursionProj g).comp continuous_snd)

/-- Joint continuity of `excursionMin g` on `[0, 1] × [0, 1]`. -/
theorem continuous_excursionMin (g : ExcursionFn) :
    Continuous (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 ↦ excursionMin g p.1 p.2) := by
  have heq : (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 ↦ excursionMin g p.1 p.2) =
      fun p ↦ (g p.1 + g p.2 - excursionDist g p.1 p.2) / 2 := by
    ext p; rw [excursionDist_def]; ring
  rw [heq]
  exact (((g.continuous.comp continuous_fst).add (g.continuous.comp continuous_snd)).sub
    (continuous_excursionDist g)).div_const 2

/-- Every excursion tree `ExcursionTree g` is compact (`CompactSpace`), inherited from
`Metric.compactSpace_contourTree`. -/
instance instCompactSpaceExcursionTree (g : ExcursionFn) : CompactSpace (ExcursionTree g) :=
  Metric.compactSpace_contourTree (continuousOn_excursionExt g)

/-- The canonical projection `excursionProj g` is a topological quotient map. -/
theorem isQuotientMap_excursionProj (g : ExcursionFn) :
    Topology.IsQuotientMap (excursionProj g) :=
  ((continuous_excursionProj g).isClosedMap).isQuotientMap (continuous_excursionProj g)
    (surjective_excursionProj g)

/-- Every excursion tree `ExcursionTree g` is separable (`TopologicalSpace.SeparableSpace`). -/
instance instSeparableSpaceExcursionTree (g : ExcursionFn) :
    TopologicalSpace.SeparableSpace (ExcursionTree g) :=
  (surjective_excursionProj g).denseRange.separableSpace (continuous_excursionProj g)

/-- Every excursion tree `ExcursionTree g` is complete (`CompleteSpace`). -/
instance instCompleteSpaceExcursionTree (g : ExcursionFn) : CompleteSpace (ExcursionTree g) :=
  completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete

/-- Every excursion tree `ExcursionTree g` is a Polish space (`PolishSpace`). -/
instance instPolishSpaceExcursionTree (g : ExcursionFn) : PolishSpace (ExcursionTree g) :=
  inferInstance

/-- Four-point $0$-hyperbolicity of `ExcursionTree g`, inherited from `Metric.ContourTree`. -/
theorem isGromovHyperbolicWith_zero_excursionTree (g : ExcursionFn) :
    IsGromovHyperbolicWith 0 (ExcursionTree g) :=
  Metric.isGromovHyperbolicWith_zero_contourTree (continuousOn_excursionExt g)

/-- Every excursion tree `ExcursionTree g` is a geodesic metric space
(`TauCeti.IsGeodesicSpace`), inherited from `Metric.instIsGeodesicSpaceContourTree`. -/
instance instIsGeodesicSpaceExcursionTree (g : ExcursionFn) :
    TauCeti.IsGeodesicSpace (ExcursionTree g) :=
  Metric.instIsGeodesicSpaceContourTree (continuousOn_excursionExt g)

/-- Every excursion tree `ExcursionTree g` is a metric real tree (`Metric.IsRealTree`), inherited
from `Metric.instIsRealTreeContourTree`. -/
instance instIsRealTreeExcursionTree (g : ExcursionFn) : Metric.IsRealTree (ExcursionTree g) :=
  Metric.instIsRealTreeContourTree (continuousOn_excursionExt g)

/-- Geodesic segments joining two points in `ExcursionTree g` are unique on `[0, 1]`. -/
theorem excursionTree_geodesicSegment_unique {g : ExcursionFn} {x y : ExcursionTree g}
    {γ₁ γ₂ : ℝ → ExcursionTree g}
    (hγ₁ : TauCeti.IsGeodesicSegment γ₁ x y) (hγ₂ : TauCeti.IsGeodesicSegment γ₂ x y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ₁ t = γ₂ t :=
  IsRealTree.eq_of_mem_metricSegment_of_dist_eq
    (hγ₁.apply_mem_metricSegment ht) (hγ₂.apply_mem_metricSegment ht)
    ((hγ₁.dist_source_apply ht).trans (hγ₂.dist_source_apply ht).symm)

end QuotientRealTree

section PrefixOrderAndClock

/-- The strict prefix partial order $\prec$ on $T_g$: $x \prec y$ iff $x \ne y$ and $x$ lies on
the metric segment $[r, y]_{T_g}$ from the root $r = [0]$. -/
def TreePrefix (g : ExcursionFn) (x y : ExcursionTree g) : Prop :=
  x ≠ y ∧ x ∈ Metric.metricSegment (ExcursionTree g) (excursionRoot g) y

/-- Definitional expansion of `TreePrefix`. -/
theorem treePrefix_def (g : ExcursionFn) (x y : ExcursionTree g) :
    TreePrefix g x y =
      (x ≠ y ∧ x ∈ Metric.metricSegment (ExcursionTree g) (excursionRoot g) y) := by
  unfold TreePrefix; rfl

/-- Characterization of `TreePrefix`. -/
@[simp, grind =] theorem treePrefix_iff (g : ExcursionFn) {x y : ExcursionTree g} :
    TreePrefix g x y ↔
      x ≠ y ∧ x ∈ Metric.metricSegment (ExcursionTree g) (excursionRoot g) y := by
  unfold TreePrefix; rfl

/-- Irreflexivity and transitivity (`IsStrictOrder`) of `TreePrefix g`. -/
instance instIsStrictOrderTreePrefix (g : ExcursionFn) :
    IsStrictOrder (ExcursionTree g) (TreePrefix g) where
  irrefl _ h := h.1 rfl
  trans x y z hxy hyz := by
    rcases hxy with ⟨hne_xy, hseg_xy⟩; rcases hyz with ⟨_, hseg_yz⟩
    rw [Metric.mem_metricSegment_iff] at hseg_xy hseg_yz
    have htri_rxz := dist_triangle (excursionRoot g) x z; have htri_xyz := dist_triangle x y z
    have hpos : 0 < dist x y := dist_pos.mpr hne_xy
    refine ⟨?_, Metric.mem_metricSegment_iff.mpr (by linarith)⟩
    rintro rfl; linarith [dist_nonneg (x := y) (y := x)]

/-- Geodesic-passage characterization of `TreePrefix`: $x \prec y$ iff $x \ne y$ and some
geodesic segment from the root $r$ to $y$ passes through $x$. -/
theorem treePrefix_iff_exists_geodesic (g : ExcursionFn) {x y : ExcursionTree g} :
    TreePrefix g x y ↔
      x ≠ y ∧ ∃ γ : ℝ → ExcursionTree g,
        TauCeti.IsGeodesicSegment γ (excursionRoot g) y ∧ x ∈ γ '' Icc (0 : ℝ) 1 := by
  refine and_congr_right fun _ ↦
    ⟨fun hx ↦ ?_, fun ⟨γ, hγ, hx⟩ ↦ hγ.image_Icc_subset_metricSegment hx⟩
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (excursionRoot g) y
  exact ⟨γ, hγ, (IsRealTree.image_Icc_eq_metricSegment hγ).symm ▸ hx⟩

/-- Universal geodesic-passage characterization of `TreePrefix`: $x \prec y$ iff $x \ne y$ and
every geodesic segment from the root $r$ to $y$ passes through $x$. -/
theorem treePrefix_iff_forall_geodesic (g : ExcursionFn) {x y : ExcursionTree g} :
    TreePrefix g x y ↔
      x ≠ y ∧ ∀ γ : ℝ → ExcursionTree g,
        TauCeti.IsGeodesicSegment γ (excursionRoot g) y → x ∈ γ '' Icc (0 : ℝ) 1 := by
  refine and_congr_right fun _ ↦ ⟨fun hx γ hγ ↦ ?_, fun h ↦ ?_⟩
  · exact (IsRealTree.image_Icc_eq_metricSegment hγ).symm ▸ hx
  · obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (excursionRoot g) y
    exact hγ.image_Icc_subset_metricSegment (h γ hγ)

/-- Excursion-minimum characterization of `TreePrefix` on representatives:
$[s] \prec [t]$ iff $[s] \ne [t]$ and $m_g(s, t) = g(s)$. -/
theorem treePrefix_excursionProj_iff (g : ExcursionFn) {s t : Icc (0 : ℝ) 1} :
    TreePrefix g (excursionProj g s) (excursionProj g t) ↔
      excursionProj g s ≠ excursionProj g t ∧ excursionMin g s t = g s := by
  refine and_congr_right fun _ ↦ ?_
  rw [Metric.mem_metricSegment_iff, dist_excursionRoot_excursionProj,
    dist_excursionRoot_excursionProj, dist_excursionProj, excursionDist_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The continuous height clock $h(x) := \mathrm{dist}(r, x)$ on $T_g$. -/
noncomputable def treeHeight (g : ExcursionFn) (x : ExcursionTree g) : ℝ :=
  dist (excursionRoot g) x

/-- Definitional expansion of `treeHeight`. -/
theorem treeHeight_def (g : ExcursionFn) (x : ExcursionTree g) :
    treeHeight g x = dist (excursionRoot g) x := by unfold treeHeight; rfl

/-- Evaluation of the height clock on representatives: $h([t]) = g(t)$. -/
@[simp, grind =] theorem treeHeight_excursionProj (g : ExcursionFn) (t : Icc (0 : ℝ) 1) :
    treeHeight g (excursionProj g t) = g t := dist_excursionRoot_excursionProj g t

/-- Continuity of the height clock on `ExcursionTree g`. -/
theorem continuous_treeHeight (g : ExcursionFn) : Continuous (treeHeight g) := by
  have heq : treeHeight g = fun x ↦ dist (excursionRoot g) x := by ext x; exact treeHeight_def g x
  rw [heq]; exact continuous_const.dist continuous_id

/-- Strict monotonicity of the height clock with respect to `TreePrefix g`. -/
theorem treeHeight_strictMono (g : ExcursionFn) {x y : ExcursionTree g}
    (hxy : TreePrefix g x y) : dist (excursionRoot g) x < dist (excursionRoot g) y := by
  have hseg := Metric.mem_metricSegment_iff.mp hxy.2
  have hpos : 0 < dist x y := dist_pos.mpr hxy.1
  linarith

/-- Rooted prefix partial order on `ExcursionTree g`: $x \le y$ iff $x \in [r, y]_{T_g}$,
with strict order definitionally equal to `TreePrefix g`. -/
instance instPartialOrderExcursionTree (g : ExcursionFn) : PartialOrder (ExcursionTree g) where
  le x y := x ∈ Metric.metricSegment (ExcursionTree g) (excursionRoot g) y
  lt := TreePrefix g
  le_refl x := Metric.right_mem_metricSegment (excursionRoot g) x
  le_trans x y z hxy hyz := by
    rw [Metric.mem_metricSegment_iff] at hxy hyz ⊢
    have htri := dist_triangle x y z
    have hrz := dist_triangle (excursionRoot g) x z
    linarith
  le_antisymm x y hxy hyx := by
    rw [Metric.mem_metricSegment_iff] at hxy hyx
    have hnonneg : 0 ≤ dist x y := dist_nonneg
    rw [dist_comm y x] at hyx
    exact dist_eq_zero.mp (by linarith)
  lt_iff_le_not_ge x y := by
    rw [treePrefix_iff]
    refine ⟨fun ⟨hne, hx⟩ ↦ ⟨hx, fun hy ↦ hne ?_⟩, fun ⟨hx, hny⟩ ↦ ⟨?_, hx⟩⟩
    · rw [Metric.mem_metricSegment_iff] at hx hy
      have hnonneg : 0 ≤ dist x y := dist_nonneg
      rw [dist_comm y x] at hy
      exact dist_eq_zero.mp (by linarith)
    · rintro rfl
      exact hny (Metric.right_mem_metricSegment (excursionRoot g) x)

/-- Characterization of `≤` on `ExcursionTree g`. -/
theorem excursionTree_le_iff (g : ExcursionFn) {x y : ExcursionTree g} :
    x ≤ y ↔ x ∈ Metric.metricSegment (ExcursionTree g) (excursionRoot g) y :=
  Iff.rfl

/-- Characterization of `<` on `ExcursionTree g`. -/
theorem excursionTree_lt_iff (g : ExcursionFn) {x y : ExcursionTree g} :
    x < y ↔ TreePrefix g x y :=
  Iff.rfl

/-- The rooted prefix partial order on `ExcursionTree g` has closed graph in
`ExcursionTree g × ExcursionTree g`. -/
instance instOrderClosedTopologyExcursionTree (g : ExcursionFn) :
    OrderClosedTopology (ExcursionTree g) where
  isClosed_le' := by
    have heq : {p : ExcursionTree g × ExcursionTree g | p.1 ≤ p.2} =
        {p : ExcursionTree g × ExcursionTree g |
          dist (excursionRoot g) p.1 + dist p.1 p.2 = dist (excursionRoot g) p.2} := by
      ext ⟨x, y⟩; rfl
    rw [heq]
    exact isClosed_eq
      ((continuous_const.dist continuous_fst).add (continuous_fst.dist continuous_snd))
      (continuous_const.dist continuous_snd)

end PrefixOrderAndClock

section AppendixProperties

/-- Appendix Proposition ("Properties of continuum tree construction"): for any continuous
excursion $g : [0, 1] \to \mathbb{R}_{\ge 0}$ with $g(0) = g(1) = 0$, $d_g$ is a pseudometric
on $[0, 1]$, the quotient $T_g = [0, 1] / \{d_g = 0\}$ is a compact metric real tree, and the
canonical projection $\pi : [0, 1] \to T_g$ is continuous and surjective. -/
theorem appendix_prop_excursionTree_properties (g : ExcursionFn) :
    (∀ s t : Icc (0 : ℝ) 1, 0 ≤ excursionDist g s t) ∧
    (∀ s : Icc (0 : ℝ) 1, excursionDist g s s = 0) ∧
    (∀ s t : Icc (0 : ℝ) 1, excursionDist g s t = excursionDist g t s) ∧
    (∀ s t u : Icc (0 : ℝ) 1,
      excursionDist g s u ≤ excursionDist g s t + excursionDist g t u) ∧
    CompactSpace (ExcursionTree g) ∧
    Metric.IsRealTree (ExcursionTree g) ∧
    Continuous (excursionProj g) ∧
    Function.Surjective (excursionProj g) :=
  ⟨excursionDist_nonneg g, excursionDist_self g, excursionDist_comm g,
    excursionDist_triangle g, instCompactSpaceExcursionTree g,
    instIsRealTreeExcursionTree g, continuous_excursionProj g,
    surjective_excursionProj g⟩

end AppendixProperties

end Papers.arxiv_2606_26582
