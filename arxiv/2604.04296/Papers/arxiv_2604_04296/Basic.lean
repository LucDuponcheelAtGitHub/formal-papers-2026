module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Thomassen's proof and
   Filippov's proof of the Weak Jordan Theorem", arXiv:2604.04296 (v4),
   https://arxiv.org/abs/2604.04296. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.PL.Interval
public import PaperLib.Topology.Path.PlanarArc
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import TauCeti.Topology.JordanCurve.Interval

import Mathlib.Analysis.Convex.Segment
import TauCeti.Topology.PL.Map

/-!
# Core Plane Topology and Piecewise-Linear Curve Definitions

Foundational definitions and structural API for Martin Klazar's formalization of Thomassen's
and Filippov's proofs of the Weak Jordan Theorem (`arXiv:2604.04296v4`, Section 1):

- The Euclidean plane `Plane` (`EuclideanSpace ℝ (Fin 2)`) with coordinate projections `coordX`,
  `coordY`, point constructor `planePt`, and isometric identification `planeHomeoComplex` with `ℂ`.
- Interval traces `intervalImage`, open interiors `openImage`, endpoints `endpoints`, joining
  predicates `JoinsIn`, closed curves `IsClosedCurve`, arcs `IsArc`, circuits `IsCircuit`,
  half-open injectivity characterization `isCircuit_iff_injOn_Ico`, and canonical bridges
  `IsCircuit.isJordanCurve` (`TauCeti.IsJordanCurve`) and `IsArc.isJordanArc`
  (`Complex.IsJordanArc`).
- Metric-space separation `Cuts` (equivalent to `¬ IsPreconnected` and closed-set cuts
  `exists_closed_cuts_iff_not_isPreconnected`), metric-ball characterization of `frontier`, and
  open-ball characterization of bounded plane sets `isBounded_iff_subset_ball_plane`.
- $K_{3,3}$-configurations `IsK33Config`, piecewise-linear maps `IsPLMap`, PL arcs `IsPLArc`,
  PL circuits `IsPLCircuit`, PL $K_{3,3}$-configurations `IsPLK33Config`, equivalences
  `isPLArc_iff_isPLOn` and `isPLCircuit_iff_isPLOn` with `TauCeti.IsPLOn`, and polygonal segment
  union decomposition `IsPLMap.intervalImage_eq_iUnion_segment`.
- Affine interval reparametrization `reparam`, curve concatenation `concat`, and curve reversal
  `reverseCurve` with permanence lemmas across continuity, PL regularity, arcs, and circuits.

## Main declarations

- `Papers.arxiv_2604_04296.Plane`, `Papers.arxiv_2604_04296.coordX`,
  `Papers.arxiv_2604_04296.coordY`, `Papers.arxiv_2604_04296.planePt`,
  `Papers.arxiv_2604_04296.planeHomeoComplex`
- `Papers.arxiv_2604_04296.intervalImage`, `Papers.arxiv_2604_04296.openImage`,
  `Papers.arxiv_2604_04296.endpoints`, `Papers.arxiv_2604_04296.JoinsIn`,
  `Papers.arxiv_2604_04296.IsClosedCurve`, `Papers.arxiv_2604_04296.IsArc`,
  `Papers.arxiv_2604_04296.IsCircuit`,
  `Papers.arxiv_2604_04296.isCircuit_iff_injOn_Ico`,
  `Papers.arxiv_2604_04296.IsCircuit.isJordanCurve`,
  `Papers.arxiv_2604_04296.IsArc.isJordanArc`
- `Papers.arxiv_2604_04296.Cuts`,
  `Papers.arxiv_2604_04296.exists_closed_cuts_iff_not_isPreconnected`,
  `Papers.arxiv_2604_04296.isBounded_iff_subset_ball_plane`
- `Papers.arxiv_2604_04296.IsK33Config`, `Papers.arxiv_2604_04296.IsPLMap`,
  `Papers.arxiv_2604_04296.IsPLArc`, `Papers.arxiv_2604_04296.IsPLCircuit`,
  `Papers.arxiv_2604_04296.IsPLK33Config`,
  `Papers.arxiv_2604_04296.isPLArc_iff_isPLOn`,
  `Papers.arxiv_2604_04296.isPLCircuit_iff_isPLOn`,
  `Papers.arxiv_2604_04296.IsPLMap.intervalImage_eq_iUnion_segment`
- `Papers.arxiv_2604_04296.reparam`, `Papers.arxiv_2604_04296.concat`,
  `Papers.arxiv_2604_04296.reverseCurve`

## Source correspondence

- `ThoFilPr.tex` (`\label{sec_intro}`, lines 51–227, including
  closed-cut separation at line 82 and open-ball boundedness at line 89):
  interval traces, arcs, circuits, Jordan curve/arc bridges, cuts, $K_{3,3}$-configurations,
  PL maps, segment unions, reparametrization, concatenation, and reversal.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04296

open Metric Set Topology

/-! ### Euclidean Plane and Coordinates -/

/-- The Euclidean plane $\langle \mathbb{R}^2, d_2 \rangle$. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- First ($x$-) coordinate of a point in `Plane`. -/
def coordX (p : Plane) : ℝ := p 0

/-- Second ($y$-) coordinate of a point in `Plane`. -/
def coordY (p : Plane) : ℝ := p 1

/-- Construct a point in `Plane` from Cartesian coordinates `(x, y)`. -/
def planePt (x y : ℝ) : Plane := !₂[x, y]

@[simp]
theorem coordX_planePt (x y : ℝ) : coordX (planePt x y) = x := rfl

@[simp]
theorem coordY_planePt (x y : ℝ) : coordY (planePt x y) = y := rfl

theorem planePt_coordX_coordY (p : Plane) : planePt (coordX p) (coordY p) = p := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem coordX_zero : coordX (0 : Plane) = 0 := rfl

@[simp]
theorem coordY_zero : coordY (0 : Plane) = 0 := rfl

@[simp]
theorem coordX_add (p q : Plane) : coordX (p + q) = coordX p + coordX q := rfl

@[simp]
theorem coordY_add (p q : Plane) : coordY (p + q) = coordY p + coordY q := rfl

@[simp]
theorem coordX_sub (p q : Plane) : coordX (p - q) = coordX p - coordX q := rfl

@[simp]
theorem coordY_sub (p q : Plane) : coordY (p - q) = coordY p - coordY q := rfl

@[simp]
theorem coordX_neg (p : Plane) : coordX (-p) = -coordX p := rfl

@[simp]
theorem coordY_neg (p : Plane) : coordY (-p) = -coordY p := rfl

@[simp]
theorem coordX_smul (c : ℝ) (p : Plane) : coordX (c • p) = c * coordX p := rfl

@[simp]
theorem coordY_smul (c : ℝ) (p : Plane) : coordY (c • p) = c * coordY p := rfl

theorem planePt_eq_smul (x y : ℝ) :
    planePt x y = x • planePt 1 0 + y • planePt 0 1 := by
  ext i
  fin_cases i <;> simp [planePt]

theorem plane_ext {p q : Plane} (hx : coordX p = coordX q) (hy : coordY p = coordY q) : p = q := by
  rw [← planePt_coordX_coordY p, ← planePt_coordX_coordY q, hx, hy]

scoped[Papers.arxiv_2604_04296] attribute [ext] plane_ext

/-- Euclidean distance formula in `Plane`. -/
theorem dist_plane_eq (a b : Plane) :
    dist a b = √((coordX a - coordX b) ^ 2 + (coordY a - coordY b) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [coordX, coordY, Real.dist_eq, sq_abs]

/-- Homeomorphism between `Plane` and `ℂ` preserving coordinates and distances. -/
noncomputable def planeHomeoComplex : Plane ≃ₜ ℂ where
  toFun p := (coordX p : ℂ) + (coordY p : ℂ) * Complex.I
  invFun z := planePt z.re z.im
  left_inv p := by apply plane_ext <;> simp
  right_inv z := by apply Complex.ext <;> simp
  continuous_toFun := by
    have hx : Continuous coordX := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have hy : Continuous coordY := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    fun_prop
  continuous_invFun := by
    have h : (fun z : ℂ ↦ planePt z.re z.im) =
        fun z : ℂ ↦ z.re • planePt 1 0 + z.im • planePt 0 1 := by
      funext z
      exact planePt_eq_smul z.re z.im
    rw [h]
    fun_prop

@[simp]
theorem planeHomeoComplex_apply_re (p : Plane) :
    (planeHomeoComplex p).re = coordX p := by
  simp [planeHomeoComplex]

@[simp]
theorem planeHomeoComplex_apply_im (p : Plane) :
    (planeHomeoComplex p).im = coordY p := by
  simp [planeHomeoComplex]

@[simp]
theorem planeHomeoComplex_symm_apply (z : ℂ) :
    planeHomeoComplex.symm z = planePt z.re z.im := rfl

theorem dist_planeHomeoComplex (a b : Plane) :
    dist (planeHomeoComplex a) (planeHomeoComplex b) = dist a b := by
  rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    planeHomeoComplex_apply_re, planeHomeoComplex_apply_re,
    planeHomeoComplex_apply_im, planeHomeoComplex_apply_im, dist_plane_eq, sq, sq]

/-! ### Curve Traces, Arcs, Circuits, and Topological Cuts -/

/-- Closed interval image $f[[a, b]]$ of a map $f : \mathbb{R} \to X$. -/
def intervalImage {X : Type*} (f : ℝ → X) (a b : ℝ) : Set X :=
  f '' Icc a b

theorem intervalImage_def {X : Type*} (f : ℝ → X) (a b : ℝ) :
    intervalImage f a b = f '' Icc a b := rfl

@[simp]
theorem mem_intervalImage_iff {X : Type*} {f : ℝ → X} {a b : ℝ} {y : X} :
    y ∈ intervalImage f a b ↔ ∃ x ∈ Icc a b, f x = y :=
  Iff.rfl

/-- Open interior image $f^0 = f[(a, b)]$ of a map $f : \mathbb{R} \to X$. -/
def openImage {X : Type*} (f : ℝ → X) (a b : ℝ) : Set X :=
  f '' Ioo a b

theorem openImage_def {X : Type*} (f : ℝ → X) (a b : ℝ) :
    openImage f a b = f '' Ioo a b := rfl

@[simp]
theorem mem_openImage_iff {X : Type*} {f : ℝ → X} {a b : ℝ} {y : X} :
    y ∈ openImage f a b ↔ ∃ x ∈ Ioo a b, f x = y :=
  Iff.rfl

theorem openImage_subset_intervalImage {X : Type*} (f : ℝ → X) (a b : ℝ) :
    openImage f a b ⊆ intervalImage f a b :=
  image_mono Ioo_subset_Icc_self

/-- Endpoint pair $\mathrm{ep}(f) = \{f(a), f(b)\}$ of a map on $[a, b]$. -/
def endpoints {X : Type*} (f : ℝ → X) (a b : ℝ) : Set X :=
  {f a, f b}

theorem endpoints_def {X : Type*} (f : ℝ → X) (a b : ℝ) :
    endpoints f a b = {f a, f b} := rfl

@[simp]
theorem mem_endpoints_iff {X : Type*} {f : ℝ → X} {a b : ℝ} {y : X} :
    y ∈ endpoints f a b ↔ y = f a ∨ y = f b :=
  Iff.rfl

/-- A map $f$ on $[a, b]$ ($a < b$) joins $u$ to $v$ in $S$. -/
def JoinsIn {X : Type*} (f : ℝ → X) (a b : ℝ) (u v : X) (S : Set X) : Prop :=
  a < b ∧ f a = u ∧ f b = v ∧ intervalImage f a b ⊆ S

theorem joinsIn_def {X : Type*} (f : ℝ → X) (a b : ℝ) (u v : X) (S : Set X) :
    JoinsIn f a b u v S = (a < b ∧ f a = u ∧ f b = v ∧ intervalImage f a b ⊆ S) := rfl

/-- A map $f$ on $[a, b]$ is closed if $f(a) = f(b)$. -/
def IsClosedCurve {X : Type*} (f : ℝ → X) (a b : ℝ) : Prop :=
  f a = f b

@[simp]
theorem isClosedCurve_iff {X : Type*} (f : ℝ → X) (a b : ℝ) :
    IsClosedCurve f a b ↔ f a = f b :=
  Iff.rfl

/-- An **arc** in `Plane` is a continuous injection on a nondegenerate compact interval $[a, b]$. -/
def IsArc (f : ℝ → Plane) (a b : ℝ) : Prop :=
  a < b ∧ ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b)

theorem isArc_def (f : ℝ → Plane) (a b : ℝ) :
    IsArc f a b = (a < b ∧ ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b)) := rfl

theorem IsArc.lt {f : ℝ → Plane} {a b : ℝ} (hf : IsArc f a b) : a < b := hf.1

theorem IsArc.continuousOn {f : ℝ → Plane} {a b : ℝ} (hf : IsArc f a b) :
    ContinuousOn f (Icc a b) := hf.2.1

theorem IsArc.injOn {f : ℝ → Plane} {a b : ℝ} (hf : IsArc f a b) : InjOn f (Icc a b) := hf.2.2

theorem IsArc.endpoints_ne {f : ℝ → Plane} {a b : ℝ} (hf : IsArc f a b) : f a ≠ f b :=
  fun h ↦ hf.lt.ne (hf.injOn (left_mem_Icc.mpr hf.lt.le) (right_mem_Icc.mpr hf.lt.le) h)

theorem IsArc.disjoint_openImage_endpoints {f : ℝ → Plane} {a b : ℝ} (hf : IsArc f a b) :
    Disjoint (openImage f a b) (endpoints f a b) := by
  rw [disjoint_left]
  rintro y ⟨x, hx, rfl⟩ (hfa | hfb)
  · exact hx.1.ne' (hf.injOn (Ioo_subset_Icc_self hx) (left_mem_Icc.mpr hf.lt.le) hfa)
  · exact hx.2.ne (hf.injOn (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hf.lt.le) hfb)

/-- A **circuit** in `Plane` is a continuous map $f$ on $[a, b]$ ($a < b$) identifying distinct
points $x \ne y$ in $[a, b]$ if and only if $\{x, y\} = \{a, b\}$. -/
def IsCircuit (f : ℝ → Plane) (a b : ℝ) : Prop :=
  a < b ∧ ContinuousOn f (Icc a b) ∧
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≠ y → (f x = f y ↔ ({x, y} : Set ℝ) = {a, b})

theorem isCircuit_def (f : ℝ → Plane) (a b : ℝ) :
    IsCircuit f a b = (a < b ∧ ContinuousOn f (Icc a b) ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≠ y → (f x = f y ↔ ({x, y} : Set ℝ) = {a, b})) := rfl

theorem IsCircuit.lt {f : ℝ → Plane} {a b : ℝ} (hf : IsCircuit f a b) : a < b := hf.1

theorem IsCircuit.continuousOn {f : ℝ → Plane} {a b : ℝ} (hf : IsCircuit f a b) :
    ContinuousOn f (Icc a b) := hf.2.1

theorem IsCircuit.isClosedCurve {f : ℝ → Plane} {a b : ℝ} (hf : IsCircuit f a b) :
    IsClosedCurve f a b :=
  (hf.2.2 a (left_mem_Icc.mpr hf.lt.le) b (right_mem_Icc.mpr hf.lt.le) hf.lt.ne).mpr rfl

theorem IsCircuit.injOn_Ico {f : ℝ → Plane} {a b : ℝ} (hf : IsCircuit f a b) :
    InjOn f (Ico a b) := by
  intro x hx y hy hxy
  by_contra hne
  have hpair := (hf.2.2 x (Ico_subset_Icc_self hx) y (Ico_subset_Icc_self hy) hne).mp hxy
  have hmem : b ∈ ({x, y} : Set ℝ) := by rw [hpair]; exact mem_insert_of_mem a rfl
  rcases hmem with rfl | rfl
  · exact hx.2.false
  · exact hy.2.false

theorem IsCircuit.injOn_Ioc {f : ℝ → Plane} {a b : ℝ} (hf : IsCircuit f a b) :
    InjOn f (Ioc a b) := by
  intro x hx y hy hxy
  by_contra hne
  have hpair := (hf.2.2 x (Ioc_subset_Icc_self hx) y (Ioc_subset_Icc_self hy) hne).mp hxy
  have hmem : a ∈ ({x, y} : Set ℝ) := by rw [hpair]; exact mem_insert a {b}
  rcases hmem with rfl | rfl
  · exact hx.1.false
  · exact hy.1.false

theorem IsCircuit.notMem_openImage_endpoint {f : ℝ → Plane} {a b : ℝ} (hf : IsCircuit f a b) :
    f a ∉ openImage f a b := by
  rintro ⟨x, hx, hfx⟩
  exact hx.1.ne' (hf.injOn_Ico ⟨hx.1.le, hx.2⟩ ⟨le_rfl, hf.lt⟩ hfx)

/-- Characterization of a circuit on $[a, b]$ via continuity on $[a, b]$, endpoint equality
$f(a) = f(b)$, and injectivity on the half-open interval $[a, b)$. -/
theorem isCircuit_iff_injOn_Ico {f : ℝ → Plane} {a b : ℝ} :
    IsCircuit f a b ↔ a < b ∧ ContinuousOn f (Icc a b) ∧ f a = f b ∧ InjOn f (Ico a b) := by
  refine ⟨fun hf ↦ ⟨hf.lt, hf.continuousOn, hf.isClosedCurve, hf.injOn_Ico⟩, ?_⟩
  rintro ⟨hab, hcont, hclosed, hinj⟩
  refine ⟨hab, hcont, fun x hx y hy hne ↦ ⟨fun hxy ↦ ?_, fun hpair ↦ ?_⟩⟩
  · rcases lt_or_eq_of_le hx.2 with hxb | hxb
    · rcases lt_or_eq_of_le hy.2 with hyb | hyb
      · exact absurd (hinj ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ hxy) hne
      · have hxa : x = a :=
          hinj ⟨hx.1, hxb⟩ ⟨le_rfl, hab⟩ (hxy.trans (hyb ▸ hclosed.symm))
        rw [hxa, hyb]
    · have hyb : y < b := lt_of_le_of_ne hy.2 (hxb ▸ hne.symm)
      have hya : y = a :=
        hinj ⟨hy.1, hyb⟩ ⟨le_rfl, hab⟩ (hxy.symm.trans (hxb ▸ hclosed.symm))
      rw [hxb, hya, pair_comm]
  · have hxa : a ∈ ({x, y} : Set ℝ) := by rw [hpair]; exact mem_insert a {b}
    have hyb : b ∈ ({x, y} : Set ℝ) := by rw [hpair]; exact mem_insert_of_mem a rfl
    simp only [mem_insert_iff, mem_singleton_iff] at hxa hyb
    rcases hxa with rfl | rfl <;> rcases hyb with rfl | rfl
    · exact absurd rfl hab.ne
    · exact hclosed
    · exact hclosed.symm
    · exact absurd rfl hab.ne

/-- Every circuit in `Plane` has a trace that is a `TauCeti.IsJordanCurve`. -/
theorem IsCircuit.isJordanCurve {f : ℝ → Plane} {a b : ℝ} (hf : IsCircuit f a b) :
    TauCeti.IsJordanCurve (intervalImage f a b) :=
  TauCeti.isJordanCurve_image_Icc hf.lt hf.continuousOn hf.isClosedCurve hf.injOn_Ico

/-- Every arc in `Plane` maps under `planeHomeoComplex` to a `Complex.IsJordanArc`. -/
theorem IsArc.isJordanArc {f : ℝ → Plane} {a b : ℝ} (hf : IsArc f a b) :
    Complex.IsJordanArc (planeHomeoComplex '' intervalImage f a b) := by
  have himg : planeHomeoComplex '' intervalImage f a b = (planeHomeoComplex ∘ f) '' Icc a b := by
    ext z
    simp [intervalImage]
  rw [himg]
  exact Complex.isJordanArc_of_continuousOn_injOn_Icc hf.lt
    (planeHomeoComplex.continuous.comp_continuousOn hf.continuousOn)
    (fun x hx y hy hxy ↦ hf.injOn hx hy (planeHomeoComplex.injective hxy))

/-- Open sets $A, B \subseteq M$ **cut** $X \subseteq M$ if $X \subseteq A \cup B$, both meet $X$,
and $A \cap B \cap X = \emptyset$. -/
def Cuts {M : Type*} [TopologicalSpace M] (A B X : Set M) : Prop :=
  IsOpen A ∧ IsOpen B ∧ X ⊆ A ∪ B ∧ (A ∩ X).Nonempty ∧ (B ∩ X).Nonempty ∧
    Disjoint (A ∩ X) (B ∩ X)

theorem cuts_def {M : Type*} [TopologicalSpace M] (A B X : Set M) :
    Cuts A B X = (IsOpen A ∧ IsOpen B ∧ X ⊆ A ∪ B ∧ (A ∩ X).Nonempty ∧ (B ∩ X).Nonempty ∧
      Disjoint (A ∩ X) (B ∩ X)) := rfl

/-- A subset $X$ of a topological space is cut by two open sets if and only if it is not
preconnected. -/
theorem exists_cuts_iff_not_isPreconnected {M : Type*} [TopologicalSpace M] (X : Set M) :
    (∃ A B, Cuts A B X) ↔ ¬ IsPreconnected X := by
  constructor
  · rintro ⟨A, B, hAo, hBo, hcov, hAX, hBX, hdisj⟩ hpre
    rw [inter_comm A X] at hAX
    rw [inter_comm B X] at hBX
    obtain ⟨x, hxX, hxA, hxB⟩ := hpre A B hAo hBo hcov hAX hBX
    exact Set.disjoint_left.mp hdisj ⟨hxA, hxX⟩ ⟨hxB, hxX⟩
  · intro hnot
    rw [isPreconnected_iff_subset_of_disjoint_closed] at hnot
    push Not at hnot
    obtain ⟨F₁, F₂, hF₁c, hF₂c, hcov, hdisjF, hnot₁, hnot₂⟩ := hnot
    have hdisj : ∀ x ∈ X, x ∈ F₁ → x ∈ F₂ → False := fun x hx h1 h2 ↦
      Set.eq_empty_iff_forall_notMem.mp hdisjF x ⟨hx, h1, h2⟩
    refine ⟨F₂ᶜ, F₁ᶜ, hF₂c.isOpen_compl, hF₁c.isOpen_compl, ?_, ?_, ?_, ?_⟩
    · intro x hx
      by_contra hmem
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hmem
      exact hdisj x hx hmem.2 hmem.1
    · rw [not_subset] at hnot₂
      obtain ⟨x, hxX, hxF₂⟩ := hnot₂
      have hxF₁ : x ∈ F₁ := (hcov hxX).resolve_right hxF₂
      exact ⟨x, hxF₂, hxX⟩
    · rw [not_subset] at hnot₁
      obtain ⟨x, hxX, hxF₁⟩ := hnot₁
      have hxF₂ : x ∈ F₂ := (hcov hxX).resolve_left hxF₁
      exact ⟨x, hxF₁, hxX⟩
    · rw [disjoint_left]
      rintro x ⟨hxF₂, hxX⟩ ⟨hxF₁, -⟩
      exact (hcov hxX).elim hxF₁ hxF₂

/-- Metric-ball characterization of the topological frontier in any metric space. -/
theorem frontier_eq_metric_def {M : Type*} [MetricSpace M] (X : Set M) :
    frontier X = {a : M | ∀ r > 0, (Metric.ball a r ∩ X).Nonempty ∧
      (Metric.ball a r ∩ Xᶜ).Nonempty} := by
  ext a
  simp only [frontier_eq_closure_inter_closure, mem_inter_iff, Metric.mem_closure_iff,
    Set.mem_ofPred_eq, inter_comm]
  constructor
  · rintro ⟨h₁, h₂⟩ r hr
    obtain ⟨x, hxX, hax⟩ := h₁ r hr
    obtain ⟨y, hyXc, hay⟩ := h₂ r hr
    exact ⟨⟨x, hxX, Metric.mem_ball'.mpr hax⟩, ⟨y, hyXc, Metric.mem_ball'.mpr hay⟩⟩
  · intro h
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · obtain ⟨x, hxX, hax⟩ := (h r hr).1
      exact ⟨x, hxX, Metric.mem_ball'.mp hax⟩
    · obtain ⟨y, hyXc, hay⟩ := (h r hr).2
      exact ⟨y, hyXc, Metric.mem_ball'.mp hay⟩

/-- A subset $X$ of a topological space is cut by two closed sets if and only if it is not
preconnected. -/
theorem exists_closed_cuts_iff_not_isPreconnected {M : Type*} [TopologicalSpace M] (X : Set M) :
    (∃ F₁ F₂ : Set M, IsClosed F₁ ∧ IsClosed F₂ ∧ X ⊆ F₁ ∪ F₂ ∧
      (F₁ ∩ X).Nonempty ∧ (F₂ ∩ X).Nonempty ∧ Disjoint (F₁ ∩ X) (F₂ ∩ X)) ↔
      ¬ IsPreconnected X := by
  rw [← exists_cuts_iff_not_isPreconnected]
  constructor
  · rintro ⟨F₁, F₂, hF₁c, hF₂c, hcov, hF₁X, hF₂X, hdisj⟩
    refine ⟨F₂ᶜ, F₁ᶜ, hF₂c.isOpen_compl, hF₁c.isOpen_compl, ?_, ?_, ?_, ?_⟩
    · intro x hx
      by_contra hmem
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hmem
      exact Set.disjoint_left.mp hdisj ⟨hmem.2, hx⟩ ⟨hmem.1, hx⟩
    · obtain ⟨x, hxF₁, hxX⟩ := hF₁X
      have hxF₂ : x ∉ F₂ := fun hxF₂ ↦ Set.disjoint_left.mp hdisj ⟨hxF₁, hxX⟩ ⟨hxF₂, hxX⟩
      exact ⟨x, hxF₂, hxX⟩
    · obtain ⟨x, hxF₂, hxX⟩ := hF₂X
      have hxF₁ : x ∉ F₁ := fun hxF₁ ↦ Set.disjoint_left.mp hdisj ⟨hxF₁, hxX⟩ ⟨hxF₂, hxX⟩
      exact ⟨x, hxF₁, hxX⟩
    · rw [disjoint_left]
      rintro x ⟨hxF₂, hxX⟩ ⟨hxF₁, -⟩
      exact (hcov hxX).elim hxF₁ hxF₂
  · rintro ⟨A, B, hAo, hBo, hcov, hAX, hBX, hdisj⟩
    refine ⟨Bᶜ, Aᶜ, hBo.isClosed_compl, hAo.isClosed_compl, ?_, ?_, ?_, ?_⟩
    · intro x hx
      by_contra hmem
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hmem
      exact Set.disjoint_left.mp hdisj ⟨hmem.2, hx⟩ ⟨hmem.1, hx⟩
    · obtain ⟨x, hxA, hxX⟩ := hAX
      have hxB : x ∉ B := fun hxB ↦ Set.disjoint_left.mp hdisj ⟨hxA, hxX⟩ ⟨hxB, hxX⟩
      exact ⟨x, hxB, hxX⟩
    · obtain ⟨x, hxB, hxX⟩ := hBX
      have hxA : x ∉ A := fun hxA ↦ Set.disjoint_left.mp hdisj ⟨hxA, hxX⟩ ⟨hxB, hxX⟩
      exact ⟨x, hxA, hxX⟩
    · rw [disjoint_left]
      rintro x ⟨hxB, hxX⟩ ⟨hxA, -⟩
      exact (hcov hxX).elim hxA hxB

/-- A subset of `Plane` is bounded if and only if it is contained in an open metric ball of
positive radius. -/
theorem isBounded_iff_subset_ball_plane (X : Set Plane) :
    Bornology.IsBounded X ↔ ∃ c : Plane, ∃ r : ℝ, 0 < r ∧ X ⊆ Metric.ball c r := by
  constructor
  · intro hX
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : Plane)).mp hX
    refine ⟨0, max r 1, lt_of_lt_of_le zero_lt_one (le_max_right r 1),
      hr.trans (Metric.ball_subset_ball (le_max_left r 1))⟩
  · rintro ⟨c, r, _, hr⟩
    exact (Metric.isBounded_ball (x := c) (r := r)).subset hr

/-! ### Piecewise-Linear Maps and $K_{3,3}$-Configurations -/

/-- A **PL map** on $[a, b]$ ($a < b$) is a map $f : \mathbb{R} \to \mathrm{Plane}$ admitting a
strict subdivision $a = a_0 < a_1 < \dots < a_k = b$ ($k \ge 1$) such that on each closed
subinterval $[a_{i-1}, a_i]$, $f$ coincides with a non-constant affine map $t \mapsto u + t \cdot v$
($v \ne 0$). -/
def IsPLMap (f : ℝ → Plane) (a b : ℝ) : Prop :=
  a < b ∧ ∃ (k : ℕ) (p : Fin (k + 2) → ℝ), Order.IsStrictIntervalSubdivision p a b ∧
    ∀ i : Fin (k + 1), ∃ u v : Plane, v ≠ 0 ∧
      ∀ t ∈ Icc (p i.castSucc) (p i.succ), f t = u + t • v

theorem isPLMap_def (f : ℝ → Plane) (a b : ℝ) :
    IsPLMap f a b = (a < b ∧ ∃ (k : ℕ) (p : Fin (k + 2) → ℝ),
      Order.IsStrictIntervalSubdivision p a b ∧
      ∀ i : Fin (k + 1), ∃ u v : Plane, v ≠ 0 ∧
        ∀ t ∈ Icc (p i.castSucc) (p i.succ), f t = u + t • v) := rfl

theorem IsPLMap.lt {f : ℝ → Plane} {a b : ℝ} (hf : IsPLMap f a b) : a < b := hf.1

/-- On each subinterval of a PL subdivision, $f$ agrees with `AffineMap.lineMap` between the
subinterval endpoints, and those endpoints are distinct. -/
theorem IsPLMap.exists_subdivision_lineMap {f : ℝ → Plane} {a b : ℝ} (hf : IsPLMap f a b) :
    ∃ (k : ℕ) (p : Fin (k + 2) → ℝ), Order.IsStrictIntervalSubdivision p a b ∧
      ∀ i : Fin (k + 1), f (p i.castSucc) ≠ f (p i.succ) ∧
        ∀ t ∈ Icc (p i.castSucc) (p i.succ),
          f t = AffineMap.lineMap (f (p i.castSucc)) (f (p i.succ))
            ((t - p i.castSucc) / (p i.succ - p i.castSucc)) := by
  obtain ⟨_, k, p, hp, hseg⟩ := hf
  refine ⟨k, p, hp, fun i ↦ ?_⟩
  obtain ⟨u, v, hv, hft⟩ := hseg i
  have hlt : p i.castSucc < p i.succ := hp.apply_castSucc_lt_succ i
  have hden : p i.succ - p i.castSucc ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have h0 := hft (p i.castSucc) (left_mem_Icc.mpr hlt.le)
  have h1 := hft (p i.succ) (right_mem_Icc.mpr hlt.le)
  refine ⟨fun heq ↦ hv ?_, fun t ht ↦ ?_⟩
  · have hsmul : (p i.succ - p i.castSucc) • v = 0 := by
      have hsub : (u + p i.succ • v) - (u + p i.castSucc • v) = 0 := by
        rw [← h0, ← h1, heq, sub_self]
      have hid : (u + p i.succ • v) - (u + p i.castSucc • v) =
          (p i.succ - p i.castSucc) • v := by module
      rwa [← hid]
    exact (smul_eq_zero.mp hsmul).resolve_left hden
  · rw [hft t ht, h0, h1, AffineMap.lineMap_apply]
    set s := (t - p i.castSucc) / (p i.succ - p i.castSucc)
    have hs : s * (p i.succ - p i.castSucc) = t - p i.castSucc := div_mul_cancel₀ _ hden
    have hcoeff : (1 - s) * p i.castSucc + s * p i.succ = t := by
      have h1 : (1 - s) * p i.castSucc + s * p i.succ =
          p i.castSucc + s * (p i.succ - p i.castSucc) := by ring
      rw [h1, hs, add_sub_cancel]
    calc u + t • v
        = (1 - s + s) • u + ((1 - s) * p i.castSucc + s * p i.succ) • v := by
          rw [sub_add_cancel, one_smul, hcoeff]
      _ = s • ((u + p i.succ • v) - (u + p i.castSucc • v)) + (u + p i.castSucc • v) := by
          module

private lemma continuousOn_iUnion_fin_Icc {f : ℝ → Plane} {n : ℕ}
    {s t : Fin (n + 1) → ℝ} (hf : ∀ i, ContinuousOn f (Icc (s i) (t i))) :
    ContinuousOn f (⋃ i : Fin (n + 1), Icc (s i) (t i)) := by
  induction n with
  | zero =>
    have huniv : (⋃ i : Fin 1, Icc (s i) (t i)) = Icc (s 0) (t 0) := by
      ext x
      simp
    rw [huniv]
    exact hf 0
  | succ m ih =>
    have hunion : (⋃ i : Fin (m + 2), Icc (s i) (t i)) =
        (⋃ i : Fin (m + 1), Icc (s i.castSucc) (t i.castSucc)) ∪
          Icc (s (Fin.last (m + 1))) (t (Fin.last (m + 1))) := by
      ext x
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hi⟩
        exact Fin.lastCases (fun hlast ↦ Or.inr hlast) (fun j hj ↦ Or.inl ⟨j, hj⟩) i hi
      · rintro (⟨j, hj⟩ | hlast)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last (m + 1), hlast⟩
    rw [hunion]
    have hclosed : IsClosed (⋃ i : Fin (m + 1), Icc (s i.castSucc) (t i.castSucc)) :=
      isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc
    exact ContinuousOn.union_of_isClosed (ih fun i ↦ hf i.castSucc)
      (hf (Fin.last (m + 1))) hclosed isClosed_Icc

/-- Every PL map on $[a, b]$ is continuous on $[a, b]$. -/
theorem IsPLMap.continuousOn {f : ℝ → Plane} {a b : ℝ} (hf : IsPLMap f a b) :
    ContinuousOn f (Icc a b) := by
  obtain ⟨k, p, hp, hseg⟩ := hf.exists_subdivision_lineMap
  rw [← hp.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos k)]
  refine continuousOn_iUnion_fin_Icc fun i ↦ ?_
  have hcont : ContinuousOn (fun t : ℝ ↦ AffineMap.lineMap (f (p i.castSucc)) (f (p i.succ))
      ((t - p i.castSucc) / (p i.succ - p i.castSucc))) (Icc (p i.castSucc) (p i.succ)) :=
    Continuous.continuousOn (by fun_prop)
  exact hcont.congr (fun t ht ↦ (hseg i).2 t ht)

/-- Every PL map on $[a, b]$ satisfies `TauCeti.IsPLOn f (Set.Icc a b)`. -/
theorem IsPLMap.isPLOn {f : ℝ → Plane} {a b : ℝ} (hf : IsPLMap f a b) :
    TauCeti.IsPLOn f (Icc a b) := by
  obtain ⟨k, p, hp, hseg⟩ := hf.exists_subdivision_lineMap
  refine TauCeti.IsPiecewiseAffineOn.isPLOn ?_
  refine TauCeti.isPiecewiseAffineOn_Icc_of_isIntervalSubdivision
    (A := fun i ↦ TauCeti.secantAffineMap p (f ∘ p) i)
    hp.isIntervalSubdivision fun i t ht ↦ ?_
  rw [TauCeti.secantAffineMap_apply, (hseg i).2 t ht, AffineMap.lineMap_apply_module']
  simp only [Function.comp_apply, div_eq_inv_mul, add_comm]

/-- A **PL arc** is a PL map that is also an arc. -/
def IsPLArc (f : ℝ → Plane) (a b : ℝ) : Prop :=
  IsPLMap f a b ∧ IsArc f a b

theorem isPLArc_def (f : ℝ → Plane) (a b : ℝ) :
    IsPLArc f a b = (IsPLMap f a b ∧ IsArc f a b) := rfl

/-- A **PL circuit** is a PL map that is also a circuit. -/
def IsPLCircuit (f : ℝ → Plane) (a b : ℝ) : Prop :=
  IsPLMap f a b ∧ IsCircuit f a b

theorem isPLCircuit_def (f : ℝ → Plane) (a b : ℝ) :
    IsPLCircuit f a b = (IsPLMap f a b ∧ IsCircuit f a b) := rfl

private lemma isPLMap_of_isPLOn_of_injOn_Ico {f : ℝ → Plane} {a b : ℝ} (hab : a < b)
    (hpl : TauCeti.IsPLOn f (Icc a b)) (hinj : InjOn f (Ico a b)) :
    IsPLMap f a b := by
  obtain ⟨k, p, A, hp, hA⟩ := (TauCeti.isPLOn_Icc_iff_exists_isStrictIntervalSubdivision hab).mp hpl
  refine ⟨hab, k, p, hp, fun i ↦ ?_⟩
  let u : Plane := A i 0
  let v : Plane := A i 1 - A i 0
  have haff : ∀ t : ℝ, A i t = u + t • v := by
    intro t
    have hline : AffineMap.lineMap (0 : ℝ) 1 t = t := by
      rw [AffineMap.lineMap_apply]
      simp
    have h1 := (A i).apply_lineMap (0 : ℝ) 1 t
    rw [hline, AffineMap.lineMap_apply_module'] at h1
    rw [h1, add_comm]
  refine ⟨u, v, fun hv ↦ ?_, fun t ht ↦ (hA i ht).trans (haff t)⟩
  set t₀ : ℝ := p i.castSucc
  set t₁ : ℝ := p i.succ
  have hlt : t₀ < t₁ := hp.apply_castSucc_lt_succ i
  have ht₀_ge : a ≤ t₀ := (hp.isIntervalSubdivision.mem_Icc i.castSucc).1
  have ht₁_le : t₁ ≤ b := (hp.isIntervalSubdivision.mem_Icc i.succ).2
  set m : ℝ := (t₀ + t₁) / 2
  have hm_gt : t₀ < m := by dsimp [m]; linarith
  have hm_lt : m < t₁ := by dsimp [m]; linarith
  have ht₀_mem_Ico : t₀ ∈ Ico a b := ⟨ht₀_ge, hlt.trans_le ht₁_le⟩
  have hm_mem_Ico : m ∈ Ico a b := ⟨(ht₀_ge.trans_lt hm_gt).le, hm_lt.trans_le ht₁_le⟩
  have ht₀_mem_Icc : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.mpr hlt.le
  have hm_mem_Icc : m ∈ Icc t₀ t₁ := ⟨hm_gt.le, hm_lt.le⟩
  have hfeq : f t₀ = f m := by
    rw [hA i ht₀_mem_Icc, hA i hm_mem_Icc, haff t₀, haff m, hv, smul_zero, smul_zero]
  exact hm_gt.ne (hinj ht₀_mem_Ico hm_mem_Ico hfeq)

/-- A PL arc is equivalently a map on $[a, b]$ that is `TauCeti.IsPLOn` and an arc. -/
theorem isPLArc_iff_isPLOn {f : ℝ → Plane} {a b : ℝ} :
    IsPLArc f a b ↔ TauCeti.IsPLOn f (Icc a b) ∧ IsArc f a b :=
  ⟨fun hf ↦ ⟨hf.1.isPLOn, hf.2⟩,
    fun ⟨hpl, harc⟩ ↦ ⟨isPLMap_of_isPLOn_of_injOn_Ico harc.lt hpl
      (harc.injOn.mono Ico_subset_Icc_self), harc⟩⟩

/-- A PL circuit is equivalently a map on $[a, b]$ that is `TauCeti.IsPLOn` and a circuit. -/
theorem isPLCircuit_iff_isPLOn {f : ℝ → Plane} {a b : ℝ} :
    IsPLCircuit f a b ↔ TauCeti.IsPLOn f (Icc a b) ∧ IsCircuit f a b :=
  ⟨fun hf ↦ ⟨hf.1.isPLOn, hf.2⟩,
    fun ⟨hpl, hcirc⟩ ↦ ⟨isPLMap_of_isPLOn_of_injOn_Ico hcirc.lt hpl hcirc.injOn_Ico, hcirc⟩⟩

/-- The interval trace of a PL map is the union of the line segments joining consecutive
subdivision vertices. -/
theorem IsPLMap.intervalImage_eq_iUnion_segment {f : ℝ → Plane} {a b : ℝ} (hf : IsPLMap f a b) :
    ∃ (k : ℕ) (p : Fin (k + 2) → ℝ), Order.IsStrictIntervalSubdivision p a b ∧
      intervalImage f a b = ⋃ i : Fin (k + 1), segment ℝ (f (p i.castSucc)) (f (p i.succ)) := by
  obtain ⟨k, p, hp, hseg⟩ := hf.exists_subdivision_lineMap
  refine ⟨k, p, hp, ?_⟩
  rw [intervalImage_def, ← hp.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos k),
    Set.image_iUnion]
  refine Set.iUnion_congr fun i ↦ ?_
  rw [segment_eq_image_lineMap]
  have hlt : p i.castSucc < p i.succ := hp.apply_castSucc_lt_succ i
  have hden : (0 : ℝ) < p i.succ - p i.castSucc := sub_pos.mpr hlt
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨(t - p i.castSucc) / (p i.succ - p i.castSucc), ⟨?_, ?_⟩,
      ((hseg i).2 t ⟨ht0, ht1⟩).symm⟩
    · exact div_nonneg (sub_nonneg.mpr ht0) hden.le
    · rw [div_le_one hden]
      exact sub_le_sub_right ht1 _
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    let t : ℝ := p i.castSucc + s * (p i.succ - p i.castSucc)
    have ht0 : p i.castSucc ≤ t := le_add_of_nonneg_right (mul_nonneg hs0 hden.le)
    have ht1 : t ≤ p i.succ := by
      have hmul : s * (p i.succ - p i.castSucc) ≤ p i.succ - p i.castSucc := by
        nlinarith
      linarith
    have hs_eq : (t - p i.castSucc) / (p i.succ - p i.castSucc) = s := by
      dsimp [t]
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hden.ne']
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    rw [(hseg i).2 t ⟨ht0, ht1⟩, hs_eq]

/-- A **$K_{3,3}$-configuration** consists of two disjoint 3-element point sets $U, V \subseteq
\mathrm{Plane}$ and nine arcs $f_{u,v}$ on $[a, b]$ ($u \in U, v \in V$) joining $u$ to $v$
with pairwise disjoint open interiors disjoint from $U \cup V$. -/
def IsK33Config (U V : Set Plane) (f : Plane → Plane → ℝ → Plane) (a b : ℝ) : Prop :=
  a < b ∧ U.ncard = 3 ∧ V.ncard = 3 ∧ Disjoint U V ∧
    (∀ u ∈ U, ∀ v ∈ V, IsArc (f u v) a b ∧ f u v a = u ∧ f u v b = v) ∧
    (∀ u ∈ U, ∀ v ∈ V, Disjoint (openImage (f u v) a b) (U ∪ V)) ∧
    ∀ u ∈ U, ∀ v ∈ V, ∀ u' ∈ U, ∀ v' ∈ V, (u, v) ≠ (u', v') →
      Disjoint (openImage (f u v) a b) (openImage (f u' v') a b)

theorem isK33Config_def (U V : Set Plane) (f : Plane → Plane → ℝ → Plane) (a b : ℝ) :
    IsK33Config U V f a b = (a < b ∧ U.ncard = 3 ∧ V.ncard = 3 ∧ Disjoint U V ∧
      (∀ u ∈ U, ∀ v ∈ V, IsArc (f u v) a b ∧ f u v a = u ∧ f u v b = v) ∧
      (∀ u ∈ U, ∀ v ∈ V, Disjoint (openImage (f u v) a b) (U ∪ V)) ∧
      ∀ u ∈ U, ∀ v ∈ V, ∀ u' ∈ U, ∀ v' ∈ V, (u, v) ≠ (u', v') →
        Disjoint (openImage (f u v) a b) (openImage (f u' v') a b)) := rfl

/-- A **PL $K_{3,3}$-configuration** is a $K_{3,3}$-configuration whose nine arcs are PL maps. -/
def IsPLK33Config (U V : Set Plane) (f : Plane → Plane → ℝ → Plane) (a b : ℝ) : Prop :=
  IsK33Config U V f a b ∧ ∀ u ∈ U, ∀ v ∈ V, IsPLMap (f u v) a b

theorem isPLK33Config_def (U V : Set Plane) (f : Plane → Plane → ℝ → Plane) (a b : ℝ) :
    IsPLK33Config U V f a b =
      (IsK33Config U V f a b ∧ ∀ u ∈ U, ∀ v ∈ V, IsPLMap (f u v) a b) := rfl

/-! ### Reparametrization, Concatenation, and Reversal -/

/-- Linear reparametrization of a curve on $[a, b]$ onto $[c, d]$. -/
noncomputable def reparam {X : Type*} (f : ℝ → X) (a b c d : ℝ) (x : ℝ) : X :=
  f ((b - a) / (d - c) * (x - c) + a)

@[simp]
theorem reparam_apply {X : Type*} (f : ℝ → X) (a b c d x : ℝ) :
    reparam f a b c d x = f ((b - a) / (d - c) * (x - c) + a) := rfl

theorem reparam_left {X : Type*} (f : ℝ → X) (a b c d : ℝ) :
    reparam f a b c d c = f a := by
  simp

theorem reparam_right {X : Type*} (f : ℝ → X) (a b c : ℝ) {d : ℝ} (hcd : c < d) :
    reparam f a b c d d = f b := by
  simp [div_mul_cancel₀ _ (sub_ne_zero.mpr hcd.ne')]

theorem intervalImage_reparam {X : Type*} (f : ℝ → X) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) :
    intervalImage (reparam f a b c d) c d = intervalImage f a b := by
  ext y
  simp only [mem_intervalImage_iff, reparam_apply]
  have hcd0 : (0 : ℝ) < d - c := sub_pos.mpr hcd
  have hab0 : (0 : ℝ) < b - a := sub_pos.mpr hab
  constructor
  · rintro ⟨x, ⟨hcx, hxd⟩, rfl⟩
    refine ⟨(b - a) / (d - c) * (x - c) + a, ⟨?_, ?_⟩, rfl⟩
    · exact le_add_of_nonneg_left (mul_nonneg (div_nonneg hab0.le hcd0.le) (sub_nonneg.mpr hcx))
    · have hle : (b - a) / (d - c) * (x - c) ≤ b - a := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hcd0]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right hxd c) hab0.le
      linarith
  · rintro ⟨t, ⟨hat, htb⟩, rfl⟩
    refine ⟨(d - c) / (b - a) * (t - a) + c, ⟨?_, ?_⟩, ?_⟩
    · exact le_add_of_nonneg_left (mul_nonneg (div_nonneg hcd0.le hab0.le) (sub_nonneg.mpr hat))
    · have hle : (d - c) / (b - a) * (t - a) ≤ d - c := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hab0]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right htb a) hcd0.le
      linarith
    · congr 1
      field_simp [hab0.ne', hcd0.ne']
      ring

theorem openImage_reparam {X : Type*} (f : ℝ → X) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) :
    openImage (reparam f a b c d) c d = openImage f a b := by
  ext y
  simp only [mem_openImage_iff, reparam_apply]
  have hcd0 : (0 : ℝ) < d - c := sub_pos.mpr hcd
  have hab0 : (0 : ℝ) < b - a := sub_pos.mpr hab
  constructor
  · rintro ⟨x, ⟨hcx, hxd⟩, rfl⟩
    refine ⟨(b - a) / (d - c) * (x - c) + a, ⟨?_, ?_⟩, rfl⟩
    · exact lt_add_of_pos_left a (mul_pos (div_pos hab0 hcd0) (sub_pos.mpr hcx))
    · have hlt : (b - a) / (d - c) * (x - c) < b - a := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hcd0]
        exact mul_lt_mul_of_pos_left (sub_lt_sub_right hxd c) hab0
      linarith
  · rintro ⟨t, ⟨hat, htb⟩, rfl⟩
    refine ⟨(d - c) / (b - a) * (t - a) + c, ⟨?_, ?_⟩, ?_⟩
    · exact lt_add_of_pos_left c (mul_pos (div_pos hcd0 hab0) (sub_pos.mpr hat))
    · have hlt : (d - c) / (b - a) * (t - a) < d - c := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hab0]
        exact mul_lt_mul_of_pos_left (sub_lt_sub_right htb a) hcd0
      linarith
    · congr 1
      field_simp [hab0.ne', hcd0.ne']
      ring

theorem continuousOn_reparam {X : Type*} [TopologicalSpace X] {f : ℝ → X} {a b c d : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hab : a < b) (hcd : c < d) :
    ContinuousOn (reparam f a b c d) (Icc c d) := by
  refine hf.comp (Continuous.continuousOn (by fun_prop)) fun x ⟨hcx, hxd⟩ ↦ ⟨?_, ?_⟩
  · exact le_add_of_nonneg_left
      (mul_nonneg (div_nonneg (sub_pos.mpr hab).le (sub_pos.mpr hcd).le) (sub_nonneg.mpr hcx))
  · have hle : (b - a) / (d - c) * (x - c) ≤ b - a := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hcd)]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hxd c) (sub_pos.mpr hab).le
    linarith

theorem IsArc.reparam {f : ℝ → Plane} {a b c d : ℝ} (hf : IsArc f a b) (hcd : c < d) :
    IsArc (reparam f a b c d) c d := by
  refine ⟨hcd, continuousOn_reparam hf.continuousOn hf.lt hcd, fun x hx y hy hxy ↦ ?_⟩
  have hden : (b - a) / (d - c) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hf.lt.ne') (sub_ne_zero.mpr hcd.ne')
  have hmem : ∀ z ∈ Icc c d, (b - a) / (d - c) * (z - c) + a ∈ Icc a b := fun z ⟨hcz, hzd⟩ ↦ by
    refine ⟨le_add_of_nonneg_left
      (mul_nonneg (div_nonneg (sub_pos.mpr hf.lt).le (sub_pos.mpr hcd).le)
        (sub_nonneg.mpr hcz)), ?_⟩
    have hle : (b - a) / (d - c) * (z - c) ≤ b - a := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hcd)]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hzd c) (sub_pos.mpr hf.lt).le
    linarith
  have heq := hf.injOn (hmem x hx) (hmem y hy) hxy
  have hmul : (b - a) / (d - c) * (x - c) = (b - a) / (d - c) * (y - c) := add_right_cancel heq
  exact sub_left_inj.mp (mul_left_cancel₀ hden hmul)

theorem IsCircuit.reparam {f : ℝ → Plane} {a b c d : ℝ} (hf : IsCircuit f a b) (hcd : c < d) :
    IsCircuit (reparam f a b c d) c d := by
  refine ⟨hcd, continuousOn_reparam hf.continuousOn hf.lt hcd, fun x hx y hy hxy ↦ ?_⟩
  set φ : ℝ → ℝ := fun z ↦ (b - a) / (d - c) * (z - c) + a
  have hden : (b - a) / (d - c) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hf.lt.ne') (sub_ne_zero.mpr hcd.ne')
  have hφ_inj : Function.Injective φ := fun z₁ z₂ hz ↦
    sub_left_inj.mp (mul_left_cancel₀ hden (add_right_cancel hz))
  have hφc : φ c = a := by simp [φ]
  have hφd : φ d = b := by simp [φ, div_mul_cancel₀ _ (sub_ne_zero.mpr hcd.ne')]
  have hmem : ∀ z ∈ Icc c d, φ z ∈ Icc a b := fun z ⟨hcz, hzd⟩ ↦ by
    refine ⟨le_add_of_nonneg_left
      (mul_nonneg (div_nonneg (sub_pos.mpr hf.lt).le (sub_pos.mpr hcd).le)
        (sub_nonneg.mpr hcz)), ?_⟩
    have hle : (b - a) / (d - c) * (z - c) ≤ b - a := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hcd)]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hzd c) (sub_pos.mpr hf.lt).le
    linarith
  rw [reparam_apply, reparam_apply, hf.2.2 (φ x) (hmem x hx) (φ y) (hmem y hy) (hφ_inj.ne hxy)]
  have himg : ({φ x, φ y} : Set ℝ) = φ '' {x, y} := by simp
  have himg2 : ({a, b} : Set ℝ) = φ '' {c, d} := by simp [hφc, hφd]
  rw [himg, himg2]
  exact Set.image_eq_image hφ_inj

theorem IsPLMap.reparam {f : ℝ → Plane} {a b c d : ℝ} (hf : IsPLMap f a b) (hcd : c < d) :
    IsPLMap (reparam f a b c d) c d := by
  obtain ⟨hab, k, p, hp, hseg⟩ := hf
  set α : ℝ := (b - a) / (d - c)
  have hα : 0 < α := div_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)
  let q : Fin (k + 2) → ℝ := fun j ↦ (d - c) / (b - a) * (p j - a) + c
  have hq : Order.IsStrictIntervalSubdivision q c d := by
    rw [Order.isStrictIntervalSubdivision_iff]
    refine ⟨fun i j hij ↦ ?_, ?_, ?_⟩
    · dsimp [q]
      linarith [mul_lt_mul_of_pos_left (hp.strictMono hij) (div_pos (sub_pos.mpr hcd)
        (sub_pos.mpr hab))]
    · simp [q, hp.isIntervalSubdivision.apply_zero]
    · simp [q, hp.isIntervalSubdivision.apply_last,
        div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
  refine ⟨hcd, k, q, hq, fun i ↦ ?_⟩
  obtain ⟨u, v, hv, hft⟩ := hseg i
  refine ⟨u + (a - α * c) • v, α • v, smul_ne_zero hα.ne' hv, fun t ht ↦ ?_⟩
  have ht' : α * (t - c) + a ∈ Icc (p i.castSucc) (p i.succ) := by
    have h1 : α * (q i.castSucc - c) + a = p i.castSucc := by
      dsimp [q, α]; field_simp [hab.ne', hcd.ne']; ring
    have h2 : α * (q i.succ - c) + a = p i.succ := by
      dsimp [q, α]; field_simp [hab.ne', hcd.ne']; ring
    refine ⟨?_, ?_⟩
    · rw [← h1]
      linarith [mul_le_mul_of_nonneg_left ht.1 hα.le]
    · rw [← h2]
      linarith [mul_le_mul_of_nonneg_left ht.2 hα.le]
  rw [reparam_apply, hft _ ht']
  change u + (α * (t - c) + a) • v = (u + (a - α * c) • v) + t • (α • v)
  module

/-- Concatenation $f + g$ of two maps $f, g$ on $[a, b]$. -/
noncomputable def concat {X : Type*} (f g : ℝ → X) (a b : ℝ) (x : ℝ) : X :=
  if x ≤ (a + b) / 2 then f (2 * x - a) else g (2 * x - b)

theorem concat_apply_le {X : Type*} (f g : ℝ → X) {a b x : ℝ} (hx : x ≤ (a + b) / 2) :
    concat f g a b x = f (2 * x - a) := by
  unfold concat
  split_ifs with h
  · rfl
  · exact absurd hx h

theorem concat_apply_gt {X : Type*} (f g : ℝ → X) {a b x : ℝ} (hx : (a + b) / 2 < x) :
    concat f g a b x = g (2 * x - b) := by
  unfold concat
  split_ifs with h
  · exact absurd hx (not_lt.mpr h)
  · rfl

theorem concat_apply_ge {X : Type*} (f g : ℝ → X) {a b x : ℝ} (hfg : f b = g a)
    (hx : (a + b) / 2 ≤ x) :
    concat f g a b x = g (2 * x - b) := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [concat_apply_le f g le_rfl]
    have h1 : 2 * ((a + b) / 2) - a = b := by ring
    have h2 : 2 * ((a + b) / 2) - b = a := by ring
    rw [h1, h2, hfg]
  · exact concat_apply_gt f g hlt

@[simp]
theorem concat_left {X : Type*} (f g : ℝ → X) {a b : ℝ} (hab : a ≤ b) :
    concat f g a b a = f a := by
  rw [concat_apply_le f g (by linarith)]
  ring_nf

@[simp]
theorem concat_right {X : Type*} (f g : ℝ → X) {a b : ℝ} (hab : a < b) :
    concat f g a b b = g b := by
  rw [concat_apply_gt f g (by linarith)]
  ring_nf

theorem intervalImage_concat {X : Type*} (f g : ℝ → X) {a b : ℝ} (hab : a < b) (hfg : f b = g a) :
    intervalImage (concat f g a b) a b = intervalImage f a b ∪ intervalImage g a b := by
  ext y
  simp only [mem_intervalImage_iff, mem_union]
  constructor
  · rintro ⟨x, ⟨hax, hxb⟩, rfl⟩
    by_cases hx : x ≤ (a + b) / 2
    · rw [concat_apply_le f g hx]
      exact Or.inl ⟨2 * x - a, ⟨by linarith, by linarith⟩, rfl⟩
    · rw [concat_apply_gt f g (not_le.mp hx)]
      exact Or.inr ⟨2 * x - b, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro (⟨t, ⟨hat, htb⟩, rfl⟩ | ⟨t, ⟨hat, htb⟩, rfl⟩)
    · refine ⟨(t + a) / 2, ⟨by linarith [hab], by linarith [hab]⟩, ?_⟩
      rw [concat_apply_le f g (by linarith)]
      ring_nf
    · refine ⟨(t + b) / 2, ⟨by linarith [hab], by linarith [hab]⟩, ?_⟩
      rw [concat_apply_ge f g hfg (by linarith)]
      ring_nf

theorem openImage_concat {X : Type*} (f g : ℝ → X) {a b : ℝ} (hab : a < b) :
    openImage (concat f g a b) a b = openImage f a b ∪ {f b} ∪ openImage g a b := by
  ext y
  simp only [mem_openImage_iff, mem_union, mem_singleton_iff]
  constructor
  · rintro ⟨x, ⟨hax, hxb⟩, rfl⟩
    rcases lt_trichotomy x ((a + b) / 2) with hx | rfl | hx
    · rw [concat_apply_le f g hx.le]
      exact Or.inl (Or.inl ⟨2 * x - a, ⟨by linarith, by linarith⟩, rfl⟩)
    · rw [concat_apply_le f g le_rfl]
      exact Or.inl (Or.inr (by ring_nf))
    · rw [concat_apply_gt f g hx]
      exact Or.inr ⟨2 * x - b, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ((⟨t, ⟨hat, htb⟩, rfl⟩ | rfl) | ⟨t, ⟨hat, htb⟩, rfl⟩)
    · refine ⟨(t + a) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [concat_apply_le f g (by linarith)]
      ring_nf
    · refine ⟨(a + b) / 2, ⟨by linarith [hab], by linarith [hab]⟩, ?_⟩
      rw [concat_apply_le f g le_rfl]
      ring_nf
    · refine ⟨(t + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [concat_apply_gt f g (by linarith)]
      ring_nf

theorem continuousOn_concat {X : Type*} [TopologicalSpace X] {f g : ℝ → X} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) (hfg : f b = g a) :
    ContinuousOn (concat f g a b) (Icc a b) := by
  have hcov : Icc a b = Icc a ((a + b) / 2) ∪ Icc ((a + b) / 2) b := by
    ext x
    simp only [mem_Icc, mem_union]
    constructor
    · rintro ⟨hax, hxb⟩
      by_cases hx : x ≤ (a + b) / 2
      · exact Or.inl ⟨hax, hx⟩
      · exact Or.inr ⟨(not_le.mp hx).le, hxb⟩
    · rintro (⟨hax, hx⟩ | ⟨hx, hxb⟩) <;> exact ⟨by linarith, by linarith⟩
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · have hc1 : ContinuousOn (fun x : ℝ ↦ f (2 * x - a)) (Icc a ((a + b) / 2)) :=
      hf.comp (Continuous.continuousOn (by fun_prop)) fun x ⟨hax, hx⟩ ↦ ⟨by linarith, by linarith⟩
    exact hc1.congr fun x ⟨_, hx⟩ ↦ concat_apply_le f g hx
  · have hc2 : ContinuousOn (fun x : ℝ ↦ g (2 * x - b)) (Icc ((a + b) / 2) b) :=
      hg.comp (Continuous.continuousOn (by fun_prop)) fun x ⟨hx, hxb⟩ ↦ ⟨by linarith, by linarith⟩
    exact hc2.congr fun x ⟨hx, _⟩ ↦ concat_apply_ge f g hfg hx

theorem IsPLMap.concat {f g : ℝ → Plane} {a b : ℝ} (hf : IsPLMap f a b) (hg : IsPLMap g a b)
    (hfg : f b = g a) :
    IsPLMap (concat f g a b) a b := by
  obtain ⟨hab, k₁, p₁, hp₁, hseg₁⟩ := hf
  obtain ⟨_, k₂, p₂, hp₂, hseg₂⟩ := hg
  let m : ℝ := (a + b) / 2
  let q : Fin (k₁ + k₂ + 3) → ℝ := fun j ↦
    if h : (j : ℕ) ≤ k₁ + 1 then
      (p₁ ⟨j, by omega⟩ + a) / 2
    else
      (p₂ ⟨j - (k₁ + 1), by omega⟩ + b) / 2
  have hq : Order.IsStrictIntervalSubdivision q a b := by
    rw [Order.isStrictIntervalSubdivision_iff]
    refine ⟨fun i j hij ↦ ?_, ?_, ?_⟩
    · dsimp [q]
      by_cases hi : (i : ℕ) ≤ k₁ + 1 <;> by_cases hj : (j : ℕ) ≤ k₁ + 1
      · rw [dite_eq_left hi, dite_eq_left hj]
        have hij' : (⟨i, by omega⟩ : Fin (k₁ + 2)) < ⟨j, by omega⟩ :=
          Fin.mk_lt_mk.mpr hij
        linarith [add_lt_add_right (hp₁.strictMono hij') a]
      · rw [dite_eq_left hi, dite_eq_right hj]
        have h1 : (p₁ ⟨i, by omega⟩ + a) / 2 ≤ m := by
          dsimp [m]
          linarith [(hp₁.isIntervalSubdivision.mem_Icc ⟨i, by omega⟩).2]
        have hm2 : m = (p₂ 0 + b) / 2 := by
          rw [hp₂.isIntervalSubdivision.apply_zero]
        have hlt2 : (0 : Fin (k₂ + 2)) < ⟨j - (k₁ + 1), by omega⟩ :=
          Fin.mk_lt_mk.mpr (by change 0 < (j : ℕ) - (k₁ + 1); omega)
        have h2 : m < (p₂ ⟨j - (k₁ + 1), by omega⟩ + b) / 2 := by
          rw [hm2]
          linarith [add_lt_add_right (hp₂.strictMono hlt2) b]
        exact h1.trans_lt h2
      · omega
      · rw [dite_eq_right hi, dite_eq_right hj]
        have hij' : (⟨i - (k₁ + 1), by omega⟩ : Fin (k₂ + 2)) < ⟨j - (k₁ + 1), by omega⟩ :=
          Fin.mk_lt_mk.mpr (by omega)
        linarith [add_lt_add_right (hp₂.strictMono hij') b]
    · simp [q, hp₁.isIntervalSubdivision.apply_zero]
    · have hlast : (⟨(Fin.last (k₁ + k₂ + 2) : ℕ) - (k₁ + 1), by omega⟩ : Fin (k₂ + 2)) =
          Fin.last (k₂ + 1) := by
        ext; simp only [Fin.val_last]; omega
      simp only [q]
      rw [dite_eq_right (by simp only [Fin.val_last]; omega), hlast,
        hp₂.isIntervalSubdivision.apply_last]
      ring
  refine ⟨hab, k₁ + k₂ + 1, q, hq, fun i ↦ ?_⟩
  by_cases hi : (i : ℕ) ≤ k₁
  · let i₁ : Fin (k₁ + 1) := ⟨i, by omega⟩
    obtain ⟨u, v, hv, hft⟩ := hseg₁ i₁
    refine ⟨u - a • v, (2 : ℝ) • v, smul_ne_zero two_ne_zero hv, fun t ht ↦ ?_⟩
    have hq_cs : q i.castSucc = (p₁ i₁.castSucc + a) / 2 := by
      have hic : (i.castSucc : ℕ) ≤ k₁ + 1 := by simp; omega
      simp only [q, dite_eq_left hic]
      rfl
    have hq_sc : q i.succ = (p₁ i₁.succ + a) / 2 := by
      have his : (i.succ : ℕ) ≤ k₁ + 1 := by simp; omega
      simp only [q, dite_eq_left his]
      rfl
    have htm : t ≤ m := by
      have hle : q i.succ ≤ m := by
        rw [hq_sc]
        dsimp [m]
        linarith [(hp₁.isIntervalSubdivision.mem_Icc i₁.succ).2]
      exact ht.2.trans hle
    have ht1 : p₁ i₁.castSucc ≤ 2 * t - a := by linarith [ht.1, hq_cs]
    have ht2 : 2 * t - a ≤ p₁ i₁.succ := by linarith [ht.2, hq_sc]
    rw [concat_apply_le f g htm, hft (2 * t - a) ⟨ht1, ht2⟩]
    change u + (2 * t - a) • v = (u - a • v) + t • ((2 : ℝ) • v)
    module
  · let i₂ : Fin (k₂ + 1) := ⟨i - (k₁ + 1), by omega⟩
    obtain ⟨u, v, hv, hft⟩ := hseg₂ i₂
    refine ⟨u - b • v, (2 : ℝ) • v, smul_ne_zero two_ne_zero hv, fun t ht ↦ ?_⟩
    have hq_cs : q i.castSucc = (p₂ i₂.castSucc + b) / 2 := by
      by_cases hic : (i.castSucc : ℕ) ≤ k₁ + 1
      · have heq : (i : ℕ) = k₁ + 1 := by simp at hic; omega
        have hi2z : i₂.castSucc = 0 := by ext; simp [i₂, heq]
        simp only [q]
        rw [dite_eq_left hic, hi2z, hp₂.isIntervalSubdivision.apply_zero]
        have hidx : (⟨(i.castSucc : ℕ), by omega⟩ : Fin (k₁ + 2)) = Fin.last (k₁ + 1) := by
          ext; simp [heq]
        rw [hidx, hp₁.isIntervalSubdivision.apply_last]
        ring
      · simp only [q]
        rw [dite_eq_right hic]
        have hidx : (⟨(i.castSucc : ℕ) - (k₁ + 1), by omega⟩ : Fin (k₂ + 2)) = i₂.castSucc := by
          ext; rfl
        rw [hidx]
    have hq_sc : q i.succ = (p₂ i₂.succ + b) / 2 := by
      have his : ¬ ((i.succ : ℕ) ≤ k₁ + 1) := by simp; omega
      simp only [q]
      rw [dite_eq_right his]
      have hidx : (⟨(i.succ : ℕ) - (k₁ + 1), by omega⟩ : Fin (k₂ + 2)) = i₂.succ := by
        ext; simp [i₂]; omega
      rw [hidx]
    have hmt : m ≤ t := by
      have hle : m ≤ q i.castSucc := by
        rw [hq_cs]
        dsimp [m]
        linarith [(hp₂.isIntervalSubdivision.mem_Icc i₂.castSucc).1]
      exact hle.trans ht.1
    have ht1 : p₂ i₂.castSucc ≤ 2 * t - b := by linarith [ht.1, hq_cs]
    have ht2 : 2 * t - b ≤ p₂ i₂.succ := by linarith [ht.2, hq_sc]
    rw [concat_apply_ge f g hfg hmt, hft (2 * t - b) ⟨ht1, ht2⟩]
    change u + (2 * t - b) • v = (u - b • v) + t • ((2 : ℝ) • v)
    module

theorem IsArc.concat {f g : ℝ → Plane} {a b : ℝ} (hf : IsArc f a b) (hg : IsArc g a b)
    (hfg : f b = g a) (hdisj : Disjoint (intervalImage f a b) (g '' Ioc a b)) :
    IsArc (_root_.Papers.arxiv_2604_04296.concat f g a b) a b := by
  refine ⟨hf.lt, continuousOn_concat hf.continuousOn hg.continuousOn hfg,
    fun x hx y hy hxy ↦ ?_⟩
  rcases le_or_gt x ((a + b) / 2) with hx1 | hx1 <;>
    rcases le_or_gt y ((a + b) / 2) with hy1 | hy1
  · rw [concat_apply_le f g hx1, concat_apply_le f g hy1] at hxy
    have heq := hf.injOn ⟨by linarith [hx.1], by linarith⟩ ⟨by linarith [hy.1], by linarith⟩ hxy
    linarith
  · rw [concat_apply_le f g hx1, concat_apply_gt f g hy1] at hxy
    exfalso
    exact Set.disjoint_left.mp hdisj
      ⟨2 * x - a, ⟨by linarith [hx.1], by linarith⟩, hxy⟩
      ⟨2 * y - b, ⟨by linarith, by linarith [hy.2]⟩, rfl⟩
  · rw [concat_apply_gt f g hx1, concat_apply_le f g hy1] at hxy
    exfalso
    exact Set.disjoint_left.mp hdisj
      ⟨2 * y - a, ⟨by linarith [hy.1], by linarith⟩, hxy.symm⟩
      ⟨2 * x - b, ⟨by linarith, by linarith [hx.2]⟩, rfl⟩
  · rw [concat_apply_gt f g hx1, concat_apply_gt f g hy1] at hxy
    have heq := hg.injOn ⟨by linarith, by linarith [hx.2]⟩ ⟨by linarith, by linarith [hy.2]⟩ hxy
    linarith

theorem IsArc.concat_circuit {f g : ℝ → Plane} {a b : ℝ} (hf : IsArc f a b) (hg : IsArc g a b)
    (hfg : f b = g a) (hgf : g b = f a)
    (hdisj : Disjoint (intervalImage f a b) (openImage g a b)) :
    IsCircuit (_root_.Papers.arxiv_2604_04296.concat f g a b) a b := by
  refine ⟨hf.lt, continuousOn_concat hf.continuousOn hg.continuousOn hfg,
    fun x hx y hy hne ↦ ?_⟩
  constructor
  · intro hxy
    wlog hlt : x < y generalizing x y
    · have hlt' : y < x := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      rw [pair_comm]
      exact this y hy x hx hne.symm hxy.symm hlt'
    rcases lt_trichotomy y ((a + b) / 2) with hy1 | rfl | hy1
    · have hx1 : x ≤ (a + b) / 2 := (hlt.trans hy1).le
      rw [concat_apply_le f g hx1, concat_apply_le f g hy1.le] at hxy
      have heq := hf.injOn ⟨by linarith [hx.1], by linarith⟩
        ⟨by linarith [hy.1], by linarith⟩ hxy
      linarith
    · have hx1 : x ≤ (a + b) / 2 := hlt.le
      rw [concat_apply_le f g hx1, concat_apply_le f g le_rfl] at hxy
      have heq := hf.injOn ⟨by linarith [hx.1], by linarith⟩ ⟨by linarith [hf.lt], by linarith⟩ hxy
      linarith
    · rcases le_or_gt x ((a + b) / 2) with hx1 | hx1
      · rw [concat_apply_le f g hx1, concat_apply_gt f g hy1] at hxy
        rcases eq_or_lt_of_le hy.2 with hyb | hyb'
        · have h2b : 2 * y - b = b := by rw [hyb]; ring
          rw [h2b, hgf] at hxy
          have heq := hf.injOn ⟨by linarith [hx.1], by linarith⟩ (left_mem_Icc.mpr hf.lt.le) hxy
          have hxa : x = a := by linarith
          rw [hxa, hyb]
        · exfalso
          exact Set.disjoint_left.mp hdisj
            ⟨2 * x - a, ⟨by linarith [hx.1], by linarith⟩, hxy⟩
            ⟨2 * y - b, ⟨by linarith, by linarith⟩, rfl⟩
      · rw [concat_apply_gt f g hx1, concat_apply_gt f g hy1] at hxy
        have heq := hg.injOn ⟨by linarith, by linarith [hx.2]⟩
          ⟨by linarith, by linarith [hy.2]⟩ hxy
        linarith
  · intro hpair
    have hxa : a ∈ ({x, y} : Set ℝ) := by rw [hpair]; exact mem_insert a {b}
    have hyb : b ∈ ({x, y} : Set ℝ) := by rw [hpair]; exact mem_insert_of_mem a rfl
    simp only [mem_insert_iff, mem_singleton_iff] at hxa hyb
    rcases hxa with hxa | hxa <;> rcases hyb with hyb | hyb
    · exact absurd (hxa.trans hyb.symm) hf.lt.ne
    · rw [← hxa, ← hyb, concat_left f g hf.lt.le, concat_right f g hf.lt, hgf]
    · rw [← hxa, ← hyb, concat_right f g hf.lt, concat_left f g hf.lt.le, hgf]
    · exact absurd (hxa.trans hyb.symm) hf.lt.ne

/-- Reverse parametrization $x \mapsto f(a + b - x)$ of a curve on $[a, b]$. -/
def reverseCurve {X : Type*} (f : ℝ → X) (a b : ℝ) (x : ℝ) : X :=
  f (a + b - x)

@[simp]
theorem reverseCurve_apply {X : Type*} (f : ℝ → X) (a b x : ℝ) :
    reverseCurve f a b x = f (a + b - x) := rfl

theorem reverseCurve_left {X : Type*} (f : ℝ → X) (a b : ℝ) :
    reverseCurve f a b a = f b := by
  simp [reverseCurve]

theorem reverseCurve_right {X : Type*} (f : ℝ → X) (a b : ℝ) :
    reverseCurve f a b b = f a := by
  simp [reverseCurve]

@[simp]
theorem reverseCurve_reverseCurve {X : Type*} (f : ℝ → X) (a b : ℝ) :
    reverseCurve (reverseCurve f a b) a b = f := by
  ext x
  simp [reverseCurve]

theorem intervalImage_reverseCurve {X : Type*} (f : ℝ → X) (a b : ℝ) :
    intervalImage (reverseCurve f a b) a b = intervalImage f a b := by
  ext y
  simp only [mem_intervalImage_iff, reverseCurve_apply]
  constructor
  · rintro ⟨x, ⟨hax, hxb⟩, rfl⟩
    exact ⟨a + b - x, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨t, ⟨hat, htb⟩, rfl⟩
    exact ⟨a + b - t, ⟨by linarith, by linarith⟩, by ring_nf⟩

theorem openImage_reverseCurve {X : Type*} (f : ℝ → X) (a b : ℝ) :
    openImage (reverseCurve f a b) a b = openImage f a b := by
  ext y
  simp only [mem_openImage_iff, reverseCurve_apply]
  constructor
  · rintro ⟨x, ⟨hax, hxb⟩, rfl⟩
    exact ⟨a + b - x, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨t, ⟨hat, htb⟩, rfl⟩
    exact ⟨a + b - t, ⟨by linarith, by linarith⟩, by ring_nf⟩

theorem continuousOn_reverseCurve {X : Type*} [TopologicalSpace X] {f : ℝ → X} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (reverseCurve f a b) (Icc a b) :=
  hf.comp (Continuous.continuousOn (by fun_prop)) fun _ ⟨hax, hxb⟩ ↦
    ⟨by linarith, by linarith⟩

theorem IsArc.reverseCurve {f : ℝ → Plane} {a b : ℝ} (hf : IsArc f a b) :
    IsArc (reverseCurve f a b) a b := by
  refine ⟨hf.lt, continuousOn_reverseCurve hf.continuousOn, fun x ⟨hax, hxb⟩ y ⟨hay, hyb⟩ hxy ↦ ?_⟩
  have heq := hf.injOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hxy
  linarith

theorem IsCircuit.reverseCurve {f : ℝ → Plane} {a b : ℝ} (hf : IsCircuit f a b) :
    IsCircuit (reverseCurve f a b) a b := by
  refine ⟨hf.lt, continuousOn_reverseCurve hf.continuousOn,
    fun x ⟨hax, hxb⟩ y ⟨hay, hyb⟩ hne ↦ ?_⟩
  have hne' : a + b - x ≠ a + b - y := fun h ↦ hne (by linarith)
  rw [reverseCurve_apply, reverseCurve_apply,
    hf.2.2 (a + b - x) ⟨by linarith, by linarith⟩ (a + b - y) ⟨by linarith, by linarith⟩ hne']
  have h1 : ({a + b - x, a + b - y} : Set ℝ) = (fun z ↦ a + b - z) '' {x, y} := by simp
  have h2 : ({a, b} : Set ℝ) = (fun z ↦ a + b - z) '' {a, b} := by
    ext z
    simp only [mem_insert_iff, mem_singleton_iff, mem_image]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨b, Or.inr rfl, by ring⟩
      · exact ⟨a, Or.inl rfl, by ring⟩
    · rintro ⟨w, rfl | rfl, rfl⟩
      · exact Or.inr (by ring)
      · exact Or.inl (by ring)
  have hinj : Function.Injective (fun z : ℝ ↦ a + b - z) := fun z₁ z₂ hz ↦ by linarith
  conv_lhs => rw [h1, h2]
  exact Set.image_eq_image hinj

theorem IsPLMap.reverseCurve {f : ℝ → Plane} {a b : ℝ} (hf : IsPLMap f a b) :
    IsPLMap (reverseCurve f a b) a b := by
  obtain ⟨hab, k, p, hp, hseg⟩ := hf
  let q : Fin (k + 2) → ℝ := fun j ↦ a + b - p ⟨k + 1 - j, by omega⟩
  have hq : Order.IsStrictIntervalSubdivision q a b := by
    rw [Order.isStrictIntervalSubdivision_iff]
    refine ⟨fun i j hij ↦ ?_, ?_, ?_⟩
    · have hij' : (⟨k + 1 - j, by omega⟩ : Fin (k + 2)) < ⟨k + 1 - i, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      dsimp [q]
      linarith [hp.strictMono hij']
    · have hlast : (⟨k + 1 - (0 : Fin (k + 2)), by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := by
        ext; simp
      simp only [q, hlast, hp.isIntervalSubdivision.apply_last]
      ring
    · simp [q, hp.isIntervalSubdivision.apply_zero]
  refine ⟨hab, k, q, hq, fun i ↦ ?_⟩
  let i' : Fin (k + 1) := ⟨k - i, by omega⟩
  obtain ⟨u, v, hv, hft⟩ := hseg i'
  refine ⟨u + (a + b) • v, -v, neg_ne_zero.mpr hv, fun t ht ↦ ?_⟩
  have hq_cs : q i.castSucc = a + b - p i'.succ := by
    simp only [q, Fin.val_castSucc]
    have hidx : (⟨k + 1 - (i : ℕ), by omega⟩ : Fin (k + 2)) = i'.succ := by
      ext; simp [i']; omega
    rw [hidx]
  have hq_sc : q i.succ = a + b - p i'.castSucc := by
    simp only [q, Fin.val_succ]
    have hidx : (⟨k + 1 - ((i : ℕ) + 1), by omega⟩ : Fin (k + 2)) = i'.castSucc := by
      ext; simp [i']
    rw [hidx]
  have ht' : a + b - t ∈ Icc (p i'.castSucc) (p i'.succ) :=
    ⟨by linarith [ht.2, hq_sc], by linarith [ht.1, hq_cs]⟩
  rw [reverseCurve_apply, hft _ ht']
  change u + (a + b - t) • v = (u + (a + b) • v) + t • (-v)
  module

/-! ### Non-Vacuity Witnesses -/

private lemma strictSubdiv_zero_one : Order.IsStrictIntervalSubdivision ![0, 1] (0 : ℝ) 1 := by
  rw [Order.isStrictIntervalSubdivision_iff]
  refine ⟨fun i j hij ↦ ?_, rfl, rfl⟩
  fin_cases i <;> fin_cases j <;> simp_all

private lemma continuous_planePt_comp {fx fy : ℝ → ℝ} (hx : Continuous fx) (hy : Continuous fy) :
    Continuous (fun t : ℝ ↦ planePt (fx t) (fy t)) := by
  have h : (fun t : ℝ ↦ planePt (fx t) (fy t)) =
      fun t : ℝ ↦ fx t • planePt 1 0 + fy t • planePt 0 1 := by
    funext t
    exact planePt_eq_smul (fx t) (fy t)
  rw [h]
  fun_prop

/-- Standard horizontal unit segment $t \mapsto (t, 0)$ on $[0, 1]$, a non-degenerate PL arc. -/
def unitSegArc (t : ℝ) : Plane := planePt t 0

theorem isPLArc_unitSegArc : IsPLArc unitSegArc 0 1 := by
  refine ⟨⟨zero_lt_one, 0, ![0, 1], strictSubdiv_zero_one, fun i ↦ ?_⟩,
    ⟨zero_lt_one, Continuous.continuousOn (continuous_planePt_comp continuous_id continuous_const),
      fun x _ y _ hxy ↦ ?_⟩⟩
  · fin_cases i
    refine ⟨0, planePt 1 0, fun h ↦ one_ne_zero (congrArg coordX h), fun t _ ↦ ?_⟩
    apply plane_ext <;> simp [unitSegArc]
  · simpa [unitSegArc] using congrArg coordX hxy

/-- Standard unit square circuit on $[0, 1]$ traversing $(0,0) \to (1,0) \to (1,1) \to (0,1) \to
(0,0)$, witnessing non-vacuity of `IsPLCircuit`. -/
noncomputable def unitSquareCircuit : ℝ → Plane :=
  concat
    (concat (fun t ↦ planePt t 0) (fun t ↦ planePt 1 t) 0 1)
    (concat (fun t ↦ planePt (1 - t) 1) (fun t ↦ planePt 0 (1 - t)) 0 1)
    0 1

theorem isPLCircuit_unitSquareCircuit : IsPLCircuit unitSquareCircuit 0 1 := by
  have h1 : IsPLArc (fun t ↦ planePt t 0) 0 1 := isPLArc_unitSegArc
  have h2 : IsPLArc (fun t ↦ planePt 1 t) 0 1 := by
    refine ⟨⟨zero_lt_one, 0, ![0, 1], strictSubdiv_zero_one, fun i ↦ ?_⟩,
      ⟨zero_lt_one,
        Continuous.continuousOn (continuous_planePt_comp continuous_const continuous_id),
        fun x _ y _ hxy ↦ by simpa using congrArg coordY hxy⟩⟩
    · fin_cases i
      refine ⟨planePt 1 0, planePt 0 1, fun h ↦ one_ne_zero (congrArg coordY h), fun t _ ↦ ?_⟩
      apply plane_ext <;> simp
  have h3 : IsPLArc (fun t ↦ planePt (1 - t) 1) 0 1 := by
    refine ⟨⟨zero_lt_one, 0, ![0, 1], strictSubdiv_zero_one, fun i ↦ ?_⟩,
      ⟨zero_lt_one, Continuous.continuousOn
        (continuous_planePt_comp (continuous_const.sub continuous_id) continuous_const),
        fun x _ y _ hxy ↦ by
          have := congrArg coordX hxy; simp at this; linarith⟩⟩
    · fin_cases i
      refine ⟨planePt 1 1, planePt (-1) 0, fun h ↦ by
        have := congrArg coordX h; simp at this, fun t _ ↦ ?_⟩
      apply plane_ext <;>
        simp only [coordX_planePt, coordY_planePt, coordX_add, coordY_add,
          coordX_smul, coordY_smul] <;>
        ring
  have h4 : IsPLArc (fun t ↦ planePt 0 (1 - t)) 0 1 := by
    refine ⟨⟨zero_lt_one, 0, ![0, 1], strictSubdiv_zero_one, fun i ↦ ?_⟩,
      ⟨zero_lt_one, Continuous.continuousOn
        (continuous_planePt_comp continuous_const (continuous_const.sub continuous_id)),
        fun x _ y _ hxy ↦ by
          have := congrArg coordY hxy; simp at this; linarith⟩⟩
    · fin_cases i
      refine ⟨planePt 0 1, planePt 0 (-1), fun h ↦ by
        have := congrArg coordY h; simp at this, fun t _ ↦ ?_⟩
      apply plane_ext <;>
        simp only [coordX_planePt, coordY_planePt, coordX_add, coordY_add,
          coordX_smul, coordY_smul] <;>
        ring
  have hp10 : planePt (1 : ℝ) 0 = planePt 1 0 := rfl
  have h12_arc : IsArc (concat (fun t ↦ planePt t 0) (fun t ↦ planePt 1 t) 0 1) 0 1 := by
    refine h1.2.concat h2.2 hp10 ?_
    rw [disjoint_left]
    rintro p ⟨t, _, rfl⟩ ⟨s, hs, hEq⟩
    have hx : t = 1 := by simpa using (congrArg coordX hEq).symm
    have hy : (0 : ℝ) = s := by simpa using (congrArg coordY hEq).symm
    linarith [hs.1]
  have h34_arc :
      IsArc (concat (fun t ↦ planePt (1 - t) 1) (fun t ↦ planePt 0 (1 - t)) 0 1) 0 1 := by
    refine h3.2.concat h4.2 (by apply plane_ext <;> simp) ?_
    rw [disjoint_left]
    rintro p ⟨t, _, rfl⟩ ⟨s, hs, hEq⟩
    have hx : 1 - t = 0 := by simpa using (congrArg coordX hEq).symm
    have hy : (1 : ℝ) = 1 - s := by simpa using (congrArg coordY hEq).symm
    linarith [hs.1]
  refine ⟨(h1.1.concat h2.1 hp10).concat
    (h3.1.concat h4.1 (by apply plane_ext <;> simp))
    (by apply plane_ext <;> simp), ?_⟩
  refine h12_arc.concat_circuit h34_arc (by apply plane_ext <;> simp)
    (by apply plane_ext <;> simp) ?_
  rw [intervalImage_concat _ _ zero_lt_one hp10,
    openImage_concat _ _ zero_lt_one, disjoint_left]
  rintro p (⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩) ((⟨u, hu, hEq⟩ | hEq) | ⟨v, hv, hEq⟩)
  · have := congrArg coordY hEq; simp at this
  · have := congrArg coordY hEq; simp at this
  · have hy := congrArg coordY hEq
    simp at hy
    linarith [hv.2]
  · have hx := congrArg coordX hEq
    simp at hx
    linarith [hu.1]
  · have := congrArg coordX hEq; simp at this
  · have := congrArg coordX hEq; simp at this

end Papers.arxiv_2604_04296
