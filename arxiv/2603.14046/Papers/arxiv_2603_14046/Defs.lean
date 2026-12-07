module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind Menon, Rakshak Adhikari, "Further
   Results on Null and Force-free Electromagnetic Fields", arXiv:2603.14046 (v1),
   https://arxiv.org/abs/2603.14046. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.CoordSpacetime
public import PaperLib.Geometry.Lorentzian.ExteriorMaxwell
public import PaperLib.Geometry.Lorentzian.NullFlowbox
public import TauCeti.Geometry.Manifold.TwoForm.Kernel

import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Null Foliations, Equipartition, and Newman--Penrose Dictionary (Section 2 & Appendix 5.3)

This module formalizes, under standard Lean axioms, the foundational geometric and
electrodynamic definitions and structural equivalences from Section 2 (`Previous Results`) and
Appendix 5.3 (`Equipartition and Uniform Equipartition in the Newman-Penrose Dictionary`) of
Govind Menon and Rakshak Adhikari, *Further Results on Null and Force-free Electromagnetic Fields*,
`arXiv:2603.14046v1`:

* Maxwell's equations $dF = 0$, $\star d \star F = j$, force-free null solutions, the pointwise
  kernel $\ker F_x$, Cartan involutivity $[U, V] \in \ker F$, and the smooth rank-2 characteristic
  field-sheet foliation $\mathcal{F}$ of a nonvanishing closed 2-form of constant kernel rank 2
  (`SatisfiesMaxwellEquations`, `IsNullForceFreeSolution`, `fieldKernelSubmodule`,
  `mlieBracket_mem_fieldKernel_of_isClosed`, `fieldSheetFoliation`).
* Definition 1 (`IsNullFoliation`): smooth rank-2 null foliations $\mathcal{F}_{2,N}$ spanned by a
  null geodesic vector field $l$ and an orthogonal unit spacelike vector field $s$.
* Eq. (3) and Definition 2 (`IsFoliationAdaptedFrame`, `foliationOfAdaptedFrame`,
  `isNullFoliation_foliationOfAdaptedFrame`, `isFoliationAdaptedFrame_restrict`): null
  foliation-adapted frames $(s, l, \alpha, n)$ and their induced smooth rank-2 null foliations.
* Eq. (4) and Definition 3 (`nullMeanCurvature`, `AdmitsEquipartition`,
  `admitsEquipartition_iff_nullMeanCurvature_eq`): null mean curvature
  $\theta = \frac{1}{2}\bigl(g(\nabla_s l, s) + g(\nabla_\alpha l, \alpha)\bigr)$ and
  equipartition $\theta = g(\nabla_s l, s) \iff g(\nabla_s l, s) = g(\nabla_\alpha l, \alpha)$.
* Definition 4 (`IsNullFieldSheetFoliation`): null field sheet foliations admitting equipartition
  of null mean curvature.
* Definition 5 (`AdmitsUniformEquipartition`, `admitsUniformEquipartition_iff_isShearFree`,
  `admitsUniformEquipartition_of_same_null`): uniform equipartition
  $g(\nabla_s l, \alpha) + g(\nabla_\alpha l, s) = 0$, its equivalence with vanishing Sachs shear,
  and screen-independence across null tetrads sharing $l$.
* Appendix 5.3 (`npRho_re_eq_neg_nullMeanCurvature`, `npSigma_re_eq_zero_iff_equipartition`,
  `npSigma_im_eq_zero_iff_cross_eq_zero`, `npSigma_eq_zero_iff_uniformEquipartition`):
  Newman--Penrose spin-coefficient dictionary relating $\mathrm{Re}\,\rho$, $\mathrm{Re}\,\sigma$,
  and $\mathrm{Im}\,\sigma$ to $\theta$, equipartition, and uniform equipartition.

## Source correspondence

* `Arxiv_macro.tex`: Section 2 (lines 127--298) and Appendix 5.3
  (lines 839--864).
-/

public section

open Bundle Filter Lorentzian Module Set TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2603_14046

scoped instance instIsManifoldInftyAddOne
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IsManifold I ((∞ : ℕ∞ω) + 1) M :=
  IsManifold.of_le (m := (∞ : ℕ∞ω) + 1) (n := (∞ : ℕ∞ω)) (by simp)

/-! ### 1. Maxwell's Equations, Null Force-Free Solutions, and Field-Sheet Foliations -/

section MaxwellAndFieldSheets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Maxwell's equations $dF = 0$ and $\star d \star F = j$ for a smooth electromagnetic 2-form $F$
and current density 1-form $j$ on an oriented four-dimensional spacetime $(M, g, o)$. -/
def SatisfiesMaxwellEquations (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    (F : SmoothForm I M ℝ 2) (j : SmoothForm I M ℝ 1) : Prop :=
  F.IsClosed ∧ emCurrentForm g o h4 F = j

@[grind =]
theorem satisfiesMaxwellEquations_iff (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4) (F : SmoothForm I M ℝ 2) (j : SmoothForm I M ℝ 1) :
    SatisfiesMaxwellEquations g o h4 F j ↔ F.IsClosed ∧ emCurrentForm g o h4 F = j := by
  rfl

/-- A nowhere-vanishing smooth null force-free electromagnetic solution $F$ on $(M, g, o)$:
$F$ is closed ($dF = 0$), everywhere algebraically null ($F^2 = 0$ and $F \wedge F = 0$),
everywhere force-free ($F(j^\sharp, \cdot) = 0$), and has constant two-dimensional kernel
$\dim_{\mathbb{R}} \ker F_x = 2$ at every point $x \in M$. -/
def IsNullForceFreeSolution (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    (F : SmoothForm I M ℝ 2) : Prop :=
  F.IsClosed ∧ (∀ x, IsNullEMFieldAt g F x) ∧ IsForceFreeEMField g o h4 F ∧
    (∀ x, Module.finrank ℝ (LinearMap.ker (F.bilinFormAt x)) = 2)

@[grind =]
theorem isNullForceFreeSolution_iff (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4) (F : SmoothForm I M ℝ 2) :
    IsNullForceFreeSolution g o h4 F ↔
      F.IsClosed ∧ (∀ x, IsNullEMFieldAt g F x) ∧ IsForceFreeEMField g o h4 F ∧
        (∀ x, Module.finrank ℝ (LinearMap.ker (F.bilinFormAt x)) = 2) := by
  rfl

omit [FiniteDimensional ℝ E] g in
/-- Pointwise kernel subspace $\ker F_x = \{v \in T_x M \mid i_v F_x = 0\}$ of a smooth 2-form
$F$ at $x \in M$. -/
def fieldKernelSubmodule (F : SmoothForm I M ℝ 2) (x : M) : Submodule ℝ (TangentSpace I x) :=
  LinearMap.ker (F.bilinFormAt x)

omit [FiniteDimensional ℝ E] g in
theorem fieldKernelSubmodule_def (F : SmoothForm I M ℝ 2) (x : M) :
    fieldKernelSubmodule F x = LinearMap.ker (F.bilinFormAt x) := by
  rfl

omit [FiniteDimensional ℝ E] g in
@[simp, grind =]
theorem mem_fieldKernelSubmodule_iff (F : SmoothForm I M ℝ 2) (x : M)
    (v : TangentSpace I x) :
    v ∈ fieldKernelSubmodule F x ↔ ∀ w : TangentSpace I x, F.1 x ![v, w] = 0 := by
  rw [fieldKernelSubmodule, LinearMap.mem_ker, LinearMap.ext_iff]
  refine forall_congr' fun w ↦ ?_
  rw [LinearMap.zero_apply, SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply]

omit [FiniteDimensional ℝ E] g in
/-- Cartan involutivity of $\ker F$: if $F$ is closed ($dF = 0$) and $U, V$ are smooth tangent
vector fields taking values in $\ker F$, then $[U, V]$ takes values in $\ker F$. -/
theorem mlieBracket_mem_fieldKernel_of_isClosed (F : SmoothForm I M ℝ 2) (hcl : F.IsClosed)
    (U V : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯)
    (hU : ∀ x, U x ∈ fieldKernelSubmodule F x)
    (hV : ∀ x, V x ∈ fieldKernelSubmodule F x) (x : M) :
    mlieBracket I U V x ∈ fieldKernelSubmodule F x := by
  simp only [mem_fieldKernelSubmodule_iff] at hU hV ⊢
  exact mlieBracket_mem_ker_of_isClosed F hcl U V hU hV x

omit g in
/-- When $\dim_{\mathbb{R}} \ker F_x = 2$ everywhere on $M$, `fieldKernelSubmodule F` is a smooth
rank-2 distribution on $M$. -/
theorem isContMDiffDistribution_fieldKernelSubmodule (F : SmoothForm I M ℝ 2)
    (hrank : ∀ x, Module.finrank ℝ (fieldKernelSubmodule F x) = 2) :
    IsContMDiffDistribution I ∞ 2 (fieldKernelSubmodule F) :=
  F.isContMDiffDistribution_ker_bilinFormAt (n := ∞) hrank

omit [FiniteDimensional ℝ E] g in
/-- For any closed smooth 2-form $F$, `fieldKernelSubmodule F` is an involutive distribution. -/
theorem isInvolutiveDistribution_fieldKernelSubmodule (F : SmoothForm I M ℝ 2)
    (hcl : F.IsClosed) :
    IsInvolutiveDistribution I (fieldKernelSubmodule F) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  exact F.isInvolutiveDistribution_ker_bilinFormAt hcl

omit g in
/-- Smooth rank-2 characteristic field-sheet foliation $\mathcal{F}$ of $M$ generated by the kernel
distribution $\ker F$ of a closed 2-form $F$ of constant kernel dimension 2. -/
def fieldSheetFoliation (F : SmoothForm I M ℝ 2) (hcl : F.IsClosed)
    (hrank : ∀ x, Module.finrank ℝ (fieldKernelSubmodule F x) = 2) :
    TauCeti.Foliation I ∞ M 2 :=
  F.characteristicFoliation hcl
    (fun x ↦ by rw [← fieldKernelSubmodule_def]; exact hrank x)
    (by simp : (1 : ℕ∞ω) ≤ ∞)

omit g in
@[simp, grind =]
theorem fieldSheetFoliation_distribution (F : SmoothForm I M ℝ 2) (hcl : F.IsClosed)
    (hrank : ∀ x, Module.finrank ℝ (fieldKernelSubmodule F x) = 2) (x : M) :
    (fieldSheetFoliation F hcl hrank).distribution x = fieldKernelSubmodule F x := by
  rw [fieldSheetFoliation, SmoothForm.characteristicFoliation_distribution,
    fieldKernelSubmodule_def]

/-- Characteristic field-sheet foliation associated directly to any `IsNullForceFreeSolution`. -/
def fieldSheetFoliationOfSolution {o : Orientation I M (Fin 4)} {h4 : Module.finrank ℝ E = 4}
    {F : SmoothForm I M ℝ 2} (hsol : IsNullForceFreeSolution g o h4 F) :
    TauCeti.Foliation I ∞ M 2 :=
  fieldSheetFoliation F ((isNullForceFreeSolution_iff g o h4 F).mp hsol).1
    (fun x ↦ by
      rw [fieldKernelSubmodule_def]
      exact ((isNullForceFreeSolution_iff g o h4 F).mp hsol).2.2.2 x)

@[simp, grind =]
theorem fieldSheetFoliationOfSolution_distribution {o : Orientation I M (Fin 4)}
    {h4 : Module.finrank ℝ E = 4} {F : SmoothForm I M ℝ 2}
    (hsol : IsNullForceFreeSolution g o h4 F) (x : M) :
    (fieldSheetFoliationOfSolution g hsol).distribution x = fieldKernelSubmodule F x := by
  rw [fieldSheetFoliationOfSolution, fieldSheetFoliation_distribution]

end MaxwellAndFieldSheets

/-! ### 2. Null Foliations and Foliation-Adapted Null Frames -/

section NullFoliationsAndFrames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- A smooth rank-2 foliation $\mathcal{F}_{2,N}$ of $(M, g)$ is a null foliation if its tangent
distribution is spanned by an affinely parameterized null geodesic vector field $l$ and an
orthogonal unit spacelike vector field $s$. -/
def IsNullFoliation (ℱ : TauCeti.Foliation I ∞ M 2) : Prop :=
  ∃ l s : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯,
    IsNullGeodesicField g l ∧
      (∀ x, g x (s x) (s x) = 1 ∧ g x (s x) (l x) = 0) ∧
      (∀ x, ℱ.distribution x = Submodule.span ℝ {l x, s x})

@[simp, grind =]
theorem isNullFoliation_iff (ℱ : TauCeti.Foliation I ∞ M 2) :
    IsNullFoliation g ℱ ↔
      ∃ l s : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯,
        IsNullGeodesicField g l ∧
          (∀ x, g x (s x) (s x) = 1 ∧ g x (s x) (l x) = 0) ∧
          (∀ x, ℱ.distribution x = Submodule.span ℝ {l x, s x}) := by
  rfl

/-- A quadruple $(s, l, \alpha, n)$ of smooth tangent vector fields is a foliation-adapted frame
for a distribution $D$ on $(M, g)$ if $(s, l, \alpha, n)$ is a smooth null tetrad, $l$ is an
affinely parameterized null geodesic vector field, $D_x = \mathrm{span}_{\mathbb{R}}\{l_x, s_x\}$
everywhere, and $D$ is involutive. -/
def IsFoliationAdaptedFrame (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) : Prop :=
  IsNullTetrad g s l α n ∧ IsNullGeodesicField g l ∧
    (∀ x : M, D x = Submodule.span ℝ {l x, s x}) ∧ IsInvolutiveDistribution I D

@[grind =]
theorem isFoliationAdaptedFrame_iff (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) :
    IsFoliationAdaptedFrame g D s l α n ↔
      IsNullTetrad g s l α n ∧ IsNullGeodesicField g l ∧
        (∀ x : M, D x = Submodule.span ℝ {l x, s x}) ∧ IsInvolutiveDistribution I D := by
  rfl

/-- Frame criterion for involutivity of $D = \mathrm{span}_{\mathbb{R}}\{l, s\}$ in a smooth null
tetrad $(s, l, \alpha, n)$: $D$ is involutive if and only if $[l, s]_x \in D_x$ for all $x \in M$.
-/
theorem isInvolutiveDistribution_of_isNullTetrad_iff
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n)
    (hD : ∀ x : M, D x = Submodule.span ℝ {l x, s x}) :
    IsInvolutiveDistribution I D ↔ ∀ x : M, mlieBracket I l s x ∈ D x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have htet' := (isNullTetrad_iff g s l α n).mp htet
  constructor
  · intro hinv x
    exact hinv.mlieBracket_mem isOpen_univ
      (l.contMDiff.mdifferentiable (by simp)).mdifferentiableOn
      (s.contMDiff.mdifferentiable (by simp)).mdifferentiableOn
      (fun y _ ↦ by rw [hD y]; exact Submodule.subset_span (Set.mem_insert (l y) {s y}))
      (fun y _ ↦ by
        rw [hD y]
        exact Submodule.subset_span (Set.mem_insert_of_mem (l y) (Set.mem_singleton (s y))))
      (mem_univ x)
  · intro hbr
    rw [isInvolutiveDistribution_iff]
    intro U hU V W hV hW hVD hWD x hx
    let X : Fin 2 → Π y : M, TangentSpace I y := ![l, s]
    have hXd : ∀ i ∈ (Finset.univ : Finset (Fin 2)), MDiffAt (T% (X i)) x := fun i _ ↦ by
      fin_cases i
      · exact (l.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
      · exact (s.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    have hXD : ∀ i ∈ (Finset.univ : Finset (Fin 2)), X i x ∈ D x := fun i _ ↦ by
      rw [hD x]
      fin_cases i
      · exact Submodule.subset_span (Set.mem_insert (l x) {s x})
      · exact Submodule.subset_span (Set.mem_insert_of_mem (l x) (Set.mem_singleton (s x)))
    have hXX : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ j ∈ (Finset.univ : Finset (Fin 2)),
        mlieBracket I (X i) (X j) x ∈ D x := fun i _ j _ ↦ by
      fin_cases i <;> fin_cases j
      · rw [mlieBracket_self]; exact (D x).zero_mem
      · exact hbr x
      · change mlieBracket I s l x ∈ D x
        have hsl_neg : mlieBracket I s l x = -mlieBracket I l s x := by
          rw [← leviCivita_torsionFree g s l x, ← leviCivita_torsionFree g l s x, neg_sub]
        rw [hsl_neg]
        exact (D x).neg_mem (hbr x)
      · rw [mlieBracket_self]; exact (D x).zero_mem
    have extract : ∀ ⦃Z : Π y : M, TangentSpace I y⦄,
        MDiff[U] (T% Z) → (∀ y ∈ U, Z y ∈ D y) →
        ∃ c : Fin 2 → M → ℝ, (∀ i ∈ (Finset.univ : Finset (Fin 2)), MDiffAt (c i) x) ∧
          Z =ᶠ[𝓝 x] ∑ i : Fin 2, c i • X i := by
      intro Z hZ hZD
      have hZx : MDiffAt (T% Z) x := hZ.mdifferentiableAt (hU.mem_nhds hx)
      have hnx : MDiffAt (T% (fun y ↦ n y)) x :=
        (n.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
      have hsx : MDiffAt (T% (fun y ↦ s y)) x :=
        (s.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
      refine ⟨![fun y ↦ -g y (n y) (Z y), fun y ↦ g y (s y) (Z y)], fun i _ ↦ ?_, ?_⟩
      · fin_cases i
        · exact (g.mdifferentiableAt_apply hnx hZx).neg
        · exact g.mdifferentiableAt_apply hsx hZx
      · filter_upwards [hU.mem_nhds hx] with y hy
        have hZy : Z y ∈ Submodule.span ℝ {l y, s y} := by rw [← hD y]; exact hZD y hy
        obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hZy
        obtain ⟨hss, _, hnl, _, _, hsl, _, hsn, _, _⟩ := htet' y
        have hns : g y (n y) (s y) = 0 := (g.apply_comm y (n y) (s y)).trans hsn
        have hc0 : -g y (n y) (Z y) = a := by
          rw [← hab]
          simp only [map_add, map_smul, smul_eq_mul,
            hnl, hns, mul_neg, mul_one, mul_zero, add_zero, neg_neg]
        have hc1 : g y (s y) (Z y) = b := by
          rw [← hab]
          simp only [map_add, map_smul, smul_eq_mul,
            hsl, hss, mul_zero, mul_one, zero_add]
        have hsum := congr_fun (Fin.sum_univ_two fun i ↦
          ![fun z ↦ -g z (n z) (Z z), fun z ↦ g z (s z) (Z z)] i • X i) y
        exact hab.symm.trans (by rw [← hc0, ← hc1]; exact hsum.symm)
    obtain ⟨c, hc, hVc⟩ := extract hV hVD
    obtain ⟨d, hd, hWd⟩ := extract hW hWD
    rw [hVc.mlieBracket_vectorField_eq hWd]
    exact TauCeti.mlieBracket_sum_smul_mem hXd hXD hXX hc hd

/-- For any foliation-adapted frame $(s, l, \alpha, n)$ of $D$, the Lie bracket $[l, s]$ lies
pointwise in $\mathrm{span}_{\mathbb{R}}\{l, s\}$. -/
theorem mlieBracket_l_s_mem_of_isFoliationAdaptedFrame
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (hframe : IsFoliationAdaptedFrame g D s l α n) (x : M) :
    mlieBracket I l s x ∈ Submodule.span ℝ {l x, s x} := by
  obtain ⟨htet, _, hD, hinv⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  rw [← hD x]
  exact (isInvolutiveDistribution_of_isNullTetrad_iff g htet hD).mp hinv x

/-- Any foliation-adapted frame $(s, l, \alpha, n)$ for $D$ exhibits $D$ as a smooth ($C^\infty$)
rank-2 distribution on $M$. -/
theorem isContMDiffDistribution_of_isFoliationAdaptedFrame
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (hframe : IsFoliationAdaptedFrame g D s l α n) :
    IsContMDiffDistribution I ∞ 2 D := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨htet, _, hD, _⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  rw [isContMDiffDistribution_iff]
  intro x₀
  refine ⟨univ, isOpen_univ, mem_univ x₀, ![l, s], ⟨?_, ?_, ?_⟩⟩
  · intro i
    fin_cases i
    · exact l.contMDiff.contMDiffOn
    · exact s.contMDiff.contMDiffOn
  · intro x _
    convert linearIndependent_l_s_of_isNullTetrad g htet x using 1
    ext i; fin_cases i <;> rfl
  · intro x _
    rw [hD x]
    congr 1
    ext v
    simp [Fin.exists_fin_two, eq_comm]

/-- Smooth rank-2 foliation `TauCeti.Foliation I ∞ M 2` induced by a foliation-adapted frame
$(s, l, \alpha, n)$ for $D$. -/
def foliationOfAdaptedFrame
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (hframe : IsFoliationAdaptedFrame g D s l α n) :
    TauCeti.Foliation I ∞ M 2 where
  one_le := by simp
  distribution := D
  isContMDiffDistribution := isContMDiffDistribution_of_isFoliationAdaptedFrame g hframe
  isInvolutiveDistribution := ((isFoliationAdaptedFrame_iff g D s l α n).mp hframe).2.2.2

@[simp, grind =]
theorem foliationOfAdaptedFrame_distribution
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (hframe : IsFoliationAdaptedFrame g D s l α n) (x : M) :
    (foliationOfAdaptedFrame g hframe).distribution x = D x := by
  rfl

/-- The smooth rank-2 foliation induced by any foliation-adapted frame is a null foliation. -/
theorem isNullFoliation_foliationOfAdaptedFrame
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (hframe : IsFoliationAdaptedFrame g D s l α n) :
    IsNullFoliation g (foliationOfAdaptedFrame g hframe) := by
  obtain ⟨htet, hgeod, hD, _⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  have htet' := (isNullTetrad_iff g s l α n).mp htet
  exact ⟨l, s, hgeod, fun x ↦ ⟨(htet' x).1, (htet' x).2.2.2.2.2.1⟩, hD⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] g in
/-- Restriction of a tangent distribution $D$ on $M$ to an open submanifold $U \subseteq M$ via
`tangentSpaceOpenEquiv`. -/
def restrictDistribution (U : Opens M) (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (x : U) : Submodule ℝ (TangentSpace I x) :=
  (D x.1).comap (tangentSpaceOpenEquiv (I := I) x).toLinearMap

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] g in
@[simp, grind =]
theorem mem_restrictDistribution_iff (U : Opens M)
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) (x : U) (v : TangentSpace I x) :
    v ∈ restrictDistribution U D x ↔ tangentSpaceOpenEquiv (I := I) x v ∈ D x.1 := by
  rfl

omit [FiniteDimensional ℝ E] g in
theorem restrictDistribution_eq_span_of_eq_span (U : Opens M)
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {l s : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (hD : ∀ x : M, D x = Submodule.span ℝ {l x, s x}) (x : U) :
    restrictDistribution U D x =
      Submodule.span ℝ {restrictSection U l x, restrictSection U s x} := by
  ext v
  rw [mem_restrictDistribution_iff, hD x.1, Submodule.mem_span_pair, Submodule.mem_span_pair]
  constructor <;> rintro ⟨a, b, hab⟩
  · refine ⟨a, b, (tangentSpaceOpenEquiv (I := I) x).injective ?_⟩
    rw [map_add, map_smul, map_smul, tangentSpaceOpenEquiv_restrictSection,
      tangentSpaceOpenEquiv_restrictSection, hab]
  · refine ⟨a, b, ?_⟩
    rw [← hab, map_add, map_smul, map_smul, tangentSpaceOpenEquiv_restrictSection,
      tangentSpaceOpenEquiv_restrictSection]

/-- Restricting a foliation-adapted frame $(s, l, \alpha, n)$ for $D$ to an open subset
$U \subseteq M$ yields a foliation-adapted frame on $(U, g|_U)$ for `restrictDistribution U D`. -/
theorem isFoliationAdaptedFrame_restrict (U : Opens M)
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (hframe : IsFoliationAdaptedFrame g D s l α n) :
    IsFoliationAdaptedFrame (g.restrictOpenTangentSpace U) (restrictDistribution U D)
      (restrictSection U s) (restrictSection U l)
      (restrictSection U α) (restrictSection U n) := by
  have hbr := mlieBracket_l_s_mem_of_isFoliationAdaptedFrame g hframe
  obtain ⟨htet, hgeod, hD, _⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  have htetU := isNullTetrad_restrict g U htet
  have hDU : ∀ x : U, restrictDistribution U D x =
      Submodule.span ℝ {restrictSection U l x, restrictSection U s x} :=
    restrictDistribution_eq_span_of_eq_span U hD
  refine (isFoliationAdaptedFrame_iff _ _ _ _ _ _).mpr
    ⟨htetU, isNullGeodesicField_restrict g U hgeod, hDU, ?_⟩
  rw [isInvolutiveDistribution_of_isNullTetrad_iff (g.restrictOpenTangentSpace U) htetU hDU]
  intro x
  rw [mem_restrictDistribution_iff, mlieBracket_restrictSection U l s x, hD x.1]
  exact hbr x.1

/-- Restricting a foliation-adapted frame $(s, l, \alpha, n)$ to an open subset $U \subseteq M$
yields a foliation-adapted frame for $x \mapsto \mathrm{span}_{\mathbb{R}}\{l|_U(x), s|_U(x)\}$. -/
theorem isFoliationAdaptedFrame_restrict_span (U : Opens M)
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (hframe : IsFoliationAdaptedFrame g D s l α n) :
    IsFoliationAdaptedFrame (g.restrictOpenTangentSpace U)
      (fun x : U ↦ Submodule.span ℝ {restrictSection U l x, restrictSection U s x})
      (restrictSection U s) (restrictSection U l)
      (restrictSection U α) (restrictSection U n) := by
  have hrestr := isFoliationAdaptedFrame_restrict g U hframe
  have hEq : restrictDistribution U D =
      fun x : U ↦ Submodule.span ℝ {restrictSection U l x, restrictSection U s x} :=
    funext (restrictDistribution_eq_span_of_eq_span U
      ((isFoliationAdaptedFrame_iff g D s l α n).mp hframe).2.2.1)
  rwa [← hEq]

end NullFoliationsAndFrames

/-! ### 3. Null Mean Curvature, Equipartition, and Uniform Equipartition -/

section Equipartition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Null mean curvature (null expansion scalar)
$\theta(x) = \frac{1}{2}\bigl(g_x(\nabla_s l, s) + g_x(\nabla_\alpha l, \alpha)\bigr)$ of a null
congruence $l$ with transverse spacelike frame $(s, \alpha)$. -/
def nullMeanCurvature (l s α : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) (x : M) : ℝ :=
  Lorentzian.nullExpansionScalar g l s α x

theorem nullMeanCurvature_def (l s α : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) :
    nullMeanCurvature g l s α = Lorentzian.nullExpansionScalar g l s α := by
  rfl

@[simp, grind =]
theorem nullMeanCurvature_apply (l s α : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) (x : M) :
    nullMeanCurvature g l s α x = Lorentzian.nullExpansionScalar g l s α x := by
  rfl

theorem nullMeanCurvature_eq_half_sum (l s α : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯)
    (x : M) :
    nullMeanCurvature g l s α x =
      (1 / 2 : ℝ) *
        (g x (g.leviCivitaConnection l x (s x)) (s x) +
          g x (g.leviCivitaConnection l x (α x)) (α x)) := by
  rw [nullMeanCurvature_apply, nullExpansionScalar_apply]

/-- Equipartition of null mean curvature:
$g_x(\nabla_s l, s) = g_x(\nabla_\alpha l, \alpha)$ at every point $x \in M$. -/
def AdmitsEquipartition (l s α : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) : Prop :=
  ∀ x : M,
    g x (g.leviCivitaConnection l x (s x)) (s x) =
      g x (g.leviCivitaConnection l x (α x)) (α x)

@[simp, grind =]
theorem admitsEquipartition_iff (l s α : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) :
    AdmitsEquipartition g l s α ↔
      ∀ x : M,
        g x (g.leviCivitaConnection l x (s x)) (s x) =
          g x (g.leviCivitaConnection l x (α x)) (α x) := by
  rfl

/-- Equivalence between $\theta = g(\nabla_s l, s)$ and equipartition
$g(\nabla_s l, s) = g(\nabla_\alpha l, \alpha)$. -/
theorem admitsEquipartition_iff_nullMeanCurvature_eq
    (l s α : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) :
    (∀ x : M, nullMeanCurvature g l s α x = g x (g.leviCivitaConnection l x (s x)) (s x)) ↔
      AdmitsEquipartition g l s α := by
  rw [admitsEquipartition_iff]
  refine forall_congr' fun x ↦ ?_
  rw [nullMeanCurvature_eq_half_sum]
  constructor <;> intro h <;> linarith

/-- Restricting an equipartitioned triple $(l, s, \alpha)$ to an open subset $U \subseteq M$
preserves `AdmitsEquipartition`. -/
theorem admitsEquipartition_restrict (U : Opens M)
    {l s α : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (heq : AdmitsEquipartition g l s α) :
    AdmitsEquipartition (g.restrictOpenTangentSpace U)
      (restrictSection U l) (restrictSection U s) (restrictSection U α) := by
  rw [admitsEquipartition_iff] at heq ⊢
  intro x
  rw [g_restrictOpenTangentSpace_leviCivita, g_restrictOpenTangentSpace_leviCivita]
  exact heq x.1

/-- A null foliation with adapted frame $(s, l, \alpha, n)$ is a null field sheet foliation if it
admits an equipartition of null mean curvature. -/
def IsNullFieldSheetFoliation (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) : Prop :=
  IsFoliationAdaptedFrame g D s l α n ∧ AdmitsEquipartition g l s α

@[grind =]
theorem isNullFieldSheetFoliation_iff (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) :
    IsNullFieldSheetFoliation g D s l α n ↔
      IsFoliationAdaptedFrame g D s l α n ∧ AdmitsEquipartition g l s α := by
  rfl

/-- Restricting a null field sheet foliation to an open subset $U \subseteq M$ yields a null field
sheet foliation on $(U, g|_U)$. -/
theorem isNullFieldSheetFoliation_restrict (U : Opens M)
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (hfs : IsNullFieldSheetFoliation g D s l α n) :
    IsNullFieldSheetFoliation (g.restrictOpenTangentSpace U) (restrictDistribution U D)
      (restrictSection U s) (restrictSection U l)
      (restrictSection U α) (restrictSection U n) := by
  obtain ⟨hframe, heq⟩ := (isNullFieldSheetFoliation_iff g D s l α n).mp hfs
  exact (isNullFieldSheetFoliation_iff _ _ _ _ _ _).mpr
    ⟨isFoliationAdaptedFrame_restrict g U hframe, admitsEquipartition_restrict g U heq⟩

/-- Uniform equipartition of null mean curvature: equipartition
$g(\nabla_s l, s) = g(\nabla_\alpha l, \alpha)$ together with vanishing cross-shear
$g(\nabla_s l, \alpha) + g(\nabla_\alpha l, s) = 0$. -/
def AdmitsUniformEquipartition (l s α : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) : Prop :=
  AdmitsEquipartition g l s α ∧
    ∀ x : M,
      g x (g.leviCivitaConnection l x (s x)) (α x) +
        g x (g.leviCivitaConnection l x (α x)) (s x) = 0

@[grind =]
theorem admitsUniformEquipartition_iff
    (l s α : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) :
    AdmitsUniformEquipartition g l s α ↔
      AdmitsEquipartition g l s α ∧
        ∀ x : M,
          g x (g.leviCivitaConnection l x (s x)) (α x) +
            g x (g.leviCivitaConnection l x (α x)) (s x) = 0 := by
  rfl

/-- In any smooth null tetrad $(s, l, \alpha, n)$, uniform equipartition of $(l, s, \alpha)$ holds
if and only if $l$ is shear-free with respect to $(s, \alpha)$. -/
theorem admitsUniformEquipartition_iff_isShearFree
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) :
    AdmitsUniformEquipartition g l s α ↔ IsShearFree g l s α := by
  rw [admitsUniformEquipartition_iff, admitsEquipartition_iff, isShearFree_iff_tetrad_eq g htet]

/-- Screen-independence of uniform equipartition: for a four-dimensional null geodesic congruence
$l$, if uniform equipartition holds in one smooth null tetrad $(s_1, l, \alpha_1, n_1)$, then it
holds in every smooth null tetrad $(s_2, l, \alpha_2, n_2)$ sharing $l$. -/
theorem admitsUniformEquipartition_of_same_null (h4 : Module.finrank ℝ E = 4)
    {s₁ l α₁ n₁ s₂ α₂ n₂ : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet₁ : IsNullTetrad g s₁ l α₁ n₁) (htet₂ : IsNullTetrad g s₂ l α₂ n₂)
    (hgeod : IsNullGeodesicField g l)
    (hunif₁ : AdmitsUniformEquipartition g l s₁ α₁) :
    AdmitsUniformEquipartition g l s₂ α₂ := by
  rw [admitsUniformEquipartition_iff_isShearFree g htet₁] at hunif₁
  rw [admitsUniformEquipartition_iff_isShearFree g htet₂]
  exact isShearFree_of_same_null g h4 htet₁ htet₂ hgeod hunif₁

/-- Restricting a uniformly equipartitioned triple $(l, s, \alpha)$ to an open subset
$U \subseteq M$ preserves `AdmitsUniformEquipartition`. -/
theorem admitsUniformEquipartition_restrict (U : Opens M)
    {l s α : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (hunif : AdmitsUniformEquipartition g l s α) :
    AdmitsUniformEquipartition (g.restrictOpenTangentSpace U)
      (restrictSection U l) (restrictSection U s) (restrictSection U α) := by
  rw [admitsUniformEquipartition_iff] at hunif ⊢
  refine ⟨admitsEquipartition_restrict g U hunif.1, fun x ↦ ?_⟩
  rw [g_restrictOpenTangentSpace_leviCivita, g_restrictOpenTangentSpace_leviCivita]
  exact hunif.2 x.1

end Equipartition

/-! ### 4. Newman--Penrose Dictionary for Equipartition and Uniform Equipartition -/

section NewmanPenroseDictionary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Real part of the Newman--Penrose spin coefficient $\rho = -m^a \bar m^b \nabla_b l_a$ equals
minus the null mean curvature: $\mathrm{Re}\,\rho = -\theta$. -/
theorem npRho_re_eq_neg_nullMeanCurvature
    (l s α : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) (x : M) :
    (npRho g l s α x).re = -nullMeanCurvature g l s α x := by
  rw [nullMeanCurvature_apply]
  exact npRho_re_eq_neg_nullExpansionScalar g l s α x

/-- Vanishing of the real part $\mathrm{Re}\,\sigma = 0$ of the Newman--Penrose shear coefficient
$\sigma = -m^a m^b \nabla_b l_a$ everywhere on $M$ is equivalent to equipartition of null mean
curvature. -/
theorem npSigma_re_eq_zero_iff_equipartition
    (l s α : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) :
    (∀ x : M, (npSigma g l s α x).re = 0) ↔ AdmitsEquipartition g l s α := by
  rw [admitsEquipartition_iff]
  exact forall_congr' fun x ↦ by rw [npSigma_eq]; simp [neg_mul, sub_eq_zero]

/-- Vanishing of the imaginary part $\mathrm{Im}\,\sigma = 0$ of the Newman--Penrose shear
coefficient $\sigma = -m^a m^b \nabla_b l_a$ everywhere on $M$ is equivalent to the symmetric
cross-derivative constraint $g(\nabla_s l, \alpha) + g(\nabla_\alpha l, s) = 0$. -/
theorem npSigma_im_eq_zero_iff_cross_eq_zero
    (l s α : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) :
    (∀ x : M, (npSigma g l s α x).im = 0) ↔
      ∀ x : M,
        g x (g.leviCivitaConnection l x (s x)) (α x) +
          g x (g.leviCivitaConnection l x (α x)) (s x) = 0 :=
  forall_congr' fun x ↦ by rw [npSigma_eq]; simp [neg_mul]

/-- Identical vanishing of the Newman--Penrose complex shear coefficient $\sigma = 0$ everywhere on
$M$ is equivalent to uniform equipartition of null mean curvature. -/
theorem npSigma_eq_zero_iff_uniformEquipartition
    (l s α : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) :
    (∀ x : M, npSigma g l s α x = 0) ↔ AdmitsUniformEquipartition g l s α := by
  rw [admitsUniformEquipartition_iff, ← npSigma_re_eq_zero_iff_equipartition,
    ← npSigma_im_eq_zero_iff_cross_eq_zero]
  exact ⟨fun h ↦ ⟨fun x ↦ by rw [h x, Complex.zero_re], fun x ↦ by rw [h x, Complex.zero_im]⟩,
    fun ⟨h1, h2⟩ x ↦ Complex.ext (h1 x) (h2 x)⟩

end NewmanPenroseDictionary

end Papers.arxiv_2603_14046
end
