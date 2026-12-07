module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Konrad Aguilar, Karina Behera, Katrine von Bornemann Hjelmborg, Tron Omland, Gregory Wickham,
Nicole Wu, Adam M. Yassine, "The Bures metric and the quantum metric on the density space of a
C*-algebra: the non-unital case", arXiv:2604.02117 (v2), https://arxiv.org/abs/2604.02117.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
public import Papers.arxiv_2604_02117.QuantumMetricBase

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# One-Point Compactification Unitization and Pullback Lip-Seminorms

This module establishes the scoped pointwise order instances on $C(Y, A)$ and $C_0(X, A)$, the
canonical isometric $*$-embeddings from $C_0(X, A)$ and its minimal unitization $C_0(X, A)^{+1}$
into $C(\overline{X}, A)$ and $C(Y, A)$ ($\overline{X} \simeq_t Y$), the approximate unit in the
scalar subalgebra $C_0(X, \mathbb{C} 1_A) \subseteq C_0(X, A)$, and the pullback of extended
Lip-seminorms along isometric unital $*$-homomorphisms.

## Main declarations

* `PointwiseOrder.instPartialOrderZeroAtInfty`, `PointwiseOrder.zeroAtInftyContinuousMap_le_iff`,
  `PointwiseOrder.instStarOrderedRingContinuousMap`,
  `PointwiseOrder.instStarOrderedRingZeroAtInfty`: scoped pointwise `PartialOrder` and
  `StarOrderedRing` structures on $C(Y, A)$ and $C_0(X, A)$.
* `zeroAtInftyToOnePoint`, `unitizationToOnePoint`, `isometry_unitizationToOnePoint`,
  `range_unitizationToOnePoint`, `unitizationOnePointHom`, `isometry_unitizationOnePointHom`:
  canonical isometric $*$-embeddings from $C_0(X, A)$ and $C_0(X, A)^{+1}$ into
  $C(\overline{X}, A)$ and $C(Y, A)$ ($\overline{X} \simeq_t Y$), identifying the unitization with
  continuous maps taking a scalar multiple of $1_A$ at $\infty$.
* `not_surjective_unitizationToOnePoint_matrixTwo`: counterexample showing that
  `unitizationToOnePoint` is not surjective onto $C(\overline{\mathbb{N}}, M_2(\mathbb{C}))$.
* `scalarZeroAtInftyHom`, `scalarZeroAtInftySubalgebra`,
  `containsApproximateUnit_scalarZeroAtInftySubalgebra`: the closed commutative $*$-subalgebra
  $C_0(X, \mathbb{C} 1_A) \subseteq C_0(X, A)$ and its increasing approximate unit.
* `comapLip`, `comapLip_apply`, `vanishesOnScalars_comapLip`, `isLipschitzPair_comapLip`,
  `isUnitalCompactQuantumMetricSpace_comapLip`, `isCompactQuantumMetric_of_subsingleton`: pullback
  of extended Lip-seminorms along isometric unital $*$-homomorphisms.

## Source correspondence

Cites `main2.tex` (`arXiv:2604.02117v2`):
* Proof ingredients of Proposition `\label{p:comm-ex}` (`main2.tex` lines 993–1006):
  `unitizationToOnePoint`, `range_unitizationToOnePoint`, `unitizationOnePointHom`,
  `scalarZeroAtInftySubalgebra`, `containsApproximateUnit_scalarZeroAtInftySubalgebra`,
  `comapLip`, `isUnitalCompactQuantumMetricSpace_comapLip`.

## Formalization Notes

In `arXiv:2604.02117v2`, the proof of Proposition `\label{p:comm-ex}` (`main2.tex` lines 993–1000)
and the opening of Section `\label{s:quantized}` (`main2.tex` lines 1139–1152) state that
$(f, \alpha) \mapsto f_\infty + \alpha 1_{C(\overline{X}, A)}$ is a $*$-isomorphism onto all of
$C(\overline{X}, A)$ (and
$C(\overline{\mathbb{N}}, M_N(\mathbb{C})) = I_\infty \oplus \mathbb{C} 1$).
When $\dim_\mathbb{C} A \ge 2$ (`not_surjective_unitizationToOnePoint_matrixTwo`), constant maps
with non-scalar value at $\infty$ lie outside the range of `unitizationToOnePoint`
(`range_unitizationToOnePoint`).
-/

public section

open Set Filter WeakDual CStarAlgebra
open scoped CStarAlgebra ENNReal NNReal Topology ComplexOrder OnePoint ZeroAtInfty Matrix
  BoundedContinuousFunction

namespace Papers.arxiv_2604_02117

namespace PointwiseOrder

/-- Pointwise partial order on `C₀(X, A)`. -/
scoped instance (priority := 50) instPartialOrderZeroAtInfty
    {X A : Type*} [TopologicalSpace X] [Zero A] [TopologicalSpace A] [PartialOrder A] :
    PartialOrder C₀(X, A) :=
  PartialOrder.lift (fun f : C₀(X, A) ↦ (f : X → A)) DFunLike.coe_injective

/-- Characterization of `≤` on `C₀(X, A)` as pointwise inequality. -/
theorem zeroAtInftyContinuousMap_le_iff {X A : Type*} [TopologicalSpace X] [Zero A]
    [TopologicalSpace A] [PartialOrder A] {f g : C₀(X, A)} :
    f ≤ g ↔ ∀ x : X, f x ≤ g x := Iff.rfl

/-- Pointwise `StarOrderedRing` structure on `C(Y, A)` for any $C^*$-algebra `A`. -/
scoped instance (priority := 50) instStarOrderedRingContinuousMap
    {Y A : Type*} [TopologicalSpace Y] [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : StarOrderedRing C(Y, A) := by
  refine StarOrderedRing.of_le_iff fun f g ↦ ⟨fun h ↦ ?_, fun ⟨s, hs⟩ y ↦ ?_⟩
  · have hnonneg : ∀ y : Y, 0 ≤ g y - f y := fun y ↦ sub_nonneg.mpr (h y)
    refine ⟨⟨fun y ↦ CFC.sqrt (g y - f y),
      CFC.continuousOn_sqrt.comp_continuous (g - f).continuous hnonneg⟩, ?_⟩
    ext y; change g y = f y + star (CFC.sqrt (g y - f y)) * CFC.sqrt (g y - f y)
    rw [(CFC.sqrt_nonneg (g y - f y)).star_eq,
      CFC.sqrt_mul_sqrt_self (g y - f y) (hnonneg y), add_sub_cancel]
  · rw [hs]; exact le_add_of_nonneg_right (star_mul_self_nonneg (s y))

/-- Pointwise `StarOrderedRing` structure on `C₀(X, A)` for any $C^*$-algebra `A`. -/
scoped instance (priority := 50) instStarOrderedRingZeroAtInfty
    {X A : Type*} [TopologicalSpace X] [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : StarOrderedRing C₀(X, A) := by
  refine StarOrderedRing.of_le_iff fun f g ↦ ⟨fun h ↦ ?_, fun ⟨s, hs⟩ x ↦ ?_⟩
  · have hnonneg : ∀ x : X, 0 ≤ g x - f x := fun x ↦ sub_nonneg.mpr (h x)
    have hzero : Tendsto (fun x : X ↦ CFC.sqrt (g x - f x)) (cocompact X) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun x : X ↦ ‖CFC.sqrt (g x - f x)‖) = fun x ↦ Real.sqrt ‖(g - f) x‖ := by
        ext x; exact CFC.norm_sqrt (g x - f x) (hnonneg x)
      rw [hnorm]
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_zero_iff_norm_tendsto_zero.mp (g - f).zero_at_infty')
    refine ⟨⟨⟨fun x ↦ CFC.sqrt (g x - f x),
      CFC.continuousOn_sqrt.comp_continuous (g - f).continuous hnonneg⟩, hzero⟩, ?_⟩
    ext x; change g x = f x + star (CFC.sqrt (g x - f x)) * CFC.sqrt (g x - f x)
    rw [(CFC.sqrt_nonneg (g x - f x)).star_eq,
      CFC.sqrt_mul_sqrt_self (g x - f x) (hnonneg x), add_sub_cancel]
  · rw [hs]; exact le_add_of_nonneg_right (star_mul_self_nonneg (s x))

end PointwiseOrder

open scoped PointwiseOrder

section OnePointUnitization

variable (X A : Type*) [TopologicalSpace X] [R1Space X]

/-- Extension by zero of functions in `C₀(X, A)` to `C(OnePoint X, A)`, bundled as a
non-unital $*$-algebra homomorphism. -/
@[expose]
noncomputable def zeroAtInftyToOnePoint [NonUnitalCStarAlgebra A] :
    C₀(X, A) →⋆ₙₐ[ℂ] C(OnePoint X, A) :=
  ZeroAtInftyContinuousMap.toOnePointNonUnitalStarAlgHom X A ℂ

variable {X A}

/-- Evaluation of `zeroAtInftyToOnePoint X A f` at points of `X`. -/
@[simp, grind =] theorem zeroAtInftyToOnePoint_apply_some [NonUnitalCStarAlgebra A] (f : C₀(X, A))
    (t : X) : zeroAtInftyToOnePoint X A f (t : OnePoint X) = f t := rfl

/-- Evaluation of `zeroAtInftyToOnePoint X A f` at `∞`. -/
@[simp, grind =] theorem zeroAtInftyToOnePoint_apply_infty [NonUnitalCStarAlgebra A]
    (f : C₀(X, A)) : zeroAtInftyToOnePoint X A f ∞ = 0 := rfl

/-- `zeroAtInftyToOnePoint X A` is an isometry from `C₀(X, A)` into `C(OnePoint X, A)`. -/
theorem isometry_zeroAtInftyToOnePoint [NonUnitalCStarAlgebra A] :
    Isometry (zeroAtInftyToOnePoint X A) :=
  NonUnitalStarAlgHom.isometry _ ZeroAtInftyContinuousMap.toOnePoint_injective

variable (X A)

/-- Canonical unital $*$-algebra homomorphism from the minimal unitization `C₀(X, A)⁺¹` into
`C(OnePoint X, A)`, mapping `(α, f)` to `x ↦ α • 1 + f_∞(x)`. -/
@[expose]
noncomputable def unitizationToOnePoint [CStarAlgebra A] : C₀(X, A)⁺¹ →⋆ₐ[ℂ] C(OnePoint X, A) :=
  Unitization.starLift (zeroAtInftyToOnePoint X A)

variable {X A}

/-- Definitional unfolding of `unitizationToOnePoint`. -/
theorem unitizationToOnePoint_def [CStarAlgebra A] :
    unitizationToOnePoint X A = Unitization.starLift (zeroAtInftyToOnePoint X A) := rfl

/-- Evaluation of `unitizationToOnePoint X A x` at a point `t : X`. -/
@[simp, grind =]
theorem unitizationToOnePoint_apply_some [CStarAlgebra A] (x : C₀(X, A)⁺¹) (t : X) :
    unitizationToOnePoint X A x (t : OnePoint X) = x.fst • (1 : A) + x.snd t := by
  change (algebraMap ℂ C(OnePoint X, A) x.fst) (t : OnePoint X) +
      (zeroAtInftyToOnePoint X A x.snd) (t : OnePoint X) = x.fst • (1 : A) + x.snd t
  simp [Algebra.algebraMap_eq_smul_one]

/-- Evaluation of `unitizationToOnePoint X A x` at `∞`. -/
@[simp, grind =]
theorem unitizationToOnePoint_apply_infty [CStarAlgebra A] (x : C₀(X, A)⁺¹) :
    unitizationToOnePoint X A x ∞ = x.fst • (1 : A) := by
  change (algebraMap ℂ C(OnePoint X, A) x.fst) ∞ +
      (zeroAtInftyToOnePoint X A x.snd) ∞ = x.fst • (1 : A)
  simp [Algebra.algebraMap_eq_smul_one]

/-- When `A` is nontrivial, `unitizationToOnePoint X A` is injective. -/
theorem unitizationToOnePoint_injective [CStarAlgebra A] [Nontrivial A] :
    Function.Injective (unitizationToOnePoint X A) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hinfty : x.fst • (1 : A) = 0 := by
    simpa only [unitizationToOnePoint_apply_infty, ContinuousMap.zero_apply] using
      congrArg (fun g : C(OnePoint X, A) ↦ g ∞) hx
  have hfst : x.fst = 0 := (smul_eq_zero.mp hinfty).resolve_right one_ne_zero
  exact Unitization.ext hfst (by
    ext t; simpa [hfst] using congrArg (fun g : C(OnePoint X, A) ↦ g (t : OnePoint X)) hx)

/-- When `A` is nontrivial, `unitizationToOnePoint X A` is an isometry. -/
theorem isometry_unitizationToOnePoint [CStarAlgebra A] [Nontrivial A] :
    Isometry (unitizationToOnePoint X A) :=
  NonUnitalStarAlgHom.isometry _ unitizationToOnePoint_injective

/-- Characterization of the range of `unitizationToOnePoint X A`: a continuous map
`g : C(OnePoint X, A)` lies in the range if and only if `g ∞` is a scalar multiple of `1 : A`. -/
theorem range_unitizationToOnePoint [CStarAlgebra A] (g : C(OnePoint X, A)) :
    g ∈ Set.range (unitizationToOnePoint X A) ↔ ∃ α : ℂ, g ∞ = α • (1 : A) := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x.fst, hx ▸ unitizationToOnePoint_apply_infty x⟩, fun ⟨α, hα⟩ ↦ ?_⟩
  refine ⟨Unitization.mk (α, g.toZeroAtInfty), ?_⟩
  ext y; induction y using OnePoint.rec <;> simp [hα]

/-- Counterexample showing that `unitizationToOnePoint` is not surjective onto
`C(OnePoint ℕ, M_2(ℂ))`: the constant function with value `diag(1, 0)` does not take a scalar
multiple of `1` at `∞`. -/
theorem not_surjective_unitizationToOnePoint_matrixTwo :
    ¬ Function.Surjective (unitizationToOnePoint ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ)) := by
  let e00 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let g : C(OnePoint ℕ, CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    ContinuousMap.const (OnePoint ℕ) (CStarMatrix.ofMatrix e00)
  intro hsurj
  obtain ⟨α, hα⟩ := (range_unitizationToOnePoint g).mp (hsurj g)
  have h00 : (1 : ℂ) = α := by
    simpa [g, e00] using congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦
      CStarMatrix.ofMatrix.symm M 0 0) hα
  have h11 : (0 : ℂ) = α := by
    simpa [g, e00] using congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦
      CStarMatrix.ofMatrix.symm M 1 1) hα
  exact zero_ne_one (h11.trans h00.symm)

variable (X) in
/-- Canonical unital $*$-algebra homomorphism from `C₀(X, A)⁺¹` into `C(Y, A)` induced by a
homeomorphism `e : OnePoint X ≃ₜ Y`. -/
@[expose]
noncomputable def unitizationOnePointHom (Y : Type*) [TopologicalSpace Y] (e : OnePoint X ≃ₜ Y)
    (A : Type*) [CStarAlgebra A] : C₀(X, A)⁺¹ →⋆ₐ[ℂ] C(Y, A) :=
  ((e.symm.compStarAlgEquiv' ℂ A).toStarAlgHom).comp (unitizationToOnePoint X A)

/-- Evaluation formula for `unitizationOnePointHom`. -/
@[simp, grind =]
theorem unitizationOnePointHom_apply {Y : Type*} [TopologicalSpace Y] (e : OnePoint X ≃ₜ Y)
    [CStarAlgebra A] (x : C₀(X, A)⁺¹) (y : Y) :
    unitizationOnePointHom X Y e A x y = unitizationToOnePoint X A x (e.symm y) := rfl

/-- When `Y` is compact and `A` is nontrivial, `unitizationOnePointHom X Y e A` is an isometry. -/
theorem isometry_unitizationOnePointHom {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (e : OnePoint X ≃ₜ Y) [CStarAlgebra A] [Nontrivial A] :
    Isometry (unitizationOnePointHom X Y e A) :=
  NonUnitalStarAlgHom.isometry _
    ((e.symm.compStarAlgEquiv' ℂ A).injective.comp unitizationToOnePoint_injective)

end OnePointUnitization

section ScalarApproximateUnit

variable (X A : Type*) [TopologicalSpace X] [CStarAlgebra A]

/-- Embedding of `C₀(X, ℂ)` into `C₀(X, A)` via `f ↦ (x ↦ f x • 1)`. -/
@[expose]
noncomputable def scalarZeroAtInftyHom : C₀(X, ℂ) →⋆ₙₐ[ℂ] C₀(X, A) where
  toFun f :=
    { toFun := fun x ↦ f x • (1 : A)
      continuous_toFun := f.continuous.smul continuous_const
      zero_at_infty' := by simpa using (f.zero_at_infty').smul_const (1 : A) }
  map_zero' := by ext x; simp
  map_add' f g := by ext x; simp [add_smul]
  map_mul' f g := by ext x; simp [← mul_smul, mul_comm]
  map_smul' c f := by ext x; simp [smul_smul]
  map_star' f := by ext x; simp

variable {X A}

/-- Evaluation formula for `scalarZeroAtInftyHom X A`. -/
@[simp, grind =]
theorem scalarZeroAtInftyHom_apply (f : C₀(X, ℂ)) (x : X) :
    scalarZeroAtInftyHom X A f x = f x • (1 : A) := rfl

/-- When `A` is nontrivial, `scalarZeroAtInftyHom X A` is an isometry. -/
theorem isometry_scalarZeroAtInftyHom [Nontrivial A] :
    Isometry (scalarZeroAtInftyHom X A) := by
  refine NonUnitalStarAlgHom.isometry _ fun f g h ↦ ?_
  ext x
  exact smul_left_injective ℂ (one_ne_zero (α := A))
    (by simpa using congrArg (fun k : C₀(X, A) ↦ k x) h)

variable (X A)

/-- The scalar subalgebra `C₀(X, ℂ 1_A) ⊆ C₀(X, A)` as a non-unital $*$-subalgebra. -/
@[expose]
noncomputable def scalarZeroAtInftySubalgebra : NonUnitalStarSubalgebra ℂ C₀(X, A) :=
  (scalarZeroAtInftyHom X A).range

variable {X A}

/-- Membership characterization for `scalarZeroAtInftySubalgebra X A`. -/
theorem mem_scalarZeroAtInftySubalgebra_iff {g : C₀(X, A)} :
    g ∈ scalarZeroAtInftySubalgebra X A ↔ ∃ f : C₀(X, ℂ), scalarZeroAtInftyHom X A f = g :=
  Iff.rfl

/-- `scalarZeroAtInftySubalgebra X A` is norm-closed in `C₀(X, A)`. -/
theorem isClosed_scalarZeroAtInftySubalgebra :
    IsClosed (scalarZeroAtInftySubalgebra X A : Set C₀(X, A)) := by
  by_cases hA : Nontrivial A
  · exact (isometry_scalarZeroAtInftyHom (X := X) (A := A)).isClosedEmbedding.isClosed_range
  · rw [not_nontrivial_iff_subsingleton] at hA
    have : Subsingleton C₀(X, A) := ⟨fun f g ↦ by ext x; exact Subsingleton.elim _ _⟩
    exact isClosed_discrete _

/-- `scalarZeroAtInftySubalgebra X A` is commutative. -/
theorem isMulCommutative_scalarZeroAtInftySubalgebra :
    IsMulCommutative (scalarZeroAtInftySubalgebra X A) := by
  refine ⟨⟨fun ⟨_, ⟨f, rfl⟩⟩ ⟨_, ⟨g, rfl⟩⟩ ↦ Subtype.ext ?_⟩⟩
  ext x
  change f x • (1 : A) * (g x • (1 : A)) = g x • (1 : A) * (f x • (1 : A))
  simp [smul_comm (f x) (g x)]

private lemma scalarZeroAtInftyHom_nonneg {e : C₀(X, ℂ)} (he : 0 ≤ e)
    [PartialOrder A] [StarOrderedRing A] :
    0 ≤ scalarZeroAtInftyHom X A e := fun x ↦ by
  have hex := Complex.le_def.mp (he x)
  have he_eq : e x = ((e x).re : ℂ) := Complex.ext rfl hex.2.symm
  change 0 ≤ e x • (1 : A)
  rw [he_eq]
  let s : A := (Real.sqrt (e x).re : ℂ) • (1 : A)
  have hsq : star s * s = ((e x).re : ℂ) • (1 : A) := by
    simp only [s, star_smul, Complex.star_def, Complex.conj_ofReal, star_one,
      Algebra.smul_mul_assoc, one_mul, mul_smul_comm, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hex.1]
  rw [← hsq]
  exact star_mul_self_nonneg s

private noncomputable def normZeroAtInfty (f : C₀(X, A)) : C₀(X, ℂ) where
  toFun x := (‖f x‖ : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp f.continuous.norm
  zero_at_infty' := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_zero_iff_norm_tendsto_zero.mp f.zero_at_infty')

private lemma norm_scalarZeroAtInftyHom_mul_sub (e : C₀(X, ℂ)) (f : C₀(X, A)) :
    ‖scalarZeroAtInftyHom X A e * f - f‖ = ‖e * normZeroAtInfty f - normZeroAtInfty f‖ ∧
      ‖f * scalarZeroAtInftyHom X A e - f‖ = ‖e * normZeroAtInfty f - normZeroAtInfty f‖ := by
  have hpt : ∀ x : X,
      ‖(scalarZeroAtInftyHom X A e * f - f) x‖ = ‖(e * normZeroAtInfty f - normZeroAtInfty f) x‖ ∧
        ‖(f * scalarZeroAtInftyHom X A e - f) x‖ =
          ‖(e * normZeroAtInfty f - normZeroAtInfty f) x‖ := fun x ↦ by
    have hL : (scalarZeroAtInftyHom X A e * f - f) x = (e x - 1) • f x := by
      change (e x • (1 : A)) * f x - f x = (e x - 1) • f x
      rw [smul_mul_assoc, one_mul, sub_smul, one_smul]
    have hR : (f * scalarZeroAtInftyHom X A e - f) x = (e x - 1) • f x := by
      change f x * (e x • (1 : A)) - f x = (e x - 1) • f x
      rw [mul_smul_comm, mul_one, sub_smul, one_smul]
    have hC : ‖(e * normZeroAtInfty f - normZeroAtInfty f) x‖ = ‖e x - 1‖ * ‖f x‖ := by
      change ‖e x * (‖f x‖ : ℂ) - (‖f x‖ : ℂ)‖ = _
      rw [show e x * (‖f x‖ : ℂ) - (‖f x‖ : ℂ) = (e x - 1) * (‖f x‖ : ℂ) by ring, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg (f x))]
    rw [hL, hR, norm_smul, hC]; exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_⟩ <;>
    · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_eq_iSup_norm, BoundedContinuousFunction.norm_eq_iSup_norm]
      congr 1 with x
      first | exact (hpt x).1 | exact (hpt x).2

/-- `scalarZeroAtInftySubalgebra X A` contains an increasing approximate unit for `C₀(X, A)`,
obtained by lifting `CStarAlgebra.approximateUnit C₀(X, ℂ)`. -/
theorem containsApproximateUnit_scalarZeroAtInftySubalgebra
    [PartialOrder A] [StarOrderedRing A] :
    ContainsApproximateUnit (scalarZeroAtInftySubalgebra X A) := by
  let hl := CStarAlgebra.increasingApproximateUnit C₀(X, ℂ)
  refine ⟨Filter.map (scalarZeroAtInftyHom X A) (CStarAlgebra.approximateUnit C₀(X, ℂ)), ?_,
    Filter.eventually_map.mpr (Filter.Eventually.of_forall fun e ↦ ⟨e, rfl⟩)⟩
  refine
    { toIsApproximateUnit :=
        { neBot := hl.neBot.map _
          tendsto_mul_left := fun f ↦ ?_
          tendsto_mul_right := fun f ↦ ?_ }
      eventually_nonneg := Filter.eventually_map.mpr <|
        hl.eventually_nonneg.mono fun e he ↦ scalarZeroAtInftyHom_nonneg he
      eventually_norm := Filter.eventually_map.mpr <|
        hl.eventually_norm.mono fun e he ↦
          (NonUnitalStarAlgHom.norm_apply_le (scalarZeroAtInftyHom X A) e).trans he }
  · rw [Filter.tendsto_map'_iff, Metric.tendsto_nhds]
    intro ε hε
    refine (Metric.tendsto_nhds.mp (hl.tendsto_mul_right (normZeroAtInfty f)) ε hε).mono
      fun e he ↦ ?_
    change dist (f * scalarZeroAtInftyHom X A e) f < ε
    rw [dist_eq_norm, (norm_scalarZeroAtInftyHom_mul_sub e f).2]; simpa [dist_eq_norm] using he
  · rw [Filter.tendsto_map'_iff, Metric.tendsto_nhds]
    intro ε hε
    refine (Metric.tendsto_nhds.mp (hl.tendsto_mul_right (normZeroAtInfty f)) ε hε).mono
      fun e he ↦ ?_
    change dist (scalarZeroAtInftyHom X A e * f) f < ε
    rw [dist_eq_norm, (norm_scalarZeroAtInftyHom_mul_sub e f).1]; simpa [dist_eq_norm] using he

end ScalarApproximateUnit

section ComapLipSeminorm

/-- Every extended Lip-seminorm on a subsingleton unital $C^*$-algebra trivially defines a
compact quantum metric, since its state space is empty. -/
theorem isCompactQuantumMetric_of_subsingleton {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [Subsingleton B] (L : ExtendedLipSeminorm B) : L.IsCompactQuantumMetric := by
  have hemp : TauCeti.stateSpace B = ∅ := by
    ext φ; simp [TauCeti.mem_stateSpace_iff, Subsingleton.elim (toStrongDual φ) 0]
  have : IsEmpty (TauCeti.stateSpace B) := ⟨fun φ ↦ by simpa [hemp] using φ.2⟩
  refine ⟨fun φ hφ ↦ by simp [hemp] at hφ, ?_⟩
  ext s; have hs : s = ∅ := Set.eq_empty_of_isEmpty s; subst hs; simp

/-- Pullback of an `ExtendedLipSeminorm` along a unital $*$-algebra homomorphism
`ι : B →⋆ₐ[ℂ] C`. -/
@[expose]
noncomputable def comapLip {B C : Type*} [SeminormedRing B] [StarRing B]
    [Algebra ℂ B] [SeminormedRing C] [StarRing C] [Algebra ℂ C]
    (L : ExtendedLipSeminorm C) (ι : B →⋆ₐ[ℂ] C) : ExtendedLipSeminorm B where
  toFun b := L (ι b)
  map_zero' := by rw [_root_.map_zero ι, L.map_zero]
  map_add_le' a b := by rw [_root_.map_add ι]; exact L.map_add_le (ι a) (ι b)
  map_smul_eq_mul' c a := by rw [_root_.map_smul ι, L.map_smul]
  map_star' a := by rw [StarHomClass.map_star ι a, L.map_star]

/-- Evaluation formula for `comapLip`. -/
@[simp, grind =]
theorem comapLip_apply {B C : Type*} [SeminormedRing B] [StarRing B]
    [Algebra ℂ B] [SeminormedRing C] [StarRing C] [Algebra ℂ C]
    (L : ExtendedLipSeminorm C) (ι : B →⋆ₐ[ℂ] C) (b : B) :
    comapLip L ι b = L (ι b) := rfl

/-- Pullback along a unital $*$-algebra homomorphism preserves `VanishesOnScalars`. -/
theorem vanishesOnScalars_comapLip {B C : Type*} [SeminormedRing B] [StarRing B]
    [Algebra ℂ B] [SeminormedRing C] [StarRing C] [Algebra ℂ C]
    {L : ExtendedLipSeminorm C} (hL : L.VanishesOnScalars) (ι : B →⋆ₐ[ℂ] C) :
    (comapLip L ι).VanishesOnScalars := by
  rw [ExtendedLipSeminorm.vanishesOnScalars_iff, comapLip_apply, map_one]
  exact hL

/-- Pulling back a Lipschitz pair along an injective unital $*$-homomorphism yields a Lipschitz
pair whenever the pulled-back Lipschitz domain is dense. -/
theorem isLipschitzPair_comapLip {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]
    {L : ExtendedLipSeminorm C} (hL : IsLipschitzPair L) {ι : B →⋆ₐ[ℂ] C}
    (hι : Function.Injective ι) (hdense : Dense ((comapLip L ι).lipschitzSubmodule : Set B)) :
    IsLipschitzPair (comapLip L ι) where
  dense_lipschitzSubmodule := hdense
  map_eq_zero_iff_of_isSelfAdjoint b hb := by
    rw [comapLip_apply, hL.map_eq_zero_iff_of_isSelfAdjoint (ι b) (hb.map ι)]
    refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, hι ?_⟩, fun ⟨r, hr⟩ ↦ ?_⟩
    · rw [hr, _root_.map_smul, map_one]
    · subst hr; exact ⟨r, by rw [_root_.map_smul, map_one]⟩

/-- Pulling back a unital compact quantum metric space along an isometric unital $*$-homomorphism
yields a unital compact quantum metric space whenever the pulled-back Lipschitz domain is dense.
-/
theorem isUnitalCompactQuantumMetricSpace_comapLip {B C : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {L : ExtendedLipSeminorm C} (hL : IsUnitalCompactQuantumMetricSpace L)
    {ι : B →⋆ₐ[ℂ] C} (hι : Isometry ι)
    (hdense : Dense ((comapLip L ι).lipschitzSubmodule : Set B)) :
    IsUnitalCompactQuantumMetricSpace (comapLip L ι) := by
  refine ⟨isLipschitzPair_comapLip hL.isLipschitzPair hι.injective hdense, ?_⟩
  by_cases hB : Nontrivial B
  · have hC : Nontrivial C := hι.injective.nontrivial
    obtain ⟨μ, hμ⟩ := TauCeti.stateSpace_nonempty (A := C)
    let μB : WeakDual ℂ B := TauCeti.pullbackFunctional B ι μ
    have hμB : μB ∈ TauCeti.stateSpace B := TauCeti.mapsTo_pullbackFunctional_stateSpace ι hμ
    have hsub : ι '' (comapLip L ι).centeredSelfAdjointUnitBall μB ⊆
        L.centeredSelfAdjointUnitBall μ := by
      rintro _ ⟨_, ⟨b, ⟨hb_sa, hb_le⟩, rfl⟩, rfl⟩
      exact ⟨ι b, ⟨hb_sa.map ι, hb_le⟩, by simp [μB, map_sub, _root_.map_smul, map_one]⟩
    have htb_B : TotallyBounded ((comapLip L ι).centeredSelfAdjointUnitBall μB) :=
      (totallyBounded_image_iff hι.isUniformInducing).mp
        ((L.totallyBounded_of_isCompactQuantumMetric hL.isCompactQuantumMetric hμ).subset hsub)
    exact ((comapLip L ι).isCompactQuantumMetric_of_totallyBounded hdense htb_B).1
  · rw [not_nontrivial_iff_subsingleton] at hB
    exact isCompactQuantumMetric_of_subsingleton (comapLip L ι)

end ComapLipSeminorm

end Papers.arxiv_2604_02117
