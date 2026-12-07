module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrey Mikhovich, "Continuous Comparison of Free Simplicial Prounipotent and Pro-p Resolutions",
arXiv:2609.21513 (v2), https://arxiv.org/abs/2609.21513. Original paper copyright (c) 2026 Andrey
Mikhovich, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Linearly Compact Vector Spaces and Continuous Linear Sections

This module develops linearly compact vector spaces over a discrete field `k`, continuous
duality between discrete `k`-vector spaces and linearly compact `k`-vector spaces, closedness of
continuous linear images, and the existence of continuous linear sections for continuous
surjective linear maps between linearly compact `k`-spaces.

## Main definitions

* `Papers.arxiv_2609_21513.discreteFieldTopology`: the discrete topology on a field `k`.
* `Papers.arxiv_2609_21513.AlgDual`: the full algebraic dual `D →ₗ[k] k` equipped with the
  weak-* (pointwise convergence) topology over discrete `k`.
* `Papers.arxiv_2609_21513.CtsDual`: the `k`-vector space of continuous `k`-linear functionals
  `V →ₗ[k] k`.
* `Papers.arxiv_2609_21513.evalToBidual`: the canonical evaluation map from `V` into the
  algebraic dual of its continuous dual.
* `Papers.arxiv_2609_21513.IsLinearlyCompact`: linearly compact topological `k`-vector spaces.

## Main results

* `Papers.arxiv_2609_21513.continuous_linear_section_of_surjective`: every continuous
  surjective `k`-linear map `q : V →ₗ[k] W` between linearly compact `k`-spaces admits a
  continuous `k`-linear section `s : W →ₗ[k] V` (Lemma 2.1).
* `Papers.arxiv_2609_21513.isLinearlyCompact_algDual`: full algebraic duals of discrete vector
  spaces are linearly compact.
* `Papers.arxiv_2609_21513.isLinearlyCompact_pi_field`: arbitrary Cartesian powers `S → k` with
  the product topology are linearly compact.
* `Papers.arxiv_2609_21513.isLinearlyCompact_of_isClosed_submodule`: closed subspaces of linearly
  compact spaces are linearly compact.
* `Papers.arxiv_2609_21513.isClosed_range_of_isLinearlyCompact`: continuous linear images of
  linearly compact spaces into linearly compact spaces are closed.

## Source correspondence

* `Continuous_Comparison_revised4.tex` (`arXiv:2609.21513v2`):
  - Section 2 (Lemma 2.1):
    `IsLinearlyCompact`, `continuous_linear_section_of_surjective`.
  - Section 1 (`E_S = k^S`): `isLinearlyCompact_pi_field`.
  - Section 3 (Proposition 3.1, closedness of continuous linear images):
    `isClosed_range_of_isLinearlyCompact`.
-/

public section

namespace Papers.arxiv_2609_21513

universe u v

section DiscreteTopology

variable (k : Type u)

/-- The discrete topology on the base field `k`, as used for linearly compact spaces and
pronilpotent Lie algebras. -/
@[expose, instance_reducible]
def discreteFieldTopology : TopologicalSpace k := ⊥

lemma discreteTopology_discreteFieldTopology :
    @DiscreteTopology k (discreteFieldTopology k) :=
  @DiscreteTopology.mk k (discreteFieldTopology k) rfl

end DiscreteTopology

section Duals

variable (k : Type u) [Field k]

/-- The full algebraic dual `D →ₗ[k] k` of a `k`-vector space `D`, carrying the weak-*
(pointwise convergence) topology induced from `D → k` with discrete `k`. -/
@[ext]
structure AlgDual (D : Type v) [AddCommGroup D] [Module k D] : Type max u v where
  /-- The underlying `k`-linear functional `D →ₗ[k] k`. -/
  toLinearMap : D →ₗ[k] k

instance instDFunLikeAlgDual (D : Type v) [AddCommGroup D] [Module k D] :
    DFunLike (AlgDual k D) D (fun _ ↦ k) where
  coe f := f.toLinearMap
  coe_injective _ _ h := AlgDual.ext (LinearMap.ext (congrFun h))

@[expose]
instance instLinearMapClassAlgDual (D : Type v) [AddCommGroup D] [Module k D] :
    LinearMapClass (AlgDual k D) k D k where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f c x := f.toLinearMap.map_smul c x

@[simp]
lemma AlgDual.mk_apply {D : Type v} [AddCommGroup D] [Module k D]
    (f : D →ₗ[k] k) (d : D) : (AlgDual.mk f) d = f d := rfl

instance instAddCommGroupAlgDual (D : Type v) [AddCommGroup D] [Module k D] :
    AddCommGroup (AlgDual k D) where
  add f g := ⟨f.toLinearMap + g.toLinearMap⟩
  zero := ⟨0⟩
  neg f := ⟨-f.toLinearMap⟩
  sub f g := ⟨f.toLinearMap - g.toLinearMap⟩
  nsmul n f := ⟨n • f.toLinearMap⟩
  zsmul z f := ⟨z • f.toLinearMap⟩
  add_assoc a b c := AlgDual.ext (add_assoc a.toLinearMap b.toLinearMap c.toLinearMap)
  zero_add a := AlgDual.ext (zero_add a.toLinearMap)
  add_zero a := AlgDual.ext (add_zero a.toLinearMap)
  nsmul_zero a := AlgDual.ext (AddMonoid.nsmul_zero a.toLinearMap)
  nsmul_succ n a := AlgDual.ext (AddMonoid.nsmul_succ n a.toLinearMap)
  sub_eq_add_neg a b := AlgDual.ext (sub_eq_add_neg a.toLinearMap b.toLinearMap)
  zsmul_zero' a := AlgDual.ext (SubNegMonoid.zsmul_zero' a.toLinearMap)
  zsmul_succ' n a := AlgDual.ext (SubNegMonoid.zsmul_succ' n a.toLinearMap)
  zsmul_neg' n a := AlgDual.ext (SubNegMonoid.zsmul_neg' n a.toLinearMap)
  neg_add_cancel a := AlgDual.ext (neg_add_cancel a.toLinearMap)
  add_comm a b := AlgDual.ext (add_comm a.toLinearMap b.toLinearMap)

instance instSMulAlgDual (D : Type v) [AddCommGroup D] [Module k D] :
    SMul k (AlgDual k D) where
  smul c f := ⟨c • f.toLinearMap⟩

instance instModuleAlgDual (D : Type v) [AddCommGroup D] [Module k D] :
    Module k (AlgDual k D) where
  one_smul a := AlgDual.ext (one_smul k a.toLinearMap)
  mul_smul c d a := AlgDual.ext (mul_smul c d a.toLinearMap)
  smul_zero c := AlgDual.ext (smul_zero c)
  smul_add c a b := AlgDual.ext (smul_add c a.toLinearMap b.toLinearMap)
  add_smul c d a := AlgDual.ext (add_smul c d a.toLinearMap)
  zero_smul a := AlgDual.ext (zero_smul k a.toLinearMap)

@[simp]
lemma AlgDual.zero_apply {D : Type v} [AddCommGroup D] [Module k D] (d : D) :
    (0 : AlgDual k D) d = 0 := rfl

@[simp]
lemma AlgDual.add_apply {D : Type v} [AddCommGroup D] [Module k D]
    (f g : AlgDual k D) (d : D) : (f + g) d = f d + g d := rfl

@[simp]
lemma AlgDual.smul_apply {D : Type v} [AddCommGroup D] [Module k D]
    (c : k) (f : AlgDual k D) (d : D) : (c • f) d = c • f d := rfl

instance instTopologicalSpaceAlgDual (D : Type v) [AddCommGroup D] [Module k D] :
    TopologicalSpace (AlgDual k D) :=
  TopologicalSpace.induced (fun f : AlgDual k D ↦ (f : D → k))
    (@Pi.topologicalSpace D (fun _ ↦ k) (fun _ ↦ discreteFieldTopology k))

lemma continuous_algDual_apply {D : Type v} [AddCommGroup D] [Module k D] (d : D) :
    @Continuous (AlgDual k D) k _ (discreteFieldTopology k) (fun f ↦ f d) := by
  let _ : TopologicalSpace k := discreteFieldTopology k
  exact (continuous_apply d).comp continuous_induced_dom

lemma continuous_algDual_iff {X : Type*} [TopologicalSpace X] {D : Type v}
    [AddCommGroup D] [Module k D] (g : X → AlgDual k D) :
    Continuous g ↔ ∀ d : D, @Continuous X k _ (discreteFieldTopology k) (fun x ↦ g x d) := by
  let _ : TopologicalSpace k := discreteFieldTopology k
  rw [continuous_induced_rng, continuous_pi_iff]
  rfl

instance instT2SpaceAlgDual (D : Type v) [AddCommGroup D] [Module k D] :
    T2Space (AlgDual k D) where
  t2 f g hne := by
    let _ : TopologicalSpace k := discreteFieldTopology k
    have _ : DiscreteTopology k := discreteTopology_discreteFieldTopology k
    obtain ⟨d, hd⟩ := DFunLike.ne_iff.mp hne
    refine ⟨{ h : AlgDual k D | h d = f d }, { h : AlgDual k D | h d = g d },
      (isOpen_discrete {f d}).preimage (continuous_algDual_apply k d),
      (isOpen_discrete {g d}).preimage (continuous_algDual_apply k d),
      rfl, rfl, Set.disjoint_left.mpr fun h h1 h2 ↦ hd (h1.symm.trans h2)⟩

instance instIsTopologicalAddGroupAlgDual (D : Type v) [AddCommGroup D] [Module k D] :
    IsTopologicalAddGroup (AlgDual k D) where
  continuous_add := by
    let _ : TopologicalSpace k := discreteFieldTopology k
    have _ : DiscreteTopology k := discreteTopology_discreteFieldTopology k
    rw [continuous_algDual_iff]
    intro d
    exact (continuous_algDual_apply k d).fst'.add (continuous_algDual_apply k d).snd'
  continuous_neg := by
    let _ : TopologicalSpace k := discreteFieldTopology k
    have _ : DiscreteTopology k := discreteTopology_discreteFieldTopology k
    rw [continuous_algDual_iff]
    intro d
    exact (continuous_algDual_apply k d).neg

instance instContinuousConstSMulAlgDual (D : Type v) [AddCommGroup D] [Module k D] :
    ContinuousConstSMul k (AlgDual k D) where
  continuous_const_smul c := by
    let _ : TopologicalSpace k := discreteFieldTopology k
    have _ : DiscreteTopology k := discreteTopology_discreteFieldTopology k
    rw [continuous_algDual_iff]
    intro d
    exact continuous_const.mul (continuous_algDual_apply k d)

/-- Dualizing a `k`-linear map `r : D₁ →ₗ[k] D₂` yields a continuous `k`-linear map
`AlgDual k D₂ →ₗ[k] AlgDual k D₁`. -/
@[expose]
def algDualMap {D₁ : Type*} {D₂ : Type*} [AddCommGroup D₁] [Module k D₁]
    [AddCommGroup D₂] [Module k D₂] (r : D₁ →ₗ[k] D₂) :
    AlgDual k D₂ →ₗ[k] AlgDual k D₁ where
  toFun ψ := ⟨ψ.toLinearMap.comp r⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma algDualMap_apply {D₁ : Type*} {D₂ : Type*} [AddCommGroup D₁] [Module k D₁]
    [AddCommGroup D₂] [Module k D₂] (r : D₁ →ₗ[k] D₂) (ψ : AlgDual k D₂) (d : D₁) :
    algDualMap k r ψ d = ψ (r d) := rfl

lemma continuous_algDualMap {D₁ : Type*} {D₂ : Type*} [AddCommGroup D₁] [Module k D₁]
    [AddCommGroup D₂] [Module k D₂] (r : D₁ →ₗ[k] D₂) :
    Continuous (algDualMap k r) := by
  rw [continuous_algDual_iff]
  intro d
  exact continuous_algDual_apply k (r d)

/-- The `k`-vector space of continuous `k`-linear functionals `V →ₗ[k] k` (with discrete `k`). -/
@[expose]
def CtsDual (V : Type v) [AddCommGroup V] [Module k V] [TopologicalSpace V] :
    Submodule k (V →ₗ[k] k) where
  carrier := { φ | @Continuous V k _ (discreteFieldTopology k) φ }
  add_mem' {φ ψ} hφ hψ := by
    let _ : TopologicalSpace k := discreteFieldTopology k
    have _ : DiscreteTopology k := discreteTopology_discreteFieldTopology k
    exact hφ.add hψ
  zero_mem' := by
    let _ : TopologicalSpace k := discreteFieldTopology k
    exact continuous_const
  smul_mem' c {φ} hφ := by
    let _ : TopologicalSpace k := discreteFieldTopology k
    have _ : DiscreteTopology k := discreteTopology_discreteFieldTopology k
    exact continuous_const.mul hφ

/-- Precomposition with a continuous `k`-linear map `q : V →ₗ[k] W` gives the continuous dual map
`CtsDual k W →ₗ[k] CtsDual k V`. -/
@[expose]
def ctsDualMap {V W : Type*} [AddCommGroup V] [Module k V] [TopologicalSpace V]
    [AddCommGroup W] [Module k W] [TopologicalSpace W] (q : V →ₗ[k] W) (hq : Continuous q) :
    CtsDual k W →ₗ[k] CtsDual k V where
  toFun ψ := ⟨ψ.1.comp q, by
    let _ : TopologicalSpace k := discreteFieldTopology k
    exact ψ.2.comp hq⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
lemma ctsDualMap_apply {V W : Type*} [AddCommGroup V] [Module k V] [TopologicalSpace V]
    [AddCommGroup W] [Module k W] [TopologicalSpace W] (q : V →ₗ[k] W) (hq : Continuous q)
    (ψ : CtsDual k W) (v : V) :
    (ctsDualMap k q hq ψ).1 v = ψ.1 (q v) := rfl

lemma ctsDualMap_injective_of_surjective {V W : Type*} [AddCommGroup V] [Module k V]
    [TopologicalSpace V] [AddCommGroup W] [Module k W] [TopologicalSpace W]
    (q : V →ₗ[k] W) (hq : Continuous q) (hsurj : Function.Surjective q) :
    Function.Injective (ctsDualMap k q hq) := by
  intro ψ₁ ψ₂ h
  ext w
  obtain ⟨v, rfl⟩ := hsurj w
  exact DFunLike.congr_fun (congrArg Subtype.val h) v

/-- The canonical evaluation `k`-linear map `V →ₗ[k] AlgDual k (CtsDual k V)`. -/
@[expose]
def evalToBidual (V : Type v) [AddCommGroup V] [Module k V] [TopologicalSpace V] :
    V →ₗ[k] AlgDual k (CtsDual k V) where
  toFun v :=
    ⟨{ toFun := fun φ ↦ φ.1 v
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl }⟩
  map_add' v₁ v₂ := by ext φ; exact map_add φ.1 v₁ v₂
  map_smul' c v := by ext φ; exact map_smul φ.1 c v

@[simp]
lemma evalToBidual_apply (V : Type v) [AddCommGroup V] [Module k V] [TopologicalSpace V]
    (v : V) (φ : CtsDual k V) :
    evalToBidual k V v φ = φ.1 v := rfl

lemma continuous_evalToBidual (V : Type v) [AddCommGroup V] [Module k V] [TopologicalSpace V] :
    Continuous (evalToBidual k V) := by
  rw [continuous_algDual_iff]
  intro φ
  exact φ.2

lemma algDualMap_ctsDualMap_evalToBidual {V W : Type*} [AddCommGroup V] [Module k V]
    [TopologicalSpace V] [AddCommGroup W] [Module k W] [TopologicalSpace W]
    (q : V →ₗ[k] W) (hq : Continuous q) (v : V) :
    algDualMap k (ctsDualMap k q hq) (evalToBidual k V v) = evalToBidual k W (q v) := by
  ext ψ
  rfl

/-- A topological `k`-vector space `V` is **linearly compact** if it is a topological `k`-vector
space for which the canonical evaluation map `V → AlgDual k (CtsDual k V)` into the weak-* dual
of its continuous dual is a homeomorphism. -/
@[expose]
def IsLinearlyCompact (V : Type v) [AddCommGroup V] [Module k V] [TopologicalSpace V] : Prop :=
  IsTopologicalAddGroup V ∧ ContinuousConstSMul k V ∧ IsHomeomorph (evalToBidual k V)

lemma IsLinearlyCompact.t2Space {V : Type v} [AddCommGroup V] [Module k V] [TopologicalSpace V]
    (hV : IsLinearlyCompact k V) : T2Space V :=
  hV.2.2.isEmbedding.t2Space

/-- **Continuous linear section (Lemma 2.1).** Every continuous surjective `k`-linear
map `q : V →ₗ[k] W` between linearly compact `k`-spaces admits a continuous `k`-linear section
`s : W →ₗ[k] V` with `q ∘ s = id`. -/
theorem continuous_linear_section_of_surjective {V : Type u} {W : Type v}
    [AddCommGroup V] [Module k V] [TopologicalSpace V] (hV : IsLinearlyCompact k V)
    [AddCommGroup W] [Module k W] [TopologicalSpace W] (hW : IsLinearlyCompact k W)
    (q : V →ₗ[k] W) (hq : Continuous q) (hsurj : Function.Surjective q) :
    ∃ s : W →ₗ[k] V, Continuous s ∧ ∀ w : W, q (s w) = w := by
  have hinj : Function.Injective (ctsDualMap k q hq) :=
    ctsDualMap_injective_of_surjective k q hq hsurj
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (ctsDualMap k q hq)
    (LinearMap.ker_eq_bot.mpr hinj)
  let eV : V ≃ₜ AlgDual k (CtsDual k V) := hV.2.2.homeomorph
  let eW : W ≃ₜ AlgDual k (CtsDual k W) := hW.2.2.homeomorph
  let eVLin : V ≃ₗ[k] AlgDual k (CtsDual k V) :=
    { evalToBidual k V with
      invFun := eV.symm
      left_inv := eV.left_inv
      right_inv := eV.right_inv }
  let s : W →ₗ[k] V := eVLin.symm.toLinearMap.comp ((algDualMap k r).comp (evalToBidual k W))
  refine ⟨s, eV.symm.continuous.comp ((continuous_algDualMap k r).comp hW.2.2.continuous), ?_⟩
  intro w
  apply hW.2.2.injective
  have h1 : evalToBidual k V (s w) = algDualMap k r (evalToBidual k W w) :=
    eV.apply_symm_apply _
  calc
    evalToBidual k W (q (s w)) = algDualMap k (ctsDualMap k q hq) (evalToBidual k V (s w)) :=
      (algDualMap_ctsDualMap_evalToBidual k q hq (s w)).symm
    _ = algDualMap k (ctsDualMap k q hq) (algDualMap k r (evalToBidual k W w)) := by rw [h1]
    _ = evalToBidual k W w := by
      ext ψ
      have hψ : r (ctsDualMap k q hq ψ) = ψ := LinearMap.congr_fun hr ψ
      change evalToBidual k W w (r (ctsDualMap k q hq ψ)) = evalToBidual k W w ψ
      rw [hψ]

end Duals

section Examples

variable (k : Type u) [Field k]

/-- A `k`-linear functional `Φ : E →ₗ[k] k` whose kernel contains an open neighborhood of `0`
in a topological additive group `E` is continuous into discrete `k`. -/
private lemma continuous_linearMap_of_open_nhds_zero {E : Type v} [AddCommGroup E] [Module k E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] (Φ : E →ₗ[k] k)
    {W : Set E} (hWopen : IsOpen W) (h0W : (0 : E) ∈ W) (hWker : ∀ x ∈ W, Φ x = 0) :
    @Continuous E k _ (discreteFieldTopology k) Φ := by
  let _ : TopologicalSpace k := discreteFieldTopology k
  have _ : DiscreteTopology k := discreteTopology_discreteFieldTopology k
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, nhds_discrete (α := k), Filter.tendsto_pure]
  have hshift : IsOpen ((fun y : E ↦ y - x₀) ⁻¹' W) :=
    hWopen.preimage (continuous_id.sub continuous_const)
  have hx₀ : x₀ ∈ (fun y : E ↦ y - x₀) ⁻¹' W := by simpa using h0W
  refine Filter.mem_of_superset (hshift.mem_nhds hx₀) fun y hy ↦ ?_
  have hdiff : Φ (y - x₀) = 0 := hWker _ hy
  rw [map_sub, sub_eq_zero] at hdiff
  exact hdiff

/-- Every nonzero vector `v` in a `k`-vector space `D` admits a `k`-linear functional
`β : D →ₗ[k] k` with `β v ≠ 0`. -/
private lemma exists_dual_ne_zero {D : Type v} [AddCommGroup D] [Module k D] {v : D} (hv : v ≠ 0) :
    ∃ β : D →ₗ[k] k, β v ≠ 0 := by
  let L : Submodule k D := Submodule.span k {v}
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl L
  let proj : D →ₗ[k] L := Submodule.projectionOnto L W hW
  let coord : L →ₗ[k] k :=
    { toFun := fun x ↦ Classical.choose (Submodule.mem_span_singleton.mp x.2)
      map_add' := fun x y ↦ by
        have hx := Classical.choose_spec (Submodule.mem_span_singleton.mp x.2)
        have hy := Classical.choose_spec (Submodule.mem_span_singleton.mp y.2)
        have hxy := Classical.choose_spec (Submodule.mem_span_singleton.mp (x + y).2)
        have heq : (Classical.choose (Submodule.mem_span_singleton.mp (x + y).2) -
            (Classical.choose (Submodule.mem_span_singleton.mp x.2) +
              Classical.choose (Submodule.mem_span_singleton.mp y.2))) • v = 0 := by
          rw [sub_smul, add_smul, hxy, hx, hy, Submodule.coe_add, sub_self]
        rcases smul_eq_zero.mp heq with h0 | hv0
        · exact sub_eq_zero.mp h0
        · exact absurd hv0 hv
      map_smul' := fun c x ↦ by
        have hx := Classical.choose_spec (Submodule.mem_span_singleton.mp x.2)
        have hcx := Classical.choose_spec (Submodule.mem_span_singleton.mp (c • x).2)
        have heq : (Classical.choose (Submodule.mem_span_singleton.mp (c • x).2) -
            c * Classical.choose (Submodule.mem_span_singleton.mp x.2)) • v = 0 := by
          rw [sub_smul, mul_smul, hcx, hx, SetLike.val_smul, sub_self]
        rcases smul_eq_zero.mp heq with h0 | hv0
        · exact sub_eq_zero.mp h0
        · exact absurd hv0 hv }
  refine ⟨coord.comp proj, ?_⟩
  have hvL : v ∈ L := Submodule.subset_span (Set.mem_singleton v)
  have hpv : proj v = ⟨v, hvL⟩ := Submodule.projectionOnto_apply_left hW ⟨v, hvL⟩
  change coord (proj v) ≠ 0
  rw [hpv]
  intro h0
  have hspec := Classical.choose_spec (Submodule.mem_span_singleton.mp hvL)
  change Classical.choose (Submodule.mem_span_singleton.mp hvL) = 0 at h0
  rw [h0, zero_smul] at hspec
  exact hv hspec.symm

/-- Every continuous linear functional on `AlgDual k D` is evaluation at a unique `d : D`. -/
private lemma existsUnique_eval_of_ctsDual_algDual {D : Type v} [AddCommGroup D] [Module k D]
    (Φ : CtsDual k (AlgDual k D)) :
    ∃! d : D, ∀ α : AlgDual k D, α d = Φ.1 α := by
  classical
  let _ : TopologicalSpace k := discreteFieldTopology k
  have _ : DiscreteTopology k := discreteTopology_discreteFieldTopology k
  have hopen : IsOpen ((Φ.1 : AlgDual k D → k) ⁻¹' {0}) :=
    (isOpen_discrete {0}).preimage Φ.2
  have hmem0 : (0 : AlgDual k D) ∈ (Φ.1 : AlgDual k D → k) ⁻¹' {0} := by simp
  rw [isOpen_induced_iff] at hopen
  obtain ⟨U, hUopen, hUeq⟩ := hopen
  have h0U : (DFunLike.coe (0 : AlgDual k D) : D → k) ∈ U := by
    rw [← Set.mem_preimage, hUeq]; exact hmem0
  rw [isOpen_pi_iff] at hUopen
  obtain ⟨F, V, hV0, hFV⟩ := hUopen _ h0U
  have hker : ∀ α : AlgDual k D, (∀ d ∈ F, α d = 0) → Φ.1 α = 0 := by
    intro α hα
    have hmem : (DFunLike.coe α : D → k) ∈ (F : Set D).pi V := by
      intro d hd
      have h0d : (0 : k) ∈ V d := (hV0 d hd).2
      simpa [hα d hd] using h0d
    have hαU : α ∈ (Φ.1 : AlgDual k D → k) ⁻¹' {0} := by
      rw [← hUeq]; exact hFV hmem
    simpa using hαU
  let resF : AlgDual k D →ₗ[k] (F → k) :=
    { toFun := fun α d ↦ α d.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_le : LinearMap.ker resF ≤ LinearMap.ker Φ.1 := by
    intro α hα
    rw [LinearMap.mem_ker] at hα ⊢
    exact hker α fun d hd ↦ congrFun hα ⟨d, hd⟩
  let q : LinearMap.range resF →ₗ[k] k :=
    (LinearMap.ker resF).liftQ Φ.1 hker_le ∘ₗ (resF.quotKerEquivRange).symm.toLinearMap
  obtain ⟨qExt, hqExt⟩ := q.exists_extend
  let d₀ : D := ∑ d : F, qExt (Pi.single d 1) • d.1
  have h_eval_formula : ∀ α : AlgDual k D, α d₀ = Φ.1 α := by
    intro α
    have hα_sum : qExt (resF α) = ∑ d : F, α d.1 * qExt (Pi.single d 1) := by
      have hvec : resF α = ∑ d : F, α d.1 • Pi.single d (1 : k) := by
        ext x
        simp [Finset.sum_apply, Pi.single_apply, resF]
      conv_lhs => rw [hvec]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    have hq_res : qExt (resF α) = Φ.1 α := by
      have h1 : qExt (resF.range.subtype (resF.rangeRestrict α)) =
          q (resF.rangeRestrict α) := LinearMap.congr_fun hqExt (resF.rangeRestrict α)
      have h2 : resF.quotKerEquivRange.symm (resF.rangeRestrict α) =
          Submodule.Quotient.mk α :=
        resF.quotKerEquivRange.symm_apply_apply (Submodule.Quotient.mk α)
      change qExt (resF α) = Φ.1 α
      rw [show resF α = resF.range.subtype (resF.rangeRestrict α) from rfl, h1]
      change (LinearMap.ker resF).liftQ Φ.1 hker_le
        (resF.quotKerEquivRange.symm (resF.rangeRestrict α)) = Φ.1 α
      rw [h2, Submodule.liftQ_apply]
    simp only [d₀, map_sum, map_smul, smul_eq_mul]
    rw [← hq_res, hα_sum]
    refine Finset.sum_congr rfl fun d _ ↦ mul_comm _ _
  refine ⟨d₀, h_eval_formula, fun d₁ hd₁ ↦ ?_⟩
  by_contra hne
  obtain ⟨β, hβ⟩ := exists_dual_ne_zero k (sub_ne_zero.mpr hne)
  apply hβ
  rw [map_sub]
  change (⟨β⟩ : AlgDual k D) d₁ - (⟨β⟩ : AlgDual k D) d₀ = 0
  rw [hd₁ ⟨β⟩, h_eval_formula ⟨β⟩, sub_self]

/-- Full algebraic duals of discrete `k`-vector spaces are linearly compact. -/
theorem isLinearlyCompact_algDual (D : Type v) [AddCommGroup D] [Module k D] :
    IsLinearlyCompact k (AlgDual k D) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  let ev (d : D) : CtsDual k (AlgDual k D) :=
    ⟨{ toFun := fun f ↦ f d
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl }, continuous_algDual_apply k d⟩
  let invFun : AlgDual k (CtsDual k (AlgDual k D)) → AlgDual k D := fun Ψ ↦
    ⟨{ toFun := fun d ↦ Ψ (ev d)
       map_add' := fun d₁ d₂ ↦ by
         have heq : ev (d₁ + d₂) = ev d₁ + ev d₂ := by
           ext α; exact map_add α d₁ d₂
         rw [heq, map_add]
       map_smul' := fun c d ↦ by
         have heq : ev (c • d) = c • ev d := by
           ext α; exact map_smul α c d
         rw [heq, map_smul, RingHom.id_apply] }⟩
  have hleft : Function.LeftInverse invFun (evalToBidual k (AlgDual k D)) := by
    intro α; ext d; rfl
  have hright : Function.RightInverse invFun (evalToBidual k (AlgDual k D)) := by
    intro Ψ
    ext Φ
    obtain ⟨d, hd, _⟩ := existsUnique_eval_of_ctsDual_algDual k Φ
    calc
      evalToBidual k (AlgDual k D) (invFun Ψ) Φ = Φ.1 (invFun Ψ) := rfl
      _ = invFun Ψ d := (hd (invFun Ψ)).symm
      _ = Ψ (ev d) := rfl
      _ = Ψ Φ := by
        congr 1
        ext α
        exact hd α
  have hcont_inv : Continuous invFun := by
    rw [continuous_algDual_iff]
    intro d
    exact continuous_algDual_apply k (ev d)
  let homeo : AlgDual k D ≃ₜ AlgDual k (CtsDual k (AlgDual k D)) :=
    { toFun := evalToBidual k (AlgDual k D)
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      continuous_toFun := continuous_evalToBidual k (AlgDual k D)
      continuous_invFun := hcont_inv }
  exact homeo.isHomeomorph

/-- Transport linear compactness across a topological `k`-linear isomorphism. -/
private lemma isLinearlyCompact_of_linearHomeomorph {V W : Type*} [AddCommGroup V] [Module k V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousConstSMul k V]
    [AddCommGroup W] [Module k W] [TopologicalSpace W]
    (hW : IsLinearlyCompact k W) (e : V ≃ₗ[k] W) (he : V ≃ₜ W)
    (he_coe : (he : V → W) = e) :
    IsLinearlyCompact k V := by
  let eDual : CtsDual k W ≃ₗ[k] CtsDual k V :=
    { toFun := ctsDualMap k e.toLinearMap (he_coe ▸ he.continuous)
      invFun := ctsDualMap k e.symm.toLinearMap (by
        have hsymm : (e.symm.toLinearMap : W → V) = he.symm := by
          ext w
          exact he.injective ((he_coe ▸ e.apply_symm_apply w).trans (he.apply_symm_apply w).symm)
        rw [hsymm]
        exact he.symm.continuous)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun φ ↦ by ext w; exact congrArg φ.1 (e.apply_symm_apply w)
      right_inv := fun ψ ↦ by ext v; exact congrArg ψ.1 (e.symm_apply_apply v) }
  have hcomp : evalToBidual k V =
      algDualMap k eDual.symm.toLinearMap ∘ evalToBidual k W ∘ e := by
    ext v ψ
    exact congrArg ψ.1 (e.symm_apply_apply v).symm
  let homeoDual : AlgDual k (CtsDual k W) ≃ₜ AlgDual k (CtsDual k V) :=
    { toFun := algDualMap k eDual.symm.toLinearMap
      invFun := algDualMap k eDual.toLinearMap
      left_inv := fun α ↦ by ext φ; exact congrArg α (eDual.symm_apply_apply φ)
      right_inv := fun β ↦ by ext ψ; exact congrArg β (eDual.apply_symm_apply ψ)
      continuous_toFun := continuous_algDualMap k eDual.symm.toLinearMap
      continuous_invFun := continuous_algDualMap k eDual.toLinearMap }
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [hcomp]
  exact homeoDual.isHomeomorph.comp (hW.2.2.comp (he_coe ▸ he.isHomeomorph))

/-- Arbitrary Cartesian powers `S → k` equipped with the product topology (over discrete `k`)
are linearly compact. -/
theorem isLinearlyCompact_pi_field (S : Type v) :
    @IsLinearlyCompact k _ (S → k) _ _
      (@Pi.topologicalSpace S (fun _ ↦ k) (fun _ ↦ discreteFieldTopology k)) := by
  classical
  let _ : TopologicalSpace k := discreteFieldTopology k
  have _ : DiscreteTopology k := discreteTopology_discreteFieldTopology k
  let _ : TopologicalSpace (S → k) :=
    @Pi.topologicalSpace S (fun _ ↦ k) (fun _ ↦ discreteFieldTopology k)
  let e : (S → k) ≃ₗ[k] AlgDual k (S →₀ k) :=
    (Finsupp.llift k k k S).trans
      { toFun := AlgDual.mk
        invFun := AlgDual.toLinearMap
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have he_cont : Continuous e := by
    rw [continuous_algDual_iff]
    intro μ
    have heq : (fun x : S → k ↦ e x μ) = fun x : S → k ↦ ∑ s ∈ μ.support, μ s * x s := by
      ext x
      simp [e, Finsupp.llift_apply, Finsupp.sum]
    rw [heq]
    induction μ.support using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_const.mul (continuous_apply a)).add ih
  have he_symm_cont : Continuous e.symm := by
    rw [continuous_pi_iff]
    intro s
    have heq : (fun a : AlgDual k (S →₀ k) ↦ e.symm a s) =
        fun a : AlgDual k (S →₀ k) ↦ a (Finsupp.single s (1 : k)) := by
      ext a
      simp [e]
      rfl
    rw [heq]
    exact continuous_algDual_apply k (Finsupp.single s (1 : k))
  let homeoE : (S → k) ≃ₜ AlgDual k (S →₀ k) :=
    { toEquiv := e.toEquiv
      continuous_toFun := he_cont
      continuous_invFun := he_symm_cont }
  have _ : IsTopologicalAddGroup (S → k) :=
    { continuous_add := by
        rw [continuous_pi_iff]
        intro s
        exact (continuous_apply s).fst'.add (continuous_apply s).snd'
      continuous_neg := by
        rw [continuous_pi_iff]
        intro s
        exact (continuous_apply s).neg }
  have _ : ContinuousConstSMul k (S → k) :=
    { continuous_const_smul := fun c ↦ by
        rw [continuous_pi_iff]
        intro s
        exact continuous_const.mul (continuous_apply s) }
  exact isLinearlyCompact_of_linearHomeomorph k (isLinearlyCompact_algDual k (S →₀ k)) e homeoE rfl

/-- Closed `k`-subspaces of linearly compact spaces are linearly compact. -/
theorem isLinearlyCompact_of_isClosed_submodule {E : Type v} [AddCommGroup E] [Module k E]
    [TopologicalSpace E] (hE : IsLinearlyCompact k E)
    (L : Submodule k E) (hL : IsClosed (L : Set E)) :
    IsLinearlyCompact k L := by
  let _ : TopologicalSpace k := discreteFieldTopology k
  have _ : DiscreteTopology k := discreteTopology_discreteFieldTopology k
  have _ : IsTopologicalAddGroup E := hE.1
  have _ : ContinuousConstSMul k E := hE.2.1
  let eE : E ≃ₜ AlgDual k (CtsDual k E) := hE.2.2.homeomorph
  let res : CtsDual k E →ₗ[k] CtsDual k L :=
    ctsDualMap k L.subtype continuous_subtype_val
  have hres_surj : Function.Surjective res := by
    intro ψ
    have hopen : IsOpen ((ψ.1 : L → k) ⁻¹' {0}) := (isOpen_discrete {0}).preimage ψ.2
    rw [isOpen_induced_iff] at hopen
    obtain ⟨U, hUopen, hUeq⟩ := hopen
    have h0U : (0 : E) ∈ U := by
      have : (0 : L) ∈ (ψ.1 : L → k) ⁻¹' {0} := by simp
      rwa [← hUeq] at this
    have he0 : eE 0 = 0 := by ext φ; exact map_zero φ.1
    have hU' : IsOpen (eE.symm ⁻¹' U) := hUopen.preimage eE.symm.continuous
    have h0U' : (0 : AlgDual k (CtsDual k E)) ∈ eE.symm ⁻¹' U := by
      rw [Set.mem_preimage, ← he0, eE.symm_apply_apply]; exact h0U
    rw [isOpen_induced_iff] at hU'
    obtain ⟨V, hVopen, hVeq⟩ := hU'
    have h0V : (0 : CtsDual k E → k) ∈ V := by
      change (DFunLike.coe (0 : AlgDual k (CtsDual k E)) : CtsDual k E → k) ∈ V
      rw [← Set.mem_preimage, hVeq]
      exact h0U'
    rw [isOpen_pi_iff] at hVopen
    obtain ⟨F, P, hP0, hFP⟩ := hVopen _ h0V
    let W : Submodule k E := ⨅ φ ∈ F, LinearMap.ker φ.1
    have hWL : ∀ x : L, x.1 ∈ W → ψ.1 x = 0 := by
      intro x hxW
      have hmemP : (DFunLike.coe (eE x.1) : CtsDual k E → k) ∈
          (F : Set (CtsDual k E)).pi P := by
        intro φ hφ
        have hφ0 : φ.1 x.1 = 0 :=
          LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hxW φ) hφ)
        have h0P : (0 : k) ∈ P φ := (hP0 φ hφ).2
        simpa [eE, hφ0] using h0P
      have hxU : x.1 ∈ U := by
        have : eE x.1 ∈ eE.symm ⁻¹' U := by rw [← hVeq]; exact hFP hmemP
        rwa [Set.mem_preimage, eE.symm_apply_apply] at this
      have hxker : x ∈ (ψ.1 : L → k) ⁻¹' {0} := by
        rw [← hUeq]; exact hxU
      simpa using hxker
    let g₀ : (L ⧸ Submodule.comap L.subtype W) →ₗ[k] k :=
      Submodule.liftQ _ ψ.1 fun y hy ↦ hWL y hy
    let emb : (L ⧸ Submodule.comap L.subtype W) →ₗ[k] (E ⧸ W) :=
      Submodule.mapQ _ _ L.subtype le_rfl
    have hemb_inj : Function.Injective emb := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ]
      ext ⟨y, hy⟩
      simp
    obtain ⟨rW, hrW⟩ := LinearMap.exists_leftInverse_of_injective emb
      (LinearMap.ker_eq_bot.mpr hemb_inj)
    let Φ : E →ₗ[k] k := g₀.comp (rW.comp W.mkQ)
    have hΦ_cont : @Continuous E k _ (discreteFieldTopology k) Φ := by
      have hW_open : IsOpen (W : Set E) := by
        have hW_eq : (W : Set E) = ⋂ φ ∈ F, (φ.1 : E → k) ⁻¹' {0} := by
          ext x; simp [W]
        rw [hW_eq]
        exact F.finite_toSet.isOpen_biInter fun φ _ ↦ (isOpen_discrete {0}).preimage φ.2
      exact continuous_linearMap_of_open_nhds_zero k Φ hW_open W.zero_mem fun x hx ↦ by
        have hmk : W.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hx
        change g₀ (rW (W.mkQ x)) = 0
        rw [hmk, map_zero, map_zero]
    refine ⟨⟨Φ, hΦ_cont⟩, ?_⟩
    ext ⟨y, hy⟩
    have h1 : emb (Submodule.Quotient.mk ⟨y, hy⟩) = W.mkQ y := rfl
    change g₀ (rW (W.mkQ y)) = ψ.1 ⟨y, hy⟩
    rw [← h1]
    have h2 : rW (emb (Submodule.Quotient.mk ⟨y, hy⟩)) = Submodule.Quotient.mk ⟨y, hy⟩ :=
      LinearMap.congr_fun hrW _
    rw [h2]
    rfl
  have hsep : ∀ x : E, (∀ φ : CtsDual k E, (∀ y : L, φ.1 y.1 = 0) → φ.1 x = 0) → x ∈ L := by
    intro x hx
    by_contra hxL
    have hopen : IsOpen ((L : Set E)ᶜ) := hL.isOpen_compl
    let shift : E → E := fun z ↦ x + z
    have hcont_shift : Continuous shift := continuous_const.add continuous_id
    have hU : IsOpen (shift ⁻¹' (L : Set E)ᶜ) := hopen.preimage hcont_shift
    have h0U : (0 : E) ∈ shift ⁻¹' (L : Set E)ᶜ := by simpa [shift] using hxL
    have hU' : IsOpen (eE.symm ⁻¹' (shift ⁻¹' (L : Set E)ᶜ)) := hU.preimage eE.symm.continuous
    have he0 : eE 0 = 0 := by ext φ; exact map_zero φ.1
    have h0U' : (0 : AlgDual k (CtsDual k E)) ∈ eE.symm ⁻¹' (shift ⁻¹' (L : Set E)ᶜ) := by
      rw [Set.mem_preimage, ← he0, eE.symm_apply_apply]; exact h0U
    rw [isOpen_induced_iff] at hU'
    obtain ⟨V, hVopen, hVeq⟩ := hU'
    have h0V : (0 : CtsDual k E → k) ∈ V := by
      change (DFunLike.coe (0 : AlgDual k (CtsDual k E)) : CtsDual k E → k) ∈ V
      rw [← Set.mem_preimage, hVeq]
      exact h0U'
    rw [isOpen_pi_iff] at hVopen
    obtain ⟨F, P, hP0, hFP⟩ := hVopen _ h0V
    let W : Submodule k E := ⨅ φ ∈ F, LinearMap.ker φ.1
    have hxLW : x ∉ L ⊔ W := by
      intro hxLW
      rw [Submodule.mem_sup] at hxLW
      obtain ⟨y, hyL, w, hwW, hywx⟩ := hxLW
      have hmemP : (DFunLike.coe (eE (-w)) : CtsDual k E → k) ∈
          (F : Set (CtsDual k E)).pi P := by
        intro φ hφ
        have hφ0 : φ.1 (-w) = 0 := by
          rw [map_neg, LinearMap.mem_ker.mp
            ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hwW φ) hφ), neg_zero]
        have h0P : (0 : k) ∈ P φ := (hP0 φ hφ).2
        have heq : (DFunLike.coe (eE (-w)) : CtsDual k E → k) φ = 0 := hφ0
        rw [heq]
        exact h0P
      have hwU : -w ∈ shift ⁻¹' (L : Set E)ᶜ := by
        have : eE (-w) ∈ eE.symm ⁻¹' (shift ⁻¹' (L : Set E)ᶜ) := by rw [← hVeq]; exact hFP hmemP
        rwa [Set.mem_preimage, eE.symm_apply_apply] at this
      have hxy : x + (-w) = y := by rw [← hywx]; abel
      rw [Set.mem_preimage, show shift (-w) = y from hxy] at hwU
      exact hwU hyL
    let qLW := (L ⊔ W).mkQ
    have hqx : qLW x ≠ 0 := by
      intro h0
      exact hxLW ((Submodule.Quotient.mk_eq_zero (L ⊔ W)).mp h0)
    obtain ⟨g, hg⟩ := exists_dual_ne_zero k hqx
    let Φ : E →ₗ[k] k := g.comp qLW
    have hΦ_cont : @Continuous E k _ (discreteFieldTopology k) Φ := by
      have hW_open : IsOpen (W : Set E) := by
        have hW_eq : (W : Set E) = ⋂ φ ∈ F, (φ.1 : E → k) ⁻¹' {0} := by
          ext z; simp [W]
        rw [hW_eq]
        exact F.finite_toSet.isOpen_biInter fun φ _ ↦ (isOpen_discrete {0}).preimage φ.2
      exact continuous_linearMap_of_open_nhds_zero k Φ hW_open W.zero_mem fun z hz ↦ by
        have hmk : qLW z = 0 :=
          (Submodule.Quotient.mk_eq_zero (L ⊔ W)).mpr (Submodule.mem_sup_right hz)
        change g (qLW z) = 0
        rw [hmk, map_zero]
    apply hg
    refine hx ⟨Φ, hΦ_cont⟩ fun y ↦ ?_
    have hmk : qLW y.1 = 0 :=
      (Submodule.Quotient.mk_eq_zero (L ⊔ W)).mpr (Submodule.mem_sup_left y.2)
    change g (qLW y.1) = 0
    rw [hmk, map_zero]
  let invFun : AlgDual k (CtsDual k L) → L := fun Ψ ↦
    let x := eE.symm (algDualMap k res Ψ)
    ⟨x, hsep x fun φ hφ ↦ by
      have hres0 : res φ = 0 := by ext y; exact hφ y
      have hx_apply : eE x φ = algDualMap k res Ψ φ :=
        DFunLike.congr_fun (eE.apply_symm_apply (algDualMap k res Ψ)) φ
      change eE x φ = 0
      rw [hx_apply, algDualMap_apply, hres0, map_zero]⟩
  have hleft : Function.LeftInverse invFun (evalToBidual k L) := by
    intro y
    apply Subtype.ext
    have h1 : algDualMap k res (evalToBidual k L y) = evalToBidual k E y.1 := by
      ext φ; rfl
    change eE.symm (algDualMap k res (evalToBidual k L y)) = y.1
    rw [h1]
    exact eE.left_inv y.1
  have hright : Function.RightInverse invFun (evalToBidual k L) := by
    intro Ψ
    ext ψ
    obtain ⟨φ, rfl⟩ := hres_surj ψ
    exact DFunLike.congr_fun (eE.apply_symm_apply (algDualMap k res Ψ)) φ
  have hcont_inv : Continuous invFun :=
    Continuous.subtype_mk (eE.symm.continuous.comp (continuous_algDualMap k res)) _
  let homeoL : L ≃ₜ AlgDual k (CtsDual k L) :=
    { toFun := evalToBidual k L
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      continuous_toFun := continuous_evalToBidual k L
      continuous_invFun := hcont_inv }
  exact ⟨inferInstance, inferInstance, homeoL.isHomeomorph⟩

/-- Any finite-dimensional `k`-vector space with the discrete topology is linearly compact. -/
theorem isLinearlyCompact_finiteDimensional (V : Type v) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] :
    @IsLinearlyCompact k _ V _ _ ⊥ := by
  let _ : TopologicalSpace V := ⊥
  let _ : TopologicalSpace k := discreteFieldTopology k
  have _ : DiscreteTopology V := ⟨rfl⟩
  have _ : DiscreteTopology k := discreteTopology_discreteFieldTopology k
  let ι := Module.Free.ChooseBasisIndex k V
  let b := Module.Free.chooseBasis k V
  have _ : Fintype ι := Module.Free.ChooseBasisIndex.fintype k V
  let _ : TopologicalSpace (ι → k) :=
    @Pi.topologicalSpace ι (fun _ ↦ k) (fun _ ↦ discreteFieldTopology k)
  let e : V ≃ₗ[k] (ι → k) := b.equivFun
  let homeoE : V ≃ₜ (ι → k) :=
    { toEquiv := e.toEquiv
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  have _ : IsTopologicalAddGroup V := {}
  have _ : ContinuousConstSMul k V := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  exact isLinearlyCompact_of_linearHomeomorph k (isLinearlyCompact_pi_field k ι) e homeoE rfl

/-- An arbitrary product of discrete finite-dimensional `k`-vector spaces is linearly compact. -/
theorem isLinearlyCompact_pi_finiteDimensional {ι : Type*} (V : ι → Type v)
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)] :
    @IsLinearlyCompact k _ (∀ i, V i) _ _
      (@Pi.topologicalSpace ι V (fun _ ↦ ⊥)) := by
  classical
  let _ : TopologicalSpace k := discreteFieldTopology k
  have _ : DiscreteTopology k := discreteTopology_discreteFieldTopology k
  let instTopV : ∀ i, TopologicalSpace (V i) := fun _ ↦ ⊥
  have _ : ∀ i, DiscreteTopology (V i) := fun _ ↦ ⟨rfl⟩
  let _ : TopologicalSpace (∀ i, V i) := @Pi.topologicalSpace ι V instTopV
  let b : ∀ i, Module.Basis (Module.Free.ChooseBasisIndex k (V i)) k (V i) :=
    fun i ↦ Module.Free.chooseBasis k (V i)
  have : ∀ i, Fintype (Module.Free.ChooseBasisIndex k (V i)) :=
    fun i ↦ Module.Free.ChooseBasisIndex.fintype k (V i)
  let S := Σ i : ι, Module.Free.ChooseBasisIndex k (V i)
  let e : (∀ i, V i) ≃ₗ[k] (S → k) :=
    { toFun := fun x ⟨i, j⟩ ↦ (b i).repr (x i) j
      invFun := fun f i ↦ (b i).repr.symm (Finsupp.equivFunOnFinite.symm fun j ↦ f ⟨i, j⟩)
      map_add' := fun x y ↦ by ext ⟨i, j⟩; simp
      map_smul' := fun c x ↦ by ext ⟨i, j⟩; simp
      left_inv := fun x ↦ by
        ext i
        have h : (Finsupp.equivFunOnFinite.symm fun j ↦ (b i).repr (x i) j) = (b i).repr (x i) := by
          ext j; rfl
        change (b i).repr.symm (Finsupp.equivFunOnFinite.symm fun j ↦ (b i).repr (x i) j) = x i
        rw [h, LinearEquiv.symm_apply_apply]
      right_inv := fun f ↦ by ext ⟨i, j⟩; simp }
  have he_cont : Continuous e := by
    rw [continuous_pi_iff]
    rintro ⟨i, j⟩
    exact Continuous.comp (g := fun v : V i ↦ (b i).repr v j)
      continuous_of_discreteTopology (continuous_apply i)
  have he_symm_cont : Continuous e.symm := by
    rw [continuous_pi_iff]
    intro i
    have hcoord : Continuous (fun f : S → k ↦ fun j : Module.Free.ChooseBasisIndex k (V i) ↦
        f (⟨i, j⟩ : S)) := continuous_pi fun j ↦ continuous_apply (⟨i, j⟩ : S)
    exact Continuous.comp
      (g := fun g : Module.Free.ChooseBasisIndex k (V i) → k ↦
        (b i).repr.symm (Finsupp.equivFunOnFinite.symm g))
      continuous_of_discreteTopology hcoord
  let homeoE : (∀ i, V i) ≃ₜ (S → k) :=
    { toEquiv := e.toEquiv
      continuous_toFun := he_cont
      continuous_invFun := he_symm_cont }
  have _ : IsTopologicalAddGroup (∀ i, V i) :=
    { continuous_add := by
        rw [continuous_pi_iff]
        intro i
        exact (continuous_apply i).fst'.add (continuous_apply i).snd'
      continuous_neg := by
        rw [continuous_pi_iff]
        intro i
        exact (continuous_apply i).neg }
  have _ : ContinuousConstSMul k (∀ i, V i) :=
    { continuous_const_smul := fun c ↦ by
        rw [continuous_pi_iff]
        intro i
        exact Continuous.comp (g := fun v : V i ↦ c • v)
          continuous_of_discreteTopology (continuous_apply i) }
  exact isLinearlyCompact_of_linearHomeomorph k (isLinearlyCompact_pi_field k S) e homeoE rfl

/-- The image of a continuous `k`-linear map between linearly compact `k`-spaces is closed
(Proposition 3.1). -/
theorem isClosed_range_of_isLinearlyCompact {V : Type u} {W : Type v}
    [AddCommGroup V] [Module k V] [TopologicalSpace V] (hV : IsLinearlyCompact k V)
    [AddCommGroup W] [Module k W] [TopologicalSpace W] (hW : IsLinearlyCompact k W)
    (q : V →ₗ[k] W) (hq : Continuous q) :
    IsClosed (Set.range q) := by
  let _ : TopologicalSpace k := discreteFieldTopology k
  have _ : DiscreteTopology k := discreteTopology_discreteFieldTopology k
  let eV : V ≃ₜ AlgDual k (CtsDual k V) := hV.2.2.homeomorph
  let eW : W ≃ₜ AlgDual k (CtsDual k W) := hW.2.2.homeomorph
  have hrange_eq : Set.range q =
      ⋂ ψ ∈ LinearMap.ker (ctsDualMap k q hq), (ψ.1 : W → k) ⁻¹' {0} := by
    ext w
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      LinearMap.mem_ker]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, rfl⟩ ψ hψ
      exact DFunLike.congr_fun (congrArg Subtype.val hψ) v
    · intro hw
      have hwell : ∀ ψ₁ ψ₂ : CtsDual k W,
          ctsDualMap k q hq ψ₁ = ctsDualMap k q hq ψ₂ → ψ₁.1 w = ψ₂.1 w := by
        intro ψ₁ ψ₂ heq
        have hdiff : ctsDualMap k q hq (ψ₁ - ψ₂) = 0 := by rw [map_sub, heq, sub_self]
        exact sub_eq_zero.mp (hw (ψ₁ - ψ₂) hdiff)
      let mkR (ψ : CtsDual k W) : LinearMap.range (ctsDualMap k q hq) :=
        ⟨ctsDualMap k q hq ψ, ⟨ψ, rfl⟩⟩
      let f₀ : LinearMap.range (ctsDualMap k q hq) →ₗ[k] k :=
        { toFun := fun x ↦ x.2.choose.1 w
          map_add' := fun ⟨_, ψ₁, rfl⟩ ⟨_, ψ₂, rfl⟩ ↦ by
            have h1 : ∀ ψ : CtsDual k W, (mkR ψ).2.choose.1 w = ψ.1 w :=
              fun ψ ↦ hwell _ ψ (mkR ψ).2.choose_spec
            change (mkR (ψ₁ + ψ₂)).2.choose.1 w = (mkR ψ₁).2.choose.1 w + (mkR ψ₂).2.choose.1 w
            rw [h1 (ψ₁ + ψ₂), h1 ψ₁, h1 ψ₂]
            rfl
          map_smul' := fun c ⟨_, ψ, rfl⟩ ↦ by
            have h1 : ∀ ψ : CtsDual k W, (mkR ψ).2.choose.1 w = ψ.1 w :=
              fun ψ ↦ hwell _ ψ (mkR ψ).2.choose_spec
            change (mkR (c • ψ)).2.choose.1 w = (RingHom.id k) c • (mkR ψ).2.choose.1 w
            rw [h1 (c • ψ), h1 ψ]
            rfl }
      obtain ⟨α, hα⟩ := f₀.exists_extend
      refine ⟨eV.symm ⟨α⟩, ?_⟩
      apply hW.2.2.injective
      ext ψ
      have hψ_eval : evalToBidual k W (q (eV.symm ⟨α⟩)) ψ =
          evalToBidual k V (eV.symm ⟨α⟩) (ctsDualMap k q hq ψ) := rfl
      have hα_apply : evalToBidual k V (eV.symm ⟨α⟩) (ctsDualMap k q hq ψ) =
          α (ctsDualMap k q hq ψ) :=
        DFunLike.congr_fun (eV.apply_symm_apply ⟨α⟩) (ctsDualMap k q hq ψ)
      change evalToBidual k W (q (eV.symm ⟨α⟩)) ψ = evalToBidual k W w ψ
      rw [hψ_eval, hα_apply]
      have hExt := LinearMap.congr_fun hα (mkR ψ)
      have h1 : f₀ (mkR ψ) = ψ.1 w := hwell _ ψ (mkR ψ).2.choose_spec
      exact hExt.trans h1
  rw [hrange_eq]
  exact isClosed_biInter fun ψ _ ↦ (isClosed_discrete {0}).preimage ψ.2

end Examples

end Papers.arxiv_2609_21513
