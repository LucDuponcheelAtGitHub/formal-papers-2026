module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrey Mikhovich, "Continuous Comparison of Free Simplicial Prounipotent and Pro-p Resolutions",
arXiv:2609.21513 (v2), https://arxiv.org/abs/2609.21513. Original paper copyright (c) 2026 Andrey
Mikhovich, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Algebra.Group.Basic
public import Papers.arxiv_2609_21513.CompletedFreeLie

/-!
# Category of Prounipotent Groups, Limits, and Coproducts

This module formalizes the category `ProunipotentGrpCat k` of prounipotent groups over a field `k`
of characteristic zero, modeled via pronilpotent topological `k`-Lie algebras
`IsPronilpotentLieAlg k 𝔲` and the Baker--Campbell--Hausdorff exponential functor
`ProunipotentExp k`, together with its terminal/initial object, finite indexed products, closed
Lie-subalgebra equalizers, and inverse-limit pronilpotent Lie coproducts (`FreeLieCoprod` completed
over admissible open-pullback finite-dimensional nilpotent quotients).

## Main definitions

* `Papers.arxiv_2609_21513.ProunipotentGrpCat` and
  `Papers.arxiv_2609_21513.ProunipotentGrpCat.forgetGrp`: category of prounipotent groups over `k`
  and underlying group functor `U ↦ \exp(\mathfrak u)`.
* `Papers.arxiv_2609_21513.prounipotentTerminalObj`,
  `Papers.arxiv_2609_21513.prounipotentFinProdObj`, and
  `Papers.arxiv_2609_21513.prounipotentEqualizerObj`: finite limits in `ProunipotentGrpCat k`.
* `Papers.arxiv_2609_21513.FreeLieCoprod`, `Papers.arxiv_2609_21513.AdmissibleLieQuot`,
  `Papers.arxiv_2609_21513.RelPronilpotentLimit`,
  `Papers.arxiv_2609_21513.prounipotentCoprodObj`, and
  `Papers.arxiv_2609_21513.prounipotentFinCoprodObj`: binary and finite indexed coproducts in
  `ProunipotentGrpCat k`.

## Main results

* `Papers.arxiv_2609_21513.isPronilpotentLieAlg_pi`: finite indexed products of pronilpotent
  `k`-Lie algebras are pronilpotent.
* `Papers.arxiv_2609_21513.isPronilpotentLieAlg_of_isClosed_lieSubalgebra`: closed `k`-Lie
  subalgebras of pronilpotent `k`-Lie algebras are pronilpotent.
* `Papers.arxiv_2609_21513.isPronilpotentLieAlg_relPronilpotentLimit`: relative inverse-limit
  completions of Lie coproducts are pronilpotent.

## Source correspondence

* `Continuous_Comparison_revised4.tex` (`arXiv:2609.21513v2`):
  - Section 1 (`\mathcal{C}` in characteristic zero, products, kernels, coproducts):
    `ProunipotentGrpCat`, `ProunipotentGrpCat.forgetGrp`, `prounipotentFinProdObj`,
    `prounipotentEqualizerObj`, `prounipotentCoprodObj`, `prounipotentFinCoprodObj`.
-/

public section

namespace Papers.arxiv_2609_21513

open CategoryTheory

universe u v w

/-! ### Category of prounipotent groups over a field of characteristic zero -/

section ProunipotentCategory

noncomputable section

/-- The category of prounipotent groups over a field `k` of characteristic zero, modeled via
pronilpotent topological `k`-Lie algebras `IsPronilpotentLieAlg k 𝔲` and continuous `k`-Lie
homomorphisms. -/
@[pp_with_univ]
structure ProunipotentGrpCat (k : Type u) [Field k] : Type (u + 1) where
  /-- The underlying pronilpotent `k`-Lie algebra. -/
  lie : Type u
  /-- Lie ring structure on `lie`. -/
  [lieRing : LieRing lie]
  /-- `k`-Lie algebra structure on `lie`. -/
  [lieAlgebra : LieAlgebra k lie]
  /-- Topology on `lie`. -/
  [topologicalSpace : TopologicalSpace lie]
  /-- Pronilpotency of `lie`. -/
  isPronilpotent : IsPronilpotentLieAlg k lie

attribute [scoped instance] ProunipotentGrpCat.lieRing ProunipotentGrpCat.lieAlgebra
  ProunipotentGrpCat.topologicalSpace

/-- Construct an object of `ProunipotentGrpCat.{u} k` from a pronilpotent `k`-Lie algebra. -/
@[expose]
def ProunipotentGrpCat.of (k : Type u) [Field k] (𝔲 : Type u) [LieRing 𝔲] [LieAlgebra k 𝔲]
    [TopologicalSpace 𝔲] (h𝔲 : IsPronilpotentLieAlg k 𝔲) : ProunipotentGrpCat.{u} k :=
  ⟨𝔲, h𝔲⟩

instance (k : Type u) [Field k] : Category (ProunipotentGrpCat.{u} k) where
  Hom U V := { f : U.lie →ₗ⁅k⁆ V.lie // Continuous f }
  id _ := ⟨LieHom.id, continuous_id⟩
  comp f g := ⟨g.1.comp f.1, g.2.comp f.2⟩

/-- Two morphisms in `ProunipotentGrpCat k` with the same underlying Lie map are equal. -/
theorem ProunipotentGrpCat.hom_ext {k : Type u} [Field k] {U V : ProunipotentGrpCat.{u} k}
    {f g : U ⟶ V} (h : ∀ x : U.lie, f.1 x = g.1 x) : f = g :=
  Subtype.ext (LieHom.ext h)

/-- The underlying group functor `ProunipotentGrpCat.{u} k ⥤ GrpCat.{u}` mapping a pronilpotent
Lie algebra `𝔲` to its Baker--Campbell--Hausdorff group `ProunipotentExp k 𝔲`. -/
@[expose]
def ProunipotentGrpCat.forgetGrp (k : Type u) [Field k] [CharZero k] :
    ProunipotentGrpCat.{u} k ⥤ GrpCat.{u} where
  obj U := GrpCat.of (ProunipotentExp k U.lie)
  map f := GrpCat.ofHom (ProunipotentExp.map f.1 f.2)
  map_id U := by
    apply GrpCat.hom_ext
    refine MonoidHom.ext fun g ↦ Subtype.ext (funext fun K ↦ ?_)
    exact g.2 (ProunipotentExp.pullbackIdeal (LieHom.id : U.lie →ₗ⁅k⁆ U.lie) continuous_id K)
      K le_rfl
  map_comp {U V W} f g := by
    apply GrpCat.hom_ext
    refine MonoidHom.ext fun x ↦ Subtype.ext (funext fun K ↦ TauCeti.NilpotentBCHGroup.ext ?_)
    rw [GrpCat.comp_apply, GrpCat.ofHom_apply, GrpCat.ofHom_apply, GrpCat.ofHom_apply,
      ProunipotentExp.map_apply, ProunipotentExp.map_apply, ProunipotentExp.map_apply,
      log_nilpotentQuotBCHMap, log_nilpotentQuotBCHMap, log_nilpotentQuotBCHMap]
    change lieIdealMapQ
        (ProunipotentExp.pullbackIdeal (g.1.comp f.1) (g.2.comp f.2) K).ideal K.ideal
        (g.1.comp f.1) le_rfl
        (x.1 (ProunipotentExp.pullbackIdeal (g.1.comp f.1) (g.2.comp f.2) K)).log =
      lieIdealMapQ (ProunipotentExp.pullbackIdeal g.1 g.2 K).ideal K.ideal g.1 le_rfl
        (lieIdealMapQ (ProunipotentExp.pullbackIdeal f.1 f.2
            (ProunipotentExp.pullbackIdeal g.1 g.2 K)).ideal
          (ProunipotentExp.pullbackIdeal g.1 g.2 K).ideal f.1 le_rfl
          (x.1 (ProunipotentExp.pullbackIdeal f.1 f.2
            (ProunipotentExp.pullbackIdeal g.1 g.2 K))).log)
    rcases LieIdeal.surjective_mkQ
      (ProunipotentExp.pullbackIdeal (g.1.comp f.1) (g.2.comp f.2) K).ideal
      (x.1 (ProunipotentExp.pullbackIdeal (g.1.comp f.1) (g.2.comp f.2) K)).log with ⟨u, hu⟩
    have hu' : (ProunipotentExp.pullbackIdeal f.1 f.2
        (ProunipotentExp.pullbackIdeal g.1 g.2 K)).ideal.mkQ u =
        (x.1 (ProunipotentExp.pullbackIdeal f.1 f.2
          (ProunipotentExp.pullbackIdeal g.1 g.2 K))).log := hu
    rw [← hu, ← hu']
    rfl

/-! #### Terminal / initial object in `ProunipotentGrpCat k` -/

private lemma continuous_toPronilpotentLimit_aux (k : Type u) [Field k] (𝔲 : Type w)
    [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲] [IsTopologicalAddGroup 𝔲] :
    Continuous (toPronilpotentLimit k 𝔲) := by
  let _ : ∀ J : OpenNilpotentIdeal k 𝔲, TopologicalSpace (𝔲 ⧸ J.ideal) := fun _ ↦ ⊥
  have _ : ∀ J : OpenNilpotentIdeal k 𝔲, DiscreteTopology (𝔲 ⧸ J.ideal) := fun _ ↦ ⟨rfl⟩
  rw [continuous_induced_rng, continuous_pi_iff]
  intro J
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, nhds_discrete (𝔲 ⧸ J.ideal), Filter.tendsto_pure]
  have hopen : IsOpen ((fun y : 𝔲 ↦ y - x₀) ⁻¹' (J.ideal : Set 𝔲)) :=
    J.isOpen.preimage (continuous_id.sub continuous_const)
  refine Filter.mem_of_superset (hopen.mem_nhds (by simp [J.ideal.zero_mem])) fun y hy ↦ ?_
  change (Submodule.Quotient.mk y : 𝔲 ⧸ J.ideal.toSubmodule) = Submodule.Quotient.mk x₀
  exact (Submodule.Quotient.eq J.ideal.toSubmodule).mpr hy

/-- The trivial one-element prounipotent group `1` in `ProunipotentGrpCat.{u} k`. -/
@[expose]
def prounipotentTerminalObj (k : Type u) [Field k] : ProunipotentGrpCat.{u} k :=
  let lr : LieRing PUnit.{u + 1} :=
    { bracket := fun _ _ ↦ PUnit.unit
      add_lie := fun _ _ _ ↦ rfl
      lie_add := fun _ _ _ ↦ rfl
      lie_self := fun _ ↦ rfl
      leibniz_lie := fun _ _ _ ↦ rfl }
  have : LieRing PUnit.{u + 1} := lr
  have : LieAlgebra k PUnit.{u + 1} := { lie_smul := fun _ _ _ ↦ rfl }
  let _ : TopologicalSpace PUnit.{u + 1} := ⊥
  have : DiscreteTopology PUnit.{u + 1} := ⟨rfl⟩
  have : IsTopologicalAddGroup PUnit.{u + 1} :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  have : ContinuousConstSMul k PUnit.{u + 1} := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  have : T2Space PUnit.{u + 1} := DiscreteTopology.toT2Space
  { lie := PUnit.{u + 1}
    isPronilpotent := by
      refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
      · intro U hU
        have _ : Subsingleton (PUnit.{u + 1} ⧸ (⊤ : LieIdeal k PUnit.{u + 1})) :=
          Submodule.Quotient.subsingleton_iff.mpr rfl
        have _ : Finite (PUnit.{u + 1} ⧸ (⊤ : LieIdeal k PUnit.{u + 1})) :=
          Finite.of_subsingleton
        refine ⟨⟨⊤, isOpen_univ, inferInstance, inferInstance⟩, fun x _ ↦ ?_⟩
        cases x
        exact mem_of_mem_nhds hU
      · refine Homeomorph.isHomeomorph
          { toFun := toPronilpotentLimit k PUnit.{u + 1}
            invFun := fun _ ↦ PUnit.unit
            left_inv := fun x ↦ by cases x; rfl
            right_inv := fun t ↦ by
              ext J
              have _ : Subsingleton (PUnit.{u + 1} ⧸ J.ideal) :=
                Submodule.Quotient.subsingleton_iff.mpr (Subsingleton.elim _ _)
              exact Subsingleton.elim _ _
            continuous_toFun := continuous_of_discreteTopology
            continuous_invFun := continuous_const } }

private lemma subsingleton_prounipotentTerminalObj_lie (k : Type u) [Field k] :
    Subsingleton (prounipotentTerminalObj k).lie := by
  dsimp [prounipotentTerminalObj]
  infer_instance

/-- `prounipotentTerminalObj k` is terminal in `ProunipotentGrpCat.{u} k`. -/
@[expose]
def prounipotentTerminalObjIsTerminal (k : Type u) [Field k] :
    Limits.IsTerminal (prounipotentTerminalObj k) :=
  Limits.IsTerminal.ofUniqueHom
    (fun _ ↦ ⟨0, continuous_const⟩)
    (fun _ _ ↦ ProunipotentGrpCat.hom_ext fun _ ↦ by
      have _ := subsingleton_prounipotentTerminalObj_lie k
      exact Subsingleton.elim _ _)

/-- `prounipotentTerminalObj k` is initial in `ProunipotentGrpCat.{u} k`. -/
@[expose]
def prounipotentTerminalObjIsInitial (k : Type u) [Field k] :
    Limits.IsInitial (prounipotentTerminalObj k) :=
  Limits.IsInitial.ofUniqueHom
    (fun _ ↦ ⟨0, continuous_const⟩)
    (fun _ f ↦ ProunipotentGrpCat.hom_ext fun x ↦ by
      have _ := subsingleton_prounipotentTerminalObj_lie k
      rw [Subsingleton.elim x 0, map_zero, map_zero])

/-- The underlying group of the terminal prounipotent group is a subsingleton. -/
theorem subsingleton_forgetGrp_prounipotentTerminalObj (k : Type u) [Field k] [CharZero k] :
    Subsingleton ((ProunipotentGrpCat.forgetGrp k).obj (prounipotentTerminalObj k)) := by
  have _ := subsingleton_prounipotentTerminalObj_lie k
  refine ⟨fun a b ↦ Subtype.ext (funext fun J ↦ ?_)⟩
  have _ : Subsingleton ((prounipotentTerminalObj k).lie ⧸ J.ideal) :=
    Submodule.Quotient.subsingleton_iff.mpr (Subsingleton.elim _ _)
  exact TauCeti.NilpotentBCHGroup.ext (Subsingleton.elim _ _)

/-! #### Finite products and equalizers in `ProunipotentGrpCat k` -/

/-- Coordinatewise Lie ring structure on dependent products. -/
local instance instPiLieRing {ι : Type*} (L : ι → Type*) [∀ j, LieRing (L j)] :
    LieRing (∀ j : ι, L j) where
  bracket x y j := ⁅x j, y j⁆
  add_lie _ _ _ := funext fun _ ↦ add_lie _ _ _
  lie_add _ _ _ := funext fun _ ↦ lie_add _ _ _
  lie_self _ := funext fun _ ↦ lie_self _
  leibniz_lie _ _ _ := funext fun _ ↦ leibniz_lie _ _ _

/-- Coordinatewise `R`-Lie algebra structure on dependent products. -/
local instance instPiLieAlgebra (R : Type*) {ι : Type*} (L : ι → Type*)
    [CommRing R] [∀ j, LieRing (L j)] [∀ j, LieAlgebra R (L j)] :
    LieAlgebra R (∀ j : ι, L j) where
  lie_smul _ _ _ := funext fun _ ↦ lie_smul _ _ _

/-- Coordinate projection `(∀ j : ι, L j) →ₗ⁅R⁆ L j`. -/
@[expose]
def piLieProj (R : Type*) {ι : Type*} (L : ι → Type*)
    [CommRing R] [∀ j, LieRing (L j)] [∀ j, LieAlgebra R (L j)] (j : ι) :
    (∀ i : ι, L i) →ₗ⁅R⁆ L j where
  toFun x := x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

/-- Universal pairing into a dependent product of Lie algebras. -/
@[expose]
def piLieHom {R M : Type*} {ι : Type*} {L : ι → Type*}
    [CommRing R] [LieRing M] [LieAlgebra R M]
    [∀ j, LieRing (L j)] [∀ j, LieAlgebra R (L j)]
    (f : ∀ j : ι, M →ₗ⁅R⁆ L j) : M →ₗ⁅R⁆ ∀ j : ι, L j where
  toFun m j := f j m
  map_add' _ _ := funext fun j ↦ map_add (f j) _ _
  map_smul' _ _ := funext fun j ↦ map_smul (f j) _ _
  map_lie' := funext fun j ↦ LieHom.map_lie (f j) _ _

private theorem pi_lieRing_isNilpotent (k : Type u) [Field k] {ι : Type*} [Finite ι]
    (L : ι → Type*) [∀ j, LieRing (L j)] [∀ j, LieAlgebra k (L j)]
    [∀ j, LieRing.IsNilpotent (L j)] :
    LieRing.IsNilpotent (∀ j : ι, L j) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  let c : ι → ℕ := fun j ↦
    Classical.choose ((LieModule.isNilpotent_iff k (L j) (L j)).mp inferInstance)
  have hc : ∀ j, LieModule.lowerCentralSeries k (L j) (L j) (c j) = ⊥ := fun j ↦
    Classical.choose_spec ((LieModule.isNilpotent_iff k (L j) (L j)).mp inferInstance)
  let N : ℕ := Finset.univ.sup c
  have hmem : ∀ (m : ℕ) (x : ∀ j, L j),
      x ∈ LieModule.lowerCentralSeries k (∀ j, L j) (∀ j, L j) m →
      ∀ j, x j ∈ LieModule.lowerCentralSeries k (L j) (L j) m := by
    intro m
    induction m with
    | zero => intro x _ j; exact LieSubmodule.mem_top _
    | succ m ih =>
      intro x hx j
      rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
        LieSubmodule.lieIdeal_oper_eq_linear_span] at hx
      refine Submodule.span_induction
        (p := fun z _ ↦ z j ∈ LieModule.lowerCentralSeries k (L j) (L j) (m + 1))
        ?_ (by simp) (fun a b _ _ ha hb ↦ add_mem ha hb)
        (fun r a _ ha ↦ Submodule.smul_mem _ r ha) hx
      rintro _ ⟨⟨a, _⟩, ⟨b, hb⟩, rfl⟩
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (a j)) (ih b hb j)
  refine (LieModule.isNilpotent_iff k (∀ j, L j) (∀ j, L j)).mpr ⟨N, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  ext j
  have hle : LieModule.lowerCentralSeries k (L j) (L j) N ≤
      LieModule.lowerCentralSeries k (L j) (L j) (c j) :=
    LieModule.antitone_lowerCentralSeries k (L j) (L j) (Finset.le_sup (Finset.mem_univ j))
  have hj := hle (hmem N x hx j)
  rw [hc j] at hj
  exact hj

private def piQuotEquiv (k : Type u) [Field k] {ι : Type*} (L : ι → Type*)
    [∀ j, LieRing (L j)] [∀ j, LieAlgebra k (L j)] (K : ∀ j, LieIdeal k (L j)) :
    ((∀ j : ι, L j) ⧸ (⨅ j : ι, (K j).comap (piLieProj k L j))) ≃ₗ⁅k⁆
      ∀ j : ι, (L j ⧸ K j) := by
  let I := ⨅ j : ι, (K j).comap (piLieProj k L j)
  let φ : (∀ j : ι, L j) →ₗ⁅k⁆ ∀ j : ι, (L j ⧸ K j) :=
    piLieHom fun j ↦ (K j).mkQ.comp (piLieProj k L j)
  have hker : ∀ x ∈ I, φ x = 0 := by
    intro x hx
    ext j
    have hj : x ∈ (K j).comap (piLieProj k L j) := (LieSubmodule.mem_iInf _).mp hx j
    exact (LieIdeal.mkQ_eq_zero (K j)).mpr hj
  let invFun : (∀ j : ι, (L j ⧸ K j)) → (∀ j : ι, L j) ⧸ I := fun q ↦
    I.mkQ fun j ↦ Classical.choose (LieIdeal.surjective_mkQ (K j) (q j))
  refine
    { lieIdealLift I φ hker with
      invFun := invFun
      left_inv := fun z ↦ by
        induction z using Quotient.inductionOn' with
        | h x =>
          rw [LieSubmodule.Quotient.is_quotient_mk]
          apply (Submodule.Quotient.eq _).mpr
          refine (LieSubmodule.mem_iInf _).mpr fun j ↦ ?_
          change Classical.choose (LieIdeal.surjective_mkQ (K j) ((K j).mkQ (x j))) - x j ∈ K j
          exact (Submodule.Quotient.eq (K j).toSubmodule).mp
            (Classical.choose_spec (LieIdeal.surjective_mkQ (K j) ((K j).mkQ (x j))))
      right_inv := fun q ↦ by
        ext j
        exact Classical.choose_spec (LieIdeal.surjective_mkQ (K j) (q j)) }

/-- Finite indexed product of pronilpotent `k`-Lie algebras is pronilpotent. -/
theorem isPronilpotentLieAlg_pi (k : Type u) [Field k] {ι : Type u} [Finite ι]
    (F : ι → ProunipotentGrpCat.{u} k) :
    IsPronilpotentLieAlg k (∀ j : ι, (F j).lie) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have _ : ∀ j, IsTopologicalAddGroup (F j).lie := fun j ↦ (F j).isPronilpotent.1
  have _ : ∀ j, ContinuousConstSMul k (F j).lie := fun j ↦ (F j).isPronilpotent.2.1
  have _ : ∀ j, T2Space (F j).lie := fun j ↦ (F j).isPronilpotent.2.2.1
  let prodIdeal (K : ∀ j : ι, OpenNilpotentIdeal k (F j).lie) :
      OpenNilpotentIdeal k (∀ j : ι, (F j).lie) :=
    let I := ⨅ j : ι, (K j).ideal.comap (piLieProj k (fun i ↦ (F i).lie) j)
    let eQ := piQuotEquiv k (fun j ↦ (F j).lie) (fun j ↦ (K j).ideal)
    have _ : ∀ j, FiniteDimensional k ((F j).lie ⧸ (K j).ideal) :=
      fun j ↦ (K j).finiteDimensional
    have _ : ∀ j, LieRing.IsNilpotent ((F j).lie ⧸ (K j).ideal) :=
      fun j ↦ (K j).isNilpotent
    have _ : LieRing.IsNilpotent (∀ j, (F j).lie ⧸ (K j).ideal) :=
      pi_lieRing_isNilpotent k (fun j ↦ (F j).lie ⧸ (K j).ideal)
    { ideal := I
      isOpen := by
        have hset : (I : Set (∀ j, (F j).lie)) =
            Set.pi Set.univ fun j ↦ ((K j).ideal : Set (F j).lie) := by
          ext x
          simp only [I, SetLike.mem_coe, LieSubmodule.mem_iInf, Set.mem_pi, Set.mem_univ,
            forall_true_left]
          rfl
        rw [hset]
        exact isOpen_set_pi Set.finite_univ fun j _ ↦ (K j).isOpen
      finiteDimensional := LinearEquiv.finiteDimensional eQ.symm.toLinearEquiv
      isNilpotent := Function.Injective.lieAlgebra_isNilpotent eQ.injective }
  have hex_prod : ∀ J : OpenNilpotentIdeal k (∀ j, (F j).lie),
      ∃ K : ∀ j : ι, OpenNilpotentIdeal k (F j).lie, (prodIdeal K).ideal ≤ J.ideal := by
    intro J
    have h0nhds : (J.ideal : Set (∀ j, (F j).lie)) ∈ nhds 0 :=
      J.isOpen.mem_nhds J.ideal.zero_mem
    rw [nhds_pi, Filter.mem_pi] at h0nhds
    obtain ⟨S, _, U, hU, hUJ⟩ := h0nhds
    let K : ∀ j : ι, OpenNilpotentIdeal k (F j).lie := fun j ↦
      Classical.choose ((F j).isPronilpotent.2.2.2.1 (U j) (hU j))
    have hK : ∀ j, ((K j).ideal : Set (F j).lie) ⊆ U j := fun j ↦
      Classical.choose_spec ((F j).isPronilpotent.2.2.2.1 (U j) (hU j))
    refine ⟨K, fun x hx ↦ hUJ fun j _ ↦ hK j ?_⟩
    exact (LieSubmodule.mem_iInf _).mp hx j
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro U hU
    rw [nhds_pi, Filter.mem_pi] at hU
    obtain ⟨S, _, W, hW, hWU⟩ := hU
    let K : ∀ j : ι, OpenNilpotentIdeal k (F j).lie := fun j ↦
      Classical.choose ((F j).isPronilpotent.2.2.2.1 (W j) (hW j))
    have hK : ∀ j, ((K j).ideal : Set (F j).lie) ⊆ W j := fun j ↦
      Classical.choose_spec ((F j).isPronilpotent.2.2.2.1 (W j) (hW j))
    refine ⟨prodIdeal K, fun x hx ↦ hWU fun j _ ↦ hK j ?_⟩
    exact (LieSubmodule.mem_iInf _).mp hx j
  · let _ : ∀ J : OpenNilpotentIdeal k (∀ j, (F j).lie),
        TopologicalSpace ((∀ j, (F j).lie) ⧸ J.ideal) := fun _ ↦ ⊥
    have _ : ∀ J : OpenNilpotentIdeal k (∀ j, (F j).lie),
        DiscreteTopology ((∀ j, (F j).lie) ⧸ J.ideal) := fun _ ↦ ⟨rfl⟩
    let _ : ∀ (j : ι) (Kj : OpenNilpotentIdeal k (F j).lie),
        TopologicalSpace ((F j).lie ⧸ Kj.ideal) := fun _ _ ↦ ⊥
    let pushProj (j : ι) (t : PronilpotentLimit k (∀ i, (F i).lie)) :
        PronilpotentLimit k (F j).lie :=
      ⟨fun Kj ↦
        let Pj := ProunipotentExp.pullbackIdeal
          (piLieProj k (fun i ↦ (F i).lie) j) (continuous_apply j) Kj
        lieIdealMapQ Pj.ideal Kj.ideal (piLieProj k (fun i ↦ (F i).lie) j) le_rfl (t.1 Pj),
       fun Kj₁ Kj₂ hKj ↦ by
        let P₁ := ProunipotentExp.pullbackIdeal
          (piLieProj k (fun i ↦ (F i).lie) j) (continuous_apply j) Kj₁
        let P₂ := ProunipotentExp.pullbackIdeal
          (piLieProj k (fun i ↦ (F i).lie) j) (continuous_apply j) Kj₂
        have hP : P₁.ideal ≤ P₂.ideal := fun _ hx ↦ hKj hx
        have hcompat := t.2 P₁ P₂ hP
        obtain ⟨y, hy⟩ := LieIdeal.surjective_mkQ P₁.ideal (t.1 P₁)
        have hy₂ : P₂.ideal.mkQ y = t.1 P₂ := by
          rw [← hcompat, ← hy]
          rfl
        change OpenNilpotentIdeal.transition hKj
          (lieIdealMapQ P₁.ideal Kj₁.ideal (piLieProj k (fun i ↦ (F i).lie) j) le_rfl (t.1 P₁)) =
          lieIdealMapQ P₂.ideal Kj₂.ideal (piLieProj k (fun i ↦ (F i).lie) j) le_rfl (t.1 P₂)
        rw [← hy, ← hy₂]
        rfl⟩
    have hpush_cont (j : ι) : Continuous (pushProj j) := by
      rw [continuous_induced_rng, continuous_pi_iff]
      intro Kj
      let Pj := ProunipotentExp.pullbackIdeal
        (piLieProj k (fun i ↦ (F i).lie) j) (continuous_apply j) Kj
      exact (continuous_of_discreteTopology
        (f := lieIdealMapQ Pj.ideal Kj.ideal (piLieProj k (fun i ↦ (F i).lie) j) le_rfl)).comp
        ((continuous_apply Pj).comp continuous_induced_dom)
    let invFun : PronilpotentLimit k (∀ j, (F j).lie) → ∀ j, (F j).lie := fun t j ↦
      (F j).isPronilpotent.toLimitHomeomorph.symm (pushProj j t)
    refine Homeomorph.isHomeomorph
      { toFun := toPronilpotentLimit k (∀ j, (F j).lie)
        invFun := invFun
        left_inv := fun x ↦ by
          ext j
          have hpx : pushProj j (toPronilpotentLimit k (∀ i, (F i).lie) x) =
              toPronilpotentLimit k (F j).lie (x j) := by
            ext Kj
            rfl
          dsimp [invFun]
          rw [hpx]
          exact (F j).isPronilpotent.toLimitHomeomorph.symm_apply_apply (x j)
        right_inv := fun t ↦ by
          ext J
          obtain ⟨K, hKJ⟩ := hex_prod J
          let J₀ := prodIdeal K
          obtain ⟨y, hy⟩ := LieIdeal.surjective_mkQ J₀.ideal (t.1 J₀)
          have hsub : y - invFun t ∈ J₀.ideal := by
            refine (LieSubmodule.mem_iInf _).mpr fun j ↦ ?_
            let Pj := ProunipotentExp.pullbackIdeal
              (piLieProj k (fun i ↦ (F i).lie) j) (continuous_apply j) (K j)
            have hlePj : J₀.ideal ≤ Pj.ideal := iInf_le _ j
            have hyPj : Pj.ideal.mkQ y = t.1 Pj := by
              rw [← t.2 J₀ Pj hlePj, ← hy]
              rfl
            have hq : (K j).ideal.mkQ (y j) = (K j).ideal.mkQ (invFun t j) := by
              have hinvj : toPronilpotentLimit k (F j).lie (invFun t j) = pushProj j t :=
                (F j).isPronilpotent.toLimitHomeomorph.apply_symm_apply (pushProj j t)
              have h1 : (K j).ideal.mkQ (invFun t j) = (pushProj j t).1 (K j) :=
                congrFun (congrArg Subtype.val hinvj) (K j)
              rw [h1]
              change lieIdealMapQ Pj.ideal (K j).ideal
                (piLieProj k (fun i ↦ (F i).lie) j) le_rfl (Pj.ideal.mkQ y) =
                lieIdealMapQ Pj.ideal (K j).ideal
                  (piLieProj k (fun i ↦ (F i).lie) j) le_rfl (t.1 Pj)
              rw [hyPj]
            exact (Submodule.Quotient.eq (K j).ideal.toSubmodule).mp hq
          have heqJ : J.ideal.mkQ (invFun t) = J.ideal.mkQ y :=
            ((Submodule.Quotient.eq J.ideal.toSubmodule).mpr (hKJ hsub)).symm
          change J.ideal.mkQ (invFun t) = t.1 J
          rw [heqJ, ← t.2 J₀ J hKJ, ← hy]
          rfl
        continuous_toFun := continuous_toPronilpotentLimit_aux k (∀ j, (F j).lie)
        continuous_invFun := continuous_pi fun j ↦
          (F j).isPronilpotent.toLimitHomeomorph.symm.continuous.comp (hpush_cont j) }

/-- Finite indexed product object `∏_{j : ι} F j` in `ProunipotentGrpCat.{u} k`. -/
@[expose]
def prounipotentFinProdObj (k : Type u) [Field k] {ι : Type u} [Finite ι]
    (F : ι → ProunipotentGrpCat.{u} k) : ProunipotentGrpCat.{u} k where
  lie := ∀ j : ι, (F j).lie
  lieRing := instPiLieRing fun j ↦ (F j).lie
  lieAlgebra := instPiLieAlgebra k fun j ↦ (F j).lie
  isPronilpotent := isPronilpotentLieAlg_pi k F

/-- Product projection `prounipotentFinProdObj k F ⟶ F j`. -/
@[expose]
def prounipotentFinProdπ (k : Type u) [Field k] {ι : Type u} [Finite ι]
    (F : ι → ProunipotentGrpCat.{u} k) (j : ι) : prounipotentFinProdObj k F ⟶ F j :=
  ⟨piLieProj k (fun i ↦ (F i).lie) j, continuous_apply j⟩

/-- Universal pairing `X ⟶ prounipotentFinProdObj k F`. -/
@[expose]
def prounipotentFinProdLift (k : Type u) [Field k] {ι : Type u} [Finite ι]
    {F : ι → ProunipotentGrpCat.{u} k} {X : ProunipotentGrpCat.{u} k}
    (f : ∀ j, X ⟶ F j) : X ⟶ prounipotentFinProdObj k F :=
  ⟨piLieHom fun j ↦ (f j).1, continuous_pi fun j ↦ (f j).2⟩

/-- Joint injectivity of the product projections on the underlying group of a finite product. -/
theorem forgetGrp_prounipotentFinProd_injective (k : Type u) [Field k] [CharZero k]
    {ι : Type u} [Finite ι] {F : ι → ProunipotentGrpCat.{u} k}
    {x y : (ProunipotentGrpCat.forgetGrp k).obj (prounipotentFinProdObj k F)}
    (h : ∀ j : ι, (ProunipotentGrpCat.forgetGrp k).map (prounipotentFinProdπ k F j) x =
      (ProunipotentGrpCat.forgetGrp k).map (prounipotentFinProdπ k F j) y) : x = y := by
  apply (ProunipotentExp.expEquiv k (prounipotentFinProdObj k F).lie
    (prounipotentFinProdObj k F).isPronilpotent).symm.injective
  refine funext fun j ↦ ?_
  have hmap : ∀ z : (ProunipotentGrpCat.forgetGrp k).obj (prounipotentFinProdObj k F),
      ((ProunipotentGrpCat.forgetGrp k).map (prounipotentFinProdπ k F j)) z =
        ProunipotentExp.map (prounipotentFinProdπ k F j).1 (prounipotentFinProdπ k F j).2 z :=
    fun _ ↦ rfl
  have hj := congrArg (ProunipotentExp.log k (F j).lie (F j).isPronilpotent) (h j)
  rw [hmap x, hmap y] at hj
  have hx : x = ProunipotentExp.exp k (prounipotentFinProdObj k F).lie
      (prounipotentFinProdObj k F).isPronilpotent
      (ProunipotentExp.log k (prounipotentFinProdObj k F).lie
        (prounipotentFinProdObj k F).isPronilpotent x) :=
    ((ProunipotentExp.expEquiv k (prounipotentFinProdObj k F).lie
      (prounipotentFinProdObj k F).isPronilpotent).apply_symm_apply x).symm
  have hy : y = ProunipotentExp.exp k (prounipotentFinProdObj k F).lie
      (prounipotentFinProdObj k F).isPronilpotent
      (ProunipotentExp.log k (prounipotentFinProdObj k F).lie
        (prounipotentFinProdObj k F).isPronilpotent y) :=
    ((ProunipotentExp.expEquiv k (prounipotentFinProdObj k F).lie
      (prounipotentFinProdObj k F).isPronilpotent).apply_symm_apply y).symm
  rw [hx, hy,
    ProunipotentExp.map_exp (prounipotentFinProdObj k F).isPronilpotent (F j).isPronilpotent,
    ProunipotentExp.map_exp (prounipotentFinProdObj k F).isPronilpotent (F j).isPronilpotent]
    at hj
  exact ((ProunipotentExp.expEquiv k (F j).lie (F j).isPronilpotent).symm_apply_apply _).symm.trans
    (hj.trans ((ProunipotentExp.expEquiv k (F j).lie (F j).isPronilpotent).symm_apply_apply _))

/-- A closed `k`-Lie subalgebra of a pronilpotent `k`-Lie algebra is pronilpotent. -/
theorem isPronilpotentLieAlg_of_isClosed_lieSubalgebra (k : Type u) [Field k]
    {𝔲 : Type w} [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲]
    (h𝔲 : IsPronilpotentLieAlg k 𝔲) (L : LieSubalgebra k 𝔲)
    (hL : IsClosed (L : Set 𝔲)) : IsPronilpotentLieAlg k L := by
  have _ : IsTopologicalAddGroup 𝔲 := h𝔲.1
  have _ : ContinuousConstSMul k 𝔲 := h𝔲.2.1
  have _ : T2Space 𝔲 := h𝔲.2.2.1
  let _ : ∀ J : OpenNilpotentIdeal k 𝔲, TopologicalSpace (𝔲 ⧸ J.ideal) := fun _ ↦ ⊥
  let _ : ∀ K : OpenNilpotentIdeal k L, TopologicalSpace (L ⧸ K.ideal) := fun _ ↦ ⊥
  have _ : ∀ K : OpenNilpotentIdeal k L, DiscreteTopology (L ⧸ K.ideal) := fun _ ↦ ⟨rfl⟩
  let pullL (J : OpenNilpotentIdeal k 𝔲) : OpenNilpotentIdeal k L :=
    ProunipotentExp.pullbackIdeal L.incl continuous_subtype_val J
  let mapQuot (J : OpenNilpotentIdeal k 𝔲) :
      (L ⧸ (pullL J).ideal) →ₗ⁅k⁆ (𝔲 ⧸ J.ideal) :=
    lieIdealMapQ (pullL J).ideal J.ideal L.incl le_rfl
  have hmapQuot_inj (J : OpenNilpotentIdeal k 𝔲) : Function.Injective (mapQuot J) := by
    intro q₁ q₂ hq
    induction q₁, q₂ using Quotient.inductionOn₂' with
    | _ x₁ x₂ =>
      rw [LieSubmodule.Quotient.is_quotient_mk, LieSubmodule.Quotient.is_quotient_mk] at hq ⊢
      rw [Submodule.Quotient.eq]
      exact (Submodule.Quotient.eq J.ideal.toSubmodule).mp hq
  let pushLim (t : PronilpotentLimit k L) : PronilpotentLimit k 𝔲 :=
    ⟨fun J ↦ mapQuot J (t.1 (pullL J)), fun J₁ J₂ hJ ↦ by
      have hP : (pullL J₁).ideal ≤ (pullL J₂).ideal := fun _ hx ↦ hJ hx
      have hcompat := t.2 (pullL J₁) (pullL J₂) hP
      obtain ⟨y, hy⟩ := LieIdeal.surjective_mkQ (pullL J₁).ideal (t.1 (pullL J₁))
      have hy₂ : (pullL J₂).ideal.mkQ y = t.1 (pullL J₂) := by
        rw [← hcompat, ← hy]
        rfl
      change OpenNilpotentIdeal.transition hJ (mapQuot J₁ (t.1 (pullL J₁))) =
        mapQuot J₂ (t.1 (pullL J₂))
      rw [← hy, ← hy₂]
      rfl⟩
  have hpush_cont : Continuous pushLim := by
    rw [continuous_induced_rng, continuous_pi_iff]
    intro J
    exact (continuous_of_discreteTopology (f := mapQuot J)).comp
      ((continuous_apply (pullL J)).comp continuous_induced_dom)
  have hmemL : ∀ t : PronilpotentLimit k L,
      h𝔲.toLimitHomeomorph.symm (pushLim t) ∈ (L : Set 𝔲) := by
    intro t
    rw [← hL.closure_eq, mem_closure_iff_nhds]
    intro W hW
    let u := h𝔲.toLimitHomeomorph.symm (pushLim t)
    have hW0 : (fun z : 𝔲 ↦ u + z) ⁻¹' W ∈ nhds (0 : 𝔲) := by
      have hcont : Continuous (fun z : 𝔲 ↦ u + z) := continuous_const.add continuous_id
      exact hcont.continuousAt.preimage_mem_nhds (by simpa [u] using hW)
    obtain ⟨J, hJ⟩ := h𝔲.2.2.2.1 ((fun z : 𝔲 ↦ u + z) ⁻¹' W) hW0
    obtain ⟨y, hy⟩ := LieIdeal.surjective_mkQ (pullL J).ideal (t.1 (pullL J))
    have hqu : J.ideal.mkQ u = J.ideal.mkQ (y : 𝔲) := by
      have huLim : toPronilpotentLimit k 𝔲 u = pushLim t :=
        h𝔲.toLimitHomeomorph.apply_symm_apply (pushLim t)
      have h1 : J.ideal.mkQ u = (pushLim t).1 J := congrFun (congrArg Subtype.val huLim) J
      rw [h1]
      change mapQuot J (t.1 (pullL J)) = _
      rw [← hy]
      rfl
    have hdiff : (y : 𝔲) - u ∈ J.ideal :=
      (Submodule.Quotient.eq J.ideal.toSubmodule).mp hqu.symm
    refine ⟨(y : 𝔲), ?_, y.2⟩
    have hsum : u + ((y : 𝔲) - u) = (y : 𝔲) := add_sub_cancel u (y : 𝔲)
    have hmem : u + ((y : 𝔲) - u) ∈ W := hJ hdiff
    rw [hsum] at hmem
    exact hmem
  have _ : IsTopologicalAddGroup L :=
    { continuous_add := (continuous_fst.subtype_val.add continuous_snd.subtype_val).subtype_mk _
      continuous_neg := continuous_subtype_val.neg.subtype_mk _ }
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro W hW
    rw [nhds_induced] at hW
    obtain ⟨W', hW', hWsub⟩ := hW
    obtain ⟨J, hJ⟩ := h𝔲.2.2.2.1 W' hW'
    exact ⟨pullL J, fun x hx ↦ hWsub (hJ hx)⟩
  · let invFun : PronilpotentLimit k L → L := fun t ↦
      ⟨h𝔲.toLimitHomeomorph.symm (pushLim t), hmemL t⟩
    refine Homeomorph.isHomeomorph
      { toFun := toPronilpotentLimit k L
        invFun := invFun
        left_inv := fun x ↦ by
          apply Subtype.ext
          have hpx : pushLim (toPronilpotentLimit k L x) = toPronilpotentLimit k 𝔲 (x : 𝔲) := by
            ext J
            rfl
          change h𝔲.toLimitHomeomorph.symm (pushLim (toPronilpotentLimit k L x)) = (x : 𝔲)
          rw [hpx]
          exact h𝔲.toLimitHomeomorph.symm_apply_apply (x : 𝔲)
        right_inv := fun t ↦ by
          ext K
          have hKopen := K.isOpen
          rw [isOpen_induced_iff] at hKopen
          obtain ⟨W', hW'open, hW'eq⟩ := hKopen
          have h0W' : (0 : 𝔲) ∈ W' := by
            have h0K : (0 : L) ∈ (K.ideal : Set L) := K.ideal.zero_mem
            exact Set.ext_iff.mp hW'eq 0 |>.mpr h0K
          obtain ⟨J, hJ⟩ := h𝔲.2.2.2.1 W' (hW'open.mem_nhds h0W')
          have hle : (pullL J).ideal ≤ K.ideal := fun x hx ↦
            Set.ext_iff.mp hW'eq x |>.mp (hJ hx)
          have hPJ : (toPronilpotentLimit k L (invFun t)).1 (pullL J) = t.1 (pullL J) := by
            apply hmapQuot_inj J
            have huLim : toPronilpotentLimit k 𝔲 (invFun t : 𝔲) = pushLim t :=
              h𝔲.toLimitHomeomorph.apply_symm_apply (pushLim t)
            exact congrFun (congrArg Subtype.val huLim) J
          rw [← t.2 (pullL J) K hle, ← hPJ]
          rfl
        continuous_toFun := continuous_toPronilpotentLimit_aux k L
        continuous_invFun := continuous_induced_rng.mpr
          (h𝔲.toLimitHomeomorph.symm.continuous.comp hpush_cont) }

/-- Equalizer `k`-Lie subalgebra `{ x : U.lie | f.1 x = g.1 x }`. -/
@[expose]
def eqLieSubalg {k : Type u} [Field k] {U V : ProunipotentGrpCat.{u} k} (f g : U ⟶ V) :
    LieSubalgebra k U.lie where
  carrier := { x : U.lie | f.1 x = g.1 x }
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change f.1 (a + b) = g.1 (a + b)
    rw [map_add, map_add, ha, hb]
  smul_mem' c {a} ha := by
    change f.1 (c • a) = g.1 (c • a)
    rw [map_smul, map_smul, ha]
  lie_mem' {a b} ha hb := by
    change f.1 ⁅a, b⁆ = g.1 ⁅a, b⁆
    rw [LieHom.map_lie, LieHom.map_lie, ha, hb]

/-- Equalizer object `eq(f, g)` in `ProunipotentGrpCat.{u} k`. -/
@[expose]
def prounipotentEqualizerObj {k : Type u} [Field k] {U V : ProunipotentGrpCat.{u} k}
    (f g : U ⟶ V) : ProunipotentGrpCat.{u} k where
  lie := eqLieSubalg f g
  isPronilpotent := by
    have _ : T2Space V.lie := V.isPronilpotent.2.2.1
    exact isPronilpotentLieAlg_of_isClosed_lieSubalgebra k U.isPronilpotent (eqLieSubalg f g)
      (isClosed_eq f.2 g.2)

/-- Equalizer inclusion `prounipotentEqualizerObj f g ⟶ U`. -/
@[expose]
def prounipotentEqualizerι {k : Type u} [Field k] {U V : ProunipotentGrpCat.{u} k}
    (f g : U ⟶ V) : prounipotentEqualizerObj f g ⟶ U :=
  ⟨(eqLieSubalg f g).incl, continuous_subtype_val⟩

/-- Universal lift into `prounipotentEqualizerObj f g`. -/
@[expose]
def prounipotentEqualizerLift {k : Type u} [Field k] {U V X : ProunipotentGrpCat.{u} k}
    (f g : U ⟶ V) (h : X ⟶ U) (hh : h ≫ f = h ≫ g) : X ⟶ prounipotentEqualizerObj f g :=
  let φ : X.lie →ₗ⁅k⁆ (prounipotentEqualizerObj f g).lie :=
    { toFun := fun x ↦ ⟨h.1 x, DFunLike.congr_fun (congrArg Subtype.val hh) x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add h.1 x y)
      map_smul' := fun r x ↦ Subtype.ext (map_smul h.1 r x)
      map_lie' := fun {x y} ↦ Subtype.ext (LieHom.map_lie h.1 x y) }
  ⟨φ, h.2.subtype_mk _⟩

/-- Injectivity of the equalizer inclusion on underlying prounipotent groups. -/
theorem forgetGrp_prounipotentEqualizer_injective {k : Type u} [Field k] [CharZero k]
    {U V : ProunipotentGrpCat.{u} k} (f g : U ⟶ V) :
    Function.Injective ((ProunipotentGrpCat.forgetGrp k).map (prounipotentEqualizerι f g)) := by
  intro x y hxy
  apply (ProunipotentExp.expEquiv k (prounipotentEqualizerObj f g).lie
    (prounipotentEqualizerObj f g).isPronilpotent).symm.injective
  have hmap : ∀ z : (ProunipotentGrpCat.forgetGrp k).obj (prounipotentEqualizerObj f g),
      ((ProunipotentGrpCat.forgetGrp k).map (prounipotentEqualizerι f g)) z =
        ProunipotentExp.map (prounipotentEqualizerι f g).1 (prounipotentEqualizerι f g).2 z :=
    fun _ ↦ rfl
  have hlog := congrArg (ProunipotentExp.log k U.lie U.isPronilpotent) hxy
  rw [hmap x, hmap y] at hlog
  have hx : x = ProunipotentExp.exp k (prounipotentEqualizerObj f g).lie
      (prounipotentEqualizerObj f g).isPronilpotent
      (ProunipotentExp.log k (prounipotentEqualizerObj f g).lie
        (prounipotentEqualizerObj f g).isPronilpotent x) :=
    ((ProunipotentExp.expEquiv k (prounipotentEqualizerObj f g).lie
      (prounipotentEqualizerObj f g).isPronilpotent).apply_symm_apply x).symm
  have hy : y = ProunipotentExp.exp k (prounipotentEqualizerObj f g).lie
      (prounipotentEqualizerObj f g).isPronilpotent
      (ProunipotentExp.log k (prounipotentEqualizerObj f g).lie
        (prounipotentEqualizerObj f g).isPronilpotent y) :=
    ((ProunipotentExp.expEquiv k (prounipotentEqualizerObj f g).lie
      (prounipotentEqualizerObj f g).isPronilpotent).apply_symm_apply y).symm
  rw [hx, hy,
    ProunipotentExp.map_exp (prounipotentEqualizerObj f g).isPronilpotent U.isPronilpotent,
    ProunipotentExp.map_exp (prounipotentEqualizerObj f g).isPronilpotent U.isPronilpotent]
    at hlog
  have hval : ((prounipotentEqualizerι f g).1
      ((ProunipotentExp.expEquiv k (prounipotentEqualizerObj f g).lie
        (prounipotentEqualizerObj f g).isPronilpotent).symm x)) =
      ((prounipotentEqualizerι f g).1
        ((ProunipotentExp.expEquiv k (prounipotentEqualizerObj f g).lie
          (prounipotentEqualizerObj f g).isPronilpotent).symm y)) :=
    ((ProunipotentExp.expEquiv k U.lie U.isPronilpotent).symm_apply_apply _).symm.trans
      (hlog.trans ((ProunipotentExp.expEquiv k U.lie U.isPronilpotent).symm_apply_apply _))
  exact Subtype.ext hval

/-! #### Coproducts of pronilpotent Lie algebras in `ProunipotentGrpCat k` -/

/-- Lie ideal in `FreeLieAlgebra k (Σ j : κ, L j)` generated by the `k`-Lie algebra relations of
each summand `L j`. -/
@[expose]
def coprodRelIdeal (k : Type u) [Field k] {κ : Type v} (L : κ → Type u)
    [∀ j, LieRing (L j)] [∀ j, LieAlgebra k (L j)] :
    LieIdeal k (FreeLieAlgebra k (Σ j : κ, L j)) :=
  LieSubmodule.lieSpan k (FreeLieAlgebra k (Σ j : κ, L j))
    ({ FreeLieAlgebra.of k (⟨j, x + y⟩ : Σ i : κ, L i) -
        (FreeLieAlgebra.of k (⟨j, x⟩ : Σ i : κ, L i) +
          FreeLieAlgebra.of k (⟨j, y⟩ : Σ i : κ, L i)) |
        (j : κ) (x : L j) (y : L j) } ∪
      { FreeLieAlgebra.of k (⟨j, r • x⟩ : Σ i : κ, L i) -
        r • FreeLieAlgebra.of k (⟨j, x⟩ : Σ i : κ, L i) |
        (j : κ) (r : k) (x : L j) } ∪
      { FreeLieAlgebra.of k (⟨j, ⁅x, y⁆⟩ : Σ i : κ, L i) -
        ⁅FreeLieAlgebra.of k (⟨j, x⟩ : Σ i : κ, L i),
          FreeLieAlgebra.of k (⟨j, y⟩ : Σ i : κ, L i)⁆ |
        (j : κ) (x : L j) (y : L j) })

/-- The abstract coproduct of a family of `k`-Lie algebras `L : κ → Type u`. -/
abbrev FreeLieCoprod (k : Type u) [Field k] {κ : Type v} (L : κ → Type u)
    [∀ j, LieRing (L j)] [∀ j, LieAlgebra k (L j)] : Type max u v :=
  FreeLieAlgebra k (Σ j : κ, L j) ⧸ coprodRelIdeal k L

namespace FreeLieCoprod

variable (k : Type u) [Field k] {κ : Type v} (L : κ → Type u)
  [∀ j, LieRing (L j)] [∀ j, LieAlgebra k (L j)]

/-- Canonical `k`-Lie inclusion `L j →ₗ⁅k⁆ FreeLieCoprod k L`. -/
@[expose]
def inl (j : κ) : L j →ₗ⁅k⁆ FreeLieCoprod k L where
  toFun x := LieSubmodule.Quotient.mk (FreeLieAlgebra.of k (⟨j, x⟩ : Σ i : κ, L i))
  map_add' x y := (Submodule.Quotient.eq _).mpr
    (LieSubmodule.subset_lieSpan (Set.mem_union_left _ (Set.mem_union_left _ ⟨j, x, y, rfl⟩)))
  map_smul' r x := (Submodule.Quotient.eq _).mpr
    (LieSubmodule.subset_lieSpan (Set.mem_union_left _ (Set.mem_union_right _ ⟨j, r, x, rfl⟩)))
  map_lie' {x y} := (Submodule.Quotient.eq _).mpr
    (LieSubmodule.subset_lieSpan (Set.mem_union_right _ ⟨j, x, y, rfl⟩))

/-- Universal extension of a family of `k`-Lie homomorphisms `f : ∀ j, L j →ₗ⁅k⁆ M` to
`FreeLieCoprod k L →ₗ⁅k⁆ M`. -/
@[expose]
def lift {M : Type*} [LieRing M] [LieAlgebra k M] (f : ∀ j : κ, L j →ₗ⁅k⁆ M) :
    FreeLieCoprod k L →ₗ⁅k⁆ M :=
  let g : FreeLieAlgebra k (Σ j : κ, L j) →ₗ⁅k⁆ M :=
    FreeLieAlgebra.lift k fun p : Σ j : κ, L j ↦ f p.1 p.2
  lieIdealLift (coprodRelIdeal k L) g fun z hz ↦ by
    have hle : coprodRelIdeal k L ≤ g.ker := by
      rw [coprodRelIdeal, LieSubmodule.lieSpan_le]
      rintro _ ((⟨j, x, y, rfl⟩ | ⟨j, r, x, rfl⟩) | ⟨j, x, y, rfl⟩) <;>
        simp [g, map_add, map_smul, LieHom.map_lie]
    exact hle hz

@[simp]
theorem lift_inl {M : Type*} [LieRing M] [LieAlgebra k M] (f : ∀ j : κ, L j →ₗ⁅k⁆ M)
    (j : κ) (x : L j) : lift k L f (inl k L j x) = f j x := by
  change (FreeLieAlgebra.lift k fun p : Σ j : κ, L j ↦ f p.1 p.2)
    (FreeLieAlgebra.of k (⟨j, x⟩ : Σ i : κ, L i)) = f j x
  exact FreeLieAlgebra.lift_of_apply (fun p : Σ i : κ, L i ↦ f p.1 p.2) ⟨j, x⟩

theorem hom_ext {M : Type*} [LieRing M] [LieAlgebra k M]
    {φ ψ : FreeLieCoprod k L →ₗ⁅k⁆ M}
    (h : ∀ (j : κ) (x : L j), φ (inl k L j x) = ψ (inl k L j x)) : φ = ψ := by
  refine LieHom.ext fun z ↦ ?_
  induction z using Quotient.inductionOn' with
  | h w =>
    have hcomp : φ.comp (coprodRelIdeal k L).mkQ = ψ.comp (coprodRelIdeal k L).mkQ :=
      FreeLieAlgebra.hom_ext fun ⟨j, x⟩ ↦ h j x
    exact DFunLike.congr_fun hcomp w

end FreeLieCoprod

/-- Admissible finite-dimensional nilpotent Lie quotient of `F` with open preimages along `ι`. -/
structure AdmissibleLieQuot (k : Type u) [Field k] {F : Type u}
    [LieRing F] [LieAlgebra k F] {κ : Type*} (L : κ → Type u)
    [∀ j, LieRing (L j)] [∀ j, LieAlgebra k (L j)] [∀ j, TopologicalSpace (L j)]
    (ι : ∀ j : κ, L j →ₗ⁅k⁆ F) : Type u where
  /-- The underlying Lie ideal of `F`. -/
  I : LieIdeal k F
  /-- Finite-dimensionality of `F ⧸ I`. -/
  finiteDimensional : FiniteDimensional k (F ⧸ I)
  /-- Nilpotency of `F ⧸ I`. -/
  isNilpotent : LieRing.IsNilpotent (F ⧸ I)
  /-- Openness of the preimage of `I` in each factor `L j`. -/
  isOpen_comap : ∀ j : κ, IsOpen ((I.comap (ι j) : LieIdeal k (L j)) : Set (L j))

instance (k : Type u) [Field k] {F : Type u} [LieRing F] [LieAlgebra k F]
    {κ : Type*} (L : κ → Type u) [∀ j, LieRing (L j)] [∀ j, LieAlgebra k (L j)]
    [∀ j, TopologicalSpace (L j)] (ι : ∀ j : κ, L j →ₗ⁅k⁆ F) :
    PartialOrder (AdmissibleLieQuot k L ι) where
  le α β := α.I ≤ β.I
  le_refl _ := le_rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm α β h₁ h₂ := by
    have hI : α.I = β.I := le_antisymm h₁ h₂
    cases α; cases β; cases hI; rfl

private def AdmissibleLieQuot.top (k : Type u) [Field k] {F : Type u}
    [LieRing F] [LieAlgebra k F] {κ : Type*} (L : κ → Type u)
    [∀ j, LieRing (L j)] [∀ j, LieAlgebra k (L j)] [∀ j, TopologicalSpace (L j)]
    (ι : ∀ j : κ, L j →ₗ⁅k⁆ F) : AdmissibleLieQuot k L ι where
  I := ⊤
  finiteDimensional := by
    have _ : Subsingleton (F ⧸ (⊤ : LieIdeal k F)) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    have _ : Finite (F ⧸ (⊤ : LieIdeal k F)) := Finite.of_subsingleton
    infer_instance
  isNilpotent := by
    have _ : Subsingleton (F ⧸ (⊤ : LieIdeal k F)) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    infer_instance
  isOpen_comap _ := isOpen_univ

private def AdmissibleLieQuot.inf {k : Type u} [Field k] {F : Type u}
    [LieRing F] [LieAlgebra k F] {κ : Type*} {L : κ → Type u}
    [∀ j, LieRing (L j)] [∀ j, LieAlgebra k (L j)] [∀ j, TopologicalSpace (L j)]
    {ι : ∀ j : κ, L j →ₗ⁅k⁆ F} (α β : AdmissibleLieQuot k L ι) :
    AdmissibleLieQuot k L ι :=
  let emb : (F ⧸ (α.I ⊓ β.I)) →ₗ⁅k⁆ ((F ⧸ α.I) × (F ⧸ β.I)) :=
    lieIdealLift (α.I ⊓ β.I) (α.I.mkQ.prod β.I.mkQ) fun _ hx ↦ by
      rw [LieSubmodule.mem_inf] at hx
      ext
      · exact (LieIdeal.mkQ_eq_zero α.I).mpr hx.1
      · exact (LieIdeal.mkQ_eq_zero β.I).mpr hx.2
  have hemb : Function.Injective emb := by
    intro q₁ q₂ hq
    induction q₁, q₂ using Quotient.inductionOn₂' with
    | _ x₁ x₂ =>
      rw [LieSubmodule.Quotient.is_quotient_mk, LieSubmodule.Quotient.is_quotient_mk] at hq ⊢
      rw [Submodule.Quotient.eq]
      exact (LieSubmodule.mem_inf _ _ _).mpr
        ⟨(Submodule.Quotient.eq α.I.toSubmodule).mp (congrArg Prod.fst hq),
         (Submodule.Quotient.eq β.I.toSubmodule).mp (congrArg Prod.snd hq)⟩
  { I := α.I ⊓ β.I
    finiteDimensional := by
      have _ : FiniteDimensional k (F ⧸ α.I) := α.finiteDimensional
      have _ : FiniteDimensional k (F ⧸ β.I) := β.finiteDimensional
      exact FiniteDimensional.of_injective emb.toLinearMap hemb
    isNilpotent := by
      have _ : LieRing.IsNilpotent (F ⧸ α.I) := α.isNilpotent
      have _ : LieRing.IsNilpotent (F ⧸ β.I) := β.isNilpotent
      let c₁ : ℕ :=
        Classical.choose ((LieModule.isNilpotent_iff k (F ⧸ α.I) (F ⧸ α.I)).mp α.isNilpotent)
      have hc₁ : LieModule.lowerCentralSeries k (F ⧸ α.I) (F ⧸ α.I) c₁ = ⊥ :=
        Classical.choose_spec ((LieModule.isNilpotent_iff k (F ⧸ α.I) (F ⧸ α.I)).mp α.isNilpotent)
      let c₂ : ℕ :=
        Classical.choose ((LieModule.isNilpotent_iff k (F ⧸ β.I) (F ⧸ β.I)).mp β.isNilpotent)
      have hc₂ : LieModule.lowerCentralSeries k (F ⧸ β.I) (F ⧸ β.I) c₂ = ⊥ :=
        Classical.choose_spec ((LieModule.isNilpotent_iff k (F ⧸ β.I) (F ⧸ β.I)).mp β.isNilpotent)
      have _ : LieRing.IsNilpotent ((F ⧸ α.I) × (F ⧸ β.I)) := by
        refine (LieModule.isNilpotent_iff k ((F ⧸ α.I) × (F ⧸ β.I))
          ((F ⧸ α.I) × (F ⧸ β.I))).mpr ⟨max c₁ c₂, eq_bot_iff.mpr fun z hz ↦ ?_⟩
        have h1 : z.1 ∈ LieModule.lowerCentralSeries k (F ⧸ α.I) (F ⧸ α.I) c₁ :=
          LieModule.antitone_lowerCentralSeries k (F ⧸ α.I) (F ⧸ α.I) (le_max_left c₁ c₂)
            (LieIdeal.map_lowerCentralSeries_le (max c₁ c₂)
              (f := LieHom.fst k (F ⧸ α.I) (F ⧸ β.I)) (LieIdeal.mem_map hz))
        have h2 : z.2 ∈ LieModule.lowerCentralSeries k (F ⧸ β.I) (F ⧸ β.I) c₂ :=
          LieModule.antitone_lowerCentralSeries k (F ⧸ β.I) (F ⧸ β.I) (le_max_right c₁ c₂)
            (LieIdeal.map_lowerCentralSeries_le (max c₁ c₂)
              (f := LieHom.snd k (F ⧸ α.I) (F ⧸ β.I)) (LieIdeal.mem_map hz))
        rw [hc₁] at h1
        rw [hc₂] at h2
        exact Prod.ext h1 h2
      exact Function.Injective.lieAlgebra_isNilpotent hemb
    isOpen_comap j := by
      have hset : (((α.I ⊓ β.I).comap (ι j) : LieIdeal k (L j)) : Set (L j)) =
          ((α.I.comap (ι j) : LieIdeal k (L j)) : Set (L j)) ∩
          ((β.I.comap (ι j) : LieIdeal k (L j)) : Set (L j)) := by
        ext x
        rfl
      rw [hset]
      exact (α.isOpen_comap j).inter (β.isOpen_comap j) }

private lemma AdmissibleLieQuot.inf_le_left {k : Type u} [Field k] {F : Type u}
    [LieRing F] [LieAlgebra k F] {κ : Type*} {L : κ → Type u}
    [∀ j, LieRing (L j)] [∀ j, LieAlgebra k (L j)] [∀ j, TopologicalSpace (L j)]
    {ι : ∀ j : κ, L j →ₗ⁅k⁆ F} (α β : AdmissibleLieQuot k L ι) :
    α.inf β ≤ α :=
  (_root_.inf_le_left : α.I ⊓ β.I ≤ α.I)

private lemma AdmissibleLieQuot.inf_le_right {k : Type u} [Field k] {F : Type u}
    [LieRing F] [LieAlgebra k F] {κ : Type*} {L : κ → Type u}
    [∀ j, LieRing (L j)] [∀ j, LieAlgebra k (L j)] [∀ j, TopologicalSpace (L j)]
    {ι : ∀ j : κ, L j →ₗ⁅k⁆ F} (α β : AdmissibleLieQuot k L ι) :
    α.inf β ≤ β :=
  (_root_.inf_le_right : α.I ⊓ β.I ≤ β.I)

/-- Pronilpotent completion of `F` relative to a family of `k`-Lie homomorphisms
`ι j : L j →ₗ⁅k⁆ F`. -/
@[expose]
def RelPronilpotentLimit (k : Type u) [Field k] {F : Type u}
    [LieRing F] [LieAlgebra k F] {κ : Type*} (L : κ → Type u)
    [∀ j, LieRing (L j)] [∀ j, LieAlgebra k (L j)] [∀ j, TopologicalSpace (L j)]
    (ι : ∀ j : κ, L j →ₗ⁅k⁆ F) : Type u :=
  { x : ∀ α : AdmissibleLieQuot k L ι, F ⧸ α.I //
    ∀ (α β : AdmissibleLieQuot k L ι) (h : α ≤ β),
      lieIdealMapQ α.I β.I LieHom.id h (x α) = x β }

section RelPronilpotentInstances

variable {k : Type u} [Field k] {F : Type u} [LieRing F] [LieAlgebra k F]
  {κ : Type*} {L : κ → Type u} [∀ j, LieRing (L j)] [∀ j, LieAlgebra k (L j)]
  [∀ j, TopologicalSpace (L j)] {ι : ∀ j : κ, L j →ₗ⁅k⁆ F}

@[ext]
theorem RelPronilpotentLimit.ext {a b : RelPronilpotentLimit k L ι}
    (h : ∀ α, a.1 α = b.1 α) : a = b :=
  Subtype.ext (funext h)

instance : Zero (RelPronilpotentLimit k L ι) := ⟨⟨0, fun _ _ _ ↦ map_zero _⟩⟩
instance : Add (RelPronilpotentLimit k L ι) :=
  ⟨fun a b ↦ ⟨a.1 + b.1, fun α β h ↦ by simp [a.2 α β h, b.2 α β h]⟩⟩
instance : Neg (RelPronilpotentLimit k L ι) :=
  ⟨fun a ↦ ⟨-a.1, fun α β h ↦ by simp [a.2 α β h]⟩⟩
instance : Sub (RelPronilpotentLimit k L ι) :=
  ⟨fun a b ↦ ⟨a.1 - b.1, fun α β h ↦ by simp [a.2 α β h, b.2 α β h]⟩⟩
instance : AddCommGroup (RelPronilpotentLimit k L ι) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := by ext α; exact add_assoc _ _ _
  zero_add _ := by ext α; exact zero_add _
  add_zero _ := by ext α; exact add_zero _
  neg_add_cancel _ := by ext α; exact neg_add_cancel _
  add_comm _ _ := by ext α; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext α; exact sub_eq_add_neg _ _
instance : Module k (RelPronilpotentLimit k L ι) where
  smul c a := ⟨c • a.1, fun α β h ↦ by simp [a.2 α β h]⟩
  one_smul _ := by ext α; exact one_smul k _
  mul_smul c d a := by ext α; exact mul_smul c d (a.1 α)
  smul_zero c := by ext α; exact smul_zero c
  smul_add c a b := by ext α; exact smul_add c (a.1 α) (b.1 α)
  add_smul c d a := by ext α; exact add_smul c d (a.1 α)
  zero_smul a := by ext α; exact zero_smul k (a.1 α)
instance : LieRing (RelPronilpotentLimit k L ι) where
  bracket a b := ⟨fun α ↦ ⁅a.1 α, b.1 α⁆, fun α β h ↦ by simp [a.2 α β h, b.2 α β h]⟩
  add_lie a b c := by ext α; exact add_lie (a.1 α) (b.1 α) (c.1 α)
  lie_add a b c := by ext α; exact lie_add (a.1 α) (b.1 α) (c.1 α)
  lie_self a := by ext α; exact lie_self (a.1 α)
  leibniz_lie a b c := by ext α; exact leibniz_lie (a.1 α) (b.1 α) (c.1 α)
instance : LieAlgebra k (RelPronilpotentLimit k L ι) where
  lie_smul c a b := by ext α; exact lie_smul c (a.1 α) (b.1 α)
instance : TopologicalSpace (RelPronilpotentLimit k L ι) :=
  @TopologicalSpace.induced _ (∀ α : AdmissibleLieQuot k L ι, F ⧸ α.I) Subtype.val
    (@Pi.topologicalSpace _ _ (fun _ ↦ ⊥))

end RelPronilpotentInstances

/-- Canonical `k`-Lie homomorphism `F →ₗ⁅k⁆ RelPronilpotentLimit k L ι`. -/
@[expose]
def relPronilpotentOfLie (k : Type u) [Field k] {F : Type u}
    [LieRing F] [LieAlgebra k F] {κ : Type*} (L : κ → Type u)
    [∀ j, LieRing (L j)] [∀ j, LieAlgebra k (L j)] [∀ j, TopologicalSpace (L j)]
    (ι : ∀ j : κ, L j →ₗ⁅k⁆ F) : F →ₗ⁅k⁆ RelPronilpotentLimit k L ι where
  toFun z := ⟨fun α ↦ α.I.mkQ z, fun _ _ _ ↦ rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  map_lie' := rfl

/-- The image of `relPronilpotentOfLie k L ι` is dense in `RelPronilpotentLimit k L ι`. -/
theorem denseRange_relPronilpotentOfLie (k : Type u) [Field k] {F : Type u}
    [LieRing F] [LieAlgebra k F] {κ : Type*} (L : κ → Type u)
    [∀ j, LieRing (L j)] [∀ j, LieAlgebra k (L j)] [∀ j, TopologicalSpace (L j)]
    (ι : ∀ j : κ, L j →ₗ⁅k⁆ F) :
    DenseRange (relPronilpotentOfLie k L ι) := by
  classical
  let _ : ∀ α : AdmissibleLieQuot k L ι, TopologicalSpace (F ⧸ α.I) := fun _ ↦ ⊥
  rw [DenseRange, dense_iff_inter_open]
  rintro U hU ⟨⟨spc, hspc⟩, huU⟩
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hVopen, rfl⟩ := hU
  rw [isOpen_pi_iff] at hVopen
  obtain ⟨S, P, hP0, hSP⟩ := hVopen spc huU
  have hex : ∃ α₀ : AdmissibleLieQuot k L ι, ∀ α ∈ S, α₀ ≤ α := by
    clear hSP hP0
    induction S using Finset.induction_on with
    | empty => exact ⟨AdmissibleLieQuot.top k L ι, by simp⟩
    | @insert a t _ ih =>
      obtain ⟨α₁, hα₁⟩ := ih
      refine ⟨α₁.inf a, fun b hb ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with hba | ht
      · rw [hba]; exact α₁.inf_le_right a
      · exact (α₁.inf_le_left a).trans (hα₁ b ht)
  obtain ⟨α₀, hle⟩ := hex
  obtain ⟨z, hz⟩ := LieIdeal.surjective_mkQ α₀.I (spc α₀)
  refine ⟨relPronilpotentOfLie k L ι z, ⟨hSP fun α hα ↦ ?_, z, rfl⟩⟩
  change α.I.mkQ z ∈ P α
  have htr : lieIdealMapQ α₀.I α.I LieHom.id (hle α hα) (α₀.I.mkQ z) = α.I.mkQ z := rfl
  rw [← htr, hz, hspc α₀ α (hle α hα)]
  exact (hP0 α hα).2

/-- Factor inclusion `L j →ₗ⁅k⁆ RelPronilpotentLimit k L ι`. -/
@[expose]
def relPronilpotentOfFactor (k : Type u) [Field k] {F : Type u}
    [LieRing F] [LieAlgebra k F] {κ : Type*} (L : κ → Type u)
    [∀ j, LieRing (L j)] [∀ j, LieAlgebra k (L j)] [∀ j, TopologicalSpace (L j)]
    (ι : ∀ j : κ, L j →ₗ⁅k⁆ F) (j : κ) : L j →ₗ⁅k⁆ RelPronilpotentLimit k L ι :=
  (relPronilpotentOfLie k L ι).comp (ι j)

/-- Continuity of `relPronilpotentOfFactor k L ι j`. -/
theorem continuous_relPronilpotentOfFactor (k : Type u) [Field k] {F : Type u}
    [LieRing F] [LieAlgebra k F] {κ : Type*} (L : κ → Type u)
    [∀ j, LieRing (L j)] [∀ j, LieAlgebra k (L j)] [∀ j, TopologicalSpace (L j)]
    (hL : ∀ j, IsTopologicalAddGroup (L j))
    (ι : ∀ j : κ, L j →ₗ⁅k⁆ F) (j : κ) :
    Continuous (relPronilpotentOfFactor k L ι j) := by
  have _ : IsTopologicalAddGroup (L j) := hL j
  let _ : ∀ α : AdmissibleLieQuot k L ι, TopologicalSpace (F ⧸ α.I) := fun _ ↦ ⊥
  have _ : ∀ α : AdmissibleLieQuot k L ι, DiscreteTopology (F ⧸ α.I) := fun _ ↦ ⟨rfl⟩
  rw [continuous_induced_rng, continuous_pi_iff]
  intro α
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, nhds_discrete (F ⧸ α.I), Filter.tendsto_pure]
  have hopen : IsOpen ((fun y : L j ↦ y - x₀) ⁻¹'
      ((α.I.comap (ι j) : LieIdeal k (L j)) : Set (L j))) :=
    (α.isOpen_comap j).preimage (continuous_id.sub continuous_const)
  refine Filter.mem_of_superset
    (hopen.mem_nhds (by simp [(α.I.comap (ι j)).zero_mem])) fun y hy ↦ ?_
  change (Submodule.Quotient.mk (ι j y) : F ⧸ α.I.toSubmodule) = Submodule.Quotient.mk (ι j x₀)
  refine (Submodule.Quotient.eq α.I.toSubmodule).mpr ?_
  rw [← map_sub]
  exact hy

/-- `RelPronilpotentLimit k L ι` is a pronilpotent `k`-Lie algebra. -/
theorem isPronilpotentLieAlg_relPronilpotentLimit (k : Type u) [Field k] {F : Type u}
    [LieRing F] [LieAlgebra k F] {κ : Type*} (L : κ → Type u)
    [∀ j, LieRing (L j)] [∀ j, LieAlgebra k (L j)] [∀ j, TopologicalSpace (L j)]
    (ι : ∀ j : κ, L j →ₗ⁅k⁆ F) :
    IsPronilpotentLieAlg k (RelPronilpotentLimit k L ι) := by
  classical
  let 𝔏 := RelPronilpotentLimit k L ι
  let _ : ∀ α : AdmissibleLieQuot k L ι, TopologicalSpace (F ⧸ α.I) := fun _ ↦ ⊥
  have _ : ∀ α : AdmissibleLieQuot k L ι, DiscreteTopology (F ⧸ α.I) := fun _ ↦ ⟨rfl⟩
  have hAdd : IsTopologicalAddGroup 𝔏 :=
    { continuous_add := by
        rw [continuous_induced_rng, continuous_pi_iff]; intro α
        have hpair : Continuous (fun p : 𝔏 × 𝔏 ↦ (p.1.1 α, p.2.1 α)) :=
          (((continuous_apply α).comp continuous_induced_dom).comp continuous_fst).prodMk
            (((continuous_apply α).comp continuous_induced_dom).comp continuous_snd)
        exact (continuous_of_discreteTopology
          (f := fun q : (F ⧸ α.I) × (F ⧸ α.I) ↦ q.1 + q.2)).comp hpair
      continuous_neg := by
        rw [continuous_induced_rng, continuous_pi_iff]; intro α
        exact (continuous_of_discreteTopology (f := fun z : F ⧸ α.I ↦ -z)).comp
          ((continuous_apply α).comp continuous_induced_dom) }
  have hSmul : ContinuousConstSMul k 𝔏 :=
    { continuous_const_smul := fun c ↦ by
        rw [continuous_induced_rng, continuous_pi_iff]; intro α
        exact (continuous_of_discreteTopology (f := fun z : F ⧸ α.I ↦ c • z)).comp
          ((continuous_apply α).comp continuous_induced_dom) }
  have hT2 : T2Space 𝔏 :=
    ⟨fun a b h ↦ by
      obtain ⟨U, V, hU, hV, ha, hb, hUV⟩ := t2_separation (Subtype.coe_ne_coe.mpr h)
      exact ⟨Subtype.val ⁻¹' U, Subtype.val ⁻¹' V,
        hU.preimage continuous_induced_dom, hV.preimage continuous_induced_dom,
        ha, hb, hUV.preimage Subtype.val⟩⟩
  let coordHom (α : AdmissibleLieQuot k L ι) : 𝔏 →ₗ⁅k⁆ (F ⧸ α.I) :=
    { toFun := fun x ↦ x.1 α, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, map_lie' := rfl }
  have hcoord_cont (α : AdmissibleLieQuot k L ι) : Continuous (coordHom α) :=
    (continuous_apply α).comp continuous_induced_dom
  let quotIdeal (α : AdmissibleLieQuot k L ι) : OpenNilpotentIdeal k 𝔏 :=
    let eα : (𝔏 ⧸ (coordHom α).ker) →ₗ⁅k⁆ (F ⧸ α.I) :=
      lieIdealLift (coordHom α).ker (coordHom α) fun _ h ↦ h
    have heα : Function.Injective eα := by
      intro q₁ q₂ hq
      induction q₁, q₂ using Quotient.inductionOn₂' with
      | _ x₁ x₂ =>
        rw [LieSubmodule.Quotient.is_quotient_mk, LieSubmodule.Quotient.is_quotient_mk] at hq ⊢
        rw [Submodule.Quotient.eq]
        exact (LieHom.mem_ker (f := coordHom α)).mpr (sub_eq_zero.mpr hq)
    have _ : FiniteDimensional k (F ⧸ α.I) := α.finiteDimensional
    have _ : LieRing.IsNilpotent (F ⧸ α.I) := α.isNilpotent
    { ideal := (coordHom α).ker
      isOpen := (isOpen_discrete {0}).preimage (hcoord_cont α)
      finiteDimensional := FiniteDimensional.of_injective eα.toLinearMap heα
      isNilpotent := Function.Injective.lieAlgebra_isNilpotent heα }
  have hex_quot : ∀ {U : Set 𝔏}, IsOpen U → (0 : 𝔏) ∈ U →
      ∃ α₀ : AdmissibleLieQuot k L ι, ∀ x : 𝔏, x.1 α₀ = 0 → x ∈ U := by
    intro U hU h0U
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hVopen, rfl⟩ := hU
    rw [isOpen_pi_iff] at hVopen
    obtain ⟨S, P, hP0, hSP⟩ := hVopen (0 : 𝔏).1 h0U
    have hex : ∃ α₀ : AdmissibleLieQuot k L ι, ∀ α ∈ S, α₀ ≤ α := by
      clear hSP hP0
      induction S using Finset.induction_on with
      | empty => exact ⟨AdmissibleLieQuot.top k L ι, by simp⟩
      | @insert a t _ ih =>
        obtain ⟨α₁, hα₁⟩ := ih
        refine ⟨α₁.inf a, fun b hb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with hba | ht
        · rw [hba]; exact α₁.inf_le_right a
        · exact (α₁.inf_le_left a).trans (hα₁ b ht)
    obtain ⟨α₀, hle⟩ := hex
    refine ⟨α₀, fun x hx ↦ hSP fun α hα ↦ ?_⟩
    change x.1 α ∈ P α
    rw [← x.2 α₀ α (hle α hα), hx, map_zero]
    exact (hP0 α hα).2
  refine ⟨hAdd, hSmul, hT2, ?_, ?_⟩
  · intro U hU
    obtain ⟨V, hVU, hVopen, h0V⟩ := mem_nhds_iff.mp hU
    obtain ⟨α₀, hα₀⟩ := hex_quot hVopen h0V
    exact ⟨quotIdeal α₀, fun x hx ↦ hVU (hα₀ x hx)⟩
  · let _ : ∀ J : OpenNilpotentIdeal k 𝔏, TopologicalSpace (𝔏 ⧸ J.ideal) := fun _ ↦ ⊥
    have _ : ∀ J : OpenNilpotentIdeal k 𝔏, DiscreteTopology (𝔏 ⧸ J.ideal) := fun _ ↦ ⟨rfl⟩
    let eα (α : AdmissibleLieQuot k L ι) : (𝔏 ⧸ (quotIdeal α).ideal) →ₗ⁅k⁆ (F ⧸ α.I) :=
      lieIdealLift (quotIdeal α).ideal (coordHom α) fun _ h ↦ h
    have heα_inj (α : AdmissibleLieQuot k L ι) : Function.Injective (eα α) := by
      intro q₁ q₂ hq
      induction q₁, q₂ using Quotient.inductionOn₂' with
      | _ x₁ x₂ =>
        rw [LieSubmodule.Quotient.is_quotient_mk, LieSubmodule.Quotient.is_quotient_mk] at hq ⊢
        rw [Submodule.Quotient.eq]
        exact (LieHom.mem_ker (f := coordHom α)).mpr (sub_eq_zero.mpr hq)
    let invFun : PronilpotentLimit k 𝔏 → 𝔏 := fun t ↦
      ⟨fun α ↦ eα α (t.1 (quotIdeal α)), fun α β h ↦ by
        have hJ : (quotIdeal α).ideal ≤ (quotIdeal β).ideal := fun x hx ↦ by
          change x.1 β = 0
          rw [← x.2 α β h, show x.1 α = 0 from hx, map_zero]
        have hcompat := t.2 (quotIdeal α) (quotIdeal β) hJ
        obtain ⟨y, hy⟩ := LieIdeal.surjective_mkQ (quotIdeal α).ideal (t.1 (quotIdeal α))
        have hyβ : (quotIdeal β).ideal.mkQ y = t.1 (quotIdeal β) := by
          rw [← hcompat, ← hy]
          rfl
        dsimp only
        rw [← hy, ← hyβ]
        exact y.2 α β h⟩
    refine Homeomorph.isHomeomorph
      { toFun := toPronilpotentLimit k 𝔏
        invFun := invFun
        left_inv := fun x ↦ by
          ext α
          rfl
        right_inv := fun t ↦ by
          ext K
          obtain ⟨α₀, hα₀⟩ := hex_quot K.isOpen K.ideal.zero_mem
          have hle : (quotIdeal α₀).ideal ≤ K.ideal := fun x hx ↦ hα₀ x hx
          have hq₀ : (toPronilpotentLimit k 𝔏 (invFun t)).1 (quotIdeal α₀) = t.1 (quotIdeal α₀) :=
            heα_inj α₀ rfl
          rw [← t.2 (quotIdeal α₀) K hle, ← hq₀]
          rfl
        continuous_toFun := continuous_toPronilpotentLimit_aux k 𝔏
        continuous_invFun := by
          rw [continuous_induced_rng, continuous_pi_iff]
          intro α
          exact (continuous_of_discreteTopology (f := eα α)).comp
            ((continuous_apply (quotIdeal α)).comp continuous_induced_dom) }

/-- Universal extension `RelPronilpotentLimit k L ι →ₗ⁅k⁆ 𝔐` into a pronilpotent `k`-Lie
algebra `𝔐`. -/
@[expose]
def relPronilpotentLiftHom (k : Type u) [Field k] {F : Type u}
    [LieRing F] [LieAlgebra k F] {κ : Type*} {L : κ → Type u}
    [∀ j, LieRing (L j)] [∀ j, LieAlgebra k (L j)] [∀ j, TopologicalSpace (L j)]
    {ι : ∀ j : κ, L j →ₗ⁅k⁆ F} {𝔐 : Type w} [LieRing 𝔐] [LieAlgebra k 𝔐]
    [TopologicalSpace 𝔐] (h𝔐 : IsPronilpotentLieAlg k 𝔐)
    (f₀ : F →ₗ⁅k⁆ 𝔐) (hf : ∀ j : κ, Continuous (f₀.comp (ι j))) :
    RelPronilpotentLimit k L ι →ₗ⁅k⁆ 𝔐 :=
  let αOf (K : OpenNilpotentIdeal k 𝔐) : AdmissibleLieQuot k L ι :=
    { I := K.ideal.comap f₀
      finiteDimensional := by
        have _ : FiniteDimensional k (𝔐 ⧸ K.ideal) := K.finiteDimensional
        refine FiniteDimensional.of_injective
          (lieIdealMapQ (K.ideal.comap f₀) K.ideal f₀ le_rfl).toLinearMap ?_
        intro q₁ q₂ hq
        induction q₁, q₂ using Quotient.inductionOn₂' with
        | _ x₁ x₂ =>
          rw [LieSubmodule.Quotient.is_quotient_mk, LieSubmodule.Quotient.is_quotient_mk] at hq ⊢
          rw [Submodule.Quotient.eq]
          change f₀ (x₁ - x₂) ∈ K.ideal
          rw [map_sub]
          exact (Submodule.Quotient.eq K.ideal.toSubmodule).mp hq
      isNilpotent := by
        have _ : LieRing.IsNilpotent (𝔐 ⧸ K.ideal) := K.isNilpotent
        refine Function.Injective.lieAlgebra_isNilpotent
          (f := lieIdealMapQ (K.ideal.comap f₀) K.ideal f₀ le_rfl) fun q₁ q₂ hq ↦ ?_
        induction q₁, q₂ using Quotient.inductionOn₂' with
        | _ x₁ x₂ =>
          rw [LieSubmodule.Quotient.is_quotient_mk, LieSubmodule.Quotient.is_quotient_mk] at hq ⊢
          rw [Submodule.Quotient.eq]
          change f₀ (x₁ - x₂) ∈ K.ideal
          rw [map_sub]
          exact (Submodule.Quotient.eq K.ideal.toSubmodule).mp hq
      isOpen_comap j := K.isOpen.preimage (hf j) }
  let toLim : RelPronilpotentLimit k L ι →ₗ⁅k⁆ PronilpotentLimit k 𝔐 :=
    { toFun := fun x ↦
        ⟨fun K ↦ lieIdealMapQ (αOf K).I K.ideal f₀ le_rfl (x.1 (αOf K)),
         fun K₁ K₂ hK ↦ by
          have hle : αOf K₁ ≤ αOf K₂ := fun _ hx ↦ hK hx
          have hcompat := x.2 (αOf K₁) (αOf K₂) hle
          obtain ⟨y, hy⟩ := LieIdeal.surjective_mkQ (αOf K₁).I (x.1 (αOf K₁))
          have hy₂ : (αOf K₂).I.mkQ y = x.1 (αOf K₂) := by
            rw [← hcompat, ← hy]
            rfl
          change OpenNilpotentIdeal.transition hK
            (lieIdealMapQ (αOf K₁).I K₁.ideal f₀ le_rfl (x.1 (αOf K₁))) =
            lieIdealMapQ (αOf K₂).I K₂.ideal f₀ le_rfl (x.1 (αOf K₂))
          rw [← hy, ← hy₂]
          rfl⟩
      map_add' := fun _ _ ↦ by ext K; exact map_add _ _ _
      map_smul' := fun c a ↦ by
        ext K
        exact map_smul (lieIdealMapQ (αOf K).I K.ideal f₀ le_rfl) c (a.1 (αOf K))
      map_lie' := fun {_ _} ↦ by ext K; exact LieHom.map_lie _ _ _ }
  h𝔐.toLimitLieEquiv.symm.toLieHom.comp toLim

/-- Continuity of `relPronilpotentLiftHom`. -/
theorem continuous_relPronilpotentLiftHom (k : Type u) [Field k] {F : Type u}
    [LieRing F] [LieAlgebra k F] {κ : Type*} {L : κ → Type u}
    [∀ j, LieRing (L j)] [∀ j, LieAlgebra k (L j)] [∀ j, TopologicalSpace (L j)]
    {ι : ∀ j : κ, L j →ₗ⁅k⁆ F} {𝔐 : Type w} [LieRing 𝔐] [LieAlgebra k 𝔐]
    [TopologicalSpace 𝔐] (h𝔐 : IsPronilpotentLieAlg k 𝔐)
    (f₀ : F →ₗ⁅k⁆ 𝔐) (hf : ∀ j : κ, Continuous (f₀.comp (ι j))) :
    Continuous (relPronilpotentLiftHom k h𝔐 f₀ hf) := by
  let _ : ∀ α : AdmissibleLieQuot k L ι, TopologicalSpace (F ⧸ α.I) := fun _ ↦ ⊥
  let _ : ∀ K : OpenNilpotentIdeal k 𝔐, TopologicalSpace (𝔐 ⧸ K.ideal) := fun _ ↦ ⊥
  let _ : ∀ K : OpenNilpotentIdeal k 𝔐, TopologicalSpace (F ⧸ K.ideal.comap f₀) := fun _ ↦ ⊥
  have _ : ∀ K : OpenNilpotentIdeal k 𝔐, DiscreteTopology (F ⧸ K.ideal.comap f₀) :=
    fun _ ↦ ⟨rfl⟩
  refine h𝔐.toLimitHomeomorph.symm.continuous.comp ?_
  rw [continuous_induced_rng, continuous_pi_iff]
  intro K
  exact (continuous_of_discreteTopology
    (f := lieIdealMapQ (K.ideal.comap f₀) K.ideal f₀ le_rfl)).comp
    ((continuous_apply _).comp continuous_induced_dom)

/-- Beta rule for `relPronilpotentLiftHom` on factor inclusions. -/
theorem relPronilpotentOfFactor_comp_liftHom (k : Type u) [Field k] {F : Type u}
    [LieRing F] [LieAlgebra k F] {κ : Type*} {L : κ → Type u}
    [∀ j, LieRing (L j)] [∀ j, LieAlgebra k (L j)] [∀ j, TopologicalSpace (L j)]
    {ι : ∀ j : κ, L j →ₗ⁅k⁆ F} {𝔐 : Type w} [LieRing 𝔐] [LieAlgebra k 𝔐]
    [TopologicalSpace 𝔐] (h𝔐 : IsPronilpotentLieAlg k 𝔐)
    (f₀ : F →ₗ⁅k⁆ 𝔐) (hf : ∀ j : κ, Continuous (f₀.comp (ι j))) (j : κ) :
    (relPronilpotentLiftHom k h𝔐 f₀ hf).comp (relPronilpotentOfFactor k L ι j) =
      f₀.comp (ι j) := by
  ext u
  apply h𝔐.toLimitHomeomorph.injective
  ext K
  change (toPronilpotentLimit k 𝔐 (h𝔐.toLimitHomeomorph.symm _)).1 K = K.ideal.mkQ (f₀ (ι j u))
  have h1 : toPronilpotentLimit k 𝔐 (h𝔐.toLimitHomeomorph.symm
      (⟨fun K' ↦ K'.ideal.mkQ (f₀ (ι j u)), fun _ _ _ ↦ rfl⟩ : PronilpotentLimit k 𝔐)) =
      ⟨fun K' ↦ K'.ideal.mkQ (f₀ (ι j u)), fun _ _ _ ↦ rfl⟩ :=
    h𝔐.toLimitHomeomorph.apply_symm_apply _
  exact congrFun (congrArg Subtype.val h1) K

/-- Two-element family of prounipotent groups `Bool.rec U V` for binary coproducts. -/
@[expose]
def binProunipotent {k : Type u} [Field k] (U V : ProunipotentGrpCat.{u} k) :
    Bool → ProunipotentGrpCat.{u} k
  | false => U
  | true => V

/-- Two-element family of Lie algebras `(binProunipotent U V b).lie` for binary coproducts. -/
abbrev binLieFactors {k : Type u} [Field k] (U V : ProunipotentGrpCat.{u} k) (b : Bool) :
    Type u :=
  (binProunipotent U V b).lie

/-- Binary coproduct `U ⨿ V` in `ProunipotentGrpCat.{u} k`. -/
@[expose]
def prounipotentCoprodObj {k : Type u} [Field k] (U V : ProunipotentGrpCat.{u} k) :
    ProunipotentGrpCat.{u} k where
  lie := RelPronilpotentLimit k (binLieFactors U V) (FreeLieCoprod.inl k (binLieFactors U V))
  isPronilpotent :=
    isPronilpotentLieAlg_relPronilpotentLimit k (binLieFactors U V)
      (FreeLieCoprod.inl k (binLieFactors U V))

/-- Left coproduct inclusion `U ⟶ prounipotentCoprodObj U V`. -/
@[expose]
def prounipotentCoprodInl {k : Type u} [Field k] (U V : ProunipotentGrpCat.{u} k) :
    U ⟶ prounipotentCoprodObj U V :=
  ⟨relPronilpotentOfFactor k (binLieFactors U V) (FreeLieCoprod.inl k (binLieFactors U V)) false,
    continuous_relPronilpotentOfFactor k (binLieFactors U V)
      (fun b ↦ (binProunipotent U V b).isPronilpotent.1)
      (FreeLieCoprod.inl k (binLieFactors U V)) false⟩

/-- Right coproduct inclusion `V ⟶ prounipotentCoprodObj U V`. -/
@[expose]
def prounipotentCoprodInr {k : Type u} [Field k] (U V : ProunipotentGrpCat.{u} k) :
    V ⟶ prounipotentCoprodObj U V :=
  ⟨relPronilpotentOfFactor k (binLieFactors U V) (FreeLieCoprod.inl k (binLieFactors U V)) true,
    continuous_relPronilpotentOfFactor k (binLieFactors U V)
      (fun b ↦ (binProunipotent U V b).isPronilpotent.1)
      (FreeLieCoprod.inl k (binLieFactors U V)) true⟩

private def binCoprodFam {k : Type u} [Field k] {U V X : ProunipotentGrpCat.{u} k}
    (f : U ⟶ X) (g : V ⟶ X) : ∀ b : Bool, binLieFactors U V b →ₗ⁅k⁆ X.lie
  | false => f.1
  | true => g.1

private lemma continuous_binLieCoprod_lift {k : Type u} [Field k]
    {U V X : ProunipotentGrpCat.{u} k} (f : U ⟶ X) (g : V ⟶ X) (b : Bool) :
    Continuous ((FreeLieCoprod.lift k (binLieFactors U V) (binCoprodFam f g)).comp
      (FreeLieCoprod.inl k (binLieFactors U V) b)) := by
  have heq : (FreeLieCoprod.lift k (binLieFactors U V) (binCoprodFam f g)).comp
      (FreeLieCoprod.inl k (binLieFactors U V) b) = binCoprodFam f g b :=
    LieHom.ext fun x ↦ (LieHom.comp_apply _ _ x).trans
      (FreeLieCoprod.lift_inl k (binLieFactors U V) (binCoprodFam f g) b x)
  rw [heq]
  cases b with
  | false => exact f.2
  | true => exact g.2

/-- Universal copairing `prounipotentCoprodObj U V ⟶ X`. -/
@[expose]
def prounipotentCoprodDesc {k : Type u} [Field k] {U V X : ProunipotentGrpCat.{u} k}
    (f : U ⟶ X) (g : V ⟶ X) : prounipotentCoprodObj U V ⟶ X :=
  let fam : ∀ b : Bool, binLieFactors U V b →ₗ⁅k⁆ X.lie
    | false => f.1
    | true => g.1
  have hfam : ∀ b : Bool, Continuous
      ((FreeLieCoprod.lift k (binLieFactors U V) fam).comp
        (FreeLieCoprod.inl k (binLieFactors U V) b)) := by
    intro b
    have heq : (FreeLieCoprod.lift k (binLieFactors U V) fam).comp
        (FreeLieCoprod.inl k (binLieFactors U V) b) = fam b :=
      LieHom.ext fun x ↦ (LieHom.comp_apply _ _ x).trans
        (FreeLieCoprod.lift_inl k (binLieFactors U V) fam b x)
    rw [heq]
    cases b with
    | false => exact f.2
    | true => exact g.2
  ⟨relPronilpotentLiftHom k X.isPronilpotent
      (FreeLieCoprod.lift k (binLieFactors U V) fam) hfam,
    continuous_relPronilpotentLiftHom k X.isPronilpotent
      (FreeLieCoprod.lift k (binLieFactors U V) fam) hfam⟩

theorem prounipotentCoprodInl_desc {k : Type u} [Field k] {U V X : ProunipotentGrpCat.{u} k}
    (f : U ⟶ X) (g : V ⟶ X) :
    prounipotentCoprodInl U V ≫ prounipotentCoprodDesc f g = f := by
  apply Subtype.ext
  dsimp only [prounipotentCoprodInl, prounipotentCoprodDesc]
  refine (relPronilpotentOfFactor_comp_liftHom k X.isPronilpotent
    (FreeLieCoprod.lift k (binLieFactors U V) (binCoprodFam f g))
    (continuous_binLieCoprod_lift f g) false).trans ?_
  ext x
  exact (LieHom.comp_apply _ _ x).trans
    (FreeLieCoprod.lift_inl k (binLieFactors U V) (binCoprodFam f g) false x)

theorem prounipotentCoprodInr_desc {k : Type u} [Field k] {U V X : ProunipotentGrpCat.{u} k}
    (f : U ⟶ X) (g : V ⟶ X) :
    prounipotentCoprodInr U V ≫ prounipotentCoprodDesc f g = g := by
  apply Subtype.ext
  dsimp only [prounipotentCoprodInr, prounipotentCoprodDesc]
  refine (relPronilpotentOfFactor_comp_liftHom k X.isPronilpotent
    (FreeLieCoprod.lift k (binLieFactors U V) (binCoprodFam f g))
    (continuous_binLieCoprod_lift f g) true).trans ?_
  ext x
  exact (LieHom.comp_apply _ _ x).trans
    (FreeLieCoprod.lift_inl k (binLieFactors U V) (binCoprodFam f g) true x)

theorem prounipotentCoprod_hom_ext {k : Type u} [Field k] {U V X : ProunipotentGrpCat.{u} k}
    {φ ψ : prounipotentCoprodObj U V ⟶ X}
    (hl : prounipotentCoprodInl U V ≫ φ = prounipotentCoprodInl U V ≫ ψ)
    (hr : prounipotentCoprodInr U V ≫ φ = prounipotentCoprodInr U V ≫ ψ) : φ = ψ := by
  have _ : T2Space X.lie := X.isPronilpotent.2.2.1
  apply Subtype.ext
  refine LieHom.ext fun z ↦ congrFun
    ((denseRange_relPronilpotentOfLie k (binLieFactors U V)
      (FreeLieCoprod.inl k (binLieFactors U V))).equalizer φ.2 ψ.2 (funext fun w ↦ ?_)) z
  have hcop : φ.1.comp (relPronilpotentOfLie k (binLieFactors U V)
      (FreeLieCoprod.inl k (binLieFactors U V))) =
      ψ.1.comp (relPronilpotentOfLie k (binLieFactors U V)
        (FreeLieCoprod.inl k (binLieFactors U V))) := by
    apply FreeLieCoprod.hom_ext
    intro b x
    cases b with
    | false => exact DFunLike.congr_fun (congrArg Subtype.val hl) x
    | true => exact DFunLike.congr_fun (congrArg Subtype.val hr) x
  exact DFunLike.congr_fun hcop w

/-- Indexed coproduct `∐_{j : ι} F j` in `ProunipotentGrpCat.{u} k`. -/
@[expose]
def prounipotentFinCoprodObj {k : Type u} [Field k] {ι : Type u}
    (F : ι → ProunipotentGrpCat.{u} k) : ProunipotentGrpCat.{u} k where
  lie := RelPronilpotentLimit k (fun j ↦ (F j).lie)
    (FreeLieCoprod.inl k (fun j ↦ (F j).lie))
  isPronilpotent :=
    isPronilpotentLieAlg_relPronilpotentLimit k (fun j ↦ (F j).lie)
      (FreeLieCoprod.inl k (fun j ↦ (F j).lie))

/-- Indexed coproduct inclusion `F j ⟶ prounipotentFinCoprodObj F`. -/
@[expose]
def prounipotentFinCoprodι {k : Type u} [Field k] {ι : Type u}
    (F : ι → ProunipotentGrpCat.{u} k) (j : ι) : F j ⟶ prounipotentFinCoprodObj F :=
  ⟨relPronilpotentOfFactor k (fun i ↦ (F i).lie)
    (FreeLieCoprod.inl k (fun i ↦ (F i).lie)) j,
    continuous_relPronilpotentOfFactor k (fun i ↦ (F i).lie)
      (fun i ↦ (F i).isPronilpotent.1) (FreeLieCoprod.inl k (fun i ↦ (F i).lie)) j⟩

private lemma continuous_finLieCoprod_lift {k : Type u} [Field k] {ι : Type u}
    {F : ι → ProunipotentGrpCat.{u} k} {X : ProunipotentGrpCat.{u} k}
    (f : ∀ j, F j ⟶ X) (j : ι) :
    Continuous ((FreeLieCoprod.lift k (fun i ↦ (F i).lie) fun i ↦ (f i).1).comp
      (FreeLieCoprod.inl k (fun i ↦ (F i).lie) j)) := by
  have heq : (FreeLieCoprod.lift k (fun i ↦ (F i).lie) fun i ↦ (f i).1).comp
      (FreeLieCoprod.inl k (fun i ↦ (F i).lie) j) = (f j).1 :=
    LieHom.ext fun x ↦ (LieHom.comp_apply _ _ x).trans
      (FreeLieCoprod.lift_inl k (fun i ↦ (F i).lie) (fun i ↦ (f i).1) j x)
  rw [heq]
  exact (f j).2

/-- Universal copairing `prounipotentFinCoprodObj F ⟶ X`. -/
@[expose]
def prounipotentFinCoprodDesc {k : Type u} [Field k] {ι : Type u}
    {F : ι → ProunipotentGrpCat.{u} k} {X : ProunipotentGrpCat.{u} k}
    (f : ∀ j, F j ⟶ X) : prounipotentFinCoprodObj F ⟶ X :=
  have hfam : ∀ j : ι, Continuous
      ((FreeLieCoprod.lift k (fun i ↦ (F i).lie) fun i ↦ (f i).1).comp
        (FreeLieCoprod.inl k (fun i ↦ (F i).lie) j)) := by
    intro j
    have heq : (FreeLieCoprod.lift k (fun i ↦ (F i).lie) fun i ↦ (f i).1).comp
        (FreeLieCoprod.inl k (fun i ↦ (F i).lie) j) = (f j).1 :=
      LieHom.ext fun x ↦ (LieHom.comp_apply _ _ x).trans
        (FreeLieCoprod.lift_inl k (fun i ↦ (F i).lie) (fun i ↦ (f i).1) j x)
    rw [heq]
    exact (f j).2
  ⟨relPronilpotentLiftHom k X.isPronilpotent
      (FreeLieCoprod.lift k (fun i ↦ (F i).lie) fun i ↦ (f i).1) hfam,
    continuous_relPronilpotentLiftHom k X.isPronilpotent
      (FreeLieCoprod.lift k (fun i ↦ (F i).lie) fun i ↦ (f i).1) hfam⟩

theorem prounipotentFinCoprodι_desc {k : Type u} [Field k] {ι : Type u}
    {F : ι → ProunipotentGrpCat.{u} k} {X : ProunipotentGrpCat.{u} k}
    (f : ∀ j, F j ⟶ X) (j : ι) :
    prounipotentFinCoprodι F j ≫ prounipotentFinCoprodDesc f = f j := by
  apply Subtype.ext
  dsimp only [prounipotentFinCoprodι, prounipotentFinCoprodDesc]
  refine (relPronilpotentOfFactor_comp_liftHom k X.isPronilpotent
    (FreeLieCoprod.lift k (fun i ↦ (F i).lie) fun i ↦ (f i).1)
    (continuous_finLieCoprod_lift f) j).trans ?_
  ext x
  exact (LieHom.comp_apply _ _ x).trans
    (FreeLieCoprod.lift_inl k (fun i ↦ (F i).lie) (fun i ↦ (f i).1) j x)

theorem prounipotentFinCoprod_hom_ext {k : Type u} [Field k] {ι : Type u}
    {F : ι → ProunipotentGrpCat.{u} k} {X : ProunipotentGrpCat.{u} k}
    {φ ψ : prounipotentFinCoprodObj F ⟶ X}
    (h : ∀ j, prounipotentFinCoprodι F j ≫ φ = prounipotentFinCoprodι F j ≫ ψ) : φ = ψ := by
  have _ : T2Space X.lie := X.isPronilpotent.2.2.1
  apply Subtype.ext
  refine LieHom.ext fun z ↦ congrFun
    ((denseRange_relPronilpotentOfLie k (fun i ↦ (F i).lie)
      (FreeLieCoprod.inl k (fun i ↦ (F i).lie))).equalizer φ.2 ψ.2 (funext fun w ↦ ?_)) z
  have hcop : φ.1.comp (relPronilpotentOfLie k (fun i ↦ (F i).lie)
      (FreeLieCoprod.inl k (fun i ↦ (F i).lie))) =
      ψ.1.comp (relPronilpotentOfLie k (fun i ↦ (F i).lie)
        (FreeLieCoprod.inl k (fun i ↦ (F i).lie))) :=
    FreeLieCoprod.hom_ext k (fun i ↦ (F i).lie) fun j x ↦
      DFunLike.congr_fun (congrArg Subtype.val (h j)) x
  exact DFunLike.congr_fun hcop w

end

end ProunipotentCategory

end Papers.arxiv_2609_21513
