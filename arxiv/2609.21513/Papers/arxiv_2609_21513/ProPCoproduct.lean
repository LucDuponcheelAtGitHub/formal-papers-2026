module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrey Mikhovich, "Continuous Comparison of Free Simplicial Prounipotent and Pro-p Resolutions",
arXiv:2609.21513 (v2), https://arxiv.org/abs/2609.21513. Original paper copyright (c) 2026 Andrey
Mikhovich, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.Free.Pointed.EmbeddingProblem
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Limit
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Surjective
import TauCeti.Topology.Algebra.Group.Profinite.Generation

/-!
# Free Pro-p Groups on Convergent Families, Projectivity, and Pro-p Coproducts

This module develops the pro-`p` category foundations for `arXiv:2609.21513v2`:

* The category `ProPGrpCat p` of profinite pro-`p` groups (`ProfiniteGrp` satisfying
  `TauCeti.IsProP p`) with continuous group homomorphisms, where epimorphisms are continuous
  surjective homomorphisms.
* The free pro-`p` group `freeProPObj p S` on a family indexed by `S` converging to `1`,
  realized via `TauCeti.freeProCPointed (TauCeti.finiteGroupClassP p) (∞ : OnePoint S)` with
  discrete `S`, together with its universal property for continuous pointed maps
  `(OnePoint S, ∞) → (P, 1)` and for convergent families `S → P`.
* Projective lifting (Proposition 2.3) for `freeProPObj p S` of arbitrary rank against
  continuous surjective homomorphisms of profinite pro-`p` groups.
* Binary and finite indexed coproducts (free pro-`p` products) `proPCoprod` and `finProPCoprod`
  constructed as inverse limits of admissible finite `p`-group quotients of the abstract free
  product (`Monoid.Coprod` and `Monoid.CoprodI`), together with the finite-partition decomposition
  Equation (1) (`freeProPObj.sumIso` and `freeProPObj.sigmaIso`).
* The Section 5 projectives-cover theorem (`exists_surjective_freeProPObj`): every profinite
  pro-`p` group `G` admits a continuous surjective homomorphism `freeProPObj p G ⟶ G`.

## Main definitions

* `Papers.arxiv_2609_21513.ProPGrpCat`: category of profinite pro-`p` groups.
* `Papers.arxiv_2609_21513.freeProPObj` and `Papers.arxiv_2609_21513.freeProPObj.of`: the free
  pro-`p` group `F_p(S)` on a convergent family and its canonical generators.
* `Papers.arxiv_2609_21513.freeProPObj.lift` and
  `Papers.arxiv_2609_21513.freeProPObj.liftConvergent`: universal extensions from continuous
  pointed maps `(OnePoint S, ∞) → (P, 1)` and convergent maps `S → P`.
* `Papers.arxiv_2609_21513.proPCoprod` and `Papers.arxiv_2609_21513.finProPCoprod`: binary and
  finite indexed coproducts in the category of profinite pro-`p` groups.
* `Papers.arxiv_2609_21513.freeProPObj.sumIso` and
  `Papers.arxiv_2609_21513.freeProPObj.sigmaIso`: canonical isomorphisms
  `F_p(S₁ ⊕ S₂) ≅ F_p(S₁) ⨿ F_p(S₂)` and `F_p(Σ j, S j) ≅ ⨿ j, F_p(S j)` (Equation (1)).

## Main results

* `Papers.arxiv_2609_21513.ProPGrpCat.epi_of_surjective` and
  `Papers.arxiv_2609_21513.ProPGrpCat.surjective_iff_epi`: epimorphisms in `ProPGrpCat p` are
  continuous surjective homomorphisms.
* `Papers.arxiv_2609_21513.freeProPObj.tendsto_of_cofinite_nhds_one`: the canonical generators
  `freeProPObj.of s` converge to `1` along `Filter.cofinite`.
* `Papers.arxiv_2609_21513.freeProPObj.existsUnique_lift`: universal property of `freeProPObj`.
* `Papers.arxiv_2609_21513.freeProPObj.exists_lift_of_surjective`: projective lifting for
  `freeProPObj p S` (Proposition 2.3).
* `Papers.arxiv_2609_21513.exists_surjective_freeProPObj`: every profinite pro-`p` group `G`
  is a continuous surjective image of `freeProPObj p G`.

## Source correspondence

* `Continuous_Comparison_revised4.tex` (`arXiv:2609.21513v2`):
  - Section 1 (`\mathcal{C}`, `F_p(S)`, Equation (1)): `ProPGrpCat`, `freeProPObj`,
    `freeProPObj.existsUnique_lift`, `proPCoprod`, `finProPCoprod`, `freeProPObj.sumIso`,
    `freeProPObj.sigmaIso`.
  - Section 2 (Proposition 2.3): `freeProPObj.exists_lift_of_surjective`.
  - Section 5 (sufficiently many projectives): `exists_surjective_freeProPObj`.
-/

public section

namespace Papers.arxiv_2609_21513

open CategoryTheory OnePoint

universe u v w

/-! ### Category of profinite pro-`p` groups -/

section Category

/-- The category of profinite pro-`p` groups: profinite groups `G : ProfiniteGrp.{u}` satisfying
`TauCeti.IsProP p G`, with continuous group homomorphisms as morphisms. -/
@[pp_with_univ, ext]
structure ProPGrpCat (p : ℕ) where
  /-- The underlying profinite group. -/
  toProfiniteGrp : ProfiniteGrp.{u}
  /-- The pro-`p` property: every open normal quotient is a `p`-group. -/
  isProP : TauCeti.IsProP p toProfiniteGrp

instance (p : ℕ) : CoeSort (ProPGrpCat.{u} p) (Type u) where
  coe G := G.toProfiniteGrp

/-- Construct an object of `ProPGrpCat.{u} p` from a profinite group satisfying
`TauCeti.IsProP p`. -/
@[expose]
def ProPGrpCat.of (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (hG : TauCeti.IsProP p G) :
    ProPGrpCat.{u} p where
  toProfiniteGrp := ProfiniteGrp.of G
  isProP := hG

instance (p : ℕ) : Category (ProPGrpCat.{u} p) where
  Hom G H := G.toProfiniteGrp ⟶ H.toProfiniteGrp
  id G := 𝟙 G.toProfiniteGrp
  comp f g := f ≫ g

instance (p : ℕ) : ConcreteCategory (ProPGrpCat.{u} p) (fun X Y ↦ X →ₜ* Y) where
  hom f := f.hom
  ofHom f := ProfiniteGrp.ofHom f

@[simp]
theorem ProPGrpCat.of_toProfiniteGrp (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (hG : TauCeti.IsProP p G) :
    (ProPGrpCat.of p G hG).toProfiniteGrp = ProfiniteGrp.of G := rfl

/-- Lift a morphism between underlying profinite groups to `ProPGrpCat.{u} p`. -/
@[expose]
def ProPGrpCat.ofHom {p : ℕ} {G H : ProPGrpCat.{u} p}
    (f : G.toProfiniteGrp ⟶ H.toProfiniteGrp) : G ⟶ H := f

/-- View a morphism in `ProPGrpCat.{u} p` as a morphism between underlying profinite groups. -/
@[expose]
def ProPGrpCat.toProfiniteGrpHom {p : ℕ} {G H : ProPGrpCat.{u} p}
    (f : G ⟶ H) : G.toProfiniteGrp ⟶ H.toProfiniteGrp := f

/-- Lift an isomorphism between underlying profinite groups to `ProPGrpCat.{u} p`. -/
@[expose]
def ProPGrpCat.isoOfProfiniteIso {p : ℕ} {G H : ProPGrpCat.{u} p}
    (e : G.toProfiniteGrp ≅ H.toProfiniteGrp) : G ≅ H where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

/-- The forgetful functor from profinite pro-`p` groups to profinite groups. -/
def proPForget (p : ℕ) : ProPGrpCat.{u} p ⥤ ProfiniteGrp.{u} where
  obj G := G.toProfiniteGrp
  map f := f

instance (p : ℕ) : (proPForget.{u} p).Full where
  map_surjective f := ⟨f, rfl⟩

instance (p : ℕ) : (proPForget.{u} p).Faithful where
  map_injective h := h

/-- Every continuous surjective homomorphism in `ProPGrpCat p` is an epimorphism. -/
theorem ProPGrpCat.epi_of_surjective {p : ℕ} {G H : ProPGrpCat.{u} p} (f : G ⟶ H)
    (hf : Function.Surjective f) : Epi f where
  left_cancellation g₁ g₂ h := by
    ext y
    obtain ⟨x, rfl⟩ := hf y
    exact DFunLike.congr_fun (congrArg ProfiniteGrp.Hom.hom h) x

/-- When `p` is prime, epimorphisms in `ProPGrpCat p` are precisely continuous surjective
homomorphisms. -/
theorem ProPGrpCat.surjective_iff_epi {p : ℕ} [Fact p.Prime] {G H : ProPGrpCat.{u} p}
    (f : G ⟶ H) : Function.Surjective f ↔ Epi f := by
  refine ⟨epi_of_surjective f, fun hepi ↦ ?_⟩
  change Function.Surjective f.hom.toMonoidHom
  rw [H.isProP.surjective_iff_surjective_quotient_index_eq f.hom.toMonoidHom f.hom.continuous]
  intro U hU
  let Q := H ⧸ U.toSubgroup
  let _ : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  have : Finite Q := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  have : IsTopologicalGroup Q := {}
  let Qobj : ProPGrpCat.{u} p := ProPGrpCat.of p Q (TauCeti.isProP_iff.mp H.isProP U).isProP
  let π : H ⟶ Qobj :=
    ProfiniteGrp.ofHom (X := (H : Type u)) (Y := Q)
      ⟨QuotientGroup.mk' U.toSubgroup,
        (QuotientGroup.mk' U.toSubgroup).continuous_iff_isOpen_ker.mpr
          (by simpa [QuotientGroup.ker_mk'] using U.isOpen)⟩
  by_contra hnsurj
  let R := ((QuotientGroup.mk' U.toSubgroup).comp f.hom.toMonoidHom).range
  have hcardQ : Nat.card Q = p := (Subgroup.index_eq_card U.toSubgroup).symm.trans hU
  have hdvd : Nat.card R ∣ p :=
    (Subgroup.card_subgroup_dvd_card R).trans (dvd_of_eq hcardQ)
  rcases (Nat.dvd_prime Fact.out).mp hdvd with h1 | hp
  · have : Subsingleton R := (Nat.card_eq_one_iff_unique.mp h1).1
    have hRbot : R = ⊥ := Subgroup.eq_bot_of_subsingleton R
    have hcomp : f ≫ π = f ≫ ProfiniteGrp.ofHom 1 := by
      apply ProfiniteGrp.hom_ext
      apply ContinuousMonoidHom.ext
      intro x
      have hx : QuotientGroup.mk' U.toSubgroup (f x) ∈ R := ⟨x, rfl⟩
      rw [hRbot, Subgroup.mem_bot] at hx
      exact hx
    have hπ : π = ProfiniteGrp.ofHom 1 := (cancel_epi f).mp hcomp
    have hQsub : Subsingleton Q := by
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup b
      have hx := DFunLike.congr_fun (congrArg ProfiniteGrp.Hom.hom hπ) x
      have hy := DFunLike.congr_fun (congrArg ProfiniteGrp.Hom.hom hπ) y
      exact hx.trans hy.symm
    have hcard1 : Nat.card Q = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hQsub, ⟨1⟩⟩
    exact (Fact.out : p.Prime).ne_one (hcardQ.symm.trans hcard1)
  · have hRtop : R = ⊤ := Subgroup.eq_top_of_card_eq R (hp.trans hcardQ.symm)
    exact hnsurj fun q ↦ by
      have hmem : q ∈ R := hRtop ▸ Subgroup.mem_top q
      exact hmem

end Category

/-! ### Free pro-`p` groups on convergent families and projectivity -/

section FreeProP

/-- The one-point compactification topology on `OnePoint S` induced by the discrete topology on
`S`. -/
@[instance_reducible]
def onePointDiscreteTopology (S : Type u) : TopologicalSpace (OnePoint S) :=
  @OnePoint.instTopologicalSpace S ⊥

/-- The free pro-`p` group `F_p(S)` on a family indexed by `S` converging to `1`, realized as the
free pro-`p` group on the pointed one-point compactification `(OnePoint S, ∞)` with discrete `S`. -/
noncomputable abbrev freeProPObj (p : ℕ) (S : Type u) : ProfiniteGrp.{u} :=
  ProfiniteGrp.of (@TauCeti.freeProCPointed (TauCeti.finiteGroupClassP.{u} p) (OnePoint S)
    (onePointDiscreteTopology S) ∞)

/-- The free pro-`p` group `freeProPObj p S` is pro-`p`. -/
theorem isProP_freeProPObj (p : ℕ) (S : Type u) : TauCeti.IsProP p (freeProPObj p S) :=
  @TauCeti.freeProCPointed.isProP_finiteGroupClassP (OnePoint S) (onePointDiscreteTopology S) ∞ p

/-- `freeProPObj p S` viewed as an object of `ProPGrpCat.{u} p`. -/
@[expose]
noncomputable def freeProPObjCat (p : ℕ) (S : Type u) : ProPGrpCat.{u} p :=
  ⟨freeProPObj p S, isProP_freeProPObj p S⟩

@[simp]
theorem freeProPObjCat_toProfiniteGrp (p : ℕ) (S : Type u) :
    (freeProPObjCat p S).toProfiniteGrp = freeProPObj p S := rfl

namespace freeProPObj

/-- The canonical continuous pointed map `OnePoint S → freeProPObj p S`. -/
noncomputable def ofPointed {p : ℕ} {S : Type u} (x : OnePoint S) : freeProPObj p S :=
  @TauCeti.freeProCPointed.of (TauCeti.finiteGroupClassP.{u} p) (OnePoint S)
    (onePointDiscreteTopology S) ∞ x

/-- The canonical generator map `S → freeProPObj p S`. -/
noncomputable def of {p : ℕ} {S : Type u} (s : S) : freeProPObj p S :=
  ofPointed (s : OnePoint S)

@[simp]
theorem ofPointed_coe {p : ℕ} {S : Type u} (s : S) :
    ofPointed (p := p) (s : OnePoint S) = of s := by
  rw [of]

@[simp]
theorem ofPointed_infty {p : ℕ} {S : Type u} :
    ofPointed (p := p) (S := S) ∞ = 1 :=
  @TauCeti.freeProCPointed.of_basePoint (TauCeti.finiteGroupClassP.{u} p) (OnePoint S)
    (onePointDiscreteTopology S) ∞

/-- The canonical map `ofPointed : OnePoint S → freeProPObj p S` is continuous with respect to
the discrete one-point compactification topology on `OnePoint S`. -/
theorem continuous_ofPointed (p : ℕ) (S : Type u) :
    @Continuous (OnePoint S) (freeProPObj p S) (onePointDiscreteTopology S) _
      (ofPointed (p := p) (S := S)) :=
  @TauCeti.freeProCPointed.continuous_of (TauCeti.finiteGroupClassP.{u} p) (OnePoint S)
    (onePointDiscreteTopology S) ∞

/-- The canonical generators `freeProPObj.of s` converge to `1` along the cofinite filter on
`S`. -/
theorem tendsto_of_cofinite_nhds_one (p : ℕ) (S : Type u) :
    Filter.Tendsto (of (p := p) (S := S)) Filter.cofinite (nhds 1) := by
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  exact @TauCeti.freeProCPointed.tendsto_of_coe_cofinite_nhds_one
    (TauCeti.finiteGroupClassP.{u} p) S _ _

/-- Two continuous homomorphisms out of `freeProPObj p S` that agree on the canonical generators
`freeProPObj.of s` (`s : S`) are equal. -/
@[ext]
theorem hom_ext {p : ℕ} {S : Type u} {Q : Type v} [Group Q] [TopologicalSpace Q] [T2Space Q]
    {φ ψ : freeProPObj p S →ₜ* Q} (h : ∀ s : S, φ (of s) = ψ (of s)) : φ = ψ := by
  refine @TauCeti.freeProCPointed.hom_ext (TauCeti.finiteGroupClassP.{u} p) (OnePoint S)
    (onePointDiscreteTopology S) ∞ Q _ _ _ φ ψ fun x ↦ ?_
  induction x using OnePoint.rec with
  | infty => rw [TauCeti.freeProCPointed.of_basePoint, map_one, map_one]
  | coe s => exact h s

/-- Two morphisms `freeProPObj p S ⟶ P` in `ProfiniteGrp.{u}` agreeing on the canonical generators
`freeProPObj.of s` (`s : S`) are equal. -/
theorem profiniteHom_ext {p : ℕ} {S : Type u} {P : ProfiniteGrp.{u}}
    {φ ψ : freeProPObj p S ⟶ P} (h : ∀ s : S, φ (of s) = ψ (of s)) : φ = ψ :=
  ProfiniteGrp.hom_ext (hom_ext h)

/-- Lift a continuous pointed map `(OnePoint S, ∞) → (P, 1)` into a profinite pro-`p` group `P`
to a morphism `freeProPObj p S ⟶ P` in `ProfiniteGrp.{u}`. -/
noncomputable def lift (p : ℕ) {S : Type u} {P : ProfiniteGrp.{u}} (hP : TauCeti.IsProP p P)
    (f : OnePoint S → P)
    (hf : @Continuous (OnePoint S) P (onePointDiscreteTopology S) _ f) (hf₀ : f ∞ = 1) :
    freeProPObj p S ⟶ P :=
  ProfiniteGrp.ofHom (@TauCeti.freeProCPointed.lift (TauCeti.finiteGroupClassP.{u} p) (OnePoint S)
    (onePointDiscreteTopology S) ∞ P _ _ _ _ _
    (TauCeti.isProC_finiteGroupClassP_iff.mpr hP) f hf hf₀)

@[simp]
theorem lift_ofPointed (p : ℕ) {S : Type u} {P : ProfiniteGrp.{u}} (hP : TauCeti.IsProP p P)
    (f : OnePoint S → P) (hf : @Continuous (OnePoint S) P (onePointDiscreteTopology S) _ f)
    (hf₀ : f ∞ = 1) (x : OnePoint S) :
    lift p hP f hf hf₀ (ofPointed x) = f x := by
  rw [lift]
  exact @TauCeti.freeProCPointed.lift_of (TauCeti.finiteGroupClassP.{u} p) (OnePoint S)
    (onePointDiscreteTopology S) ∞ P _ _ _ _ _
    (TauCeti.isProC_finiteGroupClassP_iff.mpr hP) f hf hf₀ x

@[simp]
theorem lift_of (p : ℕ) {S : Type u} {P : ProfiniteGrp.{u}} (hP : TauCeti.IsProP p P)
    (f : OnePoint S → P) (hf : @Continuous (OnePoint S) P (onePointDiscreteTopology S) _ f)
    (hf₀ : f ∞ = 1) (s : S) :
    lift p hP f hf hf₀ (of s) = f s :=
  lift_ofPointed p hP f hf hf₀ (s : OnePoint S)

/-- **Universal property of `freeProPObj p S` for continuous pointed maps `(OnePoint S, ∞) →
(P, 1)`** into a profinite pro-`p` group `P`. -/
theorem existsUnique_lift (p : ℕ) {S : Type u} {P : ProfiniteGrp.{u}} (hP : TauCeti.IsProP p P)
    (f : OnePoint S → P) (hf : @Continuous (OnePoint S) P (onePointDiscreteTopology S) _ f)
    (hf₀ : f ∞ = 1) :
    ∃! φ : freeProPObj p S ⟶ P, ∀ x : OnePoint S, φ (ofPointed x) = f x := by
  refine ⟨lift p hP f hf hf₀, lift_ofPointed p hP f hf hf₀, fun ψ hψ ↦ profiniteHom_ext fun s ↦ ?_⟩
  rw [← ofPointed_coe, hψ (s : OnePoint S), lift_ofPointed]

/-- Lift a convergent family `a : S → P` (tending to `1` along `Filter.cofinite`) into a profinite
pro-`p` group `P` to a morphism `freeProPObj p S ⟶ P`. -/
noncomputable def liftConvergent (p : ℕ) {S : Type u} {P : ProfiniteGrp.{u}}
    (hP : TauCeti.IsProP p P) (a : S → P)
    (ha : Filter.Tendsto a Filter.cofinite (nhds 1)) : freeProPObj p S ⟶ P :=
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  lift p hP (fun x ↦ x.elim 1 a)
    ((OnePoint.continuous_iff_from_discrete (fun x ↦ x.elim 1 a)).mpr ha)
    (OnePoint.elim_infty 1 a)

@[simp]
theorem liftConvergent_of (p : ℕ) {S : Type u} {P : ProfiniteGrp.{u}} (hP : TauCeti.IsProP p P)
    (a : S → P) (ha : Filter.Tendsto a Filter.cofinite (nhds 1)) (s : S) :
    liftConvergent p hP a ha (of s) = a s := by
  rw [liftConvergent, lift_of]
  rfl

/-- An injective map of index types `g : S → T` induces a morphism `freeProPObj p S ⟶
freeProPObj p T` sending `of s` to `of (g s)`. -/
noncomputable def mapOfInjective (p : ℕ) {S T : Type u} (g : S → T)
    (hg : Function.Injective g) : freeProPObj p S ⟶ freeProPObj p T :=
  liftConvergent p (isProP_freeProPObj p T) (fun s ↦ of (g s))
    ((tendsto_of_cofinite_nhds_one p T).comp hg.tendsto_cofinite)

@[simp]
theorem mapOfInjective_of (p : ℕ) {S T : Type u} (g : S → T) (hg : Function.Injective g) (s : S) :
    mapOfInjective p g hg (of s) = of (g s) := by
  rw [mapOfInjective, liftConvergent_of]

/-- **Proposition 2.3 (pro-`p` case).** Every continuous homomorphism
`f : freeProPObj p S ⟶ V` lifts along any continuous surjective homomorphism `q : U ⟶ V`
between profinite pro-`p` groups, with no cardinality restriction on `S`. -/
theorem exists_lift_of_surjective {p : ℕ} {S : Type u} {U V : ProfiniteGrp.{u}}
    (hU : TauCeti.IsProP p U) (_hV : TauCeti.IsProP p V)
    (q : U ⟶ V) (hq : Function.Surjective q) (f : freeProPObj p S ⟶ V) :
    ∃ f' : freeProPObj p S ⟶ U, f' ≫ q = f := by
  have hproj : TauCeti.IsProjective.{u, u, u} p (freeProPObj p S) :=
    @TauCeti.isProjective_freeProCPointed p (OnePoint S) (onePointDiscreteTopology S) ∞
  obtain ⟨φ, hφ⟩ := hproj.exists_continuous_lift hU q.hom hq f.hom
  exact ⟨ProfiniteGrp.ofHom φ, ProfiniteGrp.hom_ext hφ⟩

end freeProPObj

end FreeProP

/-! ### Inverse-limit pro-`p` completion relative to factor homomorphisms -/

section RelProPLimit

/-- An admissible finite `p`-group quotient of a group `F` relative to homomorphisms
`ι k : G k →* F` from profinite groups `G k`: a normal subgroup `N` with finite `p`-group quotient
whose pullback along each `ι k` is open. -/
private structure AdmissibleRelQuot (p : ℕ) {F : Type u} [Group F] {κ : Type*}
    (G : κ → ProfiniteGrp.{u}) (ι : ∀ k : κ, (G k : Type u) →* F) where
  N : Subgroup F
  normal : N.Normal
  finite : Finite (F ⧸ N)
  isPGroup : IsPGroup p (F ⧸ N)
  isOpen_comap : ∀ k : κ, IsOpen ((N.comap (ι k) : Subgroup (G k)) : Set (G k))

private instance (p : ℕ) {F : Type u} [Group F] {κ : Type*}
    (G : κ → ProfiniteGrp.{u}) (ι : ∀ k : κ, (G k : Type u) →* F) :
    PartialOrder (AdmissibleRelQuot.{u} p G ι) where
  le α β := α.N ≤ β.N
  le_refl _ := le_rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm α β h₁ h₂ := by
    have hN : α.N = β.N := le_antisymm h₁ h₂
    cases α; cases β; cases hN; rfl

private def AdmissibleRelQuot.top (p : ℕ) {F : Type u} [Group F] {κ : Type*}
    (G : κ → ProfiniteGrp.{u}) (ι : ∀ k : κ, (G k : Type u) →* F) :
    AdmissibleRelQuot.{u} p G ι where
  N := ⊤
  normal := inferInstance
  finite := by
    have : Subsingleton (F ⧸ (⊤ : Subgroup F)) := QuotientGroup.subsingleton_iff.mpr rfl
    exact Finite.of_subsingleton
  isPGroup := by
    have : Subsingleton (F ⧸ (⊤ : Subgroup F)) := QuotientGroup.subsingleton_iff.mpr rfl
    exact @IsPGroup.of_subsingleton p (F ⧸ (⊤ : Subgroup F)) _ this
  isOpen_comap _ := by
    rw [Subgroup.comap_top, Subgroup.coe_top]
    exact isOpen_univ

private theorem inf_quotient_injective {F : Type u} [Group F] {M N : Subgroup F}
    [M.Normal] [N.Normal] :
    Function.Injective
      (QuotientGroup.lift (M ⊓ N) ((QuotientGroup.mk' M).prod (QuotientGroup.mk' N))
        (by
          intro x hx
          rw [Subgroup.mem_inf] at hx
          simp [MonoidHom.mem_ker, QuotientGroup.eq_one_iff, hx.1, hx.2])) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  rintro ⟨x⟩ hx
  change QuotientGroup.lift (M ⊓ N) ((QuotientGroup.mk' M).prod (QuotientGroup.mk' N)) _
    (QuotientGroup.mk x) = 1 at hx
  rw [QuotientGroup.lift_mk, MonoidHom.prod_apply, Prod.mk_eq_one,
    QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, QuotientGroup.eq_one_iff] at hx
  exact (QuotientGroup.eq_one_iff x).mpr ⟨hx.1, hx.2⟩

private def AdmissibleRelQuot.inf {p : ℕ} {F : Type u} [Group F] {κ : Type*}
    {G : κ → ProfiniteGrp.{u}} {ι : ∀ k : κ, (G k : Type u) →* F}
    (α β : AdmissibleRelQuot.{u} p G ι) : AdmissibleRelQuot.{u} p G ι where
  N := α.N ⊓ β.N
  normal := @Subgroup.normal_inf_normal _ _ α.N β.N α.normal β.normal
  finite := by
    let _ : α.N.Normal := α.normal
    let _ : β.N.Normal := β.normal
    let _ : (α.N ⊓ β.N).Normal := @Subgroup.normal_inf_normal _ _ α.N β.N α.normal β.normal
    let _ : Finite (F ⧸ α.N) := α.finite
    let _ : Finite (F ⧸ β.N) := β.finite
    exact Finite.of_injective _ inf_quotient_injective
  isPGroup := by
    let _ : α.N.Normal := α.normal
    let _ : β.N.Normal := β.normal
    let _ : (α.N ⊓ β.N).Normal := @Subgroup.normal_inf_normal _ _ α.N β.N α.normal β.normal
    exact IsPGroup.of_injective (α.isPGroup.prod β.isPGroup) _ inf_quotient_injective
  isOpen_comap k := by
    rw [Subgroup.comap_inf, Subgroup.coe_inf]
    exact (α.isOpen_comap k).inter (β.isOpen_comap k)

private def relQuotDiagram (p : ℕ) {F : Type u} [Group F] {κ : Type*}
    (G : κ → ProfiniteGrp.{u}) (ι : ∀ k : κ, (G k : Type u) →* F) :
    AdmissibleRelQuot.{u} p G ι ⥤ ProfiniteGrp.{u} where
  obj α :=
    let _ : α.N.Normal := α.normal
    let _ : TopologicalSpace (F ⧸ α.N) := ⊥
    have : DiscreteTopology (F ⧸ α.N) := ⟨rfl⟩
    have : Finite (F ⧸ α.N) := α.finite
    have : IsTopologicalGroup (F ⧸ α.N) := {}
    ProfiniteGrp.of (F ⧸ α.N)
  map {α β} h :=
    let _ : α.N.Normal := α.normal
    let _ : β.N.Normal := β.normal
    let _ : TopologicalSpace (F ⧸ α.N) := ⊥
    let _ : TopologicalSpace (F ⧸ β.N) := ⊥
    have : DiscreteTopology (F ⧸ α.N) := ⟨rfl⟩
    have : DiscreteTopology (F ⧸ β.N) := ⟨rfl⟩
    have : Finite (F ⧸ α.N) := α.finite
    have : Finite (F ⧸ β.N) := β.finite
    have : IsTopologicalGroup (F ⧸ α.N) := {}
    have : IsTopologicalGroup (F ⧸ β.N) := {}
    ProfiniteGrp.ofHom ⟨QuotientGroup.map α.N β.N (MonoidHom.id _) h.le,
      continuous_of_discreteTopology⟩
  map_id α := by
    let _ : α.N.Normal := α.normal
    let _ : TopologicalSpace (F ⧸ α.N) := ⊥
    have : DiscreteTopology (F ⧸ α.N) := ⟨rfl⟩
    have : Finite (F ⧸ α.N) := α.finite
    have : IsTopologicalGroup (F ⧸ α.N) := {}
    apply ProfiniteGrp.hom_ext
    apply ContinuousMonoidHom.ext
    rintro ⟨x⟩
    rfl
  map_comp {α β γ} _ _ := by
    let _ : α.N.Normal := α.normal
    let _ : γ.N.Normal := γ.normal
    let _ : TopologicalSpace (F ⧸ α.N) := ⊥
    let _ : TopologicalSpace (F ⧸ γ.N) := ⊥
    have : DiscreteTopology (F ⧸ α.N) := ⟨rfl⟩
    have : DiscreteTopology (F ⧸ γ.N) := ⟨rfl⟩
    have : Finite (F ⧸ α.N) := α.finite
    have : Finite (F ⧸ γ.N) := γ.finite
    have : IsTopologicalGroup (F ⧸ α.N) := {}
    have : IsTopologicalGroup (F ⧸ γ.N) := {}
    apply ProfiniteGrp.hom_ext
    apply ContinuousMonoidHom.ext
    rintro ⟨x⟩
    rfl

private def relProPLimit (p : ℕ) {F : Type u} [Group F] {κ : Type*}
    (G : κ → ProfiniteGrp.{u}) (ι : ∀ k : κ, (G k : Type u) →* F) : ProfiniteGrp.{u} :=
  ProfiniteGrp.limit (J := AdmissibleRelQuot.{u} p G ι) (relQuotDiagram p G ι)

private theorem isProP_relProPLimit (p : ℕ) {F : Type u} [Group F] {κ : Type*}
    (G : κ → ProfiniteGrp.{u}) (ι : ∀ k : κ, (G k : Type u) →* F) :
    TauCeti.IsProP p (relProPLimit p G ι) :=
  TauCeti.IsProP.limit (J := AdmissibleRelQuot.{u} p G ι) (relQuotDiagram p G ι) fun α ↦
    let _ : α.N.Normal := α.normal
    let _ : TopologicalSpace (F ⧸ α.N) := ⊥
    α.isPGroup.isProP

private def relProPLimit.ofGroup (p : ℕ) {F : Type u} [Group F] {κ : Type*}
    (G : κ → ProfiniteGrp.{u}) (ι : ∀ k : κ, (G k : Type u) →* F) :
    F →* relProPLimit p G ι where
  toFun x := ⟨fun α ↦ let _ : α.N.Normal := α.normal; QuotientGroup.mk' α.N x, fun _ _ _ ↦ rfl⟩
  map_one' := by
    apply ProfiniteGrp.limit_ext
    intro α
    let _ : α.N.Normal := α.normal
    exact map_one (QuotientGroup.mk' α.N)
  map_mul' x y := by
    apply ProfiniteGrp.limit_ext
    intro α
    let _ : α.N.Normal := α.normal
    exact map_mul (QuotientGroup.mk' α.N) x y

private theorem relProPLimit.denseRange_ofGroup (p : ℕ) {F : Type u} [Group F] {κ : Type*}
    (G : κ → ProfiniteGrp.{u}) (ι : ∀ k : κ, (G k : Type u) →* F) :
    DenseRange (relProPLimit.ofGroup p G ι) := by
  classical
  apply dense_iff_inter_open.mpr
  rintro W ⟨s, hsO, hsv⟩ ⟨⟨spc, hspc⟩, uSpec⟩
  rw [← hsv] at uSpec
  rcases (isOpen_pi_iff.mp hsO) _ uSpec with ⟨J, fJ, hJ1, hJ2⟩
  have hex : ∃ α₀ : AdmissibleRelQuot.{u} p G ι, ∀ a ∈ J, α₀ ≤ a := by
    clear hJ1 hJ2
    induction J using Finset.induction_on with
    | empty => exact ⟨AdmissibleRelQuot.top p G ι, by simp⟩
    | @insert b t _ ih =>
      obtain ⟨α₁, hα₁⟩ := ih
      have hb1 : α₁.inf b ≤ α₁ := @inf_le_left (Subgroup F) _ α₁.N b.N
      have hb2 : α₁.inf b ≤ b := @inf_le_right (Subgroup F) _ α₁.N b.N
      refine ⟨α₁.inf b, fun a ha ↦ ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ht
      · exact hb2
      · exact hb1.trans (hα₁ a ht)
  obtain ⟨α₀, hle⟩ := hex
  let _ : α₀.N.Normal := α₀.normal
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective α₀.N (spc α₀)
  refine ⟨relProPLimit.ofGroup p G ι g, ?_, g, rfl⟩
  rw [← hsv]
  apply hJ2
  intro a ha
  let _ : a.N.Normal := a.normal
  have hmap : (relQuotDiagram p G ι).map (homOfLE (hle a ha))
      ((relProPLimit.ofGroup p G ι g).val α₀) = (relProPLimit.ofGroup p G ι g).val a := rfl
  rw [← hmap]
  change (relQuotDiagram p G ι).map (homOfLE (hle a ha)) (QuotientGroup.mk' α₀.N g) ∈ _
  rw [hg]
  exact Set.mem_of_eq_of_mem (hspc (homOfLE (hle a ha))) (hJ1 a ha).2

private def relProPLimit.ofFactor (p : ℕ) {F : Type u} [Group F] {κ : Type*}
    (G : κ → ProfiniteGrp.{u}) (ι : ∀ k : κ, (G k : Type u) →* F) (k : κ) :
    G k ⟶ relProPLimit p G ι :=
  ProfiniteGrp.ofHom
    { (relProPLimit.ofGroup p G ι).comp (ι k) with
      continuous_toFun := by
        apply continuous_induced_rng.mpr (continuous_pi fun α ↦ ?_)
        let _ : α.N.Normal := α.normal
        let _ : TopologicalSpace (F ⧸ α.N) := ⊥
        have : DiscreteTopology (F ⧸ α.N) := ⟨rfl⟩
        let φ : (G k : Type u) →* F ⧸ α.N := (QuotientGroup.mk' α.N).comp (ι k)
        refine φ.continuous_iff_isOpen_ker.mpr ?_
        have hker : φ.ker = α.N.comap (ι k) := by
          ext u
          simp [φ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
        rw [hker]
        exact α.isOpen_comap k }

private noncomputable def relProPLimit.liftCone (p : ℕ) {F : Type u} [Group F] {κ : Type*}
    {G : κ → ProfiniteGrp.{u}} {ι : ∀ k : κ, (G k : Type u) →* F}
    {W : ProfiniteGrp.{u}} (hW : TauCeti.IsProP p W) (f₀ : F →* W)
    (hf : ∀ k : κ, Continuous (f₀.comp (ι k))) : Limits.Cone W.diagram :=
  let αOf (K : OpenNormalSubgroup W) : AdmissibleRelQuot.{u} p G ι :=
    { N := K.toSubgroup.comap f₀
      normal := K.isNormal'.comap f₀
      finite := by
        let _ : (K.toSubgroup.comap f₀).Normal := K.isNormal'.comap f₀
        have : Finite (W ⧸ K.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ K.isOpen
        let ψ : F ⧸ (K.toSubgroup.comap f₀) →* W ⧸ K.toSubgroup :=
          QuotientGroup.map (K.toSubgroup.comap f₀) K.toSubgroup f₀ le_rfl
        have hinj : Function.Injective ψ := by
          rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_map, QuotientGroup.map_mk'_self]
        exact Finite.of_injective ψ hinj
      isPGroup := by
        let _ : (K.toSubgroup.comap f₀).Normal := K.isNormal'.comap f₀
        let ψ : F ⧸ (K.toSubgroup.comap f₀) →* W ⧸ K.toSubgroup :=
          QuotientGroup.map (K.toSubgroup.comap f₀) K.toSubgroup f₀ le_rfl
        have hinj : Function.Injective ψ := by
          rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_map, QuotientGroup.map_mk'_self]
        exact (TauCeti.isProP_iff.mp hW K).of_injective ψ hinj
      isOpen_comap k := by
        rw [Subgroup.comap_comap]
        exact K.isOpen.preimage (hf k) }
  let qMap (K : OpenNormalSubgroup W) :
      (relQuotDiagram p G ι).obj (αOf K) ⟶ W.diagram.obj K :=
    let _ : (αOf K).N.Normal := (αOf K).normal
    let _ : TopologicalSpace (F ⧸ (αOf K).N) := ⊥
    have : DiscreteTopology (F ⧸ (αOf K).N) := ⟨rfl⟩
    have : Finite (F ⧸ (αOf K).N) := (αOf K).finite
    have : IsTopologicalGroup (F ⧸ (αOf K).N) := {}
    ProfiniteGrp.ofHom (Y := W.diagram.obj K)
      ⟨QuotientGroup.map (αOf K).N K.toSubgroup f₀ le_rfl, continuous_of_discreteTopology⟩
  { pt := relProPLimit p G ι
    π :=
      { app := fun K ↦
          (ProfiniteGrp.limitCone (J := AdmissibleRelQuot.{u} p G ι)
            (relQuotDiagram p G ι)).π.app (αOf K) ≫ qMap K
        naturality := fun K L hKL ↦ by
          apply ProfiniteGrp.hom_ext
          apply ContinuousMonoidHom.ext
          intro x
          let _ : (αOf K).N.Normal := (αOf K).normal
          let _ : (αOf L).N.Normal := (αOf L).normal
          have hle : αOf K ≤ αOf L := Subgroup.comap_mono hKL.le
          have hcompat := x.2 (homOfLE hle)
          obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (αOf K).N (x.1 (αOf K))
          have hyL : QuotientGroup.mk' (αOf L).N y = x.1 (αOf L) := by
            rw [← hcompat, ← hy]
            rfl
          change qMap L (x.1 (αOf L)) = W.diagram.map hKL (qMap K (x.1 (αOf K)))
          rw [← hy, ← hyL]
          dsimp [qMap, ProfiniteGrp.diagram, ProfiniteGrp.toFiniteQuotientFunctor]
          rfl } }

private noncomputable def relProPLimit.liftHom (p : ℕ) {F : Type u} [Group F] {κ : Type*}
    {G : κ → ProfiniteGrp.{u}} {ι : ∀ k : κ, (G k : Type u) →* F}
    {W : ProfiniteGrp.{u}} (hW : TauCeti.IsProP p W) (f₀ : F →* W)
    (hf : ∀ k : κ, Continuous (f₀.comp (ι k))) : relProPLimit p G ι ⟶ W :=
  W.isLimitCone.lift (relProPLimit.liftCone p hW f₀ hf)

private theorem relProPLimit.ofFactor_comp_liftHom (p : ℕ) {F : Type u} [Group F] {κ : Type*}
    {G : κ → ProfiniteGrp.{u}} {ι : ∀ k : κ, (G k : Type u) →* F}
    {W : ProfiniteGrp.{u}} (hW : TauCeti.IsProP p W) (f₀ : F →* W)
    (hf : ∀ k : κ, Continuous (f₀.comp (ι k))) (k : κ) :
    relProPLimit.ofFactor p G ι k ≫ relProPLimit.liftHom p hW f₀ hf =
      ProfiniteGrp.ofHom ⟨f₀.comp (ι k), hf k⟩ := by
  apply ProfiniteGrp.hom_ext
  apply ContinuousMonoidHom.ext
  intro u
  refine TauCeti.eq_of_forall_mk_eq fun K ↦ ?_
  have hcone := W.isLimitCone.fac (relProPLimit.liftCone p hW f₀ hf) K
  exact DFunLike.congr_fun (congrArg ProfiniteGrp.Hom.hom hcone) (relProPLimit.ofFactor p G ι k u)

end RelProPLimit

/-! ### Binary and finite indexed coproducts (free pro-`p` products) -/

section Coproducts

private def binFactors (U V : ProfiniteGrp.{u}) : Bool → ProfiniteGrp.{u}
  | false => U
  | true => V

private def binIncl (U V : ProfiniteGrp.{u}) :
    ∀ b : Bool, (binFactors U V b : Type u) →* Monoid.Coprod (U : Type u) (V : Type u)
  | false => Monoid.Coprod.inl
  | true => Monoid.Coprod.inr

/-- The binary coproduct (free pro-`p` product) of profinite groups `U` and `V`, constructed as
the inverse limit of all finite `p`-group quotients of `Monoid.Coprod U V` whose pullbacks to
`U` and `V` are open. -/
def proPCoprod (p : ℕ) (U V : ProfiniteGrp.{u}) : ProfiniteGrp.{u} :=
  relProPLimit p (binFactors U V) (binIncl U V)

/-- The binary free pro-`p` product `proPCoprod p U V` is pro-`p`. -/
theorem isProP_proPCoprod (p : ℕ) (U V : ProfiniteGrp.{u}) :
    TauCeti.IsProP p (proPCoprod p U V) :=
  isProP_relProPLimit p (binFactors U V) (binIncl U V)

/-- `proPCoprod` as a binary coproduct object in `ProPGrpCat.{u} p`. -/
@[expose]
def proPCoprodObj (p : ℕ) (U V : ProPGrpCat.{u} p) : ProPGrpCat.{u} p :=
  ⟨proPCoprod p U.toProfiniteGrp V.toProfiniteGrp, isProP_proPCoprod p _ _⟩

namespace proPCoprod

/-- Left coproduct inclusion `U ⟶ proPCoprod p U V`. -/
def inl (p : ℕ) (U V : ProfiniteGrp.{u}) : U ⟶ proPCoprod p U V :=
  relProPLimit.ofFactor p (binFactors U V) (binIncl U V) false

/-- Right coproduct inclusion `V ⟶ proPCoprod p U V`. -/
def inr (p : ℕ) (U V : ProfiniteGrp.{u}) : V ⟶ proPCoprod p U V :=
  relProPLimit.ofFactor p (binFactors U V) (binIncl U V) true

/-- Two morphisms out of `proPCoprod p U V` into a profinite group `W` agreeing after composition
with `inl` and `inr` are equal. -/
theorem hom_ext {p : ℕ} {U V W : ProfiniteGrp.{u}} {φ ψ : proPCoprod p U V ⟶ W}
    (hl : inl p U V ≫ φ = inl p U V ≫ ψ) (hr : inr p U V ≫ φ = inr p U V ≫ ψ) : φ = ψ := by
  apply ProfiniteGrp.hom_ext
  refine ContinuousMonoidHom.ext (congrFun
    ((relProPLimit.denseRange_ofGroup p (binFactors U V) (binIncl U V)).equalizer
      φ.hom.continuous ψ.hom.continuous (funext fun x ↦ ?_)))
  have hmon : φ.hom.toMonoidHom.comp (relProPLimit.ofGroup p (binFactors U V) (binIncl U V)) =
      ψ.hom.toMonoidHom.comp (relProPLimit.ofGroup p (binFactors U V) (binIncl U V)) := by
    apply Monoid.Coprod.hom_ext
    · exact congrArg (fun k : U ⟶ W ↦ k.hom.toMonoidHom) hl
    · exact congrArg (fun k : V ⟶ W ↦ k.hom.toMonoidHom) hr
  exact DFunLike.congr_fun hmon x

/-- Universal morphism `proPCoprod p U V ⟶ W` into a profinite pro-`p` group `W` induced by
morphisms `f : U ⟶ W` and `g : V ⟶ W`. -/
noncomputable def desc (p : ℕ) {U V W : ProfiniteGrp.{u}} (hW : TauCeti.IsProP p W)
    (f : U ⟶ W) (g : V ⟶ W) : proPCoprod p U V ⟶ W :=
  relProPLimit.liftHom p hW (Monoid.Coprod.lift f.hom.toMonoidHom g.hom.toMonoidHom) fun b ↦ by
    cases b with
    | false => exact f.hom.continuous
    | true => exact g.hom.continuous

@[simp]
theorem inl_desc (p : ℕ) {U V W : ProfiniteGrp.{u}} (hW : TauCeti.IsProP p W)
    (f : U ⟶ W) (g : V ⟶ W) : inl p U V ≫ desc p hW f g = f := by
  rw [inl, desc]
  exact relProPLimit.ofFactor_comp_liftHom p hW _ _ false

@[simp]
theorem inr_desc (p : ℕ) {U V W : ProfiniteGrp.{u}} (hW : TauCeti.IsProP p W)
    (f : U ⟶ W) (g : V ⟶ W) : inr p U V ≫ desc p hW f g = g := by
  rw [inr, desc]
  exact relProPLimit.ofFactor_comp_liftHom p hW _ _ true

/-- Universal property of `proPCoprod p U V`: there exists a unique morphism `proPCoprod p U V ⟶
W` extending `f` and `g`. -/
theorem existsUnique_desc (p : ℕ) {U V W : ProfiniteGrp.{u}} (hW : TauCeti.IsProP p W)
    (f : U ⟶ W) (g : V ⟶ W) :
    ∃! h : proPCoprod p U V ⟶ W, inl p U V ≫ h = f ∧ inr p U V ≫ h = g :=
  ⟨desc p hW f g, ⟨inl_desc p hW f g, inr_desc p hW f g⟩, fun _h ⟨hl, hr⟩ ↦
    hom_ext (hl.trans (inl_desc p hW f g).symm) (hr.trans (inr_desc p hW f g).symm)⟩

end proPCoprod

private def indexedIncl {ι : Type u} (U : ι → ProfiniteGrp.{u}) (i : ι) :
    (U i : Type u) →* Monoid.CoprodI fun j : ι ↦ (U j : Type u) :=
  Monoid.CoprodI.of (M := fun j : ι ↦ (U j : Type u))

/-- The finite indexed coproduct (free pro-`p` product) of a finite family
`U : ι → ProfiniteGrp.{u}`, constructed as the inverse limit of all finite `p`-group quotients of
`Monoid.CoprodI U` whose pullbacks to each `U i` are open. -/
def finProPCoprod (p : ℕ) {ι : Type u} (U : ι → ProfiniteGrp.{u}) :
    ProfiniteGrp.{u} :=
  relProPLimit p U (indexedIncl U)

/-- The finite indexed free pro-`p` product `finProPCoprod p U` is pro-`p`. -/
theorem isProP_finProPCoprod (p : ℕ) {ι : Type u} (U : ι → ProfiniteGrp.{u}) :
    TauCeti.IsProP p (finProPCoprod p U) :=
  isProP_relProPLimit p U (indexedIncl U)

/-- `finProPCoprod` as an indexed coproduct object in `ProPGrpCat.{u} p`. -/
@[expose]
def finProPCoprodObj (p : ℕ) {ι : Type u} (U : ι → ProPGrpCat.{u} p) :
    ProPGrpCat.{u} p :=
  ⟨finProPCoprod p fun i ↦ (U i).toProfiniteGrp, isProP_finProPCoprod p _⟩

@[simp]
theorem finProPCoprodObj_toProfiniteGrp (p : ℕ) {ι : Type u} (U : ι → ProPGrpCat.{u} p) :
    (finProPCoprodObj p U).toProfiniteGrp = finProPCoprod p fun i ↦ (U i).toProfiniteGrp := rfl

namespace finProPCoprod

/-- Coproduct inclusion `U i ⟶ finProPCoprod p U` for `i : ι`. -/
def inl (p : ℕ) {ι : Type u} (U : ι → ProfiniteGrp.{u}) (i : ι) :
    U i ⟶ finProPCoprod p U :=
  relProPLimit.ofFactor p U (indexedIncl U) i

/-- Two morphisms out of `finProPCoprod p U` into a profinite group `W` agreeing after composition
with `inl p U i` for all `i : ι` are equal. -/
theorem hom_ext {p : ℕ} {ι : Type u} {U : ι → ProfiniteGrp.{u}}
    {W : ProfiniteGrp.{u}} {φ ψ : finProPCoprod p U ⟶ W}
    (h : ∀ i : ι, inl p U i ≫ φ = inl p U i ≫ ψ) : φ = ψ := by
  apply ProfiniteGrp.hom_ext
  refine ContinuousMonoidHom.ext (congrFun
    ((relProPLimit.denseRange_ofGroup p U (indexedIncl U)).equalizer
      φ.hom.continuous ψ.hom.continuous (funext fun x ↦ ?_)))
  have hmon : φ.hom.toMonoidHom.comp (relProPLimit.ofGroup p U (indexedIncl U)) =
      ψ.hom.toMonoidHom.comp (relProPLimit.ofGroup p U (indexedIncl U)) := by
    apply Monoid.CoprodI.ext_hom
    intro i
    exact congrArg (fun k : U i ⟶ W ↦ k.hom.toMonoidHom) (h i)
  exact DFunLike.congr_fun hmon x

/-- Universal morphism `finProPCoprod p U ⟶ W` into a profinite pro-`p` group `W` induced by
a family of morphisms `f : ∀ i : ι, U i ⟶ W`. -/
noncomputable def desc (p : ℕ) {ι : Type u} {U : ι → ProfiniteGrp.{u}}
    {W : ProfiniteGrp.{u}} (hW : TauCeti.IsProP p W) (f : ∀ i : ι, U i ⟶ W) :
    finProPCoprod p U ⟶ W :=
  relProPLimit.liftHom p hW (Monoid.CoprodI.lift fun i ↦ (f i).hom.toMonoidHom) fun i ↦ by
    have hcomp :
        (Monoid.CoprodI.lift (M := fun j : ι ↦ (U j : Type u))
          fun j ↦ (f j).hom.toMonoidHom).comp (indexedIncl U i) =
        (f i).hom.toMonoidHom :=
      Monoid.CoprodI.lift_comp_of (M := fun j : ι ↦ (U j : Type u)) _ i
    rw [hcomp]
    exact (f i).hom.continuous

@[simp]
theorem inl_desc (p : ℕ) {ι : Type u} {U : ι → ProfiniteGrp.{u}}
    {W : ProfiniteGrp.{u}} (hW : TauCeti.IsProP p W) (f : ∀ i : ι, U i ⟶ W) (i : ι) :
    inl p U i ≫ desc p hW f = f i := by
  rw [inl, desc]
  exact relProPLimit.ofFactor_comp_liftHom p hW _ _ i

/-- Universal property of `finProPCoprod p U`: there exists a unique morphism `finProPCoprod p U ⟶
W` extending the family `f`. -/
theorem existsUnique_desc (p : ℕ) {ι : Type u} {U : ι → ProfiniteGrp.{u}}
    {W : ProfiniteGrp.{u}} (hW : TauCeti.IsProP p W) (f : ∀ i : ι, U i ⟶ W) :
    ∃! h : finProPCoprod p U ⟶ W, ∀ i : ι, inl p U i ≫ h = f i :=
  ⟨desc p hW f, inl_desc p hW f, fun _h hh ↦
    hom_ext fun i ↦ (hh i).trans (inl_desc p hW f i).symm⟩

end finProPCoprod

end Coproducts

/-! ### Finite partition decomposition Equation (1) (pro-`p` case) -/

section Partition

private theorem tendsto_sum_elim_cofinite {α β G : Type*} {l : Filter G}
    {f : α → G} {g : β → G} (hf : Filter.Tendsto f Filter.cofinite l)
    (hg : Filter.Tendsto g Filter.cofinite l) :
    Filter.Tendsto (Sum.elim f g) Filter.cofinite l := by
  rw [Filter.tendsto_def] at hf hg ⊢
  intro s hs
  rw [Filter.mem_cofinite]
  have hfs : (f ⁻¹' s)ᶜ.Finite := Filter.mem_cofinite.mp (hf s hs)
  have hgs : (g ⁻¹' s)ᶜ.Finite := Filter.mem_cofinite.mp (hg s hs)
  have hunion : (Sum.elim f g ⁻¹' s)ᶜ ⊆
      (Sum.inl '' (f ⁻¹' s)ᶜ) ∪ (Sum.inr '' (g ⁻¹' s)ᶜ) := by
    rintro (a | b) hx
    · exact Or.inl ⟨a, hx, rfl⟩
    · exact Or.inr ⟨b, hx, rfl⟩
  exact ((hfs.image Sum.inl).union (hgs.image Sum.inr)).subset hunion

private theorem tendsto_sigma_cofinite {ι : Type*} [Finite ι] {S : ι → Type*}
    {G : Type*} [TopologicalSpace G] {x₀ : G}
    {f : ∀ j : ι, S j → G} (hf : ∀ j : ι, Filter.Tendsto (f j) Filter.cofinite (nhds x₀)) :
    Filter.Tendsto (fun p : Σ j : ι, S j ↦ f p.1 p.2) Filter.cofinite (nhds x₀) := by
  rw [Filter.tendsto_def]
  intro U hU
  rw [Filter.mem_cofinite]
  have hfin : ∀ j : ι, (f j ⁻¹' U)ᶜ.Finite := fun j ↦
    Filter.mem_cofinite.mp (Filter.tendsto_def.mp (hf j) U hU)
  let B : Type _ := Σ j : ι, {s : S j // f j s ∉ U}
  have : ∀ j : ι, Finite {s : S j // f j s ∉ U} := fun j ↦ (hfin j).to_subtype
  let emb : B → Σ j : ι, S j := fun b ↦ ⟨b.1, b.2.1⟩
  have hsub : ((fun p : Σ j : ι, S j ↦ f p.1 p.2) ⁻¹' U)ᶜ ⊆ Set.range emb := by
    rintro ⟨j, s⟩ hs
    exact ⟨⟨j, ⟨s, hs⟩⟩, rfl⟩
  exact (Set.finite_range emb).subset hsub

namespace freeProPObj

/-- **Equation (1) (binary pro-`p` case):** `freeProPObj p (S₁ ⊕ S₂)` is
canonically isomorphic in `ProfiniteGrp` to `proPCoprod p (freeProPObj p S₁) (freeProPObj p S₂)`. -/
noncomputable def sumIso (p : ℕ) (S₁ S₂ : Type u) :
    freeProPObj p (S₁ ⊕ S₂) ≅ proPCoprod p (freeProPObj p S₁) (freeProPObj p S₂) where
  hom :=
    liftConvergent p (isProP_proPCoprod p _ _)
      (Sum.elim (fun s₁ ↦ proPCoprod.inl p _ _ (of s₁)) (fun s₂ ↦ proPCoprod.inr p _ _ (of s₂)))
      (tendsto_sum_elim_cofinite
        (by
          have h1 : (proPCoprod.inl p (freeProPObj p S₁) (freeProPObj p S₂) :
              freeProPObj p S₁ → proPCoprod p _ _) 1 = 1 :=
            map_one (proPCoprod.inl p _ _).hom
          rw [← h1]
          exact ((proPCoprod.inl p _ _).hom.continuous.tendsto 1).comp
            (tendsto_of_cofinite_nhds_one p S₁))
        (by
          have h2 : (proPCoprod.inr p (freeProPObj p S₁) (freeProPObj p S₂) :
              freeProPObj p S₂ → proPCoprod p _ _) 1 = 1 :=
            map_one (proPCoprod.inr p _ _).hom
          rw [← h2]
          exact ((proPCoprod.inr p _ _).hom.continuous.tendsto 1).comp
            (tendsto_of_cofinite_nhds_one p S₂)))
  inv :=
    proPCoprod.desc p (isProP_freeProPObj p (S₁ ⊕ S₂))
      (mapOfInjective p Sum.inl Sum.inl_injective)
      (mapOfInjective p Sum.inr Sum.inr_injective)
  hom_inv_id := by
    apply profiniteHom_ext
    rintro (s₁ | s₂)
    · rw [ProfiniteGrp.comp_apply, ProfiniteGrp.id_apply, liftConvergent_of, Sum.elim_inl,
        ← ProfiniteGrp.comp_apply, proPCoprod.inl_desc, mapOfInjective_of]
    · rw [ProfiniteGrp.comp_apply, ProfiniteGrp.id_apply, liftConvergent_of, Sum.elim_inr,
        ← ProfiniteGrp.comp_apply, proPCoprod.inr_desc, mapOfInjective_of]
  inv_hom_id := by
    apply proPCoprod.hom_ext
    · rw [← Category.assoc, proPCoprod.inl_desc, Category.comp_id]
      apply profiniteHom_ext
      intro s₁
      rw [ProfiniteGrp.comp_apply, mapOfInjective_of, liftConvergent_of, Sum.elim_inl]
    · rw [← Category.assoc, proPCoprod.inr_desc, Category.comp_id]
      apply profiniteHom_ext
      intro s₂
      rw [ProfiniteGrp.comp_apply, mapOfInjective_of, liftConvergent_of, Sum.elim_inr]

@[simp]
theorem sumIso_hom_of_inl (p : ℕ) (S₁ S₂ : Type u) (s₁ : S₁) :
    (sumIso p S₁ S₂).hom (of (Sum.inl s₁)) = proPCoprod.inl p _ _ (of s₁) := by
  dsimp [sumIso]
  rw [liftConvergent_of, Sum.elim_inl]

@[simp]
theorem sumIso_hom_of_inr (p : ℕ) (S₁ S₂ : Type u) (s₂ : S₂) :
    (sumIso p S₁ S₂).hom (of (Sum.inr s₂)) = proPCoprod.inr p _ _ (of s₂) := by
  dsimp [sumIso]
  rw [liftConvergent_of, Sum.elim_inr]

@[simp]
theorem inl_comp_sumIso_inv (p : ℕ) (S₁ S₂ : Type u) :
    proPCoprod.inl p _ _ ≫ (sumIso p S₁ S₂).inv = mapOfInjective p Sum.inl Sum.inl_injective := by
  simp [sumIso]

@[simp]
theorem inr_comp_sumIso_inv (p : ℕ) (S₁ S₂ : Type u) :
    proPCoprod.inr p _ _ ≫ (sumIso p S₁ S₂).inv = mapOfInjective p Sum.inr Sum.inr_injective := by
  simp [sumIso]

/-- **Equation (1) (finite indexed pro-`p` case):** for `[Finite ι]`,
`freeProPObj p (Σ j : ι, S j)` is canonically isomorphic in `ProfiniteGrp` to
`finProPCoprod p (fun j ↦ freeProPObj p (S j))`. -/
noncomputable def sigmaIso (p : ℕ) {ι : Type u} [Finite ι] (S : ι → Type u) :
    freeProPObj p (Σ j : ι, S j) ≅ finProPCoprod p (fun j ↦ freeProPObj p (S j)) where
  hom :=
    liftConvergent p (isProP_finProPCoprod p _)
      (fun q ↦ finProPCoprod.inl p _ q.1 (of q.2))
      (tendsto_sigma_cofinite
        (f := fun j (s : S j) ↦ finProPCoprod.inl p (fun i ↦ freeProPObj p (S i)) j (of s))
        fun j ↦ by
          have hj : (finProPCoprod.inl p (fun i ↦ freeProPObj p (S i)) j :
              freeProPObj p (S j) → finProPCoprod p _) 1 = 1 :=
            map_one (finProPCoprod.inl p _ j).hom
          rw [← hj]
          exact ((finProPCoprod.inl p _ j).hom.continuous.tendsto 1).comp
            (tendsto_of_cofinite_nhds_one p (S j)))
  inv :=
    finProPCoprod.desc p (isProP_freeProPObj p (Σ j : ι, S j))
      fun j ↦ mapOfInjective p (Sigma.mk j) sigma_mk_injective
  hom_inv_id := by
    apply profiniteHom_ext
    rintro ⟨j, s⟩
    rw [ProfiniteGrp.comp_apply, ProfiniteGrp.id_apply, liftConvergent_of,
      ← ProfiniteGrp.comp_apply, finProPCoprod.inl_desc, mapOfInjective_of]
  inv_hom_id := by
    apply finProPCoprod.hom_ext
    intro j
    rw [← Category.assoc, finProPCoprod.inl_desc, Category.comp_id]
    apply profiniteHom_ext
    intro s
    rw [ProfiniteGrp.comp_apply, mapOfInjective_of, liftConvergent_of]

@[simp]
theorem sigmaIso_hom_of (p : ℕ) {ι : Type u} [Finite ι] (S : ι → Type u) (j : ι) (s : S j) :
    (sigmaIso p S).hom (of ⟨j, s⟩) = finProPCoprod.inl p _ j (of s) := by
  dsimp [sigmaIso]
  rw [liftConvergent_of]

@[simp]
theorem inl_comp_sigmaIso_inv (p : ℕ) {ι : Type u} [Finite ι] (S : ι → Type u) (j : ι) :
    finProPCoprod.inl p _ j ≫ (sigmaIso p S).inv =
      mapOfInjective p (Sigma.mk j) sigma_mk_injective := by
  simp [sigmaIso]

end freeProPObj

end Partition

/-! ### Section 5 projectives cover for pro-`p` groups -/

section ProjectiveCover

private structure DiscreteCopy (α : Type u) : Type u where
  val : α

/-- **Section 5 projectives cover (pro-`p` case).** Every profinite pro-`p` group `G` admits a
continuous surjective homomorphism `freeProPObj p G ⟶ G`. -/
theorem exists_surjective_freeProPObj (p : ℕ) (G : ProfiniteGrp.{u}) (hG : TauCeti.IsProP p G) :
    ∃ π : freeProPObj p G ⟶ G, Function.Surjective π := by
  classical
  obtain ⟨s, hsconv, hsdense⟩ := TauCeti.exists_convergesToOne_topologicallyGenerates (G := G)
  let _ : TopologicalSpace (DiscreteCopy ↥G) := ⊥
  have : DiscreteTopology (DiscreteCopy ↥G) := ⟨rfl⟩
  let a : DiscreteCopy ↥G → ↥G := fun g ↦ if g.val ∈ s then g.val else 1
  have haconv : Filter.Tendsto a Filter.cofinite (nhds 1) := by
    rw [Filter.tendsto_def]
    intro U hU
    rw [Filter.mem_cofinite]
    have hfin : {x : G | x ∈ s ∧ x ∉ U}.Finite :=
      (TauCeti.convergesToOne_iff.mp hsconv) U hU
    have hinj : Function.Injective (DiscreteCopy.val : DiscreteCopy ↥G → ↥G) := fun x y h ↦ by
      cases x; cases y; cases h; rfl
    refine (hfin.preimage hinj.injOn).subset fun g hg ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, a] at hg ⊢
    by_cases hgs : g.val ∈ s
    · simp only [hgs, ↓reduceIte] at hg
      exact ⟨hgs, hg⟩
    · simp only [hgs, ↓reduceIte] at hg
      exact absurd (mem_of_mem_nhds hU) hg
  let f : OnePoint (DiscreteCopy ↥G) → ↥G := fun x ↦ x.elim 1 a
  have hfcont : @Continuous (OnePoint (DiscreteCopy ↥G)) G
      (onePointDiscreteTopology (DiscreteCopy ↥G)) _ f :=
    (OnePoint.continuous_iff_from_discrete f).mpr haconv
  let π₀ : freeProPObj p (DiscreteCopy ↥G) ⟶ G :=
    freeProPObj.lift p hG f hfcont (OnePoint.elim_infty 1 a)
  have hπ₀ : Function.Surjective π₀ := by
    refine @TauCeti.freeProCPointed.lift_surjective (TauCeti.finiteGroupClassP.{u} p)
      (OnePoint (DiscreteCopy ↥G)) (onePointDiscreteTopology (DiscreteCopy ↥G)) ∞ G _ _ _ _ _
      (TauCeti.isProC_finiteGroupClassP_iff.mpr hG) f hfcont (OnePoint.elim_infty 1 a) ?_
    rw [Subgroup.dense_iff_topologicalClosure_eq_top]
    refine top_unique (hsdense ▸ Subgroup.topologicalClosure_mono (Subgroup.closure_mono ?_))
    intro x hx
    refine ⟨((⟨x⟩ : DiscreteCopy ↥G) : OnePoint (DiscreteCopy ↥G)), ?_⟩
    simp [f, a, hx]
  have hinjMk : Function.Injective (DiscreteCopy.mk : ↥G → DiscreteCopy ↥G) :=
    fun _ _ h ↦ DiscreteCopy.mk.inj h
  let idx : freeProPObj p G ⟶ freeProPObj p (DiscreteCopy ↥G) :=
    freeProPObj.mapOfInjective p DiscreteCopy.mk hinjMk
  refine ⟨idx ≫ π₀, fun y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hπ₀ y
  have hsurj : Function.Surjective idx := by
    have hinjVal : Function.Injective (DiscreteCopy.val : DiscreteCopy ↥G → ↥G) := fun x y h ↦ by
      cases x; cases y; cases h; rfl
    let invIdx : freeProPObj p (DiscreteCopy ↥G) ⟶ freeProPObj p G :=
      freeProPObj.mapOfInjective p DiscreteCopy.val hinjVal
    refine Function.RightInverse.surjective (g := invIdx) fun w ↦ ?_
    have hcomp : invIdx ≫ idx = 𝟙 (freeProPObj p (DiscreteCopy ↥G)) := by
      apply freeProPObj.profiniteHom_ext
      rintro ⟨g⟩
      rw [ProfiniteGrp.comp_apply, ProfiniteGrp.id_apply]
      dsimp [invIdx, idx]
      rw [freeProPObj.mapOfInjective_of, freeProPObj.mapOfInjective_of]
    exact DFunLike.congr_fun (congrArg ProfiniteGrp.Hom.hom hcomp) w
  obtain ⟨w, rfl⟩ := hsurj z
  exact ⟨w, rfl⟩

end ProjectiveCover

end Papers.arxiv_2609_21513
