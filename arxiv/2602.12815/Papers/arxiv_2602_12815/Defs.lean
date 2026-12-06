module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrinit Singh, "Subgroup measures and
   profinite rigidity in free groups", arXiv:2602.12815 (v2), https://arxiv.org/abs/2602.12815v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FreeGroup.AlgebraicClosure
public import PaperLib.GroupTheory.MarkedGroup.Word
public import PaperLib.GroupTheory.Profinite.FreeFactorPillar
public import PaperLib.GroupTheory.Profinite.FreeProduct
public import PaperLib.GroupTheory.Profinite.OrbitExtension
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
public import Papers.arxiv_2602_12815.InternalFreeProd

/-!
# Definitions for Subgroup Measures and Profinite Rigidity in Free Groups

Core definitions for `arXiv:2602.12815v2` (*Subgroup measures and profinite rigidity in free
groups*, Shrinit Singh): word measures, subgroup measures, marked and setwise profinite rigidity,
universal rigidity, measure-preserving automorphisms, algebraic closure, free profinite factors,
profinite characteristicity, measure detection, free-product gluing setups, and tuple rigidity.
-/

public section

universe u v

namespace Papers.arxiv_2602_12815

open CategoryTheory

/-! ### 1. Word Maps and Word Profinite Rigidity (`sec:words`, `def:word-rigid`) -/

/-- The word map `w_G : (α → G) → G` induced by a word `w : FreeGroup α` (`sec:words`). -/
public abbrev wordMap {α G : Type*} [Group G] (w : FreeGroup α) (g : α → G) : G :=
  FreeGroup.evalWord w g

/-- The probability mass `μ_w(g) = |w_G⁻¹(g)| / |G|^|α|` in `ℚ` (`sec:words`). -/
noncomputable def wordMeasureProb {α : Type*} (w : FreeGroup α)
    (G : Type*) [Group G] (g : G) : ℚ :=
  (Nat.card { f : α → G // wordMap w f = g } : ℚ) / (Nat.card (α → G) : ℚ)

theorem wordMeasureProb_def {α : Type*} (w : FreeGroup α)
    (G : Type*) [Group G] (g : G) :
    wordMeasureProb w G g =
      (Nat.card { f : α → G // wordMap w f = g } : ℚ) / (Nat.card (α → G) : ℚ) := by
  rw [wordMeasureProb]

/-- Intrinsic profinite rigidity of an element `w` of a group `G` (`def:word-rigid`). -/
def IsElementProfinitelyRigid {G : Type*} [Group G] (w : G) : Prop :=
  ∀ u : G,
    (∀ (K : Type) [Group K] [Finite K] (g : K),
      Nat.card { φ : G →* K // φ u = g } = Nat.card { φ : G →* K // φ w = g }) →
    ∃ φ : MulAut G, φ w = u

@[simp]
theorem isElementProfinitelyRigid_iff {G : Type*} [Group G] (w : G) :
    IsElementProfinitelyRigid w ↔
      ∀ u : G,
        (∀ (K : Type) [Group K] [Finite K] (g : K),
          Nat.card { φ : G →* K // φ u = g } = Nat.card { φ : G →* K // φ w = g }) →
        ∃ φ : MulAut G, φ w = u := by
  rw [IsElementProfinitelyRigid]

/-- A word `w ∈ F_n` is profinitely rigid (`def:word-rigid`, `main.tex:108-111`). -/
public abbrev IsWordProfinitelyRigid {α : Type*} [Finite α] (w : FreeGroup α) : Prop :=
  PaperLib.FreeGroup.IsWordProfinitelyRigid w

/-- A word `w ∈ F_n` is universally profinitely rigid if it is profinitely rigid in `F_n * P`
for every finitely generated free group `P` (`def:word-rigid`, `main.tex:111-113`). -/
def IsUniversallyWordProfinitelyRigid {n : ℕ} (w : FreeGroup (Fin n)) : Prop :=
  ∀ (P : Type) [Group P] [IsFreeGroup P] [Group.FG P],
    IsElementProfinitelyRigid (Monoid.Coprod.inl (N := P) w)

@[simp]
theorem isUniversallyWordProfinitelyRigid_iff {n : ℕ} (w : FreeGroup (Fin n)) :
    IsUniversallyWordProfinitelyRigid w ↔
      ∀ (P : Type) [Group P] [IsFreeGroup P] [Group.FG P],
        IsElementProfinitelyRigid (Monoid.Coprod.inl (N := P) w) := by
  rw [IsUniversallyWordProfinitelyRigid]

/-! ### 2. Subgroup Measures and Marked/Setwise/Universal Rigidity (`sec:two-notions`) -/

/-- The probability mass `Pr^P_{H, K}(h) = |{f ∈ Hom(P, K) | f|_H = h}| / |Hom(P, K)|` in `ℚ`
(`sec:two-notions`, `main.tex:138-142`). -/
noncomputable def subgroupMeasureProb {P : Type*} [Group P] (H : Subgroup P)
    (K : Type*) [Group K] (h : H →* K) : ℚ :=
  (Nat.card { f : P →* K // f.comp H.subtype = h } : ℚ) / (Nat.card (P →* K) : ℚ)

theorem subgroupMeasureProb_def {P : Type*} [Group P] (H : Subgroup P)
    (K : Type*) [Group K] (h : H →* K) :
    subgroupMeasureProb H K h =
      (Nat.card { f : P →* K // f.comp H.subtype = h } : ℚ) / (Nat.card (P →* K) : ℚ) := by
  rw [subgroupMeasureProb]

/-- Subgroups `H₁, H₂ ≤ G` are measure equivalent via `α : H₁ ≃* H₂` (`eq:meq`,
`main.tex:148-153`). -/
public abbrev AreMeasureEquivalent {G : Type*} [Group G] {H₁ H₂ : Subgroup G}
    (α : H₁ ≃* H₂) : Prop :=
  PaperLib.Subgroup.SameSubgroupMeasures α

/-- Marked profinite rigidity of a subgroup `H ≤ G` (`def:rigid`, `main.tex:163-169`). -/
def IsProfinitelyRigid {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ (L : Subgroup G), L.FG → ∀ (α : H ≃* L), AreMeasureEquivalent α →
    ∃ φ : MulAut G, H.map φ.toMonoidHom = L ∧ ∀ h : H, (φ h : G) = α h

@[simp]
theorem isProfinitelyRigid_iff {G : Type*} [Group G] (H : Subgroup G) :
    IsProfinitelyRigid H ↔
      ∀ (L : Subgroup G), L.FG → ∀ (α : H ≃* L), AreMeasureEquivalent α →
        ∃ φ : MulAut G, H.map φ.toMonoidHom = L ∧ ∀ h : H, (φ h : G) = α h := by
  rw [IsProfinitelyRigid]

/-- Setwise profinite rigidity of a subgroup `H ≤ G` (`def:setwise`, `main.tex:170-175`). -/
def IsSetwiseProfinitelyRigid {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ (L : Subgroup G), L.FG → (∃ α : H ≃* L, AreMeasureEquivalent α) →
    ∃ φ : MulAut G, H.map φ.toMonoidHom = L

@[simp]
theorem isSetwiseProfinitelyRigid_iff {G : Type*} [Group G] (H : Subgroup G) :
    IsSetwiseProfinitelyRigid H ↔
      ∀ (L : Subgroup G), L.FG → (∃ α : H ≃* L, AreMeasureEquivalent α) →
        ∃ φ : MulAut G, H.map φ.toMonoidHom = L := by
  rw [IsSetwiseProfinitelyRigid]

/-- Universal marked profinite rigidity of `H ≤ F` (`def:universal-rigid`, `main.tex:182-187`). -/
def IsUniversallyProfinitelyRigid {F : Type u} [Group F] (H : Subgroup F) : Prop :=
  ∀ (P : Type u) [Group P] [IsFreeGroup P] [Group.FG P],
    IsProfinitelyRigid (H.map (Monoid.Coprod.inl : F →* Monoid.Coprod F P))

@[simp]
theorem isUniversallyProfinitelyRigid_iff {F : Type u} [Group F] (H : Subgroup F) :
    IsUniversallyProfinitelyRigid H ↔
      ∀ (P : Type u) [Group P] [IsFreeGroup P] [Group.FG P],
        IsProfinitelyRigid (H.map (Monoid.Coprod.inl : F →* Monoid.Coprod F P)) := by
  rw [IsUniversallyProfinitelyRigid]

/-- Universal setwise profinite rigidity of `H ≤ F` (`def:universal-rigid`, `main.tex:182-187`). -/
def IsUniversallySetwiseProfinitelyRigid {F : Type u} [Group F] (H : Subgroup F) : Prop :=
  ∀ (P : Type u) [Group P] [IsFreeGroup P] [Group.FG P],
    IsSetwiseProfinitelyRigid (H.map (Monoid.Coprod.inl : F →* Monoid.Coprod F P))

@[simp]
theorem isUniversallySetwiseProfinitelyRigid_iff {F : Type u} [Group F] (H : Subgroup F) :
    IsUniversallySetwiseProfinitelyRigid H ↔
      ∀ (P : Type u) [Group P] [IsFreeGroup P] [Group.FG P],
        IsSetwiseProfinitelyRigid (H.map (Monoid.Coprod.inl : F →* Monoid.Coprod F P)) := by
  rw [IsUniversallySetwiseProfinitelyRigid]

/-! ### 3. Measure-Preserving Automorphisms and Stabilizer Restriction (`sec:mp`) -/

/-- The subgroup `MP_G(H) ≤ Aut(H)` of automorphisms of `H` that are measure equivalences
relative to `G` (`main.tex:258, 752`). -/
def mpSubgroup {G : Type*} [Group G] (H : Subgroup G) : Subgroup (MulAut H) where
  carrier := { γ : MulAut H | AreMeasureEquivalent γ }
  mul_mem' {γ₁ γ₂} h₁ h₂ := by
    have ht : AreMeasureEquivalent (γ₂.trans γ₁) := h₂.trans h₁
    exact ht
  one_mem' := PaperLib.Subgroup.SameSubgroupMeasures.refl H
  inv_mem' {γ} h := h.symm

@[simp]
theorem mem_mpSubgroup {G : Type*} [Group G] {H : Subgroup G} {γ : MulAut H} :
    γ ∈ mpSubgroup H ↔ AreMeasureEquivalent γ := Iff.rfl

/-- The setwise stabilizer `Stab_{Aut(G)}(H) ≤ Aut(G)` (`main.tex:263, 757`). -/
def stabAut {G : Type*} [Group G] (H : Subgroup G) : Subgroup (MulAut G) where
  carrier := { ψ : MulAut G | H.map ψ.toMonoidHom = H }
  mul_mem' {ψ₁ ψ₂} h₁ h₂ := by
    change H.map (ψ₁.toMonoidHom.comp ψ₂.toMonoidHom) = H
    rw [← Subgroup.map_map, h₂, h₁]
  one_mem' := by
    change H.map (MonoidHom.id G) = H
    exact Subgroup.map_id H
  inv_mem' {ψ} h := by
    have h1 := congrArg (Subgroup.map ψ.symm.toMonoidHom) h
    rw [Subgroup.map_map] at h1
    have hid : ψ.symm.toMonoidHom.comp ψ.toMonoidHom = MonoidHom.id G := by
      ext x; simp
    rw [hid, Subgroup.map_id] at h1
    exact h1.symm

@[simp]
theorem mem_stabAut {G : Type*} [Group G] {H : Subgroup G} {ψ : MulAut G} :
    ψ ∈ stabAut H ↔ H.map ψ.toMonoidHom = H := Iff.rfl

/-- The restriction homomorphism `ρ_H : Stab_{Aut(G)}(H) →* Aut(H)` (`main.tex:263, 757`). -/
def stabRestrictHom {G : Type*} [Group G] (H : Subgroup G) : stabAut H →* MulAut H where
  toFun ψ :=
    { toFun := fun h ↦
        ⟨ψ.1 h.1, Eq.mp (congrArg (fun S : Subgroup G ↦ ψ.1 h.1 ∈ S) ψ.2)
          (Subgroup.mem_map_of_mem _ h.2)⟩
      invFun := fun h ↦ ⟨ψ.1.symm h.1, by
        have hmem : h.1 ∈ H.map ψ.1.toMonoidHom :=
          Eq.mp (congrArg (fun S : Subgroup G ↦ h.1 ∈ S) ψ.2.symm) h.2
        obtain ⟨x, hx, hxe⟩ := hmem
        have : ψ.1.symm h.1 = x := by rw [← hxe]; exact ψ.1.symm_apply_apply x
        rwa [this]⟩
      left_inv := fun h ↦ Subtype.ext (ψ.1.symm_apply_apply h.1)
      right_inv := fun h ↦ Subtype.ext (ψ.1.apply_symm_apply h.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul ψ.1 x.1 y.1) }
  map_one' := by ext h; rfl
  map_mul' _ _ := by ext h; rfl

@[simp]
theorem coe_stabRestrictHom_apply {G : Type*} [Group G] (H : Subgroup G)
    (ψ : stabAut H) (h : H) :
    ((stabRestrictHom H ψ h : H) : G) = ψ.1 h.1 := by
  rw [stabRestrictHom]
  rfl

/-! ### 4. Algebraic Closure, Free Profinite Factors, and Profinite Characteristicity -/

/-- A subgroup `K ≤ F` is algebraic if the only free factor of `F` containing `K` is `⊤`
(`def:acl`, `main.tex:574-576`). -/
public abbrev IsAlgebraic {G : Type u} [Group G] (K : Subgroup G) : Prop :=
  Subgroup.IsAlgebraicIn K

/-- The algebraic closure `acl_F(K)` (`def:acl`, `main.tex:577-585`). -/
public abbrev algClosure {G : Type u} [Group G] (K : Subgroup G) : Subgroup G :=
  Subgroup.algebraicClosure K

/-- Free profinite factor of a profinite group (`def:free-prof-factor`, `main.tex:623-630`). -/
public abbrev IsFreeProfiniteFactor {G : ProfiniteGrp.{u}} (L : ClosedSubgroup G) : Prop :=
  PaperLib.ProfiniteGrp.IsFreeProfiniteFactor L

/-- Relative splitting hypothesis of Jaikin-Zapirain--Souza--Zalesski (`[JSZ, Theorem 4.1]`,
`arXiv:2603.16674`, cited in `lem:smallest-factor`, `main.tex:639-646`): if `F` is a finitely
generated free group, `K ≤ F` is finitely generated, and `F̂ = L ∐ M` is a binary free profinite
product with `η(K) ≤ L`, then there exists a free factor `F₁ ≤ F` containing `K` such that
`overline{F₁}` lies in a conjugate of `L` or of `M`. -/
def JaikinZapirainSouzaZalesskiSplittingHypothesis : Prop :=
  ∀ {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F] {K : Subgroup F},
    K.FG →
    ∀ (L M : ClosedSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of F))),
      ProfiniteGrp.IsBinaryFreeProCProduct (fun _ : FiniteGrp.{u} ↦ True)
        (ProfiniteGrp.ofClosedSubgroup L) (ProfiniteGrp.ofClosedSubgroup M)
        (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of F))
        (PaperLib.ProfiniteGrp.closedSubgroupIncl L)
        (PaperLib.ProfiniteGrp.closedSubgroupIncl M) →
      K.map (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F)).hom ≤ L.toSubgroup →
      ∃ (F₁ : Subgroup F), Group.IsFreeFactor F F₁ ∧ K ≤ F₁ ∧
        ∃ g : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of F),
          (F₁.map (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F)).hom).topologicalClosure.map
              (MulAut.conj g).toMonoidHom ≤ L.toSubgroup ∨
          (F₁.map (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F)).hom).topologicalClosure.map
              (MulAut.conj g).toMonoidHom ≤ M.toSubgroup

theorem jaikinZapirainSouzaZalesskiSplittingHypothesis_iff :
    JaikinZapirainSouzaZalesskiSplittingHypothesis.{u} ↔
      ∀ {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F] {K : Subgroup F},
        K.FG →
        ∀ (L M : ClosedSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of F))),
          ProfiniteGrp.IsBinaryFreeProCProduct (fun _ : FiniteGrp.{u} ↦ True)
            (ProfiniteGrp.ofClosedSubgroup L) (ProfiniteGrp.ofClosedSubgroup M)
            (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of F))
            (PaperLib.ProfiniteGrp.closedSubgroupIncl L)
            (PaperLib.ProfiniteGrp.closedSubgroupIncl M) →
          K.map (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F)).hom ≤ L.toSubgroup →
          ∃ (F₁ : Subgroup F), Group.IsFreeFactor F F₁ ∧ K ≤ F₁ ∧
            ∃ g : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of F),
              (F₁.map
                (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F)).hom).topologicalClosure.map
                  (MulAut.conj g).toMonoidHom ≤ L.toSubgroup ∨
              (F₁.map
                (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F)).hom).topologicalClosure.map
                  (MulAut.conj g).toMonoidHom ≤ M.toSubgroup := by
  rw [JaikinZapirainSouzaZalesskiSplittingHypothesis]

/-- Non-orientable surface-word profinite rigidity hypothesis of Ascari--Fruchter (`[AF]`,
`arXiv:2505.20960`, cited in `cor:examples`, `main.tex:1778-1792`): for every `c ≥ 1`, the
non-orientable surface word `z_1^2 ⋯ z_c^2` is profinitely rigid in `F_c`. -/
def AscariFruchterNonorientableWordRigidityHypothesis : Prop :=
  ∀ (c : ℕ), 1 ≤ c →
    PaperLib.FreeGroup.IsWordProfinitelyRigid
      (TauCeti.SurfaceGroup.nonorientableWord (fun i : Fin c ↦ FreeGroup.of i) Fin.elim0)

theorem ascariFruchterNonorientableWordRigidityHypothesis_iff :
    AscariFruchterNonorientableWordRigidityHypothesis ↔
      ∀ (c : ℕ), 1 ≤ c →
        PaperLib.FreeGroup.IsWordProfinitelyRigid
          (TauCeti.SurfaceGroup.nonorientableWord
            (fun i : Fin c ↦ FreeGroup.of i) Fin.elim0) := by
  rw [AscariFruchterNonorientableWordRigidityHypothesis]

/-- The closure `overline{H}` of a subgroup `H ≤ G` inside the profinite completion `Ĝ`. -/
def completionClosure {G : Type u} [Group G] (H : Subgroup G) :
    ClosedSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) where
  toSubgroup := (H.map (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom).topologicalClosure
  isClosed' := Subgroup.isClosed_topologicalClosure _

@[simp]
theorem completionClosure_toSubgroup {G : Type u} [Group G] (H : Subgroup G) :
    (completionClosure H).toSubgroup =
      (H.map (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom).topologicalClosure := by
  rw [completionClosure]

/-- A finite-index subgroup `H ≤ G` is profinitely characteristic if its closure in `Ĝ` is
invariant under every continuous automorphism of `Ĝ` (`def:profchar`, `main.tex:1087-1092`). -/
def IsProfinitelyCharacteristic {G : Type u} [Group G] (H : Subgroup G) : Prop :=
  H.FiniteIndex ∧
    ∀ Θ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G),
      (completionClosure H).toSubgroup.map Θ.toMulEquiv.toMonoidHom =
        (completionClosure H).toSubgroup

@[simp]
theorem isProfinitelyCharacteristic_iff {G : Type u} [Group G] (H : Subgroup G) :
    IsProfinitelyCharacteristic H ↔
      H.FiniteIndex ∧
        ∀ Θ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
          ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G),
          (completionClosure H).toSubgroup.map Θ.toMulEquiv.toMonoidHom =
            (completionClosure H).toSubgroup := by
  rw [IsProfinitelyCharacteristic]

/-- A subgroup `H ≤ G` is measure-detected if every finitely generated subgroup measure
equivalent to `H` equals `H` (`main.tex:318, 1216, 1325`). -/
def IsMeasureDetected {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ (L : Subgroup G), L.FG → (∃ α : H ≃* L, AreMeasureEquivalent α) → L = H

@[simp]
theorem isMeasureDetected_iff {G : Type*} [Group G] (H : Subgroup G) :
    IsMeasureDetected H ↔
      ∀ (L : Subgroup G), L.FG → (∃ α : H ≃* L, AreMeasureEquivalent α) → L = H := by
  rw [IsMeasureDetected]

/-! ### 5. Free-Product Setup and Open Questions (`def:setup`, `q:setwise-freeprod-converse`,
`q:transitivity`) -/

/-- Factor image `L_i := α(H_i) ≤ F` in the free-product setup (`def:setup`,
`main.tex:1430-1439`). -/
def setupFactor {F : Type*} [Group F] {ι : Type*} {H_fac : ι → Subgroup F}
    {L : Subgroup F} (α : (⨆ j, H_fac j : Subgroup F) ≃* L) (i : ι) : Subgroup F :=
  ((H_fac i).subgroupOf (⨆ j, H_fac j)).map (L.subtype.comp α.toMonoidHom)

theorem mem_setupFactor_iff {F : Type*} [Group F] {ι : Type*} {H_fac : ι → Subgroup F}
    {L : Subgroup F} (α : (⨆ j, H_fac j : Subgroup F) ≃* L) (i : ι) (x : F) :
    x ∈ setupFactor α i ↔
      ∃ (h : F) (hh : h ∈ H_fac i), (α ⟨h, le_iSup H_fac i hh⟩ : F) = x := by
  constructor
  · rintro ⟨⟨h, hhH⟩, hh, rfl⟩
    exact ⟨h, hh, rfl⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨⟨h, le_iSup H_fac i hh⟩, hh, rfl⟩

/-- Factor restriction isomorphism `α_i := α|_{H_i} : H_i ≃* L_i` (`def:setup`). -/
noncomputable def setupFactorEquiv {F : Type*} [Group F] {ι : Type*} {H_fac : ι → Subgroup F}
    {L : Subgroup F} (α : (⨆ j, H_fac j : Subgroup F) ≃* L) (i : ι) :
    H_fac i ≃* setupFactor α i :=
  MulEquiv.ofBijective
    ({ toFun := fun h ↦
        ⟨(α ⟨h.1, le_iSup H_fac i h.2⟩ : F), (mem_setupFactor_iff α i _).2 ⟨h.1, h.2, rfl⟩⟩
       map_one' := Subtype.ext (congrArg (fun z : L ↦ (z : F)) (map_one α))
       map_mul' := fun x y ↦ Subtype.ext (congrArg (fun z : L ↦ (z : F))
         (map_mul α ⟨x.1, le_iSup H_fac i x.2⟩ ⟨y.1, le_iSup H_fac i y.2⟩)) } :
      H_fac i →* setupFactor α i)
    ⟨fun x y hxy ↦ by
      have h1 : α ⟨x.1, le_iSup H_fac i x.2⟩ = α ⟨y.1, le_iSup H_fac i y.2⟩ :=
        Subtype.ext (congrArg (fun z : setupFactor α i ↦ (z : F)) hxy)
      exact Subtype.ext (congrArg (fun z : (⨆ j, H_fac j : Subgroup F) ↦ (z : F))
        (α.injective h1)),
     fun ⟨y, hy⟩ ↦ by
      obtain ⟨h, hh, rfl⟩ := (mem_setupFactor_iff α i y).1 hy
      exact ⟨⟨h, hh⟩, rfl⟩⟩

@[simp]
theorem coe_setupFactorEquiv_apply {F : Type*} [Group F] {ι : Type*} {H_fac : ι → Subgroup F}
    {L : Subgroup F} (α : (⨆ j, H_fac j : Subgroup F) ≃* L) (i : ι) (h : H_fac i) :
    ((setupFactorEquiv α i h : setupFactor α i) : F) = (α ⟨h.1, le_iSup H_fac i h.2⟩ : F) := by
  rw [setupFactorEquiv]
  rfl

/-- Open question on the converse of setwise rigidity for free products
(`q:setwise-freeprod-converse`, `main.tex:1712-1716`). -/
def SetwiseFreeProductConverse : Prop :=
  ∀ {F : Type} [Group F] [IsFreeGroup F] [Group.FG F]
    {k : ℕ} {A H_fac : Fin k → Subgroup F},
    IsInternalFreeProdI A →
    (∀ i, H_fac i ≤ A i) → (∀ i, (H_fac i).FG) →
    IsSetwiseProfinitelyRigid (⨆ i, H_fac i) →
    ∀ i, IsSetwiseProfinitelyRigid (H_fac i)

@[simp]
theorem setwiseFreeProductConverse_iff :
    SetwiseFreeProductConverse ↔
      ∀ {F : Type} [Group F] [IsFreeGroup F] [Group.FG F]
        {k : ℕ} {A H_fac : Fin k → Subgroup F},
        IsInternalFreeProdI A →
        (∀ i, H_fac i ≤ A i) → (∀ i, (H_fac i).FG) →
        IsSetwiseProfinitelyRigid (⨆ i, H_fac i) →
        ∀ i, IsSetwiseProfinitelyRigid (H_fac i) := by
  rw [SetwiseFreeProductConverse]

/-- Open question on transitivity of marked profinite rigidity along intermediate subgroups
(`q:transitivity`, `main.tex:1890-1894`). -/
def WordRigidTransitivity : Prop :=
  ∀ {F : Type} [Group F] [IsFreeGroup F] [Group.FG F]
    {K H : Subgroup F}, K ≤ H → K.FG → H.FG →
    IsProfinitelyRigid (K.subgroupOf H) → IsProfinitelyRigid H → IsProfinitelyRigid K

@[simp]
theorem wordRigidTransitivity_iff :
    WordRigidTransitivity ↔
      ∀ {F : Type} [Group F] [IsFreeGroup F] [Group.FG F]
        {K H : Subgroup F}, K ≤ H → K.FG → H.FG →
        IsProfinitelyRigid (K.subgroupOf H) → IsProfinitelyRigid H → IsProfinitelyRigid K := by
  rw [WordRigidTransitivity]

/-! ### 6. Tuples and Induced Distributions (`sec:tuples`, `def:tuple-rigid`, `sec:tuple-char`) -/

/-- Evaluation count `N_T(G; g)` (`main.tex:1974-1975`). -/
noncomputable abbrev tupleEvalCount {Γ : Type u} [Group Γ] {ι : Type v} {G : Type*} [Group G]
    (T : ι → Γ) (g : ι → G) : ℕ :=
  Group.homEvalCount T g

/-- Two tuples induce the same measure on every finite group (`main.tex:1981-1985`). -/
def TuplesSameMeasure {Γ : Type*} [Group Γ] {ι : Type*} (T T' : ι → Γ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (g : ι → G),
    Group.homEvalCount T g = Group.homEvalCount T' g

@[simp]
theorem tuplesSameMeasure_iff {Γ : Type*} [Group Γ] {ι : Type*} (T T' : ι → Γ) :
    TuplesSameMeasure T T' ↔
      ∀ (G : Type) [Group G] [Finite G] (g : ι → G),
        Group.homEvalCount T g = Group.homEvalCount T' g := by
  rw [TuplesSameMeasure]

/-- Profinite rigidity of a tuple `T : ι → Γ` (`def:tuple-rigid`, `main.tex:1987-1992`). -/
def IsTupleProfinitelyRigid {Γ : Type*} [Group Γ] {ι : Type*} (T : ι → Γ) : Prop :=
  ∀ T' : ι → Γ, TuplesSameMeasure T T' → ∃ φ : MulAut Γ, φ ∘ T = T'

@[simp]
theorem isTupleProfinitelyRigid_iff {Γ : Type*} [Group Γ] {ι : Type*} (T : ι → Γ) :
    IsTupleProfinitelyRigid T ↔
      ∀ T' : ι → Γ, TuplesSameMeasure T T' → ∃ φ : MulAut Γ, φ ∘ T = T' := by
  rw [IsTupleProfinitelyRigid]

/-- The set `Hom_{(T, g)}(Γ, G)` (`main.tex:2007`). -/
public abbrev homAtTuple {Γ : Type*} [Group Γ] {ι : Type*} {G : Type*} [Group G]
    (T : ι → Γ) (g : ι → G) : Type _ :=
  { φ : Γ →* G // φ ∘ T = g }

/-- The set `Epi_{(T, g)}(Γ, G)` (`main.tex:2010`). -/
public abbrev epiAtTuple {Γ : Type*} [Group Γ] {ι : Type*} {G : Type*} [Group G]
    (T : ι → Γ) (g : ι → G) : Type _ :=
  { φ : Γ →* G // Function.Surjective φ ∧ φ ∘ T = g }

/-- The set `ImEpi_T(Γ, G) ⊆ (ι → G)` (`main.tex:2014`). -/
def imEpiTuple {Γ : Type*} [Group Γ] {ι : Type*} (G : Type*) [Group G] (T : ι → Γ) :
    Set (ι → G) :=
  { g : ι → G | ∃ φ : Γ →* G, Function.Surjective φ ∧ φ ∘ T = g }

@[simp]
theorem mem_imEpiTuple {Γ : Type*} [Group Γ] {ι : Type*} {G : Type*} [Group G]
    {T : ι → Γ} {g : ι → G} :
    g ∈ imEpiTuple G T ↔ ∃ φ : Γ →* G, Function.Surjective φ ∧ φ ∘ T = g := Iff.rfl

/-- Characteristic kernel `K_Γ(G)` (`main.tex:2018`). -/
public abbrev charEpiKer (Γ : Type u) [Group Γ] (G : Type v) [Group G] : Subgroup Γ :=
  Group.KCharacteristicSubgroup Γ G

/-- Cofinal finite quotient `Q_G = Γ / K_Γ(G)` (`main.tex:2021`). -/
public abbrev cofinalQuotient (Γ : Type u) [Group Γ] (G : Type v) [Group G] : Type u :=
  Group.cofinalQuotient Γ G

end Papers.arxiv_2602_12815
