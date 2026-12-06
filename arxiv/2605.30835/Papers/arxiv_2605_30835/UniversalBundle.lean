module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Toshihiro Yamaguchi and Shoji Yokura,
"The group of homotopy self-equivalences is a Lax functor", arXiv:2605.30835 (v1),
https://arxiv.org/abs/2605.30835. Original paper copyright (c) 2026 Toshihiro Yamaguchi and
Shoji Yokura, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import TauCeti.Topology.Homotopy.MappingPath.PathFibration

/-!
# Based Loop-Path Fibrations and Milnor's Universal Principal Bundle

This module constructs the topological carriers, canonical maps, exact fibers, local
trivializations, contractibility witnesses, and base path-connectedness properties for the two
geometric examples of homotopy self-equivalence strict-functor pairs in `arXiv:2605.30835v1`:

1. **The based loop-path fibration** $\Omega X \hookrightarrow PX \to X$ of a pointed topological
   space $(X, x_0)$: `BasedPathSpace`, `loopToBasedPath`, `basedPathEndpoint`, exact fiber,
   Hurewicz fibration property via `TauCeti.MappingPathFiber (.id X) x₀`, and contractibility.
2. **Milnor's universal principal $G$-bundle** $G \hookrightarrow EG \to BG$ for an arbitrary
   topological group $G$ (Milnor, *Construction of Universal Bundles, II*, Ann. of Math. 63 (1956),
   430–436):
   - `TopCone`: the cone $(I \times G) / (\{0\} \times G)$ equipped with **Milnor's strong cone
     topology** — the coarsest topology making the radial coordinate `coneRadius : TopCone G → I`
     and the partial group coordinate `coneCoord : coneRadius⁻¹((0, 1]) → G` continuous — with
     continuous cone scaling `coneSmul` and a **jointly continuous** left $G$-action
     (`ContinuousSMul G (TopCone G)`) for every `[IsTopologicalGroup G]` (without local
     compactness).
   - `MilnorUniversalBundle`: the subspace of $\prod_{n \in \mathbb{N}} \mathrm{TopCone}(G)$
     of finitely supported sequences whose radial coordinates sum to $1$, carrying **Milnor's exact
     strong join topology** (`continuous_to_milnorUniversalBundle_iff`), a free jointly continuous
     left $G$-action (`instContinuousSMulMilnorUniversalBundle`), topological fiber embedding
     `milnorFiberIncl`, and explicit three-stage contraction homotopy.
   - `MilnorClassifyingSpace`: the orbit quotient $BG = EG / G$ with open quotient projection
     `milnorClassifyingProj`, exact basepoint fiber, explicit $G$-equivariant local
     trivializations `milnorLocalTriv` over the open cover `{milnorTrivBase G n}` for every
     `[IsTopologicalGroup G]`, and `PathConnectedSpace (MilnorClassifyingSpace G)`.

## Main declarations

- **Based loop-path fibration**: `BasedPathSpace`, `loopToBasedPath`, `isEmbedding_loopToBasedPath`,
  `basedPathEndpoint`, `basedPathEndpoint_comp_loopToBasedPath`, `range_loopToBasedPath`,
  `surjective_basedPathEndpoint`, `basedPathSpaceHomeomorphMappingPathFiberId`,
  `isHurewiczFibration_basedPathEndpoint`, `instContractibleSpaceBasedPathSpace`.
- **Milnor strong cone over $G$**: `TopCone`, `coneSector`, `coneApex`, `coneMk`, `coneRadius`,
  `coneCoord`, `continuous_to_topCone_iff`, `continuous_to_topCone_iff_coord`, `eq_coneApex_iff`,
  `coneSmul`, `coneRadius_coneSmul`, `instMulActionTopCone`, `instContinuousSMulTopCone`,
  `eq_one_of_smul_eq_self_of_coneRadius_ne_zero`.
- **Milnor's strong-topology universal principal bundle and classifying space**:
  `MilnorUniversalBundle`, `sum_coneRadius_eq_of_support`, `milnorRadius`, `milnorCoord`,
  `continuous_to_milnorUniversalBundle_iff`, `milnorBasepoint`,
  `instMulActionMilnorUniversalBundle`, `instContinuousSMulMilnorUniversalBundle`,
  `milnorUniversalBundle_smul_eq_self_iff`, `milnorFiberIncl`, `isEmbedding_milnorFiberIncl`,
  `MilnorClassifyingSpace`, `milnorClassifyingProj`, `milnorClassifyingBasepoint`,
  `isQuotientMap_milnorClassifyingProj`, `surjective_milnorClassifyingProj`,
  `isOpenMap_milnorClassifyingProj`, `milnorClassifyingProj_comp_milnorFiberIncl`,
  `range_milnorFiberIncl`, `milnorTrivDom`, `milnorTrivBase`, `isOpen_milnorTrivBase`,
  `iUnion_milnorTrivBase`, `milnorLocalTriv`, `milnorLocalTriv_fst`, `milnorLocalTriv_smul`,
  `instContractibleSpaceMilnorUniversalBundle`, `instPathConnectedSpaceMilnorClassifyingSpace`.

## Source correspondence

Anchored to `YamaYokuLaX.20260529.tex` (`arXiv:2605.30835v1`):

- Section 1 (lines 156–158) and Section 5, Corollary 5.11 (lines 957–962): geometric carriers,
  exact fibers, Hurewicz fibration structure, Milnor strong join topology, local trivializations,
  and contractibility of $PX$ and $EG$ for the loop-path fibration $\Omega X \hookrightarrow PX \to
  X$ and Milnor's universal principal $G$-bundle $G \hookrightarrow EG \to BG$.
- Section 5, Remark 5.12 (lines 964–965): `instPathConnectedSpaceMilnorClassifyingSpace`.
-/

public section

noncomputable section

open Set Topology unitInterval
open scoped Topology.Homotopy

universe w u

namespace Papers.arxiv_2605_30835

/-! ### Part 1: The Based Loop-Path Fibration $\Omega X \hookrightarrow PX \to X$ -/

/-- The based path space $P(X, x_0) = \{\gamma \in C(I, X) \mid \gamma(0) = x_0\}$, equipped with
the subspace topology inherited from the compact-open topology on $C(I, X)$. -/
abbrev BasedPathSpace (X : Type u) [TopologicalSpace X] (x₀ : X) : Type u :=
  {γ : C(unitInterval, X) // γ 0 = x₀}

/-- `BasedPathSpace X x₀` is inhabited by the constant path at `x₀`. -/
instance instInhabitedBasedPathSpace (X : Type u) [TopologicalSpace X] (x₀ : X) :
    Inhabited (BasedPathSpace X x₀) :=
  ⟨⟨.const unitInterval x₀, rfl⟩⟩

section BasedPathSpace

variable {X : Type u} [TopologicalSpace X]

/-- Extensionality for based paths in `BasedPathSpace X x₀`. -/
@[ext]
theorem BasedPathSpace.ext {x₀ : X} {γ₁ γ₂ : BasedPathSpace X x₀} (h : γ₁.1 = γ₂.1) :
    γ₁ = γ₂ :=
  Subtype.ext h

/-- The canonical inclusion $\Omega(X, x_0) \hookrightarrow P(X, x_0)$ forgetting the terminal
endpoint constraint $\ell(1) = x_0$. -/
@[expose]
def loopToBasedPath (x₀ : X) : C(Ω X x₀, BasedPathSpace X x₀) :=
  ⟨fun ℓ ↦ ⟨ℓ.toContinuousMap, ℓ.source⟩,
    continuous_induced_dom.subtype_mk fun ℓ ↦ ℓ.source⟩

@[simp, grind =]
theorem loopToBasedPath_apply_val (x₀ : X) (ℓ : Ω X x₀) :
    (loopToBasedPath x₀ ℓ).1 = ℓ.toContinuousMap := (rfl)

/-- The loop-space inclusion `loopToBasedPath x₀ : Ω X x₀ → BasedPathSpace X x₀` is a topological
embedding. -/
theorem isEmbedding_loopToBasedPath {x₀ : X} : IsEmbedding (loopToBasedPath x₀) := by
  have hEmb : IsEmbedding (Path.toContinuousMap : Ω X x₀ → C(unitInterval, X)) :=
    ⟨⟨rfl⟩, fun ℓ₁ ℓ₂ h ↦ Path.ext (funext fun t ↦ DFunLike.congr_fun h t)⟩
  exact IsEmbedding.of_comp (loopToBasedPath x₀).continuous continuous_subtype_val hEmb

/-- The terminal-endpoint projection $P(X, x_0) \to X$ sending a based path $\gamma$ to
$\gamma(1)$. -/
@[expose]
def basedPathEndpoint (x₀ : X) : C(BasedPathSpace X x₀, X) :=
  ⟨fun γ ↦ γ.1 1, continuous_subtype_val.eval continuous_const⟩

@[simp, grind =]
theorem basedPathEndpoint_apply (x₀ : X) (γ : BasedPathSpace X x₀) :
    basedPathEndpoint x₀ γ = γ.1 1 := (rfl)

/-- Every based loop has terminal endpoint `x₀`, so `basedPathEndpoint x₀ ∘ loopToBasedPath x₀` is
the constant map at `x₀`. -/
@[simp]
theorem basedPathEndpoint_comp_loopToBasedPath (x₀ : X) :
    (basedPathEndpoint x₀).comp (loopToBasedPath x₀) = .const _ x₀ := by
  ext ℓ
  exact ℓ.target

/-- The image of `loopToBasedPath x₀` is the exact fiber of `basedPathEndpoint x₀` over `x₀`. -/
theorem range_loopToBasedPath {x₀ : X} :
    Set.range (loopToBasedPath x₀) = basedPathEndpoint x₀ ⁻¹' {x₀} := by
  ext γ
  simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff, basedPathEndpoint_apply]
  refine ⟨?_, fun h1 ↦ ⟨⟨γ.1, γ.2, h1⟩, rfl⟩⟩
  rintro ⟨ℓ, rfl⟩
  exact ℓ.target

/-- When `X` is path-connected, the endpoint map `basedPathEndpoint x₀ : BasedPathSpace X x₀ → X`
is surjective. -/
theorem surjective_basedPathEndpoint [PathConnectedSpace X] {x₀ : X} :
    Function.Surjective (basedPathEndpoint x₀) := fun x ↦ by
  obtain ⟨γ⟩ := PathConnectedSpace.joined x₀ x
  exact ⟨⟨γ.toContinuousMap, γ.source⟩, γ.target⟩

/-- Reversing the parameter $t \mapsto 1 - t$ identifies `BasedPathSpace X x₀` homeomorphically
with the fixed-endpoint mapping-path fiber `TauCeti.MappingPathFiber (.id X) x₀` of paths ending
at `x₀`. -/
@[expose]
def basedPathSpaceHomeomorphMappingPathFiberId (x₀ : X) :
    BasedPathSpace X x₀ ≃ₜ TauCeti.MappingPathFiber (.id X) x₀ where
  toFun γ :=
    ⟨(γ.1 1, γ.1.comp ⟨σ, continuous_symm⟩), congrArg γ.1 symm_zero,
      (congrArg γ.1 symm_one).trans γ.2⟩
  invFun p :=
    ⟨p.val.2.comp ⟨σ, continuous_symm⟩, (congrArg p.val.2 symm_zero).trans p.property.2⟩
  left_inv γ := Subtype.ext (ContinuousMap.ext fun t ↦ congrArg γ.1 (symm_symm t))
  right_inv p := by
    refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t ↦ congrArg p.val.2 (symm_symm t)))
    exact (congrArg p.val.2 symm_one).trans p.property.1
  continuous_toFun :=
    ((continuous_subtype_val.eval continuous_const).prodMk
      ((ContinuousMap.continuous_precomp ⟨σ, continuous_symm⟩).comp
        continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((ContinuousMap.continuous_precomp ⟨σ, continuous_symm⟩).comp
      continuous_subtype_val.snd).subtype_mk _

@[simp]
theorem basedPathSpaceHomeomorphMappingPathFiberId_apply_fst (x₀ : X) (γ : BasedPathSpace X x₀) :
    ((basedPathSpaceHomeomorphMappingPathFiberId x₀ γ).val).1 = γ.1 1 := (rfl)

@[simp]
theorem basedPathSpaceHomeomorphMappingPathFiberId_apply_snd (x₀ : X) (γ : BasedPathSpace X x₀)
    (t : unitInterval) :
    ((basedPathSpaceHomeomorphMappingPathFiberId x₀ γ).val).2 t = γ.1 (σ t) := (rfl)

@[simp]
theorem basedPathSpaceHomeomorphMappingPathFiberId_symm_apply_val (x₀ : X)
    (p : TauCeti.MappingPathFiber (.id X) x₀) (t : unitInterval) :
    ((basedPathSpaceHomeomorphMappingPathFiberId x₀).symm p).1 t = p.val.2 (σ t) := (rfl)

/-- Under `basedPathSpaceHomeomorphMappingPathFiberId`, `basedPathEndpoint x₀` corresponds to the
source projection `TauCeti.MappingPathFiber.proj (.id X) x₀`. -/
theorem basedPathEndpoint_eq_proj_comp_homeomorph (x₀ : X) :
    ⇑(basedPathEndpoint x₀) =
      ⇑(TauCeti.MappingPathFiber.proj (.id X) x₀) ∘
        ⇑(basedPathSpaceHomeomorphMappingPathFiberId x₀) := by
  funext γ
  simp

/-- The endpoint map `basedPathEndpoint x₀ : BasedPathSpace X x₀ → X` is a Hurewicz fibration for
test spaces in every universe. -/
theorem isHurewiczFibration_basedPathEndpoint {x₀ : X} :
    TauCeti.IsHurewiczFibration.{w} (basedPathEndpoint x₀) := by
  rw [basedPathEndpoint_eq_proj_comp_homeomorph x₀]
  exact (TauCeti.MappingPathFiber.isHurewiczFibration_proj (.id X) x₀).comp_homeomorph
    (basedPathSpaceHomeomorphMappingPathFiberId x₀)

/-- Linearly rescaling time by $(s, \gamma) \mapsto (t \mapsto \gamma(s t))$ contracts
`BasedPathSpace X x₀` to the constant path at `x₀`. -/
instance instContractibleSpaceBasedPathSpace (x₀ : X) :
    ContractibleSpace (BasedPathSpace X x₀) := by
  rw [contractible_iff_id_nullhomotopic]
  have hCont : Continuous (fun q : unitInterval × BasedPathSpace X x₀ ↦
      (⟨q.2.1.comp ⟨fun t ↦ q.1 * t, by fun_prop⟩, by simp [q.2.2]⟩ : BasedPathSpace X x₀)) := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hEval : Continuous (fun p : (unitInterval × BasedPathSpace X x₀) × unitInterval ↦
        (p.1.2.1, p.1.1 * p.2)) :=
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_fst.comp continuous_fst).mul continuous_snd)
    exact continuous_eval.comp hEval
  refine ⟨⟨.const unitInterval x₀, rfl⟩, ⟨ContinuousMap.Homotopy.symm
    { toFun := fun q ↦ ⟨q.2.1.comp ⟨fun t ↦ q.1 * t, by fun_prop⟩, by simp [q.2.2]⟩
      continuous_toFun := hCont
      map_zero_left := fun γ ↦ Subtype.ext (ContinuousMap.ext fun t ↦ by simpa using γ.2)
      map_one_left := fun γ ↦ Subtype.ext (ContinuousMap.ext fun t ↦ by simp) }⟩⟩

end BasedPathSpace

/-! ### Part 2: Milnor Strong Cone over $G$ -/

private def topConeRel (G : Type u) (p₁ p₂ : unitInterval × G) : Prop :=
  (p₁.1 = 0 ∧ p₂.1 = 0) ∨ (p₁.1 = p₂.1 ∧ p₁.2 = p₂.2)

private theorem topConeRel_equivalence (G : Type u) : Equivalence (topConeRel G) where
  refl _ := Or.inr ⟨rfl, rfl⟩
  symm
  | Or.inl ⟨h₁, h₂⟩ => Or.inl ⟨h₂, h₁⟩
  | Or.inr ⟨h₁, h₂⟩ => Or.inr ⟨h₁.symm, h₂.symm⟩
  trans
  | Or.inl ⟨h₁, _⟩, Or.inl ⟨_, h₃⟩ => Or.inl ⟨h₁, h₃⟩
  | Or.inl ⟨h₁, h₂⟩, Or.inr ⟨h₂₃, _⟩ => Or.inl ⟨h₁, h₂₃.symm.trans h₂⟩
  | Or.inr ⟨h₁₂, _⟩, Or.inl ⟨h₂, h₃⟩ => Or.inl ⟨h₁₂.trans h₂, h₃⟩
  | Or.inr ⟨h₁₂, g₁₂⟩, Or.inr ⟨h₂₃, g₂₃⟩ => Or.inr ⟨h₁₂.trans h₂₃, g₁₂.trans g₂₃⟩

private def topConeSetoid (G : Type u) : Setoid (unitInterval × G) where
  r := topConeRel G
  iseqv := topConeRel_equivalence G

/-- The cone $(I \times G) / (\{0\} \times G)$ obtained as the quotient of `unitInterval × G`
identifying $(0, g_1) \sim (0, g_2)$ for all $g_1, g_2 \in G$, endowed with Milnor's strong cone
topology. -/
def TopCone (G : Type u) : Type u :=
  Quotient (topConeSetoid G)

private def coneRadiusRaw {G : Type u} (z : TopCone G) : unitInterval :=
  Quotient.liftOn (s := topConeSetoid G) z Prod.fst fun _ _ h ↦ by
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · exact h₁.trans h₂.symm
    · exact h₁

/-- For `U : Set G`, the open cone sector `{⟦(t, g)⟧ ∈ TopCone G | t ≠ 0 ∧ g ∈ U}` generating the
group-coordinate part of Milnor's strong cone topology. -/
def coneSector {G : Type u} (U : Set G) : Set (TopCone G) :=
  {z | ∃ (t : unitInterval) (g : G), t ≠ 0 ∧ g ∈ U ∧ z = Quotient.mk (topConeSetoid G) (t, g)}

/-- Milnor's strong cone topology on `TopCone G`: the coarsest topology making the radial coordinate
`TopCone G → unitInterval` continuous and making every open cone sector `coneSector U` (for open
`U ⊆ G`) open — equivalently, the coarsest topology making `coneRadius` and the partial group
coordinate `coneRadius⁻¹((0, 1]) → G` continuous. -/
@[no_expose]
instance instTopologicalSpaceTopCone (G : Type u) [TopologicalSpace G] :
    TopologicalSpace (TopCone G) :=
  TopologicalSpace.induced (coneRadiusRaw (G := G)) inferInstance ⊓
    TopologicalSpace.generateFrom {S | ∃ U : Set G, IsOpen U ∧ S = coneSector U}

section TopConeBasic

/-- The apex $\llbracket (0, 1) \rrbracket$ of `TopCone G`. -/
def coneApex {G : Type u} [One G] : TopCone G :=
  Quotient.mk (topConeSetoid G) (0, 1)

/-- `TopCone G` is pointed by its apex `coneApex`. -/
@[no_expose]
instance instInhabitedTopCone (G : Type u) [One G] : Inhabited (TopCone G) :=
  ⟨coneApex⟩

private def coneMkRaw {G : Type u} (p : unitInterval × G) : TopCone G :=
  Quotient.mk (topConeSetoid G) p

private theorem coneMkRaw_eq_iff {G : Type u} {t₁ t₂ : unitInterval} {g₁ g₂ : G} :
    coneMkRaw (t₁, g₁) = coneMkRaw (t₂, g₂) ↔ (t₁ = 0 ∧ t₂ = 0) ∨ (t₁ = t₂ ∧ g₁ = g₂) :=
  Quotient.eq (r := topConeSetoid G)

private theorem mem_coneSector_coneMkRaw_iff {G : Type u} {U : Set G} {t : unitInterval} {g : G} :
    coneMkRaw (t, g) ∈ coneSector U ↔ t ≠ 0 ∧ g ∈ U := by
  refine ⟨fun ⟨t', g', ht', hg', heq⟩ ↦ ?_, fun ⟨ht, hg⟩ ↦ ⟨t, g, ht, hg, rfl⟩⟩
  rcases coneMkRaw_eq_iff.mp heq with ⟨_, h0⟩ | ⟨rfl, rfl⟩
  · exact absurd h0 ht'
  · exact ⟨ht', hg'⟩

/-- Every open subset `U ⊆ G` defines an open cone sector `coneSector U` in `TopCone G`. -/
theorem isOpen_coneSector {G : Type u} [TopologicalSpace G] {U : Set G} (hU : IsOpen U) :
    IsOpen (coneSector U) :=
  TopologicalSpace.le_def.mp inf_le_right _
    (TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_ofPred_eq.mpr ⟨U, hU, rfl⟩))

/-- The continuous radial coordinate `TopCone G → unitInterval` sending
$\llbracket (t, g) \rrbracket$ to $t$. -/
def coneRadius {G : Type u} [TopologicalSpace G] : C(TopCone G, unitInterval) :=
  ⟨coneRadiusRaw, by
    change Continuous[TopologicalSpace.induced (coneRadiusRaw (G := G)) inferInstance ⊓
        TopologicalSpace.generateFrom {S | ∃ U : Set G, IsOpen U ∧ S = coneSector U}, _]
      coneRadiusRaw
    exact continuous_iff_le_induced.mpr inf_le_left⟩

/-- Universal property of Milnor's strong cone topology on `TopCone G`: a map `f : W → TopCone G`
is continuous if and only if its radial coordinate `coneRadius ∘ f` is continuous and the preimage
of every open cone sector `coneSector U` is open in `W`. -/
theorem continuous_to_topCone_iff {W : Type*} [TopologicalSpace W] {G : Type u}
    [TopologicalSpace G] {f : W → TopCone G} :
    Continuous f ↔
      Continuous (fun w ↦ coneRadius (f w)) ∧
        ∀ U : Set G, IsOpen U → IsOpen (f ⁻¹' coneSector U) := by
  rw [continuous_iff_coinduced_le]
  change TopologicalSpace.coinduced f _ ≤
      TopologicalSpace.induced (coneRadiusRaw (G := G)) inferInstance ⊓
        TopologicalSpace.generateFrom {S | ∃ U : Set G, IsOpen U ∧ S = coneSector U} ↔ _
  rw [le_inf_iff, ← continuous_iff_coinduced_le, ← continuous_iff_coinduced_le,
    continuous_induced_rng, continuous_generateFrom_iff]
  simp only [Set.mem_ofPred_eq, forall_exists_index, and_imp]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun U hU ↦ h₂ _ U hU rfl⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ U hU hS ↦ hS ▸ h₂ U hU⟩⟩

/-- The canonical continuous surjection `unitInterval × G → TopCone G`. -/
def coneMk {G : Type u} [TopologicalSpace G] : C(unitInterval × G, TopCone G) where
  toFun := coneMkRaw
  continuous_toFun := by
    rw [continuous_to_topCone_iff]
    refine ⟨continuous_fst, fun U hU ↦ ?_⟩
    have hpre : coneMkRaw ⁻¹' coneSector U = {t : unitInterval | t ≠ 0} ×ˢ U := by
      ext ⟨t, g⟩
      exact mem_coneSector_coneMkRaw_iff
    rw [hpre]
    exact isOpen_ne.prod hU

@[elab_as_elim]
private theorem topCone_ind {G : Type u} [TopologicalSpace G] {P : TopCone G → Prop}
    (h : ∀ p : unitInterval × G, P (coneMk p)) (z : TopCone G) : P z :=
  Quotient.ind h z

/-- `coneMk : unitInterval × G → TopCone G` is surjective. -/
theorem surjective_coneMk {G : Type u} [TopologicalSpace G] :
    Function.Surjective (coneMk (G := G)) :=
  Quotient.mk_surjective

@[grind =]
theorem coneMk_eq_coneMk_iff {G : Type u} [TopologicalSpace G] {t₁ t₂ : unitInterval} {g₁ g₂ : G} :
    coneMk (t₁, g₁) = coneMk (t₂, g₂) ↔ (t₁ = 0 ∧ t₂ = 0) ∨ (t₁ = t₂ ∧ g₁ = g₂) :=
  Quotient.eq (r := topConeSetoid G)

@[simp, grind =]
theorem coneMk_zero {G : Type u} [One G] [TopologicalSpace G] (g : G) :
    coneMk (0, g) = coneApex :=
  (Quotient.eq (r := topConeSetoid G)).mpr (Or.inl ⟨rfl, rfl⟩)

@[simp, grind =]
theorem coneRadius_coneMk {G : Type u} [TopologicalSpace G] (t : unitInterval) (g : G) :
    coneRadius (coneMk (t, g)) = t := by
  rfl

@[simp, grind =]
theorem coneRadius_coneApex {G : Type u} [One G] [TopologicalSpace G] :
    coneRadius (coneApex : TopCone G) = 0 := by
  rfl

@[simp, grind =]
theorem mem_coneSector_coneMk_iff {G : Type u} [TopologicalSpace G] {U : Set G}
    {t : unitInterval} {g : G} :
    coneMk (t, g) ∈ coneSector U ↔ t ≠ 0 ∧ g ∈ U :=
  mem_coneSector_coneMkRaw_iff

/-- A point of `TopCone G` equals `coneApex` if and only if its radial coordinate vanishes. -/
theorem eq_coneApex_iff {G : Type u} [One G] [TopologicalSpace G] {z : TopCone G} :
    z = coneApex ↔ coneRadius z = 0 := by
  induction z using topCone_ind with | _ p =>
  rw [coneRadius_coneMk]
  change coneMk p = coneMk (0, 1) ↔ p.1 = 0
  rw [coneMk_eq_coneMk_iff]; tauto

private def coneCoordOpt {G : Type u} (z : TopCone G) : Option G := by
  classical
  exact Quotient.liftOn (s := topConeSetoid G) z
    (fun p ↦ if p.1 = 0 then none else some p.2) fun p₁ p₂ h ↦ by
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · simp [h₁, h₂]
      · simp [h₁, h₂]

private theorem coneCoordOpt_coneMk {G : Type u} [TopologicalSpace G] {t : unitInterval} (g : G)
    (ht : t ≠ 0) : coneCoordOpt (coneMk (t, g)) = some g := by
  change (if t = 0 then none else some g) = some g
  simp [ht]

private theorem isSome_coneCoordOpt_of_coneRadius_ne_zero {G : Type u} [TopologicalSpace G]
    {z : TopCone G} (hz : coneRadius z ≠ 0) : (coneCoordOpt z).isSome = true := by
  induction z using topCone_ind with | _ p =>
  rcases p with ⟨t, g⟩
  have hp : t ≠ 0 := by simpa [coneRadius_coneMk] using hz
  rw [coneCoordOpt_coneMk g hp]
  rfl

/-- The continuous partial group coordinate `coneRadius⁻¹((0, 1]) → G` sending `⟦(t, g)⟧` (with
`t ≠ 0`) to `g`. -/
def coneCoord {G : Type u} [TopologicalSpace G] :
    C({z : TopCone G // coneRadius z ≠ 0}, G) where
  toFun z := (coneCoordOpt z.1).get (isSome_coneCoordOpt_of_coneRadius_ne_zero z.2)
  continuous_toFun := by
    rw [continuous_def]
    intro U hU
    have hpre :
        (fun z : {z : TopCone G // coneRadius z ≠ 0} ↦
          (coneCoordOpt z.1).get (isSome_coneCoordOpt_of_coneRadius_ne_zero z.2)) ⁻¹' U =
        Subtype.val ⁻¹' coneSector U := by
      ext ⟨z, hz⟩
      induction z using topCone_ind with | _ p =>
      rcases p with ⟨t, g⟩
      have hp : t ≠ 0 := by simpa [coneRadius_coneMk] using hz
      have hget : (coneCoordOpt (coneMk (t, g))).get
          (isSome_coneCoordOpt_of_coneRadius_ne_zero hz) = g := by
        simp [coneCoordOpt_coneMk g hp]
      simp only [Set.mem_preimage, hget]
      exact (and_iff_right hp).symm.trans mem_coneSector_coneMk_iff.symm
    rw [hpre]
    exact (isOpen_coneSector hU).preimage continuous_subtype_val

@[simp, grind =]
theorem coneCoord_coneMk {G : Type u} [TopologicalSpace G] {t : unitInterval} (g : G)
    (ht : t ≠ 0) : coneCoord ⟨coneMk (t, g), by simpa [coneRadius_coneMk] using ht⟩ = g := by
  change (coneCoordOpt (coneMk (t, g))).get _ = g
  simp [coneCoordOpt_coneMk g ht]

theorem mem_coneSector_iff_exists {G : Type u} [TopologicalSpace G] {U : Set G} {z : TopCone G} :
    z ∈ coneSector U ↔ ∃ hz : coneRadius z ≠ 0, coneCoord ⟨z, hz⟩ ∈ U := by
  induction z using topCone_ind with | _ p =>
  rcases p with ⟨t, g⟩
  rw [mem_coneSector_coneMk_iff]
  refine ⟨fun ⟨ht, hg⟩ ↦ ⟨by simpa [coneRadius_coneMk] using ht, ?_⟩, fun ⟨hz, hg⟩ ↦ ?_⟩
  · simpa [coneCoord_coneMk g ht] using hg
  · have ht : t ≠ 0 := by simpa [coneRadius_coneMk] using hz
    exact ⟨ht, by simpa [coneCoord_coneMk g ht] using hg⟩

/-- Milnor's coordinate continuity characterization for `TopCone G`: a map `f : W → TopCone G` is
continuous if and only if its radial coordinate `coneRadius ∘ f : W → I` is continuous and its
partial group coordinate `{w // coneRadius (f w) ≠ 0} → G` is continuous. -/
theorem continuous_to_topCone_iff_coord {W : Type*} [TopologicalSpace W] {G : Type u}
    [TopologicalSpace G] {f : W → TopCone G} :
    Continuous f ↔
      Continuous (fun w ↦ coneRadius (f w)) ∧
        Continuous (fun w : {w : W // coneRadius (f w) ≠ 0} ↦ coneCoord ⟨f w.1, w.2⟩) := by
  rw [continuous_to_topCone_iff]
  refine ⟨fun ⟨hr, hsec⟩ ↦ ⟨hr, ?_⟩, fun ⟨hr, hc⟩ ↦ ⟨hr, fun U hU ↦ ?_⟩⟩
  · rw [continuous_def]
    intro U hU
    have hpre :
        (fun w : {w : W // coneRadius (f w) ≠ 0} ↦ coneCoord ⟨f w.1, w.2⟩) ⁻¹' U =
        Subtype.val ⁻¹' (f ⁻¹' coneSector U) := by
      ext ⟨w, hw⟩
      simp [mem_coneSector_iff_exists, hw]
    rw [hpre]
    exact (hsec U hU).preimage continuous_subtype_val
  · have hopenDom : IsOpen {w : W | coneRadius (f w) ≠ 0} := isOpen_ne.preimage hr
    have hpreU :
        IsOpen ((fun w : {w : W // coneRadius (f w) ≠ 0} ↦ coneCoord ⟨f w.1, w.2⟩) ⁻¹' U) :=
      hU.preimage hc
    rw [isOpen_induced_iff] at hpreU
    obtain ⟨V, hV, hVeq⟩ := hpreU
    have hEq : f ⁻¹' coneSector U = {w : W | coneRadius (f w) ≠ 0} ∩ V := by
      ext w
      simp only [Set.mem_preimage, mem_coneSector_iff_exists, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hw, hcw⟩
        refine ⟨hw, ?_⟩
        have hmem : (⟨w, hw⟩ : {w : W // coneRadius (f w) ≠ 0}) ∈ Subtype.val ⁻¹' V := by
          rw [hVeq]; exact hcw
        exact hmem
      · rintro ⟨hw, hwV⟩
        refine ⟨hw, ?_⟩
        have hmem : (⟨w, hw⟩ : {w : W // coneRadius (f w) ≠ 0}) ∈ Subtype.val ⁻¹' V := hwV
        rwa [hVeq] at hmem
    rw [hEq]
    exact hopenDom.inter hV

private def coneSmulRaw {G : Type u} [TopologicalSpace G] (q : unitInterval × TopCone G) :
    TopCone G :=
  Quotient.liftOn (s := topConeSetoid G) q.2 (fun p ↦ coneMk (q.1 * p.1, p.2)) fun p₁ p₂ h ↦ by
    rw [coneMk_eq_coneMk_iff]
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨by simp [h₁], by simp [h₂]⟩
    · exact Or.inr ⟨congrArg (q.1 * ·) h₁, h₂⟩

/-- Jointly continuous cone scaling `unitInterval × TopCone G → TopCone G` sending
$(s, \llbracket (t, g) \rrbracket)$ to $\llbracket (s t, g) \rrbracket$. -/
def coneSmul {G : Type u} [TopologicalSpace G] : C(unitInterval × TopCone G, TopCone G) where
  toFun := coneSmulRaw
  continuous_toFun := by
    rw [continuous_to_topCone_iff]
    refine ⟨?_, fun U hU ↦ ?_⟩
    · have hrad : (fun q : unitInterval × TopCone G ↦ coneRadius (coneSmulRaw q)) =
          fun q ↦ q.1 * coneRadius q.2 := by
        funext ⟨s, z⟩
        induction z using topCone_ind with | _ p =>
        exact coneRadius_coneMk (s * p.1) p.2
      rw [hrad]
      exact continuous_fst.mul ((coneRadius (G := G)).continuous.comp continuous_snd)
    · have hpre : coneSmulRaw ⁻¹' coneSector U = {s : unitInterval | s ≠ 0} ×ˢ coneSector U := by
        ext ⟨s, z⟩
        induction z using topCone_ind with | _ p =>
        change coneMk (s * p.1, p.2) ∈ coneSector U ↔ s ≠ 0 ∧ coneMk p ∈ coneSector U
        rw [mem_coneSector_coneMk_iff, mem_coneSector_coneMk_iff]
        have hmul : s * p.1 ≠ 0 ↔ s ≠ 0 ∧ p.1 ≠ 0 := by
          refine ⟨fun h ↦ ⟨fun hs ↦ h (by simp [hs]), fun hp ↦ h (by simp [hp])⟩, ?_⟩
          rintro ⟨hs, hp⟩ h0
          rcases mul_eq_zero.mp (congrArg Subtype.val h0) with h1 | h2
          · exact hs (Subtype.ext h1)
          · exact hp (Subtype.ext h2)
        rw [hmul, and_assoc]
      rw [hpre]
      exact isOpen_ne.prod (isOpen_coneSector hU)

@[simp, grind =]
theorem coneSmul_coneMk {G : Type u} [TopologicalSpace G] (s t : unitInterval) (g : G) :
    coneSmul (s, coneMk (t, g)) = coneMk (s * t, g) := by
  rfl

theorem coneRadius_coneSmul_eq {G : Type u} [TopologicalSpace G] (s : unitInterval)
    (z : TopCone G) : coneRadius (coneSmul (s, z)) = s * coneRadius z := by
  induction z using topCone_ind with | _ p =>
  rw [coneSmul_coneMk, coneRadius_coneMk, coneRadius_coneMk]

@[simp, grind =]
theorem coneRadius_coneSmul {G : Type u} [TopologicalSpace G] (s : unitInterval) (z : TopCone G) :
    (coneRadius (coneSmul (s, z)) : ℝ) = (s : ℝ) * (coneRadius z : ℝ) := by
  rw [coneRadius_coneSmul_eq, Set.Icc.coe_mul]

@[simp, grind =]
theorem coneSmul_zero_left {G : Type u} [One G] [TopologicalSpace G] (z : TopCone G) :
    coneSmul (0, z) = coneApex := by
  induction z using topCone_ind with | _ p =>
  rw [coneSmul_coneMk, zero_mul, coneMk_zero]

@[simp, grind =]
theorem coneSmul_one_left {G : Type u} [TopologicalSpace G] (z : TopCone G) :
    coneSmul (1, z) = z := by
  induction z using topCone_ind with | _ p =>
  rw [coneSmul_coneMk, one_mul]

@[simp, grind =]
theorem coneSmul_coneApex {G : Type u} [One G] [TopologicalSpace G] (s : unitInterval) :
    coneSmul (s, (coneApex : TopCone G)) = coneApex := by
  rw [← coneMk_zero (1 : G), coneSmul_coneMk, mul_zero, coneMk_zero]

end TopConeBasic

section TopConeAction

/-- Left `G`-action on `TopCone G` given by $g \cdot \llbracket (t, h) \rrbracket =
\llbracket (t, g h) \rrbracket$. -/
@[no_expose]
instance instMulActionTopCone (G : Type u) [Group G] : MulAction G (TopCone G) where
  smul g z :=
    Quotient.liftOn (s := topConeSetoid G) z
      (fun p ↦ Quotient.mk (topConeSetoid G) (p.1, g * p.2)) fun p₁ p₂ h ↦ by
      apply Quotient.sound
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨h₁, h₂⟩
      · exact Or.inr ⟨h₁, congrArg (g * ·) h₂⟩
  one_smul :=
    Quotient.ind fun p ↦ congrArg (Quotient.mk (topConeSetoid G)) (Prod.ext rfl (one_mul p.2))
  mul_smul g₁ g₂ :=
    Quotient.ind fun p ↦
      congrArg (Quotient.mk (topConeSetoid G)) (Prod.ext rfl (mul_assoc g₁ g₂ p.2))

@[simp, grind =]
theorem smul_coneMk {G : Type u} [Group G] [TopologicalSpace G] (g : G) (t : unitInterval)
    (h : G) : g • coneMk (t, h) = coneMk (t, g * h) := by
  rfl

@[simp, grind =]
theorem coneRadius_smul {G : Type u} [Group G] [TopologicalSpace G] (g : G) (z : TopCone G) :
    coneRadius (g • z) = coneRadius z := by
  induction z using topCone_ind with | _ p =>
  rw [smul_coneMk, coneRadius_coneMk, coneRadius_coneMk]

@[simp, grind =]
theorem smul_coneApex {G : Type u} [Group G] (g : G) :
    g • (coneApex : TopCone G) = coneApex := by
  exact (Quotient.eq (r := topConeSetoid G)).mpr (Or.inl ⟨rfl, rfl⟩)

@[simp, grind =]
theorem smul_coneSmul {G : Type u} [Group G] [TopologicalSpace G] (g : G) (s : unitInterval)
    (z : TopCone G) : g • coneSmul (s, z) = coneSmul (s, g • z) := by
  induction z using topCone_ind with | _ p =>
  rw [coneSmul_coneMk, smul_coneMk, smul_coneMk, coneSmul_coneMk]

@[simp, grind =]
theorem coneCoord_smul {G : Type u} [Group G] [TopologicalSpace G] (g : G)
    {z : TopCone G} (hz : coneRadius z ≠ 0) :
    coneCoord ⟨g • z, by simpa [coneRadius_smul] using hz⟩ = g * coneCoord ⟨z, hz⟩ := by
  induction z using topCone_ind with | _ p =>
  rcases p with ⟨t, h⟩
  have hp : t ≠ 0 := by simpa [coneRadius_coneMk] using hz
  have h1 : coneCoord ⟨coneMk (t, g * h), by simpa [coneRadius_coneMk] using hp⟩ = g * h :=
    coneCoord_coneMk (g * h) hp
  have h2 : coneCoord ⟨coneMk (t, h), by simpa [coneRadius_coneMk] using hp⟩ = h :=
    coneCoord_coneMk h hp
  simpa [smul_coneMk, h2] using h1

/-- Under Milnor's strong cone topology, the left action `G × TopCone G → TopCone G` is **jointly
continuous** (`ContinuousSMul`) for every topological group `G`, without requiring local
compactness of `G`. -/
instance instContinuousSMulTopCone (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : ContinuousSMul G (TopCone G) where
  continuous_smul := by
    rw [continuous_to_topCone_iff]
    refine ⟨?_, fun U hU ↦ ?_⟩
    · have hrad : (fun p : G × TopCone G ↦ coneRadius (p.1 • p.2)) =
          fun p ↦ coneRadius p.2 := funext fun p ↦ coneRadius_smul p.1 p.2
      rw [hrad]
      exact (coneRadius (G := G)).continuous.comp continuous_snd
    · rw [isOpen_iff_forall_mem_open]
      rintro ⟨g₀, z₀⟩ hmem
      induction z₀ using topCone_ind with | _ p₀ =>
      rcases p₀ with ⟨t₀, h₀⟩
      have hmem' : t₀ ≠ 0 ∧ g₀ * h₀ ∈ U :=
        mem_coneSector_coneMk_iff.mp (by simpa [smul_coneMk] using hmem)
      have hmulOpen : IsOpen ((fun q : G × G ↦ q.1 * q.2) ⁻¹' U) := hU.preimage continuous_mul
      obtain ⟨V₁, V₂, hV₁, hV₂, hg₀V₁, hp₀V₂, hsub⟩ :=
        isOpen_prod_iff.mp hmulOpen g₀ h₀ hmem'.2
      refine ⟨V₁ ×ˢ coneSector V₂, ?_, hV₁.prod (isOpen_coneSector hV₂),
        Set.mk_mem_prod hg₀V₁ (mem_coneSector_coneMk_iff.mpr ⟨hmem'.1, hp₀V₂⟩)⟩
      rintro ⟨g, z⟩ ⟨hg, hz⟩
      induction z using topCone_ind with | _ p =>
      rcases p with ⟨t, h⟩
      rcases mem_coneSector_coneMk_iff.mp hz with ⟨hp1, hp2⟩
      have hmul : g * h ∈ U := hsub (Set.mk_mem_prod hg hp2)
      change g • coneMk (t, h) ∈ coneSector U
      rw [smul_coneMk, mem_coneSector_coneMk_iff]
      exact ⟨hp1, hmul⟩

/-- The left `G`-action on `TopCone G` is free away from `coneApex`: if `g • z = z` and
`coneRadius z ≠ 0`, then `g = 1`. -/
theorem eq_one_of_smul_eq_self_of_coneRadius_ne_zero {G : Type u} [Group G] [TopologicalSpace G]
    {g : G} {z : TopCone G} (hgz : g • z = z) (hr : coneRadius z ≠ 0) : g = 1 := by
  induction z using topCone_ind with | _ p =>
  rcases p with ⟨t, h⟩
  have hp : t ≠ 0 := by simpa [coneRadius_coneMk] using hr
  have heq : coneMk (t, g * h) = coneMk (t, h) := by simpa [smul_coneMk] using hgz
  rcases coneMk_eq_coneMk_iff.mp heq with ⟨h0, _⟩ | ⟨_, hmul⟩
  · exact absurd h0 hp
  · simpa using hmul

end TopConeAction

/-! ### Part 3: Milnor's Strong-Topology Universal Bundle $EG$ and Classifying Space $BG$ -/

/-- The radial coordinate sum of a sequence `z : ℕ → TopCone G` is independent of the chosen
finite support `s : Finset ℕ` outside which `z` equals `coneApex`. -/
theorem sum_coneRadius_eq_of_support {G : Type u} [One G] [TopologicalSpace G]
    {z : ℕ → TopCone G} {s₁ s₂ : Finset ℕ} (hs₁ : ∀ n ∉ s₁, z n = coneApex)
    (hs₂ : ∀ n ∉ s₂, z n = coneApex) :
    ∑ n ∈ s₁, (coneRadius (z n) : ℝ) = ∑ n ∈ s₂, (coneRadius (z n) : ℝ) := by
  have h1 : ∑ n ∈ s₁ ∩ s₂, (coneRadius (z n) : ℝ) = ∑ n ∈ s₁, (coneRadius (z n) : ℝ) :=
    Finset.sum_subset Finset.inter_subset_left fun n hn₁ hn₁₂ ↦ by
      rw [hs₂ n (fun hn₂ ↦ hn₁₂ (Finset.mem_inter.mpr ⟨hn₁, hn₂⟩)), coneRadius_coneApex,
        Set.Icc.coe_zero]
  have h2 : ∑ n ∈ s₁ ∩ s₂, (coneRadius (z n) : ℝ) = ∑ n ∈ s₂, (coneRadius (z n) : ℝ) :=
    Finset.sum_subset Finset.inter_subset_right fun n hn₂ hn₁₂ ↦ by
      rw [hs₁ n (fun hn₁ ↦ hn₁₂ (Finset.mem_inter.mpr ⟨hn₁, hn₂⟩)), coneRadius_coneApex,
        Set.Icc.coe_zero]
  exact h1.symm.trans h2

/-- Milnor's strong-topology universal bundle $EG$ of a topological group $G$: the subspace of
$\mathbb{N} \to \mathrm{TopCone}(G)$ (with the product of Milnor's strong cone topologies)
consisting of finitely supported sequences whose radial coordinates sum to $1$. -/
abbrev MilnorUniversalBundle (G : Type u) [Group G] [TopologicalSpace G] : Type u :=
  {z : ℕ → TopCone G //
    ∃ s : Finset ℕ, (∀ n ∉ s, z n = coneApex) ∧ ∑ n ∈ s, (coneRadius (z n) : ℝ) = 1}

/-- Extensionality for points of `MilnorUniversalBundle G`. -/
@[ext]
theorem MilnorUniversalBundle.ext {G : Type u} [Group G] [TopologicalSpace G]
    {z₁ z₂ : MilnorUniversalBundle G} (h : ∀ n, z₁.1 n = z₂.1 n) : z₁ = z₂ :=
  Subtype.ext (funext h)

/-- The `n`-th continuous radial coordinate $t_n : EG \to I$ on `MilnorUniversalBundle G`. -/
def milnorRadius (G : Type u) [Group G] [TopologicalSpace G] (n : ℕ) :
    C(MilnorUniversalBundle G, unitInterval) :=
  ⟨fun z ↦ coneRadius (z.1 n),
    (coneRadius (G := G)).continuous.comp ((continuous_apply n).comp continuous_subtype_val)⟩

@[simp, grind =]
theorem milnorRadius_apply {G : Type u} [Group G] [TopologicalSpace G] (n : ℕ)
    (z : MilnorUniversalBundle G) : milnorRadius G n z = coneRadius (z.1 n) := by
  rfl

/-- The `n`-th continuous partial group coordinate $g_n : t_n^{-1}((0, 1]) \to G$ on
`MilnorUniversalBundle G`. -/
def milnorCoord (G : Type u) [Group G] [TopologicalSpace G] (n : ℕ) :
    C({z : MilnorUniversalBundle G // coneRadius (z.1 n) ≠ 0}, G) :=
  ⟨fun z ↦ coneCoord ⟨z.1.1 n, z.2⟩,
    (coneCoord (G := G)).continuous.comp <|
      Continuous.subtype_mk
        ((continuous_apply n).comp (continuous_subtype_val.comp continuous_subtype_val)) _⟩

@[simp, grind =]
theorem milnorCoord_apply {G : Type u} [Group G] [TopologicalSpace G] (n : ℕ)
    (z : {z : MilnorUniversalBundle G // coneRadius (z.1 n) ≠ 0}) :
    milnorCoord G n z = coneCoord ⟨z.1.1 n, z.2⟩ := by
  rfl

/-- Universal property of Milnor's strong join topology (Milnor 1956, Ann. of Math. 63, p. 431):
a map `f : W → MilnorUniversalBundle G` is continuous if and only if every radial coordinate
`w ↦ coneRadius ((f w).1 n)` and every partial group coordinate
`{w // coneRadius ((f w).1 n) ≠ 0} → G` is continuous. -/
theorem continuous_to_milnorUniversalBundle_iff {W : Type*} [TopologicalSpace W]
    {G : Type u} [Group G] [TopologicalSpace G] {f : W → MilnorUniversalBundle G} :
    Continuous f ↔
      ∀ n : ℕ, Continuous (fun w ↦ coneRadius ((f w).1 n)) ∧
        Continuous (fun w : {w : W // coneRadius ((f w).1 n) ≠ 0} ↦
          coneCoord ⟨(f w.1).1 n, w.2⟩) := by
  rw [continuous_induced_rng, continuous_pi_iff]
  exact forall_congr' fun n ↦ continuous_to_topCone_iff_coord

/-- Canonical basepoint of `MilnorUniversalBundle G`, concentrated at coordinate `0` with value
`coneMk (1, 1)`. -/
@[expose]
def milnorBasepoint (G : Type u) [Group G] [TopologicalSpace G] : MilnorUniversalBundle G :=
  ⟨fun n ↦ if n = 0 then coneMk (1, 1) else coneApex,
    ⟨{0}, fun n hn ↦ by simp [Finset.notMem_singleton.mp hn], by simp⟩⟩

@[simp, grind =]
theorem milnorBasepoint_val_zero (G : Type u) [Group G] [TopologicalSpace G] :
    (milnorBasepoint G).1 0 = coneMk (1, 1) := (rfl)

theorem milnorBasepoint_val_of_ne_zero {G : Type u} [Group G] [TopologicalSpace G] {n : ℕ}
    (hn : n ≠ 0) : (milnorBasepoint G).1 n = coneApex := by simp [milnorBasepoint, hn]

/-- `MilnorUniversalBundle G` is inhabited by `milnorBasepoint G`. -/
instance instInhabitedMilnorUniversalBundle (G : Type u) [Group G] [TopologicalSpace G] :
    Inhabited (MilnorUniversalBundle G) := ⟨milnorBasepoint G⟩

/-- Coordinatewise left `G`-action on `MilnorUniversalBundle G`. -/
@[no_expose]
instance instMulActionMilnorUniversalBundle (G : Type u) [Group G] [TopologicalSpace G] :
    MulAction G (MilnorUniversalBundle G) where
  smul g z :=
    ⟨fun n ↦ g • z.1 n, by
      obtain ⟨s, hs_supp, hs_sum⟩ := z.2
      refine ⟨s, fun n hn ↦ by simp [hs_supp n hn], ?_⟩
      simpa [coneRadius_smul] using hs_sum⟩
  one_smul z := MilnorUniversalBundle.ext fun n ↦ one_smul G (z.1 n)
  mul_smul g₁ g₂ z := MilnorUniversalBundle.ext fun n ↦ mul_smul g₁ g₂ (z.1 n)

@[simp, grind =]
theorem milnorUniversalBundle_smul_val_apply {G : Type u} [Group G] [TopologicalSpace G]
    (g : G) (z : MilnorUniversalBundle G) (n : ℕ) : (g • z).1 n = g • z.1 n := by
  rfl

/-- Under Milnor's strong join topology, the coordinatewise left `G`-action on
`MilnorUniversalBundle G` is **jointly continuous** (`ContinuousSMul`) for every topological group
`G`, without requiring local compactness of `G`. -/
instance instContinuousSMulMilnorUniversalBundle (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : ContinuousSMul G (MilnorUniversalBundle G) where
  continuous_smul :=
    continuous_induced_rng.mpr <|
      continuous_pi fun n ↦
        continuous_smul.comp <|
          continuous_fst.prodMk
            ((continuous_apply n).comp (continuous_subtype_val.comp continuous_snd))

/-- The left `G`-action on `MilnorUniversalBundle G` is free: `g • z = z` if and only if `g = 1`. -/
@[simp]
theorem milnorUniversalBundle_smul_eq_self_iff {G : Type u} [Group G] [TopologicalSpace G]
    {g : G} {z : MilnorUniversalBundle G} : g • z = z ↔ g = 1 := by
  refine ⟨fun hgz ↦ ?_, fun hg ↦ hg ▸ one_smul G z⟩
  obtain ⟨s, _, hs_sum⟩ := z.2
  have hne : ∑ n ∈ s, (coneRadius (z.1 n) : ℝ) ≠ 0 := by rw [hs_sum]; exact one_ne_zero
  obtain ⟨n, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hr : coneRadius (z.1 n) ≠ 0 := fun h0 ↦ hn (by simp [h0])
  exact eq_one_of_smul_eq_self_of_coneRadius_ne_zero (congrFun (congrArg Subtype.val hgz) n) hr

/-- The fiber inclusion $G \hookrightarrow EG$ sending $g$ to the sequence supported at coordinate
`0` with value `coneMk (1, g)` (equivalently `g • milnorBasepoint G`). -/
@[expose]
def milnorFiberIncl (G : Type u) [Group G] [TopologicalSpace G] :
    C(G, MilnorUniversalBundle G) where
  toFun g :=
    ⟨fun n ↦ if n = 0 then coneMk (1, g) else coneApex,
      ⟨{0}, fun n hn ↦ by simp [Finset.notMem_singleton.mp hn], by simp⟩⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (continuous_pi fun n ↦ by
        by_cases hn : n = 0
        · simp only [hn, ↓reduceIte]
          exact (coneMk (G := G)).continuous.comp (continuous_const.prodMk continuous_id)
        · simp only [hn, ↓reduceIte]; exact continuous_const) _

@[simp, grind =]
theorem milnorFiberIncl_val_zero {G : Type u} [Group G] [TopologicalSpace G] (g : G) :
    (milnorFiberIncl G g).1 0 = coneMk (1, g) := (rfl)

theorem milnorFiberIncl_val_of_ne_zero {G : Type u} [Group G] [TopologicalSpace G] (g : G)
    {n : ℕ} (hn : n ≠ 0) : (milnorFiberIncl G g).1 n = coneApex := by
  simp [milnorFiberIncl, hn]

theorem milnorFiberIncl_apply_eq_smul {G : Type u} [Group G] [TopologicalSpace G] (g : G) :
    milnorFiberIncl G g = g • milnorBasepoint G := by
  ext n
  by_cases hn : n = 0
  · subst hn
    simp [milnorBasepoint_val_zero]
  · simp [milnorFiberIncl_val_of_ne_zero g hn, milnorBasepoint_val_of_ne_zero hn]

private theorem isEmbedding_coneMk_one {G : Type u} [TopologicalSpace G] :
    IsEmbedding (fun g : G ↦ coneMk (1, g)) := by
  have hInj : Function.Injective (fun g : G ↦ coneMk (1, g)) := fun g₁ g₂ h ↦ by
    rcases coneMk_eq_coneMk_iff.mp h with ⟨h0, _⟩ | ⟨_, hg⟩
    · exact absurd h0 one_ne_zero
    · exact hg
  have hCont : Continuous (fun g : G ↦ coneMk (1, g)) :=
    (coneMk (G := G)).continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨⟨TopologicalSpace.ext_iff.mpr fun U ↦ ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩⟩, hInj⟩
  · refine isOpen_induced_iff.mpr ⟨coneSector U, isOpen_coneSector hU, ?_⟩
    ext g
    simp [mem_coneSector_coneMk_iff]
  · rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
    exact hV.preimage hCont

/-- The fiber inclusion `milnorFiberIncl G : G → MilnorUniversalBundle G` is a topological
embedding for every topological group `G`. -/
theorem isEmbedding_milnorFiberIncl {G : Type u} [Group G] [TopologicalSpace G] :
    IsEmbedding (milnorFiberIncl G) :=
  IsEmbedding.of_comp (milnorFiberIncl G).continuous
    ((continuous_apply 0).comp continuous_subtype_val) isEmbedding_coneMk_one

/-- Milnor's classifying space $BG = EG / G$, defined as the orbit quotient of
`MilnorUniversalBundle G` by its free left `G`-action. -/
abbrev MilnorClassifyingSpace (G : Type u) [Group G] [TopologicalSpace G] : Type u :=
  MulAction.orbitRel.Quotient G (MilnorUniversalBundle G)

/-- The quotient projection $EG \to BG$ onto `MilnorClassifyingSpace G`. -/
@[expose]
def milnorClassifyingProj (G : Type u) [Group G] [TopologicalSpace G] :
    C(MilnorUniversalBundle G, MilnorClassifyingSpace G) :=
  ⟨Quotient.mk (MulAction.orbitRel G (MilnorUniversalBundle G)), continuous_quot_mk⟩

/-- Canonical basepoint of `MilnorClassifyingSpace G`, the `G`-orbit of `milnorBasepoint G`. -/
@[expose]
def milnorClassifyingBasepoint (G : Type u) [Group G] [TopologicalSpace G] :
    MilnorClassifyingSpace G :=
  milnorClassifyingProj G (milnorBasepoint G)

/-- `MilnorClassifyingSpace G` is inhabited by `milnorClassifyingBasepoint G`. -/
instance instInhabitedMilnorClassifyingSpace (G : Type u) [Group G] [TopologicalSpace G] :
    Inhabited (MilnorClassifyingSpace G) :=
  ⟨milnorClassifyingBasepoint G⟩

/-- The orbit projection `milnorClassifyingProj G : MilnorUniversalBundle G →
MilnorClassifyingSpace G` is a topological quotient map. -/
theorem isQuotientMap_milnorClassifyingProj {G : Type u} [Group G] [TopologicalSpace G] :
    IsQuotientMap (milnorClassifyingProj G) :=
  isQuotientMap_quot_mk

/-- The orbit projection `milnorClassifyingProj G` is surjective. -/
theorem surjective_milnorClassifyingProj {G : Type u} [Group G] [TopologicalSpace G] :
    Function.Surjective (milnorClassifyingProj G) :=
  isQuotientMap_milnorClassifyingProj.surjective

@[simp, grind =]
theorem milnorClassifyingProj_smul {G : Type u} [Group G] [TopologicalSpace G] (g : G)
    (z : MilnorUniversalBundle G) :
    milnorClassifyingProj G (g • z) = milnorClassifyingProj G z :=
  (Quotient.eq (r := MulAction.orbitRel G (MilnorUniversalBundle G))).mpr ⟨g, rfl⟩

theorem milnorClassifyingProj_eq_iff {G : Type u} [Group G] [TopologicalSpace G]
    {z₁ z₂ : MilnorUniversalBundle G} :
    milnorClassifyingProj G z₁ = milnorClassifyingProj G z₂ ↔ ∃ g : G, g • z₂ = z₁ :=
  Quotient.eq (r := MulAction.orbitRel G (MilnorUniversalBundle G))

/-- For every topological group `G`, the orbit projection `milnorClassifyingProj G : EG → BG` is
an open map. -/
theorem isOpenMap_milnorClassifyingProj (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : IsOpenMap (milnorClassifyingProj G) := by
  intro W hW
  rw [← isQuotientMap_milnorClassifyingProj.isOpen_preimage]
  have hpre : milnorClassifyingProj G ⁻¹' (milnorClassifyingProj G '' W) =
      ⋃ g : G, (fun z : MilnorUniversalBundle G ↦ g • z) ⁻¹' W := by
    ext z
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, milnorClassifyingProj_eq_iff]
    constructor
    · rintro ⟨w, hwW, g, rfl⟩
      exact ⟨g, hwW⟩
    · rintro ⟨g, hgz⟩
      exact ⟨g • z, hgz, g, rfl⟩
  rw [hpre]
  exact isOpen_iUnion fun g ↦ hW.preimage (continuous_const_smul g)

/-- Composing `milnorClassifyingProj G` with `milnorFiberIncl G` gives the constant map at
`milnorClassifyingBasepoint G`. -/
@[simp]
theorem milnorClassifyingProj_comp_milnorFiberIncl (G : Type u) [Group G] [TopologicalSpace G] :
    (milnorClassifyingProj G).comp (milnorFiberIncl G) =
      .const G (milnorClassifyingBasepoint G) := by
  ext g
  simp [milnorFiberIncl_apply_eq_smul, milnorClassifyingBasepoint]

/-- The image of `milnorFiberIncl G` is the exact fiber of `milnorClassifyingProj G` over
`milnorClassifyingBasepoint G`. -/
theorem range_milnorFiberIncl {G : Type u} [Group G] [TopologicalSpace G] :
    Set.range (milnorFiberIncl G) =
      milnorClassifyingProj G ⁻¹' {milnorClassifyingBasepoint G} := by
  ext z
  simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    rw [milnorFiberIncl_apply_eq_smul, milnorClassifyingProj_smul, milnorClassifyingBasepoint]
  · obtain ⟨g, rfl⟩ := milnorClassifyingProj_eq_iff.mp hz
    exact ⟨g, milnorFiberIncl_apply_eq_smul g⟩

/-! ### Part 3b: Local Trivializations of Milnor's Principal $G$-Bundle -/

/-- The `n`-th $G$-invariant open trivialization domain $V_n = \{z \in EG \mid t_n(z) \ne 0\}$. -/
@[expose]
def milnorTrivDom (G : Type u) [Group G] [TopologicalSpace G] (n : ℕ) :
    Set (MilnorUniversalBundle G) :=
  {z | coneRadius (z.1 n) ≠ 0}

/-- Each trivialization domain `milnorTrivDom G n` is open in `MilnorUniversalBundle G`. -/
theorem isOpen_milnorTrivDom (G : Type u) [Group G] [TopologicalSpace G] (n : ℕ) :
    IsOpen (milnorTrivDom G n) :=
  isOpen_ne.preimage (milnorRadius G n).continuous

/-- The `n`-th open base patch $U_n = \pi(V_n) \subseteq BG$ of Milnor's classifying space. -/
@[expose]
def milnorTrivBase (G : Type u) [Group G] [TopologicalSpace G] (n : ℕ) :
    Set (MilnorClassifyingSpace G) :=
  milnorClassifyingProj G '' milnorTrivDom G n

/-- The preimage of `milnorTrivBase G n` under `milnorClassifyingProj G` is `milnorTrivDom G n`. -/
theorem preimage_milnorTrivBase (G : Type u) [Group G] [TopologicalSpace G] (n : ℕ) :
    milnorClassifyingProj G ⁻¹' milnorTrivBase G n = milnorTrivDom G n := by
  ext z
  simp only [Set.mem_preimage, milnorTrivBase, Set.mem_image, milnorClassifyingProj_eq_iff,
    milnorTrivDom, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, g, rfl⟩
    simpa [coneRadius_smul] using hw
  · intro hz
    exact ⟨z, hz, 1, one_smul G z⟩

/-- Each base patch `milnorTrivBase G n` is open in `MilnorClassifyingSpace G`. -/
theorem isOpen_milnorTrivBase (G : Type u) [Group G] [TopologicalSpace G] (n : ℕ) :
    IsOpen (milnorTrivBase G n) := by
  rw [← isQuotientMap_milnorClassifyingProj.isOpen_preimage, preimage_milnorTrivBase]
  exact isOpen_milnorTrivDom G n

/-- The open base patches `{milnorTrivBase G n}` cover `MilnorClassifyingSpace G`. -/
theorem iUnion_milnorTrivBase (G : Type u) [Group G] [TopologicalSpace G] :
    ⋃ n : ℕ, milnorTrivBase G n = Set.univ := by
  refine Set.eq_univ_of_forall fun b ↦ ?_
  obtain ⟨z, rfl⟩ := surjective_milnorClassifyingProj b
  obtain ⟨s, _, hs_sum⟩ := z.2
  have hne : ∑ n ∈ s, (coneRadius (z.1 n) : ℝ) ≠ 0 := by rw [hs_sum]; exact one_ne_zero
  obtain ⟨n, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hr : coneRadius (z.1 n) ≠ 0 := fun h0 ↦ hn (by simp [h0])
  exact Set.mem_iUnion.mpr ⟨n, ⟨z, hr, rfl⟩⟩

private def milnorLocalTrivInvRaw {G : Type u} [Group G] [TopologicalSpace G] (n : ℕ)
    (b : MilnorClassifyingSpace G) (h : G) : MilnorUniversalBundle G := by
  classical
  exact Quotient.liftOn (s := MulAction.orbitRel G (MilnorUniversalBundle G)) b
    (fun z ↦ if hz : coneRadius (z.1 n) ≠ 0 then
      (h * (coneCoord ⟨z.1 n, hz⟩)⁻¹) • z else milnorBasepoint G)
    fun z₁ z₂ ⟨k, hk⟩ ↦ by
      dsimp only at hk
      subst hk
      have hrad : coneRadius ((k • z₂).1 n) = coneRadius (z₂.1 n) := coneRadius_smul k (z₂.1 n)
      split_ifs with h1 h2 h2
      · have hcoord : coneCoord ⟨(k • z₂).1 n, h1⟩ = k * coneCoord ⟨z₂.1 n, h2⟩ :=
          coneCoord_smul k h2
        rw [hcoord, mul_inv_rev, ← mul_assoc, mul_smul, inv_smul_smul]
      · exact absurd (hrad ▸ h1) h2
      · exact absurd (hrad.symm ▸ h2) h1
      · rfl

private theorem milnorLocalTrivInvRaw_proj {G : Type u} [Group G] [TopologicalSpace G] (n : ℕ)
    {z : MilnorUniversalBundle G} (hz : coneRadius (z.1 n) ≠ 0) (h : G) :
    milnorLocalTrivInvRaw n (milnorClassifyingProj G z) h =
      (h * (coneCoord ⟨z.1 n, hz⟩)⁻¹) • z := by
  classical
  change (if h' : coneRadius (z.1 n) ≠ 0 then
      (h * (coneCoord ⟨z.1 n, h'⟩)⁻¹) • z else milnorBasepoint G) = _
  simp [hz]

private theorem milnorLocalTrivInvRaw_mem {G : Type u} [Group G] [TopologicalSpace G] (n : ℕ)
    (b : ↥(milnorTrivBase G n)) (h : G) :
    milnorLocalTrivInvRaw n b.1 h ∈ milnorTrivDom G n := by
  obtain ⟨z, hz, hzb⟩ := b.2
  rw [← hzb, milnorLocalTrivInvRaw_proj n hz h]
  simpa [milnorTrivDom, coneRadius_smul] using hz

/-- Explicit $G$-equivariant local trivialization
`milnorTrivDom G n ≃ₜ milnorTrivBase G n × G` of Milnor's strong-topology universal principal
$G$-bundle over each open patch `milnorTrivBase G n`, valid for **every** topological group `G`
(without local compactness). -/
def milnorLocalTriv (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) :
    ↥(milnorTrivDom G n) ≃ₜ ↥(milnorTrivBase G n) × G where
  toFun z := (⟨milnorClassifyingProj G z.1, ⟨z.1, z.2, rfl⟩⟩, coneCoord ⟨z.1.1 n, z.2⟩)
  invFun p := ⟨milnorLocalTrivInvRaw n p.1.1 p.2, milnorLocalTrivInvRaw_mem n p.1 p.2⟩
  left_inv z := by
    apply Subtype.ext
    change milnorLocalTrivInvRaw n (milnorClassifyingProj G z.1) (coneCoord ⟨z.1.1 n, z.2⟩) = z.1
    rw [milnorLocalTrivInvRaw_proj n z.2]
    simp
  right_inv p := by
    rcases p with ⟨⟨b, hb⟩, h⟩
    obtain ⟨z, hz, rfl⟩ := hb
    have hzr : coneRadius (z.1 n) ≠ 0 := hz
    refine Prod.ext (Subtype.ext ?_) ?_
    · change milnorClassifyingProj G (milnorLocalTrivInvRaw n (milnorClassifyingProj G z) h) =
        milnorClassifyingProj G z
      rw [milnorLocalTrivInvRaw_proj n hzr h, milnorClassifyingProj_smul]
    · change coneCoord ⟨(milnorLocalTrivInvRaw n (milnorClassifyingProj G z) h).1 n, _⟩ = h
      have hEq : milnorLocalTrivInvRaw n (milnorClassifyingProj G z) h =
          (h * (coneCoord ⟨z.1 n, hzr⟩)⁻¹) • z := milnorLocalTrivInvRaw_proj n hzr h
      have hcoord :
          coneCoord ⟨((h * (coneCoord ⟨z.1 n, hzr⟩)⁻¹) • z).1 n,
            by simpa [coneRadius_smul] using hzr⟩ = h := by
        change coneCoord ⟨(h * (coneCoord ⟨z.1 n, hzr⟩)⁻¹) • z.1 n, _⟩ = h
        rw [coneCoord_smul (h * (coneCoord ⟨z.1 n, hzr⟩)⁻¹) hzr, mul_assoc, inv_mul_cancel,
          mul_one]
      convert hcoord using 2
      exact Subtype.ext (congrArg (fun w : MilnorUniversalBundle G ↦ w.1 n) hEq)
  continuous_toFun :=
    ((milnorClassifyingProj G).continuous.comp continuous_subtype_val).subtype_mk _
      |>.prodMk (milnorCoord G n).continuous
  continuous_invFun := by
    let qBase : ↥(milnorTrivDom G n) → ↥(milnorTrivBase G n) :=
      fun z ↦ ⟨milnorClassifyingProj G z.1, ⟨z.1, z.2, rfl⟩⟩
    have hqBase_cont : Continuous qBase :=
      ((milnorClassifyingProj G).continuous.comp continuous_subtype_val).subtype_mk _
    have hqBase_surj : Function.Surjective qBase := fun ⟨_, z, hz, hzb⟩ ↦
      ⟨⟨z, hz⟩, Subtype.ext hzb⟩
    have hqBase_open : IsOpenMap qBase := by
      intro U hU
      rw [isOpen_induced_iff] at hU
      obtain ⟨W, hW, rfl⟩ := hU
      have hImg : qBase '' (Subtype.val ⁻¹' W) =
          Subtype.val ⁻¹' (milnorClassifyingProj G '' (milnorTrivDom G n ∩ W)) := by
        ext ⟨b, hb⟩
        simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
        constructor
        · rintro ⟨⟨z, hz⟩, hzW, hzb⟩
          exact ⟨z, ⟨hz, hzW⟩, congrArg Subtype.val hzb⟩
        · rintro ⟨z, ⟨hz, hzW⟩, hzb⟩
          exact ⟨⟨z, hz⟩, hzW, Subtype.ext hzb⟩
      rw [hImg]
      exact (isOpenMap_milnorClassifyingProj G _ ((isOpen_milnorTrivDom G n).inter hW)).preimage
        continuous_subtype_val
    have hQuotProd : IsQuotientMap (Prod.map qBase (id : G → G)) :=
      (hqBase_open.prodMap IsOpenMap.id).isQuotientMap (hqBase_cont.prodMap continuous_id)
        (hqBase_surj.prodMap Function.surjective_id)
    rw [hQuotProd.continuous_iff]
    refine Continuous.subtype_mk ?_ _
    have hcomp :
        (fun x : ↥(milnorTrivDom G n) × G ↦
          milnorLocalTrivInvRaw n (qBase x.1).1 x.2) =
        fun x ↦ (x.2 * (milnorCoord G n x.1)⁻¹) • x.1.1 := by
      funext ⟨z, h⟩
      exact milnorLocalTrivInvRaw_proj n z.2 h
    change Continuous (fun x : ↥(milnorTrivDom G n) × G ↦
      milnorLocalTrivInvRaw n (qBase x.1).1 x.2)
    rw [hcomp]
    exact continuous_smul.comp <|
      (continuous_snd.mul ((milnorCoord G n).continuous.comp continuous_fst).inv).prodMk
        (continuous_subtype_val.comp continuous_fst)

@[simp]
theorem milnorLocalTriv_fst {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n : ℕ) (z : ↥(milnorTrivDom G n)) :
    ((milnorLocalTriv G n z).1 : MilnorClassifyingSpace G) = milnorClassifyingProj G z.1 := by
  rfl

/-- `milnorLocalTriv G n` is left `G`-equivariant on the fiber coordinate. -/
theorem milnorLocalTriv_smul {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n : ℕ) (g : G) (z : ↥(milnorTrivDom G n)) :
    milnorLocalTriv G n ⟨g • z.1, by simpa [milnorTrivDom, coneRadius_smul] using z.2⟩ =
      ((milnorLocalTriv G n z).1, g * (milnorLocalTriv G n z).2) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · exact milnorClassifyingProj_smul g z.1
  · exact coneCoord_smul g z.2

/-! ### Part 4: Contractibility of $EG$ and Path-Connectedness of $BG$ -/

section MilnorContractible

private def milnorTheta (k : ℕ) (s : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((2 : ℝ) ^ k * (s : ℝ) - 1)

private theorem continuous_milnorTheta (k : ℕ) : Continuous (milnorTheta k) :=
  continuous_projIcc.comp (((continuous_const.mul continuous_subtype_val)).sub continuous_const)

private theorem milnorTheta_zero (k : ℕ) : milnorTheta k 0 = 0 :=
  Set.projIcc_of_le_left zero_le_one (by norm_num)

private theorem milnorTheta_one_of_pos {k : ℕ} (hk : 1 ≤ k) : milnorTheta k 1 = 1 := by
  apply Set.projIcc_of_right_le zero_le_one
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  rw [Set.Icc.coe_one]
  linarith

private theorem milnorTheta_of_le_inv_pow (k : ℕ) {s : unitInterval}
    (hs : (s : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹) : milnorTheta k s = 0 := by
  apply Set.projIcc_of_le_left zero_le_one
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
  have hmul : (2 : ℝ) ^ k * (s : ℝ) ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ :=
    mul_le_mul_of_nonneg_left hs hpow_pos.le
  rw [mul_inv_cancel₀ hpow_pos.ne'] at hmul
  linarith

private theorem milnorTheta_double_of_gt_inv_pow {k : ℕ} (hk : 1 ≤ k) {s : unitInterval}
    (hs : ((2 : ℝ) ^ k)⁻¹ ≤ (s : ℝ)) : milnorTheta (2 * k) s = 1 := by
  apply Set.projIcc_of_right_le zero_le_one
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
  have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have hmul : (2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ ≤ (2 : ℝ) ^ k * (s : ℝ) :=
    mul_le_mul_of_nonneg_left hs hpow_pos.le
  rw [mul_inv_cancel₀ hpow_pos.ne'] at hmul
  have h2k : (2 : ℝ) ^ (2 * k) * (s : ℝ) = (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (s : ℝ)) := by
    rw [two_mul, pow_add]; ring
  nlinarith

private def milnorEvenMap {G : Type u} [Group G] [TopologicalSpace G] :
    C(MilnorUniversalBundle G, MilnorUniversalBundle G) where
  toFun z :=
    ⟨fun n ↦ if n % 2 = 0 then z.1 (n / 2) else coneApex, by
      obtain ⟨s, hs_supp, hs_sum⟩ := z.2
      refine ⟨s.image (2 * ·), fun n hn ↦ ?_, ?_⟩
      · by_cases heven : n % 2 = 0
        · simp only [heven, ↓reduceIte]
          refine hs_supp (n / 2) fun hmem ↦ hn ?_
          exact Finset.mem_image.mpr ⟨n / 2, hmem, by omega⟩
        · simp [heven]
      · rw [Finset.sum_image fun a _ b _ hab ↦ by omega]
        simpa [Nat.mul_div_right _ zero_lt_two] using hs_sum⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (continuous_pi fun n ↦ by
        by_cases heven : n % 2 = 0
        · simp only [heven, ↓reduceIte]
          exact (continuous_apply (n / 2)).comp continuous_subtype_val
        · simp only [heven, ↓reduceIte]; exact continuous_const) _

@[simp]
private theorem milnorEvenMap_val_apply {G : Type u} [Group G] [TopologicalSpace G]
    (z : MilnorUniversalBundle G) (n : ℕ) :
    (milnorEvenMap z).1 n = if n % 2 = 0 then z.1 (n / 2) else coneApex := rfl

private def milnorOddMap {G : Type u} [Group G] [TopologicalSpace G] :
    C(MilnorUniversalBundle G, MilnorUniversalBundle G) where
  toFun z :=
    ⟨fun n ↦ if n % 2 = 1 then z.1 (n / 2) else coneApex, by
      obtain ⟨s, hs_supp, hs_sum⟩ := z.2
      refine ⟨s.image (fun m ↦ 2 * m + 1), fun n hn ↦ ?_, ?_⟩
      · by_cases hodd : n % 2 = 1
        · simp only [hodd, ↓reduceIte]
          refine hs_supp (n / 2) fun hmem ↦ hn ?_
          exact Finset.mem_image.mpr ⟨n / 2, hmem, by omega⟩
        · simp [hodd]
      · rw [Finset.sum_image fun a _ b _ hab ↦ by omega]
        have hdiv : ∀ m : ℕ, (2 * m + 1) % 2 = 1 ∧ (2 * m + 1) / 2 = m :=
          fun m ↦ ⟨by omega, by omega⟩
        refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans hs_sum
        simp [(hdiv m).1, (hdiv m).2]⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (continuous_pi fun n ↦ by
        by_cases hodd : n % 2 = 1
        · simp only [hodd, ↓reduceIte]
          exact (continuous_apply (n / 2)).comp continuous_subtype_val
        · simp only [hodd, ↓reduceIte]; exact continuous_const) _

@[simp]
private theorem milnorOddMap_val_apply {G : Type u} [Group G] [TopologicalSpace G]
    (z : MilnorUniversalBundle G) (n : ℕ) :
    (milnorOddMap z).1 n = if n % 2 = 1 then z.1 (n / 2) else coneApex := rfl

private def milnorStage1Coord {G : Type u} [TopologicalSpace G]
    (s : unitInterval) (z : ℕ → TopCone G) (n : ℕ) : TopCone G :=
  if n = 0 then z 0
  else if n % 2 = 1 then coneSmul (σ (milnorTheta n s), z n)
  else if (s : ℝ) ≤ ((2 : ℝ) ^ (n / 2))⁻¹ then coneSmul (σ (milnorTheta n s), z n)
  else coneSmul (milnorTheta (n / 2) s, z (n / 2))

private theorem coneRadius_milnorStage1Coord_zero {G : Type u} [TopologicalSpace G]
    (s : unitInterval) (z : ℕ → TopCone G) :
    (coneRadius (milnorStage1Coord s z 0) : ℝ) = (coneRadius (z 0) : ℝ) := rfl

private theorem coneRadius_milnorStage1Coord_odd {G : Type u} [TopologicalSpace G]
    (s : unitInterval) (z : ℕ → TopCone G) (m : ℕ) :
    (coneRadius (milnorStage1Coord s z (2 * m + 1)) : ℝ) =
      (1 - (milnorTheta (2 * m + 1) s : ℝ)) * (coneRadius (z (2 * m + 1)) : ℝ) := by
  have hodd : (2 * m + 1) % 2 = 1 := by omega
  simp [milnorStage1Coord, hodd, coe_symm_eq]

private theorem coneRadius_milnorStage1Coord_even_succ {G : Type u} [TopologicalSpace G]
    (s : unitInterval) (z : ℕ → TopCone G) (m : ℕ) :
    (coneRadius (milnorStage1Coord s z (2 * (m + 1))) : ℝ) =
      (1 - (milnorTheta (2 * (m + 1)) s : ℝ)) * (coneRadius (z (2 * (m + 1))) : ℝ) +
        (milnorTheta (m + 1) s : ℝ) * (coneRadius (z (m + 1)) : ℝ) := by
  have hne : 2 * (m + 1) ≠ 0 := by omega
  have hmod : (2 * (m + 1)) % 2 ≠ 1 := by omega
  have hdiv : (2 * (m + 1)) / 2 = m + 1 := by omega
  simp only [milnorStage1Coord, hne, hmod, hdiv, ↓reduceIte]
  split_ifs with hs
  · have hθ : milnorTheta (m + 1) s = 0 := milnorTheta_of_le_inv_pow (m + 1) hs
    simp [hθ, coe_symm_eq]
  · push Not at hs
    have hθ2 : milnorTheta (2 * (m + 1)) s = 1 :=
      milnorTheta_double_of_gt_inv_pow (by omega) hs.le
    simp [hθ2]

private theorem sum_coneRadius_milnorStage1Coord_range {G : Type u} [TopologicalSpace G]
    (s : unitInterval) (z : ℕ → TopCone G) (M : ℕ) :
    ∑ n ∈ Finset.range (2 * M + 1), (coneRadius (milnorStage1Coord s z n) : ℝ) =
      (∑ j ∈ Finset.range (M + 1), (coneRadius (z j) : ℝ)) +
        ∑ j ∈ Finset.Ico (M + 1) (2 * M + 1),
          (1 - (milnorTheta j s : ℝ)) * (coneRadius (z j) : ℝ) := by
  induction M with
  | zero => simp [coneRadius_milnorStage1Coord_zero]
  | succ M ih =>
    let f : ℕ → ℝ := fun j ↦ (1 - (milnorTheta j s : ℝ)) * (coneRadius (z j) : ℝ)
    have hIco1 : ∑ j ∈ Finset.Ico (M + 1) (2 * M + 1), f j + f (2 * M + 1) =
        ∑ j ∈ Finset.Ico (M + 1) (2 * M + 2), f j :=
      (Finset.sum_Ico_succ_top (by omega) f).symm
    have hIco2 : ∑ j ∈ Finset.Ico (M + 1) (2 * M + 2), f j + f (2 * (M + 1)) =
        ∑ j ∈ Finset.Ico (M + 1) (2 * M + 3), f j := by
      rw [show 2 * (M + 1) = 2 * M + 2 by omega]
      exact (Finset.sum_Ico_succ_top (by omega) f).symm
    have hIco3 : ∑ j ∈ Finset.Ico (M + 1) (2 * M + 3), f j =
        f (M + 1) + ∑ j ∈ Finset.Ico (M + 2) (2 * M + 3), f j :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega) f
    nth_rw 1 [show 2 * (M + 1) + 1 = (2 * M + 1) + 1 + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih,
      coneRadius_milnorStage1Coord_odd s z M,
      show 2 * M + 1 + 1 = 2 * (M + 1) by omega,
      coneRadius_milnorStage1Coord_even_succ s z M,
      Finset.sum_range_succ (fun j ↦ (coneRadius (z j) : ℝ)) (M + 1),
      show 2 * (M + 1) + 1 = 2 * M + 3 by omega,
      show M + 1 + 1 = M + 2 by omega]
    change (∑ j ∈ Finset.range (M + 1), (coneRadius (z j) : ℝ)) +
        ∑ j ∈ Finset.Ico (M + 1) (2 * M + 1), f j + f (2 * M + 1) +
        (f (2 * (M + 1)) + (milnorTheta (M + 1) s : ℝ) * (coneRadius (z (M + 1)) : ℝ)) =
      ((∑ j ∈ Finset.range (M + 1), (coneRadius (z j) : ℝ)) + (coneRadius (z (M + 1)) : ℝ)) +
        ∑ j ∈ Finset.Ico (M + 2) (2 * M + 3), f j
    have hfM1 : f (M + 1) + (milnorTheta (M + 1) s : ℝ) * (coneRadius (z (M + 1)) : ℝ) =
        (coneRadius (z (M + 1)) : ℝ) := by dsimp [f]; ring
    linarith [hIco1, hIco2, hIco3, hfM1]

private theorem exists_range_support {G : Type u} [Group G] [TopologicalSpace G]
    (z : MilnorUniversalBundle G) :
    ∃ M : ℕ, (∀ j ∉ Finset.range (M + 1), z.1 j = coneApex) ∧
      ∑ j ∈ Finset.range (M + 1), (coneRadius (z.1 j) : ℝ) = 1 := by
  obtain ⟨s, hs_supp, hs_sum⟩ := z.2
  have hM_supp : ∀ j ∉ Finset.range (s.sup id + 1), z.1 j = coneApex := fun j hj ↦
    hs_supp j fun hmem ↦
      hj (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hmem)))
  exact ⟨s.sup id, hM_supp, (sum_coneRadius_eq_of_support hM_supp hs_supp).trans hs_sum⟩

private def milnorHomotopy1 {G : Type u} [Group G] [TopologicalSpace G] :
    (ContinuousMap.id (MilnorUniversalBundle G)).Homotopy milnorEvenMap where
  toFun q :=
    ⟨milnorStage1Coord q.1 q.2.1, by
      obtain ⟨M, hM_supp, hM_sum⟩ := exists_range_support q.2
      refine ⟨Finset.range (2 * M + 1), fun n hn ↦ ?_, ?_⟩
      · have hn_ge : 2 * M + 1 ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
        have hn0 : n ≠ 0 := by omega
        have hzn : q.2.1 n = coneApex := hM_supp n (Finset.mem_range.not.mpr (by omega))
        by_cases hodd : n % 2 = 1
        · simp [milnorStage1Coord, hn0, hodd, hzn]
        · have hzn2 : q.2.1 (n / 2) = coneApex :=
            hM_supp (n / 2) (Finset.mem_range.not.mpr (by omega))
          simp only [milnorStage1Coord, hn0, hodd, ↓reduceIte, hzn, hzn2]
          split_ifs <;> simp
      · rw [sum_coneRadius_milnorStage1Coord_range, hM_sum]
        have htail : ∑ j ∈ Finset.Ico (M + 1) (2 * M + 1),
            (1 - (milnorTheta j q.1 : ℝ)) * (coneRadius (q.2.1 j) : ℝ) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hj_ge : M + 1 ≤ j := (Finset.mem_Ico.mp hj).1
            rw [hM_supp j (Finset.mem_range.not.mpr (by omega)), coneRadius_coneApex,
              Set.Icc.coe_zero, mul_zero]
        linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun n ↦ ?_) _
    by_cases hn0 : n = 0
    · subst hn0
      exact (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
    · by_cases hodd : n % 2 = 1
      · simp only [milnorStage1Coord, hn0, hodd, ↓reduceIte]
        exact (coneSmul (G := G)).continuous.comp
          ((continuous_symm.comp ((continuous_milnorTheta n).comp continuous_fst)).prodMk
            ((continuous_apply n).comp (continuous_subtype_val.comp continuous_snd)))
      · simp only [milnorStage1Coord, hn0, hodd, ↓reduceIte]
        refine Continuous.if_le
          ((coneSmul (G := G)).continuous.comp
            ((continuous_symm.comp ((continuous_milnorTheta n).comp continuous_fst)).prodMk
              ((continuous_apply n).comp (continuous_subtype_val.comp continuous_snd))))
          ((coneSmul (G := G)).continuous.comp
            (((continuous_milnorTheta (n / 2)).comp continuous_fst).prodMk
              ((continuous_apply (n / 2)).comp (continuous_subtype_val.comp continuous_snd))))
          (continuous_subtype_val.comp continuous_fst)
          continuous_const fun q hq ↦ ?_
        have hk : 1 ≤ n / 2 := by omega
        have hn_eq : n = 2 * (n / 2) := by omega
        have hθ1 : milnorTheta (n / 2) q.1 = 0 := milnorTheta_of_le_inv_pow (n / 2) hq.le
        have hθ2 : milnorTheta n q.1 = 1 := hn_eq ▸ milnorTheta_double_of_gt_inv_pow hk hq.ge
        simp [hθ1, hθ2]
  map_zero_left z := by
    ext n
    by_cases hn0 : n = 0
    · simp [milnorStage1Coord, hn0]
    · by_cases hodd : n % 2 = 1
      · simp [milnorStage1Coord, hn0, hodd, milnorTheta_zero]
      · have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ (n / 2))⁻¹ := inv_nonneg.mpr (pow_nonneg zero_le_two _)
        simp [milnorStage1Coord, hn0, hodd, hpos, milnorTheta_zero]
  map_one_left z := by
    ext n
    by_cases hn0 : n = 0
    · subst hn0; rfl
    · by_cases hodd : n % 2 = 1
      · have hn_pos : 1 ≤ n := by omega
        change milnorStage1Coord 1 z.1 n = (milnorEvenMap z).1 n
        simp [milnorStage1Coord, hn0, hodd, milnorTheta_one_of_pos hn_pos]
      · have hk_pos : 1 ≤ n / 2 := by omega
        have heven : n % 2 = 0 := by omega
        have hnot_le : ¬ (1 : ℝ) ≤ ((2 : ℝ) ^ (n / 2))⁻¹ := by
          rw [not_le]
          have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n / 2) := by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk_pos
          exact inv_lt_one_of_one_lt₀ (by linarith)
        change milnorStage1Coord 1 z.1 n = (milnorEvenMap z).1 n
        simp [milnorStage1Coord, hn0, heven, hnot_le, milnorTheta_one_of_pos hk_pos]

private def milnorStage2Coord {G : Type u} [TopologicalSpace G]
    (s : unitInterval) (z : ℕ → TopCone G) (n : ℕ) : TopCone G :=
  if n % 2 = 0 then coneSmul (σ s, z (n / 2)) else coneSmul (s, z (n / 2))

private theorem sum_coneRadius_milnorStage2Coord_range {G : Type u} [TopologicalSpace G]
    (s : unitInterval) (z : ℕ → TopCone G) (K : ℕ) :
    ∑ n ∈ Finset.range (2 * K), (coneRadius (milnorStage2Coord s z n) : ℝ) =
      ∑ m ∈ Finset.range K, (coneRadius (z m) : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    have heven : (2 * K) % 2 = 0 ∧ (2 * K) / 2 = K := ⟨by omega, by omega⟩
    have hodd : ¬ (2 * K + 1) % 2 = 0 ∧ (2 * K + 1) / 2 = K := ⟨by omega, by omega⟩
    simp only [milnorStage2Coord, heven.1, heven.2, hodd.1, hodd.2, ↓reduceIte,
      coneRadius_coneSmul, coe_symm_eq]
    ring

private def milnorHomotopy2 {G : Type u} [Group G] [TopologicalSpace G] :
    (milnorEvenMap (G := G)).Homotopy milnorOddMap where
  toFun q :=
    ⟨milnorStage2Coord q.1 q.2.1, by
      obtain ⟨M, hM_supp, hM_sum⟩ := exists_range_support q.2
      refine ⟨Finset.range (2 * (M + 1)), fun n hn ↦ ?_, ?_⟩
      · have hn_ge : 2 * (M + 1) ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
        have hzn2 : q.2.1 (n / 2) = coneApex :=
          hM_supp (n / 2) (Finset.mem_range.not.mpr (by omega))
        simp only [milnorStage2Coord, hzn2]
        split_ifs <;> simp
      · rw [sum_coneRadius_milnorStage2Coord_range, hM_sum]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun n ↦ ?_) _
    by_cases heven : n % 2 = 0
    · simp only [milnorStage2Coord, heven, ↓reduceIte]
      exact (coneSmul (G := G)).continuous.comp
        ((continuous_symm.comp continuous_fst).prodMk
          ((continuous_apply (n / 2)).comp (continuous_subtype_val.comp continuous_snd)))
    · simp only [milnorStage2Coord, heven, ↓reduceIte]
      exact (coneSmul (G := G)).continuous.comp
        (continuous_fst.prodMk
          ((continuous_apply (n / 2)).comp (continuous_subtype_val.comp continuous_snd)))
  map_zero_left z := by
    ext n
    change milnorStage2Coord 0 z.1 n = (milnorEvenMap z).1 n
    by_cases heven : n % 2 = 0 <;> simp [milnorStage2Coord, heven]
  map_one_left z := by
    ext n
    change milnorStage2Coord 1 z.1 n = (milnorOddMap z).1 n
    by_cases heven : n % 2 = 0
    · simp [milnorStage2Coord, heven]
    · have hodd : n % 2 = 1 := by omega
      simp [milnorStage2Coord, hodd]

private def milnorHomotopy3 {G : Type u} [Group G] [TopologicalSpace G] :
    (milnorOddMap (G := G)).Homotopy (.const (MilnorUniversalBundle G) (milnorBasepoint G)) where
  toFun q :=
    ⟨fun n ↦ if n = 0 then coneMk (q.1, 1) else coneSmul (σ q.1, (milnorOddMap q.2).1 n), by
      obtain ⟨s, hs_supp, hs_sum⟩ := (milnorOddMap q.2).2
      let s' : Finset ℕ := insert 0 s
      have hs'_supp : ∀ n ∉ s', (milnorOddMap q.2).1 n = coneApex := fun n hn ↦
        hs_supp n (fun hm ↦ hn (Finset.mem_insert_of_mem hm))
      have hs'_sum : ∑ n ∈ s', (coneRadius ((milnorOddMap q.2).1 n) : ℝ) = 1 :=
        (sum_coneRadius_eq_of_support hs'_supp hs_supp).trans hs_sum
      have h0_val : (milnorOddMap q.2).1 0 = coneApex := rfl
      have herase_sum : ∑ n ∈ s'.erase 0, (coneRadius ((milnorOddMap q.2).1 n) : ℝ) = 1 := by
        have hsplit := Finset.add_sum_erase s'
          (fun n ↦ (coneRadius ((milnorOddMap q.2).1 n) : ℝ)) (Finset.mem_insert_self 0 s)
        rw [h0_val, coneRadius_coneApex, Set.Icc.coe_zero, zero_add] at hsplit
        exact hsplit.trans hs'_sum
      refine ⟨s', fun n hn ↦ ?_, ?_⟩
      · have hn0 : n ≠ 0 := fun h0 ↦ hn (h0 ▸ Finset.mem_insert_self 0 s)
        simp [hn0, hs'_supp n hn]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self 0 s)]
        simp only [↓reduceIte, coneRadius_coneMk]
        have hcongr : ∑ n ∈ s'.erase 0,
            (coneRadius (if n = 0 then coneMk (q.1, (1 : G))
              else coneSmul (σ q.1, (milnorOddMap q.2).1 n)) : ℝ) =
            (1 - (q.1 : ℝ)) * ∑ n ∈ s'.erase 0, (coneRadius ((milnorOddMap q.2).1 n) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          simp [Finset.ne_of_mem_erase hn, coe_symm_eq]
        rw [hcongr, herase_sum]; ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun n ↦ ?_) _
    by_cases hn0 : n = 0
    · simp only [hn0, ↓reduceIte]
      exact (coneMk (G := G)).continuous.comp (continuous_fst.prodMk continuous_const)
    · simp only [hn0, ↓reduceIte]
      exact (coneSmul (G := G)).continuous.comp
        ((continuous_symm.comp continuous_fst).prodMk
          ((continuous_apply n).comp
            (continuous_subtype_val.comp (milnorOddMap.continuous.comp continuous_snd))))
  map_zero_left z := by
    ext n
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp [hn0]
  map_one_left z := by
    ext n
    by_cases hn0 : n = 0
    · subst hn0; rfl
    · simp [hn0, milnorBasepoint_val_of_ne_zero hn0]

/-- Milnor's strong-topology universal bundle `MilnorUniversalBundle G` is contractible for every
topological group `G`, via the three-stage coordinate-shift contraction homotopy. -/
instance instContractibleSpaceMilnorUniversalBundle (G : Type u) [Group G] [TopologicalSpace G] :
    ContractibleSpace (MilnorUniversalBundle G) :=
  (contractible_iff_id_nullhomotopic (MilnorUniversalBundle G)).mpr
    ⟨milnorBasepoint G, ⟨milnorHomotopy1.trans (milnorHomotopy2.trans milnorHomotopy3)⟩⟩

/-- Milnor's classifying space `MilnorClassifyingSpace G` ($BG = EG / G$) is path-connected for
every topological group `G`, as the quotient of the contractible space `MilnorUniversalBundle G`. -/
instance instPathConnectedSpaceMilnorClassifyingSpace (G : Type u) [Group G] [TopologicalSpace G] :
    PathConnectedSpace (MilnorClassifyingSpace G) :=
  pathConnectedSpace_iff_univ.mpr <| by
    rw [← Set.range_eq_univ.mpr (surjective_milnorClassifyingProj (G := G)), ← Set.image_univ]
    exact isPathConnected_univ.image (milnorClassifyingProj G).continuous

end MilnorContractible

end Papers.arxiv_2605_30835

end
