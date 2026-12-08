module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Othman Q. Malhas, Bacim Alali, "Quantum
   uncertainty in a macroscopic domain", arXiv:2608.09262 (v1),
   https://arxiv.org/abs/2608.09262v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09262.Prerequisites.Logic.NonClassical.PartialBooleanAlgebra
public import Mathlib.Order.BooleanSubalgebra
public import Papers.arxiv_2608_09262.V140Config
public import Papers.arxiv_2608_09262.CoreTheory
public import Papers.arxiv_2608_09262.FiniteDimKS
public import Papers.arxiv_2608_09262.ObservablesDynamics
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Partial Boolean Algebra Structure, 4-Dimensionality, and Intrinsic Uncertainty of `V₁₄₀`

This module equips the 140-vertex quotient `V140` constructed in `V140Config` with its canonical
partial Boolean algebra structure and establishes its four-dimensionality, parity obstruction, and
intrinsic macroscopic uncertainty, using only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Partial Boolean algebra `(V₁₄₀, Π₁₄₀)`**: component family `v140Components` of Boolean
   subalgebras of side blocks, local Boolean algebras `v140BoolAlg`, `PartialBooleanAlgebra V140`,
   Boolean-algebra isomorphism on each side block, compatibility/orthogonality characterizations,
   and classification of the 24 maximal components `sideBlock x`.
2. **4-Dimensionality, atoms, and frames**: the 24 singleton atoms `v140Atom a`, atom
   orthogonality, the 24 four-element frames `v140Frame x`, `v140_isAtomicPBA`, `v140_isNDimPBA`,
   and `v140_isNontrivialNDim`.
3. **Parity obstruction and intrinsic macroscopic uncertainty**: failure of the KS-property via
   the 9 top loops (`v140_not_hasKSProperty`), absence of dispersion-free models and two-valued
   homomorphisms, unavoidable non-sharpness in every model (for arbitrary surjective languages and
   for the intrinsic language `gHat`), the upward-closed cluster/model `threeFourModel` in which
   every frame observable has empty pointer set, and permutation invariance of consistency and
   core isomorphism (`consistent_and_coreIso_comp_equiv`).
-/

public section

namespace Papers.arxiv_2608_09262

open PropositionalLogic PartialBooleanAlgebra

/-! ### 1. Component Family and Partial Boolean Algebra Structure on `V140` -/

section V140PBAStructure

private theorem v140Compl_bot : (⊥ : V140)ᶜ = ⊤ := by
  let _ := sideBlockBooleanAlgebra .L1
  have h : ((⊥ : sideBlock .L1)ᶜ : sideBlock .L1) = ⊤ := compl_bot
  exact (sideBlock_coe_compl .L1 ⊥).symm.trans ((congrArg Subtype.val h).trans
    (sideBlock_coe_top .L1))

private theorem v140Compl_top : (⊤ : V140)ᶜ = ⊥ := by
  let _ := sideBlockBooleanAlgebra .L1
  have h : ((⊤ : sideBlock .L1)ᶜ : sideBlock .L1) = ⊥ := compl_top
  exact (sideBlock_coe_compl .L1 ⊤).symm.trans ((congrArg Subtype.val h).trans
    (sideBlock_coe_bot .L1))

private theorem v140Compl_compl (u : V140) : uᶜᶜ = u := by
  induction u using Quotient.ind with | _ w =>
  let x := w.2.choose
  have hx : (⟦w⟧ : V140) ∈ sideBlock x := ⟨w, w.2.choose_spec, rfl⟩
  let _ := sideBlockBooleanAlgebra x
  have h : (((⟨⟦w⟧, hx⟩ : sideBlock x)ᶜ)ᶜ : sideBlock x) = ⟨⟦w⟧, hx⟩ := compl_compl _
  exact (sideBlock_coe_compl x ⟨(⟦w⟧ : V140)ᶜ, v140Compl_mem_sideBlock hx⟩).symm.trans
    (congrArg Subtype.val h)

private theorem v140Inf_eq_compl_sup_compl {x : Side} {u v : V140}
    (hu : u ∈ sideBlock x) (hv : v ∈ sideBlock x) :
    v140Inf u v = (v140Sup uᶜ vᶜ)ᶜ := by
  let _ := sideBlockBooleanAlgebra x
  have h : (⟨u, hu⟩ : sideBlock x) ⊓ ⟨v, hv⟩ = ((⟨u, hu⟩ : sideBlock x)ᶜ ⊔ ⟨v, hv⟩ᶜ)ᶜ := by
    rw [compl_sup, compl_compl, compl_compl]
  exact (sideBlock_coe_inf x ⟨u, hu⟩ ⟨v, hv⟩).symm.trans (congrArg Subtype.val h)

/-- The component family `Π₁₄₀` of `V140`: subsets of some side block `sideBlock x` containing `⊥`
and closed under orthocomplementation and compatible join. -/
def v140Components : Set (Set V140) :=
  {B : Set V140 | ∃ x : Side, B ⊆ sideBlock x ∧ (⊥ : V140) ∈ B ∧
    (∀ u ∈ B, uᶜ ∈ B) ∧ (∀ u ∈ B, ∀ v ∈ B, v140Sup u v ∈ B)}

/-- Definitional expansion of `v140Components`. -/
theorem v140Components_def :
    v140Components = {B : Set V140 | ∃ x : Side, B ⊆ sideBlock x ∧ (⊥ : V140) ∈ B ∧
      (∀ u ∈ B, uᶜ ∈ B) ∧ (∀ u ∈ B, ∀ v ∈ B, v140Sup u v ∈ B)} := by rfl

/-- Membership characterization of `v140Components`. -/
@[simp, grind =]
theorem mem_v140Components_iff {B : Set V140} :
    B ∈ v140Components ↔ ∃ x : Side, B ⊆ sideBlock x ∧ (⊥ : V140) ∈ B ∧
      (∀ u ∈ B, uᶜ ∈ B) ∧ (∀ u ∈ B, ∀ v ∈ B, v140Sup u v ∈ B) := Iff.rfl

/-- Every side block `sideBlock x` belongs to `v140Components`. -/
theorem sideBlock_mem_v140Components (x : Side) : sideBlock x ∈ v140Components :=
  ⟨x, Set.Subset.rfl, v140Bot_mem_sideBlock x,
    fun _ hu ↦ v140Compl_mem_sideBlock hu, fun _ hu _ hv ↦ v140Sup_mem_sideBlock hu hv⟩

/-- Every component `B ∈ v140Components` contains `⊤`. -/
theorem v140Top_mem_of_mem_v140Components {B : Set V140} (hB : B ∈ v140Components) :
    (⊤ : V140) ∈ B := by
  obtain ⟨_, _, hbot, hcompl, _⟩ := mem_v140Components_iff.mp hB
  exact v140Compl_bot ▸ hcompl ⊥ hbot

/-- Every component `B ∈ v140Components` is closed under `v140Inf`. -/
theorem v140Inf_mem_of_mem_v140Components {B : Set V140} (hB : B ∈ v140Components)
    {u v : V140} (hu : u ∈ B) (hv : v ∈ B) : v140Inf u v ∈ B := by
  obtain ⟨x, hBx, _, hcompl, hsup⟩ := mem_v140Components_iff.mp hB
  rw [v140Inf_eq_compl_sup_compl (hBx hu) (hBx hv)]
  exact hcompl _ (hsup _ (hcompl _ hu) _ (hcompl _ hv))

/-- A set `B : Set V140` belongs to `v140Components` iff it is the ambient image of a
`BooleanSubalgebra` of some side block `sideBlock x`. -/
theorem mem_v140Components_iff_exists_booleanSubalgebra (B : Set V140) :
    B ∈ v140Components ↔
      ∃ x : Side, ∃ S : @BooleanSubalgebra (sideBlock x) (sideBlockBooleanAlgebra x),
        Subtype.val '' (S : Set (sideBlock x)) = B := by
  constructor
  · intro hB
    obtain ⟨x, hBx, hbot, hcompl, hsup⟩ := mem_v140Components_iff.mp hB
    let _ := sideBlockBooleanAlgebra x
    let S : BooleanSubalgebra (sideBlock x) :=
      { carrier := {u : sideBlock x | u.1 ∈ B}
        supClosed' := fun _ hu _ hv ↦ hsup _ hu _ hv
        infClosed' := fun _ hu _ hv ↦ v140Inf_mem_of_mem_v140Components hB hu hv
        bot_mem' := hbot
        compl_mem' := fun {_} hu ↦ hcompl _ hu }
    refine ⟨x, S, Set.ext fun u ↦ ?_⟩
    simp only [Set.mem_image, SetLike.mem_coe]
    exact ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ hv, fun hu ↦ ⟨⟨u, hBx hu⟩, hu, rfl⟩⟩
  · rintro ⟨x, S, rfl⟩
    let _ := sideBlockBooleanAlgebra x
    refine mem_v140Components_iff.mpr
      ⟨x, fun _ ⟨v, _, hv⟩ ↦ hv ▸ v.2, ⟨⊥, S.bot_mem, sideBlock_coe_bot x⟩, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨uᶜ, S.compl_mem hu, sideBlock_coe_compl x u⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      exact ⟨u ⊔ v, S.sup_mem hu hv, sideBlock_coe_sup x u v⟩

/-- Local `BooleanAlgebra` structure on each component `B ∈ v140Components`, obtained by embedding
`B` into an ambient side block `sideBlock x`. -/
@[expose, instance_reducible]
noncomputable def v140BoolAlg (B : Set V140) (hB : B ∈ v140Components) : BooleanAlgebra B :=
  let hB' := mem_v140Components_iff.mp hB
  let x := hB'.choose
  let hBx : B ⊆ sideBlock x := hB'.choose_spec.1
  let hbot : (⊥ : V140) ∈ B := hB'.choose_spec.2.1
  let htop : (⊤ : V140) ∈ B := v140Top_mem_of_mem_v140Components hB
  let hcompl : ∀ u ∈ B, uᶜ ∈ B := hB'.choose_spec.2.2.1
  let hsup : ∀ u ∈ B, ∀ v ∈ B, v140Sup u v ∈ B := hB'.choose_spec.2.2.2
  let hinf : ∀ u ∈ B, ∀ v ∈ B, v140Inf u v ∈ B :=
    fun _ hu _ hv ↦ v140Inf_mem_of_mem_v140Components hB hu hv
  let _ := sideBlockBooleanAlgebra x
  let _ : Max B := ⟨fun u v ↦ ⟨v140Sup u.1 v.1, hsup u.1 u.2 v.1 v.2⟩⟩
  let _ : Min B := ⟨fun u v ↦ ⟨v140Inf u.1 v.1, hinf u.1 u.2 v.1 v.2⟩⟩
  let _ : Top B := ⟨⟨⊤, htop⟩⟩
  let _ : Bot B := ⟨⟨⊥, hbot⟩⟩
  let _ : Compl B := ⟨fun u ↦ ⟨u.1ᶜ, hcompl u.1 u.2⟩⟩
  let _ : SDiff B := ⟨fun u v ↦ ⟨v140Inf u.1 v.1ᶜ, hinf u.1 u.2 v.1ᶜ (hcompl v.1 v.2)⟩⟩
  let _ : HImp B := ⟨fun u v ↦ ⟨v140Sup v.1 u.1ᶜ, hsup v.1 v.2 u.1ᶜ (hcompl u.1 u.2)⟩⟩
  let f : B → sideBlock x := fun u ↦ ⟨u.1, hBx u.2⟩
  have hf : Function.Injective f :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : sideBlock x → V140) h)
  hf.booleanAlgebra f (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Every vertex of `V140` belongs to some component in `v140Components`. -/
theorem v140_mem_component (u : V140) : ∃ B ∈ v140Components, u ∈ B := by
  induction u using Quotient.ind with | _ w =>
  exact ⟨sideBlock w.2.choose, sideBlock_mem_v140Components w.2.choose, w, w.2.choose_spec, rfl⟩

/-- Binary intersection closure for `v140Components`. -/
theorem v140_comp_inter {B₁ B₂ : Set V140}
    (h₁ : B₁ ∈ v140Components) (h₂ : B₂ ∈ v140Components) : B₁ ∩ B₂ ∈ v140Components := by
  obtain ⟨x₁, hBx₁, hbot₁, hcompl₁, hsup₁⟩ := mem_v140Components_iff.mp h₁
  obtain ⟨_, _, hbot₂, hcompl₂, hsup₂⟩ := mem_v140Components_iff.mp h₂
  exact mem_v140Components_iff.mpr ⟨x₁, Set.inter_subset_left.trans hBx₁, ⟨hbot₁, hbot₂⟩,
    fun _ hu ↦ ⟨hcompl₁ _ hu.1, hcompl₂ _ hu.2⟩,
    fun _ hu _ hv ↦ ⟨hsup₁ _ hu.1 _ hv.1, hsup₂ _ hu.2 _ hv.2⟩⟩

/-- Every finite pairwise compatible subset of `V140` lies in a single component of
`v140Components`. -/
theorem v140_exists_comp_of_pw {s : Finset V140}
    (hs : ∀ u ∈ s, ∀ v ∈ s, ∃ B ∈ v140Components, u ∈ B ∧ v ∈ B) :
    ∃ B ∈ v140Components, (s : Set V140) ⊆ B := by
  obtain ⟨x, hx⟩ := exists_side_of_pairwise_compat_finset s fun u hu v hv ↦ by
    obtain ⟨B, hB, huB, hvB⟩ := hs u hu v hv
    obtain ⟨y, hBy, _, _, _⟩ := mem_v140Components_iff.mp hB
    exact (v140Compat_iff u v).mpr ⟨y, hBy huB, hBy hvB⟩
  exact ⟨sideBlock x, sideBlock_mem_v140Components x, fun u hu ↦ hx u hu⟩

/-- Comparable elements of `V140` lie in a common component of `v140Components`. -/
theorem v140_comp_of_le {u v : V140} (huv : u ≤ v) :
    ∃ B ∈ v140Components, u ∈ B ∧ v ∈ B := by
  rcases huv with ⟨x, wu, wv, hux, hvx, rfl, rfl, _⟩
  exact ⟨sideBlock x, sideBlock_mem_v140Components x, ⟨wu, hux, rfl⟩, ⟨wv, hvx, rfl⟩⟩

/-- Canonical `PartialBooleanAlgebra V140` instance with component family `v140Components`,
reusing the order, bounds, complement, and nontriviality instances from `V140Config`. -/
@[instance_reducible]
noncomputable scoped instance instPartialBooleanAlgebraV140 : PartialBooleanAlgebra V140 :=
  PartialBooleanAlgebra.ofOrderComponents Compl.compl v140Components v140BoolAlg v140_mem_component
    (fun hB ↦ (mem_v140Components_iff.mp hB).choose_spec.2.1)
    (fun hB ↦ v140Top_mem_of_mem_v140Components hB)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h₁ h₂ ↦ v140_comp_inter h₁ h₂)
    (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    (fun hs ↦ v140_exists_comp_of_pw hs) (fun huv ↦ v140_comp_of_le huv)

/-- Named partial Boolean algebra structure `v140PBA` on `V140`. -/
@[expose, instance_reducible]
noncomputable def v140PBA : PartialBooleanAlgebra V140 := instPartialBooleanAlgebraV140

/-- Order characterization on `V140`. -/
@[simp, grind =]
theorem v140PBA_le_iff (u v : V140) : u ≤ v ↔ v140Le u v := Iff.rfl

/-- Bottom element of `V140`. -/
@[simp, grind =]
theorem v140PBA_bot : (⊥ : V140) = v140Bot := rfl

/-- Top element of `V140`. -/
@[simp, grind =]
theorem v140PBA_top : (⊤ : V140) = v140Top := rfl

/-- Orthocomplement on `V140`. -/
@[simp, grind =]
theorem v140PBA_compl (u : V140) : uᶜ = v140Compl u := rfl

/-- Every side block `sideBlock x` belongs to `components`. -/
theorem sideBlock_mem_components (x : Side) : sideBlock x ∈ (components : Set (Set V140)) :=
  sideBlock_mem_v140Components x

/-- Compatibility in `V140` coincides with `v140Compat` (lying on a common side). -/
theorem v140PBA_compatible_iff (u v : V140) : Compatible u v ↔ v140Compat u v := by
  rw [compatible_iff, v140Compat_iff]
  refine ⟨fun ⟨B, ⟨x, hBx, _, _, _⟩, huB, hvB⟩ ↦ ⟨x, hBx huB, hBx hvB⟩,
    fun ⟨x, hux, hvx⟩ ↦ ⟨sideBlock x, sideBlock_mem_components x, hux, hvx⟩⟩

/-- Orthogonality in `V140` coincides with `v140Le u (v140Compl v)`. -/
theorem v140PBA_orthogonal_iff (u v : V140) : Orthogonal u v ↔ v140Le u (v140Compl v) :=
  orthogonal_iff

/-- Compatible join in `V140` coincides with `v140Sup`. -/
theorem v140PBA_sup_eq {u v : V140} (h : Compatible u v) : h.sup = v140Sup u v := by
  obtain ⟨B, hB, huB, hvB⟩ := compatible_iff.mp h
  rw [h.sup_eq_component_sup hB huB hvB]; rfl

/-- Compatible meet in `V140` coincides with `v140Inf`. -/
theorem v140PBA_inf_eq {u v : V140} (h : Compatible u v) : h.inf = v140Inf u v := by
  obtain ⟨B, hB, huB, hvB⟩ := compatible_iff.mp h
  rw [h.inf_eq_component_inf hB huB hvB]; rfl

/-- Boolean-algebra isomorphism on each side block `sideBlock x`: `sideOrderIso x` preserves the
order, bounds, orthocomplement, join, and meet between `{w : Finset Letter // w ⊆ sideSet x}` and
the Boolean component `sideBlock x`. -/
theorem sideOrderIso_isBooleanIso (x : Side) :
    let _ := instBooleanAlgebraSideSubset x
    let _ := boolAlg (sideBlock x) (sideBlock_mem_components x)
    (∀ u v, sideOrderIso x u ≤ sideOrderIso x v ↔ u ≤ v) ∧
      sideOrderIso x ⊥ = ⊥ ∧ sideOrderIso x ⊤ = ⊤ ∧
      (∀ u, sideOrderIso x uᶜ = (sideOrderIso x u)ᶜ) ∧
      (∀ u v, sideOrderIso x (u ⊔ v) = sideOrderIso x u ⊔ sideOrderIso x v) ∧
      (∀ u v, sideOrderIso x (u ⊓ v) = sideOrderIso x u ⊓ sideOrderIso x v) := by
  let _ := instBooleanAlgebraSideSubset x
  let _ := boolAlg (sideBlock x) (sideBlock_mem_components x)
  refine ⟨fun u v ↦ (coe_le_coe (sideBlock_mem_components x)).trans (sideMap_le_iff x u v),
    Subtype.ext (v140Bot_eq x), Subtype.ext (v140Top_eq x),
    fun u ↦ Subtype.ext (v140Compl_mk (w := ⟨u.1, x, u.2⟩) u.2).symm,
    fun u v ↦ Subtype.ext (v140Sup_eq_mk (u := ⟨u.1, x, u.2⟩) (v := ⟨v.1, x, v.2⟩) u.2 v.2).symm,
    fun u v ↦ Subtype.ext (v140Inf_eq_mk (u := ⟨u.1, x, u.2⟩) (v := ⟨v.1, x, v.2⟩) u.2 v.2).symm⟩

private theorem sideBlock_subset_sideBlock_iff {x y : Side} :
    sideBlock x ⊆ sideBlock y ↔ x = y := by
  refine ⟨fun hsub ↦ ?_, fun h ↦ h ▸ Set.Subset.rfl⟩
  by_contra hne
  have hmem := inter_block_card_mem hne
  have hfilter :
      (Finset.univ.filter fun v : V140 ↦ v ∈ sideBlock x ∧ v ∈ sideBlock y) =
        Finset.univ.filter fun v : V140 ↦ v ∈ sideBlock x := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hsub hx⟩⟩
  rw [hfilter, ← Fintype.card_subtype, sideBlock_card x] at hmem
  revert hmem; decide

/-- The map `x ↦ sideBlock x` from sides to side blocks is injective. -/
theorem sideBlock_injective : Function.Injective sideBlock := fun _ _ h ↦
  sideBlock_subset_sideBlock_iff.mp h.subset

/-- The maximal components of `V140` are precisely the 24 side blocks `sideBlock x`. -/
theorem v140_isMaximalComponent_iff (B : Set V140) :
    IsMaximalComponent V140 B ↔ ∃ x : Side, B = sideBlock x := by
  rw [isMaximalComponent_iff]
  constructor
  · rintro ⟨hB, hmax⟩
    obtain ⟨x, hBx, _, _, _⟩ := hB
    exact ⟨x, (hmax (sideBlock x) (sideBlock_mem_components x) hBx).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨sideBlock_mem_components x, fun B' hB' hsub ↦ ?_⟩
    obtain ⟨y, hBy, _, _, _⟩ := hB'
    have hxy : x = y := sideBlock_subset_sideBlock_iff.mp (hsub.trans hBy)
    exact Set.Subset.antisymm (hxy ▸ hBy) hsub

/-- `V140` has exactly 24 maximal Boolean components. -/
theorem v140_card_maximalComponents :
    ({B : Set V140 | IsMaximalComponent V140 B}).ncard = 24 := by
  have heq : {B : Set V140 | IsMaximalComponent V140 B} = Set.range sideBlock := by
    ext B
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    rw [v140_isMaximalComponent_iff]
    exact exists_congr fun _ ↦ eq_comm
  rw [heq, Set.ncard_range_of_injective sideBlock_injective, Nat.card_eq_fintype_card,
    side_fintype_card]

end V140PBAStructure

/-! ### 2. Four-Dimensionality, Atoms, and Frames of `V140` -/

section V140Dimension

/-- The singleton vertex `[[{a}]] ∈ V140` associated with a letter `a : Letter`. -/
def v140Atom (a : Letter) : V140 := ⟦singletonWord a⟧

/-- Definitional expansion of `v140Atom`. -/
theorem v140Atom_def (a : Letter) : v140Atom a = ⟦singletonWord a⟧ := by rfl

/-- Every singleton vertex `v140Atom a` has word size `1`. -/
@[simp, grind =]
theorem v140Size_v140Atom (a : Letter) : v140Size (v140Atom a) = 1 := by
  rw [v140Atom_def, v140Size_mk, singletonWord_val, Finset.card_singleton]

/-- Word-size complement law: `v140Size uᶜ = 4 - v140Size u`. -/
theorem v140Size_compl (u : V140) : v140Size uᶜ = 4 - v140Size u := by
  induction u using Quotient.ind with | _ w =>
  let x := w.2.choose
  have hwx : w.1 ⊆ sideSet x := w.2.choose_spec
  rw [v140PBA_compl, v140Compl_mk hwx, v140Size_mk, v140Size_mk]
  dsimp only
  rw [sideCompl_def, Finset.card_sdiff_of_subset hwx, side_card x]

/-- Order monotonicity of `v140Size`: `u ≤ v` implies `v140Size u ≤ v140Size v`. -/
theorem v140Size_mono {u v : V140} (h : u ≤ v) : v140Size u ≤ v140Size v := by
  rcases h with ⟨_, wu, wv, _, _, rfl, rfl, hsub⟩
  rw [v140Size_mk, v140Size_mk]
  exact Finset.card_le_card hsub

/-- Every vertex of `V140` has word size at most `4`. -/
theorem v140Size_le_four (u : V140) : v140Size u ≤ 4 := by
  induction u using Quotient.ind with | _ w =>
  rw [v140Size_mk]
  exact (Finset.card_le_card w.2.choose_spec).trans_eq (side_card w.2.choose)

/-- Distinct letters yield distinct singleton vertices in `V140`. -/
theorem v140Atom_injective : Function.Injective v140Atom := fun a b h ↦
  (cong_singleton_iff (singletonWord a) (singletonWord b) rfl rfl).mp (v140_mk_eq_iff.mp h)

/-- A singleton vertex `v140Atom a` belongs to `sideBlock x` iff `a ∈ sideSet x`. -/
theorem v140Atom_mem_sideBlock_iff (a : Letter) (x : Side) :
    v140Atom a ∈ sideBlock x ↔ a ∈ sideSet x := by
  constructor
  · rintro ⟨w, hwx, hw⟩
    have hcard : w.1.card = 1 := by
      have hs := congrArg v140Size hw
      simpa [v140Size_mk] using hs
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
    have hba : b = a :=
      (cong_singleton_iff w (singletonWord a) hb rfl).mp (v140_mk_eq_iff.mp hw)
    exact hwx (hb ▸ hba ▸ Finset.mem_singleton_self a)
  · intro hax
    exact ⟨⟨{a}, x, Finset.singleton_subset_iff.mpr hax⟩, Finset.singleton_subset_iff.mpr hax,
      v140_mk_eq_iff.mpr ((cong_singleton_iff _ (singletonWord a) rfl rfl).mpr rfl)⟩

/-- Every singleton vertex `v140Atom a` is an atom of `V140`. -/
theorem v140Atom_isAtom (a : Letter) : IsAtom (v140Atom a) := by
  rw [isAtom_pba_iff]
  refine ⟨fun hbot ↦ ?_, fun y hy ↦ ?_⟩
  · have hs := congrArg v140Size hbot
    rw [v140Size_v140Atom, v140PBA_bot, ← v140Bot_eq .L1, v140Size_mk] at hs
    simp at hs
  · rcases hy with ⟨x, wy, wa, hyx, _, rfl, hwa, hsub⟩
    have hcard_a : wa.1.card = 1 := by
      have hs := congrArg v140Size hwa
      simpa [v140Size_mk] using hs
    have hcard_y : wy.1.card ≤ 1 := (Finset.card_le_card hsub).trans_eq hcard_a
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_y with h0 | h1
    · left
      have hwy0 : wy = ⟨∅, x, Finset.empty_subset _⟩ := Subtype.ext (Finset.card_eq_zero.mp h0)
      rw [hwy0, v140PBA_bot]; exact v140Bot_eq x
    · right
      have hwy_eq : wy = wa := Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega))
      rw [hwy_eq, hwa]

private theorem v140Atom_le_mk_of_mem {w : Word} {a : Letter} (ha : a ∈ w.1) :
    v140Atom a ≤ ⟦w⟧ := by
  let x := w.2.choose
  have hwx : w.1 ⊆ sideSet x := w.2.choose_spec
  have hax : {a} ⊆ sideSet x := Finset.singleton_subset_iff.mpr (hwx ha)
  exact ⟨x, ⟨{a}, x, hax⟩, w, hax, hwx,
    v140_mk_eq_iff.mpr ((cong_singleton_iff _ (singletonWord a) rfl rfl).mpr rfl),
    rfl, Finset.singleton_subset_iff.mpr ha⟩

/-- The atoms of `V140` are precisely the 24 singleton vertices `v140Atom a`. -/
theorem v140_isAtom_iff (u : V140) : IsAtom u ↔ ∃ a : Letter, u = v140Atom a := by
  refine ⟨fun hu ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ v140Atom_isAtom a⟩
  induction u using Quotient.ind with | _ w =>
  have hne : w.1.Nonempty := by
    refine Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hu.ne_bot ?_
    have hweq : w = ⟨∅, w.2.choose, Finset.empty_subset _⟩ := Subtype.ext h0
    rw [hweq, v140PBA_bot]; exact v140Bot_eq w.2.choose
  obtain ⟨a, ha⟩ := hne
  have hle : v140Atom a ≤ ⟦w⟧ := v140Atom_le_mk_of_mem ha
  have heq : v140Atom a = ⟦w⟧ :=
    (hu.le_iff_eq (v140Atom_isAtom a).ne_bot).mp hle
  exact ⟨a, heq.symm⟩

/-- `V140` has exactly 24 atoms. -/
theorem v140_card_atoms : ({u : V140 | IsAtom u}).ncard = 24 := by
  have heq : {u : V140 | IsAtom u} = Set.range v140Atom := by
    ext u; simp [v140_isAtom_iff, eq_comm]
  rw [heq, Set.ncard_range_of_injective v140Atom_injective, Nat.card_eq_fintype_card, letter_card]

/-- `V140` is an atomic partial Boolean algebra. -/
theorem v140_isAtomicPBA : IsAtomicPBA V140 := by
  rw [isAtomicPBA_iff]
  intro u hu
  induction u using Quotient.ind with | _ w =>
  have hne : w.1.Nonempty := by
    refine Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hu ?_
    have hweq : w = ⟨∅, w.2.choose, Finset.empty_subset _⟩ := Subtype.ext h0
    rw [hweq, v140PBA_bot]; exact v140Bot_eq w.2.choose
  obtain ⟨a, ha⟩ := hne
  exact ⟨v140Atom a, v140Atom_isAtom a, v140Atom_le_mk_of_mem ha⟩

/-- Two singleton atoms `v140Atom a` and `v140Atom b` are orthogonal iff `a ≠ b` and `a, b` lie
on a common side. -/
theorem v140_orthogonal_atoms_iff (a b : Letter) :
    Orthogonal (v140Atom a) (v140Atom b) ↔ a ≠ b ∧ ∃ x : Side, a ∈ sideSet x ∧ b ∈ sideSet x := by
  constructor
  · intro horth
    have hne : a ≠ b := by
      rintro rfl
      exact (v140Atom_isAtom a).ne_bot (orthogonal_self_iff.mp horth)
    obtain ⟨x, hax, hbx⟩ := (v140Compat_iff _ _).mp
      ((v140PBA_compatible_iff _ _).mp horth.compatible)
    exact ⟨hne, x, (v140Atom_mem_sideBlock_iff a x).mp hax,
      (v140Atom_mem_sideBlock_iff b x).mp hbx⟩
  · rintro ⟨hne, x, hax, hbx⟩
    rw [v140PBA_orthogonal_iff]
    have hax' : {a} ⊆ sideSet x := Finset.singleton_subset_iff.mpr hax
    have hbx' : {b} ⊆ sideSet x := Finset.singleton_subset_iff.mpr hbx
    have ha_eq : (⟦⟨{a}, x, hax'⟩⟧ : V140) = v140Atom a :=
      v140_mk_eq_iff.mpr ((cong_singleton_iff _ (singletonWord a) rfl rfl).mpr rfl)
    have hb_eq : (⟦⟨{b}, x, hbx'⟩⟧ : V140) = v140Atom b :=
      v140_mk_eq_iff.mpr ((cong_singleton_iff _ (singletonWord b) rfl rfl).mpr rfl)
    refine ⟨x, ⟨{a}, x, hax'⟩, ⟨sideCompl x {b}, x, Finset.sdiff_subset⟩,
      hax', Finset.sdiff_subset, ha_eq, ?_, ?_⟩
    · rw [← hb_eq, v140Compl_mk hbx']
    · dsimp only
      rw [sideCompl_def, Finset.singleton_subset_iff, Finset.mem_sdiff]
      exact ⟨hax, Finset.notMem_singleton.mpr hne⟩

/-- The four-element frame `F_x = {[[{a}]] : a ∈ sideSet x}` associated with a side `x : Side`. -/
def v140Frame (x : Side) : Set V140 := v140Atom '' (sideSet x : Set Letter)

/-- Definitional expansion of `v140Frame`. -/
theorem v140Frame_def (x : Side) : v140Frame x = v140Atom '' (sideSet x : Set Letter) := by rfl

/-- Membership characterization of `v140Frame`. -/
@[simp, grind =]
theorem mem_v140Frame_iff {x : Side} {u : V140} :
    u ∈ v140Frame x ↔ ∃ a ∈ sideSet x, v140Atom a = u := by
  simp [v140Frame_def]

/-- A singleton atom `v140Atom a` belongs to `v140Frame x` iff `a ∈ sideSet x`. -/
theorem v140Atom_mem_v140Frame_iff (x : Side) (a : Letter) :
    v140Atom a ∈ v140Frame x ↔ a ∈ sideSet x := by
  simp [v140Atom_injective.eq_iff]

/-- Every `v140Frame x` is finite of cardinality `4`. -/
theorem v140Frame_ncard (x : Side) : (v140Frame x).ncard = 4 := by
  rw [v140Frame_def, Set.ncard_image_of_injective _ v140Atom_injective, Set.ncard_coe_finset,
    side_card x]

private theorem sideSet_injective : Function.Injective sideSet := fun x y hxy ↦ by
  by_contra hne
  have hmem := card_inter_sides_mem hne
  rw [hxy, Finset.inter_self, side_card y] at hmem
  revert hmem; decide

/-- The map `x ↦ v140Frame x` from sides to frames is injective. -/
theorem v140Frame_injective : Function.Injective v140Frame := fun x y hxy ↦ by
  apply sideSet_injective
  ext a
  rw [← v140Atom_mem_v140Frame_iff x a, ← v140Atom_mem_v140Frame_iff y a, hxy]

/-- The Boolean atoms of the side block `sideBlock x` are precisely `v140Frame x`. -/
theorem v140_componentAtoms_sideBlock (x : Side) :
    ComponentAtoms V140 (sideBlock x) (sideBlock_mem_components x) = v140Frame x := by
  ext u
  rw [mem_componentAtoms_iff, mem_v140Frame_iff]
  let hB := sideBlock_mem_components x
  let inst := boolAlg (sideBlock x) hB
  constructor
  · rintro ⟨huB, huAt⟩
    obtain ⟨w, hwx, rfl⟩ := huB
    have hne_bot : (⟦w⟧ : V140) ≠ ⊥ := fun h ↦
      huAt.ne_bot (Subtype.ext (h.trans (coe_bot hB).symm))
    have hne : w.1.Nonempty := by
      refine Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hne_bot ?_
      have hweq : w = ⟨∅, x, Finset.empty_subset _⟩ := Subtype.ext h0
      rw [hweq, v140PBA_bot]; exact v140Bot_eq x
    obtain ⟨a, haw⟩ := hne
    have hax : a ∈ sideSet x := hwx haw
    have haB : v140Atom a ∈ sideBlock x := (v140Atom_mem_sideBlock_iff a x).mpr hax
    have ha_ne : (⟨v140Atom a, haB⟩ : sideBlock x) ≠ @Bot.bot (sideBlock x) inst.toBot :=
      fun h ↦ (v140Atom_isAtom a).ne_bot ((congrArg Subtype.val h).trans (coe_bot hB))
    have hle : @LE.le (sideBlock x) inst.toLE ⟨v140Atom a, haB⟩ ⟨⟦w⟧, ⟨w, hwx, rfl⟩⟩ :=
      (coe_le_coe hB).mpr (v140Atom_le_mk_of_mem haw)
    have heq : (⟨v140Atom a, haB⟩ : sideBlock x) = ⟨⟦w⟧, ⟨w, hwx, rfl⟩⟩ := by
      let _ := inst; exact (huAt.le_iff_eq ha_ne).mp hle
    exact ⟨a, hax, congrArg Subtype.val heq⟩
  · rintro ⟨a, hax, rfl⟩
    have haB : v140Atom a ∈ sideBlock x := (v140Atom_mem_sideBlock_iff a x).mpr hax
    refine ⟨haB, ?_⟩
    let _ := inst
    refine ⟨fun h ↦ (v140Atom_isAtom a).ne_bot ((congrArg Subtype.val h).trans (coe_bot hB)),
      fun b hba ↦ Subtype.ext ((coe_bot hB).symm ▸
        (v140Atom_isAtom a).2 b.1 ((coe_lt_coe hB).mp hba))⟩

private theorem v140Frame_isFrame (x : Side) : IsFrame V140 (v140Frame x) := by
  rw [isFrame_iff_not_exists_atom]
  refine ⟨?_, ?_, ?_⟩
  · rintro u hu
    obtain ⟨a, _, rfl⟩ := mem_v140Frame_iff.mp hu
    exact v140Atom_isAtom a
  · rintro u hu v hv huv
    obtain ⟨a, hax, rfl⟩ := mem_v140Frame_iff.mp hu
    obtain ⟨b, hbx, rfl⟩ := mem_v140Frame_iff.mp hv
    exact (v140_orthogonal_atoms_iff a b).mpr ⟨fun hab ↦ huv (hab ▸ rfl), x, hax, hbx⟩
  · rintro ⟨u, huAt, huNot, huOrth⟩
    have hpw : ∀ p ∈ insert u (v140Frame x), ∀ q ∈ insert u (v140Frame x), v140Compat p q := by
      intro p hp q hq
      rw [← v140PBA_compatible_iff]
      rcases Set.mem_insert_iff.mp hp with rfl | hpF <;>
        rcases Set.mem_insert_iff.mp hq with rfl | hqF
      · exact Compatible.refl _
      · exact (huOrth q hqF).compatible
      · exact (huOrth p hpF).symm.compatible
      · obtain ⟨a, hax, rfl⟩ := mem_v140Frame_iff.mp hpF
        obtain ⟨b, hbx, rfl⟩ := mem_v140Frame_iff.mp hqF
        exact (v140PBA_compatible_iff _ _).mpr ((v140Compat_iff _ _).mpr
          ⟨x, (v140Atom_mem_sideBlock_iff a x).mpr hax,
            (v140Atom_mem_sideBlock_iff b x).mpr hbx⟩)
    obtain ⟨y, hy⟩ := exists_side_of_pairwise_compat (insert u (v140Frame x)) hpw
    have hsub : sideSet x ⊆ sideSet y := fun a hax ↦
      (v140Atom_mem_sideBlock_iff a y).mp
        (hy (Set.mem_insert_of_mem u ((v140Atom_mem_v140Frame_iff x a).mpr hax)))
    have hxy : x = y := sideSet_injective
      (Finset.eq_of_subset_of_card_le hsub (by rw [side_card x, side_card y]))
    obtain ⟨c, rfl⟩ := (v140_isAtom_iff u).mp huAt
    have hcx : c ∈ sideSet x :=
      (v140Atom_mem_sideBlock_iff c x).mp (hxy ▸ hy (Set.mem_insert _ _))
    exact huNot ((v140Atom_mem_v140Frame_iff x c).mpr hcx)

/-- The frames of `V140` are precisely the 24 four-element sets `v140Frame x`. -/
theorem v140_isFrame_iff (E : Set V140) : IsFrame V140 E ↔ ∃ x : Side, E = v140Frame x := by
  refine ⟨fun hE ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ v140Frame_isFrame x⟩
  have hpw : ∀ u ∈ E, ∀ v ∈ E, v140Compat u v := fun u hu v hv ↦ by
    rw [← v140PBA_compatible_iff]
    by_cases huv : u = v
    · exact huv ▸ Compatible.refl u
    · exact (hE.orthogonal hu hv huv).compatible
  obtain ⟨x, hx⟩ := exists_side_of_pairwise_compat E hpw
  have hsub : E ⊆ v140Frame x := fun u hu ↦ by
    obtain ⟨a, rfl⟩ := (v140_isAtom_iff u).mp (hE.isAtom hu)
    exact (v140Atom_mem_v140Frame_iff x a).mpr ((v140Atom_mem_sideBlock_iff a x).mp (hx hu))
  have hFx := v140Frame_isFrame x
  exact ⟨x, ((isFrame_iff.mp hE).2.2 (v140Frame x) (isFrame_iff.mp hFx).1
    (isFrame_iff.mp hFx).2.1 hsub).symm⟩

/-- `V140` has exactly 24 frames. -/
theorem v140_card_frames : ({E : Set V140 | IsFrame V140 E}).ncard = 24 := by
  have heq : {E : Set V140 | IsFrame V140 E} = Set.range v140Frame := by
    ext E
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    rw [v140_isFrame_iff]
    exact exists_congr fun _ ↦ eq_comm
  rw [heq, Set.ncard_range_of_injective v140Frame_injective, Nat.card_eq_fintype_card,
    side_fintype_card]

/-- `V140` is a 4-dimensional partial Boolean algebra. -/
theorem v140_isNDimPBA : IsNDimPBA V140 4 where
  atomic := v140_isAtomicPBA
  subset_frame S hSat hSorth := by
    have hpw : ∀ u ∈ S, ∀ v ∈ S, v140Compat u v := fun u hu v hv ↦ by
      rw [← v140PBA_compatible_iff]
      by_cases huv : u = v
      · exact huv ▸ Compatible.refl u
      · exact (hSorth hu hv huv).compatible
    obtain ⟨x, hx⟩ := exists_side_of_pairwise_compat S hpw
    refine ⟨v140Frame x, v140Frame_isFrame x, fun u hu ↦ ?_⟩
    obtain ⟨a, rfl⟩ := (v140_isAtom_iff u).mp (hSat u hu)
    exact (v140Atom_mem_v140Frame_iff x a).mpr ((v140Atom_mem_sideBlock_iff a x).mp (hx hu))
  frame_ncard E hE := by
    obtain ⟨x, rfl⟩ := (v140_isFrame_iff E).mp hE
    exact ⟨Set.toFinite _, v140Frame_ncard x⟩
  exists_unique_component E hE := by
    obtain ⟨x, rfl⟩ := (v140_isFrame_iff E).mp hE
    refine ⟨sideBlock x, ⟨(v140_isMaximalComponent_iff _).mpr ⟨x, rfl⟩,
      sideBlock_mem_components x, v140_componentAtoms_sideBlock x⟩, ?_⟩
    rintro B ⟨hBmax, hB, hBat⟩
    obtain ⟨y, rfl⟩ := (v140_isMaximalComponent_iff B).mp hBmax
    have hfy : v140Frame y = v140Frame x := (v140_componentAtoms_sideBlock y).symm.trans hBat
    rw [v140Frame_injective hfy]
  exists_frame_mem u := by
    obtain ⟨B, ⟨x, hBx, _, _, _⟩, huB⟩ := v140_mem_component u
    exact ⟨v140Frame x, v140Frame_isFrame x, sideBlock x,
      (v140_isMaximalComponent_iff _).mpr ⟨x, rfl⟩,
      ⟨sideBlock_mem_components x, v140_componentAtoms_sideBlock x⟩, hBx huB⟩
  component_subset_frame B hB := by
    obtain ⟨x, hBx, _, _, _⟩ := hB
    exact ⟨v140Frame x, v140Frame_isFrame x, sideBlock x,
      (v140_isMaximalComponent_iff _).mpr ⟨x, rfl⟩,
      ⟨sideBlock_mem_components x, v140_componentAtoms_sideBlock x⟩, hBx⟩

/-- `V140` is a nontrivial 4-dimensional partial Boolean algebra. -/
theorem v140_isNontrivialNDim : IsNontrivialNDim V140 4 :=
  isNontrivialNDim_iff.mpr
    ⟨v140_isNDimPBA, v140Frame .L1, v140Frame .L2, v140Frame_isFrame .L1, v140Frame_isFrame .L2,
      fun h ↦ by cases v140Frame_injective h⟩

end V140Dimension

/-! ### 3. Parity Obstruction, Intrinsic Macroscopic Uncertainty, and Models -/

section ParityAndUncertainty

/-- Parity obstruction: `V140` does not have the Kochen–Specker property. -/
theorem v140_not_hasKSProperty : ¬ HasKSProperty V140 := by
  intro hKS
  obtain ⟨f, hf⟩ := hasKSProperty_iff.mp hKS
  let val : Letter → ℕ := fun a ↦ if f ⟨v140Atom a, v140Atom_isAtom a⟩ = true then 1 else 0
  have hside (x : Side) : ∑ a ∈ sideSet x, val a = 1 := by
    obtain ⟨u₀, ⟨hu₀F, hfu₀⟩, huniq⟩ := (isKSFunction_iff.mp hf) (v140Frame x) (v140Frame_isFrame x)
    obtain ⟨a₀, ha₀x, hu₀eq⟩ := mem_v140Frame_iff.mp hu₀F
    have hval_eq : ∀ a ∈ sideSet x, val a = if a = a₀ then 1 else 0 := fun a hax ↦ by
      by_cases haa : a = a₀
      · subst haa
        have hsub : (⟨v140Atom a, v140Atom_isAtom a⟩ : {u : V140 // IsAtom u}) = u₀ :=
          Subtype.ext hu₀eq
        simp [val, hsub, hfu₀]
      · have hnot : f ⟨v140Atom a, v140Atom_isAtom a⟩ ≠ true := fun hfa ↦ by
          have heq := huniq ⟨v140Atom a, v140Atom_isAtom a⟩
            ⟨(v140Atom_mem_v140Frame_iff x a).mpr hax, hfa⟩
          exact haa (v140Atom_injective ((congrArg Subtype.val heq).trans hu₀eq.symm))
        simp [val, haa, hnot]
    rw [Finset.sum_congr rfl hval_eq, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd ha₀x h]
  have hlhs : ∑ x ∈ topLoops, ∑ a ∈ sideSet x, val a = 9 := by
    rw [Finset.sum_congr rfl fun x _ ↦ hside x, Finset.sum_const, smul_eq_mul, mul_one,
      topLoops_card]
  have hswap :
      ∑ x ∈ topLoops, ∑ a ∈ sideSet x, val a = 2 * ∑ a ∈ firstEighteen, val a := by
    calc
      ∑ x ∈ topLoops, ∑ a ∈ sideSet x, val a
          = ∑ x ∈ topLoops, ∑ a : Letter, if a ∈ sideSet x then val a else 0 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            symm
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ a : Letter, ∑ x ∈ topLoops, if a ∈ sideSet x then val a else 0 := Finset.sum_comm
      _ = ∑ a : Letter, (topLoops.filter fun x : Side ↦ a ∈ sideSet x).card * val a := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ = ∑ a : Letter, (if a ∈ firstEighteen then 2 else 0) * val a := by
            refine Finset.sum_congr rfl fun a _ ↦ by rw [card_topLoops_containing a]
      _ = ∑ a : Letter, if a ∈ firstEighteen then 2 * val a else 0 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            split_ifs <;> simp
      _ = ∑ a ∈ firstEighteen, 2 * val a := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = 2 * ∑ a ∈ firstEighteen, val a := (Finset.mul_sum _ _ _).symm
  omega

/-- Intrinsic macroscopic uncertainty for any surjective language `g : U → V140`: the induced
theory `inducedTheory g` is consistent with core isomorphic to `V140`, has no dispersion-free
model, `V140` admits no two-valued homomorphism, and in every model some observable fails to be
sharp. -/
theorem v140_macroscopic_uncertainty_of_surjective {U : Type*} {g : U → V140}
    (hg : Function.Surjective g) :
    Consistent (inducedTheory g) ∧
      Nonempty (@PartialBooleanAlgebraIso (Core (isTheory_inducedTheory hg)) V140
        (corePBA hg) _) ∧
      (¬ ∃ M : Set U, IsDispersionFree V140 g M) ∧
      IsEmpty (TwoValuedHom V140) ∧
      (∀ M : Set U, IsModel M (inducedTheory g) →
        ∃ P : Observable V140, ¬ (modelPointerSet g M P).ncard = 1) := by
  have htfae := tfae_ksProperty_dispersionFree_twoValuedHom v140_isNontrivialNDim hg
  have hnoDF : ¬ ∃ M : Set U, IsDispersionFree V140 g M :=
    fun h ↦ v140_not_hasKSProperty ((htfae.out 2 1).mp h)
  have hnoHom : IsEmpty (TwoValuedHom V140) :=
    not_nonempty_iff.mp fun h ↦ v140_not_hasKSProperty ((htfae.out 3 1).mp h)
  refine ⟨consistent_inducedTheory hg, ⟨coreIso hg⟩, hnoDF, hnoHom, fun M hM ↦ ?_⟩
  by_contra hno
  push Not at hno
  exact v140_not_hasKSProperty (hasKSProperty_of_forall_sharp v140_isNontrivialNDim hg hM hno)

/-- Intrinsic-language (`gHat`) form of macroscopic uncertainty on `V140`: in every model `M` of
`inducedTheory gHat`, some observable `P` is not sharp, meaning either `P` is non-actualizable
in `M` or `1 ≤ uncertainty M P`. -/
theorem v140_macroscopic_uncertainty_gHat :
    let hg := gHat_surjective v140_isNDimPBA
    Consistent (inducedTheory (gHat (V := V140))) ∧
      Nonempty (@PartialBooleanAlgebraIso (Core (isTheory_inducedTheory hg)) V140
        (corePBA hg) _) ∧
      (¬ ∃ M : Set (IntrinsicFormula V140), IsDispersionFree V140 (gHat (V := V140)) M) ∧
      IsEmpty (TwoValuedHom V140) ∧
      (∀ M : Set (IntrinsicFormula V140), IsModel M (inducedTheory (gHat (V := V140))) →
        ∃ P : Observable V140, ¬ IsSharp M P ∧ (¬ IsActualizable M P ∨ 1 ≤ uncertainty M P)) := by
  have hg := gHat_surjective v140_isNDimPBA
  obtain ⟨hcon, hiso, hnoDF, hnoHom, hnotSharp⟩ := v140_macroscopic_uncertainty_of_surjective hg
  refine ⟨hcon, hiso, hnoDF, hnoHom, fun M hM ↦ ?_⟩
  obtain ⟨P, hP⟩ := hnotSharp M hM
  rw [modelPointerSet_gHat_eq_pointerSet hM P] at hP
  have hns : ¬ IsSharp M P := by rwa [isSharp_iff]
  refine ⟨P, hns, ?_⟩
  rw [isSharp_iff_isActualizable_and_uncertainty_eq_zero v140_isAtomicPBA hM P] at hns
  by_cases hact : IsActualizable M P
  · right
    have hne0 : uncertainty M P ≠ 0 := fun h0 ↦ hns ⟨hact, h0⟩
    omega
  · exact Or.inl hact

/-- Existential headline of macroscopic uncertainty: there exists a language `(U, g)` with
consistent induced theory whose core is `V140`, admitting no dispersion-free model, no two-valued
homomorphism on `V140`, and failing to make all observables sharp in every model. -/
theorem v140_macroscopic_uncertainty :
    ∃ (U : Type) (g : U → V140) (hg : Function.Surjective g),
      Consistent (inducedTheory g) ∧
      Nonempty (@PartialBooleanAlgebraIso (Core (isTheory_inducedTheory hg)) V140
        (corePBA hg) _) ∧
      (¬ ∃ M : Set U, IsDispersionFree V140 g M) ∧
      IsEmpty (TwoValuedHom V140) ∧
      (∀ M : Set U, IsModel M (inducedTheory g) →
        ∃ P : Observable V140, ¬ (modelPointerSet g M P).ncard = 1) :=
  ⟨V140, id, Function.surjective_id,
    v140_macroscopic_uncertainty_of_surjective Function.surjective_id⟩

/-- The upward-closed cluster `threeFourModel ⊆ V140` consisting of all vertices represented by
3-letter and 4-letter words. -/
def threeFourModel : Set V140 := {v : V140 | v140Size v = 3 ∨ v140Size v = 4}

/-- Definitional expansion of `threeFourModel`. -/
theorem threeFourModel_def :
    threeFourModel = {v : V140 | v140Size v = 3 ∨ v140Size v = 4} := by rfl

/-- Membership characterization of `threeFourModel`. -/
@[simp, grind =]
theorem mem_threeFourModel_iff {v : V140} :
    v ∈ threeFourModel ↔ v140Size v = 3 ∨ v140Size v = 4 := Iff.rfl

/-- Representative characterization of `threeFourModel`: `v ∈ threeFourModel` iff `v` is
represented by a 3-letter or 4-letter word. -/
theorem mem_threeFourModel_iff_exists_word (v : V140) :
    v ∈ threeFourModel ↔ ∃ w : Word, ⟦w⟧ = v ∧ (w.1.card = 3 ∨ w.1.card = 4) := by
  rw [mem_threeFourModel_iff]
  constructor
  · intro hv
    induction v using Quotient.ind with | _ w =>
    exact ⟨w, rfl, by simpa [v140Size_mk] using hv⟩
  · rintro ⟨w, rfl, hw⟩
    simpa [v140Size_mk] using hw

/-- `threeFourModel` is a cluster for `id : V140 → V140`. -/
theorem threeFourModel_isCluster : IsCluster (id : V140 → V140) threeFourModel := by
  rw [isCluster_iff]
  have htop4 : v140Size (⊤ : V140) = 4 := by
    rw [v140PBA_top, ← v140Top_eq .L1, v140Size_mk, fullWord_val, side_card]
  refine ⟨⟨⊤, Or.inr htop4⟩, fun u hu v hv horth ↦ ?_⟩
  have hle : v140Size u ≤ v140Size vᶜ := v140Size_mono (orthogonal_iff.mp horth)
  rw [v140Size_compl] at hle
  rcases mem_threeFourModel_iff.mp hu with hu3 | hu4 <;>
    rcases mem_threeFourModel_iff.mp hv with hv3 | hv4 <;> omega

/-- `threeFourModel` is upward closed under the partial order on `V140`. -/
theorem clusterStar_threeFourModel :
    clusterStar (id : V140 → V140) threeFourModel = threeFourModel := by
  refine Set.Subset.antisymm (fun v hv ↦ ?_) (subset_clusterStar id threeFourModel)
  obtain ⟨u, hu, huv⟩ := mem_clusterStar_iff.mp hv
  have hle : v140Size u ≤ v140Size v := v140Size_mono huv
  have h4 : v140Size v ≤ 4 := v140Size_le_four v
  rw [mem_threeFourModel_iff] at hu ⊢
  omega

/-- `threeFourModel` is a model of `inducedTheory (id : V140 → V140)`. -/
theorem threeFourModel_isModel : IsModel threeFourModel (inducedTheory (id : V140 → V140)) :=
  clusterStar_threeFourModel ▸ threeFourModel_isCluster.isModel_clusterStar

/-- In `threeFourModel`, every finite-spectrum observable on `V140` has empty pointer set. -/
theorem modelPointerSet_threeFourModel_eq_empty (P : Observable V140) :
    modelPointerSet (id : V140 → V140) threeFourModel P = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun r hr ↦ ?_
  have hrspec : r ∈ P.spec := Finset.mem_coe.mp
    (modelPointerSet_subset_spec v140_isAtomicPBA Function.surjective_id
      threeFourModel_isModel P hr)
  let a : P.frame := P.atom_of_eig hrspec
  have haAt : IsAtom (a : V140) := P.isFrame.isAtom (Finset.mem_coe.mpr a.2)
  obtain ⟨l, hl⟩ := (v140_isAtom_iff (a : V140)).mp haAt
  have hcmem : (a : V140)ᶜ ∈ threeFourModel := by
    rw [mem_threeFourModel_iff, v140Size_compl, hl, v140Size_v140Atom]
    exact Or.inl rfl
  have happly : P.apply ({P.eig a}ᶜ) = (a : V140)ᶜ := by
    rw [P.apply_compl v140_isAtomicPBA, P.apply_singleton_eig a]
  have hr_not : r ∈ ({P.eig a}ᶜ : Set ℝ) :=
    ((mem_modelPointerSet_iff.mp hr) ({P.eig a}ᶜ) (MeasurableSet.singleton _).compl
      ⟨(a : V140)ᶜ, hcmem, happly.symm⟩).1
  exact hr_not (Set.mem_singleton_iff.mpr (P.eig_atom hrspec).symm)

/-- Intrinsic-language pullback of `threeFourModel` along `gHat : IntrinsicFormula V140 → V140`. -/
def threeFourModelIntrinsic : Set (IntrinsicFormula V140) :=
  {φ : IntrinsicFormula V140 | gHat φ ∈ threeFourModel}

/-- Definitional expansion of `threeFourModelIntrinsic`. -/
theorem threeFourModelIntrinsic_def :
    threeFourModelIntrinsic = {φ : IntrinsicFormula V140 | gHat φ ∈ threeFourModel} := by rfl

/-- Membership characterization of `threeFourModelIntrinsic`. -/
@[simp, grind =]
theorem mem_threeFourModelIntrinsic_iff {φ : IntrinsicFormula V140} :
    φ ∈ threeFourModelIntrinsic ↔ gHat φ ∈ threeFourModel := Iff.rfl

/-- `threeFourModelIntrinsic` is a model of `inducedTheory (gHat (V := V140))`. -/
theorem threeFourModelIntrinsic_isModel :
    IsModel threeFourModelIntrinsic (inducedTheory (gHat (V := V140))) := by
  have hg := gHat_surjective v140_isNDimPBA
  have hcl : IsCluster (gHat (V := V140)) threeFourModelIntrinsic := by
    rw [isCluster_iff]
    obtain ⟨φ₀, hφ₀⟩ := hg ⊤
    have htop4 : v140Size (⊤ : V140) = 4 := by
      rw [v140PBA_top, ← v140Top_eq .L1, v140Size_mk, fullWord_val, side_card]
    refine ⟨⟨φ₀, by rw [mem_threeFourModelIntrinsic_iff, hφ₀]; exact Or.inr htop4⟩,
      fun φ hφ ψ hψ horth ↦ ?_⟩
    exact (isCluster_iff.mp threeFourModel_isCluster).2 (gHat φ) hφ (gHat ψ) hψ horth
  have hstar : clusterStar (gHat (V := V140)) threeFourModelIntrinsic =
      threeFourModelIntrinsic := by
    refine Set.Subset.antisymm (fun ψ hψ ↦ ?_) (subset_clusterStar _ _)
    obtain ⟨φ, hφ, hle⟩ := mem_clusterStar_iff.mp hψ
    have hmem : gHat ψ ∈ clusterStar (id : V140 → V140) threeFourModel :=
      mem_clusterStar_iff.mpr ⟨gHat φ, hφ, hle⟩
    rwa [clusterStar_threeFourModel] at hmem
  exact hstar ▸ hcl.isModel_clusterStar

/-- In `threeFourModelIntrinsic`, every finite-spectrum observable on `V140` has empty pointer
set and is therefore non-actualizable. -/
theorem pointerSet_threeFourModelIntrinsic_eq_empty (P : Observable V140) :
    pointerSet threeFourModelIntrinsic P = ∅ ∧ ¬ IsActualizable threeFourModelIntrinsic P := by
  have hemp : pointerSet threeFourModelIntrinsic P = ∅ := by
    rw [← modelPointerSet_gHat_eq_pointerSet threeFourModelIntrinsic_isModel P]
    have heq : modelPointerSet (gHat (V := V140)) threeFourModelIntrinsic P =
        modelPointerSet (id : V140 → V140) threeFourModel P := by
      ext r; simp only [mem_modelPointerSet_iff]
      refine forall₂_congr fun E _ ↦ imp_congr_left ?_
      refine ⟨fun ⟨φ, hφ, hφeq⟩ ↦ ⟨gHat φ, hφ, hφeq⟩, fun ⟨v, hv, hveq⟩ ↦ ?_⟩
      obtain ⟨φ, rfl⟩ := gHat_surjective v140_isNDimPBA v
      exact ⟨φ, hv, hveq⟩
    rw [heq, modelPointerSet_threeFourModel_eq_empty P]
  exact ⟨hemp, by rw [isActualizable_iff, hemp]; exact Set.not_nonempty_empty⟩

/-- Replacing a surjective evaluation map `g : U → V` by `σ ∘ g` for any permutation
`σ : Equiv.Perm V` yields a consistent induced theory whose core remains isomorphic to `V`. -/
theorem consistent_and_coreIso_comp_equiv {U : Type*} {V : Type*} [PartialBooleanAlgebra V]
    {g : U → V} (hg : Function.Surjective g) (σ : Equiv.Perm V) :
    let hg' : Function.Surjective (σ ∘ g) := σ.surjective.comp hg
    Consistent (inducedTheory (σ ∘ g)) ∧
      Nonempty (@PartialBooleanAlgebraIso (Core (isTheory_inducedTheory hg')) V
        (corePBA hg') _) :=
  let hg' : Function.Surjective (σ ∘ g) := σ.surjective.comp hg
  ⟨consistent_inducedTheory hg', ⟨coreIso hg'⟩⟩

end ParityAndUncertainty

end Papers.arxiv_2608_09262
