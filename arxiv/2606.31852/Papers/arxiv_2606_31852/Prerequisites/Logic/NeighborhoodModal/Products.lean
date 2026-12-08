module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajab Aghamov, Andrey Kudinov, Maik Thanh
   Nguyen, and Jakob Piribauer, "On Modal Logics of Full Products of Neighborhood Frames",
   arXiv:2606.31852, https://arxiv.org/abs/2606.31852 (EPTCS 447, 2026, pp. 1-15, DOI:
   https://doi.org/10.4204/EPTCS.447.1). Original paper copyright (c) 2026 Aghamov, Kudinov,
   Nguyen & Piribauer, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Logic.NeighborhoodModal.Semantics
public import Mathlib.Order.Filter.Prod

/-!
# Products and Full Products of Neighborhood and Kripke Frames

Bimodal products (`nhdProdMap`, `NeighborhoodFrame.prod`, `kripkeProdRel`, `KripkeFrame.prod`)
indexed by `Fin 2` (`0` = horizontal, `1` = vertical), and trimodal full products
(`nhdFullProdMap`, `NeighborhoodFrame.fullProd`, `kripkeFullProdRel`, `KripkeFrame.fullProd`)
indexed by `Fin 3` (`0` = product $\Box$, `1` = horizontal $\Box_1$, `2` = vertical $\Box_2$),
together with product logics (`nhdProdLogic`, `nhdFullProdLogic`), bounded-morphism invariance
under equivalences and universe lifting (`nhdMapEquiv`, `kripkeMapEquiv`,
`NeighborhoodFrame.ulift`, `KripkeFrame.ulift`), Kripke-to-neighborhood embedding compatibility,
and validity/preservation theorems for $(\mathrm{mix})$, $(\mathrm{sub})$, $(\mathrm{T})$, and
$(\mathrm{D})$.

## Main declarations

- `MultiModal.nhdProdMap`, `MultiModal.NeighborhoodFrame.prod`, `MultiModal.nhdFullProdMap`,
  `MultiModal.NeighborhoodFrame.fullProd`: horizontal, vertical, and product filter-neighborhood
  maps and bundled product frames.
- `MultiModal.kripkeProdRel`, `MultiModal.KripkeFrame.prod`, `MultiModal.kripkeFullProdRel`,
  `MultiModal.KripkeFrame.fullProd`: horizontal, vertical, and synchronous product Kripke
  relations and bundled product frames.
- `MultiModal.nhdProdMap_kripkeToNhd`, `MultiModal.nhdFullProdMap_kripkeToNhd`,
  `MultiModal.KripkeFrame.toNeighborhood_prod`, `MultiModal.KripkeFrame.toNeighborhood_fullProd`:
  compatibility of products and full products with `kripkeToNhd`.
- `MultiModal.nhdMapEquiv`, `MultiModal.kripkeMapEquiv`, `MultiModal.NeighborhoodFrame.ulift`,
  `MultiModal.KripkeFrame.ulift`, `MultiModal.IsNhdBoundedMorphism.prod`,
  `MultiModal.IsNhdBoundedMorphism.fullProd`: frame transport, universe lifting, and product
  bounded morphisms.
- `MultiModal.nhdProdLogic`, `MultiModal.nhdFullProdLogic`, `MultiModal.isNormalLogic_nhdProdLogic`,
  `MultiModal.isNormalLogic_nhdFullProdLogic`, `MultiModal.logicFusion_subset_nhdProdLogic`:
  neighborhood product and full product logics, normality, and heterogeneous-universe validity.
- `MultiModal.Formula.nhdValidOnFrame_nhdFullProdMap_axiomMix`,
  `MultiModal.Formula.nhdValidOnFrame_nhdFullProdMap_axiomT`,
  `MultiModal.Formula.nhdValidOnFrame_nhdFullProdMap_axiomSub`,
  `MultiModal.Formula.nhdValidOnFrame_nhdFullProdMap_axiomD`,
  `MultiModal.logicFusion_T_add_axiomMix_subset_nhdFullProdLogic`,
  `MultiModal.logicFusion_D_add_axiomMix_subset_nhdFullProdLogic`: universal validity of
  $(\mathrm{mix})$, preservation of $(\mathrm{T})$ and $(\mathrm{D})$, validity of $(\mathrm{sub})$
  over $(\mathrm{T})$-frames, and lower bounds on full product logics.
- `MultiModal.exists_nontrivial_fullProd_logicUniT_not_kripke`,
  `MultiModal.exists_nontrivial_kripkeFullProd_logicUniD_not_axiomSub`,
  `MultiModal.axiomSub_notMem_nhdFullProdLogic_D`: non-Kripke nontrivial full product witnesses and
  failure of $(\mathrm{sub})$ over $\mathbf{D} \times_n^+ \mathbf{D}$ via 2-cycle Kripke frames.
-/

@[expose] public section

universe u v w w' w₁ w₂ w₃ w₁' w₂'

namespace MultiModal

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  rcases i with ⟨_ | _ | n, hn⟩
  · exact h0
  · exact h1
  · omega

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i := by
  rcases i with ⟨_ | _ | _ | n, hn⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

section BimodalAndFullProductFrames

/-! ### Bimodal and Trimodal Neighborhood Products -/

variable {W₁ : Type w₁} {W₂ : Type w₂}

/-- Bimodal neighborhood map on `W₁ × W₂` (`0` = horizontal, `1` = vertical) built from unimodal
filter-neighborhood maps `τ₁` and `τ₂`. -/
def nhdProdMap (τ₁ : Unit → W₁ → Filter W₁) (τ₂ : Unit → W₂ → Filter W₂)
    (i : Fin 2) (w : W₁ × W₂) : Filter (W₁ × W₂) :=
  match i.val with
  | 0 => τ₁ () w.1 ×ˢ Filter.principal {w.2}
  | _ => Filter.principal {w.1} ×ˢ τ₂ () w.2

/-- Definitional expansion of `nhdProdMap`. -/
lemma nhdProdMap_def (τ₁ : Unit → W₁ → Filter W₁) (τ₂ : Unit → W₂ → Filter W₂)
    (i : Fin 2) (w : W₁ × W₂) :
    nhdProdMap τ₁ τ₂ i w =
      match i.val with
      | 0 => τ₁ () w.1 ×ˢ Filter.principal {w.2}
      | _ => Filter.principal {w.1} ×ˢ τ₂ () w.2 := rfl

/-- Evaluation of `nhdProdMap` at modality `0` (horizontal). -/
lemma nhdProdMap_zero (τ₁ : Unit → W₁ → Filter W₁) (τ₂ : Unit → W₂ → Filter W₂)
    (w : W₁ × W₂) : nhdProdMap τ₁ τ₂ 0 w = τ₁ () w.1 ×ˢ Filter.principal {w.2} := rfl

/-- Evaluation of `nhdProdMap` at modality `1` (vertical). -/
lemma nhdProdMap_one (τ₁ : Unit → W₁ → Filter W₁) (τ₂ : Unit → W₂ → Filter W₂)
    (w : W₁ × W₂) : nhdProdMap τ₁ τ₂ 1 w = Filter.principal {w.1} ×ˢ τ₂ () w.2 := rfl

/-- Horizontal slice characterization of membership in `nhdProdMap τ₁ τ₂ 0 w`. -/
@[simp, grind =]
theorem mem_nhdProdMap_zero_iff {τ₁ : Unit → W₁ → Filter W₁} {τ₂ : Unit → W₂ → Filter W₂}
    {w : W₁ × W₂} {U : Set (W₁ × W₂)} :
    U ∈ nhdProdMap τ₁ τ₂ 0 w ↔ {x' : W₁ | (x', w.2) ∈ U} ∈ τ₁ () w.1 := by
  rw [nhdProdMap_zero, Filter.mem_prod_principal]
  simp only [Set.mem_singleton_iff, forall_eq]

/-- Vertical slice characterization of membership in `nhdProdMap τ₁ τ₂ 1 w`. -/
@[simp, grind =]
theorem mem_nhdProdMap_one_iff {τ₁ : Unit → W₁ → Filter W₁} {τ₂ : Unit → W₂ → Filter W₂}
    {w : W₁ × W₂} {U : Set (W₁ × W₂)} :
    U ∈ nhdProdMap τ₁ τ₂ 1 w ↔ {y' : W₂ | (w.1, y') ∈ U} ∈ τ₂ () w.2 := by
  rw [nhdProdMap_one, Filter.principal_singleton, Filter.pure_prod, Filter.mem_map]
  rfl

/-- Rectangle characterization of membership in `nhdProdMap τ₁ τ₂ 0 w`. -/
theorem mem_nhdProdMap_zero_iff_exists {τ₁ : Unit → W₁ → Filter W₁} {τ₂ : Unit → W₂ → Filter W₂}
    {w : W₁ × W₂} {U : Set (W₁ × W₂)} :
    U ∈ nhdProdMap τ₁ τ₂ 0 w ↔ ∃ V ∈ τ₁ () w.1, V ×ˢ ({w.2} : Set W₂) ⊆ U := by
  rw [nhdProdMap_zero, Filter.mem_prod_iff]
  refine ⟨fun ⟨A, hA, B, hB, hsub⟩ ↦ ⟨A, hA, fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ ?_⟩,
    fun ⟨V, hV, hsub⟩ ↦ ⟨V, hV, {w.2}, Filter.mem_principal_self _, hsub⟩⟩
  rw [Set.mem_singleton_iff] at hb
  exact hsub ⟨ha, hb ▸ Filter.mem_principal.mp hB rfl⟩

/-- Rectangle characterization of membership in `nhdProdMap τ₁ τ₂ 1 w`. -/
theorem mem_nhdProdMap_one_iff_exists {τ₁ : Unit → W₁ → Filter W₁} {τ₂ : Unit → W₂ → Filter W₂}
    {w : W₁ × W₂} {U : Set (W₁ × W₂)} :
    U ∈ nhdProdMap τ₁ τ₂ 1 w ↔ ∃ V ∈ τ₂ () w.2, ({w.1} : Set W₁) ×ˢ V ⊆ U := by
  rw [nhdProdMap_one, Filter.mem_prod_iff]
  refine ⟨fun ⟨A, hA, B, hB, hsub⟩ ↦ ⟨B, hB, fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ ?_⟩,
    fun ⟨V, hV, hsub⟩ ↦ ⟨{w.1}, Filter.mem_principal_self _, V, hV, hsub⟩⟩
  rw [Set.mem_singleton_iff] at ha
  exact hsub ⟨ha ▸ Filter.mem_principal.mp hA rfl, hb⟩

/-- Trimodal full product neighborhood map on `W₁ × W₂` (`0` = product $\Box$, `1` = horizontal
$\Box_1$, `2` = vertical $\Box_2$). -/
def nhdFullProdMap (τ₁ : Unit → W₁ → Filter W₁) (τ₂ : Unit → W₂ → Filter W₂)
    (i : Fin 3) (w : W₁ × W₂) : Filter (W₁ × W₂) :=
  match i.val with
  | 0 => τ₁ () w.1 ×ˢ τ₂ () w.2
  | 1 => τ₁ () w.1 ×ˢ Filter.principal {w.2}
  | _ => Filter.principal {w.1} ×ˢ τ₂ () w.2

/-- Definitional expansion of `nhdFullProdMap`. -/
lemma nhdFullProdMap_def (τ₁ : Unit → W₁ → Filter W₁) (τ₂ : Unit → W₂ → Filter W₂)
    (i : Fin 3) (w : W₁ × W₂) :
    nhdFullProdMap τ₁ τ₂ i w =
      match i.val with
      | 0 => τ₁ () w.1 ×ˢ τ₂ () w.2
      | 1 => τ₁ () w.1 ×ˢ Filter.principal {w.2}
      | _ => Filter.principal {w.1} ×ˢ τ₂ () w.2 := rfl

/-- Evaluation of `nhdFullProdMap` at modality `0` (product modality). -/
lemma nhdFullProdMap_zero (τ₁ : Unit → W₁ → Filter W₁) (τ₂ : Unit → W₂ → Filter W₂)
    (w : W₁ × W₂) : nhdFullProdMap τ₁ τ₂ 0 w = τ₁ () w.1 ×ˢ τ₂ () w.2 := rfl

/-- Evaluation of `nhdFullProdMap` at modality `1` (horizontal modality). -/
lemma nhdFullProdMap_one (τ₁ : Unit → W₁ → Filter W₁) (τ₂ : Unit → W₂ → Filter W₂)
    (w : W₁ × W₂) : nhdFullProdMap τ₁ τ₂ 1 w = τ₁ () w.1 ×ˢ Filter.principal {w.2} := rfl

/-- Evaluation of `nhdFullProdMap` at modality `2` (vertical modality). -/
lemma nhdFullProdMap_two (τ₁ : Unit → W₁ → Filter W₁) (τ₂ : Unit → W₂ → Filter W₂)
    (w : W₁ × W₂) : nhdFullProdMap τ₁ τ₂ 2 w = Filter.principal {w.1} ×ˢ τ₂ () w.2 := rfl

lemma nhdFullProdMap_one_eq_nhdProdMap_zero (τ₁ : Unit → W₁ → Filter W₁)
    (τ₂ : Unit → W₂ → Filter W₂) : nhdFullProdMap τ₁ τ₂ 1 = nhdProdMap τ₁ τ₂ 0 := rfl

lemma nhdFullProdMap_two_eq_nhdProdMap_one (τ₁ : Unit → W₁ → Filter W₁)
    (τ₂ : Unit → W₂ → Filter W₂) : nhdFullProdMap τ₁ τ₂ 2 = nhdProdMap τ₁ τ₂ 1 := rfl

/-- Embedding the bimodal `Fin 2` modalities into the trimodal `Fin 3` modalities via `Fin.succ`
recovers `nhdProdMap` from `nhdFullProdMap`. -/
theorem nhdFullProdMap_comp_succ (τ₁ : Unit → W₁ → Filter W₁) (τ₂ : Unit → W₂ → Filter W₂) :
    (fun i : Fin 2 ↦ nhdFullProdMap τ₁ τ₂ i.succ) = nhdProdMap τ₁ τ₂ := by
  ext i w U
  refine (fin2_cases (P := fun j ↦ U ∈ nhdFullProdMap τ₁ τ₂ j.succ w ↔
    U ∈ nhdProdMap τ₁ τ₂ j w) Iff.rfl Iff.rfl i)

/-- Product-rectangle characterization of membership in `nhdFullProdMap τ₁ τ₂ 0 w`. -/
@[simp, grind =]
theorem mem_nhdFullProdMap_zero_iff {τ₁ : Unit → W₁ → Filter W₁} {τ₂ : Unit → W₂ → Filter W₂}
    {w : W₁ × W₂} {U : Set (W₁ × W₂)} :
    U ∈ nhdFullProdMap τ₁ τ₂ 0 w ↔ ∃ A ∈ τ₁ () w.1, ∃ B ∈ τ₂ () w.2, A ×ˢ B ⊆ U := by
  rw [nhdFullProdMap_zero, Filter.mem_prod_iff]

/-- Horizontal slice characterization of membership in `nhdFullProdMap τ₁ τ₂ 1 w`. -/
@[simp, grind =]
theorem mem_nhdFullProdMap_one_iff {τ₁ : Unit → W₁ → Filter W₁} {τ₂ : Unit → W₂ → Filter W₂}
    {w : W₁ × W₂} {U : Set (W₁ × W₂)} :
    U ∈ nhdFullProdMap τ₁ τ₂ 1 w ↔ {x' : W₁ | (x', w.2) ∈ U} ∈ τ₁ () w.1 :=
  mem_nhdProdMap_zero_iff (τ₂ := τ₂)

/-- Vertical slice characterization of membership in `nhdFullProdMap τ₁ τ₂ 2 w`. -/
@[simp, grind =]
theorem mem_nhdFullProdMap_two_iff {τ₁ : Unit → W₁ → Filter W₁} {τ₂ : Unit → W₂ → Filter W₂}
    {w : W₁ × W₂} {U : Set (W₁ × W₂)} :
    U ∈ nhdFullProdMap τ₁ τ₂ 2 w ↔ {y' : W₂ | (w.1, y') ∈ U} ∈ τ₂ () w.2 :=
  mem_nhdProdMap_one_iff (τ₁ := τ₁)

/-- Rectangle characterization of membership in `nhdFullProdMap τ₁ τ₂ 1 w`. -/
theorem mem_nhdFullProdMap_one_iff_exists {τ₁ : Unit → W₁ → Filter W₁}
    {τ₂ : Unit → W₂ → Filter W₂} {w : W₁ × W₂} {U : Set (W₁ × W₂)} :
    U ∈ nhdFullProdMap τ₁ τ₂ 1 w ↔ ∃ V ∈ τ₁ () w.1, V ×ˢ ({w.2} : Set W₂) ⊆ U :=
  mem_nhdProdMap_zero_iff_exists (τ₂ := τ₂)

/-- Rectangle characterization of membership in `nhdFullProdMap τ₁ τ₂ 2 w`. -/
theorem mem_nhdFullProdMap_two_iff_exists {τ₁ : Unit → W₁ → Filter W₁}
    {τ₂ : Unit → W₂ → Filter W₂} {w : W₁ × W₂} {U : Set (W₁ × W₂)} :
    U ∈ nhdFullProdMap τ₁ τ₂ 2 w ↔ ∃ V ∈ τ₂ () w.2, ({w.1} : Set W₁) ×ˢ V ⊆ U :=
  mem_nhdProdMap_one_iff_exists (τ₁ := τ₁)

lemma prod_mem_nhdFullProdMap_zero {τ₁ : Unit → W₁ → Filter W₁} {τ₂ : Unit → W₂ → Filter W₂}
    {w : W₁ × W₂} {A : Set W₁} {B : Set W₂} (hA : A ∈ τ₁ () w.1) (hB : B ∈ τ₂ () w.2) :
    A ×ˢ B ∈ nhdFullProdMap τ₁ τ₂ 0 w :=
  Filter.prod_mem_prod hA hB

/-- The bimodal neighborhood product $\mathcal{X} \times_n \mathcal{Y}$ of two unimodal
filter-neighborhood frames. -/
def NeighborhoodFrame.prod (X : NeighborhoodFrame.{0, w₁} Unit)
    (Y : NeighborhoodFrame.{0, w₂} Unit) : NeighborhoodFrame.{0, max w₁ w₂} (Fin 2) where
  World := X.World × Y.World
  nonempty := inferInstance
  nhds := nhdProdMap X.nhds Y.nhds

lemma NeighborhoodFrame.prod_world (X : NeighborhoodFrame.{0, w₁} Unit)
    (Y : NeighborhoodFrame.{0, w₂} Unit) : (X.prod Y).World = (X.World × Y.World) := rfl

@[simp] theorem NeighborhoodFrame.prod_nhds (X : NeighborhoodFrame.{0, w₁} Unit)
    (Y : NeighborhoodFrame.{0, w₂} Unit) : (X.prod Y).nhds = nhdProdMap X.nhds Y.nhds := rfl

/-- The trimodal full neighborhood product $\mathcal{X} \times_n^+ \mathcal{Y}$ of two unimodal
filter-neighborhood frames. -/
def NeighborhoodFrame.fullProd (X : NeighborhoodFrame.{0, w₁} Unit)
    (Y : NeighborhoodFrame.{0, w₂} Unit) : NeighborhoodFrame.{0, max w₁ w₂} (Fin 3) where
  World := X.World × Y.World
  nonempty := inferInstance
  nhds := nhdFullProdMap X.nhds Y.nhds

lemma NeighborhoodFrame.fullProd_world (X : NeighborhoodFrame.{0, w₁} Unit)
    (Y : NeighborhoodFrame.{0, w₂} Unit) : (X.fullProd Y).World = (X.World × Y.World) := rfl

@[simp] theorem NeighborhoodFrame.fullProd_nhds (X : NeighborhoodFrame.{0, w₁} Unit)
    (Y : NeighborhoodFrame.{0, w₂} Unit) :
    (X.fullProd Y).nhds = nhdFullProdMap X.nhds Y.nhds := rfl

/-! ### Bimodal and Trimodal Kripke Products -/

/-- Bimodal Kripke product accessibility relations on `W₁ × W₂` (`0` = horizontal,
`1` = vertical). -/
def kripkeProdRel (R₁ : Unit → SetRel W₁ W₁) (R₂ : Unit → SetRel W₂ W₂)
    (i : Fin 2) : SetRel (W₁ × W₂) (W₁ × W₂) :=
  match i.val with
  | 0 => {p : (W₁ × W₂) × (W₁ × W₂) | (p.1.1, p.2.1) ∈ R₁ () ∧ p.1.2 = p.2.2}
  | _ => {p : (W₁ × W₂) × (W₁ × W₂) | p.1.1 = p.2.1 ∧ (p.1.2, p.2.2) ∈ R₂ ()}

lemma kripkeProdRel_def (R₁ : Unit → SetRel W₁ W₁) (R₂ : Unit → SetRel W₂ W₂) (i : Fin 2) :
    kripkeProdRel R₁ R₂ i =
      match i.val with
      | 0 => {p : (W₁ × W₂) × (W₁ × W₂) | (p.1.1, p.2.1) ∈ R₁ () ∧ p.1.2 = p.2.2}
      | _ => {p : (W₁ × W₂) × (W₁ × W₂) | p.1.1 = p.2.1 ∧ (p.1.2, p.2.2) ∈ R₂ ()} := rfl

lemma kripkeProdRel_zero (R₁ : Unit → SetRel W₁ W₁) (R₂ : Unit → SetRel W₂ W₂) :
    kripkeProdRel R₁ R₂ 0 =
      {p : (W₁ × W₂) × (W₁ × W₂) | (p.1.1, p.2.1) ∈ R₁ () ∧ p.1.2 = p.2.2} := rfl

lemma kripkeProdRel_one (R₁ : Unit → SetRel W₁ W₁) (R₂ : Unit → SetRel W₂ W₂) :
    kripkeProdRel R₁ R₂ 1 =
      {p : (W₁ × W₂) × (W₁ × W₂) | p.1.1 = p.2.1 ∧ (p.1.2, p.2.2) ∈ R₂ ()} := rfl

@[simp, grind =]
theorem mem_kripkeProdRel_zero_iff {R₁ : Unit → SetRel W₁ W₁} {R₂ : Unit → SetRel W₂ W₂}
    {w v : W₁ × W₂} :
    (w, v) ∈ kripkeProdRel R₁ R₂ 0 ↔ (w.1, v.1) ∈ R₁ () ∧ w.2 = v.2 := Iff.rfl

@[simp, grind =]
theorem mem_kripkeProdRel_one_iff {R₁ : Unit → SetRel W₁ W₁} {R₂ : Unit → SetRel W₂ W₂}
    {w v : W₁ × W₂} :
    (w, v) ∈ kripkeProdRel R₁ R₂ 1 ↔ w.1 = v.1 ∧ (w.2, v.2) ∈ R₂ () := Iff.rfl

/-- Trimodal full Kripke product accessibility relations on `W₁ × W₂` (`0` = synchronous product,
`1` = horizontal, `2` = vertical). -/
def kripkeFullProdRel (R₁ : Unit → SetRel W₁ W₁) (R₂ : Unit → SetRel W₂ W₂)
    (i : Fin 3) : SetRel (W₁ × W₂) (W₁ × W₂) :=
  match i.val with
  | 0 => {p : (W₁ × W₂) × (W₁ × W₂) | (p.1.1, p.2.1) ∈ R₁ () ∧ (p.1.2, p.2.2) ∈ R₂ ()}
  | 1 => {p : (W₁ × W₂) × (W₁ × W₂) | (p.1.1, p.2.1) ∈ R₁ () ∧ p.1.2 = p.2.2}
  | _ => {p : (W₁ × W₂) × (W₁ × W₂) | p.1.1 = p.2.1 ∧ (p.1.2, p.2.2) ∈ R₂ ()}

lemma kripkeFullProdRel_def (R₁ : Unit → SetRel W₁ W₁) (R₂ : Unit → SetRel W₂ W₂) (i : Fin 3) :
    kripkeFullProdRel R₁ R₂ i =
      match i.val with
      | 0 => {p : (W₁ × W₂) × (W₁ × W₂) | (p.1.1, p.2.1) ∈ R₁ () ∧ (p.1.2, p.2.2) ∈ R₂ ()}
      | 1 => {p : (W₁ × W₂) × (W₁ × W₂) | (p.1.1, p.2.1) ∈ R₁ () ∧ p.1.2 = p.2.2}
      | _ => {p : (W₁ × W₂) × (W₁ × W₂) | p.1.1 = p.2.1 ∧ (p.1.2, p.2.2) ∈ R₂ ()} := rfl

lemma kripkeFullProdRel_zero (R₁ : Unit → SetRel W₁ W₁) (R₂ : Unit → SetRel W₂ W₂) :
    kripkeFullProdRel R₁ R₂ 0 =
      {p : (W₁ × W₂) × (W₁ × W₂) | (p.1.1, p.2.1) ∈ R₁ () ∧ (p.1.2, p.2.2) ∈ R₂ ()} := rfl

lemma kripkeFullProdRel_one (R₁ : Unit → SetRel W₁ W₁) (R₂ : Unit → SetRel W₂ W₂) :
    kripkeFullProdRel R₁ R₂ 1 =
      {p : (W₁ × W₂) × (W₁ × W₂) | (p.1.1, p.2.1) ∈ R₁ () ∧ p.1.2 = p.2.2} := rfl

lemma kripkeFullProdRel_two (R₁ : Unit → SetRel W₁ W₁) (R₂ : Unit → SetRel W₂ W₂) :
    kripkeFullProdRel R₁ R₂ 2 =
      {p : (W₁ × W₂) × (W₁ × W₂) | p.1.1 = p.2.1 ∧ (p.1.2, p.2.2) ∈ R₂ ()} := rfl

lemma kripkeFullProdRel_one_eq_kripkeProdRel_zero (R₁ : Unit → SetRel W₁ W₁)
    (R₂ : Unit → SetRel W₂ W₂) : kripkeFullProdRel R₁ R₂ 1 = kripkeProdRel R₁ R₂ 0 := rfl

lemma kripkeFullProdRel_two_eq_kripkeProdRel_one (R₁ : Unit → SetRel W₁ W₁)
    (R₂ : Unit → SetRel W₂ W₂) : kripkeFullProdRel R₁ R₂ 2 = kripkeProdRel R₁ R₂ 1 := rfl

/-- Embedding the bimodal `Fin 2` modalities into the trimodal `Fin 3` modalities via `Fin.succ`
recovers `kripkeProdRel` from `kripkeFullProdRel`. -/
theorem kripkeFullProdRel_comp_succ (R₁ : Unit → SetRel W₁ W₁) (R₂ : Unit → SetRel W₂ W₂) :
    (fun i : Fin 2 ↦ kripkeFullProdRel R₁ R₂ i.succ) = kripkeProdRel R₁ R₂ := by
  ext i p
  exact fin2_cases (P := fun j ↦ p ∈ kripkeFullProdRel R₁ R₂ j.succ ↔ p ∈ kripkeProdRel R₁ R₂ j)
    Iff.rfl Iff.rfl i

@[simp, grind =]
theorem mem_kripkeFullProdRel_zero_iff {R₁ : Unit → SetRel W₁ W₁} {R₂ : Unit → SetRel W₂ W₂}
    {w v : W₁ × W₂} :
    (w, v) ∈ kripkeFullProdRel R₁ R₂ 0 ↔ (w.1, v.1) ∈ R₁ () ∧ (w.2, v.2) ∈ R₂ () := Iff.rfl

@[simp, grind =]
theorem mem_kripkeFullProdRel_one_iff {R₁ : Unit → SetRel W₁ W₁} {R₂ : Unit → SetRel W₂ W₂}
    {w v : W₁ × W₂} :
    (w, v) ∈ kripkeFullProdRel R₁ R₂ 1 ↔ (w.1, v.1) ∈ R₁ () ∧ w.2 = v.2 := Iff.rfl

@[simp, grind =]
theorem mem_kripkeFullProdRel_two_iff {R₁ : Unit → SetRel W₁ W₁} {R₂ : Unit → SetRel W₂ W₂}
    {w v : W₁ × W₂} :
    (w, v) ∈ kripkeFullProdRel R₁ R₂ 2 ↔ w.1 = v.1 ∧ (w.2, v.2) ∈ R₂ () := Iff.rfl

/-- Composition of the horizontal and vertical Kripke product relations yields the synchronous
product relation: `R₁' ∘ R₂' = R^\times`. -/
@[simp]
theorem kripkeFullProdRel_one_comp_two (R₁ : Unit → SetRel W₁ W₁) (R₂ : Unit → SetRel W₂ W₂) :
    (kripkeFullProdRel R₁ R₂ 1).comp (kripkeFullProdRel R₁ R₂ 2) =
      kripkeFullProdRel R₁ R₂ 0 := by
  ext ⟨w, v⟩
  simp only [SetRel.mem_comp, mem_kripkeFullProdRel_one_iff, mem_kripkeFullProdRel_two_iff,
    mem_kripkeFullProdRel_zero_iff]
  refine ⟨fun ⟨u, ⟨hwu, heq1⟩, heq2, huv⟩ ↦ ⟨heq2 ▸ hwu, heq1 ▸ huv⟩,
    fun ⟨hwv1, hwv2⟩ ↦ ⟨(v.1, w.2), ⟨hwv1, rfl⟩, rfl, hwv2⟩⟩

/-- Composition of the vertical and horizontal Kripke product relations yields the synchronous
product relation: `R₂' ∘ R₁' = R^\times`. -/
@[simp]
theorem kripkeFullProdRel_two_comp_one (R₁ : Unit → SetRel W₁ W₁) (R₂ : Unit → SetRel W₂ W₂) :
    (kripkeFullProdRel R₁ R₂ 2).comp (kripkeFullProdRel R₁ R₂ 1) =
      kripkeFullProdRel R₁ R₂ 0 := by
  ext ⟨w, v⟩
  simp only [SetRel.mem_comp, mem_kripkeFullProdRel_two_iff, mem_kripkeFullProdRel_one_iff,
    mem_kripkeFullProdRel_zero_iff]
  refine ⟨fun ⟨u, ⟨heq1, hwu⟩, huv, heq2⟩ ↦ ⟨heq1 ▸ huv, heq2 ▸ hwu⟩,
    fun ⟨hwv1, hwv2⟩ ↦ ⟨(w.1, v.2), ⟨rfl, hwv2⟩, hwv1, rfl⟩⟩

/-- The bimodal Kripke product $F_1 \times F_2$ of two unimodal Kripke frames. -/
def KripkeFrame.prod (F₁ : KripkeFrame.{0, w₁} Unit) (F₂ : KripkeFrame.{0, w₂} Unit) :
    KripkeFrame.{0, max w₁ w₂} (Fin 2) where
  World := F₁.World × F₂.World
  nonempty := inferInstance
  rel := kripkeProdRel F₁.rel F₂.rel

lemma KripkeFrame.prod_world (F₁ : KripkeFrame.{0, w₁} Unit) (F₂ : KripkeFrame.{0, w₂} Unit) :
    (F₁.prod F₂).World = (F₁.World × F₂.World) := rfl

@[simp] theorem KripkeFrame.prod_rel (F₁ : KripkeFrame.{0, w₁} Unit)
    (F₂ : KripkeFrame.{0, w₂} Unit) : (F₁.prod F₂).rel = kripkeProdRel F₁.rel F₂.rel := rfl

/-- The trimodal full Kripke product $F_1 \times^+ F_2$ of two unimodal Kripke frames. -/
def KripkeFrame.fullProd (F₁ : KripkeFrame.{0, w₁} Unit) (F₂ : KripkeFrame.{0, w₂} Unit) :
    KripkeFrame.{0, max w₁ w₂} (Fin 3) where
  World := F₁.World × F₂.World
  nonempty := inferInstance
  rel := kripkeFullProdRel F₁.rel F₂.rel

lemma KripkeFrame.fullProd_world (F₁ : KripkeFrame.{0, w₁} Unit)
    (F₂ : KripkeFrame.{0, w₂} Unit) : (F₁.fullProd F₂).World = (F₁.World × F₂.World) := rfl

@[simp] theorem KripkeFrame.fullProd_rel (F₁ : KripkeFrame.{0, w₁} Unit)
    (F₂ : KripkeFrame.{0, w₂} Unit) :
    (F₁.fullProd F₂).rel = kripkeFullProdRel F₁.rel F₂.rel := rfl

/-! ### Compatibility with the Principal Neighborhood Embedding -/

/-- Compatibility of `nhdProdMap` with `kripkeToNhd`:
`nhdProdMap (kripkeToNhd R₁) (kripkeToNhd R₂) = kripkeToNhd (kripkeProdRel R₁ R₂)`. -/
theorem nhdProdMap_kripkeToNhd (R₁ : Unit → SetRel W₁ W₁) (R₂ : Unit → SetRel W₂ W₂) :
    nhdProdMap (kripkeToNhd R₁) (kripkeToNhd R₂) = kripkeToNhd (kripkeProdRel R₁ R₂) := by
  ext i w U
  refine fin2_cases (P := fun j ↦ U ∈ nhdProdMap (kripkeToNhd R₁) (kripkeToNhd R₂) j w ↔
    U ∈ kripkeToNhd (kripkeProdRel R₁ R₂) j w) ?_ ?_ i
  · rw [nhdProdMap_zero, kripkeToNhd_apply, kripkeToNhd_apply, Filter.prod_principal_principal,
      Filter.mem_principal, Filter.mem_principal]
    refine ⟨fun h v hv ↦ h ⟨hv.1, hv.2.symm⟩, fun h ⟨x', y'⟩ ⟨hx', hy'⟩ ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hy'
    exact h ⟨hx', hy'.symm⟩
  · rw [nhdProdMap_one, kripkeToNhd_apply, kripkeToNhd_apply, Filter.prod_principal_principal,
      Filter.mem_principal, Filter.mem_principal]
    refine ⟨fun h v hv ↦ h ⟨hv.1.symm, hv.2⟩, fun h ⟨x', y'⟩ ⟨hx', hy'⟩ ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hx'
    exact h ⟨hx'.symm, hy'⟩

/-- Compatibility of `nhdFullProdMap` with `kripkeToNhd`:
`nhdFullProdMap (kripkeToNhd R₁) (kripkeToNhd R₂) = kripkeToNhd (kripkeFullProdRel R₁ R₂)`. -/
theorem nhdFullProdMap_kripkeToNhd (R₁ : Unit → SetRel W₁ W₁) (R₂ : Unit → SetRel W₂ W₂) :
    nhdFullProdMap (kripkeToNhd R₁) (kripkeToNhd R₂) = kripkeToNhd (kripkeFullProdRel R₁ R₂) := by
  ext i w U
  refine fin3_cases (P := fun j ↦ U ∈ nhdFullProdMap (kripkeToNhd R₁) (kripkeToNhd R₂) j w ↔
    U ∈ kripkeToNhd (kripkeFullProdRel R₁ R₂) j w) ?_ ?_ ?_ i
  · rw [nhdFullProdMap_zero, kripkeToNhd_apply, kripkeToNhd_apply, kripkeToNhd_apply,
      Filter.prod_principal_principal, Filter.mem_principal, Filter.mem_principal]
    exact ⟨fun h v hv ↦ h hv, fun h v hv ↦ h hv⟩
  · exact Filter.ext_iff.mp (congrFun (congrFun (nhdProdMap_kripkeToNhd R₁ R₂) 0) w) U
  · exact Filter.ext_iff.mp (congrFun (congrFun (nhdProdMap_kripkeToNhd R₁ R₂) 1) w) U

/-- The neighborhood product of induced neighborhood frames equals the induced neighborhood frame
of the Kripke product: $N(F_1) \times_n N(F_2) = N(F_1 \times F_2)$. -/
theorem KripkeFrame.toNeighborhood_prod (F₁ : KripkeFrame.{0, w₁} Unit)
    (F₂ : KripkeFrame.{0, w₂} Unit) :
    (F₁.toNeighborhood).prod (F₂.toNeighborhood) = (F₁.prod F₂).toNeighborhood :=
  congrArg
    (fun τ ↦ ({ World := F₁.World × F₂.World, nonempty := inferInstance, nhds := τ } :
      NeighborhoodFrame.{0, max w₁ w₂} (Fin 2)))
    (nhdProdMap_kripkeToNhd F₁.rel F₂.rel)

/-- The full neighborhood product of induced neighborhood frames equals the induced neighborhood
frame of the full Kripke product: $N(F_1) \times_n^+ N(F_2) = N(F_1 \times^+ F_2)$. -/
theorem KripkeFrame.toNeighborhood_fullProd (F₁ : KripkeFrame.{0, w₁} Unit)
    (F₂ : KripkeFrame.{0, w₂} Unit) :
    (F₁.toNeighborhood).fullProd (F₂.toNeighborhood) = (F₁.fullProd F₂).toNeighborhood :=
  congrArg
    (fun τ ↦ ({ World := F₁.World × F₂.World, nonempty := inferInstance, nhds := τ } :
      NeighborhoodFrame.{0, max w₁ w₂} (Fin 3)))
    (nhdFullProdMap_kripkeToNhd F₁.rel F₂.rel)

end BimodalAndFullProductFrames

section EquivAndULiftInvariance

/-! ### Transport Along Equivalences, Universe Lifting, and Product Bounded Morphisms -/

section EquivTransport

variable {I : Type u} {P : Type v} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Transport a neighborhood map along an equivalence `e : W₁ ≃ W₂`. -/
def nhdMapEquiv (e : W₁ ≃ W₂) (τ : I → W₁ → Filter W₁) : I → W₂ → Filter W₂ :=
  fun i w₂ ↦ Filter.map e (τ i (e.symm w₂))

lemma nhdMapEquiv_def (e : W₁ ≃ W₂) (τ : I → W₁ → Filter W₁) :
    nhdMapEquiv e τ = fun i w₂ ↦ Filter.map e (τ i (e.symm w₂)) := rfl

lemma nhdMapEquiv_apply (e : W₁ ≃ W₂) (τ : I → W₁ → Filter W₁) (i : I) (w₂ : W₂) :
    nhdMapEquiv e τ i w₂ = Filter.map e (τ i (e.symm w₂)) := rfl

@[simp, grind =]
theorem mem_nhdMapEquiv_iff {e : W₁ ≃ W₂} {τ : I → W₁ → Filter W₁} {i : I} {w₂ : W₂}
    {U : Set W₂} : U ∈ nhdMapEquiv e τ i w₂ ↔ e ⁻¹' U ∈ τ i (e.symm w₂) := Iff.rfl

/-- An equivalence `e : W₁ ≃ W₂` is a neighborhood bounded morphism from `τ` to
`nhdMapEquiv e τ`. -/
theorem isNhdBoundedMorphism_nhdMapEquiv (e : W₁ ≃ W₂) (τ : I → W₁ → Filter W₁) :
    IsNhdBoundedMorphism τ (nhdMapEquiv e τ) e :=
  isNhdBoundedMorphism_iff_map_eq.mpr fun i w₁ ↦ by
    rw [nhdMapEquiv_apply, e.symm_apply_apply]

/-- The inverse equivalence `e.symm : W₂ ≃ W₁` is a neighborhood bounded morphism from
`nhdMapEquiv e τ` to `τ`. -/
theorem isNhdBoundedMorphism_nhdMapEquiv_symm (e : W₁ ≃ W₂) (τ : I → W₁ → Filter W₁) :
    IsNhdBoundedMorphism (nhdMapEquiv e τ) τ e.symm :=
  isNhdBoundedMorphism_iff_map_eq.mpr fun i w₂ ↦ by
    rw [nhdMapEquiv_apply, Filter.map_map]
    simp

/-- Frame logics are invariant under transporting a neighborhood frame along an equivalence. -/
theorem nhdFrameLogic_nhdMapEquiv (e : W₁ ≃ W₂) (τ : I → W₁ → Filter W₁) :
    (nhdFrameLogic (nhdMapEquiv e τ) : Set (Formula I P)) = nhdFrameLogic τ :=
  Set.Subset.antisymm
    ((isNhdBoundedMorphism_nhdMapEquiv_symm e τ).logic_subset_of_surjective e.symm.surjective)
    ((isNhdBoundedMorphism_nhdMapEquiv e τ).logic_subset_of_surjective e.surjective)

/-- Transport a Kripke accessibility family along an equivalence `e : W₁ ≃ W₂`. -/
def kripkeMapEquiv (e : W₁ ≃ W₂) (R : I → SetRel W₁ W₁) : I → SetRel W₂ W₂ :=
  fun i ↦ {p : W₂ × W₂ | (e.symm p.1, e.symm p.2) ∈ R i}

lemma kripkeMapEquiv_def (e : W₁ ≃ W₂) (R : I → SetRel W₁ W₁) :
    kripkeMapEquiv e R = fun i ↦ {p : W₂ × W₂ | (e.symm p.1, e.symm p.2) ∈ R i} := rfl

lemma kripkeMapEquiv_apply (e : W₁ ≃ W₂) (R : I → SetRel W₁ W₁) (i : I) :
    kripkeMapEquiv e R i = {p : W₂ × W₂ | (e.symm p.1, e.symm p.2) ∈ R i} := rfl

@[simp, grind =]
theorem mem_kripkeMapEquiv_iff {e : W₁ ≃ W₂} {R : I → SetRel W₁ W₁} {i : I} {w₂ v₂ : W₂} :
    (w₂, v₂) ∈ kripkeMapEquiv e R i ↔ (e.symm w₂, e.symm v₂) ∈ R i := Iff.rfl

/-- An equivalence `e : W₁ ≃ W₂` is a Kripke bounded morphism from `R` to
`kripkeMapEquiv e R`. -/
theorem isKripkeBoundedMorphism_kripkeMapEquiv (e : W₁ ≃ W₂) (R : I → SetRel W₁ W₁) :
    IsKripkeBoundedMorphism R (kripkeMapEquiv e R) e :=
  ⟨fun i w v h ↦ by simpa using h,
    fun i w u h ↦ ⟨e.symm u, by simpa using h, e.apply_symm_apply u⟩⟩

/-- The inverse equivalence `e.symm : W₂ ≃ W₁` is a Kripke bounded morphism from
`kripkeMapEquiv e R` to `R`. -/
theorem isKripkeBoundedMorphism_kripkeMapEquiv_symm (e : W₁ ≃ W₂) (R : I → SetRel W₁ W₁) :
    IsKripkeBoundedMorphism (kripkeMapEquiv e R) R e.symm :=
  ⟨fun i w v h ↦ h, fun i w u h ↦ ⟨e u, by simpa using h, e.symm_apply_apply u⟩⟩

/-- Frame logics are invariant under transporting a Kripke frame along an equivalence. -/
theorem kripkeFrameLogic_kripkeMapEquiv (e : W₁ ≃ W₂) (R : I → SetRel W₁ W₁) :
    (kripkeFrameLogic (kripkeMapEquiv e R) : Set (Formula I P)) = kripkeFrameLogic R :=
  Set.Subset.antisymm
    ((isKripkeBoundedMorphism_kripkeMapEquiv_symm e R).logic_subset_of_surjective
      e.symm.surjective)
    ((isKripkeBoundedMorphism_kripkeMapEquiv e R).logic_subset_of_surjective e.surjective)

end EquivTransport

section ULiftFrames

variable {I : Type u} {P : Type v}

/-- Universe lift of a bundled neighborhood frame from `Type w` to `Type (max w w')`. -/
def NeighborhoodFrame.ulift (X : NeighborhoodFrame.{u, w} I) :
    NeighborhoodFrame.{u, max w w'} I where
  World := ULift.{w'} X.World
  nonempty := inferInstance
  nhds := nhdMapEquiv Equiv.ulift.symm X.nhds

lemma NeighborhoodFrame.ulift_world (X : NeighborhoodFrame.{u, w} I) :
    (X.ulift.{u, w, w'}).World = ULift.{w'} X.World := rfl

@[simp]
theorem NeighborhoodFrame.ulift_nhds (X : NeighborhoodFrame.{u, w} I) :
    (X.ulift.{u, w, w'}).nhds = nhdMapEquiv Equiv.ulift.symm X.nhds := rfl

/-- Universe lifting preserves the logic of a bundled neighborhood frame. -/
@[simp]
theorem NeighborhoodFrame.logic_ulift (X : NeighborhoodFrame.{u, w} I) :
    ((X.ulift.{u, w, w'}).logic : Set (Formula I P)) = X.logic :=
  nhdFrameLogic_nhdMapEquiv Equiv.ulift.symm X.nhds

/-- Membership in `nhdFrameClass Γ` is invariant under universe lifting. -/
theorem NeighborhoodFrame.ulift_mem_nhdFrameClass_iff {Γ : Set (Formula I P)}
    {X : NeighborhoodFrame.{u, w} I} :
    X.ulift.{u, w, w'} ∈ nhdFrameClass.{u, v, max w w'} Γ ↔ X ∈ nhdFrameClass.{u, v, w} Γ := by
  simp only [mem_nhdFrameClass_iff, logic_ulift]

/-- Universe lift of a bundled Kripke frame from `Type w` to `Type (max w w')`. -/
def KripkeFrame.ulift (F : KripkeFrame.{u, w} I) : KripkeFrame.{u, max w w'} I where
  World := ULift.{w'} F.World
  nonempty := inferInstance
  rel := kripkeMapEquiv Equiv.ulift.symm F.rel

lemma KripkeFrame.ulift_world (F : KripkeFrame.{u, w} I) :
    (F.ulift.{u, w, w'}).World = ULift.{w'} F.World := rfl

@[simp]
theorem KripkeFrame.ulift_rel (F : KripkeFrame.{u, w} I) :
    (F.ulift.{u, w, w'}).rel = kripkeMapEquiv Equiv.ulift.symm F.rel := rfl

/-- Universe lifting preserves the logic of a bundled Kripke frame. -/
@[simp]
theorem KripkeFrame.logic_ulift (F : KripkeFrame.{u, w} I) :
    ((F.ulift.{u, w, w'}).logic : Set (Formula I P)) = F.logic :=
  kripkeFrameLogic_kripkeMapEquiv Equiv.ulift.symm F.rel

/-- Membership in `kripkeFrameClass Γ` is invariant under universe lifting. -/
theorem KripkeFrame.ulift_mem_kripkeFrameClass_iff {Γ : Set (Formula I P)}
    {F : KripkeFrame.{u, w} I} :
    F.ulift.{u, w, w'} ∈ kripkeFrameClass.{u, v, max w w'} Γ ↔
      F ∈ kripkeFrameClass.{u, v, w} Γ := by
  simp only [mem_kripkeFrameClass_iff, logic_ulift]

end ULiftFrames

section ProductBoundedMorphisms

variable {W₁ : Type w₁} {W₂ : Type w₂} {W₁' : Type w₁'} {W₂' : Type w₂'}

/-- Product maps of neighborhood bounded morphisms are neighborhood bounded morphisms between
bimodal neighborhood products. -/
theorem IsNhdBoundedMorphism.prod {τ₁ : Unit → W₁ → Filter W₁} {τ₁' : Unit → W₁' → Filter W₁'}
    {τ₂ : Unit → W₂ → Filter W₂} {τ₂' : Unit → W₂' → Filter W₂'}
    {f : W₁ → W₁'} {g : W₂ → W₂'}
    (hf : IsNhdBoundedMorphism τ₁ τ₁' f) (hg : IsNhdBoundedMorphism τ₂ τ₂' g) :
    IsNhdBoundedMorphism (nhdProdMap τ₁ τ₂) (nhdProdMap τ₁' τ₂') (Prod.map f g) := by
  rw [isNhdBoundedMorphism_iff_map_eq] at hf hg ⊢
  intro i w
  refine fin2_cases (P := fun j ↦
    Filter.map (Prod.map f g) (nhdProdMap τ₁ τ₂ j w) = nhdProdMap τ₁' τ₂' j (Prod.map f g w))
    ?_ ?_ i
  · rw [nhdProdMap_zero, nhdProdMap_zero, ← Filter.prod_map_map_eq', hf () w.1,
      Filter.principal_singleton, Filter.map_pure, Filter.principal_singleton]
    rfl
  · rw [nhdProdMap_one, nhdProdMap_one, ← Filter.prod_map_map_eq', hg () w.2,
      Filter.principal_singleton, Filter.map_pure, Filter.principal_singleton]
    rfl

/-- Product maps of neighborhood bounded morphisms are neighborhood bounded morphisms between
trimodal full neighborhood products. -/
theorem IsNhdBoundedMorphism.fullProd {τ₁ : Unit → W₁ → Filter W₁}
    {τ₁' : Unit → W₁' → Filter W₁'} {τ₂ : Unit → W₂ → Filter W₂} {τ₂' : Unit → W₂' → Filter W₂'}
    {f : W₁ → W₁'} {g : W₂ → W₂'}
    (hf : IsNhdBoundedMorphism τ₁ τ₁' f) (hg : IsNhdBoundedMorphism τ₂ τ₂' g) :
    IsNhdBoundedMorphism (nhdFullProdMap τ₁ τ₂) (nhdFullProdMap τ₁' τ₂') (Prod.map f g) := by
  rw [isNhdBoundedMorphism_iff_map_eq]
  intro i w
  refine fin3_cases (P := fun j ↦
    Filter.map (Prod.map f g) (nhdFullProdMap τ₁ τ₂ j w) =
      nhdFullProdMap τ₁' τ₂' j (Prod.map f g w)) ?_ ?_ ?_ i
  · rw [isNhdBoundedMorphism_iff_map_eq] at hf hg
    rw [nhdFullProdMap_zero, nhdFullProdMap_zero, ← Filter.prod_map_map_eq', hf () w.1, hg () w.2]
    rfl
  · exact isNhdBoundedMorphism_iff_map_eq.mp (hf.prod hg) 0 w
  · exact isNhdBoundedMorphism_iff_map_eq.mp (hf.prod hg) 1 w

/-- Product maps of Kripke bounded morphisms are Kripke bounded morphisms between bimodal Kripke
products. -/
theorem IsKripkeBoundedMorphism.prod {R₁ : Unit → SetRel W₁ W₁} {R₁' : Unit → SetRel W₁' W₁'}
    {R₂ : Unit → SetRel W₂ W₂} {R₂' : Unit → SetRel W₂' W₂'}
    {f : W₁ → W₁'} {g : W₂ → W₂'}
    (hf : IsKripkeBoundedMorphism R₁ R₁' f) (hg : IsKripkeBoundedMorphism R₂ R₂' g) :
    IsKripkeBoundedMorphism (kripkeProdRel R₁ R₂) (kripkeProdRel R₁' R₂') (Prod.map f g) := by
  rw [← isNhdBoundedMorphism_kripkeToNhd_iff, ← nhdProdMap_kripkeToNhd, ← nhdProdMap_kripkeToNhd]
  exact hf.toNhd.prod hg.toNhd

/-- Product maps of Kripke bounded morphisms are Kripke bounded morphisms between trimodal full
Kripke products. -/
theorem IsKripkeBoundedMorphism.fullProd {R₁ : Unit → SetRel W₁ W₁} {R₁' : Unit → SetRel W₁' W₁'}
    {R₂ : Unit → SetRel W₂ W₂} {R₂' : Unit → SetRel W₂' W₂'}
    {f : W₁ → W₁'} {g : W₂ → W₂'}
    (hf : IsKripkeBoundedMorphism R₁ R₁' f) (hg : IsKripkeBoundedMorphism R₂ R₂' g) :
    IsKripkeBoundedMorphism (kripkeFullProdRel R₁ R₂) (kripkeFullProdRel R₁' R₂')
      (Prod.map f g) := by
  rw [← isNhdBoundedMorphism_kripkeToNhd_iff, ← nhdFullProdMap_kripkeToNhd,
    ← nhdFullProdMap_kripkeToNhd]
  exact hf.toNhd.fullProd hg.toNhd

/-- Universe lifting of the factor frames preserves the logic of a bimodal neighborhood product. -/
@[simp]
theorem NeighborhoodFrame.prod_logic_ulift {P : Type v}
    (X : NeighborhoodFrame.{0, w₁} Unit) (Y : NeighborhoodFrame.{0, w₂} Unit) :
    (((X.ulift.{0, w₁, w₁'}).prod (Y.ulift.{0, w₂, w₂'})).logic : Set (Formula (Fin 2) P)) =
      (X.prod Y).logic := by
  have hbm1 : IsNhdBoundedMorphism (X.prod Y).nhds
      ((X.ulift.{0, w₁, w₁'}).prod (Y.ulift.{0, w₂, w₂'})).nhds
      (Prod.map ULift.up ULift.up) := by
    rw [prod_nhds, prod_nhds, ulift_nhds, ulift_nhds]
    exact (isNhdBoundedMorphism_nhdMapEquiv Equiv.ulift.symm X.nhds).prod
      (isNhdBoundedMorphism_nhdMapEquiv Equiv.ulift.symm Y.nhds)
  have hbm2 : IsNhdBoundedMorphism
      ((X.ulift.{0, w₁, w₁'}).prod (Y.ulift.{0, w₂, w₂'})).nhds (X.prod Y).nhds
      (Prod.map ULift.down ULift.down) := by
    rw [prod_nhds, prod_nhds, ulift_nhds, ulift_nhds]
    exact (isNhdBoundedMorphism_nhdMapEquiv_symm Equiv.ulift.symm X.nhds).prod
      (isNhdBoundedMorphism_nhdMapEquiv_symm Equiv.ulift.symm Y.nhds)
  have hsurj1 : Function.Surjective (Prod.map (ULift.up : X.World → ULift.{w₁'} X.World)
      (ULift.up : Y.World → ULift.{w₂'} Y.World)) :=
    Equiv.ulift.symm.surjective.prodMap Equiv.ulift.symm.surjective
  have hsurj2 : Function.Surjective (Prod.map (ULift.down : ULift.{w₁'} X.World → X.World)
      (ULift.down : ULift.{w₂'} Y.World → Y.World)) :=
    Equiv.ulift.surjective.prodMap Equiv.ulift.surjective
  exact Set.Subset.antisymm (hbm2.logic_subset_of_surjective hsurj2)
    (hbm1.logic_subset_of_surjective hsurj1)

/-- Universe lifting of the factor frames preserves the logic of a trimodal full neighborhood
product. -/
@[simp]
theorem NeighborhoodFrame.fullProd_logic_ulift {P : Type v}
    (X : NeighborhoodFrame.{0, w₁} Unit) (Y : NeighborhoodFrame.{0, w₂} Unit) :
    (((X.ulift.{0, w₁, w₁'}).fullProd (Y.ulift.{0, w₂, w₂'})).logic :
      Set (Formula (Fin 3) P)) = (X.fullProd Y).logic := by
  have hbm1 : IsNhdBoundedMorphism (X.fullProd Y).nhds
      ((X.ulift.{0, w₁, w₁'}).fullProd (Y.ulift.{0, w₂, w₂'})).nhds
      (Prod.map ULift.up ULift.up) := by
    rw [fullProd_nhds, fullProd_nhds, ulift_nhds, ulift_nhds]
    exact (isNhdBoundedMorphism_nhdMapEquiv Equiv.ulift.symm X.nhds).fullProd
      (isNhdBoundedMorphism_nhdMapEquiv Equiv.ulift.symm Y.nhds)
  have hbm2 : IsNhdBoundedMorphism
      ((X.ulift.{0, w₁, w₁'}).fullProd (Y.ulift.{0, w₂, w₂'})).nhds (X.fullProd Y).nhds
      (Prod.map ULift.down ULift.down) := by
    rw [fullProd_nhds, fullProd_nhds, ulift_nhds, ulift_nhds]
    exact (isNhdBoundedMorphism_nhdMapEquiv_symm Equiv.ulift.symm X.nhds).fullProd
      (isNhdBoundedMorphism_nhdMapEquiv_symm Equiv.ulift.symm Y.nhds)
  have hsurj1 : Function.Surjective (Prod.map (ULift.up : X.World → ULift.{w₁'} X.World)
      (ULift.up : Y.World → ULift.{w₂'} Y.World)) :=
    Equiv.ulift.symm.surjective.prodMap Equiv.ulift.symm.surjective
  have hsurj2 : Function.Surjective (Prod.map (ULift.down : ULift.{w₁'} X.World → X.World)
      (ULift.down : ULift.{w₂'} Y.World → Y.World)) :=
    Equiv.ulift.surjective.prodMap Equiv.ulift.surjective
  exact Set.Subset.antisymm (hbm2.logic_subset_of_surjective hsurj2)
    (hbm1.logic_subset_of_surjective hsurj1)

/-- For each fixed second coordinate `y : W₂`, the slice embedding `fun x ↦ (x, y)` is a
neighborhood bounded morphism from `τ₁` to the horizontal modality of `nhdProdMap τ₁ τ₂`. -/
theorem isNhdBoundedMorphism_prodMk_left (τ₁ : Unit → W₁ → Filter W₁)
    (τ₂ : Unit → W₂ → Filter W₂) (y : W₂) :
    IsNhdBoundedMorphism τ₁ (fun _ : Unit ↦ nhdProdMap τ₁ τ₂ 0) (fun x ↦ (x, y)) :=
  isNhdBoundedMorphism_iff_map_eq.mpr fun _ x ↦ by
    rw [nhdProdMap_zero, Filter.principal_singleton, Filter.prod_pure]

/-- For each fixed first coordinate `x : W₁`, the slice embedding `fun y ↦ (x, y)` is a
neighborhood bounded morphism from `τ₂` to the vertical modality of `nhdProdMap τ₁ τ₂`. -/
theorem isNhdBoundedMorphism_prodMk_right (τ₁ : Unit → W₁ → Filter W₁)
    (τ₂ : Unit → W₂ → Filter W₂) (x : W₁) :
    IsNhdBoundedMorphism τ₂ (fun _ : Unit ↦ nhdProdMap τ₁ τ₂ 1) (fun y ↦ (x, y)) :=
  isNhdBoundedMorphism_iff_map_eq.mpr fun _ y ↦ by
    rw [nhdProdMap_one, Filter.principal_singleton, Filter.pure_prod]

end ProductBoundedMorphisms

end EquivAndULiftInvariance

section ProductLogics

/-! ### Neighborhood Product and Full Product Logics -/

/-- The neighborhood product logic $L_1 \times_n L_2$ of two unimodal logics $L_1, L_2$ over
variable type `P` (quantified over world universe `w`). -/
def nhdProdLogic {P : Type v} (L₁ L₂ : Set (Formula Unit P)) : Set (Formula (Fin 2) P) :=
  nhdClassLogic
    {F : NeighborhoodFrame.{0, w} (Fin 2) |
      ∃ X ∈ nhdFrameClass.{0, v, w} L₁, ∃ Y ∈ nhdFrameClass.{0, v, w} L₂, F = X.prod Y}

lemma nhdProdLogic_def {P : Type v} (L₁ L₂ : Set (Formula Unit P)) :
    nhdProdLogic.{v, w} L₁ L₂ =
      nhdClassLogic
        {F : NeighborhoodFrame.{0, w} (Fin 2) |
          ∃ X ∈ nhdFrameClass.{0, v, w} L₁, ∃ Y ∈ nhdFrameClass.{0, v, w} L₂, F = X.prod Y} :=
  rfl

@[simp, grind =]
theorem mem_nhdProdLogic_iff {P : Type v} {L₁ L₂ : Set (Formula Unit P)}
    {φ : Formula (Fin 2) P} :
    φ ∈ nhdProdLogic.{v, w} L₁ L₂ ↔
      ∀ X ∈ nhdFrameClass.{0, v, w} L₁, ∀ Y ∈ nhdFrameClass.{0, v, w} L₂,
        φ.NhdValidOnFrame (X.prod Y).nhds := by
  rw [nhdProdLogic_def, mem_nhdClassLogic_iff]
  exact ⟨fun h X hX Y hY ↦ h (X.prod Y) ⟨X, hX, Y, hY, rfl⟩,
    fun h F ⟨X, hX, Y, hY, hFeq⟩ ↦ hFeq ▸ h X hX Y hY⟩

/-- The neighborhood product logic $L_1 \times_n L_2$ is a normal bimodal logic. -/
theorem isNormalLogic_nhdProdLogic {P : Type v} (L₁ L₂ : Set (Formula Unit P)) :
    IsNormalLogic (nhdProdLogic.{v, w} L₁ L₂) :=
  isNormalLogic_nhdClassLogic _

/-- The full neighborhood product logic $L_1 \times_n^+ L_2$ of two unimodal logics $L_1, L_2$
over variable type `P` (quantified over world universe `w`). -/
def nhdFullProdLogic {P : Type v} (L₁ L₂ : Set (Formula Unit P)) :
    Set (Formula (Fin 3) P) :=
  nhdClassLogic
    {F : NeighborhoodFrame.{0, w} (Fin 3) |
      ∃ X ∈ nhdFrameClass.{0, v, w} L₁, ∃ Y ∈ nhdFrameClass.{0, v, w} L₂, F = X.fullProd Y}

lemma nhdFullProdLogic_def {P : Type v} (L₁ L₂ : Set (Formula Unit P)) :
    nhdFullProdLogic.{v, w} L₁ L₂ =
      nhdClassLogic
        {F : NeighborhoodFrame.{0, w} (Fin 3) |
          ∃ X ∈ nhdFrameClass.{0, v, w} L₁, ∃ Y ∈ nhdFrameClass.{0, v, w} L₂,
            F = X.fullProd Y} := rfl

@[simp, grind =]
theorem mem_nhdFullProdLogic_iff {P : Type v} {L₁ L₂ : Set (Formula Unit P)}
    {φ : Formula (Fin 3) P} :
    φ ∈ nhdFullProdLogic.{v, w} L₁ L₂ ↔
      ∀ X ∈ nhdFrameClass.{0, v, w} L₁, ∀ Y ∈ nhdFrameClass.{0, v, w} L₂,
        φ.NhdValidOnFrame (X.fullProd Y).nhds := by
  rw [nhdFullProdLogic_def, mem_nhdClassLogic_iff]
  exact ⟨fun h X hX Y hY ↦ h (X.fullProd Y) ⟨X, hX, Y, hY, rfl⟩,
    fun h F ⟨X, hX, Y, hY, hFeq⟩ ↦ hFeq ▸ h X hX Y hY⟩

/-- The full neighborhood product logic $L_1 \times_n^+ L_2$ is a normal trimodal logic. -/
theorem isNormalLogic_nhdFullProdLogic {P : Type v} (L₁ L₂ : Set (Formula Unit P)) :
    IsNormalLogic (nhdFullProdLogic.{v, w} L₁ L₂) :=
  isNormalLogic_nhdClassLogic _

/-- Lifting the world universe can only shrink `nhdProdLogic`. -/
theorem nhdProdLogic_antitone_universe {P : Type v} (L₁ L₂ : Set (Formula Unit P)) :
    nhdProdLogic.{v, max w w'} L₁ L₂ ⊆ nhdProdLogic.{v, w} L₁ L₂ := by
  intro φ hφ
  rw [mem_nhdProdLogic_iff] at hφ ⊢
  intro X hX Y hY
  have hval := hφ (X.ulift.{0, w, w'}) (NeighborhoodFrame.ulift_mem_nhdFrameClass_iff.mpr hX)
    (Y.ulift.{0, w, w'}) (NeighborhoodFrame.ulift_mem_nhdFrameClass_iff.mpr hY)
  have hmem : φ ∈ ((X.ulift.{0, w, w'}).prod (Y.ulift.{0, w, w'})).logic := hval
  rw [NeighborhoodFrame.prod_logic_ulift] at hmem
  exact hmem

/-- Lifting the world universe can only shrink `nhdFullProdLogic`. -/
theorem nhdFullProdLogic_antitone_universe {P : Type v} (L₁ L₂ : Set (Formula Unit P)) :
    nhdFullProdLogic.{v, max w w'} L₁ L₂ ⊆ nhdFullProdLogic.{v, w} L₁ L₂ := by
  intro φ hφ
  rw [mem_nhdFullProdLogic_iff] at hφ ⊢
  intro X hX Y hY
  have hval := hφ (X.ulift.{0, w, w'}) (NeighborhoodFrame.ulift_mem_nhdFrameClass_iff.mpr hX)
    (Y.ulift.{0, w, w'}) (NeighborhoodFrame.ulift_mem_nhdFrameClass_iff.mpr hY)
  have hmem : φ ∈ ((X.ulift.{0, w, w'}).fullProd (Y.ulift.{0, w, w'})).logic := hval
  rw [NeighborhoodFrame.fullProd_logic_ulift] at hmem
  exact hmem

/-- Heterogeneous-universe soundness for `nhdProdLogic`: any formula in
`nhdProdLogic.{v, max w₁ w₂} L₁ L₂` is valid on `X.prod Y` for factor frames in arbitrary
universes `w₁` and `w₂`. -/
theorem nhdProdLogic.validOnFrame_heterogeneous {P : Type v} {L₁ L₂ : Set (Formula Unit P)}
    {X : NeighborhoodFrame.{0, w₁} Unit} {Y : NeighborhoodFrame.{0, w₂} Unit}
    (hX : X ∈ nhdFrameClass.{0, v, w₁} L₁) (hY : Y ∈ nhdFrameClass.{0, v, w₂} L₂)
    {φ : Formula (Fin 2) P} (hφ : φ ∈ nhdProdLogic.{v, max w₁ w₂} L₁ L₂) :
    φ.NhdValidOnFrame (X.prod Y).nhds := by
  have hX' : X.ulift.{0, w₁, w₂} ∈ nhdFrameClass.{0, v, max w₁ w₂} L₁ :=
    NeighborhoodFrame.ulift_mem_nhdFrameClass_iff.mpr hX
  have hY' : Y.ulift.{0, w₂, w₁} ∈ nhdFrameClass.{0, v, max w₁ w₂} L₂ :=
    NeighborhoodFrame.ulift_mem_nhdFrameClass_iff.mpr hY
  have hmem : φ ∈ ((X.ulift.{0, w₁, w₂}).prod (Y.ulift.{0, w₂, w₁})).logic :=
    (mem_nhdProdLogic_iff.mp hφ) _ hX' _ hY'
  rw [NeighborhoodFrame.prod_logic_ulift] at hmem
  exact hmem

/-- Heterogeneous-universe soundness for `nhdFullProdLogic`: any formula in
`nhdFullProdLogic.{v, max w₁ w₂} L₁ L₂` is valid on `X.fullProd Y` for factor frames in arbitrary
universes `w₁` and `w₂`. -/
theorem nhdFullProdLogic.validOnFrame_heterogeneous {P : Type v} {L₁ L₂ : Set (Formula Unit P)}
    {X : NeighborhoodFrame.{0, w₁} Unit} {Y : NeighborhoodFrame.{0, w₂} Unit}
    (hX : X ∈ nhdFrameClass.{0, v, w₁} L₁) (hY : Y ∈ nhdFrameClass.{0, v, w₂} L₂)
    {φ : Formula (Fin 3) P} (hφ : φ ∈ nhdFullProdLogic.{v, max w₁ w₂} L₁ L₂) :
    φ.NhdValidOnFrame (X.fullProd Y).nhds := by
  have hX' : X.ulift.{0, w₁, w₂} ∈ nhdFrameClass.{0, v, max w₁ w₂} L₁ :=
    NeighborhoodFrame.ulift_mem_nhdFrameClass_iff.mpr hX
  have hY' : Y.ulift.{0, w₂, w₁} ∈ nhdFrameClass.{0, v, max w₁ w₂} L₂ :=
    NeighborhoodFrame.ulift_mem_nhdFrameClass_iff.mpr hY
  have hmem : φ ∈ ((X.ulift.{0, w₁, w₂}).fullProd (Y.ulift.{0, w₂, w₁})).logic :=
    (mem_nhdFullProdLogic_iff.mp hφ) _ hX' _ hY'
  rw [NeighborhoodFrame.fullProd_logic_ulift] at hmem
  exact hmem

/-- Universal lower bound for bimodal neighborhood products: for any unimodal logics $L_1$ and
$L_2$, their fusion $L_1 \otimes L_2$ is contained in $L_1 \times_n L_2$. -/
theorem logicFusion_subset_nhdProdLogic {P : Type v} (L₁ L₂ : Set (Formula Unit P)) :
    logicFusion (fun i : Fin 2 ↦ if i = 0 then L₁ else L₂) ⊆
      nhdProdLogic.{v, w} L₁ L₂ := by
  rw [logicFusion_def]
  refine normalLogicClosure_minimal ?_ (isNormalLogic_nhdProdLogic L₁ L₂)
  rintro _ hmem
  rw [Set.mem_iUnion] at hmem
  rcases hmem with ⟨i, ψ, hψ, rfl⟩
  rw [mem_nhdProdLogic_iff]
  intro X hX Y hY
  rw [Formula.nhdValidOnFrame_mapModality_iff]
  refine fin2_cases (P := fun j ↦
    ψ ∈ (if j = 0 then L₁ else L₂) →
      ψ.NhdValidOnFrame (fun _ : Unit ↦ (X.prod Y).nhds j)) ?_ ?_ i hψ
  · intro hψ₁ V ⟨x, y⟩
    have hbm := isNhdBoundedMorphism_prodMk_left X.nhds Y.nhds y
    exact (hbm.satisfies_iff V x ψ).mp (hX hψ₁ (fun p ↦ (fun x' ↦ (x', y)) ⁻¹' V p) x)
  · intro hψ₂ V ⟨x, y⟩
    have hbm := isNhdBoundedMorphism_prodMk_right X.nhds Y.nhds x
    exact (hbm.satisfies_iff V y ψ).mp (hY hψ₂ (fun p ↦ (fun y' ↦ (x, y')) ⁻¹' V p) y)

end ProductLogics

section ProductValidity

/-! ### Validity of `(mix)`, Preservation of `(T)` and `(D)`, and Validity of `(sub)` -/

namespace Formula

variable {P : Type v} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Universal validity of $(\mathrm{mix})$: every full neighborhood product frame validates
`Formula.axiomMix 0 1 2 φ`. -/
theorem nhdValidOnFrame_nhdFullProdMap_axiomMix (τ₁ : Unit → W₁ → Filter W₁)
    (τ₂ : Unit → W₂ → Filter W₂) (φ : Formula (Fin 3) P) :
    (axiomMix 0 1 2 φ).NhdValidOnFrame (nhdFullProdMap τ₁ τ₂) := by
  refine nhdValidOnFrame_axiomMix_of_mem_setOf (fun w U hU ↦ ?_) φ
  obtain ⟨A, hA, B, hB, hsub⟩ := mem_nhdFullProdMap_zero_iff.mp hU
  refine ⟨?_, ?_⟩
  · rw [mem_nhdFullProdMap_one_iff]
    refine Filter.mem_of_superset hA fun x' hx' ↦ ?_
    change U ∈ nhdFullProdMap τ₁ τ₂ 2 (x', w.2)
    rw [mem_nhdFullProdMap_two_iff]
    exact Filter.mem_of_superset hB fun y' hy' ↦ hsub ⟨hx', hy'⟩
  · rw [mem_nhdFullProdMap_two_iff]
    refine Filter.mem_of_superset hB fun y' hy' ↦ ?_
    change U ∈ nhdFullProdMap τ₁ τ₂ 1 (w.1, y')
    rw [mem_nhdFullProdMap_one_iff]
    exact Filter.mem_of_superset hA fun x' hx' ↦ hsub ⟨hx', hy'⟩

/-- Universal validity of $(\mathrm{mix})$ on full Kripke products. -/
theorem kripkeValidOnFrame_kripkeFullProdRel_axiomMix (R₁ : Unit → SetRel W₁ W₁)
    (R₂ : Unit → SetRel W₂ W₂) (φ : Formula (Fin 3) P) :
    (axiomMix 0 1 2 φ).KripkeValidOnFrame (kripkeFullProdRel R₁ R₂) := by
  rw [← nhdValidOnFrame_kripkeToNhd_iff, ← nhdFullProdMap_kripkeToNhd]
  exact nhdValidOnFrame_nhdFullProdMap_axiomMix _ _ φ

/-- Preservation of $(\mathrm{T})$ under bimodal neighborhood products (frame-condition form). -/
theorem nhdValidOnFrame_nhdProdMap_axiomT_of_mem_self {τ₁ : Unit → W₁ → Filter W₁}
    {τ₂ : Unit → W₂ → Filter W₂}
    (h₁ : ∀ w₁ : W₁, ∀ U ∈ τ₁ () w₁, w₁ ∈ U)
    (h₂ : ∀ w₂ : W₂, ∀ V ∈ τ₂ () w₂, w₂ ∈ V)
    (i : Fin 2) (φ : Formula (Fin 2) P) :
    (axiomT i φ).NhdValidOnFrame (nhdProdMap τ₁ τ₂) := by
  refine fin2_cases (P := fun j ↦ (axiomT j φ).NhdValidOnFrame (nhdProdMap τ₁ τ₂)) ?_ ?_ i
  · exact nhdValidOnFrame_axiomT_of_mem_self
      (fun w U hU ↦ h₁ w.1 _ (mem_nhdProdMap_zero_iff.mp hU)) φ
  · exact nhdValidOnFrame_axiomT_of_mem_self
      (fun w U hU ↦ h₂ w.2 _ (mem_nhdProdMap_one_iff.mp hU)) φ

/-- Preservation of $(\mathrm{T})$ under bimodal neighborhood products. -/
theorem nhdValidOnFrame_nhdProdMap_axiomT {τ₁ : Unit → W₁ → Filter W₁}
    {τ₂ : Unit → W₂ → Filter W₂} {p : P}
    (h₁ : (axiomT () (.var p) : Formula Unit P).NhdValidOnFrame τ₁)
    (h₂ : (axiomT () (.var p) : Formula Unit P).NhdValidOnFrame τ₂)
    (i : Fin 2) (φ : Formula (Fin 2) P) :
    (axiomT i φ).NhdValidOnFrame (nhdProdMap τ₁ τ₂) :=
  nhdValidOnFrame_nhdProdMap_axiomT_of_mem_self
    ((nhdValidOnFrame_axiomT_iff p).mp h₁)
    ((nhdValidOnFrame_axiomT_iff p).mp h₂) i φ

/-- Preservation of $(\mathrm{T})$ under full neighborhood products (frame-condition form). -/
theorem nhdValidOnFrame_nhdFullProdMap_axiomT_of_mem_self {τ₁ : Unit → W₁ → Filter W₁}
    {τ₂ : Unit → W₂ → Filter W₂}
    (h₁ : ∀ w₁ : W₁, ∀ U ∈ τ₁ () w₁, w₁ ∈ U)
    (h₂ : ∀ w₂ : W₂, ∀ V ∈ τ₂ () w₂, w₂ ∈ V)
    (i : Fin 3) (φ : Formula (Fin 3) P) :
    (axiomT i φ).NhdValidOnFrame (nhdFullProdMap τ₁ τ₂) := by
  refine fin3_cases
    (P := fun j ↦ (axiomT j φ).NhdValidOnFrame (nhdFullProdMap τ₁ τ₂)) ?_ ?_ ?_ i
  · refine nhdValidOnFrame_axiomT_of_mem_self (fun w U hU ↦ ?_) φ
    obtain ⟨A, hA, B, hB, hsub⟩ := mem_nhdFullProdMap_zero_iff.mp hU
    exact hsub ⟨h₁ w.1 A hA, h₂ w.2 B hB⟩
  · exact nhdValidOnFrame_axiomT_of_mem_self
      (fun w U hU ↦ h₁ w.1 _ (mem_nhdFullProdMap_one_iff.mp hU)) φ
  · exact nhdValidOnFrame_axiomT_of_mem_self
      (fun w U hU ↦ h₂ w.2 _ (mem_nhdFullProdMap_two_iff.mp hU)) φ

/-- Preservation of $(\mathrm{T})$ under full neighborhood products: if `τ₁` and `τ₂` validate
$(\mathrm{T})$, then `nhdFullProdMap τ₁ τ₂` validates $(\mathrm{T}_i)$ for all
$i \in \{0, 1, 2\}$. -/
theorem nhdValidOnFrame_nhdFullProdMap_axiomT {τ₁ : Unit → W₁ → Filter W₁}
    {τ₂ : Unit → W₂ → Filter W₂} {p : P}
    (h₁ : (axiomT () (.var p) : Formula Unit P).NhdValidOnFrame τ₁)
    (h₂ : (axiomT () (.var p) : Formula Unit P).NhdValidOnFrame τ₂)
    (i : Fin 3) (φ : Formula (Fin 3) P) :
    (axiomT i φ).NhdValidOnFrame (nhdFullProdMap τ₁ τ₂) :=
  nhdValidOnFrame_nhdFullProdMap_axiomT_of_mem_self
    ((nhdValidOnFrame_axiomT_iff p).mp h₁)
    ((nhdValidOnFrame_axiomT_iff p).mp h₂) i φ

/-- Validity of $(\mathrm{sub})$ on full neighborhood products of $(\mathrm{T})$-frames
(frame-condition form). -/
theorem nhdValidOnFrame_nhdFullProdMap_axiomSub_of_mem_self {τ₁ : Unit → W₁ → Filter W₁}
    {τ₂ : Unit → W₂ → Filter W₂}
    (h₁ : ∀ w₁ : W₁, ∀ U ∈ τ₁ () w₁, w₁ ∈ U)
    (h₂ : ∀ w₂ : W₂, ∀ V ∈ τ₂ () w₂, w₂ ∈ V)
    (φ : Formula (Fin 3) P) :
    (axiomSub 0 1 2 φ).NhdValidOnFrame (nhdFullProdMap τ₁ τ₂) := by
  refine nhdValidOnFrame_axiomSub_of_subset (fun w U hU ↦ ?_) φ
  obtain ⟨A, hA, B, hB, hsub⟩ := mem_nhdFullProdMap_zero_iff.mp hU
  refine ⟨mem_nhdFullProdMap_one_iff.mpr ?_, mem_nhdFullProdMap_two_iff.mpr ?_⟩
  · exact Filter.mem_of_superset hA fun x' hx' ↦ hsub ⟨hx', h₂ w.2 B hB⟩
  · exact Filter.mem_of_superset hB fun y' hy' ↦ hsub ⟨h₁ w.1 A hA, hy'⟩

/-- Validity of $(\mathrm{sub})$ on full neighborhood products of $(\mathrm{T})$-frames: if `τ₁`
and `τ₂` validate $(\mathrm{T})$, then `nhdFullProdMap τ₁ τ₂` validates
`Formula.axiomSub 0 1 2 φ`. -/
theorem nhdValidOnFrame_nhdFullProdMap_axiomSub {τ₁ : Unit → W₁ → Filter W₁}
    {τ₂ : Unit → W₂ → Filter W₂} {p : P}
    (h₁ : (axiomT () (.var p) : Formula Unit P).NhdValidOnFrame τ₁)
    (h₂ : (axiomT () (.var p) : Formula Unit P).NhdValidOnFrame τ₂)
    (φ : Formula (Fin 3) P) :
    (axiomSub 0 1 2 φ).NhdValidOnFrame (nhdFullProdMap τ₁ τ₂) :=
  nhdValidOnFrame_nhdFullProdMap_axiomSub_of_mem_self
    ((nhdValidOnFrame_axiomT_iff p).mp h₁)
    ((nhdValidOnFrame_axiomT_iff p).mp h₂) φ

/-- Preservation of $(\mathrm{D})$ under bimodal neighborhood products (frame-condition form). -/
theorem nhdValidOnFrame_nhdProdMap_axiomD_of_empty_notMem {τ₁ : Unit → W₁ → Filter W₁}
    {τ₂ : Unit → W₂ → Filter W₂}
    (h₁ : ∀ w₁ : W₁, (∅ : Set W₁) ∉ τ₁ () w₁)
    (h₂ : ∀ w₂ : W₂, (∅ : Set W₂) ∉ τ₂ () w₂)
    (i : Fin 2) (φ : Formula (Fin 2) P) :
    (axiomD i φ).NhdValidOnFrame (nhdProdMap τ₁ τ₂) := by
  refine fin2_cases (P := fun j ↦ (axiomD j φ).NhdValidOnFrame (nhdProdMap τ₁ τ₂)) ?_ ?_ i
  · exact nhdValidOnFrame_axiomD_of_empty_notMem
      (fun w hmem ↦ h₁ w.1 (mem_nhdProdMap_zero_iff.mp hmem)) φ
  · exact nhdValidOnFrame_axiomD_of_empty_notMem
      (fun w hmem ↦ h₂ w.2 (mem_nhdProdMap_one_iff.mp hmem)) φ

/-- Preservation of $(\mathrm{D})$ under bimodal neighborhood products. -/
theorem nhdValidOnFrame_nhdProdMap_axiomD {τ₁ : Unit → W₁ → Filter W₁}
    {τ₂ : Unit → W₂ → Filter W₂} {p : P}
    (h₁ : (axiomD () (.var p) : Formula Unit P).NhdValidOnFrame τ₁)
    (h₂ : (axiomD () (.var p) : Formula Unit P).NhdValidOnFrame τ₂)
    (i : Fin 2) (φ : Formula (Fin 2) P) :
    (axiomD i φ).NhdValidOnFrame (nhdProdMap τ₁ τ₂) :=
  nhdValidOnFrame_nhdProdMap_axiomD_of_empty_notMem
    ((nhdValidOnFrame_axiomD_iff p).mp h₁)
    ((nhdValidOnFrame_axiomD_iff p).mp h₂) i φ

/-- Preservation of $(\mathrm{D})$ under full neighborhood products (frame-condition form). -/
theorem nhdValidOnFrame_nhdFullProdMap_axiomD_of_empty_notMem {τ₁ : Unit → W₁ → Filter W₁}
    {τ₂ : Unit → W₂ → Filter W₂}
    (h₁ : ∀ w₁ : W₁, (∅ : Set W₁) ∉ τ₁ () w₁)
    (h₂ : ∀ w₂ : W₂, (∅ : Set W₂) ∉ τ₂ () w₂)
    (i : Fin 3) (φ : Formula (Fin 3) P) :
    (axiomD i φ).NhdValidOnFrame (nhdFullProdMap τ₁ τ₂) := by
  refine fin3_cases
    (P := fun j ↦ (axiomD j φ).NhdValidOnFrame (nhdFullProdMap τ₁ τ₂)) ?_ ?_ ?_ i
  · refine nhdValidOnFrame_axiomD_of_empty_notMem (fun w hmem ↦ ?_) φ
    obtain ⟨A, hA, B, hB, hsub⟩ := mem_nhdFullProdMap_zero_iff.mp hmem
    rcases Set.prod_eq_empty_iff.mp (Set.subset_empty_iff.mp hsub) with rfl | rfl
    · exact h₁ w.1 hA
    · exact h₂ w.2 hB
  · exact nhdValidOnFrame_axiomD_of_empty_notMem
      (fun w hmem ↦ h₁ w.1 (mem_nhdFullProdMap_one_iff.mp hmem)) φ
  · exact nhdValidOnFrame_axiomD_of_empty_notMem
      (fun w hmem ↦ h₂ w.2 (mem_nhdFullProdMap_two_iff.mp hmem)) φ

/-- Preservation of $(\mathrm{D})$ under full neighborhood products: if `τ₁` and `τ₂` validate
$(\mathrm{D})$, then `nhdFullProdMap τ₁ τ₂` validates $(\mathrm{D}_i)$ for all
$i \in \{0, 1, 2\}$. -/
theorem nhdValidOnFrame_nhdFullProdMap_axiomD {τ₁ : Unit → W₁ → Filter W₁}
    {τ₂ : Unit → W₂ → Filter W₂} {p : P}
    (h₁ : (axiomD () (.var p) : Formula Unit P).NhdValidOnFrame τ₁)
    (h₂ : (axiomD () (.var p) : Formula Unit P).NhdValidOnFrame τ₂)
    (i : Fin 3) (φ : Formula (Fin 3) P) :
    (axiomD i φ).NhdValidOnFrame (nhdFullProdMap τ₁ τ₂) :=
  nhdValidOnFrame_nhdFullProdMap_axiomD_of_empty_notMem
    ((nhdValidOnFrame_axiomD_iff p).mp h₁)
    ((nhdValidOnFrame_axiomD_iff p).mp h₂) i φ

end Formula

private lemma logicFusion_fullProd_subset_of {P : Type v}
    (L : Set (Formula Unit P)) {X : NeighborhoodFrame.{0, w₁} Unit}
    {Y : NeighborhoodFrame.{0, w₂} Unit}
    (h : ∀ i : Fin 3, L ⊆ nhdFrameLogic (fun _ : Unit ↦ (X.fullProd Y).nhds i)) :
    logicFusion (fun _ : Fin 3 ↦ L) ⊆ (X.fullProd Y).logic := by
  rw [logicFusion_def]
  refine normalLogicClosure_minimal ?_ (X.fullProd Y).isNormalLogic_logic
  rintro _ hmem
  rw [Set.mem_iUnion] at hmem
  rcases hmem with ⟨i, ψ, hψ, rfl⟩
  exact Formula.nhdValidOnFrame_mapModality_iff.mpr (h i hψ)

/-- The trimodal fusion $\mathbf{T} \otimes \mathbf{T} \otimes \mathbf{T}$ is valid on the full
neighborhood product of any two $\mathbf{T}$-frames. -/
theorem logicFusion_T_subset_fullProd_logic {P : Type v} [Nonempty P]
    {X : NeighborhoodFrame.{0, w₁} Unit} {Y : NeighborhoodFrame.{0, w₂} Unit}
    (hX : X ∈ nhdFrameClass.{0, v, w₁} (logicUniT : Set (Formula Unit P)))
    (hY : Y ∈ nhdFrameClass.{0, v, w₂} (logicUniT : Set (Formula Unit P))) :
    logicFusion (fun _ : Fin 3 ↦ (logicUniT : Set (Formula Unit P))) ⊆
      (X.fullProd Y).logic := by
  have h1 := logicUniT_subset_nhdFrameLogic_iff.mp hX
  have h2 := logicUniT_subset_nhdFrameLogic_iff.mp hY
  refine logicFusion_fullProd_subset_of _ fun i ↦ ?_
  rw [logicUniT_def]
  refine normalLogicClosure_minimal ?_ (isNormalLogic_nhdFrameLogic _)
  rintro _ ⟨ψ, rfl⟩
  rw [mem_nhdFrameLogic_iff, ← Formula.nhdValidOnFrame_mapModality_iff,
    Formula.mapModality_axiomT]
  exact Formula.nhdValidOnFrame_nhdFullProdMap_axiomT_of_mem_self h1 h2 i _

/-- The trimodal logic $(\mathbf{T} \otimes \mathbf{T} \otimes \mathbf{T}) \oplus (\mathrm{mix})$
is valid on the full neighborhood product of any two $\mathbf{T}$-frames. -/
theorem logicFusion_T_add_axiomMix_subset_fullProd_logic {P : Type v} (p : P)
    {X : NeighborhoodFrame.{0, w₁} Unit} {Y : NeighborhoodFrame.{0, w₂} Unit}
    (hX : X ∈ nhdFrameClass.{0, v, w₁} (logicUniT : Set (Formula Unit P)))
    (hY : Y ∈ nhdFrameClass.{0, v, w₂} (logicUniT : Set (Formula Unit P))) :
    logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniT : Set (Formula Unit P))))
      (Formula.axiomMix 0 1 2 (.var p)) ⊆ (X.fullProd Y).logic := by
  have : Nonempty P := ⟨p⟩
  rw [logicAdd_def]
  refine normalLogicClosure_minimal (Set.insert_subset ?_
    (logicFusion_T_subset_fullProd_logic hX hY)) (X.fullProd Y).isNormalLogic_logic
  exact Formula.nhdValidOnFrame_nhdFullProdMap_axiomMix X.nhds Y.nhds (.var p)

/-- The trimodal logic $(\mathbf{T} \otimes \mathbf{T} \otimes \mathbf{T}) \oplus (\mathrm{sub})$
is valid on the full neighborhood product of any two $\mathbf{T}$-frames. -/
theorem logicFusion_T_add_axiomSub_subset_fullProd_logic {P : Type v} (p : P)
    {X : NeighborhoodFrame.{0, w₁} Unit} {Y : NeighborhoodFrame.{0, w₂} Unit}
    (hX : X ∈ nhdFrameClass.{0, v, w₁} (logicUniT : Set (Formula Unit P)))
    (hY : Y ∈ nhdFrameClass.{0, v, w₂} (logicUniT : Set (Formula Unit P))) :
    logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniT : Set (Formula Unit P))))
      (Formula.axiomSub 0 1 2 (.var p)) ⊆ (X.fullProd Y).logic := by
  have : Nonempty P := ⟨p⟩
  rw [logicAdd_def]
  refine normalLogicClosure_minimal (Set.insert_subset ?_
    (logicFusion_T_subset_fullProd_logic hX hY)) (X.fullProd Y).isNormalLogic_logic
  exact Formula.nhdValidOnFrame_nhdFullProdMap_axiomSub_of_mem_self
    (logicUniT_subset_nhdFrameLogic_iff.mp hX)
    (logicUniT_subset_nhdFrameLogic_iff.mp hY) (.var p)

/-- The trimodal fusion $\mathbf{D} \otimes \mathbf{D} \otimes \mathbf{D}$ is valid on the full
neighborhood product of any two $\mathbf{D}$-frames. -/
theorem logicFusion_D_subset_fullProd_logic {P : Type v}
    {X : NeighborhoodFrame.{0, w₁} Unit} {Y : NeighborhoodFrame.{0, w₂} Unit}
    (hX : X ∈ nhdFrameClass.{0, v, w₁} (logicUniD : Set (Formula Unit P)))
    (hY : Y ∈ nhdFrameClass.{0, v, w₂} (logicUniD : Set (Formula Unit P))) :
    logicFusion (fun _ : Fin 3 ↦ (logicUniD : Set (Formula Unit P))) ⊆
      (X.fullProd Y).logic := by
  have h1 := logicUniD_subset_nhdFrameLogic_iff.mp hX
  have h2 := logicUniD_subset_nhdFrameLogic_iff.mp hY
  refine logicFusion_fullProd_subset_of _ fun i ↦ ?_
  rw [logicUniD_def]
  refine normalLogicClosure_minimal ?_ (isNormalLogic_nhdFrameLogic _)
  rintro _ ⟨ψ, rfl⟩
  rw [mem_nhdFrameLogic_iff, ← Formula.nhdValidOnFrame_mapModality_iff,
    Formula.mapModality_axiomD]
  exact Formula.nhdValidOnFrame_nhdFullProdMap_axiomD_of_empty_notMem h1 h2 i _

/-- The trimodal logic $(\mathbf{D} \otimes \mathbf{D} \otimes \mathbf{D}) \oplus (\mathrm{mix})$
is valid on the full neighborhood product of any two $\mathbf{D}$-frames. -/
theorem logicFusion_D_add_axiomMix_subset_fullProd_logic {P : Type v} (p : P)
    {X : NeighborhoodFrame.{0, w₁} Unit} {Y : NeighborhoodFrame.{0, w₂} Unit}
    (hX : X ∈ nhdFrameClass.{0, v, w₁} (logicUniD : Set (Formula Unit P)))
    (hY : Y ∈ nhdFrameClass.{0, v, w₂} (logicUniD : Set (Formula Unit P))) :
    logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniD : Set (Formula Unit P))))
      (Formula.axiomMix 0 1 2 (.var p)) ⊆ (X.fullProd Y).logic := by
  rw [logicAdd_def]
  refine normalLogicClosure_minimal (Set.insert_subset ?_
    (logicFusion_D_subset_fullProd_logic hX hY)) (X.fullProd Y).isNormalLogic_logic
  exact Formula.nhdValidOnFrame_nhdFullProdMap_axiomMix X.nhds Y.nhds (.var p)

/-- Lower bound for $\mathbf{T} \times_n^+ \mathbf{T}$:
$(\mathbf{T} \otimes \mathbf{T} \otimes \mathbf{T}) \oplus (\mathrm{mix}) \subseteq
\mathbf{T} \times_n^+ \mathbf{T}$. -/
theorem logicFusion_T_add_axiomMix_subset_nhdFullProdLogic {P : Type v} (p : P) :
    logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniT : Set (Formula Unit P))))
      (Formula.axiomMix 0 1 2 (.var p)) ⊆
        nhdFullProdLogic.{v, w} logicUniT logicUniT := by
  rw [logicAdd_def]
  refine normalLogicClosure_minimal ?_ (isNormalLogic_nhdFullProdLogic _ _)
  intro φ hφ
  rw [mem_nhdFullProdLogic_iff]
  intro X hX Y hY
  exact logicFusion_T_add_axiomMix_subset_fullProd_logic p hX hY
    (subset_normalLogicClosure _ hφ)

/-- Lower bound including $(\mathrm{sub})$ for $\mathbf{T} \times_n^+ \mathbf{T}$:
$(\mathbf{T} \otimes \mathbf{T} \otimes \mathbf{T}) \oplus (\mathrm{sub}) \subseteq
\mathbf{T} \times_n^+ \mathbf{T}$. -/
theorem logicFusion_T_add_axiomSub_subset_nhdFullProdLogic {P : Type v} (p : P) :
    logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniT : Set (Formula Unit P))))
      (Formula.axiomSub 0 1 2 (.var p)) ⊆
        nhdFullProdLogic.{v, w} logicUniT logicUniT := by
  rw [logicAdd_def]
  refine normalLogicClosure_minimal ?_ (isNormalLogic_nhdFullProdLogic _ _)
  intro φ hφ
  rw [mem_nhdFullProdLogic_iff]
  intro X hX Y hY
  exact logicFusion_T_add_axiomSub_subset_fullProd_logic p hX hY
    (subset_normalLogicClosure _ hφ)

/-- Lower bound for $\mathbf{D} \times_n^+ \mathbf{D}$:
$(\mathbf{D} \otimes \mathbf{D} \otimes \mathbf{D}) \oplus (\mathrm{mix}) \subseteq
\mathbf{D} \times_n^+ \mathbf{D}$. -/
theorem logicFusion_D_add_axiomMix_subset_nhdFullProdLogic {P : Type v} (p : P) :
    logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniD : Set (Formula Unit P))))
      (Formula.axiomMix 0 1 2 (.var p)) ⊆
        nhdFullProdLogic.{v, w} logicUniD logicUniD := by
  rw [logicAdd_def]
  refine normalLogicClosure_minimal ?_ (isNormalLogic_nhdFullProdLogic _ _)
  intro φ hφ
  rw [mem_nhdFullProdLogic_iff]
  intro X hX Y hY
  exact logicFusion_D_add_axiomMix_subset_fullProd_logic p hX hY
    (subset_normalLogicClosure _ hφ)

end ProductValidity

section NonVacuityAndCounterexamples

/-! ### Non-Vacuity Witnesses and Failure of `(sub)` Over `D ×_n^+ D` -/

/-- Non-Kripke nontrivial full neighborhood product witness: the neighborhood frame on $\mathbb{N}$
assigning to each $n$ all cofinite sets containing $n$ is a non-Kripke $\mathbf{T}$-frame whose
full product `X.fullProd X` is nontrivial, non-Kripke, and validates
$(\mathbf{T} \otimes \mathbf{T} \otimes \mathbf{T}) \oplus (\mathrm{mix})$ and $(\mathrm{sub})$. -/
theorem exists_nontrivial_fullProd_logicUniT_not_kripke :
    ∃ (X : NeighborhoodFrame.{0, 0} Unit) (_ : Nontrivial X.World),
      (logicUniT : Set (Formula Unit ℕ)) ⊆ X.logic ∧
        (∀ R : Unit → SetRel X.World X.World, X.nhds ≠ kripkeToNhd R) ∧
        (∀ R : Fin 3 → SetRel (X.fullProd X).World (X.fullProd X).World,
          (X.fullProd X).nhds ≠ kripkeToNhd R) ∧
        logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniT : Set (Formula Unit ℕ))))
          (Formula.axiomMix 0 1 2 (.var 0)) ⊆ (X.fullProd X).logic ∧
        (Formula.axiomSub 0 1 2 (.var 0) : Formula (Fin 3) ℕ) ∈ (X.fullProd X).logic := by
  let reflCofinite : ℕ → Filter ℕ := fun x ↦
    { sets := {U : Set ℕ | x ∈ U ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ∈ U}
      univ_sets := ⟨Set.mem_univ x, 0, fun _ _ ↦ Set.mem_univ _⟩
      sets_of_superset := fun ⟨hx, N, hN⟩ hsub ↦ ⟨hsub hx, N, fun n hn ↦ hsub (hN n hn)⟩
      inter_sets := fun ⟨hx₁, N₁, h1⟩ ⟨hx₂, N₂, h2⟩ ↦
        ⟨⟨hx₁, hx₂⟩, max N₁ N₂, fun n hn ↦ ⟨h1 n ((le_max_left N₁ N₂).trans hn),
          h2 n ((le_max_right N₁ N₂).trans hn)⟩⟩ }
  let τ₁ : Unit → ℕ → Filter ℕ := fun _ ↦ reflCofinite
  let X : NeighborhoodFrame.{0, 0} Unit :=
    { World := ℕ, nonempty := ⟨0⟩, nhds := τ₁ }
  have hXT : (logicUniT : Set (Formula Unit ℕ)) ⊆ X.logic := by
    rw [NeighborhoodFrame.logic_def, logicUniT_subset_nhdFrameLogic_iff]
    exact fun w _ hU ↦ hU.1
  refine ⟨X, inferInstance, hXT, fun R heq ↦ ?_, fun R heq ↦ ?_,
    logicFusion_T_add_axiomMix_subset_fullProd_logic 0 hXT hXT,
    logicFusion_T_add_axiomSub_subset_fullProd_logic 0 hXT hXT
      (subset_normalLogicClosure _ (Set.mem_insert _ _))⟩
  · have hfn : X.nhds () 0 = kripkeToNhd R () 0 := congrFun (congrFun heq ()) 0
    let S : Set ℕ := {v : ℕ | (0, v) ∈ R ()}
    have hS : S ∈ X.nhds () 0 := by rw [hfn]; exact mem_kripkeToNhd_iff.mpr fun _ hv ↦ hv
    rcases hS with ⟨h0S, N, hN⟩
    have hmS : N + 1 ∈ S := hN (N + 1) (by omega)
    have hSdiff : S \ {N + 1} ∈ X.nhds () 0 :=
      ⟨⟨h0S, fun heq0 ↦ by simp only [Set.mem_singleton_iff] at heq0; omega⟩,
        N + 2, fun n hn ↦ ⟨hN n (by omega),
          fun heqm ↦ by simp only [Set.mem_singleton_iff] at heqm; omega⟩⟩
    rw [hfn] at hSdiff
    exact (mem_kripkeToNhd_iff.mp hSdiff (N + 1) hmS).2 rfl
  · have hfn : (X.fullProd X).nhds 1 (0, 0) = kripkeToNhd R 1 (0, 0) :=
      congrFun (congrFun heq 1) (0, 0)
    let S : Set (ℕ × ℕ) := {v : ℕ × ℕ | ((0, 0), v) ∈ R 1}
    have hS : S ∈ nhdFullProdMap τ₁ τ₁ 1 (0, 0) := by
      change S ∈ (X.fullProd X).nhds 1 (0, 0)
      rw [hfn]
      exact mem_kripkeToNhd_iff.mpr fun _ hv ↦ hv
    rw [mem_nhdFullProdMap_one_iff] at hS
    rcases hS with ⟨h0S, N, hN⟩
    have hmS : (N + 1, 0) ∈ S := hN (N + 1) (by omega)
    have hSdiff : S \ {(N + 1, 0)} ∈ nhdFullProdMap τ₁ τ₁ 1 (0, 0) := by
      rw [mem_nhdFullProdMap_one_iff]
      refine ⟨⟨h0S, fun heq0 ↦ by
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at heq0
        have hne := heq0.1; omega⟩,
        N + 2, fun n hn ↦ ⟨hN n (by omega), fun heqm ↦ by
          simp only [Set.mem_singleton_iff, Prod.mk.injEq] at heqm
          have hne := heqm.1; omega⟩⟩
    have hSdiff' : S \ {(N + 1, 0)} ∈ (X.fullProd X).nhds 1 (0, 0) := hSdiff
    rw [hfn] at hSdiff'
    exact (mem_kripkeToNhd_iff.mp hSdiff' (N + 1, 0) hmS).2 rfl

/-- Non-vacuity and separation witness for serial full products: the 2-cycle Kripke frames on
`Bool` validate $\mathbf{D}$ on both factors (and hence $(\mathbf{D} \otimes \mathbf{D} \otimes
\mathbf{D}) \oplus (\mathrm{mix})$ on their full product) while falsifying $(\mathrm{sub})$ on
both their full Kripke product and the induced full neighborhood product. -/
theorem exists_nontrivial_kripkeFullProd_logicUniD_not_axiomSub {P : Type v} (p : P) :
    ∃ (F₁ F₂ : KripkeFrame.{0, 0} Unit) (_ : Nontrivial F₁.World) (_ : Nontrivial F₂.World),
      (logicUniD : Set (Formula Unit P)) ⊆ F₁.logic ∧
        (logicUniD : Set (Formula Unit P)) ⊆ F₂.logic ∧
        logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniD : Set (Formula Unit P))))
          (Formula.axiomMix 0 1 2 (.var p)) ⊆ (F₁.fullProd F₂).logic ∧
        ¬ (Formula.axiomSub 0 1 2 (.var p)).KripkeValidOnFrame (F₁.fullProd F₂).rel ∧
        ¬ (Formula.axiomSub 0 1 2 (.var p)).NhdValidOnFrame
          (F₁.toNeighborhood.fullProd F₂.toNeighborhood).nhds := by
  let twoCycle : KripkeFrame.{0, 0} Unit :=
    { World := Bool, nonempty := ⟨false⟩, rel := fun _ ↦ {q : Bool × Bool | q.2 = !q.1} }
  have hD : (logicUniD : Set (Formula Unit P)) ⊆ twoCycle.logic := by
    rw [KripkeFrame.logic_def, logicUniD_subset_kripkeFrameLogic_iff]
    exact fun b ↦ ⟨!b, rfl⟩
  have hnot : ¬ (Formula.axiomSub 0 1 2 (.var p)).KripkeValidOnFrame
      (twoCycle.fullProd twoCycle).rel := by
    intro h
    let V : P → Set (Bool × Bool) := fun _ ↦ {(true, true)}
    have hsat : (Formula.axiomSub 0 1 2 (.var p)).KripkeSatisfies
        (kripkeFullProdRel twoCycle.rel twoCycle.rel) V (false, false) :=
      h V (false, false)
    simp only [Formula.axiomSub_def, Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_and,
      Formula.kripkeSatisfies_box, Formula.kripkeSatisfies_var] at hsat
    have hbox0 : ∀ v : Bool × Bool,
        ((false, false), v) ∈ kripkeFullProdRel twoCycle.rel twoCycle.rel 0 → v ∈ V p := by
      intro ⟨x', y'⟩ hv
      rw [mem_kripkeFullProdRel_zero_iff] at hv
      have hx' : x' = true := hv.1
      have hy' : y' = true := hv.2
      subst hx'; subst hy'
      exact Set.mem_singleton _
    have h12 := hsat hbox0
    have htf : (true, false) ∈ V p := h12.1 (true, false) (by simp [twoCycle])
    simp only [V, Set.mem_singleton_iff, Prod.mk.injEq] at htf
    exact Bool.noConfusion htf.2
  have hnotNhd : ¬ (Formula.axiomSub 0 1 2 (.var p)).NhdValidOnFrame
      (twoCycle.toNeighborhood.fullProd twoCycle.toNeighborhood).nhds := by
    change Formula.axiomSub 0 1 2 (.var p) ∉
      (twoCycle.toNeighborhood.fullProd twoCycle.toNeighborhood).logic
    rw [KripkeFrame.toNeighborhood_fullProd, KripkeFrame.logic_toNeighborhood,
      KripkeFrame.mem_logic_iff]
    exact hnot
  have hsubMix : logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniD : Set (Formula Unit P))))
      (Formula.axiomMix 0 1 2 (.var p)) ⊆ (twoCycle.fullProd twoCycle).logic := by
    have h := logicFusion_D_add_axiomMix_subset_fullProd_logic p
      (KripkeFrame.toNeighborhood_mem_nhdFrameClass_iff.mpr hD)
      (KripkeFrame.toNeighborhood_mem_nhdFrameClass_iff.mpr hD)
    rwa [KripkeFrame.toNeighborhood_fullProd, KripkeFrame.logic_toNeighborhood] at h
  exact ⟨twoCycle, twoCycle, inferInstance, inferInstance, hD, hD, hsubMix, hnot, hnotNhd⟩

/-- Separation of $(\mathrm{sub})$ from $\mathbf{D} \times_n^+ \mathbf{D}$:
$\mathrm{sub}_{0, 1, 2}(p) \notin \mathbf{D} \times_n^+ \mathbf{D}$ for every variable type `P`,
variable `p : P`, and world universe `w`. -/
theorem axiomSub_notMem_nhdFullProdLogic_D {P : Type v} (p : P) :
    Formula.axiomSub 0 1 2 (.var p) ∉
      nhdFullProdLogic.{v, w} (logicUniD : Set (Formula Unit P)) logicUniD := by
  intro hmem
  obtain ⟨F₁, F₂, _, _, h1, h2, _, _, hnotNhd⟩ :=
    exists_nontrivial_kripkeFullProd_logicUniD_not_axiomSub p
  have hmem0 : Formula.axiomSub 0 1 2 (.var p) ∈
      nhdFullProdLogic.{v, 0} (logicUniD : Set (Formula Unit P)) logicUniD :=
    nhdFullProdLogic_antitone_universe.{v, 0, w} _ _ hmem
  have hval := (mem_nhdFullProdLogic_iff.mp hmem0)
    F₁.toNeighborhood (KripkeFrame.toNeighborhood_mem_nhdFrameClass_iff.mpr h1)
    F₂.toNeighborhood (KripkeFrame.toNeighborhood_mem_nhdFrameClass_iff.mpr h2)
  exact hnotNhd hval

/-- Negative benchmark showing $(\mathrm{mix})$ does not follow from
$\mathbf{T} \otimes \mathbf{T} \otimes \mathbf{T}$ alone on arbitrary trimodal
neighborhood frames. -/
theorem exists_nontrivial_trimodal_logicUniT_not_axiomMix {P : Type v} (p : P) :
    ∃ (X : NeighborhoodFrame.{0, 0} (Fin 3)) (_ : Nontrivial X.World),
      (logicFusion (fun _ : Fin 3 ↦ (logicUniT : Set (Formula Unit P))) ⊆ X.logic) ∧
        ¬ (Formula.axiomMix 0 1 2 (.var p)).NhdValidOnFrame X.nhds := by
  let τ : Fin 3 → Bool → Filter Bool := fun i b ↦
    match i.val with
    | 0 => pure b
    | _ => ⊤
  let X : NeighborhoodFrame.{0, 0} (Fin 3) :=
    { World := Bool, nonempty := ⟨false⟩, nhds := τ }
  have hT : logicFusion (fun _ : Fin 3 ↦ (logicUniT : Set (Formula Unit P))) ⊆ X.logic := by
    rw [logicFusion_def]
    refine normalLogicClosure_minimal ?_ X.isNormalLogic_logic
    rintro _ hmem
    rw [Set.mem_iUnion] at hmem
    rcases hmem with ⟨i, ψ, hψ, rfl⟩
    rw [NeighborhoodFrame.mem_logic_iff, Formula.nhdValidOnFrame_mapModality_iff]
    have : Nonempty P := ⟨p⟩
    refine (logicUniT_subset_nhdFrameLogic_iff.mpr fun w U hU ↦ ?_) hψ
    refine fin3_cases (P := fun j ↦ ∀ U ∈ X.nhds j w, w ∈ U)
      (fun U hU ↦ hU) (fun U hU ↦ by rw [Filter.mem_top.mp hU]; exact Set.mem_univ w)
      (fun U hU ↦ by rw [Filter.mem_top.mp hU]; exact Set.mem_univ w) i U hU
  refine ⟨X, inferInstance, hT, fun hmix ↦ ?_⟩
  have hiff := (Formula.nhdValidOnFrame_axiomMix_iff p).mp hmix false {false}
    (by simp [X, τ])
  have htop := Filter.mem_top.mp hiff.1
  have hmem : true ∈ {v : Bool | {false} ∈ X.nhds 2 v} := by rw [htop]; trivial
  have hsub : ({false} : Set Bool) = Set.univ := Filter.mem_top.mp hmem
  have ht : (true : Bool) ∈ ({false} : Set Bool) := by rw [hsub]; trivial
  simp at ht

end NonVacuityAndCounterexamples

end MultiModal
