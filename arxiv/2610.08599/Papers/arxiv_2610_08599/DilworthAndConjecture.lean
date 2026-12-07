module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu Mandal, Pallabi Manna, "The
   Distance Laplacian and Distance Signless Laplacian Spectra of $\mathcal{C}$-Graphs",
   arXiv:2610.08599, https://arxiv.org/abs/2610.08599. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.LaplacianZero
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import PaperLib.Order.UpperLower.Dilworth
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Antisymmetrization
public import Papers.arxiv_2610_08599.CGraph
public import Papers.arxiv_2610_08599.DiameterAndMaster
public import Papers.arxiv_2610_08599.DistanceSignlessLaplacian

import Papers.arxiv_2610_08599.LaplacianSpectrum
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Dilworth Number, Lou--Lin Multiplicity Bound, and Distance Signless Laplacian Conjecture

This module formalizes Section 5 of `arXiv:2610.08599`:
1. Vicinal preorder & Dilworth number (`vicinalLE`, `VicinalPoset`, `dilworthNumber`, sum/join).
2. Lou--Lin Theorem (`Theorem 5.2`) via `cographDistApprox`, twin-pair inertia, and `IsCotree`.
3. Trivial sets (`distLapTrivialSet`, `distSignlessLapTrivialSet`) and `Theorem 5.3`.
4. Worked counterexample (`Example 5.4`) on `C(1, 3, 1, 2)` and `Conjecture 5.5`.

## Main declarations

- Vicinal & Dilworth: `vicinalLE`, `vicinalPreorder`, `VicinalVertex`, `VicinalPoset`,
  `toVicinalPoset`, `dilworthNumber`, `dilworthNumber_eq_minChainCover`, `dilworthNumber_compl`,
  `one_le_dilworthNumber`, `dilworthNumber_bot`, `dilworthNumber_top`, `dilworthNumber_induce_le`,
  `Embedding.dilworthNumber_le`, `Iso.dilworthNumber_eq`, `dilworthNumber_{sum,join}_of_*`
- Lou--Lin (`Theorem 5.2`): `cographDistApprox`, `distanceMatrix_eq_cographDistApprox`,
  `no_dist_eigenvalue_Ioo_neg_two_neg_one`, `mult_cographDistApprox_add_le_dilworthNumber`,
  `mult_dist_eigenvalue_le_dilworthNumber`, `louLin_distanceMatrix`
- Trivial sets, `Theorem 5.3`, example & conjecture: `distLapTrivialSet`,
  `distSignlessLapTrivialSet`, `distLap_nonTrivial_multiplicity_eq_one`, `ex_1_3_1_2_*`,
  `ConjDQDilworth`, `conjDQDilworth_def`, `ex_1_3_1_2_attains_conjDQDilworth`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_08599

open scoped Matrix Polynomial

/-! ### 1. Vicinal Preorder and Dilworth Number -/
section VicinalPreorderAndDilworth
open SimpleGraph

/-- The vicinal preorder `u ≼ v` on a simple graph `G`: `N_G(u) ⊆ N_G[v]`. -/
@[expose]
def vicinalLE {V : Type*} (G : SimpleGraph V) (u v : V) : Prop := G.NeighborDominates v u
/-- Definitional unfolding of `vicinalLE`. -/
theorem vicinalLE_def {V : Type*} (G : SimpleGraph V) (u v : V) :
    vicinalLE G u v ↔ G.NeighborDominates v u := Iff.rfl
/-- Neighbor-set characterization of `vicinalLE`: `∀ w, G.Adj u w → w = v ∨ G.Adj v w`. -/
theorem vicinalLE_iff {V : Type*} {G : SimpleGraph V} {u v : V} :
    vicinalLE G u v ↔ ∀ w, G.Adj u w → w = v ∨ G.Adj v w := G.neighborDominates_def v u
/-- Reflexivity of the vicinal preorder. -/
@[simp] theorem vicinalLE_refl {V : Type*} (G : SimpleGraph V) (u : V) : vicinalLE G u u :=
  G.neighborDominates_self u
/-- Transitivity of the vicinal preorder. -/
theorem vicinalLE_trans {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : vicinalLE G u v) (hvw : vicinalLE G v w) : vicinalLE G u w :=
  NeighborDominates.trans hvw huv
/-- Closed-neighborhood characterization when `G.Adj u v` vs open-neighborhood otherwise. -/
theorem vicinalLE_iff_adj_not_adj {V : Type*} {G : SimpleGraph V} {u v : V} :
    vicinalLE G u v ↔ (G.Adj u v → ∀ w, w = u ∨ G.Adj u w → w = v ∨ G.Adj v w) ∧
      (¬ G.Adj u v → ∀ w, G.Adj u w → G.Adj v w) := by
  rw [vicinalLE_iff]; exact ⟨fun h ↦ ⟨fun huv w hw ↦ hw.elim (fun e ↦ Or.inr (e ▸ huv.symm))
    (h w), fun hn w huw ↦ (h w huw).resolve_left fun e ↦ hn (e ▸ huw)⟩, fun ⟨ha, hna⟩ w huw ↦
    (em (G.Adj u v)).elim (fun huv ↦ ha huv w (Or.inr huw)) fun huv ↦ Or.inr (hna huv w huw)⟩
/-- Graph complementation reverses `vicinalLE`. -/
@[simp] theorem vicinalLE_compl_iff {V : Type*} {G : SimpleGraph V} {u v : V} :
    vicinalLE Gᶜ u v ↔ vicinalLE G v u := by
  have aux (H : SimpleGraph V) {a b : V} (hab : vicinalLE Hᶜ a b) : vicinalLE H b a := fun w hbw ↦
    (em (w = a)).elim Or.inl fun hwa ↦ (em (H.Adj a w)).elim Or.inr fun haw ↦
      ((vicinalLE_iff.mp hab) w ⟨Ne.symm hwa, haw⟩).elim
        (fun h ↦ absurd (h ▸ hbw) (H.loopless.irrefl w)) (fun h ↦ absurd hbw h.2)
  exact ⟨aux G, fun h ↦ aux Gᶜ (by simpa using h)⟩
/-- Graph isomorphisms preserve and reflect `vicinalLE`. -/
theorem Iso.vicinalLE_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {u v : V} : vicinalLE H (e u) (e v) ↔ vicinalLE G u v := e.neighborDominates_iff
/-- Induced graph embeddings reflect `vicinalLE` from target to source. -/
theorem Embedding.vicinalLE_of_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {u v : V} (h : vicinalLE H (f u) (f v)) : vicinalLE G u v := fun w huw ↦
  (vicinalLE_iff.mp h (f w) (f.map_adj_iff.mpr huw)).elim (fun e ↦ Or.inl (f.injective e))
    (fun hadj ↦ Or.inr (f.map_adj_iff.mp hadj))

/-- Explicit `Preorder V` record induced by `vicinalLE G` (not registered globally on `V`). -/
@[instance_reducible] def vicinalPreorder {V : Type*} (G : SimpleGraph V) : Preorder V where
  le := vicinalLE G; le_refl := vicinalLE_refl G; le_trans _ _ _ := vicinalLE_trans
/-- Wrapper type carrying the vicinal preorder of `G`. -/
@[ext] structure VicinalVertex {V : Type*} (_G : SimpleGraph V) where
  /-- Underlying graph vertex. -/
  val : V
/-- Canonical `Preorder` on `VicinalVertex G` given by `vicinalLE G`. -/
instance instPreorderVicinalVertex {V : Type*} (G : SimpleGraph V) :
    Preorder (VicinalVertex G) where
  le u v := vicinalLE G u.val v.val
  le_refl u := vicinalLE_refl G u.val; le_trans _ _ _ := vicinalLE_trans
/-- Canonical `Fintype` instance on `VicinalVertex G`. -/
noncomputable instance instFintypeVicinalVertex {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype (VicinalVertex G) :=
  Fintype.ofEquiv V ⟨VicinalVertex.mk, VicinalVertex.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
/-- The vicinal poset `Antisymmetrization (VicinalVertex G) (· ≤ ·)` associated to `G`. -/
abbrev VicinalPoset {V : Type*} (G : SimpleGraph V) : Type _ :=
  Antisymmetrization (VicinalVertex G) (· ≤ ·)
/-- Canonical `Fintype` instance on `VicinalPoset G`. -/
noncomputable instance instFintypeVicinalPoset {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype (VicinalPoset G) := @Fintype.ofFinite _ (Finite.of_surjective
  (toAntisymmetrization (α := VicinalVertex G) (· ≤ ·)) Quotient.mk_surjective)
/-- Canonical projection from `V` onto `VicinalPoset G`. -/
@[expose]
def toVicinalPoset {V : Type*} (G : SimpleGraph V) (v : V) : VicinalPoset G :=
  toAntisymmetrization (· ≤ ·) ⟨v⟩
/-- Order characterization of `toVicinalPoset`. -/
@[simp] theorem toVicinalPoset_le_iff {V : Type*} {G : SimpleGraph V} {u v : V} :
    toVicinalPoset G u ≤ toVicinalPoset G v ↔ vicinalLE G u v := Iff.rfl
/-- Equality characterization of `toVicinalPoset`. -/
@[simp] theorem toVicinalPoset_eq_iff {V : Type*} {G : SimpleGraph V} {u v : V} :
    toVicinalPoset G u = toVicinalPoset G v ↔ vicinalLE G u v ∧ vicinalLE G v u := Quotient.eq
/-- Surjectivity of `toVicinalPoset G`. -/
theorem toVicinalPoset_surjective {V : Type*} (G : SimpleGraph V) :
    Function.Surjective (toVicinalPoset G) :=
  fun q ↦ let ⟨x, hx⟩ := Quotient.exists_rep q; ⟨x.val, hx⟩

/-- The **Dilworth number** `∇(G)` of a finite simple graph `G`. -/
@[expose]
noncomputable def dilworthNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Order.antichainWidth (VicinalPoset G)
/-- Definitional unfolding of `dilworthNumber`. -/
theorem dilworthNumber_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    dilworthNumber G = Order.antichainWidth (VicinalPoset G) := rfl
/-- Dilworth duality: `dilworthNumber G = Order.minChainCover (VicinalPoset G)`. -/
theorem dilworthNumber_eq_minChainCover {V : Type*} [Fintype V] (G : SimpleGraph V) :
    dilworthNumber G = Order.minChainCover (VicinalPoset G) :=
  (Order.minChainCover_eq_antichainWidth (VicinalPoset G)).symm
/-- Every `vicinalLE G`-antichain `A : Finset V` has cardinality at most `dilworthNumber G`. -/
theorem card_le_dilworthNumber_of_isAntichain {V : Type*} [Fintype V] {G : SimpleGraph V}
    {A : Finset V} (hA : IsAntichain (vicinalLE G) (A : Set V)) : A.card ≤ dilworthNumber G := by
  classical
  rw [dilworthNumber_def, ← Finset.card_image_of_injOn fun _ hu _ hv e ↦
    by_contra fun hne ↦ hA hu hv hne (toVicinalPoset_eq_iff.mp e).1]
  refine Order.card_le_antichainWidth ?_
  rw [Finset.coe_image]; rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne hle
  exact hA hu hv (mt (congrArg _) hne) (toVicinalPoset_le_iff.mp hle)
/-- Existence of a `vicinalLE G`-antichain `A : Finset V` of cardinality `dilworthNumber G`. -/
theorem exists_isAntichain_vicinalLE_card_eq_dilworthNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ∃ A : Finset V, IsAntichain (vicinalLE G) (A : Set V) ∧ A.card = dilworthNumber G := by
  classical
  obtain ⟨B, hB, hcard⟩ := Order.exists_isAntichain_card_eq_antichainWidth (VicinalPoset G)
  choose f hf using toVicinalPoset_surjective G
  refine ⟨B.image f, ?_, by rw [Finset.card_image_of_injOn
    fun p _ q _ e ↦ hf p ▸ hf q ▸ congrArg (toVicinalPoset G) e, hcard]; rfl⟩
  rw [Finset.coe_image]; rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne hle
  exact hB hp hq (mt (congrArg f) hne) (by dsimp only; rwa [← hf p, ← hf q])
/-- Any cover of `V` by `vicinalLE G`-chains upper-bounds `dilworthNumber G`. -/
theorem dilworthNumber_le_card_of_chain_cover {V : Type*} [Fintype V] {G : SimpleGraph V}
    {𝒞 : Finset (Finset V)} (hchain : ∀ C ∈ 𝒞, IsChain (vicinalLE G) (C : Set V))
    (hcov : ∀ v : V, ∃ C ∈ 𝒞, v ∈ C) : dilworthNumber G ≤ 𝒞.card := by classical
  refine (Order.antichainWidth_le_card_of_isChainCover
    (𝒞 := 𝒞.image (Finset.image (toVicinalPoset G))) ⟨fun D hD ↦ ?_, fun q ↦ ?_⟩).trans
    Finset.card_image_le
  · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD; rw [Finset.coe_image]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne; exact hchain C hC hu hv (mt (congrArg _) hne)
  · obtain ⟨v, rfl⟩ := toVicinalPoset_surjective G q; obtain ⟨C, hC, hv⟩ := hcov v
    exact ⟨_, Finset.mem_image_of_mem _ hC, Finset.mem_image_of_mem _ hv⟩
/-- Existence of a `vicinalLE G`-chain cover of `V` with cardinality at most `dilworthNumber G`. -/
theorem exists_chain_cover_vicinalLE_card_le_dilworthNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ∃ 𝒞 : Finset (Finset V), 𝒞.card ≤ dilworthNumber G ∧
      (∀ C ∈ 𝒞, C.Nonempty ∧ IsChain (vicinalLE G) (C : Set V)) ∧ ∀ v : V, ∃ C ∈ 𝒞, v ∈ C := by
  classical
  obtain ⟨𝒟, hcard, hpart⟩ := Order.exists_chain_partition_card_eq_antichainWidth (VicinalPoset G)
  let pull (D : Finset (VicinalPoset G)) := Finset.univ.filter (fun v ↦ toVicinalPoset G v ∈ D)
  refine ⟨𝒟.image pull, Finset.card_image_le.trans hcard.le, fun C hC ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨q, hqD⟩ := (hpart.1 D hD).1; obtain ⟨v₀, rfl⟩ := toVicinalPoset_surjective G q
    exact ⟨⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqD⟩⟩, fun u hu v hv _ ↦
      (em (toVicinalPoset G u = toVicinalPoset G v)).elim
        (fun h ↦ Or.inl (toVicinalPoset_eq_iff.mp h).1)
        (fun h ↦ (hpart.1 D hD).2 (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 h)⟩
  · obtain ⟨D, hD, hvD⟩ := hpart.2.2 (toVicinalPoset G v)
    exact ⟨pull D, Finset.mem_image_of_mem pull hD, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvD⟩⟩
/-- Complement invariance of the Dilworth number: `dilworthNumber Gᶜ = dilworthNumber G`. -/
@[simp] theorem dilworthNumber_compl {V : Type*} [Fintype V] (G : SimpleGraph V) :
    dilworthNumber Gᶜ = dilworthNumber G := by
  have hle (H : SimpleGraph V) : dilworthNumber Hᶜ ≤ dilworthNumber H := by
    obtain ⟨A, hA, hc⟩ := exists_isAntichain_vicinalLE_card_eq_dilworthNumber Hᶜ
    exact hc ▸ card_le_dilworthNumber_of_isAntichain
      fun u hu v hv hne hle ↦ hA hv hu hne.symm (vicinalLE_compl_iff.mpr hle)
  exact le_antisymm (hle G) (by simpa using hle Gᶜ)
/-- Every nonempty finite simple graph has `1 ≤ dilworthNumber G`. -/
theorem one_le_dilworthNumber {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ dilworthNumber G := let ⟨v⟩ := ‹Nonempty V›
  @Order.antichainWidth_pos_of_nonempty (VicinalPoset G) _ _ ⟨toVicinalPoset G v⟩
/-- `dilworthNumber G = 0` if and only if `V` is empty. -/
@[simp] theorem dilworthNumber_eq_zero_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    dilworthNumber G = 0 ↔ IsEmpty V :=
  ⟨fun h0 ↦ ⟨fun v ↦ by have h1 := @one_le_dilworthNumber V _ ⟨v⟩ G; omega⟩, fun hempty ↦
    have hE : IsEmpty (VicinalPoset G) :=
      ⟨fun q ↦ (toVicinalPoset_surjective G q).elim fun v _ ↦ hempty.false v⟩
    Nat.eq_zero_of_le_zero ((Order.antichainWidth_le_card _).trans_eq Fintype.card_eq_zero)⟩
/-- Every nonempty finite edgeless graph `⊥` has `dilworthNumber ⊥ = 1`. -/
@[simp] theorem dilworthNumber_bot {V : Type*} [Fintype V] [Nonempty V] :
    dilworthNumber (⊥ : SimpleGraph V) = 1 := by
  refine le_antisymm ?_ (one_le_dilworthNumber ⊥)
  simpa using dilworthNumber_le_card_of_chain_cover (𝒞 := {Finset.univ})
    (fun _ _ _ _ _ _ _ ↦ Or.inl (vicinalLE_iff.mpr fun _ hw ↦ by simp at hw))
    (fun v ↦ ⟨Finset.univ, Finset.mem_singleton_self _, Finset.mem_univ v⟩)
/-- Every nonempty finite complete graph `⊤` has `dilworthNumber ⊤ = 1`. -/
@[simp] theorem dilworthNumber_top {V : Type*} [Fintype V] [Nonempty V] :
    dilworthNumber (⊤ : SimpleGraph V) = 1 := by
  rw [← dilworthNumber_compl, compl_top, dilworthNumber_bot]
/-- Induced graph embeddings preserve `dilworthNumber` monotonically. -/
theorem Embedding.dilworthNumber_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    dilworthNumber G ≤ dilworthNumber H := by classical
  obtain ⟨A, hA, hcard⟩ := exists_isAntichain_vicinalLE_card_eq_dilworthNumber G
  rw [← hcard, ← Finset.card_image_of_injective A f.injective]
  refine card_le_dilworthNumber_of_isAntichain (by
    rw [Finset.coe_image]; rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne hle
    exact hA hu hv (mt (congrArg f) hne) (Embedding.vicinalLE_of_map f hle))
/-- Graph isomorphisms preserve `dilworthNumber`. -/
theorem Iso.dilworthNumber_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : dilworthNumber G = dilworthNumber H :=
  le_antisymm (Embedding.dilworthNumber_le e.toEmbedding)
    (Embedding.dilworthNumber_le e.symm.toEmbedding)
/-- Every induced subgraph has Dilworth number at most that of the ambient graph. -/
theorem dilworthNumber_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V)
    [Fintype S] : dilworthNumber (G.induce S) ≤ dilworthNumber G :=
  Embedding.dilworthNumber_le (Embedding.induce S)

private lemma vicinalLE_sum_inl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u v : V₁} : vicinalLE (G₁ ⊕g G₂) (.inl u) (.inl v) ↔ vicinalLE G₁ u v :=
  ⟨Embedding.vicinalLE_of_map Embedding.sumInl, fun h ↦ fun
    | .inl w, hx => (h w (sum_adj_inl.mp hx)).imp (congrArg _) sum_adj_inl.mpr
    | .inr w, hx => False.elim (not_adj_sum_inl_inr u w hx)⟩
private lemma vicinalLE_sum_inr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u v : V₂} : vicinalLE (G₁ ⊕g G₂) (.inr u) (.inr v) ↔ vicinalLE G₂ u v :=
  ⟨Embedding.vicinalLE_of_map Embedding.sumInr, fun h ↦ fun
    | .inl w, hx => False.elim (not_adj_sum_inl_inr w u hx.symm)
    | .inr w, hx => (h w (sum_adj_inr.mp hx)).imp (congrArg _) sum_adj_inr.mpr⟩
private lemma vicinalLE_sum_inl_inr_not_adj {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {u : V₁} {v : V₂}
    (h : vicinalLE (G₁ ⊕g G₂) (.inl u) (.inr v)) (w : V₁) : ¬ G₁.Adj u w := fun huw ↦
  (h (.inl w) (sum_adj_inl.mpr huw)).elim (by cases ·) (not_adj_sum_inl_inr w v ·.symm)
private lemma exists_antichain_nonisolated {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH : H ≠ ⊥) : ∃ A : Finset W, IsAntichain (vicinalLE H) (A : Set W) ∧
      A.card = dilworthNumber H ∧ ∀ u ∈ A, ∃ w : W, H.Adj u w := by classical
  obtain ⟨a₀, b₀, hab₀⟩ : ∃ a b : W, H.Adj a b := by
    by_contra! hall; exact hH (SimpleGraph.ext (funext₂ fun x y ↦ by simp [hall x y]))
  obtain ⟨A, hA, hcard⟩ := exists_isAntichain_vicinalLE_card_eq_dilworthNumber H
  rcases le_or_gt A.card 1 with h1 | h1
  · have hpos := @one_le_dilworthNumber W _ ⟨a₀⟩ H
    exact ⟨{a₀}, by simp, by simp [show dilworthNumber H = 1 by omega],
      fun _ hu ↦ ⟨b₀, (Finset.mem_singleton.mp hu).symm ▸ hab₀⟩⟩
  · exact ⟨A, hA, hcard, fun u hu ↦ by_contra fun hno ↦
      let ⟨v, hv, huv⟩ := Finset.exists_mem_ne h1 u
      hA hu hv huv.symm fun w hw ↦ False.elim (hno ⟨w, hw⟩)⟩
/-- Disjoint sum formula (non-edgeless case): when `G₁ ≠ ⊥` and `G₂ ≠ ⊥`,
`dilworthNumber (G₁ ⊕g G₂) = dilworthNumber G₁ + dilworthNumber G₂`. -/
theorem dilworthNumber_sum_of_ne_bot {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (hG₁ : G₁ ≠ ⊥) (hG₂ : G₂ ≠ ⊥) :
    dilworthNumber (G₁ ⊕g G₂) = dilworthNumber G₁ + dilworthNumber G₂ := by classical
  refine le_antisymm ?_ ?_
  · obtain ⟨𝒞₁, hc₁, hch₁, hcov₁⟩ := exists_chain_cover_vicinalLE_card_le_dilworthNumber G₁
    obtain ⟨𝒞₂, hc₂, hch₂, hcov₂⟩ := exists_chain_cover_vicinalLE_card_le_dilworthNumber G₂
    refine (dilworthNumber_le_card_of_chain_cover
      (𝒞 := 𝒞₁.image (Finset.image Sum.inl) ∪ 𝒞₂.image (Finset.image Sum.inr)) (fun C hC ↦ by
        rcases Finset.mem_union.mp hC with h | h <;> obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h
          <;> rw [Finset.coe_image] <;> rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
        · exact ((hch₁ D hD).2 hu hv (mt (congrArg _) hne)).imp
            vicinalLE_sum_inl.mpr vicinalLE_sum_inl.mpr
        · exact ((hch₂ D hD).2 hu hv (mt (congrArg _) hne)).imp
            vicinalLE_sum_inr.mpr vicinalLE_sum_inr.mpr)
      (fun | .inl u => let ⟨C, h, hu⟩ := hcov₁ u; ⟨C.image Sum.inl, Finset.mem_union_left _
              (Finset.mem_image_of_mem _ h), Finset.mem_image_of_mem _ hu⟩
           | .inr v => let ⟨C, h, hv⟩ := hcov₂ v; ⟨C.image Sum.inr, Finset.mem_union_right _
              (Finset.mem_image_of_mem _ h), Finset.mem_image_of_mem _ hv⟩)).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_image_le.trans hc₁) (Finset.card_image_le.trans hc₂)))
  · obtain ⟨A₁, hA₁, hc₁, hni₁⟩ := exists_antichain_nonisolated hG₁
    obtain ⟨A₂, hA₂, hc₂, hni₂⟩ := exists_antichain_nonisolated hG₂
    rw [← hc₁, ← hc₂, ← Finset.card_disjSum]
    exact card_le_dilworthNumber_of_isAntichain (A := A₁.disjSum A₂) fun
      | .inl u, hu, .inl v, hv, hne, hle => hA₁ (Finset.inl_mem_disjSum.mp hu)
          (Finset.inl_mem_disjSum.mp hv) (mt (congrArg _) hne) (vicinalLE_sum_inl.mp hle)
      | .inl u, hu, .inr _, _, _, hle =>
          (hni₁ u (Finset.inl_mem_disjSum.mp hu)).elim (vicinalLE_sum_inl_inr_not_adj hle)
      | .inr u, hu, .inl _, _, _, hle => (hni₂ u (Finset.inr_mem_disjSum.mp hu)).elim
          (vicinalLE_sum_inl_inr_not_adj ((Iso.vicinalLE_iff Iso.sumComm).mp hle))
      | .inr u, hu, .inr v, hv, hne, hle => hA₂ (Finset.inr_mem_disjSum.mp hu)
          (Finset.inr_mem_disjSum.mp hv) (mt (congrArg _) hne) (vicinalLE_sum_inr.mp hle)
/-- Disjoint sum formula when `G₁ = ⊥` and `V₂` is nonempty. -/
theorem dilworthNumber_sum_of_bot_left {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (hG₁ : G₁ = ⊥) :
    dilworthNumber (G₁ ⊕g G₂) = dilworthNumber G₂ := by classical
  subst hG₁; refine le_antisymm ?_ (Embedding.dilworthNumber_le Embedding.sumInr)
  obtain ⟨A, hA, hc⟩ :=
    exists_isAntichain_vicinalLE_card_eq_dilworthNumber ((⊥ : SimpleGraph V₁) ⊕g G₂)
  rcases le_or_gt A.card 1 with h1 | h1
  · exact hc ▸ h1.trans (one_le_dilworthNumber G₂)
  · have hno (u : V₁) : Sum.inl u ∉ A := fun hu ↦
      let ⟨y, hy, hn⟩ := Finset.exists_mem_ne h1 (.inl u)
      hA hu hy hn.symm fun x hx ↦ by cases x <;> simp at hx
    rw [← hc, ← show (A.preimage Sum.inr Sum.inr_injective.injOn).image Sum.inr = A by
      ext (u | v) <;> simp [hno], Finset.card_image_of_injective _ Sum.inr_injective]
    exact card_le_dilworthNumber_of_isAntichain fun u hu v hv hne hle ↦ hA
      (Finset.mem_preimage.mp hu) (Finset.mem_preimage.mp hv)
      (Sum.inr_injective.ne hne) (vicinalLE_sum_inr.mpr hle)
/-- Disjoint sum formula when `G₂ = ⊥` and `V₁` is nonempty. -/
theorem dilworthNumber_sum_of_bot_right {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (hG₂ : G₂ = ⊥) :
    dilworthNumber (G₁ ⊕g G₂) = dilworthNumber G₁ :=
  (Iso.dilworthNumber_eq (Iso.sumComm : G₁ ⊕g G₂ ≃g G₂ ⊕g G₁)).trans
    (dilworthNumber_sum_of_bot_left hG₂)
/-- Complete join formula (non-complete case): when `G₁ ≠ ⊤` and `G₂ ≠ ⊤`,
`dilworthNumber (G₁.join G₂) = dilworthNumber G₁ + dilworthNumber G₂`. -/
theorem dilworthNumber_join_of_ne_top {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (hG₁ : G₁ ≠ ⊤) (hG₂ : G₂ ≠ ⊤) :
    dilworthNumber (G₁.join G₂) = dilworthNumber G₁ + dilworthNumber G₂ := by
  rw [← dilworthNumber_compl (G₁.join G₂), compl_join_eq_sum_compl, dilworthNumber_sum_of_ne_bot
    (fun h ↦ hG₁ (compl_eq_bot.mp h)) (fun h ↦ hG₂ (compl_eq_bot.mp h)),
    dilworthNumber_compl, dilworthNumber_compl]
/-- Complete join formula when `G₁ = ⊤` and `V₂` is nonempty. -/
theorem dilworthNumber_join_of_top_left {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (hG₁ : G₁ = ⊤) :
    dilworthNumber (G₁.join G₂) = dilworthNumber G₂ := by
  rw [← dilworthNumber_compl (G₁.join G₂), compl_join_eq_sum_compl,
    dilworthNumber_sum_of_bot_left (by simp [hG₁]), dilworthNumber_compl]
/-- Complete join formula when `G₂ = ⊤` and `V₁` is nonempty. -/
theorem dilworthNumber_join_of_top_right {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (hG₂ : G₂ = ⊤) :
    dilworthNumber (G₁.join G₂) = dilworthNumber G₁ := by
  rw [← dilworthNumber_compl (G₁.join G₂), compl_join_eq_sum_compl,
    dilworthNumber_sum_of_bot_right (by simp [hG₂]), dilworthNumber_compl]

end VicinalPreorderAndDilworth

/-! ### 2. Lou--Lin Theorem (`thm:LouLin`) -/
section LouLinTheorem
open SimpleGraph

/-- The cograph distance surrogate `B(G) = 2(J - I) - A(G)`. -/
@[expose]
def cographDistApprox {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℝ :=
  (2 : ℝ) • (Matrix.of (fun _ _ ↦ (1 : ℝ)) - 1) - G.adjMatrix ℝ
/-- Definitional unfolding of `cographDistApprox`. -/
theorem cographDistApprox_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    cographDistApprox G = (2 : ℝ) • (Matrix.of (fun _ _ ↦ (1 : ℝ)) - 1) - G.adjMatrix ℝ := rfl
/-- Entry formula for `cographDistApprox G`. -/
@[simp] theorem cographDistApprox_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    cographDistApprox G u v = if u = v then 0 else if G.Adj u v then 1 else 2 := by
  rw [cographDistApprox_def]; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.one_apply, adjMatrix_apply]
  by_cases huv : u = v; · subst huv; simp
  · by_cases hadj : G.Adj u v <;> simp only [huv, hadj, ↓reduceIte] <;> norm_num
/-- `cographDistApprox G` is symmetric. -/
theorem isSymm_cographDistApprox {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (cographDistApprox G).IsSymm := by
  ext u v; simp only [Matrix.transpose_apply, cographDistApprox_apply, eq_comm, adj_comm]
/-- `cographDistApprox G` is Hermitian over `ℝ`. -/
theorem isHermitian_cographDistApprox {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (cographDistApprox G).IsHermitian :=
  (Matrix.conjTranspose_eq_transpose_of_trivial _).trans (isSymm_cographDistApprox G).eq
/-- On every finite connected cograph `G` (including `|V| = 1`), `G.distanceMatrix ℝ` equals
`cographDistApprox G`. -/
theorem distanceMatrix_eq_cographDistApprox {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcog : G.IsCograph) :
    G.distanceMatrix ℝ = cographDistApprox G :=
  distanceMatrix_eq_two_mul_of_diam_le_two hconn (diam_le_two_of_connected_isCograph hconn hcog)

private lemma cographDistApprox_reindex {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    cographDistApprox H = (cographDistApprox G).reindex e.toEquiv e.toEquiv := by
  ext u v; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, cographDistApprox_apply,
    e.toEquiv.symm.injective.eq_iff,
    show G.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) ↔ H.Adj u v from e.symm.map_adj_iff]
private lemma mem_ker_sub_smul_iff {W : Type*} [Fintype W] {M : Matrix W W ℝ} {θ : ℝ}
    {y : W → ℝ} : y ∈ LinearMap.ker (M.mulVecLin - θ • 1) ↔ M *ᵥ y = θ • y := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    Matrix.mulVecLin_apply, sub_eq_zero]

private noncomputable def specCoord {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hH : M.IsHermitian) : (V → ℝ) ≃ₗ[ℝ] (V → ℝ) where
  toFun x i := ⇑(hH.eigenvectorBasis i) ⬝ᵥ x
  map_add' _ _ := by ext i; simp [dotProduct_add]
  map_smul' _ _ := by ext i; simp [dotProduct_smul]
  invFun f := ∑ i : V, f i • ⇑(hH.eigenvectorBasis i)
  left_inv x := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      congrArg WithLp.ofLp (hH.eigenvectorBasis.sum_repr' (WithLp.toLp 2 x))
  right_inv f := funext fun j ↦ by
    simp [dotProduct_sum, dotProduct_smul, smul_eq_mul, show ∀ i,
      (⇑(hH.eigenvectorBasis j) : V → ℝ) ⬝ᵥ ⇑(hH.eigenvectorBasis i) = if j = i then 1 else 0 from
      fun i ↦ by simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, eq_comm] using
        (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal) j i]
private lemma specCoord_mulVec {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.IsSymm) (hH : M.IsHermitian) (x : V → ℝ) (i : V) :
    specCoord hH (M *ᵥ x) i = hH.eigenvalues i * specCoord hH x i := by
  change (⇑(hH.eigenvectorBasis i) : V → ℝ) ⬝ᵥ (M *ᵥ x) = _
  rw [hM.dotProduct_mulVec_comm, hH.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul,
    dotProduct_comm]; rfl
private lemma dotProduct_specCoord {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hH : M.IsHermitian) (x z : V → ℝ) :
    x ⬝ᵥ z = ∑ i : V, specCoord hH x i * specCoord hH z i := by
  conv_lhs => rw [← (specCoord hH).symm_apply_apply x]
  change (∑ i : V, specCoord hH x i • ⇑(hH.eigenvectorBasis i)) ⬝ᵥ z = _
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]; rfl
private lemma specSub_exists {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hH : M.IsHermitian) (P : ℝ → Prop) [DecidablePred P] :
    ∃ E : Submodule ℝ (V → ℝ),
      Module.finrank ℝ E = Fintype.card {i : V // P (hH.eigenvalues i)} ∧
      ∀ x, x ∈ E ↔ ∀ i : V, ¬ P (hH.eigenvalues i) → specCoord hH x i = 0 := by
  let ι : ({i : V // P (hH.eigenvalues i)} → ℝ) →ₗ[ℝ] (V → ℝ) :=
    ⟨⟨fun f i ↦ if hi : P (hH.eigenvalues i) then f ⟨i, hi⟩ else 0,
      fun _ _ ↦ funext fun i ↦ by by_cases h : P (hH.eigenvalues i) <;> simp [h]⟩,
     fun _ _ ↦ funext fun i ↦ by by_cases h : P (hH.eigenvalues i) <;> simp [h]⟩
  let φ := (specCoord hH).symm.toLinearMap.comp ι
  have hφ : Function.Injective φ := fun f g hfg ↦ funext fun ⟨i, hi⟩ ↦ by
    simpa [φ, ι, hi] using congrFun (congrArg (specCoord hH) hfg) i
  refine ⟨LinearMap.range φ,
    by rw [(LinearEquiv.ofInjective φ hφ).symm.finrank_eq, Module.finrank_pi], fun x ↦
    ⟨fun ⟨f, hf⟩ i hi ↦ by rw [← hf]; simp [φ, ι, hi], fun hz ↦ ⟨fun i ↦ specCoord hH x i.1,
      (specCoord hH).injective (funext fun i ↦ by
        simp only [φ, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          (specCoord hH).apply_symm_apply, ι, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with hi; exacts [rfl, (hz i hi).symm])⟩⟩⟩
private lemma count_roots_charpoly_eq_finrank_ker {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) (θ : ℝ) :
    M.charpoly.roots.count θ = Module.finrank ℝ (LinearMap.ker (M.mulVecLin - θ • 1)) := by
  classical
  have hH : M.IsHermitian := (Matrix.conjTranspose_eq_transpose_of_trivial M).trans hM.eq
  obtain ⟨E, hEr, hEmem⟩ := specSub_exists hH (· = θ)
  have hker : LinearMap.ker (M.mulVecLin - θ • 1) = E := by
    ext x; rw [mem_ker_sub_smul_iff, (specCoord hH).injective.eq_iff.symm, funext_iff, hEmem]
    simp only [specCoord_mulVec hM hH, map_smul, Pi.smul_apply, smul_eq_mul]
    exact ⟨fun h i hi ↦ mul_left_cancel₀ (sub_ne_zero.mpr hi) (by have hi' := h i; linarith),
      fun h i ↦ (em (hH.eigenvalues i = θ)).elim (fun hi ↦ by rw [hi])
        (fun hi ↦ by rw [h i hi, mul_zero, mul_zero])⟩
  rw [hker, hEr, show M.charpoly.roots = (Finset.univ : Finset V).val.map hH.eigenvalues by
    simpa [Function.comp_def] using hH.roots_charpoly_eq_eigenvalues, Multiset.count_map]
  simp only [← Finset.filter_val, Finset.card_val, Fintype.card_subtype]
  exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ eq_comm)
private def HasTwins {W : Type*} (H : SimpleGraph W) : Prop :=
  ∃ u v : W, u ≠ v ∧ ∀ w : W, w ≠ u → w ≠ v → (H.Adj u w ↔ H.Adj v w)
private lemma twins_compl {W : Type*} {H : SimpleGraph W} (h : HasTwins H) : HasTwins Hᶜ :=
  let ⟨a, b, hab, htw⟩ := h
  ⟨a, b, hab, fun w ha hb ↦ by simp [compl_adj, ha.symm, hb.symm, htw w ha hb]⟩
private lemma sum_twins {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (ih₁ : 2 ≤ Fintype.card V₁ → HasTwins G₁)
    (ih₂ : 2 ≤ Fintype.card V₂ → HasTwins G₂) (hcard : 2 ≤ Fintype.card (V₁ ⊕ V₂)) :
    HasTwins (G₁ ⊕g G₂) := by
  rw [Fintype.card_sum] at hcard; rcases le_or_gt 2 (Fintype.card V₁) with h1 | h1
  · obtain ⟨u, v, huv, htw⟩ := ih₁ h1; exact ⟨.inl u, .inl v, Sum.inl_injective.ne huv,
      fun | .inl w, hu, hv => htw w (mt (congrArg _) hu) (mt (congrArg _) hv)
          | .inr _, _, _ => by simp⟩
  · rcases le_or_gt 2 (Fintype.card V₂) with h2 | h2
    · obtain ⟨u, v, huv, htw⟩ := ih₂ h2; exact ⟨.inr u, .inr v, Sum.inr_injective.ne huv,
        fun | .inl _, _, _ => by simp
            | .inr w, hu, hv => htw w (mt (congrArg _) hu) (mt (congrArg _) hv)⟩
    · have hs1 := Fintype.card_le_one_iff_subsingleton.mp (by omega : Fintype.card V₁ ≤ 1)
      have hs2 := Fintype.card_le_one_iff_subsingleton.mp (by omega : Fintype.card V₂ ≤ 1)
      obtain ⟨u⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V₁)
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V₂)
      exact ⟨.inl u, .inr v, Sum.inl_ne_inr, fun
        | .inl w, hu, _ => absurd (congrArg Sum.inl (Subsingleton.elim w u)) hu
        | .inr w, _, hv => absurd (congrArg Sum.inr (Subsingleton.elim w v)) hv⟩
private lemma exists_twins_of_isCotree {V : Type*} {G : SimpleGraph V} (hcot : G.IsCotree) :
    ∀ [Fintype V], 2 ≤ Fintype.card V → HasTwins G := by
  induction hcot with
  | @of_subsingleton W hsub _ =>
    intro _ hcard; exact absurd (Fintype.card_le_one_iff_subsingleton.mpr hsub) (by omega)
  | @sum V₁ V₂ G₁ G₂ _ _ ih₁ ih₂ =>
    intro hfin hcard; classical
    let hF₁ := @Fintype.sumLeft V₁ V₂ hfin; let hF₂ := @Fintype.sumRight V₁ V₂ hfin
    exact sum_twins G₁ G₂ ih₁ ih₂ (by convert hcard)
  | @join V₁ V₂ G₁ G₂ _ _ ih₁ ih₂ =>
    intro hfin hcard; classical
    let hF₁ := @Fintype.sumLeft V₁ V₂ hfin; let hF₂ := @Fintype.sumRight V₁ V₂ hfin
    rw [← compl_compl (G₁.join G₂), compl_join_eq_sum_compl]
    exact twins_compl (sum_twins G₁ᶜ G₂ᶜ (fun h ↦ twins_compl (ih₁ h))
      (fun h ↦ twins_compl (ih₂ h)) (by convert hcard))
  | @of_iso V₁ V₂ G₁ G₂ e _ ih =>
    intro _ hcard₂
    let hF₁ := Fintype.ofEquiv V₂ e.symm.toEquiv
    obtain ⟨u, v, huv, htw⟩ := ih (Fintype.card_congr e.toEquiv ▸ hcard₂)
    exact ⟨e u, e v, e.injective.ne huv, fun w hu hv ↦ by
      simpa only [← e.map_adj_iff, e.apply_symm_apply] using
        htw (e.symm w) (fun h ↦ hu (by simp [← h])) (fun h ↦ hv (by simp [← h]))⟩
private def eraseEquiv {V : Type*} [DecidableEq V] (v : V) : {w : V // w ≠ v} ⊕ Unit ≃ V :=
  ⟨fun | .inl s => s.1 | .inr () => v, fun a ↦ if ha : a = v then .inr () else .inl ⟨a, ha⟩,
   fun | .inl s => by simp [s.2] | .inr () => by simp, fun a ↦ by by_cases ha : a = v <;> simp [ha]⟩
private noncomputable def twinLift {V : Type*} [DecidableEq V] (u v : V) (huv : u ≠ v) :
    (ℝ × ({w : V // w ≠ v} → ℝ)) →ₗ[ℝ] (V → ℝ) where
  toFun p a := if ha : a = v then p.2 ⟨u, huv⟩ / 2 - p.1
    else if a = u then p.2 ⟨u, huv⟩ / 2 + p.1 else p.2 ⟨a, ha⟩
  map_add' _ _ := funext fun a ↦ by
    by_cases h1 : a = v <;> by_cases h2 : a = u <;> simp [h1, h2, huv] <;> ring
  map_smul' _ _ := funext fun a ↦ by
    by_cases h1 : a = v <;> by_cases h2 : a = u <;> simp [h1, h2, huv] <;> ring
private lemma twinLift_injective {V : Type*} [DecidableEq V] (u v : V) (huv : u ≠ v) :
    Function.Injective (twinLift u v huv) := by
  rintro ⟨t₁, z₁⟩ ⟨t₂, z₂⟩ h
  have hv : z₁ ⟨u, huv⟩ / 2 - t₁ = z₂ ⟨u, huv⟩ / 2 - t₂ := by simpa [twinLift] using congrFun h v
  have hu : z₁ ⟨u, huv⟩ / 2 + t₁ = z₂ ⟨u, huv⟩ / 2 + t₂ := by
    simpa [twinLift, huv] using congrFun h u
  refine Prod.ext (by linarith) (funext fun s ↦ ?_)
  by_cases hsu : s.1 = u
  · rw [show s = ⟨u, huv⟩ from Subtype.ext hsu]; linarith
  · simpa [twinLift, s.2, hsu] using congrFun h s.1
private lemma twin_quad_diff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v)
    (htwin : ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)) (t μ : ℝ)
    (z : {w : V // w ≠ v} → ℝ) :
    let B := cographDistApprox G; let B' := cographDistApprox (G.induce {w : V | w ≠ v})
    let x := twinLift u v huv (t, z); let c : ℝ := if G.Adj u v then 1 else 2
    x ⬝ᵥ (B *ᵥ x) + μ * (x ⬝ᵥ x) - (z ⬝ᵥ (B' *ᵥ z) + μ * (z ⬝ᵥ z)) =
      2 * (μ - c) * t ^ 2 + ((c - μ) / 2) * (z ⟨u, huv⟩) ^ 2 := by classical
  intro B B' x c; let S := {w : V // w ≠ v}; let u₀ : S := ⟨u, huv⟩; let U := Finset.univ.erase u₀
  have hBV (f : V → ℝ) : ∑ a : V, f a = f v + f u + ∑ s ∈ U, f s.1 := by
    rw [← Fintype.sum_equiv (eraseEquiv v) (fun | .inl s => f s.1 | .inr () => f v) f
      (fun | .inl _ => rfl | .inr () => rfl), Fintype.sum_sum_type, Fintype.sum_subsingleton _ (),
      add_comm _ (f v), ← Finset.add_sum_erase _ (fun s : S ↦ f s.1) (Finset.mem_univ u₀),
      add_assoc]
  have hBS (g : S → ℝ) : ∑ s : S, g s = g u₀ + ∑ s ∈ U, g s :=
    (Finset.add_sum_erase Finset.univ g (Finset.mem_univ u₀)).symm
  have hx_uv : x v = z u₀ / 2 - t ∧ x u = z u₀ / 2 + t :=
    ⟨by simp [x, twinLift, u₀], by simp [x, twinLift, huv, u₀]⟩
  have hxs (s : S) (hs : s ∈ U) : x s.1 = z s := by
    simp [x, twinLift, s.2, show s.1 ≠ u from fun h ↦ (Finset.mem_erase.mp hs).1 (Subtype.ext h)]
  have hB_twin (s : S) (hs : s ∈ U) : B u s.1 = B' u₀ s ∧ B v s.1 = B' u₀ s :=
    have hsu : s.1 ≠ u := fun h ↦ (Finset.mem_erase.mp hs).1 (Subtype.ext h)
    ⟨by simp [B, B', hsu.symm, u₀, Subtype.ext_iff],
      by simp [B, B', hsu.symm, s.2.symm, u₀, Subtype.ext_iff, htwin s.1 hsu s.2]⟩
  have hSymB : B.IsSymm := isSymm_cographDistApprox G
  have hSymB' : B'.IsSymm := isSymm_cographDistApprox (G.induce {w : V | w ≠ v})
  have hmv_uv : (B *ᵥ x) v = (B' *ᵥ z) u₀ + c * (z u₀ / 2 + t) ∧
      (B *ᵥ x) u = (B' *ᵥ z) u₀ + c * (z u₀ / 2 - t) := by
    refine ⟨?_, ?_⟩ <;> change ∑ b : V, _ * x b = (∑ q : S, B' u₀ q * z q) + _ <;>
      rw [hBV, hBS, hx_uv.1, hx_uv.2, show B' u₀ u₀ = 0 by simp [B']]
    · rw [show B v v = 0 by simp [B], show B v u = c by simp [B, c, huv.symm, adj_comm],
        Finset.sum_congr rfl fun t' ht' ↦ by rw [(hB_twin t' ht').2, hxs t' ht']]; ring
    · rw [show B u u = 0 by simp [B], show B u v = c by simp [B, c, huv],
        Finset.sum_congr rfl fun t' ht' ↦ by rw [(hB_twin t' ht').1, hxs t' ht']]; ring
  have hmv_s (s : S) (hs : s ∈ U) : (B *ᵥ x) s.1 = (B' *ᵥ z) s := by
    change ∑ b : V, B s.1 b * x b = ∑ q : S, B' s q * z q; rw [hBV, hBS, hx_uv.1, hx_uv.2,
      hSymB.apply u s.1, hSymB.apply v s.1, (hB_twin s hs).1, (hB_twin s hs).2,
      hSymB'.apply u₀ s, Finset.sum_congr rfl fun t' ht' ↦ by
        rw [hxs t' ht', show B s.1 t'.1 = B' s t' by simp [B, B', Subtype.ext_iff]]]; ring
  have hs1 : ∑ s ∈ U, x s.1 * (B *ᵥ x) s.1 = ∑ s ∈ U, z s * (B' *ᵥ z) s :=
    Finset.sum_congr rfl fun s hs ↦ by rw [hxs s hs, hmv_s s hs]
  have hs2 : ∑ s ∈ U, x s.1 * x s.1 = ∑ s ∈ U, z s * z s :=
    Finset.sum_congr rfl fun s hs ↦ by rw [hxs s hs]
  simp only [dotProduct]
  rw [hBV, hBV, hBS, hBS, hx_uv.1, hx_uv.2, hmv_uv.1, hmv_uv.2, hs1, hs2]; ring
private lemma spectral_subspace_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hB : B.IsHermitian) (s μ : ℝ) (P : ℝ → Prop) [DecidablePred P]
    (hP1 : ∀ t : ℝ, P t → s * (t + μ) ≤ 0) (hP2 : ∀ t : ℝ, ¬ P t → 0 < s * (t + μ)) :
    ∃ E : Submodule ℝ (V → ℝ),
      Module.finrank ℝ E = Fintype.card {i : V // P (hB.eigenvalues i)} ∧
      (∀ z ∈ E, s * (z ⬝ᵥ (B *ᵥ z) + μ * (z ⬝ᵥ z)) ≤ 0) ∧
      ∀ K : Submodule ℝ (V → ℝ), (∀ y ∈ K, s * (y ⬝ᵥ (B *ᵥ y) + μ * (y ⬝ᵥ y)) ≤ 0) →
        Module.finrank ℝ K ≤ Fintype.card {i : V // P (hB.eigenvalues i)} := by classical
  have hBs : B.IsSymm := (Matrix.conjTranspose_eq_transpose_of_trivial B).symm.trans hB.eq
  have hquad (y : V → ℝ) : s * (y ⬝ᵥ (B *ᵥ y) + μ * (y ⬝ᵥ y)) =
      ∑ i : V, s * (hB.eigenvalues i + μ) * (specCoord hB y i) ^ 2 := by
    rw [dotProduct_specCoord hB y (B *ᵥ y), dotProduct_specCoord hB y y, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [specCoord_mulVec hBs hB]; ring
  obtain ⟨E, hEr, hEmem⟩ := specSub_exists hB P
  obtain ⟨Egt, _, hEgtmem⟩ := specSub_exists hB (fun t ↦ ¬ P t)
  refine ⟨E, hEr, fun z hz ↦ ?_, fun K hK ↦ ?_⟩
  · rw [hquad]; exact Finset.sum_nonpos fun i _ ↦ (em (P (hB.eigenvalues i))).elim
      (fun hi ↦ mul_nonpos_of_nonpos_of_nonneg (hP1 _ hi) (sq_nonneg _))
      (fun hi ↦ by rw [(hEmem z).mp hz i hi]; simp)
  · have hpos {y : V → ℝ} (hy : y ∈ Egt) (hy0 : y ≠ 0) :
        0 < s * (y ⬝ᵥ (B *ᵥ y) + μ * (y ⬝ᵥ y)) := by
      obtain ⟨i₀, hi₀⟩ : ∃ i : V, specCoord hB y i ≠ 0 := by_contra fun h ↦ hy0 <|
        (specCoord hB).injective (funext fun i ↦ by simpa using not_exists.mp h i)
      rw [hquad]; exact Finset.sum_pos' (fun i _ ↦ (em (P (hB.eigenvalues i))).elim
        (fun hi ↦ by rw [(hEgtmem y).mp hy i (not_not.mpr hi)]; simp)
        (fun hi ↦ mul_nonneg (hP2 _ hi).le (sq_nonneg _)))
        ⟨i₀, Finset.mem_univ _, mul_pos (hP2 _ fun hp ↦ hi₀ ((hEgtmem y).mp hy i₀
          (not_not.mpr hp))) (sq_pos_of_ne_zero hi₀)⟩
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq K Egt
    rw [show K ⊓ Egt = ⊥ from eq_bot_iff.mpr fun y ⟨hyK, hyE⟩ ↦
      by_contra fun hy0 ↦ by linarith [hK y hyK, hpos hyE hy0], finrank_bot, add_zero] at hsum
    have hle := (Submodule.finrank_le (K ⊔ Egt)).trans_eq (Module.finrank_pi _)
    have hpart : Fintype.card {i : V // P (hB.eigenvalues i)} +
        Fintype.card {i : V // ¬ P (hB.eigenvalues i)} = Fintype.card V := by
      simp [Fintype.card_subtype, Finset.card_filter_add_card_filter_not]
    omega
private lemma no_cographDistApprox_Ioo_neg_two_neg_one :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V = n → G.IsCograph →
      ∀ θ ∈ Set.Ioo (-2 : ℝ) (-1), θ ∉ (cographDistApprox G).charpoly.roots := by
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
    intro V _ _ G _ hcard hcog θ hθ hmem; classical
    rcases le_or_gt n 1 with hn | hn
    · have hsub := Fintype.card_le_one_iff_subsingleton.mp (hcard ▸ hn)
      have hB0 : cographDistApprox G = 0 := by ext u v; simp [Subsingleton.elim u v]
      rw [hB0, Matrix.charpoly_zero, Polynomial.roots_X_pow] at hmem
      simp only [Multiset.mem_nsmul, Multiset.mem_singleton] at hmem; linarith [hmem.2, hθ.1, hθ.2]
    · obtain ⟨u, v, huv, htwin⟩ := exists_twins_of_isCotree hcog.isCotree (hcard ▸ hn)
      let S := {w : V // w ≠ v}; let G' : SimpleGraph S := G.induce {w : V | w ≠ v}
      let B := cographDistApprox G; let B' := cographDistApprox G'; let u₀ : S := ⟨u, huv⟩
      have hS_card : Fintype.card S + 1 = n := by
        rw [← hcard, ← Fintype.card_congr (eraseEquiv v), Fintype.card_sum, Fintype.card_unit]
      have hG'_no := @ih (Fintype.card S) (by omega) S _ _ G' _ rfl (hcog.induce _)
      let hB := isHermitian_cographDistApprox G; let hB' := isHermitian_cographDistApprox G'
      let c : ℝ := if G.Adj u v then 1 else 2
      have hstep (s μ : ℝ) (P : ℝ → Prop) [DecidablePred P]
          (hP1 : ∀ t : ℝ, P t → s * (t + μ) ≤ 0) (hP2 : ∀ t : ℝ, ¬ P t → 0 < s * (t + μ))
          (k : ℕ) (hk : (k = 0 ∧ s * (c - μ) ≤ 0) ∨ (k = 1 ∧ c = μ)) :
          Fintype.card {i : S // P (hB'.eigenvalues i)} + k ≤
            Fintype.card {i : V // P (hB.eigenvalues i)} := by
        obtain ⟨E', hE'r, hE'np, _⟩ := spectral_subspace_nonpos hB' s μ P hP1 hP2
        obtain ⟨_, _, _, hle⟩ := spectral_subspace_nonpos hB s μ P hP1 hP2
        let L0 : Submodule ℝ ℝ := if k = 0 then ⊥ else ⊤
        have hfk := hle ((L0.prod E').map (twinLift u v huv)) fun y hy ↦ by
          obtain ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩ := Submodule.mem_map.mp hy
          have hq := congrArg (s * ·) (twin_quad_diff G huv htwin t μ z); rw [mul_sub] at hq
          rcases hk with ⟨rfl, hc⟩ | ⟨rfl, rfl⟩
          · obtain rfl : t = 0 := by simpa [L0] using ht
            have hm := mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg (z u₀)); linarith [hE'np z hz]
          · simp only [show (if G.Adj u v then (1 : ℝ) else 2) = c from rfl, sub_self, mul_zero,
              zero_mul, zero_div, add_zero] at hq
            linarith [hE'np z hz]
        rw [((Submodule.equivMapOfInjective _ (twinLift_injective u v huv) _).symm.trans
          (L0.prodEquiv E')).finrank_eq, Module.finrank_prod, hE'r] at hfk
        rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [L0] at hfk <;> omega
      have hs1 := hstep 1 2 (· ≤ -2) (fun _ _ ↦ by linarith) (fun _ _ ↦ by linarith)
      have hs2 := hstep (-1) 1 (-1 ≤ ·) (fun _ _ ↦ by linarith) (fun _ _ ↦ by linarith)
      have hcnt := Nat.add_le_add
        (hs1 (if G.Adj u v then 0 else 1) (by by_cases h : G.Adj u v <;> simp [c, h]))
        (hs2 (if G.Adj u v then 1 else 0) (by by_cases h : G.Adj u v <;> simp [c, h]))
      have hS_no : Fintype.card {i : S // hB'.eigenvalues i ≤ -2} +
          Fintype.card {i : S // -1 ≤ hB'.eigenvalues i} = Fintype.card S := by
        simp_rw [Fintype.card_subtype]; rw [← Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith), ← Finset.filter_or,
          Finset.filter_true_of_mem fun i _ ↦ by
            by_contra hnot; rw [not_or, not_le, not_le] at hnot
            exact hG'_no _ hnot (hB'.roots_charpoly_eq_eigenvalues ▸
              Multiset.mem_map.mpr ⟨i, by simp, by simp⟩), Finset.card_univ]
      have hV_no : Fintype.card {i : V // hB.eigenvalues i ≤ -2} +
          Fintype.card {i : V // -1 ≤ hB.eigenvalues i} < Fintype.card V := by
        obtain ⟨i₀, _, hi₀⟩ := Multiset.mem_map.mp (hB.roots_charpoly_eq_eigenvalues ▸ hmem)
        have hi₀' : hB.eigenvalues i₀ = θ := by simpa [Function.comp_def] using hi₀
        simp_rw [Fintype.card_subtype]; rw [← Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith), ← Finset.filter_or,
          ← Finset.card_univ]
        exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ by
          rcases (Finset.mem_filter.mp (hsub (Finset.mem_univ i₀))).2 with h | h <;>
            linarith [hθ.1, hθ.2, hi₀']⟩
      by_cases hadj : G.Adj u v <;> simp only [hadj, ↓reduceIte] at hcnt <;> omega
/-- **Lou--Lin Theorem (eigenvalue-free interval `thm:LouLin`)**: no connected finite cograph has
a distance eigenvalue in `(-2, -1)`. -/
theorem no_dist_eigenvalue_Ioo_neg_two_neg_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcog : G.IsCograph) :
    ∀ θ ∈ Set.Ioo (-2 : ℝ) (-1), θ ∉ (G.distanceMatrix ℝ).charpoly.roots := by classical
  rw [distanceMatrix_eq_cographDistApprox hconn hcog]
  exact no_cographDistApprox_Ioo_neg_two_neg_one (Fintype.card V) rfl hcog

private noncomputable def eigDeficit {V : Type*} [Fintype V] (M : Matrix V V ℝ) (θ : ℝ) : ℕ :=
  @ite ℕ (∃ x : V → ℝ, M *ᵥ x = θ • x ∧ ∑ v : V, x v ≠ 0) (Classical.propDecidable _) 0 1
private lemma eigDeficit_eq_zero {V : Type*} [Fintype V] {M : Matrix V V ℝ} {θ : ℝ}
    (h : ∃ x : V → ℝ, M *ᵥ x = θ • x ∧ ∑ v : V, x v ≠ 0) : eigDeficit M θ = 0 := by
  unfold eigDeficit; split_ifs; rfl
private lemma eigDeficit_le_one {V : Type*} [Fintype V] (M : Matrix V V ℝ) (θ : ℝ) :
    eigDeficit M θ ≤ 1 := by unfold eigDeficit; split_ifs <;> omega
private noncomputable def eigZeroSumSubspace {W : Type*} [Fintype W] (M : Matrix W W ℝ)
    (θ : ℝ) : Submodule ℝ (W → ℝ) := LinearMap.ker (M.mulVecLin - θ • 1) ⊓ zeroSumSubspace W
private lemma mem_eigZeroSumSubspace_iff {W : Type*} [Fintype W] {M : Matrix W W ℝ} {θ : ℝ}
    {y : W → ℝ} : y ∈ eigZeroSumSubspace M θ ↔ M *ᵥ y = θ • y ∧ ∑ w : W, y w = 0 := by
  rw [eigZeroSumSubspace, Submodule.mem_inf, mem_ker_sub_smul_iff, mem_zeroSumSubspace_iff]
private lemma eigCount_add_deficit_eq {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) (θ : ℝ) :
    M.charpoly.roots.count θ + eigDeficit M θ = Module.finrank ℝ (eigZeroSumSubspace M θ) + 1 := by
  classical
  let σ : LinearMap.ker (M.mulVecLin - θ • 1) →ₗ[ℝ] ℝ :=
    ⟨⟨fun x ↦ ∑ v : V, x.1 v, fun _ _ ↦ Finset.sum_add_distrib⟩, fun _ _ ↦ by simp [Finset.mul_sum]⟩
  have hker_eq : LinearMap.ker σ ≃ₗ[ℝ] ↥(eigZeroSumSubspace M θ) :=
    ⟨⟨⟨fun ⟨⟨x, hx⟩, hs⟩ ↦ ⟨x, hx, mem_zeroSumSubspace_iff.mpr hs⟩, fun _ _ ↦ rfl⟩,
      fun _ _ ↦ rfl⟩, fun ⟨x, hx, hs⟩ ↦ ⟨⟨x, hx⟩, mem_zeroSumSubspace_iff.mp hs⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  rw [count_roots_charpoly_eq_finrank_ker hM θ, ← LinearMap.finrank_range_add_finrank_ker σ,
    hker_eq.finrank_eq]
  by_cases hex : ∃ x : V → ℝ, M *ᵥ x = θ • x ∧ ∑ v : V, x v ≠ 0
  · obtain ⟨x, hxM, hxs⟩ := hex
    rw [eigDeficit_eq_zero ⟨x, hxM, hxs⟩, show LinearMap.range σ = ⊤ from
      Submodule.eq_top_iff'.mpr fun r ↦ ⟨(r / ∑ v : V, x v) • ⟨x, mem_ker_sub_smul_iff.mpr hxM⟩,
        by rw [map_smul, smul_eq_mul]; exact div_mul_cancel₀ r hxs⟩,
      finrank_top, Module.finrank_self]; omega
  · rw [show eigDeficit M θ = 1 by unfold eigDeficit; split_ifs; rfl,
      show LinearMap.range σ = ⊥ from eq_bot_iff.mpr fun _ ⟨⟨x, hxK⟩, hx⟩ ↦
        (Submodule.mem_bot ℝ).mpr (by_contra fun hnz ↦ hex ⟨x, mem_ker_sub_smul_iff.mp hxK,
          fun h0 ↦ hnz (hx.symm.trans (by simp [σ, h0]))⟩), finrank_bot]; omega
private def blockConstMatrix {V₁ V₂ : Type*} (B₁ : Matrix V₁ V₁ ℝ) (B₂ : Matrix V₂ V₂ ℝ)
    (c : ℝ) : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ :=
  Matrix.fromBlocks B₁ (Matrix.of fun _ _ ↦ c) (Matrix.of fun _ _ ↦ c) B₂
private lemma blockConstMatrix_mulVec_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (B₁ : Matrix V₁ V₁ ℝ) (B₂ : Matrix V₂ V₂ ℝ) (c θ : ℝ) (x₁ : V₁ → ℝ) (x₂ : V₂ → ℝ) :
    blockConstMatrix B₁ B₂ c *ᵥ Sum.elim x₁ x₂ = θ • Sum.elim x₁ x₂ ↔
      (∀ u, (B₁ *ᵥ x₁) u + c * (∑ v, x₂ v) = θ * x₁ u) ∧
      (∀ v, c * (∑ u, x₁ u) + (B₂ *ᵥ x₂) v = θ * x₂ v) := by classical
  rw [blockConstMatrix, Matrix.fromBlocks_mulVec]; constructor <;> intro h
  · exact ⟨fun u ↦ by simpa [Matrix.mulVec, dotProduct, Finset.mul_sum] using congrFun h (.inl u),
      fun v ↦ by simpa [Matrix.mulVec, dotProduct, Finset.mul_sum] using congrFun h (.inr v)⟩
  · ext (u | v) <;> [simpa [Matrix.mulVec, dotProduct, Finset.mul_sum] using h.1 u;
      simpa [Matrix.mulVec, dotProduct, Finset.mul_sum] using h.2 v]
private noncomputable def blockSumMap {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (B : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ) (θ : ℝ) :
    LinearMap.ker (B.mulVecLin - θ • 1) →ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (∑ u : V₁, x.1 (.inl u), ∑ v : V₂, x.1 (.inr v))
  map_add' _ _ := Prod.ext Finset.sum_add_distrib Finset.sum_add_distrib
  map_smul' _ _ := Prod.ext (by simp [Finset.mul_sum]) (by simp [Finset.mul_sum])
private noncomputable def blockSumKerEquiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (B₁ : Matrix V₁ V₁ ℝ) (B₂ : Matrix V₂ V₂ ℝ) (c θ : ℝ) :
    LinearMap.ker (blockSumMap (blockConstMatrix B₁ B₂ c) θ) ≃ₗ[ℝ]
      (↥(eigZeroSumSubspace B₁ θ) × ↥(eigZeroSumSubspace B₂ θ)) where
  toFun x :=
    have hs : (∑ u : V₁, x.1.1 (.inl u)) = 0 ∧ (∑ v : V₂, x.1.1 (.inr v)) = 0 :=
      Prod.ext_iff.mp (LinearMap.mem_ker.mp x.2)
    have hm := (blockConstMatrix_mulVec_iff B₁ B₂ c θ (x.1.1 ∘ .inl) (x.1.1 ∘ .inr)).mp
      (by simpa [Sum.elim_comp_inl_inr] using mem_ker_sub_smul_iff.mp x.1.2)
    (⟨x.1.1 ∘ .inl,
      mem_eigZeroSumSubspace_iff.mpr ⟨funext fun u ↦ by simpa [hs.2] using hm.1 u, hs.1⟩⟩,
     ⟨x.1.1 ∘ .inr,
      mem_eigZeroSumSubspace_iff.mpr ⟨funext fun v ↦ by simpa [hs.1] using hm.2 v, hs.2⟩⟩)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun p :=
    let h1 := mem_eigZeroSumSubspace_iff.mp p.1.2; let h2 := mem_eigZeroSumSubspace_iff.mp p.2.2
    ⟨⟨Sum.elim p.1.1 p.2.1, mem_ker_sub_smul_iff.mpr ((blockConstMatrix_mulVec_iff _ _ _ _ _ _).mpr
        ⟨fun u ↦ by simp [h2.2, congrFun h1.1 u], fun v ↦ by simp [h1.2, congrFun h2.1 v]⟩)⟩,
      LinearMap.mem_ker.mpr (Prod.ext (by simp [blockSumMap, h1.2]) (by simp [blockSumMap, h2.2]))⟩
  left_inv x := by ext (u | v) <;> rfl
  right_inv _ := rfl
private lemma cographDistApprox_fromBlocks_bound {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    {B₁ : Matrix V₁ V₁ ℝ} {B₂ : Matrix V₂ V₂ ℝ} (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm) (c θ : ℝ) :
    let B := blockConstMatrix B₁ B₂ c
    (B.charpoly.roots.count θ + eigDeficit B θ ≤
      (B₁.charpoly.roots.count θ + eigDeficit B₁ θ) +
        (B₂.charpoly.roots.count θ + eigDeficit B₂ θ)) ∧
    (B₁ = c • (Matrix.of (fun _ _ ↦ (1 : ℝ)) - 1) → θ + c ≠ 0 →
      B.charpoly.roots.count θ + eigDeficit B θ ≤ B₂.charpoly.roots.count θ + eigDeficit B₂ θ) := by
  classical
  intro B
  have hB : B.IsSymm := by ext (i | i) (j | j) <;> simp [B, blockConstMatrix, hB₁.apply, hB₂.apply]
  let Φ := blockSumMap B θ; have hrank := LinearMap.finrank_range_add_finrank_ker Φ
  rw [← count_roots_charpoly_eq_finrank_ker hB θ, (blockSumKerEquiv B₁ B₂ c θ).finrank_eq,
    Module.finrank_prod, eigCount_add_deficit_eq hB₁ θ, eigCount_add_deficit_eq hB₂ θ] at *
  refine ⟨?_, fun hB₁_eq hθc ↦ ?_⟩
  · have hrange_le : Module.finrank ℝ (LinearMap.range Φ) ≤ 2 :=
      (Submodule.finrank_le _).trans_eq (by simp)
    rcases lt_or_eq_of_le hrange_le with hlt | hr2
    · have hd1 := eigDeficit_le_one B θ; omega
    · obtain ⟨⟨x, hxK⟩, hxΦ⟩ := ((Submodule.eq_top_of_finrank_eq
        (hr2.trans (by simp))).symm ▸ Submodule.mem_top : ((1 : ℝ), (0 : ℝ)) ∈ _)
      have hd0 := eigDeficit_eq_zero ⟨x, mem_ker_sub_smul_iff.mp hxK, by
        rw [Fintype.sum_sum_type]; dsimp [Φ, blockSumMap] at hxΦ; linarith [Prod.ext_iff.mp hxΦ]⟩
      omega
  · have hmul (x : V₁ → ℝ) (u : V₁) : (B₁ *ᵥ x) u = c * (∑ w : V₁, x w - x u) := by
      rw [hB₁_eq, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
      simp [Matrix.mulVec, dotProduct]
    have hsplit (x : ↥(eigZeroSumSubspace B θ)) :
        (∀ u : V₁, x.1 (.inl u) = 0) ∧ x.1 ∘ .inr ∈ eigZeroSumSubspace B₂ θ := by
      obtain ⟨hx_eig, hx_sum⟩ := mem_eigZeroSumSubspace_iff.mp x.2
      have hm := (blockConstMatrix_mulVec_iff B₁ B₂ c θ (x.1 ∘ .inl) (x.1 ∘ .inr)).mp
        (by simpa [Sum.elim_comp_inl_inr] using hx_eig)
      dsimp only [Function.comp_def] at hm
      have hs₁ : ∑ u : V₁, x.1 (.inl u) = 0 := (mul_eq_zero.mp (by
        rw [Finset.mul_sum, Finset.sum_congr rfl fun u _ ↦ (by
            have hu := hm.1 u; rw [hmul] at hu; linarith :
            (θ + c) * x.1 (.inl u) = c * (∑ w, x.1 (.inl w) + ∑ v, x.1 (.inr v))),
          ← Fintype.sum_sum_type, hx_sum, mul_zero, Finset.sum_const_zero])).resolve_left hθc
      have hs₂ : ∑ v : V₂, x.1 (.inr v) = 0 := by
        rwa [Fintype.sum_sum_type, hs₁, zero_add] at hx_sum
      refine ⟨fun u ↦ (mul_eq_zero.mp (by
          have hu := hm.1 u; rw [hmul, hs₁, hs₂] at hu; linarith)).resolve_left hθc,
        mem_eigZeroSumSubspace_iff.mpr ⟨funext fun v ↦ by
          have hv := hm.2 v; rw [hs₁, mul_zero, zero_add] at hv; exact hv, hs₂⟩⟩
    have hle := LinearMap.finrank_le_finrank_of_injective
      (f := (⟨⟨fun x : eigZeroSumSubspace B θ ↦ ⟨x.1 ∘ .inr, (hsplit x).2⟩, fun _ _ ↦ rfl⟩,
        fun _ _ ↦ rfl⟩ : eigZeroSumSubspace B θ →ₗ[ℝ] eigZeroSumSubspace B₂ θ))
      fun x y hxy ↦ Subtype.ext (funext (Sum.rec
        (fun u ↦ ((hsplit x).1 u).trans ((hsplit y).1 u).symm)
        (fun v ↦ congrFun (congrArg Subtype.val hxy) v)))
    rw [eigCount_add_deficit_eq hB θ]; omega
private lemma cographDistApprox_reindex_inv_sum {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {M₁ : Matrix A A ℝ} {M₂ : Matrix B B ℝ}
    (e : A ≃ B) (hre : M₂ = M₁.reindex e e) (θ : ℝ) :
    M₂.charpoly.roots.count θ + eigDeficit M₂ θ = M₁.charpoly.roots.count θ + eigDeficit M₁ θ := by
  have hiff : (∃ y : B → ℝ, M₂ *ᵥ y = θ • y ∧ ∑ b : B, y b ≠ 0) ↔
      (∃ x : A → ℝ, M₁ *ᵥ x = θ • x ∧ ∑ a : A, x a ≠ 0) :=
    ⟨fun ⟨y, hyM, hys⟩ ↦ ⟨y ∘ e, funext fun a ↦ by
        simpa [hre, Matrix.mulVec, dotProduct, ← Equiv.sum_comp e] using congrFun hyM (e a),
        by simpa [← Equiv.sum_comp e] using hys⟩,
     fun ⟨x, hxM, hxs⟩ ↦ ⟨x ∘ e.symm, funext fun b ↦ by
        simpa [hre, Matrix.mulVec, dotProduct, ← Equiv.sum_comp e.symm] using
          congrFun hxM (e.symm b), by simpa [← Equiv.sum_comp e.symm] using hxs⟩⟩
  rw [show eigDeficit M₂ θ = eigDeficit M₁ θ by unfold eigDeficit; split_ifs with h2 h1 h1 <;>
    first | rfl | exact absurd (hiff.mp h2) h1 | exact absurd (hiff.mpr h1) h2,
    hre, Matrix.charpoly_reindex]
private lemma cographDistApprox_eq_const_smul {W : Type*} [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (isJoin : Bool) (h : H = cond isJoin ⊤ ⊥) :
    cographDistApprox H = cond isJoin (1 : ℝ) 2 • (Matrix.of (fun _ _ ↦ (1 : ℝ)) - 1) := by
  cases isJoin <;> ext u v <;> by_cases e : u = v <;> simp [h, e]
private lemma cographDistApprox_binary_step {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (hfin : Fintype (V₁ ⊕ V₂)) (dEq : DecidableEq (V₁ ⊕ V₂)) [hne : Nonempty (V₁ ⊕ V₂)]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (isJoin : Bool) (hrel : DecidableRel (cond isJoin (G₁.join G₂) (G₁ ⊕g G₂)).Adj) {θ : ℝ}
    (hθc : θ + cond isJoin (1 : ℝ) 2 ≠ 0)
    (ih₁ : [Nonempty V₁] → (cographDistApprox G₁).charpoly.roots.count θ +
      eigDeficit (cographDistApprox G₁) θ ≤ dilworthNumber G₁)
    (ih₂ : [Nonempty V₂] → (cographDistApprox G₂).charpoly.roots.count θ +
      eigDeficit (cographDistApprox G₂) θ ≤ dilworthNumber G₂) :
    let G₀ : SimpleGraph (V₁ ⊕ V₂) := cond isJoin (G₁.join G₂) (G₁ ⊕g G₂)
    (@cographDistApprox (V₁ ⊕ V₂) dEq G₀ hrel).charpoly.roots.count θ +
      @eigDeficit (V₁ ⊕ V₂) hfin (@cographDistApprox (V₁ ⊕ V₂) dEq G₀ hrel) θ ≤
      @dilworthNumber (V₁ ⊕ V₂) hfin G₀ := by
  obtain rfl : hfin = instFintypeSum V₁ V₂ := Subsingleton.elim _ _
  obtain rfl : dEq = instDecidableEqSum := funext₂ fun _ _ ↦ Subsingleton.elim _ _; intro G₀
  have hblocks : cographDistApprox G₀ =
      blockConstMatrix (cographDistApprox G₁) (cographDistApprox G₂) (cond isJoin 1 2) := by
    revert hrel; cases isJoin <;> intro _ <;>
      ext (u | u) (v | v) <;> simp [G₀, blockConstMatrix, cographDistApprox_apply]
  rcases isEmpty_or_nonempty V₁ with he₁ | hne₁
  · let instNE₂ : Nonempty V₂ := hne.elim (fun | .inl a => (he₁.false a).elim | .inr b => ⟨b⟩)
    let e : G₂ ≃g G₀ := by clear hblocks; revert hrel; cases isJoin <;> intro _ <;>
      exact ⟨(Equiv.emptySum V₁ V₂).symm, by simp [G₀]⟩
    rw [cographDistApprox_reindex_inv_sum e.toEquiv (cographDistApprox_reindex e) θ,
      ← Iso.dilworthNumber_eq e]; exact @ih₂ instNE₂
  · rcases isEmpty_or_nonempty V₂ with he₂ | hne₂
    · let e : G₁ ≃g G₀ := by clear hblocks; revert hrel; cases isJoin <;> intro _ <;>
        exact ⟨(Equiv.sumEmpty V₁ V₂).symm, by simp [G₀]⟩
      rw [cographDistApprox_reindex_inv_sum e.toEquiv (cographDistApprox_reindex e) θ,
        ← Iso.dilworthNumber_eq e]; exact @ih₁ hne₁
    · have hB := cographDistApprox_fromBlocks_bound
        (isSymm_cographDistApprox G₁) (isSymm_cographDistApprox G₂) (cond isJoin 1 2) θ
      rw [← hblocks] at hB
      by_cases hp1 : G₁ = cond isJoin ⊤ ⊥
      · rw [show dilworthNumber G₀ = dilworthNumber G₂ by cases isJoin <;> first
          | exact dilworthNumber_sum_of_bot_left hp1 | exact dilworthNumber_join_of_top_left hp1]
        exact (hB.2 (cographDistApprox_eq_const_smul isJoin hp1) hθc).trans (@ih₂ hne₂)
      · by_cases hp2 : G₂ = cond isJoin ⊤ ⊥
        · have hre : cographDistApprox G₀ = (blockConstMatrix (cographDistApprox G₂)
              (cographDistApprox G₁) (cond isJoin 1 2)).reindex (Equiv.sumComm V₂ V₁)
              (Equiv.sumComm V₂ V₁) := by rw [hblocks]; ext (u | u) (v | v) <;> rfl
          have hB' := cographDistApprox_fromBlocks_bound
            (isSymm_cographDistApprox G₂) (isSymm_cographDistApprox G₁) (cond isJoin 1 2) θ
          rw [show dilworthNumber G₀ = dilworthNumber G₁ by cases isJoin <;> first
              | exact dilworthNumber_sum_of_bot_right hp2
              | exact dilworthNumber_join_of_top_right hp2,
            cographDistApprox_reindex_inv_sum (Equiv.sumComm V₂ V₁) hre θ]
          exact (hB'.2 (cographDistApprox_eq_const_smul isJoin hp2) hθc).trans (@ih₁ hne₁)
        · rw [show dilworthNumber G₀ = dilworthNumber G₁ + dilworthNumber G₂ by
            cases isJoin <;> first
              | exact dilworthNumber_sum_of_ne_bot hp1 hp2
              | exact dilworthNumber_join_of_ne_top hp1 hp2]
          exact hB.1.trans (Nat.add_le_add (@ih₁ hne₁) (@ih₂ hne₂))
private lemma mult_cographDistApprox_of_isCotree {V : Type*} {G : SimpleGraph V}
    (hcot : G.IsCotree) :
    ∀ [Fintype V] [DecidableEq V] [Nonempty V] [DecidableRel G.Adj] {θ : ℝ},
      θ ≠ -2 → θ ≠ -1 →
      (cographDistApprox G).charpoly.roots.count θ + eigDeficit (cographDistApprox G) θ ≤
        dilworthNumber G := by
  induction hcot with
  | @of_subsingleton W hsub H =>
    intro _ _ _ _ θ _ _
    have hB0 : cographDistApprox H = 0 := by ext u v; simp [Subsingleton.elim u v]
    have hcard1 : Fintype.card W = 1 :=
      le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr hsub) Fintype.card_pos
    rw [hB0, Matrix.charpoly_zero, hcard1, pow_one, Polynomial.roots_X, show dilworthNumber H = 1
      by rw [show H = ⊥ by ext u v; simp [Subsingleton.elim u v], dilworthNumber_bot]]
    exact (em (θ = 0)).elim
      (fun h ↦ by subst h; rw [eigDeficit_eq_zero ⟨fun _ ↦ 1, by simp, by simp [hcard1]⟩]; simp)
      (fun h ↦ by simpa [h] using eigDeficit_le_one (0 : Matrix W W ℝ) θ)
  | @sum V₁ V₂ G₁ G₂ _ _ ih₁ ih₂ =>
    intro hfin dEq hne hrel θ hθ2 hθ1; classical
    let hF₁ := @Fintype.sumLeft V₁ V₂ hfin; let hF₂ := @Fintype.sumRight V₁ V₂ hfin
    exact cographDistApprox_binary_step hfin dEq false hrel
      (fun h ↦ hθ2 (by simp only [Bool.cond_false] at h; linarith)) (ih₁ hθ2 hθ1) (ih₂ hθ2 hθ1)
  | @join V₁ V₂ G₁ G₂ _ _ ih₁ ih₂ =>
    intro hfin dEq hne hrel θ hθ2 hθ1; classical
    let hF₁ := @Fintype.sumLeft V₁ V₂ hfin; let hF₂ := @Fintype.sumRight V₁ V₂ hfin
    exact cographDistApprox_binary_step hfin dEq true hrel
      (fun h ↦ hθ1 (by simp only [Bool.cond_true] at h; linarith)) (ih₁ hθ2 hθ1) (ih₂ hθ2 hθ1)
  | @of_iso V₁ V₂ G₁ G₂ e _ ih =>
    intro _ _ hne₂ _ θ hθ2 hθ1; classical
    let hF₁ := Fintype.ofEquiv V₂ e.symm.toEquiv; let hNE₁ := Nonempty.map e.symm hne₂
    rw [cographDistApprox_reindex_inv_sum e.toEquiv (cographDistApprox_reindex e) θ,
      ← Iso.dilworthNumber_eq e]; exact ih hθ2 hθ1
/-- Strengthened Lou--Lin bound on `cographDistApprox G` for any nonempty finite cograph `G`. -/
theorem mult_cographDistApprox_add_le_dilworthNumber {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hcog : G.IsCograph) {θ : ℝ}
    (hθ2 : θ ≠ -2) (hθ1 : θ ≠ -1) :
    (cographDistApprox G).charpoly.roots.count θ +
        (@ite ℕ (∃ x : V → ℝ, cographDistApprox G *ᵥ x = θ • x ∧ ∑ v : V, x v ≠ 0)
          (Classical.propDecidable _) 0 1) ≤ dilworthNumber G :=
  mult_cographDistApprox_of_isCotree hcog.isCotree hθ2 hθ1
/-- **Lou--Lin Theorem (multiplicity bound `thm:LouLin`)**: for every finite connected cograph `G`
and every `θ ∉ {-2, -1}`, the multiplicity of `θ` in `(G.distanceMatrix ℝ).charpoly.roots` is at
most `dilworthNumber G`. -/
theorem mult_dist_eigenvalue_le_dilworthNumber {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcog : G.IsCograph)
    {θ : ℝ} (hθ2 : θ ≠ -2) (hθ1 : θ ≠ -1) :
    (G.distanceMatrix ℝ).charpoly.roots.count θ ≤ dilworthNumber G := by classical
  have hneV : Nonempty V := hconn.nonempty
  rw [distanceMatrix_eq_cographDistApprox hconn hcog]
  exact Nat.le_trans (Nat.le_add_right _ _)
    (mult_cographDistApprox_add_le_dilworthNumber hcog hθ2 hθ1)
/-- **Lou--Lin Theorem (`thm:LouLin`)**: for any finite connected cograph `G`, every distance
eigenvalue `θ ≠ -2, -1` has multiplicity at most `dilworthNumber G`, and `(G.distanceMatrix ℝ)`
has no eigenvalue in `Set.Ioo (-2 : ℝ) (-1)`. -/
theorem louLin_distanceMatrix {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcog : G.IsCograph) :
    (∀ θ : ℝ, θ ≠ -2 → θ ≠ -1 → (G.distanceMatrix ℝ).charpoly.roots.count θ ≤ dilworthNumber G) ∧
    (∀ θ ∈ Set.Ioo (-2 : ℝ) (-1), θ ∉ (G.distanceMatrix ℝ).charpoly.roots) :=
  ⟨fun _ h2 h1 ↦ mult_dist_eigenvalue_le_dilworthNumber hconn hcog h2 h1,
    no_dist_eigenvalue_Ioo_neg_two_neg_one hconn hcog⟩

end LouLinTheorem

/-! ### 3. Trivial Sets and Distance-Laplacian Simplicity (`thm:DLsimple`) -/
section TrivialSetsAndDLSimple

/-- The distance-Laplacian trivial set `𝒯^L(cGraph α)`: `Tr_i + 1` on clique blocks (`Even i.1`,
`2 ≤ α i`) and `Tr_i + 2` on independent blocks (`Odd i.1`, `2 ≤ α i`). -/
@[expose]
def distLapTrivialSet {m : ℕ} (α : Fin m → ℕ) : Set ℝ :=
  {θ | ∃ i : Fin m, 2 ≤ α i ∧
    ((Even i.1 ∧ θ = (blockTransmission α i : ℝ) + 1) ∨
     (Odd i.1 ∧ θ = (blockTransmission α i : ℝ) + 2))}
/-- Definitional unfolding of `distLapTrivialSet`. -/
theorem distLapTrivialSet_def {m : ℕ} (α : Fin m → ℕ) :
    distLapTrivialSet α = {θ | ∃ i : Fin m, 2 ≤ α i ∧
      ((Even i.1 ∧ θ = (blockTransmission α i : ℝ) + 1) ∨
       (Odd i.1 ∧ θ = (blockTransmission α i : ℝ) + 2))} := rfl
/-- Membership characterization for `distLapTrivialSet α`. -/
@[simp] theorem mem_distLapTrivialSet_iff {m : ℕ} (α : Fin m → ℕ) {θ : ℝ} :
    θ ∈ distLapTrivialSet α ↔ ∃ i : Fin m, 2 ≤ α i ∧
      ((Even i.1 ∧ θ = (blockTransmission α i : ℝ) + 1) ∨
       (Odd i.1 ∧ θ = (blockTransmission α i : ℝ) + 2)) := Iff.rfl
/-- The distance signless Laplacian trivial set `𝒯^Q(cGraph α)`: `Tr_i - 1` on clique blocks
(`Even i.1`, `2 ≤ α i`) and `Tr_i - 2` on independent blocks (`Odd i.1`, `2 ≤ α i`). -/
@[expose]
def distSignlessLapTrivialSet {m : ℕ} (α : Fin m → ℕ) : Set ℝ :=
  {θ | ∃ i : Fin m, 2 ≤ α i ∧
    ((Even i.1 ∧ θ = (blockTransmission α i : ℝ) - 1) ∨
     (Odd i.1 ∧ θ = (blockTransmission α i : ℝ) - 2))}
/-- Definitional unfolding of `distSignlessLapTrivialSet`. -/
theorem distSignlessLapTrivialSet_def {m : ℕ} (α : Fin m → ℕ) :
    distSignlessLapTrivialSet α = {θ | ∃ i : Fin m, 2 ≤ α i ∧
      ((Even i.1 ∧ θ = (blockTransmission α i : ℝ) - 1) ∨
       (Odd i.1 ∧ θ = (blockTransmission α i : ℝ) - 2))} := rfl
/-- Membership characterization for `distSignlessLapTrivialSet α`. -/
@[simp] theorem mem_distSignlessLapTrivialSet_iff {m : ℕ} (α : Fin m → ℕ) {θ : ℝ} :
    θ ∈ distSignlessLapTrivialSet α ↔ ∃ i : Fin m, 2 ≤ α i ∧
      ((Even i.1 ∧ θ = (blockTransmission α i : ℝ) - 1) ∨
       (Odd i.1 ∧ θ = (blockTransmission α i : ℝ) - 2)) := Iff.rfl

private lemma even_sub_succ_iff_odd {m : ℕ} (hm : Even m) (i : Fin m) :
    Even (m - (i.1 + 1)) ↔ Odd i.1 := by
  rw [Nat.even_sub i.isLt, Nat.even_add_one]; simp [hm, Nat.not_even_iff_odd]
private lemma two_mul_sub_propagatedLapEig_eq {m : ℕ} (hm : Even m) {α : Fin m → ℕ}
    (hα : ∀ k, 1 ≤ α k) (i : Fin m) :
    2 * ((∑ k : Fin m, α k : ℕ) : ℝ) - propagatedLapEig α i (partialSum α i.1 : ℝ) =
      (blockTransmission α i : ℝ) + if Even i.1 then 1 else 2 := by
  have htr : (blockTransmission α i : ℝ) =
      2 * ((∑ k : Fin m, α k : ℕ) : ℝ) - 2 - (blockDegree α i : ℝ) := by
    have hdeg := blockDegree_add_one_le hα i; have hs1 : 1 ≤ ∑ k : Fin m, α k := (hα i).trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    rw [blockTransmission_def, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub hs1]
    push_cast; ring
  have hev_m : Even (m - i.1) ↔ Even i.1 := by rw [Nat.even_sub i.isLt.le]; simp [hm]
  have hodd_max (j : Fin m) :
      Odd (m - max i.1 j.1) ↔ (if i.1 < j.1 then Odd j.1 else Odd i.1) := by
    rw [← Nat.not_even_iff_odd, Nat.even_sub (max_le i.isLt.le j.isLt.le)]
    simp only [hm, true_iff, Nat.not_even_iff_odd]
    split_ifs with hlt <;> [rw [max_eq_right hlt.le]; rw [max_eq_left (Nat.not_lt.mp hlt)]]
  let S := Finset.univ.erase i
  have her (f : Fin m → ℝ) (hf : f i = 0) : ∑ k : Fin m, f k = ∑ k ∈ S, f k :=
    (Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)).symm.trans (by rw [hf, add_zero])
  rw [htr, propagatedLapEig_def, partialSum_def, blockDegree_def]
  simp only [Nat.cast_add, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero,
    her (fun k ↦ if k.1 < i.1 then (α k : ℝ) else 0) (by simp),
    her (fun j ↦ if i.1 < j.1 ∧ j.1 % 2 = i.1 % 2 then (α j : ℝ) else 0) (by simp)]
  have htot := Finset.sum_erase_add Finset.univ (fun k : Fin m ↦ (α k : ℝ)) (Finset.mem_univ i)
  by_cases hi : Even i.1
  · have hsum : ∑ j ∈ S, ((if Odd (m - max i.1 j.1) then (α j : ℝ) else 0) +
        ((if j.1 < i.1 then (α j : ℝ) else 0) +
          if i.1 < j.1 ∧ j.1 % 2 = i.1 % 2 then (α j : ℝ) else 0)) = ∑ k ∈ S, (α k : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1) with hlt | hlt <;>
          by_cases hj' : Even j.1 <;> simp [hodd_max j, hlt, hj', Nat.not_lt.mpr hlt.le,
            Nat.even_iff.mp hi, ← Nat.even_iff, Nat.not_odd_iff_even, hi]
    simp only [Finset.sum_add_distrib] at hsum; simp only [hev_m.mpr hi,
      (even_sub_succ_iff_odd hm i).not.mpr (Nat.not_odd_iff_even.mpr hi), hi, ↓reduceIte,
      Nat.cast_sub (hα i), Nat.cast_one]; linarith
  · have ho := Nat.not_even_iff_odd.mp hi
    have hsum : ∑ j ∈ S, (if Odd (m - max i.1 j.1) then (α j : ℝ) else 0) =
        ∑ j ∈ S, ((if j.1 < i.1 then (α j : ℝ) else 0) +
          if i.1 < j.1 ∧ j.1 % 2 = i.1 % 2 then (α j : ℝ) else 0) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1) with hlt | hlt <;>
          by_cases hj' : Odd j.1 <;> simp [hodd_max j, hlt, hj', Nat.not_lt.mpr hlt.le,
            Nat.odd_iff.mp ho, ← Nat.odd_iff, ho]
    simp only [Finset.sum_add_distrib] at hsum; simp only [mt hev_m.mp hi,
      (even_sub_succ_iff_odd hm i).mpr ho, hi, ↓reduceIte, zero_add]; linarith
private lemma injective_propagatedLapEig_zero {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) :
    Function.Injective (fun i : Fin m ↦ propagatedLapEig α i 0) := by
  have hev_diff (i : Fin m) (hi : Even i.1) : propagatedLapEig α i 0 =
      (∑ j : Fin m, if Odd j.1 then (α j : ℝ) else 0) +
        ∑ j : Fin m, if j.1 ≤ i.1 ∧ Even j.1 then (α j : ℝ) else 0 := by
    rw [propagatedLapEig_def]; simp only [(even_sub_succ_iff_odd hm_even i).not.mpr
      (Nat.not_odd_iff_even.mpr hi), ↓reduceIte, sub_zero, Nat.cast_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : Even j.1 <;> by_cases hlt : i.1 < j.1 <;> simp [hj, hlt,
        Nat.even_iff.mp hi, ← Nat.even_iff, Nat.not_odd_iff_even,
        show j.1 ≤ i.1 ↔ ¬ i.1 < j.1 from not_lt.symm]
  have hodd_val (i : Fin m) (hi : Odd i.1) :
      propagatedLapEig α i 0 = ∑ j : Fin m, if i.1 < j.1 ∧ Odd j.1 then (α j : ℝ) else 0 := by
    rw [propagatedLapEig_def]; simp [(even_sub_succ_iff_odd hm_even i).mpr hi,
      Nat.odd_iff.mp hi, ← Nat.odd_iff]
  have hsum_lt (p q : Fin m → Prop) [DecidablePred p] [DecidablePred q]
      (hpq : ∀ j, p j → q j) {k : Fin m} (hkq : q k) (hkp : ¬ p k) :
      (∑ j : Fin m, if p j then (α j : ℝ) else 0) < ∑ j : Fin m, if q j then (α j : ℝ) else 0 :=
    Finset.sum_lt_sum (fun j _ ↦ if hj : p j then by simp [hj, hpq j hj]
      else by split_ifs <;> positivity)
      ⟨k, Finset.mem_univ _, by simp [hkq, hkp, Nat.cast_pos.mpr (hα k)]⟩
  have hodd_lt_even {a b : Fin m} (ha : Odd a.1) (hb : Even b.1) :
      propagatedLapEig α a 0 < propagatedLapEig α b 0 := by
    rw [hodd_val a ha, hev_diff b hb]
    exact lt_add_of_le_of_pos (Finset.sum_le_sum fun j _ ↦ by split_ifs <;> simp_all)
      (Finset.sum_pos' (fun _ _ ↦ by split_ifs <;> positivity)
        ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [Nat.cast_pos.mpr (hα ⟨0, by omega⟩)]⟩)
  have hlt_ne {a b : Fin m} (hab : a < b) : propagatedLapEig α a 0 ≠ propagatedLapEig α b 0 := by
    rcases em (Even a.1) with ha | ha <;> rcases em (Even b.1) with hb | hb
    · rw [hev_diff a ha, hev_diff b hb]; exact ne_of_lt (add_lt_add_right (hsum_lt
        (fun j ↦ j.1 ≤ a.1 ∧ Even j.1) (fun j ↦ j.1 ≤ b.1 ∧ Even j.1)
        (fun _ h ↦ ⟨h.1.trans hab.le, h.2⟩) ⟨le_rfl, hb⟩ fun h ↦ not_le.mpr hab h.1) _)
    · exact ne_of_gt (hodd_lt_even (Nat.not_even_iff_odd.mp hb) ha)
    · exact ne_of_lt (hodd_lt_even (Nat.not_even_iff_odd.mp ha) hb)
    · rw [hodd_val a (Nat.not_even_iff_odd.mp ha), hodd_val b (Nat.not_even_iff_odd.mp hb)]
      exact ne_of_gt (hsum_lt (fun j ↦ b.1 < j.1 ∧ Odd j.1) (fun j ↦ a.1 < j.1 ∧ Odd j.1)
        (fun _ h ↦ ⟨lt_trans hab h.1, h.2⟩) ⟨hab, Nat.not_even_iff_odd.mp hb⟩ fun h ↦ by omega)
  intro i j hij; by_contra hne
  rcases lt_or_gt_of_ne hne with h | h; exacts [hlt_ne h hij, hlt_ne h hij.symm]
/-- **Theorem (`thm:DLsimple`)**: for every connected $\mathcal{C}$-graph `cGraph α` (`2 ≤ m`,
`Even m`, `∀ i, 1 ≤ α i`) and every eigenvalue `θ ∉ distLapTrivialSet α` of
`(cGraph α).distLapMatrix ℝ`, `θ` has algebraic multiplicity `1` (hence `≤ dilworthNumber`, with
equality iff `dilworthNumber = 1`). -/
theorem distLap_nonTrivial_multiplicity_eq_one {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) {θ : ℝ}
    (hθ : θ ∈ ((cGraph α).distLapMatrix ℝ).charpoly.roots) (hnt : θ ∉ distLapTrivialSet α) :
    ((cGraph α).distLapMatrix ℝ).charpoly.roots.count θ = 1 ∧
      ((cGraph α).distLapMatrix ℝ).charpoly.roots.count θ ≤ dilworthNumber (cGraph α) ∧
      (((cGraph α).distLapMatrix ℝ).charpoly.roots.count θ = dilworthNumber (cGraph α) ↔
        dilworthNumber (cGraph α) = 1) := by
  let n : ℝ := ((∑ k : Fin m, α k : ℕ) : ℝ); let last : Fin m := ⟨m - 1, by omega⟩
  have hq_last : propagatedLapEig α last 0 = 0 := by
    have ho : Odd last.1 :=
      Nat.odd_iff.mpr (by have hm0 := Nat.even_iff.mp hm_even; dsimp [last]; omega)
    rw [propagatedLapEig_def]; simp only [last, (even_sub_succ_iff_odd hm_even last).mpr ho,
      ↓reduceIte, zero_add]
    exact Finset.sum_eq_zero fun j _ ↦ by have hj := j.isLt; simp [show ¬ m - 1 < j.1 by omega]
  let Q : Multiset ℝ := Finset.univ.val.map (fun i : Fin m ↦ propagatedLapEig α i 0)
  let Lloc : Multiset ℝ :=
    ∑ i : Fin m, Multiset.replicate (α i - 1) (propagatedLapEig α i (partialSum α i.1 : ℝ))
  have hL_split : ((cGraph α).lapMatrix ℝ).charpoly.roots = Q + Lloc := by
    rw [roots_charpoly_lapMatrix_cGraph_eq_closedForm (by omega) hα]
    have hsplit (i : Fin m) : (if i.1 = 0 then Multiset.replicate (α i) (propagatedLapEig α i 0)
         else propagatedLapEig α i 0 ::ₘ Multiset.replicate (α i - 1)
           (propagatedLapEig α i (partialSum α i.1 : ℝ))) = {propagatedLapEig α i 0} +
        Multiset.replicate (α i - 1) (propagatedLapEig α i (partialSum α i.1 : ℝ)) := by
      split_ifs with hi0
      · rw [hi0, partialSum_zero, Nat.cast_zero, ← Multiset.replicate_one,
          ← Multiset.replicate_add, Nat.add_sub_of_le (hα i)]
      · rfl
    simp_rw [hsplit, Finset.sum_add_distrib]
    exact congrArg (· + Lloc) ((congrArg Multiset.sum (Multiset.map_map
      (fun x : ℝ ↦ ({x} : Multiset ℝ)) (propagatedLapEig α · 0) Finset.univ.val).symm).trans
      (Multiset.sum_map_singleton Q))
  have hDL_split : ((cGraph α).distLapMatrix ℝ).charpoly.roots =
      (0 ::ₘ (Finset.univ.erase last).val.map (fun i : Fin m ↦ 2 * n - propagatedLapEig α i 0)) +
        Lloc.map (fun μ ↦ 2 * n - μ) := by
    have hQ : Q = 0 ::ₘ (Finset.univ.erase last).val.map (propagatedLapEig α · 0) := by
      change (Finset.univ : Finset (Fin m)).val.map _ = _
      rw [← Multiset.cons_erase (Finset.mem_val.mpr (Finset.mem_univ last)),
        Multiset.map_cons, hq_last, Finset.erase_val]
    rw [roots_charpoly_distLapMatrix_cGraph hm hm_even hα, hL_split, hQ, Multiset.cons_add,
      Multiset.erase_cons_head, Multiset.map_add, Multiset.map_map, Multiset.cons_add]; rfl
  have hnodup : (0 ::ₘ (Finset.univ.erase last).val.map
      (fun i : Fin m ↦ 2 * n - propagatedLapEig α i 0)).Nodup := by
    rw [Multiset.nodup_cons]; refine ⟨fun hmem ↦ ?_, Multiset.Nodup.map_on (fun i _ j _ heq ↦
        injective_propagatedLapEig_zero hm hm_even hα (by linarith)) (Finset.univ.erase last).nodup⟩
    obtain ⟨i, _, heq⟩ := Multiset.mem_map.mp hmem
    have hi_le := (le_card_of_mem_roots_charpoly_lapMatrix_cGraph α (hL_split ▸
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨i, by simp, rfl⟩)))).2
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr
      (Finset.sum_pos (fun k _ ↦ hα k) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩); linarith
  have hloc_cnt : (Lloc.map (fun μ ↦ 2 * n - μ)).count θ = 0 := by
    rw [Multiset.count_eq_zero]; intro hmem; obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hmem
    obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hμ; rw [Multiset.mem_replicate] at hi
    rw [hi.2, two_mul_sub_propagatedLapEig_eq hm_even hα i] at hnt
    exact hnt ((mem_distLapTrivialSet_iff α).mpr ⟨i, by omega, (em (Even i.1)).elim
      (fun h ↦ Or.inl ⟨h, by simp [h]⟩) (fun h ↦ Or.inr ⟨Nat.not_even_iff_odd.mp h, by simp [h]⟩)⟩)
  have hcount1 : ((cGraph α).distLapMatrix ℝ).charpoly.roots.count θ = 1 := by
    rw [hDL_split, Multiset.count_add, hloc_cnt, add_zero]; rw [hDL_split, Multiset.mem_add] at hθ
    exact Multiset.count_eq_one_of_mem hnodup
      (hθ.elim id fun hc ↦ False.elim (Multiset.count_eq_zero.mp hloc_cnt hc))
  have hdil := @one_le_dilworthNumber _ _ ⟨⟨⟨0, by omega⟩, ⟨0, hα ⟨0, by omega⟩⟩⟩⟩ (cGraph α)
  exact ⟨hcount1, by omega, by rw [hcount1]; exact eq_comm⟩

end TrivialSetsAndDLSimple

/-! ### 4. Worked Counterexample to Quotient Simplicity: `C(1, 3, 1, 2)` (`ex:DQquotientrepeat`) -/
section ExampleDQQuotientRepeat
open SimpleGraph

private lemma ex_1_3_1_2_hα : ∀ i : Fin 4, 1 ≤ (![1, 3, 1, 2] : Fin 4 → ℕ) i := by decide
private lemma ex_1_3_1_2_blockDegree : blockDegree ![1, 3, 1, 2] = ![5, 3, 2, 5] := by decide
private lemma ex_1_3_1_2_blockTransmission : blockTransmission ![1, 3, 1, 2] = ![7, 9, 10, 7] := by
  funext i; fin_cases i <;> simp [blockTransmission_def, Fin.sum_univ_four, ex_1_3_1_2_blockDegree]
/-- Exact `4 × 4` quotient matrix `Q_{D^Q}` of `C(1, 3, 1, 2)` (`ex:DQquotientrepeat`). -/
theorem ex_1_3_1_2_distSignlessQuotient :
    distSignlessQuotient ![1, 3, 1, 2] = Matrix.of (fun i j : Fin 4 ↦
      (![ ![7, 3, 2, 2], ![1, 13, 2, 2], ![2, 6, 10, 2], ![1, 3, 1, 9] ] :
        Fin 4 → Fin 4 → ℝ) i j) := by
  have hpar : Even 0 ∧ ¬ Even 1 ∧ Even 2 ∧ ¬ Even 3 ∧ Odd 1 ∧ ¬ Odd 2 ∧ Odd 3 := by decide
  ext i j; fin_cases i <;> fin_cases j <;> simp [ex_1_3_1_2_blockTransmission, hpar] <;> norm_num
/-- Exact characteristic polynomial of `distSignlessQuotient ![1, 3, 1, 2]`:
`(X - C 8)^2 * (X^2 - C 23 * X + C 100)` (`ex:DQquotientrepeat`). -/
theorem ex_1_3_1_2_quotient_charpoly :
    (distSignlessQuotient ![1, 3, 1, 2]).charpoly = (Polynomial.X - Polynomial.C 8) ^ 2 *
      (Polynomial.X ^ 2 - Polynomial.C 23 * Polynomial.X + Polynomial.C 100) := by
  rw [Matrix.charpoly, ex_1_3_1_2_distSignlessQuotient]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Fin.sum_univ_one, Matrix.det_fin_zero, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.charmatrix_apply, Matrix.of_apply, Fin.succAbove,
    Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; simp only [map_ofNat]; ring
/-- In `C(1, 3, 1, 2)`, `θ = 8` has multiplicity `2` in `(D^Q(C(1, 3, 1, 2))).charpoly.roots`
and `8 ∉ distSignlessLapTrivialSet ![1, 3, 1, 2]` (`ex:DQquotientrepeat`). -/
theorem ex_1_3_1_2_mult_eight :
    ((cGraph ![1, 3, 1, 2]).distSignlessLapMatrix ℝ).charpoly.roots.count 8 = 2 ∧
      (8 : ℝ) ∉ distSignlessLapTrivialSet ![1, 3, 1, 2] := by
  have hpar : Even 0 ∧ ¬ Even 1 ∧ Even 2 ∧ ¬ Even 3 := by decide
  have hloc_vec : distSignlessLocalEig ![1, 3, 1, 2] = ![6, 7, 9, 5] := by
    funext i; fin_cases i <;>
      simp [distSignlessLocalEig_def, ex_1_3_1_2_blockTransmission, hpar] <;> norm_num
  let P : Polynomial ℝ := Polynomial.X ^ 2 - Polynomial.C 23 * Polynomial.X + Polynomial.C 100
  have hP0 : P ≠ 0 := fun h ↦ by have hp := congrArg (Polynomial.eval 8) h; norm_num [P] at hp
  have hq : (distSignlessQuotient ![1, 3, 1, 2]).charpoly.roots.count 8 = 2 := by
    rw [ex_1_3_1_2_quotient_charpoly, Polynomial.roots_mul
        (mul_ne_zero (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 8)) hP0), Multiset.count_add,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
      Multiset.count_replicate_self, Multiset.count_eq_zero.mpr fun h ↦ by
        have hr := (Polynomial.mem_roots hP0).mp h; norm_num [Polynomial.IsRoot, P] at hr, add_zero]
  refine ⟨by rw [roots_charpoly_distSignlessLapMatrix_cGraph (by decide) (by decide) ex_1_3_1_2_hα,
      Fin.sum_univ_four, hloc_vec, Multiset.count_add, hq]; simp, ?_⟩
  rw [mem_distSignlessLapTrivialSet_iff]; rintro ⟨i, hi, h⟩
  rw [ex_1_3_1_2_blockTransmission] at h
  fin_cases i <;> first | exact absurd hi (by decide) |
    exact h.elim (fun ⟨hev, _⟩ ↦ absurd hev (by decide)) fun ⟨_, hθ⟩ ↦ by norm_num at hθ
/-- Direct computation of the Dilworth number of `C(1, 3, 1, 2)`:
`dilworthNumber (cGraph ![1, 3, 1, 2]) = 2` (`ex:DQquotientrepeat`). -/
theorem ex_1_3_1_2_dilworth : dilworthNumber (cGraph ![1, 3, 1, 2]) = 2 := by
  let α₄ : Fin 4 → ℕ := ![1, 3, 1, 2]; let α₃ : Fin 3 → ℕ := fun i ↦ α₄ i.castSucc
  let α₂ : Fin 2 → ℕ := fun i ↦ α₃ i.castSucc
  have hd₂ : dilworthNumber (cGraph α₂) = 1 := by
    rw [← Iso.dilworthNumber_eq (cGraphSuccJoinIso α₂),
      @dilworthNumber_join_of_top_left _ _ _ _ ⟨⟨0, by decide⟩⟩ _ _ (by
        ext ⟨i, a⟩ ⟨j, b⟩; fin_cases i; fin_cases j; fin_cases a; fin_cases b; simp),
      @dilworthNumber_bot _ _ ⟨⟨0, by decide⟩⟩]
  have hd₃ : dilworthNumber (cGraph α₃) = 1 := by
    rw [← Iso.dilworthNumber_eq (cGraphSuccJoinIso α₃),
      @dilworthNumber_join_of_top_right _ _ _ _ ⟨⟨0, ⟨0, by decide⟩⟩⟩ _ _ (by
        ext a b; fin_cases a; fin_cases b; simp), dilworthNumber_compl, hd₂]
  rw [← Iso.dilworthNumber_eq (cGraphSuccJoinIso α₄), @dilworthNumber_join_of_ne_top _ _ _ _ _ _
    (fun h ↦ (by rw [h, top_adj]; decide : ((cGraph α₃)ᶜ).Adj ⟨0, ⟨0, by decide⟩⟩
      ⟨2, ⟨0, by decide⟩⟩).2 (by decide))
    (fun h ↦ (by rw [h, top_adj]; decide : (⊥ : SimpleGraph (Fin (α₄ 3))).Adj ⟨0, by decide⟩
      ⟨1, by decide⟩)), dilworthNumber_compl, hd₃, @dilworthNumber_bot _ _ ⟨⟨0, by decide⟩⟩]

end ExampleDQQuotientRepeat

/-! ### 5. Distance Signless Laplacian Dilworth Multiplicity Conjecture (`conj:DQdilworth`) -/
section ConjectureDQDilworth

/-- **Conjecture (`conj:DQdilworth`)**: for every connected $\mathcal{C}$-graph `cGraph α`
(`2 ≤ m`, `Even m`, `∀ i, 1 ≤ α i`), every eigenvalue `θ ∉ distSignlessLapTrivialSet α` of
`(cGraph α).distSignlessLapMatrix ℝ` satisfies `mult(θ) ≤ dilworthNumber (cGraph α)`. -/
@[expose]
def ConjDQDilworth : Prop :=
  ∀ {m : ℕ}, 2 ≤ m → Even m → ∀ {α : Fin m → ℕ}, (∀ i, 1 ≤ α i) → ∀ {θ : ℝ},
    θ ∈ ((cGraph α).distSignlessLapMatrix ℝ).charpoly.roots →
    θ ∉ distSignlessLapTrivialSet α →
    ((cGraph α).distSignlessLapMatrix ℝ).charpoly.roots.count θ ≤ dilworthNumber (cGraph α)
/-- Definitional unfolding of `ConjDQDilworth`. -/
theorem conjDQDilworth_def : ConjDQDilworth ↔
    ∀ {m : ℕ}, 2 ≤ m → Even m → ∀ {α : Fin m → ℕ}, (∀ i, 1 ≤ α i) → ∀ {θ : ℝ},
      θ ∈ ((cGraph α).distSignlessLapMatrix ℝ).charpoly.roots →
      θ ∉ distSignlessLapTrivialSet α →
      ((cGraph α).distSignlessLapMatrix ℝ).charpoly.roots.count θ ≤ dilworthNumber (cGraph α) :=
  Iff.rfl
/-- Tightness witness for `ConjDQDilworth` (`ex:DQquotientrepeat`): on `C(1, 3, 1, 2)`,
`θ = 8` lies outside `distSignlessLapTrivialSet ![1, 3, 1, 2]` and attains equality `2 = 2`. -/
theorem ex_1_3_1_2_attains_conjDQDilworth :
    (8 : ℝ) ∈ ((cGraph ![1, 3, 1, 2]).distSignlessLapMatrix ℝ).charpoly.roots ∧
      (8 : ℝ) ∉ distSignlessLapTrivialSet ![1, 3, 1, 2] ∧
      ((cGraph ![1, 3, 1, 2]).distSignlessLapMatrix ℝ).charpoly.roots.count 8 =
        dilworthNumber (cGraph ![1, 3, 1, 2]) :=
  ⟨Multiset.count_pos.mp (by rw [ex_1_3_1_2_mult_eight.1]; decide),
    ex_1_3_1_2_mult_eight.2, by rw [ex_1_3_1_2_mult_eight.1, ex_1_3_1_2_dilworth]⟩

end ConjectureDQDilworth

end Papers.arxiv_2610_08599
