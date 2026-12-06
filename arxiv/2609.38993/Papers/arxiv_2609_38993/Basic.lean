module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saman Farhat, Mehrak Shirkhani,
   "Pair-Defensive Silver Colourings of Hypercubes", arXiv:2609.38993,
   https://arxiv.org/abs/2609.38993. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DegenerateMixing
public import PaperLib.Combinatorics.SimpleGraph.HalvedGraph
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Defensive Silver Colourings, Hall's Formulation, and Hypercube Setup

Formalizes Section 2 of *Pair-Defensive Silver Colourings of
Hypercubes* (`arXiv:2609.38993v1`), together with parity-class and halved-cube bridges on
`SimpleGraph.hypercubeGraph`.

## Main declarations

- `Papers.arxiv_2609_38993.SetDefendsAttack`, `Papers.arxiv_2609_38993.SetDefends`,
  `Papers.arxiv_2609_38993.IsDefensiveSilver`, `Papers.arxiv_2609_38993.defensiveSilverNumber`,
  `Papers.arxiv_2609_38993.IsSilverColoring`.
- `Papers.arxiv_2609_38993.setDefends_iff_hall`,
  `Papers.arxiv_2609_38993.setDefends_iff_hall_connected_square`.
- `Papers.arxiv_2609_38993.isDefensiveSilver_one_iff_isSilverColoring`.
- `Papers.arxiv_2609_38993.exists_isDefensiveSilver_two_imp_connectedComponent_iso_completeGraph`.
- `Papers.arxiv_2609_38993.evenParity`, `Papers.arxiv_2609_38993.oddParity`,
  `Papers.arxiv_2609_38993.defensiveSilverCube`, `Papers.arxiv_2609_38993.halvedOddCube`,
  `Papers.arxiv_2609_38993.halvedOddCubeIsoHalvedCube`,
  `Papers.arxiv_2609_38993.flipCoordIso`.

## Source correspondence

- Definition 2.1: `SetDefendsAttack`, `SetDefends`, `IsDefensiveSilver`,
  `defensiveSilverNumber`, `evenParity`, `oddParity`, `defensiveSilverCube`.
- Lemma 2.2: `setDefendsAttack_iff_hall`, `setDefends_iff_hall`.
- Lemma 2.3: `setDefends_iff_hall_connected_square`.
- Proposition 2.4: `isDefensiveSilver_one_iff_isSilverColoring`.
- Theorem 2.5: `exists_isDefensiveSilver_two_imp_connectedComponent_iso_completeGraph`.

## Formalization Notes

None.
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2609_38993

section DefensiveSilverDefinitions

variable {V W α β : Type*}

/-- A set of vertices `C` defends an attack `S` in `G` if there is an injective map from `S`
into `C` sending every `x ∈ S` into its closed neighborhood `G.closedNeighborSet x`. -/
@[expose]
def SetDefendsAttack (G : SimpleGraph V) (C S : Set V) : Prop :=
  ∃ f : S → C, Injective f ∧ ∀ x : S, (f x : V) ∈ G.closedNeighborSet x.1

theorem setDefendsAttack_def (G : SimpleGraph V) (C S : Set V) :
    SetDefendsAttack G C S =
      (∃ f : S → C, Injective f ∧ ∀ x : S, (f x : V) ∈ G.closedNeighborSet x.1) := by rfl

@[simp, grind =]
theorem setDefendsAttack_iff (G : SimpleGraph V) (C S : Set V) :
    SetDefendsAttack G C S ↔
      ∃ f : S → C, Injective f ∧ ∀ x : S, (f x : V) ∈ G.closedNeighborSet x.1 := by exact Iff.rfl

/-- A colour class `C` defends every attack `S ⊆ I` of cardinality at most `k`. -/
@[expose]
def SetDefends (G : SimpleGraph V) (I : Set V) (k : ℕ) (C : Set V) : Prop :=
  ∀ S : Finset V, (S : Set V) ⊆ I → S.card ≤ k → SetDefendsAttack G C (S : Set V)

theorem setDefends_def (G : SimpleGraph V) (I : Set V) (k : ℕ) (C : Set V) :
    SetDefends G I k C =
      ∀ S : Finset V, (S : Set V) ⊆ I → S.card ≤ k → SetDefendsAttack G C (S : Set V) := by rfl

@[simp, grind =]
theorem setDefends_iff (G : SimpleGraph V) (I : Set V) (k : ℕ) (C : Set V) :
    SetDefends G I k C ↔
      ∀ S : Finset V, (S : Set V) ⊆ I → S.card ≤ k → SetDefendsAttack G C (S : Set V) := by
  exact Iff.rfl

/-- A colouring `c : V → α` is an `(I, k, |α|)`-defensive silver colouring of `G` if `I` is an
independent set, `c` is proper and surjective, and every colour class defends all attacks
`S ⊆ I` of size at most `k`. -/
@[mk_iff]
structure IsDefensiveSilver (G : SimpleGraph V) (I : Set V) (k : ℕ) (c : V → α) : Prop where
  indep : G.IsIndepSet I
  proper : G.IsProperColoring c
  surjective : Surjective c
  defends : ∀ i : α, SetDefends G I k (c ⁻¹' {i})

/-- Transferring an `(I, k, |α|)`-defensive silver colouring along a colour equivalence
`e : α ≃ β`. -/
theorem IsDefensiveSilver.comp_equiv {G : SimpleGraph V} {I : Set V} {k : ℕ} {c : V → α}
    (hc : IsDefensiveSilver G I k c) (e : α ≃ β) :
    IsDefensiveSilver G I k (e ∘ c) where
  indep := hc.indep
  proper := fun _ _ hxy heq ↦ hc.proper hxy (e.injective heq)
  surjective := e.surjective.comp hc.surjective
  defends j S hSI hSk := by
    obtain ⟨f, hfinj, hfmem⟩ := hc.defends (e.symm j) S hSI hSk
    refine ⟨fun x ↦ ⟨(f x : V), by
      have hx : c (f x : V) = e.symm j := (f x).2
      simp [hx]⟩, ?_, hfmem⟩
    intro x y hxy
    exact hfinj (Subtype.ext (congrArg (Subtype.val : ↑((e ∘ c) ⁻¹' {j}) → V) hxy))

@[simp]
theorem isDefensiveSilver_comp_equiv_iff {G : SimpleGraph V} {I : Set V} {k : ℕ} {c : V → α}
    (e : α ≃ β) :
    IsDefensiveSilver G I k (e ∘ c) ↔ IsDefensiveSilver G I k c :=
  ⟨fun h ↦ by
    have h' := h.comp_equiv e.symm
    have heq : (e.symm ∘ e ∘ c) = c := by ext x; simp
    rwa [heq] at h', fun h ↦ h.comp_equiv e⟩

/-- Existence of an `(I, k, |α|)`-defensive silver colouring is invariant under `Fin (card α)`. -/
theorem exists_isDefensiveSilver_fin_iff {G : SimpleGraph V} {I : Set V} {k : ℕ}
    [Fintype α] :
    (∃ c : V → α, IsDefensiveSilver G I k c) ↔
      ∃ c : V → Fin (Fintype.card α), IsDefensiveSilver G I k c := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨e ∘ c, hc.comp_equiv e⟩,
    fun ⟨c, hc⟩ ↦ ⟨e.symm ∘ c, hc.comp_equiv e.symm⟩⟩

/-- Transporting an `(I, k, |α|)`-defensive silver colouring across a graph isomorphism
`e : G ≃g H`. -/
theorem IsDefensiveSilver.comap_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {J : Set W} {k : ℕ} {c : W → α} (hc : IsDefensiveSilver H J k c) :
    IsDefensiveSilver G (e ⁻¹' J) k (c ∘ e) where
  indep := fun x hx y hy hxy hadj ↦
    hc.indep hx hy (e.injective.ne hxy) (e.map_adj_iff.mpr hadj)
  proper := fun _ _ hadj ↦ hc.proper (e.map_adj_iff.mpr hadj)
  surjective := hc.surjective.comp e.surjective
  defends i S hSJ hSk := by
    classical
    let S' : Finset W := S.image e
    have hS'J : (S' : Set W) ⊆ J := by
      intro w hw
      rw [Finset.coe_image] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      exact hSJ hx
    have hS'k : S'.card ≤ k := (Finset.card_image_le).trans hSk
    obtain ⟨f, hfinj, hfmem⟩ := hc.defends i S' hS'J hS'k
    refine ⟨fun x ↦ ⟨e.symm (f ⟨e x.1, Finset.mem_image_of_mem e x.2⟩).1, ?_⟩, ?_, ?_⟩
    · change c (e (e.symm (f ⟨e x.1, Finset.mem_image_of_mem e x.2⟩).1)) = i
      rw [e.apply_symm_apply]
      exact (f ⟨e x.1, Finset.mem_image_of_mem e x.2⟩).2
    · intro x y hxy
      have hval : e.symm (f ⟨e x.1, Finset.mem_image_of_mem e x.2⟩).1 =
          e.symm (f ⟨e y.1, Finset.mem_image_of_mem e y.2⟩).1 := congrArg Subtype.val hxy
      have hfeq := hfinj (Subtype.ext (e.symm.injective hval))
      exact Subtype.ext (e.injective (congrArg Subtype.val hfeq))
    · intro x
      have hmem := hfmem ⟨e x.1, Finset.mem_image_of_mem e x.2⟩
      rw [mem_closedNeighborSet] at hmem ⊢
      rcases hmem with heq | hadj
      · left; exact (e.symm_apply_eq).mpr heq
      · right; simpa using e.symm.map_adj_iff.mpr hadj

@[simp]
theorem isDefensiveSilver_comap_iso_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {J : Set W} {k : ℕ} {c : W → α} :
    IsDefensiveSilver G (e ⁻¹' J) k (c ∘ e) ↔ IsDefensiveSilver H J k c := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comap_iso e⟩
  have h' := h.comap_iso e.symm
  have hpre : (e.symm ⁻¹' (e ⁻¹' J)) = J := by ext w; simp
  have hcomp : ((c ∘ e) ∘ e.symm) = c := by ext w; simp
  rwa [hpre, hcomp] at h'

/-- Transporting an `(I, k, |α|)`-defensive silver colouring along `Set.mono` for smaller attack
bound `k₁ ≤ k₂`. -/
theorem IsDefensiveSilver.mono_attack {G : SimpleGraph V} {I : Set V} {k₁ k₂ : ℕ} {c : V → α}
    (hc : IsDefensiveSilver G I k₂ c) (hk : k₁ ≤ k₂) : IsDefensiveSilver G I k₁ c where
  indep := hc.indep
  proper := hc.proper
  surjective := hc.surjective
  defends i S hSI hSk := hc.defends i S hSI (hSk.trans hk)

/-- The defensive silver number `σ_k(G, I)`: largest number of colours in an
`(I, k, q)`-defensive silver colouring of a finite graph `G`. -/
noncomputable def defensiveSilverNumber (G : SimpleGraph V) (I : Set V) (k : ℕ) : ℕ :=
  sSup {q : ℕ | ∃ c : V → Fin q, IsDefensiveSilver G I k c}

theorem defensiveSilverNumber_def (G : SimpleGraph V) (I : Set V) (k : ℕ) :
    defensiveSilverNumber G I k =
      sSup {q : ℕ | ∃ c : V → Fin q, IsDefensiveSilver G I k c} := by rfl

theorem bddAbove_defensiveSilverNumber_set [Finite V] (G : SimpleGraph V) (I : Set V)
    (k : ℕ) :
    BddAbove {q : ℕ | ∃ c : V → Fin q, IsDefensiveSilver G I k c} := by
  have _ : Fintype V := Fintype.ofFinite V
  refine ⟨Fintype.card V, fun q ⟨c, hc⟩ ↦ ?_⟩
  let g : Fin q → V := fun i ↦ (hc.surjective i).choose
  have hinj : Injective g := by
    intro i j hij
    have hi : c (g i) = i := (hc.surjective i).choose_spec
    have hj : c (g j) = j := (hc.surjective j).choose_spec
    rw [← hi, ← hj, hij]
  simpa using Fintype.card_le_of_injective g hinj

theorem le_defensiveSilverNumber_of_isDefensiveSilver [Finite V] {G : SimpleGraph V}
    {I : Set V} {k : ℕ} [Fintype α] {c : V → α} (hc : IsDefensiveSilver G I k c) :
    Fintype.card α ≤ defensiveSilverNumber G I k := by
  rw [defensiveSilverNumber_def]
  refine le_csSup (bddAbove_defensiveSilverNumber_set G I k) ?_
  exact exists_isDefensiveSilver_fin_iff.mp ⟨c, hc⟩

theorem defensiveSilverNumber_le_of_forall (G : SimpleGraph V) (I : Set V)
    {k b : ℕ} (hb : ∀ q : ℕ, (∃ c : V → Fin q, IsDefensiveSilver G I k c) → q ≤ b) :
    defensiveSilverNumber G I k ≤ b := by
  rw [defensiveSilverNumber_def]
  exact csSup_le' hb

theorem exists_isDefensiveSilver_defensiveSilverNumber [Finite V] {G : SimpleGraph V}
    {I : Set V} {k : ℕ} (hne : ∃ q : ℕ, ∃ c : V → Fin q, IsDefensiveSilver G I k c) :
    ∃ c : V → Fin (defensiveSilverNumber G I k), IsDefensiveSilver G I k c := by
  rw [defensiveSilverNumber_def]
  have hne' : ({q : ℕ | ∃ c : V → Fin q, IsDefensiveSilver G I k c} : Set ℕ).Nonempty := hne
  exact Nat.sSup_mem hne' (bddAbove_defensiveSilverNumber_set G I k)

/-- If `k ≥ |I|`, replacing `k` by `|I|` does not change `IsDefensiveSilver` (`main.tex` L267). -/
theorem isDefensiveSilver_iff_ncard_of_le [Finite V] {G : SimpleGraph V} {I : Set V} {k : ℕ}
    {c : V → α} (hk : I.ncard ≤ k) :
    IsDefensiveSilver G I k c ↔ IsDefensiveSilver G I I.ncard c := by
  refine ⟨fun hc ↦ hc.mono_attack hk, fun hc ↦ ⟨hc.indep, hc.proper, hc.surjective, ?_⟩⟩
  intro i S hSI _
  have hS : S.card ≤ I.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hSI (Set.toFinite I)
  exact hc.defends i S hSI hS

/-- If `k ≥ |I|`, replacing `k` by `|I|` leaves `σ_k(G, I)` unchanged (`main.tex` L267). -/
theorem defensiveSilverNumber_eq_ncard_of_le [Finite V] (G : SimpleGraph V) (I : Set V)
    {k : ℕ} (hk : I.ncard ≤ k) :
    defensiveSilverNumber G I k = defensiveSilverNumber G I I.ncard := by
  simp only [defensiveSilverNumber_def, isDefensiveSilver_iff_ncard_of_le hk]

theorem Iso.defensiveSilverNumber_eq {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (I : Set V) (k : ℕ) :
    defensiveSilverNumber G I k = defensiveSilverNumber H (e '' I) k := by
  have hpre : e ⁻¹' (e '' I) = I := Set.preimage_image_eq I e.injective
  rw [defensiveSilverNumber_def, defensiveSilverNumber_def]
  congr 1
  ext q
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c ∘ e.symm, ?_⟩
    have hpre' : e.symm ⁻¹' I = e '' I := by
      ext w
      simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun h ↦ ⟨e.symm w, h, e.apply_symm_apply w⟩, fun ⟨x, hx, heq⟩ ↦ heq ▸ by simp [hx]⟩
    rw [← hpre']
    exact hc.comap_iso e.symm
  · rintro ⟨c, hc⟩
    refine ⟨c ∘ e, ?_⟩
    rw [← hpre]
    exact hc.comap_iso e

/-- Classical silver colouring with respect to `I`: a proper colouring in which every colour
appears uniquely in the closed neighbourhood of each vertex of `I`. -/
def IsSilverColoring (G : SimpleGraph V) (I : Set V) (c : V → α) : Prop :=
  G.IsProperColoring c ∧
    ∀ x ∈ I, ∀ i : α, ∃! z : V, z ∈ G.closedNeighborSet x ∧ c z = i

theorem isSilverColoring_def (G : SimpleGraph V) (I : Set V) (c : V → α) :
    IsSilverColoring G I c =
      (G.IsProperColoring c ∧
        ∀ x ∈ I, ∀ i : α, ∃! z : V, z ∈ G.closedNeighborSet x ∧ c z = i) := by rfl

@[simp, grind =]
theorem isSilverColoring_iff (G : SimpleGraph V) (I : Set V) (c : V → α) :
    IsSilverColoring G I c ↔
      G.IsProperColoring c ∧
        ∀ x ∈ I, ∀ i : α, ∃! z : V, z ∈ G.closedNeighborSet x ∧ c z = i := by exact Iff.rfl

end DefensiveSilverDefinitions

section HallAndConnectedSquare

variable {V : Type*}

private lemma setDefendsAttack_iff_hall_aux [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C S : Finset V) :
    SetDefendsAttack G (C : Set V) (S : Set V) ↔
      ∀ T : Finset V, T ⊆ S → T.card ≤ (G.finsetClosedNeighborFinset T ∩ C).card := by
  classical
  let t : S → Finset C := fun x ↦
    Finset.univ.filter fun z : C ↦ z.1 ∈ G.closedNeighborFinset x.1
  have hbi : ∀ A : Finset S,
      (A.biUnion t).card = (G.finsetClosedNeighborFinset (A.image Subtype.val) ∩ C).card := by
    intro A
    refine Finset.card_bij (fun z _ ↦ z.1) (fun z hz ↦ ?_) (fun z₁ _ z₂ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ?_)
    · rw [Finset.mem_biUnion] at hz
      obtain ⟨x, hxA, hzx⟩ := hz
      rw [Finset.mem_filter] at hzx
      refine Finset.mem_inter.mpr ⟨?_, z.2⟩
      rw [finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset, Finset.mem_biUnion]
      exact ⟨x.1, Finset.mem_image_of_mem _ hxA, hzx.2⟩
    · rw [Finset.mem_inter, finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset,
        Finset.mem_biUnion] at hw
      obtain ⟨⟨x, hx, hwx⟩, hwC⟩ := hw
      obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨⟨w, hwC⟩, Finset.mem_biUnion.mpr ⟨y, hyA, ?_⟩, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx⟩
  rw [setDefendsAttack_iff]
  constructor
  · rintro ⟨f, hfinj, hfmem⟩ T hTS
    have himg : T.image (fun x ↦ if hx : x ∈ S then (f ⟨x, hx⟩ : V) else x) ⊆
        G.finsetClosedNeighborFinset T ∩ C := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨x, hxT, rfl⟩ := hw
      have hxS : x ∈ S := hTS hxT
      simp only [hxS, ↓reduceDIte]
      refine Finset.mem_inter.mpr ⟨?_, (f ⟨x, hxS⟩).2⟩
      rw [finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset, Finset.mem_biUnion]
      exact ⟨x, hxT, by simpa [coe_closedNeighborFinset] using hfmem ⟨x, hxS⟩⟩
    calc T.card = (T.image (fun x ↦ if hx : x ∈ S then (f ⟨x, hx⟩ : V) else x)).card := by
          refine (Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_).symm
          have hxS : x ∈ S := hTS hx
          have hyS : y ∈ S := hTS hy
          simp only [hxS, hyS, ↓reduceDIte] at hxy
          exact congrArg Subtype.val (hfinj (Subtype.ext hxy))
      _ ≤ (G.finsetClosedNeighborFinset T ∩ C).card := Finset.card_le_card himg
  · intro hhall
    have hhallS : ∀ A : Finset S, A.card ≤ (A.biUnion t).card := by
      intro A
      rw [hbi A]
      have hsub : A.image Subtype.val ⊆ S := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
        exact y.2
      calc A.card = (A.image Subtype.val).card :=
            (Finset.card_image_of_injective A Subtype.coe_injective).symm
        _ ≤ (G.finsetClosedNeighborFinset (A.image Subtype.val) ∩ C).card :=
            hhall (A.image Subtype.val) hsub
    obtain ⟨f, hfinj, hft⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhallS
    refine ⟨f, hfinj, fun x ↦ ?_⟩
    have hx := hft x
    rw [Finset.mem_filter] at hx
    simpa [coe_closedNeighborFinset] using hx.2

/-- **Hall formulation for a single attack**: `C` defends `S` iff
`|T| ≤ |N[T] ∩ C|` for every subset `T ⊆ S`. -/
theorem setDefendsAttack_iff_hall [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C S : Finset V} :
    SetDefendsAttack G (C : Set V) (S : Set V) ↔
      ∀ T : Finset V, T ⊆ S → T.card ≤ (G.finsetClosedNeighborFinset T ∩ C).card :=
  setDefendsAttack_iff_hall_aux G C S

/-- **Hall formulation**: a colour class `C` defends every attack `S ⊆ I`
with `|S| ≤ k` iff `|N[S] ∩ C| ≥ |S|` for every such set `S`. -/
theorem setDefends_iff_hall [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I : Set V} {k : ℕ} {C : Finset V} :
    SetDefends G I k (C : Set V) ↔
      ∀ S : Finset V, (S : Set V) ⊆ I → S.card ≤ k →
        S.card ≤ (G.finsetClosedNeighborFinset S ∩ C).card := by
  rw [setDefends_iff]
  constructor
  · intro h S hSI hSk
    exact (setDefendsAttack_iff_hall.mp (h S hSI hSk)) S Finset.Subset.rfl
  · intro h S hSI hSk
    rw [setDefendsAttack_iff_hall]
    intro T hTS
    exact h T (fun x hx ↦ hSI (hTS hx)) ((Finset.card_le_card hTS).trans hSk)

private lemma set_inter_closedNeighbor_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S C : Set V} [DecidablePred (· ∈ C)] (Sfin : Finset V)
    (hS : (Sfin : Set V) = S) :
    (G.setClosedNeighborSet S ∩ C).ncard =
      (G.finsetClosedNeighborFinset Sfin ∩ Finset.univ.filter (· ∈ C)).card := by
  have hcoe : ((G.finsetClosedNeighborFinset Sfin ∩ Finset.univ.filter (· ∈ C) : Finset V) :
      Set V) = G.setClosedNeighborSet S ∩ C := by
    ext v
    simp [hS]
  rw [← hcoe, Set.ncard_coe_finset]

/-- Set-level Hall formulation for arbitrary `C : Set V`. -/
theorem setDefends_iff_ncard_hall [Finite V] {G : SimpleGraph V} {I C : Set V} {k : ℕ} :
    SetDefends G I k C ↔
      ∀ S : Finset V, (S : Set V) ⊆ I → S.card ≤ k →
        S.card ≤ (G.setClosedNeighborSet (S : Set V) ∩ C).ncard := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let Cf : Finset V := Finset.univ.filter (· ∈ C)
  have hCf : (Cf : Set V) = C := by ext v; simp [Cf]
  have h1 := setDefends_iff_hall (G := G) (I := I) (k := k) (C := Cf)
  rw [hCf] at h1
  refine h1.trans ?_
  refine forall₃_congr fun S _ _ ↦ ?_
  rw [set_inter_closedNeighbor_eq S rfl]

private lemma reachable_induce_supp {G : SimpleGraph V} {S : Set V}
    (c : (G.induce S).ConnectedComponent) :
    ∀ {u v : S}, (G.induce S).Walk u v → (hu : u ∈ c.supp) → (hv : v ∈ c.supp) →
      (G.induce (Subtype.val '' c.supp)).Reachable
        ⟨u.1, ⟨u, hu, rfl⟩⟩ ⟨v.1, ⟨v, hv, rfl⟩⟩ := by
  intro u v q
  induction q with
  | nil =>
    intro _ _
    exact Reachable.refl _
  | @cons u w v huw _ ih =>
    intro hu hv
    have hw : w ∈ c.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hu ⊢
      rw [← hu]
      exact (ConnectedComponent.sound huw.reachable).symm
    have hadj : (G.induce (Subtype.val '' c.supp)).Adj
        ⟨u.1, ⟨u, hu, rfl⟩⟩ ⟨w.1, ⟨w, hw, rfl⟩⟩ := huw
    exact hadj.reachable.trans (ih hw hv)

private lemma connected_induce_of_component {G : SimpleGraph V} {S : Set V}
    (c : (G.induce S).ConnectedComponent) :
    (G.induce (Subtype.val '' c.supp)).Connected := by
  refine @Connected.mk _ _ (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_) ?_
  · obtain ⟨⟨x', hx'S⟩, hxc, rfl⟩ := hx
    obtain ⟨⟨y', hy'S⟩, hyc, rfl⟩ := hy
    have hreach : (G.induce S).Reachable ⟨x', hx'S⟩ ⟨y', hy'S⟩ :=
      ConnectedComponent.exact (hxc.trans hyc.symm)
    obtain ⟨p⟩ := hreach
    exact reachable_induce_supp c p hxc hyc
  · obtain ⟨u, hu⟩ := c.nonempty_supp
    exact ⟨⟨u.1, ⟨u, hu, rfl⟩⟩⟩

/-- **Connected-square reduction**: to verify the Hall
condition for colour class `C`, it suffices to check nonempty attacks `S ⊆ I` of size `≤ k`
whose induced subgraph in `G.square` is connected. -/
theorem setDefends_iff_hall_connected_square [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I : Set V} {k : ℕ} {C : Finset V} :
    SetDefends G I k (C : Set V) ↔
      ∀ S : Finset V, (S : Set V) ⊆ I → S.Nonempty → S.card ≤ k →
        (G.square.induce (S : Set V)).Connected →
        S.card ≤ (G.finsetClosedNeighborFinset S ∩ C).card := by
  classical
  rw [setDefends_iff_hall]
  refine ⟨fun h S hSI _ hSk _ ↦ h S hSI hSk, fun h S hSI hSk ↦ ?_⟩
  by_cases hSempty : S = ∅
  · subst hSempty; simp
  · let H := G.square.induce (S : Set V)
    let compFin (c : H.ConnectedComponent) : Finset V :=
      Finset.univ.filter fun v ↦ ∃ hv : v ∈ S, ⟨v, hv⟩ ∈ c.supp
    have hcompCoe : ∀ c : H.ConnectedComponent,
        (compFin c : Set V) = Subtype.val '' c.supp := by
      intro c
      ext v
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_image,
        Subtype.exists, exists_and_right, exists_eq_right, compFin]
    have hcompSub : ∀ c : H.ConnectedComponent, compFin c ⊆ S := fun c v hv ↦ by
      rw [Finset.mem_filter] at hv
      exact hv.2.1
    let univCompSet : Set H.ConnectedComponent := (Finset.univ : Finset H.ConnectedComponent)
    have hcompDisj : univCompSet.PairwiseDisjoint compFin := by
      intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      rw [Finset.mem_filter] at hv₁ hv₂
      obtain ⟨hvS₁, hmem₁⟩ := hv₁.2
      obtain ⟨hvS₂, hmem₂⟩ := hv₂.2
      exact hne (ConnectedComponent.eq_of_common_vertex hmem₁ hmem₂)
    have hSpart : S = Finset.univ.biUnion compFin := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, compFin]
      constructor
      · intro hv
        exact ⟨H.connectedComponentMk ⟨v, hv⟩, hv, rfl⟩
      · rintro ⟨_, hv, _⟩
        exact hv
    have hnbrDisj : univCompSet.PairwiseDisjoint
        (fun c ↦ G.finsetClosedNeighborFinset (compFin c) ∩ C) := by
      intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz₁ hz₂
      rw [Finset.mem_inter, finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset,
        Finset.mem_biUnion] at hz₁ hz₂
      obtain ⟨⟨x, hx, hzx⟩, _⟩ := hz₁
      obtain ⟨⟨y, hy, hzy⟩, _⟩ := hz₂
      have hxS : x ∈ S := hcompSub c₁ hx
      have hyS : y ∈ S := hcompSub c₂ hy
      have hxy : x ≠ y := by
        intro heq
        subst heq
        exact Finset.disjoint_left.mp (hcompDisj (Finset.mem_univ c₁) (Finset.mem_univ c₂) hne)
          hx hy
      have hsq : G.square.Adj x y := by
        refine ⟨hxy, ?_⟩
        rw [mem_closedNeighborFinset] at hzx hzy
        rcases hzx with rfl | hxz <;> rcases hzy with rfl | hyz
        · exact (hxy rfl).elim
        · exact Or.inl hyz.symm
        · exact Or.inl hxz
        · exact Or.inr ⟨z, hxz, hyz.symm⟩
      have hadjH : H.Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := hsq
      rw [Finset.mem_filter] at hx hy
      obtain ⟨_, hxc⟩ := hx.2
      obtain ⟨_, hyc⟩ := hy.2
      have heqC : c₁ = c₂ := by
        rw [← (ConnectedComponent.mem_supp_iff _ _).mp hxc,
          ← (ConnectedComponent.mem_supp_iff _ _).mp hyc]
        exact ConnectedComponent.sound hadjH.reachable
      exact hne heqC
    have hcardS : S.card = ∑ c : H.ConnectedComponent, (compFin c).card := by
      conv_lhs => rw [hSpart]
      exact Finset.card_biUnion hcompDisj
    have hsubN : Finset.univ.biUnion (fun c : H.ConnectedComponent ↦
        G.finsetClosedNeighborFinset (compFin c) ∩ C) ⊆ G.finsetClosedNeighborFinset S ∩ C := by
      intro z hz
      rw [Finset.mem_biUnion] at hz
      obtain ⟨c, _, hz⟩ := hz
      rw [Finset.mem_inter] at hz ⊢
      refine ⟨?_, hz.2⟩
      rw [finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset, Finset.mem_biUnion]
        at hz ⊢
      obtain ⟨x, hx, hzx⟩ := hz.1
      exact ⟨x, hcompSub c hx, hzx⟩
    have hcomp_ineq : ∀ c : H.ConnectedComponent,
        (compFin c).card ≤ (G.finsetClosedNeighborFinset (compFin c) ∩ C).card := by
      intro c
      have hsubI : (compFin c : Set V) ⊆ I := fun x hx ↦ hSI (hcompSub c hx)
      have hnon : (compFin c).Nonempty := by
        obtain ⟨⟨x, hxS⟩, hxc⟩ := c.nonempty_supp
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxS, hxc⟩⟩
      have hcardk : (compFin c).card ≤ k := (Finset.card_le_card (hcompSub c)).trans hSk
      have hconn : (G.square.induce (compFin c : Set V)).Connected := by
        rw [hcompCoe c]
        exact connected_induce_of_component c
      exact h (compFin c) hsubI hnon hcardk hconn
    calc S.card = ∑ c : H.ConnectedComponent, (compFin c).card := hcardS
      _ ≤ ∑ c : H.ConnectedComponent,
            (G.finsetClosedNeighborFinset (compFin c) ∩ C).card :=
          Finset.sum_le_sum fun c _ ↦ hcomp_ineq c
      _ = (Finset.univ.biUnion fun c : H.ConnectedComponent ↦
            G.finsetClosedNeighborFinset (compFin c) ∩ C).card :=
          (Finset.card_biUnion hnbrDisj).symm
      _ ≤ (G.finsetClosedNeighborFinset S ∩ C).card := Finset.card_le_card hsubN

end HallAndConnectedSquare

section SilverEndpointAndCollapse

variable {V α : Type*}

/-- **The silver endpoint**: for a finite nonempty `r`-regular
graph `G` with a maximum independent set `I`, an `(I, 1, r + 1)`-defensive silver colouring is
precisely a silver colouring with respect to `I`. -/
theorem isDefensiveSilver_one_iff_isSilverColoring [Finite V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (hG : G.IsRegularOfDegree r) {I : Finset V}
    (hI : G.IsMaximumIndepSet I) [Fintype α] (hα : Fintype.card α = r + 1) (c : V → α) :
    IsDefensiveSilver G (I : Set V) 1 c ↔ IsSilverColoring G (I : Set V) c := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hG_deg : ∀ v : V, (G.closedNeighborFinset v).card = r + 1 := fun v ↦ by
    rw [closedNeighborFinset_def, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree, hG.degree_eq v]
  rw [isDefensiveSilver_iff, isSilverColoring_iff]
  constructor
  · rintro ⟨_, hprop, _, hdef⟩
    refine ⟨hprop, fun x hx i ↦ ?_⟩
    have hall : ∀ j : α, ∃ z ∈ G.closedNeighborSet x, c z = j := by
      intro j
      obtain ⟨f, _, hfmem⟩ := hdef j {x} (by simp [hx]) (by simp)
      exact ⟨(f ⟨x, by simp⟩).1, hfmem ⟨x, by simp⟩, (f ⟨x, by simp⟩).2⟩
    have hsurj : Surjective (fun z : G.closedNeighborFinset x ↦ c z.1) := by
      intro j
      obtain ⟨z, hz, hcz⟩ := hall j
      exact ⟨⟨z, by simpa [coe_closedNeighborFinset] using hz⟩, hcz⟩
    have hcard : Fintype.card (G.closedNeighborFinset x) = Fintype.card α := by
      rw [Fintype.card_coe, hG_deg x, hα]
    have hbij : Bijective (fun z : G.closedNeighborFinset x ↦ c z.1) :=
      (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard⟩
    obtain ⟨z, hz, hcz⟩ := hall i
    refine ⟨z, ⟨hz, hcz⟩, fun w ⟨hw, hcw⟩ ↦ ?_⟩
    have heq : (⟨w, by simpa [coe_closedNeighborFinset] using hw⟩ : G.closedNeighborFinset x) =
        ⟨z, by simpa [coe_closedNeighborFinset] using hz⟩ :=
      hbij.injective (hcw.trans hcz.symm)
    exact congrArg Subtype.val heq
  · rintro ⟨hprop, huniq⟩
    have hInon : I.Nonempty := by
      obtain ⟨v⟩ := ‹Nonempty V›
      have hcard := hI.maximum {v} (by simp)
      rw [Finset.card_singleton] at hcard
      exact Finset.card_pos.mp (by omega)
    refine ⟨hI.isIndepSet, hprop, fun i ↦ ?_, fun i S hSI hSk ↦ ?_⟩
    · obtain ⟨x, hx⟩ := hInon
      obtain ⟨z, ⟨_, hcz⟩, _⟩ := huniq x hx i
      exact ⟨z, hcz⟩
    · by_cases hS0 : S = ∅
      · subst hS0
        exact ⟨fun x ↦ isEmptyElim (Finset.notMem_empty x.1 x.2),
          fun x ↦ isEmptyElim (Finset.notMem_empty x.1 x.2),
          fun x ↦ isEmptyElim (Finset.notMem_empty x.1 x.2)⟩
      · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
        obtain ⟨x, hxS⟩ := hne
        have hS1 : S = {x} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hxS, fun y hyS ↦ Finset.card_le_one.mp hSk y hyS x hxS⟩
        subst hS1
        have hx : x ∈ I := hSI (Finset.mem_singleton_self x)
        obtain ⟨z, ⟨hzN, hcz⟩, _⟩ := huniq x hx i
        refine ⟨fun _ ↦ ⟨z, hcz⟩, fun a b _ ↦ Subtype.ext ?_, fun a ↦ ?_⟩
        · have ha : a.1 = x := Finset.mem_singleton.mp a.2
          have hb : b.1 = x := Finset.mem_singleton.mp b.2
          exact ha.trans hb.symm
        · have ha : a.1 = x := Finset.mem_singleton.mp a.2
          simpa [ha] using hzN

/-- **Collapse at `r + 1` colours**: if a finite `r`-regular graph `G`
with a maximum independent set `I` admits an `(I, 2, r + 1)`-defensive silver colouring, then
every connected component of `G` is isomorphic to `K_{r+1}`. -/
theorem exists_isDefensiveSilver_two_imp_connectedComponent_iso_completeGraph [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (hG : G.IsRegularOfDegree r) {I : Finset V}
    (hI : G.IsMaximumIndepSet I) [Fintype α] (hα : Fintype.card α = r + 1)
    {c : V → α} (hc : IsDefensiveSilver G (I : Set V) 2 c) :
    ∀ comp : G.ConnectedComponent,
      Nonempty (comp.toSimpleGraph ≃g completeGraph (Fin (r + 1))) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hG_deg : ∀ v : V, (G.closedNeighborFinset v).card = r + 1 := fun v ↦ by
    rw [closedNeighborFinset_def, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree, hG.degree_eq v]
  rcases isEmpty_or_nonempty V with hVempty | hVnon
  · intro comp; exact isEmptyElim comp
  have hInon : I.Nonempty := by
    obtain ⟨v⟩ := hVnon
    have hcard := hI.maximum {v} (by simp)
    rw [Finset.card_singleton] at hcard
    exact Finset.card_pos.mp (by omega)
  have hsilv : IsSilverColoring G (I : Set V) c :=
    (isDefensiveSilver_one_iff_isSilverColoring hG hI hα c).mp (hc.mono_attack (by omega))
  let f : α → I → V := fun i x ↦ (hsilv.2 x.1 x.2 i).choose
  have hfspec : ∀ i x, f i x ∈ G.closedNeighborSet x.1 ∧ c (f i x) = i :=
    fun i x ↦ (hsilv.2 x.1 x.2 i).choose_spec.1
  have hfuniq : ∀ i x z, z ∈ G.closedNeighborSet x.1 → c z = i → z = f i x :=
    fun i x z hz hcz ↦ (hsilv.2 x.1 x.2 i).choose_spec.2 z ⟨hz, hcz⟩
  have hfinj : ∀ i : α, Injective (f i) := by
    intro i x y heq
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
    let S : Finset V := {x.1, y.1}
    have hSI : (S : Set V) ⊆ (I : Set V) := by
      intro z hz
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact x.2
      · exact y.2
    have hSk : S.card ≤ 2 := Finset.card_le_two
    have hS2 : S.card = 2 := Finset.card_pair hne'
    have hdef := (setDefends_iff_ncard_hall.mp (hc.defends i)) S hSI hSk
    have hsub : G.setClosedNeighborSet (S : Set V) ∩ c ⁻¹' {i} ⊆ {f i x} := by
      rintro z ⟨hzN, hcz⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hcz
      rw [setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion₂] at hzN
      obtain ⟨w, hwS, hzw⟩ := hzN
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hwS
      rcases hwS with rfl | rfl
      · exact Set.mem_singleton_iff.mpr (hfuniq i x z hzw hcz)
      · exact Set.mem_singleton_iff.mpr ((hfuniq i y z hzw hcz).trans heq.symm)
    have hncard : (G.setClosedNeighborSet (S : Set V) ∩ c ⁻¹' {i}).ncard ≤ 1 :=
      (Set.ncard_le_ncard hsub).trans (by simp)
    omega
  have hCi_ge : ∀ i : α, I.card ≤ (Finset.univ.filter fun v : V ↦ c v = i).card := by
    intro i
    calc I.card = (Fintype.card I) := (Fintype.card_coe I).symm
      _ = ((Finset.univ : Finset I).image (f i)).card :=
          (Finset.card_image_of_injective Finset.univ (hfinj i)).symm
      _ ≤ (Finset.univ.filter fun v : V ↦ c v = i).card := Finset.card_le_card fun v hv ↦ by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfspec i x).2⟩
  have hV_ge : (r + 1) * I.card ≤ Fintype.card V := by
    have hsum : ∑ i : α, (Finset.univ.filter fun v : V ↦ c v = i).card = Fintype.card V := by
      rw [← Finset.card_univ]
      exact (Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) fun _ _ ↦
        Finset.mem_univ _).symm
    calc (r + 1) * I.card = ∑ _i : α, I.card := by simp [hα]
      _ ≤ ∑ i : α, (Finset.univ.filter fun v : V ↦ c v = i).card :=
          Finset.sum_le_sum fun i _ ↦ hCi_ge i
      _ = Fintype.card V := hsum
  have hmax : ∀ v : V, ∃ x ∈ I, v ∈ G.closedNeighborFinset x := by
    intro v
    by_cases hv : v ∈ I
    · exact ⟨v, hv, self_mem_closedNeighborFinset G v⟩
    · have hnot : ¬ G.IsIndepSet (insert v (I : Set V)) := by
        intro hind
        have hlt := hI.maximum (insert v I) (by simpa using hind)
        rw [Finset.card_insert_of_notMem hv] at hlt
        omega
      by_contra hnone
      push Not at hnone
      apply hnot
      have hsymm : Std.Symm (fun a b ↦ ¬ G.Adj a b) := ⟨fun _ _ h hab ↦ h hab.symm⟩
      rw [isIndepSet_iff, Set.pairwise_insert_of_symm]
      refine ⟨hI.isIndepSet, fun x hx _ hadj ↦ ?_⟩
      exact (hnone x hx) ((mem_closedNeighborFinset G x v).mpr (Or.inr hadj.symm))
  have hcov : Finset.univ ⊆ I.biUnion G.closedNeighborFinset := fun v _ ↦ by
    obtain ⟨x, hx, hv⟩ := hmax v
    exact Finset.mem_biUnion.mpr ⟨x, hx, hv⟩
  have hV_le : Fintype.card V ≤ (r + 1) * I.card := by
    calc Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
      _ ≤ (I.biUnion G.closedNeighborFinset).card := Finset.card_le_card hcov
      _ ≤ ∑ x ∈ I, (G.closedNeighborFinset x).card := Finset.card_biUnion_le
      _ = ∑ _x ∈ I, (r + 1) :=
          Finset.sum_congr rfl fun x _ ↦ hG_deg x
      _ = (r + 1) * I.card := by simp [mul_comm]
  have hV_eq : Fintype.card V = (r + 1) * I.card := le_antisymm hV_le hV_ge
  have hdisj : (I : Set V).PairwiseDisjoint G.closedNeighborFinset := by
    have huniv : I.biUnion G.closedNeighborFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun v ↦ hcov (Finset.mem_univ v)
    have hsum_eq : (I.biUnion G.closedNeighborFinset).card =
        ∑ x ∈ I, (G.closedNeighborFinset x).card := by
      rw [huniv, Finset.card_univ, hV_eq]
      rw [Finset.sum_congr rfl fun x _ ↦ hG_deg x]
      simp [mul_comm]
    intro x hxI y hyI hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro z hzx hzy
    have hle1 : (I.biUnion G.closedNeighborFinset).card ≤
        (((I.erase x).biUnion G.closedNeighborFinset) ∪
          ((G.closedNeighborFinset x).erase z)).card := by
      refine Finset.card_le_card fun w hw ↦ ?_
      rw [Finset.mem_biUnion] at hw
      obtain ⟨a, haI, hwa⟩ := hw
      by_cases hax : a = x
      · subst hax
        by_cases hwz : w = z
        · subst hwz
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨y, Finset.mem_erase.mpr ⟨hxy.symm, hyI⟩, hzy⟩)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwz, hwa⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨a, Finset.mem_erase.mpr ⟨hax, haI⟩, hwa⟩)
    have hle1' : (I.biUnion G.closedNeighborFinset).card ≤
        ((I.erase x).biUnion G.closedNeighborFinset).card +
          ((G.closedNeighborFinset x).erase z).card :=
      hle1.trans (Finset.card_union_le _ _)
    have hle2 : ((I.erase x).biUnion G.closedNeighborFinset).card ≤
        ∑ a ∈ I.erase x, (G.closedNeighborFinset a).card := Finset.card_biUnion_le
    have hle3 : ((G.closedNeighborFinset x).erase z).card + 1 =
        (G.closedNeighborFinset x).card := Finset.card_erase_add_one hzx
    have hsum_split : ∑ a ∈ I, (G.closedNeighborFinset a).card =
        (G.closedNeighborFinset x).card + ∑ a ∈ I.erase x, (G.closedNeighborFinset a).card :=
      (Finset.add_sum_erase I (fun a ↦ (G.closedNeighborFinset a).card) hxI).symm
    omega
  have hcliqueN : ∀ x ∈ I, G.IsClique (G.closedNeighborFinset x : Set V) := by
    intro x hx
    have hNclique : G.IsClique (G.neighborSet x) := by
      intro u hu v hv huv
      by_contra hnadj
      let J : Finset V := insert u (insert v (I.erase x))
      have huI : u ∉ I := fun h ↦ hI.isIndepSet hx h hu.ne hu
      have hvI : v ∉ I := fun h ↦ hI.isIndepSet hx h hv.ne hv
      have hu_nadj : ∀ y ∈ I.erase x, ¬ G.Adj u y := by
        intro y hy hadj
        have hyI : y ∈ I := (Finset.mem_erase.mp hy).2
        have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
        have hdis := hdisj hx hyI hyx.symm
        exact Finset.disjoint_left.mp hdis
          ((mem_closedNeighborFinset G x u).mpr (Or.inr hu))
          ((mem_closedNeighborFinset G y u).mpr (Or.inr hadj.symm))
      have hv_nadj : ∀ y ∈ I.erase x, ¬ G.Adj v y := by
        intro y hy hadj
        have hyI : y ∈ I := (Finset.mem_erase.mp hy).2
        have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
        have hdis := hdisj hx hyI hyx.symm
        exact Finset.disjoint_left.mp hdis
          ((mem_closedNeighborFinset G x v).mpr (Or.inr hv))
          ((mem_closedNeighborFinset G y v).mpr (Or.inr hadj.symm))
      have hJind : G.IsIndepSet (J : Set V) := by
        intro a ha b hb hab hadj
        simp only [J, Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
          Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | ⟨haI, hax⟩ <;> rcases hb with rfl | rfl | ⟨hbI, hbx⟩
        · exact hab rfl
        · exact hnadj hadj
        · exact hu_nadj b (Finset.mem_erase.mpr ⟨hbx, hbI⟩) hadj
        · exact hnadj hadj.symm
        · exact hab rfl
        · exact hv_nadj b (Finset.mem_erase.mpr ⟨hbx, hbI⟩) hadj
        · exact hu_nadj a (Finset.mem_erase.mpr ⟨hax, haI⟩) hadj.symm
        · exact hv_nadj a (Finset.mem_erase.mpr ⟨hax, haI⟩) hadj.symm
        · exact hI.isIndepSet haI hbI hab hadj
      have hJcard : J.card = I.card + 1 := by
        have h1 : u ∉ insert v (I.erase x) := by
          simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
          exact ⟨huv, fun _ ↦ huI⟩
        have h2 : v ∉ I.erase x := by
          simp only [Finset.mem_erase, not_and]
          exact fun _ ↦ hvI
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          Finset.card_erase_of_mem hx]
        have hxpos : 0 < I.card := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      have hle := hI.maximum J hJind
      omega
    intro a ha b hb hab
    simp only [coe_closedNeighborFinset, mem_closedNeighborSet] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact hb
    · exact ha.symm
    · exact hNclique ha hb hab
  have hcomp_closed : ∀ x ∈ I, ∀ w ∈ G.closedNeighborFinset x,
      ∀ z : V, G.Adj w z → z ∈ G.closedNeighborFinset x := by
    intro x hx w hw
    have hsub : (G.closedNeighborFinset x).erase w ⊆ G.neighborFinset w := by
      intro u hu
      rw [Finset.mem_erase] at hu
      rw [mem_neighborFinset]
      exact hcliqueN x hx (Finset.mem_coe.mpr hw) (Finset.mem_coe.mpr hu.2) hu.1.symm
    have hcard_eq : ((G.closedNeighborFinset x).erase w).card = (G.neighborFinset w).card := by
      rw [Finset.card_erase_of_mem hw, hG_deg x,
        G.card_neighborFinset_eq_degree, hG.degree_eq w, Nat.add_sub_cancel]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    intro z hz
    have hzw : z ∈ (G.closedNeighborFinset x).erase w := by
      rw [heq, mem_neighborFinset]
      exact hz
    exact (Finset.mem_erase.mp hzw).2
  have hwalk_stay : ∀ x ∈ I, ∀ u ∈ G.closedNeighborFinset x,
      ∀ v : V, G.Reachable u v → v ∈ G.closedNeighborFinset x := by
    intro x hx u hu v ⟨p⟩
    induction p with
    | nil => exact hu
    | cons hadj _ ih => exact ih (hcomp_closed x hx _ hu _ hadj)
  intro comp
  obtain ⟨v, hv⟩ := comp.nonempty_supp
  obtain ⟨x, hx, hvx⟩ := hmax v
  have hsupp : comp.supp = (G.closedNeighborFinset x : Set V) := by
    ext w
    rw [ConnectedComponent.mem_supp_iff, Finset.mem_coe]
    constructor
    · intro hw
      have hreach : G.Reachable v w := ConnectedComponent.exact (hv.trans hw.symm)
      exact hwalk_stay x hx v hvx w hreach
    · intro hw
      rw [← hv, ConnectedComponent.eq]
      have hadj : ∀ a ∈ G.closedNeighborFinset x, ∀ b ∈ G.closedNeighborFinset x,
          G.Reachable a b := fun a ha b hb ↦ by
        by_cases hab : a = b
        · exact hab ▸ Reachable.refl a
        · exact (hcliqueN x hx ha hb hab).reachable
      exact (hadj v hvx w hw).symm
  have htop : comp.toSimpleGraph = ⊤ := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp only [ConnectedComponent.toSimpleGraph_adj, top_adj, ne_eq, Subtype.mk.injEq]
    constructor
    · exact fun hadj ↦ hadj.ne
    · intro hab
      have haN : a ∈ (G.closedNeighborFinset x : Set V) := hsupp ▸ ha
      have hbN : b ∈ (G.closedNeighborFinset x : Set V) := hsupp ▸ hb
      exact hcliqueN x hx haN hbN hab
  have hcard : Fintype.card comp = r + 1 := by
    have hcoe : (Fintype.card comp : ℕ) = (comp.supp).ncard := by
      rw [ConnectedComponent.ncard_supp, Nat.card_eq_fintype_card]
    rw [hcoe, hsupp, Set.ncard_coe_finset, hG_deg x]
  let e : comp ≃ Fin (r + 1) := Fintype.equivFinOfCardEq hcard
  refine ⟨⟨e, ?_⟩⟩
  intro u v
  rw [htop]
  simp [e.injective.ne_iff]

end SilverEndpointAndCollapse

section HypercubeParityAndHalvedCube

/-- Even-weight parity class `I` of `Q_d`: Boolean strings of even Hamming weight. -/
@[expose]
def evenParity (d : ℕ) : Set (Fin d → Bool) :=
  {x | Even (hammingDist x (fun _ ↦ false))}

/-- Odd-weight parity class `D` of `Q_d`: Boolean strings of odd Hamming weight. -/
@[expose]
def oddParity (d : ℕ) : Set (Fin d → Bool) :=
  {x | Odd (hammingDist x (fun _ ↦ false))}

theorem evenParity_def (d : ℕ) :
    evenParity d = {x | Even (hammingDist x (fun _ ↦ false))} := by rfl

theorem oddParity_def (d : ℕ) :
    oddParity d = {x | Odd (hammingDist x (fun _ ↦ false))} := by rfl

@[simp, grind =]
theorem mem_evenParity {d : ℕ} {x : Fin d → Bool} :
    x ∈ evenParity d ↔ Even (hammingDist x (fun _ ↦ false)) := by exact Iff.rfl

@[simp, grind =]
theorem mem_oddParity {d : ℕ} {x : Fin d → Bool} :
    x ∈ oddParity d ↔ Odd (hammingDist x (fun _ ↦ false)) := by exact Iff.rfl

theorem oddParity_eq_compl_evenParity (d : ℕ) : oddParity d = (evenParity d)ᶜ := by
  ext x
  simp [Nat.not_even_iff_odd]

theorem disjoint_evenParity_oddParity (d : ℕ) : Disjoint (evenParity d) (oddParity d) := by
  rw [oddParity_eq_compl_evenParity]
  exact disjoint_compl_right

theorem evenParity_union_oddParity (d : ℕ) : evenParity d ∪ oddParity d = Set.univ := by
  rw [oddParity_eq_compl_evenParity]
  exact Set.union_compl_self _

/-- Defensive silver number `σ_k(Q_d)` of the `d`-cube with attacked even parity `evenParity d`. -/
noncomputable def defensiveSilverCube (d k : ℕ) : ℕ :=
  defensiveSilverNumber (hypercubeGraph d) (evenParity d) k

theorem defensiveSilverCube_def (d k : ℕ) :
    defensiveSilverCube d k = defensiveSilverNumber (hypercubeGraph d) (evenParity d) k := by rfl

/-- The defender halved cube `H_d` on the odd parity class `oddParity d`. -/
def halvedOddCube (d : ℕ) : SimpleGraph (oddParity d) :=
  (hypercubeGraph d).halvedGraph (oddParity d)

theorem halvedOddCube_def (d : ℕ) :
    halvedOddCube d = (hypercubeGraph d).halvedGraph (oddParity d) := by rfl

@[simp, grind =]
theorem halvedOddCube_adj {d : ℕ} (u v : oddParity d) :
    (halvedOddCube d).Adj u v ↔ hammingDist u.1 v.1 = 2 := by
  rw [halvedOddCube_def, halvedGraph_adj, edist_hypercubeGraph]
  exact_mod_cast Iff.rfl

/-- Flip coordinate `j` of a binary word `x : Fin d → Bool`. -/
@[expose]
def flipCoord {d : ℕ} (j : Fin d) (x : Fin d → Bool) : Fin d → Bool :=
  Function.update x j (!x j)

theorem flipCoord_def {d : ℕ} (j : Fin d) (x : Fin d → Bool) :
    flipCoord j x = Function.update x j (!x j) := by rfl

@[simp]
theorem flipCoord_apply_self {d : ℕ} (j : Fin d) (x : Fin d → Bool) :
    flipCoord j x j = !x j := by simp [flipCoord]

@[simp]
theorem flipCoord_apply_ne {d : ℕ} {j i : Fin d} (hij : i ≠ j) (x : Fin d → Bool) :
    flipCoord j x i = x i := by simp [flipCoord, hij]

@[simp]
theorem flipCoord_self {d : ℕ} (j : Fin d) (x : Fin d → Bool) :
    flipCoord j (flipCoord j x) = x := by
  ext i
  by_cases hij : i = j <;> simp [flipCoord, hij]

theorem flipCoord_comm {d : ℕ} (j ℓ : Fin d) (x : Fin d → Bool) :
    flipCoord j (flipCoord ℓ x) = flipCoord ℓ (flipCoord j x) := by
  ext i
  by_cases hj : i = j <;> by_cases hℓ : i = ℓ <;> simp_all [flipCoord]

theorem adj_flipCoord {d : ℕ} (x : Fin d → Bool) (j : Fin d) :
    (hypercubeGraph d).Adj x (flipCoord j x) :=
  hypercubeGraph_adj_iff_exists_update_not.mpr ⟨j, rfl⟩

theorem hammingDist_flipCoord_false {d : ℕ} (j : Fin d) (x : Fin d → Bool) :
    (x j = false →
      hammingDist (flipCoord j x) (fun _ ↦ false) = hammingDist x (fun _ ↦ false) + 1) ∧
    (x j = true →
      hammingDist (flipCoord j x) (fun _ ↦ false) + 1 = hammingDist x (fun _ ↦ false)) := by
  constructor
  · intro hxj
    have hfilt : (Finset.univ.filter fun i ↦ flipCoord j x i ≠ false) =
        insert j (Finset.univ.filter fun i ↦ x i ≠ false) := by
      ext i
      by_cases hij : i = j <;> simp [hij, hxj]
    have hnot : j ∉ Finset.univ.filter fun i ↦ x i ≠ false := by simp [hxj]
    rw [hammingDist, hammingDist, hfilt, Finset.card_insert_of_notMem hnot, add_comm]
  · intro hxj
    have hfilt : (Finset.univ.filter fun i ↦ flipCoord j x i ≠ false) =
        (Finset.univ.filter fun i ↦ x i ≠ false).erase j := by
      ext i
      by_cases hij : i = j <;> simp [hij, hxj]
    have hmem : j ∈ Finset.univ.filter fun i ↦ x i ≠ false := by simp [hxj]
    rw [hammingDist, hammingDist, hfilt]
    exact Finset.card_erase_add_one hmem

theorem even_hammingDist_flipCoord_iff {d : ℕ} (j : Fin d) (x : Fin d → Bool) :
    Even (hammingDist (flipCoord j x) (fun _ ↦ false)) ↔
      Odd (hammingDist x (fun _ ↦ false)) := by
  rcases Bool.dichotomy (x j) with h | h
  · rw [(hammingDist_flipCoord_false j x).1 h, Nat.even_add_one, Nat.not_even_iff_odd]
  · have hsum := (hammingDist_flipCoord_false j x).2 h
    rw [← Nat.not_even_iff_odd]
    have hiff : hammingDist (flipCoord j x) (fun _ ↦ false) =
        hammingDist x (fun _ ↦ false) - 1 := by omega
    have hpos : 0 < hammingDist x (fun _ ↦ false) := by omega
    rw [hiff]
    obtain ⟨m, hm⟩ : ∃ m, hammingDist x (fun _ ↦ false) = m + 1 :=
      ⟨_, (Nat.sub_add_cancel hpos).symm⟩
    rw [hm, Nat.add_sub_cancel, Nat.even_add_one, not_not]

theorem odd_hammingDist_flipCoord_iff {d : ℕ} (j : Fin d) (x : Fin d → Bool) :
    Odd (hammingDist (flipCoord j x) (fun _ ↦ false)) ↔
      Even (hammingDist x (fun _ ↦ false)) := by
  rw [← Nat.not_even_iff_odd, even_hammingDist_flipCoord_iff, ← Nat.not_even_iff_odd, not_not]

/-- Coordinate flip automorphism of the hypercube `Q_d`. -/
def flipCoordIso {d : ℕ} (j : Fin d) : hypercubeGraph d ≃g hypercubeGraph d where
  toFun := flipCoord j
  invFun := flipCoord j
  left_inv := flipCoord_self j
  right_inv := flipCoord_self j
  map_rel_iff' {x y} := by
    simp only [hypercubeGraph_adj_iff_hammingDist_eq_one]
    have hfun : ∀ z : Fin d → Bool, flipCoord j z = fun i ↦ if i = j then !z i else z i := by
      intro z; ext i; by_cases hij : i = j <;> simp [hij]
    have hd : hammingDist (flipCoord j x) (flipCoord j y) = hammingDist x y := by
      rw [hfun x, hfun y]
      exact hammingDist_comp (fun i b ↦ if i = j then !b else b) fun i a b hab ↦ by
        by_cases hij : i = j <;> simp_all
    change hammingDist (flipCoord j x) (flipCoord j y) = 1 ↔ hammingDist x y = 1
    rw [hd]

@[simp]
theorem flipCoordIso_apply {d : ℕ} (j : Fin d) (x : Fin d → Bool) :
    flipCoordIso j x = flipCoord j x := by rfl

@[simp]
theorem flipCoordIso_symm_apply {d : ℕ} (j : Fin d) (x : Fin d → Bool) :
    (flipCoordIso j).symm x = flipCoord j x := by rfl

theorem preimage_flipCoordIso_evenParity {d : ℕ} (j : Fin d) :
    flipCoordIso j ⁻¹' evenParity d = oddParity d := by
  ext x
  simp [even_hammingDist_flipCoord_iff]

theorem preimage_flipCoordIso_oddParity {d : ℕ} (j : Fin d) :
    flipCoordIso j ⁻¹' oddParity d = evenParity d := by
  ext x
  simp [odd_hammingDist_flipCoord_iff]

theorem image_flipCoordIso_evenParity {d : ℕ} (j : Fin d) :
    flipCoordIso j '' evenParity d = oddParity d := by
  ext y
  refine ⟨fun ⟨x, hx, heq⟩ ↦ ?_, fun hy ↦ ⟨flipCoord j y, ?_, by simp⟩⟩
  · rw [← heq]
    simpa [odd_hammingDist_flipCoord_iff] using hx
  · simpa [even_hammingDist_flipCoord_iff] using hy

theorem hammingDist_flipCoord_flipCoord {d : ℕ} {j ℓ : Fin d} (hjℓ : j ≠ ℓ)
    (x : Fin d → Bool) :
    hammingDist x (flipCoord ℓ (flipCoord j x)) = 2 := by
  have hfilt : (Finset.univ.filter fun i ↦ x i ≠ flipCoord ℓ (flipCoord j x) i) = {j, ℓ} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases hij : i = j
    · subst hij
      have hne : x i ≠ flipCoord ℓ (flipCoord i x) i := by
        rw [@flipCoord_apply_ne d ℓ i hjℓ, flipCoord_apply_self]
        exact (Bool.not_ne_self _).symm
      simp [hne]
    · by_cases hiℓ : i = ℓ
      · subst hiℓ
        have hne : x i ≠ flipCoord i (flipCoord j x) i := by
          rw [flipCoord_apply_self, @flipCoord_apply_ne d j i (Ne.symm hjℓ)]
          exact (Bool.not_ne_self _).symm
        simp [hij]
      · simp [hij, hiℓ]
  rw [hammingDist, hfilt, Finset.card_pair hjℓ]

theorem hammingDist_eq_two_iff_exists_flipCoord {d : ℕ} {x y : Fin d → Bool} :
    hammingDist x y = 2 ↔
      ∃ j ℓ : Fin d, j ≠ ℓ ∧ y = flipCoord ℓ (flipCoord j x) := by
  constructor
  · intro h
    rw [hammingDist, Finset.card_eq_two] at h
    obtain ⟨j, ℓ, hjℓ, hfilt⟩ := h
    refine ⟨j, ℓ, hjℓ, funext fun i ↦ ?_⟩
    by_cases hij : i = j
    · subst hij
      have hm : i ∈ Finset.univ.filter (fun k ↦ x k ≠ y k) := by
        rw [hfilt]; exact Finset.mem_insert_self i {ℓ}
      have hne : x i ≠ y i := (Finset.mem_filter.mp hm).2
      rw [@flipCoord_apply_ne d ℓ i hjℓ, flipCoord_apply_self]
      cases hxi : x i <;> cases hyi : y i <;> simp_all
    · by_cases hiℓ : i = ℓ
      · subst hiℓ
        have hm : i ∈ Finset.univ.filter (fun k ↦ x k ≠ y k) := by
          rw [hfilt]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self i)
        have hne : x i ≠ y i := (Finset.mem_filter.mp hm).2
        rw [flipCoord_apply_self, @flipCoord_apply_ne d j i (Ne.symm hjℓ)]
        cases hxi : x i <;> cases hyi : y i <;> simp_all
      · rw [@flipCoord_apply_ne d ℓ i hiℓ, @flipCoord_apply_ne d j i hij]
        by_contra hne
        have him : i ∈ ({j, ℓ} : Finset (Fin d)) :=
          hfilt ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, Ne.symm hne⟩
        simp [hij, hiℓ] at him
  · rintro ⟨j, ℓ, hjℓ, rfl⟩
    exact hammingDist_flipCoord_flipCoord hjℓ x

/-- Two vertices of `Q_d` at Hamming distance `2` have exactly two common neighbours in `Q_d`,
namely `flipCoord j x` and `flipCoord ℓ x`. -/
theorem common_neighbors_flipCoord_flipCoord {d : ℕ} {x : Fin d → Bool} {j ℓ : Fin d}
    (hjℓ : j ≠ ℓ) :
    (Finset.univ.filter fun z : Fin d → Bool ↦
      (hypercubeGraph d).Adj x z ∧ (hypercubeGraph d).Adj (flipCoord ℓ (flipCoord j x)) z) =
        {flipCoord j x, flipCoord ℓ x} := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, hypercubeGraph_adj_iff_exists_update_not]
  constructor
  · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    change flipCoord a x = flipCoord b (flipCoord ℓ (flipCoord j x)) at hb
    have hval : ∀ i, flipCoord a x i = flipCoord b (flipCoord ℓ (flipCoord j x)) i :=
      fun i ↦ congrFun hb i
    by_cases ha : a = j
    · subst ha; left; rfl
    · by_cases haℓ : a = ℓ
      · subst haℓ; right; rfl
      · exfalso
        have hjv := hval j
        have hℓv := hval ℓ
        rw [@flipCoord_apply_ne d a j (fun h ↦ ha h.symm)] at hjv
        rw [@flipCoord_apply_ne d a ℓ (fun h ↦ haℓ h.symm)] at hℓv
        by_cases hbj : b = j
        · subst hbj
          rw [@flipCoord_apply_ne d b ℓ hjℓ.symm, flipCoord_apply_self,
            @flipCoord_apply_ne d b ℓ hjℓ.symm] at hℓv
          exact Bool.not_ne_self (x ℓ) hℓv.symm
        · rw [@flipCoord_apply_ne d b j (fun h ↦ hbj h.symm),
            @flipCoord_apply_ne d ℓ j hjℓ, flipCoord_apply_self] at hjv
          exact Bool.not_ne_self (x j) hjv.symm
  · rintro (rfl | rfl)
    · refine ⟨⟨j, rfl⟩, ⟨ℓ, ?_⟩⟩
      change flipCoord j x = flipCoord ℓ (flipCoord ℓ (flipCoord j x))
      rw [flipCoord_self]
    · refine ⟨⟨ℓ, rfl⟩, ⟨j, ?_⟩⟩
      change flipCoord ℓ x = flipCoord j (flipCoord ℓ (flipCoord j x))
      rw [flipCoord_comm ℓ j x, flipCoord_self]

theorem isBipartiteWith_evenParity_oddParity (d : ℕ) :
    (hypercubeGraph d).IsBipartiteWith (evenParity d) (oddParity d) where
  disjoint := disjoint_evenParity_oddParity d
  mem_of_adj x y hadj := by
    obtain ⟨j, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
    change (hypercubeGraph d).Adj x (flipCoord j x) at hadj
    rcases Nat.even_or_odd (hammingDist x (fun _ ↦ false)) with hx | hx
    · left; exact ⟨hx, (odd_hammingDist_flipCoord_iff j x).mpr hx⟩
    · right; exact ⟨hx, (even_hammingDist_flipCoord_iff j x).mpr hx⟩

theorem hypercubeGraph_isIndepSet_evenParity (d : ℕ) :
    (hypercubeGraph d).IsIndepSet (evenParity d) := fun _ hx _ hy _ hadj ↦ by
  rcases (isBipartiteWith_evenParity_oddParity d).mem_of_adj hadj with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Set.disjoint_left.mp (disjoint_evenParity_oddParity d) hy h2
  · exact Set.disjoint_left.mp (disjoint_evenParity_oddParity d) hx h1

theorem hypercubeGraph_isIndepSet_oddParity (d : ℕ) :
    (hypercubeGraph d).IsIndepSet (oddParity d) := fun _ hx _ hy _ hadj ↦ by
  rcases (isBipartiteWith_evenParity_oddParity d).mem_of_adj hadj with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact Set.disjoint_left.mp (disjoint_evenParity_oddParity d) h1 hx
  · exact Set.disjoint_left.mp (disjoint_evenParity_oddParity d) h2 hy

theorem card_evenParity {d : ℕ} (hd : 1 ≤ d) :
    Nat.card (evenParity d) = 2 ^ (d - 1) := by
  classical
  let j0 : Fin d := ⟨0, hd⟩
  let e : evenParity d ≃ oddParity d :=
    { toFun := fun x ↦ ⟨flipCoord j0 x.1, (odd_hammingDist_flipCoord_iff j0 x.1).mpr x.2⟩
      invFun := fun y ↦ ⟨flipCoord j0 y.1, (even_hammingDist_flipCoord_iff j0 y.1).mpr y.2⟩
      left_inv := fun x ↦ Subtype.ext (flipCoord_self j0 x.1)
      right_inv := fun y ↦ Subtype.ext (flipCoord_self j0 y.1) }
  have hsum : Nat.card (evenParity d) + Nat.card (oddParity d) = 2 ^ d := by
    rw [← Nat.card_sum]
    let eAll : (Fin d → Bool) ≃ evenParity d ⊕ oddParity d :=
      { toFun := fun x ↦ if hx : x ∈ evenParity d then Sum.inl ⟨x, hx⟩
          else Sum.inr ⟨x, by simpa [oddParity_eq_compl_evenParity] using hx⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun x ↦ by by_cases hx : x ∈ evenParity d <;> simp [hx]
        right_inv := by
          rintro (⟨x, hx⟩ | ⟨y, hy⟩)
          · simp [hx]
          · have hny : y ∉ evenParity d := by simpa [oddParity_eq_compl_evenParity] using hy
            simp [hny] }
    rw [← Nat.card_congr eAll, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have heq : Nat.card (evenParity d) = Nat.card (oddParity d) := Nat.card_congr e
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    simp [pow_succ, mul_comm]
  omega

theorem card_oddParity {d : ℕ} (hd : 1 ≤ d) :
    Nat.card (oddParity d) = 2 ^ (d - 1) := by
  let j0 : Fin d := ⟨0, hd⟩
  let e : evenParity d ≃ oddParity d :=
    { toFun := fun x ↦ ⟨flipCoord j0 x.1, (odd_hammingDist_flipCoord_iff j0 x.1).mpr x.2⟩
      invFun := fun y ↦ ⟨flipCoord j0 y.1, (even_hammingDist_flipCoord_iff j0 y.1).mpr y.2⟩
      left_inv := fun x ↦ Subtype.ext (flipCoord_self j0 x.1)
      right_inv := fun y ↦ Subtype.ext (flipCoord_self j0 y.1) }
  rw [← Nat.card_congr e, card_evenParity hd]

theorem hypercubeGraph_isMaximumIndepSet_evenParity {d : ℕ} (hd : 1 ≤ d)
    [DecidablePred (· ∈ evenParity d)] :
    (hypercubeGraph d).IsMaximumIndepSet (Finset.univ.filter (· ∈ evenParity d)) := by
  classical
  have hcoe : ((Finset.univ.filter (· ∈ evenParity d) : Finset (Fin d → Bool)) :
      Set (Fin d → Bool)) = evenParity d := by
    ext x; simp
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [hcoe]
    exact hypercubeGraph_isIndepSet_evenParity d
  · let j0 : Fin d := ⟨0, hd⟩
    let g : t → {x : Fin d → Bool // x ∈ evenParity d} := fun x ↦
      if hx : x.1 ∈ evenParity d then ⟨x.1, hx⟩
      else ⟨flipCoord j0 x.1, by
        rw [mem_evenParity]
        exact (even_hammingDist_flipCoord_iff j0 x.1).mpr
          (by simpa [oddParity_eq_compl_evenParity] using hx)⟩
    have hinj : Injective g := by
      intro x y hxy
      have hval := congrArg Subtype.val hxy
      by_cases hx : x.1 ∈ evenParity d <;> by_cases hy : y.1 ∈ evenParity d
      · simp only [g, hx, ↓reduceDIte, hy] at hval
        exact Subtype.ext hval
      · simp only [g, hx, ↓reduceDIte, hy] at hval
        have hadj : (hypercubeGraph d).Adj y.1 x.1 := hval ▸ adj_flipCoord y.1 j0
        have hne : y.1 ≠ x.1 := fun h ↦ hy (h ▸ hx)
        exact (ht y.2 x.2 hne hadj).elim
      · simp only [g, hx, ↓reduceDIte, hy] at hval
        have hadj : (hypercubeGraph d).Adj x.1 y.1 := hval ▸ adj_flipCoord x.1 j0
        have hne : x.1 ≠ y.1 := fun h ↦ hx (h ▸ hy)
        exact (ht x.2 y.2 hne hadj).elim
      · simp only [g, hx, ↓reduceDIte, hy] at hval
        exact Subtype.ext (by simpa using congrArg (flipCoord j0) hval)
    have hle := Fintype.card_le_of_injective g hinj
    have hcard : Fintype.card {x : Fin d → Bool // x ∈ evenParity d} =
        (Finset.univ.filter (· ∈ evenParity d)).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [Fintype.card_coe] at hle
    exact hle.trans hcard.le

theorem hypercubeGraph_isMaximumIndepSet_oddParity {d : ℕ} (hd : 1 ≤ d)
    [DecidablePred (· ∈ oddParity d)] :
    (hypercubeGraph d).IsMaximumIndepSet (Finset.univ.filter (· ∈ oddParity d)) := by
  classical
  have hcoe : ((Finset.univ.filter (· ∈ oddParity d) : Finset (Fin d → Bool)) :
      Set (Fin d → Bool)) = oddParity d := by
    ext x; simp
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [hcoe]
    exact hypercubeGraph_isIndepSet_oddParity d
  · have hmaxE := hypercubeGraph_isMaximumIndepSet_evenParity hd
    let e : {x : Fin d → Bool // x ∈ evenParity d} ≃ {y : Fin d → Bool // y ∈ oddParity d} :=
      { toFun := fun x ↦ ⟨flipCoord ⟨0, hd⟩ x.1, (odd_hammingDist_flipCoord_iff _ x.1).mpr x.2⟩
        invFun := fun y ↦ ⟨flipCoord ⟨0, hd⟩ y.1, (even_hammingDist_flipCoord_iff _ y.1).mpr y.2⟩
        left_inv := fun x ↦ Subtype.ext (flipCoord_self _ x.1)
        right_inv := fun y ↦ Subtype.ext (flipCoord_self _ y.1) }
    have hcardE : (Finset.univ.filter (· ∈ evenParity d)).card =
        (Finset.univ.filter (· ∈ oddParity d)).card := by
      have h1 : (Finset.univ.filter (· ∈ evenParity d)).card =
          Fintype.card {x : Fin d → Bool // x ∈ evenParity d} := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr ?_
        exact
          { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
            invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      have h2 : (Finset.univ.filter (· ∈ oddParity d)).card =
          Fintype.card {y : Fin d → Bool // y ∈ oddParity d} := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr ?_
        exact
          { toFun := fun y ↦ ⟨y.1, (Finset.mem_filter.mp y.2).2⟩
            invFun := fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [h1, h2]
      exact Fintype.card_congr e
    rw [← hcardE]
    exact hmaxE.maximum t ht

/-- Choosing either parity class of `Q_d` yields the same defensive silver number (`d ≥ 1`). -/
theorem defensiveSilverNumber_hypercube_even_eq_odd {d k : ℕ} (hd : 1 ≤ d) :
    defensiveSilverNumber (hypercubeGraph d) (evenParity d) k =
      defensiveSilverNumber (hypercubeGraph d) (oddParity d) k := by
  let j0 : Fin d := ⟨0, hd⟩
  rw [Iso.defensiveSilverNumber_eq (flipCoordIso j0) (evenParity d) k,
    image_flipCoordIso_evenParity]

/-- For `d ≥ 1`, the parity bipartition `c(x) = 0` on `evenParity d`, `1` on `oddParity d`
is an `(I, k, 2)`-defensive silver colouring of `Q_d` for every `k`. -/
theorem exists_isDefensiveSilver_hypercubeGraph_two {d k : ℕ} (hd : 1 ≤ d) :
    ∃ c : (Fin d → Bool) → Fin 2, IsDefensiveSilver (hypercubeGraph d) (evenParity d) k c := by
  classical
  let j0 : Fin d := ⟨0, hd⟩
  let c : (Fin d → Bool) → Fin 2 := fun x ↦ if x ∈ evenParity d then 0 else 1
  have hc_even : ∀ x, x ∈ evenParity d → c x = 0 := fun x hx ↦ by
    simp only [c, hx, ↓reduceIte]
  have hc_odd : ∀ x, x ∈ oddParity d → c x = 1 := fun x hx ↦ by
    have hx' : x ∉ evenParity d := Set.disjoint_left.mp (disjoint_evenParity_oddParity d).symm hx
    simp only [c, hx', ↓reduceIte]
  refine ⟨c, hypercubeGraph_isIndepSet_evenParity d, ?_, ?_, ?_⟩
  · intro x y hadj
    rcases (isBipartiteWith_evenParity_oddParity d).mem_of_adj hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hc_even x hx, hc_odd y hy]; decide
    · rw [hc_odd x hx, hc_even y hy]; decide
  · intro i
    fin_cases i
    · refine ⟨fun _ ↦ false, hc_even _ (by simp [mem_evenParity])⟩
    · refine ⟨flipCoord j0 (fun _ ↦ false), hc_odd _ ?_⟩
      exact (odd_hammingDist_flipCoord_iff j0 (fun _ ↦ false)).mpr (by simp)
  · intro i S hSI _
    fin_cases i
    · refine ⟨fun x ↦ ⟨x.1, hc_even x.1 (hSI x.2)⟩, ?_, fun _ ↦ self_mem_closedNeighborSet _ _⟩
      intro x y hxy
      exact Subtype.ext (congrArg (Subtype.val : ↑(c ⁻¹' {0}) → (Fin d → Bool)) hxy)
    · refine ⟨fun x ↦ ⟨flipCoord j0 x.1, hc_odd _ ?_⟩, ?_, ?_⟩
      · exact (odd_hammingDist_flipCoord_iff j0 x.1).mpr (hSI x.2)
      · intro x y hxy
        have hval := congrArg (Subtype.val : ↑(c ⁻¹' {1}) → (Fin d → Bool)) hxy
        exact Subtype.ext (by simpa using congrArg (flipCoord j0) hval)
      · intro x
        exact Or.inr (adj_flipCoord x.1 j0)

/-- Graph isomorphism identifying `halvedOddCube d` (for `d ≥ 1`) with
`SimpleGraph.halvedCube d`. -/
def halvedOddCubeIsoHalvedCube {d : ℕ} (hd : 1 ≤ d) :
    halvedOddCube d ≃g SimpleGraph.halvedCube d where
  toFun u := ⟨flipCoord ⟨0, hd⟩ u.1,
    (even_hammingDist_flipCoord_iff ⟨0, hd⟩ u.1).mpr (mem_oddParity.mp u.2)⟩
  invFun v := ⟨flipCoord ⟨0, hd⟩ v.1,
    mem_oddParity.mpr ((odd_hammingDist_flipCoord_iff ⟨0, hd⟩ v.1).mpr v.2)⟩
  left_inv u := Subtype.ext (flipCoord_self _ u.1)
  right_inv v := Subtype.ext (flipCoord_self _ v.1)
  map_rel_iff' {u v} := by
    change hammingDist (flipCoord ⟨0, hd⟩ u.1) (flipCoord ⟨0, hd⟩ v.1) = 2 ↔
      (halvedOddCube d).Adj u v
    have h1 : ∀ a : Fin d → Bool, (flipCoord ⟨0, hd⟩ a) = fun i ↦ if i = ⟨0, hd⟩ then !a i
        else a i := fun a ↦ by ext i; by_cases h : i = ⟨0, hd⟩ <;> simp [h]
    have hd_eq : hammingDist (flipCoord ⟨0, hd⟩ u.1) (flipCoord ⟨0, hd⟩ v.1) =
        hammingDist u.1 v.1 := by
      rw [h1 u.1, h1 v.1]
      refine hammingDist_comp (f := fun i b ↦ if i = (⟨0, hd⟩ : Fin d) then !b else b)
        fun i a b hab ↦ ?_
      by_cases h : i = ⟨0, hd⟩ <;> simp_all
    rw [hd_eq, halvedOddCube_adj]

/-- Every induced subgraph of `halvedOddCube d` is locally finite. -/
noncomputable instance instLocallyFiniteInduceHalvedOddCube (d : ℕ) (B : Set (oddParity d)) :
    ((halvedOddCube d).induce B).LocallyFinite :=
  fun _ ↦ Fintype.ofFinite _

end HypercubeParityAndHalvedCube

end Papers.arxiv_2609_38993

end
