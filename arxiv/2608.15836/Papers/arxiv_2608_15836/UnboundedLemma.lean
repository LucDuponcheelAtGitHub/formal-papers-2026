module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Jackiewicz, Adam Kasperski, Pawel
   Zielinski, "Recoverable robust representatives selection problem under interval continuous
   budgeted uncertainty", arXiv:2608.15836, https://arxiv.org/abs/2608.15836. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2608_15836.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_15836.AdversarialRank
import TauCeti.Analysis.Convex.Polyhedron.Extreme

/-!
# Unbounded Adversarial Vertex Characterization and Lemma 4 (Section 5, Part 1)

Formalizes the structural vertex characterization of the unbounded adversarial LP
(Eqs. (50)–(55), Section 5, `main.tex:465--562`), where `Δ_{ij} = ∞`:

* `unbounded_vertex_beta_bounds`: every vertex `(y, β)` satisfies `1 / m_min ≤ β ≤ 1` (`β > 0`).
* `unbounded_lemma_rank`: rank / square-nonsingular tight-system characterization (`L = ∅`).
* `uobs_at_most_one_all_fixed`: Observation 1 analogue for the unbounded adversarial LP.
* `lemma_unbounded_vertex_characterization` (**Lemma 4**): proves both
  `y_{ij} ∈ {0, β, 1 - ⌊1/β⌋ β}` and the `O(n^2 m_min)` candidate set formula
  for `β`.
* `unboundedBetaCandidates`: explicit `O(n^2 m_min)` list `B_u` of candidate `β` values in
  `[1 / m_min, 1]`, with completeness `unbounded_vertex_beta_mem_candidates`.
-/

public section

namespace Papers.arxiv_2608_15836

section UnboundedRank

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every vertex `(y, β)` of the unbounded adversarial LP polyhedron (Eqs. (50)–(55))
satisfies `1 / m_min ≤ β ≤ 1` (in particular, `0 < β`). -/
theorem unbounded_vertex_beta_bounds {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {z : UnboundedAdvVar inst → K}
    (hz : z ∈ Set.extremePoints K (unboundedAdvPolyhedron inst x)) :
    (inst.minGroupSize : K)⁻¹ ≤ uadvBeta z ∧ uadvBeta z ≤ 1 := by
  have hmem := mem_unboundedAdvPolyhedron_iff.mp hz.1
  obtain ⟨heq, _, hbound, hy0, hβ0⟩ := hmem
  constructor
  · obtain ⟨i₀, hi₀⟩ := inst.exists_eq_minGroupSize
    have hsum_le : (1 : K) ≤ (inst.m i₀ : K) * uadvBeta z := by
      calc (1 : K) = ∑ j : Fin (inst.m i₀), uadvY z ⟨i₀, j⟩ := (heq i₀).symm
        _ ≤ ∑ _j : Fin (inst.m i₀), uadvBeta z :=
            Finset.sum_le_sum fun j _ ↦ hbound ⟨i₀, j⟩
        _ = (inst.m i₀ : K) * uadvBeta z := by simp
    rw [hi₀] at hsum_le
    have hm_pos : (0 : K) < (inst.minGroupSize : K) := by
      exact_mod_cast inst.minGroupSize_pos
    exact (inv_le_iff_one_le_mul₀' hm_pos).mpr hsum_le
  · by_contra hgt
    push Not at hgt
    have hz' : z ∈ Set.extremePoints K
        (TauCeti.polyhedron (unboundedAdvDual inst x) (unboundedAdvRhs inst)) := by
      rwa [← unboundedAdvPolyhedron_eq]
    have hker := (TauCeti.mem_extremePoints_polyhedron_iff.mp hz').2
    let w : UnboundedAdvVar inst → K := uadvPack 0 1
    have hw0 : w = 0 := by
      apply hker w
      intro j hj
      rw [TauCeti.mem_activeSet] at hj
      cases j with
      | eqPos i => simp [w]
      | eqNeg i => simp [w]
      | card => simp [w]
      | bound p =>
        exfalso
        simp only [unboundedAdvDual_bound, unboundedAdvRhs_bound] at hj
        have hyp_le1 : uadvY z p ≤ 1 := by
          have hsingle := Finset.single_le_sum (fun j _ ↦ hy0 ⟨p.1, j⟩) (Finset.mem_univ p.2)
          linarith [heq p.1]
        linarith
      | yNonneg p => simp [w]
      | betaNonneg =>
        exfalso
        simp only [unboundedAdvDual_betaNonneg, unboundedAdvRhs_betaNonneg] at hj
        linarith
    have h1 : uadvBeta w = 0 := by rw [hw0, uadvBeta_eq_apply]; rfl
    simp [w] at h1

/-- Every vertex of the unbounded adversarial LP polyhedron has strictly positive `β`. -/
theorem unbounded_vertex_beta_pos {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {z : UnboundedAdvVar inst → K}
    (hz : z ∈ Set.extremePoints K (unboundedAdvPolyhedron inst x)) :
    0 < uadvBeta z := by
  have hm_pos : (0 : K) < (inst.minGroupSize : K) := by
    exact_mod_cast inst.minGroupSize_pos
  exact lt_of_lt_of_le (inv_pos.mpr hm_pos) (unbounded_vertex_beta_bounds hz).1

/-- Inequality constraint index for the unbounded adversarial LP: cardinality or `y_{ij} ≤ β`. -/
private inductive UAdvIneqCon (inst : RRRSInstance K) : Type
  | card
  | bound (p : ItemIdx inst)

private instance instDecidableEqUAdvIneqCon (inst : RRRSInstance K) :
    DecidableEq (UAdvIneqCon inst) := by
  let g : UAdvIneqCon inst → ℕ × ℕ × ℕ
    | UAdvIneqCon.card => (0, 0, 0)
    | UAdvIneqCon.bound p => (1, p.1.1, p.2.1)
  refine Function.Injective.decidableEq (f := g) ?_
  intro a b h
  cases a <;> cases b <;> simp only [g, Prod.mk.injEq] at h <;> try omega
  · rfl
  · rename_i p₁ p₂
    rcases p₁ with ⟨i₁, j₁⟩
    rcases p₂ with ⟨i₂, j₂⟩
    have hi : i₁ = i₂ := Fin.ext h.2.1
    subst hi
    congr 1
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h.2.2))

private instance instFintypeUAdvIneqCon (inst : RRRSInstance K) : Fintype (UAdvIneqCon inst) :=
  Fintype.ofEquiv (Unit ⊕ ItemIdx inst)
    { toFun := fun u ↦ match u with
        | Sum.inl () => UAdvIneqCon.card
        | Sum.inr p => UAdvIneqCon.bound p
      invFun := fun c ↦ match c with
        | UAdvIneqCon.card => Sum.inl ()
        | UAdvIneqCon.bound p => Sum.inr p
      left_inv := fun u ↦ by rcases u with ⟨⟩ | p <;> rfl
      right_inv := fun c ↦ by cases c <;> rfl }

private def UAdvIneqCon.toCon {inst : RRRSInstance K} : UAdvIneqCon inst → UnboundedAdvCon inst
  | UAdvIneqCon.card => UnboundedAdvCon.card
  | UAdvIneqCon.bound p => UnboundedAdvCon.bound p

private noncomputable def uposYSet (inst : RRRSInstance K) (z : UnboundedAdvVar inst → K) :
    Finset (ItemIdx inst) := by
  classical exact Finset.univ.filter (fun p ↦ 0 < uadvY z p)

omit [IsStrictOrderedRing K] in
private theorem mem_uposYSet_iff {inst : RRRSInstance K} {z : UnboundedAdvVar inst → K}
    {p : ItemIdx inst} : p ∈ uposYSet inst z ↔ 0 < uadvY z p := by
  classical simp [uposYSet]

private noncomputable def utightIneqSet (inst : RRRSInstance K) (x : ItemIdx inst → K)
    (z : UnboundedAdvVar inst → K) : Finset (UAdvIneqCon inst) := by
  classical
  exact Finset.univ.filter
    (fun c ↦ unboundedAdvDual inst x c.toCon z = unboundedAdvRhs inst c.toCon)

omit [IsStrictOrderedRing K] in
private theorem mem_utightIneqSet_iff {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {z : UnboundedAdvVar inst → K} {c : UAdvIneqCon inst} :
    c ∈ utightIneqSet inst x z ↔
      unboundedAdvDual inst x c.toCon z = unboundedAdvRhs inst c.toCon := by
  classical simp [utightIneqSet]

private abbrev UPosVar (inst : RRRSInstance K) (z : UnboundedAdvVar inst → K) : Type :=
  { p : ItemIdx inst // p ∈ uposYSet inst z } ⊕ Unit

private noncomputable def uposVarEmbed (inst : RRRSInstance K) (z : UnboundedAdvVar inst → K) :
    (UPosVar inst z → K) →ₗ[K] (UnboundedAdvVar inst → K) := by
  classical
  exact
    { toFun := fun v var ↦
        match var with
        | Sum.inl p => if h : p ∈ uposYSet inst z then v (Sum.inl ⟨p, h⟩) else 0
        | Sum.inr () => v (Sum.inr ())
      map_add' := fun u v ↦ by
        funext var
        rcases var with p | ⟨⟩
        · by_cases h : p ∈ uposYSet inst z <;> simp [h]
        · rfl
      map_smul' := fun c v ↦ by
        funext var
        rcases var with p | ⟨⟩
        · by_cases h : p ∈ uposYSet inst z <;> simp [h]
        · rfl }

omit [IsStrictOrderedRing K] in
private theorem uposVarEmbed_injective (inst : RRRSInstance K) (z : UnboundedAdvVar inst → K) :
    Function.Injective (uposVarEmbed inst z) := by
  classical
  intro u v h
  funext q
  rcases q with ⟨p, hp⟩ | ⟨⟩
  · have := congrFun h (Sum.inl p); simpa [uposVarEmbed, hp] using this
  · have := congrFun h (Sum.inr ()); simpa [uposVarEmbed] using this

private def uposVarRestrict (inst : RRRSInstance K) (z : UnboundedAdvVar inst → K) :
    UPosVar inst z → K
  | Sum.inl ⟨p, _⟩ => uadvY z p
  | Sum.inr () => uadvBeta z

private theorem uposVarEmbed_restrict {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {z : UnboundedAdvVar inst → K} (hz : z ∈ unboundedAdvPolyhedron inst x) :
    uposVarEmbed inst z (uposVarRestrict inst z) = z := by
  classical
  have hy0 := (mem_unboundedAdvPolyhedron_iff.mp hz).2.2.2.1
  funext var
  rcases var with p | ⟨⟩
  · rw [← uadvY_eq_apply z p]
    by_cases h : p ∈ uposYSet inst z
    · simp [uposVarEmbed, uposVarRestrict, h]
    · simp only [uposVarEmbed, LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceDIte]
      rw [mem_uposYSet_iff, not_lt] at h
      exact (le_antisymm h (hy0 p)).symm
  · rw [← uadvBeta_eq_apply z]; simp [uposVarEmbed, uposVarRestrict]

private noncomputable def urestrictedDual (inst : RRRSInstance K) (x : ItemIdx inst → K)
    (z : UnboundedAdvVar inst → K) :
    Fin inst.n ⊕ UAdvIneqCon inst → Module.Dual K (UPosVar inst z → K)
  | Sum.inl i => (unboundedAdvDual inst x (UnboundedAdvCon.eqPos i)).comp (uposVarEmbed inst z)
  | Sum.inr c => (unboundedAdvDual inst x c.toCon).comp (uposVarEmbed inst z)

private def urestrictedRhs (inst : RRRSInstance K) : Fin inst.n ⊕ UAdvIneqCon inst → K
  | Sum.inl i => unboundedAdvRhs inst (UnboundedAdvCon.eqPos i)
  | Sum.inr c => unboundedAdvRhs inst c.toCon

omit [IsStrictOrderedRing K] in
private theorem urestrictedDual_eq (inst : RRRSInstance K) (x : ItemIdx inst → K)
    (z : UnboundedAdvVar inst → K) (i : Fin inst.n) (v : UPosVar inst z → K) :
    urestrictedDual inst x z (Sum.inl i) v =
      ∑ j : Fin (inst.m i),
        if h : ⟨i, j⟩ ∈ uposYSet inst z then v (Sum.inl ⟨⟨i, j⟩, h⟩) else 0 := by
  classical
  simp only [urestrictedDual, LinearMap.comp_apply, unboundedAdvDual_eqPos, uadvY_eq_apply,
    uposVarEmbed, LinearMap.coe_mk, AddHom.coe_mk]

omit [IsStrictOrderedRing K] in
private theorem urestrictedDual_card (inst : RRRSInstance K) (x : ItemIdx inst → K)
    (z : UnboundedAdvVar inst → K) (v : UPosVar inst z → K) :
    urestrictedDual inst x z (Sum.inr UAdvIneqCon.card) v =
      ∑ p : ItemIdx inst,
        x p * (if h : p ∈ uposYSet inst z then v (Sum.inl ⟨p, h⟩) else 0) := by
  classical
  simp only [urestrictedDual, UAdvIneqCon.toCon, LinearMap.comp_apply, unboundedAdvDual_card,
    uadvY_eq_apply, uposVarEmbed, LinearMap.coe_mk, AddHom.coe_mk]

omit [IsStrictOrderedRing K] in
private theorem urestrictedDual_bound (inst : RRRSInstance K) (x : ItemIdx inst → K)
    (z : UnboundedAdvVar inst → K) (p : ItemIdx inst) (v : UPosVar inst z → K) :
    urestrictedDual inst x z (Sum.inr (UAdvIneqCon.bound p)) v =
      v (Sum.inr ()) - (if h : p ∈ uposYSet inst z then v (Sum.inl ⟨p, h⟩) else 0) := by
  classical
  simp only [urestrictedDual, UAdvIneqCon.toCon, LinearMap.comp_apply, unboundedAdvDual_bound,
    uadvY_eq_apply, uadvBeta_eq_apply, uposVarEmbed, LinearMap.coe_mk, AddHom.coe_mk]

private noncomputable def ufixedYSet (inst : RRRSInstance K) (z : UnboundedAdvVar inst → K)
    (W' : Finset (UAdvIneqCon inst)) : Finset (ItemIdx inst) := by
  classical exact (uposYSet inst z).filter (fun p ↦ UAdvIneqCon.bound p ∈ W')

/-- Unbounded Lemma 1 analogue: square, nonsingular tight linear system `E` for any vertex of
the unbounded adversarial LP (Eqs. (50)–(55)). -/
private theorem unbounded_lemma_rank {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {z : UnboundedAdvVar inst → K}
    (hz : z ∈ Set.extremePoints K (unboundedAdvPolyhedron inst x)) :
    ∃ W' : Finset (UAdvIneqCon inst),
      W' ⊆ utightIneqSet inst x z ∧
      (uposYSet inst z).card + 1 = inst.n + W'.card ∧
      LinearIndependent K
        (fun e : Fin inst.n ⊕ {c // c ∈ W'} ↦
          urestrictedDual inst x z (Sum.map id Subtype.val e)) := by
  classical
  have hmem := mem_unboundedAdvPolyhedron_iff.mp hz.1
  obtain ⟨heq, _, _, hy0, _⟩ := hmem
  have hβ : 0 < uadvBeta z := unbounded_vertex_beta_pos hz
  have hz' : z ∈ Set.extremePoints K
      (TauCeti.polyhedron (unboundedAdvDual inst x) (unboundedAdvRhs inst)) := by
    rwa [← unboundedAdvPolyhedron_eq]
  have hpos_in_group : ∀ i : Fin inst.n, ∃ j : Fin (inst.m i), ⟨i, j⟩ ∈ uposYSet inst z := by
    intro i
    by_contra h
    push Not at h
    have hzero : ∀ j : Fin (inst.m i), uadvY z ⟨i, j⟩ = 0 := fun j ↦ by
      have hle : uadvY z ⟨i, j⟩ ≤ 0 := not_lt.mp (by simpa [mem_uposYSet_iff] using h j)
      exact le_antisymm hle (hy0 ⟨i, j⟩)
    have hsum := heq i
    simp [hzero] at hsum
  have hli_eq : LinearIndepOn K (urestrictedDual inst x z)
      (Set.range (Sum.inl : Fin inst.n → Fin inst.n ⊕ UAdvIneqCon inst)) := by
    rw [linearIndepOn_iff']
    intro t c ht hsum e he
    obtain ⟨i, rfl⟩ := ht he
    obtain ⟨j₀, hj₀⟩ := hpos_in_group i
    let u : UPosVar inst z → K := Pi.single (Sum.inl ⟨⟨i, j₀⟩, hj₀⟩) 1
    have heval : (∑ a ∈ t, c a • urestrictedDual inst x z a) u = 0 := by rw [hsum]; rfl
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul] at heval
    rw [Finset.sum_eq_single (Sum.inl i)] at heval
    · have h1 : urestrictedDual inst x z (Sum.inl i) u = 1 := by
        rw [urestrictedDual_eq, Finset.sum_eq_single j₀]
        · simp [u, hj₀]
        · intro j _ hne
          by_cases h : ⟨i, j⟩ ∈ uposYSet inst z
          · simp only [h, ↓reduceDIte, u]
            refine Pi.single_eq_of_ne (fun hEq ↦ hne ?_) 1
            exact eq_of_heq (Sigma.mk.inj (Subtype.mk.inj (Sum.inl.inj hEq))).2
          · simp [h]
        · intro h; exact absurd (Finset.mem_univ _) h
      simpa [h1] using heval
    · intro a ha hne
      obtain ⟨i', rfl⟩ := ht ha
      have hi_ne : i' ≠ i := fun h ↦ hne (congrArg Sum.inl h)
      have h0 : urestrictedDual inst x z (Sum.inl i') u = 0 := by
        rw [urestrictedDual_eq]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases h : ⟨i', j⟩ ∈ uposYSet inst z
        · simp only [h, ↓reduceDIte, u]
          refine Pi.single_eq_of_ne (fun hEq ↦ hi_ne ?_) 1
          exact congrArg Sigma.fst (Subtype.mk.inj (Sum.inl.inj hEq))
        · simp [h]
      simp [h0]
    · intro hnot; exact absurd he hnot
  let T : Set (Fin inst.n ⊕ UAdvIneqCon inst) :=
    Set.range Sum.inl ∪ Sum.inr '' (utightIneqSet inst x z : Set (UAdvIneqCon inst))
  have hT_ker : ∀ v : UPosVar inst z → K,
      (∀ f ∈ urestrictedDual inst x z '' T, f v = 0) → v = 0 := by
    intro v hv
    apply uposVarEmbed_injective inst z
    rw [map_zero]
    apply (TauCeti.mem_extremePoints_polyhedron_iff.mp hz').2
    intro j hj
    rw [TauCeti.mem_activeSet] at hj
    cases j with
    | eqPos i => exact hv _ ⟨Sum.inl i, Or.inl ⟨i, rfl⟩, rfl⟩
    | eqNeg i =>
      have hpos : unboundedAdvDual inst x (UnboundedAdvCon.eqPos i) (uposVarEmbed inst z v) = 0 :=
        hv _ ⟨Sum.inl i, Or.inl ⟨i, rfl⟩, rfl⟩
      simp only [unboundedAdvDual_eqPos, unboundedAdvDual_eqNeg] at hpos ⊢
      linarith
    | card =>
      have hcW : UAdvIneqCon.card ∈ utightIneqSet inst x z := by
        rw [mem_utightIneqSet_iff]; exact hj
      exact hv _ ⟨Sum.inr UAdvIneqCon.card, Or.inr ⟨UAdvIneqCon.card, hcW, rfl⟩, rfl⟩
    | bound p =>
      have hcW : UAdvIneqCon.bound p ∈ utightIneqSet inst x z := by
        rw [mem_utightIneqSet_iff]; exact hj
      exact hv _ ⟨Sum.inr (UAdvIneqCon.bound p), Or.inr ⟨UAdvIneqCon.bound p, hcW, rfl⟩, rfl⟩
    | yNonneg p =>
      simp only [unboundedAdvDual_yNonneg, unboundedAdvRhs_yNonneg] at hj ⊢
      have hnot : p ∉ uposYSet inst z := by rw [mem_uposYSet_iff]; linarith
      simp [uadvY_eq_apply, uposVarEmbed, hnot]
    | betaNonneg =>
      exfalso
      simp only [unboundedAdvDual_betaNonneg, unboundedAdvRhs_betaNonneg] at hj
      linarith
  have hT_span : Submodule.span K (urestrictedDual inst x z '' T) = ⊤ :=
    span_eq_top_of_common_ker_eq_zero hT_ker
  have hsubT : Set.range (Sum.inl : Fin inst.n → Fin inst.n ⊕ UAdvIneqCon inst) ⊆ T :=
    Set.subset_union_left
  obtain ⟨B, hBT, hsubB, hBspan, hBli⟩ := exists_linearIndepOn_extension hli_eq hsubT
  let W' : Finset (UAdvIneqCon inst) := (utightIneqSet inst x z).filter (fun c ↦ Sum.inr c ∈ B)
  have hW'_sub : W' ⊆ utightIneqSet inst x z := Finset.filter_subset _ _
  let ι : Fin inst.n ⊕ {c // c ∈ W'} ↪ Fin inst.n ⊕ UAdvIneqCon inst :=
    { toFun := Sum.map id Subtype.val
      inj' := fun a b h ↦ by
        rcases a with i | ⟨c, hc⟩ <;> rcases b with i' | ⟨c', hc'⟩ <;> simp_all }
  have hrange_eq : Set.range ι = B := by
    ext e
    simp only [Set.mem_range, ι]
    constructor
    · rintro ⟨a, rfl⟩
      rcases a with i | ⟨c, hc⟩
      · exact hsubB ⟨i, rfl⟩
      · exact (Finset.mem_filter.mp hc).2
    · intro heB
      rcases hBT heB with ⟨i, rfl⟩ | ⟨c, hcW, rfl⟩
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr ⟨c, Finset.mem_filter.mpr ⟨hcW, heB⟩⟩, rfl⟩
  have hli_idx : LinearIndependent K
      (fun e : Fin inst.n ⊕ {c // c ∈ W'} ↦
        urestrictedDual inst x z (Sum.map id Subtype.val e)) := by
    have h1 := hBli.comp (fun e : Fin inst.n ⊕ {c // c ∈ W'} ↦ (⟨ι e, hrange_eq ▸ ⟨e, rfl⟩⟩ : B))
      (fun a b hab ↦ ι.injective (congrArg Subtype.val hab))
    exact h1
  have hspan_idx : Submodule.span K (Set.range (fun e : Fin inst.n ⊕ {c // c ∈ W'} ↦
      urestrictedDual inst x z (Sum.map id Subtype.val e))) = ⊤ := by
    have hset : Set.range (fun e : Fin inst.n ⊕ {c // c ∈ W'} ↦
        urestrictedDual inst x z (Sum.map id Subtype.val e)) = urestrictedDual inst x z '' B := by
      rw [← hrange_eq]
      exact Set.range_comp (urestrictedDual inst x z) ι
    rw [hset, eq_top_iff, ← hT_span]
    exact Submodule.span_le.mpr hBspan
  have hcard_dual : Module.finrank K (Module.Dual K (UPosVar inst z → K)) =
      Fintype.card (UPosVar inst z) := by
    rw [Subspace.dual_finrank_eq, Module.finrank_pi]
  have hbasis := Module.Basis.mk hli_idx (le_of_eq hspan_idx.symm)
  have hcard_eq : Fintype.card (Fin inst.n ⊕ {c // c ∈ W'}) = Fintype.card (UPosVar inst z) := by
    rw [← hcard_dual, Module.finrank_eq_card_basis hbasis]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Fintype.card_unit] at hcard_eq
  exact ⟨W', hW'_sub, hcard_eq.symm, hli_idx⟩

/-- Unbounded Observation 1: in the tight linear system `E`, at most one group `i` has every
positive `y_{ij}` fixed by a bound constraint `y_{ij} = β` in `W'`. -/
private theorem uobs_at_most_one_all_fixed {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {z : UnboundedAdvVar inst → K}
    (hz : z ∈ Set.extremePoints K (unboundedAdvPolyhedron inst x))
    {W' : Finset (UAdvIneqCon inst)}
    (hli : LinearIndependent K
      (fun e : Fin inst.n ⊕ {c // c ∈ W'} ↦
        urestrictedDual inst x z (Sum.map id Subtype.val e)))
    {i₁ i₂ : Fin inst.n}
    (h₁ : ∀ j : Fin (inst.m i₁), ⟨i₁, j⟩ ∈ uposYSet inst z → ⟨i₁, j⟩ ∈ ufixedYSet inst z W')
    (h₂ : ∀ j : Fin (inst.m i₂), ⟨i₂, j⟩ ∈ uposYSet inst z → ⟨i₂, j⟩ ∈ ufixedYSet inst z W') :
    i₁ = i₂ := by
  classical
  by_contra hne
  have hmem := mem_unboundedAdvPolyhedron_iff.mp hz.1
  obtain ⟨heq, _, _, hy0, _⟩ := hmem
  let S₁ : Finset (Fin (inst.m i₁)) := Finset.univ.filter (fun j ↦ ⟨i₁, j⟩ ∈ uposYSet inst z)
  let S₂ : Finset (Fin (inst.m i₂)) := Finset.univ.filter (fun j ↦ ⟨i₂, j⟩ ∈ uposYSet inst z)
  have hS₁_pos : 0 < S₁.card := by
    rw [Finset.card_pos]
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∀ j : Fin (inst.m i₁), uadvY z ⟨i₁, j⟩ = 0 := fun j ↦ by
      have hnot : j ∉ S₁ := by simp [hemp]
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, mem_uposYSet_iff, not_lt] at hnot
      exact le_antisymm hnot (hy0 ⟨i₁, j⟩)
    have hs := heq i₁; simp [hzero] at hs
  have hS₂_pos : 0 < S₂.card := by
    rw [Finset.card_pos]
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∀ j : Fin (inst.m i₂), uadvY z ⟨i₂, j⟩ = 0 := fun j ↦ by
      have hnot : j ∉ S₂ := by simp [hemp]
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, mem_uposYSet_iff, not_lt] at hnot
      exact le_antisymm hnot (hy0 ⟨i₂, j⟩)
    have hs := heq i₂; simp [hzero] at hs
  let c₁ : K := (S₁.card : K)
  let c₂ : K := (S₂.card : K)
  have hc₂_ne : c₂ ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS₂_pos)
  let f := fun e : Fin inst.n ⊕ {c // c ∈ W'} ↦ urestrictedDual inst x z (Sum.map id Subtype.val e)
  let coeff : Fin inst.n ⊕ {c // c ∈ W'} → K := fun e ↦
    match e with
    | Sum.inl i => if i = i₁ then c₂ else if i = i₂ then -c₁ else 0
    | Sum.inr ⟨UAdvIneqCon.card, _⟩ => 0
    | Sum.inr ⟨UAdvIneqCon.bound p, _⟩ =>
      if p ∈ uposYSet inst z then
        if p.1 = i₁ then c₂ else if p.1 = i₂ then -c₁ else 0
      else 0
  have hzero_comb : ∑ e : Fin inst.n ⊕ {c // c ∈ W'}, coeff e • f e = 0 := by
    apply LinearMap.ext; intro v
    simp only [LinearMap.zero_apply, Fintype.sum_sum_type, LinearMap.add_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have h1 : ∑ i : Fin inst.n, coeff (Sum.inl i) * f (Sum.inl i) v =
        c₂ * (∑ j ∈ S₁, if h : ⟨i₁, j⟩ ∈ uposYSet inst z then v (Sum.inl ⟨⟨i₁, j⟩, h⟩) else 0) -
        c₁ * (∑ j ∈ S₂, if h : ⟨i₂, j⟩ ∈ uposYSet inst z then v (Sum.inl ⟨⟨i₂, j⟩, h⟩) else 0) := by
      have hpair : ∑ i : Fin inst.n, coeff (Sum.inl i) * f (Sum.inl i) v =
          c₂ * f (Sum.inl i₁) v + (-c₁) * f (Sum.inl i₂) v := by
        rw [← Finset.sum_subset (Finset.subset_univ ({i₁, i₂} : Finset (Fin inst.n)))]
        · rw [Finset.sum_pair hne]; simp [coeff, Ne.symm hne]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [coeff, hi.1, hi.2]
      rw [hpair]
      have hS1_eq : f (Sum.inl i₁) v =
          ∑ j ∈ S₁, if h : ⟨i₁, j⟩ ∈ uposYSet inst z then v (Sum.inl ⟨⟨i₁, j⟩, h⟩) else 0 := by
        change urestrictedDual inst x z (Sum.inl i₁) v = _
        rw [urestrictedDual_eq, ← Finset.sum_subset (Finset.subset_univ S₁)]
        intro j _ hj
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [hj]
      have hS2_eq : f (Sum.inl i₂) v =
          ∑ j ∈ S₂, if h : ⟨i₂, j⟩ ∈ uposYSet inst z then v (Sum.inl ⟨⟨i₂, j⟩, h⟩) else 0 := by
        change urestrictedDual inst x z (Sum.inl i₂) v = _
        rw [urestrictedDual_eq, ← Finset.sum_subset (Finset.subset_univ S₂)]
        intro j _ hj
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [hj]
      rw [hS1_eq, hS2_eq]; ring
    have h2 : ∑ c : {c // c ∈ W'}, coeff (Sum.inr c) * f (Sum.inr c) v =
        c₂ * (∑ j ∈ S₁, (v (Sum.inr ()) -
          if h : ⟨i₁, j⟩ ∈ uposYSet inst z then v (Sum.inl ⟨⟨i₁, j⟩, h⟩) else 0)) -
        c₁ * (∑ j ∈ S₂, (v (Sum.inr ()) -
          if h : ⟨i₂, j⟩ ∈ uposYSet inst z then v (Sum.inl ⟨⟨i₂, j⟩, h⟩) else 0)) := by
      have hW_mem₁ : ∀ j ∈ S₁, UAdvIneqCon.bound ⟨i₁, j⟩ ∈ W' := fun j hj ↦ by
        have hp : ⟨i₁, j⟩ ∈ uposYSet inst z := (Finset.mem_filter.mp hj).2
        exact (Finset.mem_filter.mp (h₁ j hp)).2
      have hW_mem₂ : ∀ j ∈ S₂, UAdvIneqCon.bound ⟨i₂, j⟩ ∈ W' := fun j hj ↦ by
        have hp : ⟨i₂, j⟩ ∈ uposYSet inst z := (Finset.mem_filter.mp hj).2
        exact (Finset.mem_filter.mp (h₂ j hp)).2
      let T₁ : Finset {c // c ∈ W'} := S₁.attach.image
        (fun ⟨j, hj⟩ ↦ ⟨UAdvIneqCon.bound ⟨i₁, j⟩, hW_mem₁ j hj⟩)
      let T₂ : Finset {c // c ∈ W'} := S₂.attach.image
        (fun ⟨j, hj⟩ ↦ ⟨UAdvIneqCon.bound ⟨i₂, j⟩, hW_mem₂ j hj⟩)
      have hdisj : Disjoint T₁ T₂ := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        obtain ⟨⟨j1, _⟩, _, rfl⟩ := Finset.mem_image.mp he1
        obtain ⟨⟨j2, _⟩, _, heq'⟩ := Finset.mem_image.mp he2
        exact hne (congrArg Sigma.fst (UAdvIneqCon.bound.inj (Subtype.mk.inj heq'))).symm
      rw [← Finset.sum_subset (Finset.subset_univ (T₁ ∪ T₂)), Finset.sum_union hdisj]
      · have hs1 : ∑ e ∈ T₁, coeff (Sum.inr e) * f (Sum.inr e) v =
            c₂ * ∑ j ∈ S₁, (v (Sum.inr ()) -
              if h : ⟨i₁, j⟩ ∈ uposYSet inst z then v (Sum.inl ⟨⟨i₁, j⟩, h⟩) else 0) := by
          rw [Finset.sum_image (by
            rintro ⟨a, _⟩ _ ⟨b, _⟩ _ hab
            have := UAdvIneqCon.bound.inj (Subtype.mk.inj hab)
            exact Subtype.ext (eq_of_heq (Sigma.mk.inj this).2)),
            Finset.mul_sum]
          rw [← Finset.sum_attach S₁]
          refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
          have hp : ⟨i₁, j⟩ ∈ uposYSet inst z := (Finset.mem_filter.mp hj).2
          change coeff (Sum.inr ⟨UAdvIneqCon.bound ⟨i₁, j⟩, hW_mem₁ j hj⟩) *
            urestrictedDual inst x z (Sum.inr (UAdvIneqCon.bound ⟨i₁, j⟩)) v = _
          rw [urestrictedDual_bound]; simp [coeff, hp]
        have hs2 : ∑ e ∈ T₂, coeff (Sum.inr e) * f (Sum.inr e) v =
            (-c₁) * ∑ j ∈ S₂, (v (Sum.inr ()) -
              if h : ⟨i₂, j⟩ ∈ uposYSet inst z then v (Sum.inl ⟨⟨i₂, j⟩, h⟩) else 0) := by
          rw [Finset.sum_image (by
            rintro ⟨a, _⟩ _ ⟨b, _⟩ _ hab
            have := UAdvIneqCon.bound.inj (Subtype.mk.inj hab)
            exact Subtype.ext (eq_of_heq (Sigma.mk.inj this).2)),
            Finset.mul_sum]
          rw [← Finset.sum_attach S₂]
          refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
          have hp : ⟨i₂, j⟩ ∈ uposYSet inst z := (Finset.mem_filter.mp hj).2
          change coeff (Sum.inr ⟨UAdvIneqCon.bound ⟨i₂, j⟩, hW_mem₂ j hj⟩) *
            urestrictedDual inst x z (Sum.inr (UAdvIneqCon.bound ⟨i₂, j⟩)) v = _
          rw [urestrictedDual_bound]; simp [coeff, hp, Ne.symm hne]
        rw [hs1, hs2]; ring
      · intro ⟨c, hc⟩ _ hnot
        cases c with
        | card => simp [coeff]
        | bound p =>
          by_cases hp : p ∈ uposYSet inst z
          · rcases p with ⟨i, j⟩
            by_cases hpi1 : i = i₁
            · subst hpi1
              exfalso; apply hnot; apply Finset.mem_union_left
              have hjS : j ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩
              exact Finset.mem_image.mpr ⟨⟨j, hjS⟩, Finset.mem_attach _ _, rfl⟩
            · by_cases hpi2 : i = i₂
              · subst hpi2
                exfalso; apply hnot; apply Finset.mem_union_right
                have hjS : j ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩
                exact Finset.mem_image.mpr ⟨⟨j, hjS⟩, Finset.mem_attach _ _, rfl⟩
              · simp [coeff, hp, hpi1, hpi2]
          · simp [coeff, hp]
    rw [h1, h2]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hc1 : (S₁.card : K) = c₁ := rfl
    have hc2 : (S₂.card : K) = c₂ := rfl
    rw [hc1, hc2]; ring
  have hcoeff0 := Fintype.linearIndependent_iff.mp hli coeff hzero_comb (Sum.inl i₁)
  exact hc₂_ne (by simpa [coeff] using hcoeff0)

end UnboundedRank

section Lemma4

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]

/-- Lemma 4 value condition on `y_{ij}` for the unbounded adversarial LP:
`y_{ij} ∈ {0, β, 1 - ⌊β⁻¹⌋₊ β}`. -/
def IsLemma4YVal (β y : K) : Prop :=
  y = 0 ∨ y = β ∨ y = 1 - ((Nat.floor β⁻¹ : ℕ) : K) * β

/-- Lemma 4 value condition on `β` for the unbounded adversarial LP:
`β ∈ {0, 1, 1/2, ..., 1/m_min}` or `β = (r - l_2) / (l_1 - l_3)` with
`l_1, l_2 ≤ n`, `l_1 + l_2 ≤ n`, `l_3 ≤ l_2 * m_min`. -/
def IsLemma4BetaVal (n mMin r : ℕ) (β : K) : Prop :=
  (β = 0 ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ mMin ∧ β = (k : K)⁻¹) ∨
  ∃ l₁ l₂ l₃ : ℕ,
    l₁ ≤ n ∧ l₂ ≤ n ∧ l₁ + l₂ ≤ n ∧ l₃ ≤ l₂ * mMin ∧
    ((l₁ : K) - (l₃ : K) ≠ 0) ∧
    β = ((r : K) - (l₂ : K)) / ((l₁ : K) - (l₃ : K))

omit [IsStrictOrderedRing K] in
/-- Unfolding `IsLemma4YVal`. -/
theorem isLemma4YVal_iff {β y : K} :
    IsLemma4YVal β y ↔ y = 0 ∨ y = β ∨ y = 1 - ((Nat.floor β⁻¹ : ℕ) : K) * β :=
  Iff.rfl

omit [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K] in
/-- Unfolding `IsLemma4BetaVal`. -/
theorem isLemma4BetaVal_iff {n mMin r : ℕ} {β : K} :
    IsLemma4BetaVal n mMin r β ↔
      (β = 0 ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ mMin ∧ β = (k : K)⁻¹) ∨
      ∃ l₁ l₂ l₃ : ℕ,
        l₁ ≤ n ∧ l₂ ≤ n ∧ l₁ + l₂ ≤ n ∧ l₃ ≤ l₂ * mMin ∧
        ((l₁ : K) - (l₃ : K) ≠ 0) ∧
        β = ((r : K) - (l₂ : K)) / ((l₁ : K) - (l₃ : K)) :=
  Iff.rfl

/-- Key arithmetic squeeze: if `0 < β`, `0 < y ≤ β`, and `y + ℓ * β = 1`, then either `y = β`
(when `β = 1/(ℓ + 1)`) or `ℓ = ⌊β⁻¹⌋₊` and `y = 1 - ⌊β⁻¹⌋₊ * β`. -/
private theorem unfixed_y_char {β y : K} {ℓ : ℕ} (hβ : 0 < β) (hy0 : 0 < y) (hyβ : y ≤ β)
    (heq : y + (ℓ : K) * β = 1) :
    (β = ((ℓ + 1 : ℕ) : K)⁻¹ ∧ y = β) ∨
      (Nat.floor β⁻¹ = ℓ ∧ y = 1 - ((Nat.floor β⁻¹ : ℕ) : K) * β) := by
  have hlt : (ℓ : K) < β⁻¹ := by
    rw [← one_div, lt_div_iff₀ hβ]
    linarith
  have hle : β⁻¹ ≤ ((ℓ + 1 : ℕ) : K) := by
    rw [inv_le_iff_one_le_mul₀' hβ]
    push_cast; linarith
  rcases eq_or_lt_of_le hle with hEq | hLt
  · left
    have hinv : β = ((ℓ + 1 : ℕ) : K)⁻¹ := by rw [← hEq, inv_inv]
    have hmul : ((ℓ + 1 : ℕ) : K) * β = 1 := by
      rw [hinv, mul_inv_cancel₀ (by positivity)]
    push_cast at hmul
    exact ⟨hinv, by linarith⟩
  · right
    have hfl : Nat.floor β⁻¹ = ℓ := by
      rw [Nat.floor_eq_iff (inv_nonneg.mpr hβ.le)]
      exact ⟨hlt.le, by simpa using hLt⟩
    exact ⟨hfl, by rw [hfl]; linarith⟩

/-- In any case where `β = (k : K)⁻¹` (`1 ≤ k`), an integer multiple `M * β` lying in `(0, β]`
equals `β`. -/
private theorem int_mul_beta_eq_beta {β y : K} {M : ℤ} (hβ : 0 < β) (hy0 : 0 < y) (hyβ : y ≤ β)
    (hyM : y = (M : K) * β) : y = β := by
  have hM0 : (0 : K) < (M : K) := by
    by_contra h
    push Not at h
    have : (M : K) * β ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hβ.le
    linarith
  have hM1 : (M : K) ≤ 1 := by
    by_contra h
    push Not at h
    have : β < (M : K) * β := by nlinarith
    linarith
  have hMi0 : (0 : ℤ) < M := by exact_mod_cast hM0
  have hMi1 : M ≤ 1 := by exact_mod_cast hM1
  have hMeq : M = 1 := by omega
  rw [hyM, hMeq]; simp

/-- Case 2a of Lemma 4: `card ∈ W'` and every group has exactly one unfixed positive `y`. -/
private theorem u_case2a {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {σ : ∀ i : Fin inst.n, Fin (inst.m i)} (hxσ : x = choiceToVec inst σ)
    {z : UnboundedAdvVar inst → K}
    (hz : z ∈ Set.extremePoints K (unboundedAdvPolyhedron inst x))
    {W' : Finset (UAdvIneqCon inst)} (hW' : W' ⊆ utightIneqSet inst x z)
    (hcard : (uposYSet inst z).card + 1 = inst.n + W'.card)
    (hli : LinearIndependent K
      (fun e : Fin inst.n ⊕ {c // c ∈ W'} ↦
        urestrictedDual inst x z (Sum.map id Subtype.val e)))
    (hcard_in : UAdvIneqCon.card ∈ W')
    (F U : ∀ i : Fin inst.n, Finset (Fin (inst.m i)))
    (hF_def : ∀ i j, j ∈ F i ↔ ⟨i, j⟩ ∈ ufixedYSet inst z W')
    (hU_def : ∀ i j, j ∈ U i ↔ ⟨i, j⟩ ∈ uposYSet inst z ∧ ⟨i, j⟩ ∉ ufixedYSet inst z W')
    (hfixed_eq_β : ∀ p, p ∈ ufixedYSet inst z W' → uadvY z p = uadvBeta z)
    (hU1_char : ∀ i, (U i).card = 1 →
      ∃ j₀ ∈ U i, uadvY z ⟨i, j₀⟩ + ((F i).card : K) * uadvBeta z = 1 ∧
        ∀ j, j ≠ j₀ → j ∉ F i → uadvY z ⟨i, j⟩ = 0)
    (hU_all1 : ∀ i : Fin inst.n, (U i).card = 1) :
    (∀ p : ItemIdx inst, IsLemma4YVal (uadvBeta z) (uadvY z p)) ∧
      IsLemma4BetaVal inst.n inst.minGroupSize inst.r (uadvBeta z) := by
  classical
  have hβ_bounds := unbounded_vertex_beta_bounds hz
  have hβ : 0 < uadvBeta z := unbounded_vertex_beta_pos hz
  have hmem := mem_unboundedAdvPolyhedron_iff.mp hz.1
  obtain ⟨_, _, hbound, hy0, _⟩ := hmem
  have hy_all : ∀ p : ItemIdx inst, IsLemma4YVal (uadvBeta z) (uadvY z p) := by
    intro ⟨i, j⟩
    obtain ⟨j₀, hj₀U, heq₀, hzero₀⟩ := hU1_char i (hU_all1 i)
    by_cases hj : j = j₀
    · subst hj
      have hj0_pos : 0 < uadvY z ⟨i, j⟩ := mem_uposYSet_iff.mp ((hU_def i j).mp hj₀U).1
      rcases unfixed_y_char hβ hj0_pos (hbound ⟨i, j⟩) heq₀ with ⟨_, hyβ⟩ | ⟨_, hyf⟩
      · exact Or.inr (Or.inl hyβ)
      · exact Or.inr (Or.inr hyf)
    · by_cases hF : j ∈ F i
      · exact Or.inr (Or.inl (hfixed_eq_β ⟨i, j⟩ ((hF_def i j).mp hF)))
      · exact Or.inl (hzero₀ j hj hF)
  refine ⟨hy_all, ?_⟩
  by_cases hrecip : ∃ k : ℕ, 1 ≤ k ∧ k ≤ inst.minGroupSize ∧ uadvBeta z = (k : K)⁻¹
  · exact Or.inl (Or.inr hrecip)
  · right
    have hfl_eq : ∀ i : Fin inst.n, (F i).card = Nat.floor (uadvBeta z)⁻¹ := by
      intro i
      obtain ⟨j₀, hj₀U, heq₀, _⟩ := hU1_char i (hU_all1 i)
      have hj0_pos : 0 < uadvY z ⟨i, j₀⟩ := mem_uposYSet_iff.mp ((hU_def i j₀).mp hj₀U).1
      rcases unfixed_y_char hβ hj0_pos (hbound ⟨i, j₀⟩) heq₀ with ⟨hβk, _⟩ | ⟨hfl, _⟩
      · exfalso
        apply hrecip
        refine ⟨(F i).card + 1, by omega, ?_, hβk⟩
        have hm_pos : (0 : K) < (inst.minGroupSize : K) := by
          exact_mod_cast inst.minGroupSize_pos
        have hle_inv : (uadvBeta z)⁻¹ ≤ (inst.minGroupSize : K) := by
          rw [inv_le_iff_one_le_mul₀' hβ]
          have := (inv_le_iff_one_le_mul₀ hm_pos).mp hβ_bounds.1
          linarith
        rw [hβk, inv_inv] at hle_inv
        exact_mod_cast hle_inv
      · exact hfl.symm
    have hfl_le : Nat.floor (uadvBeta z)⁻¹ ≤ inst.minGroupSize := by
      have hm_pos : (0 : K) < (inst.minGroupSize : K) := by
        exact_mod_cast inst.minGroupSize_pos
      have hle_inv : (uadvBeta z)⁻¹ ≤ (inst.minGroupSize : K) := by
        rw [inv_le_iff_one_le_mul₀' hβ]
        have := (inv_le_iff_one_le_mul₀ hm_pos).mp hβ_bounds.1
        linarith
      exact Nat.floor_le_of_le hle_inv
    let S₁ : Finset (Fin inst.n) := Finset.univ.filter (fun i ↦ σ i ∈ F i)
    let S₂ : Finset (Fin inst.n) := Finset.univ.filter (fun i ↦ σ i ∈ U i)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have hF := (Finset.mem_filter.mp h1).2
      have hU := (Finset.mem_filter.mp h2).2
      exact ((hU_def i (σ i)).mp hU).2 ((hF_def i (σ i)).mp hF)
    have hsum_le_n : S₁.card + S₂.card ≤ inst.n := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans (by simp)
    let l₁ := S₁.card
    let l₂ := S₂.card
    let l₃ := l₂ * Nat.floor (uadvBeta z)⁻¹
    have hcard_tight : ∑ i : Fin inst.n, uadvY z ⟨i, σ i⟩ = (inst.r : K) := by
      have ht := mem_utightIneqSet_iff.mp (hW' hcard_in)
      simp only [UAdvIneqCon.toCon, unboundedAdvDual_card, unboundedAdvRhs_card] at ht
      have hov : ∑ p : ItemIdx inst, x p * uadvY z p = ∑ i : Fin inst.n, uadvY z ⟨i, σ i⟩ := by
        rw [← overlap_eq_sum, hxσ, overlap_choiceToVec]
      linarith
    have hsum_eval : ∑ i : Fin inst.n, uadvY z ⟨i, σ i⟩ =
        (l₁ : K) * uadvBeta z +
        (l₂ : K) * (1 - ((Nat.floor (uadvBeta z)⁻¹ : ℕ) : K) * uadvBeta z) := by
      rw [← Finset.sum_subset (Finset.subset_univ (S₁ ∪ S₂)), Finset.sum_union hdisj]
      · have hs1 : ∑ i ∈ S₁, uadvY z ⟨i, σ i⟩ = (l₁ : K) * uadvBeta z := by
          calc ∑ i ∈ S₁, uadvY z ⟨i, σ i⟩
              = ∑ _i ∈ S₁, uadvBeta z := Finset.sum_congr rfl fun i hi ↦
                  hfixed_eq_β ⟨i, σ i⟩ ((hF_def i (σ i)).mp (Finset.mem_filter.mp hi).2)
            _ = (l₁ : K) * uadvBeta z := by simp [l₁]
        have hs2 : ∑ i ∈ S₂, uadvY z ⟨i, σ i⟩ =
            (l₂ : K) * (1 - ((Nat.floor (uadvBeta z)⁻¹ : ℕ) : K) * uadvBeta z) := by
          calc ∑ i ∈ S₂, uadvY z ⟨i, σ i⟩
              = ∑ _i ∈ S₂, (1 - ((Nat.floor (uadvBeta z)⁻¹ : ℕ) : K) * uadvBeta z) := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hσU : σ i ∈ U i := (Finset.mem_filter.mp hi).2
                obtain ⟨j₀, hj₀U, heq₀, _⟩ := hU1_char i (hU_all1 i)
                have hjeq : σ i = j₀ := by
                  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hU_all1 i)
                  rw [ha, Finset.mem_singleton] at hσU hj₀U
                  exact hσU.trans hj₀U.symm
                rw [hjeq, ← hfl_eq i]; linarith
            _ = (l₂ : K) * (1 - ((Nat.floor (uadvBeta z)⁻¹ : ℕ) : K) * uadvBeta z) := by
                simp only [Finset.sum_const, nsmul_eq_mul, l₂]
        rw [hs1, hs2]
      · intro i _ hnot
        obtain ⟨j₀, hj₀U, _, hzero₀⟩ := hU1_char i (hU_all1 i)
        have hnotF : σ i ∉ F i := fun h ↦ hnot (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
        have hnotU : σ i ∉ U i := fun h ↦ hnot (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
        exact hzero₀ (σ i) (fun h ↦ hnotU (h ▸ hj₀U)) hnotF
    have hlin_eq : ((l₁ : K) - (l₃ : K)) * uadvBeta z = (inst.r : K) - (l₂ : K) := by
      have hl3c : (l₃ : K) = (l₂ : K) * ((Nat.floor (uadvBeta z)⁻¹ : ℕ) : K) := by
        simp [l₃]
      rw [hl3c]; linarith
    have hne_den : (l₁ : K) - (l₃ : K) ≠ 0 := by
      intro hden0
      let f := fun e : Fin inst.n ⊕ {c // c ∈ W'} ↦
        urestrictedDual inst x z (Sum.map id Subtype.val e)
      have hU_sing : ∀ i : Fin inst.n, ∃ j₀ : Fin (inst.m i), U i = {j₀} := fun i ↦
        Finset.card_eq_one.mp (hU_all1 i)
      choose uElem huElem using hU_sing
      have hu_pos : ∀ i : Fin inst.n, ⟨i, uElem i⟩ ∈ uposYSet inst z := fun i ↦ by
        have hmemU : uElem i ∈ U i := by simp [huElem i]
        exact ((hU_def i (uElem i)).mp hmemU).1
      let v : UPosVar inst z → K := fun q ↦
        match q with
        | Sum.inr () => 1
        | Sum.inl ⟨p, _⟩ =>
          if p.2 ∈ F p.1 then 1
          else if p.2 = uElem p.1 then -((F p.1).card : K)
          else 0
      have hv_ne : v ≠ 0 := by
        intro hv0; have := congrFun hv0 (Sum.inr ()); simp [v] at this
      have hv_ker : ∀ e : Fin inst.n ⊕ {c // c ∈ W'}, f e v = 0 := by
        intro e
        rcases e with i | ⟨c, hc⟩
        · change urestrictedDual inst x z (Sum.inl i) v = 0
          rw [urestrictedDual_eq]
          have hsub : ∀ j : Fin (inst.m i),
              (if h : ⟨i, j⟩ ∈ uposYSet inst z then v (Sum.inl ⟨⟨i, j⟩, h⟩) else 0) =
              if j ∈ F i then (1 : K) else if j = uElem i then -((F i).card : K) else 0 := by
            intro j
            by_cases hF : j ∈ F i
            · have hp : ⟨i, j⟩ ∈ uposYSet inst z :=
                (Finset.mem_filter.mp ((hF_def i j).mp hF)).1
              simp [v, hp, hF]
            · by_cases hU : j = uElem i
              · subst hU
                simp [v, hu_pos i, hF]
              · have hnotY : ⟨i, j⟩ ∉ uposYSet inst z := by
                  intro hY
                  have : j ∈ U i := (hU_def i j).mpr ⟨hY, fun hf ↦ hF ((hF_def i j).mpr hf)⟩
                  rw [huElem i, Finset.mem_singleton] at this
                  exact hU this
                simp [hnotY, hF, hU]
          simp only [hsub]
          have hu_notF : uElem i ∉ F i := by
            intro hF
            have hU : uElem i ∈ U i := by simp [huElem i]
            exact ((hU_def i (uElem i)).mp hU).2 ((hF_def i (uElem i)).mp hF)
          rw [← Finset.sum_subset (Finset.subset_univ (insert (uElem i) (F i)))]
          · rw [Finset.sum_insert hu_notF]
            simp only [hu_notF, ↓reduceIte]
            have hsumF : ∑ j ∈ F i, (if j ∈ F i then (1 : K) else
                if j = uElem i then -((F i).card : K) else 0) = ((F i).card : K) := by
              calc ∑ j ∈ F i, _ = ∑ _j ∈ F i, (1 : K) :=
                    Finset.sum_congr rfl fun j hj ↦ by simp [hj]
                _ = ((F i).card : K) := by simp
            rw [hsumF]; ring
          · intro j _ hj
            simp only [Finset.mem_insert, not_or] at hj
            simp [hj.1, hj.2]
        · cases c with
          | card =>
            change urestrictedDual inst x z (Sum.inr UAdvIneqCon.card) v = 0
            rw [urestrictedDual_card, Fintype.sum_sigma]
            have hgroup : ∀ i : Fin inst.n,
                ∑ j : Fin (inst.m i),
                  x ⟨i, j⟩ * (if h : ⟨i, j⟩ ∈ uposYSet inst z then v (Sum.inl ⟨⟨i, j⟩, h⟩) else 0) =
                  if i ∈ S₁ then (1 : K)
                  else if i ∈ S₂ then -((Nat.floor (uadvBeta z)⁻¹ : ℕ) : K)
                  else 0 := by
              intro i
              rw [Finset.sum_eq_single (σ i)]
              · have hx1 : x ⟨i, σ i⟩ = 1 := by simp [hxσ, choiceToVec_apply]
                rw [hx1, one_mul]
                by_cases h1 : i ∈ S₁
                · have hF : σ i ∈ F i := (Finset.mem_filter.mp h1).2
                  have hp : ⟨i, σ i⟩ ∈ uposYSet inst z :=
                    (Finset.mem_filter.mp ((hF_def i (σ i)).mp hF)).1
                  simp [v, hp, hF, h1]
                · by_cases h2 : i ∈ S₂
                  · have hU : σ i ∈ U i := (Finset.mem_filter.mp h2).2
                    have hnotF : σ i ∉ F i :=
                      fun hf ↦ h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hf⟩)
                    have heq_u : σ i = uElem i := by
                      rw [huElem i, Finset.mem_singleton] at hU; exact hU
                    have hnotF' : uElem i ∉ F i := heq_u ▸ hnotF
                    simp [v, heq_u, hu_pos i, hnotF', h1, h2, hfl_eq i]
                  · have hnotF : σ i ∉ F i :=
                      fun hf ↦ h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hf⟩)
                    have hnotU : σ i ∉ U i :=
                      fun hu ↦ h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu⟩)
                    have hnotY : ⟨i, σ i⟩ ∉ uposYSet inst z := fun hY ↦
                      hnotU ((hU_def i (σ i)).mpr ⟨hY, fun hf ↦ hnotF ((hF_def i (σ i)).mpr hf)⟩)
                    simp [hnotY, h1, h2]
              · intro j _ hne; simp [hxσ, choiceToVec_apply, hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp only [hgroup]
            rw [← Finset.sum_subset (Finset.subset_univ (S₁ ∪ S₂)), Finset.sum_union hdisj]
            · have hs1 : ∑ i ∈ S₁, (if i ∈ S₁ then (1 : K) else
                  if i ∈ S₂ then -((Nat.floor (uadvBeta z)⁻¹ : ℕ) : K) else 0) = (l₁ : K) := by
                calc ∑ i ∈ S₁, _ = ∑ _i ∈ S₁, (1 : K) :=
                      Finset.sum_congr rfl fun i hi ↦ by simp [hi]
                  _ = (l₁ : K) := by simp [l₁]
              have hs2 : ∑ i ∈ S₂, (if i ∈ S₁ then (1 : K) else
                  if i ∈ S₂ then -((Nat.floor (uadvBeta z)⁻¹ : ℕ) : K) else 0) = -(l₃ : K) := by
                calc ∑ i ∈ S₂, _ = ∑ _i ∈ S₂, -((Nat.floor (uadvBeta z)⁻¹ : ℕ) : K) :=
                      Finset.sum_congr rfl fun i hi ↦ by
                        have hnot1 : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi
                        simp [hi, hnot1]
                  _ = -(l₃ : K) := by simp [l₃, l₂]
              rw [hs1, hs2]; linarith
            · intro i _ hi
              simp only [Finset.mem_union, not_or] at hi
              simp [hi.1, hi.2]
          | bound p =>
            change urestrictedDual inst x z (Sum.inr (UAdvIneqCon.bound p)) v = 0
            rw [urestrictedDual_bound]
            have hp_pos : p ∈ uposYSet inst z := by
              have ht := mem_utightIneqSet_iff.mp (hW' hc)
              simp only [UAdvIneqCon.toCon, unboundedAdvDual_bound, unboundedAdvRhs_bound] at ht
              rw [mem_uposYSet_iff]; linarith
            have hp_F : p.2 ∈ F p.1 := (hF_def p.1 p.2).mpr (Finset.mem_filter.mpr ⟨hp_pos, hc⟩)
            simp [v, hp_pos, hp_F]
      have hfin_eq : Fintype.card (Fin inst.n ⊕ {c // c ∈ W'}) =
          Module.finrank K (Module.Dual K (UPosVar inst z → K)) := by
        rw [Subspace.dual_finrank_eq, Module.finrank_pi]
        simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Fintype.card_unit]
        exact hcard.symm
      have hspan_top : Submodule.span K (Set.range f) = ⊤ :=
        Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans hfin_eq)
      have hdual_zero : ∀ φ : Module.Dual K (UPosVar inst z → K), φ v = 0 := by
        intro φ
        have hmem_span : φ ∈ Submodule.span K (Set.range f) := by rw [hspan_top]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem_span
        · rintro _ ⟨e, rfl⟩; exact hv_ker e
        · simp
        · intro a b _ _ ha hb; simp [ha, hb]
        · intro c a _ ha; simp [ha]
      have h1 := hdual_zero (LinearMap.proj (Sum.inr ()))
      simp [v] at h1
    refine ⟨l₁, l₂, l₃, by omega, by omega, hsum_le_n, Nat.mul_le_mul_left l₂ hfl_le, hne_den, ?_⟩
    exact (eq_div_iff hne_den).mpr (by linarith)

/-- Case 2b of Lemma 4: `card ∈ W'`, one group `i₁` has 2 unfixed variables, one group `i₂` has
0 unfixed variables, and all remaining groups have 1 unfixed variable. Every positive `y_{ij}`
equals `β = 1 / |F i₂|` with `1 ≤ |F i₂| ≤ m_min`. -/
private theorem u_case2b {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {σ : ∀ i : Fin inst.n, Fin (inst.m i)} (hxσ : x = choiceToVec inst σ)
    {z : UnboundedAdvVar inst → K}
    (hz : z ∈ Set.extremePoints K (unboundedAdvPolyhedron inst x))
    {W' : Finset (UAdvIneqCon inst)} (hW' : W' ⊆ utightIneqSet inst x z)
    (hcard : (uposYSet inst z).card + 1 = inst.n + W'.card)
    (hli : LinearIndependent K
      (fun e : Fin inst.n ⊕ {c // c ∈ W'} ↦
        urestrictedDual inst x z (Sum.map id Subtype.val e)))
    (hcard_in : UAdvIneqCon.card ∈ W')
    (F U : ∀ i : Fin inst.n, Finset (Fin (inst.m i)))
    (hF_def : ∀ i j, j ∈ F i ↔ ⟨i, j⟩ ∈ ufixedYSet inst z W')
    (hU_def : ∀ i j, j ∈ U i ↔ ⟨i, j⟩ ∈ uposYSet inst z ∧ ⟨i, j⟩ ∉ ufixedYSet inst z W')
    (hfixed_eq_β : ∀ p, p ∈ ufixedYSet inst z W' → uadvY z p = uadvBeta z)
    (hU0_beta : ∀ i, (U i).card = 0 →
      1 ≤ (F i).card ∧ (F i).card ≤ inst.minGroupSize ∧ uadvBeta z = ((F i).card : K)⁻¹)
    (hU1_char : ∀ i, (U i).card = 1 →
      ∃ j₀ ∈ U i, uadvY z ⟨i, j₀⟩ + ((F i).card : K) * uadvBeta z = 1 ∧
        ∀ j, j ≠ j₀ → j ∉ F i → uadvY z ⟨i, j⟩ = 0)
    (i₁ i₂ : Fin inst.n)
    (hUi₁ : (U i₁).card = 2) (hUi₂ : (U i₂).card = 0)
    (hrest1 : ∀ i, i ≠ i₁ → i ≠ i₂ → (U i).card = 1) :
    (∀ p : ItemIdx inst, IsLemma4YVal (uadvBeta z) (uadvY z p)) ∧
      IsLemma4BetaVal inst.n inst.minGroupSize inst.r (uadvBeta z) := by
  classical
  have hβ : 0 < uadvBeta z := unbounded_vertex_beta_pos hz
  have hmem := mem_unboundedAdvPolyhedron_iff.mp hz.1
  obtain ⟨heq, _, hbound, hy0, _⟩ := hmem
  obtain ⟨hk_ge1, hk_le, hβ_eq⟩ := hU0_beta i₂ hUi₂
  set k : ℕ := (F i₂).card
  have hk_mul : (k : K) * uadvBeta z = 1 := by
    rw [hβ_eq, mul_inv_cancel₀ (by exact_mod_cast Nat.ne_of_gt hk_ge1)]
  have hother_y : ∀ i : Fin inst.n, i ≠ i₁ → ∀ j : Fin (inst.m i),
      uadvY z ⟨i, j⟩ = 0 ∨ uadvY z ⟨i, j⟩ = uadvBeta z := by
    intro i hi1 j
    by_cases hi2 : i = i₂
    · subst hi2
      by_cases hF : j ∈ F i
      · exact Or.inr (hfixed_eq_β ⟨i, j⟩ ((hF_def i j).mp hF))
      · left
        have hnotY : ⟨i, j⟩ ∉ uposYSet inst z := by
          intro hY
          have : j ∈ U i := (hU_def i j).mpr ⟨hY, fun hf ↦ hF ((hF_def i j).mpr hf)⟩
          rw [Finset.card_eq_zero.mp hUi₂] at this; exact Finset.notMem_empty j this
        exact le_antisymm (not_lt.mp (by rwa [mem_uposYSet_iff] at hnotY)) (hy0 ⟨i, j⟩)
    · obtain ⟨j₀, hj₀U, heq₀, hzero₀⟩ := hU1_char i (hrest1 i hi1 hi2)
      by_cases hj : j = j₀
      · subst hj
        right
        have hj0_pos : 0 < uadvY z ⟨i, j⟩ := mem_uposYSet_iff.mp ((hU_def i j).mp hj₀U).1
        have hM : uadvY z ⟨i, j⟩ = (((k : ℤ) - ((F i).card : ℤ) : ℤ) : K) * uadvBeta z := by
          push_cast; linarith
        exact int_mul_beta_eq_beta hβ hj0_pos (hbound ⟨i, j⟩) hM
      · by_cases hF : j ∈ F i
        · exact Or.inr (hfixed_eq_β ⟨i, j⟩ ((hF_def i j).mp hF))
        · exact Or.inl (hzero₀ j hj hF)
  obtain ⟨j₁, j₂, hj12, hU_pair⟩ := Finset.card_eq_two.mp hUi₁
  have hσ_in_U : σ i₁ ∈ U i₁ := by
    by_contra hnotU
    let f := fun e : Fin inst.n ⊕ {c // c ∈ W'} ↦
      urestrictedDual inst x z (Sum.map id Subtype.val e)
    have hj1Y : ⟨i₁, j₁⟩ ∈ uposYSet inst z :=
      ((hU_def i₁ j₁).mp (by simp [hU_pair])).1
    have hj2Y : ⟨i₁, j₂⟩ ∈ uposYSet inst z :=
      ((hU_def i₁ j₂).mp (by simp [hU_pair])).1
    let v : UPosVar inst z → K :=
      Pi.single (Sum.inl ⟨⟨i₁, j₁⟩, hj1Y⟩) 1 - Pi.single (Sum.inl ⟨⟨i₁, j₂⟩, hj2Y⟩) 1
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h1 := congrFun hv0 (Sum.inl ⟨⟨i₁, j₁⟩, hj1Y⟩)
      have hne_idx : (Sum.inl ⟨⟨i₁, j₁⟩, hj1Y⟩ : UPosVar inst z) ≠ Sum.inl ⟨⟨i₁, j₂⟩, hj2Y⟩ :=
        fun h ↦ hj12 (eq_of_heq (Sigma.mk.inj (Subtype.mk.inj (Sum.inl.inj h))).2)
      simp [v, Pi.single_eq_of_ne hne_idx] at h1
    have hv_ker : ∀ e : Fin inst.n ⊕ {c // c ∈ W'}, f e v = 0 := by
      intro e
      rcases e with i | ⟨c, hc⟩
      · change urestrictedDual inst x z (Sum.inl i) v = 0
        rw [urestrictedDual_eq]
        by_cases hi : i = i₁
        · subst hi
          rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset (Fin (inst.m i))))]
          · rw [Finset.sum_pair hj12]
            have hne_idx : (Sum.inl ⟨⟨i, j₁⟩, hj1Y⟩ : UPosVar inst z) ≠
                Sum.inl ⟨⟨i, j₂⟩, hj2Y⟩ :=
              fun h ↦ hj12 (eq_of_heq (Sigma.mk.inj (Subtype.mk.inj (Sum.inl.inj h))).2)
            simp [v, hj1Y, hj2Y, Pi.single_eq_of_ne hne_idx, Pi.single_eq_of_ne hne_idx.symm]
          · intro j _ hj
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            by_cases hY : ⟨i, j⟩ ∈ uposYSet inst z
            · simp only [hY, ↓reduceDIte, v, Pi.sub_apply]
              have h1 : (Sum.inl ⟨⟨i, j⟩, hY⟩ : UPosVar inst z) ≠ Sum.inl ⟨⟨i, j₁⟩, hj1Y⟩ :=
                fun h ↦ hj.1 (eq_of_heq (Sigma.mk.inj (Subtype.mk.inj (Sum.inl.inj h))).2)
              have h2 : (Sum.inl ⟨⟨i, j⟩, hY⟩ : UPosVar inst z) ≠ Sum.inl ⟨⟨i, j₂⟩, hj2Y⟩ :=
                fun h ↦ hj.2 (eq_of_heq (Sigma.mk.inj (Subtype.mk.inj (Sum.inl.inj h))).2)
              simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
            · simp [hY]
        · refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hY : ⟨i, j⟩ ∈ uposYSet inst z
          · simp only [hY, ↓reduceDIte, v, Pi.sub_apply]
            have h1 : (Sum.inl ⟨⟨i, j⟩, hY⟩ : UPosVar inst z) ≠ Sum.inl ⟨⟨i₁, j₁⟩, hj1Y⟩ :=
              fun h ↦ hi (congrArg Sigma.fst (Subtype.mk.inj (Sum.inl.inj h)))
            have h2 : (Sum.inl ⟨⟨i, j⟩, hY⟩ : UPosVar inst z) ≠ Sum.inl ⟨⟨i₁, j₂⟩, hj2Y⟩ :=
              fun h ↦ hi (congrArg Sigma.fst (Subtype.mk.inj (Sum.inl.inj h)))
            simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
          · simp [hY]
      · cases c with
        | card =>
          change urestrictedDual inst x z (Sum.inr UAdvIneqCon.card) v = 0
          rw [urestrictedDual_card, Fintype.sum_sigma]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [Finset.sum_eq_single (σ i)]
          · by_cases hY : ⟨i, σ i⟩ ∈ uposYSet inst z
            · simp only [hY, ↓reduceDIte, v, Pi.sub_apply]
              have h1 : (Sum.inl ⟨⟨i, σ i⟩, hY⟩ : UPosVar inst z) ≠ Sum.inl ⟨⟨i₁, j₁⟩, hj1Y⟩ := by
                intro h
                have hsg := Subtype.mk.inj (Sum.inl.inj h)
                have hi : i = i₁ := congrArg Sigma.fst hsg
                subst hi
                have hj : σ i = j₁ := eq_of_heq (Sigma.mk.inj hsg).2
                exact hnotU (by simp [hU_pair, hj])
              have h2 : (Sum.inl ⟨⟨i, σ i⟩, hY⟩ : UPosVar inst z) ≠ Sum.inl ⟨⟨i₁, j₂⟩, hj2Y⟩ := by
                intro h
                have hsg := Subtype.mk.inj (Sum.inl.inj h)
                have hi : i = i₁ := congrArg Sigma.fst hsg
                subst hi
                have hj : σ i = j₂ := eq_of_heq (Sigma.mk.inj hsg).2
                exact hnotU (by simp [hU_pair, hj])
              simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
            · simp [hY]
          · intro j _ hne; simp [hxσ, choiceToVec_apply, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        | bound p =>
          change urestrictedDual inst x z (Sum.inr (UAdvIneqCon.bound p)) v = 0
          rw [urestrictedDual_bound]
          have hvb : v (Sum.inr ()) = 0 := by simp [v]
          rw [hvb, zero_sub, neg_eq_zero]
          by_cases hY : p ∈ uposYSet inst z
          · simp only [hY, ↓reduceDIte, v, Pi.sub_apply]
            have hp_fix : p ∈ ufixedYSet inst z W' := Finset.mem_filter.mpr ⟨hY, hc⟩
            have h1 : (Sum.inl ⟨p, hY⟩ : UPosVar inst z) ≠ Sum.inl ⟨⟨i₁, j₁⟩, hj1Y⟩ := fun h ↦ by
              have hpEq : p = ⟨i₁, j₁⟩ := Subtype.mk.inj (Sum.inl.inj h)
              exact ((hU_def i₁ j₁).mp (by simp [hU_pair])).2 (hpEq ▸ hp_fix)
            have h2 : (Sum.inl ⟨p, hY⟩ : UPosVar inst z) ≠ Sum.inl ⟨⟨i₁, j₂⟩, hj2Y⟩ := fun h ↦ by
              have hpEq : p = ⟨i₁, j₂⟩ := Subtype.mk.inj (Sum.inl.inj h)
              exact ((hU_def i₁ j₂).mp (by simp [hU_pair])).2 (hpEq ▸ hp_fix)
            simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
          · simp [hY]
    have hfin_eq : Fintype.card (Fin inst.n ⊕ {c // c ∈ W'}) =
        Module.finrank K (Module.Dual K (UPosVar inst z → K)) := by
      rw [Subspace.dual_finrank_eq, Module.finrank_pi]
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Fintype.card_unit]
      exact hcard.symm
    have hspan_top : Submodule.span K (Set.range f) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans hfin_eq)
    have hdual_zero : ∀ φ : Module.Dual K (UPosVar inst z → K), φ v = 0 := by
      intro φ
      have hmem_span : φ ∈ Submodule.span K (Set.range f) := by rw [hspan_top]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem_span
      · rintro _ ⟨e, rfl⟩; exact hv_ker e
      · simp
      · intro a b _ _ ha hb; simp [ha, hb]
      · intro c a _ ha; simp [ha]
    apply hv_ne
    funext q
    exact hdual_zero (LinearMap.proj q)
  have hσ_cases : σ i₁ = j₁ ∨ σ i₁ = j₂ := by
    rw [hU_pair, Finset.mem_insert, Finset.mem_singleton] at hσ_in_U; exact hσ_in_U
  have hcard_tight : ∑ i : Fin inst.n, uadvY z ⟨i, σ i⟩ = (inst.r : K) := by
    have ht := mem_utightIneqSet_iff.mp (hW' hcard_in)
    simp only [UAdvIneqCon.toCon, unboundedAdvDual_card, unboundedAdvRhs_card] at ht
    have hov : ∑ p : ItemIdx inst, x p * uadvY z p = ∑ i : Fin inst.n, uadvY z ⟨i, σ i⟩ := by
      rw [← overlap_eq_sum, hxσ, overlap_choiceToVec]
    linarith
  let cOther := ((Finset.univ.erase i₁).filter (fun i ↦ uadvY z ⟨i, σ i⟩ = uadvBeta z)).card
  have hsum_other : ∑ i ∈ Finset.univ.erase i₁, uadvY z ⟨i, σ i⟩ = (cOther : K) * uadvBeta z := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i₁)
      (fun i ↦ uadvY z ⟨i, σ i⟩ = uadvBeta z)]
    have h0 : ∑ i ∈ (Finset.univ.erase i₁).filter (fun i ↦ ¬ uadvY z ⟨i, σ i⟩ = uadvBeta z),
        uadvY z ⟨i, σ i⟩ = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      obtain ⟨hi_er, hne⟩ := Finset.mem_filter.mp hi
      exact (hother_y i (Finset.mem_erase.mp hi_er).1 (σ i)).resolve_right hne
    rw [h0, add_zero]
    calc ∑ i ∈ (Finset.univ.erase i₁).filter (fun i ↦ uadvY z ⟨i, σ i⟩ = uadvBeta z),
            uadvY z ⟨i, σ i⟩
        = ∑ _i ∈ (Finset.univ.erase i₁).filter (fun i ↦ uadvY z ⟨i, σ i⟩ = uadvBeta z),
            uadvBeta z := Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ = (cOther : K) * uadvBeta z := by simp [cOther]
  have hy_σ_eq_β : uadvY z ⟨i₁, σ i₁⟩ = uadvBeta z := by
    have hsplit : uadvY z ⟨i₁, σ i₁⟩ + (cOther : K) * uadvBeta z = (inst.r : K) := by
      rw [← hsum_other]
      simpa only [Finset.add_sum_erase Finset.univ (fun i ↦ uadvY z ⟨i, σ i⟩) (Finset.mem_univ i₁)]
        using hcard_tight
    have hrk : (inst.r : K) = (inst.r : K) * (k : K) * uadvBeta z := by
      rw [mul_assoc, hk_mul, mul_one]
    have hM : uadvY z ⟨i₁, σ i₁⟩ =
        (((inst.r * k : ℤ) - (cOther : ℤ) : ℤ) : K) * uadvBeta z := by
      push_cast; rw [sub_mul]; linarith
    have hpos : 0 < uadvY z ⟨i₁, σ i₁⟩ := mem_uposYSet_iff.mp ((hU_def i₁ (σ i₁)).mp hσ_in_U).1
    exact int_mul_beta_eq_beta hβ hpos (hbound ⟨i₁, σ i₁⟩) hM
  have hsum_i1 : uadvY z ⟨i₁, j₁⟩ + uadvY z ⟨i₁, j₂⟩ + ((F i₁).card : K) * uadvBeta z = 1 := by
    have hdisj : Disjoint (U i₁) (F i₁) := by
      rw [Finset.disjoint_left]; intro j hjU hjF
      exact ((hU_def i₁ j).mp hjU).2 ((hF_def i₁ j).mp hjF)
    rw [← heq i₁, ← Finset.sum_subset (Finset.subset_univ (U i₁ ∪ F i₁)),
      Finset.sum_union hdisj, hU_pair, Finset.sum_pair hj12]
    · have hFsum : ∑ j ∈ F i₁, uadvY z ⟨i₁, j⟩ = ((F i₁).card : K) * uadvBeta z := by
        calc ∑ j ∈ F i₁, uadvY z ⟨i₁, j⟩ = ∑ _j ∈ F i₁, uadvBeta z :=
              Finset.sum_congr rfl fun j hj ↦ hfixed_eq_β ⟨i₁, j⟩ ((hF_def i₁ j).mp hj)
          _ = ((F i₁).card : K) * uadvBeta z := by simp
      rw [hFsum]
    · intro j _ hnot
      simp only [Finset.mem_union, not_or] at hnot
      have hnotY : ⟨i₁, j⟩ ∉ uposYSet inst z := fun hY ↦
        hnot.1 ((hU_def i₁ j).mpr ⟨hY, fun hf ↦ hnot.2 ((hF_def i₁ j).mpr hf)⟩)
      exact le_antisymm (not_lt.mp (by rwa [mem_uposYSet_iff] at hnotY)) (hy0 ⟨i₁, j⟩)
  have hj1_eq_β : uadvY z ⟨i₁, j₁⟩ = uadvBeta z := by
    rcases hσ_cases with h1 | h2
    · exact h1 ▸ hy_σ_eq_β
    · have hj2β : uadvY z ⟨i₁, j₂⟩ = uadvBeta z := h2 ▸ hy_σ_eq_β
      have hM : uadvY z ⟨i₁, j₁⟩ =
          (((k : ℤ) - ((F i₁).card + 1 : ℤ) : ℤ) : K) * uadvBeta z := by
        push_cast; linarith
      have hpos : 0 < uadvY z ⟨i₁, j₁⟩ :=
        mem_uposYSet_iff.mp ((hU_def i₁ j₁).mp (by simp [hU_pair])).1
      exact int_mul_beta_eq_beta hβ hpos (hbound ⟨i₁, j₁⟩) hM
  have hj2_eq_β : uadvY z ⟨i₁, j₂⟩ = uadvBeta z := by
    have hM : uadvY z ⟨i₁, j₂⟩ =
        (((k : ℤ) - ((F i₁).card + 1 : ℤ) : ℤ) : K) * uadvBeta z := by
      push_cast; linarith
    have hpos : 0 < uadvY z ⟨i₁, j₂⟩ :=
      mem_uposYSet_iff.mp ((hU_def i₁ j₂).mp (by simp [hU_pair])).1
    exact int_mul_beta_eq_beta hβ hpos (hbound ⟨i₁, j₂⟩) hM
  refine ⟨fun ⟨i, j⟩ ↦ ?_, Or.inl (Or.inr ⟨k, hk_ge1, hk_le, hβ_eq⟩)⟩
  by_cases hi1 : i = i₁
  · subst hi1
    by_cases h1 : j = j₁
    · exact Or.inr (Or.inl (h1 ▸ hj1_eq_β))
    · by_cases h2 : j = j₂
      · exact Or.inr (Or.inl (h2 ▸ hj2_eq_β))
      · by_cases hF : j ∈ F i
        · exact Or.inr (Or.inl (hfixed_eq_β ⟨i, j⟩ ((hF_def i j).mp hF)))
        · left
          have hnotU : j ∉ U i := by simp [hU_pair, h1, h2]
          have hnotY : ⟨i, j⟩ ∉ uposYSet inst z := fun hY ↦
            hnotU ((hU_def i j).mpr ⟨hY, fun hf ↦ hF ((hF_def i j).mpr hf)⟩)
          exact le_antisymm (not_lt.mp (by rwa [mem_uposYSet_iff] at hnotY)) (hy0 ⟨i, j⟩)
  · rcases hother_y i hi1 j with h0 | hB
    · exact Or.inl h0
    · exact Or.inr (Or.inl hB)

/-- **Lemma 4 (`main.tex:478--562`)**: Every vertex `(y, β)` of the unbounded
adversarial LP (Eqs. (50)–(55)) satisfies:
1. `y_{ij} ∈ {0, β, 1 - ⌊β⁻¹⌋₊ β}`, and
2. `β ∈ {0, 1, 1/2, ..., 1/m_min}` or `β = (r - l₂) / (l₁ - l₃)` with `l₁, l₂ ≤ n`,
   `l₁ + l₂ ≤ n`, `l₃ ≤ l₂ * m_min`. -/
theorem lemma_unbounded_vertex_characterization {inst : RRRSInstance K} {x : ItemIdx inst → K}
    (hx : x ∈ firstStageSet inst) {z : UnboundedAdvVar inst → K}
    (hz : z ∈ Set.extremePoints K (unboundedAdvPolyhedron inst x)) :
    (∀ p : ItemIdx inst, IsLemma4YVal (uadvBeta z) (uadvY z p)) ∧
      IsLemma4BetaVal inst.n inst.minGroupSize inst.r (uadvBeta z) := by
  classical
  obtain ⟨σ, hxσ, _⟩ := existsUnique_choice_of_mem_firstStageSet hx
  have hβ_bounds := unbounded_vertex_beta_bounds hz
  have hβ : 0 < uadvBeta z := unbounded_vertex_beta_pos hz
  have hmem := mem_unboundedAdvPolyhedron_iff.mp hz.1
  obtain ⟨heq, _, hbound, hy0, _⟩ := hmem
  obtain ⟨W', hW', hcard, hli⟩ := unbounded_lemma_rank hz
  let F : ∀ i : Fin inst.n, Finset (Fin (inst.m i)) := fun i ↦
    Finset.univ.filter (fun j ↦ ⟨i, j⟩ ∈ ufixedYSet inst z W')
  let U : ∀ i : Fin inst.n, Finset (Fin (inst.m i)) := fun i ↦
    Finset.univ.filter (fun j ↦ ⟨i, j⟩ ∈ uposYSet inst z ∧ ⟨i, j⟩ ∉ ufixedYSet inst z W')
  have hF_def : ∀ i j, j ∈ F i ↔ ⟨i, j⟩ ∈ ufixedYSet inst z W' := fun i j ↦ by simp [F]
  have hU_def : ∀ i j, j ∈ U i ↔ ⟨i, j⟩ ∈ uposYSet inst z ∧ ⟨i, j⟩ ∉ ufixedYSet inst z W' :=
    fun i j ↦ by simp [U]
  have hfixed_eq_β : ∀ p, p ∈ ufixedYSet inst z W' → uadvY z p = uadvBeta z := fun p hp ↦ by
    have hbp : UAdvIneqCon.bound p ∈ W' := (Finset.mem_filter.mp hp).2
    have ht := mem_utightIneqSet_iff.mp (hW' hbp)
    simp only [UAdvIneqCon.toCon, unboundedAdvDual_bound, unboundedAdvRhs_bound] at ht
    linarith
  have hU0_beta : ∀ i, (U i).card = 0 →
      1 ≤ (F i).card ∧ (F i).card ≤ inst.minGroupSize ∧ uadvBeta z = ((F i).card : K)⁻¹ := by
    intro i hU0
    have hsumF : ((F i).card : K) * uadvBeta z = 1 := by
      rw [← heq i, ← Finset.sum_subset (Finset.subset_univ (F i))]
      · calc ((F i).card : K) * uadvBeta z = ∑ _j ∈ F i, uadvBeta z := by simp
          _ = ∑ j ∈ F i, uadvY z ⟨i, j⟩ :=
              Finset.sum_congr rfl fun j hj ↦ (hfixed_eq_β ⟨i, j⟩ ((hF_def i j).mp hj)).symm
      · intro j _ hj
        have hnotY : ⟨i, j⟩ ∉ uposYSet inst z := fun hY ↦ by
          have : j ∈ U i := (hU_def i j).mpr ⟨hY, fun hf ↦ hj ((hF_def i j).mpr hf)⟩
          rw [Finset.card_eq_zero.mp hU0] at this; exact Finset.notMem_empty j this
        exact le_antisymm (not_lt.mp (by rwa [mem_uposYSet_iff] at hnotY)) (hy0 ⟨i, j⟩)
    have hFpos : 1 ≤ (F i).card := by
      by_contra h0
      have h0' : (F i).card = 0 := by omega
      simp [h0'] at hsumF
    have hβ_eq : uadvBeta z = ((F i).card : K)⁻¹ := by
      have hne : ((F i).card : K) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hFpos
      exact eq_inv_of_mul_eq_one_right (by linarith)
    have hFle : (F i).card ≤ inst.minGroupSize := by
      have hm_pos : (0 : K) < (inst.minGroupSize : K) := by
        exact_mod_cast inst.minGroupSize_pos
      have hle_inv : (uadvBeta z)⁻¹ ≤ (inst.minGroupSize : K) := by
        rw [inv_le_iff_one_le_mul₀' hβ]
        have := (inv_le_iff_one_le_mul₀ hm_pos).mp hβ_bounds.1
        linarith
      rw [hβ_eq, inv_inv] at hle_inv
      exact_mod_cast hle_inv
    exact ⟨hFpos, hFle, hβ_eq⟩
  have hU1_char : ∀ i, (U i).card = 1 →
      ∃ j₀ ∈ U i, uadvY z ⟨i, j₀⟩ + ((F i).card : K) * uadvBeta z = 1 ∧
        ∀ j, j ≠ j₀ → j ∉ F i → uadvY z ⟨i, j⟩ = 0 := by
    intro i hU1
    obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hU1
    have hj₀U : j₀ ∈ U i := by simp [hj₀_eq]
    have hj₀_notF : j₀ ∉ F i := fun hf ↦
      ((hU_def i j₀).mp hj₀U).2 ((hF_def i j₀).mp hf)
    have hzero : ∀ j, j ≠ j₀ → j ∉ F i → uadvY z ⟨i, j⟩ = 0 := fun j hne hnotF ↦ by
      have hnotY : ⟨i, j⟩ ∉ uposYSet inst z := fun hY ↦ by
        have hmemU : j ∈ U i := (hU_def i j).mpr ⟨hY, fun hf ↦ hnotF ((hF_def i j).mpr hf)⟩
        rw [hj₀_eq, Finset.mem_singleton] at hmemU; exact hne hmemU
      exact le_antisymm (not_lt.mp (by rwa [mem_uposYSet_iff] at hnotY)) (hy0 ⟨i, j⟩)
    refine ⟨j₀, hj₀U, ?_, hzero⟩
    rw [← heq i, ← Finset.sum_subset (Finset.subset_univ (insert j₀ (F i))),
      Finset.sum_insert hj₀_notF]
    · congr 1
      calc ((F i).card : K) * uadvBeta z = ∑ _j ∈ F i, uadvBeta z := by simp
        _ = ∑ j ∈ F i, uadvY z ⟨i, j⟩ :=
            Finset.sum_congr rfl fun j hj ↦ (hfixed_eq_β ⟨i, j⟩ ((hF_def i j).mp hj)).symm
    · intro j _ hj
      simp only [Finset.mem_insert, not_or] at hj
      exact hzero j hj.1 hj.2
  have hU_at_most_one_zero : ∀ i₁ i₂ : Fin inst.n, (U i₁).card = 0 → (U i₂).card = 0 → i₁ = i₂ := by
    intro i₁ i₂ h1 h2
    refine uobs_at_most_one_all_fixed hz hli (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · by_contra hnot
      have : j ∈ U i₁ := (hU_def i₁ j).mpr ⟨hj, hnot⟩
      rw [Finset.card_eq_zero.mp h1] at this; exact Finset.notMem_empty j this
    · by_contra hnot
      have : j ∈ U i₂ := (hU_def i₂ j).mpr ⟨hj, hnot⟩
      rw [Finset.card_eq_zero.mp h2] at this; exact Finset.notMem_empty j this
  have hcard_split : (uposYSet inst z).card =
      (ufixedYSet inst z W').card + ∑ i : Fin inst.n, (U i).card := by
    have hdisj : Disjoint (ufixedYSet inst z W')
        ((uposYSet inst z).filter (fun p ↦ p ∉ ufixedYSet inst z W')) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_filter.mp h2).2 h1
    have hunion : uposYSet inst z =
        ufixedYSet inst z W' ∪ (uposYSet inst z).filter (fun p ↦ p ∉ ufixedYSet inst z W') := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, ufixedYSet]
      constructor
      · intro hp; by_cases h : UAdvIneqCon.bound p ∈ W'
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, fun h' ↦ h h'.2⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hUsum : ((uposYSet inst z).filter (fun p ↦ p ∉ ufixedYSet inst z W')).card =
        ∑ i : Fin inst.n, (U i).card := by
      have heq_f : (uposYSet inst z).filter (fun p ↦ p ∉ ufixedYSet inst z W') =
          Finset.univ.filter (fun p ↦ p ∈ uposYSet inst z ∧ p ∉ ufixedYSet inst z W') := by
        ext p; simp
      rw [heq_f, Finset.card_filter, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [U]
      rw [Finset.card_filter]
    rw [← hUsum, ← Finset.card_union_of_disjoint hdisj, ← hunion]
  have hbound_card : (W'.filter (fun c ↦ c ≠ UAdvIneqCon.card)).card =
      (ufixedYSet inst z W').card := by
    refine Finset.card_bij (fun c _ ↦ match c with
      | UAdvIneqCon.card => ⟨⟨0, inst.hn⟩, ⟨0, inst.hm _⟩⟩
      | UAdvIneqCon.bound p => p) ?_ ?_ ?_
    · intro c hc
      obtain ⟨hcW, hne⟩ := Finset.mem_filter.mp hc
      cases c with
      | card => exact absurd rfl hne
      | bound p =>
        have ht := mem_utightIneqSet_iff.mp (hW' hcW)
        simp only [UAdvIneqCon.toCon, unboundedAdvDual_bound, unboundedAdvRhs_bound] at ht
        exact Finset.mem_filter.mpr ⟨mem_uposYSet_iff.mpr (by linarith), hcW⟩
    · intro c1 hc1 c2 hc2 heq
      cases c1 with
      | card => exact absurd rfl (Finset.mem_filter.mp hc1).2
      | bound p1 =>
        cases c2 with
        | card => exact absurd rfl (Finset.mem_filter.mp hc2).2
        | bound p2 => exact congrArg UAdvIneqCon.bound heq
    · intro p hp
      obtain ⟨_, hpW⟩ := Finset.mem_filter.mp hp
      exact ⟨UAdvIneqCon.bound p, Finset.mem_filter.mpr ⟨hpW, by simp⟩, rfl⟩
  by_cases hcard_in : UAdvIneqCon.card ∈ W'
  · have hW_eq : W'.card = 1 + (ufixedYSet inst z W').card := by
      have hf : W'.filter (fun c ↦ c ≠ UAdvIneqCon.card) = W'.erase UAdvIneqCon.card := by
        ext c; simp [and_comm]
      rw [hf] at hbound_card
      have := Finset.card_erase_add_one hcard_in
      omega
    have hU_total : ∑ i : Fin inst.n, (U i).card = inst.n := by omega
    rcases fin_sum_eq_n_cases (fun i ↦ (U i).card) hU_total hU_at_most_one_zero with
      hU_all1 | ⟨i₁, i₂, _, hUi₁, hUi₂, hrest1⟩
    · exact u_case2a hxσ hz hW' hcard hli hcard_in F U hF_def hU_def hfixed_eq_β hU1_char hU_all1
    · exact u_case2b hxσ hz hW' hcard hli hcard_in F U hF_def hU_def hfixed_eq_β hU0_beta hU1_char
        i₁ i₂ hUi₁ hUi₂ hrest1
  · have hW_eq : W'.card = (ufixedYSet inst z W').card := by
      have hf : W'.filter (fun c ↦ c ≠ UAdvIneqCon.card) = W' :=
        Finset.filter_true_of_mem fun c hc heq ↦ hcard_in (heq ▸ hc)
      rw [hf] at hbound_card
      exact hbound_card
    have hU_total : ∑ i : Fin inst.n, (U i).card = inst.n - 1 := by omega
    obtain ⟨i', hi'0, hrest1⟩ :=
      fin_sum_eq_sub_one inst.hn (fun i ↦ (U i).card) hU_total hU_at_most_one_zero
    obtain ⟨hFi'_ge1, hFi'_le, hβ_eq⟩ := hU0_beta i' hi'0
    refine ⟨fun ⟨i, j⟩ ↦ ?_, Or.inl (Or.inr ⟨(F i').card, hFi'_ge1, hFi'_le, hβ_eq⟩)⟩
    by_cases hi : i = i'
    · subst hi
      by_cases hF : j ∈ F i
      · exact Or.inr (Or.inl (hfixed_eq_β ⟨i, j⟩ ((hF_def i j).mp hF)))
      · left
        have hnotY : ⟨i, j⟩ ∉ uposYSet inst z := fun hY ↦ by
          have : j ∈ U i := (hU_def i j).mpr ⟨hY, fun hf ↦ hF ((hF_def i j).mpr hf)⟩
          rw [Finset.card_eq_zero.mp hi'0] at this; exact Finset.notMem_empty j this
        exact le_antisymm (not_lt.mp (by rwa [mem_uposYSet_iff] at hnotY)) (hy0 ⟨i, j⟩)
    · obtain ⟨j₀, hj₀U, heq₀, hzero₀⟩ := hU1_char i (hrest1 i hi)
      by_cases hj : j = j₀
      · subst hj
        have hj0_pos : 0 < uadvY z ⟨i, j⟩ := mem_uposYSet_iff.mp ((hU_def i j).mp hj₀U).1
        rcases unfixed_y_char hβ hj0_pos (hbound ⟨i, j⟩) heq₀ with ⟨_, hyβ⟩ | ⟨_, hyf⟩
        · exact Or.inr (Or.inl hyβ)
        · exact Or.inr (Or.inr hyf)
      · by_cases hF : j ∈ F i
        · exact Or.inr (Or.inl (hfixed_eq_β ⟨i, j⟩ ((hF_def i j).mp hF)))
        · exact Or.inl (hzero₀ j hj hF)

end Lemma4

section UnboundedBetaCandidates

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Explicit `O(n^2 m_min)` candidate list `B_u` of values for `β ∈ [1 / m_min, 1]` from Lemma 4
(Eq. (57), `main.tex:566--569`). -/
def unboundedBetaCandidates (n mMin r : ℕ) : List K :=
  let recips : List K :=
    (List.range mMin).map (fun k : ℕ ↦ ((k + 1 : ℕ) : K)⁻¹)
  let dens : List ℤ :=
    (List.range (n * (mMin + 1) + 1)).map (fun t : ℕ ↦ (t : ℤ) - ((n * mMin : ℕ) : ℤ))
  let fracs : List K :=
    (List.range (n + 1)).flatMap fun l₂ : ℕ ↦
      dens.filterMap fun d : ℤ ↦
        if d = 0 then none
        else
          let q : K := ((r : K) - (l₂ : K)) / (d : K)
          if (mMin : K)⁻¹ ≤ q ∧ q ≤ 1 then some q else none
  recips ++ fracs

omit [IsStrictOrderedRing K] in
/-- Membership characterization for `unboundedBetaCandidates`. -/
theorem mem_unboundedBetaCandidates_iff {n mMin r : ℕ} {β : K} :
    β ∈ unboundedBetaCandidates n mMin r ↔
      (∃ k < mMin, β = ((k + 1 : ℕ) : K)⁻¹) ∨
      ∃ l₂ < n + 1, ∃ t < n * (mMin + 1) + 1,
        let d : ℤ := (t : ℤ) - ((n * mMin : ℕ) : ℤ)
        d ≠ 0 ∧ β = ((r : K) - (l₂ : K)) / (d : K) ∧ (mMin : K)⁻¹ ≤ β ∧ β ≤ 1 := by
  unfold unboundedBetaCandidates
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_filterMap]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨l₂, hl₂, d, ⟨t, ht, rfl⟩, hd⟩)
    · exact Or.inl ⟨k, hk, rfl⟩
    · split_ifs at hd with h0 h01
      cases hd
      exact Or.inr ⟨l₂, hl₂, t, ht, h0, rfl, h01.1, h01.2⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨l₂, hl₂, t, ht, hd0, rfl, hlow, h1⟩)
    · exact Or.inl ⟨k, hk, rfl⟩
    · refine Or.inr ⟨l₂, hl₂, (t : ℤ) - ((n * mMin : ℕ) : ℤ), ⟨t, ht, rfl⟩, ?_⟩
      split_ifs with h0 h01
      · exact False.elim (hd0 h0)
      · rfl
      · exact False.elim (h01 ⟨hlow, h1⟩)

/-- Every element of `unboundedBetaCandidates n mMin r` satisfies `1 / mMin ≤ β ≤ 1` (and hence
`0 < β ≤ 1` whenever `1 ≤ mMin`). -/
theorem mem_unboundedBetaCandidates_bounds {n mMin r : ℕ} {β : K}
    (hβ : β ∈ unboundedBetaCandidates n mMin r) :
    (mMin : K)⁻¹ ≤ β ∧ β ≤ 1 := by
  simp only [unboundedBetaCandidates, List.mem_append, List.mem_map, List.mem_range,
    List.mem_flatMap, List.mem_filterMap] at hβ
  rcases hβ with ⟨k, hk, rfl⟩ | ⟨l₂, _, d, _, hd⟩
  · have hk1 : (1 : K) ≤ ((k + 1 : ℕ) : K) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hpos : (0 : K) < ((k + 1 : ℕ) : K) := by linarith
    have hle : ((k + 1 : ℕ) : K) ≤ (mMin : K) := by exact_mod_cast hk
    refine ⟨inv_anti₀ hpos hle, inv_le_one_of_one_le₀ hk1⟩
  · split_ifs at hd with h0 h01
    cases hd
    exact h01

omit [IsStrictOrderedRing K] in
/-- Cardinality bound `|B_u| ≤ m_min + (n + 1) * (n * (m_min + 1) + 1) = O(n^2 m_min)`
(`main.tex:568`). -/
theorem unboundedBetaCandidates_length_le (n mMin r : ℕ) :
    (unboundedBetaCandidates (K := K) n mMin r).length ≤
      mMin + (n + 1) * (n * (mMin + 1) + 1) := by
  simp only [unboundedBetaCandidates, List.length_append, List.length_map, List.length_range]
  refine Nat.add_le_add_left ?_ mMin
  rw [List.length_flatMap]
  calc ((List.range (n + 1)).map fun l₂ : ℕ ↦ _).sum
      ≤ ((List.range (n + 1)).map fun _ ↦ n * (mMin + 1) + 1).sum := by
        apply List.sum_le_sum
        intro l₂ _
        exact (List.length_filterMap_le _ _).trans (by simp)
    _ = (n + 1) * (n * (mMin + 1) + 1) := by simp

/-- Every `β ∈ [1 / mMin, 1]` satisfying `IsLemma4BetaVal n mMin r β` (with `1 ≤ mMin`) belongs
to `unboundedBetaCandidates n mMin r`. -/
theorem mem_unboundedBetaCandidates_of_isLemma4BetaVal {n mMin r : ℕ} (hm : 1 ≤ mMin) {β : K}
    (hbounds : (mMin : K)⁻¹ ≤ β ∧ β ≤ 1) (hβ : IsLemma4BetaVal n mMin r β) :
    β ∈ unboundedBetaCandidates n mMin r := by
  simp only [unboundedBetaCandidates, List.mem_append, List.mem_map, List.mem_range,
    List.mem_flatMap, List.mem_filterMap]
  rcases hβ with (rfl | ⟨k, hk1, hkm, rfl⟩) | ⟨l₁, l₂, l₃, hl1, hl2, _, hl3, hne, rfl⟩
  · exfalso
    have hpos : (0 : K) < (mMin : K)⁻¹ := inv_pos.mpr (by exact_mod_cast hm)
    linarith [hbounds.1]
  · exact Or.inl ⟨k - 1, by omega, by simp [Nat.sub_add_cancel hk1]⟩
  · right
    refine ⟨l₂, by omega, (l₁ : ℤ) - (l₃ : ℤ), ?_, ?_⟩
    · have hl3_le : l₃ ≤ n * mMin := hl3.trans (Nat.mul_le_mul_right _ hl2)
      let t : ℕ := l₁ + n * mMin - l₃
      refine ⟨t, ?_, ?_⟩
      · have hle : n * mMin + n = n * (mMin + 1) := by ring
        dsimp only [t]; omega
      · dsimp only [t]; omega
    · have hd_ne : ((l₁ : ℤ) - (l₃ : ℤ)) ≠ 0 := by
        intro h0
        apply hne
        have : (((l₁ : ℤ) - (l₃ : ℤ) : ℤ) : K) = 0 := by exact_mod_cast h0
        simpa using this
      have hcast : (((l₁ : ℤ) - (l₃ : ℤ) : ℤ) : K) = (l₁ : K) - (l₃ : K) := by push_cast; rfl
      simp only [hd_ne, ↓reduceIte, hcast, hbounds.1, hbounds.2, and_self]

/-- For every vertex solution `z` of the unbounded adversarial LP (Eqs. (50)–(55)),
its `β`-coordinate lies in `unboundedBetaCandidates inst.n inst.minGroupSize inst.r`. -/
theorem unbounded_vertex_beta_mem_candidates [FloorSemiring K] {inst : RRRSInstance K}
    {x : ItemIdx inst → K} (hx : x ∈ firstStageSet inst) {z : UnboundedAdvVar inst → K}
    (hz : z ∈ Set.extremePoints K (unboundedAdvPolyhedron inst x)) :
    uadvBeta z ∈ unboundedBetaCandidates inst.n inst.minGroupSize inst.r :=
  mem_unboundedBetaCandidates_of_isLemma4BetaVal inst.minGroupSize_pos
    (unbounded_vertex_beta_bounds hz) (lemma_unbounded_vertex_characterization hx hz).2

end UnboundedBetaCandidates

end Papers.arxiv_2608_15836
