module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Xu, "Affine Subspace Statistics in
   the Hypercube", arXiv:2604.13402 (v1), https://arxiv.org/abs/2604.13402v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13402.Prelims

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd Intersection Statistics and One-Point Continuity Bounds in the Hypercube

This module formalizes the odd-intersection upper bound for affine $d$-flats, the contrasting
axis-aligned subcube parity example, the strict positivity of $\lambda^*(d, s)$, the one-point
ratio bounds, and the resulting lower bounds for $s \pm 1$ from Zixuan Xu's
*Affine Subspace Statistics in the Hypercube* (`arXiv:2604.13402v1`).

## Main declarations

- `oddFlatStat`, `oddFlatStat_le`, `prob_affFinset_card_inter_odd_le`, `flatStat_odd_le`,
  `flatLimit_le_half_of_odd`: double-counting bound showing that at most
  $1/2 + 1 / (2(2^{n-d+1} - 1))$ of affine $d$-flats meet any subset $A \subseteq \mathbb{F}_2^n$
  in an odd number of points, yielding $\lambda^*(d, s) \le 1/2$ for all $d \ge 1$ and odd $s$.
- `symmDegSet`, `symmDegSet_def`, `mem_symmDegSet`, `odd_card_inter_subcubeToF2_symmDegSet`,
  `subcubeStat_odd_symmDegSet_eq_one`: the zero-set of the elementary symmetric degree-$d$
  polynomial over $\mathbb{F}_2$ meets every $d$-dimensional axis-aligned subcube in an odd
  number of points.
- `flatLimit_pos`, `one_sub_inv_pow_mul_flatStat_le`, `one_sub_inv_pow_mul_flatLimit_le`,
  `flatLimit_div_pred_le`, `one_sub_inv_pow_mul_flatLimit_le_succ`, `flatLimit_div_succ_le`:
  strict positivity of $\lambda^*(d, s)$ for $0 \le s \le 2^d$, finite Bernoulli deletion
  averaging, and the one-point continuity bounds
  $\lambda^*(d, s) / \lambda^*(d, s \pm 1) \le e$.
- `flatLimit_add_one_ge_exp_inv_mul`, `flatLimit_sub_one_ge_exp_inv_mul`,
  `flatLimit_add_one_and_sub_one_ge_exp_inv_mul`, `exp_inv_mul_one_sub_two_pow_gt_of_ge_three`,
  `flatLimit_add_one_and_sub_one_gt_of_ge_three`: lower bounds
  $\lambda^*(d, s \pm 1) \ge e^{-1}(1 - 2^{-k})$ for $s = j \cdot 2^k$ with $j$ odd and $k \ge 1$,
  and strict numerical improvement over $0.2887$ when $k \ge 3$.

## Source correspondence

- Zixuan Xu, *Affine Subspace Statistics in the Hypercube*, `arXiv:2604.13402v1`:
  - Introduction and Section on odd $s$: odd-intersection fraction bound on `affFinset n d`,
    $\lambda^*(d, s) \le 1/2$ for odd $s$, and the elementary symmetric degree-$d$ polynomial
    construction on axis-aligned $d$-subcubes.
  - Introduction and Section on odd $s$: one-point ratio bounds between neighboring values
    $s$ and $s \pm 1$, the $e^{-1}(1 - 2^{-k})$ lower bound for $s \pm 1$, and the $k \ge 3$
    comparison exceeding $0.2887$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_13402

open Filter
open scoped Topology BigOperators

section OddIntersectionStatistics

private lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma neg_eq_self_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    -x = x := by
  calc -x = (-1 : ZMod 2) • x := (neg_one_smul (ZMod 2) x).symm
    _ = (1 : ZMod 2) • x := by rw [show (-1 : ZMod 2) = 1 by decide]
    _ = x := one_smul (ZMod 2) x

private lemma add_self_eq_zero_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul _ _ _).symm
    _ = (0 : ZMod 2) • x := by rw [show (1 : ZMod 2) + 1 = 0 by decide]
    _ = 0 := zero_smul _ _

private def twoPointAff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (q₁ q₂ : V) :
    AffineSubspace (ZMod 2) V where
  carrier := ({q₁, q₂} : Set V)
  smul_vsub_vadd_mem' c a b d ha hb hd := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simpa using hd
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, vsub_eq_sub,
        vadd_eq_add, one_smul] at ha hb hd ⊢
      have h1 : ∀ u v : V, u - v + u = v := fun u v ↦ by
        rw [sub_eq_add_neg, neg_eq_self_zmod2, add_comm u v, add_assoc,
          add_self_eq_zero_zmod2, add_zero]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;>
        simp [h1]

private lemma coe_affineSpan_pair_finset {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {P : Finset V} (hP : P.card = 2) :
    (affineSpan (ZMod 2) (P : Set V) : Set V) = (P : Set V) := by
  classical
  obtain ⟨q₁, q₂, _, hPeq⟩ := Finset.card_eq_two.mp hP
  rw [hPeq]
  refine Set.Subset.antisymm ?_ (subset_affineSpan (ZMod 2) _)
  have hle : affineSpan (ZMod 2) (({q₁, q₂} : Finset V) : Set V) ≤ twoPointAff q₁ q₂ :=
    affineSpan_le.mpr fun x hx ↦ by
      change x ∈ ({q₁, q₂} : Set V)
      simpa using hx
  intro x hx
  have hx' : x ∈ ({q₁, q₂} : Set V) := hle hx
  simpa using hx'

private lemma finrank_map_mkQ_of_le {n : ℕ} (U W : Submodule (ZMod 2) (F2Vec n)) (hUW : U ≤ W) :
    Module.finrank (ZMod 2) (W.map U.mkQ) + Module.finrank (ZMod 2) U =
      Module.finrank (ZMod 2) W := by
  let f : W →ₗ[ZMod 2] (F2Vec n ⧸ U) := U.mkQ.domRestrict W
  have hrange : LinearMap.range f ≃ₗ[ZMod 2] W.map U.mkQ :=
    LinearEquiv.ofEq (LinearMap.range f) (W.map U.mkQ) (by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map, Subtype.exists, f,
        LinearMap.domRestrict_apply]
      exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩)
  have hker : LinearMap.ker f ≃ₗ[ZMod 2] U :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1, by
        have hx' : U.mkQ x.1 = 0 := by simpa [f, LinearMap.mem_ker] using hx
        exact (Submodule.mkQ_apply U x.1 ▸ Submodule.Quotient.mk_eq_zero U).mp hx'⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hUW hx⟩, by
        simpa [f, LinearMap.mem_ker, Submodule.mkQ_apply] using
          (Submodule.Quotient.mk_eq_zero U).mpr hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rwa [hrange.finrank_eq, hker.finrank_eq] at hrk

private lemma finrank_comap_mkQ {n : ℕ} (U : Submodule (ZMod 2) (F2Vec n))
    (D : Submodule (ZMod 2) (F2Vec n ⧸ U)) :
    Module.finrank (ZMod 2) D + Module.finrank (ZMod 2) U =
      Module.finrank (ZMod 2) (D.comap U.mkQ) := by
  have hUW : U ≤ D.comap U.mkQ := by
    intro u hu
    rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hu]
    exact D.zero_mem
  have hmap : (D.comap U.mkQ).map U.mkQ = D :=
    Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective U) D
  have h := finrank_map_mkQ_of_le U (D.comap U.mkQ) hUW
  rwa [hmap] at h

private lemma card_grFinset_le_direction {n d : ℕ}
    {F : AffineSubspace (ZMod 2) (F2Vec n)} (hF : F ∈ affFinset n d)
    [DecidablePred (fun U : Submodule (ZMod 2) (F2Vec n) ↦ U ≤ F.direction)] :
    ((grFinset n (d - 1)).filter (fun U ↦ U ≤ F.direction)).card = qBinom 2 d (d - 1) := by
  classical
  have hdimF : Module.finrank (ZMod 2) F.direction = d := (mem_affFinset.mp hF).2
  have hfilter :
      (grFinset n (d - 1)).filter (fun U ↦ U ≤ F.direction) =
        Finset.univ.filter (fun U : Submodule (ZMod 2) (F2Vec n) ↦
          U ≤ F.direction ∧ Module.finrank (ZMod 2) U = d - 1) := by
    ext U
    simp only [Finset.mem_filter, mem_grFinset, Finset.mem_univ, true_and, and_comm]
  rw [hfilter, Finset.filter_congr_decidable,
    Submodule.card_le_and_finrank_eq F.direction (d - 1), ZMod.card, hdimF]

private lemma direction_comap_mkQ {n : ℕ} (U : Submodule (ZMod 2) (F2Vec n))
    {Q' : AffineSubspace (ZMod 2) (F2Vec n ⧸ U)} (hQ' : (Q' : Set (F2Vec n ⧸ U)).Nonempty) :
    (Q'.comap U.mkQ.toAffineMap).direction = Q'.direction.comap U.mkQ := by
  obtain ⟨q₀, hq₀⟩ := hQ'
  obtain ⟨x₀, hx₀⟩ := Submodule.mkQ_surjective U q₀
  have hx₀' : x₀ ∈ Q'.comap U.mkQ.toAffineMap := by
    rw [AffineSubspace.mem_comap]
    simpa [hx₀] using hq₀
  ext v
  rw [← AffineSubspace.vadd_mem_iff_mem_direction v hx₀', AffineSubspace.mem_comap,
    LinearMap.coe_toAffineMap, vadd_eq_add, map_add, hx₀,
    ← vadd_eq_add, AffineSubspace.vadd_mem_iff_mem_direction _ hq₀, Submodule.mem_comap]

private lemma card_fiber_cosets_affFinset {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n)
    (A : Finset (F2Vec n)) {U : Submodule (ZMod 2) (F2Vec n)} (hU : U ∈ grFinset n (d - 1))
    [∀ q : F2Vec n ⧸ U, DecidablePred (fun x : F2Vec n ↦ U.mkQ x = q)]
    [∀ F : AffineSubspace (ZMod 2) (F2Vec n), DecidablePred (· ∈ F)]
    [DecidablePred (fun F : AffineSubspace (ZMod 2) (F2Vec n) ↦ U ≤ F.direction)]
    [DecidablePred (fun F : AffineSubspace (ZMod 2) (F2Vec n) ↦
      U ≤ F.direction ∧ Odd (A.filter (· ∈ F)).card)] :
    ((affFinset n d).filter (fun F ↦ U ≤ F.direction)).card = (2 ^ (n - d + 1)).choose 2 ∧
      ((affFinset n d).filter (fun F ↦ U ≤ F.direction ∧ Odd (A.filter (· ∈ F)).card)).card =
        ((Finset.univ : Finset (F2Vec n ⧸ U)).filter
          (fun q ↦ Odd (A.filter (fun x ↦ U.mkQ x = q)).card)).card *
          (2 ^ (n - d + 1) - ((Finset.univ : Finset (F2Vec n ⧸ U)).filter
            (fun q ↦ Odd (A.filter (fun x ↦ U.mkQ x = q)).card)).card) := by
  classical
  have hdimU : Module.finrank (ZMod 2) U = d - 1 := mem_grFinset.mp hU
  have hdimQ : Module.finrank (ZMod 2) (F2Vec n ⧸ U) = n - d + 1 := by
    have hsum := U.finrank_quotient_add_finrank
    rw [hdimU, finrank_f2Vec] at hsum
    omega
  have hcardQ : Fintype.card (F2Vec n ⧸ U) = 2 ^ (n - d + 1) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hdimQ]
  let π : F2Vec n →ᵃ[ZMod 2] (F2Vec n ⧸ U) := U.mkQ.toAffineMap
  let toSet : AffineSubspace (ZMod 2) (F2Vec n) → Finset (F2Vec n ⧸ U) :=
    fun F ↦ Finset.univ.filter (fun q ↦ q ∈ F.map π)
  let toFlat : Finset (F2Vec n ⧸ U) → AffineSubspace (ZMod 2) (F2Vec n) :=
    fun P ↦ (affineSpan (ZMod 2) (P : Set (F2Vec n ⧸ U))).comap π
  have htoSet_mem : ∀ F ∈ (affFinset n d).filter (fun F ↦ U ≤ F.direction),
      toSet F ∈ (Finset.univ : Finset (F2Vec n ⧸ U)).powersetCard 2 := by
    intro F hF
    rw [Finset.mem_filter, mem_affFinset] at hF
    obtain ⟨⟨⟨p, hp⟩, hdimF⟩, hUF⟩ := hF
    have hmap_ne : (F.map π : Set (F2Vec n ⧸ U)).Nonempty :=
      ⟨π p, AffineSubspace.mem_map.mpr ⟨p, hp, rfl⟩⟩
    have hmap_dim : Module.finrank (ZMod 2) (F.map π).direction = 1 := by
      have hsum := finrank_map_mkQ_of_le U F.direction hUF
      have hlin : π.linear = U.mkQ := rfl
      rw [AffineSubspace.map_direction, hlin]
      rw [hdimF, hdimU] at hsum
      omega
    have hnat := AffineSubspace.card_eq_pow_finrank_direction (K := ZMod 2) hmap_ne
    rw [ZMod.card, hmap_dim, pow_one] at hnat
    have hcard : (toSet F).card = 2 := by
      rw [← Fintype.card_coe]
      have heq : Fintype.card ↥(toSet F) = Fintype.card ↥(F.map π) :=
        Fintype.card_congr
          { toFun := fun q ↦ ⟨q.1, (Finset.mem_filter.mp q.2).2⟩
            invFun := fun q ↦ ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [heq, ← Nat.card_eq_fintype_card]
      exact hnat
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
  have htoFlat_mem : ∀ P ∈ (Finset.univ : Finset (F2Vec n ⧸ U)).powersetCard 2,
      toFlat P ∈ (affFinset n d).filter (fun F ↦ U ≤ F.direction) := by
    intro P hP
    have hPcard : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
    let affP := affineSpan (ZMod 2) (P : Set (F2Vec n ⧸ U))
    have hcoe_affP : (affP : Set (F2Vec n ⧸ U)) = (P : Set (F2Vec n ⧸ U)) :=
      coe_affineSpan_pair_finset hPcard
    have hP_ne : P.Nonempty := Finset.card_pos.mp (by omega)
    have haffP_ne : (affP : Set (F2Vec n ⧸ U)).Nonempty := by
      obtain ⟨q, hq⟩ := hP_ne
      exact ⟨q, hcoe_affP ▸ hq⟩
    have haffP_card : Nat.card ↥affP = 2 := by
      have heq : ↥affP ≃ ↥P :=
        { toFun := fun q ↦ ⟨q.1, (Set.ext_iff.mp hcoe_affP q.1).mp q.2⟩
          invFun := fun q ↦ ⟨q.1, (Set.ext_iff.mp hcoe_affP q.1).mpr q.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, hPcard]
    have haffP_dim : Module.finrank (ZMod 2) affP.direction = 1 := by
      have hnat := AffineSubspace.card_eq_pow_finrank_direction (K := ZMod 2) haffP_ne
      rw [ZMod.card, haffP_card] at hnat
      exact (Nat.pow_right_injective (by decide : 1 < 2)) (by simpa using hnat.symm)
    have htoFlat_ne : (toFlat P : Set (F2Vec n)).Nonempty := by
      obtain ⟨q, hq⟩ := haffP_ne
      obtain ⟨x, hx⟩ := Submodule.mkQ_surjective U q
      exact ⟨x, AffineSubspace.mem_comap.mpr (by simpa [π, hx] using hq)⟩
    have hdir : (toFlat P).direction = affP.direction.comap U.mkQ :=
      direction_comap_mkQ U haffP_ne
    have htoFlat_dim : Module.finrank (ZMod 2) (toFlat P).direction = d := by
      have hdir_eq :
          Module.finrank (ZMod 2) (toFlat P).direction =
            Module.finrank (ZMod 2) (affP.direction.comap U.mkQ) :=
        (LinearEquiv.ofEq _ _ hdir).finrank_eq
      have hsum := finrank_comap_mkQ U affP.direction
      rw [hdir_eq, ← hsum, haffP_dim, hdimU]
      omega
    have hU_le : U ≤ (toFlat P).direction := by
      intro u hu
      rw [hdir, Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hu]
      exact affP.direction.zero_mem
    exact Finset.mem_filter.mpr ⟨mem_affFinset.mpr ⟨htoFlat_ne, htoFlat_dim⟩, hU_le⟩
  have hleft_inv : ∀ F ∈ (affFinset n d).filter (fun F ↦ U ≤ F.direction),
      toFlat (toSet F) = F := by
    intro F hF
    rw [Finset.mem_filter] at hF
    ext x
    change U.mkQ x ∈ affineSpan (ZMod 2) (toSet F : Set (F2Vec n ⧸ U)) ↔ x ∈ F
    have hcoe : (toSet F : Set (F2Vec n ⧸ U)) = (F.map π : Set (F2Vec n ⧸ U)) := by
      ext q; simp [toSet]
    rw [hcoe, AffineSubspace.affineSpan_coe]
    constructor
    · intro hx
      obtain ⟨y, hyF, hyq⟩ := AffineSubspace.mem_map.mp hx
      have hsub : x - y ∈ U := (Submodule.Quotient.eq U).mp (by simpa [π] using hyq.symm)
      have hmem : (x - y) +ᵥ y ∈ F :=
        AffineSubspace.vadd_mem_of_mem_direction (hF.2 hsub) hyF
      simpa [vadd_eq_add] using hmem
    · intro hx
      exact AffineSubspace.mem_map.mpr ⟨x, hx, rfl⟩
  have hright_inv : ∀ P ∈ (Finset.univ : Finset (F2Vec n ⧸ U)).powersetCard 2,
      toSet (toFlat P) = P := by
    intro P hP
    have hcoe := coe_affineSpan_pair_finset (Finset.mem_powersetCard.mp hP).2
    ext q
    simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and, AffineSubspace.mem_map,
      toFlat, AffineSubspace.mem_comap, LinearMap.coe_toAffineMap, π]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : U.mkQ x ∈ (affineSpan (ZMod 2) (P : Set (F2Vec n ⧸ U)) : Set (F2Vec n ⧸ U)) :=
        hx
      rwa [hcoe] at hx'
    · intro hq
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U q
      refine ⟨x, ?_, rfl⟩
      change U.mkQ x ∈ (affineSpan (ZMod 2) (P : Set (F2Vec n ⧸ U)) : Set (F2Vec n ⧸ U))
      rw [hcoe]
      exact hq
  have hcard_all :
      ((affFinset n d).filter (fun F ↦ U ≤ F.direction)).card = (2 ^ (n - d + 1)).choose 2 := by
    have hbij := Finset.card_bij' (fun F _ ↦ toSet F) (fun P _ ↦ toFlat P)
      htoSet_mem htoFlat_mem hleft_inv hright_inv
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, hcardQ]
  let oddC := (Finset.univ : Finset (F2Vec n ⧸ U)).filter
    (fun q ↦ Odd (A.filter (fun x ↦ U.mkQ x = q)).card)
  let evenC := (Finset.univ : Finset (F2Vec n ⧸ U)) \ oddC
  have hevenC_card : evenC.card = 2 ^ (n - d + 1) - oddC.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardQ]
  have hmem_pair : ∀ {q₁ q₂ : F2Vec n ⧸ U}, q₁ ≠ q₂ →
      (A.filter (· ∈ toFlat {q₁, q₂})).card =
        (A.filter (fun x ↦ U.mkQ x = q₁)).card + (A.filter (fun x ↦ U.mkQ x = q₂)).card := by
    intro q₁ q₂ hne
    have hcoe :
        (affineSpan (ZMod 2) (({q₁, q₂} : Finset (F2Vec n ⧸ U)) : Set (F2Vec n ⧸ U)) :
            Set (F2Vec n ⧸ U)) =
          (({q₁, q₂} : Finset (F2Vec n ⧸ U)) : Set (F2Vec n ⧸ U)) :=
      coe_affineSpan_pair_finset (Finset.card_pair hne)
    have hpart : A.filter (· ∈ toFlat {q₁, q₂}) =
        A.filter (fun x ↦ U.mkQ x = q₁) ∪ A.filter (fun x ↦ U.mkQ x = q₂) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union, toFlat, AffineSubspace.mem_comap,
        LinearMap.coe_toAffineMap, π]
      have hx_iff :
          U.mkQ x ∈ affineSpan (ZMod 2)
              (({q₁, q₂} : Finset (F2Vec n ⧸ U)) : Set (F2Vec n ⧸ U)) ↔
            U.mkQ x = q₁ ∨ U.mkQ x = q₂ := by
        change U.mkQ x ∈ (affineSpan (ZMod 2)
          (({q₁, q₂} : Finset (F2Vec n ⧸ U)) : Set (F2Vec n ⧸ U)) : Set (F2Vec n ⧸ U)) ↔ _
        rw [hcoe]
        simp
      rw [hx_iff]
      tauto
    have hdisj : Disjoint (A.filter (fun x ↦ U.mkQ x = q₁))
        (A.filter (fun x ↦ U.mkQ x = q₂)) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter] at hx₁ hx₂
      exact hne (hx₁.2.symm.trans hx₂.2)
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hodd_add : ∀ a b : ℕ, Odd (a + b) ↔ (Odd a ∧ ¬ Odd b) ∨ (¬ Odd a ∧ Odd b) :=
    fun a b ↦ by simp only [Nat.odd_iff]; omega
  have hcard_odd :
      ((affFinset n d).filter (fun F ↦ U ≤ F.direction ∧ Odd (A.filter (· ∈ F)).card)).card =
        oddC.card * evenC.card := by
    have hbij1 :
        ((affFinset n d).filter (fun F ↦ U ≤ F.direction ∧ Odd (A.filter (· ∈ F)).card)).card =
          (((Finset.univ : Finset (F2Vec n ⧸ U)).powersetCard 2).filter
            (fun P ↦ Odd (A.filter (· ∈ toFlat P)).card)).card := by
      refine Finset.card_bij' (fun F _ ↦ toSet F) (fun P _ ↦ toFlat P) ?_ ?_ ?_ ?_
      · intro F hF
        rw [Finset.mem_filter] at hF ⊢
        have hFm : F ∈ (affFinset n d).filter (fun F ↦ U ≤ F.direction) :=
          Finset.mem_filter.mpr ⟨hF.1, hF.2.1⟩
        refine ⟨htoSet_mem F hFm, ?_⟩
        rw [hleft_inv F hFm]
        exact hF.2.2
      · intro P hP
        rw [Finset.mem_filter] at hP ⊢
        have hPm := Finset.mem_filter.mp (htoFlat_mem P hP.1)
        exact ⟨hPm.1, hPm.2, hP.2⟩
      · intro F hF
        rw [Finset.mem_filter] at hF
        exact hleft_inv F (Finset.mem_filter.mpr ⟨hF.1, hF.2.1⟩)
      · intro P hP
        exact hright_inv P (Finset.mem_filter.mp hP).1
    have hbij2 :
        (oddC ×ˢ evenC).card =
          (((Finset.univ : Finset (F2Vec n ⧸ U)).powersetCard 2).filter
            (fun P ↦ Odd (A.filter (· ∈ toFlat P)).card)).card := by
      refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (F2Vec n ⧸ U))) ?_ ?_ ?_
      · rintro ⟨q₁, q₂⟩ hp
        rw [Finset.mem_product, Finset.mem_sdiff] at hp
        have hne : q₁ ≠ q₂ := fun h ↦ hp.2.2 (h ▸ hp.1)
        have hq₁ := (Finset.mem_filter.mp hp.1).2
        have hq₂ : ¬ Odd (A.filter (fun x ↦ U.mkQ x = q₂)).card := by
          intro hodd
          exact hp.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩)
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, Finset.card_pair hne⟩, ?_⟩
        rw [hmem_pair hne, hodd_add]
        exact Or.inl ⟨hq₁, hq₂⟩
      · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
        rw [Finset.mem_product, Finset.mem_sdiff] at hp₁ hp₂
        have ha₁_mem : a₁ ∈ ({a₂, b₂} : Finset (F2Vec n ⧸ U)) :=
          heq ▸ Finset.mem_insert_self a₁ _
        have hb₁_mem : b₁ ∈ ({a₂, b₂} : Finset (F2Vec n ⧸ U)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁_mem hb₁_mem
        have ha : a₁ = a₂ := ha₁_mem.resolve_right fun h ↦ hp₂.2.2 (h ▸ hp₁.1)
        have hb : b₁ = b₂ := hb₁_mem.resolve_left fun h ↦ hp₁.2.2 (h ▸ hp₂.1)
        exact Prod.ext ha hb
      · intro P hP
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hP
        obtain ⟨q₁, q₂, hne, rfl⟩ := Finset.card_eq_two.mp hP.1.2
        have hodd := hP.2
        rw [hmem_pair hne, hodd_add] at hodd
        rcases hodd with ⟨hq₁, hq₂⟩ | ⟨hq₁, hq₂⟩
        · refine ⟨(q₁, q₂), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₁⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ hq₂ (Finset.mem_filter.mp h).2⟩⟩,
            rfl⟩
        · refine ⟨(q₂, q₁), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₂⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ hq₁ (Finset.mem_filter.mp h).2⟩⟩,
            Finset.pair_comm q₂ q₁⟩
    rw [hbij1, ← hbij2, Finset.card_product, hevenC_card]
  rw [hevenC_card] at hcard_odd
  refine ⟨hcard_all, ?_⟩
  convert hcard_odd

/-- **Odd-intersection fraction bound on affine $d$-flats**: for `1 ≤ d`, `d < n`, and any
subset `A : Finset (F2Vec n)`, the fraction of affine $d$-flats `F ∈ affFinset n d` intersecting
`A` in an odd number of points is at most `1 / 2 + 1 / (2 * (2 ^ (n - d + 1) - 1))`. -/
theorem prob_affFinset_card_inter_odd_le {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n)
    (A : Finset (F2Vec n))
    [∀ F : AffineSubspace (ZMod 2) (F2Vec n), DecidablePred (· ∈ F)]
    [DecidablePred (fun F : AffineSubspace (ZMod 2) (F2Vec n) ↦ Odd (A.filter (· ∈ F)).card)] :
    (((affFinset n d).filter (fun F ↦ Odd (A.filter (· ∈ F)).card)).card : ℝ) /
      ((affFinset n d).card : ℝ) ≤
      1 / 2 + 1 / (2 * ((2 : ℝ) ^ (n - d + 1) - 1)) := by
  classical
  have hd_le : d ≤ n := hdn.le
  have haff_pos : (0 : ℝ) < (affFinset n d).card := Nat.cast_pos.mpr (card_affFinset_pos hd_le)
  let C : ℕ := qBinom 2 d (d - 1)
  have hC_pos : (0 : ℝ) < (C : ℝ) := by
    exact_mod_cast Nat.qBinom_pos 2 (by omega : d - 1 ≤ d)
  let oddFlats := (affFinset n d).filter (fun F ↦ Odd (A.filter (· ∈ F)).card)
  have hdouble_all :
      (affFinset n d).card * C =
        ∑ U ∈ grFinset n (d - 1), ((affFinset n d).filter (fun F ↦ U ≤ F.direction)).card := by
    calc (affFinset n d).card * C
        = ∑ F ∈ affFinset n d, ((grFinset n (d - 1)).filter (fun U ↦ U ≤ F.direction)).card := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun F hF ↦ (card_grFinset_le_direction hF).symm
      _ = ∑ F ∈ affFinset n d, ∑ U ∈ grFinset n (d - 1), if U ≤ F.direction then 1 else 0 := by
          refine Finset.sum_congr rfl fun F _ ↦ ?_
          rw [Finset.card_filter]
      _ = ∑ U ∈ grFinset n (d - 1), ∑ F ∈ affFinset n d, if U ≤ F.direction then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ U ∈ grFinset n (d - 1), ((affFinset n d).filter (fun F ↦ U ≤ F.direction)).card := by
          refine Finset.sum_congr rfl fun U _ ↦ ?_
          rw [Finset.card_filter]
  have hdouble_odd :
      oddFlats.card * C =
        ∑ U ∈ grFinset n (d - 1),
          ((affFinset n d).filter
            (fun F ↦ U ≤ F.direction ∧ Odd (A.filter (· ∈ F)).card)).card := by
    calc oddFlats.card * C
        = ∑ F ∈ oddFlats,
            ((grFinset n (d - 1)).filter (fun U ↦ U ≤ F.direction)).card := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun F hF ↦ ?_
          exact (card_grFinset_le_direction (Finset.mem_filter.mp hF).1).symm
      _ = ∑ F ∈ oddFlats, ∑ U ∈ grFinset n (d - 1), if U ≤ F.direction then 1 else 0 := by
          refine Finset.sum_congr rfl fun F _ ↦ ?_
          rw [Finset.card_filter]
      _ = ∑ U ∈ grFinset n (d - 1), ∑ F ∈ oddFlats, if U ≤ F.direction then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ U ∈ grFinset n (d - 1),
            ((affFinset n d).filter
              (fun F ↦ U ≤ F.direction ∧ Odd (A.filter (· ∈ F)).card)).card := by
          refine Finset.sum_congr rfl fun U _ ↦ ?_
          rw [← Finset.card_filter]
          refine congrArg Finset.card (Finset.ext fun F ↦ ?_)
          simp only [oddFlats, Finset.mem_filter]
          tauto
  let N : ℕ := 2 ^ (n - d + 1)
  have hN_ge : 2 ≤ N := by
    have : 2 ^ 1 ≤ 2 ^ (n - d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [N] using this
  have hN_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
    linarith
  have hchoose_real : ((N.choose 2 : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    have h2 : 2 * N.choose 2 = N * (N - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) (N - 1))
    have h2r : (2 : ℝ) * (N.choose 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
      have hcast : ((2 * N.choose 2 : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := congrArg Nat.cast h2
      have hN1 : 1 ≤ N := by omega
      push_cast [hN1] at hcast
      exact hcast
    linarith
  have halg_N :
      ((N.choose 2 : ℕ) : ℝ) * (1 / 2 + 1 / (2 * ((N : ℝ) - 1))) = (N : ℝ) ^ 2 / 4 := by
    rw [hchoose_real]
    field_simp [hN_pos.ne']
    ring
  have hall_eq :
      ((affFinset n d).card : ℝ) * (C : ℝ) =
        ((grFinset n (d - 1)).card : ℝ) * ((N.choose 2 : ℕ) : ℝ) := by
    have hnat : (affFinset n d).card * C = (grFinset n (d - 1)).card * N.choose 2 := by
      rw [hdouble_all]
      calc ∑ U ∈ grFinset n (d - 1), ((affFinset n d).filter (fun F ↦ U ≤ F.direction)).card
          = ∑ _U ∈ grFinset n (d - 1), N.choose 2 :=
            Finset.sum_congr rfl fun U hU ↦ (card_fiber_cosets_affFinset hd1 hdn A hU).1
        _ = (grFinset n (d - 1)).card * N.choose 2 := by rw [Finset.sum_const, smul_eq_mul]
    exact_mod_cast hnat
  have hodd_le :
      (oddFlats.card : ℝ) * (C : ℝ) ≤
        (((grFinset n (d - 1)).card : ℝ) * ((N.choose 2 : ℕ) : ℝ)) *
          (1 / 2 + 1 / (2 * ((2 : ℝ) ^ (n - d + 1) - 1))) := by
    have hcast :
        (oddFlats.card : ℝ) * (C : ℝ) =
          ∑ U ∈ grFinset n (d - 1),
            ((((affFinset n d).filter
              (fun F ↦ U ≤ F.direction ∧ Odd (A.filter (· ∈ F)).card)).card : ℕ) : ℝ) := by
      exact_mod_cast hdouble_odd
    rw [hcast]
    calc ∑ U ∈ grFinset n (d - 1),
          ((((affFinset n d).filter
            (fun F ↦ U ≤ F.direction ∧ Odd (A.filter (· ∈ F)).card)).card : ℕ) : ℝ)
        ≤ ∑ _U ∈ grFinset n (d - 1),
            ((N.choose 2 : ℕ) : ℝ) * (1 / 2 + 1 / (2 * ((2 : ℝ) ^ (n - d + 1) - 1))) := by
          refine Finset.sum_le_sum fun U hU ↦ ?_
          have hfib := (card_fiber_cosets_affFinset hd1 hdn A hU).2
          set m := ((Finset.univ : Finset (F2Vec n ⧸ U)).filter
            (fun q ↦ Odd (A.filter (fun x ↦ U.mkQ x = q)).card)).card
          have hm_le : m ≤ N := by
            calc m ≤ (Finset.univ : Finset (F2Vec n ⧸ U)).card := Finset.card_filter_le _ _
              _ = N := by
                  rw [Finset.card_univ, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
                  have hsum := U.finrank_quotient_add_finrank
                  rw [mem_grFinset.mp hU, finrank_f2Vec] at hsum
                  have hdim : Module.finrank (ZMod 2) (F2Vec n ⧸ U) = n - d + 1 := by omega
                  rw [hdim]
          have hfib_r :
              ((((affFinset n d).filter
                (fun F ↦ U ≤ F.direction ∧ Odd (A.filter (· ∈ F)).card)).card : ℕ) : ℝ) =
                (m : ℝ) * ((N : ℝ) - (m : ℝ)) := by
            have h1 : ((((affFinset n d).filter
                (fun F ↦ U ≤ F.direction ∧ Odd (A.filter (· ∈ F)).card)).card : ℕ) : ℝ) =
                ((m * (N - m) : ℕ) : ℝ) := by
              exact_mod_cast hfib
            rw [h1]
            push_cast [hm_le]
            rfl
          rw [hfib_r, show (2 : ℝ) ^ (n - d + 1) = (N : ℝ) by norm_cast, halg_N]
          nlinarith [sq_nonneg ((N : ℝ) - 2 * (m : ℝ))]
      _ = (((grFinset n (d - 1)).card : ℝ) * ((N.choose 2 : ℕ) : ℝ)) *
            (1 / 2 + 1 / (2 * ((2 : ℝ) ^ (n - d + 1) - 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [← hall_eq] at hodd_le
  have hcard_congr :
      ((affFinset n d).filter (fun F ↦ Odd (A.filter (· ∈ F)).card)).card = oddFlats.card := by
    refine congrArg Finset.card (Finset.filter_congr fun F _ ↦ ?_)
    rw [Finset.filter_congr_decidable]
  rw [hcard_congr, div_le_iff₀ haff_pos]
  have hmul :
      (oddFlats.card : ℝ) * (C : ℝ) ≤
        ((1 / 2 + 1 / (2 * ((2 : ℝ) ^ (n - d + 1) - 1))) * ((affFinset n d).card : ℝ)) *
          (C : ℝ) := by
    linarith [hodd_le]
  exact le_of_mul_le_mul_right hmul hC_pos

/-- The fraction of affine $d$-flats `F ∈ affFinset n d` intersecting `A` in an odd number of
points (returning `0` when `affFinset n d` is empty). -/
noncomputable def oddFlatStat (n d : ℕ) (A : Finset (F2Vec n)) : ℝ := by
  classical
  exact (((affFinset n d).filter (fun F ↦ Odd (A.filter (· ∈ F)).card)).card : ℝ) /
    ((affFinset n d).card : ℝ)

/-- Definitional expansion of `oddFlatStat`. -/
lemma oddFlatStat_def (n d : ℕ) (A : Finset (F2Vec n)) :
    oddFlatStat n d A = by
      classical
      exact (((affFinset n d).filter (fun F ↦ Odd (A.filter (· ∈ F)).card)).card : ℝ) /
        ((affFinset n d).card : ℝ) := by
  rfl

/-- Ratio formula for `oddFlatStat` with arbitrary `DecidablePred` instances. -/
theorem oddFlatStat_eq_div (n d : ℕ) (A : Finset (F2Vec n))
    [∀ F : AffineSubspace (ZMod 2) (F2Vec n), DecidablePred (· ∈ F)]
    [DecidablePred (fun F : AffineSubspace (ZMod 2) (F2Vec n) ↦ Odd (A.filter (· ∈ F)).card)] :
    oddFlatStat n d A =
      (((affFinset n d).filter (fun F ↦ Odd (A.filter (· ∈ F)).card)).card : ℝ) /
        ((affFinset n d).card : ℝ) := by
  classical
  unfold oddFlatStat
  convert rfl

/-- For `1 ≤ d`, `d < n`, and any subset `A : Finset (F2Vec n)`, the odd-intersection fraction
`oddFlatStat n d A` is at most `1 / 2 + 1 / (2 * (2 ^ (n - d + 1) - 1))`. -/
theorem oddFlatStat_le {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) (A : Finset (F2Vec n)) :
    oddFlatStat n d A ≤ 1 / 2 + 1 / (2 * ((2 : ℝ) ^ (n - d + 1) - 1)) := by
  classical
  rw [oddFlatStat_eq_div]
  exact prob_affFinset_card_inter_odd_le hd1 hdn A

/-- For `1 ≤ d`, `d < n`, `Odd s`, and any subset `A : Finset (F2Vec n)`,
`flatStat n d s A ≤ 1 / 2 + 1 / (2 * (2 ^ (n - d + 1) - 1))`. -/
theorem flatStat_odd_le {n d s : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) (hs : Odd s)
    (A : Finset (F2Vec n)) :
    flatStat n d s A ≤ 1 / 2 + 1 / (2 * ((2 : ℝ) ^ (n - d + 1) - 1)) := by
  classical
  rw [flatStat_eq_div]
  have hsub :
      (affFinset n d).filter (fun F ↦ (A.filter (· ∈ F)).card = s) ⊆
        (affFinset n d).filter (fun F ↦ Odd (A.filter (· ∈ F)).card) := by
    intro F hF
    rw [Finset.mem_filter] at hF ⊢
    exact ⟨hF.1, hF.2 ▸ hs⟩
  have hle :
      (((affFinset n d).filter (fun F ↦ (A.filter (· ∈ F)).card = s)).card : ℝ) /
        ((affFinset n d).card : ℝ) ≤
        (((affFinset n d).filter (fun F ↦ Odd (A.filter (· ∈ F)).card)).card : ℝ) /
          ((affFinset n d).card : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (Nat.cast_nonneg _)
  exact hle.trans (prob_affFinset_card_inter_odd_le hd1 hdn A)

/-- For `1 ≤ d` and any odd `s`, the asymptotic affine $d$-flat intersection statistic satisfies
$\lambda^*(d, s) \le 1 / 2$. -/
theorem flatLimit_le_half_of_odd {d s : ℕ} (hd : 1 ≤ d) (hs : Odd s) :
    flatLimit d s ≤ 1 / 2 := by
  have hpow_lim : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n - d)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun n : ℕ ↦ n - d) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + d, fun n hn ↦ by omega⟩
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hshift
  have herr_lim : Tendsto (fun n : ℕ ↦ 1 / (2 * ((2 : ℝ) ^ (n - d + 1) - 1))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop d] with n hn
      have h1 : (1 : ℝ) < (2 : ℝ) ^ (n - d + 1) := one_lt_pow₀ (by norm_num) (by omega)
      positivity
    · filter_upwards [eventually_ge_atTop d] with n hn
      have h2nd_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (n - d) := one_le_pow₀ (by norm_num)
      have h2_eq : (2 : ℝ) ^ (n - d + 1) = 2 * (2 : ℝ) ^ (n - d) := by rw [pow_succ']
      have hden_ge : (2 : ℝ) ^ (n - d) ≤ 2 * ((2 : ℝ) ^ (n - d + 1) - 1) := by linarith
      have h2nd_pos : (0 : ℝ) < (2 : ℝ) ^ (n - d) := by positivity
      calc 1 / (2 * ((2 : ℝ) ^ (n - d + 1) - 1))
          ≤ 1 / (2 : ℝ) ^ (n - d) := one_div_le_one_div_of_le h2nd_pos hden_ge
        _ = (2⁻¹ : ℝ) ^ (n - d) := by rw [one_div, inv_pow]
  have hrhs_lim :
      Tendsto (fun n : ℕ ↦ 1 / 2 + 1 / (2 * ((2 : ℝ) ^ (n - d + 1) - 1))) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.add herr_lim
  refine le_of_tendsto_of_tendsto (tendsto_maxFlatStat d s) hrhs_lim ?_
  filter_upwards [eventually_ge_atTop (d + 1)] with n hn
  exact maxFlatStat_le_iff.mpr fun A ↦ flatStat_odd_le hd (by omega : d < n) hs A

end OddIntersectionStatistics

section CubeOddConstruction

/-- The subset of `F2Vec n` where the elementary symmetric degree-$d$ polynomial over $\mathbb{F}_2$
evaluates to `1`: `∑ T ∈ univ.powersetCard d, ∏ i ∈ T, x i = 1`. -/
def symmDegSet (n d : ℕ) : Finset (F2Vec n) :=
  Finset.univ.filter
    (fun x ↦ (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard d, ∏ i ∈ T, x i) = 1)

/-- Definitional expansion of `symmDegSet`. -/
lemma symmDegSet_def (n d : ℕ) :
    symmDegSet n d = Finset.univ.filter
      (fun x ↦
        (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard d, ∏ i ∈ T, x i) = 1) := by
  rfl

/-- Membership characterization for `symmDegSet`. -/
@[simp, grind =]
lemma mem_symmDegSet {n d : ℕ} {x : F2Vec n} :
    x ∈ symmDegSet n d ↔
      (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard d, ∏ i ∈ T, x i) = 1 := by
  simp [symmDegSet_def]

/-- Every $d$-dimensional axis-aligned subcube `c ∈ subcubeFinset n d` intersects `symmDegSet n d`
in an odd number of points. -/
theorem odd_card_inter_subcubeToF2_symmDegSet {n d : ℕ} {c : Subcube (Fin n)}
    (hc : c ∈ subcubeFinset n d) :
    Odd ((symmDegSet n d ∩ subcubeToF2 n c).card) := by
  classical
  let f : F2Vec n → ZMod 2 :=
    fun x ↦ ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard d, ∏ i ∈ T, x i
  have hmod : ((symmDegSet n d ∩ subcubeToF2 n c).card : ZMod 2) =
      ∑ x ∈ subcubeToF2 n c, f x := by
    have hcard : (symmDegSet n d ∩ subcubeToF2 n c).card =
        ((subcubeToF2 n c).filter (· ∈ symmDegSet n d)).card := by
      congr 1
      ext x
      simp [and_comm]
    rw [hcard, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    push_cast
    simp only [mem_symmDegSet]
    rcases zmod2_eq_zero_or_one (f x) with h0 | h1
    · change (if f x = 1 then (1 : ZMod 2) else 0) = f x
      rw [h0]
      decide
    · change (if f x = 1 then (1 : ZMod 2) else 0) = f x
      rw [h1]
      rfl
  let σ : Finset (Fin n) := (Subcube.isFiniteDim_of_finite c).freeFinset
  have hσ_card : σ.card = d := by
    rw [(Subcube.isFiniteDim_of_finite c).card_freeFinset, mem_subcubeFinset.mp hc]
  let x₀ : F2Vec n := BooleanFunction.boolFunEquivZMod2 (Fin n) c.lowerVertex
  let φ : (σ → ZMod 2) → F2Vec n := fun g i ↦ if hi : i ∈ σ then g ⟨i, hi⟩ else x₀ i
  have hφ_mem : ∀ g : σ → ZMod 2, φ g ∈ subcubeToF2 n c := by
    intro g
    rw [mem_subcubeToF2_iff_forall]
    intro i b hci
    have hni : i ∉ σ := by simp [σ, Subcube.mem_freeFinset_iff, hci]
    change (if hi : i ∈ σ then g ⟨i, hi⟩ else x₀ i) = BooleanFunction.boolEquivZMod2 b
    rw [dite_eq_right hni]
    have hlow : c.lowerVertex i = b := c.lowerVertex_mem_verts i b hci
    rw [show x₀ i = BooleanFunction.boolEquivZMod2 (c.lowerVertex i) from rfl, hlow]
  have hφ_inj : Function.Injective φ := by
    intro g₁ g₂ h
    ext ⟨i, hi⟩
    have hi_eq := congr_fun h i
    simpa [φ, hi] using hi_eq
  have hφ_surj : ∀ x ∈ subcubeToF2 n c, ∃ g ∈ (Finset.univ : Finset (σ → ZMod 2)), φ g = x := by
    intro x hx
    refine ⟨fun j ↦ x j.1, Finset.mem_univ _, funext fun i ↦ ?_⟩
    change (if hi : i ∈ σ then x i else x₀ i) = x i
    split_ifs with hi
    · rfl
    · have hci : c i ≠ none := fun h ↦
        hi ((Subcube.mem_freeFinset_iff (Subcube.isFiniteDim_of_finite c)).mpr h)
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hci
      have hx_i := (mem_subcubeToF2_iff_forall.mp hx) i b hb
      have hlow : c.lowerVertex i = b := c.lowerVertex_mem_verts i b hb
      rw [show x₀ i = BooleanFunction.boolEquivZMod2 (c.lowerVertex i) from rfl, hlow, hx_i]
  have hsum_subcube : ∀ T : Finset (Fin n),
      (∑ x ∈ subcubeToF2 n c, ∏ i ∈ T, x i) = ∑ g : σ → ZMod 2, ∏ i ∈ T, φ g i := by
    intro T
    refine (Finset.sum_bij (s := (Finset.univ : Finset (σ → ZMod 2))) (t := subcubeToF2 n c)
      (fun g _ ↦ φ g) (fun g _ ↦ hφ_mem g)
      (fun _ _ _ _ h ↦ hφ_inj h)
      (fun x hx ↦ let ⟨g, hg, hgx⟩ := hφ_surj x hx; ⟨g, hg, hgx⟩) (fun _ _ ↦ rfl)).symm
  have hterm_ne : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
      T ≠ σ → (∑ x ∈ subcubeToF2 n c, ∏ i ∈ T, x i) = 0 := by
    intro T hT hTne
    rw [hsum_subcube T]
    have hTcard : T.card = d := (Finset.mem_powersetCard.mp hT).2
    have hnot_sub : ¬ σ ⊆ T := fun hsub ↦
      hTne (Finset.eq_of_subset_of_card_le hsub (by rw [hTcard, hσ_card])).symm
    obtain ⟨r, hrσ, hrT⟩ := Finset.not_subset.mp hnot_sub
    let τ : (σ → ZMod 2) → (σ → ZMod 2) :=
      fun g j ↦ if j = ⟨r, hrσ⟩ then g j + 1 else g j
    have hτ_inv : ∀ g : σ → ZMod 2, τ (τ g) = g := fun g ↦ by
      ext j
      change (if j = ⟨r, hrσ⟩ then (if j = ⟨r, hrσ⟩ then g j + 1 else g j) + 1
        else (if j = ⟨r, hrσ⟩ then g j + 1 else g j)) = g j
      split_ifs with hj
      · rw [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
      · rfl
    have hprod_τ : ∀ g : σ → ZMod 2, (∏ i ∈ T, φ (τ g) i) = ∏ i ∈ T, φ g i := by
      intro g
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hir : i ≠ r := fun h ↦ hrT (h ▸ hi)
      change (if h : i ∈ σ then τ g ⟨i, h⟩ else x₀ i) =
        (if h : i ∈ σ then g ⟨i, h⟩ else x₀ i)
      split_ifs with hiσ
      · have hne_sub : (⟨i, hiσ⟩ : σ) ≠ ⟨r, hrσ⟩ := fun h ↦ hir (congrArg Subtype.val h)
        simp [τ, hne_sub]
      · rfl
    let S0 := (Finset.univ : Finset (σ → ZMod 2)).filter (fun g ↦ g ⟨r, hrσ⟩ = 0)
    let S1 := (Finset.univ : Finset (σ → ZMod 2)).filter (fun g ↦ g ⟨r, hrσ⟩ ≠ 0)
    have hsplit : (∑ g : σ → ZMod 2, ∏ i ∈ T, φ g i) =
        (∑ g ∈ S0, ∏ i ∈ T, φ g i) + ∑ g ∈ S1, ∏ i ∈ T, φ g i :=
      (Finset.sum_filter_add_sum_filter_not _ (fun g : σ → ZMod 2 ↦ g ⟨r, hrσ⟩ = 0) _).symm
    have hS0_S1 : (∑ g ∈ S0, ∏ i ∈ T, φ g i) = ∑ g ∈ S1, ∏ i ∈ T, φ g i := by
      refine Finset.sum_bij (fun g _ ↦ τ g) ?_ ?_ ?_ ?_
      · intro g hg
        rw [Finset.mem_filter] at hg ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        simp [τ, hg.2]
      · intro g₁ _ g₂ _ h
        calc g₁ = τ (τ g₁) := (hτ_inv g₁).symm
          _ = τ (τ g₂) := congrArg τ h
          _ = g₂ := hτ_inv g₂
      · intro g hg
        rw [Finset.mem_filter] at hg
        have hg1 : g ⟨r, hrσ⟩ = 1 := (zmod2_eq_zero_or_one (g ⟨r, hrσ⟩)).resolve_left hg.2
        refine ⟨τ g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hτ_inv g⟩
        simp [τ, hg1, show (1 : ZMod 2) + 1 = 0 by decide]
      · intro g _
        exact (hprod_τ g).symm
    rw [hsplit, ← hS0_S1, add_self_eq_zero_zmod2]
  have hterm_eq : (∑ x ∈ subcubeToF2 n c, ∏ i ∈ σ, x i) = 1 := by
    rw [hsum_subcube σ]
    have hprod_eq : ∀ g : σ → ZMod 2, (∏ i ∈ σ, φ g i) = ∏ j : σ, g j := fun g ↦ by
      rw [← Finset.prod_coe_sort σ]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      change (if hi : j.1 ∈ σ then g ⟨j.1, hi⟩ else x₀ j.1) = g j
      rw [dite_eq_left j.2]
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum (fun (_ : σ) (z : ZMod 2) ↦ z)]
    have hsum2 : (∑ z : ZMod 2, z) = 1 := by decide
    simp [hsum2]
  have hσ_mem : σ ∈ (Finset.univ : Finset (Fin n)).powersetCard d :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hσ_card⟩
  have htotal : (symmDegSet n d ∩ subcubeToF2 n c).card % 2 = 1 := by
    have hsum_swap : (∑ x ∈ subcubeToF2 n c, f x) =
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
          ∑ x ∈ subcubeToF2 n c, ∏ i ∈ T, x i := by
      simp only [f]
      exact Finset.sum_comm
    have h1 : ((symmDegSet n d ∩ subcubeToF2 n c).card : ZMod 2) = 1 := by
      rw [hmod, hsum_swap, ← Finset.add_sum_erase _ _ hσ_mem, hterm_eq]
      have hrest :
          ∑ T ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).erase σ,
            ∑ x ∈ subcubeToF2 n c, ∏ i ∈ T, x i = 0 :=
        Finset.sum_eq_zero fun T hT ↦
          hterm_ne T (Finset.mem_of_mem_erase hT) (Finset.ne_of_mem_erase hT)
      rw [hrest, add_zero]
    have hval := congrArg ZMod.val h1
    simpa [ZMod.val_natCast, ZMod.val_one] using hval
  exact Nat.odd_iff.mpr htotal

/-- For `d ≤ n`, `100%` of axis-aligned $d$-subcubes in `subcubeFinset n d` intersect
`symmDegSet n d` in an odd number of points (in contrast to `prob_affFinset_card_inter_odd_le`). -/
theorem subcubeStat_odd_symmDegSet_eq_one {n d : ℕ} (hdn : d ≤ n) :
    (((subcubeFinset n d).filter
      (fun c ↦ Odd (symmDegSet n d ∩ subcubeToF2 n c).card)).card : ℝ) /
      ((subcubeFinset n d).card : ℝ) = 1 := by
  have hpos : (0 : ℝ) < (subcubeFinset n d).card := Nat.cast_pos.mpr (card_subcubeFinset_pos hdn)
  have hfilt :
      (subcubeFinset n d).filter (fun c ↦ Odd (symmDegSet n d ∩ subcubeToF2 n c).card) =
        subcubeFinset n d := by
    ext c
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact fun hc ↦ odd_card_inter_subcubeToF2_symmDegSet hc
  rw [hfilt, div_self hpos.ne']

end CubeOddConstruction

section OnePointBounds

/-- For every `d` and `s ≤ 2 ^ d`, the asymptotic affine $d$-flat statistic is strictly positive:
`0 < flatLimit d s`. -/
theorem flatLimit_pos {d s : ℕ} (hs : s ≤ 2 ^ d) : 0 < flatLimit d s :=
  (inv_pos.mpr (qBinomConst_pos (by norm_num))).trans
    ((qBinomConst_two_inv_lt_flatRankLimit_zero d).trans_le (flatLimit_odd_ge hs))

private lemma sum_powerset_binWeights {α : Type*} (S : Finset α) (p q : ℝ) :
    ∑ B ∈ S.powerset, p ^ (S.card - B.card) * q ^ B.card = (p + q) ^ S.card := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.card_insert_of_notMem ha]
    · have h1 :
          ∑ B ∈ S.powerset, p ^ (S.card + 1 - B.card) * q ^ B.card =
            p * ∑ B ∈ S.powerset, p ^ (S.card - B.card) * q ^ B.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB ↦ ?_
        have hBcard : B.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hB)
        rw [show S.card + 1 - B.card = (S.card - B.card) + 1 by omega, pow_succ']
        ring
      have h2 :
          ∑ B ∈ S.powerset.image (insert a), p ^ (S.card + 1 - B.card) * q ^ B.card =
            q * ∑ B ∈ S.powerset, p ^ (S.card - B.card) * q ^ B.card := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun B hB ↦ ?_
          have haB : a ∉ B := fun h ↦ ha (Finset.mem_powerset.mp hB h)
          rw [Finset.card_insert_of_notMem haB, Nat.add_sub_add_right, pow_succ']
          ring
        · intro B₁ hB₁ B₂ hB₂ heq
          have ha₁ : a ∉ B₁ := fun h ↦ ha (Finset.mem_powerset.mp hB₁ h)
          have ha₂ : a ∉ B₂ := fun h ↦ ha (Finset.mem_powerset.mp hB₂ h)
          have h := congrArg (fun T : Finset α ↦ T.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h
      rw [h1, h2, ih, pow_succ']
      ring
    · rw [Finset.disjoint_left]
      intro B hB1 hB2
      rw [Finset.mem_image] at hB2
      obtain ⟨B₀, _, rfl⟩ := hB2
      exact ha (Finset.mem_powerset.mp hB1 (Finset.mem_insert_self a B₀))

private lemma sum_powerset_card_inter_eq_sub_one {α : Type*} [DecidableEq α]
    (A AQ : Finset α) (hAQ : AQ ⊆ A) {s : ℕ} (hs : 1 ≤ s) (hAQ_card : AQ.card = s)
    (p q : ℝ) (hpq : p + q = 1) :
    ∑ B ∈ A.powerset,
        (if (B ∩ AQ).card = s - 1 then p ^ (A.card - B.card) * q ^ B.card else 0) =
      (s : ℝ) * p * q ^ (s - 1) := by
  classical
  let R := A \ AQ
  have hdisj_AR : Disjoint AQ R := Finset.disjoint_sdiff
  have hunion_AR : AQ ∪ R = A := Finset.union_sdiff_of_subset hAQ
  have hcard_A : A.card = AQ.card + R.card := by
    rw [← hunion_AR, Finset.card_union_of_disjoint hdisj_AR]
  let φ : Finset α × Finset α → Finset α := fun pair ↦ pair.1 ∪ pair.2
  have hpow_bij :
      ∑ B ∈ A.powerset,
          (if (B ∩ AQ).card = s - 1 then p ^ (A.card - B.card) * q ^ B.card else 0) =
        ∑ pair ∈ AQ.powerset ×ˢ R.powerset,
          (if pair.1.card = s - 1 then
            (p ^ (AQ.card - pair.1.card) * q ^ pair.1.card) *
              (p ^ (R.card - pair.2.card) * q ^ pair.2.card) else 0) := by
    refine (Finset.sum_bij (fun pair _ ↦ φ pair) ?_ ?_ ?_ ?_).symm
    · rintro ⟨B₁, B₂⟩ hp
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      exact Finset.mem_powerset.mpr (Finset.union_subset (hp.1.trans hAQ)
        (hp.2.trans Finset.sdiff_subset))
    · rintro ⟨B₁, B₂⟩ hp₁ ⟨C₁, C₂⟩ hp₂ heq
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp₁ hp₂
      dsimp only [φ] at heq hp₁ hp₂
      have h1 : (B₁ ∪ B₂) ∩ AQ = B₁ := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp₁.1,
          Finset.disjoint_iff_inter_eq_empty.mp
            (Finset.disjoint_of_subset_left hp₁.2 Finset.sdiff_disjoint),
          Finset.union_empty]
      have h2 : (C₁ ∪ C₂) ∩ AQ = C₁ := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp₂.1,
          Finset.disjoint_iff_inter_eq_empty.mp
            (Finset.disjoint_of_subset_left hp₂.2 Finset.sdiff_disjoint),
          Finset.union_empty]
      have h3 : (B₁ ∪ B₂) ∩ R = B₂ := by
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp
            (Finset.disjoint_of_subset_left hp₁.1 hdisj_AR),
          Finset.empty_union, Finset.inter_eq_left.mpr hp₁.2]
      have h4 : (C₁ ∪ C₂) ∩ R = C₂ := by
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp
            (Finset.disjoint_of_subset_left hp₂.1 hdisj_AR),
          Finset.empty_union, Finset.inter_eq_left.mpr hp₂.2]
      exact Prod.ext (h1.symm.trans ((congrArg (· ∩ AQ) heq).trans h2))
        (h3.symm.trans ((congrArg (· ∩ R) heq).trans h4))
    · intro B hB
      have hBA : B ⊆ A := Finset.mem_powerset.mp hB
      refine ⟨(B ∩ AQ, B ∩ R), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr
        Finset.inter_subset_right, Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
      change (B ∩ AQ) ∪ (B ∩ R) = B
      rw [← Finset.inter_union_distrib_left, hunion_AR, Finset.inter_eq_left.mpr hBA]
    · rintro ⟨B₁, B₂⟩ hp
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      dsimp only [φ] at hp ⊢
      have hdisj12 : Disjoint B₁ B₂ := Disjoint.mono hp.1 hp.2 hdisj_AR
      have hinter : (B₁ ∪ B₂) ∩ AQ = B₁ := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.1,
          Finset.disjoint_iff_inter_eq_empty.mp
            (Finset.disjoint_of_subset_left hp.2 Finset.sdiff_disjoint),
          Finset.union_empty]
      have hB1_le : B₁.card ≤ AQ.card := Finset.card_le_card hp.1
      have hB2_le : B₂.card ≤ R.card := Finset.card_le_card hp.2
      have hcard_U : (B₁ ∪ B₂).card = B₁.card + B₂.card := Finset.card_union_of_disjoint hdisj12
      have hcard_diff : A.card - (B₁ ∪ B₂).card = (AQ.card - B₁.card) + (R.card - B₂.card) := by
        omega
      change (if B₁.card = s - 1 then _ else 0) = if ((B₁ ∪ B₂) ∩ AQ).card = s - 1 then _ else 0
      rw [hinter]
      split_ifs
      · rw [hcard_diff, hcard_U, pow_add, pow_add]
        ring
      · rfl
  rw [hpow_bij, Finset.sum_product]
  dsimp only
  have hinner : ∀ B₁ ∈ AQ.powerset,
      ∑ B₂ ∈ R.powerset, (if B₁.card = s - 1 then
        (p ^ (AQ.card - B₁.card) * q ^ B₁.card) *
          (p ^ (R.card - B₂.card) * q ^ B₂.card) else 0) =
        if B₁.card = s - 1 then p * q ^ (s - 1) else 0 := by
    intro B₁ _
    split_ifs with hB1
    · rw [← Finset.mul_sum, sum_powerset_binWeights R p q, hpq, one_pow, mul_one, hAQ_card, hB1,
        show s - (s - 1) = 1 by omega, pow_one]
    · simp
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : AQ.powerset.filter (fun B₁ ↦ B₁.card = s - 1) = AQ.powersetCard (s - 1) := by
    ext B₁
    simp [Finset.mem_powersetCard]
  have hchoose : s.choose (s - 1) = s := by
    rw [← Nat.choose_symm (by omega : s - 1 ≤ s), show s - (s - 1) = 1 by omega,
      Nat.choose_one_right]
  rw [hfilt, Finset.card_powersetCard, hAQ_card, hchoose]
  ring

/-- Finite Bernoulli deletion averaging: for `d ≤ n`, `2 ≤ s`, and any subset
`A : Finset (F2Vec n)`,
`(((s : ℝ) - 1) / (s : ℝ)) ^ (s - 1) * flatStat n d s A ≤ maxFlatStat n d (s - 1)`. -/
theorem one_sub_inv_pow_mul_flatStat_le {n d s : ℕ} (hdn : d ≤ n) (hs : 2 ≤ s)
    (A : Finset (F2Vec n)) :
    (((s : ℝ) - 1) / (s : ℝ)) ^ (s - 1) * flatStat n d s A ≤ maxFlatStat n d (s - 1) := by
  classical
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have haff_pos : (0 : ℝ) < (affFinset n d).card := Nat.cast_pos.mpr (card_affFinset_pos hdn)
  let p : ℝ := 1 / (s : ℝ)
  let q : ℝ := ((s : ℝ) - 1) / (s : ℝ)
  have hpq : p + q = 1 := by
    dsimp [p, q]
    field_simp [hs_pos.ne']
    ring
  have hp_nn : 0 ≤ p := by dsimp [p]; positivity
  have hq_nn : 0 ≤ q := by
    dsimp [q]
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
    exact div_nonneg (by linarith) hs_pos.le
  let w : Finset (F2Vec n) → ℝ := fun B ↦ p ^ (A.card - B.card) * q ^ B.card
  have hw_nn : ∀ B, 0 ≤ w B := fun B ↦ mul_nonneg (pow_nonneg hp_nn _) (pow_nonneg hq_nn _)
  have hw_sum : ∑ B ∈ A.powerset, w B = 1 := by
    rw [sum_powerset_binWeights A p q, hpq, one_pow]
  let goodQ := (affFinset n d).filter (fun Q ↦ (A.filter (· ∈ Q)).card = s)
  have hQ_eq : ∀ Q ∈ goodQ,
      ∑ B ∈ A.powerset, (if (B.filter (· ∈ Q)).card = s - 1 then w B else 0) = q ^ (s - 1) := by
    intro Q hQ
    have hQcard : (A.filter (· ∈ Q)).card = s := (Finset.mem_filter.mp hQ).2
    have hcongr :
        ∑ B ∈ A.powerset, (if (B.filter (· ∈ Q)).card = s - 1 then w B else 0) =
          ∑ B ∈ A.powerset, (if (B ∩ (A.filter (· ∈ Q))).card = s - 1 then w B else 0) := by
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      have hBA : B ⊆ A := Finset.mem_powerset.mp hB
      have hinter : B.filter (· ∈ Q) = B ∩ (A.filter (· ∈ Q)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_inter]
        exact ⟨fun ⟨hxB, hxQ⟩ ↦ ⟨hxB, hBA hxB, hxQ⟩, fun ⟨hxB, _, hxQ⟩ ↦ ⟨hxB, hxQ⟩⟩
      rw [hinter]
    rw [hcongr, sum_powerset_card_inter_eq_sub_one A (A.filter (· ∈ Q))
      (Finset.filter_subset _ _) (by omega : 1 ≤ s) hQcard p q hpq]
    dsimp [p]
    rw [mul_one_div, div_self hs_pos.ne', one_mul]
  have hsum_good :
      q ^ (s - 1) * (goodQ.card : ℝ) =
        ∑ B ∈ A.powerset,
          w B * ((goodQ.filter (fun Q ↦ (B.filter (· ∈ Q)).card = s - 1)).card : ℝ) := by
    calc q ^ (s - 1) * (goodQ.card : ℝ)
        = ∑ _Q ∈ goodQ, q ^ (s - 1) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ Q ∈ goodQ, ∑ B ∈ A.powerset, (if (B.filter (· ∈ Q)).card = s - 1 then w B else 0) :=
          Finset.sum_congr rfl fun Q hQ ↦ (hQ_eq Q hQ).symm
      _ = ∑ B ∈ A.powerset, ∑ Q ∈ goodQ, (if (B.filter (· ∈ Q)).card = s - 1 then w B else 0) :=
          Finset.sum_comm
      _ = ∑ B ∈ A.powerset,
            w B * ((goodQ.filter (fun Q ↦ (B.filter (· ∈ Q)).card = s - 1)).card : ℝ) := by
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_le :
      q ^ (s - 1) * (goodQ.card : ℝ) ≤
        ∑ B ∈ A.powerset,
          w B * (((affFinset n d).filter (fun Q ↦ (B.filter (· ∈ Q)).card = s - 1)).card : ℝ) := by
    rw [hsum_good]
    refine Finset.sum_le_sum fun B _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn B)
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.filter_subset _ _)))
  have hdiv_le :
      q ^ (s - 1) * flatStat n d s A ≤ ∑ B ∈ A.powerset, w B * flatStat n d (s - 1) B := by
    rw [flatStat_eq_div]
    change q ^ (s - 1) * ((goodQ.card : ℝ) / ((affFinset n d).card : ℝ)) ≤ _
    rw [← mul_div_assoc, div_le_iff₀ haff_pos, Finset.sum_mul]
    refine hsum_le.trans_eq ?_
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    dsimp only [w]
    rw [flatStat_eq_div, mul_assoc, mul_assoc, div_mul_cancel₀ _ haff_pos.ne']
    ring
  calc q ^ (s - 1) * flatStat n d s A
      ≤ ∑ B ∈ A.powerset, w B * flatStat n d (s - 1) B := hdiv_le
    _ ≤ ∑ B ∈ A.powerset, w B * maxFlatStat n d (s - 1) :=
        Finset.sum_le_sum fun B _ ↦
          mul_le_mul_of_nonneg_left (flatStat_le_maxFlatStat n d (s - 1) B) (hw_nn B)
    _ = maxFlatStat n d (s - 1) := by
        rw [← Finset.sum_mul, hw_sum, one_mul]

/-- Asymptotic one-point deletion inequality: for `2 ≤ s`,
`(((s : ℝ) - 1) / (s : ℝ)) ^ (s - 1) * flatLimit d s ≤ flatLimit d (s - 1)`. -/
theorem one_sub_inv_pow_mul_flatLimit_le {d s : ℕ} (hs : 2 ≤ s) :
    (((s : ℝ) - 1) / (s : ℝ)) ^ (s - 1) * flatLimit d s ≤ flatLimit d (s - 1) := by
  have hlhs :
      Tendsto (fun n ↦ (((s : ℝ) - 1) / (s : ℝ)) ^ (s - 1) * maxFlatStat n d s) atTop
        (𝓝 ((((s : ℝ) - 1) / (s : ℝ)) ^ (s - 1) * flatLimit d s)) :=
    (tendsto_maxFlatStat d s).const_mul _
  refine le_of_tendsto_of_tendsto hlhs (tendsto_maxFlatStat d (s - 1)) ?_
  filter_upwards [eventually_ge_atTop d] with n hn
  obtain ⟨A, hA⟩ := exists_eq_maxFlatStat n d s
  rw [← hA]
  exact one_sub_inv_pow_mul_flatStat_le hn hs A

/-- One-point ratio bound (predecessor): for `2 ≤ s` and `s ≤ 2 ^ d`,
`flatLimit d s / flatLimit d (s - 1) ≤ ((s : ℝ) / ((s : ℝ) - 1)) ^ (s - 1) ≤ Real.exp 1`. -/
theorem flatLimit_div_pred_le {d s : ℕ} (hs2 : 2 ≤ s) (hsd : s ≤ 2 ^ d) :
    flatLimit d s / flatLimit d (s - 1) ≤ ((s : ℝ) / ((s : ℝ) - 1)) ^ (s - 1) ∧
      ((s : ℝ) / ((s : ℝ) - 1)) ^ (s - 1) ≤ Real.exp 1 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hsm1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
    linarith
  have hpos_lim : 0 < flatLimit d (s - 1) := flatLimit_pos (by omega : s - 1 ≤ 2 ^ d)
  have hmul : (((s : ℝ) - 1) / (s : ℝ)) ^ (s - 1) * flatLimit d s ≤ flatLimit d (s - 1) :=
    one_sub_inv_pow_mul_flatLimit_le hs2
  have hpow_pos : (0 : ℝ) < (((s : ℝ) - 1) / (s : ℝ)) ^ (s - 1) := by positivity
  have hdiv :
      flatLimit d s / flatLimit d (s - 1) ≤ ((s : ℝ) / ((s : ℝ) - 1)) ^ (s - 1) := by
    rw [div_le_iff₀ hpos_lim]
    have hinv_eq :
        (((s : ℝ) / ((s : ℝ) - 1)) ^ (s - 1)) * ((((s : ℝ) - 1) / (s : ℝ)) ^ (s - 1)) = 1 := by
      rw [← mul_pow]
      have hbase : ((s : ℝ) / ((s : ℝ) - 1)) * (((s : ℝ) - 1) / (s : ℝ)) = 1 := by
        field_simp [hs_pos.ne', hsm1_pos.ne']
      rw [hbase, one_pow]
    calc flatLimit d s
        = ((s : ℝ) / ((s : ℝ) - 1)) ^ (s - 1) *
            ((((s : ℝ) - 1) / (s : ℝ)) ^ (s - 1) * flatLimit d s) := by
          rw [← mul_assoc, hinv_eq, one_mul]
      _ ≤ ((s : ℝ) / ((s : ℝ) - 1)) ^ (s - 1) * flatLimit d (s - 1) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
  have hexp : ((s : ℝ) / ((s : ℝ) - 1)) ^ (s - 1) ≤ Real.exp 1 := by
    have hbase_eq : (s : ℝ) / ((s : ℝ) - 1) = 1 / ((s : ℝ) - 1) + 1 := by
      field_simp [hsm1_pos.ne']
      ring
    have hbase_le : 1 / ((s : ℝ) - 1) + 1 ≤ Real.exp (1 / ((s : ℝ) - 1)) :=
      Real.add_one_le_exp (1 / ((s : ℝ) - 1))
    have hbase_nn : 0 ≤ (s : ℝ) / ((s : ℝ) - 1) := by positivity
    calc ((s : ℝ) / ((s : ℝ) - 1)) ^ (s - 1)
        ≤ (Real.exp (1 / ((s : ℝ) - 1))) ^ (s - 1) :=
          pow_le_pow_left₀ hbase_nn (hbase_eq ▸ hbase_le) (s - 1)
      _ = Real.exp (((s - 1 : ℕ) : ℝ) * (1 / ((s : ℝ) - 1))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp 1 := by
          congr 1
          have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
            push_cast [show 1 ≤ s by omega]
            rfl
          rw [hcast, mul_one_div_cancel hsm1_pos.ne']
  exact ⟨hdiv, hexp⟩

/-- Asymptotic one-point addition inequality: for `s + 2 ≤ 2 ^ d`,
`((((2 ^ d - s : ℕ) : ℝ) - 1) / ((2 ^ d - s : ℕ) : ℝ)) ^ (2 ^ d - s - 1) * flatLimit d s ≤
flatLimit d (s + 1)`. -/
theorem one_sub_inv_pow_mul_flatLimit_le_succ {d s : ℕ} (hsd : s + 2 ≤ 2 ^ d) :
    ((((2 ^ d - s : ℕ) : ℝ) - 1) / ((2 ^ d - s : ℕ) : ℝ)) ^ (2 ^ d - s - 1) * flatLimit d s ≤
      flatLimit d (s + 1) := by
  have h := one_sub_inv_pow_mul_flatLimit_le (d := d) (by omega : 2 ≤ 2 ^ d - s)
  rw [flatLimit_compl (by omega : s ≤ 2 ^ d),
    show 2 ^ d - s - 1 = 2 ^ d - (s + 1) by omega,
    flatLimit_compl (by omega : s + 1 ≤ 2 ^ d)] at h
  exact h

/-- One-point ratio bound (successor): for `s + 2 ≤ 2 ^ d`,
`flatLimit d s / flatLimit d (s + 1) ≤ (((2 ^ d - s : ℕ) : ℝ) / (((2 ^ d - s : ℕ) : ℝ) - 1)) ^
(2 ^ d - s - 1) ≤ Real.exp 1`. -/
theorem flatLimit_div_succ_le {d s : ℕ} (hsd : s + 2 ≤ 2 ^ d) :
    flatLimit d s / flatLimit d (s + 1) ≤
      (((2 ^ d - s : ℕ) : ℝ) / (((2 ^ d - s : ℕ) : ℝ) - 1)) ^ (2 ^ d - s - 1) ∧
      (((2 ^ d - s : ℕ) : ℝ) / (((2 ^ d - s : ℕ) : ℝ) - 1)) ^ (2 ^ d - s - 1) ≤ Real.exp 1 := by
  have h := flatLimit_div_pred_le (d := d) (by omega : 2 ≤ 2 ^ d - s) (Nat.sub_le (2 ^ d) s)
  rw [flatLimit_compl (by omega : s ≤ 2 ^ d),
    show 2 ^ d - s - 1 = 2 ^ d - (s + 1) by omega,
    flatLimit_compl (by omega : s + 1 ≤ 2 ^ d)] at h
  exact h

/-- Lower bound for `s + 1`: when `1 < s < 2 ^ d` and `s = j * 2 ^ k` with `Odd j` and `1 ≤ k`,
`(Real.exp 1)⁻¹ * (1 - 2 ^ (-k)) ≤ flatLimit d (s + 1)`. -/
theorem flatLimit_add_one_ge_exp_inv_mul {d s j k : ℕ} (hs1 : 1 < s) (hsd : s < 2 ^ d)
    (hj : Odd j) (hs_eq : s = j * 2 ^ k) (hk : 1 ≤ k) :
    (Real.exp 1)⁻¹ * (1 - (2 : ℝ) ^ (-(k : ℤ))) ≤ flatLimit d (s + 1) := by
  have h2d_gt : 2 < 2 ^ d := by omega
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd_le : d ≤ 1 := by omega
    have hpow : 2 ^ d ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hd_le
    omega
  have heven_d : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
  have heven_s : 2 ∣ s := hs_eq ▸ dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) j
  have hs2 : s + 2 ≤ 2 ^ d := by omega
  have hratio : flatLimit d s / flatLimit d (s + 1) ≤ Real.exp 1 :=
    (flatLimit_div_succ_le hs2).1.trans (flatLimit_div_succ_le hs2).2
  have hpos_succ : 0 < flatLimit d (s + 1) := flatLimit_pos (by omega : s + 1 ≤ 2 ^ d)
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hmul : flatLimit d s ≤ Real.exp 1 * flatLimit d (s + 1) := (div_le_iff₀ hpos_succ).mp hratio
  have hinv_le : (Real.exp 1)⁻¹ * flatLimit d s ≤ flatLimit d (s + 1) := by
    calc (Real.exp 1)⁻¹ * flatLimit d s
        ≤ (Real.exp 1)⁻¹ * (Real.exp 1 * flatLimit d (s + 1)) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hexp_pos.le)
      _ = flatLimit d (s + 1) := by rw [← mul_assoc, inv_mul_cancel₀ hexp_pos.ne', one_mul]
  have hlb := flatLimit_ge_one_sub_two_pow_neg hj hs_eq hsd.le
  exact (mul_le_mul_of_nonneg_left hlb (inv_nonneg.mpr hexp_pos.le)).trans hinv_le

/-- Lower bound for `s - 1`: when `1 < s < 2 ^ d` and `s = j * 2 ^ k` with `Odd j`,
`(Real.exp 1)⁻¹ * (1 - 2 ^ (-k)) ≤ flatLimit d (s - 1)`. -/
theorem flatLimit_sub_one_ge_exp_inv_mul {d s j k : ℕ} (hs1 : 1 < s) (hsd : s < 2 ^ d)
    (hj : Odd j) (hs_eq : s = j * 2 ^ k) :
    (Real.exp 1)⁻¹ * (1 - (2 : ℝ) ^ (-(k : ℤ))) ≤ flatLimit d (s - 1) := by
  have hratio : flatLimit d s / flatLimit d (s - 1) ≤ Real.exp 1 :=
    (flatLimit_div_pred_le hs1 hsd.le).1.trans (flatLimit_div_pred_le hs1 hsd.le).2
  have hpos_pred : 0 < flatLimit d (s - 1) := flatLimit_pos (by omega : s - 1 ≤ 2 ^ d)
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hmul : flatLimit d s ≤ Real.exp 1 * flatLimit d (s - 1) := (div_le_iff₀ hpos_pred).mp hratio
  have hinv_le : (Real.exp 1)⁻¹ * flatLimit d s ≤ flatLimit d (s - 1) := by
    calc (Real.exp 1)⁻¹ * flatLimit d s
        ≤ (Real.exp 1)⁻¹ * (Real.exp 1 * flatLimit d (s - 1)) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hexp_pos.le)
      _ = flatLimit d (s - 1) := by rw [← mul_assoc, inv_mul_cancel₀ hexp_pos.ne', one_mul]
  have hlb := flatLimit_ge_one_sub_two_pow_neg hj hs_eq hsd.le
  exact (mul_le_mul_of_nonneg_left hlb (inv_nonneg.mpr hexp_pos.le)).trans hinv_le

/-- Combined lower bounds for `s ± 1`: when `1 < s < 2 ^ d` and `s = j * 2 ^ k` with `Odd j`
and `1 ≤ k`, both `flatLimit d (s + 1)` and `flatLimit d (s - 1)` are at least
`(Real.exp 1)⁻¹ * (1 - 2 ^ (-k))`. -/
theorem flatLimit_add_one_and_sub_one_ge_exp_inv_mul {d s j k : ℕ} (hs1 : 1 < s) (hsd : s < 2 ^ d)
    (hj : Odd j) (hs_eq : s = j * 2 ^ k) (hk : 1 ≤ k) :
    (Real.exp 1)⁻¹ * (1 - (2 : ℝ) ^ (-(k : ℤ))) ≤ flatLimit d (s + 1) ∧
      (Real.exp 1)⁻¹ * (1 - (2 : ℝ) ^ (-(k : ℤ))) ≤ flatLimit d (s - 1) :=
  ⟨flatLimit_add_one_ge_exp_inv_mul hs1 hsd hj hs_eq hk,
    flatLimit_sub_one_ge_exp_inv_mul hs1 hsd hj hs_eq⟩

/-- Numerical lower bound for `k ≥ 3`: `(0.2887 : ℝ) < (Real.exp 1)⁻¹ * (1 - 2 ^ (-k))`. -/
theorem exp_inv_mul_one_sub_two_pow_gt_of_ge_three {k : ℕ} (hk : 3 ≤ k) :
    (0.2887 : ℝ) < (Real.exp 1)⁻¹ * (1 - (2 : ℝ) ^ (-(k : ℤ))) := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_inv : (2.7182818286 : ℝ)⁻¹ < (Real.exp 1)⁻¹ :=
    inv_strictAnti₀ hexp_pos Real.exp_one_lt_d9
  have h2k_le : (2 : ℝ) ^ (-(k : ℤ)) ≤ (2 : ℝ) ^ (-(3 : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hsub_ge : (7 / 8 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(k : ℤ)) := by
    norm_num at h2k_le
    rw [zpow_neg, zpow_natCast]
    linarith
  have hnum : (0.2887 : ℝ) < (2.7182818286 : ℝ)⁻¹ * (7 / 8 : ℝ) := by norm_num
  have hmul :
      (2.7182818286 : ℝ)⁻¹ * (7 / 8 : ℝ) < (Real.exp 1)⁻¹ * (1 - (2 : ℝ) ^ (-(k : ℤ))) := by
    calc (2.7182818286 : ℝ)⁻¹ * (7 / 8 : ℝ)
        < (Real.exp 1)⁻¹ * (7 / 8 : ℝ) := mul_lt_mul_of_pos_right hexp_inv (by norm_num)
      _ ≤ (Real.exp 1)⁻¹ * (1 - (2 : ℝ) ^ (-(k : ℤ))) :=
          mul_le_mul_of_nonneg_left hsub_ge (inv_nonneg.mpr hexp_pos.le)
  exact hnum.trans hmul

/-- For `1 < s < 2 ^ d` with `s = j * 2 ^ k`, `Odd j`, and `3 ≤ k`, both `flatLimit d (s + 1)`
and `flatLimit d (s - 1)` strictly exceed `0.2887`. -/
theorem flatLimit_add_one_and_sub_one_gt_of_ge_three {d s j k : ℕ} (hs1 : 1 < s) (hsd : s < 2 ^ d)
    (hj : Odd j) (hs_eq : s = j * 2 ^ k) (hk : 3 ≤ k) :
    (0.2887 : ℝ) < flatLimit d (s + 1) ∧ (0.2887 : ℝ) < flatLimit d (s - 1) := by
  have hge := flatLimit_add_one_and_sub_one_ge_exp_inv_mul hs1 hsd hj hs_eq (by omega)
  have hgt := exp_inv_mul_one_sub_two_pow_gt_of_ge_three hk
  exact ⟨hgt.trans_le hge.1, hgt.trans_le hge.2⟩

end OnePointBounds

end Papers.arxiv_2604_13402
