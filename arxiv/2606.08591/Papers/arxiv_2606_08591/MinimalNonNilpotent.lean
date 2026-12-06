module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashun Kumar, "On the normal subgroups of
   a split extension", arXiv:2606.08591v1, https://arxiv.org/abs/2606.08591v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Formation.Defs
public import Mathlib.GroupTheory.Frattini
public import Papers.arxiv_2606_08591.SplitExtension

import PaperLib.GroupTheory.PGroup.Frattini

/-!
# Normal Subgroups of Finite Minimal Non-Nilpotent Split Extensions

This module formalizes the concluding classification in Section 4 of Prashun Kumar, *On the normal
subgroups of a split extension* (`arXiv:2606.08591`), describing all proper normal subgroups of a
finite minimal non-nilpotent split extension `G = N ⋊[φ] K` with `|N| = p ^ α`, `|K| = q ^ β`, and
`K` cyclic (`p`, `q` primes), proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Concrete counterexamples and non-vacuity witnesses reside in
`Papers.«arxiv-2606.08591».MinimalNonNilpotentWitnesses`.

## Main declarations

* `Papers.«arxiv-2606.08591».centralizerInQ_eq_frattini_of_isMinimalNonNilpotent`:
  `C_K(N) = Φ(K)`.
* `Papers.«arxiv-2606.08591».le_centralizerInN_top_of_lt_top`: any proper `K`-invariant subgroup
  of `N` is centralized by `K`.
* `Papers.«arxiv-2606.08591».centralizerInN_top_eq_frattini_of_isMinimalNonNilpotent`:
  `C_N(K) = Φ(N)`.
* `Papers.«arxiv-2606.08591».frattini_le_center_of_isMinimalNonNilpotent`,
  `Papers.«arxiv-2606.08591».frattini_eq_center_of_not_isMulCommutative`: `Φ(N) ≤ Z(N)` in
  general, with `Φ(N) = Z(N)` whenever `N` is non-abelian.
* `Papers.«arxiv-2606.08591».isMinimalNonNilpotent_of_conj_invariant`: general sufficiency
  criterion for `Group.IsMinimalNonNilpotent (N ⋊[φ] K)`.
* `Papers.«arxiv-2606.08591».thm_normal_subgroups_minimal_non_nilpotent`,
  `Papers.«arxiv-2606.08591».normal_and_lt_top_of_minimal_non_nilpotent_cases`: sharp general
  classification of proper normal subgroups of `N ⋊[φ] K` (for both abelian and non-abelian `N`).
* `Papers.«arxiv-2606.08591».thm_normal_subgroups_minimal_non_nilpotent_of_nonabelian`: verbatim
  `Subgroup.center N` classification when `N` is non-abelian (`¬ IsMulCommutative N`).

## Source correspondence

* Theorem 4.7 (`On_the_normal_subgroups_of_a_split_extension.tex:484-495`) →
  `thm_normal_subgroups_minimal_non_nilpotent`,
  `normal_and_lt_top_of_minimal_non_nilpotent_cases`,
  `thm_normal_subgroups_minimal_non_nilpotent_of_nonabelian`,
  `centralizerInQ_eq_frattini_of_isMinimalNonNilpotent`,
  `centralizerInN_top_eq_frattini_of_isMinimalNonNilpotent`,
  `frattini_le_center_of_isMinimalNonNilpotent`,
  `frattini_eq_center_of_not_isMulCommutative`

## Formalization notes

* In Theorem 4.7 (`On_the_normal_subgroups_of_a_split_extension.tex:488-490`),
  branches `(i)` and `(iii)` write `Z(N)` where O. J. Schmidt's structure theorem gives
  `\Phi(N) = C_N(K)`. When `N` is non-abelian, `\Phi(N) = Z(N)`
  (`frattini_eq_center_of_not_isMulCommutative`), so the published statement holds verbatim
  (`thm_normal_subgroups_minimal_non_nilpotent_of_nonabelian`). When `N` is elementary abelian of
  rank at least `2` (for example `G = V_4 ⋊ C_3 ≅ A_4`), `Z(N) = N` while `\Phi(N) = 1`, and
  proper nontrivial subgroups of `N` are not `K`-invariant and hence not normal in `G` (see
  `counterexample_minimal_non_nilpotent_center_not_normal` in `MinimalNonNilpotentWitnesses.lean`
  and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2606_08591

open PaperLib SemidirectProduct
open scoped commutatorElement

section Helpers

private def semidirectEquivProd {N K : Type*} [Group N] [Group K] (φ : K →* MulAut N) :
    (N ⋊[φ] K) ≃ N × K :=
  ⟨fun g ↦ (g.left, g.right), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def semidirectMulEquivProdOfEqOne {N K : Type*} [Group N] [Group K] {φ : K →* MulAut N}
    (hφ : φ = 1) : (N ⋊[φ] K) ≃* N × K where
  toEquiv := semidirectEquivProd φ
  map_mul' a b := by
    change ((a * b).left, (a * b).right) = (a.left * b.left, a.right * b.right); simp [hφ]

private lemma coprime_prime_pow_of_ne {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (α β : ℕ) : (p ^ α).Coprime (q ^ β) :=
  ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hdvd ↦
    hpq ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp hdvd)).pow α β

private lemma not_isMinimalNonNilpotent_of_card_prime_pow {r γ : ℕ} [Fact r.Prime]
    {N K : Type*} [Group N] [Group K] [Finite N] [Finite K] {φ : K →* MulAut N}
    (hcard : Nat.card N * Nat.card K = r ^ γ) :
    ¬ Group.IsMinimalNonNilpotent (N ⋊[φ] K) := fun hmin ↦ by
  let _ : Finite (N ⋊[φ] K) := Finite.of_equiv (N × K) (semidirectEquivProd φ).symm
  have hG : Nat.card (N ⋊[φ] K) = r ^ γ := by
    rw [Nat.card_congr (semidirectEquivProd φ), Nat.card_prod, hcard]
  exact (Group.isMinimalNonNilpotent_iff.mp hmin).1 (IsPGroup.of_card hG).isNilpotent

private lemma apply_eq_self_of_mem_nilpotent {p q α β : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) {N K : Type*} [Group N] [Group K] {φ : K →* MulAut N}
    (hN_card : Nat.card N = p ^ α) (hK_card : Nat.card K = q ^ β)
    {H : Subgroup (N ⋊[φ] K)} [Group.IsNilpotent H] {n : N} {k : K}
    (hn : (inl n : N ⋊[φ] K) ∈ H) (hk : (inr k : N ⋊[φ] K) ∈ H) : φ k n = n := by
  let x : H := ⟨inl n, hn⟩
  let y : H := ⟨inr k, hk⟩
  have hox : orderOf x ∣ p ^ α := by
    rw [Subgroup.orderOf_mk, orderOf_injective inl inl_injective n, ← hN_card]
    exact orderOf_dvd_natCard n
  have hoy : orderOf y ∣ q ^ β := by
    rw [Subgroup.orderOf_mk, orderOf_injective inr inr_injective k, ← hK_card]
    exact orderOf_dvd_natCard k
  have hcomm : Commute x y := Group.IsNilpotent.commute_of_orderOf_coprime
    (((coprime_prime_pow_of_ne hpq α β).coprime_dvd_left hox).coprime_dvd_right hoy)
  have hl := congr_arg SemidirectProduct.left (congr_arg Subtype.val hcomm.eq)
  simpa [x, y] using hl.symm

/-- For a nontrivial finite cyclic `q`-group `K`, its Frattini subgroup `Φ(K)` is a maximal
subgroup (`IsCoatom (frattini K)`). -/
theorem isCoatom_frattini_of_isCyclic {q : ℕ} [Fact q.Prime] {K : Type*} [Group K]
    [Finite K] [IsCyclic K] [Nontrivial K] (hK : IsPGroup q K) : IsCoatom (frattini K) := by
  have _ : Group.IsNilpotent K := hK.isNilpotent
  obtain hbot_top | ⟨M₀, hM₀, -⟩ := eq_top_or_exists_le_coatom (⊥ : Subgroup K)
  · exact absurd hbot_top bot_ne_top
  · have huniq : ∀ M : Subgroup K, IsCoatom M → M = M₀ := fun M hM ↦
      IsCyclic.subgroup_eq_iff_index_eq.mpr ((hK.isCoatom_iff_index_eq_prime.mp hM).trans
        (hK.isCoatom_iff_index_eq_prime.mp hM₀).symm)
    exact (le_antisymm (frattini_le_coatom hM₀) (le_iInf₂ fun M hM ↦ (huniq M hM).symm.le)) ▸ hM₀

private lemma lt_top_iff_le_frattini_of_isCyclic {q : ℕ} [Fact q.Prime] {K : Type*} [Group K]
    [Finite K] [IsCyclic K] [Nontrivial K] (hK : IsPGroup q K) {H : Subgroup K} :
    H < ⊤ ↔ H ≤ frattini K := by
  have hcoat : IsCoatom (frattini K) := isCoatom_frattini_of_isCyclic hK
  have _ : Group.IsNilpotent K := hK.isNilpotent
  refine ⟨fun hlt ↦ ?_, fun hle ↦ lt_of_le_of_lt hle hcoat.lt_top⟩
  obtain rfl | ⟨M, hM, hHM⟩ := eq_top_or_exists_le_coatom H
  · exact absurd rfl hlt.ne
  · exact IsCyclic.subgroup_eq_iff_index_eq.mpr ((hK.isCoatom_iff_index_eq_prime.mp hM).trans
      (hK.isCoatom_iff_index_eq_prime.mp hcoat).symm) ▸ hHM

private lemma fixed_of_inv_mul_apply_mem_centralizer {p q α β : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) {N K : Type*} [Group N] [Group K]
    (hN_card : Nat.card N = p ^ α) (hK_card : Nat.card K = q ^ β) {φ : K →* MulAut N} {x : N}
    (hx : ∀ k : K, x⁻¹ * φ k x ∈ centralizerInN φ ⊤) (k : K) : φ k x = x := by
  let C : Subgroup N := centralizerInN φ ⊤
  let f : K →* C :=
    { toFun := fun y ↦ ⟨x⁻¹ * φ y x, hx y⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun k₁ k₂ ↦ Subtype.ext <| by
        have hfix := (mem_centralizerInN φ).mp (hx k₂) k₁ trivial
        have hexp : φ k₁ (x⁻¹ * φ k₂ x) = (φ k₁ x)⁻¹ * φ (k₁ * k₂) x := by simp
        calc
          x⁻¹ * φ (k₁ * k₂) x = (x⁻¹ * φ k₁ x) * ((φ k₁ x)⁻¹ * φ (k₁ * k₂) x) := by group
          _ = (x⁻¹ * φ k₁ x) * (x⁻¹ * φ k₂ x) := by rw [← hexp, hfix] }
  have hod_K : orderOf (f k) ∣ q ^ β :=
    (orderOf_map_dvd f k).trans (hK_card ▸ orderOf_dvd_natCard k)
  have hod_N : orderOf (f k) ∣ p ^ α :=
    (orderOf_dvd_natCard (f k)).trans (hN_card ▸ C.card_subgroup_dvd_card)
  have h1 : f k = 1 := orderOf_eq_one_iff.mp <| Nat.dvd_one.mp <|
    (coprime_prime_pow_of_ne hpq.symm β α).gcd_eq_one ▸ Nat.dvd_gcd hod_K hod_N
  exact (inv_mul_eq_one.mp (congr_arg Subtype.val h1)).symm

end Helpers

section SchmidtStructure

variable {p q α β : ℕ} [Fact p.Prime] [Fact q.Prime]
variable {N K : Type*} [Group N] [Group K] [Finite N] [Finite K] {φ : K →* MulAut N}

private lemma ne_and_nontrivial_of_isMinimalNonNilpotent (hN_card : Nat.card N = p ^ α)
    (hK_card : Nat.card K = q ^ β) (hmin : Group.IsMinimalNonNilpotent (N ⋊[φ] K)) :
    p ≠ q ∧ Nontrivial N ∧ Nontrivial K ∧ φ ≠ 1 := by
  refine ⟨fun heq ↦ not_isMinimalNonNilpotent_of_card_prime_pow
    (by rw [hN_card, hK_card, heq, ← pow_add]) hmin, ?_, ?_, fun hφ ↦ ?_⟩
  · by_contra hnt; rw [not_nontrivial_iff_subsingleton] at hnt
    exact not_isMinimalNonNilpotent_of_card_prime_pow
      (by rw [(Nat.card_eq_one_iff_unique (α := N)).mpr ⟨inferInstance, inferInstance⟩,
        one_mul, hK_card]) hmin
  · by_contra hnt; rw [not_nontrivial_iff_subsingleton] at hnt
    exact not_isMinimalNonNilpotent_of_card_prime_pow
      (by rw [(Nat.card_eq_one_iff_unique (α := K)).mpr ⟨inferInstance, inferInstance⟩,
        mul_one, hN_card]) hmin
  · have _ : Group.IsNilpotent N := (IsPGroup.of_card hN_card).isNilpotent
    have _ : Group.IsNilpotent K := (IsPGroup.of_card hK_card).isNilpotent
    exact (Group.isMinimalNonNilpotent_iff.mp hmin).1
      (Group.nilpotent_of_mulEquiv (semidirectMulEquivProdOfEqOne hφ).symm)

/-- In a minimal non-nilpotent split extension `N ⋊[φ] K` with `|N| = p ^ α`, `|K| = q ^ β`, and
`K` cyclic, the kernel `C_K(N)` of `φ` coincides with the Frattini subgroup `Φ(K)`. -/
theorem centralizerInQ_eq_frattini_of_isMinimalNonNilpotent [IsCyclic K]
    (hN_card : Nat.card N = p ^ α) (hK_card : Nat.card K = q ^ β)
    (hmin : Group.IsMinimalNonNilpotent (N ⋊[φ] K)) : centralizerInQ φ = frattini K := by
  obtain ⟨hpq, -, _, hφ⟩ := ne_and_nontrivial_of_isMinimalNonNilpotent hN_card hK_card hmin
  have hK : IsPGroup q K := IsPGroup.of_card hK_card
  refine le_antisymm ?_ ?_
  · rw [← lt_top_iff_le_frattini_of_isCyclic hK, lt_top_iff_ne_top]
    exact fun htop ↦ hφ <| MonoidHom.ext fun k ↦ MulEquiv.ext fun n ↦ by
      rw [(mem_centralizerInQ φ).mp (htop ▸ Subgroup.mem_top k)]; rfl
  · let H : Subgroup (N ⋊[φ] K) := semiProdSubgroup φ ⊤ (frattini K)
    have hH_lt : H < ⊤ := lt_top_iff_ne_top.mpr fun hH_top ↦ by
      have hc : H.comap inr = frattini K := comap_inr_semiProdSubgroup φ ⊤ (frattini K)
      rw [hH_top, Subgroup.comap_top] at hc
      exact (isCoatom_frattini_of_isCyclic hK).1 hc.symm
    have _ : Group.IsNilpotent H := (Group.isMinimalNonNilpotent_iff.mp hmin).2 H hH_lt
    intro k hk; rw [mem_centralizerInQ]; ext n
    exact apply_eq_self_of_mem_nilpotent hpq hN_card hK_card
      (inl_mem_semiProdSubgroup φ (Subgroup.mem_top n)) (inr_mem_semiProdSubgroup φ hk)

/-- In a minimal non-nilpotent split extension `N ⋊[φ] K` with `|N| = p ^ α` and `|K| = q ^ β`,
every proper `K`-invariant subgroup `M < ⊤` of `N` satisfies `M ≤ C_N(K)`. -/
theorem le_centralizerInN_top_of_lt_top (hN_card : Nat.card N = p ^ α)
    (hK_card : Nat.card K = q ^ β) (hmin : Group.IsMinimalNonNilpotent (N ⋊[φ] K))
    {M : Subgroup N} (hM_lt : M < ⊤) (hM_act : ∀ k : K, ∀ m ∈ M, φ k m ∈ M) :
    M ≤ centralizerInN φ ⊤ := by
  obtain ⟨hpq, -, -, -⟩ := ne_and_nontrivial_of_isMinimalNonNilpotent hN_card hK_card hmin
  let H : Subgroup (N ⋊[φ] K) := semiProdSubgroup φ M ⊤
  have hH_lt : H < ⊤ := lt_top_iff_ne_top.mpr fun hH_top ↦ by
    have hc : H.comap inl = M :=
      comap_inl_semiProdSubgroup φ (Q' := (⊤ : Subgroup K)) (fun k _ m hm ↦ hM_act k m hm)
    rw [hH_top, Subgroup.comap_top] at hc; exact hM_lt.ne hc.symm
  have _ : Group.IsNilpotent H := (Group.isMinimalNonNilpotent_iff.mp hmin).2 H hH_lt
  exact fun m hm ↦ (mem_centralizerInN φ).mpr fun k _ ↦
    apply_eq_self_of_mem_nilpotent hpq hN_card hK_card
      (inl_mem_semiProdSubgroup φ hm) (inr_mem_semiProdSubgroup φ (Subgroup.mem_top k))

private lemma commutator_inl_inr_eq_map_inl_top (hN_card : Nat.card N = p ^ α)
    (hK_card : Nat.card K = q ^ β) (hmin : Group.IsMinimalNonNilpotent (N ⋊[φ] K)) :
    ⁅(⊤ : Subgroup N).map (inl : N →* N ⋊[φ] K),
      (⊤ : Subgroup K).map (inr : K →* N ⋊[φ] K)⁆ =
      (⊤ : Subgroup N).map (inl : N →* N ⋊[φ] K) := by
  obtain ⟨hpq, -, -, hφ⟩ := ne_and_nontrivial_of_isMinimalNonNilpotent hN_card hK_card hmin
  let A : Subgroup (N ⋊[φ] K) := (⊤ : Subgroup N).map (inl : N →* N ⋊[φ] K)
  let B : Subgroup (N ⋊[φ] K) := (⊤ : Subgroup K).map (inr : K →* N ⋊[φ] K)
  let C : Subgroup (N ⋊[φ] K) := ⁅A, B⁆
  have hC_le : C ≤ A := Subgroup.commutator_le.mpr fun _ ⟨n, _, hn⟩ _ ⟨k, _, hk⟩ ↦ by
    rw [← hn, ← hk, commutator_inl_inr]; exact ⟨_, trivial, rfl⟩
  let N₁ : Subgroup N := C.comap inl
  have hN₁_map : N₁.map (inl : N →* N ⋊[φ] K) = C := by
    rw [Subgroup.map_comap_eq, MonoidHom.range_eq_map, inf_of_le_right hC_le]
  have hN₁_norm : (N₁.map (inl : N →* N ⋊[φ] K)).Normal := hN₁_map ▸ normal_commutator_inl_inr
  have hN₁_act : ∀ k : K, ∀ n ∈ N₁, φ k n ∈ N₁ := ((normal_map_inl_iff N₁).mp hN₁_norm).2
  suffices hN₁_top : N₁ = ⊤ by change C = A; rw [← hN₁_map, hN₁_top]
  by_contra hN₁_ne
  have hN₁_le : N₁ ≤ centralizerInN φ ⊤ :=
    le_centralizerInN_top_of_lt_top hN_card hK_card hmin (lt_top_iff_ne_top.mpr hN₁_ne) hN₁_act
  refine hφ (MonoidHom.ext fun k ↦ MulEquiv.ext fun n ↦ ?_)
  refine fixed_of_inv_mul_apply_mem_centralizer hpq hN_card hK_card (fun y ↦ hN₁_le ?_) k
  change inl (n⁻¹ * φ y n) ∈ C
  rw [show n⁻¹ * φ y n = n⁻¹ * (φ y n⁻¹)⁻¹ by simp, ← commutator_inl_inr]
  exact Subgroup.commutator_mem_commutator ⟨n⁻¹, trivial, rfl⟩ ⟨y, trivial, rfl⟩

/-- In a minimal non-nilpotent split extension `N ⋊[φ] K` with `|N| = p ^ α` and `|K| = q ^ β`,
the centralizer `C_N(K)` equals the Frattini subgroup `Φ(N)`. -/
theorem centralizerInN_top_eq_frattini_of_isMinimalNonNilpotent (hN_card : Nat.card N = p ^ α)
    (hK_card : Nat.card K = q ^ β) (hmin : Group.IsMinimalNonNilpotent (N ⋊[φ] K)) :
    centralizerInN φ ⊤ = frattini N := by
  obtain ⟨hpq, _, -, -⟩ := ne_and_nontrivial_of_isMinimalNonNilpotent hN_card hK_card hmin
  have hN : IsPGroup p N := IsPGroup.of_card hN_card
  have hfrat_lt : frattini N < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
    bot_ne_top (frattini_nongenerating (G := N) (by rw [bot_sup_eq, htop]))
  have hfrat_act : ∀ k : K, ∀ m ∈ frattini N, φ k m ∈ frattini N := fun k m hm ↦ by
    rw [← (frattini_characteristic (G := N)).fixed (φ k)⁻¹]
    simpa [Subgroup.mem_comap] using hm
  refine le_antisymm (fun c hc ↦ ?_)
    (le_centralizerInN_top_of_lt_top hN_card hK_card hmin hfrat_lt hfrat_act)
  have _ : IsMulCommutative (N ⧸ frattini N) := hN.isMulCommutative_quotient_frattini
  let _ : CommGroup (N ⧸ frattini N) :=
    { (inferInstance : Group (N ⧸ frattini N)) with mul_comm := mul_comm' }
  let _ : Fintype K := Fintype.ofFinite K
  let ψ : K →* MulAut (N ⧸ frattini N) := (MulAut.mapQuotient (frattini N)).comp φ
  let μ : (N ⧸ frattini N) →* (N ⧸ frattini N) :=
    { toFun := fun v ↦ ∏ k : K, ψ k v
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp [Finset.prod_mul_distrib] }
  let μN : N →* (N ⧸ frattini N) := μ.comp (QuotientGroup.mk' (frattini N))
  have hcomm_le : ⁅(⊤ : Subgroup N).map (inl : N →* N ⋊[φ] K),
      (⊤ : Subgroup K).map (inr : K →* N ⋊[φ] K)⁆ ≤ μN.ker.map inl := by
    rw [Subgroup.commutator_le]
    rintro _ ⟨n, -, rfl⟩ _ ⟨k₀, -, rfl⟩
    rw [commutator_inl_inr]
    refine ⟨n * (φ k₀ n)⁻¹, MonoidHom.mem_ker.mpr ?_, rfl⟩
    have hinv : ∏ k : K, ψ k (ψ k₀ (n : N ⧸ frattini N)) = ∏ k : K, ψ k (n : N ⧸ frattini N) :=
      (Finset.prod_congr rfl fun k _ ↦ by simp [← MulAut.mul_apply, ← map_mul]).trans
        (Equiv.prod_comp (Equiv.mulRight k₀) fun k ↦ ψ k (n : N ⧸ frattini N))
    have hmk : QuotientGroup.mk' (frattini N) (n * (φ k₀ n)⁻¹) =
        (n : N ⧸ frattini N) * (ψ k₀ (n : N ⧸ frattini N))⁻¹ := by
      simp [ψ]
    change μ (QuotientGroup.mk' (frattini N) (n * (φ k₀ n)⁻¹)) = 1
    rw [hmk, map_mul, map_inv]
    exact mul_inv_eq_one.mpr hinv.symm
  rw [commutator_inl_inr_eq_map_inl_top hN_card hK_card hmin] at hcomm_le
  rcases hcomm_le ⟨c, Subgroup.mem_top c, rfl⟩ with ⟨m, hm, heq⟩
  have hμc : μ (c : N ⧸ frattini N) = 1 := MonoidHom.mem_ker.mp (inl_injective heq ▸ hm)
  have hpow_q : (c : N ⧸ frattini N) ^ (q ^ β) = 1 := by
    have hcongr : (∏ k : K, ψ k (c : N ⧸ frattini N)) = ∏ _ : K, (c : N ⧸ frattini N) :=
      Finset.prod_congr rfl fun k _ ↦ by
        simp [ψ, (mem_centralizerInN φ).mp hc k trivial]
    have hconst : μ (c : N ⧸ frattini N) = (c : N ⧸ frattini N) ^ (q ^ β) := by
      change (∏ k : K, ψ k (c : N ⧸ frattini N)) = (c : N ⧸ frattini N) ^ (q ^ β)
      rw [hcongr, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hK_card]
    exact hconst ▸ hμc
  have hcop : (q ^ β).Coprime p := by simpa using coprime_prime_pow_of_ne hpq.symm β 1
  exact (QuotientGroup.eq_one_iff c).mp <| orderOf_eq_one_iff.mp <| Nat.dvd_one.mp <|
    hcop.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow_q)
      (orderOf_dvd_of_pow_eq_one (hN.mk_quotient_frattini_pow_eq_one c))

/-- In a minimal non-nilpotent split extension `N ⋊[φ] K` with `|N| = p ^ α` and `|K| = q ^ β`,
the Frattini subgroup `Φ(N)` is contained in the center `Z(N)` of `N`. -/
theorem frattini_le_center_of_isMinimalNonNilpotent (hN_card : Nat.card N = p ^ α)
    (hK_card : Nat.card K = q ^ β) (hmin : Group.IsMinimalNonNilpotent (N ⋊[φ] K)) :
    frattini N ≤ Subgroup.center N := by
  let A : Subgroup (N ⋊[φ] K) := (⊤ : Subgroup N).map (inl : N →* N ⋊[φ] K)
  let B : Subgroup (N ⋊[φ] K) := (⊤ : Subgroup K).map (inr : K →* N ⋊[φ] K)
  let F : Subgroup (N ⋊[φ] K) := (frattini N).map (inl : N →* N ⋊[φ] K)
  have hcent := centralizerInN_top_eq_frattini_of_isMinimalNonNilpotent hN_card hK_card hmin
  have hFB : ⁅F, B⁆ = ⊥ := eq_bot_iff.mpr <| Subgroup.commutator_le.mpr
    fun _ ⟨m, hm, hm_eq⟩ _ ⟨k, _, hk_eq⟩ ↦ by
      rw [← hm_eq, ← hk_eq, commutator_inl_inr, (mem_centralizerInN φ).mp (hcent ▸ hm) k trivial,
        mul_inv_cancel, map_one]
      exact Subgroup.one_mem ⊥
  have hfrat_norm : (frattini N).Normal := inferInstance
  have hFA_le : ⁅F, A⁆ ≤ F := Subgroup.commutator_le.mpr fun _ ⟨m, hm, hm_eq⟩ _ ⟨n, _, hn_eq⟩ ↦ by
    rw [← hm_eq, ← hn_eq, ← map_commutatorElement]
    refine ⟨⁅m, n⁆, ?_, rfl⟩
    rw [commutatorElement_def]
    simpa [mul_assoc] using
      (frattini N).mul_mem hm (hfrat_norm.conj_mem m⁻¹ ((frattini N).inv_mem hm) n)
  have h1 : ⁅⁅B, F⁆, A⁆ = ⊥ := by
    rw [Subgroup.commutator_comm B F, hFB, eq_bot_iff, Subgroup.commutator_le]
    rintro _ hx _ -; simp [Subgroup.mem_bot.mp hx, commutatorElement_def]
  have h2 : ⁅⁅F, A⁆, B⁆ = ⊥ :=
    le_bot_iff.mp ((Subgroup.commutator_mono_left hFA_le).trans hFB.le)
  have h3 : ⁅A, F⁆ = ⊥ := by
    have hrot := Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2
    rwa [commutator_inl_inr_eq_map_inl_top hN_card hK_card hmin] at hrot
  intro m hm; rw [Subgroup.mem_center_iff]; intro n
  have hc : ⁅(inl n : N ⋊[φ] K), (inl m : N ⋊[φ] K)⁆ = 1 :=
    Subgroup.mem_bot.mp (h3 ▸ Subgroup.commutator_mem_commutator ⟨n, trivial, rfl⟩ ⟨m, hm, rfl⟩)
  rw [← map_commutatorElement] at hc
  exact commutatorElement_eq_one_iff_mul_comm.mp (inl_injective hc)

/-- In a minimal non-nilpotent split extension `N ⋊[φ] K` with `|N| = p ^ α`, `|K| = q ^ β`, and
`N` non-abelian (`¬ IsMulCommutative N`), `Φ(N) = Z(N)`. -/
theorem frattini_eq_center_of_not_isMulCommutative (hN_card : Nat.card N = p ^ α)
    (hK_card : Nat.card K = q ^ β) (hmin : Group.IsMinimalNonNilpotent (N ⋊[φ] K))
    (hnc : ¬ IsMulCommutative N) : frattini N = Subgroup.center N := by
  refine le_antisymm (frattini_le_center_of_isMinimalNonNilpotent hN_card hK_card hmin) ?_
  have hZ_lt : Subgroup.center N < ⊤ :=
    lt_top_iff_ne_top.mpr (mt Subgroup.center_eq_top_iff.mp hnc)
  have hZ_act : ∀ k : K, ∀ z ∈ Subgroup.center N, φ k z ∈ Subgroup.center N := fun k z hz ↦ by
    rw [← (Subgroup.centerCharacteristic (G := N)).fixed (φ k)⁻¹]
    simpa [Subgroup.mem_comap] using hz
  exact centralizerInN_top_eq_frattini_of_isMinimalNonNilpotent hN_card hK_card hmin ▸
    le_centralizerInN_top_of_lt_top hN_card hK_card hmin hZ_lt hZ_act

private lemma map_frattini_le_center [IsCyclic K] (hN_card : Nat.card N = p ^ α)
    (hK_card : Nat.card K = q ^ β) (hmin : Group.IsMinimalNonNilpotent (N ⋊[φ] K)) :
    (frattini N).map (inl : N →* N ⋊[φ] K) ≤ Subgroup.center (N ⋊[φ] K) ∧
    (frattini K).map (inr : K →* N ⋊[φ] K) ≤ Subgroup.center (N ⋊[φ] K) := by
  have hCQ := centralizerInQ_eq_frattini_of_isMinimalNonNilpotent hN_card hK_card hmin
  have hCN := centralizerInN_top_eq_frattini_of_isMinimalNonNilpotent hN_card hK_card hmin
  have hZ := frattini_le_center_of_isMinimalNonNilpotent hN_card hK_card hmin
  have _ : IsMulCommutative K := ⟨⟨(IsCyclic.commGroup (α := K)).mul_comm⟩⟩
  refine ⟨?_, ?_⟩
  · rintro _ ⟨m, hm, rfl⟩; rw [Subgroup.mem_center_iff]; intro g
    ext <;> simp [(mem_centralizerInN φ).mp (hCN ▸ hm) g.right trivial,
      Subgroup.mem_center_iff.mp (hZ hm) g.left]
  · rintro _ ⟨k, hk, rfl⟩; rw [Subgroup.mem_center_iff]; intro g
    ext
    · simp [(mem_centralizerInQ φ).mp (hCQ ▸ hk)]
    · simpa using mul_comm' g.right k

/-- Sufficiency criterion for `N ⋊[φ] K` (`|N| = p ^ α`, `|K| = q ^ β`, `p ≠ q`, `K` cyclic) to
be minimal non-nilpotent: if `C_K(N) = Φ(K)`, `Φ(N) ≤ Z(N) ∩ C_N(K)`, and every `k₀`-conjugate-
invariant subgroup `M ≤ N` lies in `Φ(N)` or equals `⊤`, then `Group.IsMinimalNonNilpotent
(N ⋊[φ] K)`. -/
theorem isMinimalNonNilpotent_of_conj_invariant [IsCyclic K] [Nontrivial K] (hpq : p ≠ q)
    (hN_card : Nat.card N = p ^ α) (hK_card : Nat.card K = q ^ β)
    (hCQ : centralizerInQ φ = frattini K)
    (hfrat_Z : frattini N ≤ Subgroup.center N)
    (hfrat_C : frattini N ≤ centralizerInN φ ⊤) (k₀ : K)
    (hirr : ∀ M : Subgroup N,
      (∀ m ∈ M, ∃ n : N, n * φ k₀ m * n⁻¹ ∈ M) → M ≤ frattini N ∨ M = ⊤) :
    Group.IsMinimalNonNilpotent (N ⋊[φ] K) := by
  have hN : IsPGroup p N := IsPGroup.of_card hN_card
  have hK : IsPGroup q K := IsPGroup.of_card hK_card
  have _ : Group.IsNilpotent N := hN.isNilpotent
  have _ : Group.IsNilpotent K := hK.isNilpotent
  rw [Group.isMinimalNonNilpotent_iff]
  refine ⟨fun hG_nil ↦ ?_, fun H hH_lt ↦ ?_⟩
  · have hCQ_lt : centralizerInQ φ < ⊤ := hCQ ▸ (isCoatom_frattini_of_isCyclic hK).lt_top
    have hnot_top : ¬ ∀ k : K, k ∈ centralizerInQ φ :=
      fun hall ↦ hCQ_lt.ne ((Subgroup.eq_top_iff' _).mpr hall)
    push Not at hnot_top; obtain ⟨k, hk⟩ := hnot_top
    have hnot_fix : ¬ ∀ n : N, φ k n = n :=
      fun hall ↦ mt (mem_centralizerInQ φ).mpr hk (MulEquiv.ext hall)
    push Not at hnot_fix; obtain ⟨n, hn⟩ := hnot_fix
    exact hn (apply_eq_self_of_mem_nilpotent hpq hN_card hK_card
      (Subgroup.mem_top (inl n)) (Subgroup.mem_top (inr k)))
  · let R : Subgroup K := H.map rightHom
    rcases eq_or_lt_of_le (le_top : R ≤ ⊤) with hR_top | hR_lt
    · let M : Subgroup N := H.comap inl
      have hM_ne_top : M ≠ ⊤ := fun hM_top ↦ hH_lt.ne <| (Subgroup.eq_top_iff' H).mpr fun g ↦ by
        rcases (hR_top.symm ▸ Subgroup.mem_top g.right : g.right ∈ R) with ⟨h, hh, hright⟩
        have hl_h : (inl h.left : N ⋊[φ] K) ∈ H :=
          show h.left ∈ M from hM_top ▸ Subgroup.mem_top h.left
        have hl_g : (inl g.left : N ⋊[φ] K) ∈ H :=
          show g.left ∈ M from hM_top ▸ Subgroup.mem_top g.left
        have heq : (inl h.left : N ⋊[φ] K)⁻¹ * h = inr g.right := by ext <;> simp [← hright]
        rw [← inl_left_mul_inr_right g]
        exact H.mul_mem hl_g (heq ▸ H.mul_mem (H.inv_mem hl_h) hh)
      have hM_le_frat : M ≤ frattini N := (hirr M fun m hm ↦ by
        rcases (hR_top.symm ▸ Subgroup.mem_top k₀ : k₀ ∈ R) with ⟨h, hh, hright⟩
        have hconj_eq : h * inl m * h⁻¹ = inl (h.left * φ k₀ m * h.left⁻¹) := by
          ext <;> simp [← hright, mul_assoc]
        exact ⟨h.left, show inl (h.left * φ k₀ m * h.left⁻¹) ∈ H by
          rw [← hconj_eq]; exact H.mul_mem (H.mul_mem hh hm) (H.inv_mem hh)⟩
        ).resolve_right hM_ne_top
      refine Subgroup.isNilpotent_of_ker_le_center (rightHom.domRestrict H) fun x hx ↦ ?_
      have hxr : x.1.right = 1 := MonoidHom.mem_ker.mp hx
      have hxl_eq : (inl x.1.left : N ⋊[φ] K) = x.1 := by
        conv_rhs => rw [← inl_left_mul_inr_right x.1, hxr, map_one, mul_one]
      have hxl_frat : x.1.left ∈ frattini N := hM_le_frat (hxl_eq.symm ▸ x.2)
      rw [Subgroup.mem_center_iff]; intro y; refine Subtype.ext ?_
      change y.1 * x.1 = x.1 * y.1; rw [← hxl_eq]
      ext <;> simp [(mem_centralizerInN φ).mp (hfrat_C hxl_frat) y.1.right trivial,
        Subgroup.mem_center_iff.mp (hfrat_Z hxl_frat) y.1.left]
    · have hR_le : R ≤ centralizerInQ φ :=
        hCQ.symm ▸ (lt_top_iff_le_frattini_of_isCyclic hK).mp hR_lt
      let Z : Subgroup (N ⋊[φ] K) := semiProdSubgroup φ ⊤ (centralizerInQ φ)
      have hmemZ : ∀ z : N ⋊[φ] K, z ∈ Z ↔ z.right ∈ centralizerInQ φ := fun z ↦ by
        simpa using mem_semiProdSubgroup_iff φ (N' := ⊤) (Q' := centralizerInQ φ)
          (fun _ _ _ _ ↦ Subgroup.mem_top _) z
      have hHZ : H ≤ Z := fun h hh ↦ (hmemZ h).mpr (hR_le ⟨h, hh, rfl⟩)
      let e : (N × centralizerInQ φ) ≃* Z :=
        { toFun := fun p ↦ ⟨inl p.1 * inr p.2.1, (hmemZ _).mpr (by simp)⟩
          invFun := fun z ↦ (z.1.left, ⟨z.1.right, (hmemZ z.1).mp z.2⟩)
          left_inv := fun p ↦ Prod.ext (by simp) (Subtype.ext (by simp))
          right_inv := fun z ↦ Subtype.ext (inl_left_mul_inr_right z.1)
          map_mul' := fun p₁ p₂ ↦ Subtype.ext <| by
            ext <;> simp [(mem_centralizerInQ φ).mp p₁.2.2, mul_assoc] }
      have _ : Group.IsNilpotent Z := Group.nilpotent_of_mulEquiv e
      exact Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hHZ)

end SchmidtStructure

section MainClassification

variable {p q α β : ℕ} [Fact p.Prime] [Fact q.Prime]
variable {N K : Type*} [Group N] [Group K] [Finite N] [Finite K] [IsCyclic K]
variable {φ : K →* MulAut N}

/-- Every subgroup `S` of a minimal non-nilpotent split extension `N ⋊[φ] K` (`|N| = p ^ α`,
`|K| = q ^ β`, `K` cyclic) falling into one of the three classification families — (1) `S = N` or
`S ≤ Φ(N)`, (2) `S ≤ Φ(K)`, or (3) `S = N' ⋊ K'` with `(N' = N ∨ N' ≤ Φ(N))` and `K' ≤ Φ(K)` — is
both a proper subgroup (`S < ⊤`) and normal in `N ⋊[φ] K`. -/
theorem normal_and_lt_top_of_minimal_non_nilpotent_cases
    (hN_card : Nat.card N = p ^ α) (hK_card : Nat.card K = q ^ β)
    (hmin : Group.IsMinimalNonNilpotent (N ⋊[φ] K)) {S : Subgroup (N ⋊[φ] K)}
    (hS : (S = (⊤ : Subgroup N).map inl ∨ S ≤ (frattini N).map inl) ∨
      S ≤ (frattini K).map inr ∨
      (∃ (N' : Subgroup N) (K' : Subgroup K),
        S = semiProdSubgroup φ N' K' ∧ (N' = ⊤ ∨ N' ≤ frattini N) ∧ K' ≤ frattini K)) :
    S < ⊤ ∧ S.Normal := by
  obtain ⟨-, _, _, -⟩ := ne_and_nontrivial_of_isMinimalNonNilpotent hN_card hK_card hmin
  have hK : IsPGroup q K := IsPGroup.of_card hK_card
  obtain ⟨hfratN_Z, hfratK_Z⟩ := map_frattini_le_center hN_card hK_card hmin
  have hN_lt_top : (⊤ : Subgroup N).map (inl : N →* N ⋊[φ] K) < ⊤ :=
    lt_top_iff_ne_top.mpr fun htop ↦ by
      obtain ⟨k, hk⟩ := exists_ne (1 : K)
      rcases (htop ▸ Subgroup.mem_top (inr k) : (inr k : N ⋊[φ] K) ∈ (⊤ : Subgroup N).map inl)
        with ⟨_, -, heq⟩
      exact hk (by simpa using (congr_arg SemidirectProduct.right heq).symm)
  have hmax_lt_top : semiProdSubgroup φ ⊤ (frattini K) < ⊤ :=
    lt_top_iff_ne_top.mpr fun htop ↦ by
      have hc : (semiProdSubgroup φ ⊤ (frattini K)).comap inr = frattini K :=
        comap_inr_semiProdSubgroup φ ⊤ (frattini K)
      rw [htop, Subgroup.comap_top] at hc
      exact (isCoatom_frattini_of_isCyclic hK).1 hc.symm
  rcases hS with (rfl | hleN) | hleK | ⟨N', K', rfl, hN'_cases, hK'_le⟩
  · exact ⟨hN_lt_top, normal_map_inl_top⟩
  · exact ⟨lt_of_le_of_lt (hleN.trans (Subgroup.map_mono le_top)) hN_lt_top,
      Subgroup.normal_of_le_center (hleN.trans hfratN_Z)⟩
  · have hle_max : S ≤ semiProdSubgroup φ ⊤ (frattini K) := by
      rw [semiProdSubgroup_def]; exact hleK.trans le_sup_right
    exact ⟨lt_of_le_of_lt hle_max hmax_lt_top, Subgroup.normal_of_le_center (hleK.trans hfratK_Z)⟩
  · have hle_max : semiProdSubgroup φ N' K' ≤ semiProdSubgroup φ ⊤ (frattini K) := by
      rw [semiProdSubgroup_def, semiProdSubgroup_def]
      exact sup_le_sup (Subgroup.map_mono le_top) (Subgroup.map_mono hK'_le)
    have _ : (K'.map (inr : K →* N ⋊[φ] K)).Normal :=
      Subgroup.normal_of_le_center ((Subgroup.map_mono hK'_le).trans hfratK_Z)
    have _ : (N'.map (inl : N →* N ⋊[φ] K)).Normal :=
      hN'_cases.elim (fun h ↦ h ▸ normal_map_inl_top)
        (fun h ↦ Subgroup.normal_of_le_center ((Subgroup.map_mono h).trans hfratN_Z))
    refine ⟨lt_of_le_of_lt hle_max hmax_lt_top, ?_⟩
    rw [semiProdSubgroup_def]; exact Subgroup.sup_normal (N'.map inl) (K'.map inr)

/-- Classification of proper normal subgroups of a finite minimal non-nilpotent split extension
`G = N ⋊[φ] K` with `|N| = p ^ α`, `|K| = q ^ β`, and `K` cyclic (valid for both abelian and
non-abelian `N`): a proper subgroup `S < ⊤` is normal in `G` if and only if
1. `S = N` or `S ≤ Φ(N)`,
2. `S ≤ Φ(K)`, or
3. `S = N' × K'` (generated by commuting subgroups `N' ≤ N` and `K' ≤ K`) with
   `(N' = N ∨ N' ≤ Φ(N))` and `K' ≤ Φ(K)`. -/
theorem thm_normal_subgroups_minimal_non_nilpotent
    (hN_card : Nat.card N = p ^ α) (hK_card : Nat.card K = q ^ β)
    (hmin : Group.IsMinimalNonNilpotent (N ⋊[φ] K)) {S : Subgroup (N ⋊[φ] K)} (hS_lt : S < ⊤) :
    S.Normal ↔
      (S = (⊤ : Subgroup N).map inl ∨ S ≤ (frattini N).map inl) ∨
      S ≤ (frattini K).map inr ∨
      (∃ (N' : Subgroup N) (K' : Subgroup K),
        S = semiProdSubgroup φ N' K' ∧
        (∀ x ∈ N', ∀ y ∈ K', Commute (inl x : N ⋊[φ] K) (inr y)) ∧
        (N' = ⊤ ∨ N' ≤ frattini N) ∧ K' ≤ frattini K) := by
  obtain ⟨hpq, -, _, -⟩ := ne_and_nontrivial_of_isMinimalNonNilpotent hN_card hK_card hmin
  have _ : Group.IsNilpotent N := (IsPGroup.of_card hN_card).isNilpotent
  have hK : IsPGroup q K := IsPGroup.of_card hK_card
  have hCQ := centralizerInQ_eq_frattini_of_isMinimalNonNilpotent hN_card hK_card hmin
  have hCN := centralizerInN_top_eq_frattini_of_isMinimalNonNilpotent hN_card hK_card hmin
  have hcop : Nat.Coprime (Nat.card N) (Nat.card K) :=
    hN_card ▸ hK_card ▸ coprime_prime_pow_of_ne hpq α β
  constructor
  · intro hS_norm
    rcases (thm_normal_subgroup_of_split_extension_of_solvable hcop (Or.inl inferInstance) S).mp
      hS_norm with ⟨N', rfl, -, hN'_act⟩ | ⟨K', rfl, hK'_cent, -⟩ |
        ⟨N', K', rfl, hN'_G, htrans, -⟩
    · exact Or.inl <| (eq_or_lt_of_le (le_top : N' ≤ ⊤)).imp (fun h ↦ by rw [h]) fun hN'_lt ↦
        Subgroup.map_mono
          (hCN ▸ le_centralizerInN_top_of_lt_top hN_card hK_card hmin hN'_lt hN'_act)
    · exact Or.inr (Or.inl (Subgroup.map_mono (hCQ ▸ hK'_cent)))
    · right; right
      obtain ⟨_, hN'_act⟩ := (normal_map_inl_iff N').mp hN'_G
      have hK'_lt : K' < ⊤ := (eq_or_lt_of_le (le_top : K' ≤ ⊤)).resolve_left fun htop ↦ by
        rw [htop, hCN, containsTransversal_iff_sup_eq_top] at htrans
        rw [htop, frattini_nongenerating htrans, semiProdSubgroup_top_top] at hS_lt
        exact hS_lt.ne rfl
      have hK'_le : K' ≤ frattini K := (lt_top_iff_le_frattini_of_isCyclic hK).mp hK'_lt
      have hcomm : ∀ x ∈ N', ∀ y ∈ K', Commute (inl x : N ⋊[φ] K) (inr y) := fun x _ y hy ↦ by
        rw [commute_iff_eq]; ext <;> simp [(mem_centralizerInQ φ).mp (hCQ ▸ hK'_le hy)]
      have hN'_cases : N' = ⊤ ∨ N' ≤ frattini N :=
        (eq_or_lt_of_le (le_top : N' ≤ ⊤)).imp id fun hN'_lt ↦
          hCN ▸ le_centralizerInN_top_of_lt_top hN_card hK_card hmin hN'_lt hN'_act
      exact ⟨N', K', rfl, hcomm, hN'_cases, hK'_le⟩
  · rintro (h1 | h2 | ⟨N', K', rfl, -, hN'_cases, hK'_le⟩)
    · exact (normal_and_lt_top_of_minimal_non_nilpotent_cases hN_card hK_card hmin (Or.inl h1)).2
    · exact (normal_and_lt_top_of_minimal_non_nilpotent_cases hN_card hK_card hmin
        (Or.inr (Or.inl h2))).2
    · exact (normal_and_lt_top_of_minimal_non_nilpotent_cases hN_card hK_card hmin
        (Or.inr (Or.inr ⟨N', K', rfl, hN'_cases, hK'_le⟩))).2

/-- Classification of proper normal subgroups of a finite minimal non-nilpotent split extension
`G = N ⋊[φ] K` with `|N| = p ^ α`, `|K| = q ^ β`, `K` cyclic, and `N` non-abelian
(`¬ IsMulCommutative N`): since `Φ(N) = Z(N)`, the classification holds verbatim with
`Subgroup.center N`. -/
theorem thm_normal_subgroups_minimal_non_nilpotent_of_nonabelian
    (hN_card : Nat.card N = p ^ α) (hK_card : Nat.card K = q ^ β)
    (hmin : Group.IsMinimalNonNilpotent (N ⋊[φ] K)) (hnc : ¬ IsMulCommutative N)
    {S : Subgroup (N ⋊[φ] K)} (hS_lt : S < ⊤) :
    S.Normal ↔
      (S = (⊤ : Subgroup N).map inl ∨ S ≤ (Subgroup.center N).map inl) ∨
      S ≤ (frattini K).map inr ∨
      (∃ (N' : Subgroup N) (K' : Subgroup K),
        S = semiProdSubgroup φ N' K' ∧
        (∀ x ∈ N', ∀ y ∈ K', Commute (inl x : N ⋊[φ] K) (inr y)) ∧
        (N' = ⊤ ∨ N' ≤ Subgroup.center N) ∧ K' ≤ frattini K) := by
  rw [← frattini_eq_center_of_not_isMulCommutative hN_card hK_card hmin hnc]
  exact thm_normal_subgroups_minimal_non_nilpotent hN_card hK_card hmin hS_lt

end MainClassification

end Papers.arxiv_2606_08591
