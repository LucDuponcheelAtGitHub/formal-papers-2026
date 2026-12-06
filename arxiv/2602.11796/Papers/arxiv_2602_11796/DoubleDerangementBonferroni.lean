module

public import Papers.arxiv_2602_11796.Defs

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Inozemtsev, Andrey Kupavskii,
   "Frankl's diversity theorem for permutations", arXiv:2602.11796,
   https://arxiv.org/abs/2602.11796. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-! # Reduced Avoidance Graph and Second-Order Bonferroni Lower Bound
Reduces `permAvoidTwo n σ π p q` to permutations on `Fin (n - 2)` disjoint from a bipartite
sub-2-regular conflict graph `G`, and proves the truncated Bonferroni lower bound on avoiding
permutations via conflict pairs (standard Lean axioms).
-/

public section

namespace Papers.arxiv_2602_11796

open scoped Finset

/-! ### 1. Reduction of `permAvoidTwo` to `Fin (n - 2)` -/

section Reduction

private lemma ne_coords_of_card_two {n : ℕ} {p q : Fin n × Fin n}
    (hpq : IsPartialPerm n {p, q}) (hcard : #{p, q} = 2) :
    p ≠ q ∧ p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  have hne : p ≠ q := fun h ↦ by simp [h] at hcard
  rw [isPartialPerm_iff] at hpq
  exact ⟨hne, fun h ↦ hne (Prod.ext h (hpq.1 p (by simp) q (by simp) h)),
    fun h ↦ hne (Prod.ext (hpq.2 p (by simp) q (by simp) h) h)⟩

/-- Reduces counting `permAvoidTwo n σ π p q` to counting permutations on `Fin (n - 2)` disjoint
from a bipartite graph `G` with row and column degrees at most `2`. -/
theorem exists_reduced_avoid_graph {n : ℕ}
    {σ π : Finset (Fin n × Fin n)} (hσ : IsPartialPerm n σ) (hπ : IsPartialPerm n π)
    {p q : Fin n × Fin n} (hpq : IsPartialPerm n {p, q}) (hpq_card : #{p, q} = 2)
    (hpσ : p ∉ σ) (hqσ : q ∉ σ) (hpπ : p ∉ π) (hqπ : q ∉ π) :
    ∃ G : Finset (Fin (n - 2) × Fin (n - 2)),
      (∀ i : Fin (n - 2), #{e ∈ G | e.1 = i} ≤ 2) ∧
      (∀ j : Fin (n - 2), #{e ∈ G | e.2 = j} ≤ 2) ∧
      #(permAvoidTwo n σ π p q) =
        #{τ : Equiv.Perm (Fin (n - 2)) | Disjoint (BooleanFunction.permGraph (n - 2) τ) G} := by
  classical
  obtain ⟨_, hp1, _⟩ := ne_coords_of_card_two hpq hpq_card
  obtain ⟨σ₀, hσ₀⟩ := permWith_nonempty_of_isPartialPerm hpq
  have hσ₀p : σ₀ p.1 = p.2 := mem_permWith_iff_forall.mp hσ₀ p (by simp)
  have hσ₀q : σ₀ q.1 = q.2 := mem_permWith_iff_forall.mp hσ₀ q (by simp)
  let D : Finset (Fin n) := {p.1, q.1}
  have hσ₀_mem : ∀ i : Fin n, σ₀ i ∈ ({p.2, q.2} : Finset (Fin n)) ↔ i ∈ D := fun i ↦ by
    simp only [D, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (σ₀.injective (h.trans hσ₀p.symm)))
        (fun h ↦ Or.inr (σ₀.injective (h.trans hσ₀q.symm))),
      fun h ↦ h.elim (fun h ↦ Or.inl (h ▸ hσ₀p)) (fun h ↦ Or.inr (h ▸ hσ₀q))⟩
  have hcard_D : Fintype.card {i : Fin n // i ∉ D} = n - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Finset.card_pair hp1]
  let e : {i : Fin n // i ∉ D} ≃ Fin (n - 2) := Fintype.equivFinOfCardEq hcard_D
  let pairMap : Fin (n - 2) × Fin (n - 2) → Fin n × Fin n :=
    fun u ↦ ((e.symm u.1).1, σ₀ (e.symm u.2).1)
  let red : Finset (Fin n × Fin n) → Finset (Fin (n - 2) × Fin (n - 2)) :=
    fun S ↦ Finset.univ.filter (fun u ↦ pairMap u ∈ S)
  have hrow_red : ∀ {S}, IsPartialPerm n S → ∀ i, #{u ∈ red S | u.1 = i} ≤ 1 := fun hS i ↦
    Finset.card_le_one.mpr fun u hu v hv ↦ by
      simp only [red, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      have h1 : (pairMap u).1 = (pairMap v).1 := by simp [pairMap, hu.2.trans hv.2.symm]
      have h2 := σ₀.injective ((isPartialPerm_iff.mp hS).1 _ hu.1 _ hv.1 h1)
      exact Prod.ext (hu.2.trans hv.2.symm) (e.symm.injective (Subtype.ext h2))
  have hcol_red : ∀ {S}, IsPartialPerm n S → ∀ j, #{u ∈ red S | u.2 = j} ≤ 1 := fun hS j ↦
    Finset.card_le_one.mpr fun u hu v hv ↦ by
      simp only [red, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      have h2 : (pairMap u).2 = (pairMap v).2 := by simp [pairMap, hu.2.trans hv.2.symm]
      have h1 := e.symm.injective (Subtype.ext ((isPartialPerm_iff.mp hS).2 _ hu.1 _ hv.1 h2))
      exact Prod.ext h1 (hu.2.trans hv.2.symm)
  refine ⟨red σ ∪ red π, ?_, ?_, ?_⟩
  · intro i; rw [Finset.filter_union]
    exact (Finset.card_union_le _ _).trans (add_le_add (hrow_red hσ i) (hrow_red hπ i))
  · intro j; rw [Finset.filter_union]
    exact (Finset.card_union_le _ _).trans (add_le_add (hcol_red hσ j) (hcol_red hπ j))
  let lift : Equiv.Perm (Fin (n - 2)) → Equiv.Perm (Fin n) :=
    fun τ ↦ σ₀ * Equiv.Perm.ofSubtype (e.symm.permCongr τ)
  have hlift_p : ∀ τ, lift τ p.1 = p.2 := fun τ ↦ by
    dsimp only [lift]; rw [Equiv.Perm.mul_apply,
      Equiv.Perm.ofSubtype_apply_of_not_mem (a := p.1) _ (not_not.mpr (by simp [D])), hσ₀p]
  have hlift_q : ∀ τ, lift τ q.1 = q.2 := fun τ ↦ by
    dsimp only [lift]; rw [Equiv.Perm.mul_apply,
      Equiv.Perm.ofSubtype_apply_of_not_mem (a := q.1) _ (not_not.mpr (by simp [D])), hσ₀q]
  have hlift_avoid : ∀ {τ} {S : Finset (Fin n × Fin n)}, p ∉ S → q ∉ S →
      ((∀ a ∈ S, lift τ a.1 ≠ a.2) ↔
        Disjoint (BooleanFunction.permGraph (n - 2) τ) (red S)) := fun {τ S} hpS hqS ↦ by
    rw [Finset.disjoint_left]
    simp only [BooleanFunction.mem_permGraph_iff, red, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h u hu hpair ↦ h _ hpair ?_, fun h a ha heq ↦ ?_⟩
    · simp only [pairMap, lift, Equiv.Perm.mul_apply]
      rw [Equiv.Perm.ofSubtype_apply_of_mem (e.symm.permCongr τ) (e.symm u.1).2]; simp [hu]
    · by_cases ha1 : a.1 ∈ D
      · rcases (by simpa [D] using ha1 : a.1 = p.1 ∨ a.1 = q.1) with h1 | h1
        · rw [h1, hlift_p] at heq; exact hpS (Prod.ext h1.symm heq ▸ ha)
        · rw [h1, hlift_q] at heq; exact hqS (Prod.ext h1.symm heq ▸ ha)
      · have heq' : σ₀ (e.symm.permCongr τ ⟨a.1, ha1⟩).1 = a.2 := by
          dsimp only [lift] at heq
          rwa [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem (e.symm.permCongr τ) ha1]
            at heq
        have hσinv : σ₀⁻¹ a.2 ∉ D := fun hm ↦ (e.symm.permCongr τ ⟨a.1, ha1⟩).2 <| by
          rw [← hσ₀_mem, heq']; rw [← hσ₀_mem, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hm
          exact hm
        let u := (e ⟨a.1, ha1⟩, e ⟨σ₀⁻¹ a.2, hσinv⟩)
        have h1 : (e.symm.permCongr τ ⟨a.1, ha1⟩).1 = σ₀⁻¹ a.2 := σ₀.injective <| by
          rw [heq', Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        have hu_tau : τ u.1 = u.2 := by
          have hsub : e.symm.permCongr τ ⟨a.1, ha1⟩ = ⟨σ₀⁻¹ a.2, hσinv⟩ := Subtype.ext h1
          simpa [u, Equiv.permCongr_apply] using congrArg e hsub
        exact h hu_tau (by simpa [pairMap, u] using ha)
  refine (Finset.card_bij (fun τ _ ↦ lift τ) ?_ (fun _ _ _ _ h ↦
      e.symm.permCongr.injective (Equiv.Perm.ofSubtype_injective (mul_left_cancel h))) ?_).symm
  · intro τ hτ; have hdisj := (Finset.mem_filter.mp hτ).2; rw [Finset.disjoint_union_right] at hdisj
    exact mem_permAvoidTwo_iff_forall.mpr ⟨hlift_p τ, hlift_q τ,
      (hlift_avoid hpσ hqσ).mpr hdisj.1, (hlift_avoid hpπ hqπ).mpr hdisj.2⟩
  · intro ρ hρ; obtain ⟨hpρ, hqρ, hSρ, hTρ⟩ := mem_permAvoidTwo_iff_forall.mp hρ
    have hfix : ∀ i ∈ D, (σ₀⁻¹ * ρ) i = i := fun i hi ↦ by
      rcases (by simpa [D] using hi : i = p.1 ∨ i = q.1) with rfl | rfl
      · rw [Equiv.Perm.mul_apply, hpρ, ← hσ₀p, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      · rw [Equiv.Perm.mul_apply, hqρ, ← hσ₀q, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    have hmem : ∀ i, (σ₀⁻¹ * ρ) i ∉ D ↔ i ∉ D := fun i ↦
      ⟨fun hi hm ↦ hi ((hfix i hm).symm ▸ hm),
        fun hi hm ↦ hi (((σ₀⁻¹ * ρ).injective (hfix _ hm)) ▸ hm)⟩
    let τ : Equiv.Perm (Fin (n - 2)) := e.permCongr ((σ₀⁻¹ * ρ).subtypePerm hmem)
    have hlift_eq : lift τ = ρ := by
      have hsub : Equiv.Perm.ofSubtype (e.symm.permCongr τ) = σ₀⁻¹ * ρ := by
        ext i; by_cases hi : i ∈ D
        · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (a := i) _ (not_not.mpr hi), hfix i hi]
        · rw [Equiv.Perm.ofSubtype_apply_of_mem (a := i) _ hi]; simp [τ, Equiv.permCongr_apply]
      simp [lift, hsub]
    refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_union_right.mpr
      ⟨(hlift_avoid hpσ hqσ).mp (hlift_eq ▸ hSρ),
       (hlift_avoid hpπ hqπ).mp (hlift_eq ▸ hTρ)⟩⟩, hlift_eq⟩

end Reduction

/-! ### 2. Finite Bonferroni Lower Bound on Avoiding Permutations -/

section Bonferroni

private def bonfSign (R k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range R, (-1 : ℤ) ^ j * (k.choose j : ℤ)

private lemma bonfSign_zero {R : ℕ} (hR : 0 < R) : bonfSign R 0 = 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hR.ne'
  rw [bonfSign, Finset.sum_range_succ']; simp

private lemma bonfSign_succ {R k : ℕ} (hR : 0 < R) :
    bonfSign R (k + 1) = (-1 : ℤ) ^ (R - 1) * (k.choose (R - 1) : ℤ) := by
  induction R with
  | zero => contradiction
  | succ r ih =>
    cases r with
    | zero => simp [bonfSign]
    | succ r =>
      rw [bonfSign, Finset.sum_range_succ, ← bonfSign, ih (Nat.succ_pos r)]
      simp only [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add, pow_succ]; ring

private lemma bonfSign_even_le {r k : ℕ} (hr : 0 < r) :
    bonfSign (2 * r) k ≤ if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp [bonfSign_zero (by omega : 0 < 2 * r)]
  | succ k =>
    rw [bonfSign_succ (by omega : 0 < 2 * r)]
    have hpow : (-1 : ℤ) ^ (2 * r - 1) = -1 := by
      rw [show 2 * r - 1 = 2 * (r - 1) + 1 by omega, pow_add, pow_mul]; simp
    rw [hpow]; simp

private lemma bonfSign_three_ge (k : ℕ) : (if k = 0 then 1 else 0 : ℤ) ≤ bonfSign 3 k := by
  cases k with
  | zero => simp [bonfSign_zero (by omega : 0 < 3)]
  | succ k => rw [bonfSign_succ (by omega : 0 < 3)]; simp

private noncomputable def partialMatchings (m : ℕ) (G : Finset (Fin m × Fin m)) (j : ℕ) :
    Finset (Finset (Fin m × Fin m)) := by
  classical
  exact (G.powersetCard j).filter (IsPartialPerm m)

private lemma mem_partialMatchings {m : ℕ} {G : Finset (Fin m × Fin m)} {j : ℕ}
    {M : Finset (Fin m × Fin m)} :
    M ∈ partialMatchings m G j ↔ M ⊆ G ∧ #M = j ∧ IsPartialPerm m M := by
  classical
  simp only [partialMatchings, Finset.mem_filter, Finset.mem_powersetCard]; tauto

private lemma card_powersetCard_filter_subset {α : Type*} [DecidableEq α]
    {G U : Finset α} (hU : U ⊆ G) (j : ℕ) :
    #{S ∈ G.powersetCard j | U ⊆ S} = if #U ≤ j then (#G - #U).choose (j - #U) else 0 := by
  split_ifs with hj
  · rw [← Finset.card_sdiff_of_subset hU, ← Finset.card_powersetCard]
    refine Finset.card_bij (fun S _ ↦ S \ U) ?_ ?_ ?_
    · intro S hS; simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.sdiff_subset_sdiff hS.1.1 Finset.Subset.rfl,
        by rw [Finset.card_sdiff_of_subset hS.2, hS.1.2]⟩
    · intro S₁ hS₁ S₂ hS₂ heq; simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS₁ hS₂
      rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, heq]
    · intro T hT; simp only [Finset.mem_powersetCard, Finset.subset_sdiff] at hT
      refine ⟨T ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.union_subset
        hT.1.1 hU, ?_⟩, Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hT.1.2⟩
      rw [Finset.card_union_of_disjoint hT.1.2, hT.2, Nat.sub_add_cancel hj]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun S hS hUS ↦ hj ((Finset.mem_powersetCard.mp hS).2 ▸ Finset.card_le_card hUS)

private noncomputable def conflicts (m : ℕ) (G : Finset (Fin m × Fin m)) :
    Finset (Finset (Fin m × Fin m)) := by
  classical
  exact (G.powersetCard 2).filter (fun c ↦ ¬ IsPartialPerm m c)

private lemma isPartialPerm_subset {m : ℕ} {S T : Finset (Fin m × Fin m)}
    (hST : S ⊆ T) (hT : IsPartialPerm m T) : IsPartialPerm m S := by
  rw [isPartialPerm_iff] at hT ⊢
  exact ⟨fun a ha b hb ↦ hT.1 a (hST ha) b (hST hb),
    fun a ha b hb ↦ hT.2 a (hST ha) b (hST hb)⟩

private lemma isPartialPerm_iff_filter_conflicts_empty {m : ℕ}
    {G S : Finset (Fin m × Fin m)} (hSG : S ⊆ G) :
    IsPartialPerm m S ↔ (conflicts m G).filter (fun c ↦ c ⊆ S) = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun hS c hc ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
      (isPartialPerm_subset (Finset.mem_filter.mp hc).2 hS), fun h ↦ ?_⟩
  by_contra hnot
  obtain ⟨a, ha, b, hb, hab, hne⟩ :
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ IsPartialPerm m ({a, b} : Finset _) := by
    rw [isPartialPerm_iff, not_and_or] at hnot
    rcases hnot with h1 | h2
    · push Not at h1; obtain ⟨a, ha, b, hb, h1, h2⟩ := h1
      exact ⟨a, ha, b, hb, fun e ↦ h2 (congrArg Prod.snd e),
        fun hpp ↦ h2 ((isPartialPerm_iff.mp hpp).1 a (by simp) b (by simp) h1)⟩
    · push Not at h2; obtain ⟨a, ha, b, hb, h1, h2⟩ := h2
      exact ⟨a, ha, b, hb, fun e ↦ h2 (congrArg Prod.fst e),
        fun hpp ↦ h2 ((isPartialPerm_iff.mp hpp).2 a (by simp) b (by simp) h1)⟩
  have hsub : ({a, b} : Finset _) ⊆ S := Finset.insert_subset_iff.mpr ⟨ha, by simp [hb]⟩
  exact h {a, b} (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨hsub.trans hSG, Finset.card_pair hab⟩, hne⟩, hsub⟩)

private lemma card_conflicts_filter_mem_le_two {m : ℕ} {G : Finset (Fin m × Fin m)}
    (hrow : ∀ i : Fin m, #{e ∈ G | e.1 = i} ≤ 2)
    (hcol : ∀ j : Fin m, #{e ∈ G | e.2 = j} ≤ 2)
    {e : Fin m × Fin m} (he : e ∈ G) : #{c ∈ conflicts m G | e ∈ c} ≤ 2 := by
  classical
  let S₁ := G.filter (fun x ↦ x ≠ e ∧ x.1 = e.1)
  let S₂ := G.filter (fun x ↦ x ≠ e ∧ x.2 = e.2)
  have hS₁ : #S₁ ≤ 1 := by
    have hcard := (Finset.card_le_card (s := insert e S₁) (t := G.filter (·.1 = e.1)) fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_filter, S₁] at hx ⊢
      rcases hx with rfl | ⟨hxG, _, hx1⟩ <;> [exact ⟨he, rfl⟩; exact ⟨hxG, hx1⟩]).trans (hrow e.1)
    rw [Finset.card_insert_of_notMem (by simp [S₁])] at hcard; omega
  have hS₂ : #S₂ ≤ 1 := by
    have hcard := (Finset.card_le_card (s := insert e S₂) (t := G.filter (·.2 = e.2)) fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_filter, S₂] at hx ⊢
      rcases hx with rfl | ⟨hxG, _, hx2⟩ <;> [exact ⟨he, rfl⟩; exact ⟨hxG, hx2⟩]).trans (hcol e.2)
    rw [Finset.card_insert_of_notMem (by simp [S₂])] at hcard; omega
  have hle :
      #{c ∈ conflicts m G | e ∈ c} ≤ #((S₁ ∪ S₂).image (fun x ↦ ({e, x} : Finset _))) := by
    refine Finset.card_le_card fun c hc ↦ ?_
    rw [Finset.mem_filter, conflicts, Finset.mem_filter, Finset.mem_powersetCard] at hc
    obtain ⟨⟨⟨hcG, hc2⟩, hnotpp⟩, hec⟩ := hc
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hec, hc2])
    have hxc : x ∈ c := Finset.mem_of_mem_erase (hx ▸ Finset.mem_singleton_self x)
    have hxe : x ≠ e := (Finset.mem_erase.mp (hx ▸ Finset.mem_singleton_self x)).1
    have hceq : c = {e, x} := by rw [← Finset.insert_erase hec, hx]
    have hxS : x ∈ S₁ ∪ S₂ := by
      by_contra hnone; apply hnotpp; rw [hceq, isPartialPerm_iff]
      have h1 : x.1 ≠ e.1 := fun h ↦ hnone (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hcG hxc, hxe, h⟩))
      have h2 : x.2 ≠ e.2 := fun h ↦ hnone (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hcG hxc, hxe, h⟩))
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro a (rfl | rfl) b (rfl | rfl) h <;> simp_all,
        by rintro a (rfl | rfl) b (rfl | rfl) h <;> simp_all⟩
    rw [hceq]; exact Finset.mem_image_of_mem (fun x ↦ ({e, x} : Finset _)) hxS
  exact hle.trans (Finset.card_image_le.trans
    ((Finset.card_union_le S₁ S₂).trans (add_le_add hS₁ hS₂)))

private lemma card_conflicts_le {m : ℕ} {G : Finset (Fin m × Fin m)}
    (hrow : ∀ i : Fin m, #{e ∈ G | e.1 = i} ≤ 2)
    (hcol : ∀ j : Fin m, #{e ∈ G | e.2 = j} ≤ 2) : #(conflicts m G) ≤ #G := by
  classical
  have h1 : 2 * #(conflicts m G) = ∑ c ∈ conflicts m G, ∑ e ∈ G, (if e ∈ c then 1 else 0) := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hcG := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hc).1
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hcG.1,
      ← Finset.card_eq_sum_ones, hcG.2]
  rw [Finset.sum_comm] at h1
  have h3 : ∑ e ∈ G, ∑ c ∈ conflicts m G, (if e ∈ c then 1 else 0) ≤ 2 * #G := by
    calc ∑ e ∈ G, ∑ c ∈ conflicts m G, (if e ∈ c then 1 else 0)
        = ∑ e ∈ G, #{c ∈ conflicts m G | e ∈ c} :=
          Finset.sum_congr rfl fun e _ ↦ (Finset.card_filter _ _).symm
      _ ≤ ∑ _e ∈ G, 2 := Finset.sum_le_sum fun e he ↦ card_conflicts_filter_mem_le_two hrow hcol he
      _ = 2 * #G := by simp [mul_comm]
  omega

/-- A bipartite graph on `Fin m × Fin m` with row degrees at most `2` has at most `2 * m`
edges. -/
theorem card_graph_le_two_mul {m : ℕ} {G : Finset (Fin m × Fin m)}
    (hrow : ∀ i : Fin m, #{e ∈ G | e.1 = i} ≤ 2) : #G ≤ 2 * m := by
  have hpart : G = Finset.univ.biUnion (fun i : Fin m ↦ G.filter (·.1 = i)) := by ext e; simp
  calc #G = #(Finset.univ.biUnion (fun i : Fin m ↦ G.filter (·.1 = i))) := by
        conv_lhs => rw [hpart]
    _ ≤ ∑ i : Fin m, #{e ∈ G | e.1 = i} := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin m, 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = 2 * m := by simp [mul_comm]

private lemma card_partialMatchings_eq_sum_indicator {m : ℕ} (G : Finset (Fin m × Fin m)) (j : ℕ) :
    (#(partialMatchings m G j) : ℤ) =
      ∑ S ∈ G.powersetCard j, (if #{c ∈ conflicts m G | c ⊆ S} = 0 then (1 : ℤ) else 0) := by
  classical
  simp only [Finset.sum_boole, partialMatchings]; norm_cast; congr 1; ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_zero]
  exact ⟨fun ⟨h, hpp⟩ ↦ ⟨h, (isPartialPerm_iff_filter_conflicts_empty h.1).mp hpp⟩,
    fun ⟨h, hC⟩ ↦ ⟨h, (isPartialPerm_iff_filter_conflicts_empty h.1).mpr hC⟩⟩

private lemma sum_card_conflicts_subset {m : ℕ} (G : Finset (Fin m × Fin m)) (j : ℕ) :
    (∑ S ∈ G.powersetCard j, (#{c ∈ conflicts m G | c ⊆ S} : ℤ)) =
      (#(conflicts m G) : ℤ) * (if 2 ≤ j then ((#G - 2).choose (j - 2) : ℤ) else 0) := by
  classical
  simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]
  have hc : ∀ c ∈ conflicts m G,
      (∑ S ∈ G.powersetCard j, (if c ⊆ S then (1 : ℤ) else 0)) =
        if 2 ≤ j then ((#G - 2).choose (j - 2) : ℤ) else 0 := fun c hc ↦ by
    rw [conflicts, Finset.mem_filter, Finset.mem_powersetCard] at hc
    have hsub := card_powersetCard_filter_subset hc.1.1 j; rw [hc.1.2] at hsub
    simpa [Finset.sum_boole] using congrArg (Nat.cast (R := ℤ)) hsub
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]

private lemma card_partialMatchings_ge {m : ℕ} (G : Finset (Fin m × Fin m)) (j : ℕ) :
    ((#G).choose j : ℤ) -
      (#(conflicts m G) : ℤ) * (if 2 ≤ j then ((#G - 2).choose (j - 2) : ℤ) else 0) ≤
      (#(partialMatchings m G j) : ℤ) := by
  have hbonf : ∑ S ∈ G.powersetCard j, bonfSign 2 #{c ∈ conflicts m G | c ⊆ S} ≤
      (#(partialMatchings m G j) : ℤ) := by
    rw [card_partialMatchings_eq_sum_indicator]
    exact Finset.sum_le_sum fun S _ ↦ bonfSign_even_le (r := 1) zero_lt_one
  have h2 : ∀ k : ℕ, bonfSign 2 k = 1 - (k : ℤ) := fun k ↦ by
    simp [bonfSign, Finset.sum_range_succ]; ring
  simp_rw [h2, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_powersetCard, sum_card_conflicts_subset] at hbonf
  exact hbonf

private lemma card_partialMatchings_le {m : ℕ} {G : Finset (Fin m × Fin m)}
    (hrow : ∀ i : Fin m, #{e ∈ G | e.1 = i} ≤ 2)
    (hcol : ∀ j : Fin m, #{e ∈ G | e.2 = j} ≤ 2) (j : ℕ) :
    (#(partialMatchings m G j) : ℤ) ≤
      ((#G).choose j : ℤ) -
        (#(conflicts m G) : ℤ) * (if 2 ≤ j then ((#G - 2).choose (j - 2) : ℤ) else 0) +
        (#G : ℤ) * (if 3 ≤ j then ((#G - 3).choose (j - 3) : ℤ) else 0) +
        ((#(conflicts m G)).choose 2 : ℤ) *
          (if 4 ≤ j then ((#G - 4).choose (j - 4) : ℤ) else 0) := by
  classical
  have hbonf : (#(partialMatchings m G j) : ℤ) ≤
      ∑ S ∈ G.powersetCard j, bonfSign 3 #{c ∈ conflicts m G | c ⊆ S} := by
    rw [card_partialMatchings_eq_sum_indicator]
    exact Finset.sum_le_sum fun S _ ↦ bonfSign_three_ge _
  have h3 : ∀ k : ℕ, bonfSign 3 k = 1 - (k : ℤ) + (k.choose 2 : ℤ) := fun k ↦ by
    simp [bonfSign, Finset.sum_range_succ]; ring
  simp_rw [h3, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.card_powersetCard, sum_card_conflicts_subset] at hbonf
  let P := (conflicts m G).powersetCard 2
  have hquad : (∑ S ∈ G.powersetCard j, ((#{c ∈ conflicts m G | c ⊆ S}).choose 2 : ℤ)) =
      ∑ p ∈ P, ∑ S ∈ G.powersetCard j, (if p.biUnion id ⊆ S then (1 : ℤ) else 0) := by
    have hswap : ∀ S, ((#{c ∈ conflicts m G | c ⊆ S}).choose 2 : ℤ) =
        ∑ p ∈ P, (if p.biUnion id ⊆ S then (1 : ℤ) else 0) := fun S ↦ by
      rw [← Finset.card_powersetCard]
      have heq : ((conflicts m G).filter (· ⊆ S)).powersetCard 2 =
          P.filter (fun p ↦ p.biUnion id ⊆ S) := by
        ext p; simp only [P, Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff,
          Finset.mem_biUnion, id_eq, forall_exists_index, and_imp]
        exact ⟨fun ⟨hp, hp2⟩ ↦ ⟨⟨fun c hc ↦ (hp hc).1, hp2⟩, fun _ c hc h ↦ (hp hc).2 h⟩,
          fun ⟨⟨hp, hp2⟩, hb⟩ ↦ ⟨fun c hc ↦ ⟨hp hc, fun _ h ↦ hb c hc h⟩, hp2⟩⟩
      rw [heq, Finset.card_filter]; simp
    simp_rw [hswap]; rw [Finset.sum_comm]
  let adj := P.filter (fun p ↦ #(p.biUnion id) = 3)
  have hpair : ∀ p ∈ P, ∃ c₁ c₂, c₁ ≠ c₂ ∧ p = {c₁, c₂} ∧ c₁ ⊆ G ∧ #c₁ = 2 ∧
      c₂ ⊆ G ∧ #c₂ = 2 ∧ p.biUnion id = c₁ ∪ c₂ := fun p hp ↦ by
    rw [Finset.mem_powersetCard] at hp
    obtain ⟨c₁, c₂, hne, rfl⟩ := Finset.card_eq_two.mp hp.2
    have hc₁ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp
      (hp.1 (Finset.mem_insert_self _ _))).1
    have hc₂ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp
      (hp.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).1
    exact ⟨c₁, c₂, hne, rfl, hc₁.1, hc₁.2, hc₂.1, hc₂.2, by ext x; simp⟩
  have hadj_card : #adj ≤ #G := by
    have hsub : adj ⊆ G.biUnion (fun e ↦ ((conflicts m G).filter (e ∈ ·)).powersetCard 2) := by
      intro p hp; obtain ⟨hpP, hp3⟩ := Finset.mem_filter.mp hp
      obtain ⟨c₁, c₂, _, rfl, hc₁G, hc₁2, _, hc₂2, hbi⟩ := hpair p hpP
      have hinter : (c₁ ∩ c₂).Nonempty := Finset.card_pos.mp (by
        have := Finset.card_union_add_card_inter c₁ c₂; rw [← hbi, hp3] at this; omega)
      obtain ⟨e, he⟩ := hinter
      refine Finset.mem_biUnion.mpr ⟨e, hc₁G (Finset.mem_inter.mp he).1,
        Finset.mem_powersetCard.mpr ⟨fun c hc ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_powersetCard.mp hpP).1 hc, ?_⟩, (Finset.mem_powersetCard.mp hpP).2⟩⟩
      rcases Finset.mem_insert.mp hc with rfl | hc2
      · exact (Finset.mem_inter.mp he).1
      · rw [Finset.mem_singleton.mp hc2]; exact (Finset.mem_inter.mp he).2
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ e ∈ G, #(((conflicts m G).filter (e ∈ ·)).powersetCard 2)
        ≤ ∑ _e ∈ G, 1 := Finset.sum_le_sum fun e he ↦ by
          rw [Finset.card_powersetCard]
          have h := Nat.choose_le_choose 2 (card_conflicts_filter_mem_le_two hrow hcol he)
          norm_num at h; exact h
      _ = #G := by simp
  let f3 : ℤ := if 3 ≤ j then ((#G - 3).choose (j - 3) : ℤ) else 0
  let f4 : ℤ := if 4 ≤ j then ((#G - 4).choose (j - 4) : ℤ) else 0
  have hquad_le : (∑ p ∈ P, ∑ S ∈ G.powersetCard j, (if p.biUnion id ⊆ S then (1 : ℤ) else 0)) ≤
      (#G : ℤ) * f3 + ((#(conflicts m G)).choose 2 : ℤ) * f4 := by
    have hpt : ∀ p ∈ P, (∑ S ∈ G.powersetCard j, (if p.biUnion id ⊆ S then (1 : ℤ) else 0)) ≤
        (if #(p.biUnion id) = 3 then f3 else 0) + f4 := fun p hp ↦ by
      obtain ⟨c₁, c₂, hne, _, hc₁G, hc₁, hc₂G, hc₂, hbi⟩ := hpair p hp
      have hsubG : p.biUnion id ⊆ G := hbi ▸ Finset.union_subset hc₁G hc₂G
      have hcnt : (∑ S ∈ G.powersetCard j, (if p.biUnion id ⊆ S then (1 : ℤ) else 0)) =
          if #(p.biUnion id) ≤ j then
            ((#G - #(p.biUnion id)).choose (j - #(p.biUnion id)) : ℤ) else 0 := by
        simpa [Finset.sum_boole] using
          congrArg (Nat.cast (R := ℤ)) (card_powersetCard_filter_subset hsubG j)
      have hinter : #(c₁ ∩ c₂) ≤ 1 := by
        by_contra hgt
        have hle1 := Finset.card_le_card (Finset.inter_subset_left (s₁ := c₁) (s₂ := c₂))
        have hle2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := c₁) (s₂ := c₂))
        exact hne ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
      have hcard := Finset.card_union_add_card_inter c₁ c₂
      rw [← hbi] at hcard
      have hf3 : 0 ≤ f3 := by dsimp [f3]; split_ifs <;> positivity
      have hf4 : 0 ≤ f4 := by dsimp [f4]; split_ifs <;> positivity
      by_cases h3' : #(p.biUnion id) = 3
      · rw [hcnt, h3']; simp only [ite_true, f3]; linarith
      · have h4 : #(p.biUnion id) = 4 := by omega
        rw [hcnt, h4]; simp [f4]
    calc ∑ p ∈ P, ∑ S ∈ G.powersetCard j, (if p.biUnion id ⊆ S then (1 : ℤ) else 0)
        ≤ ∑ p ∈ P, ((if #(p.biUnion id) = 3 then f3 else 0) + f4) := Finset.sum_le_sum hpt
      _ = (#adj : ℤ) * f3 + (#P : ℤ) * f4 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1; rw [← Finset.sum_filter]; simp [adj]
      _ ≤ (#G : ℤ) * f3 + ((#(conflicts m G)).choose 2 : ℤ) * f4 := by
          rw [show #P = (#(conflicts m G)).choose 2 from Finset.card_powersetCard _ _]
          exact add_le_add (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hadj_card)
            (by dsimp [f3]; split_ifs <;> positivity)) le_rfl
  rw [hquad] at hbonf; linarith

private lemma card_avoid_permGraph_ge {m : ℕ} (G : Finset (Fin m × Fin m)) {r : ℕ} (hr : 0 < r) :
    (∑ j ∈ Finset.range (2 * r),
      (-1 : ℤ) ^ j * (#(partialMatchings m G j) : ℤ) * ((m - j).factorial : ℤ)) ≤
      (#{τ : Equiv.Perm (Fin m) | Disjoint (BooleanFunction.permGraph m τ) G} : ℤ) := by
  classical
  have hbonf : ∑ τ : Equiv.Perm (Fin m),
      bonfSign (2 * r) #((BooleanFunction.permGraph m τ) ∩ G) ≤
      (#{τ : Equiv.Perm (Fin m) | Disjoint (BooleanFunction.permGraph m τ) G} : ℤ) := by
    calc ∑ τ : Equiv.Perm (Fin m), bonfSign (2 * r) #((BooleanFunction.permGraph m τ) ∩ G)
        ≤ ∑ τ : Equiv.Perm (Fin m),
            (if #((BooleanFunction.permGraph m τ) ∩ G) = 0 then (1 : ℤ) else 0) :=
          Finset.sum_le_sum fun τ _ ↦ bonfSign_even_le hr
      _ = (#{τ : Equiv.Perm (Fin m) | Disjoint (BooleanFunction.permGraph m τ) G} : ℤ) := by
          simp only [Finset.sum_boole, Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
  have hswap : (∑ τ : Equiv.Perm (Fin m),
      bonfSign (2 * r) #((BooleanFunction.permGraph m τ) ∩ G)) =
      ∑ j ∈ Finset.range (2 * r),
        (-1 : ℤ) ^ j * (#(partialMatchings m G j) : ℤ) * ((m - j).factorial : ℤ) := by
    simp only [bonfSign, Finset.sum_comm (s := Finset.univ) (t := Finset.range (2 * r))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← Finset.card_powersetCard, ← Finset.mul_sum]; rw [mul_assoc]; congr 1
    have hdbl : (∑ τ : Equiv.Perm (Fin m),
        (#(((BooleanFunction.permGraph m τ) ∩ G).powersetCard j) : ℤ)) =
        ∑ M ∈ partialMatchings m G j, (#(permWith m M) : ℤ) := by
      have hrew : ∀ τ : Equiv.Perm (Fin m),
          (#(((BooleanFunction.permGraph m τ) ∩ G).powersetCard j) : ℤ) =
          ∑ M ∈ partialMatchings m G j, (if M ⊆ BooleanFunction.permGraph m τ then 1 else 0) := by
        intro τ
        have heq : ((BooleanFunction.permGraph m τ) ∩ G).powersetCard j =
            (partialMatchings m G j).filter (fun M ↦ M ⊆ BooleanFunction.permGraph m τ) := by
          ext M; simp only [Finset.mem_powersetCard, Finset.subset_inter_iff, mem_partialMatchings,
            Finset.mem_filter]
          exact ⟨fun ⟨⟨hMτ, hMG⟩, hMj⟩ ↦ ⟨⟨hMG, hMj,
            isPartialPerm_subset hMτ (isPartialPerm_permGraph m τ)⟩, hMτ⟩,
            fun ⟨⟨hMG, hMj, _⟩, hMτ⟩ ↦ ⟨⟨hMτ, hMG⟩, hMj⟩⟩
        rw [heq, Finset.card_filter]; simp
      simp_rw [hrew]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      simp only [Finset.sum_boole, ← mem_permWith]; norm_cast; congr 1; ext τ; simp
    rw [hdbl]
    have hfac : ∀ M ∈ partialMatchings m G j, (#(permWith m M) : ℤ) = ((m - j).factorial : ℤ) :=
      fun M hM ↦ by rw [mem_partialMatchings] at hM; rw [card_permWith_eq_factorial hM.2.2, hM.2.1]
    rw [Finset.sum_congr rfl hfac, Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

private lemma card_avoid_permGraph_bonf_ge {m : ℕ} {G : Finset (Fin m × Fin m)}
    (hrow : ∀ i : Fin m, #{e ∈ G | e.1 = i} ≤ 2)
    (hcol : ∀ j : Fin m, #{e ∈ G | e.2 = j} ≤ 2) {r : ℕ} (hr : 0 < r) :
    (∑ j ∈ Finset.range (2 * r),
      ((-1 : ℤ) ^ j * (((#G).choose j : ℤ) -
        (#(conflicts m G) : ℤ) * (if 2 ≤ j then ((#G - 2).choose (j - 2) : ℤ) else 0)) -
        (if j % 2 = 1 then
          (#G : ℤ) * (if 3 ≤ j then ((#G - 3).choose (j - 3) : ℤ) else 0) +
          ((#(conflicts m G)).choose 2 : ℤ) *
            (if 4 ≤ j then ((#G - 4).choose (j - 4) : ℤ) else 0)
        else 0)) * ((m - j).factorial : ℤ)) ≤
      (#{τ : Equiv.Perm (Fin m) | Disjoint (BooleanFunction.permGraph m τ) G} : ℤ) := by
  refine le_trans ?_ (card_avoid_permGraph_ge G hr)
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (Int.natCast_nonneg _)
  by_cases hj : j % 2 = 0
  · have hpow : (-1 : ℤ) ^ j = 1 := by
      rw [← Nat.div_add_mod j 2, hj, add_zero, pow_mul]; norm_num
    simp only [hpow, one_mul, show j % 2 ≠ 1 by omega, ite_false, sub_zero]
    exact card_partialMatchings_ge G j
  · have hj1 : j % 2 = 1 := by omega
    have hpow : (-1 : ℤ) ^ j = -1 := by
      rw [← Nat.div_add_mod j 2, hj1, pow_add, pow_mul]; norm_num
    simp only [hpow, hj1, ite_true]
    have hle := card_partialMatchings_le hrow hcol j; linarith

/-- Existence of a conflict parameter `C ≤ #G` satisfying the second-order Bonferroni lower bound
for all even truncation levels `2 * r` (`r > 0`) on bipartite sub-2-regular graphs `G`. -/
theorem exists_card_avoid_permGraph_bonf_ge {m : ℕ} {G : Finset (Fin m × Fin m)}
    (hrow : ∀ i : Fin m, #{e ∈ G | e.1 = i} ≤ 2)
    (hcol : ∀ j : Fin m, #{e ∈ G | e.2 = j} ≤ 2) :
    ∃ C : ℕ, C ≤ #G ∧ ∀ r : ℕ, 0 < r →
      (∑ j ∈ Finset.range (2 * r),
        ((-1 : ℤ) ^ j * (((#G).choose j : ℤ) -
          (C : ℤ) * (if 2 ≤ j then ((#G - 2).choose (j - 2) : ℤ) else 0)) -
          (if j % 2 = 1 then
            (#G : ℤ) * (if 3 ≤ j then ((#G - 3).choose (j - 3) : ℤ) else 0) +
            (C.choose 2 : ℤ) *
              (if 4 ≤ j then ((#G - 4).choose (j - 4) : ℤ) else 0)
          else 0)) * ((m - j).factorial : ℤ)) ≤
        (#{τ : Equiv.Perm (Fin m) | Disjoint (BooleanFunction.permGraph m τ) G} : ℤ) :=
  ⟨#(conflicts m G), card_conflicts_le hrow hcol, fun _ hr ↦
    card_avoid_permGraph_bonf_ge hrow hcol hr⟩

end Bonferroni

end Papers.arxiv_2602_11796
