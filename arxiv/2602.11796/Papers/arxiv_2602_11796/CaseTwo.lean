module

public import Papers.arxiv_2602_11796.ExactSize

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Inozemtsev, Andrey Kupavskii,
   "Frankl's diversity theorem for permutations", arXiv:2602.11796,
   https://arxiv.org/abs/2602.11796. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-! # Section 3 Normalization, Minimal Hitting Sets, and Case 2
Restricted permutation graphs `restGraph`, Section 3 reduction to inclusion-maximal families with
`Δ(ℱ') = |ℱ'[(0, 0)]|` and `⋂ ℱ'_γ = α_{t, n}`, equality at `t = k` (`EFamily n k`), the
Erdős–Lovász minimal hitting-set bound (`hitsets_card_le`), and Case 2 (`k < t ≤ 4k`,
`1600 * k^2 ≤ n`, `10000 ≤ n`) via `case_two_card_lt` (standard Lean axioms).
-/

public section

namespace Papers.arxiv_2602_11796

open scoped Finset
open PaperLib

/-! ### 1. Restricted Permutation Graph and Section 3 Normalization -/

section Normalization

/-- The restricted permutation graph on nonzero coordinates `(Fin n \ {0}) × (Fin n \ {0})`. -/
@[nolint defsWithUnderscore]
def restGraph (n : ℕ) (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  (BooleanFunction.permGraph n σ).filter fun p ↦ p.1.val ≠ 0 ∧ p.2.val ≠ 0

/-- Definitional unfolding of `restGraph`. -/
theorem restGraph_def (n : ℕ) (σ : Equiv.Perm (Fin n)) : restGraph n σ =
    (BooleanFunction.permGraph n σ).filter fun p ↦ p.1.val ≠ 0 ∧ p.2.val ≠ 0 := by rfl

/-- Membership characterization for `restGraph`. -/
@[simp, grind =] theorem mem_restGraph {n : ℕ} {σ : Equiv.Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ restGraph n σ ↔ σ p.1 = p.2 ∧ p.1.val ≠ 0 ∧ p.2.val ≠ 0 := by
  simp [restGraph_def, BooleanFunction.mem_permGraph_iff]

/-- Every restricted permutation graph is a partial permutation. -/
theorem isPartialPerm_restGraph (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    IsPartialPerm n (restGraph n σ) := by
  have hpp := isPartialPerm_iff.mp (isPartialPerm_permGraph n σ)
  rw [isPartialPerm_iff]
  exact ⟨fun p hp q hq ↦ hpp.1 p (Finset.filter_subset _ _ hp) q (Finset.filter_subset _ _ hq),
    fun p hp q hq ↦ hpp.2 p (Finset.filter_subset _ _ hp) q (Finset.filter_subset _ _ hq)⟩

/-- When `σ 0 ≠ 0`, `restGraph n σ` removes exactly two pairs from `permGraph n σ`. -/
theorem card_restGraph {n : ℕ} (hn : 0 < n) {σ : Equiv.Perm (Fin n)}
    (h0 : σ ⟨0, hn⟩ ≠ ⟨0, hn⟩) : #(restGraph n σ) = n - 2 := by
  let z : Fin n := ⟨0, hn⟩
  have hdiff : BooleanFunction.permGraph n σ \ restGraph n σ = {(z, σ z), (σ⁻¹ z, z)} := by
    ext p; simp only [Finset.mem_sdiff, BooleanFunction.mem_permGraph_iff, mem_restGraph,
      Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    constructor
    · rintro ⟨hp, hnot⟩
      by_cases hp1 : p.1.val = 0
      · left; have hz : p.1 = z := Fin.ext hp1; exact ⟨hz, hz ▸ hp.symm⟩
      · right; have hp2 : p.2.val = 0 := by_contra fun h2 ↦ hnot ⟨hp, hp1, h2⟩
        have hz : p.2 = z := Fin.ext hp2
        exact ⟨(Equiv.eq_symm_apply σ).mpr (hp.trans hz), hz⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1.symm ▸ h2.symm ▸ rfl, fun ⟨_, hne, _⟩ ↦ hne (congrArg Fin.val h1)⟩
      · exact ⟨h1.symm ▸ h2.symm ▸ σ.apply_symm_apply z,
          fun ⟨_, _, hne⟩ ↦ hne (congrArg Fin.val h2)⟩
  have hne : (z, σ z) ≠ (σ⁻¹ z, z) := fun h ↦ h0 (congrArg Prod.snd h)
  have hsub : restGraph n σ ⊆ BooleanFunction.permGraph n σ := Finset.filter_subset _ _
  have hcompl : #(BooleanFunction.permGraph n σ \ restGraph n σ) = 2 := by
    rw [hdiff, Finset.card_pair hne]
  have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hsub
  rw [hcompl, BooleanFunction.card_permGraph] at hcard_sdiff
  omega

private lemma mul_lr_inj' {n : ℕ} (π ρ : Equiv.Perm (Fin n)) :
    Function.Injective (fun σ : Equiv.Perm (Fin n) ↦ π * σ * ρ) := fun _ _ h ↦
  mul_left_cancel (mul_right_cancel h)

private lemma permDegree_image_mul_lr {n : ℕ} (ℱ : Finset (Equiv.Perm (Fin n)))
    (π ρ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    permDegree (ℱ.image (fun σ ↦ π * σ * ρ)) p = permDegree ℱ (ρ p.1, π⁻¹ p.2) := by
  rw [permDegree_def, permDegree_def]
  have himg : permStar (ℱ.image (fun σ ↦ π * σ * ρ)) p =
      (permStar ℱ (ρ p.1, π⁻¹ p.2)).image (fun σ ↦ π * σ * ρ) := by
    ext τ; simp only [mem_permStar, Finset.mem_image]
    exact ⟨by rintro ⟨⟨σ, hσ, rfl⟩, hp⟩
              exact ⟨σ, ⟨hσ, by simpa using congrArg (π⁻¹ ·) hp⟩, rfl⟩,
      by rintro ⟨σ, ⟨hσ, hsp⟩, rfl⟩
         exact ⟨⟨σ, hσ, rfl⟩, by simpa using congrArg (π ·) hsp⟩⟩
  rw [himg, Finset.card_image_of_injective _ (mul_lr_inj' π ρ)]

private lemma maximal_of_permFamilyIsomorphic {n : ℕ}
    {ℱ₁ ℱ₂ : Finset (Equiv.Perm (Fin n))} (hiso : PermFamilyIsomorphic ℱ₁ ℱ₂)
    (hmax : ∀ σ : Equiv.Perm (Fin n),
      Equiv.Perm.IsIntersectingSet (insert σ (ℱ₁ : Set (Equiv.Perm (Fin n)))) → σ ∈ ℱ₁) :
    ∀ σ : Equiv.Perm (Fin n),
      Equiv.Perm.IsIntersectingSet (insert σ (ℱ₂ : Set (Equiv.Perm (Fin n)))) → σ ∈ ℱ₂ := by
  obtain ⟨π, ρ, rfl⟩ := permFamilyIsomorphic_iff.mp hiso
  intro σ hσ
  have hpre : Equiv.Perm.IsIntersectingSet
      (insert (π⁻¹ * σ * ρ⁻¹) (ℱ₁ : Set (Equiv.Perm (Fin n)))) := by
    rw [Equiv.Perm.isIntersectingSet_iff] at hσ ⊢
    intro a ha b hb
    have hmul : ∀ x ∈ insert (π⁻¹ * σ * ρ⁻¹) (ℱ₁ : Set (Equiv.Perm (Fin n))),
        π * x * ρ ∈ insert σ ((ℱ₁.image (fun τ ↦ π * τ * ρ)) : Set (Equiv.Perm (Fin n))) := by
      rintro x (rfl | hx)
      · left; simp [mul_assoc]
      · right; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx))
    exact (Equiv.Perm.intersecting_mul_left π a b).mp
      ((Equiv.Perm.intersecting_mul_right ρ _ _).mp (hσ _ (hmul a ha) _ (hmul b hb)))
  refine Finset.mem_image.mpr ⟨π⁻¹ * σ * ρ⁻¹, hmax _ hpre, by simp [mul_assoc]⟩

private lemma fact_sub_pred_lt_of_lt {m k : ℕ} (hk : 2 ≤ k) (hmk : m < k) :
    m.factorial - (m - 1).factorial < k.factorial - (k - 1).factorial := by
  have hk_eq : k.factorial - (k - 1).factorial = (k - 1) * (k - 1).factorial := by
    cases k with | zero => omega | succ r => simp [Nat.factorial_succ, Nat.add_one_mul]
  by_cases hm2 : m < 2
  · have hm0 : m.factorial - (m - 1).factorial = 0 := by
      interval_cases m <;> norm_num [Nat.factorial]
    have hpos : 0 < (k - 1) * (k - 1).factorial :=
      Nat.mul_pos (by omega) (Nat.factorial_pos _)
    omega
  · have hm_eq : m.factorial - (m - 1).factorial = (m - 1) * (m - 1).factorial := by
      cases m with | zero => omega | succ r => simp [Nat.factorial_succ, Nat.add_one_mul]
    rw [hm_eq, hk_eq]
    exact Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.factorial_le (by omega))
      (Nat.factorial_pos _)

/-- Section 3 normalization: any intersecting family with diversity `≥ k! - (k - 1)!` embeds in an
inclusion-maximal intersecting family `ℱ'` (isomorphic to `ℱ` if `#ℱ = #ℱ'`) whose max degree
occurs at `(0, 0)`, with `|ℱ'_γ| ≥ k! - (k - 1)!` and `⋂ ℱ'_γ = diagInterval n t n` for some
`k ≤ t ≤ n`. -/
theorem exists_normalized_maximal_family {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n - 3)
    {ℱ : Finset (Equiv.Perm (Fin n))}
    (hℱ_int : Equiv.Perm.IsIntersectingSet (ℱ : Set (Equiv.Perm (Fin n))))
    (hℱ_div : k.factorial - (k - 1).factorial ≤ permDiversity ℱ) :
    ∃ ℱ' : Finset (Equiv.Perm (Fin n)), ∃ t : ℕ,
      k ≤ t ∧ t ≤ n ∧ #ℱ ≤ #ℱ' ∧ (#ℱ = #ℱ' → PermFamilyIsomorphic ℱ ℱ') ∧
      Equiv.Perm.IsIntersectingSet (ℱ' : Set (Equiv.Perm (Fin n))) ∧
      (∀ σ : Equiv.Perm (Fin n),
        Equiv.Perm.IsIntersectingSet (insert σ (ℱ' : Set (Equiv.Perm (Fin n)))) → σ ∈ ℱ') ∧
      permDegree ℱ' (⟨0, by omega⟩, ⟨0, by omega⟩) = permMaxDegree ℱ' ∧
      k.factorial - (k - 1).factorial ≤
        #(ℱ'.filter (fun σ ↦ σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩)) ∧
      (∀ σ ∈ ℱ'.filter (fun σ ↦ σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩),
        diagInterval n t n ⊆ restGraph n σ) ∧
      (∀ p : Fin n × Fin n, p.1.val ≠ 0 → p.2.val ≠ 0 → p ∉ diagInterval n t n →
        ∃ σ ∈ ℱ'.filter (fun σ ↦ σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩), σ p.1 ≠ p.2) := by
  classical
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  let z : Fin n := ⟨0, hn⟩
  obtain ⟨ℱ_max, hsub, hmax_int, hmax_max, hmax_div⟩ :=
    exists_maximal_isIntersectingSet_superset hℱ_int
  obtain ⟨ℱ₁, hiso₁, hdeg₁⟩ := exists_isomorphic_zero_zero_maxDegree ℱ_max
  have h₁_int : Equiv.Perm.IsIntersectingSet (ℱ₁ : Set (Equiv.Perm (Fin n))) :=
    hiso₁.isIntersectingSet_iff.mp hmax_int
  have h₁_max := maximal_of_permFamilyIsomorphic hiso₁ hmax_max
  have h₁_div : k.factorial - (k - 1).factorial ≤ permDiversity ℱ₁ := by
    rw [← hiso₁.permDiversity_eq]; exact hℱ_div.trans hmax_div
  let ℱ₁_γ := ℱ₁.filter (fun σ ↦ σ z ≠ z)
  have hγ₁_card : #ℱ₁_γ = permDiversity ℱ₁ := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := ℱ₁) (p := fun σ ↦ σ z = z)
    have hdeg_eq : permDegree ℱ₁ (z, z) = #(ℱ₁.filter fun σ ↦ σ z = z) := by
      rw [permDegree_def, permStar_def]
    have hdiv_eq := permDiversity_add_permMaxDegree ℱ₁
    have hdeg₁' : permDegree ℱ₁ (z, z) = permMaxDegree ℱ₁ := by
      simpa [z, Fin.mk_zero'] using hdeg₁
    have hγ_def : #ℱ₁_γ = #(ℱ₁.filter fun σ ↦ ¬ σ z = z) := by
      simp only [ℱ₁_γ, ne_eq]
    omega
  have hγ₁_ge : k.factorial - (k - 1).factorial ≤ #ℱ₁_γ := hγ₁_card ▸ h₁_div
  have hk_fact_pos : 0 < k.factorial - (k - 1).factorial := by
    have hk2 : 2 ≤ k := hk
    have : (k - 1).factorial < k.factorial := by
      cases k with | zero => omega | succ r =>
        rw [Nat.factorial_succ]; exact lt_mul_of_one_lt_left (Nat.factorial_pos _) (by omega)
    omega
  obtain ⟨σ₀, hσ₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le hk_fact_pos hγ₁_ge)
  let X : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ ∀ σ ∈ ℱ₁_γ, p ∈ restGraph n σ
  have hX_sub0 : X ⊆ restGraph n σ₀ := fun p hp ↦ (Finset.mem_filter.mp hp).2 σ₀ hσ₀
  have hX_pp : IsPartialPerm n X := by
    have hpp := isPartialPerm_iff.mp (isPartialPerm_restGraph n σ₀)
    rw [isPartialPerm_iff]
    exact ⟨fun p hp q hq ↦ hpp.1 p (hX_sub0 hp) q (hX_sub0 hq),
      fun p hp q hq ↦ hpp.2 p (hX_sub0 hp) q (hX_sub0 hq)⟩
  have hX_nz : ∀ p ∈ X, p.1 ≠ z ∧ p.2 ≠ z := fun p hp ↦ by
    have hr := mem_restGraph.mp (hX_sub0 hp)
    exact ⟨Fin.ne_of_val_ne hr.2.1, Fin.ne_of_val_ne hr.2.2⟩
  have hX_le_nk : #X ≤ n - k := by
    by_contra hlt; push Not at hlt
    have hX_le_n : #X ≤ n - 2 := by
      have h0 := (Finset.mem_filter.mp hσ₀).2
      have hc := card_restGraph hn h0
      exact (Finset.card_le_card hX_sub0).trans hc.le
    have hins_pp : IsPartialPerm n (insert (z, z) X) := by
      rw [isPartialPerm_iff]; simp only [Finset.mem_insert]
      refine ⟨?_, ?_⟩ <;> rintro p (rfl | hp) q (rfl | hq) heq
      · rfl
      · exact absurd heq.symm (hX_nz q hq).1
      · exact absurd heq (hX_nz p hp).1
      · exact (isPartialPerm_iff.mp hX_pp).1 p hp q hq heq
      · rfl
      · exact absurd heq.symm (hX_nz q hq).2
      · exact absurd heq (hX_nz p hp).2
      · exact (isPartialPerm_iff.mp hX_pp).2 p hp q hq heq
    have hnotmem : (z, z) ∉ X := fun h ↦ (hX_nz (z, z) h).1 rfl
    have hγ₁_sub : ℱ₁_γ ⊆ permWith n X \ permWith n (insert (z, z) X) := fun σ hσ ↦ by
      simp only [Finset.mem_sdiff, mem_permWith_iff_forall, Finset.mem_insert]
      refine ⟨fun p hp ↦ (mem_restGraph.mp ((Finset.mem_filter.mp hp).2 σ hσ)).1, fun h ↦ ?_⟩
      exact (Finset.mem_filter.mp hσ).2 (h (z, z) (Or.inl rfl))
    have hcard_bound : #ℱ₁_γ ≤ (n - #X).factorial - (n - #X - 1).factorial := by
      have hle := Finset.card_le_card hγ₁_sub
      rw [Finset.card_sdiff_of_subset (permWith_anti (Finset.subset_insert _ _)),
        card_permWith_eq_factorial hX_pp, card_permWith_eq_factorial hins_pp,
        Finset.card_insert_of_notMem hnotmem, show n - (#X + 1) = n - #X - 1 by omega] at hle
      exact hle
    have hlt_fact := fact_sub_pred_lt_of_lt hk (by omega : n - #X < k)
    omega
  let t : ℕ := n - #X
  have hkt : k ≤ t := by omega
  have htn : t ≤ n := Nat.sub_le n #X
  let α := {i : Fin n // i ≠ z}
  let DX : Finset α := Finset.univ.filter fun i : α ↦ i.1 ∈ X.image Prod.fst
  let RX : Finset α := Finset.univ.filter fun i : α ↦ i.1 ∈ X.image Prod.snd
  let It : Finset α := Finset.univ.filter fun i : α ↦ t ≤ i.1.val
  have hDX_card : #DX = #X := by
    rw [← hX_pp.card_image_fst]
    refine Finset.card_bij (fun i _ ↦ i.1) (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun x hx ↦ ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟨p.1, (hX_nz p hp).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hRX_card : #RX = #X := by
    rw [← hX_pp.card_image_snd]
    refine Finset.card_bij (fun i _ ↦ i.1) (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun y hy ↦ ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨⟨p.2, (hX_nz p hp).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
  have hIt_card : #It = #X := by
    have hc : #It = #(diagInterval n t n) := by
      refine Finset.card_bij (fun i _ ↦ (i.1, i.1))
        (fun i hi ↦ mem_diagInterval.mpr ⟨rfl, (Finset.mem_filter.mp hi).2, i.1.isLt⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg Prod.fst h)) fun p hp ↦ ?_
      have hmem := mem_diagInterval.mp hp
      have hp1z : p.1 ≠ z := Fin.ne_of_val_ne (by simp only [z]; omega)
      exact ⟨⟨p.1, hp1z⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.2.1⟩,
        Prod.ext rfl hmem.1⟩
    rw [hc, card_diagInterval htn le_rfl]; omega
  let fX : {i : α // i ∈ DX} → {j : α // j ∈ RX} := fun i ↦
    let hi := Finset.mem_image.mp (Finset.mem_filter.mp i.2).2
    ⟨⟨hi.choose.2, (hX_nz _ hi.choose_spec.1).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_image.mpr ⟨hi.choose, hi.choose_spec.1, rfl⟩⟩⟩
  have hfX_inj : Function.Injective fX := fun i₁ i₂ h ↦ Subtype.ext <| Subtype.ext <| by
    have h₁ := (Finset.mem_image.mp (Finset.mem_filter.mp i₁.2).2).choose_spec
    have h₂ := (Finset.mem_image.mp (Finset.mem_filter.mp i₂.2).2).choose_spec
    have hv := congrArg (fun x : {j : α // j ∈ RX} ↦ x.1.1) h
    exact h₁.2.symm.trans (((isPartialPerm_iff.mp hX_pp).2 _ h₁.1 _ h₂.1 hv).trans h₂.2)
  have hfX_card : Fintype.card {i : α // i ∈ DX} = Fintype.card {j : α // j ∈ RX} := by
    rw [Fintype.card_coe, Fintype.card_coe, hDX_card, hRX_card]
  let eX : {i : α // i ∈ DX} ≃ {j : α // j ∈ RX} :=
    Equiv.ofBijective fX ((Fintype.bijective_iff_injective_and_card fX).mpr ⟨hfX_inj, hfX_card⟩)
  have heX_spec : ∀ p (hp : p ∈ X) (hi : ⟨p.1, (hX_nz p hp).1⟩ ∈ DX)
      (hj : ⟨p.2, (hX_nz p hp).2⟩ ∈ RX),
      eX ⟨⟨p.1, (hX_nz p hp).1⟩, hi⟩ = ⟨⟨p.2, (hX_nz p hp).2⟩, hj⟩ := by
    intro p hp hi hj
    refine Subtype.ext <| Subtype.ext <| ?_
    have hch := (Finset.mem_image.mp (Finset.mem_filter.mp hi).2).choose_spec
    exact (isPartialPerm_iff.mp hX_pp).1 _ hch.1 p hp hch.2
  have hD_It : Fintype.card {i : α // i ∈ DX} = Fintype.card {j : α // j ∈ It} := by
    rw [Fintype.card_coe, Fintype.card_coe, hDX_card, hIt_card]
  have hDc_Ic : Fintype.card {i : α // i ∉ DX} = Fintype.card {j : α // j ∉ It} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hDX_card, hIt_card]
  have hRc_Ic : Fintype.card {i : α // i ∉ RX} = Fintype.card {j : α // j ∉ It} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hRX_card, hIt_card]
  let eD : {i : α // i ∈ DX} ≃ {j : α // j ∈ It} := Fintype.equivOfCardEq hD_It
  let eR : {i : α // i ∈ RX} ≃ {j : α // j ∈ It} := eX.symm.trans eD
  let r₁ : Equiv.Perm α := (Equiv.sumCompl (· ∈ DX)).symm.trans
    ((Equiv.sumCongr eD (Fintype.equivOfCardEq hDc_Ic)).trans (Equiv.sumCompl (· ∈ It)))
  let p₁ : Equiv.Perm α := (Equiv.sumCompl (· ∈ RX)).symm.trans
    ((Equiv.sumCongr eR (Fintype.equivOfCardEq hRc_Ic)).trans (Equiv.sumCompl (· ∈ It)))
  let ρ : Equiv.Perm (Fin n) := (Equiv.Perm.ofSubtype r₁)⁻¹
  let π : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype p₁
  have hρz : ρ z = z := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (Equiv.Perm.ofSubtype_apply_of_not_mem r₁ (not_not.mpr rfl)).symm
  have hπz : π z = z := Equiv.Perm.ofSubtype_apply_of_not_mem p₁ (not_not.mpr rfl)
  have hπz_inv : π⁻¹ z = z := (Equiv.Perm.inv_eq_iff_eq.mpr hπz.symm)
  let ℱ' : Finset (Equiv.Perm (Fin n)) := ℱ₁.image fun σ ↦ π * σ * ρ
  have hiso' : PermFamilyIsomorphic ℱ₁ ℱ' := permFamilyIsomorphic_iff.mpr ⟨π, ρ, rfl⟩
  have hr₁_mem : ∀ (i : α) (hi : i ∈ DX), r₁ i = (eD ⟨i, hi⟩).1 := fun i hi ↦ by
    have hinv : (Equiv.sumCompl (· ∈ DX)).symm i = Sum.inl ⟨i, hi⟩ :=
      (Equiv.symm_apply_eq _).mpr (Equiv.sumCompl_apply_inl ⟨i, hi⟩).symm
    simp [r₁, hinv]
  have hp₁_mem : ∀ (i : α) (hi : i ∈ RX), p₁ i = (eR ⟨i, hi⟩).1 := fun i hi ↦ by
    have hinv : (Equiv.sumCompl (· ∈ RX)).symm i = Sum.inl ⟨i, hi⟩ :=
      (Equiv.symm_apply_eq _).mpr (Equiv.sumCompl_apply_inl ⟨i, hi⟩).symm
    simp [p₁, hinv]
  have hX_pair : ∀ j : Fin n, t ≤ j.val → (ρ j, π⁻¹ j) ∈ X := fun j hj ↦ by
    have hjz : j ≠ z := Fin.ne_of_val_ne (by simp only [z]; omega)
    have hjIt : (⟨j, hjz⟩ : α) ∈ It := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    let a_sub := eD.symm ⟨⟨j, hjz⟩, hjIt⟩
    let a : α := a_sub.1
    have haDX : a ∈ DX := a_sub.2
    have ha_eq : eD ⟨a, haDX⟩ = ⟨⟨j, hjz⟩, hjIt⟩ := eD.apply_symm_apply _
    have hρj : ρ j = a.1 := by
      have hof := Equiv.Perm.ofSubtype_apply_of_mem r₁ a.2
      have hr1 := hr₁_mem a haDX
      rw [hr1, ha_eq] at hof
      have hinv : ρ⁻¹ a.1 = j := hof
      exact Equiv.Perm.inv_eq_iff_eq.mpr hinv.symm
    have hch := (Finset.mem_image.mp (Finset.mem_filter.mp haDX).2).choose_spec
    let q := (Finset.mem_image.mp (Finset.mem_filter.mp haDX).2).choose
    have hqX : q ∈ X := hch.1
    have hq1 : q.1 = a.1 := hch.2
    have hq1_ne : q.1 ≠ z := (hX_nz q hqX).1
    have hq2_ne : q.2 ≠ z := (hX_nz q hqX).2
    have hq1DX : (⟨q.1, hq1_ne⟩ : α) ∈ DX := by
      simpa [hq1] using haDX
    have hq2RX : (⟨q.2, hq2_ne⟩ : α) ∈ RX :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨q, hqX, rfl⟩⟩
    have hπq2 : π q.2 = j := by
      have hof := Equiv.Perm.ofSubtype_apply_of_mem p₁ hq2_ne
      have hp1 := hp₁_mem ⟨q.2, hq2_ne⟩ hq2RX
      have heR : eR ⟨⟨q.2, hq2_ne⟩, hq2RX⟩ = eD ⟨⟨q.1, hq1_ne⟩, hq1DX⟩ := by
        dsimp [eR]; congr 1; exact (Equiv.symm_apply_eq eX).mpr (heX_spec q hqX hq1DX hq2RX).symm
      have ha' : (⟨⟨q.1, hq1_ne⟩, hq1DX⟩ : {i : α // i ∈ DX}) = ⟨a, haDX⟩ :=
        Subtype.ext (Subtype.ext hq1)
      rw [heR, ha', ha_eq] at hp1
      rw [hp1] at hof; exact hof
    have hπj : π⁻¹ j = q.2 := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hπq2.symm
    rw [hρj, hπj, ← hq1]; exact hqX
  have hX_avoid : ∀ p : Fin n × Fin n, p.1 ≠ z → p.2 ≠ z → p ∉ diagInterval n t n →
      (ρ p.1, π⁻¹ p.2) ∉ X := by
    intro p hp1 hp2 hpnot hmem
    have hρp1 : ρ p.1 ≠ z := fun h ↦ hp1 (hρz ▸ ρ.injective (h.trans hρz.symm))
    have hπp2 : π⁻¹ p.2 ≠ z := fun h ↦ hp2 (hπz_inv ▸ π⁻¹.injective (h.trans hπz_inv.symm))
    have h1DX : (⟨ρ p.1, hρp1⟩ : α) ∈ DX :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨_, hmem, rfl⟩⟩
    have h2RX : (⟨π⁻¹ p.2, hπp2⟩ : α) ∈ RX :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨_, hmem, rfl⟩⟩
    have hr_val : r₁ ⟨ρ p.1, hρp1⟩ = ⟨p.1, hp1⟩ := by
      have hof := Equiv.Perm.ofSubtype_apply_of_mem r₁ hρp1
      have hinv : (Equiv.Perm.ofSubtype r₁) (ρ p.1) = p.1 := by
        change (ρ⁻¹ (ρ p.1)) = p.1; simp
      exact Subtype.ext (hof.symm.trans hinv)
    have hp_val : p₁ ⟨π⁻¹ p.2, hπp2⟩ = ⟨p.2, hp2⟩ := by
      have hof := Equiv.Perm.ofSubtype_apply_of_mem p₁ hπp2
      have hinv : π (π⁻¹ p.2) = p.2 := π.apply_symm_apply p.2
      exact Subtype.ext (hof.symm.trans hinv)
    have h1_It : (⟨p.1, hp1⟩ : α) ∈ It := by
      rw [← hr_val, hr₁_mem ⟨ρ p.1, hρp1⟩ h1DX]; exact (eD ⟨⟨ρ p.1, hρp1⟩, h1DX⟩).2
    have hp_eq : p.1 = p.2 := by
      have he1 : (⟨p.1, hp1⟩ : α) = (eD ⟨⟨ρ p.1, hρp1⟩, h1DX⟩).1 := by
        rw [← hr_val, hr₁_mem ⟨ρ p.1, hρp1⟩ h1DX]
      have he2 : (⟨p.2, hp2⟩ : α) = (eD ⟨⟨ρ p.1, hρp1⟩, h1DX⟩).1 := by
        rw [← hp_val, hp₁_mem ⟨π⁻¹ p.2, hπp2⟩ h2RX]
        dsimp [eR]; congr 2
        exact (Equiv.symm_apply_eq eX).mpr (heX_spec _ hmem h1DX h2RX).symm
      exact congrArg Subtype.val (he1.trans he2.symm)
    exact hpnot (mem_diagInterval.mpr ⟨hp_eq, (Finset.mem_filter.mp h1_It).2, p.1.isLt⟩)
  have hγ_img : ℱ'.filter (fun σ ↦ σ z ≠ z) = ℱ₁_γ.image (fun σ ↦ π * σ * ρ) := by
    ext τ; simp only [Finset.mem_filter, Finset.mem_image, ℱ', ℱ₁_γ]
    constructor
    · rintro ⟨⟨σ, hσ, rfl⟩, hne⟩
      refine ⟨σ, ⟨hσ, fun hz ↦ hne ?_⟩, rfl⟩
      simp [Equiv.Perm.mul_apply, hρz, hz, hπz]
    · rintro ⟨σ, ⟨hσ, hne⟩, rfl⟩
      refine ⟨⟨σ, hσ, rfl⟩, fun hz ↦ hne ?_⟩
      simp only [Equiv.Perm.mul_apply, hρz] at hz
      exact π.injective (hz.trans hπz.symm)
  refine ⟨ℱ', t, hkt, htn, (Finset.card_le_card hsub).trans (hiso₁.trans hiso').card_eq.le,
    fun hcard ↦ ?_, hiso'.isIntersectingSet_iff.mp h₁_int,
    maximal_of_permFamilyIsomorphic hiso' h₁_max, ?_, ?_, ?_, ?_⟩
  · have heq : #ℱ = #ℱ_max := le_antisymm (Finset.card_le_card hsub)
      (by rw [hcard, ← (hiso₁.trans hiso').card_eq])
    rw [Finset.eq_of_subset_of_card_le hsub heq.ge]
    exact hiso₁.trans hiso'
  · have hdeg' : permDegree ℱ' (z, z) = permMaxDegree ℱ' := by
      rw [show ℱ' = ℱ₁.image (fun σ ↦ π * σ * ρ) from rfl, permDegree_image_mul_lr,
        hρz, hπz_inv, ← hiso'.permMaxDegree_eq]
      simpa [z, Fin.mk_zero'] using hdeg₁
    simpa [z] using hdeg'
  · change k.factorial - (k - 1).factorial ≤ #(ℱ'.filter (fun σ ↦ σ z ≠ z))
    rw [hγ_img, Finset.card_image_of_injective _ (mul_lr_inj' π ρ)]
    exact hγ₁_ge
  · intro τ hτ q hq
    change τ ∈ ℱ'.filter (fun σ ↦ σ z ≠ z) at hτ
    rw [hγ_img, Finset.mem_image] at hτ
    obtain ⟨σ, hσ, rfl⟩ := hτ
    have hqm := mem_diagInterval.mp hq
    have hq1_ne : q.1 ≠ z := Fin.ne_of_val_ne (by simp only [z]; omega)
    have hq2_ne : q.2 ≠ z := Fin.ne_of_val_ne (by rw [← hqm.1]; simp only [z]; omega)
    have hX := (Finset.mem_filter.mp (hX_pair q.1 hqm.2.1)).2 σ hσ
    have hmem : σ (ρ q.1) = π⁻¹ q.1 := (mem_restGraph.mp hX).1
    refine mem_restGraph.mpr ⟨?_, fun h ↦ hq1_ne (Fin.ext h), fun h ↦ hq2_ne (Fin.ext h)⟩
    simp only [Equiv.Perm.mul_apply, hmem, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]; exact hqm.1
  · intro p hp1 hp2 hpnot
    have hp1z : p.1 ≠ z := Fin.ne_of_val_ne hp1
    have hp2z : p.2 ≠ z := Fin.ne_of_val_ne hp2
    have hnotX := hX_avoid p hp1z hp2z hpnot
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnotX
    obtain ⟨σ, hσ, hnot⟩ := hnotX
    have hρp1 : (ρ p.1).val ≠ 0 :=
      Fin.val_ne_of_ne fun h ↦ hp1z (hρz ▸ ρ.injective (h.trans hρz.symm))
    have hπp2 : (π⁻¹ p.2).val ≠ 0 :=
      Fin.val_ne_of_ne fun h ↦ hp2z (hπz_inv ▸ π⁻¹.injective (h.trans hπz_inv.symm))
    refine ⟨π * σ * ρ, ?_, fun heq ↦ hnot (mem_restGraph.mpr ⟨?_, hρp1, hπp2⟩)⟩
    · change π * σ * ρ ∈ ℱ'.filter (fun σ ↦ σ z ≠ z)
      rw [hγ_img]
      exact Finset.mem_image_of_mem _ hσ
    · simp only [Equiv.Perm.mul_apply] at heq
      simpa using congrArg (π⁻¹ ·) heq

end Normalization

/-! ### 2. Equality at `t = k` -/

section EqualityCase

/-- When `t = k` (all permutations moving `0` fix `[k, n)` pointwise), inclusion-maximality
forces `ℱ' = EFamily n k`. -/
theorem eq_eFamily_of_t_eq_k {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 2)
    {ℱ' : Finset (Equiv.Perm (Fin n))}
    (hℱ'_int : Equiv.Perm.IsIntersectingSet (ℱ' : Set (Equiv.Perm (Fin n))))
    (hℱ'_max : ∀ σ : Equiv.Perm (Fin n),
      Equiv.Perm.IsIntersectingSet (insert σ (ℱ' : Set (Equiv.Perm (Fin n)))) → σ ∈ ℱ')
    (hdiv : k.factorial - (k - 1).factorial ≤
      #(ℱ'.filter (fun σ ↦ σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩)))
    (hdiag : ∀ σ ∈ ℱ'.filter (fun σ ↦ σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩),
      diagInterval n k n ⊆ restGraph n σ) :
    ℱ' = EFamily n k := by
  have hn0 : 0 < n := by omega
  let z : Fin n := ⟨0, hn0⟩
  let ℱ'_γ := ℱ'.filter (fun σ ↦ σ z ≠ z)
  let ℱ'_Δ := ℱ'.filter (fun σ ↦ σ z = z)
  have hγ_sub : ℱ'_γ ⊆ HFamily n k := fun σ hσ ↦ by
    have hm := Finset.mem_filter.mp hσ
    refine (mem_hFamily_of_pos hn0).mpr ⟨hm.2, fun i hik ↦ ?_⟩
    exact (mem_restGraph.mp
      (hdiag σ hσ (mem_diagInterval (p := (i, i)).mpr ⟨rfl, hik, i.isLt⟩))).1
  have hγ_eq : ℱ'_γ = HFamily n k := by
    refine Finset.eq_of_subset_of_card_le hγ_sub ?_
    rw [card_hFamily (by omega) (by omega)]
    exact hdiv
  have hΔ_eq : ℱ'_Δ = hittingPermFamily n (HFamily n k) := by
    ext π; simp only [ℱ'_Δ, Finset.mem_filter, mem_hittingPermFamily_of_pos hn0]
    constructor
    · rintro ⟨hπ, hπ0⟩
      refine ⟨hπ0, fun σ hσ ↦ ?_⟩
      have hσ' : σ ∈ ℱ' := Finset.mem_of_mem_filter _ (hγ_eq ▸ hσ)
      exact (Equiv.Perm.isIntersectingSet_iff.mp hℱ'_int) π hπ σ hσ'
    · rintro ⟨hπ0, hhit⟩
      refine ⟨hℱ'_max π ?_, hπ0⟩
      rw [Equiv.Perm.isIntersectingSet_iff]
      intro a ha b hb
      have hint : ∀ τ ∈ ℱ', Equiv.Perm.Intersecting π τ := fun τ hτ ↦ by
        by_cases hτ0 : τ z = z
        · exact Equiv.Perm.intersecting_iff.mpr ⟨z, hπ0.trans hτ0.symm⟩
        · exact hhit τ (hγ_eq ▸ Finset.mem_filter.mpr ⟨hτ, hτ0⟩)
      rcases Set.mem_insert_iff.mp ha with rfl | ha' <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hb'
      · exact Equiv.Perm.intersecting_iff.mpr ⟨z, rfl⟩
      · exact hint b (Finset.mem_coe.mp hb')
      · exact (hint a (Finset.mem_coe.mp ha')).symm
      · exact (Equiv.Perm.isIntersectingSet_iff.mp hℱ'_int) a ha' b hb'
  rw [eFamily_def, ← hΔ_eq, ← hγ_eq]
  ext σ; simp only [Finset.mem_union, Finset.mem_filter, ℱ'_γ, ℱ'_Δ]
  tauto

end EqualityCase

/-! ### 3. Erdős–Lovász Minimal Hitting Sets Bound -/

section HitSets

/-- Erdős–Lovász minimal hitting-set bound: if every `R ∈ 𝒢` has `#R ≤ m`, then there are at most
`m ^ i` minimal hitting sets of size `i`. -/
theorem card_minimal_hitting_sets_le {α : Type*} [DecidableEq α]
    {𝒢 : Finset (Finset α)} {m : ℕ} (h𝒢_bd : ∀ R ∈ 𝒢, #R ≤ m) (i : ℕ) :
    #{H ∈ (𝒢.biUnion id).powersetCard i |
      (∀ R ∈ 𝒢, ¬ Disjoint H R) ∧ ∀ x ∈ H, ∃ R ∈ 𝒢, Disjoint (H.erase x) R} ≤ m ^ i := by
  classical
  let step : Finset (Finset α) → Finset (Finset α) := fun 𝒯 ↦
    𝒯.biUnion fun S ↦
      if h : ∃ R ∈ 𝒢, Disjoint S R then h.choose.image fun x ↦ insert x S else ∅
  let T : ℕ → Finset (Finset α) := Nat.rec {∅} (fun _ 𝒯 ↦ step 𝒯)
  have hT_card_set : ∀ j, ∀ S ∈ T j, #S = j := by
    intro j; induction j with
    | zero => intro S hS; simp [Finset.mem_singleton.mp hS]
    | succ j ih =>
      intro S' hS'
      obtain ⟨S, hS, hmem⟩ := Finset.mem_biUnion.mp hS'
      split_ifs at hmem with h
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hmem
        have hxS : x ∉ S := Finset.disjoint_right.mp h.choose_spec.2 hx
        rw [Finset.card_insert_of_notMem hxS, ih S hS]
      · simp at hmem
  have hT_size : ∀ j, #(T j) ≤ m ^ j := by
    intro j; induction j with
    | zero => simp [T]
    | succ j ih =>
      calc #(T (j + 1))
          ≤ ∑ S ∈ T j, #(if h : ∃ R ∈ 𝒢, Disjoint S R then
              h.choose.image fun x ↦ insert x S else ∅) := Finset.card_biUnion_le
        _ ≤ ∑ _S ∈ T j, m := by
            refine Finset.sum_le_sum fun S _ ↦ ?_
            split_ifs with h
            · exact Finset.card_image_le.trans (h𝒢_bd _ h.choose_spec.1)
            · simp
        _ = #(T j) * m := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ m ^ j * m := Nat.mul_le_mul_right m ih
        _ = m ^ (j + 1) := (pow_succ m j).symm
  have hT_cover : ∀ H : Finset α, (∀ R ∈ 𝒢, ¬ Disjoint H R) →
      (∀ x ∈ H, ∃ R ∈ 𝒢, Disjoint (H.erase x) R) →
      ∀ j ≤ #H, ∃ S ∈ T j, S ⊆ H := by
    intro H hhit hmin j
    induction j with
    | zero => intro _; exact ⟨∅, Finset.mem_singleton.mpr rfl, Finset.empty_subset H⟩
    | succ j ih =>
      intro hj
      obtain ⟨S, hST, hSH⟩ := ih (Nat.le_of_succ_le hj)
      have hSneH : S ≠ H := fun heq ↦ by
        have hcard := hT_card_set j S hST; rw [heq] at hcard; omega
      have hnotSub : ¬ H ⊆ S := fun hsub ↦ hSneH (Finset.Subset.antisymm hSH hsub)
      obtain ⟨x, hxH, hxS⟩ := Finset.not_subset.mp hnotSub
      obtain ⟨R₀, hR₀G, hR₀disj⟩ := hmin x hxH
      have hSdisj : Disjoint S R₀ :=
        hR₀disj.mono_left (Finset.subset_erase.mpr ⟨hSH, hxS⟩)
      have hex : ∃ R ∈ 𝒢, Disjoint S R := ⟨R₀, hR₀G, hSdisj⟩
      obtain ⟨y, hyH, hyR⟩ := Finset.not_disjoint_iff.mp (hhit _ hex.choose_spec.1)
      refine ⟨insert y S, Finset.mem_biUnion.mpr ⟨S, hST, ?_⟩,
        Finset.insert_subset_iff.mpr ⟨hyH, hSH⟩⟩
      rw [dite_eq_left hex]
      exact Finset.mem_image_of_mem _ hyR
  have hsub : #{H ∈ (𝒢.biUnion id).powersetCard i |
      (∀ R ∈ 𝒢, ¬ Disjoint H R) ∧ ∀ x ∈ H, ∃ R ∈ 𝒢, Disjoint (H.erase x) R} ≤ #(T i) := by
    refine Finset.card_le_card fun H hH ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hH
    obtain ⟨S, hST, hSH⟩ := hT_cover H hH.2.1 hH.2.2 i hH.1.2.ge
    have heq := Finset.eq_of_subset_of_card_le hSH (by rw [hT_card_set i S hST, hH.1.2])
    exact heq ▸ hST
  exact hsub.trans (hT_size i)

/-- Lemma 6 (`diversity.tex:364-366`): `ℱ_γ(α_{t+1,n})` avoids every element of `[1, t-1]^2` (no
1-hitting sets) and has at most `(t - 2) ^ i` minimal `i`-hitting sets in `[1, t-1]^2` for
`2 ≤ i ≤ t - 1`. -/
theorem hitsets_card_le {n t : ℕ} (ht : 3 ≤ t) (htn : t ≤ n)
    {ℱγ : Finset (Equiv.Perm (Fin n))}
    (hγ_ne0 : ∀ σ ∈ ℱγ, σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩)
    (hγ_diag : ∀ σ ∈ ℱγ, diagInterval n t n ⊆ restGraph n σ)
    (hγ_avoid : ∀ p : Fin n × Fin n, 1 ≤ p.1.val → p.1.val < t →
      1 ≤ p.2.val → p.2.val < t → ∃ σ ∈ ℱγ, σ p.1 ≠ p.2) :
    let box : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun p ↦ 1 ≤ p.1.val ∧ p.1.val < t ∧ 1 ≤ p.2.val ∧ p.2.val < t
    let 𝒢 : Finset (Finset (Fin n × Fin n)) :=
      ℱγ.image fun σ ↦ restGraph n σ \ diagInterval n t n
    (∀ p ∈ box, ∃ R ∈ 𝒢, p ∉ R) ∧
      ∀ i, 2 ≤ i → i ≤ t - 1 →
        #{H ∈ box.powersetCard i |
          (∀ R ∈ 𝒢, ¬ Disjoint H R) ∧ ∀ x ∈ H, ∃ R ∈ 𝒢, Disjoint (H.erase x) R} ≤
          (t - 2) ^ i := by
  intro box 𝒢
  have h𝒢_cov_box : ∀ p ∈ box, ∃ R ∈ 𝒢, p ∉ R := fun p hp ↦ by
    have hm := (Finset.mem_filter.mp hp).2
    obtain ⟨σ, hσ, hne⟩ := hγ_avoid p hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
    exact ⟨restGraph n σ \ diagInterval n t n, Finset.mem_image_of_mem _ hσ,
      fun h ↦ hne (mem_restGraph.mp (Finset.sdiff_subset h)).1⟩
  have h𝒢_bd : ∀ R ∈ 𝒢, #R ≤ t - 2 := fun R hR ↦ by
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hR
    rw [Finset.card_sdiff_of_subset (hγ_diag σ hσ), card_restGraph (by omega) (hγ_ne0 σ hσ),
      card_diagInterval htn le_rfl]
    omega
  refine ⟨h𝒢_cov_box, fun i _ _ ↦ ?_⟩
  have hsub : {H ∈ box.powersetCard i |
      (∀ R ∈ 𝒢, ¬ Disjoint H R) ∧ ∀ x ∈ H, ∃ R ∈ 𝒢, Disjoint (H.erase x) R} ⊆
      {H ∈ (𝒢.biUnion id).powersetCard i |
      (∀ R ∈ 𝒢, ¬ Disjoint H R) ∧ ∀ x ∈ H, ∃ R ∈ 𝒢, Disjoint (H.erase x) R} := by
    intro H hH
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hH ⊢
    refine ⟨⟨fun x hx ↦ ?_, hH.1.2⟩, hH.2⟩
    by_contra hxU
    have hx_not : ∀ R ∈ 𝒢, x ∉ R := fun R hR hxR ↦ hxU (Finset.mem_biUnion.mpr ⟨R, hR, hxR⟩)
    obtain ⟨R₀, hR₀G, hdisj⟩ := hH.2.2 x hx
    exact (hH.2.1 R₀ hR₀G) (Finset.disjoint_left.mpr fun y hy hyR ↦
      if hyx : y = x then hx_not R₀ hR₀G (hyx ▸ hyR)
      else Finset.disjoint_left.mp hdisj (Finset.mem_erase.mpr ⟨hyx, hy⟩) hyR)
  have h1 := Finset.card_le_card hsub
  have h2 := card_minimal_hitting_sets_le h𝒢_bd i
  refine h1.trans ?_; convert h2

end HitSets

/-! ### 4. Case 2 (`k < t ≤ 4k`, `1600 * k^2 ≤ n`, `10000 ≤ n`) -/

section CaseTwo

private lemma exp_one_le_eleven_div_four' : Real.exp 1 ≤ (11 : ℝ) / 4 := by
  have hb := Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb ⊢; linarith

private lemma sum_le_two_mul_zero_of_step {a : ℕ → ℕ} {N : ℕ}
    (hstep : ∀ s, s + 1 < N → 2 * a (s + 1) ≤ a s) :
    ∑ s ∈ Finset.range N, a s ≤ 2 * a 0 := by
  cases N with
  | zero => simp
  | succ K =>
    have hgeom : ∀ M, M ≤ K → ∑ s ∈ Finset.range (M + 1), a s + a M ≤ 2 * a 0 := by
      intro M hM; induction M with
      | zero => simp; omega
      | succ m ihm =>
        rw [Finset.sum_range_succ (n := m + 1)]
        have h1 := ihm (Nat.le_of_succ_le hM)
        have h2 := hstep m (by omega)
        omega
    have hfin := hgeom K le_rfl
    omega

private lemma sum_choose_mul_numDerangements_le' {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Finset.range k, (k - 1).choose i * numDerangements (n - 1 - i) ≤ (n - 1).factorial := by
  let z : Fin n := ⟨0, by omega⟩
  have hB : IsPartialPerm n {(z, z)} := isPartialPerm_iff.mpr (by simp)
  have hd1 : Disjoint (({(z, z)} : Finset (Fin n × Fin n)).image Prod.fst)
      ((diagInterval n k n).image Prod.fst) := by
    rw [Finset.image_singleton, Finset.disjoint_singleton_left, Finset.mem_image]
    rintro ⟨p, hp, h0⟩
    have hpk := (mem_diagInterval.mp hp).2.1
    have hval := congrArg Fin.val h0; simp only [z] at hval; omega
  have hd2 : Disjoint (({(z, z)} : Finset (Fin n × Fin n)).image Prod.snd)
      ((diagInterval n k n).image Prod.snd) := by
    rw [Finset.image_singleton, Finset.disjoint_singleton_left, Finset.mem_image]
    rintro ⟨p, hp, h0⟩
    have hmem := mem_diagInterval.mp hp
    have hval := congrArg Fin.val h0; simp only [z] at hval; have := hmem.1; omega
  have havoid :=
    card_permWithAvoid_eq_sum_derangements hB (isPartialPerm_diagInterval n k n) hd1 hd2
  have hcw := card_permWith_eq_factorial hB; rw [Finset.card_singleton] at hcw
  rw [Finset.card_singleton, card_diagInterval hkn le_rfl,
    show n - 1 - (n - k) = k - 1 by omega, show k - 1 + 1 = k by omega] at havoid
  rw [← havoid, ← hcw]
  exact Finset.card_le_card fun _ hσ ↦ mem_permWith.mpr (mem_permWithAvoid.mp hσ).1

private lemma sum_choose_succ_sub' {n k : ℕ} (hk : 2 ≤ k) :
    ∑ i ∈ Finset.range k, (k - 1).choose i * numDerangements (n - 1 - i) =
      ∑ i ∈ Finset.range (k - 1), (k - 2).choose i * numDerangements (n - 1 - i) +
        ∑ j ∈ Finset.range (k - 1), (k - 2).choose j * numDerangements (n - 2 - j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
    Finset.sum_range_succ' (fun i ↦ (m + 1).choose i * numDerangements (n - 1 - i)),
    Finset.sum_range_succ' (fun i ↦ m.choose i * numDerangements (n - 1 - i))]
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ', Nat.add_mul,
    show ∀ i, n - 1 - (i + 1) = n - 2 - i by intro i; omega]
  rw [Finset.sum_add_distrib, Finset.sum_range_succ (fun i ↦ m.choose (i + 1) * _),
    Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), zero_mul, add_zero]
  ring

private lemma hittingPermFamily_hFamily_step_ge {n m : ℕ} (hn : 10000 ≤ n) (hm : 2 ≤ m)
    (hm_lt : m < n) :
    ((n - 2).factorial : ℝ) / Real.exp 1 ≤
      (#(hittingPermFamily n (HFamily n m)) : ℝ) -
        (#(hittingPermFamily n (HFamily n (m + 1))) : ℝ) := by
  have h1 : #(hittingPermFamily n (HFamily n (m + 1))) +
      ∑ j ∈ Finset.range m, (m - 1).choose j * numDerangements (n - 2 - j) =
      #(hittingPermFamily n (HFamily n m)) := by
    rw [card_hittingPermFamily_hFamily (by omega : 2 ≤ m + 1) (by omega),
      card_hittingPermFamily_hFamily hm (by omega),
      sum_choose_succ_sub' (n := n) (k := m + 1) (by omega),
      show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega]
    have hle1 := sum_choose_mul_numDerangements_le' (n := n) (k := m + 1) (by omega) (by omega)
    have hle2 := sum_choose_mul_numDerangements_le' (n := n) (k := m) hm (by omega)
    rw [sum_choose_succ_sub' (n := n) (k := m + 1) (by omega),
      show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega] at hle1
    omega
  have hge_terms : numDerangements (n - 2) + numDerangements (n - 3) ≤
      ∑ j ∈ Finset.range m, (m - 1).choose j * numDerangements (n - 2 - j) := by
    have hsub : Finset.range 2 ⊆ Finset.range m :=
      fun x hx ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) hm)
    calc numDerangements (n - 2) + numDerangements (n - 3)
        ≤ 1 * numDerangements (n - 2) + (m - 1) * numDerangements (n - 3) := by
            have hm1 : 1 ≤ m - 1 := by omega
            nlinarith
      _ = ∑ j ∈ Finset.range 2, (m - 1).choose j * numDerangements (n - 2 - j) := by
            rw [Finset.sum_range_succ, Finset.sum_range_one]
            simp [show n - 2 - 1 = n - 3 by omega]
      _ ≤ ∑ j ∈ Finset.range m, (m - 1).choose j * numDerangements (n - 2 - j) :=
            Finset.sum_le_sum_of_subset hsub
  have hd2 : ((n - 2).factorial : ℝ) / Real.exp 1 - 1 ≤ (numDerangements (n - 2) : ℝ) := by
    have ha := (abs_le.mp (abs_numDerangements_sub_div_exp_le (n - 2))).1
    have hinv : 1 / (((n - 2 : ℕ) : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ (n - 2 : ℕ) by positivity]) (by positivity)
    linarith
  have hd3 : (1 : ℝ) ≤ (numDerangements (n - 3) : ℝ) := by
    have ha := (abs_le.mp (abs_numDerangements_sub_div_exp_le (n - 3))).1
    have hinv : 1 / (((n - 3 : ℕ) : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ (n - 3 : ℕ) by positivity]) (by positivity)
    have hfac : (24 : ℝ) ≤ ((n - 3).factorial : ℝ) := by
      exact_mod_cast
        (show (4 : ℕ).factorial ≤ (n - 3).factorial from Nat.factorial_le (by omega))
    have hexp : Real.exp 1 ≤ 3 := exp_one_le_eleven_div_four'.trans (by norm_num)
    have hdiv : (8 : ℝ) ≤ ((n - 3).factorial : ℝ) / Real.exp 1 := by
      rw [le_div_iff₀ (Real.exp_pos 1)]; linarith
    linarith
  have hle_nat : numDerangements (n - 2) + numDerangements (n - 3) +
      #(hittingPermFamily n (HFamily n (m + 1))) ≤ #(hittingPermFamily n (HFamily n m)) := by
    omega
  have hcast : ((numDerangements (n - 2) : ℝ) + (numDerangements (n - 3) : ℝ)) ≤
      (#(hittingPermFamily n (HFamily n m)) : ℝ) -
        (#(hittingPermFamily n (HFamily n (m + 1))) : ℝ) := by
    have hsub : ((numDerangements (n - 2) + numDerangements (n - 3) +
          #(hittingPermFamily n (HFamily n (m + 1))) : ℕ) : ℝ) ≤
        (#(hittingPermFamily n (HFamily n m)) : ℝ) := by exact_mod_cast hle_nat
    push_cast at hsub; linarith
  linarith

private lemma numDerangements_le_factorial (m : ℕ) : numDerangements m ≤ m.factorial := by
  classical
  rw [← card_derangements_fin_eq_numDerangements]
  calc Fintype.card (derangements (Fin m))
      ≤ Fintype.card (Equiv.Perm (Fin m)) :=
          Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = m.factorial := by rw [Fintype.card_perm, Fintype.card_fin]

/-- Case 2 (`k < t ≤ 4k`, `1600 * k^2 ≤ n`, `10000 ≤ n`): `#ℱ' < #(EFamily n k)`. -/
theorem case_two_card_lt {n k t : ℕ} (hn : 10000 ≤ n) (hk : 2 ≤ k) (hkt : k < t)
    (htk : t ≤ 4 * k) (hkn_sq : 1600 * k ^ 2 ≤ n) {ℱ' : Finset (Equiv.Perm (Fin n))}
    (hℱ'_int : Equiv.Perm.IsIntersectingSet (ℱ' : Set (Equiv.Perm (Fin n))))
    (hdiag : ∀ σ ∈ ℱ'.filter (fun σ ↦ σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩),
      diagInterval n t n ⊆ restGraph n σ)
    (havoid : ∀ p : Fin n × Fin n, 1 ≤ p.1.val → p.1.val < t → 1 ≤ p.2.val → p.2.val < t →
      ∃ σ ∈ ℱ'.filter (fun σ ↦ σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩), σ p.1 ≠ p.2) :
    #ℱ' < #(EFamily n k) := by
  classical
  have ht : 3 ≤ t := by omega
  have ht2n : 100 * t ^ 2 ≤ n := by nlinarith
  have htn : t ≤ n := by nlinarith
  have h2tn : 2 * t ≤ n - t := by
    have h3t : 3 * t ≤ t ^ 2 := by nlinarith
    omega
  have hn0 : 0 < n := by omega
  let z : Fin n := ⟨0, hn0⟩
  let ℱ'_γ := ℱ'.filter fun σ ↦ σ z ≠ z
  let ℱ'_Δ := ℱ'.filter fun σ ↦ σ z = z
  have hcard_split : #ℱ' = #ℱ'_Δ + #ℱ'_γ := by
    have h := Finset.card_filter_add_card_filter_not (s := ℱ') (p := fun σ ↦ σ z = z)
    simp only [← ne_eq] at h; exact h.symm
  have hγ_ne : ℱ'_γ.Nonempty := by
    have ht1 : 1 < t := by omega
    obtain ⟨σ, hσ, _⟩ := havoid (⟨1, by omega⟩, ⟨1, by omega⟩) le_rfl ht1 le_rfl ht1
    exact ⟨σ, hσ⟩
  have hγ_sub : ℱ'_γ ⊆ permWith n (diagInterval n t n) := fun σ hσ ↦
    mem_permWith.mpr ((hdiag σ hσ).trans (Finset.filter_subset _ _))
  have hγ_le : #ℱ'_γ ≤ (n - 3).factorial := by
    calc #ℱ'_γ ≤ #(permWith n (diagInterval n t n)) := Finset.card_le_card hγ_sub
      _ = (n - #(diagInterval n t n)).factorial :=
            card_permWith_eq_factorial (isPartialPerm_diagInterval n t n)
      _ = t.factorial := by rw [card_diagInterval htn le_rfl, Nat.sub_sub_self htn]
      _ ≤ (n - 3).factorial := Nat.factorial_le (by omega)
  let 𝒩_k := hittingPermFamily n (HFamily n k)
  let 𝒩_t := hittingPermFamily n (HFamily n t)
  have hN_sub : 𝒩_t ⊆ 𝒩_k := fun π hπ ↦ by
    have hm := (mem_hittingPermFamily_of_pos hn0).mp hπ
    refine (mem_hittingPermFamily_of_pos hn0).mpr ⟨hm.1, fun σ hσ ↦ hm.2 σ ?_⟩
    have hσm := (mem_hFamily_of_pos hn0).mp hσ
    exact (mem_hFamily_of_pos hn0).mpr ⟨hσm.1, fun i hi ↦ hσm.2 i (by omega)⟩
  have hN_diff_ge : ((n - 2).factorial : ℝ) / Real.exp 1 ≤ (#𝒩_k : ℝ) - (#𝒩_t : ℝ) := by
    have hrec : ∀ r, k + r ≤ t →
        ((r : ℝ) * (((n - 2).factorial : ℝ) / Real.exp 1)) ≤
          (#(hittingPermFamily n (HFamily n k)) : ℝ) -
            (#(hittingPermFamily n (HFamily n (k + r))) : ℝ) := by
      intro r hr; induction r with
      | zero => simp
      | succ r ih =>
        have hstep := hittingPermFamily_hFamily_step_ge hn (m := k + r) (by omega) (by omega)
        have ih' := ih (Nat.le_of_succ_le hr)
        rw [← add_assoc]
        push_cast; linarith
    have ht_eq : k + (t - k) = t := Nat.add_sub_cancel' hkt.le
    have hr := hrec (t - k) ht_eq.le
    rw [ht_eq] at hr
    have h1 : (1 : ℝ) ≤ ((t - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - k)
    have hpos : (0 : ℝ) ≤ ((n - 2).factorial : ℝ) / Real.exp 1 := by positivity
    nlinarith
  let ℱ'_rem := ℱ'_Δ \ 𝒩_t
  have hΔ_le : #ℱ'_Δ ≤ #𝒩_t + #ℱ'_rem := by
    have hsub : ℱ'_Δ ⊆ 𝒩_t ∪ ℱ'_rem := fun x hx ↦
      if hxN : x ∈ 𝒩_t then Finset.mem_union_left _ hxN
      else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxN⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  let box : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦ 1 ≤ p.1.val ∧ p.1.val < t ∧ 1 ≤ p.2.val ∧ p.2.val < t
  let 𝒢 : Finset (Finset (Fin n × Fin n)) :=
    ℱ'_γ.image fun σ ↦ restGraph n σ \ diagInterval n t n
  have hhit_res := hitsets_card_le ht htn (fun σ hσ ↦ (Finset.mem_filter.mp hσ).2)
    hdiag havoid
  let minHit := fun i : ℕ ↦ {H ∈ box.powersetCard i | IsPartialPerm n H ∧
    (∀ R ∈ 𝒢, ¬ Disjoint H R) ∧ ∀ x ∈ H, ∃ R ∈ 𝒢, Disjoint (H.erase x) R}
  have hrem_cov : ℱ'_rem ⊆ (Finset.Icc 2 (t - 1)).biUnion fun i ↦
      (minHit i).biUnion fun H ↦ permWithAvoid n (insert (z, z) H) (diagInterval n t n) := by
    intro π hπ
    have hπm := Finset.mem_sdiff.mp hπ
    have hπΔ := Finset.mem_filter.mp hπm.1
    have hπ0 : π z = z := hπΔ.2
    have hπ_avoid : ∀ j : Fin n, t ≤ j.val → π j ≠ j := by
      intro j hj heq
      apply hπm.2
      have : NeZero n := ⟨by omega⟩
      exact (mem_hittingPermFamily_hFamily_iff (n := n) (k := t) (by omega) htn).mpr
        ⟨by simpa [z] using hπ0, j, hj, heq⟩
    let H₀ : Finset (Fin n × Fin n) := BooleanFunction.permGraph n π ∩ box
    have hH₀_hit : ∀ R ∈ 𝒢, ¬ Disjoint H₀ R := by
      intro R hR hdisj
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hR
      have hσ_mem : σ ∈ ℱ' := (Finset.mem_filter.mp hσ).1
      have hint := (Equiv.Perm.isIntersectingSet_iff.mp hℱ'_int) π hπΔ.1 σ hσ_mem
      obtain ⟨j, hj⟩ := Equiv.Perm.intersecting_iff.mp hint
      have hj0 : j.val ≠ 0 := fun h0 ↦ by
        have hjz : j = z := Fin.ext h0
        have hσ0 := (Finset.mem_filter.mp hσ).2
        exact hσ0 (hjz ▸ hj.symm.trans (hjz ▸ hπ0))
      have hσj0 : (σ j).val ≠ 0 := fun h0 ↦ by
        have hσjz : σ j = z := Fin.ext h0
        exact hj0 (congrArg Fin.val (π.injective (hj.trans (hσjz.trans hπ0.symm))))
      have hjp_rest : (j, σ j) ∈ restGraph n σ :=
        mem_restGraph.mpr ⟨rfl, hj0, hσj0⟩
      have hjt : j.val < t := by_contra fun hge ↦
        hπ_avoid j (Nat.le_of_not_lt hge) (hj.trans (mem_restGraph.mp (hdiag σ hσ
          (mem_diagInterval (p := (j, j)).mpr ⟨rfl, Nat.le_of_not_lt hge, j.isLt⟩))).1)
      have hσjt : (σ j).val < t := by_contra fun hge ↦ by
        have hfix := (mem_restGraph.mp (hdiag σ hσ
          (mem_diagInterval (p := (σ j, σ j)).mpr ⟨rfl, Nat.le_of_not_lt hge, (σ j).isLt⟩))).1
        have heq := σ.injective hfix.symm
        exact hπ_avoid j (heq ▸ Nat.le_of_not_lt hge) (hj.trans heq.symm)
      have hjp_not_diag : (j, σ j) ∉ diagInterval n t n := fun hd ↦ by
        have hge : t ≤ j.val := (mem_diagInterval.mp hd).2.1; omega
      have hjp_box : (j, σ j) ∈ box := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Nat.one_le_iff_ne_zero.mpr hj0, hjt, Nat.one_le_iff_ne_zero.mpr hσj0, hσjt⟩
      have hjp_π : (j, σ j) ∈ BooleanFunction.permGraph n π :=
        BooleanFunction.mem_permGraph_iff.mpr hj
      exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mpr ⟨hjp_π, hjp_box⟩)
        (Finset.mem_sdiff.mpr ⟨hjp_rest, hjp_not_diag⟩)
    let cands := H₀.powerset.filter fun H ↦ ∀ R ∈ 𝒢, ¬ Disjoint H R
    have hcands_ne : cands.Nonempty := ⟨H₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      Finset.Subset.rfl, hH₀_hit⟩⟩
    obtain ⟨H, hHc, hH_min⟩ := Finset.exists_min_image cands Finset.card hcands_ne
    have hHm := Finset.mem_filter.mp hHc
    have hH_sub : H ⊆ H₀ := Finset.mem_powerset.mp hHm.1
    have hH_box : H ⊆ box := hH_sub.trans Finset.inter_subset_right
    have hH_π : H ⊆ BooleanFunction.permGraph n π := hH_sub.trans Finset.inter_subset_left
    have hH_pp : IsPartialPerm n H := by
      have hpp := isPartialPerm_iff.mp (isPartialPerm_permGraph n π)
      rw [isPartialPerm_iff]
      exact ⟨fun p hp q hq ↦ hpp.1 p (hH_π hp) q (hH_π hq),
        fun p hp q hq ↦ hpp.2 p (hH_π hp) q (hH_π hq)⟩
    have hH_minimal : ∀ x ∈ H, ∃ R ∈ 𝒢, Disjoint (H.erase x) R := fun x hx ↦ by
      by_contra hnone; push Not at hnone
      have her_mem : H.erase x ∈ cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset x H).trans hH_sub), hnone⟩
      have hle := hH_min (H.erase x) her_mem
      rw [Finset.card_erase_of_mem hx] at hle
      have hpos : 0 < #H := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    have hH_ge2 : 2 ≤ #H := by
      by_contra hlt; push Not at hlt
      interval_cases hcard : #H
      · rw [Finset.card_eq_zero] at hcard; subst hcard
        obtain ⟨R, hR⟩ := hγ_ne
        exact hHm.2 (restGraph n R \ diagInterval n t n) (Finset.mem_image_of_mem _ hR)
          (Finset.disjoint_empty_left _)
      · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
        obtain ⟨R, hR, hpR⟩ := hhit_res.1 p (hH_box (Finset.mem_singleton_self p))
        exact hHm.2 R hR (Finset.disjoint_singleton_left.mpr hpR)
    have hH_le : #H ≤ t - 1 := by
      rw [← hH_pp.card_image_fst]
      have him_sub : H.image Prod.fst ⊆
          Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < t := by
        intro i hi; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
        have hpb := (Finset.mem_filter.mp (hH_box hp)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpb.1, hpb.2.1⟩
      have hc_le : #(Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < t) ≤ t - 1 := by
        calc #(Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < t)
            ≤ #(Finset.Ico 1 t) := by
              refine Finset.card_le_card_of_injOn (fun i ↦ i.val)
                (fun i hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
                (fun _ _ _ _ h ↦ Fin.ext h)
          _ = t - 1 := Nat.card_Ico 1 t
      exact (Finset.card_le_card him_sub).trans hc_le
    refine Finset.mem_biUnion.mpr ⟨#H, Finset.mem_Icc.mpr ⟨hH_ge2, hH_le⟩,
      Finset.mem_biUnion.mpr ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨hH_box, rfl⟩, hH_pp, hHm.2, hH_minimal⟩, mem_permWithAvoid_iff_forall.mpr ⟨?_, ?_⟩⟩⟩
    · rintro p hp; rcases Finset.mem_insert.mp hp with rfl | hpH
      · exact hπ0
      · exact BooleanFunction.mem_permGraph_iff.mp (hH_π hpH)
    · intro q hq heq
      have hqm := mem_diagInterval.mp hq
      exact hπ_avoid q.1 hqm.2.1 (hqm.1.symm ▸ heq)
  have havoid_card : ∀ i, 2 ≤ i → i ≤ t - 1 → ∀ H ∈ minHit i,
      #(permWithAvoid n (insert (z, z) H) (diagInterval n t n)) ≤ 2 * (n - i - 1).factorial := by
    intro i hi2 hit H hH
    have hHm := Finset.mem_filter.mp hH
    have hH_box := (Finset.mem_powersetCard.mp hHm.1).1
    have hH_card := (Finset.mem_powersetCard.mp hHm.1).2
    have hH_pp := hHm.2.1
    have hzH : (z, z) ∉ H := fun h ↦ by
      have := (Finset.mem_filter.mp (hH_box h)).2.1; change 1 ≤ (0 : ℕ) at this; omega
    have hB_pp : IsPartialPerm n (insert (z, z) H) := by
      rw [isPartialPerm_iff]; simp only [Finset.mem_insert]
      refine ⟨?_, ?_⟩ <;> rintro p (rfl | hp) q (rfl | hq) heq
      · rfl
      · have := (Finset.mem_filter.mp (hH_box hq)).2.1
        have hv : (0 : ℕ) = q.1.val := congrArg Fin.val heq; omega
      · have := (Finset.mem_filter.mp (hH_box hp)).2.1
        have hv : p.1.val = 0 := congrArg Fin.val heq; omega
      · exact (isPartialPerm_iff.mp hH_pp).1 p hp q hq heq
      · rfl
      · have := (Finset.mem_filter.mp (hH_box hq)).2.2.2.1
        have hv : (0 : ℕ) = q.2.val := congrArg Fin.val heq; omega
      · have := (Finset.mem_filter.mp (hH_box hp)).2.2.2.1
        have hv : p.2.val = 0 := congrArg Fin.val heq; omega
      · exact (isPartialPerm_iff.mp hH_pp).2 p hp q hq heq
    have hd1 :
        Disjoint ((insert (z, z) H).image Prod.fst) ((diagInterval n t n).image Prod.fst) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨q, hq, hqx⟩ := Finset.mem_image.mp hx2
      have hqt := (mem_diagInterval.mp hq).2.1
      rcases Finset.mem_insert.mp hp with rfl | hpH
      · have hv : q.1.val = 0 := congrArg Fin.val hqx; omega
      · have := (Finset.mem_filter.mp (hH_box hpH)).2.2.1; omega
    have hd2 :
        Disjoint ((insert (z, z) H).image Prod.snd) ((diagInterval n t n).image Prod.snd) := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy1
      obtain ⟨q, hq, hqy⟩ := Finset.mem_image.mp hy2
      have hqm := mem_diagInterval.mp hq
      rcases Finset.mem_insert.mp hp with rfl | hpH
      · have hv : q.2.val = 0 := congrArg Fin.val hqy
        have hq12 : q.1.val = q.2.val := congrArg Fin.val hqm.1
        have hqt := hqm.2.1; omega
      · have := (Finset.mem_filter.mp (hH_box hpH)).2.2.2.2
        have hq12 : q.1.val = q.2.val := congrArg Fin.val hqm.1
        have hqt := hqm.2.1; omega
    rw [card_permWithAvoid_eq_sum_derangements hB_pp (isPartialPerm_diagInterval n t n) hd1 hd2,
      Finset.card_insert_of_notMem hzH, hH_card, card_diagInterval htn le_rfl,
      show n - (i + 1) - (n - t) = t - i - 1 by omega, show t - i - 1 + 1 = t - i by omega]
    let a : ℕ → ℕ := fun s ↦ (t - i - 1).choose s * (n - i - 1 - s).factorial
    calc ∑ s ∈ Finset.range (t - i), (t - i - 1).choose s * numDerangements (n - (i + 1) - s)
        ≤ ∑ s ∈ Finset.range (t - i), a s := Finset.sum_le_sum fun s _ ↦ by
            rw [show n - (i + 1) - s = n - i - 1 - s by omega]
            exact Nat.mul_le_mul_left _ (numDerangements_le_factorial _)
      _ ≤ 2 * a 0 := sum_le_two_mul_zero_of_step fun s hs ↦ by
            dsimp [a]
            have hch : (s + 1) * (t - i - 1).choose (s + 1) =
                (t - i - 1 - s) * (t - i - 1).choose s := by
              rw [mul_comm, Nat.choose_succ_right_eq (t - i - 1) s, mul_comm]
            have hfac : (n - i - 1 - s).factorial =
                (n - i - 1 - s) * (n - i - 2 - s).factorial := by
              rw [show n - i - 1 - s = (n - i - 2 - s) + 1 by omega, Nat.factorial_succ]
            have hmul : (s + 1) * (2 * ((t - i - 1).choose (s + 1) *
                  (n - i - 1 - (s + 1)).factorial)) ≤
                (s + 1) * ((t - i - 1).choose s * (n - i - 1 - s).factorial) := by
              rw [show n - i - 1 - (s + 1) = n - i - 2 - s by omega]
              calc (s + 1) * (2 * ((t - i - 1).choose (s + 1) * (n - i - 2 - s).factorial))
                  = 2 * ((s + 1) * (t - i - 1).choose (s + 1)) * (n - i - 2 - s).factorial := by
                      ring
                _ = 2 * (t - i - 1 - s) * ((t - i - 1).choose s * (n - i - 2 - s).factorial) := by
                      rw [hch]; ring
                _ ≤ (s + 1) * (n - i - 1 - s) *
                      ((t - i - 1).choose s * (n - i - 2 - s).factorial) := by
                      refine Nat.mul_le_mul_right _ ?_
                      have : 2 * (t - i - 1 - s) ≤ n - i - 1 - s := by omega
                      exact this.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos s))
                _ = (s + 1) * ((t - i - 1).choose s * (n - i - 1 - s).factorial) := by
                      rw [hfac]; ring
            exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos s)
      _ = 2 * (n - i - 1).factorial := by simp [a]
  have hrem_le : #ℱ'_rem ≤ 4 * (t - 2) ^ 2 * (n - 3).factorial := by
    have h1 : #ℱ'_rem ≤ ∑ i ∈ Finset.Icc 2 (t - 1),
        ∑ H ∈ minHit i, #(permWithAvoid n (insert (z, z) H) (diagInterval n t n)) :=
      (Finset.card_le_card hrem_cov).trans
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ Finset.card_biUnion_le))
    have h2 : ∑ i ∈ Finset.Icc 2 (t - 1),
          ∑ H ∈ minHit i, #(permWithAvoid n (insert (z, z) H) (diagInterval n t n)) ≤
        ∑ i ∈ Finset.Icc 2 (t - 1), 2 * ((t - 2) ^ i * (n - i - 1).factorial) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have him := Finset.mem_Icc.mp hi
      calc ∑ H ∈ minHit i, #(permWithAvoid n (insert (z, z) H) (diagInterval n t n))
          ≤ ∑ _H ∈ minHit i, (2 * (n - i - 1).factorial) :=
              Finset.sum_le_sum fun H hH ↦ havoid_card i him.1 him.2 H hH
        _ = #(minHit i) * (2 * (n - i - 1).factorial) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (t - 2) ^ i * (2 * (n - i - 1).factorial) := by
            refine Nat.mul_le_mul_right _ ?_
            have hsub : minHit i ⊆ {H ∈ box.powersetCard i |
                (∀ R ∈ 𝒢, ¬ Disjoint H R) ∧ ∀ x ∈ H, ∃ R ∈ 𝒢, Disjoint (H.erase x) R} := by
              intro H hH; simp only [minHit, Finset.mem_filter] at hH ⊢
              exact ⟨hH.1, hH.2.2⟩
            have h1 := Finset.card_le_card hsub
            have h2 := hhit_res.2 i him.1 him.2
            refine h1.trans ?_; convert h2
        _ = 2 * ((t - 2) ^ i * (n - i - 1).factorial) := by ring
    let b : ℕ → ℕ := fun r ↦ (t - 2) ^ (r + 2) * (n - (r + 2) - 1).factorial
    have h3 : ∑ i ∈ Finset.Icc 2 (t - 1), (t - 2) ^ i * (n - i - 1).factorial ≤
        2 * ((t - 2) ^ 2 * (n - 3).factorial) := by
      have hIcc : Finset.Icc 2 (t - 1) = (Finset.range (t - 2)).image (· + 2) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h2, ht1⟩ ↦ ⟨i - 2, by omega, by omega⟩,
          fun ⟨r, hr, hri⟩ ↦ ⟨by omega, by omega⟩⟩
      rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      calc ∑ r ∈ Finset.range (t - 2), b r
          ≤ 2 * b 0 := sum_le_two_mul_zero_of_step fun r hr ↦ by
              dsimp [b]
              have hfac : (n - (r + 2) - 1).factorial =
                  (n - (r + 2) - 1) * (n - (r + 1 + 2) - 1).factorial := by
                rw [show n - (r + 2) - 1 = (n - (r + 1 + 2) - 1) + 1 by omega, Nat.factorial_succ]
              have hmul : 2 * (t - 2) ≤ n - (r + 2) - 1 := by omega
              calc 2 * ((t - 2) ^ (r + 1 + 2) * (n - (r + 1 + 2) - 1).factorial)
                  = 2 * (t - 2) * ((t - 2) ^ (r + 2) * (n - (r + 1 + 2) - 1).factorial) := by
                      rw [show r + 1 + 2 = (r + 2) + 1 by omega, pow_succ]; ring
                _ ≤ (n - (r + 2) - 1) * ((t - 2) ^ (r + 2) * (n - (r + 1 + 2) - 1).factorial) :=
                      Nat.mul_le_mul_right _ hmul
                _ = (t - 2) ^ (r + 2) * (n - (r + 2) - 1).factorial := by rw [hfac]; ring
        _ = 2 * ((t - 2) ^ 2 * (n - 3).factorial) := by
            simp [b, show n - 2 - 1 = n - 3 by omega]
    calc #ℱ'_rem ≤ ∑ i ∈ Finset.Icc 2 (t - 1), 2 * ((t - 2) ^ i * (n - i - 1).factorial) :=
          h1.trans h2
      _ = 2 * ∑ i ∈ Finset.Icc 2 (t - 1), (t - 2) ^ i * (n - i - 1).factorial :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (2 * ((t - 2) ^ 2 * (n - 3).factorial)) := Nat.mul_le_mul_left 2 h3
      _ = 4 * (t - 2) ^ 2 * (n - 3).factorial := by ring
  have hsum_lt_fac : 10 * (#ℱ'_rem + #ℱ'_γ) ≤ (n - 2).factorial := by
    have ht_sq : 4 * (t - 2) ^ 2 + 1 ≤ 5 * t ^ 2 := by
      have : (t - 2) ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left (Nat.sub_le t 2) 2
      have : 1 ≤ t ^ 2 := by nlinarith
      omega
    have hmul_le : 50 * t ^ 2 ≤ n - 2 := by omega
    have hfac : (n - 2).factorial = (n - 2) * (n - 3).factorial := by
      rw [show n - 2 = (n - 3) + 1 by omega, Nat.factorial_succ]
    calc 10 * (#ℱ'_rem + #ℱ'_γ)
        ≤ 10 * (4 * (t - 2) ^ 2 * (n - 3).factorial + (n - 3).factorial) := by omega
      _ = 10 * (4 * (t - 2) ^ 2 + 1) * (n - 3).factorial := by ring
      _ ≤ 10 * (5 * t ^ 2) * (n - 3).factorial := Nat.mul_le_mul_right _ (by omega)
      _ = 50 * t ^ 2 * (n - 3).factorial := by ring
      _ ≤ (n - 2) * (n - 3).factorial := Nat.mul_le_mul_right _ hmul_le
      _ = (n - 2).factorial := hfac.symm
  have hlt_diff : #ℱ'_rem + #ℱ'_γ < #𝒩_k - #𝒩_t := by
    have hR_le : ((#ℱ'_rem + #ℱ'_γ : ℕ) : ℝ) ≤ ((n - 2).factorial : ℝ) / 10 := by
      have hc : (10 : ℝ) * ((#ℱ'_rem + #ℱ'_γ : ℕ) : ℝ) ≤ ((n - 2).factorial : ℝ) := by
        exact_mod_cast hsum_lt_fac
      linarith
    have hexp : Real.exp 1 < 10 := exp_one_le_eleven_div_four'.trans_lt (by norm_num)
    have hfac_pos : (0 : ℝ) < ((n - 2).factorial : ℝ) := by positivity
    have hlt_exp : ((n - 2).factorial : ℝ) / 10 < ((n - 2).factorial : ℝ) / Real.exp 1 := by
      exact div_lt_div_of_pos_left hfac_pos (Real.exp_pos 1) hexp
    have hsub_cast : ((#𝒩_k - #𝒩_t : ℕ) : ℝ) = (#𝒩_k : ℝ) - (#𝒩_t : ℝ) := by
      rw [Nat.cast_sub (Finset.card_le_card hN_sub)]
    have hlt_real : ((#ℱ'_rem + #ℱ'_γ : ℕ) : ℝ) < ((#𝒩_k - #𝒩_t : ℕ) : ℝ) := by
      linarith [hR_le, hlt_exp, hN_diff_ge, hsub_cast]
    exact Nat.cast_lt.mp hlt_real
  have hN_card_le : #𝒩_t ≤ #𝒩_k := Finset.card_le_card hN_sub
  rw [hcard_split, card_eFamily]
  change #ℱ'_Δ + #ℱ'_γ < #(HFamily n k) + #𝒩_k
  omega

end CaseTwo

end Papers.arxiv_2602_11796
