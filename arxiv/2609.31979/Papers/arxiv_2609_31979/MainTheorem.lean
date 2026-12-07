module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Gonçalves, "A component-wise
   inequality for permutation matches", arXiv:2609.31979 (v1),
   https://arxiv.org/abs/2609.31979. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31979.Defs

import PaperLib.Combinatorics.Derangements.AnagramBalancing

/-!
# Main Inequality: Component-Wise Majorization for Permutation Matches

This module proves Theorem `thm:main` of Felipe Gonçalves, *A component-wise inequality for
permutation matches* (`arXiv:2609.31979v1`): whenever `n, m ∈ \mathscr{N}_{d,q}` satisfy
`n ≺_{maj} m`, the decreasing rearrangement of the match vector satisfies `\mathscr{D}_n^↓ ≤
\mathscr{D}_m^↓` component-wise, equivalently `#{\pi ∈ S_d | D_m(\pi) ≤ k} ≤
#{\pi ∈ S_d | D_n(\pi) ≤ k}` for every `k : ℕ`.

We also deduce the immediate comparison `avgMatchStat phi m ≤ avgMatchStat phi n` for any
nonincreasing `phi : [0, 1] → ℝ`, together with the strict separation at `j = 0` vs `j = 1` used
in the applications.

## Main declarations

- `Papers.«arxiv-2609.31979».card_filter_matchCountOn_le_of_majorizedBy`
- `Papers.«arxiv-2609.31979».decSort_matchVector_le_of_majorizedBy`
- `Papers.«arxiv-2609.31979».avgMatchStat_le_of_majorizedBy`
- `Papers.«arxiv-2609.31979».avgMatchStat_twoPoint_strict`
-/

@[expose] public section

open Finset
open scoped Nat

namespace Papers.arxiv_2609_31979

section MajorizationHelpers

private lemma prefixSum_min_eq {q : ℕ} (k : ℕ) (u : Fin q → ℝ) :
    TauCeti.prefixSum (min k q) u = TauCeti.prefixSum k u := by
  rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hi : i.val < q := i.2
  omega

private lemma card_filter_val_lt_eq_min (q k : ℕ) :
    #{i : Fin q | i.val < k} = min k q := by
  let S : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ i.val < k
  have hbij : S = (Finset.univ : Finset (Fin (min k q))).map
      ⟨fun j ↦ ⟨j.1, Nat.lt_of_lt_of_le j.2 (min_le_right k q)⟩,
        fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hik
      exact ⟨⟨i.1, lt_min hik i.2⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact lt_of_lt_of_le j.2 (min_le_left k q)
  rw [show #{i : Fin q | i.val < k} = S.card from rfl, hbij, Finset.card_map, Finset.card_fin]

private lemma majorizedBy_convex_swap {q : ℕ} (u : Fin q → ℝ) (σ : Equiv.Perm (Fin q))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    TauCeti.MajorizedBy (t • u + (1 - t) • (u ∘ σ)) u := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]
  refine ⟨fun k ↦ ?_, ?_⟩
  · set v : Fin q → ℝ := t • u + (1 - t) • (u ∘ σ)
    obtain ⟨τ, hτ⟩ := TauCeti.exists_perm_decSort v
    let F : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ i.val < k
    let S : Finset (Fin q) := F.map τ.toEmbedding
    have hScard : S.card = min k q := by
      rw [Finset.card_map]
      exact card_filter_val_lt_eq_min q k
    have hsum_v : TauCeti.prefixSum k (TauCeti.decSort v) =
        t * ∑ i ∈ S, u i + (1 - t) * ∑ i ∈ S, (u ∘ σ) i := by
      rw [TauCeti.prefixSum_def, hτ]
      calc ∑ i ∈ F, v (τ i)
          = ∑ j ∈ S, v j := (Finset.sum_map F τ.toEmbedding v).symm
        _ = ∑ j ∈ S, (t * u j + (1 - t) * (u ∘ σ) j) := rfl
        _ = t * ∑ j ∈ S, u j + (1 - t) * ∑ j ∈ S, (u ∘ σ) j := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : ∑ i ∈ S, u i ≤ TauCeti.prefixSum k (TauCeti.decSort u) := by
      rw [← prefixSum_min_eq k (TauCeti.decSort u), ← hScard]
      exact TauCeti.sum_le_prefixSum_decSort u S
    have h2 : ∑ i ∈ S, (u ∘ σ) i ≤ TauCeti.prefixSum k (TauCeti.decSort u) := by
      have h' := TauCeti.sum_le_prefixSum_decSort (u ∘ σ) S
      rw [TauCeti.decSort_comp_perm, hScard, prefixSum_min_eq] at h'
      exact h'
    rw [hsum_v]
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [Function.comp_def]; rw [Equiv.sum_comp σ u]; ring

private lemma majorizedBy_pair_swap_int {q : ℕ} {r y : Fin q → ℕ} {i₁ i₂ : Fin q}
    (hr : r i₂ ≤ r i₁) (hy : y i₂ ≤ y i₁) :
    TauCeti.MajorizedBy
      (fun i ↦ (((r i : ℤ) - (y i : ℤ) : ℤ) : ℝ))
      (fun i ↦ (((r i : ℤ) - (y (Equiv.swap i₁ i₂ i) : ℤ) : ℤ) : ℝ)) := by
  let x : Fin q → ℝ := fun i ↦ (((r i : ℤ) - (y i : ℤ) : ℤ) : ℝ)
  let x' : Fin q → ℝ := fun i ↦ (((r i : ℤ) - (y (Equiv.swap i₁ i₂ i) : ℤ) : ℤ) : ℝ)
  change TauCeti.MajorizedBy x x'
  by_cases hij : i₁ = i₂
  · subst hij; simp [x, x']
  have hrR : (r i₂ : ℝ) ≤ r i₁ := by exact_mod_cast hr
  have hyR : (y i₂ : ℝ) ≤ y i₁ := by exact_mod_cast hy
  have hsum : x i₁ + x i₂ = x' i₁ + x' i₂ := by
    simp only [x, x', Equiv.swap_apply_left, Equiv.swap_apply_right, Int.cast_sub, Int.cast_natCast]
    ring
  by_cases hgap : x' i₁ = x' i₂
  · have hle1 : x i₁ ≤ x' i₁ := by
      simp only [x, x', Equiv.swap_apply_left, Int.cast_sub, Int.cast_natCast]; linarith
    have hle2 : x' i₂ ≤ x i₁ := by
      simp only [x, x', Equiv.swap_apply_right, Int.cast_sub, Int.cast_natCast]; linarith
    have hi1_eq : x i₁ = x' i₁ := le_antisymm hle1 (hgap ▸ hle2)
    have h_eq : x = x' := by
      ext i
      by_cases hi1 : i = i₁
      · exact hi1 ▸ hi1_eq
      · by_cases hi2 : i = i₂
        · subst hi2; linarith
        · simp [x, x', Equiv.swap_apply_of_ne_of_ne hi1 hi2]
    rw [h_eq]
    exact TauCeti.MajorizedBy.refl x'
  · have hx'lt : x' i₂ < x' i₁ := by
      have hle : x' i₂ ≤ x' i₁ := by
        simp only [x', Equiv.swap_apply_left, Equiv.swap_apply_right, Int.cast_sub,
          Int.cast_natCast]
        linarith
      exact lt_of_le_of_ne hle (Ne.symm hgap)
    let t : ℝ := (x i₁ - x' i₂) / (x' i₁ - x' i₂)
    have ht0 : 0 ≤ t := by
      refine div_nonneg ?_ (sub_pos.mpr hx'lt).le
      simp only [x, x', Equiv.swap_apply_right, Int.cast_sub, Int.cast_natCast]; linarith
    have ht1 : t ≤ 1 := by
      rw [div_le_one (sub_pos.mpr hx'lt)]
      simp only [x, x', Equiv.swap_apply_left, Int.cast_sub, Int.cast_natCast]; linarith
    have hcomb : x = t • x' + (1 - t) • (x' ∘ Equiv.swap i₁ i₂) := by
      have hden : x' i₁ - x' i₂ ≠ 0 := (sub_pos.mpr hx'lt).ne'
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      by_cases hi1 : i = i₁
      · subst hi1; rw [Equiv.swap_apply_left]; dsimp only [t]; field_simp; ring
      · by_cases hi2 : i = i₂
        · subst hi2; rw [Equiv.swap_apply_right]
          have hxi : x i = x' i₁ + x' i - x i₁ := by linarith
          rw [hxi]; dsimp only [t]; field_simp; ring
        · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
          simp only [x, x', Equiv.swap_apply_of_ne_of_ne hi1 hi2]; ring
    rw [hcomb]
    exact majorizedBy_convex_swap x' (Equiv.swap i₁ i₂) ht0 ht1

private lemma sum_pair_swap_nonneg {q : ℕ} (S : Finset (Fin q → ℕ)) {i₁ i₂ : Fin q}
    (hS : ∀ y ∈ S, y ∘ Equiv.swap i₁ i₂ ∈ S)
    {f : (Fin q → ℕ) → ℚ}
    (hf_le : ∀ y ∈ S, y i₂ < y i₁ → f (y ∘ Equiv.swap i₁ i₂) ≤ f y) :
    0 ≤ ∑ y ∈ S, ((y i₁ : ℚ) - (y i₂ : ℚ)) * f y := by
  let S_gt := S.filter fun y ↦ y i₂ < y i₁
  let S_lt := S.filter fun y ↦ y i₁ < y i₂
  have hpart1 : ∑ y ∈ S, ((y i₁ : ℚ) - (y i₂ : ℚ)) * f y =
      ∑ y ∈ S.filter (fun y ↦ y i₁ = y i₂), ((y i₁ : ℚ) - (y i₂ : ℚ)) * f y +
      ∑ y ∈ S.filter (fun y ↦ y i₁ ≠ y i₂), ((y i₁ : ℚ) - (y i₂ : ℚ)) * f y :=
    (Finset.sum_filter_add_sum_filter_not S (fun y ↦ y i₁ = y i₂) _).symm
  have hpart2 : ∑ y ∈ S.filter (fun y ↦ y i₁ ≠ y i₂), ((y i₁ : ℚ) - (y i₂ : ℚ)) * f y =
      ∑ y ∈ S_gt, ((y i₁ : ℚ) - (y i₂ : ℚ)) * f y +
      ∑ y ∈ S_lt, ((y i₁ : ℚ) - (y i₂ : ℚ)) * f y := by
    rw [← Finset.sum_filter_add_sum_filter_not (S.filter fun y ↦ y i₁ ≠ y i₂)
      (fun y ↦ y i₂ < y i₁)]
    congr 1
    · congr 1; ext y; simp only [S_gt, Finset.mem_filter]; constructor <;> intro h
      · exact ⟨h.1.1, h.2⟩
      · exact ⟨⟨h.1, ne_of_gt h.2⟩, h.2⟩
    · congr 1; ext y; simp only [S_lt, Finset.mem_filter, not_lt]; constructor <;> intro h
      · exact ⟨h.1.1, lt_of_le_of_ne h.2 h.1.2⟩
      · exact ⟨⟨h.1, ne_of_lt h.2⟩, le_of_lt h.2⟩
  have hzero : ∑ y ∈ S.filter (fun y ↦ y i₁ = y i₂), ((y i₁ : ℚ) - (y i₂ : ℚ)) * f y = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by
      have heq := (Finset.mem_filter.mp hy).2
      simp [heq]
  have hswap : ∑ y ∈ S_lt, ((y i₁ : ℚ) - (y i₂ : ℚ)) * f y =
      ∑ y ∈ S_gt, -(((y i₁ : ℚ) - (y i₂ : ℚ)) * f (y ∘ Equiv.swap i₁ i₂)) := by
    refine Finset.sum_nbij' (fun y ↦ y ∘ Equiv.swap i₁ i₂) (fun y ↦ y ∘ Equiv.swap i₁ i₂)
      ?_ ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨hyS, hylt⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hS y hyS, by simp [hylt]⟩
    · intro y hy
      obtain ⟨hyS, hygt⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hS y hyS, by simp [hygt]⟩
    · intro y _; ext i; simp [Function.comp_apply]
    · intro y _; ext i; simp [Function.comp_apply]
    · intro y _
      have hcomp : (y ∘ Equiv.swap i₁ i₂) ∘ Equiv.swap i₁ i₂ = y := by
        ext i; simp [Function.comp_apply]
      rw [hcomp]
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
  rw [hpart1, hzero, zero_add, hpart2, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun y hy ↦ ?_
  obtain ⟨hyS, hygt⟩ := Finset.mem_filter.mp hy
  have hdiff1 : (0 : ℚ) ≤ (y i₁ : ℚ) - (y i₂ : ℚ) := by
    have : (y i₂ : ℚ) < y i₁ := by exact_mod_cast hygt
    linarith
  have hdiff2 : 0 ≤ f y - f (y ∘ Equiv.swap i₁ i₂) := sub_nonneg.mpr (hf_le y hyS hygt)
  calc ((y i₁ : ℚ) - (y i₂ : ℚ)) * f y +
        -(((y i₁ : ℚ) - (y i₂ : ℚ)) * f (y ∘ Equiv.swap i₁ i₂))
      = ((y i₁ : ℚ) - (y i₂ : ℚ)) * (f y - f (y ∘ Equiv.swap i₁ i₂)) := by ring
    _ ≥ 0 := mul_nonneg hdiff1 hdiff2

end MajorizationHelpers

section InsertionStep

private def insertWord {q : ℕ} (r : Fin q → ℕ) (l : Fin q) :
    Option (Σ i : Fin q, Fin (r i)) → Fin q :=
  Option.elim' l Sigma.fst

private def optMatchCount {q : ℕ} {r : Fin q → ℕ} (l : Fin q)
    (π : Equiv.Perm (Option (Σ i : Fin q, Fin (r i)))) : ℕ :=
  #{a : Option (Σ i : Fin q, Fin (r i)) | insertWord r l a = insertWord r l (π a)}

private def diagCount {q : ℕ} (r : Fin q → ℕ) (η : Equiv.Perm (Σ i : Fin q, Fin (r i))) : ℕ :=
  #{x : Σ i : Fin q, Fin (r i) | x.1 = (η x).1}

private def diagCountAt {q : ℕ} (r : Fin q → ℕ) (η : Equiv.Perm (Σ i : Fin q, Fin (r i)))
    (l : Fin q) : ℕ :=
  Equiv.Perm.permContingencyMatrix (Sigma.fst : (Σ i : Fin q, Fin (r i)) → Fin q) η l l

private lemma card_sigma_fin_eq {q : ℕ} (r : Fin q → ℕ) :
    Fintype.card (Σ i : Fin q, Fin (r i)) = ∑ i : Fin q, r i := by
  simp

private lemma card_filter_sigma_fst {q : ℕ} (r : Fin q → ℕ) (l : Fin q) :
    #{x : Σ i : Fin q, Fin (r i) | x.1 = l} = r l := by
  let e : {x : Σ i : Fin q, Fin (r i) // x.1 = l} ≃ Fin (r l) :=
    { toFun := fun ⟨⟨_, a⟩, h⟩ ↦ Fin.cast (congrArg r h) a
      invFun := fun a ↦ ⟨⟨l, a⟩, rfl⟩
      left_inv := fun ⟨⟨_, _⟩, h⟩ ↦ by subst h; rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr e).trans (Fintype.card_fin (r l))

private lemma sum_diagCountAt_eq_diagCount {q : ℕ} (r : Fin q → ℕ)
    (η : Equiv.Perm (Σ i : Fin q, Fin (r i))) :
    ∑ l : Fin q, diagCountAt r η l = diagCount r η := by
  classical
  simp_rw [diagCountAt, Equiv.Perm.permContingencyMatrix_apply, Finset.card_filter]
  rw [Finset.sum_comm, diagCount, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x.1 = (η x).1
  · rw [ite_eq_left hx, Finset.sum_eq_single x.1]
    · simp [hx]
    · intro l _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ x.1) hnot
  · rw [ite_eq_right hx]
    apply Finset.sum_eq_zero
    intro l _
    exact ite_eq_right fun h ↦ hx (h.1.trans h.2.symm)

private lemma diagCountAt_le {q : ℕ} (r : Fin q → ℕ) (η : Equiv.Perm (Σ i : Fin q, Fin (r i)))
    (l : Fin q) : diagCountAt r η l ≤ r l := by
  rw [diagCountAt, Equiv.Perm.permContingencyMatrix_apply]
  have hsub : #{x : Σ i : Fin q, Fin (r i) | x.1 = l ∧ (η x).1 = l} ≤
      #{x : Σ i : Fin q, Fin (r i) | x.1 = l} :=
    Finset.card_le_card fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.1
  exact hsub.trans_eq (card_filter_sigma_fst r l)

private lemma diagCountAt_le_diagCount {q : ℕ} (r : Fin q → ℕ)
    (η : Equiv.Perm (Σ i : Fin q, Fin (r i))) (l : Fin q) :
    diagCountAt r η l ≤ diagCount r η := by
  rw [← sum_diagCountAt_eq_diagCount r η]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)

private lemma one_le_diagCount_of_eq {q : ℕ} {r : Fin q → ℕ}
    {η : Equiv.Perm (Σ i : Fin q, Fin (r i))} {x₀ : Σ i : Fin q, Fin (r i)}
    (hx : x₀.1 = (η x₀).1) : 1 ≤ diagCount r η :=
  Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩

private def extendPermFun {β : Type*} [DecidableEq β]
    (o : Option β) (η : Equiv.Perm β) : Equiv.Perm (Option β) where
  toFun := fun a ↦ match o, a with
    | none, none => none
    | none, some x => some (η x)
    | some x₀, none => some (η x₀)
    | some x₀, some x => if x = x₀ then none else some (η x)
  invFun := fun b ↦ match o, b with
    | none, none => none
    | none, some y => some (η.symm y)
    | some x₀, none => some x₀
    | some x₀, some y => if y = η x₀ then none else some (η.symm y)
  left_inv := fun a ↦ by
    rcases o with _ | x₀ <;> rcases a with _ | x
    · rfl
    · simp
    · simp
    · dsimp only
      by_cases hx : x = x₀
      · subst hx; simp
      · rw [ite_eq_right hx]
        dsimp only
        rw [ite_eq_right (fun h ↦ hx (η.injective h))]
        simp
  right_inv := fun b ↦ by
    rcases o with _ | x₀ <;> rcases b with _ | y
    · rfl
    · simp
    · simp
    · dsimp only
      by_cases hy : y = η x₀
      · subst hy; simp
      · rw [ite_eq_right hy]
        dsimp only
        have hne : η.symm y ≠ x₀ := fun h ↦ hy ((Equiv.symm_apply_eq η).mp h)
        rw [ite_eq_right hne]
        simp

private noncomputable def unextendPermNone {β : Type*} (π : Equiv.Perm (Option β))
    (h : π.symm none = none) : Equiv.Perm β :=
  let f : β → β := fun x ↦
    (π (some x)).get (Option.isSome_iff_ne_none.mpr fun hnone ↦ by
      have h1 : π (some x) = π none := hnone.trans ((Equiv.symm_apply_eq π).mp h)
      exact Option.some_ne_none x (π.injective h1))
  Equiv.ofBijective f (by
    constructor
    · intro x₁ x₂ hx
      have h1 : some (f x₁) = π (some x₁) := Option.some_get _
      have h2 : some (f x₂) = π (some x₂) := Option.some_get _
      exact Option.some.inj (π.injective (h1.symm.trans (by rw [hx, h2])))
    · intro y
      by_cases hy : π.symm (some y) = none
      · have h1 : some y = none :=
          ((Equiv.symm_apply_eq π).mp hy).trans ((Equiv.symm_apply_eq π).mp h).symm
        exact absurd h1 (Option.some_ne_none y)
      · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hy
        refine ⟨x, Option.some.inj ?_⟩
        have h1 : some (f x) = π (some x) := Option.some_get _
        rw [h1, ← hx, π.apply_symm_apply])

private lemma some_unextendPermNone {β : Type*} (π : Equiv.Perm (Option β))
    (h : π.symm none = none) (x : β) :
    some (unextendPermNone π h x) = π (some x) :=
  Option.some_get _

private noncomputable def unextendPermSome {β : Type*} [DecidableEq β]
    (π : Equiv.Perm (Option β)) (x₀ : β) (h : π.symm none = some x₀) : Equiv.Perm β :=
  let f : β → β := fun x ↦
    if hx : x = x₀ then
      (π none).get (Option.isSome_iff_ne_none.mpr fun hnone ↦ by
        have h1 : π none = π (some x₀) := hnone.trans ((Equiv.symm_apply_eq π).mp h)
        exact absurd (π.injective h1) (by simp))
    else
      (π (some x)).get (Option.isSome_iff_ne_none.mpr fun hnone ↦ by
        have h1 : some x = some x₀ := π.injective (hnone.trans ((Equiv.symm_apply_eq π).mp h))
        exact hx (Option.some.inj h1))
  Equiv.ofBijective f (by
    constructor
    · intro x₁ x₂ hxeq
      by_cases hx1 : x₁ = x₀ <;> by_cases hx2 : x₂ = x₀
      · exact hx1.trans hx2.symm
      · have hs1 : some (f x₁) = π none := by
          dsimp only [f]; rw [dite_eq_left hx1]; exact Option.some_get _
        have hs2 : some (f x₂) = π (some x₂) := by
          dsimp only [f]; rw [dite_eq_right hx2]; exact Option.some_get _
        exact absurd (π.injective (hs1.symm.trans (by rw [hxeq, hs2]))) (by simp)
      · have hs1 : some (f x₁) = π (some x₁) := by
          dsimp only [f]; rw [dite_eq_right hx1]; exact Option.some_get _
        have hs2 : some (f x₂) = π none := by
          dsimp only [f]; rw [dite_eq_left hx2]; exact Option.some_get _
        exact absurd (π.injective (hs1.symm.trans (by rw [hxeq, hs2]))) (Option.some_ne_none x₁)
      · have hs1 : some (f x₁) = π (some x₁) := by
          dsimp only [f]; rw [dite_eq_right hx1]; exact Option.some_get _
        have hs2 : some (f x₂) = π (some x₂) := by
          dsimp only [f]; rw [dite_eq_right hx2]; exact Option.some_get _
        exact Option.some.inj (π.injective (hs1.symm.trans (by rw [hxeq, hs2])))
    · intro y
      by_cases hy : π.symm (some y) = none
      · refine ⟨x₀, Option.some.inj ?_⟩
        have hs : some (f x₀) = π none := by
          dsimp only [f]; rw [dite_eq_left rfl]; exact Option.some_get _
        rw [hs, ← hy, π.apply_symm_apply]
      · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hy
        have hxne : x ≠ x₀ := fun heq ↦ by
          subst heq
          have h1 := (Equiv.symm_apply_eq π).mp h
          have h2 := (Equiv.symm_apply_eq π).mp hx
          exact Option.some_ne_none y (h2.trans h1.symm)
        refine ⟨x, Option.some.inj ?_⟩
        have hs : some (f x) = π (some x) := by
          dsimp only [f]; rw [dite_eq_right hxne]; exact Option.some_get _
        rw [hs, ← hx, π.apply_symm_apply])

private lemma some_unextendPermSome_self {β : Type*} [DecidableEq β]
    (π : Equiv.Perm (Option β)) (x₀ : β) (h : π.symm none = some x₀) :
    some (unextendPermSome π x₀ h x₀) = π none := by
  change some (if hx : x₀ = x₀ then _ else _) = π none
  rw [dite_eq_left rfl]
  exact Option.some_get _

private lemma some_unextendPermSome_ne {β : Type*} [DecidableEq β]
    (π : Equiv.Perm (Option β)) {x₀ x : β} (h : π.symm none = some x₀) (hx : x ≠ x₀) :
    some (unextendPermSome π x₀ h x) = π (some x) := by
  change some (if hx : x = x₀ then _ else _) = π (some x)
  rw [dite_eq_right hx]
  exact Option.some_get _

private noncomputable def extendPermEquiv {β : Type*} [DecidableEq β] :
    Option β × Equiv.Perm β ≃ Equiv.Perm (Option β) where
  toFun := fun ⟨o, η⟩ ↦ extendPermFun o η
  invFun := fun π ↦
    match h : π.symm none with
    | none => (none, unextendPermNone π h)
    | some x₀ => (some x₀, unextendPermSome π x₀ h)
  left_inv := fun ⟨o, η⟩ ↦ by
    rcases o with _ | x₀
    · have h : (extendPermFun none η).symm none = none := rfl
      dsimp only
      split
      next h1 =>
        congr 1; ext x
        have heq : (extendPermFun none η) (some x) = some (η x) := rfl
        exact Option.some.inj ((some_unextendPermNone _ h1 x).trans heq)
      next x₀ h1 => exact absurd (h.symm.trans h1) (by simp)
    · have h : (extendPermFun (some x₀) η).symm none = some x₀ := rfl
      dsimp only
      split
      next h1 => exact absurd (h.symm.trans h1) (Option.some_ne_none x₀)
      next x₁ h1 =>
        have hx1 : x₁ = x₀ := Option.some.inj (h1.symm.trans h)
        subst hx1; congr 1; ext x
        by_cases hx : x = x₁
        · subst hx
          have heq : (extendPermFun (some x) η) none = some (η x) := rfl
          exact Option.some.inj ((some_unextendPermSome_self _ x h1).trans heq)
        · have heq : (extendPermFun (some x₁) η) (some x) = some (η x) := ite_eq_right hx
          exact Option.some.inj ((some_unextendPermSome_ne _ h1 hx).trans heq)
  right_inv := fun π ↦ by
    dsimp only
    split
    next h =>
      refine Equiv.ext fun a ↦ ?_
      rcases a with _ | x
      · change none = π none; exact (Equiv.symm_apply_eq π).mp h
      · change some (unextendPermNone π h x) = π (some x)
        exact some_unextendPermNone π h x
    next x₀ h =>
      refine Equiv.ext fun a ↦ ?_
      rcases a with _ | x
      · change some (unextendPermSome π x₀ h x₀) = π none
        exact some_unextendPermSome_self π x₀ h
      · by_cases hx : x = x₀
        · subst hx
          have heq :
              (extendPermFun (some x) (unextendPermSome π x h)) (some x) = none :=
            ite_eq_left rfl
          rw [heq]
          exact (Equiv.symm_apply_eq π).mp h
        · have heq :
              (extendPermFun (some x₀) (unextendPermSome π x₀ h)) (some x) =
                some (unextendPermSome π x₀ h x) :=
            ite_eq_right hx
          rw [heq]
          exact some_unextendPermSome_ne π h hx

private lemma optMatchCount_extendPerm_none {q : ℕ} (r : Fin q → ℕ) (l : Fin q)
    (η : Equiv.Perm (Σ i : Fin q, Fin (r i))) :
    optMatchCount l (extendPermFun none η) = diagCount r η + 1 := by
  rw [optMatchCount, Finset.card_filter, Fintype.sum_option]
  have h0 : insertWord r l none = insertWord r l (extendPermFun none η none) := rfl
  rw [ite_eq_left h0, add_comm]
  congr 1
  rw [diagCount, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h1 : insertWord r l (some x) = x.1 := rfl
  have h2 : insertWord r l (extendPermFun none η (some x)) = (η x).1 := rfl
  simp [h1, h2]

private lemma optMatchCount_extendPerm_some {q : ℕ} (r : Fin q → ℕ) (l : Fin q)
    (x₀ : Σ i : Fin q, Fin (r i)) (η : Equiv.Perm (Σ i : Fin q, Fin (r i))) :
    optMatchCount l (extendPermFun (some x₀) η) + (if x₀.1 = (η x₀).1 then 1 else 0) =
      diagCount r η + (if x₀.1 = l then 1 else 0) + (if (η x₀).1 = l then 1 else 0) := by
  classical
  rw [optMatchCount, Finset.card_filter, Fintype.sum_option, diagCount, Finset.card_filter,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
  have hnone : insertWord r l none = insertWord r l (extendPermFun (some x₀) η none) ↔
      (η x₀).1 = l := eq_comm
  have hsome : insertWord r l (some x₀) = insertWord r l (extendPermFun (some x₀) η (some x₀)) ↔
      x₀.1 = l := by
    have h1 : extendPermFun (some x₀) η (some x₀) = none := ite_eq_left rfl
    rw [h1]; rfl
  have hrest : ∑ x ∈ Finset.univ.erase x₀,
      (if insertWord r l (some x) = insertWord r l (extendPermFun (some x₀) η (some x))
        then 1 else 0) =
      ∑ x ∈ Finset.univ.erase x₀, (if x.1 = (η x).1 then 1 else 0) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have h1 : extendPermFun (some x₀) η (some x) = some (η x) :=
      ite_eq_right (Finset.mem_erase.mp hx).1
    rw [h1]; rfl
  rw [hrest, ite_congr (propext hnone) (fun _ ↦ rfl) (fun _ ↦ rfl),
    ite_congr (propext hsome) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  omega

private lemma optMatchCount_bounds {q : ℕ} (r : Fin q → ℕ) (l : Fin q)
    (o : Option (Σ i : Fin q, Fin (r i))) (η : Equiv.Perm (Σ i : Fin q, Fin (r i))) :
    diagCount r η ≤ optMatchCount l (extendPermFun o η) + 1 ∧
      optMatchCount l (extendPermFun o η) ≤ diagCount r η + 1 := by
  rcases o with _ | x₀
  · rw [optMatchCount_extendPerm_none]; omega
  · have h := optMatchCount_extendPerm_some r l x₀ η
    by_cases h1 : x₀.1 = (η x₀).1
    · rw [ite_eq_left h1] at h
      have hpos := one_le_diagCount_of_eq h1
      by_cases h2 : x₀.1 = l
      · rw [ite_eq_left h2, ite_eq_left (h1.symm.trans h2)] at h; omega
      · rw [ite_eq_right h2, ite_eq_right (fun heq ↦ h2 (h1.trans heq))] at h; omega
    · rw [ite_eq_right h1] at h
      by_cases h2 : x₀.1 = l
      · rw [ite_eq_left h2] at h
        by_cases h3 : (η x₀).1 = l
        · rw [ite_eq_left h3] at h; omega
        · rw [ite_eq_right h3] at h; omega
      · rw [ite_eq_right h2] at h
        by_cases h3 : (η x₀).1 = l
        · rw [ite_eq_left h3] at h; omega
        · rw [ite_eq_right h3] at h; omega

private lemma card_filter_optMatchCount_eq_case_lt {q : ℕ} (r : Fin q → ℕ) (l : Fin q)
    (η : Equiv.Perm (Σ i : Fin q, Fin (r i))) {k : ℕ} (hk : diagCount r η + 1 ≤ k) :
    #{o : Option (Σ i : Fin q, Fin (r i)) | optMatchCount l (extendPermFun o η) ≤ k} =
      ∑ i : Fin q, r i + 1 := by
  have hall : (Finset.univ.filter fun o : Option (Σ i : Fin q, Fin (r i)) ↦
      optMatchCount l (extendPermFun o η) ≤ k) = Finset.univ := by
    ext o
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (optMatchCount_bounds r l o η).2.trans hk
  rw [hall, Finset.card_univ, Fintype.card_option, card_sigma_fin_eq]

private lemma card_filter_optMatchCount_eq_case_ge {q : ℕ} (r : Fin q → ℕ) (l : Fin q)
    (η : Equiv.Perm (Σ i : Fin q, Fin (r i))) {k : ℕ} (hk : k + 2 ≤ diagCount r η) :
    #{o : Option (Σ i : Fin q, Fin (r i)) | optMatchCount l (extendPermFun o η) ≤ k} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro o _
  have := (optMatchCount_bounds r l o η).1
  omega

private lemma card_filter_optMatchCount_eq_case_eq {q : ℕ} (r : Fin q → ℕ) (l : Fin q)
    (η : Equiv.Perm (Σ i : Fin q, Fin (r i))) {k : ℕ} (hk : diagCount r η = k) :
    (#{o : Option (Σ i : Fin q, Fin (r i)) |
        optMatchCount l (extendPermFun o η) ≤ k} : ℤ) =
      (∑ i : Fin q, r i + 1 : ℤ) - (1 + 2 * (r l : ℤ) - (diagCountAt r η l : ℤ)) := by
  classical
  let β := Σ i : Fin q, Fin (r i)
  have hcomp : #{o : Option β | optMatchCount l (extendPermFun o η) ≤ k} +
      #{o : Option β | ¬ optMatchCount l (extendPermFun o η) ≤ k} =
      ∑ i : Fin q, r i + 1 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_option,
      card_sigma_fin_eq]
  have hgt : #{o : Option β | ¬ optMatchCount l (extendPermFun o η) ≤ k} =
      1 + (2 * r l - diagCountAt r η l) := by
    have hsplit : #{o : Option β | ¬ optMatchCount l (extendPermFun o η) ≤ k} =
        1 + #{x₀ : β | x₀.1 = l ∨ (η x₀).1 = l} := by
      rw [Finset.card_filter, Fintype.sum_option]
      have hnone : ¬ optMatchCount l (extendPermFun none η) ≤ k := by
        rw [optMatchCount_extendPerm_none]; omega
      rw [ite_eq_left hnone]
      congr 1
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
      have hsome := optMatchCount_extendPerm_some r l x₀ η
      by_cases hx1 : x₀.1 = (η x₀).1
      · rw [ite_eq_left hx1] at hsome
        have hpos := one_le_diagCount_of_eq hx1
        by_cases hx2 : x₀.1 = l
        · rw [ite_eq_left hx2, ite_eq_left (hx1.symm.trans hx2)] at hsome
          rw [ite_eq_left (Or.inl hx2), ite_eq_left (by omega)]
        · have hx3 : (η x₀).1 ≠ l := fun h ↦ hx2 (hx1.trans h)
          rw [ite_eq_right hx2, ite_eq_right hx3] at hsome
          rw [ite_eq_right (not_or.mpr ⟨hx2, hx3⟩), ite_eq_right (by omega)]
      · rw [ite_eq_right hx1] at hsome
        by_cases hx2 : x₀.1 = l
        · rw [ite_eq_left hx2] at hsome
          rw [ite_eq_left (Or.inl hx2)]
          by_cases hx3 : (η x₀).1 = l
          · rw [ite_eq_left hx3] at hsome; rw [ite_eq_left (by omega)]
          · rw [ite_eq_right hx3] at hsome; rw [ite_eq_left (by omega)]
        · rw [ite_eq_right hx2] at hsome
          by_cases hx3 : (η x₀).1 = l
          · rw [ite_eq_left hx3] at hsome
            rw [ite_eq_left (Or.inr hx3), ite_eq_left (by omega)]
          · rw [ite_eq_right hx3] at hsome
            rw [ite_eq_right (not_or.mpr ⟨hx2, hx3⟩), ite_eq_right (by omega)]
    let A : Finset β := Finset.univ.filter fun x₀ : β ↦ x₀.1 = l
    let B : Finset β := Finset.univ.filter fun x₀ : β ↦ (η x₀).1 = l
    have hA : A.card = r l := card_filter_sigma_fst r l
    have hB : B.card = r l := (Finset.card_equiv η fun x₀ ↦ by simp [A, B]).trans hA
    have hAB : (A ∩ B).card = diagCountAt r η l := by
      rw [diagCountAt, Equiv.Perm.permContingencyMatrix_apply]
      congr 1; ext x₀; simp [A, B]
    have hU : (A ∪ B).card = #{x₀ : β | x₀.1 = l ∨ (η x₀).1 = l} := by
      congr 1; ext x₀; simp [A, B]
    have hunion := Finset.card_union_add_card_inter A B
    rw [hA, hB, hAB, hU] at hunion
    omega
  have hle2 : diagCountAt r η l ≤ 2 * r l := by
    have := diagCountAt_le r η l
    omega
  dsimp only [β] at hcomp hgt
  omega

private lemma card_filter_optMatchCount_eq_case_succ {q : ℕ} (r : Fin q → ℕ) (l : Fin q)
    (η : Equiv.Perm (Σ i : Fin q, Fin (r i))) {k : ℕ} (hk : diagCount r η = k + 1) :
    (#{o : Option (Σ i : Fin q, Fin (r i)) |
        optMatchCount l (extendPermFun o η) ≤ k} : ℤ) =
      (diagCount r η : ℤ) - (diagCountAt r η l : ℤ) := by
  classical
  let β := Σ i : Fin q, Fin (r i)
  have hcnt : #{o : Option β | optMatchCount l (extendPermFun o η) ≤ k} =
      #{x₀ : β | x₀.1 = (η x₀).1 ∧ x₀.1 ≠ l} := by
    rw [Finset.card_filter, Fintype.sum_option]
    have hnone : ¬ optMatchCount l (extendPermFun none η) ≤ k := by
      rw [optMatchCount_extendPerm_none]; omega
    rw [ite_eq_right hnone, zero_add, Finset.card_filter]
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    have hsome := optMatchCount_extendPerm_some r l x₀ η
    by_cases hx1 : x₀.1 = (η x₀).1
    · rw [ite_eq_left hx1] at hsome
      have hpos := one_le_diagCount_of_eq hx1
      by_cases hx2 : x₀.1 = l
      · rw [ite_eq_left hx2, ite_eq_left (hx1.symm.trans hx2)] at hsome
        rw [ite_eq_right (fun h : x₀.1 = (η x₀).1 ∧ x₀.1 ≠ l ↦ h.2 hx2), ite_eq_right (by omega)]
      · have hx3 : (η x₀).1 ≠ l := fun h ↦ hx2 (hx1.trans h)
        rw [ite_eq_right hx2, ite_eq_right hx3] at hsome
        rw [ite_eq_left (⟨hx1, hx2⟩ : x₀.1 = (η x₀).1 ∧ x₀.1 ≠ l), ite_eq_left (by omega)]
    · rw [ite_eq_right hx1] at hsome
      rw [ite_eq_right (fun h : x₀.1 = (η x₀).1 ∧ x₀.1 ≠ l ↦ hx1 h.1)]
      by_cases hx2 : x₀.1 = l
      · rw [ite_eq_left hx2] at hsome
        by_cases hx3 : (η x₀).1 = l
        · rw [ite_eq_left hx3] at hsome; rw [ite_eq_right (by omega)]
        · rw [ite_eq_right hx3] at hsome; rw [ite_eq_right (by omega)]
      · rw [ite_eq_right hx2] at hsome
        by_cases hx3 : (η x₀).1 = l
        · rw [ite_eq_left hx3] at hsome; rw [ite_eq_right (by omega)]
        · rw [ite_eq_right hx3] at hsome; rw [ite_eq_right (by omega)]
  have hpart : #{x₀ : β | x₀.1 = (η x₀).1 ∧ x₀.1 = l} +
      #{x₀ : β | x₀.1 = (η x₀).1 ∧ x₀.1 ≠ l} = diagCount r η := by
    have h1 : #{x₀ : β | x₀.1 = (η x₀).1 ∧ x₀.1 = l} =
        #((Finset.univ.filter fun x₀ : β ↦ x₀.1 = (η x₀).1).filter fun x₀ : β ↦ x₀.1 = l) := by
      congr 1; ext x₀; simp [and_comm]
    have h2 : #{x₀ : β | x₀.1 = (η x₀).1 ∧ x₀.1 ≠ l} =
        #((Finset.univ.filter fun x₀ : β ↦ x₀.1 = (η x₀).1).filter fun x₀ : β ↦ ¬ x₀.1 = l) := by
      congr 1; ext x₀; simp [and_comm]
    rw [h1, h2, diagCount]
    exact Finset.card_filter_add_card_filter_not _
  have heq : #{x₀ : β | x₀.1 = (η x₀).1 ∧ x₀.1 = l} = diagCountAt r η l := by
    rw [diagCountAt, Equiv.Perm.permContingencyMatrix_apply]
    congr 1
    ext x₀
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.symm.trans h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.trans h2.symm, h1⟩⟩
  have hle := diagCountAt_le_diagCount r η l
  dsimp only [β] at hcnt hpart heq
  omega

private lemma sum_diagCountAt_diff_nonneg {q : ℕ} (r : Fin q → ℕ) {i₁ i₂ : Fin q}
    (hr : r i₂ ≤ r i₁) (k : ℕ) :
    0 ≤ ∑ η ∈ (Finset.univ : Finset (Equiv.Perm (Σ i : Fin q, Fin (r i)))).filter
        (fun η ↦ diagCount r η = k),
      ((diagCountAt r η i₁ : ℚ) - (diagCountAt r η i₂ : ℚ)) := by
  classical
  let β := Σ i : Fin q, Fin (r i)
  let S : Finset (Equiv.Perm β) := Finset.univ.filter fun η ↦ diagCount r η = k
  let vec : Equiv.Perm β → (Fin q → ℕ) := fun η l ↦ diagCountAt r η l
  have hmaps : Set.MapsTo vec S
      ((Finset.piAntidiag Finset.univ k : Finset (Fin q → ℕ)) : Set (Fin q → ℕ)) := by
    intro η hη
    rw [Finset.mem_coe, Finset.mem_piAntidiag]
    refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
    change ∑ l : Fin q, diagCountAt r η l = k
    rw [sum_diagCountAt_eq_diagCount r η]
    exact (Finset.mem_filter.mp hη).2
  have hsum_eq : ∑ η ∈ S, ((diagCountAt r η i₁ : ℚ) - (diagCountAt r η i₂ : ℚ)) =
      ∑ y ∈ Finset.piAntidiag Finset.univ k,
        ((y i₁ : ℚ) - (y i₂ : ℚ)) *
          ((#{η : Equiv.Perm β | ∀ l : Fin q, diagCountAt r η l = y l} : ℕ) : ℚ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hyk : ∑ l : Fin q, y l = k := (Finset.mem_piAntidiag.mp hy).1
    have hfilt : S.filter (fun η ↦ vec η = y) =
        Finset.univ.filter fun η : Equiv.Perm β ↦ ∀ l : Fin q, diagCountAt r η l = y l := by
      ext η
      simp only [S, vec, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨_, h⟩ l; exact congrFun h l
      · intro h
        refine ⟨?_, funext h⟩
        rw [← sum_diagCountAt_eq_diagCount r η, Finset.sum_congr rfl fun l _ ↦ h l, hyk]
    rw [hfilt]
    have hc : ∑ η ∈ Finset.univ.filter (fun η : Equiv.Perm β ↦
        ∀ l : Fin q, diagCountAt r η l = y l),
        ((diagCountAt r η i₁ : ℚ) - (diagCountAt r η i₂ : ℚ)) =
        ∑ _η ∈ Finset.univ.filter (fun η : Equiv.Perm β ↦
          ∀ l : Fin q, diagCountAt r η l = y l), ((y i₁ : ℚ) - (y i₂ : ℚ)) := by
      refine Finset.sum_congr rfl fun η hη ↦ ?_
      have hη' := (Finset.mem_filter.mp hη).2
      rw [hη' i₁, hη' i₂]
    rw [hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum_eq]
  have hcard_eq : ∀ y ∈ Finset.piAntidiag Finset.univ k,
      (#{η : Equiv.Perm β | ∀ l : Fin q, diagCountAt r η l = y l} : ℚ) =
        (∏ i : Fin q, ((r i)! : ℚ)) ^ 2 *
          ((∏ i : Fin q, ((y i)! : ℚ))⁻¹ *
            Equiv.Perm.derangedMatrixWeightInt (fun i ↦ (r i : ℤ) - (y i : ℤ))) := fun y _ ↦ by
    have h := Equiv.Perm.card_filter_diagCount_eq r y
    rw [div_eq_mul_inv, mul_assoc] at h
    convert h
    rfl
  rw [Finset.sum_congr rfl fun y hy ↦ by rw [hcard_eq y hy]]
  have hfactor : ∑ y ∈ Finset.piAntidiag Finset.univ k,
      ((y i₁ : ℚ) - (y i₂ : ℚ)) * ((∏ i : Fin q, ((r i)! : ℚ)) ^ 2 *
        ((∏ i : Fin q, ((y i)! : ℚ))⁻¹ *
          Equiv.Perm.derangedMatrixWeightInt (fun i ↦ (r i : ℤ) - (y i : ℤ)))) =
      (∏ i : Fin q, ((r i)! : ℚ)) ^ 2 * ∑ y ∈ Finset.piAntidiag Finset.univ k,
        ((y i₁ : ℚ) - (y i₂ : ℚ)) * ((∏ i : Fin q, ((y i)! : ℚ))⁻¹ *
          Equiv.Perm.derangedMatrixWeightInt (fun i ↦ (r i : ℤ) - (y i : ℤ))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hfactor]
  refine mul_nonneg (by positivity) (sum_pair_swap_nonneg _ ?_ ?_)
  · intro y hy
    rw [Finset.mem_piAntidiag] at hy ⊢
    exact ⟨(Equiv.sum_comp (Equiv.swap i₁ i₂) y).trans hy.1, fun _ _ ↦ Finset.mem_univ _⟩
  · intro y _ hygt
    have hprod : (∏ i : Fin q, (((y ∘ Equiv.swap i₁ i₂) i)! : ℚ)) =
        ∏ i : Fin q, ((y i)! : ℚ) :=
      Equiv.prod_comp (Equiv.swap i₁ i₂) (fun i ↦ ((y i)! : ℚ))
    rw [hprod]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Equiv.Perm.derangedMatrixWeightInt_antitone_majorizedBy
      (majorizedBy_pair_swap_int hr hygt.le)

private lemma sum_nonMatch_diff_nonneg {q : ℕ} (r : Fin q → ℕ) {i₁ i₂ : Fin q}
    (hr : r i₂ ≤ r i₁) (k : ℕ) :
    0 ≤ ∑ η ∈ (Finset.univ : Finset (Equiv.Perm (Σ i : Fin q, Fin (r i)))).filter
        (fun η ↦ diagCount r η = k),
      ((r i₁ : ℚ) - (r i₂ : ℚ) - (diagCountAt r η i₁ : ℚ) + (diagCountAt r η i₂ : ℚ)) := by
  classical
  let β := Σ i : Fin q, Fin (r i)
  let S : Finset (Equiv.Perm β) := Finset.univ.filter fun η ↦ diagCount r η = k
  by_cases hk : k ≤ ∑ i : Fin q, r i
  · let vec : Equiv.Perm β → (Fin q → ℕ) := fun η l ↦ r l - diagCountAt r η l
    have hmaps : Set.MapsTo vec S
        ((Finset.piAntidiag Finset.univ ((∑ i : Fin q, r i) - k) : Finset (Fin q → ℕ)) :
          Set (Fin q → ℕ)) := by
      intro η hη
      rw [Finset.mem_coe, Finset.mem_piAntidiag]
      refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
      have hadd : ∑ l : Fin q, (r l - diagCountAt r η l) + diagCount r η = ∑ l : Fin q, r l := by
        rw [← sum_diagCountAt_eq_diagCount r η, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ Nat.sub_add_cancel (diagCountAt_le r η l)
      have hηk := (Finset.mem_filter.mp hη).2
      dsimp only [vec]
      omega
    have hsum_eq : ∑ η ∈ S, ((r i₁ : ℚ) - (r i₂ : ℚ) - (diagCountAt r η i₁ : ℚ) +
          (diagCountAt r η i₂ : ℚ)) =
        ∑ z ∈ Finset.piAntidiag Finset.univ ((∑ i : Fin q, r i) - k),
          ((z i₁ : ℚ) - (z i₂ : ℚ)) *
            ((#{η : Equiv.Perm β |
              ∀ l : Fin q, (r l : ℤ) - (diagCountAt r η l : ℤ) = (z l : ℤ)} : ℕ) : ℚ) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hzk : ∑ l : Fin q, z l = (∑ i : Fin q, r i) - k := (Finset.mem_piAntidiag.mp hz).1
      have hfilt : S.filter (fun η ↦ vec η = z) =
          Finset.univ.filter fun η : Equiv.Perm β ↦
            ∀ l : Fin q, (r l : ℤ) - (diagCountAt r η l : ℤ) = (z l : ℤ) := by
        ext η
        simp only [S, vec, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨_, h⟩ l
          have hl := congrFun h l
          have hle := diagCountAt_le r η l
          omega
        · intro h
          have hvec : ∀ l : Fin q, r l - diagCountAt r η l = z l := fun l ↦ by
            have hl := h l
            have hle := diagCountAt_le r η l
            omega
          have hadd : ∑ l : Fin q, (r l - diagCountAt r η l) + diagCount r η =
              ∑ l : Fin q, r l := by
            rw [← sum_diagCountAt_eq_diagCount r η, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun l _ ↦ Nat.sub_add_cancel (diagCountAt_le r η l)
          rw [Finset.sum_congr rfl fun l _ ↦ hvec l, hzk] at hadd
          exact ⟨by omega, funext hvec⟩
      rw [hfilt]
      have hc : ∑ η ∈ Finset.univ.filter (fun η : Equiv.Perm β ↦
          ∀ l : Fin q, (r l : ℤ) - (diagCountAt r η l : ℤ) = (z l : ℤ)),
          ((r i₁ : ℚ) - (r i₂ : ℚ) - (diagCountAt r η i₁ : ℚ) + (diagCountAt r η i₂ : ℚ)) =
          ∑ _η ∈ Finset.univ.filter (fun η : Equiv.Perm β ↦
            ∀ l : Fin q, (r l : ℤ) - (diagCountAt r η l : ℤ) = (z l : ℤ)),
            ((z i₁ : ℚ) - (z i₂ : ℚ)) := by
        refine Finset.sum_congr rfl fun η hη ↦ ?_
        have hη' := (Finset.mem_filter.mp hη).2
        have h1 : (r i₁ : ℚ) - (diagCountAt r η i₁ : ℚ) = (z i₁ : ℚ) := by
          exact_mod_cast hη' i₁
        have h2 : (r i₂ : ℚ) - (diagCountAt r η i₂ : ℚ) = (z i₂ : ℚ) := by
          exact_mod_cast hη' i₂
        linarith
      rw [hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum_eq]
    have hcard_eq : ∀ z ∈ Finset.piAntidiag Finset.univ ((∑ i : Fin q, r i) - k),
        (#{η : Equiv.Perm β |
          ∀ l : Fin q, (r l : ℤ) - (diagCountAt r η l : ℤ) = (z l : ℤ)} : ℚ) =
          (∏ i : Fin q, ((r i)! : ℚ)) ^ 2 *
            (Equiv.Perm.derangedMatrixWeight z *
              ∏ i : Fin q, Equiv.Perm.invFactorialInt ((r i : ℤ) - (z i : ℤ))) := fun z _ ↦ by
      have h := Equiv.Perm.card_filter_nonMatchDiagCount_eq r z
      rw [mul_assoc] at h
      convert h
      rfl
    rw [Finset.sum_congr rfl fun z hz ↦ by rw [hcard_eq z hz]]
    have hfactor : ∑ z ∈ Finset.piAntidiag Finset.univ ((∑ i : Fin q, r i) - k),
        ((z i₁ : ℚ) - (z i₂ : ℚ)) * ((∏ i : Fin q, ((r i)! : ℚ)) ^ 2 *
          (Equiv.Perm.derangedMatrixWeight z *
            ∏ i : Fin q, Equiv.Perm.invFactorialInt ((r i : ℤ) - (z i : ℤ)))) =
        (∏ i : Fin q, ((r i)! : ℚ)) ^ 2 *
          ∑ z ∈ Finset.piAntidiag Finset.univ ((∑ i : Fin q, r i) - k),
            ((z i₁ : ℚ) - (z i₂ : ℚ)) * (Equiv.Perm.derangedMatrixWeight z *
              ∏ i : Fin q, Equiv.Perm.invFactorialInt ((r i : ℤ) - (z i : ℤ))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hfactor]
    refine mul_nonneg (by positivity) (sum_pair_swap_nonneg _ ?_ ?_)
    · intro z hz
      rw [Finset.mem_piAntidiag] at hz ⊢
      exact ⟨(Equiv.sum_comp (Equiv.swap i₁ i₂) z).trans hz.1, fun _ _ ↦ Finset.mem_univ _⟩
    · intro z _ hzgt
      have hwt : Equiv.Perm.derangedMatrixWeight (z ∘ Equiv.swap i₁ i₂) =
          Equiv.Perm.derangedMatrixWeight z :=
        Equiv.Perm.derangedMatrixWeight_comp_perm z (Equiv.swap i₁ i₂)
      rw [hwt]
      refine mul_le_mul_of_nonneg_left ?_ (Equiv.Perm.derangedMatrixWeight_nonneg _)
      by_cases hij : i₁ = i₂
      · subst hij; simp at hzgt
      · have hsplit1 : (∏ i : Fin q, Equiv.Perm.invFactorialInt
            ((r i : ℤ) - ((z ∘ Equiv.swap i₁ i₂) i : ℤ))) =
            Equiv.Perm.invFactorialInt ((r i₁ : ℤ) - (z i₂ : ℤ)) *
              Equiv.Perm.invFactorialInt ((r i₂ : ℤ) - (z i₁ : ℤ)) *
              ∏ m ∈ (Finset.univ.erase i₁).erase i₂,
                Equiv.Perm.invFactorialInt ((r m : ℤ) - (z m : ℤ)) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
            ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ i₂⟩),
            mul_assoc]
          simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
          congr 2
          refine Finset.prod_congr rfl fun m hm ↦ ?_
          have hm1 : m ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          have hm2 : m ≠ i₂ := (Finset.mem_erase.mp hm).1
          rw [Equiv.swap_apply_of_ne_of_ne hm1 hm2]
        have hsplit2 : (∏ i : Fin q, Equiv.Perm.invFactorialInt ((r i : ℤ) - (z i : ℤ))) =
            Equiv.Perm.invFactorialInt ((r i₁ : ℤ) - (z i₁ : ℤ)) *
              Equiv.Perm.invFactorialInt ((r i₂ : ℤ) - (z i₂ : ℤ)) *
              ∏ m ∈ (Finset.univ.erase i₁).erase i₂,
                Equiv.Perm.invFactorialInt ((r m : ℤ) - (z m : ℤ)) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
            ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ i₂⟩),
            mul_assoc]
        rw [hsplit1, hsplit2]
        exact mul_le_mul_of_nonneg_right
          (Equiv.Perm.invFactorialInt_ratio_ge hr hzgt.le)
          (Finset.prod_nonneg fun _ _ ↦ Equiv.Perm.invFactorialInt_nonneg _)
  · have hemp : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro η hη
      have hle : diagCount r η ≤ ∑ i : Fin q, r i :=
        (Finset.card_filter_le (Finset.univ : Finset β) _).trans_eq
          (by rw [Finset.card_univ, card_sigma_fin_eq])
      have hηk := (Finset.mem_filter.mp hη).2
      omega
    change 0 ≤ ∑ η ∈ S, _
    rw [hemp, Finset.sum_empty]

private lemma card_filter_optMatchCount_le_of_le {q : ℕ} (r : Fin q → ℕ) {i₁ i₂ : Fin q}
    (hr : r i₂ ≤ r i₁) (k : ℕ) :
    #{π : Equiv.Perm (Option (Σ i : Fin q, Fin (r i))) | optMatchCount i₁ π ≤ k} ≤
      #{π : Equiv.Perm (Option (Σ i : Fin q, Fin (r i))) | optMatchCount i₂ π ≤ k} := by
  classical
  let β := Σ i : Fin q, Fin (r i)
  have hcount : ∀ l : Fin q,
      (#{π : Equiv.Perm (Option β) | optMatchCount l π ≤ k} : ℚ) =
        ∑ η : Equiv.Perm β,
          (#{o : Option β | optMatchCount l (extendPermFun o η) ≤ k} : ℚ) := fun l ↦ by
    have h1 : #{π : Equiv.Perm (Option β) | optMatchCount l π ≤ k} =
        #{p : Option β × Equiv.Perm β | optMatchCount l (extendPermFun p.1 p.2) ≤ k} := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact (Fintype.card_congr (Equiv.subtypeEquiv extendPermEquiv fun _ ↦ Iff.rfl)).symm
    rw [h1, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [Finset.card_filter]
    push_cast
    rfl
  suffices hdiff : (0 : ℚ) ≤
      (#{π : Equiv.Perm (Option β) | optMatchCount i₂ π ≤ k} : ℚ) -
        (#{π : Equiv.Perm (Option β) | optMatchCount i₁ π ≤ k} : ℚ) by
    exact_mod_cast sub_nonneg.mp hdiff
  rw [hcount i₂, hcount i₁, ← Finset.sum_sub_distrib]
  let Sk : Finset (Equiv.Perm β) := Finset.univ.filter fun η ↦ diagCount r η = k
  let Sk1 : Finset (Equiv.Perm β) := Finset.univ.filter fun η ↦ diagCount r η = k + 1
  have hsplit : ∑ η : Equiv.Perm β,
      ((#{o : Option β | optMatchCount i₂ (extendPermFun o η) ≤ k} : ℚ) -
        (#{o : Option β | optMatchCount i₁ (extendPermFun o η) ≤ k} : ℚ)) =
      ∑ η ∈ Sk, ((2 * (r i₁ : ℚ) - 2 * (r i₂ : ℚ)) -
        ((diagCountAt r η i₁ : ℚ) - (diagCountAt r η i₂ : ℚ))) +
      ∑ η ∈ Sk1, ((diagCountAt r η i₁ : ℚ) - (diagCountAt r η i₂ : ℚ)) := by
    have hp1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun η : Equiv.Perm β ↦ diagCount r η = k)
      (fun η ↦ (#{o : Option β | optMatchCount i₂ (extendPermFun o η) ≤ k} : ℚ) -
        (#{o : Option β | optMatchCount i₁ (extendPermFun o η) ≤ k} : ℚ))).symm
    have hp2 := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun η : Equiv.Perm β ↦ diagCount r η ≠ k)
      (fun η ↦ diagCount r η = k + 1)
      (fun η ↦ (#{o : Option β | optMatchCount i₂ (extendPermFun o η) ≤ k} : ℚ) -
        (#{o : Option β | optMatchCount i₁ (extendPermFun o η) ≤ k} : ℚ))).symm
    have hrest : ∑ η ∈ (Finset.univ.filter fun η : Equiv.Perm β ↦ diagCount r η ≠ k).filter
        (fun η ↦ diagCount r η ≠ k + 1),
        ((#{o : Option β | optMatchCount i₂ (extendPermFun o η) ≤ k} : ℚ) -
          (#{o : Option β | optMatchCount i₁ (extendPermFun o η) ≤ k} : ℚ)) = 0 := by
      refine Finset.sum_eq_zero fun η hη ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη
      rcases lt_or_gt_of_ne hη.1 with hlt | hgt
      · have hle1 : diagCount r η + 1 ≤ k := by omega
        rw [card_filter_optMatchCount_eq_case_lt r i₂ η hle1,
          card_filter_optMatchCount_eq_case_lt r i₁ η hle1, sub_self]
      · have hge : k + 2 ≤ diagCount r η := by omega
        rw [card_filter_optMatchCount_eq_case_ge r i₂ η hge,
          card_filter_optMatchCount_eq_case_ge r i₁ η hge, sub_self]
    have hSk_eq : ∑ η ∈ Sk,
        ((#{o : Option β | optMatchCount i₂ (extendPermFun o η) ≤ k} : ℚ) -
          (#{o : Option β | optMatchCount i₁ (extendPermFun o η) ≤ k} : ℚ)) =
        ∑ η ∈ Sk, ((2 * (r i₁ : ℚ) - 2 * (r i₂ : ℚ)) -
          ((diagCountAt r η i₁ : ℚ) - (diagCountAt r η i₂ : ℚ))) := by
      refine Finset.sum_congr rfl fun η hη ↦ ?_
      have hk_eq := (Finset.mem_filter.mp hη).2
      have hc2 : (#{o : Option β | optMatchCount i₂ (extendPermFun o η) ≤ k} : ℚ) =
          ((∑ i : Fin q, r i + 1 : ℤ) : ℚ) -
            ((1 + 2 * (r i₂ : ℤ) - (diagCountAt r η i₂ : ℤ)) : ℚ) := by
        exact_mod_cast card_filter_optMatchCount_eq_case_eq r i₂ η hk_eq
      have hc1 : (#{o : Option β | optMatchCount i₁ (extendPermFun o η) ≤ k} : ℚ) =
          ((∑ i : Fin q, r i + 1 : ℤ) : ℚ) -
            ((1 + 2 * (r i₁ : ℤ) - (diagCountAt r η i₁ : ℤ)) : ℚ) := by
        exact_mod_cast card_filter_optMatchCount_eq_case_eq r i₁ η hk_eq
      rw [hc2, hc1]; push_cast; ring
    have hSk1_eq : ∑ η ∈ (Finset.univ.filter fun η : Equiv.Perm β ↦ diagCount r η ≠ k).filter
        (fun η ↦ diagCount r η = k + 1),
        ((#{o : Option β | optMatchCount i₂ (extendPermFun o η) ≤ k} : ℚ) -
          (#{o : Option β | optMatchCount i₁ (extendPermFun o η) ≤ k} : ℚ)) =
        ∑ η ∈ Sk1, ((diagCountAt r η i₁ : ℚ) - (diagCountAt r η i₂ : ℚ)) := by
      have hfilt : (Finset.univ.filter fun η : Equiv.Perm β ↦ diagCount r η ≠ k).filter
          (fun η ↦ diagCount r η = k + 1) = Sk1 := by
        ext η; simp only [Sk1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun η hη ↦ ?_
      have hk1_eq := (Finset.mem_filter.mp hη).2
      have hc2 : (#{o : Option β | optMatchCount i₂ (extendPermFun o η) ≤ k} : ℚ) =
          ((diagCount r η : ℤ) - (diagCountAt r η i₂ : ℤ) : ℚ) := by
        exact_mod_cast card_filter_optMatchCount_eq_case_succ r i₂ η hk1_eq
      have hc1 : (#{o : Option β | optMatchCount i₁ (extendPermFun o η) ≤ k} : ℚ) =
          ((diagCount r η : ℤ) - (diagCountAt r η i₁ : ℤ) : ℚ) := by
        exact_mod_cast card_filter_optMatchCount_eq_case_succ r i₁ η hk1_eq
      rw [hc2, hc1]; push_cast; ring
    rw [hp1, hp2, hrest, add_zero, hSk_eq, hSk1_eq]
  rw [hsplit]
  have h1 := sum_diagCountAt_diff_nonneg r hr k
  have h2 := sum_nonMatch_diff_nonneg r hr k
  have h3 := sum_diagCountAt_diff_nonneg r hr (k + 1)
  have hSk_sum : ∑ η ∈ Sk, ((2 * (r i₁ : ℚ) - 2 * (r i₂ : ℚ)) -
      ((diagCountAt r η i₁ : ℚ) - (diagCountAt r η i₂ : ℚ))) =
      (∑ η ∈ Sk, ((diagCountAt r η i₁ : ℚ) - (diagCountAt r η i₂ : ℚ))) +
      2 * ∑ η ∈ Sk, ((r i₁ : ℚ) - (r i₂ : ℚ) -
        (diagCountAt r η i₁ : ℚ) + (diagCountAt r η i₂ : ℚ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    ring
  rw [hSk_sum]
  linarith

private def insertOptionEquiv {q : ℕ} (r : Fin q → ℕ) (l : Fin q) :
    Option (Σ i : Fin q, Fin (r i)) ≃ Σ i : Fin q, Fin (Function.update r l (r l + 1) i) where
  toFun := fun o ↦ match o with
    | none => ⟨l, Fin.cast (Function.update_self l (r l + 1) r).symm (Fin.last (r l))⟩
    | some ⟨i, a⟩ =>
      if h : i = l then
        ⟨l, Fin.cast (Function.update_self l (r l + 1) r).symm
          ((Fin.cast (congrArg r h) a).castSucc)⟩
      else
        ⟨i, Fin.cast (Function.update_of_ne h (r l + 1) r).symm a⟩
  invFun := fun ⟨i, b⟩ ↦
    if h : i = l then
      let b' : Fin (r l + 1) :=
        Fin.cast (by rw [← h]; exact Function.update_self i (r i + 1) r) b
      if hb : (b' : ℕ) < r l then some ⟨l, ⟨b', hb⟩⟩ else none
    else
      some ⟨i, Fin.cast (Function.update_of_ne h (r l + 1) r) b⟩
  left_inv := fun o ↦ by
    rcases o with _ | ⟨i, a⟩
    · dsimp only
      rw [dite_eq_left rfl]
      have hlt : ¬ (r l < r l) := lt_irrefl _
      simp
    · dsimp only
      by_cases h : i = l
      · subst h
        rw [dite_eq_left rfl]
        dsimp only
        rw [dite_eq_left rfl]
        split_ifs with hb
        · rfl
        · exfalso
          exact hb (by simp [a.2])
      · rw [dite_eq_right h, dite_eq_right h]
        rfl
  right_inv := fun ⟨i, b⟩ ↦ by
    dsimp only
    by_cases h : i = l
    · subst h
      rw [dite_eq_left rfl]
      set b' : Fin (r i + 1) := Fin.cast (Function.update_self i (r i + 1) r) b
      by_cases hb : (b' : ℕ) < r i
      · rw [dite_eq_left hb]
        dsimp only
        rw [dite_eq_left rfl]
        refine Sigma.ext rfl ?_
        rw [Fin.heq_ext_iff rfl]
        simp [b']
      · rw [dite_eq_right hb]
        dsimp only
        refine Sigma.ext rfl ?_
        rw [Fin.heq_ext_iff rfl]
        have hlast : (b' : ℕ) = r i := by have := b'.2; omega
        simpa [b'] using hlast.symm
    · rw [dite_eq_right h]
      dsimp only
      rw [dite_eq_right h]
      rfl

private lemma insertOptionEquiv_fst {q : ℕ} (r : Fin q → ℕ) (l : Fin q)
    (o : Option (Σ i : Fin q, Fin (r i))) :
    (insertOptionEquiv r l o).1 = insertWord r l o := by
  rcases o with _ | ⟨i, a⟩
  · rfl
  · dsimp only [insertOptionEquiv, Equiv.coe_fn_mk, insertWord, Option.elim']
    split_ifs with h
    · exact h.symm
    · rfl

private lemma card_filter_matchCountOn_update_le {d q : ℕ} (r : Fin q → ℕ) {i₁ i₂ : Fin q}
    (hr : r i₂ ≤ r i₁) (hm : ∑ i : Fin q, Function.update r i₁ (r i₁ + 1) i = d)
    (hn : ∑ i : Fin q, Function.update r i₂ (r i₂ + 1) i = d) (k : ℕ) :
    #{π : Equiv.Perm (Fin d) | matchCountOn hm π ≤ k} ≤
      #{π : Equiv.Perm (Fin d) | matchCountOn hn π ≤ k} := by
  have hbridge : ∀ (l : Fin q) (hl : ∑ i : Fin q, Function.update r l (r l + 1) i = d),
      #{π : Equiv.Perm (Fin d) | matchCountOn hl π ≤ k} =
        #{π : Equiv.Perm (Option (Σ i : Fin q, Fin (r i))) | optMatchCount l π ≤ k} := by
    intro l hl
    let eFin : Option (Σ i : Fin q, Fin (r i)) ≃ Fin d :=
      (insertOptionEquiv r l).trans (blockEquiv hl)
    let ePerm : Equiv.Perm (Option (Σ i : Fin q, Fin (r i))) ≃ Equiv.Perm (Fin d) :=
      Equiv.permCongr eFin
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    refine (Fintype.card_congr (Equiv.subtypeEquiv ePerm fun π ↦ ?_)).symm
    have hmc : matchCountOn hl (ePerm π) = optMatchCount l π := by
      rw [matchCountOn_def, optMatchCount, ← Fintype.card_subtype, ← Fintype.card_subtype]
      refine (Fintype.card_congr (Equiv.subtypeEquiv eFin fun a ↦ ?_)).symm
      have hw : ∀ x : Option (Σ i : Fin q, Fin (r i)),
          canonicalWordOn hl (eFin x) = insertWord r l x := fun x ↦ by
        rw [canonicalWordOn_def]; simp [eFin, insertOptionEquiv_fst]
      simp [ePerm, hw]
    rw [hmc]
  rw [hbridge i₁ hm, hbridge i₂ hn]
  exact card_filter_optMatchCount_le_of_le r hr k

private lemma card_filter_matchCountOn_eq_of_fun_eq {d q : ℕ} {f g : Fin q → ℕ}
    (hfg : f = g) (hf : ∑ i : Fin q, f i = d) (hg : ∑ i : Fin q, g i = d) (k : ℕ) :
    #{π : Equiv.Perm (Fin d) | matchCountOn hf π ≤ k} =
      #{π : Equiv.Perm (Fin d) | matchCountOn hg π ≤ k} := by
  subst hfg; rfl

private lemma card_filter_matchCountOn_balancingStep_le {d q : ℕ} {m : Fin q → ℕ}
    (hm : ∑ i : Fin q, m i = d) {i₁ i₂ : Fin q} (hij : i₁ ≠ i₂) (hlt : m i₂ + 2 ≤ m i₁)
    (hn : ∑ i : Fin q, balancingStep m i₂ i₁ i = d) (k : ℕ) :
    #{π : Equiv.Perm (Fin d) | matchCountOn hm π ≤ k} ≤
      #{π : Equiv.Perm (Fin d) | matchCountOn hn π ≤ k} := by
  let r : Fin q → ℕ := Function.update m i₁ (m i₁ - 1)
  have hm_eq : m = Function.update r i₁ (r i₁ + 1) := by
    ext i
    by_cases hi : i = i₁
    · subst hi; simp [r]; omega
    · simp [r, hi]
  have hn_eq : balancingStep m i₂ i₁ = Function.update r i₂ (r i₂ + 1) := by
    ext i
    by_cases hi2 : i = i₂
    · subst hi2
      rw [balancingStep_apply_left hij.symm, Function.update_self]
      dsimp only [r]
      rw [Function.update_of_ne hij.symm]
    · by_cases hi1 : i = i₁
      · subst hi1
        rw [balancingStep_apply_right hij.symm, Function.update_of_ne hij]
        dsimp only [r]
        rw [Function.update_self]
      · rw [balancingStep_apply_of_ne hi2 hi1, Function.update_of_ne hi2]
        dsimp only [r]
        rw [Function.update_of_ne hi1]
  have hr : r i₂ ≤ r i₁ := by
    dsimp only [r]
    rw [Function.update_self, Function.update_of_ne hij.symm]
    omega
  have hm' : ∑ i : Fin q, Function.update r i₁ (r i₁ + 1) i = d := hm_eq ▸ hm
  have hn' : ∑ i : Fin q, Function.update r i₂ (r i₂ + 1) i = d := hn_eq ▸ hn
  have hstep := card_filter_matchCountOn_update_le r hr hm' hn' k
  have hL := card_filter_matchCountOn_eq_of_fun_eq hm_eq hm hm' k
  have hR := card_filter_matchCountOn_eq_of_fun_eq hn_eq hn hn' k
  exact (hL.trans_le hstep).trans_eq hR.symm

end InsertionStep

section MainTheorem

/-- Distribution-level form of Theorem `thm:main`: if `n, m ∈ \mathscr{N}_{d,q}` satisfy
`n ≺_{maj} m`, then `#{\pi ∈ S_d | D_m(\pi) ≤ k} ≤ #{\pi ∈ S_d | D_n(\pi) ≤ k}` for every
`k : ℕ`. -/
theorem card_filter_matchCountOn_le_of_majorizedBy {d q : ℕ} {n m : Fin q → ℕ}
    (hn : ∑ i : Fin q, n i = d) (hm : ∑ i : Fin q, m i = d)
    (hmaj : TauCeti.MajorizedBy (fun i ↦ (n i : ℝ)) (fun i ↦ (m i : ℝ))) (k : ℕ) :
    #{π : Equiv.Perm (Fin d) | matchCountOn hm π ≤ k} ≤
      #{π : Equiv.Perm (Fin d) | matchCountOn hn π ≤ k} := by
  let n' := TauCeti.decSort n
  let m' := TauCeti.decSort m
  have hn'_anti : Antitone n' := TauCeti.decSort_antitone n
  have hm'_anti : Antitone m' := TauCeti.decSort_antitone m
  obtain ⟨σn, hσn⟩ := TauCeti.exists_perm_decSort n
  obtain ⟨σm, hσm⟩ := TauCeti.exists_perm_decSort m
  have hn'sum : ∑ i : Fin q, n' i = d := by
    dsimp only [n']; rw [hσn]; exact (Equiv.sum_comp σn n).trans hn
  have hm'sum : ∑ i : Fin q, m' i = d := by
    dsimp only [m']; rw [hσm]; exact (Equiv.sum_comp σm m).trans hm
  have hmaj' : TauCeti.MajorizedBy (fun i ↦ (n' i : ℝ)) (fun i ↦ (m' i : ℝ)) := by
    have hrn : (fun i ↦ (n' i : ℝ)) = (fun i ↦ (n i : ℝ)) ∘ σn := by
      funext i; exact congrArg (Nat.cast : ℕ → ℝ) (congrFun hσn i)
    have hrm : (fun i ↦ (m' i : ℝ)) = (fun i ↦ (m i : ℝ)) ∘ σm := by
      funext i; exact congrArg (Nat.cast : ℕ → ℝ) (congrFun hσm i)
    rw [hrn, hrm]
    exact (hmaj.comp_perm_left σn).comp_perm_right σm
  obtain ⟨len, u, hu0, hulast, _, hustep⟩ :=
    Combinatorics.exists_antitone_balancingStep_chain_of_majorizedBy hn'_anti hm'_anti hmaj'
  have husum : ∀ idx : Fin (len + 1), ∑ i : Fin q, u idx i = d := by
    intro ⟨j, hj⟩
    induction j with
    | zero => simpa [hu0] using hm'sum
    | succ j ih =>
      let idx : Fin len := ⟨j, Nat.succ_lt_succ_iff.mp hj⟩
      obtain ⟨i, j', hij, hgap, hstep⟩ := hustep idx
      have hprev := ih (Nat.lt_trans idx.isLt (Nat.lt_succ_self len))
      have hsucc : u ⟨j + 1, hj⟩ = u idx.succ := rfl
      rw [hsucc, hstep, sum_balancingStep_of_lt (by omega)]
      exact hprev
  have hchain : ∀ idx : Fin (len + 1),
      #{π : Equiv.Perm (Fin d) | matchCountOn (husum 0) π ≤ k} ≤
        #{π : Equiv.Perm (Fin d) | matchCountOn (husum idx) π ≤ k} := by
    intro ⟨j, hj⟩
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      let idx : Fin len := ⟨j, Nat.succ_lt_succ_iff.mp hj⟩
      obtain ⟨i, j', hij, hgap, hstep⟩ := hustep idx
      have hprev := ih (Nat.lt_trans idx.isLt (Nat.lt_succ_self len))
      have hsucc : u ⟨j + 1, hj⟩ = u idx.succ := rfl
      have hstep_sum : ∑ l : Fin q, balancingStep (u idx.castSucc) i j' l = d := by
        rw [← hstep]; exact husum idx.succ
      have hle := card_filter_matchCountOn_balancingStep_le (husum idx.castSucc) hij.symm
        hgap hstep_sum k
      have heq_u : balancingStep (u idx.castSucc) i j' = u ⟨j + 1, hj⟩ :=
        hstep.symm.trans hsucc.symm
      have hcongr := card_filter_matchCountOn_eq_of_fun_eq heq_u hstep_sum (husum ⟨j + 1, hj⟩) k
      exact hprev.trans (hle.trans_eq hcongr)
  have hmid := hchain (Fin.last len)
  have hleft : #{π : Equiv.Perm (Fin d) | matchCountOn hm π ≤ k} =
      #{π : Equiv.Perm (Fin d) | matchCountOn (husum 0) π ≤ k} := by
    have heqm : m ∘ σm = u 0 := hσm.symm.trans hu0.symm
    have hsum_comp : ∑ i : Fin q, (m ∘ σm) i = d := by rw [heqm]; exact husum 0
    have h1 := (card_filter_matchCountOn_comp_perm σm hm hsum_comp k).symm
    exact h1.trans (card_filter_matchCountOn_eq_of_fun_eq heqm hsum_comp (husum 0) k)
  have hright : #{π : Equiv.Perm (Fin d) | matchCountOn (husum (Fin.last len)) π ≤ k} =
      #{π : Equiv.Perm (Fin d) | matchCountOn hn π ≤ k} := by
    have heqn : n ∘ σn = u (Fin.last len) := hσn.symm.trans hulast.symm
    have hsum_comp : ∑ i : Fin q, (n ∘ σn) i = d := by rw [heqn]; exact husum (Fin.last len)
    have h1 := card_filter_matchCountOn_comp_perm σn hn hsum_comp k
    exact (card_filter_matchCountOn_eq_of_fun_eq heqn hsum_comp (husum (Fin.last len)) k).symm.trans
      h1
  exact (hleft.trans_le hmid).trans_eq hright

/-- **Theorem `thm:main` (Gonçalves)**: if `n, m ∈ \mathscr{N}_{d,q}` satisfy `n ≺_{maj} m`,
then component-wise `\mathscr{D}_n^↓ ≤ \mathscr{D}_m^↓`. -/
theorem decSort_matchVector_le_of_majorizedBy {d q : ℕ} {n m : Fin q → ℕ}
    (hn : ∑ i : Fin q, n i = d) (hm : ∑ i : Fin q, m i = d)
    (hmaj : TauCeti.MajorizedBy (fun i ↦ (n i : ℝ)) (fun i ↦ (m i : ℝ)))
    (e : Equiv.Perm (Fin d) ≃ Fin (d !)) :
    TauCeti.decSort (matchVector hn e) ≤ TauCeti.decSort (matchVector hm e) := by
  intro j
  by_contra hlt
  rw [not_le] at hlt
  set k := TauCeti.decSort (matchVector hm e) j
  have hcard_dom := card_filter_matchCountOn_le_of_majorizedBy hn hm hmaj k
  have hcard_n : #{i : Fin (d !) | TauCeti.decSort (matchVector hn e) i ≤ k} =
      #{π : Equiv.Perm (Fin d) | matchCountOn hn π ≤ k} := by
    obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (matchVector hn e)
    rw [hσ]
    have h1 : #{i : Fin (d !) | matchVector hn e (σ i) ≤ k} =
        #{i : Fin (d !) | matchVector hn e i ≤ k} := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquiv σ fun _ ↦ Iff.rfl)
    have h2 : #{i : Fin (d !) | matchVector hn e i ≤ k} =
        #{π : Equiv.Perm (Fin d) | matchCountOn hn π ≤ k} := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquiv e.symm fun _ ↦ Iff.rfl)
    exact h1.trans h2
  have hcard_m : #{i : Fin (d !) | TauCeti.decSort (matchVector hm e) i ≤ k} =
      #{π : Equiv.Perm (Fin d) | matchCountOn hm π ≤ k} := by
    obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (matchVector hm e)
    rw [hσ]
    have h1 : #{i : Fin (d !) | matchVector hm e (σ i) ≤ k} =
        #{i : Fin (d !) | matchVector hm e i ≤ k} := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquiv σ fun _ ↦ Iff.rfl)
    have h2 : #{i : Fin (d !) | matchVector hm e i ≤ k} =
        #{π : Equiv.Perm (Fin d) | matchCountOn hm π ≤ k} := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquiv e.symm fun _ ↦ Iff.rfl)
    exact h1.trans h2
  have hle_m : (d !) - j.val ≤ #{i : Fin (d !) | TauCeti.decSort (matchVector hm e) i ≤ k} := by
    have hsub : (Finset.univ.filter fun i : Fin (d !) ↦ j ≤ i) ⊆
        Finset.univ.filter fun i : Fin (d !) ↦ TauCeti.decSort (matchVector hm e) i ≤ k := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact TauCeti.decSort_antitone (matchVector hm e) hi
    have hcard_ge : #{i : Fin (d !) | j ≤ i} = (d !) - j.val := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (d !))))
        (fun i ↦ j ≤ i)
      have hlt_card := card_filter_val_lt_eq_min (d !) j.val
      have hmin : min j.val (d !) = j.val := min_eq_left j.2.le
      have hnot : (Finset.univ.filter fun i : Fin (d !) ↦ ¬ j ≤ i) =
          Finset.univ.filter fun i : Fin (d !) ↦ i.val < j.val := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.not_le, Fin.lt_def]
      rw [hnot, hlt_card, hmin, Finset.card_univ, Fintype.card_fin] at hpart
      omega
    exact hcard_ge ▸ Finset.card_le_card hsub
  have hgt_n : #{i : Fin (d !) | TauCeti.decSort (matchVector hn e) i ≤ k} < (d !) - j.val := by
    have hsub : (Finset.univ.filter fun i : Fin (d !) ↦ i ≤ j) ⊆
        Finset.univ.filter fun i : Fin (d !) ↦ k < TauCeti.decSort (matchVector hn e) i := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact lt_of_lt_of_le hlt (TauCeti.decSort_antitone (matchVector hn e) hi)
    have hcard_le : j.val + 1 ≤ #{i : Fin (d !) | i ≤ j} := by
      have h1 : (Finset.univ.filter fun i : Fin (d !) ↦ i ≤ j) =
          Finset.univ.filter fun i : Fin (d !) ↦ i.val < j.val + 1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
      rw [h1, card_filter_val_lt_eq_min, min_eq_left j.2]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (d !))))
      (fun i ↦ TauCeti.decSort (matchVector hn e) i ≤ k)
    have hnot :
        (Finset.univ.filter fun i : Fin (d !) ↦ ¬ TauCeti.decSort (matchVector hn e) i ≤ k) =
        Finset.univ.filter fun i : Fin (d !) ↦ k < TauCeti.decSort (matchVector hn e) i := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    rw [hnot, Finset.card_univ, Fintype.card_fin] at hpart
    have := Finset.card_le_card hsub
    omega
  omega

/-- Monotonicity of `avgMatchStat phi` under majorization when `phi` is nonincreasing on
`[0, 1]`: `n ≺_{maj} m → A_\varphi(m) ≤ A_\varphi(n)`. -/
theorem avgMatchStat_le_of_majorizedBy {d q : ℕ} {n m : Fin q → ℕ}
    (hn : ∑ i : Fin q, n i = d) (hm : ∑ i : Fin q, m i = d)
    (hmaj : TauCeti.MajorizedBy (fun i ↦ (n i : ℝ)) (fun i ↦ (m i : ℝ)))
    {phi : ℝ → ℝ} (hphi : AntitoneOn phi (Set.Icc (0 : ℝ) 1)) :
    avgMatchStat phi m ≤ avgMatchStat phi n := by
  rw [avgMatchStat_eq_of_sum_eq phi hm, avgMatchStat_eq_of_sum_eq phi hn]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let e : Equiv.Perm (Fin d) ≃ Fin (d !) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_perm])
  obtain ⟨σn, hσn⟩ := TauCeti.exists_perm_decSort (matchVector hn e)
  obtain ⟨σm, hσm⟩ := TauCeti.exists_perm_decSort (matchVector hm e)
  have hsum_n : ∑ π : Equiv.Perm (Fin d), phi ((matchCountOn hn π : ℝ) / (d : ℝ)) =
      ∑ i : Fin (d !), phi (((TauCeti.decSort (matchVector hn e) i : ℕ) : ℝ) / (d : ℝ)) := by
    have h1 : ∑ π : Equiv.Perm (Fin d), phi ((matchCountOn hn π : ℝ) / (d : ℝ)) =
        ∑ k : Fin (d !), phi (((matchVector hn e k : ℕ) : ℝ) / (d : ℝ)) :=
      Fintype.sum_equiv e _ _ (fun π ↦ by rw [matchVector_def]; simp)
    rw [h1, hσn]
    exact (Equiv.sum_comp σn (fun k ↦ phi (((matchVector hn e k : ℕ) : ℝ) / (d : ℝ)))).symm
  have hsum_m : ∑ π : Equiv.Perm (Fin d), phi ((matchCountOn hm π : ℝ) / (d : ℝ)) =
      ∑ i : Fin (d !), phi (((TauCeti.decSort (matchVector hm e) i : ℕ) : ℝ) / (d : ℝ)) := by
    have h1 : ∑ π : Equiv.Perm (Fin d), phi ((matchCountOn hm π : ℝ) / (d : ℝ)) =
        ∑ k : Fin (d !), phi (((matchVector hm e k : ℕ) : ℝ) / (d : ℝ)) :=
      Fintype.sum_equiv e _ _ (fun π ↦ by rw [matchVector_def]; simp)
    rw [h1, hσm]
    exact (Equiv.sum_comp σm (fun k ↦ phi (((matchVector hm e k : ℕ) : ℝ) / (d : ℝ)))).symm
  rw [hsum_n, hsum_m]
  refine Finset.sum_le_sum fun i _ ↦ hphi ?_ ?_ ?_
  · refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
    have hle : TauCeti.decSort (matchVector hn e) i ≤ d := by
      rw [hσn]; exact matchCountOn_le hn _
    exact_mod_cast hle
  · refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
    have hle : TauCeti.decSort (matchVector hm e) i ≤ d := by
      rw [hσm]; exact matchCountOn_le hm _
    exact_mod_cast hle
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast decSort_matchVector_le_of_majorizedBy hn hm hmaj e i

private lemma matchCountOn_twoPoint_one_eq {d q : ℕ} {i₁ i₂ : Fin q} (hij : i₁ ≠ i₂)
    (hn₁ : ∑ i : Fin q, (fun i ↦ if i = i₁ then 1 else if i = i₂ then d - 1 else 0) i = d) :
    ∃ pos₁ : Fin d, ∀ π : Equiv.Perm (Fin d),
      matchCountOn hn₁ π = if π pos₁ = pos₁ then d else d - 2 := by
  let n₁ : Fin q → ℕ := fun i ↦ if i = i₁ then 1 else if i = i₂ then d - 1 else 0
  have h1 : #{i : Fin d | canonicalWordOn hn₁ i = i₁} = 1 := by
    rw [card_filter_canonicalWordOn_eq hn₁ i₁]; simp
  obtain ⟨pos₁, hpos₁⟩ := Finset.card_eq_one.mp h1
  have hpos₁_eq : ∀ i : Fin d, canonicalWordOn hn₁ i = if i = pos₁ then i₁ else i₂ := fun i ↦ by
    by_cases hip : i = pos₁
    · subst hip
      have : i ∈ Finset.univ.filter fun j : Fin d ↦ canonicalWordOn hn₁ j = i₁ := by
        rw [hpos₁]; exact Finset.mem_singleton_self i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      simp [this]
    · have hcard_i2 : #{j : Fin d | canonicalWordOn hn₁ j = i₂} = d - 1 := by
        rw [card_filter_canonicalWordOn_eq hn₁ i₂]; simp [hij.symm]
      have hsub : (Finset.univ.erase pos₁) =
          Finset.univ.filter fun j : Fin d ↦ canonicalWordOn hn₁ j = i₂ := by
        refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) ?_
        · have hjne : j ≠ pos₁ := (Finset.mem_erase.mp hj).1
          have hjnot1 : canonicalWordOn hn₁ j ≠ i₁ := fun heq ↦ by
            have : j ∈ Finset.univ.filter fun k : Fin d ↦ canonicalWordOn hn₁ k = i₁ := by
              simp [heq]
            rw [hpos₁, Finset.mem_singleton] at this
            exact hjne this
          have hmem : canonicalWordOn hn₁ j = i₁ ∨ canonicalWordOn hn₁ j = i₂ := by
            by_contra hneither
            push Not at hneither
            have h0 := card_filter_canonicalWordOn_eq hn₁ (canonicalWordOn hn₁ j)
            have hpos : 0 < #{k : Fin d | canonicalWordOn hn₁ k = canonicalWordOn hn₁ j} :=
              Finset.card_pos.mpr ⟨j, by simp⟩
            rw [ite_eq_right hneither.1, ite_eq_right hneither.2] at h0
            omega
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hmem.resolve_left hjnot1
        · rw [Finset.card_erase_of_mem (Finset.mem_univ pos₁), Finset.card_univ,
            Fintype.card_fin, hcard_i2]
      have himem : i ∈ Finset.univ.erase pos₁ := Finset.mem_erase.mpr ⟨hip, Finset.mem_univ i⟩
      rw [hsub, Finset.mem_filter] at himem
      simp [hip, himem.2]
  refine ⟨pos₁, fun π ↦ ?_⟩
  rw [matchCountOn_def]
  by_cases hfix : π pos₁ = pos₁
  · rw [ite_eq_left hfix]
    have hall : (Finset.univ.filter fun i : Fin d ↦
        canonicalWordOn hn₁ i = canonicalWordOn hn₁ (π i)) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [hpos₁_eq i, hpos₁_eq (π i)]
      have : π i = pos₁ ↔ i = pos₁ := ⟨fun h ↦ π.injective (h.trans hfix.symm), fun h ↦ h ▸ hfix⟩
      split_ifs with h1 h2 h2 <;> simp_all
    rw [hall, Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right hfix]
    have hbad : (Finset.univ.filter fun i : Fin d ↦
        canonicalWordOn hn₁ i ≠ canonicalWordOn hn₁ (π i)) = {pos₁, π.symm pos₁} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [hpos₁_eq i, hpos₁_eq (π i)]
      constructor
      · intro hne
        by_cases h1 : i = pos₁
        · exact Or.inl h1
        · by_cases h2 : π i = pos₁
          · exact Or.inr ((Equiv.eq_symm_apply π).mpr h2)
          · simp [h1, h2] at hne
      · rintro (rfl | rfl)
        · have : π i ≠ i := hfix
          simpa [this] using hij
        · have : π.symm pos₁ ≠ pos₁ := fun h ↦ hfix ((Equiv.symm_apply_eq π).mp h).symm
          simpa [this] using hij.symm
    have hne_pos : pos₁ ≠ π.symm pos₁ := fun h ↦ hfix ((Equiv.symm_apply_eq π).mp h.symm).symm
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (fun i ↦ canonicalWordOn hn₁ i = canonicalWordOn hn₁ (π i))
    have hnot : (Finset.univ.filter fun i : Fin d ↦
        ¬ canonicalWordOn hn₁ i = canonicalWordOn hn₁ (π i)) = {pos₁, π.symm pos₁} := hbad
    rw [hnot, Finset.card_pair hne_pos, Finset.card_univ, Fintype.card_fin] at hpart
    omega

/-- Strict two-point separation at `j = 0` vs `j = 1` used in `cor:family`:
if `d ≥ 2`, `i₁ ≠ i₂`, `n₀ = d • e_{i₂}`, and `n₁ = e_{i₁} + (d - 1) • e_{i₂}`, then
`avgMatchStat phi n₀ < avgMatchStat phi n₁` whenever `phi (1 - 2 / d) > phi 1`. -/
theorem avgMatchStat_twoPoint_strict {d q : ℕ} (hd : 2 ≤ d) {i₁ i₂ : Fin q} (hij : i₁ ≠ i₂)
    {phi : ℝ → ℝ} (hstrict : phi 1 < phi (1 - 2 / (d : ℝ))) :
    avgMatchStat phi (fun i ↦ if i = i₂ then d else 0) <
      avgMatchStat phi (fun i ↦ if i = i₁ then 1 else if i = i₂ then d - 1 else 0) := by
  let n₀ : Fin q → ℕ := fun i ↦ if i = i₂ then d else 0
  let n₁ : Fin q → ℕ := fun i ↦ if i = i₁ then 1 else if i = i₂ then d - 1 else 0
  have hn₀ : ∑ i : Fin q, n₀ i = d := by simp [n₀]
  have hn₁ : ∑ i : Fin q, n₁ i = d := by
    rw [← Finset.add_sum_erase Finset.univ n₁ (Finset.mem_univ i₁),
      ← Finset.add_sum_erase _ n₁ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i₂⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, n₁ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [n₁, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
          (Finset.mem_erase.mp hi).1]
    simp [n₁, hij.symm, hrest]; omega
  rw [avgMatchStat_eq_of_sum_eq phi hn₀, avgMatchStat_eq_of_sum_eq phi hn₁]
  have h0_all : ∀ π : Equiv.Perm (Fin d), matchCountOn hn₀ π = d := fun π ↦ by
    rw [matchCountOn_def]
    have hconst : ∀ i : Fin d, canonicalWordOn hn₀ i = i₂ := fun i ↦ by
      by_contra hne
      have hcard := card_filter_canonicalWordOn_eq hn₀ (canonicalWordOn hn₀ i)
      have hpos : 0 < #{j : Fin d | canonicalWordOn hn₀ j = canonicalWordOn hn₀ i} :=
        Finset.card_pos.mpr ⟨i, by simp⟩
      dsimp only [n₀] at hcard; rw [ite_eq_right hne] at hcard; omega
    have hall : (Finset.univ.filter fun i : Fin d ↦
        canonicalWordOn hn₀ i = canonicalWordOn hn₀ (π i)) = Finset.univ := by ext i; simp [hconst]
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have hsum0 : ((d ! : ℕ) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin d), phi ((matchCountOn hn₀ π : ℝ) / (d : ℝ)) = phi 1 := by
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    simp_rw [h0_all, div_self hd0, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  obtain ⟨pos₁, hmc1⟩ := matchCountOn_twoPoint_one_eq hij hn₁
  have hle_all : ∀ π : Equiv.Perm (Fin d),
      phi 1 ≤ phi ((matchCountOn hn₁ π : ℝ) / (d : ℝ)) := fun π ↦ by
    rw [hmc1 π]; split_ifs
    · have hd0 : (d : ℝ) ≠ 0 := by positivity
      rw [div_self hd0]
    · have hle : ((d - 2 : ℕ) : ℝ) / (d : ℝ) = 1 - 2 / (d : ℝ) := by
        rw [Nat.cast_sub hd]; push_cast; field_simp
      rw [hle]; exact hstrict.le
  obtain ⟨pos₂, hpos₂⟩ : ∃ pos₂ : Fin d, pos₂ ≠ pos₁ := by
    have : 1 < d := by omega
    refine ⟨⟨if pos₁.1 = 0 then 1 else 0, by split_ifs <;> omega⟩, fun h ↦ ?_⟩
    have := congrArg Fin.val h; dsimp only at this; split_ifs at this <;> omega
  let π₀ : Equiv.Perm (Fin d) := Equiv.swap pos₁ pos₂
  have hπ₀ : π₀ pos₁ ≠ pos₁ := by simpa [π₀] using hpos₂
  have hstrict_π₀ : phi 1 < phi ((matchCountOn hn₁ π₀ : ℝ) / (d : ℝ)) := by
    rw [hmc1 π₀, ite_eq_right hπ₀]
    have hle : ((d - 2 : ℕ) : ℝ) / (d : ℝ) = 1 - 2 / (d : ℝ) := by
      rw [Nat.cast_sub hd]; push_cast; field_simp
    rwa [hle]
  have hlt_sum : ∑ _π : Equiv.Perm (Fin d), phi 1 <
      ∑ π : Equiv.Perm (Fin d), phi ((matchCountOn hn₁ π : ℝ) / (d : ℝ)) :=
    Finset.sum_lt_sum (fun π _ ↦ hle_all π) ⟨π₀, Finset.mem_univ _, hstrict_π₀⟩
  have hmul : ((d ! : ℕ) : ℝ)⁻¹ * ∑ _π : Equiv.Perm (Fin d), phi 1 = phi 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  rw [hsum0, ← hmul]
  exact mul_lt_mul_of_pos_left hlt_sum (by positivity)

end MainTheorem

end Papers.arxiv_2609_31979
