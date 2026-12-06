module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirban Banerjee and Abisek Dewan,
   "An Eventown Result for Multisets", arXiv:2610.21636 (v1),
   https://arxiv.org/abs/2610.21636. Original paper copyright (c) 2026 Anirban Banerjee and
   Abisek Dewan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21636.Reduction

import Papers.arxiv_2610_21636.CountingAllowed

/-!
# Maximum Size and Extremal Characterization of Multiset Eventown Families

This module completes the determination of the maximum size $E_m(n)$ of an $m$-bounded multiset
Eventown family on $[n]$ for all $m$ and $n$, together with the backward-induction rigidity proof
characterizing all extremal families for odd $m = 2q + 1 \ge 3$, the exact count of coordinate-
permutation equivalence classes of extremal families, and direct formulations on genuine
`Multiset (Fin n)` families for Anirban Banerjee and Abisek Dewan, *An Eventown Result for
Multisets* (`arXiv:2610.21636v1`).

## Main declarations

- **Exact maximum size for odd and general multiplicity bounds**:
  - `IsMultisetEventown.card_le_odd`, `multisetEventownMax_odd`, `multisetEventownMax_odd_of_even`,
    `multisetEventownMax_odd_of_odd`: $E_{2q+1}(n) = (q + 1)^{n - 2k} ((q + 1)^2 + 1)^k$ with
    $k = \lfloor n / 2 \rfloor$.
  - `multisetEventownMax_eq`, `multisetEventownMax_one`: unified piecewise formula for $E_m(n)$
    across all $m, n$ and classical $m = 1$ specialization $E_1(n) = 2^{\lfloor n / 2 \rfloor}$.
- **Backward-induction rigidity and odd extremal characterization**:
  - `eq_of_oddCoordStep_eq_permuteCoords_oddExtremalFamily`, `oddCoordIter_eq_full_of_card_eq`,
    `oddCoordIter_full_eq_self_of_card_eq`: single-step and $n$-step backward rigidity showing
    every coordinate transformation leaves an extremal $(2q + 1)$-bounded Eventown family unchanged
    when $q \ge 1$.
  - `eq_permuteCoords_oddExtremalFamily_of_card_eq`, `isMultisetEventown_and_card_eq_odd_iff`,
    `isMultisetEventown_and_card_eq_odd_iff'`: full characterization of extremal $(2q + 1)$-bounded
    Eventown families for $q \ge 1$ as coordinate permutations of
    $\mathcal{A}^t \times \mathcal{B}^{k - t} \times V_e^{n - 2k}$.
  - `ExtremalEventownSetoid`, `extremalEventownQuotientOddEquiv`,
    `natCard_quotient_extremalEventown_odd`, `natCard_quotient_extremalEventown_even`: exact count
    of extremal Eventown families up to coordinate permutation ($\lfloor n / 2 \rfloor + 1$ for odd
    $m \ge 3$ and $1$ for even $m$).
- **Genuine `Multiset (Fin n)` formulations and concrete benchmarks**:
  - `evenExtremalMultisets`, `oddExtremalMultisets`, `permuteMultisets`,
    `IsEventownFamily.card_le_even`, `IsEventownFamily.card_le_odd`,
    `isEventownFamily_and_card_eq_even_iff`, `isEventownFamily_and_card_eq_odd_iff`,
    `exists_perm_oddExtremalMultisets_eq_iff`.
  - `multisetEventownMax_three_four`, `multisetEventownMax_three_three`,
    `multisetEventownMax_four_three`, `exists_three_nonisomorphic_extremal_three_four`.

## Source correspondence

- `main.tex`, Abstract (lines 105–118): `ExtremalEventownSetoid`,
  `natCard_quotient_extremalEventown_odd`, `natCard_quotient_extremalEventown_even`.
- `main.tex`, §1.2 Theorem 1 & §2 Case II (lines 173–187, 452–504):
  `IsMultisetEventown.card_le_odd`, `multisetEventownMax_odd`, `multisetEventownMax_odd_of_even`,
  `multisetEventownMax_odd_of_odd`, `multisetEventownMax_eq`, `multisetEventownMax_one`,
  `IsEventownFamily.card_le_even`, `IsEventownFamily.card_le_odd`.
- `main.tex`, §1.2 & §3.1 (lines 189–190, 524–546):
  `isEventownFamily_and_card_eq_even_iff`.
- `main.tex`, §1.2 & §3.2 (lines 190–197, 548–688):
  `eq_of_oddCoordStep_eq_permuteCoords_oddExtremalFamily`, `oddCoordIter_eq_full_of_card_eq`,
  `oddCoordIter_full_eq_self_of_card_eq`, `eq_permuteCoords_oddExtremalFamily_of_card_eq`,
  `isMultisetEventown_and_card_eq_odd_iff`, `isMultisetEventown_and_card_eq_odd_iff'`,
  `isEventownFamily_and_card_eq_odd_iff`, `exists_perm_oddExtremalMultisets_eq_iff`.
-/

public section

namespace Papers.arxiv_2610_21636

open scoped Finset

/-! ### Exact maximum size of multiset Eventown families -/

section OddAndUnifiedMax

/-- Every `(2 * q + 1)`-bounded multiset Eventown family on `Fin n` has cardinality at most
`(q + 1) ^ (n - 2 * (n / 2)) * ((q + 1) ^ 2 + 1) ^ (n / 2)`. -/
theorem IsMultisetEventown.card_le_odd {q n : ℕ} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q + 1) ℱ) :
    #ℱ ≤ (q + 1) ^ (n - 2 * (n / 2)) * ((q + 1) ^ 2 + 1) ^ (n / 2) :=
  (card_le_card_oddCoordIter hℱ n).trans
    (card_le_of_isMultisetEventown_allowed' (isMultisetEventown_oddCoordIter hℱ n)
      (forall_allowed_oddCoordIter_full q ℱ))

/-- Exact maximum cardinality `multisetEventownMax (2 * q + 1) n` of a `(2 * q + 1)`-bounded
multiset Eventown family on `Fin n`. -/
theorem multisetEventownMax_odd (q n : ℕ) :
    multisetEventownMax (2 * q + 1) n =
      (q + 1) ^ (n - 2 * (n / 2)) * ((q + 1) ^ 2 + 1) ^ (n / 2) := by
  refine le_antisymm ?_ (le_multisetEventownMax_odd q n)
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isMultisetEventown_card_eq_multisetEventownMax (2 * q + 1) n
  exact hcard ▸ hℱ.card_le_odd

/-- For even `n`, the maximum size of a `(2 * q + 1)`-bounded multiset Eventown family on `Fin n` is
`((q + 1) ^ 2 + 1) ^ (n / 2)`. -/
theorem multisetEventownMax_odd_of_even (q : ℕ) {n : ℕ} (hn : Even n) :
    multisetEventownMax (2 * q + 1) n = ((q + 1) ^ 2 + 1) ^ (n / 2) := by
  rw [multisetEventownMax_odd]; obtain ⟨k, rfl⟩ := hn
  rw [show k + k - 2 * ((k + k) / 2) = 0 by omega, pow_zero, one_mul]

/-- For odd `n`, the maximum size of a `(2 * q + 1)`-bounded multiset Eventown family on `Fin n` is
`(q + 1) * ((q + 1) ^ 2 + 1) ^ ((n - 1) / 2)`. -/
theorem multisetEventownMax_odd_of_odd (q : ℕ) {n : ℕ} (hn : Odd n) :
    multisetEventownMax (2 * q + 1) n = (q + 1) * ((q + 1) ^ 2 + 1) ^ ((n - 1) / 2) := by
  rw [multisetEventownMax_odd]; obtain ⟨k, rfl⟩ := hn
  rw [show 2 * k + 1 - 2 * ((2 * k + 1) / 2) = 1 by omega, pow_one,
    show (2 * k + 1) / 2 = (2 * k + 1 - 1) / 2 by omega]

/-- Unified piecewise formula for the maximum size `multisetEventownMax m n` of an `m`-bounded
multiset Eventown family on `Fin n` across all `m, n : ℕ`. -/
theorem multisetEventownMax_eq (m n : ℕ) :
    multisetEventownMax m n =
      if m % 2 = 0 then (m / 2 + 1) ^ n
      else if n % 2 = 0 then ((m / 2 + 1) ^ 2 + 1) ^ (n / 2)
      else (m / 2 + 1) * ((m / 2 + 1) ^ 2 + 1) ^ ((n - 1) / 2) := by
  split_ifs with hm hn
  · conv_lhs => rw [show m = 2 * (m / 2) by omega]
    exact multisetEventownMax_even (m / 2) n
  · conv_lhs => rw [show m = 2 * (m / 2) + 1 by omega]
    exact multisetEventownMax_odd_of_even (m / 2) (Nat.even_iff.mpr hn)
  · conv_lhs => rw [show m = 2 * (m / 2) + 1 by omega]
    exact multisetEventownMax_odd_of_odd (m / 2) (Nat.odd_iff.mpr (by omega))

/-- Specialization to `m = 1`, recovering the classical Eventown bound
`multisetEventownMax 1 n = 2 ^ (n / 2)`. -/
theorem multisetEventownMax_one (n : ℕ) : multisetEventownMax 1 n = 2 ^ (n / 2) := by
  simpa using multisetEventownMax_odd 0 n

end OddAndUnifiedMax

/-! ### Base-tuple transport under coordinate permutations and extremal slice ratios -/

section BaseTupleTransport

private def transportBase {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n)
    (u : Fin (n - 1) → ℕ) : Fin (n - 1) → ℕ :=
  removeCoord (σ j) (insertCoord j 0 u ∘ σ.symm)
private lemma insertCoord_transportBase {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) (s : ℕ)
    (u : Fin (n - 1) → ℕ) :
    insertCoord (σ j) s (transportBase σ j u) = insertCoord j s u ∘ σ.symm := by
  have hrem : transportBase σ j u = removeCoord (σ j) (insertCoord j s u ∘ σ.symm) := by
    ext k; rw [transportBase, removeCoord_apply, removeCoord_apply]; split_ifs with hk
    · have hne : σ.symm ⟨k.val, by omega⟩ ≠ j := fun h ↦ by
        have hv : k.val = (σ j).val :=
          congrArg Fin.val ((σ.apply_symm_apply _).symm.trans (congrArg σ h))
        omega
      dsimp only [Function.comp_apply]; rw [insertCoord_ne hne, insertCoord_ne hne]
    · have hne : σ.symm ⟨k.val + 1, by omega⟩ ≠ j := fun h ↦ by
        have hv : k.val + 1 = (σ j).val :=
          congrArg Fin.val ((σ.apply_symm_apply _).symm.trans (congrArg σ h))
        omega
      dsimp only [Function.comp_apply]; rw [insertCoord_ne hne, insertCoord_ne hne]
  rw [hrem]; simpa using insertCoord_removeCoord (σ j) (insertCoord j s u ∘ σ.symm)
private lemma transportBase_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n)
    (u : Fin (n - 1) → ℕ) :
    transportBase σ.symm (σ j) (transportBase σ j u) = u := by
  have h := insertCoord_transportBase σ.symm (σ j) 0 (transportBase σ j u)
  rw [σ.symm_apply_apply, insertCoord_transportBase,
    show (insertCoord j 0 u ∘ σ.symm) ∘ σ.symm.symm = insertCoord j 0 u by ext i; simp] at h
  exact (insertCoord_inj.mp h).2
private lemma transportBase_le {m n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n)
    {u : Fin (n - 1) → ℕ} (hu : ∀ k, u k ≤ m) :
    ∀ k, transportBase σ j u k ≤ m := by
  have hbnd : insertCoord j 0 u ∈ boundedMultisetVecs m n :=
    insertCoord_mem_boundedMultisetVecs_iff.mpr ⟨Nat.zero_le m, mem_boundedMultisetVecs.mpr hu⟩
  have hcomp : insertCoord j 0 u ∘ σ.symm ∈ boundedMultisetVecs m n :=
    mem_boundedMultisetVecs.mpr fun i ↦ mem_boundedMultisetVecs.mp hbnd (σ.symm i)
  rw [← insertCoord_transportBase] at hcomp
  exact mem_boundedMultisetVecs.mp (insertCoord_mem_boundedMultisetVecs_iff.mp hcomp).2
private lemma card_bij_transportBase {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n)
    {T₁ T₂ : Finset (Fin (n - 1) → ℕ)}
    (hfwd : ∀ u ∈ T₁, transportBase σ j u ∈ T₂)
    (hbwd : ∀ v ∈ T₂, transportBase σ.symm (σ j) v ∈ T₁) : #T₁ = #T₂ :=
  Finset.card_bij (fun u _ ↦ transportBase σ j u) hfwd
    (fun u₁ _ u₂ _ h ↦ by
      rw [← transportBase_symm_apply σ j u₁, ← transportBase_symm_apply σ j u₂, h])
    (fun v hv ↦ ⟨transportBase σ.symm (σ j) v, hbwd v hv, by
      simpa using transportBase_symm_apply σ.symm (σ j) v⟩)
private lemma card_evenBaseTuples_permuteCoords {m n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n)
    (ℋ : Finset (Fin n → ℕ)) :
    #(evenBaseTuples m j (permuteCoords σ ℋ)) = #(evenBaseTuples m (σ j) ℋ) :=
  card_bij_transportBase σ j
    (fun u hu ↦ let ⟨hub, s, hs⟩ := mem_evenBaseTuples.mp hu
      mem_evenBaseTuples.mpr ⟨transportBase_le σ j hub, ⟨s, by
        rwa [mem_evenExts, insertCoord_transportBase, ← mem_permuteCoords, ← mem_evenExts]⟩⟩)
    (fun v hv ↦ let ⟨hvb, s, hs⟩ := mem_evenBaseTuples.mp hv
      have htr : transportBase σ j (transportBase σ.symm (σ j) v) = v := by
        simpa using transportBase_symm_apply σ.symm (σ j) v
      mem_evenBaseTuples.mpr ⟨transportBase_le σ.symm (σ j) hvb, ⟨s, by
        rw [mem_evenExts, mem_permuteCoords, ← insertCoord_transportBase, htr, ← mem_evenExts]
        exact hs⟩⟩)
private lemma card_oddBaseTuples_permuteCoords {m n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n)
    (ℋ : Finset (Fin n → ℕ)) :
    #(oddBaseTuples m j (permuteCoords σ ℋ)) = #(oddBaseTuples m (σ j) ℋ) :=
  card_bij_transportBase σ j
    (fun u hu ↦ let ⟨hub, s, hs⟩ := mem_oddBaseTuples.mp hu
      mem_oddBaseTuples.mpr ⟨transportBase_le σ j hub, ⟨s, by
        rwa [mem_oddExts, insertCoord_transportBase, ← mem_permuteCoords, ← mem_oddExts]⟩⟩)
    (fun v hv ↦ let ⟨hvb, s, hs⟩ := mem_oddBaseTuples.mp hv
      have htr : transportBase σ j (transportBase σ.symm (σ j) v) = v := by
        simpa using transportBase_symm_apply σ.symm (σ j) v
      mem_oddBaseTuples.mpr ⟨transportBase_le σ.symm (σ j) hvb, ⟨s, by
        rw [mem_oddExts, mem_permuteCoords, ← insertCoord_transportBase, htr, ← mem_oddExts]
        exact hs⟩⟩)

private def partnerCoord {n : ℕ} (i : Fin n) (hi : i.val < 2 * (n / 2)) : Fin n :=
  if i.val % 2 = 0 then ⟨2 * (i.val / 2) + 1, by omega⟩ else ⟨2 * (i.val / 2), by omega⟩
private lemma partnerCoord_props {n : ℕ} (i : Fin n) (hi : i.val < 2 * (n / 2)) :
    (partnerCoord i hi).val / 2 = i.val / 2 ∧
    (partnerCoord i hi).val < 2 * (n / 2) ∧
    partnerCoord i hi ≠ i := by
  unfold partnerCoord; split_ifs with hm <;>
    (refine ⟨by dsimp; omega, by dsimp; omega, fun h ↦ ?_⟩;
     have hv := congrArg Fin.val h; dsimp at hv; omega)
private lemma partnerCoord_ne {n : ℕ} (i : Fin n) (hi : i.val < 2 * (n / 2)) :
    partnerCoord i hi ≠ i := (partnerCoord_props i hi).2.2
private lemma pair_mem_iff_partnerCoord {n : ℕ} {i : Fin n} (hi : i.val < 2 * (n / 2))
    {S : Finset (ℕ × ℕ)} (hsym : ∀ a b : ℕ, (a, b) ∈ S ↔ (b, a) ∈ S) (x : Fin n → ℕ) :
    (x ⟨2 * (i.val / 2), by omega⟩, x ⟨2 * (i.val / 2) + 1, by omega⟩) ∈ S ↔
      (x i, x (partnerCoord i hi)) ∈ S := by
  unfold partnerCoord; split_ifs with hm
  · rw [show (⟨2 * (i.val / 2), by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)]
  · rw [show (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega), hsym]
private lemma pairFamilyA_symm (q a b : ℕ) :
    (a, b) ∈ pairFamilyA q ↔ (b, a) ∈ pairFamilyA q := by simp [and_comm]
private lemma pairFamilyB_symm (q a b : ℕ) :
    (a, b) ∈ pairFamilyB q ↔ (b, a) ∈ pairFamilyB q := by simp [and_comm]
private lemma fin_ne_of_div_two_ne {n : ℕ} (a b : Fin n) (h : a.val / 2 ≠ b.val / 2) : a ≠ b :=
  fun heq ↦ h (congrArg (· / 2) (congrArg Fin.val heq))

private lemma mem_oddExtremalFamily_update_pair {q n t : ℕ} {i : Fin n}
    (hi : i.val < 2 * (n / 2)) {x : Fin n → ℕ} (hx : x ∈ oddExtremalFamily q n t)
    {a b : ℕ} (hab : if i.val / 2 < t then (a, b) ∈ pairFamilyA q else (a, b) ∈ pairFamilyB q) :
    Function.update (Function.update x i a) (partnerCoord i hi) b ∈ oddExtremalFamily q n t := by
  obtain ⟨hdiv, hlt_n, hne⟩ := partnerCoord_props i hi
  have hyi : Function.update (Function.update x i a) (partnerCoord i hi) b i = a := by
    simp [hne.symm]
  have hyi' :
      Function.update (Function.update x i a) (partnerCoord i hi) b (partnerCoord i hi) = b := by
    simp
  obtain ⟨hxp, hxr⟩ := mem_oddExtremalFamily.mp hx
  refine mem_oddExtremalFamily.mpr ⟨fun p ↦ ?_, fun k hk ↦ ?_⟩
  · by_cases hp : p.val = i.val / 2
    · rw [show (⟨2 * p.val, by omega⟩ : Fin n) = ⟨2 * (i.val / 2), by omega⟩ from
          Fin.ext (by dsimp; omega),
        show (⟨2 * p.val + 1, by omega⟩ : Fin n) = ⟨2 * (i.val / 2) + 1, by omega⟩ from
          Fin.ext (by dsimp; omega)]
      by_cases hpt : p.val < t
      · have hit : i.val / 2 < t := hp ▸ hpt
        simp only [hpt, hit, ↓reduceIte] at hab ⊢
        rwa [pair_mem_iff_partnerCoord hi (pairFamilyA_symm q), hyi, hyi']
      · have hit : ¬ i.val / 2 < t := hp ▸ hpt
        simp only [hpt, hit, ↓reduceIte] at hab ⊢
        rwa [pair_mem_iff_partnerCoord hi (pairFamilyB_symm q), hyi, hyi']
    · have hy0 : Function.update (Function.update x i a) (partnerCoord i hi) b
          ⟨2 * p.val, by omega⟩ = x ⟨2 * p.val, by omega⟩ := by
        simp [fin_ne_of_div_two_ne ⟨2 * p.val, by omega⟩ (partnerCoord i hi) (by dsimp; omega),
          fin_ne_of_div_two_ne ⟨2 * p.val, by omega⟩ i (by dsimp; omega)]
      have hy1 : Function.update (Function.update x i a) (partnerCoord i hi) b
          ⟨2 * p.val + 1, by omega⟩ = x ⟨2 * p.val + 1, by omega⟩ := by
        simp [fin_ne_of_div_two_ne ⟨2 * p.val + 1, by omega⟩ (partnerCoord i hi) (by dsimp; omega),
          fin_ne_of_div_two_ne ⟨2 * p.val + 1, by omega⟩ i (by dsimp; omega)]
      rw [hy0, hy1]; exact hxp p
  · have hyk : Function.update (Function.update x i a) (partnerCoord i hi) b k = x k := by
      simp [show k ≠ partnerCoord i hi from fun h ↦ by have := congrArg Fin.val h; omega,
        show k ≠ i from fun h ↦ by have := congrArg Fin.val h; omega]
    rw [hyk]; exact hxr k hk

private lemma zero_mem_oddExtremalFamily (q n t : ℕ) :
    (0 : Fin n → ℕ) ∈ oddExtremalFamily q n t := by
  rw [mem_oddExtremalFamily]
  refine ⟨fun _ ↦ ?_, fun _ _ ↦ mem_evenMults.mpr ⟨Nat.zero_le _, Even.zero⟩⟩
  split_ifs <;> simp

private lemma update_update_insertCoord {n : ℕ} (i i' : Fin n) (s₁ s₂ b : ℕ)
    (w : Fin (n - 1) → ℕ) :
    Function.update (Function.update (insertCoord i s₁ w) i s₂) i' b =
      Function.update (insertCoord i s₂ w) i' b := by
  ext k; by_cases hk' : k = i'
  · subst hk'; simp
  · by_cases hki : k = i
    · subst hki; simp [hk']
    · simp [hk', hki, insertCoord_ne hki]

private lemma card_baseTuples_pair_bij {n : ℕ} {i i' : Fin n} (hne : i' ≠ i)
    {ℋ : Finset (Fin n → ℕ)} {T₀ T₁ : Finset (Fin (n - 1) → ℕ)} {S : Finset ℕ} {c₀ c₁ : ℕ}
    (hT₀_mem : ∀ {x : Fin n → ℕ}, x ∈ ℋ → x i = c₀ → removeCoord i x ∈ T₀)
    (hT₁_mem : ∀ {y : Fin n → ℕ}, y ∈ ℋ → y i = c₁ → removeCoord i y ∈ T₁)
    (hT₀_pin : ∀ u ∈ T₀, insertCoord i c₀ u ∈ ℋ ∧ insertCoord i c₀ u i' = c₀)
    (hT₀_fwd : ∀ u ∈ T₀, ∀ r ∈ S, Function.update (insertCoord i c₁ u) i' r ∈ ℋ)
    (hT₁_bwd : ∀ v ∈ T₁,
      insertCoord i 0 v i' ∈ S ∧ Function.update (insertCoord i c₀ v) i' c₀ ∈ ℋ) :
    #T₁ = #S * #T₀ := by
  rw [← Finset.card_product]; symm
  refine Finset.card_bij
    (fun (ru : ℕ × (Fin (n - 1) → ℕ)) _ ↦
      removeCoord i (Function.update (insertCoord i c₁ ru.2) i' ru.1))
    (fun ⟨r, u⟩ hru ↦ ?_) (fun ⟨r₁, u₁⟩ hru₁ ⟨r₂, u₂⟩ hru₂ heq ↦ ?_) (fun v hv ↦ ?_)
  · obtain ⟨hr, hu⟩ := Finset.mem_product.mp hru
    exact hT₁_mem (hT₀_fwd u hu r hr) (by simp [hne.symm])
  · obtain ⟨_, hu₁⟩ := Finset.mem_product.mp hru₁
    obtain ⟨_, hu₂⟩ := Finset.mem_product.mp hru₂
    have hins : ∀ (r : ℕ) (u : Fin (n - 1) → ℕ),
        insertCoord i c₁ (removeCoord i (Function.update (insertCoord i c₁ u) i' r)) =
          Function.update (insertCoord i c₁ u) i' r := fun r u ↦ by
      have hi1 : (Function.update (insertCoord i c₁ u) i' r) i = c₁ := by simp [hne.symm]
      simpa [hi1] using insertCoord_removeCoord i (Function.update (insertCoord i c₁ u) i' r)
    have hfun : Function.update (insertCoord i c₁ u₁) i' r₁ =
        Function.update (insertCoord i c₁ u₂) i' r₂ := by
      dsimp only at heq; rw [← hins r₁ u₁, ← hins r₂ u₂, heq]
    have hr_eq : r₁ = r₂ := by simpa using congrFun hfun i'
    have hu_eq : insertCoord i c₀ u₁ = insertCoord i c₀ u₂ := by
      ext k; by_cases hki : k = i
      · subst hki; simp
      · by_cases hk' : k = i'
        · subst hk'; rw [(hT₀_pin u₁ hu₁).2, (hT₀_pin u₂ hu₂).2]
        · have hk := congrFun hfun k
          simp only [Function.update_of_ne hk'] at hk
          rw [insertCoord_ne hki, insertCoord_ne hki] at hk ⊢; exact hk
    exact Prod.ext hr_eq (insertCoord_inj.mp hu_eq).2
  · obtain ⟨hr_mem, hx'_mem⟩ := hT₁_bwd v hv
    let r := insertCoord i 0 v i'
    let x' := Function.update (insertCoord i c₀ v) i' c₀
    have hx'_i : x' i = c₀ := by simp [x', hne.symm]
    let u := removeCoord i x'
    refine ⟨(r, u), Finset.mem_product.mpr ⟨hr_mem, hT₀_mem hx'_mem hx'_i⟩, ?_⟩
    have hu0 : insertCoord i c₀ u = x' := by simpa [hx'_i] using insertCoord_removeCoord i x'
    have hrestore : Function.update (insertCoord i c₁ u) i' r = insertCoord i c₁ v := by
      ext k; by_cases hk' : k = i'
      · subst hk'; simp [r, insertCoord_ne hne]
      · by_cases hki : k = i
        · subst hki; simp [hk']
        · simp only [Function.update_of_ne hk']
          rw [insertCoord_ne hki, ← insertCoord_ne hki c₀ u, hu0]
          simp [x', hk', insertCoord_ne hki]
    dsimp only; rw [hrestore, removeCoord_insertCoord]

private lemma card_oddBaseTuples_eq_mul_of_lt {q n t : ℕ} (ht : t ≤ n / 2) {i : Fin n}
    (hi : i.val < 2 * t) :
    #(oddBaseTuples (2 * q + 1) i (oddExtremalFamily q n t)) =
      (q + 1) * #(evenBaseTuples (2 * q + 1) i (oddExtremalFamily q n t)) := by
  have hi_n : i.val < 2 * (n / 2) := by omega
  have hit : i.val / 2 < t := by omega
  let i' := partnerCoord i hi_n
  have hne : i' ≠ i := partnerCoord_ne i hi_n
  let ℋ := oddExtremalFamily q n t
  have hbnd : ∀ x ∈ ℋ, ∀ k, x k ≤ 2 * q + 1 :=
    (isMultisetEventown_iff.mp (isMultisetEventown_oddExtremalFamily ht)).1
  have hTe_zero : ∀ u ∈ evenBaseTuples (2 * q + 1) i ℋ,
      insertCoord i 0 u ∈ ℋ ∧ insertCoord i 0 u i' = 0 := fun u hu ↦ by
    obtain ⟨_, s, hs⟩ := mem_evenBaseTuples.mp hu; obtain ⟨_, hz, hse⟩ := mem_evenExts.mp hs
    have hp := (mem_oddExtremalFamily.mp hz).1 ⟨i.val / 2, by omega⟩
    dsimp at hp; simp only [hit, ↓reduceIte] at hp
    rw [pair_mem_iff_partnerCoord hi_n (pairFamilyA_symm q), insertCoord_self] at hp
    rcases mem_pairFamilyA.mp hp with hp0 | ⟨hso, _⟩
    · have hs0 : s = 0 := congrArg Prod.fst hp0; subst hs0; exact ⟨hz, congrArg Prod.snd hp0⟩
    · exact absurd (mem_oddMults.mp hso).2 (Nat.not_odd_iff_even.mpr hse)
  rw [← card_oddMults q]
  refine card_baseTuples_pair_bij hne (c₀ := 0) (c₁ := 1)
    (fun {x} hx hxi ↦ mem_evenBaseTuples.mpr ⟨fun k ↦ by
      rw [removeCoord_apply]; split_ifs <;> exact hbnd x hx _,
      ⟨0, mem_evenExts.mpr ⟨Nat.zero_le _, by rwa [← hxi, insertCoord_removeCoord], Even.zero⟩⟩⟩)
    (fun {y} hy hyi ↦ mem_oddBaseTuples.mpr ⟨fun k ↦ by
      rw [removeCoord_apply]; split_ifs <;> exact hbnd y hy _,
      ⟨1, mem_oddExts.mpr ⟨by omega, by rwa [← hyi, insertCoord_removeCoord], odd_one⟩⟩⟩)
    hTe_zero (fun u hu r hr ↦ ?_) (fun v hv ↦ ?_)
  · rw [← update_update_insertCoord i i' 0 1 r u]
    exact mem_oddExtremalFamily_update_pair hi_n (hTe_zero u hu).1 (by
      simp only [hit, ↓reduceIte]
      exact mem_pairFamilyA.mpr (Or.inr ⟨mem_oddMults.mpr ⟨by omega, odd_one⟩, hr⟩))
  · obtain ⟨_, s, hs⟩ := mem_oddBaseTuples.mp hv; obtain ⟨_, hz, hso⟩ := mem_oddExts.mp hs
    have hp := (mem_oddExtremalFamily.mp hz).1 ⟨i.val / 2, by omega⟩
    dsimp at hp; simp only [hit, ↓reduceIte] at hp
    rw [pair_mem_iff_partnerCoord hi_n (pairFamilyA_symm q), insertCoord_self] at hp
    refine ⟨?_, ?_⟩
    · rw [insertCoord_ne hne, ← insertCoord_ne hne s v]
      rcases mem_pairFamilyA.mp hp with hp0 | ⟨_, hro⟩
      · have hs0 : s = 0 := congrArg Prod.fst hp0; exact absurd (hs0 ▸ hso) (by simp)
      · exact hro
    · rw [← update_update_insertCoord i i' s 0 0 v]
      exact mem_oddExtremalFamily_update_pair hi_n hz (by simp [hit])

private lemma card_evenBaseTuples_eq_mul_of_ge_lt {q n t : ℕ} (ht : t ≤ n / 2) {i : Fin n}
    (hge : 2 * t ≤ i.val) (hi : i.val < 2 * (n / 2)) :
    #(evenBaseTuples (2 * q + 1) i (oddExtremalFamily q n t)) =
      (q + 1) * #(oddBaseTuples (2 * q + 1) i (oddExtremalFamily q n t)) := by
  have hit : ¬ i.val / 2 < t := by omega
  let i' := partnerCoord i hi
  have hne : i' ≠ i := partnerCoord_ne i hi
  let ℋ := oddExtremalFamily q n t
  have hbnd : ∀ x ∈ ℋ, ∀ k, x k ≤ 2 * q + 1 :=
    (isMultisetEventown_iff.mp (isMultisetEventown_oddExtremalFamily ht)).1
  have hTo_max : ∀ v ∈ oddBaseTuples (2 * q + 1) i ℋ,
      insertCoord i (2 * q + 1) v ∈ ℋ ∧ insertCoord i (2 * q + 1) v i' = 2 * q + 1 := fun v hv ↦ by
    obtain ⟨_, s, hs⟩ := mem_oddBaseTuples.mp hv; obtain ⟨_, hz, hso⟩ := mem_oddExts.mp hs
    have hp := (mem_oddExtremalFamily.mp hz).1 ⟨i.val / 2, by omega⟩
    dsimp at hp; simp only [hit, ↓reduceIte] at hp
    rw [pair_mem_iff_partnerCoord hi (pairFamilyB_symm q), insertCoord_self] at hp
    rcases mem_pairFamilyB.mp hp with hp_max | ⟨hse, _⟩
    · have hs_eq : s = 2 * q + 1 := congrArg Prod.fst hp_max
      subst hs_eq; exact ⟨hz, congrArg Prod.snd hp_max⟩
    · exact absurd hso (Nat.not_odd_iff_even.mpr (mem_evenMults.mp hse).2)
  rw [← card_evenMults q]
  refine card_baseTuples_pair_bij hne (c₀ := 2 * q + 1) (c₁ := 0)
    (fun {x} hx hxi ↦ mem_oddBaseTuples.mpr ⟨fun k ↦ by
      rw [removeCoord_apply]; split_ifs <;> exact hbnd x hx _,
      ⟨2 * q + 1, mem_oddExts.mpr ⟨le_rfl, by rwa [← hxi, insertCoord_removeCoord], ⟨q, rfl⟩⟩⟩⟩)
    (fun {y} hy hyi ↦ mem_evenBaseTuples.mpr ⟨fun k ↦ by
      rw [removeCoord_apply]; split_ifs <;> exact hbnd y hy _,
      ⟨0, mem_evenExts.mpr ⟨Nat.zero_le _, by rwa [← hyi, insertCoord_removeCoord], Even.zero⟩⟩⟩)
    hTo_max (fun v hv r hr ↦ ?_) (fun u hu ↦ ?_)
  · rw [← update_update_insertCoord i i' (2 * q + 1) 0 r v]
    exact mem_oddExtremalFamily_update_pair hi (hTo_max v hv).1 (by
      simp only [hit, ↓reduceIte]
      exact mem_pairFamilyB.mpr (Or.inr ⟨mem_evenMults.mpr ⟨Nat.zero_le _, Even.zero⟩, hr⟩))
  · obtain ⟨_, s, hs⟩ := mem_evenBaseTuples.mp hu; obtain ⟨_, hz, hse⟩ := mem_evenExts.mp hs
    have hp := (mem_oddExtremalFamily.mp hz).1 ⟨i.val / 2, by omega⟩
    dsimp at hp; simp only [hit, ↓reduceIte] at hp
    rw [pair_mem_iff_partnerCoord hi (pairFamilyB_symm q), insertCoord_self] at hp
    refine ⟨?_, ?_⟩
    · rw [insertCoord_ne hne, ← insertCoord_ne hne s u]
      rcases mem_pairFamilyB.mp hp with hp_max | ⟨_, hre⟩
      · have hs_eq : s = 2 * q + 1 := congrArg Prod.fst hp_max
        rw [hs_eq, Nat.even_iff] at hse; omega
      · exact hre
    · rw [← update_update_insertCoord i i' s (2 * q + 1) (2 * q + 1) u]
      exact mem_oddExtremalFamily_update_pair hi hz (by simp [hit])

end BaseTupleTransport

/-! ### Backward-induction rigidity and odd extremal characterization -/

section OddExtremalCharacterization

private lemma eq_oddCoordStep_of_unpaired {q n : ℕ} {ℱ : Finset (Fin n → ℕ)} {j : Fin n}
    (hℱ : IsMultisetEventown (2 * q + 1) ℱ)
    (hcard : #ℱ = (q + 1) ^ (n - 2 * (n / 2)) * ((q + 1) ^ 2 + 1) ^ (n / 2))
    (hstep_card : #(oddCoordStep q j ℱ) = #ℱ) (hne : (oddCoordStep q j ℱ).Nonempty)
    (heven_all : ∀ y ∈ oddCoordStep q j ℱ, Even (y j)) :
    ℱ = oddCoordStep q j ℱ := by
  let M := (q + 1) ^ (n - 2 * (n / 2)) * ((q + 1) ^ 2 + 1) ^ (n / 2)
  obtain ⟨hstep_prod, hcard_Te⟩ := oddCoordStep_eq_of_forall_even hne heven_all
  let Te := evenBaseTuples (2 * q + 1) j ℱ
  let To := oddBaseTuples (2 * q + 1) j ℱ
  have hM_Te : M = (q + 1) * #Te := by
    change (q + 1) ^ (n - 2 * (n / 2)) * ((q + 1) ^ 2 + 1) ^ (n / 2) = _
    rw [← hcard, ← hstep_card, hcard_Te]
  have hTo_ub : (q + 1) * #To + 1 ≤ M := by
    obtain ⟨hins_ev, hins_card⟩ := isMultisetEventown_insert_zero_oddMults hℱ j
    rw [← hins_card]; exact hins_ev.card_le_odd
  have hTo_lt_Te : #To < #Te := by
    by_contra hge_To; have := Nat.mul_le_mul_left (q + 1) (not_lt.mp hge_To); omega
  have hTo_empty : To = ∅ := by
    by_contra hne_To
    obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne_To
    obtain ⟨hv₀_bnd, hv₀_ne⟩ := mem_oddBaseTuples.mp hv₀
    have hb_pos : 1 ≤ maxOddExts (2 * q + 1) j ℱ :=
      (Nat.succ_le_of_lt (Finset.card_pos.mpr hv₀_ne)).trans
        (card_oddExts_le_maxOddExts j ℱ (mem_boundedMultisetVecs.mpr hv₀_bnd))
    have hslice : #ℱ ≤ maxEvenExts (2 * q + 1) j ℱ * #Te + maxOddExts (2 * q + 1) j ℱ * #To :=
      card_le_maxEvenExts_mul_add_maxOddExts_mul hℱ j
    have hb_strict := Nat.mul_lt_mul_of_pos_left hTo_lt_Te hb_pos
    have hsum_gt : (q + 1) * #Te <
        (maxEvenExts (2 * q + 1) j ℱ + maxOddExts (2 * q + 1) j ℱ) * #Te := calc
      (q + 1) * #Te = M := hM_Te.symm
      _ = #ℱ := hcard.symm
      _ ≤ maxEvenExts (2 * q + 1) j ℱ * #Te + maxOddExts (2 * q + 1) j ℱ * #To := hslice
      _ < maxEvenExts (2 * q + 1) j ℱ * #Te + maxOddExts (2 * q + 1) j ℱ * #Te :=
        Nat.add_lt_add_left hb_strict _
      _ = (maxEvenExts (2 * q + 1) j ℱ + maxOddExts (2 * q + 1) j ℱ) * #Te := (add_mul ..).symm
    have hab_gt : q + 1 < maxEvenExts (2 * q + 1) j ℱ + maxOddExts (2 * q + 1) j ℱ := by
      by_contra hle; exact not_le_of_gt hsum_gt (Nat.mul_le_mul_right #Te (not_lt.mp hle))
    have hab_le := maxEvenExts_add_maxOddExts_le_odd hℱ j
    have hab_eq : maxEvenExts (2 * q + 1) j ℱ + maxOddExts (2 * q + 1) j ℱ = q + 2 := by omega
    obtain ⟨hunion_ev, hunion_card⟩ := isMultisetEventown_union_max_of_sum_eq hℱ j hab_eq
    have hunion_le : (q + 1) * #Te + #To ≤ M := by
      change (q + 1) * #(evenBaseTuples (2 * q + 1) j ℱ) + #(oddBaseTuples (2 * q + 1) j ℱ) ≤ M
      rw [← hunion_card]; exact hunion_ev.card_le_odd
    have hTo_pos : 0 < #To := Finset.card_pos.mpr ⟨v₀, hv₀⟩
    omega
  refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) (by rw [hstep_card])
  have hzbnd := (isMultisetEventown_iff.mp hℱ).1 z hz
  have hw_bnd : ∀ k, removeCoord j z k ≤ 2 * q + 1 := fun k ↦ by
    rw [removeCoord_apply]; split_ifs <;> exact hzbnd _
  rcases Nat.even_or_odd (z j) with hze | hzo
  · have hzj_le : z j ≤ 2 * q := by obtain ⟨_, _⟩ := hze; have := hzbnd j; omega
    have hzj_ext : z j ∈ evenExts (2 * q + 1) j ℱ (removeCoord j z) :=
      mem_evenExts.mpr ⟨hzbnd j, by simpa using hz, hze⟩
    have hw_Te : removeCoord j z ∈ Te := mem_evenBaseTuples.mpr ⟨hw_bnd, ⟨z j, hzj_ext⟩⟩
    rw [hstep_prod]
    exact Finset.mem_image.mpr ⟨(z j, removeCoord j z),
      Finset.mem_product.mpr ⟨mem_evenMults.mpr ⟨hzj_le, hze⟩, hw_Te⟩, by simp⟩
  · exfalso
    have hzj_ext : z j ∈ oddExts (2 * q + 1) j ℱ (removeCoord j z) :=
      mem_oddExts.mpr ⟨hzbnd j, by simpa using hz, hzo⟩
    have hw_To : removeCoord j z ∈ To := mem_oddBaseTuples.mpr ⟨hw_bnd, ⟨z j, hzj_ext⟩⟩
    rw [hTo_empty] at hw_To; exact Finset.notMem_empty _ hw_To

/-- Single-step backward rigidity onto a permuted canonical extremal family: if `1 ≤ q`,
`t ≤ n / 2`, `ℱ` is a `(2 * q + 1)`-bounded Eventown family of maximum cardinality, and
`oddCoordStep q j ℱ = permuteCoords σ (oddExtremalFamily q n t)`, then
`ℱ = permuteCoords σ (oddExtremalFamily q n t)`. -/
theorem eq_of_oddCoordStep_eq_permuteCoords_oddExtremalFamily {q n t : ℕ} (hq : 1 ≤ q)
    (ht : t ≤ n / 2) {σ : Equiv.Perm (Fin n)} {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q + 1) ℱ) {j : Fin n}
    (hcard : #ℱ = (q + 1) ^ (n - 2 * (n / 2)) * ((q + 1) ^ 2 + 1) ^ (n / 2))
    (hstep : oddCoordStep q j ℱ = permuteCoords σ (oddExtremalFamily q n t)) :
    ℱ = permuteCoords σ (oddExtremalFamily q n t) := by
  have hstep_card : #(oddCoordStep q j ℱ) = #ℱ := by
    rw [hstep, card_permuteCoords, card_oddExtremalFamily ht, hcard]
  have h0_mem : (0 : Fin n → ℕ) ∈ oddCoordStep q j ℱ := by rw [hstep, mem_permuteCoords]; simp
  let i₀ := σ j
  by_cases hiA : i₀.val < 2 * t
  · have hi_n : i₀.val < 2 * (n / 2) := by omega
    have hit : i₀.val / 2 < t := by omega
    let x₁ := Function.update (Function.update (0 : Fin n → ℕ) i₀ 1) (partnerCoord i₀ hi_n) 1
    have hx₁ : x₁ ∈ oddExtremalFamily q n t :=
      mem_oddExtremalFamily_update_pair hi_n (zero_mem_oddExtremalFamily q n t) (by
        simp only [hit, ↓reduceIte]
        exact mem_pairFamilyA.mpr (Or.inr ⟨mem_oddMults.mpr ⟨by omega, odd_one⟩,
          mem_oddMults.mpr ⟨by omega, odd_one⟩⟩))
    have hx₁_eq : x₁ i₀ = 1 := by simp [x₁, (partnerCoord_ne i₀ hi_n).symm]
    have h1_step : ∃ y ∈ oddCoordStep q j ℱ, y j = 1 :=
      ⟨x₁ ∘ σ, by rw [hstep, mem_permuteCoords]; convert hx₁; ext k; simp, hx₁_eq⟩
    have hTe_ne : (evenBaseTuples (2 * q + 1) j (oddCoordStep q j ℱ)).Nonempty := by
      refine ⟨0, mem_evenBaseTuples.mpr ⟨fun _ ↦ Nat.zero_le _, ⟨0, mem_evenExts.mpr
        ⟨Nat.zero_le _, ?_, Even.zero⟩⟩⟩⟩
      rwa [show insertCoord j 0 (0 : Fin (n - 1) → ℕ) = 0 by
        ext k; rw [insertCoord_apply]; split_ifs <;> rfl]
    have hratio : #(oddBaseTuples (2 * q + 1) j (oddCoordStep q j ℱ)) =
        (q + 1) * #(evenBaseTuples (2 * q + 1) j (oddCoordStep q j ℱ)) := by
      rw [hstep, card_oddBaseTuples_permuteCoords, card_evenBaseTuples_permuteCoords]
      exact card_oddBaseTuples_eq_mul_of_lt ht hiA
    rw [← hstep]
    exact eq_oddCoordStep_of_pairA hℱ hq hstep_card ⟨0, h0_mem, Even.zero⟩ h1_step hTe_ne hratio
  · by_cases hiB : i₀.val < 2 * (n / 2)
    · have hge : 2 * t ≤ i₀.val := by omega
      have hit : ¬ i₀.val / 2 < t := by omega
      have h2_even : 2 ∈ evenMults q := mem_evenMults.mpr ⟨by omega, even_two⟩
      let x₂ := Function.update (Function.update (0 : Fin n → ℕ) i₀ 2) (partnerCoord i₀ hiB) 2
      have hx₂ : x₂ ∈ oddExtremalFamily q n t :=
        mem_oddExtremalFamily_update_pair hiB (zero_mem_oddExtremalFamily q n t) (by
          simp only [hit, ↓reduceIte]; exact mem_pairFamilyB.mpr (Or.inr ⟨h2_even, h2_even⟩))
      have hx₂_eq : x₂ i₀ = 2 := by simp [x₂, (partnerCoord_ne i₀ hiB).symm]
      have h2_step : ∃ x ∈ oddCoordStep q j ℱ, x j = 2 :=
        ⟨x₂ ∘ σ, by rw [hstep, mem_permuteCoords]; convert hx₂; ext k; simp, hx₂_eq⟩
      let xm := Function.update (Function.update (0 : Fin n → ℕ) i₀ (2 * q + 1))
        (partnerCoord i₀ hiB) (2 * q + 1)
      have hxm_mem : xm ∈ oddExtremalFamily q n t :=
        mem_oddExtremalFamily_update_pair hiB (zero_mem_oddExtremalFamily q n t) (by simp [hit])
      have hxm_eq : xm i₀ = 2 * q + 1 := by simp [xm, (partnerCoord_ne i₀ hiB).symm]
      have hym_mem : xm ∘ σ ∈ oddCoordStep q j ℱ := by
        rw [hstep, mem_permuteCoords]; convert hxm_mem; ext k; simp
      have hodd_step : ∃ y ∈ oddCoordStep q j ℱ, Odd (y j) :=
        ⟨xm ∘ σ, hym_mem, by dsimp; rw [hxm_eq]; exact ⟨q, rfl⟩⟩
      have hTo_ne : (oddBaseTuples (2 * q + 1) j (oddCoordStep q j ℱ)).Nonempty := by
        refine ⟨removeCoord j (xm ∘ σ), mem_oddBaseTuples.mpr ⟨fun k ↦ ?_,
          ⟨2 * q + 1, mem_oddExts.mpr ⟨le_rfl, ?_, ⟨q, rfl⟩⟩⟩⟩⟩
        · rw [removeCoord_apply]
          have hbnd := (isMultisetEventown_iff.mp
            ((isMultisetEventown_oddExtremalFamily ht).permuteCoords σ)).1 (xm ∘ σ)
            (hstep ▸ hym_mem)
          split_ifs <;> exact hbnd _
        · have hj_eq : (xm ∘ σ) j = 2 * q + 1 := hxm_eq
          rwa [← hj_eq, insertCoord_removeCoord]
      have hratio : #(evenBaseTuples (2 * q + 1) j (oddCoordStep q j ℱ)) =
          (q + 1) * #(oddBaseTuples (2 * q + 1) j (oddCoordStep q j ℱ)) := by
        rw [hstep, card_evenBaseTuples_permuteCoords, card_oddBaseTuples_permuteCoords]
        exact card_evenBaseTuples_eq_mul_of_ge_lt ht hge hiB
      rw [← hstep]
      exact eq_oddCoordStep_of_pairB hℱ hq hstep_card h2_step hodd_step hTo_ne hratio
    · rw [← hstep]
      refine eq_oddCoordStep_of_unpaired hℱ hcard hstep_card ⟨0, h0_mem⟩ fun y hy ↦ ?_
      rw [hstep, mem_permuteCoords] at hy
      simpa [i₀] using (mem_evenMults.mp ((mem_oddExtremalFamily.mp hy).2 i₀ (by omega))).2

/-- Backward induction along `oddCoordIter`: for `1 ≤ q`, every intermediate family
`oddCoordIter q k ℱ` (`k ≤ n`) of a maximum-size `(2 * q + 1)`-bounded multiset Eventown family `ℱ`
coincides with the final transformed family `oddCoordIter q n ℱ`. -/
theorem oddCoordIter_eq_full_of_card_eq {q n : ℕ} (hq : 1 ≤ q) {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q + 1) ℱ)
    (hcard : #ℱ = multisetEventownMax (2 * q + 1) n) {k : ℕ} (hk : k ≤ n) :
    oddCoordIter q k ℱ = oddCoordIter q n ℱ := by
  let M := (q + 1) ^ (n - 2 * (n / 2)) * ((q + 1) ^ 2 + 1) ^ (n / 2)
  have hM : #ℱ = M := hcard.trans (multisetEventownMax_odd q n)
  have hiter_card : ∀ m : ℕ, #(oddCoordIter q m ℱ) = M := fun m ↦
    le_antisymm (isMultisetEventown_oddCoordIter hℱ m).card_le_odd
      (hM ▸ card_le_card_oddCoordIter hℱ m)
  obtain ⟨σ, t, ht, hG⟩ : ∃ σ : Equiv.Perm (Fin n), ∃ t ≤ n / 2,
      oddCoordIter q n ℱ = permuteCoords σ (oddExtremalFamily q n t) := by
    refine (eq_permuteCoords_oddExtremalFamily_iff hq
      (isMultisetEventown_oddCoordIter hℱ n) (forall_allowed_oddCoordIter_full q ℱ)).mp ?_
    rw [hiter_card n, add_comm 1 ((q + 1) ^ 2)]
  have hback : ∀ d ≤ n, oddCoordIter q (n - d) ℱ = permuteCoords σ (oddExtremalFamily q n t) := by
    intro d; induction d with
    | zero => intro _; simpa using hG
    | succ d ih =>
      intro hd; have hm : n - (d + 1) < n := by omega
      have hstep : oddCoordStep q ⟨n - (d + 1), hm⟩ (oddCoordIter q (n - (d + 1)) ℱ) =
          permuteCoords σ (oddExtremalFamily q n t) := by
        rw [← oddCoordIter_succ_of_lt q hm, show n - (d + 1) + 1 = n - d by omega, ih (by omega)]
      exact eq_of_oddCoordStep_eq_permuteCoords_oddExtremalFamily hq ht
        (isMultisetEventown_oddCoordIter hℱ (n - (d + 1))) (hiter_card (n - (d + 1))) hstep
  rw [← show n - (n - k) = k by omega, hback (n - k) (by omega), hG]

/-- For `1 ≤ q`, the full `n`-step coordinate transformation `oddCoordIter q n ℱ` leaves any
maximum-size `(2 * q + 1)`-bounded multiset Eventown family `ℱ` unchanged. -/
theorem oddCoordIter_full_eq_self_of_card_eq {q n : ℕ} (hq : 1 ≤ q) {ℱ : Finset (Fin n → ℕ)}
    (hℱ : IsMultisetEventown (2 * q + 1) ℱ)
    (hcard : #ℱ = multisetEventownMax (2 * q + 1) n) :
    oddCoordIter q n ℱ = ℱ :=
  (oddCoordIter_eq_full_of_card_eq hq hℱ hcard (Nat.zero_le n)).symm.trans (oddCoordIter_zero q ℱ)

/-- Every `(2 * q + 1)`-bounded multiset Eventown family on `Fin n` with `1 ≤ q` attaining the
maximum size `(q + 1) ^ (n - 2 * (n / 2)) * ((q + 1) ^ 2 + 1) ^ (n / 2)` is a coordinate
permutation of `oddExtremalFamily q n t` for some `t ≤ n / 2`. -/
theorem eq_permuteCoords_oddExtremalFamily_of_card_eq {q n : ℕ} (hq : 1 ≤ q)
    {ℱ : Finset (Fin n → ℕ)} (hℱ : IsMultisetEventown (2 * q + 1) ℱ)
    (hcard : #ℱ = (q + 1) ^ (n - 2 * (n / 2)) * ((q + 1) ^ 2 + 1) ^ (n / 2)) :
    ∃ σ : Equiv.Perm (Fin n), ∃ t ≤ n / 2, ℱ = permuteCoords σ (oddExtremalFamily q n t) := by
  have hself := oddCoordIter_full_eq_self_of_card_eq hq hℱ
    (hcard.trans (multisetEventownMax_odd q n).symm)
  refine (eq_permuteCoords_oddExtremalFamily_iff hq hℱ ?_).mp ?_
  · rw [← hself]; exact forall_allowed_oddCoordIter_full q ℱ
  · rw [hcard, add_comm 1 ((q + 1) ^ 2)]

/-- Characterization of extremal `(2 * q + 1)`-bounded multiset Eventown families on `Fin n` for
`1 ≤ q`: a family `ℱ` is `(2 * q + 1)`-bounded Eventown of maximum cardinality
`multisetEventownMax (2 * q + 1) n` if and only if `ℱ` is obtained from `oddExtremalFamily q n t`
(`t ≤ n / 2`) by permuting coordinates. -/
theorem isMultisetEventown_and_card_eq_odd_iff {q n : ℕ} (hq : 1 ≤ q)
    {ℱ : Finset (Fin n → ℕ)} :
    (IsMultisetEventown (2 * q + 1) ℱ ∧ #ℱ = multisetEventownMax (2 * q + 1) n) ↔
      ∃ σ : Equiv.Perm (Fin n), ∃ t ≤ n / 2, ℱ = permuteCoords σ (oddExtremalFamily q n t) := by
  refine ⟨fun ⟨hℱ, hcard⟩ ↦ eq_permuteCoords_oddExtremalFamily_of_card_eq hq hℱ
    (hcard.trans (multisetEventownMax_odd q n)), ?_⟩
  rintro ⟨σ, t, ht, rfl⟩
  exact ⟨(isMultisetEventown_oddExtremalFamily ht).permuteCoords σ,
    by rw [card_permuteCoords, card_oddExtremalFamily ht, multisetEventownMax_odd]⟩

/-- Explicit-bound form of `isMultisetEventown_and_card_eq_odd_iff` for `1 ≤ q`. -/
theorem isMultisetEventown_and_card_eq_odd_iff' {q n : ℕ} (hq : 1 ≤ q)
    {ℱ : Finset (Fin n → ℕ)} :
    (IsMultisetEventown (2 * q + 1) ℱ ∧
      #ℱ = (q + 1) ^ (n - 2 * (n / 2)) * ((q + 1) ^ 2 + 1) ^ (n / 2)) ↔
      ∃ σ : Equiv.Perm (Fin n), ∃ t ≤ n / 2, ℱ = permuteCoords σ (oddExtremalFamily q n t) := by
  rw [← multisetEventownMax_odd q n, isMultisetEventown_and_card_eq_odd_iff hq]

end OddExtremalCharacterization

/-! ### Equivalence classes of extremal families under coordinate permutations -/

section ExtremalQuotient

/-- Equivalence relation on extremal `m`-bounded multiset Eventown families on `Fin n` identifying
families related by a coordinate permutation `σ : Equiv.Perm (Fin n)`. -/
def ExtremalEventownSetoid (m n : ℕ) :
    Setoid {ℱ : Finset (Fin n → ℕ) // IsMultisetEventown m ℱ ∧ #ℱ = multisetEventownMax m n} where
  r ℱ₁ ℱ₂ := ∃ σ : Equiv.Perm (Fin n), permuteCoords σ ℱ₁.1 = ℱ₂.1
  iseqv := {
    refl := fun ℱ ↦ ⟨Equiv.refl (Fin n), permuteCoords_refl ℱ.1⟩
    symm := fun ⟨σ, hσ⟩ ↦ ⟨σ.symm, hσ ▸ permuteCoords_symm σ _⟩
    trans := fun ⟨σ, hσ⟩ ⟨τ, hτ⟩ ↦ ⟨σ * τ, by rw [permuteCoords_mul, hσ, hτ]⟩
  }

@[simp, grind =] lemma extremalEventownSetoid_rel_iff {m n : ℕ}
    {ℱ₁ ℱ₂ : {ℱ : Finset (Fin n → ℕ) //
      IsMultisetEventown m ℱ ∧ #ℱ = multisetEventownMax m n}} :
    (ExtremalEventownSetoid m n).r ℱ₁ ℱ₂ ↔
      ∃ σ : Equiv.Perm (Fin n), permuteCoords σ ℱ₁.1 = ℱ₂.1 := by rfl

private def oddExtremalQuotientMap (q n : ℕ) (t : Fin (n / 2 + 1)) :
    Quotient (ExtremalEventownSetoid (2 * q + 1) n) :=
  Quotient.mk (ExtremalEventownSetoid (2 * q + 1) n)
    ⟨oddExtremalFamily q n t.val,
      isMultisetEventown_oddExtremalFamily (Nat.lt_succ_iff.mp t.isLt),
      (card_oddExtremalFamily (Nat.lt_succ_iff.mp t.isLt)).trans (multisetEventownMax_odd q n).symm⟩

private lemma oddExtremalQuotientMap_bijective {q n : ℕ} (hq : 1 ≤ q) :
    Function.Bijective (oddExtremalQuotientMap q n) := by
  refine ⟨fun t₁ t₂ h ↦ ?_, fun cls ↦ ?_⟩
  · unfold oddExtremalQuotientMap at h; have hrel := Quotient.exact h
    exact Fin.ext ((exists_perm_oddExtremalFamily_eq_iff hq
      (Nat.lt_succ_iff.mp t₁.isLt) (Nat.lt_succ_iff.mp t₂.isLt)).mp hrel)
  · refine Quotient.inductionOn cls fun ⟨ℱ, hℱ, hcard⟩ ↦ ?_
    obtain ⟨σ, t, ht, rfl⟩ := (isMultisetEventown_and_card_eq_odd_iff hq).mp ⟨hℱ, hcard⟩
    exact ⟨⟨t, Nat.lt_succ_of_le ht⟩, Quotient.sound ⟨σ, rfl⟩⟩

/-- Canonical bijection between `Fin (n / 2 + 1)` and coordinate-permutation equivalence classes of
extremal `(2 * q + 1)`-bounded multiset Eventown families on `Fin n` for `1 ≤ q`. -/
noncomputable def extremalEventownQuotientOddEquiv {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    Fin (n / 2 + 1) ≃ Quotient (ExtremalEventownSetoid (2 * q + 1) n) :=
  Equiv.ofBijective (oddExtremalQuotientMap q n) (oddExtremalQuotientMap_bijective hq)

/-- For odd `m = 2 * q + 1 ≥ 3` (`1 ≤ q`), there are exactly `n / 2 + 1` extremal multiset Eventown
types on `Fin n` up to coordinate permutation. -/
theorem natCard_quotient_extremalEventown_odd {q n : ℕ} (hq : 1 ≤ q) :
    Nat.card (Quotient (ExtremalEventownSetoid (2 * q + 1) n)) = n / 2 + 1 := by
  rw [← Nat.card_congr (extremalEventownQuotientOddEquiv hq n), Nat.card_fin]

/-- For even `m = 2 * q`, there is a unique extremal multiset Eventown type on `Fin n` up to
coordinate permutation. -/
theorem natCard_quotient_extremalEventown_even (q n : ℕ) :
    Nat.card (Quotient (ExtremalEventownSetoid (2 * q) n)) = 1 := by
  let x₀ : {ℱ : Finset (Fin n → ℕ) //
      IsMultisetEventown (2 * q) ℱ ∧ #ℱ = multisetEventownMax (2 * q) n} :=
    ⟨evenExtremalFamily q n, isMultisetEventown_evenExtremalFamily q n,
      (card_evenExtremalFamily q n).trans (multisetEventownMax_even q n).symm⟩
  have hbij : Function.Bijective
      (fun _ : Unit ↦ Quotient.mk (ExtremalEventownSetoid (2 * q) n) x₀) := by
    refine ⟨fun _ _ _ ↦ rfl, fun cls ↦ Quotient.inductionOn cls fun ⟨ℱ, hℱ, hcard⟩ ↦ ⟨(), ?_⟩⟩
    have heq : ℱ = evenExtremalFamily q n :=
      eq_evenExtremalFamily_of_card_eq hℱ (hcard.trans (multisetEventownMax_even q n))
    exact congrArg (Quotient.mk (ExtremalEventownSetoid (2 * q) n)) (Subtype.ext heq.symm)
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_unique]

end ExtremalQuotient

/-! ### Direct formulations on genuine `Multiset (Fin n)` families -/

section ExtremalMultisets

/-- Extremal `(2 * q)`-bounded Eventown family of multisets on `Fin n`, consisting of all multisets
in which every element has an even multiplicity at most `2 * q`. -/
def evenExtremalMultisets (q n : ℕ) : Finset (Multiset (Fin n)) :=
  (evenExtremalFamily q n).image vecToMultiset
lemma evenExtremalMultisets_def (q n : ℕ) :
    evenExtremalMultisets q n = (evenExtremalFamily q n).image vecToMultiset := by rfl
@[simp, grind =] lemma mem_evenExtremalMultisets {q n : ℕ} {M : Multiset (Fin n)} :
    M ∈ evenExtremalMultisets q n ↔ ∀ i : Fin n, M.count i ≤ 2 * q ∧ Even (M.count i) := by
  rw [evenExtremalMultisets_def, Finset.mem_image]
  refine ⟨fun ⟨x, hx, hM⟩ i ↦ ?_,
    fun h ↦ ⟨multisetToVec M, ?_, vecToMultiset_multisetToVec M⟩⟩
  · subst hM; simpa using mem_evenMults.mp (mem_evenExtremalFamily.mp hx i)
  · exact mem_evenExtremalFamily.mpr fun i ↦ mem_evenMults.mpr (by simpa using h i)
@[simp] lemma card_evenExtremalMultisets (q n : ℕ) :
    #(evenExtremalMultisets q n) = (q + 1) ^ n := by
  rw [evenExtremalMultisets_def, card_image_vecToMultiset, card_evenExtremalFamily]

/-- Canonical extremal `(2 * q + 1)`-bounded Eventown family of multisets on `Fin n` with `t`
coordinate pairs of type `pairFamilyA` and `n / 2 - t` coordinate pairs of type `pairFamilyB`. -/
def oddExtremalMultisets (q n t : ℕ) : Finset (Multiset (Fin n)) :=
  (oddExtremalFamily q n t).image vecToMultiset
lemma oddExtremalMultisets_def (q n t : ℕ) :
    oddExtremalMultisets q n t = (oddExtremalFamily q n t).image vecToMultiset := by rfl
lemma card_oddExtremalMultisets {q n t : ℕ} (ht : t ≤ n / 2) :
    #(oddExtremalMultisets q n t) =
      (q + 1) ^ (n - 2 * (n / 2)) * ((q + 1) ^ 2 + 1) ^ (n / 2) := by
  rw [oddExtremalMultisets_def, card_image_vecToMultiset, card_oddExtremalFamily ht]

/-- Permutes the ground set `Fin n` of a multiset family `ℳ` via `M ↦ M.map σ.symm`, matching
coordinate permutation `x ↦ x ∘ σ` on multiplicity vectors. -/
def permuteMultisets {n : ℕ} (σ : Equiv.Perm (Fin n)) (ℳ : Finset (Multiset (Fin n))) :
    Finset (Multiset (Fin n)) :=
  ℳ.image fun M ↦ M.map σ.symm
lemma permuteMultisets_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (ℳ : Finset (Multiset (Fin n))) :
    permuteMultisets σ ℳ = ℳ.image fun M ↦ M.map σ.symm := by rfl
lemma count_map_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Multiset (Fin n)) (i : Fin n) :
    (M.map σ.symm).count i = M.count (σ i) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, ih]
    by_cases h : a = σ i
    · subst h; simp
    · have h1 : i ≠ σ.symm a := fun hs ↦ h ((σ.apply_symm_apply a).symm.trans (congrArg σ hs.symm))
      simp [h1, Ne.symm h]
@[simp] lemma multisetToVec_map_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Multiset (Fin n)) :
    multisetToVec (M.map σ.symm) = multisetToVec M ∘ σ := by ext i; simp [count_map_symm]
lemma vecToMultiset_comp {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℕ) :
    vecToMultiset (x ∘ σ) = (vecToMultiset x).map σ.symm := by
  apply multisetToVec_injective; simp
@[simp, grind =] lemma mem_permuteMultisets {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {ℳ : Finset (Multiset (Fin n))} {M : Multiset (Fin n)} :
    M ∈ permuteMultisets σ ℳ ↔ M.map σ ∈ ℳ := by
  rw [permuteMultisets_def, Finset.mem_image]
  refine ⟨fun ⟨N, hN, hMN⟩ ↦ ?_, fun hM ↦ ⟨M.map σ, hM, by rw [Multiset.map_map]; simp⟩⟩
  subst hMN; rwa [show (N.map σ.symm).map σ = N by rw [Multiset.map_map]; simp]
@[simp] lemma card_permuteMultisets {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ℳ : Finset (Multiset (Fin n))) : #(permuteMultisets σ ℳ) = #ℳ := by
  rw [permuteMultisets_def]
  refine Finset.card_image_of_injective ℳ fun M₁ M₂ h ↦ ?_
  ext i; simpa [count_map_symm] using congrArg (fun N : Multiset (Fin n) ↦ N.count (σ.symm i)) h
@[simp] lemma permuteMultisets_refl {n : ℕ} (ℳ : Finset (Multiset (Fin n))) :
    permuteMultisets (Equiv.refl (Fin n)) ℳ = ℳ := by ext M; simp
@[simp] lemma permuteMultisets_symm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ℳ : Finset (Multiset (Fin n))) :
    permuteMultisets σ.symm (permuteMultisets σ ℳ) = ℳ := by ext M; simp [Multiset.map_map]
lemma image_vecToMultiset_permuteCoords {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ℱ : Finset (Fin n → ℕ)) :
    (permuteCoords σ ℱ).image vecToMultiset =
      permuteMultisets σ (ℱ.image vecToMultiset) := by
  ext M; simp only [Finset.mem_image, mem_permuteCoords, mem_permuteMultisets]
  refine ⟨fun ⟨x, hx, hM⟩ ↦ ⟨x ∘ σ.symm, hx, ?_⟩, fun ⟨y, hy, hM⟩ ↦ ⟨multisetToVec M, ?_, ?_⟩⟩
  · subst hM; simpa using vecToMultiset_comp σ.symm x
  · have hy_eq : multisetToVec (M.map σ) = y := by simp [← hM]
    have hcomp : multisetToVec M ∘ σ.symm = multisetToVec (M.map σ) := by
      simpa using (multisetToVec_map_symm σ.symm M).symm
    rwa [hcomp, hy_eq]
  · exact vecToMultiset_multisetToVec M
private lemma image_vecToMultiset_image_multisetToVec {n : ℕ} (ℳ : Finset (Multiset (Fin n))) :
    (ℳ.image multisetToVec).image vecToMultiset = ℳ := by
  ext M; simp only [Finset.mem_image]
  exact ⟨fun ⟨_, ⟨N, hN, rfl⟩, hM⟩ ↦ by rw [vecToMultiset_multisetToVec] at hM; exact hM ▸ hN,
    fun hM ↦ ⟨multisetToVec M, ⟨M, hM, rfl⟩, vecToMultiset_multisetToVec M⟩⟩

/-- Every `(2 * q)`-bounded Eventown family of multisets on `Fin n` has cardinality at most
`(q + 1) ^ n`. -/
theorem IsEventownFamily.card_le_even {q n : ℕ} {ℳ : Finset (Multiset (Fin n))}
    (hℳ : IsEventownFamily (2 * q) ℳ) : #ℳ ≤ (q + 1) ^ n := by
  rw [← card_image_multisetToVec ℳ]
  exact (isMultisetEventown_image_multisetToVec_iff.mpr hℳ).card_le_even

/-- Every `(2 * q + 1)`-bounded Eventown family of multisets on `Fin n` has cardinality at most
`(q + 1) ^ (n - 2 * (n / 2)) * ((q + 1) ^ 2 + 1) ^ (n / 2)`. -/
theorem IsEventownFamily.card_le_odd {q n : ℕ} {ℳ : Finset (Multiset (Fin n))}
    (hℳ : IsEventownFamily (2 * q + 1) ℳ) :
    #ℳ ≤ (q + 1) ^ (n - 2 * (n / 2)) * ((q + 1) ^ 2 + 1) ^ (n / 2) := by
  rw [← card_image_multisetToVec ℳ]
  exact (isMultisetEventown_image_multisetToVec_iff.mpr hℳ).card_le_odd

/-- Characterization of extremal `(2 * q)`-bounded Eventown families of multisets on `Fin n`: a
family `ℳ` is `(2 * q)`-bounded Eventown of size `(q + 1) ^ n` if and only if
`ℳ = evenExtremalMultisets q n`. -/
theorem isEventownFamily_and_card_eq_even_iff {q n : ℕ} {ℳ : Finset (Multiset (Fin n))} :
    (IsEventownFamily (2 * q) ℳ ∧ #ℳ = (q + 1) ^ n) ↔ ℳ = evenExtremalMultisets q n := by
  rw [← isMultisetEventown_image_multisetToVec_iff, ← card_image_multisetToVec ℳ,
    isMultisetEventown_and_card_eq_even_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← image_vecToMultiset_image_multisetToVec ℳ, h, evenExtremalMultisets_def]
  · subst h; ext x; simp [evenExtremalMultisets_def]

/-- Characterization of extremal `(2 * q + 1)`-bounded Eventown families of multisets on `Fin n` for
`1 ≤ q`: a family `ℳ` is `(2 * q + 1)`-bounded Eventown of maximum cardinality
`multisetEventownMax (2 * q + 1) n` if and only if
`ℳ = permuteMultisets σ (oddExtremalMultisets q n t)` for some `σ : Equiv.Perm (Fin n)` and
`t ≤ n / 2`. -/
theorem isEventownFamily_and_card_eq_odd_iff {q n : ℕ} (hq : 1 ≤ q)
    {ℳ : Finset (Multiset (Fin n))} :
    (IsEventownFamily (2 * q + 1) ℳ ∧ #ℳ = multisetEventownMax (2 * q + 1) n) ↔
      ∃ σ : Equiv.Perm (Fin n), ∃ t ≤ n / 2,
        ℳ = permuteMultisets σ (oddExtremalMultisets q n t) := by
  rw [← isMultisetEventown_image_multisetToVec_iff, ← card_image_multisetToVec ℳ,
    isMultisetEventown_and_card_eq_odd_iff hq]
  refine ⟨fun ⟨σ, t, ht, h⟩ ↦ ⟨σ, t, ht, ?_⟩, fun ⟨σ, t, ht, h⟩ ↦ ⟨σ, t, ht, ?_⟩⟩
  · rw [← image_vecToMultiset_image_multisetToVec ℳ, h, image_vecToMultiset_permuteCoords,
      oddExtremalMultisets_def]
  · subst h; rw [oddExtremalMultisets_def, ← image_vecToMultiset_permuteCoords]; ext x; simp

/-- Two canonical odd-`m` extremal multiset families (`1 ≤ q`, `t₁, t₂ ≤ n / 2`) are equivalent
under a ground-set permutation if and only if `t₁ = t₂`. -/
theorem exists_perm_oddExtremalMultisets_eq_iff {q n t₁ t₂ : ℕ} (hq : 1 ≤ q)
    (ht₁ : t₁ ≤ n / 2) (ht₂ : t₂ ≤ n / 2) :
    (∃ σ : Equiv.Perm (Fin n),
      permuteMultisets σ (oddExtremalMultisets q n t₁) = oddExtremalMultisets q n t₂) ↔
      t₁ = t₂ := by
  rw [← exists_perm_oddExtremalFamily_eq_iff hq ht₁ ht₂]
  refine exists_congr fun σ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have himg :
        ((permuteCoords σ (oddExtremalFamily q n t₁)).image vecToMultiset).image
          multisetToVec =
        ((oddExtremalFamily q n t₂).image vecToMultiset).image multisetToVec := by
      rw [image_vecToMultiset_permuteCoords, ← oddExtremalMultisets_def,
        ← oddExtremalMultisets_def, h]
    ext x; simpa using Finset.ext_iff.mp himg x
  · rw [oddExtremalMultisets_def, oddExtremalMultisets_def, ← image_vecToMultiset_permuteCoords, h]

end ExtremalMultisets

/-! ### Concrete non-degenerate benchmarks -/

/-- For `m = 3` and `n = 4`, the maximum size of a `3`-bounded multiset Eventown family on `Fin 4`
is `25`. -/
theorem multisetEventownMax_three_four : multisetEventownMax 3 4 = 25 := by
  rw [multisetEventownMax_eq]; decide

/-- For `m = 3` and `n = 3`, the maximum size of a `3`-bounded multiset Eventown family on `Fin 3`
is `10`. -/
theorem multisetEventownMax_three_three : multisetEventownMax 3 3 = 10 := by
  rw [multisetEventownMax_eq]; decide

/-- For `m = 4` and `n = 3`, the maximum size of a `4`-bounded multiset Eventown family on `Fin 3`
is `27`. -/
theorem multisetEventownMax_four_three : multisetEventownMax 4 3 = 27 := by
  rw [multisetEventownMax_eq]; decide

/-- For `m = 3` and `n = 4`, there exist `3` extremal `3`-bounded Eventown families of multisets on
`Fin 4` of maximum cardinality `25` that are pairwise inequivalent under ground-set permutations. -/
theorem exists_three_nonisomorphic_extremal_three_four :
    ∃ ℳ₀ ℳ₁ ℳ₂ : Finset (Multiset (Fin 4)),
      (IsEventownFamily 3 ℳ₀ ∧ #ℳ₀ = 25) ∧
      (IsEventownFamily 3 ℳ₁ ∧ #ℳ₁ = 25) ∧
      (IsEventownFamily 3 ℳ₂ ∧ #ℳ₂ = 25) ∧
      (∀ σ : Equiv.Perm (Fin 4), permuteMultisets σ ℳ₀ ≠ ℳ₁) ∧
      (∀ σ : Equiv.Perm (Fin 4), permuteMultisets σ ℳ₀ ≠ ℳ₂) ∧
      (∀ σ : Equiv.Perm (Fin 4), permuteMultisets σ ℳ₁ ≠ ℳ₂) := by
  have hmem : ∀ t ≤ 4 / 2,
      IsEventownFamily 3 (oddExtremalMultisets 1 4 t) ∧ #(oddExtremalMultisets 1 4 t) = 25 := by
    intro t ht; rw [← multisetEventownMax_three_four]
    exact (isEventownFamily_and_card_eq_odd_iff (q := 1) le_rfl).mpr
      ⟨Equiv.refl (Fin 4), t, ht, by simp⟩
  refine ⟨oddExtremalMultisets 1 4 0, oddExtremalMultisets 1 4 1, oddExtremalMultisets 1 4 2,
    hmem 0 (by decide), hmem 1 (by decide), hmem 2 (by decide), ?_, ?_, ?_⟩ <;>
  · intro σ h
    have heq := (exists_perm_oddExtremalMultisets_eq_iff (q := 1) le_rfl
      (by decide) (by decide)).mp ⟨σ, h⟩
    omega

end Papers.arxiv_2610_21636

end
