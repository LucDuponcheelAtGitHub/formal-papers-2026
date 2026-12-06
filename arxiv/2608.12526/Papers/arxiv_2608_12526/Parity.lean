module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "Cyclic Shuffle Groups:
   Universal Two-Transitivity and Complete Classification", arXiv:2608.12526,
   https://arxiv.org/abs/2608.12526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2608_12526.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Finset.Prod
import Mathlib.GroupTheory.Perm.Fin

/-!
# Generator Signs and Alternating/Symmetric Parity Dichotomy

This module formalizes Proposition 2.3 in Section 2 and the parity dichotomy
for generalized pile shuffle groups in Section 9 (`\label{sec:pile-groups}`, Theorem 9.1(iii)
`\label{thm:cycle-containing-pile-groups}` and Corollary 9.2
`\label{cor:alternating-pile-groups-odd}`) of Benjamin Marsh, *Cyclic Shuffle Groups: Universal
Two-Transitivity and Complete Classification* (`arXiv:2608.12526`):

1. **Inversion count and generator signs**:
   - `sign_shufflePerm`: counts the exact $\binom{k}{2}\binom{n}{2}$ array inversions of
     `shufflePerm k n` ($a < a'$ and $b > b'$) to establish
     $\mathrm{sgn}(\sigma) = (-1)^{\binom{k}{2}\binom{n}{2}}$.
   - `sign_pilePerm` and `sign_pileCyclePerm`: proves $\mathrm{sgn}(\rho_\tau) =
     \mathrm{sgn}(\tau)^n$ for every $\tau \in \mathrm{Sym}(\mathrm{Fin}(k))$ and specializes to
     $\mathrm{sgn}(\rho) = (-1)^{n(k - 1)}$.
   - `cyclicPileGroup_le_alternatingGroup_iff` and `cyclicPileGroup_le_alternatingGroup_of_odd`:
     characterizes $C_k \le \mathrm{Alt}(\mathrm{Fin}(k))$ by oddness of $k$ ($k \ge 1$).
2. **Alternating/symmetric dichotomy once $\mathrm{Alt}(k n)$ is contained**:
   - `cyclicShuffleGroup_le_alternatingGroup_iff`, `cyclicShuffleGroup_eq_alternatingGroup_iff`,
     and `cyclicShuffleGroup_dichotomy_of_alternatingGroup_le`: whenever
     $\mathrm{Alt}(\mathrm{Fin}(k \cdot n)) \le H_{k, n}$, $H_{k, n} =
     \mathrm{Alt}(\mathrm{Fin}(k \cdot n))$ if $n(k - 1)$ and $\binom{k}{2}\binom{n}{2}$ are both
     even, and $H_{k, n} = \top$ otherwise.
   - `pileShuffleGroup_le_alternatingGroup_iff`, `pileShuffleGroup_eq_alternatingGroup_iff`,
     `pileShuffleGroup_dichotomy_of_alternatingGroup_le`, and the alternating-pile specializations
     `pileShuffleGroup_alternatingGroup_le_alternatingGroup_iff` and
     `pileShuffleGroup_alternatingGroup_dichotomy_of_alternatingGroup_le`
     (`\label{thm:cycle-containing-pile-groups}`(iii)).

## Main declarations

- `Papers.arxiv_2608_12526.sign_shufflePerm`,
  `Papers.arxiv_2608_12526.sign_pilePerm`,
  `Papers.arxiv_2608_12526.sign_pileCyclePerm`,
  `Papers.arxiv_2608_12526.cyclicPileGroup_le_alternatingGroup_iff`,
  `Papers.arxiv_2608_12526.cyclicPileGroup_le_alternatingGroup_of_odd`.
- `Papers.arxiv_2608_12526.cyclicShuffleGroup_le_alternatingGroup_iff`,
  `Papers.arxiv_2608_12526.cyclicShuffleGroup_eq_alternatingGroup_iff`,
  `Papers.arxiv_2608_12526.cyclicShuffleGroup_dichotomy_of_alternatingGroup_le`.
- `Papers.arxiv_2608_12526.pileShuffleGroup_le_alternatingGroup_iff`,
  `Papers.arxiv_2608_12526.pileShuffleGroup_eq_alternatingGroup_iff`,
  `Papers.arxiv_2608_12526.pileShuffleGroup_dichotomy_of_alternatingGroup_le`,
  `Papers.arxiv_2608_12526.pileShuffleGroup_alternatingGroup_le_alternatingGroup_iff`,
  `Papers.arxiv_2608_12526.pileShuffleGroup_alternatingGroup_dichotomy_of_alternatingGroup_le`.

## Source correspondence

`main.tex` (`arXiv:2608.12526`):
- Section 2:
  - `\label{prop:signs}`, `\label{eq:pile-cycle-sign}`
    (`lines 231–246`): `sign_shufflePerm`, `sign_pilePerm`, `sign_pileCyclePerm`,
    `cyclicShuffleGroup_le_alternatingGroup_iff`, `cyclicShuffleGroup_eq_alternatingGroup_iff`,
    `cyclicShuffleGroup_dichotomy_of_alternatingGroup_le`.
- Section 9:
  - `\label{thm:cycle-containing-pile-groups}`(iii) parity step (`lines 1187–1197, 1206–1212`):
    `sign_pilePerm`, `pileShuffleGroup_le_alternatingGroup_iff`,
    `pileShuffleGroup_eq_alternatingGroup_iff`,
    `pileShuffleGroup_dichotomy_of_alternatingGroup_le`.
  - `\label{cor:alternating-pile-groups-odd}` parity step (`lines 1214–1233`):
    `cyclicPileGroup_le_alternatingGroup_of_odd`,
    `pileShuffleGroup_alternatingGroup_le_alternatingGroup_iff`,
    `pileShuffleGroup_alternatingGroup_dichotomy_of_alternatingGroup_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12526

/-! ### 1. Inversion count of the perfect shuffle and generator signs -/

private lemma card_shuffle_inversions (k n : ℕ) :
    Finset.card ({p : Fin (k * n) × Fin (k * n) |
        p.1 < p.2 ∧ ¬ shufflePerm k n p.1 < shufflePerm k n p.2} :
      Finset (Fin (k * n) × Fin (k * n))) =
      k.choose 2 * n.choose 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let A : Finset (Fin k × Fin k) := {q ∈ Finset.univ ×ˢ Finset.univ | q.1 < q.2}
  let B : Finset (Fin n × Fin n) := {r ∈ Finset.univ ×ˢ Finset.univ | r.1 < r.2}
  have hcardA : A.card = k.choose 2 := by
    dsimp only [A]
    rw [Finset.card_product_filter_lt (s := Finset.univ), Finset.card_univ, Fintype.card_fin]
  have hcardB : B.card = n.choose 2 := by
    dsimp only [B]
    rw [Finset.card_product_filter_lt (s := Finset.univ), Finset.card_univ, Fintype.card_fin]
  rw [← hcardA, ← hcardB, ← Finset.card_product]
  refine Finset.card_bij
    (fun (p : Fin (k * n) × Fin (k * n)) _ ↦
      ((p.1.divNat, p.2.divNat), (⟨p.2.val % n, Nat.mod_lt _ hn⟩, ⟨p.1.val % n, Nat.mod_lt _ hn⟩)))
    ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
      val_shufflePerm_apply, not_lt] at hxy
    rcases hxy with ⟨hxy_lt, hshuf_le⟩
    have hx_eq : x.val = (x.val / n) * n + x.val % n := (Nat.div_add_mod' x.val n).symm
    have hy_eq : y.val = (y.val / n) * n + y.val % n := (Nat.div_add_mod' y.val n).symm
    have ha_le : x.val / n ≤ y.val / n := Nat.div_le_div_right hxy_lt.le
    have hx_div_lt : x.val / n < k := x.divNat.isLt
    have hy_div_lt : y.val / n < k := y.divNat.isLt
    have hb_gt : y.val % n < x.val % n := by
      by_contra hle
      rcases lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
      · have h1 := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at h1
        omega
      · rw [heq] at hshuf_le hx_eq
        have hdiv_eq : x.val / n = y.val / n := by omega
        rw [hdiv_eq] at hx_eq
        omega
    have ha_lt : x.val / n < y.val / n := by
      rcases lt_or_eq_of_le ha_le with hlt | heq
      · exact hlt
      · rw [heq] at hx_eq
        omega
    simp only [A, B, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    exact ⟨ha_lt, hb_gt⟩
  · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ hEq
    simp only [Prod.mk.injEq, Fin.ext_iff] at hEq
    rcases hEq with ⟨⟨ha₁, ha₂⟩, ⟨hb₂, hb₁⟩⟩
    change x₁.val / n = x₂.val / n at ha₁
    change y₁.val / n = y₂.val / n at ha₂
    ext
    · rw [← Nat.div_add_mod' x₁.val n, ← Nat.div_add_mod' x₂.val n, ha₁, hb₁]
    · rw [← Nat.div_add_mod' y₁.val n, ← Nat.div_add_mod' y₂.val n, ha₂, hb₂]
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₂, b₁⟩⟩ hmem
    simp only [A, B, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.lt_def] at hmem
    rcases hmem with ⟨ha_lt, hb_lt⟩
    let x : Fin (k * n) := ⟨a₁.val * n + b₁.val, add_mul_lt_deck a₁.isLt b₁.isLt⟩
    let y : Fin (k * n) := ⟨a₂.val * n + b₂.val, add_mul_lt_deck a₂.isLt b₂.isLt⟩
    refine ⟨(x, y), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, not_lt]
      have hxy : x.val < y.val := by
        dsimp only [x, y]
        have h1 := Nat.mul_le_mul_right n (Nat.succ_le_of_lt ha_lt)
        rw [Nat.succ_mul] at h1
        have h2 := b₁.isLt
        omega
      have hshuf : (shufflePerm k n y).val ≤ (shufflePerm k n x).val := by
        have hsx := congrArg Fin.val (shufflePerm_apply_add_mul a₁.isLt b₁.isLt
          (h := add_mul_lt_deck a₁.isLt b₁.isLt))
        have hsy := congrArg Fin.val (shufflePerm_apply_add_mul a₂.isLt b₂.isLt
          (h := add_mul_lt_deck a₂.isLt b₂.isLt))
        change (shufflePerm k n x).val = k * b₁.val + a₁.val at hsx
        change (shufflePerm k n y).val = k * b₂.val + a₂.val at hsy
        have h1 := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hb_lt)
        rw [Nat.mul_succ] at h1
        have h2 := a₂.isLt
        omega
      exact ⟨hxy, hshuf⟩
    · have hx_div : x.divNat = a₁ := Fin.ext <| by
        change (a₁.val * n + b₁.val) / n = a₁.val
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt b₁.isLt, Nat.zero_add]
      have hy_div : y.divNat = a₂ := Fin.ext <| by
        change (a₂.val * n + b₂.val) / n = a₂.val
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt b₂.isLt, Nat.zero_add]
      have hx_mod : x.val % n = b₁.val := by
        change (a₁.val * n + b₁.val) % n = b₁.val
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b₁.isLt]
      have hy_mod : y.val % n = b₂.val := by
        change (a₂.val * n + b₂.val) % n = b₂.val
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b₂.isLt]
      ext <;> simp [hx_div, hy_div, hx_mod, hy_mod]

/-- Sign of the $k$-pile perfect shuffle $\sigma$ on $\mathrm{Fin}(k \cdot n)$:
$\mathrm{sgn}(\sigma) = (-1)^{\binom{k}{2}\binom{n}{2}}$. -/
theorem sign_shufflePerm (k n : ℕ) :
    Equiv.Perm.sign (shufflePerm k n) = (-1 : ℤˣ) ^ (k.choose 2 * n.choose 2) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  have hprod :
      (∏ i : Fin (k * n), ∏ j ∈ Finset.Ioi i,
          if shufflePerm k n i < shufflePerm k n j then (1 : ℤˣ) else -1) =
        ∏ p ∈ ({p : Fin (k * n) × Fin (k * n) | p.1 < p.2} :
            Finset (Fin (k * n) × Fin (k * n))),
          (if shufflePerm k n p.1 < shufflePerm k n p.2 then (1 : ℤˣ) else -1) := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun ⟨i, j⟩ _ ↦ (i, j)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨i, j⟩ h
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi] at h
      simp [h]
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      cases h
      rfl
    · rintro ⟨i, j⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact ⟨⟨i, j⟩, by simp [Finset.mem_sigma, Finset.mem_Ioi, h], rfl⟩
  rw [hprod, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
    Finset.filter_filter, ← card_shuffle_inversions k n]

/-- Sign of any pile permutation $\rho_\tau$ ($\tau \in \mathrm{Sym}(\mathrm{Fin}(k))$):
$\mathrm{sgn}(\rho_\tau) = \mathrm{sgn}(\tau)^n$. -/
@[simp, grind =]
theorem sign_pilePerm (k n : ℕ) (τ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (pilePerm k n τ) = Equiv.Perm.sign τ ^ n := by
  rw [pilePerm_eq_permCongr, Equiv.Perm.sign_permCongr]
  have hprod : τ.prodCongr (Equiv.refl (Fin n)) = Equiv.prodCongrLeft (fun _ : Fin n ↦ τ) := rfl
  rw [hprod, Equiv.Perm.sign_prodCongrLeft, Finset.prod_const, Finset.card_fin]

/-- Sign of the cyclic pile shift $\rho$ on $\mathrm{Fin}(k \cdot n)$:
$\mathrm{sgn}(\rho) = (-1)^{n(k - 1)}$. -/
theorem sign_pileCyclePerm (k n : ℕ) :
    Equiv.Perm.sign (pileCyclePerm k n) = (-1 : ℤˣ) ^ (n * (k - 1)) := by
  rw [pileCyclePerm_def, sign_pilePerm, sign_finRotate, ← pow_mul, Nat.mul_comm]

/-- For $1 \le k$, the standard cyclic pile group $C_k$ is contained in
$\mathrm{Alt}(\mathrm{Fin}(k))$ if and only if $k$ is odd. -/
theorem cyclicPileGroup_le_alternatingGroup_iff {k : ℕ} (hk : 1 ≤ k) :
    cyclicPileGroup k ≤ alternatingGroup (Fin k) ↔ Odd k := by
  rw [cyclicPileGroup_def, Subgroup.zpowers_le, Equiv.Perm.mem_alternatingGroup, sign_finRotate,
    neg_one_pow_eq_one_iff_even (by decide)]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by omega⟩, fun ⟨c, hc⟩ ↦ ⟨c, by omega⟩⟩

/-- When $k$ is odd, the standard cyclic pile group $C_k$ is contained in
$\mathrm{Alt}(\mathrm{Fin}(k))$. -/
theorem cyclicPileGroup_le_alternatingGroup_of_odd {k : ℕ} (hk : Odd k) :
    cyclicPileGroup k ≤ alternatingGroup (Fin k) :=
  (cyclicPileGroup_le_alternatingGroup_iff (by obtain ⟨c, rfl⟩ := hk; omega)).mpr hk

/-! ### 2. Alternating vs. symmetric dichotomy for cyclic and generalized shuffle groups -/

/-- Necessary and sufficient parity condition for $H_{k, n} \le \mathrm{Alt}(\mathrm{Fin}(k \cdot
n))$. -/
theorem cyclicShuffleGroup_le_alternatingGroup_iff (k n : ℕ) :
    cyclicShuffleGroup k n ≤ alternatingGroup (Fin (k * n)) ↔
      Even (n * (k - 1)) ∧ Even (k.choose 2 * n.choose 2) := by
  rw [cyclicShuffleGroup_def, Subgroup.closure_le]
  have hset : ({shufflePerm k n, pileCyclePerm k n} : Set (Equiv.Perm (Fin (k * n)))) ⊆
      (alternatingGroup (Fin (k * n)) : Set (Equiv.Perm (Fin (k * n)))) ↔
      shufflePerm k n ∈ alternatingGroup (Fin (k * n)) ∧
        pileCyclePerm k n ∈ alternatingGroup (Fin (k * n)) := by simp [Set.insert_subset_iff]
  rw [hset, Equiv.Perm.mem_alternatingGroup, Equiv.Perm.mem_alternatingGroup,
    sign_shufflePerm, sign_pileCyclePerm, neg_one_pow_eq_one_iff_even (by decide),
    neg_one_pow_eq_one_iff_even (by decide), and_comm]

/-- Assuming $\mathrm{Alt}(\mathrm{Fin}(k \cdot n)) \le H_{k, n}$, $H_{k, n}$ equals
$\mathrm{Alt}(\mathrm{Fin}(k \cdot n))$ if and only if both $n(k - 1)$ and
$\binom{k}{2}\binom{n}{2}$ are even. -/
theorem cyclicShuffleGroup_eq_alternatingGroup_iff {k n : ℕ}
    (hAlt : alternatingGroup (Fin (k * n)) ≤ cyclicShuffleGroup k n) :
    cyclicShuffleGroup k n = alternatingGroup (Fin (k * n)) ↔
      Even (n * (k - 1)) ∧ Even (k.choose 2 * n.choose 2) :=
  ⟨fun hEq ↦ (cyclicShuffleGroup_le_alternatingGroup_iff k n).mp hEq.le,
    fun hEven ↦ le_antisymm ((cyclicShuffleGroup_le_alternatingGroup_iff k n).mpr hEven) hAlt⟩

private lemma subgroup_eq_top_of_alternatingGroup_lt {m : ℕ}
    {H : Subgroup (Equiv.Perm (Fin m))}
    (hAlt : alternatingGroup (Fin m) ≤ H) (hnot : ¬ H ≤ alternatingGroup (Fin m)) :
    H = ⊤ := by
  have hm : 2 ≤ m := by
    by_contra hlt
    have hsub : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact hnot fun g _ ↦ by rw [Equiv.Perm.mem_alternatingGroup, Subsingleton.elim g 1, map_one]
  have hnt : Nontrivial (Fin m) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hmul := Subgroup.relIndex_mul_index hAlt
  rw [@alternatingGroup.index_eq_two (Fin m) _ _ hnt] at hmul
  have hrel_ne : (alternatingGroup (Fin m)).relIndex H ≠ 1 :=
    (Subgroup.relIndex_eq_one).not.mpr hnot
  have hidx : H.index = 1 := by
    rcases Nat.eq_zero_or_pos H.index with h0 | hpos
    · rw [h0, Nat.mul_zero] at hmul; omega
    · have hrel_pos : 0 < (alternatingGroup (Fin m)).relIndex H :=
        Nat.pos_of_ne_zero fun hr0 ↦ by rw [hr0, Nat.zero_mul] at hmul; omega
      have hle2 : H.index ≤ 2 := by
        calc H.index = 1 * H.index := (Nat.one_mul _).symm
          _ ≤ (alternatingGroup (Fin m)).relIndex H * H.index := Nat.mul_le_mul_right _ hrel_pos
          _ = 2 := hmul
      rcases (by omega : H.index = 1 ∨ H.index = 2) with h1 | h2
      · exact h1
      · rw [h2, Nat.mul_two] at hmul
        exfalso
        apply hrel_ne
        omega
  exact Subgroup.index_eq_one.mp hidx

/-- Complete parity dichotomy for $H_{k, n}$ whenever $\mathrm{Alt}(\mathrm{Fin}(k \cdot n)) \le
H_{k, n}$: if $n(k - 1)$ and
$\binom{k}{2}\binom{n}{2}$ are both even then $H_{k, n} = \mathrm{Alt}(\mathrm{Fin}(k \cdot n))$,
and otherwise $H_{k, n} = \top$. -/
theorem cyclicShuffleGroup_dichotomy_of_alternatingGroup_le {k n : ℕ}
    (hAlt : alternatingGroup (Fin (k * n)) ≤ cyclicShuffleGroup k n) :
    (Even (n * (k - 1)) ∧ Even (k.choose 2 * n.choose 2) ∧
        cyclicShuffleGroup k n = alternatingGroup (Fin (k * n))) ∨
      (¬ (Even (n * (k - 1)) ∧ Even (k.choose 2 * n.choose 2)) ∧
        cyclicShuffleGroup k n = ⊤) := by
  by_cases hEven : Even (n * (k - 1)) ∧ Even (k.choose 2 * n.choose 2)
  · exact Or.inl ⟨hEven.1, hEven.2,
      le_antisymm ((cyclicShuffleGroup_le_alternatingGroup_iff k n).mpr hEven) hAlt⟩
  · exact Or.inr ⟨hEven, subgroup_eq_top_of_alternatingGroup_lt hAlt
      (fun hle ↦ hEven ((cyclicShuffleGroup_le_alternatingGroup_iff k n).mp hle))⟩

/-- Necessary and sufficient parity condition for $J_{P, n} \le \mathrm{Alt}(\mathrm{Fin}(k \cdot
n))$. -/
theorem pileShuffleGroup_le_alternatingGroup_iff {k : ℕ}
    (P : Subgroup (Equiv.Perm (Fin k))) (n : ℕ) :
    pileShuffleGroup P n ≤ alternatingGroup (Fin (k * n)) ↔
      Even (k.choose 2 * n.choose 2) ∧ (Even n ∨ P ≤ alternatingGroup (Fin k)) := by
  rw [pileShuffleGroup_eq_closure, Subgroup.closure_le, Set.union_subset_iff,
    Set.singleton_subset_iff, SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup, sign_shufflePerm,
    neg_one_pow_eq_one_iff_even (by decide)]
  refine and_congr_right fun _ ↦ ?_
  rw [Set.image_subset_iff]
  refine ⟨fun h ↦ ?_, fun h τ hτ ↦ ?_⟩
  · by_cases hn : Even n
    · exact Or.inl hn
    · refine Or.inr fun τ hτ ↦ ?_
      have hmem : pilePermHom k n τ ∈ alternatingGroup (Fin (k * n)) := h hτ
      rw [pilePermHom_apply, Equiv.Perm.mem_alternatingGroup, sign_pilePerm] at hmem
      rw [Equiv.Perm.mem_alternatingGroup]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | hm1
      · exact h1
      · rw [hm1, neg_one_pow_eq_one_iff_even (by decide)] at hmem
        exact False.elim (hn hmem)
  · change pilePermHom k n τ ∈ alternatingGroup (Fin (k * n))
    rw [pilePermHom_apply, Equiv.Perm.mem_alternatingGroup, sign_pilePerm]
    rcases h with ⟨m, rfl⟩ | hPAlt
    · rw [← two_mul, pow_mul, Int.units_sq, one_pow]
    · rw [Equiv.Perm.mem_alternatingGroup.mp (hPAlt hτ), one_pow]

/-- Assuming $\mathrm{Alt}(\mathrm{Fin}(k \cdot n)) \le J_{P, n}$, $J_{P, n}$ equals
$\mathrm{Alt}(\mathrm{Fin}(k \cdot n))$ if and only if $\binom{k}{2}\binom{n}{2}$ is even and
either $n$ is even or $P \le \mathrm{Alt}(\mathrm{Fin}(k))$. -/
theorem pileShuffleGroup_eq_alternatingGroup_iff {k : ℕ}
    (P : Subgroup (Equiv.Perm (Fin k))) (n : ℕ)
    (hAlt : alternatingGroup (Fin (k * n)) ≤ pileShuffleGroup P n) :
    pileShuffleGroup P n = alternatingGroup (Fin (k * n)) ↔
      Even (k.choose 2 * n.choose 2) ∧ (Even n ∨ P ≤ alternatingGroup (Fin k)) :=
  ⟨fun hEq ↦ (pileShuffleGroup_le_alternatingGroup_iff P n).mp hEq.le,
    fun hCond ↦ le_antisymm ((pileShuffleGroup_le_alternatingGroup_iff P n).mpr hCond) hAlt⟩

/-- Complete parity dichotomy for $J_{P, n}$ whenever $\mathrm{Alt}(\mathrm{Fin}(k \cdot n)) \le
J_{P, n}$ (`\label{thm:cycle-containing-pile-groups}`(iii)): $J_{P, n} =
\mathrm{Alt}(\mathrm{Fin}(k \cdot n))$ if $\binom{k}{2}\binom{n}{2}$ is even and either $n$ is
even or $P \le \mathrm{Alt}(\mathrm{Fin}(k))$, and $J_{P, n} = \top$ otherwise. -/
theorem pileShuffleGroup_dichotomy_of_alternatingGroup_le {k : ℕ}
    (P : Subgroup (Equiv.Perm (Fin k))) (n : ℕ)
    (hAlt : alternatingGroup (Fin (k * n)) ≤ pileShuffleGroup P n) :
    ((Even (k.choose 2 * n.choose 2) ∧ (Even n ∨ P ≤ alternatingGroup (Fin k))) ∧
        pileShuffleGroup P n = alternatingGroup (Fin (k * n))) ∨
      (¬ (Even (k.choose 2 * n.choose 2) ∧ (Even n ∨ P ≤ alternatingGroup (Fin k))) ∧
        pileShuffleGroup P n = ⊤) := by
  by_cases hCond : Even (k.choose 2 * n.choose 2) ∧ (Even n ∨ P ≤ alternatingGroup (Fin k))
  · exact Or.inl ⟨hCond,
      le_antisymm ((pileShuffleGroup_le_alternatingGroup_iff P n).mpr hCond) hAlt⟩
  · exact Or.inr ⟨hCond, subgroup_eq_top_of_alternatingGroup_lt hAlt
      (fun hle ↦ hCond ((pileShuffleGroup_le_alternatingGroup_iff P n).mp hle))⟩

/-- Necessary and sufficient parity condition for $\mathrm{Sh}(\mathrm{Alt}(k), n) \le
\mathrm{Alt}(\mathrm{Fin}(k \cdot n))$. -/
theorem pileShuffleGroup_alternatingGroup_le_alternatingGroup_iff (k n : ℕ) :
    pileShuffleGroup (alternatingGroup (Fin k)) n ≤ alternatingGroup (Fin (k * n)) ↔
      Even (k.choose 2 * n.choose 2) := by
  simp [pileShuffleGroup_le_alternatingGroup_iff]

/-- Complete parity dichotomy for $\mathrm{Sh}(\mathrm{Alt}(k), n)$ whenever
$\mathrm{Alt}(\mathrm{Fin}(k \cdot n)) \le \mathrm{Sh}(\mathrm{Alt}(k), n)$. -/
theorem pileShuffleGroup_alternatingGroup_dichotomy_of_alternatingGroup_le {k n : ℕ}
    (hAlt : alternatingGroup (Fin (k * n)) ≤ pileShuffleGroup (alternatingGroup (Fin k)) n) :
    (Even (k.choose 2 * n.choose 2) ∧
        pileShuffleGroup (alternatingGroup (Fin k)) n = alternatingGroup (Fin (k * n))) ∨
      (¬ Even (k.choose 2 * n.choose 2) ∧
        pileShuffleGroup (alternatingGroup (Fin k)) n = ⊤) := by
  by_cases hEven : Even (k.choose 2 * n.choose 2)
  · exact Or.inl ⟨hEven, le_antisymm
      ((pileShuffleGroup_alternatingGroup_le_alternatingGroup_iff k n).mpr hEven) hAlt⟩
  · exact Or.inr ⟨hEven, subgroup_eq_top_of_alternatingGroup_lt hAlt
      (fun hle ↦ hEven ((pileShuffleGroup_alternatingGroup_le_alternatingGroup_iff k n).mp hle))⟩

end Papers.arxiv_2608_12526
