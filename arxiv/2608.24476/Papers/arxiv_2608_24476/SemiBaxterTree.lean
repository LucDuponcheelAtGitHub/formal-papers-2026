module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Allagan, Shanzhen Gao, Benjamin
   Testart, "Iterating the Lehmer code on inversion sequences: Catalan fixed points and finite
   stabilization", arXiv:2608.24476, https://arxiv.org/abs/2608.24476. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24476.OneStepStabilization

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Generating-Tree Bijection and Bivariate Kernel Recurrence for `I_n(101, 201)`

Formalization of Section 5.2 of `arXiv:2608.24476v2`:

1. **Generating-tree child bijection** (`semiBaxterChildEquiv`): for every `n ≥ 1`, each
   `σ ∈ I_{n,1}` with extension parameters `(p, q) = (semiBaxterP σ, semiBaxterQ σ)` produces
   `p` prefix-allowed children with parameters `(i + 1, q + 1)` (`0 ≤ i < p`) and `q`
   record-raising children with parameters `(p + j + 1, q - j)` (`0 ≤ j < q`).
2. **Bivariate generating-tree polynomial and kernel recurrence**: defining
   $F_n(u, v) = \sum_{\sigma \in I_{n,1}} u^{p(\sigma)} v^{q(\sigma)}$ (`semiBaxterBiv`) over any
   commutative ring `R`, we prove `semiBaxterBiv_one` ($F_1(u, v) = uv$) and the exact bivariate
   kernel equation `semiBaxterBiv_succ_mul`.

## Source correspondence

- `v1.tex`, Section 5:
  - Generating-tree child bijection (`I_n(101, 201)`):
    `Papers.arxiv_2608_24476.semiBaxterChildEquiv`,
    `Papers.arxiv_2608_24476.semiBaxterChildEquiv_inl_params`,
    `Papers.arxiv_2608_24476.semiBaxterChildEquiv_inr_params`.
  - Bivariate generating-tree kernel recurrence:
    `Papers.arxiv_2608_24476.semiBaxterBiv`,
    `Papers.arxiv_2608_24476.semiBaxterBiv_zero`,
    `Papers.arxiv_2608_24476.semiBaxterBiv_of_pos`,
    `Papers.arxiv_2608_24476.semiBaxterBiv_one`,
    `Papers.arxiv_2608_24476.semiBaxterBiv_one_one`,
    `Papers.arxiv_2608_24476.semiBaxterBiv_succ_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24476

open Finset
open Combinatorics
open Combinatorics.InversionSequence

section GeneratingTreeBijection

private def allowedExtOrderIso {n : ℕ} (σ : InversionSequence n) :
    Fin (semiBaxterP σ) ≃o allowedExtSet σ :=
  (allowedExtSet σ).orderIsoOfFin rfl

private lemma semiBaxterP_snocSeq_allowed' {n : ℕ} (hn : 1 ≤ n) (σ : InversionSequence n)
    (i : Fin (semiBaxterP σ)) :
    let x := ((allowedExtOrderIso σ) i : ℕ)
    have hx : x ≤ n :=
      ((mem_allowedExtSet.mp ((allowedExtOrderIso σ) i).2).1).trans_lt
        (maxEntry_lt_len hn σ) |>.le
    semiBaxterP (snocSeq σ x hx) = i.1 + 1 :=
  semiBaxterP_snocSeq_allowed hn σ i

private def semiBaxterChildToFun (n : ℕ) (hn : 1 ≤ n)
    (p : Σ σ : {σ : InversionSequence n // σ ∈ invSeqStabilizeSet n 1},
      Fin (semiBaxterP σ.1) ⊕ Fin (semiBaxterQ σ.1)) :
    {τ : InversionSequence (n + 1) // τ ∈ invSeqStabilizeSet (n + 1) 1} :=
  match p.2 with
  | Sum.inl i =>
    let y := allowedExtOrderIso p.1.1 i
    have hle : y.1 ≤ maxEntry p.1.1 := (mem_allowedExtSet.mp y.2).1
    have hx : y.1 ≤ n := hle.trans (maxEntry_lt_len hn p.1.1).le
    ⟨snocSeq p.1.1 y.1 hx,
      (snocSeq_mem_invSeqStabilizeSet_iff p.1.1 y.1 hx).mpr
        ⟨p.1.2, (mem_allowedExtSet.mp y.2).2⟩⟩
  | Sum.inr j =>
    let x := maxEntry p.1.1 + j.1 + 1
    have hx : x ≤ n := by
      have hj := j.isLt
      have hq := semiBaxterQ_def p.1.1
      have := maxEntry_lt_len hn p.1.1
      omega
    have hgt : maxEntry p.1.1 < x := by omega
    ⟨snocSeq p.1.1 x hx, snocSeq_mem_of_gt_maxEntry p.1.2 hx hgt⟩

private def semiBaxterChildInvFun (n : ℕ)
    (τ : {τ : InversionSequence (n + 1) // τ ∈ invSeqStabilizeSet (n + 1) 1}) :
    Σ σ : {σ : InversionSequence n // σ ∈ invSeqStabilizeSet n 1},
      Fin (semiBaxterP σ.1) ⊕ Fin (semiBaxterQ σ.1) :=
  let σ := initSeq τ.1
  have hsnoc : snocSeq σ (τ.1 (Fin.last n) : ℕ) (val_le_coe τ.1 (Fin.last n)) = τ.1 :=
    snocSeq_initSeq τ.1
  have hmem_pair := (snocSeq_mem_invSeqStabilizeSet_iff σ (τ.1 (Fin.last n) : ℕ)
    (val_le_coe τ.1 (Fin.last n))).mp (hsnoc.symm ▸ τ.2)
  let x := (τ.1 (Fin.last n) : ℕ)
  if hle : x ≤ maxEntry σ then
    have hall : x ∈ allowedExtSet σ := mem_allowedExtSet.mpr ⟨hle, hmem_pair.2⟩
    ⟨⟨σ, hmem_pair.1⟩, Sum.inl ((allowedExtOrderIso σ).symm ⟨x, hall⟩)⟩
  else
    have hgt : maxEntry σ < x := not_le.mp hle
    have hx : x ≤ n := val_le_coe τ.1 (Fin.last n)
    have hj : x - maxEntry σ - 1 < semiBaxterQ σ := by
      rw [semiBaxterQ_def]
      omega
    ⟨⟨σ, hmem_pair.1⟩, Sum.inr ⟨x - maxEntry σ - 1, hj⟩⟩

private lemma semiBaxterChildToFun_inl_val {n : ℕ} (hn : 1 ≤ n)
    (σ : {σ : InversionSequence n // σ ∈ invSeqStabilizeSet n 1})
    (i : Fin (semiBaxterP σ.1))
    (hx : (allowedExtOrderIso σ.1 i).1 ≤ n) :
    (semiBaxterChildToFun n hn ⟨σ, Sum.inl i⟩).1 =
      snocSeq σ.1 (allowedExtOrderIso σ.1 i).1 hx := rfl

private lemma semiBaxterChildToFun_inr_val {n : ℕ} (hn : 1 ≤ n)
    (σ : {σ : InversionSequence n // σ ∈ invSeqStabilizeSet n 1})
    (j : Fin (semiBaxterQ σ.1))
    (hx : maxEntry σ.1 + j.1 + 1 ≤ n) :
    (semiBaxterChildToFun n hn ⟨σ, Sum.inr j⟩).1 =
      snocSeq σ.1 (maxEntry σ.1 + j.1 + 1) hx := rfl

private lemma sigma_inl_orderIso_eq {n : ℕ} {ρ σ : InversionSequence n}
    {hρ : ρ ∈ invSeqStabilizeSet n 1} {hσ : σ ∈ invSeqStabilizeSet n 1}
    (heq : ρ = σ) (x : ℕ) (hx : x ∈ allowedExtSet ρ)
    (i : Fin (semiBaxterP σ)) (hxi : x = (allowedExtOrderIso σ i).1) :
    (⟨⟨ρ, hρ⟩, Sum.inl ((allowedExtOrderIso ρ).symm ⟨x, hx⟩)⟩ :
      Σ s : {s : InversionSequence n // s ∈ invSeqStabilizeSet n 1},
        Fin (semiBaxterP s.1) ⊕ Fin (semiBaxterQ s.1)) =
      ⟨⟨σ, hσ⟩, Sum.inl i⟩ := by
  subst heq
  congr 2
  exact (allowedExtOrderIso ρ).toEquiv.symm_apply_eq.mpr (Subtype.ext hxi)

private lemma sigma_inr_eq {n : ℕ} {ρ σ : InversionSequence n}
    {hρ : ρ ∈ invSeqStabilizeSet n 1} {hσ : σ ∈ invSeqStabilizeSet n 1}
    (heq : ρ = σ) {i : Fin (semiBaxterQ ρ)} {j : Fin (semiBaxterQ σ)}
    (hij : i.1 = j.1) :
    (⟨⟨ρ, hρ⟩, Sum.inr i⟩ :
      Σ s : {s : InversionSequence n // s ∈ invSeqStabilizeSet n 1},
        Fin (semiBaxterP s.1) ⊕ Fin (semiBaxterQ s.1)) =
      ⟨⟨σ, hσ⟩, Sum.inr j⟩ := by
  subst heq
  congr 2
  exact Fin.ext hij

private lemma semiBaxterChildToFun_invFun {n : ℕ} (hn : 1 ≤ n)
    (τ : {τ : InversionSequence (n + 1) // τ ∈ invSeqStabilizeSet (n + 1) 1}) :
    semiBaxterChildToFun n hn (semiBaxterChildInvFun n τ) = τ := by
  apply Subtype.ext
  by_cases hle : (τ.1 (Fin.last n) : ℕ) ≤ maxEntry (initSeq τ.1)
  · have hsnoc : snocSeq (initSeq τ.1) (τ.1 (Fin.last n) : ℕ)
        (val_le_coe τ.1 (Fin.last n)) = τ.1 := snocSeq_initSeq τ.1
    have hmem_pair := (snocSeq_mem_invSeqStabilizeSet_iff (initSeq τ.1)
      (τ.1 (Fin.last n) : ℕ) (val_le_coe τ.1 (Fin.last n))).mp (hsnoc.symm ▸ τ.2)
    have hall : (τ.1 (Fin.last n) : ℕ) ∈ allowedExtSet (initSeq τ.1) :=
      mem_allowedExtSet.mpr ⟨hle, hmem_pair.2⟩
    let i0 := (allowedExtOrderIso (initSeq τ.1)).symm ⟨(τ.1 (Fin.last n) : ℕ), hall⟩
    have hinv : semiBaxterChildInvFun n τ = ⟨⟨initSeq τ.1, hmem_pair.1⟩, Sum.inl i0⟩ := by
      dsimp only [semiBaxterChildInvFun]
      simp only [hle, ↓reduceDIte, i0]
    have happly : (allowedExtOrderIso (initSeq τ.1) i0).1 = (τ.1 (Fin.last n) : ℕ) :=
      congrArg Subtype.val
        ((allowedExtOrderIso (initSeq τ.1)).apply_symm_apply
          ⟨(τ.1 (Fin.last n) : ℕ), hall⟩)
    have hx : (allowedExtOrderIso (initSeq τ.1) i0).1 ≤ n := by
      rw [happly]
      exact hle.trans (maxEntry_lt_len hn (initSeq τ.1)).le
    rw [hinv, semiBaxterChildToFun_inl_val hn ⟨initSeq τ.1, hmem_pair.1⟩ i0 hx]
    ext i
    by_cases hi : i.1 < n
    · rw [val_snocSeq_lt _ _ _ hi, val_initSeq]
      exact congrArg (fun x : Fin (n + 1) ↦ (τ.1 x : ℕ)) (Fin.ext rfl)
    · have hilast : i = Fin.last n := by
        ext
        simp only [Fin.val_last]
        have := i.isLt
        omega
      subst hilast
      rw [val_snocSeq_last, happly]
  · have hsnoc : snocSeq (initSeq τ.1) (τ.1 (Fin.last n) : ℕ)
        (val_le_coe τ.1 (Fin.last n)) = τ.1 := snocSeq_initSeq τ.1
    have hmem_pair := (snocSeq_mem_invSeqStabilizeSet_iff (initSeq τ.1)
      (τ.1 (Fin.last n) : ℕ) (val_le_coe τ.1 (Fin.last n))).mp (hsnoc.symm ▸ τ.2)
    have hgt : maxEntry (initSeq τ.1) < (τ.1 (Fin.last n) : ℕ) := not_le.mp hle
    have hx : (τ.1 (Fin.last n) : ℕ) ≤ n := val_le_coe τ.1 (Fin.last n)
    have hj : (τ.1 (Fin.last n) : ℕ) - maxEntry (initSeq τ.1) - 1 <
        semiBaxterQ (initSeq τ.1) := by
      rw [semiBaxterQ_def]
      omega
    have hinv : semiBaxterChildInvFun n τ =
        ⟨⟨initSeq τ.1, hmem_pair.1⟩,
          Sum.inr ⟨(τ.1 (Fin.last n) : ℕ) - maxEntry (initSeq τ.1) - 1, hj⟩⟩ := by
      dsimp only [semiBaxterChildInvFun]
      simp only [hle, ↓reduceDIte]
    rw [hinv,
      semiBaxterChildToFun_inr_val hn ⟨initSeq τ.1, hmem_pair.1⟩ _ (by dsimp only; omega)]
    ext i
    by_cases hi : i.1 < n
    · rw [val_snocSeq_lt _ _ _ hi, val_initSeq]
      exact congrArg (fun x : Fin (n + 1) ↦ (τ.1 x : ℕ)) (Fin.ext rfl)
    · have hilast : i = Fin.last n := by
        ext
        simp only [Fin.val_last]
        have := i.isLt
        omega
      subst hilast
      rw [val_snocSeq_last]
      dsimp only
      omega

private lemma semiBaxterChildInvFun_toFun {n : ℕ} (hn : 1 ≤ n)
    (p : Σ σ : {σ : InversionSequence n // σ ∈ invSeqStabilizeSet n 1},
      Fin (semiBaxterP σ.1) ⊕ Fin (semiBaxterQ σ.1)) :
    semiBaxterChildInvFun n (semiBaxterChildToFun n hn p) = p := by
  rcases p with ⟨⟨σ, hσ⟩, sum⟩
  rcases sum with i | j
  · set y := allowedExtOrderIso σ i
    have hle : y.1 ≤ maxEntry σ := (mem_allowedExtSet.mp y.2).1
    have hx : y.1 ≤ n := hle.trans (maxEntry_lt_len hn σ).le
    have hval : (semiBaxterChildToFun n hn ⟨⟨σ, hσ⟩, Sum.inl i⟩).1 = snocSeq σ y.1 hx :=
      semiBaxterChildToFun_inl_val hn ⟨σ, hσ⟩ i hx
    have hinit : initSeq (semiBaxterChildToFun n hn ⟨⟨σ, hσ⟩, Sum.inl i⟩).1 = σ := by
      rw [hval, initSeq_snocSeq]
    have hlast :
        ((semiBaxterChildToFun n hn ⟨⟨σ, hσ⟩, Sum.inl i⟩).1 (Fin.last n) : ℕ) = y.1 := by
      rw [hval, val_snocSeq_last]
    have hle' :
        ((semiBaxterChildToFun n hn ⟨⟨σ, hσ⟩, Sum.inl i⟩).1 (Fin.last n) : ℕ) ≤
          maxEntry (initSeq (semiBaxterChildToFun n hn ⟨⟨σ, hσ⟩, Sum.inl i⟩).1) := by
      rw [hinit, hlast]
      exact hle
    dsimp only [semiBaxterChildInvFun]
    simp only [hle', ↓reduceDIte]
    exact sigma_inl_orderIso_eq hinit _ _ i hlast
  · set x := maxEntry σ + j.1 + 1
    have hx : x ≤ n := by
      have hj := j.isLt
      dsimp only at hj
      have hq := semiBaxterQ_def σ
      have := maxEntry_lt_len hn σ
      omega
    have hval : (semiBaxterChildToFun n hn ⟨⟨σ, hσ⟩, Sum.inr j⟩).1 = snocSeq σ x hx :=
      semiBaxterChildToFun_inr_val hn ⟨σ, hσ⟩ j hx
    have hinit : initSeq (semiBaxterChildToFun n hn ⟨⟨σ, hσ⟩, Sum.inr j⟩).1 = σ := by
      rw [hval, initSeq_snocSeq]
    have hlast :
        ((semiBaxterChildToFun n hn ⟨⟨σ, hσ⟩, Sum.inr j⟩).1 (Fin.last n) : ℕ) = x := by
      rw [hval, val_snocSeq_last]
    have hnot :
        ¬ ((semiBaxterChildToFun n hn ⟨⟨σ, hσ⟩, Sum.inr j⟩).1 (Fin.last n) : ℕ) ≤
          maxEntry (initSeq (semiBaxterChildToFun n hn ⟨⟨σ, hσ⟩, Sum.inr j⟩).1) := by
      rw [hinit, hlast]
      omega
    dsimp only [semiBaxterChildInvFun]
    simp only [hnot, ↓reduceDIte]
    exact sigma_inr_eq hinit (by dsimp only; rw [hinit, hlast]; dsimp only [x]; omega)

/-- Generating-tree child bijection on `(101, 201)`-avoiding inversion sequences (`n ≥ 1`):
each `σ ∈ I_{n,1}` with parameters `(p, q)` has `p` prefix-allowed children with parameters
`(i + 1, q + 1)` (`0 ≤ i < p`) and `q` record-raising children with parameters
`(p + j + 1, q - j)` (`0 ≤ j < q`). -/
def semiBaxterChildEquiv (n : ℕ) (hn : 1 ≤ n) :
    (Σ σ : {σ : InversionSequence n // σ ∈ invSeqStabilizeSet n 1},
      Fin (semiBaxterP σ.1) ⊕ Fin (semiBaxterQ σ.1)) ≃
      {τ : InversionSequence (n + 1) // τ ∈ invSeqStabilizeSet (n + 1) 1} where
  toFun := semiBaxterChildToFun n hn
  invFun := semiBaxterChildInvFun n
  left_inv := semiBaxterChildInvFun_toFun hn
  right_inv := semiBaxterChildToFun_invFun hn

theorem semiBaxterChildEquiv_inl_params {n : ℕ} (hn : 1 ≤ n)
    (σ : {σ : InversionSequence n // σ ∈ invSeqStabilizeSet n 1})
    (i : Fin (semiBaxterP σ.1)) :
    semiBaxterP (semiBaxterChildEquiv n hn ⟨σ, Sum.inl i⟩).1 = i.1 + 1 ∧
      semiBaxterQ (semiBaxterChildEquiv n hn ⟨σ, Sum.inl i⟩).1 = semiBaxterQ σ.1 + 1 := by
  have hx : (allowedExtOrderIso σ.1 i).1 ≤ n :=
    ((mem_allowedExtSet.mp (allowedExtOrderIso σ.1 i).2).1).trans (maxEntry_lt_len hn σ.1).le
  change semiBaxterP (semiBaxterChildToFun n hn ⟨σ, Sum.inl i⟩).1 = i.1 + 1 ∧
    semiBaxterQ (semiBaxterChildToFun n hn ⟨σ, Sum.inl i⟩).1 = semiBaxterQ σ.1 + 1
  rw [semiBaxterChildToFun_inl_val hn σ i hx]
  refine ⟨semiBaxterP_snocSeq_allowed' hn σ.1 i, semiBaxterQ_snocSeq_le σ.1 hx ?_⟩
  exact (mem_allowedExtSet.mp (allowedExtOrderIso σ.1 i).2).1

theorem semiBaxterChildEquiv_inr_params {n : ℕ} (hn : 1 ≤ n)
    (σ : {σ : InversionSequence n // σ ∈ invSeqStabilizeSet n 1})
    (j : Fin (semiBaxterQ σ.1)) :
    semiBaxterP (semiBaxterChildEquiv n hn ⟨σ, Sum.inr j⟩).1 = semiBaxterP σ.1 + j.1 + 1 ∧
      semiBaxterQ (semiBaxterChildEquiv n hn ⟨σ, Sum.inr j⟩).1 = semiBaxterQ σ.1 - j.1 := by
  have hx : maxEntry σ.1 + j.1 + 1 ≤ n := by
    have hj := j.isLt
    have hq := semiBaxterQ_def σ.1
    have := maxEntry_lt_len hn σ.1
    omega
  change semiBaxterP (semiBaxterChildToFun n hn ⟨σ, Sum.inr j⟩).1 = semiBaxterP σ.1 + j.1 + 1 ∧
    semiBaxterQ (semiBaxterChildToFun n hn ⟨σ, Sum.inr j⟩).1 = semiBaxterQ σ.1 - j.1
  rw [semiBaxterChildToFun_inr_val hn σ j hx]
  have hgt : maxEntry σ.1 < maxEntry σ.1 + j.1 + 1 := by omega
  refine ⟨?_, ?_⟩
  · rw [semiBaxterP_snocSeq_gt σ.1 _ hgt]
    omega
  · have hq := semiBaxterQ_def σ.1
    rw [semiBaxterQ_snocSeq_gt σ.1 _ hgt]
    have hlt := maxEntry_lt_len hn σ.1
    omega

end GeneratingTreeBijection

section BivariateKernel

/-- Bivariate generating-tree polynomial $F_n(u, v) = \sum_{\sigma \in I_{n,1}} u^{p(\sigma)}
v^{q(\sigma)}$ evaluated at `(u, v)` in any commutative ring `R` (`0` for `n = 0`). -/
def semiBaxterBiv {R : Type*} [CommRing R] (n : ℕ) (u v : R) : R :=
  if n = 0 then 0
  else ∑ σ ∈ invSeqStabilizeSet n 1, u ^ semiBaxterP σ * v ^ semiBaxterQ σ

theorem semiBaxterBiv_def {R : Type*} [CommRing R] (n : ℕ) (u v : R) :
    semiBaxterBiv n u v =
      if n = 0 then 0
      else ∑ σ ∈ invSeqStabilizeSet n 1, u ^ semiBaxterP σ * v ^ semiBaxterQ σ := by rfl

@[simp, grind =]
theorem semiBaxterBiv_zero {R : Type*} [CommRing R] (u v : R) :
    semiBaxterBiv 0 u v = 0 := by rfl

theorem semiBaxterBiv_of_pos {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (u v : R) :
    semiBaxterBiv n u v =
      ∑ σ ∈ invSeqStabilizeSet n 1, u ^ semiBaxterP σ * v ^ semiBaxterQ σ := by
  simp [semiBaxterBiv, Nat.pos_iff_ne_zero.mp hn]

@[simp, grind =]
theorem semiBaxterBiv_one {R : Type*} [CommRing R] (u v : R) :
    semiBaxterBiv 1 u v = u * v := by
  rw [semiBaxterBiv_of_pos le_rfl]
  have h1 : invSeqStabilizeSet 1 1 = {⊥} := by
    ext σ
    have hσeq : σ = (⊥ : InversionSequence 1) := by
      ext i
      fin_cases i
      have := val_le_coe σ 0
      simp only [Fin.val_zero, Nat.le_zero] at this
      exact this
    subst hσeq
    simp only [Finset.mem_singleton, mem_invSeqStabilizeSet_one_iff]
    refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨a, b, c, hab, hbc, _⟩
      exact absurd (Fin.lt_def.mp (hab.trans hbc)) (by have := c.isLt; omega)
    · rintro ⟨a, b, c, hab, hbc, _⟩
      exact absurd (Fin.lt_def.mp (hab.trans hbc)) (by have := c.isLt; omega)
  rw [h1, Finset.sum_singleton]
  have hm : maxEntry (⊥ : InversionSequence 1) = 0 := by
    rw [maxEntry_def, Finset.sup_eq_zero]
    intro i _
    exact bot_apply i
  have hp : semiBaxterP (⊥ : InversionSequence 1) = 1 := by
    rw [semiBaxterP_def, show allowedExtSet (⊥ : InversionSequence 1) = {0} from by
      ext x
      simp only [mem_allowedExtSet, hm, Nat.le_zero, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun a b hab ↦ absurd (Fin.lt_def.mp hab) (by omega)⟩⟩,
      Finset.card_singleton]
  have hq : semiBaxterQ (⊥ : InversionSequence 1) = 1 := by
    rw [semiBaxterQ_def, hm]
  rw [hp, hq, pow_one, pow_one]

theorem semiBaxterBiv_one_one {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    semiBaxterBiv n (1 : R) 1 = ((invSeqStabilizeSet n 1).card : R) := by
  rw [semiBaxterBiv_of_pos hn]
  simp

private lemma geom_prefix_sum {R : Type*} [CommRing R] (u : R) (p : ℕ) :
    (1 - u) * ∑ i : Fin p, u ^ (i.1 + 1) = u - u ^ (p + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

private lemma geom_biv_sum {R : Type*} [CommRing R] (u v : R) (q : ℕ) :
    (v - u) * ∑ j : Fin q, u ^ (j.1 + 1) * v ^ (q - j.1) = u * v * (v ^ q - u ^ q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fin.sum_univ_succ, mul_add]
    have hshift :
        ∑ j : Fin q, u ^ ((j.succ).1 + 1) * v ^ (q + 1 - (j.succ).1) =
          u * ∑ j : Fin q, u ^ (j.1 + 1) * v ^ (q - j.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_succ, Nat.add_sub_add_right]
      ring
    rw [hshift, mul_left_comm (v - u) u, ih]
    simp only [Fin.val_zero, zero_add, Nat.sub_zero, pow_one]
    ring

/-- Exact bivariate polynomial kernel recurrence for `I_{n,1}` (`n ≥ 1`):
`(1 - u)(v - u) F_{n+1}(u, v) + u v (v - 1) F_n(u, v) =
  u v ((v - u) F_n(1, v) - (1 - u) F_n(u, u))`. -/
theorem semiBaxterBiv_succ_mul {R : Type*} [CommRing R] (u v : R) {n : ℕ} (hn : 1 ≤ n) :
    (1 - u) * (v - u) * semiBaxterBiv (n + 1) u v + u * v * (v - 1) * semiBaxterBiv n u v =
      u * v * ((v - u) * semiBaxterBiv n 1 v - (1 - u) * semiBaxterBiv n u u) := by
  rw [semiBaxterBiv_of_pos (by omega : 1 ≤ n + 1), semiBaxterBiv_of_pos hn,
    semiBaxterBiv_of_pos hn, semiBaxterBiv_of_pos hn]
  let f : {τ : InversionSequence (n + 1) // τ ∈ invSeqStabilizeSet (n + 1) 1} → R :=
    fun τ ↦ u ^ semiBaxterP τ.1 * v ^ semiBaxterQ τ.1
  have hsum_eq :
      (∑ τ ∈ invSeqStabilizeSet (n + 1) 1, u ^ semiBaxterP τ * v ^ semiBaxterQ τ) =
        ∑ τ : {τ : InversionSequence (n + 1) // τ ∈ invSeqStabilizeSet (n + 1) 1}, f τ := by
    rw [← Finset.sum_coe_sort (invSeqStabilizeSet (n + 1) 1)]
  have hsplit :
      (∑ τ : {τ : InversionSequence (n + 1) // τ ∈ invSeqStabilizeSet (n + 1) 1}, f τ) =
        ∑ σ : {σ : InversionSequence n // σ ∈ invSeqStabilizeSet n 1},
          ((∑ i : Fin (semiBaxterP σ.1), u ^ (i.1 + 1) * v ^ (semiBaxterQ σ.1 + 1)) +
            ∑ j : Fin (semiBaxterQ σ.1), u ^ (semiBaxterP σ.1 + j.1 + 1) *
              v ^ (semiBaxterQ σ.1 - j.1)) := by
    rw [← Equiv.sum_comp (semiBaxterChildEquiv n hn)]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨hp, hq⟩ := semiBaxterChildEquiv_inl_params hn σ i
      simp [f, hp, hq]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      obtain ⟨hp, hq⟩ := semiBaxterChildEquiv_inr_params hn σ j
      simp [f, hp, hq]
  have hsplit_finset :
      (∑ σ : {σ : InversionSequence n // σ ∈ invSeqStabilizeSet n 1},
          ((∑ i : Fin (semiBaxterP σ.1), u ^ (i.1 + 1) * v ^ (semiBaxterQ σ.1 + 1)) +
            ∑ j : Fin (semiBaxterQ σ.1), u ^ (semiBaxterP σ.1 + j.1 + 1) *
              v ^ (semiBaxterQ σ.1 - j.1))) =
        ∑ σ ∈ invSeqStabilizeSet n 1,
          ((∑ i : Fin (semiBaxterP σ), u ^ (i.1 + 1) * v ^ (semiBaxterQ σ + 1)) +
            ∑ j : Fin (semiBaxterQ σ), u ^ (semiBaxterP σ + j.1 + 1) *
              v ^ (semiBaxterQ σ - j.1)) :=
    Finset.sum_coe_sort (invSeqStabilizeSet n 1)
      (fun σ : InversionSequence n ↦
        (∑ i : Fin (semiBaxterP σ), u ^ (i.1 + 1) * v ^ (semiBaxterQ σ + 1)) +
          ∑ j : Fin (semiBaxterQ σ), u ^ (semiBaxterP σ + j.1 + 1) *
            v ^ (semiBaxterQ σ - j.1))
  rw [hsum_eq, hsplit, hsplit_finset, Finset.mul_sum]
  rw [Finset.mul_sum (invSeqStabilizeSet n 1) _ (u * v * (v - 1))]
  rw [← Finset.sum_add_distrib]
  rw [Finset.mul_sum (invSeqStabilizeSet n 1) _ (v - u)]
  rw [Finset.mul_sum (invSeqStabilizeSet n 1) _ (1 - u)]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hL :
      (1 - u) * (v - u) * ∑ i : Fin (semiBaxterP σ), u ^ (i.1 + 1) * v ^ (semiBaxterQ σ + 1) =
        (v - u) * v ^ (semiBaxterQ σ + 1) * (u - u ^ (semiBaxterP σ + 1)) := by
    rw [← Finset.sum_mul, mul_assoc (1 - u), mul_comm (v - u), ← mul_assoc (1 - u),
      ← geom_prefix_sum u (semiBaxterP σ)]
    ring
  have hR :
      (1 - u) * (v - u) *
          ∑ j : Fin (semiBaxterQ σ), u ^ (semiBaxterP σ + j.1 + 1) *
            v ^ (semiBaxterQ σ - j.1) =
        (1 - u) * u ^ semiBaxterP σ *
          (u * v * (v ^ semiBaxterQ σ - u ^ semiBaxterQ σ)) := by
    have hpow :
        ∑ j : Fin (semiBaxterQ σ), u ^ (semiBaxterP σ + j.1 + 1) *
            v ^ (semiBaxterQ σ - j.1) =
          u ^ semiBaxterP σ *
            ∑ j : Fin (semiBaxterQ σ), u ^ (j.1 + 1) * v ^ (semiBaxterQ σ - j.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add, pow_add, pow_one]
      ring
    rw [hpow, mul_left_comm ((1 - u) * (v - u)) (u ^ semiBaxterP σ),
      mul_assoc (1 - u), geom_biv_sum]
    ring
  rw [mul_add, hL, hR]
  simp only [one_pow, one_mul, pow_succ]
  ring

end BivariateKernel

end Papers.arxiv_2608_24476
