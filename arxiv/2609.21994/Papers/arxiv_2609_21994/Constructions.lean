module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Run Zheng, "Minimum distances of primitive narrow-sense BCH codes via good zero-sets",
arXiv:2609.21994 (v2), https://arxiv.org/abs/2609.21994v2. Original paper copyright (c) 2026 Run
Zheng, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2609_21994.Defs

import Mathlib.FieldTheory.Separable

/-!
# Power Preimage, Shifted Inverse, and Special Polynomial Constructions

This module formalizes the $v$-th-power preimage, shifted inverse, and special polynomial
constructions of $\mathbb{F}_q$-good zero-sets from Section IV.2--IV.4 (and the Appendix) of Run
Zheng, *"Minimum distances of primitive narrow-sense BCH codes via good zero-sets"*
(`arXiv:2609.21994v2`):

1. **$v$-th-power preimage construction (`card_roots_X_pow_sub_C_and_disjoint`,
   `isGoodZeroSet_pow_preimage`)**: Kummer root-fiber decomposition in $\mathbb{F}_{q^h} /
   \mathbb{F}_{q^s}$ for $v \mid (q^h - 1) / (q^s - 1)$ and preservation of $\mathbb{F}_q$-good
   zero-sets under $x \mapsto x^v$ preimages with cardinality $1 + v(|\mathcal{A}| - 1)$.
2. **Shifted inverse construction (`isGoodZeroSet_shiftedInv`)**: transforming a strict
   $\mathbb{F}_q$-good zero-set $\mathcal{A}$ via $\alpha \mapsto (\alpha - \beta)^{-1}$ and
   adjoining $0$ when $(\alpha - \beta)^{|\mathcal{A}| - 1} \in \mathbb{F}_q^*$ for all
   $\alpha \in \mathcal{A}$.
3. **Special polynomial construction (`isGoodZeroSet_specialPoly`)**: constructing an
   $\mathbb{F}_q$-good zero-set $\{0\} \cup \{\alpha : U(\alpha) = 0\}$ of cardinality
   $\deg(U) + 1$ from a completely splitting polynomial $U(x) = \beta + x^r H(x)^p$ with
   $\beta \neq 0$, $p \nmid r$, and $H$ monic.

## Main declarations

* `Papers.arxiv_2609_21994.card_roots_X_pow_sub_C_and_disjoint`: `v` distinct nonzero roots and
  pairwise disjoint fibers of `x ^ v - α = 0` for `α ∈ F_{q^s}^*` and
  `v ∣ (q ^ h - 1) / (q ^ s - 1)`.
* `Papers.arxiv_2609_21994.isGoodZeroSet_pow_preimage`: `F`-good zero-set structure and
  cardinality `1 + v * (A.card - 1)` for `{x ∈ F_{q^h} | x ^ v ∈ A}`.
* `Papers.arxiv_2609_21994.isGoodZeroSet_shiftedInv`: `F`-good zero-set structure and
  cardinality `A.card + 1` for `insert 0 (A.image fun α ↦ (α - β)⁻¹)`.
* `Papers.arxiv_2609_21994.isGoodZeroSet_specialPoly`: `F`-good zero-set structure and
  cardinality `U.natDegree + 1` for `insert 0 (C β + X ^ r * H ^ p).roots.toFinset`.

## Source correspondence

* `submission_version.tex` (`arXiv:2609.21994v2`):
  * Lemma 3: `card_roots_X_pow_sub_C_and_disjoint`.
  * Theorem 3: `isGoodZeroSet_pow_preimage`.
  * Theorem 4: `isGoodZeroSet_shiftedInv`.
  * Theorem 5: `isGoodZeroSet_specialPoly`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_21994

open Finset Polynomial

/-! ### 1. $v$-th-Power Preimage Construction -/

section PowerPreimage

/-- **Kummer root-fiber decomposition in finite field extensions**: for a finite extension `K / F`
with `Module.finrank F K = h`, a divisor `s ∣ h`, and a positive divisor
`v ∣ (Fintype.card K - 1) / (Fintype.card F ^ s - 1)`, for every nonzero element `α` of
`IntermediateField.frobeniusPow F K s`, the polynomial `X ^ v - C α` has `v` distinct nonzero
roots in `K`, and distinct nonzero elements `α ≠ α'` of `IntermediateField.frobeniusPow F K s`
have disjoint `v`-th-power fibers in `K`. -/
theorem card_roots_X_pow_sub_C_and_disjoint {F K : Type*} [Field F] [Fintype F]
    [Field K] [Fintype K] [DecidableEq K] [Algebra F K]
    {s h : ℕ} (hsh : s ∣ h) (hh : Module.finrank F K = h)
    {v : ℕ} (hv_pos : 0 < v)
    (hv_dvd : v ∣ (Fintype.card K - 1) / (Fintype.card F ^ s - 1)) :
    let E := IntermediateField.frobeniusPow F K s
    (∀ α ∈ E, α ≠ 0 → (X ^ v - C α : K[X]).roots.Nodup ∧
        (X ^ v - C α : K[X]).roots.card = v ∧
        (0 : K) ∉ (X ^ v - C α : K[X]).roots) ∧
      (∀ α ∈ E, α ≠ 0 → ∀ α' ∈ E, α' ≠ 0 → α ≠ α' →
        Disjoint (Finset.univ.filter fun x : K ↦ x ^ v - α = 0)
          (Finset.univ.filter fun x : K ↦ x ^ v - α' = 0)) := by
  intro E
  have hE_card : Nat.card E = Fintype.card F ^ s := by
    rw [IntermediateField.natCard_frobeniusPow_of_dvd (hh ▸ hsh), Nat.card_eq_fintype_card]
  have hv_dvd' : v ∣ (Nat.card K - 1) / (Nat.card E - 1) := by
    rw [Nat.card_eq_fintype_card, hE_card]
    exact hv_dvd
  constructor
  · intro α hαE hα0
    have hfib : (Finset.univ.filter fun x : K ↦ x ^ v = α).card = v :=
      FiniteField.card_roots_X_pow_sub_C E hv_pos hv_dvd' hαE hα0
    have hpoly_ne : (X ^ v - C α : K[X]) ≠ 0 := X_pow_sub_C_ne_zero hv_pos α
    have hpoly_deg : (X ^ v - C α : K[X]).natDegree = v := natDegree_X_pow_sub_C (n := v) (a := α)
    have hsub : (Finset.univ.filter fun x : K ↦ x ^ v = α) ⊆
        (X ^ v - C α : K[X]).roots.toFinset := fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Multiset.mem_toFinset, mem_roots hpoly_ne, IsRoot.def, eval_sub, eval_pow, eval_X,
        eval_C, hx, sub_self]
    have hle1 : v ≤ (X ^ v - C α : K[X]).roots.toFinset.card :=
      hfib.symm.trans_le (Finset.card_le_card hsub)
    have hle2 : (X ^ v - C α : K[X]).roots.toFinset.card ≤ (X ^ v - C α : K[X]).roots.card :=
      Multiset.toFinset_card_le _
    have hle3 : (X ^ v - C α : K[X]).roots.card ≤ v :=
      (card_roots' (X ^ v - C α : K[X])).trans_eq hpoly_deg
    have hcard_roots : (X ^ v - C α : K[X]).roots.card = v := le_antisymm hle3 (hle1.trans hle2)
    have hcard_fin : (X ^ v - C α : K[X]).roots.toFinset.card = v :=
      le_antisymm (hle2.trans hle3) hle1
    have hnodup : (X ^ v - C α : K[X]).roots.Nodup :=
      Multiset.dedup_eq_self.mp (Multiset.eq_of_le_of_card_le
        (Multiset.dedup_le (X ^ v - C α : K[X]).roots)
        (by simpa [Multiset.card_toFinset] using (hcard_roots.trans hcard_fin.symm).le))
    have h0_not : (0 : K) ∉ (X ^ v - C α : K[X]).roots := by
      rw [mem_roots hpoly_ne, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C,
        zero_pow hv_pos.ne', zero_sub]
      exact neg_ne_zero.mpr hα0
    exact ⟨hnodup, hcard_roots, h0_not⟩
  · intro α _ _ α' _ _ hne
    exact Finset.disjoint_left.mpr fun x hx hx' ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_zero] at hx hx'
      exact hne (hx.symm.trans hx')

/-- **$v$-th-power preimage construction**: for a finite extension `K / F` with
`Module.finrank F K = h`, a divisor `s ∣ h`, a positive divisor
`v ∣ (Fintype.card K - 1) / (Fintype.card F ^ s - 1)`, and an `F`-good zero-set `A : Finset K`
contained in `IntermediateField.frobeniusPow F K s`, the preimage
`A⁺ = {x : K | x ^ v ∈ A}` is an `F`-good zero-set with `A⁺.card = 1 + v * (A.card - 1)`. -/
theorem isGoodZeroSet_pow_preimage {F K : Type*} [Field F] [Fintype F]
    [Field K] [Fintype K] [DecidableEq K] [Algebra F K]
    {s h : ℕ} (hsh : s ∣ h) (hh : Module.finrank F K = h)
    {v : ℕ} (hv_pos : 0 < v)
    (hv_dvd : v ∣ (Fintype.card K - 1) / (Fintype.card F ^ s - 1))
    {A : Finset K} (hAE : ∀ a ∈ A, a ∈ IntermediateField.frobeniusPow F K s)
    (hA : IsGoodZeroSet F A) :
    let Aplus : Finset K := Finset.univ.filter fun x : K ↦ x ^ v ∈ A
    IsGoodZeroSet F Aplus ∧ Aplus.card = 1 + v * (A.card - 1) := by
  intro Aplus
  have hAplus_def : Aplus = Finset.univ.filter (fun x : K ↦ x ^ v ∈ A) := rfl
  rcases hA with ⟨h0A, lam, hlam0, hderiv⟩
  let E := IntermediateField.frobeniusPow F K s
  have hE_card : Nat.card E = Fintype.card F ^ s := by
    rw [IntermediateField.natCard_frobeniusPow_of_dvd (hh ▸ hsh), Nat.card_eq_fintype_card]
  have hv_dvd' : v ∣ (Nat.card K - 1) / (Nat.card E - 1) := by
    rw [Nat.card_eq_fintype_card, hE_card]
    exact hv_dvd
  have h0_mem : (0 : K) ∈ Aplus := by
    rw [hAplus_def]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_pow hv_pos.ne']
    exact h0A
  let fib : K → Finset K := fun α ↦ Finset.univ.filter fun x : K ↦ x ^ v = α
  have hfib_card : ∀ α ∈ A.erase 0, (fib α).card = v := fun α hα ↦ by
    obtain ⟨hα0, hαA⟩ := Finset.mem_erase.mp hα
    exact FiniteField.card_roots_X_pow_sub_C E hv_pos hv_dvd' (hAE α hαA) hα0
  have hAplus_eq : Aplus = insert 0 ((A.erase 0).biUnion fib) := by
    ext x
    rw [hAplus_def]
    simp only [fib, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr ⟨x ^ v, ⟨pow_ne_zero v hx0, hx⟩, rfl⟩
    · rintro (rfl | ⟨α, ⟨_, hαA⟩, rfl⟩)
      · rw [zero_pow hv_pos.ne']; exact h0A
      · exact hαA
  have h0_not : (0 : K) ∉ (A.erase 0).biUnion fib := by
    rw [Finset.mem_biUnion]
    rintro ⟨α, hα, hx⟩
    dsimp only [fib] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_pow hv_pos.ne'] at hx
    exact (Finset.mem_erase.mp hα).1 hx.symm
  have hdisj : Set.PairwiseDisjoint (A.erase 0 : Set K) fib := by
    intro α₁ _ α₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      dsimp only [fib] at hx₁ hx₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      exact hne (hx₁.symm.trans hx₂)
  have hcard : Aplus.card = 1 + v * (A.card - 1) := by
    rw [hAplus_eq, Finset.card_insert_of_notMem h0_not, Finset.card_biUnion hdisj]
    have hsum : ∑ α ∈ A.erase 0, (fib α).card = ∑ _α ∈ A.erase 0, v :=
      Finset.sum_congr rfl fun α hα ↦ hfib_card α hα
    rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0A]
    ring
  let Q : K[X] := X * (Polynomial.vanishingPoly (A.erase 0)).comp (X ^ v)
  have hPAplus_eq : Polynomial.vanishingPoly Aplus = Q := by
    have hcomp_monic : ((Polynomial.vanishingPoly (A.erase 0)).comp (X ^ v)).Monic :=
      (Polynomial.vanishingPoly_monic (A.erase 0)).comp (monic_X_pow v) (by simp [hv_pos.ne'])
    have hQ_monic : Q.Monic := (monic_X).mul hcomp_monic
    have hcomp_deg : ((Polynomial.vanishingPoly (A.erase 0)).comp (X ^ v)).natDegree =
        v * (A.card - 1) := by
      rw [natDegree_comp, Polynomial.natDegree_vanishingPoly, natDegree_X_pow,
        Finset.card_erase_of_mem h0A, mul_comm]
    have hQ_deg : Q.natDegree = Aplus.card := by
      rw [natDegree_mul X_ne_zero hcomp_monic.ne_zero, natDegree_X, hcomp_deg, hcard]
    have hQ_roots : ∀ x ∈ Aplus, Q.eval x = 0 := by
      intro x hx
      rw [hAplus_eq, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · simp [Q]
      · rw [Finset.mem_biUnion] at hx
        obtain ⟨α, hα, hxα⟩ := hx
        dsimp only [fib] at hxα
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxα
        simp only [Q, eval_mul, eval_X, eval_comp, eval_pow, hxα]
        have hev0 : (Polynomial.vanishingPoly (A.erase 0)).eval α = 0 := by
          rw [Polynomial.vanishingPoly_eval]
          exact Finset.prod_eq_zero hα (sub_self α)
        rw [hev0, mul_zero]
    exact (Polynomial.vanishingPoly_eq_of_monic_of_roots hQ_monic hQ_deg hQ_roots).symm
  have hPA_eq : Polynomial.vanishingPoly A = X * Polynomial.vanishingPoly (A.erase 0) := by
    conv_lhs =>
      rw [← Finset.insert_erase h0A, Polynomial.vanishingPoly_insert (Finset.notMem_erase 0 A),
        C_0, sub_zero]
  have hvF_ne : (v : F) ≠ 0 := by
    intro hv0
    obtain ⟨p, hchar⟩ := CharP.exists F
    have hp : Nat.Prime p :=
      (CharP.char_is_prime_or_zero F p).resolve_right (CharP.char_ne_zero_of_finite F p)
    have hpv : p ∣ v := (CharP.cast_eq_zero_iff F p v).mp hv0
    have hEs_sub : Fintype.card F ^ s - 1 ∣ Fintype.card K - 1 := by
      obtain ⟨m, rfl⟩ := hsh
      rw [Module.card_eq_pow_finrank (K := F) (V := K), hh, pow_mul]
      simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Fintype.card F ^ s) 1 m
    have hvK : v ∣ Fintype.card K - 1 := hv_dvd.trans (Nat.div_dvd_of_dvd hEs_sub)
    have hpK : p ∣ Fintype.card K - 1 := hpv.trans hvK
    have hpF : p ∣ Fintype.card F :=
      (CharP.cast_eq_zero_iff F p (Fintype.card F)).mp (_root_.FiniteField.cast_card_eq_zero F)
    have hK_card : Fintype.card K = Fintype.card F ^ h := by
      rw [Module.card_eq_pow_finrank (K := F) (V := K), hh]
    have hh_pos : 0 < h := hh ▸ Module.finrank_pos
    have hpKh : p ∣ Fintype.card K := by
      rw [hK_card]
      exact hpF.trans (dvd_pow_self _ hh_pos.ne')
    have hp1 : p ∣ 1 := by
      have hK_pos : 1 ≤ Fintype.card K := Fintype.card_pos
      exact (Nat.dvd_add_right hpK).mp (by rwa [Nat.sub_add_cancel hK_pos])
    exact hp.not_dvd_one hp1
  refine ⟨⟨h0_mem, lam, hlam0, fun γ hγ ↦ ?_⟩, hcard⟩
  have hQ_deriv : Q.derivative = (Polynomial.vanishingPoly (A.erase 0)).comp (X ^ v) +
      X * (C (v : K) * X ^ (v - 1) *
        (Polynomial.vanishingPoly (A.erase 0)).derivative.comp (X ^ v)) := by
    simp only [Q, derivative_mul, derivative_X, one_mul, derivative_comp, derivative_X_pow]
  by_cases hγ0 : γ = 0
  · subst hγ0
    obtain ⟨c0, hc0, hca0⟩ := hderiv 0 h0A
    refine ⟨c0, hc0, ?_⟩
    have hdA0 : (Polynomial.vanishingPoly A).derivative.eval 0 =
        (Polynomial.vanishingPoly (A.erase 0)).eval 0 := by
      rw [hPA_eq, derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul,
        add_zero]
    rw [hPAplus_eq, hQ_deriv, eval_add, eval_mul, eval_X, zero_mul, add_zero, eval_comp,
      eval_pow, eval_X, zero_pow hv_pos.ne', ← hdA0, hca0]
  · have hγ_pow : γ ^ v ∈ A.erase 0 := by
      rw [hAplus_def] at hγ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
      exact Finset.mem_erase.mpr ⟨pow_ne_zero v hγ0, hγ⟩
    obtain ⟨cγ, hcγ, hcaγ⟩ := hderiv (γ ^ v) (Finset.mem_erase.mp hγ_pow).2
    refine ⟨(v : F) * cγ, mul_ne_zero hvF_ne hcγ, ?_⟩
    have hev0 : (Polynomial.vanishingPoly (A.erase 0)).eval (γ ^ v) = 0 := by
      rw [Polynomial.vanishingPoly_eval]
      exact Finset.prod_eq_zero hγ_pow (sub_self (γ ^ v))
    have hdAγ : (Polynomial.vanishingPoly A).derivative.eval (γ ^ v) =
        γ ^ v * (Polynomial.vanishingPoly (A.erase 0)).derivative.eval (γ ^ v) := by
      rw [hPA_eq, derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, hev0,
        zero_add]
    have hγv : γ * γ ^ (v - 1) = γ ^ v := by rw [← pow_succ', Nat.sub_add_cancel hv_pos]
    rw [hPAplus_eq, hQ_deriv, eval_add, eval_comp, eval_pow, eval_X, hev0, zero_add,
      eval_mul, eval_X, eval_mul, eval_mul, eval_C, eval_pow, eval_X, eval_comp, eval_pow,
      eval_X]
    calc
      γ * ((v : K) * γ ^ (v - 1) *
          (Polynomial.vanishingPoly (A.erase 0)).derivative.eval (γ ^ v))
          = (v : K) * ((γ * γ ^ (v - 1)) *
              (Polynomial.vanishingPoly (A.erase 0)).derivative.eval (γ ^ v)) := by ring
      _ = (v : K) * (Polynomial.vanishingPoly A).derivative.eval (γ ^ v) := by rw [hγv, ← hdAγ]
      _ = (v : K) * (lam * algebraMap F K cγ) := by rw [hcaγ]
      _ = lam * algebraMap F K ((v : F) * cγ) := by rw [map_mul, map_natCast]; ring

end PowerPreimage

/-! ### 2. Shifted Inverse Construction -/

section ShiftedInverse

/-- **Shifted inverse construction**: if `A : Finset K` is a strict `F`-good zero-set and
`β : K` satisfies `β ∉ A` and `(α - β) ^ (A.card - 1) ∈ algebraMap F K '' {c : F | c ≠ 0}` for
all `α ∈ A`, then `insert 0 (A.image fun α ↦ (α - β)⁻¹)` is an `F`-good zero-set of
cardinality `A.card + 1`. -/
theorem isGoodZeroSet_shiftedInv {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K]
    {A : Finset K} (hA : IsStrictGoodZeroSet F A) {β : K} (hβ : β ∉ A)
    (hpow : ∀ α ∈ A, ∃ c : F, c ≠ 0 ∧ (α - β) ^ (A.card - 1) = algebraMap F K c) :
    let Aplus : Finset K := insert 0 (A.image fun α ↦ (α - β)⁻¹)
    IsGoodZeroSet F Aplus ∧ Aplus.card = A.card + 1 := by
  intro Aplus
  rcases hA with ⟨h0A, hderiv⟩
  let y : K → K := fun α ↦ (α - β)⁻¹
  have hAplus_def : Aplus = insert 0 (A.image y) := rfl
  have hsub_ne : ∀ α ∈ A, α - β ≠ 0 := fun α hα h ↦ hβ (sub_eq_zero.mp h ▸ hα)
  have hy_ne : ∀ α ∈ A, y α ≠ 0 := fun α hα ↦ inv_ne_zero (hsub_ne α hα)
  have hy_inj : Set.InjOn y (A : Set K) := fun α₁ _ α₂ _ h ↦
    sub_left_injective (inv_injective h)
  have h0_not : (0 : K) ∉ A.image y := by
    rw [Finset.mem_image]
    rintro ⟨α, hα, h⟩
    exact hy_ne α hα h
  have hcard : Aplus.card = A.card + 1 := by
    rw [hAplus_def, Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injOn hy_inj]
  let lam : K := (Polynomial.vanishingPoly Aplus).derivative.eval 0
  have h0_mem : (0 : K) ∈ Aplus := by rw [hAplus_def]; exact Finset.mem_insert_self 0 _
  have hlam0 : lam ≠ 0 := Polynomial.derivative_vanishingPoly_eval_ne_zero h0_mem
  have hlam_eq : lam = ∏ θ ∈ A, (β - θ)⁻¹ := by
    rw [show lam = (Polynomial.vanishingPoly Aplus).derivative.eval 0 from rfl,
      Polynomial.derivative_vanishingPoly_eval h0_mem, hAplus_def, Finset.erase_insert h0_not,
      Finset.prod_image (fun α₁ h₁ α₂ h₂ h ↦ hy_inj h₁ h₂ h)]
    refine Finset.prod_congr rfl fun θ _ ↦ ?_
    dsimp only [y]
    rw [zero_sub, ← inv_neg, neg_sub]
  refine ⟨⟨by rw [hAplus_def]; exact Finset.mem_insert_self 0 _, lam, hlam0, fun γ hγ ↦ ?_⟩, hcard⟩
  rw [hAplus_def] at hγ
  rcases Finset.mem_insert.mp hγ with rfl | hγ_img
  · exact ⟨1, one_ne_zero, by rw [map_one, mul_one]⟩
  · obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hγ_img
    obtain ⟨c₁, hc₁, hca₁⟩ := hderiv α hα
    obtain ⟨c₂, hc₂, hca₂⟩ := hpow α hα
    have hαβ : α - β ≠ 0 := hsub_ne α hα
    have hcard_erase : (A.erase α).card = A.card - 1 := Finset.card_erase_of_mem hα
    have herase_img : (Aplus.erase (y α)) = insert 0 ((A.erase α).image y) := by
      rw [hAplus_def]
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨hz, rfl | ⟨θ, hθ, rfl⟩⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨θ, ⟨fun h ↦ hz (h ▸ rfl), hθ⟩, rfl⟩
      · rintro (rfl | ⟨θ, ⟨hθ, hθA⟩, rfl⟩)
        · exact ⟨(hy_ne α hα).symm, Or.inl rfl⟩
        · exact ⟨fun h ↦ hθ (hy_inj hθA hα h), Or.inr ⟨θ, hθA, rfl⟩⟩
    have h0_not_erase : (0 : K) ∉ (A.erase α).image y :=
      fun h ↦ h0_not (Finset.image_subset_image (Finset.erase_subset α A) h)
    have hd_yα : (Polynomial.vanishingPoly Aplus).derivative.eval (y α) =
        y α * ∏ θ ∈ A.erase α, (y α - y θ) := by
      rw [Polynomial.derivative_vanishingPoly_eval
          (by rw [hAplus_def]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem y hα)),
        herase_img, Finset.prod_insert h0_not_erase, sub_zero,
        Finset.prod_image (fun θ₁ h₁ θ₂ h₂ h ↦
          hy_inj (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂) h)]
    have hprod_rel : (Polynomial.vanishingPoly Aplus).derivative.eval (y α) *
        (α - β) ^ (A.card - 1) = -lam * (Polynomial.vanishingPoly A).derivative.eval α := by
      rw [hd_yα, ← hcard_erase, ← Finset.prod_const, mul_assoc, ← Finset.prod_mul_distrib]
      have hterm : ∏ θ ∈ A.erase α, (y α - y θ) * (α - β) =
          (∏ θ ∈ A.erase α, (α - θ)) * (∏ θ ∈ A.erase α, (β - θ)⁻¹) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun θ hθ ↦ ?_
        have hθβ : θ - β ≠ 0 := hsub_ne θ (Finset.mem_of_mem_erase hθ)
        have hβθ : β - θ ≠ 0 := by rw [← neg_sub θ β]; exact neg_ne_zero.mpr hθβ
        dsimp only [y]
        field_simp [hαβ, hθβ, hβθ]
        ring
      have hlam_split : lam = (β - α)⁻¹ * ∏ θ ∈ A.erase α, (β - θ)⁻¹ := by
        rw [hlam_eq, ← Finset.prod_erase_mul A (fun θ ↦ (β - θ)⁻¹) hα, mul_comm]
      rw [hterm, ← Polynomial.derivative_vanishingPoly_eval hα, hlam_split]
      dsimp only [y]
      have hβα : β - α = -(α - β) := (neg_sub α β).symm
      rw [hβα, inv_neg]
      ring
    rw [hca₁, hca₂] at hprod_rel
    have hc₂K : algebraMap F K c₂ ≠ 0 := fun h ↦ hc₂
      ((algebraMap F K).injective (h.trans (map_zero (algebraMap F K)).symm))
    refine ⟨-c₁ * c₂⁻¹, mul_ne_zero (neg_ne_zero.mpr hc₁) (inv_ne_zero hc₂), ?_⟩
    rw [map_mul, map_neg, map_inv₀]
    field_simp [hc₂K]
    linear_combination hprod_rel

end ShiftedInverse

/-! ### 3. Special Polynomial Construction -/

section SpecialPolynomial

/-- **Special polynomial construction**: for a prime `p`, a field extension `K / F` with
`[Algebra (ZMod p) F] [Algebra (ZMod p) K]`, `β : K` (`β ≠ 0`), a positive integer `r` not
divisible by `p`, and a monic polynomial `H : K[X]`, if `U = C β + X ^ r * H ^ p` splits
completely over `K`, then `A = insert 0 U.roots.toFinset` is an `F`-good zero-set of cardinality
`U.natDegree + 1`. -/
theorem isGoodZeroSet_specialPoly {p : ℕ} [Fact p.Prime]
    {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K]
    [Algebra (ZMod p) F] [Algebra (ZMod p) K]
    {β : K} (hβ : β ≠ 0) {r : ℕ} (hr_pos : 0 < r) (hr_ndvd : ¬ p ∣ r)
    {H : K[X]} (hH : H.Monic) (hU : (C β + X ^ r * H ^ p : K[X]).Splits) :
    let A : Finset K := insert 0 (C β + X ^ r * H ^ p : K[X]).roots.toFinset
    IsGoodZeroSet F A ∧ A.card = (C β + X ^ r * H ^ p : K[X]).natDegree + 1 := by
  intro A
  have instCharK : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have instCharF : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  let U : K[X] := C β + X ^ r * H ^ p
  have hA_def : A = insert 0 U.roots.toFinset := rfl
  have hXH_monic : (X ^ r * H ^ p : K[X]).Monic := (monic_X_pow r).mul (hH.pow p)
  have hXH_deg : (X ^ r * H ^ p : K[X]).natDegree = r + p * H.natDegree := by
    rw [natDegree_mul (pow_ne_zero r X_ne_zero) (hH.pow p).ne_zero, natDegree_X_pow,
      hH.natDegree_pow]
  have hdeg_lt : (C β : K[X]).natDegree < (X ^ r * H ^ p : K[X]).natDegree := by
    rw [natDegree_C, hXH_deg]
    omega
  have hU_monic : U.Monic := by
    rw [show U = X ^ r * H ^ p + C β from add_comm _ _]
    exact hXH_monic.add_of_left (degree_lt_degree hdeg_lt)
  have hU_deriv : U.derivative = C (r : K) * X ^ (r - 1) * H ^ p := by
    have hHp_deriv : (H ^ p).derivative = 0 := by
      rw [derivative_pow, CharP.cast_eq_zero, C_0, zero_mul, zero_mul]
    simp only [U, derivative_add, derivative_C, zero_add, derivative_mul, derivative_X_pow,
      hHp_deriv, mul_zero, add_zero]
  have hrK_ne : (r : K) ≠ 0 := fun h ↦ hr_ndvd ((CharP.cast_eq_zero_iff K p r).mp h)
  have hrF_ne : (r : F) ≠ 0 := fun h ↦ hr_ndvd ((CharP.cast_eq_zero_iff F p r).mp h)
  have hroot_deriv : ∀ α ∈ U.roots, α ≠ 0 ∧ α * U.derivative.eval α = -(r : K) * β := by
    intro α hα
    rw [mem_roots hU_monic.ne_zero, IsRoot.def] at hα
    have hev : β + α ^ r * (H.eval α) ^ p = 0 := by
      simpa [U] using hα
    have hprod : α ^ r * (H.eval α) ^ p = -β := eq_neg_of_add_eq_zero_right hev
    have hα0 : α ≠ 0 := by
      rintro rfl
      rw [zero_pow hr_pos.ne', zero_mul] at hprod
      exact hβ (neg_eq_zero.mp hprod.symm)
    have hαr : α * α ^ (r - 1) = α ^ r := by rw [← pow_succ', Nat.sub_add_cancel hr_pos]
    refine ⟨hα0, ?_⟩
    rw [hU_deriv]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    calc
      α * ((r : K) * α ^ (r - 1) * (H.eval α) ^ p)
          = (r : K) * ((α * α ^ (r - 1)) * (H.eval α) ^ p) := by ring
      _ = (r : K) * (-β) := by rw [hαr, hprod]
      _ = -(r : K) * β := by ring
  have hU_splits : U.Splits := hU
  have hU_nodup : U.roots.Nodup := by
    refine nodup_roots (isCoprime_of_irreducible_dvd
      (not_and_of_not_left _ hU_monic.ne_zero) fun q hq_irr hq_dvd hq_deriv ↦ ?_)
    have hq_splits : q.Splits := hU_splits.of_dvd hU_monic.ne_zero hq_dvd
    obtain ⟨α, hα_root⟩ := hq_splits.exists_eval_eq_zero hq_irr.degree_pos.ne'
    have hXα_dvd : X - C α ∣ q := dvd_iff_isRoot.mpr hα_root
    have hα_U : α ∈ U.roots :=
      (mem_roots hU_monic.ne_zero).mpr (dvd_iff_isRoot.mp (hXα_dvd.trans hq_dvd))
    have hderiv_zero : U.derivative.eval α = 0 :=
      dvd_iff_isRoot.mp (hXα_dvd.trans hq_deriv)
    obtain ⟨_, hmul⟩ := hroot_deriv α hα_U
    rw [hderiv_zero, mul_zero, eq_comm] at hmul
    exact mul_ne_zero (neg_ne_zero.mpr hrK_ne) hβ hmul
  have h0_not : (0 : K) ∉ U.roots.toFinset := by
    rw [Multiset.mem_toFinset]
    intro h0
    exact (hroot_deriv 0 h0).1 rfl
  have hcard : A.card = U.natDegree + 1 := by
    rw [hA_def, Finset.card_insert_of_notMem h0_not, Multiset.toFinset_card_of_nodup hU_nodup,
      hU_splits.natDegree_eq_card_roots]
  have hPA_eq : Polynomial.vanishingPoly A = X * U := by
    have hXU_monic : (X * U).Monic := monic_X.mul hU_monic
    have hXU_deg : (X * U).natDegree = A.card := by
      rw [natDegree_mul X_ne_zero hU_monic.ne_zero, natDegree_X, hcard, add_comm]
    have hXU_roots : ∀ α ∈ A, (X * U).eval α = 0 := by
      intro α hα
      rw [hA_def] at hα
      rcases Finset.mem_insert.mp hα with rfl | hα
      · simp
      · rw [Multiset.mem_toFinset, mem_roots hU_monic.ne_zero, IsRoot.def] at hα
        simp [hα]
    exact (Polynomial.vanishingPoly_eq_of_monic_of_roots hXU_monic hXU_deg hXU_roots).symm
  refine ⟨⟨by rw [hA_def]; exact Finset.mem_insert_self 0 _, β, hβ, fun α hα ↦ ?_⟩, hcard⟩
  rw [hA_def] at hα
  rcases Finset.mem_insert.mp hα with rfl | hα
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [hPA_eq, derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul,
      add_zero, map_one, mul_one]
    simp [U, zero_pow hr_pos.ne']
  · rw [Multiset.mem_toFinset] at hα
    have hUα : U.eval α = 0 := (mem_roots hU_monic.ne_zero).mp hα
    refine ⟨-(r : F), neg_ne_zero.mpr hrF_ne, ?_⟩
    rw [hPA_eq, derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, hUα, zero_add,
      (hroot_deriv α hα).2, map_neg, map_natCast]
    ring

end SpecialPolynomial

end Papers.arxiv_2609_21994
