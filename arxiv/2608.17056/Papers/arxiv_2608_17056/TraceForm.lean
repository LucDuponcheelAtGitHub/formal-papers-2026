module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trajano Pires da Nóbrega Neto, Antonio
   Aparecido de Andrade, Jéfferson Luiz Rocha Bastos, Robson Ricardo de Araujo, José Carmelo
   Interlando, "Algebraic Lattices Arising from Congruence Submodules in Subfields of $p$-th
   Cyclotomic Fields", arXiv:2608.17056 (v1), https://arxiv.org/abs/2608.17056v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2608_17056.CyclotomicSubfield

import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# The Trace Form on Cyclotomic Fields and Their Subfields

This module formalizes Section 3 of *Algebraic Lattices Arising from Congruence
Submodules in Subfields of $p$-th Cyclotomic Fields* (`arXiv:2608.17056v1`). For a prime $p$, a
level-$p$ cyclotomic extension $L / \mathbb{Q}$, a primitive $p$-th root of unity $\zeta \in L$,
and any intermediate field $K \subseteq L$ of degree $s = [K : \mathbb{Q}]$, it constructs the
canonical complex-conjugation involutions on $L$ and $K$ and evaluates the integral trace forms
$\mathrm{Tr}_{L/\mathbb{Q}}(x \overline{x})$ and $\mathrm{Tr}_{K/\mathbb{Q}}(x \overline{x})$.

## Main declarations

- `Papers.arxiv_2608_17056.conjL`, `Papers.arxiv_2608_17056.conjL_zeta`,
  `Papers.arxiv_2608_17056.conjL_conjL`,
  `Papers.arxiv_2608_17056.complexEmbedding_conjL`,
  `Papers.arxiv_2608_17056.conjL_eq_sigmaGen_pow`.
- `Papers.arxiv_2608_17056.conjSubfield`, `Papers.arxiv_2608_17056.coe_conjSubfield_apply`,
  `Papers.arxiv_2608_17056.conjSubfield_conjSubfield`,
  `Papers.arxiv_2608_17056.complexEmbedding_conjSubfield`,
  `Papers.arxiv_2608_17056.conjSubfield_eq_one_of_even`,
  `Papers.arxiv_2608_17056.conjSubfield_eq_thetaGen_pow_of_odd`.
- `Papers.arxiv_2608_17056.trace_zeta_pow`, `Papers.arxiv_2608_17056.trace_zeta_zpow`,
  `Papers.arxiv_2608_17056.trace_zeta_add_inv`.
- `Papers.arxiv_2608_17056.traceFormCoeff`,
  `Papers.arxiv_2608_17056.mul_conjL_eq_sum_pairs`,
  `Papers.arxiv_2608_17056.trace_mul_conjL_eq`,
  `Papers.arxiv_2608_17056.trace_mul_conjL_eq_sum_sq`,
  `Papers.arxiv_2608_17056.trace_shifted_mul_conjL_eq`.
- `Papers.arxiv_2608_17056.pred_le_trace_mul_conjL`,
  `Papers.arxiv_2608_17056.trace_one_mul_conjL`,
  `Papers.arxiv_2608_17056.isLeast_trace_mul_conjL`.
- `Papers.arxiv_2608_17056.trace_mul_conjSubfield_eq`,
  `Papers.arxiv_2608_17056.trace_mul_conjSubfield_eq_int`,
  `Papers.arxiv_2608_17056.trace_mul_conjSubfield_eq_sum_sq`,
  `Papers.arxiv_2608_17056.trace_mul_conjSubfield_normalBasisZ`,
  `Papers.arxiv_2608_17056.trace_mul_conjSubfield_pos`.

## Source correspondence

Corresponds to Section 3 of `first-paper_versao_17_ago.tex`
(`arXiv:2608.17056v1`):
- Trace of $\zeta_p^k$: `trace_zeta_pow`, `trace_zeta_zpow`.
- Equation (1) (`first-paper_versao_17_ago.tex:184`): `traceFormCoeff`,
  `mul_conjL_eq_sum_pairs`.
- Theorem 7 (`first-paper_versao_17_ago.tex:187`) and Equation (2)
  (`first-paper_versao_17_ago.tex:193`): `trace_mul_conjL_eq`, `trace_mul_conjL_eq_sum_sq`.
- Minimum of $\mathrm{Tr}_{L/\mathbb{Q}}(x \overline{x})$ on $\mathcal{O}_L \setminus \{0\}$:
  `pred_le_trace_mul_conjL`, `trace_one_mul_conjL`, `isLeast_trace_mul_conjL`.
- Theorem 8 (`first-paper_versao_17_ago.tex:204`): `trace_mul_conjSubfield_eq`,
  `trace_mul_conjSubfield_eq_int`, `trace_mul_conjSubfield_eq_sum_sq`,
  `trace_mul_conjSubfield_normalBasisZ`.

## Formalization Notes

None.
-/

public section

open Algebra IntermediateField IsCyclotomicExtension Module NumberField Polynomial

namespace Papers.arxiv_2608_17056

section FinsetHelpers

private lemma sum_prod_eq_diag_add_upper_add_lower {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : ℕ → ℕ → M) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) =
      (∑ i : Fin n, f i i) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (f p.1 p.2 + f p.2 p.1)) := by
  rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n ↦ f p.1 p.2)]
  let S_eq := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)
  let S_lt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let S_gt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)
  have hdisj1 : Disjoint S_eq S_lt :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ ne_of_lt h2 h1
  have hdisj2 : Disjoint (S_eq ∪ S_lt) S_gt :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S_eq, S_lt,
        S_gt] at h1 h2
      rcases h1 with h1' | h1' <;> simp only [Fin.ext_iff, Fin.lt_def] at h1' h2 <;> omega
  have huniv : Finset.univ = S_eq ∪ S_lt ∪ S_gt := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, S_eq,
      S_lt, S_gt]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  conv_lhs => rw [huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have heq : ∑ p ∈ S_eq, f p.1 p.2 = ∑ i : Fin n, f i i :=
    Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ by
        rw [Finset.mem_filter] at ha hb
        exact Prod.ext h (ha.2.symm.trans (h ▸ hb.2)))
      (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  have hgt : ∑ p ∈ S_gt, f p.1 p.2 = ∑ p ∈ S_lt, f p.2 p.1 :=
    Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp ↦ ⟨(p.2, p.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      fun _ _ ↦ rfl
  rw [heq, hgt, add_assoc, Finset.sum_add_distrib]

private lemma sum_upper_eq_sum_Icc {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), f p.1 p.2) =
      ∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.range (n - k), f i (i + k) := by
  rw [show (∑ k ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.range (n - k), f i (i + k)) =
      ∑ q ∈ (Finset.Icc 1 (n - 1)).sigma (fun k ↦ Finset.range (n - k)),
        f q.2 (q.2 + q.1) from Finset.sum_sigma' _ _ _]
  refine Finset.sum_bij (fun p _ ↦ ⟨(p.2 : ℕ) - (p.1 : ℕ), (p.1 : ℕ)⟩)
    (fun p hp ↦ ?_) (fun a ha b hb hab ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
  · have hlt : (p.1 : ℕ) < (p.2 : ℕ) := (Finset.mem_filter.mp hp).2
    have h2 : (p.2 : ℕ) < n := p.2.2
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
    dsimp only
    exact ⟨⟨Nat.sub_pos_of_lt hlt, by omega⟩, by omega⟩
  · have ha' : (a.1 : ℕ) < (a.2 : ℕ) := (Finset.mem_filter.mp ha).2
    have hb' : (b.1 : ℕ) < (b.2 : ℕ) := (Finset.mem_filter.mp hb).2
    have h1 := congrArg Sigma.fst hab
    have h2 := congrArg Sigma.snd hab
    dsimp only at h1 h2
    exact Prod.ext (Fin.ext h2) (Fin.ext (by omega))
  · rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq
    refine ⟨(⟨q.2, by omega⟩, ⟨q.2 + q.1, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩, ?_⟩
    exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp))
  · have hlt : (p.1 : ℕ) < (p.2 : ℕ) := (Finset.mem_filter.mp hp).2
    dsimp only
    rw [Nat.add_sub_cancel' hlt.le]

private lemma sum_sq_sub_eq_upper {R : Type*} [CommRing R] (n : ℕ) (a : Fin n → R) :
    2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (a i - a j) ^ 2 =
      2 * (n : R) * ∑ i : Fin n, a i ^ 2 - 2 * (∑ i : Fin n, a i) ^ 2 := by
  have hsplit : 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
      (a i - a j) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 := by
    have hlhs : (∑ i : Fin n, ∑ j : Fin n,
        if h1 : (i : ℕ) < n then if h2 : (j : ℕ) < n then (a ⟨i, h1⟩ - a ⟨j, h2⟩) ^ 2 else 0
        else 0) = ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [i.2, j.2, ↓reduceDIte, Fin.eta]
    rw [← hlhs, sum_prod_eq_diag_add_upper_add_lower n (fun i j ↦
      if h1 : i < n then if h2 : j < n then (a ⟨i, h1⟩ - a ⟨j, h2⟩) ^ 2 else 0 else 0)]
    have hdiag : (∑ i : Fin n,
        if h1 : (i : ℕ) < n then if h2 : (i : ℕ) < n then (a ⟨i, h1⟩ - a ⟨i, h2⟩) ^ 2 else 0
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [i.2]
    have hlt_eq :
        (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          ((if h1 : (p.1 : ℕ) < n then if h2 : (p.2 : ℕ) < n then
              (a ⟨p.1, h1⟩ - a ⟨p.2, h2⟩) ^ 2 else 0 else 0) +
            (if h1 : (p.2 : ℕ) < n then if h2 : (p.1 : ℕ) < n then
              (a ⟨p.2, h1⟩ - a ⟨p.1, h2⟩) ^ 2 else 0 else 0))) =
        2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (a i - a j) ^ 2 := by
      have hsub :
          (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
            ((if h1 : (p.1 : ℕ) < n then if h2 : (p.2 : ℕ) < n then
                (a ⟨p.1, h1⟩ - a ⟨p.2, h2⟩) ^ 2 else 0 else 0) +
              (if h1 : (p.2 : ℕ) < n then if h2 : (p.1 : ℕ) < n then
                (a ⟨p.2, h1⟩ - a ⟨p.1, h2⟩) ^ 2 else 0 else 0))) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
            2 * (a p.1 - a p.2) ^ 2 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [p.1.2, p.2.2, ↓reduceDIte, Fin.eta]
        ring
      rw [hsub, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ ?_)
        (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_sigma, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · exact Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h)
      · rw [Finset.mem_sigma, Finset.mem_filter] at hq
        exact ⟨(q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2.2⟩, rfl⟩
    rw [hdiag, zero_add, hlt_eq]
  rw [hsplit]
  have hexp : ∀ i j : Fin n, (a i - a j) ^ 2 = a i ^ 2 - 2 * (a i * a j) + a j ^ 2 :=
    fun i j ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
    ← sq]
  ring

private lemma sum_sq_sub_eq_int (n : ℕ) (a : Fin n → ℤ) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (a i - a j) ^ 2 =
      (n : ℤ) * ∑ i : Fin n, a i ^ 2 - (∑ i : Fin n, a i) ^ 2 := by
  have h2 := sum_sq_sub_eq_upper n a
  linarith

end FinsetHelpers

section Conjugation

/-- Complex conjugation automorphism on the $p$-th cyclotomic field $L / \mathbb{Q}$, sending
$\zeta_p \mapsto \zeta_p^{-1}$. -/
@[expose] noncomputable def conjL (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [Algebra ℚ L]
    [IsCyclotomicExtension {p} ℚ L] : L ≃ₐ[ℚ] L :=
  (IsCyclotomicExtension.autEquivPow L
    (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos)).symm (-1)

/-- Unfolding identity for `conjL`. -/
theorem conjL_def (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [Algebra ℚ L]
    [IsCyclotomicExtension {p} ℚ L] :
    conjL p L = (IsCyclotomicExtension.autEquivPow L
      (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos)).symm (-1) :=
  rfl

section ConjLemmas

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Algebra ℚ L]
  [hL : IsCyclotomicExtension {p} ℚ L]

private lemma prime_pos : 0 < p := (Fact.out : p.Prime).pos

private lemma prime_ne_zero : p ≠ 0 := (Fact.out : p.Prime).ne_zero

private lemma cyclotomic_irr : Irreducible (cyclotomic p ℚ) :=
  Polynomial.cyclotomic.irreducible_rat (prime_pos (p := p))

omit [Algebra ℚ L] hL in
private lemma inv_pow_zeta_le {ζ : L} (hζ : IsPrimitiveRoot ζ p) {k : ℕ} (hk : k ≤ p) :
    ζ⁻¹ ^ k = ζ ^ (p - k) := by
  have hne : ζ ≠ 0 := hζ.ne_zero (prime_ne_zero (p := p))
  apply mul_left_cancel₀ (pow_ne_zero k hne)
  rw [← mul_pow, mul_inv_cancel₀ hne, one_pow, ← pow_add, Nat.add_sub_cancel' hk, hζ.pow_eq_one]

/-- `conjL` inverts any primitive $p$-th root of unity: $\overline{\zeta} = \zeta^{-1}$. -/
@[simp]
theorem conjL_zeta {ζ : L} (hζ : IsPrimitiveRoot ζ p) : conjL p L ζ = ζ⁻¹ := by
  have hneg : ((-1 : (ZMod p)ˣ) : ZMod p).val = p - 1 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (prime_ne_zero (p := p))
    subst hm
    rw [Units.val_neg, Units.val_one, ZMod.val_neg_one, Nat.succ_sub_one]
  rw [conjL_def, IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L (cyclotomic_irr (p := p))
    _ hζ.pow_eq_one, MulEquiv.apply_symm_apply, hneg]
  simpa only [pow_one] using (inv_pow_zeta_le hζ (Fact.out : p.Prime).one_lt.le).symm

/-- `conjL` is an involution on $L$. -/
@[simp]
theorem conjL_conjL (x : L) : conjL p L (conjL p L x) = x := by
  have hsq : conjL p L * conjL p L = 1 := by
    let χ := IsCyclotomicExtension.autEquivPow L (cyclotomic_irr (p := p))
    apply χ.injective
    rw [map_mul, map_one, conjL_def]
    dsimp only [χ]
    rw [MulEquiv.apply_symm_apply, neg_mul_neg, one_mul]
  exact DFunLike.congr_fun hsq x

include hL in
/-- Every complex embedding of $L$ intertwines `conjL` with complex conjugation on $\mathbb{C}$. -/
theorem complexEmbedding_conjL (φ : L →+* ℂ) (x : L) :
    φ (conjL p L x) = starRingEnd ℂ (φ x) := by
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta p ℚ L) p :=
    IsCyclotomicExtension.zeta_spec p ℚ L
  let f₁ : L →ₐ[ℚ] ℂ := (φ.comp (conjL p L : L →+* L)).toRatAlgHom
  let f₂ : L →ₐ[ℚ] ℂ := ((starRingEnd ℂ).comp φ).toRatAlgHom
  have heq : f₁ = f₂ :=
    AlgHom.ext_of_adjoin_eq_top (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ) <| by
      rintro _ rfl
      change φ (conjL p L (IsCyclotomicExtension.zeta p ℚ L)) =
        starRingEnd ℂ (φ (IsCyclotomicExtension.zeta p ℚ L))
      rw [conjL_zeta hζ, map_inv₀]
      have hz : (φ (IsCyclotomicExtension.zeta p ℚ L)) ^ p = 1 := by
        rw [← map_pow, hζ.pow_eq_one, map_one]
      exact Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hz (prime_ne_zero (p := p)))
  exact AlgHom.congr_fun heq x

end ConjLemmas

section ConjLOrder

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
  [hL : IsCyclotomicExtension {p} ℚ L]

/-- In $\mathrm{Gal}(L/\mathbb{Q})$, `conjL p L` equals $\sigma_u^{(p-1)/2}$. -/
theorem conjL_eq_sigmaGen_pow (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) :
    conjL p L = sigmaGen (L := L) u hu ^ ((p - 1) / 2) := by
  let χ := IsCyclotomicExtension.autEquivPow L (cyclotomic_irr (p := p))
  apply χ.injective
  rw [conjL_def, sigmaGen_def, map_pow, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  by_cases hp2 : p = 2
  · subst hp2
    rw [show (2 - 1) / 2 = 0 from rfl, pow_zero]
    exact Subsingleton.elim _ _
  · have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
    obtain ⟨m, rfl⟩ := hp_odd
    have hm_pos : 0 < m := by have := (Fact.out : (2 * m + 1).Prime).two_le; omega
    have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
    rw [hdiv]
    let uU : (ZMod (2 * m + 1))ˣ := (ZMod.isUnit_natCast_of_orderOf_eq_pred hu).unit
    have hord : orderOf uU = 2 * m := by
      simpa using ZMod.orderOf_unit_eq_pred_of_natCast hu
    have hsq_u : (uU ^ m) ^ 2 = 1 := by
      calc (uU ^ m) ^ 2 = uU ^ (2 * m) := by rw [← pow_mul, mul_comm m 2]
        _ = uU ^ orderOf uU := congrArg (uU ^ ·) hord.symm
        _ = 1 := pow_orderOf_eq_one uU
    have hval : (uU ^ m : ZMod (2 * m + 1)) ^ 2 = 1 := by
      simpa [← Units.val_pow_eq_pow_val] using congrArg Units.val hsq_u
    rcases sq_eq_one_iff.mp hval with h1 | hneg1
    · exfalso
      have h1u : uU ^ m = 1 := Units.ext (by
        change ((uU ^ m : (ZMod (2 * m + 1))ˣ) : ZMod (2 * m + 1)) = 1
        rw [Units.val_pow_eq_pow_val]
        exact h1)
      have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1u
      rw [hord] at hdvd
      have hle := Nat.le_of_dvd hm_pos hdvd
      omega
    · refine Units.ext ?_
      change ((-1 : (ZMod (2 * m + 1))ˣ) : ZMod (2 * m + 1)) =
        ((uU ^ m : (ZMod (2 * m + 1))ˣ) : ZMod (2 * m + 1))
      rw [Units.val_neg, Units.val_one, Units.val_pow_eq_pow_val]
      exact hneg1.symm

end ConjLOrder

section SubfieldConj

variable (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
  [hL : IsCyclotomicExtension {p} ℚ L]

include hL in
/-- Complex conjugation restricted to an intermediate field $K \subseteq L$. -/
noncomputable def conjSubfield (K : IntermediateField ℚ L) : K ≃ₐ[ℚ] K := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : IsGalois ℚ K := isGalois_subfield (p := p) (L := L) K
  exact (conjL p L).restrictNormal K

include hL in
/-- Compatibility of `conjSubfield` with `conjL` inside $L$. -/
@[simp]
theorem coe_conjSubfield_apply (K : IntermediateField ℚ L) (x : K) :
    ((conjSubfield p K x : K) : L) = conjL p L (x : L) := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : Normal ℚ K := (isGalois_subfield (p := p) (L := L) K).to_normal
  exact AlgEquiv.restrictNormal_commutes (conjL p L) K x

include hL in
/-- `conjSubfield` is an involution on $K$. -/
@[simp]
theorem conjSubfield_conjSubfield (K : IntermediateField ℚ L) (x : K) :
    conjSubfield p K (conjSubfield p K x) = x := by
  ext1
  simp only [coe_conjSubfield_apply, conjL_conjL]

include hL in
/-- Every complex embedding of $K \subseteq L$ satisfies $\varphi(\overline{x}) =
\overline{\varphi(x)}$. -/
theorem complexEmbedding_conjSubfield (K : IntermediateField ℚ L) (φ : K →+* ℂ) (x : K) :
    φ (conjSubfield p K x) = starRingEnd ℂ (φ x) := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : FiniteDimensional K L := Module.Finite.right ℚ K L
  let φL : L →+* ℂ := NumberField.ComplexEmbedding.lift L φ
  have h1 : φ (conjSubfield p K x) = φL ((conjSubfield p K x : K) : L) :=
    (NumberField.ComplexEmbedding.lift_algebraMap_apply L φ (conjSubfield p K x)).symm
  have h2 : φ x = φL (x : L) :=
    (NumberField.ComplexEmbedding.lift_algebraMap_apply L φ x).symm
  rw [h1, coe_conjSubfield_apply, complexEmbedding_conjL φL (x : L), ← h2]

include hL in
/-- If $[L : K] = (p - 1)/[K : \mathbb{Q}]$ is even (or $p = 2$), complex conjugation acts as the
identity on $K$. -/
theorem conjSubfield_eq_one_of_even (K : IntermediateField ℚ L)
    (heven : p = 2 ∨ Even ((p - 1) / Module.finrank ℚ K)) :
    conjSubfield p K = 1 := by
  obtain ⟨u, hu⟩ : ∃ u : ℕ, orderOf (u : ZMod p) = p - 1 := by
    obtain ⟨u0, hu0⟩ := (@ZMod.isCyclic_units_prime p Fact.out).exists_generator
    refine ⟨(u0 : ZMod p).val, ?_⟩
    rw [ZMod.natCast_zmod_val, ← Units.coeHom_apply u0,
      orderOf_injective (Units.coeHom (ZMod p)) Units.coeHom_injective,
      (ZMod.orderOf_eq_pred_iff_zpowers_eq_top u0).mpr]
    ext x; simpa using hu0 x
  ext x
  have hx : ((conjSubfield p K x : K) : L) = (x : L) := by
    rw [coe_conjSubfield_apply, conjL_eq_sigmaGen_pow u hu]
    rcases heven with h2 | ⟨k, hk⟩
    · have hhalf : (p - 1) / 2 = 0 := by omega
      rw [hhalf, pow_zero, AlgEquiv.one_apply]
    · have hrs : (p - 1) / Module.finrank ℚ K * Module.finrank ℚ K = p - 1 :=
        Nat.div_mul_cancel (finrank_subfield_dvd (p := p) K)
      have hpeq : p - 1 = k * Module.finrank ℚ K * 2 := by rw [← hrs, hk]; ring
      have hhalf : (p - 1) / 2 = k * Module.finrank ℚ K := by
        rw [hpeq, Nat.mul_div_cancel _ two_pos]
      rw [hhalf, mul_comm, pow_mul]
      have hmem : (sigmaGen (L := L) u hu) ^ Module.finrank ℚ K ∈ K.fixingSubgroup := by
        rw [fixingSubgroup_eq_zpowers_sigmaGen_pow (p := p) K u hu]
        exact Subgroup.mem_zpowers _
      have hpow : ((sigmaGen (L := L) u hu) ^ Module.finrank ℚ K) ^ k ∈ K.fixingSubgroup :=
        K.fixingSubgroup.pow_mem hmem k
      exact (IntermediateField.mem_fixingSubgroup_iff K _).mp hpow (x : L) x.2
  rw [AlgEquiv.one_apply]
  exact hx

include hL in
/-- If $p \ne 2$ and $[L : K]$ is odd, then $[K : \mathbb{Q}]$ is even and complex conjugation on
$K$ equals $\theta^{s/2}$. -/
theorem conjSubfield_eq_thetaGen_pow_of_odd (K : IntermediateField ℚ L) (hp2 : p ≠ 2)
    (hodd : Odd ((p - 1) / Module.finrank ℚ K)) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) :
    conjSubfield p K = thetaGen K u hu ^ (Module.finrank ℚ K / 2) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hrs : (p - 1) / Module.finrank ℚ K * Module.finrank ℚ K = p - 1 :=
    Nat.div_mul_cancel (finrank_subfield_dvd (p := p) K)
  have hs_even : Even (Module.finrank ℚ K) := by
    rcases Nat.even_or_odd (Module.finrank ℚ K) with hs | hs
    · exact hs
    · exfalso
      have hodd_mul : Odd ((p - 1) / Module.finrank ℚ K * Module.finrank ℚ K) := hodd.mul hs
      rw [hrs] at hodd_mul
      obtain ⟨m, hm⟩ := hp_odd
      have hpe : Even (p - 1) := ⟨m, by omega⟩
      exact (Nat.not_even_iff_odd.mpr hodd_mul) hpe
  obtain ⟨h, hh⟩ := hs_even
  have hpeq : p - 1 = (p - 1) / Module.finrank ℚ K * h * 2 := by
    calc p - 1 = (p - 1) / Module.finrank ℚ K * Module.finrank ℚ K := hrs.symm
      _ = (p - 1) / Module.finrank ℚ K * (h + h) := by rw [hh]
      _ = (p - 1) / Module.finrank ℚ K * h * 2 := by ring
  have hr_eq : (p - 1) / 2 = (p - 1) / Module.finrank ℚ K * h := by
    conv_lhs => rw [hpeq]
    exact Nat.mul_div_cancel _ two_pos
  have hsh : Module.finrank ℚ K / 2 = h := by omega
  obtain ⟨k, hk⟩ := hodd
  have hr_split : (p - 1) / 2 = h + Module.finrank ℚ K * k := by
    calc (p - 1) / 2 = (p - 1) / Module.finrank ℚ K * h := hr_eq
      _ = (2 * k + 1) * h := by rw [hk]
      _ = h + (h + h) * k := by ring
      _ = h + Module.finrank ℚ K * k := by rw [← hh]
  ext x
  rw [coe_conjSubfield_apply, conjL_eq_sigmaGen_pow u hu, coe_thetaGen_pow_apply, hsh, hr_split,
    pow_add, pow_mul, AlgEquiv.mul_apply]
  have hσ_mem : (sigmaGen (L := L) u hu) ^ Module.finrank ℚ K ∈ K.fixingSubgroup := by
    rw [fixingSubgroup_eq_zpowers_sigmaGen_pow (p := p) K u hu]
    exact Subgroup.mem_zpowers _
  have hk_mem : ((sigmaGen (L := L) u hu) ^ Module.finrank ℚ K) ^ k ∈ K.fixingSubgroup :=
    K.fixingSubgroup.pow_mem hσ_mem k
  rw [(IntermediateField.mem_fixingSubgroup_iff K _).mp hk_mem (x : L) x.2]

end SubfieldConj

end Conjugation

section TraceValues

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
  [hL : IsCyclotomicExtension {p} ℚ L]

include p hL in
omit [Fact p.Prime] in
private lemma trace_algEquiv_eq (σ : L ≃ₐ[ℚ] L) (x : L) :
    Algebra.trace ℚ L (σ x) = Algebra.trace ℚ L x := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {p} ℚ L
  apply (algebraMap ℚ L).injective
  rw [trace_eq_sum_automorphisms, trace_eq_sum_automorphisms]
  exact Finset.sum_bij (fun τ _ ↦ τ * σ) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ mul_right_cancel h)
    (fun τ _ ↦ ⟨τ * σ⁻¹, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)

include hL in
private lemma trace_zeta_eq_neg_one {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    Algebra.trace ℚ L ζ = -1 := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have htop := trace_traceGen_eq_neg_one (p := p) (⊤ : IntermediateField ℚ L) hζ
  let e : (⊤ : IntermediateField ℚ L) ≃ₐ[ℚ] L := IntermediateField.topEquiv
  have hez : e (traceGen (⊤ : IntermediateField ℚ L) ζ) = ζ := by
    change ((traceGen (⊤ : IntermediateField ℚ L) ζ : (⊤ : IntermediateField ℚ L)) : L) = ζ
    rw [traceGen_def, show ζ = algebraMap (⊤ : IntermediateField ℚ L) L ⟨ζ, trivial⟩ from rfl,
      Algebra.trace_algebraMap, IntermediateField.finrank_top, one_smul]
    rfl
  have htr : Algebra.trace ℚ L (e (traceGen (⊤ : IntermediateField ℚ L) ζ)) =
      Algebra.trace ℚ (⊤ : IntermediateField ℚ L) (traceGen (⊤ : IntermediateField ℚ L) ζ) :=
    Algebra.trace_eq_of_algEquiv e _
  rw [hez] at htr
  exact htr.trans htop

include hL in
/-- Trace of $\zeta_p^k$ in $L / \mathbb{Q}$ for $k \in \mathbb{N}$: equals $p - 1$ if $p \mid k$,
and $-1$ otherwise. -/
theorem trace_zeta_pow {ζ : L} (hζ : IsPrimitiveRoot ζ p) (k : ℕ) :
    Algebra.trace ℚ L (ζ ^ k) = if p ∣ k then (p : ℚ) - 1 else -1 := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : NeZero p := ⟨prime_ne_zero (p := p)⟩
  split_ifs with hdvd
  · obtain ⟨m, rfl⟩ := hdvd
    rw [pow_mul, hζ.pow_eq_one, one_pow, show (1 : L) = algebraMap ℚ L 1 from (map_one _).symm,
      Algebra.trace_algebraMap, IsCyclotomicExtension.finrank L (cyclotomic_irr (p := p)),
      Nat.totient_prime Fact.out, nsmul_eq_mul, mul_one,
      Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one]
  · have hcop : p.Coprime k := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hdvd
    let uk : (ZMod p)ˣ := ZMod.unitOfCoprime k hcop.symm
    let σ : L ≃ₐ[ℚ] L :=
      (IsCyclotomicExtension.autEquivPow L (cyclotomic_irr (p := p))).symm uk
    have hσζ : σ ζ = ζ ^ k := by
      dsimp only [σ]
      rw [IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L (cyclotomic_irr (p := p)) _
        hζ.pow_eq_one, MulEquiv.apply_symm_apply, ZMod.coe_unitOfCoprime, ZMod.val_natCast]
      conv_rhs => rw [← Nat.div_add_mod k p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    rw [← hσζ, trace_algEquiv_eq (p := p) σ ζ, trace_zeta_eq_neg_one hζ]

include hL in
/-- Trace of $\zeta_p^k$ in $L / \mathbb{Q}$ for $k \in \mathbb{Z}$. -/
theorem trace_zeta_zpow {ζ : L} (hζ : IsPrimitiveRoot ζ p) (k : ℤ) :
    Algebra.trace ℚ L (ζ ^ k) = if (p : ℤ) ∣ k then (p : ℚ) - 1 else -1 := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr (prime_pos (p := p))
  have hnn : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k hp_pos.ne'
  have hmod : (p : ℤ) ∣ k ↔ p ∣ (k % (p : ℤ)).toNat := by
    rw [Int.dvd_iff_emod_eq_zero, Nat.dvd_iff_mod_eq_zero, ← Int.natCast_inj]
    have hlt : (k % (p : ℤ)).toNat < p := by
      have := Int.emod_lt_of_pos k hp_pos
      omega
    rw [Nat.mod_eq_of_lt hlt, Int.natCast_zero, Int.toNat_of_nonneg hnn]
  have hzpow : ζ ^ k = ζ ^ (k % (p : ℤ)).toNat := by
    calc ζ ^ k = ζ ^ ((p : ℤ) * (k / (p : ℤ)) + k % (p : ℤ)) := by
          rw [Int.mul_ediv_add_emod]
      _ = (ζ ^ (p : ℤ)) ^ (k / (p : ℤ)) * ζ ^ (k % (p : ℤ)) := by
          rw [zpow_add₀ (hζ.ne_zero (prime_ne_zero (p := p))), zpow_mul]
      _ = ζ ^ (k % (p : ℤ)).toNat := by
          rw [zpow_natCast, hζ.pow_eq_one, one_zpow, one_mul, ← zpow_natCast,
            Int.toNat_of_nonneg hnn]
  rw [hzpow, trace_zeta_pow hζ]
  simp only [hmod]

include hL in
/-- If $p \nmid k$, then $\mathrm{Tr}_{L/\mathbb{Q}}(\zeta^k + \zeta^{-k}) = -2$. -/
theorem trace_zeta_add_inv {ζ : L} (hζ : IsPrimitiveRoot ζ p) {k : ℕ} (hk : ¬ p ∣ k) :
    Algebra.trace ℚ L (ζ ^ k + ζ⁻¹ ^ k) = -2 := by
  have hzp : ζ⁻¹ ^ k = ζ ^ (-(k : ℤ)) := by rw [inv_pow, zpow_neg, zpow_natCast]
  have hdvd : ¬ (p : ℤ) ∣ (-(k : ℤ)) := fun h ↦
    hk (Int.natCast_dvd_natCast.mp (dvd_neg.mp h))
  rw [map_add, trace_zeta_pow hζ k, ite_eq_right hk, hzp, trace_zeta_zpow hζ (-(k : ℤ)),
    ite_eq_right hdvd]
  ring

end TraceValues

section TraceFormCyclotomic

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Algebra ℚ L]
  [hL : IsCyclotomicExtension {p} ℚ L]

/-- Diagonal / lag quadratic coefficients $A_k = \sum_{j=0}^{p - 2 - k} a_j a_{j+k}$ appearing in
the expansion of $x \overline{x}$. -/
@[expose] def traceFormCoeff (p : ℕ) (a : Fin (p - 1) → ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (p - 1 - k),
    if h : j + k < p - 1 then a ⟨j, Nat.lt_of_add_right_lt h⟩ * a ⟨j + k, h⟩ else 0

/-- Expansion of $x \overline{x}$ for $x = \sum_{i=0}^{p-2} a_i \zeta_p^i \in \mathbb{Z}[\zeta_p]$:
$x \overline{x} = A_0 + \sum_{k=1}^{p-2} A_k (\zeta_p^k + \zeta_p^{-k})$. -/
theorem mul_conjL_eq_sum_pairs {ζ : L} (hζ : IsPrimitiveRoot ζ p) (a : Fin (p - 1) → ℤ) :
    let x : L := ∑ i : Fin (p - 1), (a i : L) * ζ ^ (i : ℕ)
    x * conjL p L x = (traceFormCoeff p a 0 : L) +
      ∑ k ∈ Finset.Icc 1 (p - 2), (traceFormCoeff p a k : L) * (ζ ^ k + ζ⁻¹ ^ k) := by
  intro x
  have hconj : conjL p L x = ∑ j : Fin (p - 1), (a j : L) * ζ⁻¹ ^ (j : ℕ) := by
    simp only [x, map_sum, map_mul, map_intCast, map_pow, conjL_zeta hζ]
  have hmul : x * conjL p L x =
      ∑ i : Fin (p - 1), ∑ j : Fin (p - 1),
        ((a i : L) * (a j : L)) * (ζ ^ (i : ℕ) * ζ⁻¹ ^ (j : ℕ)) := by
    rw [hconj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hmatch_all :
      (∑ i : Fin (p - 1), ∑ j : Fin (p - 1),
        if h1 : (i : ℕ) < p - 1 then if h2 : (j : ℕ) < p - 1 then
          ((a ⟨i, h1⟩ : L) * (a ⟨j, h2⟩ : L)) * (ζ ^ (i : ℕ) * ζ⁻¹ ^ (j : ℕ)) else 0 else 0) =
      ∑ i : Fin (p - 1), ∑ j : Fin (p - 1),
        ((a i : L) * (a j : L)) * (ζ ^ (i : ℕ) * ζ⁻¹ ^ (j : ℕ)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [i.2, j.2, ↓reduceDIte, Fin.eta]
  rw [hmul, ← hmatch_all, sum_prod_eq_diag_add_upper_add_lower (p - 1) (fun i j ↦
    if h1 : i < p - 1 then if h2 : j < p - 1 then
      ((a ⟨i, h1⟩ : L) * (a ⟨j, h2⟩ : L)) * (ζ ^ i * ζ⁻¹ ^ j) else 0 else 0)]
  have hdiag :
      (∑ i : Fin (p - 1),
        if h1 : (i : ℕ) < p - 1 then if h2 : (i : ℕ) < p - 1 then
          ((a ⟨i, h1⟩ : L) * (a ⟨i, h2⟩ : L)) * (ζ ^ (i : ℕ) * ζ⁻¹ ^ (i : ℕ)) else 0 else 0) =
      (traceFormCoeff p a 0 : L) := by
    have hne : ζ ≠ 0 := hζ.ne_zero (prime_ne_zero (p := p))
    have hA0 : (traceFormCoeff p a 0 : L) = ∑ i : Fin (p - 1), (a i : L) * (a i : L) := by
      rw [traceFormCoeff, Nat.sub_zero, Int.cast_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [add_zero, i.2, ↓reduceDIte, Fin.eta, Int.cast_mul]
    rw [hA0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [i.2, ↓reduceDIte, Fin.eta, ← mul_pow, mul_inv_cancel₀ hne, one_pow, mul_one]
  rw [hdiag]
  congr 1
  rw [sum_upper_eq_sum_Icc (p - 1) (fun i j ↦
    (if h1 : i < p - 1 then if h2 : j < p - 1 then
        ((a ⟨i, h1⟩ : L) * (a ⟨j, h2⟩ : L)) * (ζ ^ i * ζ⁻¹ ^ j) else 0 else 0) +
      (if h1 : j < p - 1 then if h2 : i < p - 1 then
        ((a ⟨j, h1⟩ : L) * (a ⟨i, h2⟩ : L)) * (ζ ^ j * ζ⁻¹ ^ i) else 0 else 0))]
  rw [show p - 1 - 1 = p - 2 by omega]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [traceFormCoeff, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hi1 : i < p - 1 := by omega
  have hik : i + k < p - 1 := by omega
  have hne : ζ ≠ 0 := hζ.ne_zero (prime_ne_zero (p := p))
  have hpow1 : ζ ^ i * ζ⁻¹ ^ (i + k) = ζ⁻¹ ^ k := by
    rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hne, one_pow, one_mul]
  have hpow2 : ζ ^ (i + k) * ζ⁻¹ ^ i = ζ ^ k := by
    rw [pow_add, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hne, one_pow, one_mul]
  simp only [hi1, hik, ↓reduceDIte, Int.cast_mul]
  rw [hpow1, hpow2]
  ring

private lemma sum_traceFormCoeff_eq_sq (p : ℕ) (hp : 1 ≤ p) (a : Fin (p - 1) → ℤ) :
    traceFormCoeff p a 0 + 2 * ∑ k ∈ Finset.Icc 1 (p - 2), traceFormCoeff p a k =
      (∑ i : Fin (p - 1), a i) ^ 2 := by
  have h0 : traceFormCoeff p a 0 = ∑ i : Fin (p - 1), a i * a i := by
    dsimp only [traceFormCoeff]
    rw [Nat.sub_zero, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [add_zero, i.2, ↓reduceDIte, Fin.eta]
  have hsum : (∑ i : Fin (p - 1), a i) ^ 2 = ∑ i : Fin (p - 1), ∑ j : Fin (p - 1), a i * a j := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hlhs : (∑ i : Fin (p - 1), ∑ j : Fin (p - 1),
      if h1 : (i : ℕ) < p - 1 then if h2 : (j : ℕ) < p - 1 then
        a ⟨i, h1⟩ * a ⟨j, h2⟩ else 0 else 0) =
      ∑ i : Fin (p - 1), ∑ j : Fin (p - 1), a i * a j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [i.2, j.2, ↓reduceDIte, Fin.eta]
  rw [hsum, ← hlhs, sum_prod_eq_diag_add_upper_add_lower (p - 1) (fun i j ↦
    if h1 : i < p - 1 then if h2 : j < p - 1 then a ⟨i, h1⟩ * a ⟨j, h2⟩ else 0 else 0)]
  have hdiag : (∑ i : Fin (p - 1),
      if h1 : (i : ℕ) < p - 1 then if h2 : (i : ℕ) < p - 1 then
        a ⟨i, h1⟩ * a ⟨i, h2⟩ else 0 else 0) = traceFormCoeff p a 0 := by
    rw [h0]
    refine Finset.sum_congr rfl fun i _ ↦ by simp only [i.2, ↓reduceDIte, Fin.eta]
  rw [hdiag]
  congr 1
  rw [sum_upper_eq_sum_Icc (p - 1) (fun i j ↦
    (if h1 : i < p - 1 then if h2 : j < p - 1 then a ⟨i, h1⟩ * a ⟨j, h2⟩ else 0 else 0) +
      (if h1 : j < p - 1 then if h2 : i < p - 1 then a ⟨j, h1⟩ * a ⟨i, h2⟩ else 0 else 0)),
    show p - 1 - 1 = p - 2 by omega, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [traceFormCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hi1 : i < p - 1 := by omega
  have hik : i + k < p - 1 := by omega
  simp only [hi1, hik, ↓reduceDIte]
  ring

end TraceFormCyclotomic

section TraceFormTheorems

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
  [hL : IsCyclotomicExtension {p} ℚ L]

include hL in
/-- Trace form identity on $\mathcal{O}_L = \mathbb{Z}[\zeta_p]$: for
$x = \sum_{i=0}^{p-2} a_i \zeta_p^i$,
$\mathrm{Tr}_{L/\mathbb{Q}}(x \overline{x}) = p \sum_{i=0}^{p-2} a_i^2 -
(\sum_{i=0}^{p-2} a_i)^2$. -/
theorem trace_mul_conjL_eq {ζ : L} (hζ : IsPrimitiveRoot ζ p) (a : Fin (p - 1) → ℤ) :
    let x : L := ∑ i : Fin (p - 1), (a i : L) * ζ ^ (i : ℕ)
    Algebra.trace ℚ L (x * conjL p L x) =
      (p : ℚ) * ∑ i : Fin (p - 1), (a i : ℚ) ^ 2 - (∑ i : Fin (p - 1), (a i : ℚ)) ^ 2 := by
  intro x
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have hexp := mul_conjL_eq_sum_pairs hζ a
  dsimp only at hexp
  have htr : Algebra.trace ℚ L (x * conjL p L x) =
      (traceFormCoeff p a 0 : ℚ) * ((p : ℚ) - 1) +
        ∑ k ∈ Finset.Icc 1 (p - 2), (traceFormCoeff p a k : ℚ) * (-2 : ℚ) := by
    rw [hexp, map_add, map_sum,
      show ((traceFormCoeff p a 0 : ℤ) : L) = algebraMap ℚ L (traceFormCoeff p a 0 : ℚ) by
        simp,
      Algebra.trace_algebraMap, IsCyclotomicExtension.finrank L (cyclotomic_irr (p := p)),
      Nat.totient_prime Fact.out, nsmul_eq_mul, mul_comm,
      Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hndvd : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt hk.1 (by omega)
    rw [show ((traceFormCoeff p a k : ℤ) : L) * (ζ ^ k + ζ⁻¹ ^ k) =
        (traceFormCoeff p a k : ℚ) • (ζ ^ k + ζ⁻¹ ^ k) by
        rw [Algebra.smul_def]; simp,
      map_smul, smul_eq_mul, trace_zeta_add_inv hζ hndvd]
  have hsum_A : (traceFormCoeff p a 0 : ℚ) +
      2 * ∑ k ∈ Finset.Icc 1 (p - 2), (traceFormCoeff p a k : ℚ) =
      (∑ i : Fin (p - 1), (a i : ℚ)) ^ 2 := by
    have hz := congrArg (Int.cast (R := ℚ))
      (sum_traceFormCoeff_eq_sq p (Fact.out : p.Prime).one_lt.le a)
    push_cast at hz
    exact hz
  have hA0_sq : (traceFormCoeff p a 0 : ℚ) = ∑ i : Fin (p - 1), (a i : ℚ) ^ 2 := by
    dsimp only [traceFormCoeff]
    rw [Nat.sub_zero, Int.cast_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [add_zero, i.2, ↓reduceDIte, Fin.eta, Int.cast_mul, sq]
  rw [htr]
  have hmul2 : ∑ k ∈ Finset.Icc 1 (p - 2), (traceFormCoeff p a k : ℚ) * (-2 : ℚ) =
      -(2 * ∑ k ∈ Finset.Icc 1 (p - 2), (traceFormCoeff p a k : ℚ)) := by
    rw [← Finset.sum_mul, mul_comm _ (-2 : ℚ), neg_mul]
  rw [hmul2]
  linear_combination -hsum_A + (p : ℚ) * hA0_sq

include hL in
/-- Difference-of-squares form of the cyclotomic trace form:
$\mathrm{Tr}_{L/\mathbb{Q}}(x \overline{x}) = \sum_{i=0}^{p-2} a_i^2 +
\sum_{0 \le i < j \le p-2} (a_i - a_j)^2$. -/
theorem trace_mul_conjL_eq_sum_sq {ζ : L} (hζ : IsPrimitiveRoot ζ p) (a : Fin (p - 1) → ℤ) :
    let x : L := ∑ i : Fin (p - 1), (a i : L) * ζ ^ (i : ℕ)
    Algebra.trace ℚ L (x * conjL p L x) =
      ∑ i : Fin (p - 1), (a i : ℚ) ^ 2 +
        ∑ i : Fin (p - 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (p - 1) ↦ i < j),
          ((a i : ℚ) - (a j : ℚ)) ^ 2 := by
  intro x
  rw [trace_mul_conjL_eq hζ a]
  have hdiff : ∑ i : Fin (p - 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (p - 1) ↦ i < j),
      ((a i : ℚ) - (a j : ℚ)) ^ 2 =
      ((p - 1 : ℕ) : ℚ) * ∑ i : Fin (p - 1), (a i : ℚ) ^ 2 -
        (∑ i : Fin (p - 1), (a i : ℚ)) ^ 2 := by
    have hz := congrArg (Int.cast (R := ℚ)) (sum_sq_sub_eq_int (p - 1) a)
    simpa using hz
  rw [hdiff, Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one]
  ring

include hL in
/-- Shifted-basis version of `trace_mul_conjL_eq`: for
$x = \sum_{i=0}^{p-2} b_i \zeta_p^{i+1}$,
$\mathrm{Tr}_{L/\mathbb{Q}}(x \overline{x}) = p \sum_{i=0}^{p-2} b_i^2 -
(\sum_{i=0}^{p-2} b_i)^2$. -/
theorem trace_shifted_mul_conjL_eq {ζ : L} (hζ : IsPrimitiveRoot ζ p) (b : Fin (p - 1) → ℤ) :
    let x : L := ∑ i : Fin (p - 1), (b i : L) * ζ ^ ((i : ℕ) + 1)
    Algebra.trace ℚ L (x * conjL p L x) =
      (p : ℚ) * ∑ i : Fin (p - 1), (b i : ℚ) ^ 2 - (∑ i : Fin (p - 1), (b i : ℚ)) ^ 2 := by
  intro x
  let y : L := ∑ i : Fin (p - 1), (b i : L) * ζ ^ (i : ℕ)
  have hne : ζ ≠ 0 := hζ.ne_zero (prime_ne_zero (p := p))
  have hxy : x = ζ * y := by
    dsimp only [x, y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ']
    ring
  have hprod : x * conjL p L x = y * conjL p L y := by
    rw [hxy, map_mul, conjL_zeta hζ]
    calc (ζ * y) * (ζ⁻¹ * conjL p L y) = (ζ * ζ⁻¹) * (y * conjL p L y) := by ring
      _ = y * conjL p L y := by rw [mul_inv_cancel₀ hne, one_mul]
  rw [hprod]
  exact trace_mul_conjL_eq hζ b

private lemma pred_le_sum_sq_add_sum_sub_sq {n : ℕ} {a : Fin n → ℤ}
    (ha : ∃ i : Fin n, a i ≠ 0) :
    (n : ℤ) ≤ ∑ i : Fin n, a i ^ 2 +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (a i - a j) ^ 2 := by
  let Z : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ a i = 0)
  let Nz : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ a i ≠ 0)
  have hpart : Z.card + Nz.card = n := by
    simpa [Z, Nz, Fintype.card_fin] using Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (p := fun i : Fin n ↦ a i = 0)
  have hm_pos : 0 < Nz.card := by
    obtain ⟨i₀, hi₀⟩ := ha
    exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  have hsum_a : (Nz.card : ℤ) ≤ ∑ i : Fin n, a i ^ 2 := by
    have hsub : ∑ _ ∈ Nz, (1 : ℤ) ≤ ∑ i ∈ Nz, a i ^ 2 :=
      Finset.sum_le_sum fun i hi ↦ by
        have hne : a i ≠ 0 := (Finset.mem_filter.mp hi).2
        have habs : 1 ≤ |a i| := Int.one_le_abs hne
        nlinarith [sq_abs (a i)]
    have hsplit : ∑ i : Fin n, a i ^ 2 = ∑ i ∈ Nz, a i ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ a i ≠ 0)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ a i ≠ 0), a i ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have : a i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
          simp [this]
      rw [h0, add_zero]
    rw [hsplit]
    simpa using hsub
  by_cases hZ0 : Z.card = 0
  · have hm : Nz.card = n := by omega
    have hdiff_nn : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        (a i - a j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [hm] at hsum_a
    linarith
  · have hk_pos : 0 < Z.card := Nat.pos_of_ne_zero hZ0
    have hpairs : (Z.card : ℤ) * (Nz.card : ℤ) ≤
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (a i - a j) ^ 2 := by
      let S_lt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
      let P_sub : Finset (Fin n × Fin n) :=
        S_lt.filter (fun p ↦ (a p.1 = 0 ∧ a p.2 ≠ 0) ∨ (a p.1 ≠ 0 ∧ a p.2 = 0))
      have hS_eq : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (a i - a j) ^ 2 =
          ∑ p ∈ S_lt, (a p.1 - a p.2) ^ 2 := by
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun q _ ↦ (q.1, q.2))
          (fun q hq ↦ by
            rw [Finset.mem_sigma, Finset.mem_filter] at hq
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2.2⟩)
          (fun _ _ _ _ h ↦ Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
          (fun p hp ↦ ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩, rfl⟩)
          fun _ _ ↦ rfl
      have hcard_P : P_sub.card = Z.card * Nz.card := by
        rw [← Finset.card_product]
        refine Finset.card_bij (fun p _ ↦ if a p.1 = 0 then (p.1, p.2) else (p.2, p.1))
          (fun p hp ↦ ?_) (fun p1 hp1 p2 hp2 h ↦ ?_) (fun q hq ↦ ?_)
        · rw [Finset.mem_filter] at hp
          rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [ite_eq_left h1, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
            exact ⟨⟨Finset.mem_univ _, h1⟩, ⟨Finset.mem_univ _, h2⟩⟩
          · rw [ite_eq_right h1, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
            exact ⟨⟨Finset.mem_univ _, h2⟩, ⟨Finset.mem_univ _, h1⟩⟩
        · rw [Finset.mem_filter] at hp1 hp2
          have hp1_lt : p1.1 < p1.2 := (Finset.mem_filter.mp hp1.1).2
          have hp2_lt : p2.1 < p2.2 := (Finset.mem_filter.mp hp2.1).2
          by_cases h1 : a p1.1 = 0 <;> by_cases h2 : a p2.1 = 0
          · rw [ite_eq_left h1, ite_eq_left h2] at h
            exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
          · rw [ite_eq_left h1, ite_eq_right h2] at h
            have hc1 := congrArg Prod.fst h
            have hc2 := congrArg Prod.snd h
            dsimp only at hc1 hc2
            exfalso; omega
          · rw [ite_eq_right h1, ite_eq_left h2] at h
            have hc1 := congrArg Prod.fst h
            have hc2 := congrArg Prod.snd h
            dsimp only at hc1 hc2
            exfalso; omega
          · rw [ite_eq_right h1, ite_eq_right h2] at h
            exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hq
          have hne : q.1 ≠ q.2 := fun h0 ↦ hq.2.2 (h0 ▸ hq.1.2)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · refine ⟨(q.1, q.2), Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Or.inl ⟨hq.1.2, hq.2.2⟩⟩, ?_⟩
            rw [ite_eq_left hq.1.2]
          · refine ⟨(q.2, q.1), Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Or.inr ⟨hq.2.2, hq.1.2⟩⟩, ?_⟩
            rw [ite_eq_right hq.2.2]
      have hP_le : (P_sub.card : ℤ) ≤ ∑ p ∈ S_lt, (a p.1 - a p.2) ^ 2 := by
        have h1 : (P_sub.card : ℤ) ≤ ∑ p ∈ P_sub, (a p.1 - a p.2) ^ 2 := by
          calc (P_sub.card : ℤ) = ∑ _ ∈ P_sub, (1 : ℤ) := by simp
            _ ≤ ∑ p ∈ P_sub, (a p.1 - a p.2) ^ 2 := Finset.sum_le_sum fun p hp ↦ by
                have hp' := (Finset.mem_filter.mp hp).2
                rcases hp' with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [h1, zero_sub, neg_sq]
                  have : 1 ≤ |a p.2| := Int.one_le_abs h2
                  nlinarith [sq_abs (a p.2)]
                · rw [h2, sub_zero]
                  have : 1 ≤ |a p.1| := Int.one_le_abs h1
                  nlinarith [sq_abs (a p.1)]
        have h2 : ∑ p ∈ P_sub, (a p.1 - a p.2) ^ 2 ≤ ∑ p ∈ S_lt, (a p.1 - a p.2) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
        exact h1.trans h2
      rw [hS_eq, show (Z.card : ℤ) * (Nz.card : ℤ) = (P_sub.card : ℤ) from by
        exact_mod_cast hcard_P.symm]
      exact hP_le
    have hquad : (n : ℤ) ≤ (Nz.card : ℤ) + (Z.card : ℤ) * (Nz.card : ℤ) := by
      have h1 : (Z.card : ℤ) * ((Nz.card : ℤ) - 1) ≥ 0 :=
        mul_nonneg (Nat.cast_nonneg _) (by omega)
      nlinarith
    linarith

end TraceFormTheorems

/-- For every nonzero $x \in \mathcal{O}_L$,
$\mathrm{Tr}_{L/\mathbb{Q}}(x \overline{x}) \ge p - 1$. -/
theorem pred_le_trace_mul_conjL (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
    [IsCyclotomicExtension {p} ℚ L] {x : 𝓞 L} (hx : x ≠ 0) :
    ((p - 1 : ℕ) : ℚ) ≤ Algebra.trace ℚ L ((x : L) * conjL p L (x : L)) := by
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta p ℚ L) p :=
    IsCyclotomicExtension.zeta_spec p ℚ L
  let b := cyclotomicPowerBasisZ (p := p) (L := L) hζ
  let a : Fin (p - 1) → ℤ := b.repr x
  have hx_eq : (x : L) = ∑ i : Fin (p - 1),
      (a i : L) * (IsCyclotomicExtension.zeta p ℚ L) ^ (i : ℕ) := by
    have hsr := congrArg (algebraMap (𝓞 L) L) (b.sum_repr x).symm
    rw [map_sum] at hsr
    refine hsr.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_zsmul, show algebraMap (𝓞 L) L (b i) = (IsCyclotomicExtension.zeta p ℚ L) ^ (i : ℕ)
      from coe_cyclotomicPowerBasisZ (p := p) hζ i, zsmul_eq_mul]
  have ha_ne : ∃ i : Fin (p - 1), a i ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hx
    rw [← b.sum_repr x]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [show b.repr x i = a i from rfl, h0 i, zero_smul]
  rw [hx_eq, trace_mul_conjL_eq_sum_sq hζ a]
  exact_mod_cast pred_le_sum_sq_add_sum_sub_sq ha_ne

/-- At $x = 1 \in \mathcal{O}_L$, $\mathrm{Tr}_{L/\mathbb{Q}}(1 \cdot \overline{1}) = p - 1$. -/
theorem trace_one_mul_conjL (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {p} ℚ L] :
    Algebra.trace ℚ L (((1 : 𝓞 L) : L) * conjL p L ((1 : 𝓞 L) : L)) = ((p - 1 : ℕ) : ℚ) := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : NeZero p := ⟨prime_ne_zero (p := p)⟩
  rw [show ((1 : 𝓞 L) : L) = 1 from map_one (algebraMap (𝓞 L) L), map_one, mul_one,
    show (1 : L) = algebraMap ℚ L 1 from (map_one _).symm, Algebra.trace_algebraMap,
    IsCyclotomicExtension.finrank L (cyclotomic_irr (p := p)), Nat.totient_prime Fact.out,
    nsmul_eq_mul, mul_one]

/-- The minimum nonzero value of $\mathrm{Tr}_{L/\mathbb{Q}}(x \overline{x})$ on $\mathcal{O}_L$
is $p - 1$, attained at $x = 1$. -/
theorem isLeast_trace_mul_conjL (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {p} ℚ L] :
    IsLeast
      {d : ℤ | ∃ x : 𝓞 L, x ≠ 0 ∧ (d : ℚ) = Algebra.trace ℚ L ((x : L) * conjL p L (x : L))}
      ((p - 1 : ℕ) : ℤ) := by
  refine ⟨⟨1, one_ne_zero, ?_⟩, fun d hd ↦ ?_⟩
  · simp only [trace_one_mul_conjL, Int.cast_natCast]
  · obtain ⟨x, hx, rfl_d⟩ := hd
    have hle := pred_le_trace_mul_conjL p hx
    rw [← rfl_d] at hle
    exact_mod_cast hle

section TraceFormSubfield

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
  [hL : IsCyclotomicExtension {p} ℚ L]

private noncomputable def subfieldShiftEquiv {ζ : L} (hζ : IsPrimitiveRoot ζ p) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) {s r : ℕ} (hrs : r * s = p - 1) :
    Fin r × Fin s ≃ Fin (p - 1) := by
  let g : Fin r × Fin s → Fin (p - 1) := fun x ↦
    ⟨(u ^ ((x.1 : ℕ) * s + (x.2 : ℕ))) % p - 1, by
      have hlt := Nat.mod_lt (u ^ ((x.1 : ℕ) * s + (x.2 : ℕ))) (prime_pos (p := p))
      have hne0 : (u ^ ((x.1 : ℕ) * s + (x.2 : ℕ))) % p ≠ 0 := by
        intro h0
        have hdvd : p ∣ u ^ ((x.1 : ℕ) * s + (x.2 : ℕ)) := Nat.dvd_of_mod_eq_zero h0
        have hu0 : (u : ZMod p) = 0 := by
          have hzk : (u ^ ((x.1 : ℕ) * s + (x.2 : ℕ)) : ZMod p) = 0 := by
            rw [← Nat.cast_pow]; exact (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
          by_contra hu_ne; exact pow_ne_zero _ hu_ne hzk
        have hord := congrArg orderOf hu0
        rw [hu, orderOf_zero] at hord
        have := (Fact.out : p.Prime).two_le
        omega
      omega⟩
  have hg_inj : Function.Injective g := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hij
    have hval := congrArg Fin.val hij
    dsimp only [g] at hval
    have hmod_ne : ∀ k, (u ^ k) % p ≠ 0 := fun k h0 ↦ by
      have hdvd : p ∣ u ^ k := Nat.dvd_of_mod_eq_zero h0
      have hu0 : (u : ZMod p) = 0 := by
        have hzk : (u ^ k : ZMod p) = 0 := by
          rw [← Nat.cast_pow]; exact (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
        by_contra hu_ne; exact pow_ne_zero _ hu_ne hzk
      have hord := congrArg orderOf hu0
      rw [hu, orderOf_zero] at hord
      have := (Fact.out : p.Prime).two_le
      omega
    have heqm : (u ^ ((i₁ : ℕ) * s + (j₁ : ℕ))) % p = (u ^ ((i₂ : ℕ) * s + (j₂ : ℕ))) % p := by
      have hn1 := hmod_ne ((i₁ : ℕ) * s + (j₁ : ℕ))
      have hn2 := hmod_ne ((i₂ : ℕ) * s + (j₂ : ℕ))
      omega
    have hzeta : ζ ^ (u ^ ((i₁ : ℕ) * s + (j₁ : ℕ))) = ζ ^ (u ^ ((i₂ : ℕ) * s + (j₂ : ℕ))) := by
      calc ζ ^ (u ^ ((i₁ : ℕ) * s + (j₁ : ℕ)))
          = ζ ^ ((u ^ ((i₁ : ℕ) * s + (j₁ : ℕ))) % p) := by
            conv_lhs =>
              rw [← Nat.div_add_mod (u ^ ((i₁ : ℕ) * s + (j₁ : ℕ))) p, pow_add, pow_mul,
                hζ.pow_eq_one, one_pow, one_mul]
        _ = ζ ^ ((u ^ ((i₂ : ℕ) * s + (j₂ : ℕ))) % p) := by rw [heqm]
        _ = ζ ^ (u ^ ((i₂ : ℕ) * s + (j₂ : ℕ))) := by
            conv_rhs =>
              rw [← Nat.div_add_mod (u ^ ((i₂ : ℕ) * s + (j₂ : ℕ))) p, pow_add, pow_mul,
                hζ.pow_eq_one, one_pow, one_mul]
    have hres := zeta_pow_u_inj_zero_based hζ u hu hrs i₁.2 i₂.2 j₁.2 j₂.2 hzeta
    exact Prod.ext (Fin.ext hres.1) (Fin.ext hres.2)
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg_inj, by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hrs]⟩
  exact Equiv.ofBijective g hg_bij

omit [NumberField L] hL in
private lemma zeta_pow_subfieldShiftEquiv {ζ : L} (hζ : IsPrimitiveRoot ζ p) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) {s r : ℕ} (hrs : r * s = p - 1) (x : Fin r × Fin s) :
    ζ ^ ((subfieldShiftEquiv hζ u hu hrs x : ℕ) + 1) =
      ζ ^ (u ^ ((x.1 : ℕ) * s + (x.2 : ℕ))) := by
  have hne : (u ^ ((x.1 : ℕ) * s + (x.2 : ℕ))) % p ≠ 0 := by
    intro h0
    have hdvd : p ∣ u ^ ((x.1 : ℕ) * s + (x.2 : ℕ)) := Nat.dvd_of_mod_eq_zero h0
    have hu0 : (u : ZMod p) = 0 := by
      have hzk : (u ^ ((x.1 : ℕ) * s + (x.2 : ℕ)) : ZMod p) = 0 := by
        rw [← Nat.cast_pow]; exact (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
      by_contra hu_ne; exact pow_ne_zero _ hu_ne hzk
    have hord := congrArg orderOf hu0
    rw [hu, orderOf_zero] at hord
    have := (Fact.out : p.Prime).two_le
    omega
  have hval : ((subfieldShiftEquiv hζ u hu hrs x : Fin (p - 1)) : ℕ) + 1 =
      (u ^ ((x.1 : ℕ) * s + (x.2 : ℕ))) % p := by
    change (u ^ ((x.1 : ℕ) * s + (x.2 : ℕ))) % p - 1 + 1 = _
    exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)
  rw [hval]
  conv_rhs =>
    rw [← Nat.div_add_mod (u ^ ((x.1 : ℕ) * s + (x.2 : ℕ))) p, pow_add, pow_mul,
      hζ.pow_eq_one, one_pow, one_mul]

include hL in
/-- Trace form on a subfield $K \subseteq L$: for
$x = \sum_{i=0}^{s-1} a_i \theta^i(t) \in K$ with $a_i \in \mathbb{Z}$,
$\mathrm{Tr}_{K/\mathbb{Q}}(x \overline{x}) = p \sum_{i=0}^{s-1} a_i^2 -
\frac{p - 1}{s} (\sum_{i=0}^{s-1} a_i)^2$. -/
theorem trace_mul_conjSubfield_eq (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (a : Fin (Module.finrank ℚ K) → ℤ) :
    let x : K := ∑ i : Fin (Module.finrank ℚ K),
      a i • (thetaGen K u hu ^ (i : ℕ)) (traceGen K ζ)
    Algebra.trace ℚ K (x * conjSubfield p K x) =
      (p : ℚ) * ∑ i : Fin (Module.finrank ℚ K), (a i : ℚ) ^ 2 -
        ((p - 1 : ℚ) / (Module.finrank ℚ K : ℚ)) *
          (∑ i : Fin (Module.finrank ℚ K), (a i : ℚ)) ^ 2 := by
  intro x
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  have : FiniteDimensional K L := Module.Finite.right ℚ K L
  let s := Module.finrank ℚ K
  let r := (p - 1) / s
  have hs_dvd : s ∣ p - 1 := finrank_subfield_dvd K
  have hrs : r * s = p - 1 := Nat.div_mul_cancel hs_dvd
  have hs_pos : 0 < s := Module.finrank_pos
  have hr_pos : 0 < r :=
    Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) hs_dvd) hs_pos
  have hr_eq_rat : ((p - 1 : ℚ) / (s : ℚ)) = (r : ℚ) := by
    have hrsQ : (r : ℚ) * (s : ℚ) = (p : ℚ) - 1 := by
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
      exact_mod_cast (by zify [hp1] at hrs ⊢; exact hrs)
    exact (div_eq_iff (Nat.cast_ne_zero.mpr hs_pos.ne')).mpr hrsQ.symm
  let e := subfieldShiftEquiv hζ u hu hrs
  let b : Fin (p - 1) → ℤ := fun k ↦ a (e.symm k).2
  have hxL : (x : L) = ∑ k : Fin (p - 1), (b k : L) * ζ ^ ((k : ℕ) + 1) := by
    have hx_sum : (x : L) = ∑ i : Fin s, ∑ j : Fin r,
        (a i : L) * ζ ^ (u ^ ((j : ℕ) * s + (i : ℕ))) := by
      dsimp only [x]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coe_thetaGen_pow_traceGen K hζ u hu (i : ℕ),
        ← Fin.sum_univ_eq_sum_range (fun j ↦ ζ ^ (u ^ (j * s + (i : ℕ)))) r, zsmul_eq_mul,
        Finset.mul_sum]
    rw [hx_sum, Finset.sum_comm, ← Fintype.sum_prod_type
      (fun y : Fin r × Fin s ↦ (a y.2 : L) * ζ ^ (u ^ ((y.1 : ℕ) * s + (y.2 : ℕ))))]
    refine Fintype.sum_equiv e _ _ fun y ↦ ?_
    dsimp only [b]
    rw [Equiv.symm_apply_apply, zeta_pow_subfieldShiftEquiv hζ u hu hrs y]
  have htrL : Algebra.trace ℚ L ((x : L) * conjL p L (x : L)) =
      (r : ℚ) * Algebra.trace ℚ K (x * conjSubfield p K x) := by
    have htrans := Algebra.trace_trace (R := ℚ) (S := K) (T := L)
      (algebraMap K L (x * conjSubfield p K x))
    have hmap : algebraMap K L (x * conjSubfield p K x) = (x : L) * conjL p L (x : L) := by
      rw [map_mul]
      exact congrArg ((x : L) * ·) (coe_conjSubfield_apply p K x)
    rw [Algebra.trace_algebraMap, map_nsmul, nsmul_eq_mul,
      finrank_over_subfield_eq (p := p) K] at htrans
    rw [hmap] at htrans
    exact htrans.symm
  have htrL_val : Algebra.trace ℚ L ((x : L) * conjL p L (x : L)) =
      (r : ℚ) * ((p : ℚ) * ∑ i : Fin s, (a i : ℚ) ^ 2 -
        (r : ℚ) * (∑ i : Fin s, (a i : ℚ)) ^ 2) := by
    rw [hxL, trace_shifted_mul_conjL_eq hζ b]
    have hsq_sum : ∑ k : Fin (p - 1), (b k : ℚ) ^ 2 =
        (r : ℚ) * ∑ i : Fin s, (a i : ℚ) ^ 2 := by
      rw [Fintype.sum_equiv e.symm (fun k ↦ (b k : ℚ) ^ 2)
          (fun y : Fin r × Fin s ↦ (a y.2 : ℚ) ^ 2) (fun _ ↦ rfl),
        Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
    have hlin_sum : ∑ k : Fin (p - 1), (b k : ℚ) =
        (r : ℚ) * ∑ i : Fin s, (a i : ℚ) := by
      rw [Fintype.sum_equiv e.symm (fun k ↦ (b k : ℚ))
          (fun y : Fin r × Fin s ↦ (a y.2 : ℚ)) (fun _ ↦ rfl),
        Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [hsq_sum, hlin_sum]
    ring
  rw [hr_eq_rat]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hr_pos.ne')
  exact htrL.symm.trans htrL_val

include hL in
/-- Integer-coefficient form of `trace_mul_conjSubfield_eq` using exact natural division
$r = (p - 1) / s$. -/
theorem trace_mul_conjSubfield_eq_int (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (a : Fin (Module.finrank ℚ K) → ℤ) :
    let x : K := ∑ i : Fin (Module.finrank ℚ K),
      a i • (thetaGen K u hu ^ (i : ℕ)) (traceGen K ζ)
    Algebra.trace ℚ K (x * conjSubfield p K x) =
      (((p : ℤ) * ∑ i : Fin (Module.finrank ℚ K), a i ^ 2 -
        (((p - 1) / Module.finrank ℚ K : ℕ) : ℤ) *
          (∑ i : Fin (Module.finrank ℚ K), a i) ^ 2 : ℤ) : ℚ) := by
  intro x
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  have hs_dvd : Module.finrank ℚ K ∣ p - 1 := finrank_subfield_dvd K
  have hrs : (p - 1) / Module.finrank ℚ K * Module.finrank ℚ K = p - 1 :=
    Nat.div_mul_cancel hs_dvd
  have hs_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hr_eq : ((p - 1 : ℚ) / (Module.finrank ℚ K : ℚ)) =
      (((p - 1) / Module.finrank ℚ K : ℕ) : ℚ) := by
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    have hrsQ : (((p - 1) / Module.finrank ℚ K : ℕ) : ℚ) * (Module.finrank ℚ K : ℚ) =
        (p : ℚ) - 1 := by
      exact_mod_cast (by zify [hp1] at hrs ⊢; exact hrs)
    exact (div_eq_iff (Nat.cast_ne_zero.mpr hs_pos.ne')).mpr hrsQ.symm
  rw [trace_mul_conjSubfield_eq K hζ u hu a, hr_eq]
  push_cast
  rfl

include hL in
/-- Difference-of-squares form of the subfield trace form:
$\mathrm{Tr}_{K/\mathbb{Q}}(x \overline{x}) = \sum_{i=0}^{s-1} a_i^2 +
r \sum_{0 \le i < j \le s-1} (a_i - a_j)^2$. -/
theorem trace_mul_conjSubfield_eq_sum_sq (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1)
    (a : Fin (Module.finrank ℚ K) → ℤ) :
    let x : K := ∑ i : Fin (Module.finrank ℚ K),
      a i • (thetaGen K u hu ^ (i : ℕ)) (traceGen K ζ)
    Algebra.trace ℚ K (x * conjSubfield p K x) =
      ∑ i : Fin (Module.finrank ℚ K), (a i : ℚ) ^ 2 +
        (((p - 1) / Module.finrank ℚ K : ℕ) : ℚ) *
          ∑ i : Fin (Module.finrank ℚ K),
            ∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℚ K) ↦ i < j),
              ((a i : ℚ) - (a j : ℚ)) ^ 2 := by
  intro x
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  have hrs : (p - 1) / Module.finrank ℚ K * Module.finrank ℚ K = p - 1 :=
    Nat.div_mul_cancel (finrank_subfield_dvd K)
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hrsQ : (((p - 1) / Module.finrank ℚ K : ℕ) : ℚ) * (Module.finrank ℚ K : ℚ) =
      (p : ℚ) - 1 := by
    exact_mod_cast (by zify [hp1] at hrs ⊢; exact hrs)
  have hdiff : ∑ i : Fin (Module.finrank ℚ K),
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℚ K) ↦ i < j),
        ((a i : ℚ) - (a j : ℚ)) ^ 2 =
      (Module.finrank ℚ K : ℚ) * ∑ i : Fin (Module.finrank ℚ K), (a i : ℚ) ^ 2 -
        (∑ i : Fin (Module.finrank ℚ K), (a i : ℚ)) ^ 2 := by
    have hz := congrArg (Int.cast (R := ℚ)) (sum_sq_sub_eq_int (Module.finrank ℚ K) a)
    simpa using hz
  rw [trace_mul_conjSubfield_eq_int K hζ u hu a, hdiff]
  push_cast
  calc (p : ℚ) * ∑ i : Fin (Module.finrank ℚ K), (a i : ℚ) ^ 2 -
        (((p - 1) / Module.finrank ℚ K : ℕ) : ℚ) *
          (∑ i : Fin (Module.finrank ℚ K), (a i : ℚ)) ^ 2
      = ∑ i : Fin (Module.finrank ℚ K), (a i : ℚ) ^ 2 +
          (((p - 1) / Module.finrank ℚ K : ℕ) : ℚ) * (Module.finrank ℚ K : ℚ) *
            ∑ i : Fin (Module.finrank ℚ K), (a i : ℚ) ^ 2 -
          (((p - 1) / Module.finrank ℚ K : ℕ) : ℚ) *
            (∑ i : Fin (Module.finrank ℚ K), (a i : ℚ)) ^ 2 := by
          rw [hrsQ]; ring
    _ = _ := by ring

include hL in
/-- Trace form evaluation on any element $x \in \mathcal{O}_K$ in terms of its `normalBasisZ`
coordinates. -/
theorem trace_mul_conjSubfield_normalBasisZ (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) (x : 𝓞 K) :
    let a := (normalBasisZ K hζ u hu).repr x
    Algebra.trace ℚ K ((x : K) * conjSubfield p K (x : K)) =
      (((p : ℤ) * ∑ i : Fin (Module.finrank ℚ K), a i ^ 2 -
        (((p - 1) / Module.finrank ℚ K : ℕ) : ℤ) *
          (∑ i : Fin (Module.finrank ℚ K), a i) ^ 2 : ℤ) : ℚ) := by
  intro a
  have hx : (x : K) = ∑ i : Fin (Module.finrank ℚ K),
      a i • (thetaGen K u hu ^ (i : ℕ)) (traceGen K ζ) := by
    have hsr := congrArg (algebraMap (𝓞 K) K) ((normalBasisZ K hζ u hu).sum_repr x).symm
    rw [map_sum] at hsr
    refine hsr.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_zsmul]
    exact congrArg (a i • ·) (coe_normalBasisZ K hζ u hu i)
  rw [hx]
  exact trace_mul_conjSubfield_eq_int K hζ u hu a

include hL in
/-- Positive-definiteness of the subfield trace form: for every nonzero $x \in \mathcal{O}_K$,
$\mathrm{Tr}_{K/\mathbb{Q}}(x \overline{x}) > 0$. -/
theorem trace_mul_conjSubfield_pos (K : IntermediateField ℚ L) {x : 𝓞 K} (hx : x ≠ 0) :
    0 < Algebra.trace ℚ K ((x : K) * conjSubfield p K (x : K)) := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  let ζ : L := IsCyclotomicExtension.zeta p ℚ L
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ L
  obtain ⟨u, hu⟩ : ∃ u : ℕ, orderOf (u : ZMod p) = p - 1 := by
    obtain ⟨u0, hu0⟩ := (@ZMod.isCyclic_units_prime p Fact.out).exists_generator
    refine ⟨(u0 : ZMod p).val, ?_⟩
    rw [ZMod.natCast_zmod_val, ← Units.coeHom_apply u0,
      orderOf_injective (Units.coeHom (ZMod p)) Units.coeHom_injective,
      (ZMod.orderOf_eq_pred_iff_zpowers_eq_top u0).mpr]
    ext y; simpa using hu0 y
  let b := normalBasisZ K hζ u hu
  let a := b.repr x
  have ha_ne : ∃ i : Fin (Module.finrank ℚ K), a i ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hx
    rw [← b.sum_repr x]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [show b.repr x i = a i from rfl, h0 i, zero_smul]
  have hx_eq : (x : K) = ∑ i : Fin (Module.finrank ℚ K),
      a i • (thetaGen K u hu ^ (i : ℕ)) (traceGen K ζ) := by
    have hsr := congrArg (algebraMap (𝓞 K) K) (b.sum_repr x).symm
    rw [map_sum] at hsr
    refine hsr.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_zsmul]
    exact congrArg (a i • ·) (coe_normalBasisZ K hζ u hu i)
  rw [hx_eq, trace_mul_conjSubfield_eq_sum_sq K hζ u hu a]
  obtain ⟨i₀, hi₀⟩ := ha_ne
  have hsq_pos : 0 < ∑ i : Fin (Module.finrank ℚ K), (a i : ℚ) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hi₀))
      (Finset.single_le_sum (f := fun i : Fin (Module.finrank ℚ K) ↦ (a i : ℚ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  have hdiff_nn : 0 ≤ (((p - 1) / Module.finrank ℚ K : ℕ) : ℚ) *
      ∑ i : Fin (Module.finrank ℚ K),
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Module.finrank ℚ K) ↦ i < j),
          ((a i : ℚ) - (a j : ℚ)) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

end TraceFormSubfield

end Papers.arxiv_2608_17056
