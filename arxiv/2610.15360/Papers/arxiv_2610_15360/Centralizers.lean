module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
V. S. Atabekyan, "Regular automorphisms of periodic p'-groups need not be splitting",
arXiv:2610.15360v1 (2026-10-31), https://arxiv.org/abs/2610.15360v1. Original paper copyright (c)
2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.StrictlyBurnside.CentralizerPillar
public import Papers.arxiv_2610_15360.Properties

/-!
# Centralizers and $i_a$ on Strictly Burnside Pairs (`arXiv:2610.15360v1`, §§4–5)

This module formalizes Sections 4 (`\label{p4}`) and 5 (`\label{p5}`) of V. S. Atabekyan,
*Regular automorphisms of periodic $p'$-groups need not be splitting* (`arXiv:2610.15360v1`,
2026-10-31), applying the Ivanov–Ol'shanskii centralizer theorem
`Monoid.CoprodI.ivanovOlshanskii_centralizer_strictlyBurnsideProduct` from
`PaperLib.GroupTheory.StrictlyBurnside.CentralizerPillar`.

## Main declarations

- `Papers.arxiv_2610_15360.centralizer_mem_zpowers_elemA`,
  `Papers.arxiv_2610_15360.centralizer_mem_zpowers_elemB`: in
  `StrictlyBurnsidePair p q` (for odd $p$, odd $q > 10^{10}$), the centralizer of any nontrivial
  element of $\langle a \rangle$ equals $\langle a \rangle$ and the centralizer of any nontrivial
  element of $\langle b \rangle$ equals $\langle b \rangle$ (Lemma `\ref{1.2}`).
- `Papers.arxiv_2610_15360.innerARestrict_fixedPointFree`,
  `Papers.arxiv_2610_15360.innerARestrict_pow_p_eq_one`,
  `Papers.arxiv_2610_15360.innerARestrict_pow_ne_one_of_lt`,
  `Papers.arxiv_2610_15360.orderOf_innerARestrict`,
  `Papers.arxiv_2610_15360.innerARestrict_regular_and_orderOf`: the inner automorphism $i_a$
  acts on `normalClosureB p q` as a regular (fixed-point-free) automorphism of exact order $p$
  (Lemma `\ref{reg}`).
- `Papers.arxiv_2610_15360.innerARestrict_not_isSplitting`: for distinct primes $p$ and $q$,
  the inner automorphism $i_a$ is not a splitting automorphism of period $p$ on `normalClosureB p q`
  (Lemma `\ref{ns}`).

## Source correspondence

- `arXiv:2610.15360v1` (2026-10-31):
  - Lemma `\ref{IO}`: imported as
    `Monoid.CoprodI.ivanovOlshanskii_centralizer_strictlyBurnsideProduct` and instantiated via
    `Monoid.Coprod.StrictlyBurnsideProduct.centralizer_inl_eq_zpowers` and
    `Monoid.Coprod.StrictlyBurnsideProduct.centralizer_inr_eq_zpowers`.
  - Lemma `\ref{1.2}`: `centralizer_mem_zpowers_elemA`, `centralizer_mem_zpowers_elemB`.
  - Lemma `\ref{reg}`: `innerARestrict_fixedPointFree`, `orderOf_innerARestrict`,
    `innerARestrict_regular_and_orderOf`.
  - Lemma `\ref{ns}`: `innerARestrict_not_isSplitting`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_15360

open scoped Papers.arxiv_2610_15360

section Centralizers

/-- For odd `p` and odd `q > 10 ^ 10`, the centralizer of every nontrivial element
`x ∈ Subgroup.zpowers (elemA p q)` in `StrictlyBurnsidePair p q` equals
`Subgroup.zpowers (elemA p q)`. -/
theorem centralizer_mem_zpowers_elemA {p q : ℕ} (hp_odd : Odd p) (hq_odd : Odd q)
    (hq_gt : 10 ^ 10 < q) {x : StrictlyBurnsidePair p q}
    (hx_mem : x ∈ Subgroup.zpowers (elemA p q)) (hx_ne : x ≠ 1) :
    Subgroup.centralizer {x} = Subgroup.zpowers (elemA p q) := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx_mem
  have hgen : cyclicGen p ^ k ≠ 1 := fun h ↦ hx_ne (by rw [elemA_def, ← map_zpow, h, map_one])
  have hres := Monoid.Coprod.StrictlyBurnsideProduct.centralizer_inl_eq_zpowers
    (A := Multiplicative (ZMod p)) (B := Multiplicative (ZMod q)) (n := q)
    hq_odd hq_gt (PaperLib.Group.hasNoInvolutions_multiplicative_zmod hp_odd)
    (PaperLib.Group.hasNoInvolutions_multiplicative_zmod hq_odd)
    (zpowers_cyclicGen p) hgen
  simpa only [elemA_def, ← map_zpow] using hres

/-- For odd `p` and odd `q > 10 ^ 10`, the centralizer of every nontrivial element
`y ∈ Subgroup.zpowers (elemB p q)` in `StrictlyBurnsidePair p q` equals
`Subgroup.zpowers (elemB p q)`. -/
theorem centralizer_mem_zpowers_elemB {p q : ℕ} (hp_odd : Odd p) (hq_odd : Odd q)
    (hq_gt : 10 ^ 10 < q) {y : StrictlyBurnsidePair p q}
    (hy_mem : y ∈ Subgroup.zpowers (elemB p q)) (hy_ne : y ≠ 1) :
    Subgroup.centralizer {y} = Subgroup.zpowers (elemB p q) := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy_mem
  have hgen : cyclicGen q ^ k ≠ 1 := fun h ↦ hy_ne (by rw [elemB_def, ← map_zpow, h, map_one])
  have hres := Monoid.Coprod.StrictlyBurnsideProduct.centralizer_inr_eq_zpowers
    (A := Multiplicative (ZMod p)) (B := Multiplicative (ZMod q)) (n := q)
    hq_odd hq_gt (PaperLib.Group.hasNoInvolutions_multiplicative_zmod hp_odd)
    (PaperLib.Group.hasNoInvolutions_multiplicative_zmod hq_odd)
    (zpowers_cyclicGen q) hgen
  simpa only [elemB_def, ← map_zpow] using hres

end Centralizers

section InnerAutomorphismProperties

/-- For odd `p > 1` and odd `q > 10 ^ 10`, the restricted inner automorphism `innerARestrict p q`
is regular (fixed-point-free) on `normalClosureB p q`. -/
theorem innerARestrict_fixedPointFree {p q : ℕ} (hp_odd : Odd p) (hp1 : 1 < p)
    (hq_odd : Odd q) (hq_gt : 10 ^ 10 < q) :
    MonoidHom.FixedPointFree
      ((innerARestrict p q : MulAut (normalClosureB p q)) :
        normalClosureB p q →* normalClosureB p q) := by
  intro x hx
  have hx' : (innerARestrict p q x : StrictlyBurnsidePair p q) = x := congrArg Subtype.val hx
  rw [coe_innerARestrict_apply] at hx'
  have hcent : (x : StrictlyBurnsidePair p q) ∈ Subgroup.centralizer {elemA p q} := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    refine (?_ : elemA p q * (x : StrictlyBurnsidePair p q) =
        (x : StrictlyBurnsidePair p q) * elemA p q).symm
    calc
      elemA p q * (x : StrictlyBurnsidePair p q)
          = elemA p q * ((elemA p q)⁻¹ * (x : StrictlyBurnsidePair p q) * elemA p q) := by
            rw [hx']
      _ = (x : StrictlyBurnsidePair p q) * elemA p q := by group
  have hzA : (x : StrictlyBurnsidePair p q) ∈ Subgroup.zpowers (elemA p q) := by
    rw [← centralizer_mem_zpowers_elemA hp_odd hq_odd hq_gt
      (Subgroup.mem_zpowers (elemA p q)) (elemA_ne_one hp1 q)]
    exact hcent
  have hbot : (x : StrictlyBurnsidePair p q) ∈
      Subgroup.zpowers (elemA p q) ⊓ normalClosureB p q := ⟨hzA, x.2⟩
  rw [inf_zpowers_elemA_normalClosureB, Subgroup.mem_bot] at hbot
  exact Subtype.ext hbot

/-- Raising `innerARestrict p q` to the $p$-th power yields the identity automorphism on
`normalClosureB p q`. -/
theorem innerARestrict_pow_p_eq_one (p q : ℕ) : innerARestrict p q ^ p = 1 := by
  ext x
  rw [coe_innerARestrict_pow_apply, elemA_pow_p, inv_one, one_mul, mul_one]
  rfl

/-- For odd `p` and odd `q > 10 ^ 10`, no nontrivial power `(innerARestrict p q) ^ k` with
`0 < k < p` acts trivially on `normalClosureB p q`. -/
theorem innerARestrict_pow_ne_one_of_lt {p q k : ℕ} (hp_odd : Odd p) (hq_odd : Odd q)
    (hq_gt : 10 ^ 10 < q) (hk0 : 0 < k) (hkp : k < p) :
    innerARestrict p q ^ k ≠ 1 := by
  intro hpow
  let b₀ : normalClosureB p q := ⟨elemB p q, elemB_mem_normalClosureB p q⟩
  have hb := congrArg (fun f : MulAut (normalClosureB p q) ↦ (f b₀ : StrictlyBurnsidePair p q)) hpow
  rw [coe_innerARestrict_pow_apply, MulAut.one_apply] at hb
  have hcent : elemA p q ^ k ∈ Subgroup.centralizer {elemB p q} := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    calc
      elemA p q ^ k * elemB p q
          = elemA p q ^ k * ((elemA p q ^ k)⁻¹ * (b₀ : StrictlyBurnsidePair p q) *
              elemA p q ^ k) := by dsimp [b₀]; rw [hb]
      _ = elemB p q * elemA p q ^ k := by dsimp [b₀]; group
  have hmemB : elemA p q ^ k ∈ normalClosureB p q := by
    rw [centralizer_mem_zpowers_elemB hp_odd hq_odd hq_gt
      (Subgroup.mem_zpowers (elemB p q)) (elemB_ne_one p (by omega))] at hcent
    exact Subgroup.zpowers_le.mpr (elemB_mem_normalClosureB p q) hcent
  have hbot : elemA p q ^ k ∈ Subgroup.zpowers (elemA p q) ⊓ normalClosureB p q :=
    ⟨Subgroup.pow_mem _ (Subgroup.mem_zpowers (elemA p q)) k, hmemB⟩
  rw [inf_zpowers_elemA_normalClosureB, Subgroup.mem_bot] at hbot
  have hdvd : p ∣ k := by
    rw [← orderOf_elemA p q]
    exact orderOf_dvd_of_pow_eq_one hbot
  exact absurd (Nat.eq_zero_of_dvd_of_lt hdvd hkp) hk0.ne'

/-- For odd `p > 1` and odd `q > 10 ^ 10`, the restricted inner automorphism `innerARestrict p q`
has exact order `p`. -/
theorem orderOf_innerARestrict {p q : ℕ} (hp_odd : Odd p) (hp1 : 1 < p)
    (hq_odd : Odd q) (hq_gt : 10 ^ 10 < q) :
    orderOf (innerARestrict p q) = p := by
  have hpos : 0 < orderOf (innerARestrict p q) :=
    orderOf_pos_iff.mpr
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨p, by omega, innerARestrict_pow_p_eq_one p q⟩)
  have hle : orderOf (innerARestrict p q) ≤ p :=
    orderOf_le_of_pow_eq_one (by omega) (innerARestrict_pow_p_eq_one p q)
  rcases hle.lt_or_eq with hlt | heq
  · exact absurd (pow_orderOf_eq_one (innerARestrict p q))
      (innerARestrict_pow_ne_one_of_lt hp_odd hq_odd hq_gt hpos hlt)
  · exact heq

/-- For odd `p > 1` and odd `q > 10 ^ 10`, `innerARestrict p q` is a regular (fixed-point-free)
automorphism of order `p` of `normalClosureB p q`. -/
theorem innerARestrict_regular_and_orderOf {p q : ℕ} (hp_odd : Odd p) (hp1 : 1 < p)
    (hq_odd : Odd q) (hq_gt : 10 ^ 10 < q) :
    MonoidHom.FixedPointFree
        ((innerARestrict p q : MulAut (normalClosureB p q)) :
          normalClosureB p q →* normalClosureB p q) ∧
      orderOf (innerARestrict p q) = p :=
  ⟨innerARestrict_fixedPointFree hp_odd hp1 hq_odd hq_gt,
    orderOf_innerARestrict hp_odd hp1 hq_odd hq_gt⟩

/-- For distinct primes `p` and `q`, the restricted inner automorphism `innerARestrict p q` is
not a splitting automorphism of period `p` of `normalClosureB p q`. -/
theorem innerARestrict_not_isSplitting {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ PaperLib.MulAut.IsSplitting (innerARestrict p q) p :=
  PaperLib.MulAut.not_isSplitting_conjNormal_of_pow_ne_one (elemA p q) (elemA_pow_p p q)
    ⟨(elemB p q)⁻¹, (normalClosureB p q).inv_mem (elemB_mem_normalClosureB p q)⟩
    (pow_p_invB_mul_invA_ne_one hp hq hpq)

end InnerAutomorphismProperties

end Papers.arxiv_2610_15360
