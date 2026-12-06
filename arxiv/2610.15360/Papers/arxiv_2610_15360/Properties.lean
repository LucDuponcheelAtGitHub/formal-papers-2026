module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
V. S. Atabekyan, "Regular automorphisms of periodic p'-groups need not be splitting",
arXiv:2610.15360v1 (2026-10-31), https://arxiv.org/abs/2610.15360v1. Original paper copyright (c)
2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.Automorphism.SplittingAutomorphism
public import Papers.arxiv_2610_15360.Construction

/-!
# Structural Properties of Strictly Burnside Pairs (`arXiv:2610.15360v1`, §3)

This module formalizes Section 3 (`\label{p3}`) of V. S. Atabekyan, *Regular automorphisms of
periodic $p'$-groups need not be splitting* (`arXiv:2610.15360v1`, 2026-10-31).

## Main declarations

- `Papers.arxiv_2610_15360.existsUnique_normalForm`: unique normal form $x = a^k b^s c$ in
  $F = \langle a \rangle_p \ast \langle b \rangle_q$ with $0 \le k < p$, $0 \le s < q$, and
  $c \in C$.
- `Papers.arxiv_2610_15360.orderOf_elemA`, `Papers.arxiv_2610_15360.orderOf_elemB`,
  `Papers.arxiv_2610_15360.elemA_pow_p`, `Papers.arxiv_2610_15360.elemB_pow_q`:
  orders $p$ and $q$ of $a$ and $b$ in $F/N$ (Lemma `\ref{a,b}`).
- `Papers.arxiv_2610_15360.pow_pq_eq_one`,
  `Papers.arxiv_2610_15360.hasExponentDividing_strictlyBurnsidePair`,
  `Papers.arxiv_2610_15360.isMulTorsion_strictlyBurnsidePair`: $F/N$ is a periodic group of
  period dividing $pq$ (Lemma `\ref{pq}`).
- `Papers.arxiv_2610_15360.elemA_mul_elemB_pow_p_ne_one`,
  `Papers.arxiv_2610_15360.elemA_mul_elemB_pow_q_ne_one`,
  `Papers.arxiv_2610_15360.orderOf_elemA_mul_elemB`,
  `Papers.arxiv_2610_15360.orderOf_invB_mul_invA`,
  `Papers.arxiv_2610_15360.pow_p_invB_mul_invA_ne_one`,
  `Papers.arxiv_2610_15360.exponent_strictlyBurnsidePair`: element $ab$ (and $b^{-1}a^{-1}$)
  has order $pq$ in $F/N$, yielding exact exponent $pq$ (Lemma `\ref{ab}`).
- `Papers.arxiv_2610_15360.normalClosureB_le_ker_delta_comp_beta`,
  `Papers.arxiv_2610_15360.inf_zpowers_elemA_normalClosureB`,
  `Papers.arxiv_2610_15360.disjoint_zpowers_elemA_normalClosureB`: trivial intersection
  $\langle a \rangle \cap \langle b \rangle^{F/N} = \{1\}$ (Lemma `\ref{acap}`).
- `Papers.arxiv_2610_15360.map_alpha_cartesianSubgroup_le_normalClosureB`,
  `Papers.arxiv_2610_15360.mem_normalClosureB_iff_delta_beta_eq_one`,
  `Papers.arxiv_2610_15360.pow_q_eq_one_of_mem_normalClosureB`,
  `Papers.arxiv_2610_15360.hasExponentDividing_normalClosureB`,
  `Papers.arxiv_2610_15360.isMulTorsion_normalClosureB`,
  `Papers.arxiv_2610_15360.exponent_normalClosureB`,
  `Papers.arxiv_2610_15360.isPPrimeGroup_normalClosureB`: the normal closure
  $\langle b \rangle^{F/N}$ is a periodic group of period $q$ and a periodic $p'$-group when $p, q$
  are distinct primes (Lemma `\ref{bFN}`).

## Source correspondence

- `arXiv:2610.15360v1` (2026-10-31):
  - Section 3 (normal form, line 126): `existsUnique_normalForm`.
  - Lemma `\ref{a,b}`: `orderOf_elemA`, `orderOf_elemB`, `elemA_pow_p`, `elemB_pow_q`.
  - Lemma `\ref{pq}`: `pow_pq_eq_one`, `hasExponentDividing_strictlyBurnsidePair`,
    `isMulTorsion_strictlyBurnsidePair`.
  - Lemma `\ref{ab}`: `elemA_mul_elemB_pow_p_ne_one`, `elemA_mul_elemB_pow_q_ne_one`,
    `orderOf_elemA_mul_elemB`, `orderOf_invB_mul_invA`, `pow_p_invB_mul_invA_ne_one`,
    `exponent_strictlyBurnsidePair`.
  - Lemma `\ref{acap}`: `inf_zpowers_elemA_normalClosureB`, `disjoint_zpowers_elemA_normalClosureB`.
  - Lemma `\ref{bFN}`: `mem_normalClosureB_iff_delta_beta_eq_one`,
    `pow_q_eq_one_of_mem_normalClosureB`, `hasExponentDividing_normalClosureB`,
    `isMulTorsion_normalClosureB`, `exponent_normalClosureB`, `isPPrimeGroup_normalClosureB`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_15360

open scoped Papers.arxiv_2610_15360

section NormalForm

private lemma cyclicGen_pow_val_toAdd {n : ℕ} [NeZero n] (u : Multiplicative (ZMod n)) :
    cyclicGen n ^ (Multiplicative.toAdd u).val = u :=
  Multiplicative.toAdd.injective (by
    rw [toAdd_pow, cyclicGen_def, toAdd_ofAdd, nsmul_one, ZMod.natCast_zmod_val])

private lemma val_natCast_eq_of_lt {n k : ℕ} (hk : k < n) :
    (Multiplicative.toAdd (cyclicGen n ^ k)).val = k := by
  rw [toAdd_pow, cyclicGen_def, toAdd_ofAdd, nsmul_one, ZMod.val_natCast_of_lt hk]

/-- Unique normal form in $F = \langle a \rangle_p \ast \langle b \rangle_q$: every element
$x \in F$ can be written uniquely as $a^k b^s c$ with $0 \le k < p$, $0 \le s < q$, $c \in C$. -/
theorem existsUnique_normalForm {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (x : freeProdCyclic p q) :
    ∃! t : {k : ℕ // k < p} × {s : ℕ // s < q} × cartesianSubgroup p q,
      x = freeA p q ^ (t.1 : ℕ) * freeB p q ^ (t.2.1 : ℕ) * (t.2.2 : freeProdCyclic p q) := by
  have : NeZero p := ⟨hp.ne'⟩
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨⟨u, v, c⟩, hx_eq, hx_uniq⟩ := Monoid.Coprod.existsUnique_inl_mul_inr_mul_cartesian x
  let k : {k : ℕ // k < p} := ⟨(Multiplicative.toAdd u).val, ZMod.val_lt _⟩
  let s : {s : ℕ // s < q} := ⟨(Multiplicative.toAdd v).val, ZMod.val_lt _⟩
  let c₀ : cartesianSubgroup p q := ⟨c.1, (cartesianSubgroup_def p q).symm ▸ c.2⟩
  refine ⟨(k, s, c₀), ?_, ?_⟩
  · dsimp only
    rw [freeA_def, freeB_def, ← map_pow, ← map_pow, cyclicGen_pow_val_toAdd u,
      cyclicGen_pow_val_toAdd v]
    exact hx_eq
  · rintro ⟨⟨k', hk'⟩, ⟨s', hs'⟩, c'⟩ hx'
    dsimp only at hx'
    let c'' : Monoid.Coprod.cartesianSubgroup
        (Multiplicative (ZMod p)) (Multiplicative (ZMod q)) :=
      ⟨c'.1, (cartesianSubgroup_def p q) ▸ c'.2⟩
    have hx'' : x = Monoid.Coprod.inl (cyclicGen p ^ k') * Monoid.Coprod.inr (cyclicGen q ^ s') *
        (c'' : freeProdCyclic p q) := by
      simpa only [freeA_def, freeB_def, map_pow] using hx'
    have hprod := hx_uniq (cyclicGen p ^ k', cyclicGen q ^ s', c'') hx''
    have hu : cyclicGen p ^ k' = u := congrArg Prod.fst hprod
    have hv : cyclicGen q ^ s' = v := congrArg (Prod.fst ∘ Prod.snd) hprod
    have hc : (c'' : freeProdCyclic p q) = (c : freeProdCyclic p q) :=
      congrArg (Subtype.val ∘ Prod.snd ∘ Prod.snd) hprod
    have hkeq : k' = k.1 := by rw [← val_natCast_eq_of_lt hk', hu]
    have hseq : s' = s.1 := by rw [← val_natCast_eq_of_lt hs', hv]
    ext
    · exact hkeq
    · exact hseq
    · exact hc

end NormalForm

section ElementOrdersAndExponent

/-- The generator `elemA p q` has multiplicative order `p` in `StrictlyBurnsidePair p q`
(with `0` when `p = 0`). -/
theorem orderOf_elemA (p q : ℕ) : orderOf (elemA p q) = p := by
  rw [elemA_def, Monoid.Coprod.StrictlyBurnsideProduct.orderOf_inl, orderOf_cyclicGen p]

/-- The generator `elemB p q` has multiplicative order `q` in `StrictlyBurnsidePair p q`
(with `0` when `q = 0`). -/
theorem orderOf_elemB (p q : ℕ) : orderOf (elemB p q) = q := by
  rw [elemB_def, Monoid.Coprod.StrictlyBurnsideProduct.orderOf_inr, orderOf_cyclicGen q]

/-- Raising `elemA p q` to the $p$-th power gives `1`. -/
@[simp, grind =]
theorem elemA_pow_p (p q : ℕ) : elemA p q ^ p = 1 := by
  rw [elemA_def, ← map_pow, cyclicGen_pow, map_one]

/-- Raising `elemB p q` to the $q$-th power gives `1`. -/
@[simp, grind =]
theorem elemB_pow_q (p q : ℕ) : elemB p q ^ q = 1 := by
  rw [elemB_def, ← map_pow, cyclicGen_pow, map_one]

/-- For `1 < p`, the generator `elemA p q` is nontrivial in `StrictlyBurnsidePair p q`. -/
theorem elemA_ne_one {p : ℕ} (hp : 1 < p) (q : ℕ) : elemA p q ≠ 1 := by
  intro h
  have hord := orderOf_elemA p q
  rw [h, orderOf_one] at hord
  omega

/-- For `1 < q`, the generator `elemB p q` is nontrivial in `StrictlyBurnsidePair p q`. -/
theorem elemB_ne_one (p : ℕ) {q : ℕ} (hq : 1 < q) : elemB p q ≠ 1 := by
  intro h
  have hord := orderOf_elemB p q
  rw [h, orderOf_one] at hord
  omega

/-- Every element of `StrictlyBurnsidePair p q` satisfies `x ^ (p * q) = 1`. -/
theorem pow_pq_eq_one (p q : ℕ) (x : StrictlyBurnsidePair p q) : x ^ (p * q) = 1 := by
  rw [pow_mul]
  refine (Monoid.Coprod.StrictlyBurnsideProduct.pow_eq_one_iff_toProd_pow_eq_one (x ^ p)).mpr ?_
  rw [map_pow, ← pow_mul]
  ext1
  · rw [Prod.pow_fst, ← beta_def, pow_mul, zmod_pow_eq_one p _, one_pow, Prod.fst_one]
  · rw [Prod.pow_snd, ← beta_def, mul_comm p q, pow_mul, zmod_pow_eq_one q _, one_pow,
      Prod.snd_one]

/-- For positive `p` and `q`, `StrictlyBurnsidePair p q` has exponent dividing `p * q`. -/
theorem hasExponentDividing_strictlyBurnsidePair {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Group.HasExponentDividing (StrictlyBurnsidePair p q) (p * q) :=
  ⟨Nat.mul_pos hp hq, pow_pq_eq_one p q⟩

/-- For positive `p` and `q`, `StrictlyBurnsidePair p q` is a periodic (torsion) group. -/
theorem isMulTorsion_strictlyBurnsidePair {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    IsMulTorsion (StrictlyBurnsidePair p q) :=
  (hasExponentDividing_strictlyBurnsidePair hp hq).isMulTorsion

/-- In `StrictlyBurnsidePair p q`, `(elemA p q * elemB p q) ^ p ≠ 1` whenever `p` and `q` are
distinct primes. -/
theorem elemA_mul_elemB_pow_p_ne_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (elemA p q * elemB p q) ^ p ≠ 1 := by
  intro h
  have hbeta := congrArg (Prod.snd ∘ beta p q) h
  simp only [Function.comp_apply, map_pow, map_mul, beta_elemA, beta_elemB, Prod.mk_mul_mk,
    one_mul, mul_one, Prod.pow_snd, map_one, Prod.snd_one] at hbeta
  have hdvd : q ∣ p := by
    rw [← orderOf_cyclicGen q]
    exact orderOf_dvd_of_pow_eq_one hbeta
  exact hpq.symm ((Nat.dvd_prime hp).mp hdvd |>.resolve_left hq.ne_one)

/-- In `StrictlyBurnsidePair p q`, `(elemA p q * elemB p q) ^ q ≠ 1` whenever `p` and `q` are
distinct primes. -/
theorem elemA_mul_elemB_pow_q_ne_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (elemA p q * elemB p q) ^ q ≠ 1 := by
  intro h
  have hbeta := congrArg (Prod.fst ∘ beta p q) h
  simp only [Function.comp_apply, map_pow, map_mul, beta_elemA, beta_elemB, Prod.mk_mul_mk,
    one_mul, mul_one, Prod.pow_fst, map_one, Prod.fst_one] at hbeta
  have hdvd : p ∣ q := by
    rw [← orderOf_cyclicGen p]
    exact orderOf_dvd_of_pow_eq_one hbeta
  exact hpq ((Nat.dvd_prime hq).mp hdvd |>.resolve_left hp.ne_one)

/-- For distinct primes `p` and `q`, the element `elemA p q * elemB p q` has exact order `p * q`
in `StrictlyBurnsidePair p q`. -/
theorem orderOf_elemA_mul_elemB {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    orderOf (elemA p q * elemB p q) = p * q := by
  have hdvd : orderOf (elemA p q * elemB p q) ∣ p * q :=
    orderOf_dvd_of_pow_eq_one (pow_pq_eq_one p q _)
  have hbeta_eq : ∀ d : ℕ, (elemA p q * elemB p q) ^ d = 1 → p ∣ d ∧ q ∣ d := fun d hd ↦ by
    have h := congrArg (beta p q) hd
    rw [map_pow, map_mul, beta_elemA, beta_elemB, Prod.mk_mul_mk, one_mul, mul_one, map_one] at h
    have h1 : cyclicGen p ^ d = 1 := by
      simpa only [Prod.pow_fst, Prod.fst_one] using congrArg Prod.fst h
    have h2 : cyclicGen q ^ d = 1 := by
      simpa only [Prod.pow_snd, Prod.snd_one] using congrArg Prod.snd h
    exact ⟨orderOf_cyclicGen p ▸ orderOf_dvd_of_pow_eq_one h1,
      orderOf_cyclicGen q ▸ orderOf_dvd_of_pow_eq_one h2⟩
  have hboth := hbeta_eq _ (pow_orderOf_eq_one (elemA p q * elemB p q))
  have hmul_dvd : p * q ∣ orderOf (elemA p q * elemB p q) :=
    ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hboth.1 hboth.2
  exact Nat.dvd_antisymm hdvd hmul_dvd

/-- For distinct primes `p` and `q`, `(elemB p q)⁻¹ * (elemA p q)⁻¹ = (elemA p q * elemB p q)⁻¹`
has order `p * q` in `StrictlyBurnsidePair p q`. -/
theorem orderOf_invB_mul_invA {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    orderOf ((elemB p q)⁻¹ * (elemA p q)⁻¹) = p * q := by
  rw [← mul_inv_rev, orderOf_inv, orderOf_elemA_mul_elemB hp hq hpq]

/-- For distinct primes `p` and `q`, `((elemB p q)⁻¹ * (elemA p q)⁻¹) ^ p ≠ 1` in
`StrictlyBurnsidePair p q`. -/
theorem pow_p_invB_mul_invA_ne_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ((elemB p q)⁻¹ * (elemA p q)⁻¹) ^ p ≠ 1 := by
  intro h
  have hdvd : p * q ∣ p := by
    rw [← orderOf_invB_mul_invA hp hq hpq]
    exact orderOf_dvd_of_pow_eq_one h
  have hle : p * q ≤ p := Nat.le_of_dvd hp.pos hdvd
  nlinarith [hp.pos, hq.one_lt]

/-- For distinct primes `p` and `q`, the exact exponent of `StrictlyBurnsidePair p q` equals
`p * q`. -/
theorem exponent_strictlyBurnsidePair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Monoid.exponent (StrictlyBurnsidePair p q) = p * q :=
  Nat.dvd_antisymm
    (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr (pow_pq_eq_one p q))
    (orderOf_elemA_mul_elemB hp hq hpq ▸ Monoid.order_dvd_exponent (elemA p q * elemB p q))

end ElementOrdersAndExponent

section NormalClosureBProperties

/-- The normal closure `normalClosureB p q` lies in the kernel of `(delta p q).comp (beta p q)`. -/
theorem normalClosureB_le_ker_delta_comp_beta (p q : ℕ) :
    normalClosureB p q ≤ ((delta p q).comp (beta p q)).ker := by
  rw [normalClosureB_def]
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ rfl
  simp only [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply, beta_elemB, delta_apply]

/-- Trivial intersection $\langle a \rangle \cap \langle b \rangle^{F/N} = \{1\}$ inside
`StrictlyBurnsidePair p q`. -/
theorem inf_zpowers_elemA_normalClosureB (p q : ℕ) :
    Subgroup.zpowers (elemA p q) ⊓ normalClosureB p q = ⊥ := by
  rw [eq_bot_iff]
  intro x ⟨hxA, hxB⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxA
  have hker := normalClosureB_le_ker_delta_comp_beta p q hxB
  have hk1 : cyclicGen p ^ k = 1 := by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, map_zpow, beta_elemA, delta_apply] at hker
    simpa using hker
  rw [elemA_def, ← map_zpow, hk1, map_one, Subgroup.mem_bot]

/-- Disjointness of `Subgroup.zpowers (elemA p q)` and `normalClosureB p q`. -/
theorem disjoint_zpowers_elemA_normalClosureB (p q : ℕ) :
    Disjoint (Subgroup.zpowers (elemA p q)) (normalClosureB p q) :=
  disjoint_iff.mpr (inf_zpowers_elemA_normalClosureB p q)

/-- The image under `alpha p q` of the Cartesian subgroup `cartesianSubgroup p q` lies inside
`normalClosureB p q`. -/
theorem map_alpha_cartesianSubgroup_le_normalClosureB (p q : ℕ) :
    (cartesianSubgroup p q).map (alpha p q) ≤ normalClosureB p q := by
  rw [cartesianSubgroup_def, alpha_def, normalClosureB_def, elemB_def]
  rintro _ ⟨c, hc, rfl⟩
  have hmem : c ∈ Subgroup.normalClosure
      (Set.range (Monoid.Coprod.inr : Multiplicative (ZMod q) →* freeProdCyclic p q)) :=
    Monoid.Coprod.cartesianSubgroup_le_normalClosure_inr _ _ hc
  have hle : Subgroup.map (Monoid.Coprod.StrictlyBurnsideProduct.mk :
      freeProdCyclic p q →* StrictlyBurnsidePair p q)
      (Subgroup.normalClosure
        (Set.range (Monoid.Coprod.inr : Multiplicative (ZMod q) →* freeProdCyclic p q))) ≤
      Subgroup.normalClosure {Monoid.Coprod.StrictlyBurnsideProduct.inr (cyclicGen q)} := by
    rw [Subgroup.map_le_iff_le_comap]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨v, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (zpowers_cyclicGen q ▸ Subgroup.mem_top v)
    rw [SetLike.mem_coe, Subgroup.mem_comap,
      Monoid.Coprod.StrictlyBurnsideProduct.mk_inr, map_zpow]
    exact Subgroup.zpow_mem _ (Subgroup.subset_normalClosure rfl) k
  exact hle ⟨c, hmem, rfl⟩

/-- Characterization of `normalClosureB p q` via normal forms: for `0 < p` and `0 < q`, an element
`x : StrictlyBurnsidePair p q` lies in `normalClosureB p q` iff `delta p q (beta p q x) = 1`. -/
theorem mem_normalClosureB_iff_delta_beta_eq_one {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (x : StrictlyBurnsidePair p q) :
    x ∈ normalClosureB p q ↔ delta p q (beta p q x) = 1 := by
  refine ⟨fun hx ↦ normalClosureB_le_ker_delta_comp_beta p q hx, fun hdelta ↦ ?_⟩
  obtain ⟨y, rfl⟩ := alpha_surjective p q x
  obtain ⟨⟨⟨k, hk⟩, ⟨s, _⟩, c⟩, hy, -⟩ := existsUnique_normalForm hp hq y
  dsimp only at hy
  have hx_eq :
      alpha p q y = elemA p q ^ k * elemB p q ^ s * alpha p q (c : freeProdCyclic p q) := by
    rw [hy, map_mul, map_mul, map_pow, map_pow, alpha_freeA, alpha_freeB]
  have hbeta_c : beta p q (alpha p q (c : freeProdCyclic p q)) = 1 := by
    rw [beta_alpha]
    exact mem_cartesianSubgroup_iff.mp c.2
  have hk1 : cyclicGen p ^ k = 1 := by
    simpa only [hx_eq, map_mul, map_pow, beta_elemA, beta_elemB, hbeta_c, mul_one, delta_apply,
      Prod.fst_mul, Prod.pow_fst, one_pow] using hdelta
  have hk_dvd : p ∣ k := by
    rw [← orderOf_cyclicGen p]
    exact orderOf_dvd_of_pow_eq_one hk1
  have hk0 : k = 0 := Nat.eq_zero_of_dvd_of_lt hk_dvd hk
  rw [hx_eq, hk0, pow_zero, one_mul]
  refine (normalClosureB p q).mul_mem ?_ ?_
  · exact Subgroup.pow_mem _ (elemB_mem_normalClosureB p q) s
  · exact map_alpha_cartesianSubgroup_le_normalClosureB p q ⟨c, c.2, rfl⟩

/-- Every element of `normalClosureB p q` has $q$-th power equal to `1`. -/
theorem pow_q_eq_one_of_mem_normalClosureB {p q : ℕ} {x : StrictlyBurnsidePair p q}
    (hx : x ∈ normalClosureB p q) : x ^ q = 1 := by
  have h1 : (beta p q x).1 = 1 := normalClosureB_le_ker_delta_comp_beta p q hx
  refine (Monoid.Coprod.StrictlyBurnsideProduct.pow_eq_one_iff_toProd_pow_eq_one x).mpr ?_
  rw [← beta_def]
  ext1
  · rw [Prod.pow_fst, h1, one_pow, Prod.fst_one]
  · rw [Prod.pow_snd, zmod_pow_eq_one q _, Prod.snd_one]

/-- For `0 < q`, `normalClosureB p q` has exponent dividing `q`. -/
theorem hasExponentDividing_normalClosureB (p : ℕ) {q : ℕ} (hq : 0 < q) :
    Group.HasExponentDividing (normalClosureB p q) q :=
  ⟨hq, fun x ↦ Subtype.ext (pow_q_eq_one_of_mem_normalClosureB x.2)⟩

/-- For `0 < q`, `normalClosureB p q` is a periodic group. -/
theorem isMulTorsion_normalClosureB (p : ℕ) {q : ℕ} (hq : 0 < q) :
    IsMulTorsion (normalClosureB p q) :=
  (hasExponentDividing_normalClosureB p hq).isMulTorsion

/-- For `0 < q`, the exact exponent of `normalClosureB p q` equals `q`. -/
theorem exponent_normalClosureB (p : ℕ) {q : ℕ} (hq : 0 < q) :
    Monoid.exponent (normalClosureB p q) = q := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    exact (hasExponentDividing_normalClosureB p hq).2
  · let b0 : normalClosureB p q := ⟨elemB p q, elemB_mem_normalClosureB p q⟩
    have hord : orderOf b0 = q := by
      rw [Subgroup.orderOf_mk, orderOf_elemB p q]
    have hdvd := Monoid.order_dvd_exponent b0
    rwa [hord] at hdvd

/-- For distinct primes `p` and `q`, `normalClosureB p q` is a periodic $p'$-group. -/
theorem isPPrimeGroup_normalClosureB {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    PaperLib.Group.IsPPrimeGroup (normalClosureB p q) p :=
  PaperLib.Group.isPPrimeGroup_of_hasExponentDividing
    (hasExponentDividing_normalClosureB p hq.pos)
    ((Nat.coprime_primes hq hp).mpr hpq.symm)

end NormalClosureBProperties

end Papers.arxiv_2610_15360
