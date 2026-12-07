module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
V. S. Atabekyan, "Regular automorphisms of periodic p'-groups need not be splitting",
arXiv:2610.15360v2 (2026-10-31), https://arxiv.org/abs/2610.15360v2. Original paper copyright (c)
2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.StrictlyBurnside.Defs

/-!
# Construction of the Strictly Burnside Product of Two Cyclic Groups (`arXiv:2610.15360v2`, §2)

This module constructs the group $\langle a \rangle_p \bigcirc^q \langle b \rangle_q = F / N$
from Section 2 of V. S. Atabekyan, *Regular automorphisms of periodic $p'$-groups
need not be splitting* (`arXiv:2610.15360v2`, 2026-10-31), building directly on the binary
strictly Burnside $q$-product `Monoid.Coprod.StrictlyBurnsideProduct` in
`PaperLib.GroupTheory.StrictlyBurnside.Defs`.

## Main declarations

- `Papers.arxiv_2610_15360.cyclicGen`, `Papers.arxiv_2610_15360.zpowers_cyclicGen`,
  `Papers.arxiv_2610_15360.orderOf_cyclicGen`, `Papers.arxiv_2610_15360.cyclicGen_pow`,
  `Papers.arxiv_2610_15360.zmod_pow_eq_one`:
  canonical generator of the cyclic group $\mathbb{Z}/n\mathbb{Z}$ modeled by
  `Multiplicative (ZMod n)` and its basic order and power identities.
- `Papers.arxiv_2610_15360.freeProdCyclic`, `Papers.arxiv_2610_15360.freeA`,
  `Papers.arxiv_2610_15360.freeB`, `Papers.arxiv_2610_15360.cartesianSubgroup`,
  `Papers.arxiv_2610_15360.gamma`, `Papers.arxiv_2610_15360.quotientCartesianMulEquiv`:
  the free product $F = \langle a \rangle_p \ast \langle b \rangle_q$, its Cartesian subgroup $C$,
  and the canonical projection $\gamma : F \twoheadrightarrow \langle a \rangle_p \times
  \langle b \rangle_q \cong F/C$ (Equation (1)).
- `Papers.arxiv_2610_15360.burnsideRelSubgroup`,
  `Papers.arxiv_2610_15360.burnsideRelSubgroup_eq_closure`,
  `Papers.arxiv_2610_15360.burnsideRelSubgroup_le_cartesianSubgroup`,
  `Papers.arxiv_2610_15360.burnsideRelSubgroup_le_pow_closure`,
  `Papers.arxiv_2610_15360.pow_mem_burnsideRelSubgroup_iff`: the normal subgroup
  $N = \langle x^q \mid x \in F,\; x^q \in C \rangle \subset C \cap F^q$ (Equation (2)).
- `Papers.arxiv_2610_15360.StrictlyBurnsidePair`, `Papers.arxiv_2610_15360.alpha`,
  `Papers.arxiv_2610_15360.beta`, `Papers.arxiv_2610_15360.betaQuot`,
  `Papers.arxiv_2610_15360.beta_comp_alpha`, `Papers.arxiv_2610_15360.delta`: the strictly
  Burnside product $\langle a \rangle_p \bigcirc^q \langle b \rangle_q = F/N$, natural epimorphisms
  $F \xrightarrow{\alpha} F/N \xrightarrow{\beta} F/C$ (Equation (3)), and coordinate
  projection $\delta : \langle a \rangle_p \times \langle b \rangle_q \to \langle a \rangle_p$.
- `Papers.arxiv_2610_15360.elemA`, `Papers.arxiv_2610_15360.elemB`,
  `Papers.arxiv_2610_15360.closure_elemA_elemB`, `Papers.arxiv_2610_15360.normalClosureB`,
  `Papers.arxiv_2610_15360.innerA`, `Papers.arxiv_2610_15360.innerARestrict`:
  generators $a, b \in F/N$, normal closure $\langle b \rangle^{F/N}$, and inner conjugation
  automorphism $i_a(x) = a^{-1} x a$ and its restriction to $\langle b \rangle^{F/N}$.

## Source correspondence

- `arXiv:2610.15360v2` (2026-10-31):
  - Section 2: `StrictlyBurnsidePair`, `freeProdCyclic`, `cartesianSubgroup`,
    `burnsideRelSubgroup`, `elemA`, `elemB`, `normalClosureB`.
  - Equation (1): `gamma`, `gamma_surjective`, `ker_gamma`,
    `quotientCartesianMulEquiv`.
  - Equation (2): `burnsideRelSubgroup_eq_closure`,
    `burnsideRelSubgroup_le_cartesianSubgroup`, `burnsideRelSubgroup_le_pow_closure`,
    `pow_mem_burnsideRelSubgroup_iff`.
  - Equation (3): `alpha`, `beta`, `alpha_surjective`, `beta_surjective`,
    `beta_alpha`, `beta_comp_alpha`, `betaQuot`.
  - Section 3 (Lemma 3.4): `delta`, `delta_surjective`.
  - Sections 1 & 5: `innerA`, `innerARestrict`, `closure_elemA_elemB`.

## Formalization notes

None.
-/

public section

open scoped Monoid.Coprod

namespace Papers.arxiv_2610_15360

/-- The strictly Burnside $q$-product $\langle a \rangle_p \bigcirc^q \langle b \rangle_q = F / N$
of cyclic groups of orders $p$ and $q$. -/
abbrev StrictlyBurnsidePair (p q : ℕ) : Type :=
  Monoid.Coprod.StrictlyBurnsideProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod q)) q

section CyclicGenerators

/-- Canonical generator of the cyclic group $\mathbb{Z}/n\mathbb{Z}$ modeled by
`Multiplicative (ZMod n)`. -/
@[expose] def cyclicGen (n : ℕ) : Multiplicative (ZMod n) := Multiplicative.ofAdd 1

/-- Definitional unfolding of `Papers.arxiv_2610_15360.cyclicGen`. -/
theorem cyclicGen_def (n : ℕ) : cyclicGen n = Multiplicative.ofAdd (1 : ZMod n) := rfl

/-- `cyclicGen n` generates `Multiplicative (ZMod n)`. -/
theorem zpowers_cyclicGen (n : ℕ) : Subgroup.zpowers (cyclicGen n) = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
    refine ⟨k, Multiplicative.toAdd.injective ?_⟩
    rw [toAdd_zpow, cyclicGen_def, toAdd_ofAdd, zsmul_one, hk]

/-- The generator `cyclicGen n` has multiplicative order `n` (with `0` when `n = 0`). -/
theorem orderOf_cyclicGen (n : ℕ) : orderOf (cyclicGen n) = n := by
  rw [cyclicGen_def, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

/-- Raising `cyclicGen n` to the $n$-th power yields `1`. -/
@[simp, grind =]
theorem cyclicGen_pow (n : ℕ) : cyclicGen n ^ n = 1 :=
  Multiplicative.toAdd.injective (by
    rw [toAdd_pow, cyclicGen_def, toAdd_ofAdd, nsmul_one, ZMod.natCast_self, toAdd_one])

/-- Every element of `Multiplicative (ZMod n)` has $n$-th power equal to `1`. -/
theorem zmod_pow_eq_one (n : ℕ) (x : Multiplicative (ZMod n)) : x ^ n = 1 := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (zpowers_cyclicGen n ▸ Subgroup.mem_top x)
  rw [← zpow_natCast, ← zpow_mul, mul_comm k _, zpow_mul, zpow_natCast, cyclicGen_pow, one_zpow]

end CyclicGenerators

section FreeProductAndCartesian

/-- Free product $F = \langle a \rangle_p \ast \langle b \rangle_q$. -/
abbrev freeProdCyclic (p q : ℕ) : Type :=
  Multiplicative (ZMod p) ∗ Multiplicative (ZMod q)

/-- Generator $a$ inside the free product $F = \langle a \rangle_p \ast \langle b \rangle_q$. -/
@[expose] def freeA (p q : ℕ) : freeProdCyclic p q :=
  Monoid.Coprod.inl (cyclicGen p)

/-- Definitional unfolding of `Papers.arxiv_2610_15360.freeA`. -/
theorem freeA_def (p q : ℕ) :
    freeA p q = (Monoid.Coprod.inl (cyclicGen p) : freeProdCyclic p q) :=
  rfl

/-- Generator $b$ inside the free product $F = \langle a \rangle_p \ast \langle b \rangle_q$. -/
@[expose] def freeB (p q : ℕ) : freeProdCyclic p q :=
  Monoid.Coprod.inr (cyclicGen q)

/-- Definitional unfolding of `Papers.arxiv_2610_15360.freeB`. -/
theorem freeB_def (p q : ℕ) :
    freeB p q = (Monoid.Coprod.inr (cyclicGen q) : freeProdCyclic p q) :=
  rfl

/-- The elements `freeA p q` and `freeB p q` generate `freeProdCyclic p q`. -/
theorem closure_freeA_freeB (p q : ℕ) :
    Subgroup.closure ({freeA p q, freeB p q} : Set (freeProdCyclic p q)) = ⊤ := by
  rw [← Monoid.Coprod.closure_range_inl_union_inr (G := Multiplicative (ZMod p))
      (H := Multiplicative (ZMod q))]
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact Subgroup.subset_closure (Or.inl ⟨cyclicGen p, rfl⟩)
    · exact Subgroup.subset_closure (Or.inr ⟨cyclicGen q, rfl⟩)
  · rw [Subgroup.closure_le]
    rintro _ (⟨u, rfl⟩ | ⟨v, rfl⟩)
    · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (zpowers_cyclicGen p ▸ Subgroup.mem_top u)
      rw [map_zpow]
      exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [freeA_def])) k
    · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (zpowers_cyclicGen q ▸ Subgroup.mem_top v)
      rw [map_zpow]
      exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [freeB_def])) k

/-- The Cartesian subgroup $C \trianglelefteq F$ of the free product
$F = \langle a \rangle_p \ast \langle b \rangle_q$. -/
@[expose] def cartesianSubgroup (p q : ℕ) : Subgroup (freeProdCyclic p q) :=
  Monoid.Coprod.cartesianSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))

/-- Definitional unfolding of `Papers.arxiv_2610_15360.cartesianSubgroup`. -/
theorem cartesianSubgroup_def (p q : ℕ) :
    cartesianSubgroup p q =
      Monoid.Coprod.cartesianSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q)) :=
  rfl

/-- Normality of `cartesianSubgroup p q` inside `freeProdCyclic p q`. -/
scoped instance instNormalCartesianSubgroup (p q : ℕ) : (cartesianSubgroup p q).Normal :=
  Monoid.Coprod.instNormalCartesianSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q))

/-- Canonical homomorphism from $F = \langle a \rangle_p \ast \langle b \rangle_q$ onto the
direct product $\langle a \rangle_p \times \langle b \rangle_q$. -/
@[expose]
def gamma (p q : ℕ) : freeProdCyclic p q →* Multiplicative (ZMod p) × Multiplicative (ZMod q) :=
  Monoid.Coprod.toProd

/-- Definitional unfolding of `Papers.arxiv_2610_15360.gamma`. -/
theorem gamma_def (p q : ℕ) :
    gamma p q = (Monoid.Coprod.toProd :
      freeProdCyclic p q →* Multiplicative (ZMod p) × Multiplicative (ZMod q)) :=
  rfl

/-- Evaluating `gamma p q` on `freeA p q` yields `(cyclicGen p, 1)`. -/
@[simp, grind =]
theorem gamma_freeA (p q : ℕ) : gamma p q (freeA p q) = (cyclicGen p, 1) :=
  Monoid.Coprod.toProd_apply_inl (cyclicGen p)

/-- Evaluating `gamma p q` on `freeB p q` yields `(1, cyclicGen q)`. -/
@[simp, grind =]
theorem gamma_freeB (p q : ℕ) : gamma p q (freeB p q) = (1, cyclicGen q) :=
  Monoid.Coprod.toProd_apply_inr (cyclicGen q)

/-- The canonical projection `gamma p q` is surjective. -/
theorem gamma_surjective (p q : ℕ) : Function.Surjective (gamma p q) :=
  Monoid.Coprod.toProd_surjective

/-- The kernel of `gamma p q` is `cartesianSubgroup p q`. -/
theorem ker_gamma (p q : ℕ) : (gamma p q).ker = cartesianSubgroup p q :=
  rfl

/-- Membership in `cartesianSubgroup p q` is equivalent to vanishing under `gamma p q`. -/
@[simp, grind =]
theorem mem_cartesianSubgroup_iff {p q : ℕ} {x : freeProdCyclic p q} :
    x ∈ cartesianSubgroup p q ↔ gamma p q x = 1 :=
  Iff.rfl

/-- Canonical isomorphism $F/C \xrightarrow{\sim} \langle a \rangle_p \times \langle b \rangle_q$
identifying the quotient by the Cartesian subgroup with the target of `gamma`. -/
@[expose] def quotientCartesianMulEquiv (p q : ℕ) :
    (freeProdCyclic p q ⧸ cartesianSubgroup p q) ≃*
      Multiplicative (ZMod p) × Multiplicative (ZMod q) :=
  Monoid.Coprod.quotientCartesianMulEquivProd (Multiplicative (ZMod p)) (Multiplicative (ZMod q))

/-- Evaluating `quotientCartesianMulEquiv p q` on a coset returns `gamma p q x`. -/
@[simp, grind =]
theorem quotientCartesianMulEquiv_mk (p q : ℕ) (x : freeProdCyclic p q) :
    quotientCartesianMulEquiv p q (QuotientGroup.mk x) = gamma p q x :=
  rfl

end FreeProductAndCartesian

section StrictlyBurnsideQuotient

/-- Normal relation subgroup $N = \langle x^q \mid x \in F,\; x^q \in C \rangle$ of the free
product $F = \langle a \rangle_p \ast \langle b \rangle_q$. -/
@[expose] def burnsideRelSubgroup (p q : ℕ) : Subgroup (freeProdCyclic p q) :=
  Monoid.Coprod.strictlyBurnsideRelSubgroup (Multiplicative (ZMod p)) (Multiplicative (ZMod q)) q

/-- Definitional unfolding of `Papers.arxiv_2610_15360.burnsideRelSubgroup`. -/
theorem burnsideRelSubgroup_def (p q : ℕ) :
    burnsideRelSubgroup p q =
      Monoid.Coprod.strictlyBurnsideRelSubgroup
        (Multiplicative (ZMod p)) (Multiplicative (ZMod q)) q :=
  rfl

/-- Explicit generator characterization of `burnsideRelSubgroup p q`:
$N = \langle x^q \mid x \in F;\; x^q \in C \rangle$. -/
theorem burnsideRelSubgroup_eq_closure (p q : ℕ) :
    burnsideRelSubgroup p q =
      Subgroup.closure
        {y : freeProdCyclic p q |
          ∃ x : freeProdCyclic p q, y = x ^ q ∧ x ^ q ∈ cartesianSubgroup p q} :=
  Monoid.Coprod.strictlyBurnsideRelSubgroup_def _ _ q

/-- Normality of `burnsideRelSubgroup p q` in `freeProdCyclic p q`. -/
scoped instance instNormalBurnsideRelSubgroup (p q : ℕ) : (burnsideRelSubgroup p q).Normal :=
  Monoid.Coprod.instNormalStrictlyBurnsideRelSubgroup
    (Multiplicative (ZMod p)) (Multiplicative (ZMod q)) q

/-- Every element of $N$ belongs to the Cartesian subgroup $C$. -/
theorem burnsideRelSubgroup_le_cartesianSubgroup (p q : ℕ) :
    burnsideRelSubgroup p q ≤ cartesianSubgroup p q :=
  Monoid.Coprod.strictlyBurnsideRelSubgroup_le_cartesianSubgroup _ _ q

/-- Every element of $N$ belongs to $F^q = \langle x^q \mid x \in F \rangle$. -/
theorem burnsideRelSubgroup_le_pow_closure (p q : ℕ) :
    burnsideRelSubgroup p q ≤
      Subgroup.closure {y : freeProdCyclic p q | ∃ x : freeProdCyclic p q, y = x ^ q} :=
  Monoid.Coprod.strictlyBurnsideRelSubgroup_le_pow_closure _ _ q

/-- A $q$-th power $x^q$ belongs to $N$ if and only if $x^q \in C$ (equivalently $x^q \in
\ker(\gamma)$). -/
theorem pow_mem_burnsideRelSubgroup_iff {p q : ℕ} {x : freeProdCyclic p q} :
    x ^ q ∈ burnsideRelSubgroup p q ↔ x ^ q ∈ cartesianSubgroup p q :=
  Monoid.Coprod.pow_mem_strictlyBurnsideRelSubgroup_iff

/-- Canonical epimorphism $\alpha : F \twoheadrightarrow F/N$. -/
@[expose] def alpha (p q : ℕ) : freeProdCyclic p q →* StrictlyBurnsidePair p q :=
  Monoid.Coprod.StrictlyBurnsideProduct.mk

/-- Definitional unfolding of `Papers.arxiv_2610_15360.alpha`. -/
theorem alpha_def (p q : ℕ) :
    alpha p q = (Monoid.Coprod.StrictlyBurnsideProduct.mk :
      freeProdCyclic p q →* StrictlyBurnsidePair p q) :=
  rfl

/-- The canonical quotient map `alpha p q` is surjective. -/
theorem alpha_surjective (p q : ℕ) : Function.Surjective (alpha p q) :=
  Monoid.Coprod.StrictlyBurnsideProduct.mk_surjective

/-- The kernel of `alpha p q` is `burnsideRelSubgroup p q`. -/
theorem ker_alpha (p q : ℕ) : (alpha p q).ker = burnsideRelSubgroup p q :=
  Monoid.Coprod.StrictlyBurnsideProduct.ker_mk

/-- `alpha p q x = 1` in `StrictlyBurnsidePair p q` iff `x ∈ burnsideRelSubgroup p q`. -/
@[simp, grind =]
theorem alpha_eq_one_iff {p q : ℕ} (x : freeProdCyclic p q) :
    alpha p q x = 1 ↔ x ∈ burnsideRelSubgroup p q :=
  Monoid.Coprod.StrictlyBurnsideProduct.mk_eq_one_iff x

/-- Canonical epimorphism $\beta : F/N \twoheadrightarrow \langle a \rangle_p \times
\langle b \rangle_q$. -/
@[expose] def beta (p q : ℕ) :
    StrictlyBurnsidePair p q →* Multiplicative (ZMod p) × Multiplicative (ZMod q) :=
  Monoid.Coprod.StrictlyBurnsideProduct.toProd

/-- Definitional unfolding of `Papers.arxiv_2610_15360.beta`. -/
theorem beta_def (p q : ℕ) :
    beta p q = (Monoid.Coprod.StrictlyBurnsideProduct.toProd :
      StrictlyBurnsidePair p q →* Multiplicative (ZMod p) × Multiplicative (ZMod q)) :=
  rfl

/-- The canonical epimorphism `beta p q` is surjective. -/
theorem beta_surjective (p q : ℕ) : Function.Surjective (beta p q) :=
  Monoid.Coprod.StrictlyBurnsideProduct.toProd_surjective q

/-- Compatibility $\beta(\alpha(x)) = \gamma(x)$. -/
@[simp, grind =]
theorem beta_alpha (p q : ℕ) (x : freeProdCyclic p q) : beta p q (alpha p q x) = gamma p q x :=
  rfl

/-- Homomorphism factorization $\beta \circ \alpha = \gamma$. -/
theorem beta_comp_alpha (p q : ℕ) : (beta p q).comp (alpha p q) = gamma p q :=
  rfl

/-- Quotient epimorphism $F/N \twoheadrightarrow F/C$ factoring the projection directly through
the quotient `F/C`. -/
@[expose] def betaQuot (p q : ℕ) :
    StrictlyBurnsidePair p q →* (freeProdCyclic p q ⧸ cartesianSubgroup p q) :=
  QuotientGroup.lift (burnsideRelSubgroup p q) (QuotientGroup.mk' (cartesianSubgroup p q))
    fun x hx ↦ (QuotientGroup.eq_one_iff x).mpr (burnsideRelSubgroup_le_cartesianSubgroup p q hx)

/-- Definitional unfolding of `Papers.arxiv_2610_15360.betaQuot`. -/
theorem betaQuot_def (p q : ℕ) :
    betaQuot p q =
      QuotientGroup.lift (burnsideRelSubgroup p q) (QuotientGroup.mk' (cartesianSubgroup p q))
        fun x hx ↦
          (QuotientGroup.eq_one_iff x).mpr (burnsideRelSubgroup_le_cartesianSubgroup p q hx) :=
  rfl

/-- Evaluating `betaQuot p q` on `alpha p q x` yields the coset `QuotientGroup.mk x`. -/
@[simp, grind =]
theorem betaQuot_alpha (p q : ℕ) (x : freeProdCyclic p q) :
    betaQuot p q (alpha p q x) = QuotientGroup.mk (s := cartesianSubgroup p q) x :=
  rfl

/-- The quotient map `betaQuot p q` is surjective. -/
theorem betaQuot_surjective (p q : ℕ) : Function.Surjective (betaQuot p q) := fun qx ↦ by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (cartesianSubgroup p q) qx
  exact ⟨alpha p q x, rfl⟩

/-- Identifying $F/C$ with $\langle a \rangle_p \times \langle b \rangle_q$ via
`quotientCartesianMulEquiv` turns `betaQuot p q` into `beta p q`. -/
theorem quotientCartesianMulEquiv_betaQuot (p q : ℕ) :
    (quotientCartesianMulEquiv p q).toMonoidHom.comp (betaQuot p q) = beta p q :=
  MonoidHom.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := alpha_surjective p q x
    simp

/-- Coordinate projection $\delta : \langle a \rangle_p \times \langle b \rangle_q
\twoheadrightarrow \langle a \rangle_p$ used in the intersection proof. -/
@[expose] def delta (p q : ℕ) :
    Multiplicative (ZMod p) × Multiplicative (ZMod q) →* Multiplicative (ZMod p) :=
  MonoidHom.fst (Multiplicative (ZMod p)) (Multiplicative (ZMod q))

/-- Definitional unfolding of `Papers.arxiv_2610_15360.delta`. -/
theorem delta_def (p q : ℕ) :
    delta p q = MonoidHom.fst (Multiplicative (ZMod p)) (Multiplicative (ZMod q)) :=
  rfl

/-- Evaluating `delta p q` returns the first coordinate. -/
@[simp, grind =]
theorem delta_apply (p q : ℕ) (z : Multiplicative (ZMod p) × Multiplicative (ZMod q)) :
    delta p q z = z.1 :=
  rfl

/-- The coordinate projection `delta p q` is surjective. -/
theorem delta_surjective (p q : ℕ) : Function.Surjective (delta p q) :=
  Prod.fst_surjective

end StrictlyBurnsideQuotient

section GroupGeneratorsAndInnerAut

/-- The image of generator $a$ inside $F/N = \langle a \rangle_p \bigcirc^q \langle b \rangle_q$. -/
@[expose] def elemA (p q : ℕ) : StrictlyBurnsidePair p q :=
  Monoid.Coprod.StrictlyBurnsideProduct.inl (cyclicGen p)

/-- Definitional unfolding of `Papers.arxiv_2610_15360.elemA`. -/
theorem elemA_def (p q : ℕ) :
    elemA p q =
      (Monoid.Coprod.StrictlyBurnsideProduct.inl (cyclicGen p) : StrictlyBurnsidePair p q) :=
  rfl

/-- The image of generator $b$ inside $F/N = \langle a \rangle_p \bigcirc^q \langle b \rangle_q$. -/
@[expose] def elemB (p q : ℕ) : StrictlyBurnsidePair p q :=
  Monoid.Coprod.StrictlyBurnsideProduct.inr (cyclicGen q)

/-- Definitional unfolding of `Papers.arxiv_2610_15360.elemB`. -/
theorem elemB_def (p q : ℕ) :
    elemB p q =
      (Monoid.Coprod.StrictlyBurnsideProduct.inr (cyclicGen q) : StrictlyBurnsidePair p q) :=
  rfl

/-- Applying `alpha p q` to `freeA p q` yields `elemA p q`. -/
@[simp, grind =]
theorem alpha_freeA (p q : ℕ) : alpha p q (freeA p q) = elemA p q :=
  rfl

/-- Applying `alpha p q` to `freeB p q` yields `elemB p q`. -/
@[simp, grind =]
theorem alpha_freeB (p q : ℕ) : alpha p q (freeB p q) = elemB p q :=
  rfl

/-- Evaluating `beta p q` on `elemA p q` yields `(cyclicGen p, 1)`. -/
@[simp, grind =]
theorem beta_elemA (p q : ℕ) : beta p q (elemA p q) = (cyclicGen p, 1) :=
  Monoid.Coprod.StrictlyBurnsideProduct.toProd_inl (cyclicGen p)

/-- Evaluating `beta p q` on `elemB p q` yields `(1, cyclicGen q)`. -/
@[simp, grind =]
theorem beta_elemB (p q : ℕ) : beta p q (elemB p q) = (1, cyclicGen q) :=
  Monoid.Coprod.StrictlyBurnsideProduct.toProd_inr (cyclicGen q)

/-- Evaluating `delta p q (beta p q (elemA p q))` yields `cyclicGen p`. -/
theorem delta_beta_elemA (p q : ℕ) : delta p q (beta p q (elemA p q)) = cyclicGen p := by
  simp

/-- Evaluating `delta p q (beta p q (elemB p q))` yields `1`. -/
theorem delta_beta_elemB (p q : ℕ) : delta p q (beta p q (elemB p q)) = 1 := by
  simp

/-- The elements `elemA p q` and `elemB p q` generate `StrictlyBurnsidePair p q`. -/
theorem closure_elemA_elemB (p q : ℕ) :
    Subgroup.closure ({elemA p q, elemB p q} : Set (StrictlyBurnsidePair p q)) = ⊤ := by
  have himg : ({elemA p q, elemB p q} : Set (StrictlyBurnsidePair p q)) =
      alpha p q '' ({freeA p q, freeB p q} : Set (freeProdCyclic p q)) := by
    ext z
    simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [himg, ← MonoidHom.map_closure, closure_freeA_freeB,
    Subgroup.map_top_of_surjective _ (alpha_surjective p q)]

/-- The normal closure $\langle b \rangle^{F/N}$ of `elemB p q` inside
`StrictlyBurnsidePair p q`. -/
@[expose] def normalClosureB (p q : ℕ) : Subgroup (StrictlyBurnsidePair p q) :=
  Subgroup.normalClosure {elemB p q}

/-- Definitional unfolding of `Papers.arxiv_2610_15360.normalClosureB`. -/
theorem normalClosureB_def (p q : ℕ) :
    normalClosureB p q = Subgroup.normalClosure {elemB p q} :=
  rfl

/-- The generator `elemB p q` lies in `normalClosureB p q`. -/
theorem elemB_mem_normalClosureB (p q : ℕ) : elemB p q ∈ normalClosureB p q :=
  Subgroup.subset_normalClosure rfl

/-- Normality of `normalClosureB p q` in `StrictlyBurnsidePair p q`. -/
scoped instance instNormalNormalClosureB (p q : ℕ) : (normalClosureB p q).Normal :=
  Subgroup.normalClosure_normal

/-- The inner automorphism $i_a(x) = a^{-1} x a$ of `StrictlyBurnsidePair p q`. -/
@[expose] def innerA (p q : ℕ) : MulAut (StrictlyBurnsidePair p q) :=
  MulAut.conj (elemA p q)⁻¹

/-- Definitional unfolding of `Papers.arxiv_2610_15360.innerA`. -/
theorem innerA_def (p q : ℕ) : innerA p q = MulAut.conj (elemA p q)⁻¹ :=
  rfl

/-- Evaluation of `innerA p q` on `x` is `(elemA p q)⁻¹ * x * elemA p q`. -/
@[simp, grind =]
theorem innerA_apply (p q : ℕ) (x : StrictlyBurnsidePair p q) :
    innerA p q x = (elemA p q)⁻¹ * x * elemA p q := by
  simp [innerA_def]

/-- Restriction of the inner automorphism $i_a$ to the normal subgroup `normalClosureB p q`. -/
@[expose] def innerARestrict (p q : ℕ) : MulAut (normalClosureB p q) :=
  MulAut.conjNormal (elemA p q)⁻¹

/-- Definitional unfolding of `Papers.arxiv_2610_15360.innerARestrict`. -/
theorem innerARestrict_def (p q : ℕ) :
    innerARestrict p q = (MulAut.conjNormal (elemA p q)⁻¹ : MulAut (normalClosureB p q)) :=
  rfl

/-- Coercion of `innerARestrict p q x` to `StrictlyBurnsidePair p q` equals
`(elemA p q)⁻¹ * (x : StrictlyBurnsidePair p q) * elemA p q`. -/
@[simp, grind =]
theorem coe_innerARestrict_apply (p q : ℕ) (x : normalClosureB p q) :
    (innerARestrict p q x : StrictlyBurnsidePair p q) =
      (elemA p q)⁻¹ * (x : StrictlyBurnsidePair p q) * elemA p q := by
  simp [innerARestrict_def]

/-- Iterating `innerARestrict p q` $k$ times acts in `StrictlyBurnsidePair p q` as conjugation by
`(elemA p q) ^ k`. -/
theorem coe_innerARestrict_pow_apply (p q k : ℕ) (x : normalClosureB p q) :
    (((innerARestrict p q ^ k) x : normalClosureB p q) : StrictlyBurnsidePair p q) =
      (elemA p q ^ k)⁻¹ * (x : StrictlyBurnsidePair p q) * elemA p q ^ k := by
  rw [innerARestrict_def, ← map_pow (MulAut.conjNormal : _ →* MulAut (normalClosureB p q)),
    inv_pow, MulAut.conjNormal_apply, inv_inv]

end GroupGeneratorsAndInnerAut

end Papers.arxiv_2610_15360
