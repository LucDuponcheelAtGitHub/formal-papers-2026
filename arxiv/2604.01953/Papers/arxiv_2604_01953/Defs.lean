module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiaqi Liao, Guiying Yan, "An Erdős-Ko-Rado result for some principal series representations",
arXiv:2604.01953 (v2), https://arxiv.org/abs/2604.01953. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.Log
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm
public import TauCeti.RepresentationTheory.CharacterTable.GL2.PrincipalSeries.Irreducible
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.QuadraticAlgebra
import TauCeti.Algebra.QuadraticAlgebra.FiniteField
import TauCeti.RepresentationTheory.CharacterTable.GL2.PrincipalSeries.CharacterValues
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RingTheory.RootsOfUnity.Complex.Exp

/-!
# Principal Series Models, Conjugacy Representatives, and Intersection Setup for $\mathrm{GL}_2(q)$

Core algebraic, representation-theoretic, and combinatorial definitions for cross-$t$-intersecting
families in principal series representations of $\mathrm{GL}_2(\mathbb{F}_q)$ over a finite field
of odd cardinality.

Starting from a generator $\varepsilon$ of $\mathbb{F}_q^\times$, we form the quadratic extension
$\mathbb{K}_q = \mathbb{F}_q[\sqrt{\varepsilon}]$, exhibit a generator $\omega$ of
$\mathbb{K}_q^\times$ whose norm $\omega^{q+1}$ is $\varepsilon$, construct the complex roots of
unity $\zeta = \exp(2\pi i / (q - 1))$ and $\xi = \exp(2\pi i / (q^2 - 1))$ together with the
multiplicative characters $\mu_i : \mathbb{F}_q^\times \to \mathbb{C}^\times$ and
$\lambda_i : \mathbb{K}_q^\times \to \mathbb{C}^\times$, realize the explicit function-space
principal series representation $V_{m, n}$ and establish its equivariant equivalence with
`TauCeti.GL2PrincipalSeries`, define the embedding
$\Theta : \mathbb{K}_q^\times \to \mathrm{GL}_2(\mathbb{F}_q)$ and the four conjugacy normal-form
families $c_1, c_2, c_3, c_4$, and formalize the fixed-point dimension $\eta$, the
cross-$t$-intersection predicate `CrossIntersecting`, its Cayley-graph reformulation via
`SimpleGraph.mulCayley`, the determinant-log subgroup $H$, the indicator `one`, and the order
parameters $o_1$ and $o_2$.

## Main declarations

- `exists_generator_units`, `orderOf_generator_units`, `not_isSquare_generator`,
  `fact_not_isSquare_generator`: cyclic unit generators, orders, and non-squareness over finite
  fields of odd cardinality.
- `Kq`, `instFintypeKq`, `card_kq`, `fieldNorm`, `algebraMap_fieldNorm`, `fieldNorm_units_pow`,
  `exists_generator_norm_eq`: quadratic extension $\mathbb{K}_q = \mathbb{F}_q[\sqrt{\varepsilon}]$,
  norm, and lifting $\varepsilon$ to a cyclic generator $\omega \in \mathbb{K}_q^\times$.
- `zeta`, `xi`, `isPrimitiveRoot_zeta`, `isPrimitiveRoot_xi`, `xi_pow_card_add_one`, `muChar`,
  `muChar_ne_iff`, `lambdaChar`, `lambdaChar_unitsMap_eq_muChar`: complex roots of unity and
  multiplicative characters of $\mathbb{F}_q^\times$ and $\mathbb{K}_q^\times$.
- `principalSeriesSubspace`, `principalSeriesRep`, `principalSeriesEquiv`,
  `finrank_principalSeriesSubspace`, `isIrreducible_principalSeriesRep`,
  `character_principalSeriesRep_eq`: explicit Borel-equivariant function model $V_{m, n}$ of the
  principal series and its equivalence with `TauCeti.GL2PrincipalSeries`.
- `thetaHom`, `isConj_thetaHom_gl2NonSplitTorusHom`, `thetaHom_mem_gl2Borel_iff`, `c1`, `c2`,
  `isConj_c2_jordanGL`, `c3`, `c4`, `exists_isConj_paperNormalForm`: the embedding $\Theta$ and
  exhaustion of $\mathrm{GL}_2(\mathbb{F}_q)$ up to conjugacy by $c_1, c_2, c_3, c_4$.
- `eta`, `CrossIntersecting`, `derangementSet`, `crossIntersecting_iff_eta`,
  `crossIntersecting_iff_not_adj_mulCayley`, `detKerSubgroup`, `index_detKerSubgroup`,
  `natCard_detKerSubgroup`, `card_detKerSubgroup`, `one`, `o1`, `o2`: fixed-space dimensions,
  cross-$t$-intersecting subsets, derangement Cayley graphs, subgroup $H$, and $o_1, o_2$.

## Source correspondence

- `EPS260402.tex` (`arXiv:2604.01953v2`):
  - Section 1 (`\label{main_thm}` preamble): cross-$t$-intersecting representations, characters
    $\mu_i$, principal series $V_{m, n}$, and subgroup $H$.
  - Section 2 (`\label{Notation}`): table of notation ($\mathbb{F}_q$, $\varepsilon$,
    $\mathbb{K}_q$, $\omega$, $\log_\varepsilon$, $\log_\omega$, $\mathcal{N}$, $B$, $H$, $\Theta$,
    $\zeta$, $\mu_i$, $\xi$, $\lambda_i$, $V_{m, n}$, $\mathds{1}$, $\eta$, $o_1$, $o_2$).
  - Section 3 (`\label{Background}`, `\label{representation_theory}`): right-translation action on
    $V_{m, n}$ and Cayley-graph setup.
  - Section 4.1–4.2 (`\label{Proof}`, `\label{conjugacy_class}`): Cayley-graph reduction for
    cross-$t$-intersection and the four conjugacy class representatives $c_1, c_2, c_3, c_4$.
-/

@[expose] public section

open CategoryTheory

namespace Papers.arxiv_2604_01953

/-! ### 1. Finite field units, the quadratic extension `Kq`, field norm, and generators -/

section FieldAndExtension

private theorem card_sq_sub_one {F : Type*} [Fintype F] :
    Fintype.card F ^ 2 - 1 = (Fintype.card F - 1) * (Fintype.card F + 1) := by
  rw [sq, mul_self_tsub_one, mul_comm]

private theorem card_sq_sub_one_ne_zero {F : Type*} [Field F] [Fintype F] :
    Fintype.card F ^ 2 - 1 ≠ 0 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hsq : 4 ≤ Fintype.card F ^ 2 := by nlinarith
  omega

/-- The multiplicative group of a finite field is cyclic, hence admits a generator. -/
theorem exists_generator_units (F : Type*) [Field F] [Finite F] :
    ∃ ε : Fˣ, ∀ x : Fˣ, x ∈ Subgroup.zpowers ε :=
  IsCyclic.exists_generator

/-- A generator of the multiplicative group of a finite field `F` has order `|F| - 1`. -/
theorem orderOf_generator_units {F : Type*} [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) :
    orderOf ε = Fintype.card F - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers hε, Nat.card_units, Nat.card_eq_fintype_card]

/-- Over a finite field of odd cardinality, no generator of `Fˣ` is a square in `F`. -/
theorem not_isSquare_generator {F : Type*} [Field F] [Fintype F]
    (hF : Odd (Fintype.card F)) {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) :
    ¬ IsSquare (ε : F) := by
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by rintro rfl; exact ε.ne_zero (by simp [hr])
  let u : Fˣ := Units.mk0 r hr0
  have hu : ε = u ^ 2 := Units.ext (by simp [u, sq, hr])
  have hcard : 3 ≤ Fintype.card F := by
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    obtain ⟨k, hk⟩ := hF
    omega
  have h2 : 2 * ((Fintype.card F - 1) / 2) = Nat.card Fˣ := by
    rw [Nat.card_units, Nat.card_eq_fintype_card]
    obtain ⟨k, hk⟩ := hF
    omega
  have hpow : ε ^ ((Fintype.card F - 1) / 2) = 1 := by rw [hu, ← pow_mul, h2, pow_card_eq_one']
  have hdvd : orderOf ε ∣ (Fintype.card F - 1) / 2 := orderOf_dvd_of_pow_eq_one hpow
  rw [orderOf_generator_units hε] at hdvd
  have hle : Fintype.card F - 1 ≤ (Fintype.card F - 1) / 2 := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Packaging `not_isSquare_generator` as a `Fact` instance for the `Field` structure on `Kq`. -/
theorem fact_not_isSquare_generator {F : Type*} [Field F] [Fintype F]
    (hF : Odd (Fintype.card F)) {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) :
    Fact (¬ IsSquare (ε : F)) :=
  ⟨not_isSquare_generator hF hε⟩

/-- The quadratic algebra `F[√ε] = F[X] / (X² - ε)` attached to a unit `ε : Fˣ`. When
`[Fact (¬ IsSquare (ε : F))]` holds, this is a quadratic field extension of `F`. -/
abbrev Kq (F : Type*) [Field F] (ε : Fˣ) : Type _ :=
  QuadraticAlgebra F (ε : F) 0

/-- Finite-type instance on `Kq F ε` transported from its two `F`-coordinates. -/
scoped instance instFintypeKq (F : Type*) [Field F] [Fintype F] (ε : Fˣ) : Fintype (Kq F ε) :=
  Fintype.ofEquiv (F × F) (QuadraticAlgebra.equivProd (ε : F) 0).symm

/-- The quadratic algebra `Kq F ε` over a finite field `F` has `|F|²` elements. -/
theorem card_kq (F : Type*) [Field F] [Fintype F] (ε : Fˣ) :
    Fintype.card (Kq F ε) = Fintype.card F ^ 2 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd (ε : F) 0), Fintype.card_prod, sq]

/-- A generator of `(Kq F ε)ˣ` has order `|F|² - 1`. -/
theorem orderOf_generator_kq_units {F : Type*} [Field F] [Fintype F] {ε : Fˣ}
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    [Fact (¬ IsSquare (ε : F))] :
    orderOf ω = Fintype.card F ^ 2 - 1 := by
  rw [orderOf_generator_units hω, card_kq]

/-- The field norm `Kq F ε → F`, defined as the algebra norm over `F`. -/
noncomputable def fieldNorm {F : Type*} [Field F] {ε : Fˣ} (z : Kq F ε) : F :=
  Algebra.norm F z

theorem fieldNorm_def {F : Type*} [Field F] {ε : Fˣ} (z : Kq F ε) :
    fieldNorm z = Algebra.norm F z :=
  rfl

/-- Explicit coordinate formula `re² - ε · im²` for `fieldNorm` on `Kq F ε`. -/
theorem fieldNorm_apply {F : Type*} [Field F] {ε : Fˣ} (z : Kq F ε) :
    fieldNorm z = z.re * z.re - (ε : F) * z.im * z.im := by
  rw [fieldNorm_def, Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def]
  ring

@[simp]
theorem fieldNorm_zero {F : Type*} [Field F] {ε : Fˣ} : fieldNorm (0 : Kq F ε) = 0 := by
  simp [fieldNorm_apply]

@[simp]
theorem fieldNorm_one {F : Type*} [Field F] {ε : Fˣ} : fieldNorm (1 : Kq F ε) = 1 := by
  simp [fieldNorm_def]

@[simp]
theorem fieldNorm_mul {F : Type*} [Field F] {ε : Fˣ} (z w : Kq F ε) :
    fieldNorm (z * w) = fieldNorm z * fieldNorm w :=
  map_mul (Algebra.norm F) z w

@[simp]
theorem fieldNorm_algebraMap {F : Type*} [Field F] {ε : Fˣ} (x : F) :
    fieldNorm (algebraMap F (Kq F ε) x) = x ^ 2 := by
  rw [fieldNorm_def, Algebra.norm_algebraMap, QuadraticAlgebra.finrank_eq_two]

/-- Over a finite field `F` with non-square `ε`, the embedded norm of `z : Kq F ε` equals
`z ^ (|F| + 1)`. -/
theorem algebraMap_fieldNorm {F : Type*} [Field F] [Fintype F] {ε : Fˣ}
    (z : Kq F ε) [Fact (¬ IsSquare (ε : F))] :
    algebraMap F (Kq F ε) (fieldNorm z) = z ^ (Fintype.card F + 1) := by
  have hr : ¬ IsSquare (ε : F) := Fact.out
  rw [fieldNorm_def, Algebra.norm_quadraticAlgebra_apply,
    QuadraticAlgebra.algebraMap_norm_eq_mul_pow_card hr, Nat.card_eq_fintype_card, pow_succ']

/-- On units of `Kq F ε`, the unit norm `TauCeti.Algebra.normUnits F z` embeds into `(Kq F ε)ˣ` as
`z ^ (|F| + 1)`. -/
theorem fieldNorm_units_pow {F : Type*} [Field F] [Fintype F] {ε : Fˣ}
    (z : (Kq F ε)ˣ) [Fact (¬ IsSquare (ε : F))] :
    Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) (TauCeti.Algebra.normUnits F z) =
      z ^ (Fintype.card F + 1) := by
  apply Units.ext
  rw [Units.coe_map, MonoidHom.coe_ofClass, TauCeti.Algebra.coe_normUnits, ← fieldNorm_def,
    algebraMap_fieldNorm, Units.val_pow_eq_pow_val]

/-- If `ω ^ (|F| + 1)` equals the embedded unit `ε`, then `TauCeti.Algebra.normUnits F ω = ε`. -/
theorem normUnits_eq_of_pow_card_add_one {F : Type*} [Field F] [Fintype F] {ε : Fˣ}
    {ω : (Kq F ε)ˣ}
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    [Fact (¬ IsSquare (ε : F))] :
    TauCeti.Algebra.normUnits F ω = ε :=
  Units.map_injective (algebraMap F (Kq F ε)).injective ((fieldNorm_units_pow ω).trans hωε)

/-- Every generator `ε` of `Fˣ` lifts to a generator `ω` of `(Kq F ε)ˣ` satisfying
`ω ^ (|F| + 1) = ε` in `(Kq F ε)ˣ`. -/
theorem exists_generator_norm_eq {F : Type*} [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) [Fact (¬ IsSquare (ε : F))] :
    ∃ ω : (Kq F ε)ˣ, (∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) ∧
      ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq_sq : q ^ 2 - 1 = (q - 1) * (q + 1) := card_sq_sub_one
  obtain ⟨ω₀, hω₀⟩ := exists_generator_units (Kq F ε)
  have hord_ω₀ : orderOf ω₀ = q ^ 2 - 1 := orderOf_generator_kq_units hω₀
  let φ : Fˣ →* (Kq F ε)ˣ := Units.map (algebraMap F (Kq F ε) : F →* Kq F ε)
  have hφ_inj : Function.Injective φ := Units.map_injective (algebraMap F (Kq F ε)).injective
  let ε₀ : Fˣ := TauCeti.Algebra.normUnits F ω₀
  have hφ_ε₀ : φ ε₀ = ω₀ ^ (q + 1) := fieldNorm_units_pow ω₀
  have hord_ε₀ : orderOf ε₀ = q - 1 := by
    rw [← orderOf_injective φ hφ_inj ε₀, hφ_ε₀, orderOf_pow, hord_ω₀, hq_sq,
      Nat.gcd_eq_right (dvd_mul_left (q + 1) (q - 1)), Nat.mul_div_cancel _ (by omega)]
  have hε₀_gen : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε₀ := by
    have htop : Subgroup.zpowers ε₀ = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hord_ε₀, Nat.card_units, Nat.card_eq_fintype_card]
    intro x; rw [htop]; trivial
  set k := TauCeti.cyclicLog ε₀ hε₀_gen ε
  have hk_pow : ε₀ ^ k = ε := TauCeti.pow_cyclicLog ε₀ hε₀_gen ε
  have hk_cop : k.Coprime (q - 1) := by
    rcases eq_or_ne (q - 1) 1 with hq1 | hq1
    · rw [hq1]; exact Nat.coprime_one_right k
    · have hord_ε : orderOf (ε₀ ^ k) = q - 1 := by rw [hk_pow, orderOf_generator_units hε]
      rw [orderOf_pow, hord_ε₀] at hord_ε
      have hmul : (q - 1) * (q - 1).gcd k = (q - 1) * 1 := by
        calc
          (q - 1) * (q - 1).gcd k = (q - 1) / (q - 1).gcd k * (q - 1).gcd k := by rw [hord_ε]
          _ = (q - 1) * 1 := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), mul_one]
      exact Nat.Coprime.symm (Nat.eq_of_mul_eq_mul_left (by omega) hmul)
  have hdvd : q - 1 ∣ q ^ 2 - 1 := ⟨q + 1, hq_sq⟩
  have : NeZero (q ^ 2 - 1) := ⟨card_sq_sub_one_ne_zero⟩
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective hdvd (ZMod.unitOfCoprime k hk_cop)
  set t := (v : ZMod (q ^ 2 - 1)).val
  have ht_cop : (orderOf ω₀).Coprime t := hord_ω₀ ▸ (ZMod.val_coe_unit_coprime v).symm
  have ht_mod : t ≡ k [MOD (q - 1)] := by
    have hv' := congrArg Units.val hv
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_eq_val] at hv'
    exact (ZMod.natCast_eq_natCast_iff t k (q - 1)).mp hv'
  refine ⟨ω₀ ^ t, ?_, ?_⟩
  · have htop : Subgroup.zpowers (ω₀ ^ t) = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, ht_cop.orderOf_pow, hord_ω₀, Nat.card_units, Nat.card_eq_fintype_card,
        card_kq]
    intro z; rw [htop]; trivial
  · calc
      (ω₀ ^ t) ^ (q + 1) = (ω₀ ^ (q + 1)) ^ t := by rw [← pow_mul, mul_comm, pow_mul]
      _ = φ (ε₀ ^ t) := by rw [← hφ_ε₀, map_pow]
      _ = φ (ε₀ ^ k) := by rw [pow_eq_pow_iff_modEq.mpr (hord_ε₀.symm ▸ ht_mod)]
      _ = φ ε := by rw [hk_pow]

end FieldAndExtension

/-! ### 2. Discrete logarithms, roots of unity, and multiplicative characters -/

section Characters

/-- The discrete logarithm of the identity element with respect to any cyclic generator is `0`. -/
@[scoped simp]
theorem cyclicLog_one {G : Type*} [Group G] [Finite G] (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    TauCeti.cyclicLog g hg 1 = 0 := by
  simpa using TauCeti.cyclicLog_pow g hg 0

/-- Under `ω ^ (|F| + 1) = ε`, the discrete logarithm on `(Kq F ε)ˣ` restricts to `|F| + 1` times
the discrete logarithm on `Fˣ`. -/
theorem cyclicLog_unitsMap_kq {F : Type*} [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) [Fact (¬ IsSquare (ε : F))]
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    (x : Fˣ) :
    TauCeti.cyclicLog ω hω (Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) x) =
      (Fintype.card F + 1) * TauCeti.cyclicLog ε hε x := by
  rw [TauCeti.cyclicLog_map ε hε (Units.map (algebraMap F (Kq F ε) : F →* Kq F ε)) hω hωε.symm x,
    orderOf_generator_kq_units hω]
  apply Nat.mod_eq_of_lt
  have hlt : TauCeti.cyclicLog ε hε x < Fintype.card F - 1 := by
    simpa only [orderOf_generator_units hε] using TauCeti.cyclicLog_lt ε hε x
  have hmul : (Fintype.card F + 1) * TauCeti.cyclicLog ε hε x <
      (Fintype.card F + 1) * (Fintype.card F - 1) :=
    Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos _)
  have hsq : (Fintype.card F + 1) * (Fintype.card F - 1) = Fintype.card F ^ 2 - 1 := by
    rw [card_sq_sub_one, mul_comm]
  omega

/-- Under `ω ^ (|F| + 1) = ε`, the discrete logarithm of `normUnits F z` with respect to `ε`
equals `cyclicLog ω hω z % (|F| - 1)`. -/
theorem cyclicLog_normUnits_kq {F : Type*} [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) [Fact (¬ IsSquare (ε : F))]
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    (z : (Kq F ε)ˣ) :
    TauCeti.cyclicLog ε hε (TauCeti.Algebra.normUnits F z) =
      TauCeti.cyclicLog ω hω z % (Fintype.card F - 1) := by
  have hnorm : TauCeti.Algebra.normUnits F ω = ε ^ 1 :=
    (pow_one ε).symm ▸ normUnits_eq_of_pow_card_add_one hωε
  simpa only [one_mul, orderOf_generator_units hε] using
    TauCeti.cyclicLog_map ω hω (TauCeti.Algebra.normUnits F) hε hnorm z

/-- The canonical primitive `(|F| - 1)`-st complex root of unity `exp(2πi / (|F| - 1))`. -/
noncomputable def zeta (F : Type*) [Fintype F] : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (Fintype.card F - 1 : ℕ))

theorem zeta_def (F : Type*) [Fintype F] :
    zeta F = Complex.exp (2 * Real.pi * Complex.I / (Fintype.card F - 1 : ℕ)) :=
  rfl

@[simp]
theorem zeta_ne_zero (F : Type*) [Fintype F] : zeta F ≠ 0 :=
  Complex.exp_ne_zero _

/-- The canonical primitive `(|F|² - 1)`-st complex root of unity `exp(2πi / (|F|² - 1))`. -/
noncomputable def xi (F : Type*) [Fintype F] : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (Fintype.card F ^ 2 - 1 : ℕ))

theorem xi_def (F : Type*) [Fintype F] :
    xi F = Complex.exp (2 * Real.pi * Complex.I / (Fintype.card F ^ 2 - 1 : ℕ)) :=
  rfl

@[simp]
theorem xi_ne_zero (F : Type*) [Fintype F] : xi F ≠ 0 :=
  Complex.exp_ne_zero _

/-- Over a finite field `F`, `zeta F` is a primitive `(|F| - 1)`-st root of unity. -/
theorem isPrimitiveRoot_zeta (F : Type*) [Field F] [Fintype F] :
    IsPrimitiveRoot (zeta F) (Fintype.card F - 1) := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  exact Complex.isPrimitiveRoot_exp (Fintype.card F - 1) (by omega)

/-- Over a finite field `F`, `xi F` is a primitive `(|F|² - 1)`-st root of unity. -/
theorem isPrimitiveRoot_xi (F : Type*) [Field F] [Fintype F] :
    IsPrimitiveRoot (xi F) (Fintype.card F ^ 2 - 1) :=
  Complex.isPrimitiveRoot_exp (Fintype.card F ^ 2 - 1) card_sq_sub_one_ne_zero

/-- Compatibility of the complex roots of unity along the norm exponent:
`xi F ^ (|F| + 1) = zeta F`. -/
@[simp]
theorem xi_pow_card_add_one (F : Type*) [Field F] [Fintype F] :
    xi F ^ (Fintype.card F + 1) = zeta F := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hsq : Fintype.card F ^ 2 - 1 = (Fintype.card F - 1) * (Fintype.card F + 1) :=
    card_sq_sub_one
  have hdiv : (Fintype.card F ^ 2 - 1) / (Fintype.card F - 1) = Fintype.card F + 1 := by
    rw [hsq, Nat.mul_div_cancel_left _ (by omega)]
  rw [xi_def, zeta_def, ← hdiv]
  exact TauCeti.exp_two_pi_I_div_pow_div card_sq_sub_one_ne_zero ⟨Fintype.card F + 1, hsq⟩

private theorem cyclicChar_zpow {G : Type*} [Group G] [Finite G] {g : G}
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {u : ℂˣ} (hu : u ^ orderOf g = 1) (i : ℤ)
    {χ : G →* ℂˣ} (hχ : ∀ x, χ x = u ^ (i * (TauCeti.cyclicLog g hg x : ℤ))) (j : ℤ) :
    χ (g ^ j) = u ^ (i * j) := by
  have hg1 : χ g = u ^ i := by
    set n := orderOf g
    set q := 1 / n
    set r := 1 % n
    have hlog : TauCeti.cyclicLog g hg g = r := by
      simpa only [pow_one] using TauCeti.cyclicLog_pow g hg 1
    have hdivZ : (n : ℤ) * (q : ℤ) + (r : ℤ) = 1 := by exact_mod_cast Nat.div_add_mod 1 n
    have hexp : i * (r : ℤ) + (n : ℤ) * (i * (q : ℤ)) = i := by linear_combination i * hdivZ
    have hun : u ^ (n : ℤ) = 1 := by simpa using hu
    rw [hχ g, hlog]
    calc
      u ^ (i * (r : ℤ)) = u ^ (i * (r : ℤ)) * (u ^ (n : ℤ)) ^ (i * (q : ℤ)) := by
        rw [hun, one_zpow, mul_one]
      _ = u ^ (i * (r : ℤ) + (n : ℤ) * (i * (q : ℤ))) := by rw [← zpow_mul, ← zpow_add]
      _ = u ^ i := by rw [hexp]
  rw [map_zpow, hg1, ← zpow_mul]

/-- The multiplicative character `μ_i : Fˣ →* ℂˣ` sending `ε ^ j` to `zeta F ^ (i * j)`. -/
noncomputable def muChar (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (i : ℤ) : Fˣ →* ℂˣ where
  toFun x := Units.mk0 (zeta F) (zeta_ne_zero F) ^ (i * (TauCeti.cyclicLog ε hε x : ℤ))
  map_one' := by simp [cyclicLog_one]
  map_mul' x y := by
    let u : ℂˣ := Units.mk0 (zeta F) (zeta_ne_zero F)
    set n := orderOf ε
    set a := TauCeti.cyclicLog ε hε x
    set b := TauCeti.cyclicLog ε hε y
    set q := (a + b) / n
    set r := (a + b) % n
    have hdivZ : (n : ℤ) * (q : ℤ) + (r : ℤ) = (a : ℤ) + (b : ℤ) := by
      exact_mod_cast Nat.div_add_mod (a + b) n
    have hexp : i * (r : ℤ) + (n : ℤ) * (i * (q : ℤ)) = i * (a : ℤ) + i * (b : ℤ) := by
      linear_combination i * hdivZ
    have hun : u ^ (n : ℤ) = 1 := Units.ext (by
      rw [Units.val_zpow_eq_zpow_val, zpow_natCast]
      dsimp only [u, n]
      rw [Units.val_mk0, orderOf_generator_units hε]
      exact (isPrimitiveRoot_zeta F).pow_eq_one)
    have hlhs : u ^ (i * (r : ℤ) + (n : ℤ) * (i * (q : ℤ))) = u ^ (i * (r : ℤ)) := by
      rw [zpow_add, zpow_mul u (n : ℤ), hun, one_zpow, mul_one]
    change u ^ (i * (TauCeti.cyclicLog ε hε (x * y) : ℤ)) =
      u ^ (i * (a : ℤ)) * u ^ (i * (b : ℤ))
    rw [TauCeti.cyclicLog_mul, ← hlhs, hexp, zpow_add]

/-- Value of `muChar F hε i` at an arbitrary unit `x : Fˣ` in terms of `cyclicLog`. -/
theorem coe_muChar_apply (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (i : ℤ) (x : Fˣ) :
    (muChar F hε i x : ℂ) = zeta F ^ (i * (TauCeti.cyclicLog ε hε x : ℤ)) := by
  simp [muChar]

/-- Evaluating `muChar F hε i` on an integer power `ε ^ j` yields `zeta F ^ (i * j)`. -/
theorem coe_muChar_zpow (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (i j : ℤ) :
    (muChar F hε i (ε ^ j) : ℂ) = zeta F ^ (i * j) := by
  have hz := cyclicChar_zpow hε (u := Units.mk0 (zeta F) (zeta_ne_zero F))
    (Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, orderOf_generator_units hε,
        (isPrimitiveRoot_zeta F).pow_eq_one, Units.val_one]))
    i (χ := muChar F hε i) (fun _ ↦ rfl) j
  simpa using congrArg (Units.val : ℂˣ → ℂ) hz

/-- Evaluating `muChar F hε i` on a natural-number power `ε ^ j` yields `zeta F ^ (i * j)`. -/
theorem coe_muChar_pow (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (i : ℤ) (j : ℕ) :
    (muChar F hε i (ε ^ j) : ℂ) = zeta F ^ (i * (j : ℤ)) := by
  simpa only [zpow_natCast] using coe_muChar_zpow F hε i (j : ℤ)

/-- Evaluating `muChar F hε i` at the generator `ε` yields `zeta F ^ i`. -/
@[simp]
theorem coe_muChar_generator (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (i : ℤ) :
    (muChar F hε i ε : ℂ) = zeta F ^ i := by
  simpa using coe_muChar_zpow F hε i 1

@[simp]
theorem muChar_zero (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) : muChar F hε 0 = 1 := by
  ext x; simp [coe_muChar_apply]

theorem muChar_add (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (m n : ℤ) :
    muChar F hε (m + n) = muChar F hε m * muChar F hε n := by
  ext x; simp [coe_muChar_apply, add_mul, zpow_add₀ (zeta_ne_zero F)]

/-- Criterion for `muChar F hε i x` to take the value `1`: `|F| - 1` divides `i * log_ε(x)`. -/
theorem coe_muChar_eq_one_iff (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (i : ℤ) (x : Fˣ) :
    (muChar F hε i x : ℂ) = 1 ↔
      (Fintype.card F - 1 : ℤ) ∣ i * (TauCeti.cyclicLog ε hε x : ℤ) := by
  have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [coe_muChar_apply, (isPrimitiveRoot_zeta F).zpow_eq_one_iff_dvd, Nat.cast_sub h1,
    Nat.cast_one]

/-- Unit-level form of `coe_muChar_eq_one_iff`. -/
theorem muChar_eq_one_iff (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (i : ℤ) (x : Fˣ) :
    muChar F hε i x = 1 ↔
      (Fintype.card F - 1 : ℤ) ∣ i * (TauCeti.cyclicLog ε hε x : ℤ) := by
  rw [← Units.val_eq_one, coe_muChar_eq_one_iff]

/-- Two characters `muChar F hε m` and `muChar F hε n` coincide iff `|F| - 1` divides `m - n`. -/
theorem muChar_eq_iff (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (m n : ℤ) :
    muChar F hε m = muChar F hε n ↔ (Fintype.card F - 1 : ℤ) ∣ m - n := by
  have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
  constructor
  · intro h
    have hg_eq := congrArg (fun χ : Fˣ →* ℂˣ ↦ (χ ε : ℂ)) h
    simp only [coe_muChar_generator] at hg_eq
    have hdiv : zeta F ^ (m - n) = 1 := by
      rw [zpow_sub₀ (zeta_ne_zero F), hg_eq, div_self (zpow_ne_zero n (zeta_ne_zero F))]
    simpa [Nat.cast_sub h1] using ((isPrimitiveRoot_zeta F).zpow_eq_one_iff_dvd (m - n)).mp hdiv
  · rintro ⟨k, hk⟩
    ext x
    rw [coe_muChar_apply, coe_muChar_apply]
    have hm : m * (TauCeti.cyclicLog ε hε x : ℤ) =
        n * (TauCeti.cyclicLog ε hε x : ℤ) +
          ((Fintype.card F - 1 : ℕ) : ℤ) * (k * TauCeti.cyclicLog ε hε x) := by
      rw [Nat.cast_sub h1, Nat.cast_one]
      linear_combination (TauCeti.cyclicLog ε hε x : ℤ) * hk
    rw [hm, zpow_add₀ (zeta_ne_zero F), zpow_mul (zeta F) ((Fintype.card F - 1 : ℕ) : ℤ),
      zpow_natCast, (isPrimitiveRoot_zeta F).pow_eq_one, one_zpow, mul_one]

/-- Two characters `muChar F hε m` and `muChar F hε n` are distinct iff `|F| - 1` does not divide
`m - n`. -/
theorem muChar_ne_iff (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (m n : ℤ) :
    muChar F hε m ≠ muChar F hε n ↔ ¬ ((Fintype.card F - 1 : ℤ) ∣ m - n) :=
  (muChar_eq_iff F hε m n).not

/-- The multiplicative character `λ_i : (Kq F ε)ˣ →* ℂˣ` sending `ω ^ j` to `xi F ^ (i * j)`. -/
noncomputable def lambdaChar (F : Type*) [Field F] [Fintype F] (ε : Fˣ)
    [Fact (¬ IsSquare (ε : F))] {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (i : ℤ) : (Kq F ε)ˣ →* ℂˣ where
  toFun z := Units.mk0 (xi F) (xi_ne_zero F) ^ (i * (TauCeti.cyclicLog ω hω z : ℤ))
  map_one' := by simp [cyclicLog_one]
  map_mul' z w := by
    let u : ℂˣ := Units.mk0 (xi F) (xi_ne_zero F)
    set n := orderOf ω
    set a := TauCeti.cyclicLog ω hω z
    set b := TauCeti.cyclicLog ω hω w
    set q := (a + b) / n
    set r := (a + b) % n
    have hdivZ : (n : ℤ) * (q : ℤ) + (r : ℤ) = (a : ℤ) + (b : ℤ) := by
      exact_mod_cast Nat.div_add_mod (a + b) n
    have hexp : i * (r : ℤ) + (n : ℤ) * (i * (q : ℤ)) = i * (a : ℤ) + i * (b : ℤ) := by
      linear_combination i * hdivZ
    have hun : u ^ (n : ℤ) = 1 := Units.ext (by
      rw [Units.val_zpow_eq_zpow_val, zpow_natCast]
      dsimp only [u, n]
      rw [Units.val_mk0, orderOf_generator_kq_units hω]
      exact (isPrimitiveRoot_xi F).pow_eq_one)
    have hlhs : u ^ (i * (r : ℤ) + (n : ℤ) * (i * (q : ℤ))) = u ^ (i * (r : ℤ)) := by
      rw [zpow_add, zpow_mul u (n : ℤ), hun, one_zpow, mul_one]
    change u ^ (i * (TauCeti.cyclicLog ω hω (z * w) : ℤ)) =
      u ^ (i * (a : ℤ)) * u ^ (i * (b : ℤ))
    rw [TauCeti.cyclicLog_mul, ← hlhs, hexp, zpow_add]

/-- Value of `lambdaChar F ε hω i` at `z : (Kq F ε)ˣ` in terms of `cyclicLog`. -/
theorem coe_lambdaChar_apply (F : Type*) [Field F] [Fintype F] (ε : Fˣ)
    [Fact (¬ IsSquare (ε : F))] {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (i : ℤ) (z : (Kq F ε)ˣ) :
    (lambdaChar F ε hω i z : ℂ) = xi F ^ (i * (TauCeti.cyclicLog ω hω z : ℤ)) := by
  simp [lambdaChar]

/-- Evaluating `lambdaChar F ε hω i` on an integer power `ω ^ j` yields `xi F ^ (i * j)`. -/
theorem coe_lambdaChar_zpow (F : Type*) [Field F] [Fintype F] (ε : Fˣ)
    [Fact (¬ IsSquare (ε : F))] {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (i j : ℤ) :
    (lambdaChar F ε hω i (ω ^ j) : ℂ) = xi F ^ (i * j) := by
  have hz := cyclicChar_zpow hω (u := Units.mk0 (xi F) (xi_ne_zero F))
    (Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, orderOf_generator_kq_units hω,
        (isPrimitiveRoot_xi F).pow_eq_one, Units.val_one]))
    i (χ := lambdaChar F ε hω i) (fun _ ↦ rfl) j
  simpa using congrArg (Units.val : ℂˣ → ℂ) hz

/-- Evaluating `lambdaChar F ε hω i` on a natural-number power `ω ^ j` yields `xi F ^ (i * j)`. -/
theorem coe_lambdaChar_pow (F : Type*) [Field F] [Fintype F] (ε : Fˣ)
    [Fact (¬ IsSquare (ε : F))] {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (i : ℤ) (j : ℕ) :
    (lambdaChar F ε hω i (ω ^ j) : ℂ) = xi F ^ (i * (j : ℤ)) := by
  simpa only [zpow_natCast] using coe_lambdaChar_zpow F ε hω i (j : ℤ)

/-- Evaluating `lambdaChar F ε hω i` at the generator `ω` yields `xi F ^ i`. -/
@[simp]
theorem coe_lambdaChar_generator (F : Type*) [Field F] [Fintype F] (ε : Fˣ)
    [Fact (¬ IsSquare (ε : F))] {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (i : ℤ) :
    (lambdaChar F ε hω i ω : ℂ) = xi F ^ i := by
  simpa using coe_lambdaChar_zpow F ε hω i 1

@[simp]
theorem lambdaChar_zero (F : Type*) [Field F] [Fintype F] (ε : Fˣ)
    [Fact (¬ IsSquare (ε : F))] {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) : lambdaChar F ε hω 0 = 1 := by
  ext z; simp [coe_lambdaChar_apply]

/-- Criterion for `lambdaChar F ε hω i z` to take the value `1`. -/
theorem coe_lambdaChar_eq_one_iff (F : Type*) [Field F] [Fintype F] (ε : Fˣ)
    [Fact (¬ IsSquare (ε : F))] {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (i : ℤ) (z : (Kq F ε)ˣ) :
    (lambdaChar F ε hω i z : ℂ) = 1 ↔
      (Fintype.card F ^ 2 - 1 : ℤ) ∣ i * (TauCeti.cyclicLog ω hω z : ℤ) := by
  have h1 : 1 ≤ Fintype.card F ^ 2 := by
    have := Fintype.one_lt_card (α := F)
    nlinarith
  rw [coe_lambdaChar_apply, (isPrimitiveRoot_xi F).zpow_eq_one_iff_dvd, Nat.cast_sub h1,
    Nat.cast_pow, Nat.cast_one]

/-- Compatibility `λ_r|_{Fˣ} = μ_r` when `ω ^ (|F| + 1)` embeds `ε`. -/
theorem lambdaChar_unitsMap_eq_muChar {F : Type*} [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) [Fact (¬ IsSquare (ε : F))]
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    (r : ℤ) (x : Fˣ) :
    lambdaChar F ε hω r (Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) x) =
      muChar F hε r x := by
  apply Units.ext
  rw [coe_lambdaChar_apply, coe_muChar_apply, cyclicLog_unitsMap_kq hε hω hωε]
  have hexp : r * (((Fintype.card F + 1) * TauCeti.cyclicLog ε hε x : ℕ) : ℤ) =
      ((Fintype.card F + 1 : ℕ) : ℤ) * (r * (TauCeti.cyclicLog ε hε x : ℤ)) := by
    push_cast; ring
  rw [hexp, zpow_mul, zpow_natCast, xi_pow_card_add_one]

end Characters

/-! ### 3. Explicit principal series model `V_{m, n}` and equivalence with `GL2PrincipalSeries` -/

section PrincipalSeries

variable (F : Type) [Field F] [Fintype F] {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)

/-- The explicit principal series subspace `V_{m, n}` of functions `GL (Fin 2) F → ℂ` transforming
on the left under the Borel subgroup `B` by `μ_m ⊗ μ_n`. -/
noncomputable def principalSeriesSubspace (m n : ℤ) :
    Submodule ℂ (GL (Fin 2) F → ℂ) where
  carrier := {f | ∀ (b : TauCeti.GL2Borel F) (x : GL (Fin 2) F),
    f ((b : GL (Fin 2) F) * x) =
      (TauCeti.GL2Borel.linearChar (muChar F hε m) (muChar F hε n) b : ℂ) * f x}
  add_mem' hf hg b x := by simp [hf b x, hg b x, mul_add]
  zero_mem' _ _ := by simp
  smul_mem' c f hf b x := by simp only [Pi.smul_apply, smul_eq_mul, hf b x]; ring

@[simp]
theorem mem_principalSeriesSubspace_iff (m n : ℤ) {f : GL (Fin 2) F → ℂ} :
    f ∈ principalSeriesSubspace F hε m n ↔
      ∀ (b : TauCeti.GL2Borel F) (x : GL (Fin 2) F),
        f ((b : GL (Fin 2) F) * x) =
          (TauCeti.GL2Borel.linearChar (muChar F hε m) (muChar F hε n) b : ℂ) * f x :=
  Iff.rfl

/-- Coordinate characterization of membership in `principalSeriesSubspace F hε m n`:
`f (mk a d u * x) = μ_m(a) · μ_n(d) · f(x)` for all `a, d ∈ Fˣ`, `u ∈ F`, and `x ∈ GL₂(F)`. -/
theorem mem_principalSeriesSubspace_iff_mk (m n : ℤ) {f : GL (Fin 2) F → ℂ} :
    f ∈ principalSeriesSubspace F hε m n ↔
      ∀ (a d : Fˣ) (u : F) (x : GL (Fin 2) F),
        f (TauCeti.GL2Borel.mk a d u * x) =
          (muChar F hε m a : ℂ) * (muChar F hε n d : ℂ) * f x := by
  rw [mem_principalSeriesSubspace_iff]
  constructor
  · intro hf a d u x
    simpa [TauCeti.GL2Borel.linearChar_apply] using
      hf ⟨TauCeti.GL2Borel.mk a d u, TauCeti.GL2Borel.mk_mem a d u⟩ x
  · intro hf b x
    obtain ⟨a, d, u, hb⟩ := TauCeti.GL2Borel.mem_iff_exists_mk.mp b.2
    have hb' : b = ⟨TauCeti.GL2Borel.mk a d u, TauCeti.GL2Borel.mk_mem a d u⟩ := Subtype.ext hb
    rw [hb']
    simpa [TauCeti.GL2Borel.linearChar_apply] using hf a d u x

/-- Left-Borel equivariance equation for `f ∈ V_{m, n}` at an explicit upper-triangular matrix
`TauCeti.GL2Borel.mk a d u`. -/
theorem principalSeriesSubspace_mk_mul (m n : ℤ)
    (f : principalSeriesSubspace F hε m n) (a d : Fˣ) (u : F) (x : GL (Fin 2) F) :
    (f : GL (Fin 2) F → ℂ) (TauCeti.GL2Borel.mk a d u * x) =
      (muChar F hε m a : ℂ) * (muChar F hε n d : ℂ) * (f : GL (Fin 2) F → ℂ) x :=
  (mem_principalSeriesSubspace_iff_mk F hε m n).mp f.2 a d u x

/-- Specialization of `principalSeriesSubspace_mk_mul` to `V_{m, 0}`. -/
theorem principalSeriesSubspace_zero_mk_mul (m : ℤ)
    (f : principalSeriesSubspace F hε m 0) (a d : Fˣ) (u : F) (x : GL (Fin 2) F) :
    (f : GL (Fin 2) F → ℂ) (TauCeti.GL2Borel.mk a d u * x) =
      (muChar F hε m a : ℂ) * (f : GL (Fin 2) F → ℂ) x := by
  simpa [muChar_zero] using principalSeriesSubspace_mk_mul F hε m 0 f a d u x

/-- The right-translation `GL (Fin 2) F`-representation on `principalSeriesSubspace F hε m n`,
given by `(g • f)(x) = f(x * g)`. -/
noncomputable def principalSeriesRep (m n : ℤ) :
    Representation ℂ (GL (Fin 2) F) (principalSeriesSubspace F hε m n) where
  toFun g :=
    { toFun f := ⟨fun x ↦ f.1 (x * g), fun b x ↦ by simpa only [mul_assoc] using f.2 b (x * g)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by ext f x; simp
  map_mul' g₁ g₂ := by ext f x; simp [mul_assoc]

@[simp]
theorem coe_principalSeriesRep_apply (m n : ℤ) (g : GL (Fin 2) F)
    (f : principalSeriesSubspace F hε m n) (x : GL (Fin 2) F) :
    (principalSeriesRep F hε m n g f : GL (Fin 2) F → ℂ) x =
      (f : GL (Fin 2) F → ℂ) (x * g) :=
  rfl

/-- Equivariant linear equivalence between the explicit function model `principalSeriesRep F hε m n`
and `(TauCeti.GL2PrincipalSeries F (muChar F hε m) (muChar F hε n)).ρ`. -/
noncomputable def principalSeriesEquiv (m n : ℤ) :
    Representation.Equiv (principalSeriesRep F hε m n)
      (TauCeti.GL2PrincipalSeries F (muChar F hε m) (muChar F hε n)).ρ := by
  classical
  let α := muChar F hε m
  let β := muChar F hε n
  let B := TauCeti.GL2Borel F
  let σ : Representation ℂ B ℂ := TauCeti.GL2Borel.linearRep (R := F) (k := ℂ) α β
  let L : FDRep ℂ B := FDRep.of σ
  let L' : Rep ℂ B := (forget₂ (FDRep ℂ B) (Rep ℂ B)).obj L
  have hcoindEq : ∀ f : GL (Fin 2) F → ℂ,
      f ∈ principalSeriesSubspace F hε m n ↔ f ∈ Representation.coindV B.subtype σ := by
    intro f
    rw [mem_principalSeriesSubspace_iff, Representation.mem_coindV]
    refine forall_congr' fun b ↦ forall_congr' fun x ↦ ?_
    rw [TauCeti.GL2Borel.linearRep_apply]
    rfl
  let eCoind : Representation.Equiv (principalSeriesRep F hε m n)
      (Rep.coind B.subtype (Rep.of σ)).ρ :=
    Representation.Equiv.mk
      { toFun := fun f ↦ ⟨f.1, (hcoindEq f.1).mp f.2⟩
        invFun := fun f ↦ ⟨f.1, (hcoindEq f.1).mpr f.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      fun g ↦ by ext f x; rfl
  let iB : Rep.of σ ≅ L' :=
    Rep.mkIso (Representation.Equiv.mk (LinearEquiv.refl ℂ ℂ) fun _ ↦ LinearMap.ext fun _ ↦ rfl)
  let iG : Rep.coind B.subtype (Rep.of σ) ≅
      (forget₂ (FDRep ℂ (GL (Fin 2) F)) (Rep ℂ (GL (Fin 2) F))).obj (TauCeti.indFDRep L) :=
    (Rep.coindFunctor ℂ B.subtype).mapIso iB ≪≫
      (Rep.indCoindIso.{0, 0, 0} L').symm ≪≫ (TauCeti.indFDRepForgetIso L).symm
  have eInd : Representation.Equiv (Rep.coind B.subtype (Rep.of σ)).ρ (TauCeti.indFDRep L).ρ := by
    rw [← FDRep.forget₂_ρ (TauCeti.indFDRep L)]
    exact Representation.equivOfIso iG
  rw [TauCeti.GL2PrincipalSeries_def, TauCeti.GL2BorelRep_def]
  exact eCoind.trans eInd

/-- Finite-dimensionality of `principalSeriesSubspace F hε m n` over `ℂ`. -/
instance instFiniteDimensionalPrincipalSeriesSubspace (m n : ℤ) :
    FiniteDimensional ℂ (principalSeriesSubspace F hε m n) :=
  (principalSeriesEquiv F hε m n).toLinearEquiv.symm.finiteDimensional

/-- The principal series space `V_{m, n}` has complex dimension `|F| + 1`. -/
@[simp]
theorem finrank_principalSeriesSubspace (m n : ℤ) :
    Module.finrank ℂ (principalSeriesSubspace F hε m n) = Fintype.card F + 1 := by
  rw [LinearEquiv.finrank_eq (principalSeriesEquiv F hε m n).toLinearEquiv]
  exact TauCeti.finrank_GL2PrincipalSeries F (muChar F hε m) (muChar F hε n)

/-- `principalSeriesRep F hε m n` is irreducible if and only if `muChar F hε m ≠ muChar F hε n`. -/
@[simp]
theorem isIrreducible_principalSeriesRep_iff (m n : ℤ) :
    (principalSeriesRep F hε m n).IsIrreducible ↔ muChar F hε m ≠ muChar F hε n := by
  let eqv := principalSeriesEquiv F hε m n
  let e := eqv.toLinearEquiv
  have he : ∀ g v, e (principalSeriesRep F hε m n g v) =
      (TauCeti.GL2PrincipalSeries F (muChar F hε m) (muChar F hε n)).ρ g (e v) :=
    fun g v ↦ by simpa [e] using LinearMap.congr_fun (eqv.isIntertwining' g) v
  have he_symm : ∀ g w,
      e.symm ((TauCeti.GL2PrincipalSeries F (muChar F hε m) (muChar F hε n)).ρ g w) =
        principalSeriesRep F hε m n g (e.symm w) :=
    fun g w ↦ e.injective (by rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply])
  rw [← TauCeti.simple_GL2PrincipalSeries_iff F (muChar F hε m) (muChar F hε n),
    FDRep.simple_iff_isIrreducible]
  exact ⟨Representation.isIrreducible_of_linearEquiv e he,
    Representation.isIrreducible_of_linearEquiv e.symm he_symm⟩

/-- `principalSeriesRep F hε m n` is irreducible whenever `muChar F hε m ≠ muChar F hε n`. -/
theorem isIrreducible_principalSeriesRep {m n : ℤ} (hmn : muChar F hε m ≠ muChar F hε n) :
    (principalSeriesRep F hε m n).IsIrreducible :=
  (isIrreducible_principalSeriesRep_iff F hε m n).mpr hmn

/-- When `|F| - 1 = ℓ * m` with `2 ≤ ℓ`, the character `μ_m` is nontrivial (`μ_m ≠ μ_0`), so the
principal series representation `V_{m, 0}` is irreducible. -/
theorem isIrreducible_principalSeriesRep_zero_of_factor {ℓ m : ℕ} (hℓ : 2 ≤ ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) :
    (principalSeriesRep F hε (m : ℤ) 0).IsIrreducible := by
  apply isIrreducible_principalSeriesRep
  rw [muChar_ne_iff]
  have hcard : 1 < Fintype.card F := Fintype.one_lt_card
  have hm_pos : 0 < m := by
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [mul_zero] at hfactor; omega
    · omega
  have hsub : (Fintype.card F - 1 : ℤ) = (ℓ : ℤ) * (m : ℤ) := by
    zify [show 1 ≤ Fintype.card F by omega] at hfactor
    exact hfactor
  rw [hsub, sub_zero]
  intro hdvd
  have hle : (ℓ : ℤ) * (m : ℤ) ≤ m := Int.le_of_dvd (by positivity) hdvd
  nlinarith

/-- The character of `principalSeriesRep F hε m n` agrees with the character of
`TauCeti.GL2PrincipalSeries F (muChar F hε m) (muChar F hε n)`. -/
theorem character_principalSeriesRep_eq (m n : ℤ) :
    (principalSeriesRep F hε m n).character =
      (TauCeti.GL2PrincipalSeries F (muChar F hε m) (muChar F hε n)).character :=
  (Representation.char_iso (principalSeriesEquiv F hε m n)).trans (funext (FDRep.character_ρ _))

end PrincipalSeries

/-! ### 4. Embedding `Theta`, normal forms `c₁, c₂, c₃, c₄`, `eta`, `CrossIntersecting`, `H`,
`one`, `o₁`, `o₂` -/

section NormalForms

/-- The embedding `Θ : (Kq F ε)ˣ →* GL (Fin 2) F` sending `x + y √ε` to
`Matrix.of ![![x, y], ![y * ε, x]]`. -/
def thetaHom {F : Type*} [Field F] (ε : Fˣ) : (Kq F ε)ˣ →* GL (Fin 2) F where
  toFun z :=
    { val := Matrix.of ![![z.1.re, z.1.im], ![z.1.im * (ε : F), z.1.re]]
      inv := Matrix.of ![![(z⁻¹ : (Kq F ε)ˣ).1.re, (z⁻¹ : (Kq F ε)ˣ).1.im],
        ![(z⁻¹ : (Kq F ε)ˣ).1.im * (ε : F), (z⁻¹ : (Kq F ε)ˣ).1.re]]
      val_inv := by
        have hz : z.1 * (z⁻¹ : (Kq F ε)ˣ).1 = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        have hre := congrArg QuadraticAlgebra.re hz
        have him := congrArg QuadraticAlgebra.im hz
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_one,
          QuadraticAlgebra.im_one, zero_mul, add_zero] at hre him
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination hre
        · linear_combination him
        · linear_combination (ε : F) * him
        · linear_combination hre
      inv_val := by
        have hz : (z⁻¹ : (Kq F ε)ˣ).1 * z.1 = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        have hre := congrArg QuadraticAlgebra.re hz
        have him := congrArg QuadraticAlgebra.im hz
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_one,
          QuadraticAlgebra.im_one, zero_mul, add_zero] at hre him
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination hre
        · linear_combination him
        · linear_combination (ε : F) * him
        · linear_combination hre }
  map_one' := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' z w := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Underlying `2 × 2` matrix of `thetaHom ε z`. -/
@[simp]
theorem coe_thetaHom {F : Type*} [Field F] (ε : Fˣ) (z : (Kq F ε)ˣ) :
    (thetaHom ε z : Matrix (Fin 2) (Fin 2) F) =
      Matrix.of ![![z.1.re, z.1.im], ![z.1.im * (ε : F), z.1.re]] :=
  rfl

/-- `thetaHom ε` is injective. -/
theorem thetaHom_injective {F : Type*} [Field F] (ε : Fˣ) : Function.Injective (thetaHom ε) := by
  intro z w h
  have hmat : (thetaHom ε z : Matrix (Fin 2) (Fin 2) F) = thetaHom ε w := congrArg Units.val h
  have hre : z.1.re = w.1.re := by simpa [coe_thetaHom] using congrFun₂ hmat 0 0
  have him : z.1.im = w.1.im := by simpa [coe_thetaHom] using congrFun₂ hmat 0 1
  exact Units.ext (QuadraticAlgebra.ext hre him)

/-- On embedded scalars `a ∈ Fˣ`, `thetaHom ε` produces the scalar matrix `a • 1`. -/
@[simp]
theorem thetaHom_unitsMap_algebraMap {F : Type*} [Field F] (ε a : Fˣ) :
    thetaHom ε (Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) a) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_thetaHom, Matrix.scalar_apply]

/-- The determinant of `thetaHom ε z` equals the unit field norm `TauCeti.Algebra.normUnits F z`. -/
@[simp]
theorem det_thetaHom {F : Type*} [Field F] (ε : Fˣ) (z : (Kq F ε)ˣ) :
    Matrix.GeneralLinearGroup.det (thetaHom ε z) = TauCeti.Algebra.normUnits F z := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_thetaHom, Matrix.det_fin_two,
    TauCeti.Algebra.coe_normUnits, Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
  ring

/-- The trace of `thetaHom ε z` is `2 * z.1.re`. -/
theorem trace_thetaHom {F : Type*} [Field F] (ε : Fˣ) (z : (Kq F ε)ˣ) :
    (thetaHom ε z : Matrix (Fin 2) (Fin 2) F).trace = 2 * z.1.re := by
  rw [coe_thetaHom, Matrix.trace_fin_two]; simp [two_mul]

/-- For non-scalar `z ∈ (Kq F ε)ˣ`, `thetaHom ε z` is conjugate in `GL (Fin 2) F` to
`TauCeti.GL2NonSplitTorusHom F (Kq F ε) z`. -/
theorem isConj_thetaHom_gl2NonSplitTorusHom {F : Type*} [Field F] {ε : Fˣ}
    {z : (Kq F ε)ˣ} (hz : (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε)))
    [Fact (¬ IsSquare (ε : F))] :
    IsConj (thetaHom ε z) (TauCeti.GL2NonSplitTorusHom F (Kq F ε) z) := by
  refine TauCeti.isConj_gl2NonSplitTorusHom_of_trace_of_det hz
    (t := QuadraticAlgebra.trace (z : Kq F ε)) (d := QuadraticAlgebra.norm (z : Kq F ε)) ?_ ?_ ?_
  · have hsq := QuadraticAlgebra.sq_eq_trace_smul_sub_norm (z : Kq F ε)
    rwa [sq, Algebra.smul_def] at hsq
  · rw [trace_thetaHom, QuadraticAlgebra.trace_def, zero_mul, add_zero]
  · rw [← Matrix.GeneralLinearGroup.val_det_apply, det_thetaHom, TauCeti.Algebra.coe_normUnits,
      Algebra.norm_quadraticAlgebra_apply]

/-- `thetaHom ε z` lies in the Borel subgroup `TauCeti.GL2Borel F` if and only if `z` comes from
the base field `F`. -/
theorem thetaHom_mem_gl2Borel_iff {F : Type*} [Field F] (ε : Fˣ) (z : (Kq F ε)ˣ) :
    thetaHom ε z ∈ TauCeti.GL2Borel F ↔
      (z : Kq F ε) ∈ Set.range (algebraMap F (Kq F ε)) := by
  rw [TauCeti.GL2Borel.mem_iff, coe_thetaHom]
  simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, mul_eq_zero,
    Units.ne_zero, or_false]
  exact ⟨fun him ↦ ⟨z.1.re, QuadraticAlgebra.ext rfl him.symm⟩,
    fun ⟨_, hx⟩ ↦ by simpa using (congrArg QuadraticAlgebra.im hx).symm⟩

/-- First conjugacy-class representative `c₁(x) = diag(x, x)` (central scalar matrix). -/
def c1 {F : Type*} [Field F] (x : Fˣ) : GL (Fin 2) F :=
  Matrix.GeneralLinearGroup.scalar (Fin 2) x

theorem c1_def {F : Type*} [Field F] (x : Fˣ) : c1 x = Matrix.GeneralLinearGroup.scalar (Fin 2) x :=
  rfl

@[simp]
theorem coe_c1 {F : Type*} [Field F] (x : Fˣ) :
    (c1 x : Matrix (Fin 2) (Fin 2) F) = Matrix.scalar (Fin 2) (x : F) :=
  rfl

@[simp]
theorem det_c1 {F : Type*} [Field F] (x : Fˣ) : Matrix.GeneralLinearGroup.det (c1 x) = x ^ 2 := by
  apply Units.ext; simp [c1_def, sq]

/-- Second conjugacy-class representative `c₂(x) = Matrix.of ![![x, 0], ![1, x]]` (lower-triangular
unipotent-times-scalar block). -/
def c2 {F : Type*} [Field F] (x : Fˣ) : GL (Fin 2) F where
  val := Matrix.of ![![(x : F), 0], ![1, (x : F)]]
  inv := Matrix.of ![![((x⁻¹ : Fˣ) : F), 0], ![-(x⁻¹ * x⁻¹ : Fˣ), ((x⁻¹ : Fˣ) : F)]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem coe_c2 {F : Type*} [Field F] (x : Fˣ) :
    (c2 x : Matrix (Fin 2) (Fin 2) F) = Matrix.of ![![(x : F), 0], ![1, (x : F)]] :=
  rfl

@[simp]
theorem det_c2 {F : Type*} [Field F] (x : Fˣ) : Matrix.GeneralLinearGroup.det (c2 x) = x ^ 2 := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_c2, Matrix.det_fin_two, Units.val_pow_eq_pow_val]
  simp [sq]

theorem trace_c2 {F : Type*} [Field F] (x : Fˣ) :
    (c2 x : Matrix (Fin 2) (Fin 2) F).trace = 2 * (x : F) := by
  rw [coe_c2, Matrix.trace_fin_two]; simp [two_mul]

/-- The lower-triangular Jordan block `c2 x` is conjugate in `GL (Fin 2) F` to the upper-triangular
Jordan block `TauCeti.jordanGL x 1`. -/
theorem isConj_c2_jordanGL {F : Type*} [Field F] (x : Fˣ) :
    IsConj (c2 x) (TauCeti.jordanGL x (1 : F)) := by
  have hnot_scal : (c2 x : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2)) := by
    rintro ⟨c, hc⟩
    have h10 := congrFun₂ hc 1 0
    simp [Matrix.scalar_apply] at h10
  refine TauCeti.isConj_jordanGL_one_of_trace_of_det hnot_scal (trace_c2 x) ?_
  rw [← Matrix.GeneralLinearGroup.val_det_apply, det_c2, Units.val_pow_eq_pow_val, sq]

/-- Third conjugacy-class representative `c₃(x, y) = diag(x, y)` (split semisimple torus). -/
def c3 {F : Type*} [Field F] (x y : Fˣ) : GL (Fin 2) F :=
  TauCeti.diagGL ![x, y]

theorem c3_def {F : Type*} [Field F] (x y : Fˣ) : c3 x y = TauCeti.diagGL ![x, y] :=
  rfl

@[simp]
theorem coe_c3 {F : Type*} [Field F] (x y : Fˣ) :
    (c3 x y : Matrix (Fin 2) (Fin 2) F) = Matrix.diagonal ![(x : F), (y : F)] := by
  rw [c3_def, TauCeti.diagGL_coe]; congr 1; ext i; fin_cases i <;> rfl

@[simp]
theorem det_c3 {F : Type*} [Field F] (x y : Fˣ) :
    Matrix.GeneralLinearGroup.det (c3 x y) = x * y := by
  rw [c3_def, TauCeti.det_diagGL, Fin.prod_univ_two]; rfl

/-- Fourth conjugacy-class representative `c₄(z) = Θ(z)` (elliptic non-split torus). -/
def c4 {F : Type*} [Field F] (ε : Fˣ) (z : (Kq F ε)ˣ) : GL (Fin 2) F :=
  thetaHom ε z

theorem c4_def {F : Type*} [Field F] (ε : Fˣ) (z : (Kq F ε)ˣ) : c4 ε z = thetaHom ε z :=
  rfl

@[simp]
theorem det_c4 {F : Type*} [Field F] (ε : Fˣ) (z : (Kq F ε)ˣ) :
    Matrix.GeneralLinearGroup.det (c4 ε z) = TauCeti.Algebra.normUnits F z :=
  det_thetaHom ε z

/-- Every element of `GL (Fin 2) F` over a finite field with non-square `ε` is conjugate to
`c1 x`, `c2 x`, `c3 x y` (`x ≠ y`), or `c4 ε z` (`z ∉ F`). -/
theorem exists_isConj_paperNormalForm {F : Type*} [Field F] [Finite F] (ε : Fˣ)
    [Fact (¬ IsSquare (ε : F))] (g : GL (Fin 2) F) :
    (∃ x : Fˣ, IsConj g (c1 x)) ∨
      (∃ x : Fˣ, IsConj g (c2 x)) ∨
      (∃ x y : Fˣ, x ≠ y ∧ IsConj g (c3 x y)) ∨
      (∃ z : (Kq F ε)ˣ, (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε)) ∧
        IsConj g (c4 ε z)) := by
  rcases TauCeti.exists_isConj_normalForm (Kq F ε) g with
    ⟨x, hx⟩ | ⟨x, y, hxy, hconj⟩ | ⟨x, hconj⟩ | ⟨z, hz, hconj⟩
  · exact Or.inl ⟨x, hx ▸ IsConj.refl _⟩
  · exact Or.inr (Or.inr (Or.inl ⟨x, y, hxy, hconj⟩))
  · exact Or.inr (Or.inl ⟨x, hconj.trans (isConj_c2_jordanGL x).symm⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨z, hz,
      hconj.trans (isConj_thetaHom_gl2NonSplitTorusHom hz).symm⟩))

/-- Character values of `principalSeriesRep F hε r s` on `c1 x`. -/
theorem character_principalSeriesRep_c1 (F : Type) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (r s : ℤ) (x : Fˣ) :
    (principalSeriesRep F hε r s).character (c1 x) =
      ((Fintype.card F : ℂ) + 1) * ((muChar F hε r x : ℂ) * (muChar F hε s x : ℂ)) := by
  rw [character_principalSeriesRep_eq, c1_def, TauCeti.character_GL2PrincipalSeries_scalar]

/-- Character values of `principalSeriesRep F hε r s` on `c2 x`. -/
theorem character_principalSeriesRep_c2 (F : Type) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (r s : ℤ) (x : Fˣ) :
    (principalSeriesRep F hε r s).character (c2 x) =
      (muChar F hε r x : ℂ) * (muChar F hε s x : ℂ) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_c2_jordanGL x).symm
  rw [character_principalSeriesRep_eq, ← hc, FDRep.char_conj,
    TauCeti.character_GL2PrincipalSeries_jordanGL _ _ x one_ne_zero]

/-- Character values of `principalSeriesRep F hε r s` on `c3 x y` for `x ≠ y`. -/
theorem character_principalSeriesRep_c3 (F : Type) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (r s : ℤ) {x y : Fˣ} (hxy : x ≠ y) :
    (principalSeriesRep F hε r s).character (c3 x y) =
      (muChar F hε r x : ℂ) * (muChar F hε s y : ℂ) +
        (muChar F hε r y : ℂ) * (muChar F hε s x : ℂ) := by
  rw [character_principalSeriesRep_eq, c3_def, TauCeti.character_GL2PrincipalSeries_diagGL _ _ hxy]

/-- Character values of `principalSeriesRep F hε r s` on `c4 ε z` for `z ∉ F`. -/
theorem character_principalSeriesRep_c4 (F : Type) [Field F] [Fintype F] {ε : Fˣ}
    [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (r s : ℤ)
    {z : (Kq F ε)ˣ} (hz : (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε))) :
    (principalSeriesRep F hε r s).character (c4 ε z) = 0 := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_thetaHom_gl2NonSplitTorusHom hz).symm
  rw [character_principalSeriesRep_eq, c4_def, ← hc, FDRep.char_conj,
    TauCeti.character_GL2PrincipalSeries_gl2NonSplitTorusHom _ _ hz]

end NormalForms

section Intersection

open scoped Pointwise

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

private theorem rep_apply_apply (ρ : Representation ℂ G V) (a b : G) (x : V) :
    ρ a (ρ b x) = ρ (a * b) x := by
  rw [map_mul]; rfl

private theorem rep_one_apply (ρ : Representation ℂ G V) (x : V) : ρ 1 x = x := by
  rw [map_one]; rfl

/-- Dimension `η(g) = dim_ℂ ker(ρ(g) - id)` of the `g`-fixed subspace of a `ℂ`-representation
`ρ`. -/
noncomputable def eta (ρ : Representation ℂ G V) (g : G) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (ρ g - LinearMap.id))

theorem eta_def (ρ : Representation ℂ G V) (g : G) :
    eta ρ g = Module.finrank ℂ (LinearMap.ker (ρ g - LinearMap.id)) :=
  rfl

/-- At the group identity, `eta ρ 1` equals `Module.finrank ℂ V`. -/
@[simp]
theorem eta_one (ρ : Representation ℂ G V) : eta ρ 1 = Module.finrank ℂ V := by
  have h0 : ρ 1 - LinearMap.id = (0 : V →ₗ[ℂ] V) := by ext v; simp
  rw [eta_def, h0, LinearMap.ker_zero]
  exact LinearEquiv.finrank_eq Submodule.topEquiv

/-- `eta` is invariant under group inversion: `eta ρ g⁻¹ = eta ρ g`. -/
@[simp]
theorem eta_inv (ρ : Representation ℂ G V) (g : G) : eta ρ g⁻¹ = eta ρ g := by
  have hker : LinearMap.ker (ρ g⁻¹ - LinearMap.id) = LinearMap.ker (ρ g - LinearMap.id) := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hv := congrArg (ρ g) h
      rwa [rep_apply_apply, mul_inv_cancel, rep_one_apply, eq_comm] at hv
    · have hv := congrArg (ρ g⁻¹) h
      rwa [rep_apply_apply, inv_mul_cancel, rep_one_apply, eq_comm] at hv
  rw [eta_def, eta_def, hker]

/-- `eta` is invariant under conjugation: `eta ρ (h * g * h⁻¹) = eta ρ g`. -/
@[simp]
theorem eta_conj (ρ : Representation ℂ G V) (h g : G) : eta ρ (h * g * h⁻¹) = eta ρ g := by
  let e : LinearMap.ker (ρ g - LinearMap.id) ≃ₗ[ℂ]
      LinearMap.ker (ρ (h * g * h⁻¹) - LinearMap.id) :=
    { toFun := fun v ↦ ⟨ρ h v.1, by
        have hv : ρ g v.1 = v.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp v.2)
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
        rw [rep_apply_apply, mul_assoc, inv_mul_cancel, mul_one, ← rep_apply_apply, hv]⟩
      invFun := fun w ↦ ⟨ρ h⁻¹ w.1, by
        have hw : ρ (h * g * h⁻¹) w.1 = w.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp w.2)
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
        have hw' := congrArg (ρ h⁻¹) hw
        rwa [rep_apply_apply, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
          ← rep_apply_apply] at hw'⟩
      left_inv := fun v ↦ Subtype.ext (by
        dsimp only
        rw [rep_apply_apply, inv_mul_cancel, rep_one_apply])
      right_inv := fun w ↦ Subtype.ext (by
        dsimp only
        rw [rep_apply_apply, mul_inv_cancel, rep_one_apply])
      map_add' := fun u v ↦ Subtype.ext (map_add (ρ h) u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (map_smul (ρ h) c v.1) }
  exact (LinearEquiv.finrank_eq e).symm

/-- `eta ρ` is a class function: conjugate elements have equal fixed-space dimension. -/
theorem eta_of_isConj (ρ : Representation ℂ G V) {g₁ g₂ : G} (h : IsConj g₁ g₂) :
    eta ρ g₁ = eta ρ g₂ := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  exact (eta_conj ρ c g₁).symm

/-- Equivalent representations have the same fixed-space dimension `eta`. -/
theorem eta_equiv {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W} (e : ρ.Equiv σ) (g : G) :
    eta ρ g = eta σ g := by
  let L := e.toLinearEquiv
  have he : ∀ v, L (ρ g v) = σ g (L v) :=
    fun v ↦ by simpa [L] using LinearMap.congr_fun (e.isIntertwining' g) v
  let eKer : LinearMap.ker (ρ g - LinearMap.id) ≃ₗ[ℂ] LinearMap.ker (σ g - LinearMap.id) :=
    { toFun := fun v ↦ ⟨L v.1, by
        have hv : ρ g v.1 = v.1 := sub_eq_zero.mp v.2
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
        rw [← he, hv]⟩
      invFun := fun w ↦ ⟨L.symm w.1, by
        have hw : σ g w.1 = w.1 := sub_eq_zero.mp w.2
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
        exact L.injective (by rw [he, L.apply_symm_apply, hw])⟩
      left_inv := fun v ↦ Subtype.ext (L.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (L.apply_symm_apply w.1)
      map_add' := fun u v ↦ Subtype.ext (map_add L u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (map_smul L c v.1) }
  exact LinearEquiv.finrank_eq eKer

/-- Two subsets `S₁, S₂ ⊆ G` are cross-`t`-intersecting with respect to `ρ` if
`dim_ℂ {v ∈ V | ρ(g₁)v = ρ(g₂)v} ≥ t` for every `g₁ ∈ S₁` and `g₂ ∈ S₂`. -/
def CrossIntersecting (ρ : Representation ℂ G V) (t : ℕ) (S₁ S₂ : Set G) : Prop :=
  ∀ g₁ ∈ S₁, ∀ g₂ ∈ S₂, t ≤ Module.finrank ℂ (LinearMap.ker (ρ g₁ - ρ g₂))

theorem crossIntersecting_def (ρ : Representation ℂ G V) (t : ℕ) (S₁ S₂ : Set G) :
    CrossIntersecting ρ t S₁ S₂ ↔
      ∀ g₁ ∈ S₁, ∀ g₂ ∈ S₂, t ≤ Module.finrank ℂ (LinearMap.ker (ρ g₁ - ρ g₂)) :=
  Iff.rfl

/-- Reformulation of `CrossIntersecting` via `eta`: `S₁` and `S₂` are cross-`t`-intersecting iff
`eta ρ (g₂⁻¹ * g₁) ≥ t` for all `g₁ ∈ S₁`, `g₂ ∈ S₂`. -/
theorem crossIntersecting_iff_eta (ρ : Representation ℂ G V) (t : ℕ) (S₁ S₂ : Set G) :
    CrossIntersecting ρ t S₁ S₂ ↔ ∀ g₁ ∈ S₁, ∀ g₂ ∈ S₂, t ≤ eta ρ (g₂⁻¹ * g₁) := by
  refine forall₂_congr fun g₁ _ ↦ forall₂_congr fun g₂ _ ↦ ?_
  have hker : LinearMap.ker (ρ g₁ - ρ g₂) = LinearMap.ker (ρ (g₂⁻¹ * g₁) - LinearMap.id) := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hv := congrArg (ρ g₂⁻¹) h
      rwa [rep_apply_apply, rep_apply_apply, inv_mul_cancel, rep_one_apply] at hv
    · have hv := congrArg (ρ g₂) h
      rwa [rep_apply_apply, ← mul_assoc, mul_inv_cancel, one_mul] at hv
  rw [eta_def, hker]

/-- The set `X = {g ∈ G | eta ρ g < t}` of `(t - 1)`-derangements of `ρ`, used as the generating
set of the Cayley graph `SimpleGraph.mulCayley`. -/
def derangementSet (ρ : Representation ℂ G V) (t : ℕ) : Set G :=
  {g : G | eta ρ g < t}

@[simp]
theorem mem_derangementSet_iff (ρ : Representation ℂ G V) (t : ℕ) {g : G} :
    g ∈ derangementSet ρ t ↔ eta ρ g < t :=
  Iff.rfl

/-- `derangementSet ρ t` is closed under inversion (`X⁻¹ = X`). -/
@[simp]
theorem derangementSet_inv (ρ : Representation ℂ G V) (t : ℕ) :
    (derangementSet ρ t)⁻¹ = derangementSet ρ t := by
  ext g; simp

/-- `derangementSet ρ t` is conjugation-invariant. -/
theorem conj_mem_derangementSet_iff (ρ : Representation ℂ G V) (t : ℕ) (h g : G) :
    h * g * h⁻¹ ∈ derangementSet ρ t ↔ g ∈ derangementSet ρ t := by
  simp [eta_conj]

/-- When `t ≤ Module.finrank ℂ V`, the group identity `1` does not lie in `derangementSet ρ t`. -/
theorem one_notMem_derangementSet {ρ : Representation ℂ G V} {t : ℕ}
    (ht : t ≤ Module.finrank ℂ V) : (1 : G) ∉ derangementSet ρ t := by
  simp [eta_one, not_lt.mpr ht]

/-- When `t ≤ Module.finrank ℂ V`, two subsets `S₁, S₂ ⊆ G` are cross-`t`-intersecting with respect
to `ρ` if and only if there are no edges between `S₁` and `S₂` in
`SimpleGraph.mulCayley (derangementSet ρ t)`. -/
theorem crossIntersecting_iff_not_adj_mulCayley {ρ : Representation ℂ G V} {t : ℕ}
    (ht : t ≤ Module.finrank ℂ V) (S₁ S₂ : Set G) :
    CrossIntersecting ρ t S₁ S₂ ↔
      ∀ g₁ ∈ S₁, ∀ g₂ ∈ S₂, ¬ (SimpleGraph.mulCayley (derangementSet ρ t)).Adj g₁ g₂ := by
  rw [crossIntersecting_iff_eta]
  refine forall₂_congr fun g₁ _ ↦ forall₂_congr fun g₂ _ ↦ ?_
  rw [SimpleGraph.mulCayley_adj]
  have hsymm : g₁⁻¹ * g₂ ∈ derangementSet ρ t ↔ g₂⁻¹ * g₁ ∈ derangementSet ρ t := by
    have hinv : (g₂⁻¹ * g₁)⁻¹ = g₁⁻¹ * g₂ := by group
    rw [← hinv, mem_derangementSet_iff, eta_inv, mem_derangementSet_iff]
  rw [hsymm, or_self]
  constructor
  · rintro hle ⟨_, hlt⟩; exact not_lt_of_ge hle hlt
  · intro hnot
    by_contra hlt
    rw [not_le] at hlt
    have hmem : g₂⁻¹ * g₁ ∈ derangementSet ρ t := hlt
    have hne : g₁ ≠ g₂ := by
      rintro rfl
      rw [inv_mul_cancel] at hmem
      exact one_notMem_derangementSet (ρ := ρ) ht hmem
    exact hnot ⟨hne, hmem⟩

end Intersection

section SubgroupAndOrders

private noncomputable def detLogModHom (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (hℓ : ℓ ∣ Fintype.card F - 1) :
    GL (Fin 2) F →* Multiplicative (ZMod ℓ) where
  toFun g :=
    Multiplicative.ofAdd ((TauCeti.cyclicLog ε hε (Matrix.GeneralLinearGroup.det g) : ℕ) : ZMod ℓ)
  map_one' := by simp [cyclicLog_one]
  map_mul' g₁ g₂ := by
    set q1 := Fintype.card F - 1
    set a := TauCeti.cyclicLog ε hε (Matrix.GeneralLinearGroup.det g₁)
    set b := TauCeti.cyclicLog ε hε (Matrix.GeneralLinearGroup.det g₂)
    have hq1_zero : (q1 : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff q1 ℓ).mpr hℓ
    have hmod : (((a + b) % q1 : ℕ) : ZMod ℓ) = (a : ZMod ℓ) + (b : ZMod ℓ) := by
      simpa [hq1_zero] using congrArg (Nat.cast : ℕ → ZMod ℓ) (Nat.div_add_mod (a + b) q1)
    rw [map_mul, TauCeti.cyclicLog_mul, orderOf_generator_units hε, hmod, ofAdd_add]

/-- The subgroup `H = {g ∈ GL₂(F) | ℓ ∣ log_ε(det g)}` of `GL (Fin 2) F` for a divisor `ℓ` of
`|F| - 1`. -/
noncomputable def detKerSubgroup (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (hℓ : ℓ ∣ Fintype.card F - 1) :
    Subgroup (GL (Fin 2) F) where
  carrier := {g | ℓ ∣ TauCeti.cyclicLog ε hε (Matrix.GeneralLinearGroup.det g)}
  one_mem' := by simp [cyclicLog_one]
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    have hord : ℓ ∣ orderOf ε := (orderOf_generator_units hε).symm ▸ hℓ
    rw [Set.mem_ofPred_eq, map_mul, TauCeti.cyclicLog_mul, Nat.dvd_mod_iff hord]
    exact Nat.dvd_add hg₁ hg₂
  inv_mem' {g} hg := by
    have hord : ℓ ∣ orderOf ε := (orderOf_generator_units hε).symm ▸ hℓ
    have hsum : (TauCeti.cyclicLog ε hε (Matrix.GeneralLinearGroup.det g) +
        TauCeti.cyclicLog ε hε (Matrix.GeneralLinearGroup.det g⁻¹)) % orderOf ε = 0 := by
      rw [← TauCeti.cyclicLog_mul, ← map_mul, mul_inv_cancel, map_one, cyclicLog_one]
    exact (Nat.dvd_add_right hg).mp (hord.trans (Nat.dvd_of_mod_eq_zero hsum))

@[simp]
theorem mem_detKerSubgroup_iff {F : Type*} [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (hℓ : ℓ ∣ Fintype.card F - 1)
    {g : GL (Fin 2) F} :
    g ∈ detKerSubgroup F hε ℓ hℓ ↔
      ℓ ∣ TauCeti.cyclicLog ε hε (Matrix.GeneralLinearGroup.det g) :=
  Iff.rfl

private theorem detKerSubgroup_eq_ker {F : Type*} [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (hℓ : ℓ ∣ Fintype.card F - 1) :
    detKerSubgroup F hε ℓ hℓ = (detLogModHom F hε ℓ hℓ).ker := by
  ext g; simp [detLogModHom, ZMod.natCast_eq_zero_iff]

/-- `detKerSubgroup F hε ℓ hℓ` is a normal subgroup of `GL (Fin 2) F`. -/
instance instNormalDetKerSubgroup {F : Type*} [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (hℓ : ℓ ∣ Fintype.card F - 1) :
    (detKerSubgroup F hε ℓ hℓ).Normal :=
  detKerSubgroup_eq_ker hε ℓ hℓ ▸ MonoidHom.normal_ker _

/-- When `ℓ ∣ |F| - 1`, `detKerSubgroup F hε ℓ hℓ` has index `ℓ` in `GL (Fin 2) F`. -/
@[simp]
theorem index_detKerSubgroup {F : Type*} [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (hℓ : ℓ ∣ Fintype.card F - 1) :
    (detKerSubgroup F hε ℓ hℓ).index = ℓ := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hℓ_pos : 0 < ℓ := Nat.pos_of_dvd_of_pos hℓ (by omega)
  have : NeZero ℓ := ⟨hℓ_pos.ne'⟩
  let φ := detLogModHom F hε ℓ hℓ
  have hsurj : Function.Surjective φ := by
    intro y
    set k := (Multiplicative.toAdd y).val
    have hk_lt : k < orderOf ε := by
      rw [orderOf_generator_units hε]
      exact (ZMod.val_lt (Multiplicative.toAdd y)).trans_le (Nat.le_of_dvd (by omega) hℓ)
    refine ⟨c3 (ε ^ k) 1, ?_⟩
    change Multiplicative.ofAdd
      ((TauCeti.cyclicLog ε hε (Matrix.GeneralLinearGroup.det (c3 (ε ^ k) 1)) : ℕ) : ZMod ℓ) = y
    rw [det_c3, mul_one, TauCeti.cyclicLog_pow, Nat.mod_eq_of_lt hk_lt, ZMod.natCast_zmod_val,
      ofAdd_toAdd]
  rw [detKerSubgroup_eq_ker hε ℓ hℓ, Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Cardinality of `detKerSubgroup F hε ℓ hℓ` via `Nat.card`: `|H| = |GL₂(F)| / ℓ`. -/
theorem natCard_detKerSubgroup {F : Type*} [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (hℓ : ℓ ∣ Fintype.card F - 1) :
    Nat.card (detKerSubgroup F hε ℓ hℓ) = Nat.card (GL (Fin 2) F) / ℓ := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hℓ_pos : 0 < ℓ := Nat.pos_of_dvd_of_pos hℓ (by omega)
  have hmul := Subgroup.card_mul_index (detKerSubgroup F hε ℓ hℓ)
  rw [index_detKerSubgroup hε ℓ hℓ] at hmul
  rw [← hmul, Nat.mul_div_cancel _ hℓ_pos]

/-- Multiplicative cardinality relation `Nat.card H * ℓ = Nat.card (GL (Fin 2) F)`. -/
theorem natCard_detKerSubgroup_mul {F : Type*} [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (hℓ : ℓ ∣ Fintype.card F - 1) :
    Nat.card (detKerSubgroup F hε ℓ hℓ) * ℓ = Nat.card (GL (Fin 2) F) := by
  have hmul := Subgroup.card_mul_index (detKerSubgroup F hε ℓ hℓ)
  rwa [index_detKerSubgroup hε ℓ hℓ] at hmul

/-- Set-cardinality `Set.ncard` of `detKerSubgroup F hε ℓ hℓ` inside `GL (Fin 2) F`. -/
theorem ncard_detKerSubgroup {F : Type*} [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (hℓ : ℓ ∣ Fintype.card F - 1) :
    ((detKerSubgroup F hε ℓ hℓ : Subgroup (GL (Fin 2) F)) : Set (GL (Fin 2) F)).ncard =
      Nat.card (GL (Fin 2) F) / ℓ := by
  rw [← Nat.card_coe_set_eq]; exact natCard_detKerSubgroup hε ℓ hℓ

/-- `Fintype.card` version of `natCard_detKerSubgroup`: `|H| = |GL₂(F)| / ℓ`. -/
theorem card_detKerSubgroup {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (hℓ : ℓ ∣ Fintype.card F - 1)
    [Fintype (detKerSubgroup F hε ℓ hℓ)] :
    Fintype.card (detKerSubgroup F hε ℓ hℓ) = Fintype.card (GL (Fin 2) F) / ℓ := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, natCard_detKerSubgroup]

/-- Indicator of the multiplicative identity: `one x = 1` if `x = 1` and `0` otherwise. -/
noncomputable def one {α : Type*} [One α] (x : α) : ℕ := by
  classical exact if x = 1 then 1 else 0

theorem one_apply_ite {α : Type*} [One α] [DecidableEq α] (x : α) :
    one x = if x = 1 then 1 else 0 := by
  unfold one; congr

@[simp]
theorem one_one {α : Type*} [One α] : one (1 : α) = 1 := by simp [one]

theorem one_of_ne_one {α : Type*} [One α] {x : α} (hx : x ≠ 1) : one x = 0 := by simp [one, hx]

@[simp]
theorem one_eq_one_iff {α : Type*} [One α] {x : α} : one x = 1 ↔ x = 1 := by
  classical simp [one_apply_ite]

@[simp]
theorem one_eq_zero_iff {α : Type*} [One α] {x : α} : one x = 0 ↔ x ≠ 1 := by
  classical simp [one_apply_ite]

@[simp]
theorem one_pos_iff {α : Type*} [One α] {x : α} : 0 < one x ↔ x = 1 := by
  classical rw [one_apply_ite]; split_ifs with h <;> simp [h]

theorem one_le_one {α : Type*} [One α] (x : α) : one x ≤ 1 := by
  classical rw [one_apply_ite]; split_ifs <;> omega

@[simp]
theorem one_units_val {M : Type*} [Monoid M] (u : Mˣ) : one (u : M) = one u := by
  classical simp [one_apply_ite]

section OrderParameters

variable {F : Type*} [Field F] [Fintype F] {ε : Fˣ}

/-- Auxiliary order parameter `o₁(x, y) = (|F| - 1) / gcd(log_ε(x / y), |F| - 1)` for
`x, y ∈ Fˣ`. -/
noncomputable def o1 (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (x y : Fˣ) : ℕ :=
  (Fintype.card F - 1) / Nat.gcd (TauCeti.cyclicLog ε hε (x / y)) (Fintype.card F - 1)

theorem o1_def (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (x y : Fˣ) :
    o1 hε x y =
      (Fintype.card F - 1) / Nat.gcd (TauCeti.cyclicLog ε hε (x / y)) (Fintype.card F - 1) :=
  rfl

/-- `o1 hε x y` divides `|F| - 1`. -/
theorem o1_dvd_card_sub_one (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (x y : Fˣ) :
    o1 hε x y ∣ Fintype.card F - 1 :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

/-- Exact product identity `o1(x, y) * gcd(log_ε(x / y), |F| - 1) = |F| - 1`. -/
theorem o1_mul_gcd (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (x y : Fˣ) :
    o1 hε x y * Nat.gcd (TauCeti.cyclicLog ε hε (x / y)) (Fintype.card F - 1) =
      Fintype.card F - 1 :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)

/-- `o1 hε x y` is strictly positive. -/
theorem o1_pos (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (x y : Fˣ) : 0 < o1 hε x y := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hmul := o1_mul_gcd hε x y
  rcases eq_or_ne (o1 hε x y) 0 with ho | ho
  · rw [ho, zero_mul] at hmul; omega
  · omega

/-- Quotient recovery `(|F| - 1) / o1(x, y) = gcd(log_ε(x / y), |F| - 1)`. -/
theorem card_sub_one_div_o1 (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (x y : Fˣ) :
    (Fintype.card F - 1) / o1 hε x y =
      Nat.gcd (TauCeti.cyclicLog ε hε (x / y)) (Fintype.card F - 1) := by
  conv_lhs => rw [← o1_mul_gcd hε x y]
  exact Nat.mul_div_cancel_left _ (o1_pos hε x y)

/-- `o1 hε x y` equals the multiplicative order of `x / y` in `Fˣ`. -/
theorem orderOf_div_eq_o1 (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (x y : Fˣ) :
    orderOf (x / y) = o1 hε x y := by
  conv_lhs => rw [← TauCeti.pow_cyclicLog ε hε (x / y)]
  rw [orderOf_pow, orderOf_generator_units hε, Nat.gcd_comm, o1_def]

variable {ω : (Kq F ε)ˣ}

/-- Auxiliary exponent parameter `o₂(z) = log_ω(z) / gcd(log_ω(z), |F| + 1)` for
`z ∈ (Kq F ε)ˣ`. -/
noncomputable def o2 (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (z : (Kq F ε)ˣ) : ℕ :=
  TauCeti.cyclicLog ω hω z / Nat.gcd (TauCeti.cyclicLog ω hω z) (Fintype.card F + 1)

theorem o2_def (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (z : (Kq F ε)ˣ) :
    o2 hω z =
      TauCeti.cyclicLog ω hω z / Nat.gcd (TauCeti.cyclicLog ω hω z) (Fintype.card F + 1) :=
  rfl

/-- `o2 hω z` divides `cyclicLog ω hω z`. -/
theorem o2_dvd_cyclicLog (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (z : (Kq F ε)ˣ) :
    o2 hω z ∣ TauCeti.cyclicLog ω hω z :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

/-- Exact product identity `o2(z) * gcd(log_ω(z), |F| + 1) = log_ω(z)`. -/
theorem o2_mul_gcd (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (z : (Kq F ε)ˣ) :
    o2 hω z * Nat.gcd (TauCeti.cyclicLog ω hω z) (Fintype.card F + 1) =
      TauCeti.cyclicLog ω hω z :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

/-- Least common multiple identity `lcm(log_ω(z), |F| + 1) = (|F| + 1) * o2(z)`. -/
theorem lcm_cyclicLog_card_add_one (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (z : (Kq F ε)ˣ) :
    Nat.lcm (TauCeti.cyclicLog ω hω z) (Fintype.card F + 1) =
      (Fintype.card F + 1) * o2 hω z := by
  set k := TauCeti.cyclicLog ω hω z
  set g := Nat.gcd k (Fintype.card F + 1)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k (Nat.succ_pos _)
  apply Nat.eq_of_mul_eq_mul_left hg_pos
  calc
    g * Nat.lcm k (Fintype.card F + 1) = k * (Fintype.card F + 1) := Nat.gcd_mul_lcm _ _
    _ = (Fintype.card F + 1) * (o2 hω z * g) := by rw [o2_mul_gcd, mul_comm]
    _ = g * ((Fintype.card F + 1) * o2 hω z) := by ring

/-- Coprimality of `o2(z)` with `(|F| + 1) / gcd(log_ω(z), |F| + 1)`. -/
theorem coprime_o2_card_add_one_div_gcd (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (z : (Kq F ε)ˣ) :
    Nat.Coprime (o2 hω z)
      ((Fintype.card F + 1) / Nat.gcd (TauCeti.cyclicLog ω hω z) (Fintype.card F + 1)) := by
  rw [o2_def]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (Nat.succ_pos _))

end OrderParameters

end SubgroupAndOrders

/-! ### 5. Concrete non-vacuity check on `𝔽₇` (`q = 7`, `q - 1 = 3 · 2`) -/

section NonVacuity

/-- Concrete inhabitation and consistency witness on `F = ZMod 7` (`q = 7`, `ℓ = 3`, `m = 2`):
there exists a finite field `F` of odd cardinality `7` (`|F| - 1 = 3 * 2`, `3` prime, `¬ 3 ∣ 2`)
with cyclic unit generator `ε`, quadratic extension generator `ω` lifting `ε` under the norm,
irreducible `8`-dimensional principal series `V_{2, 0}`, and normal index-`3` subgroup `H`. -/
theorem exists_nonvacuous_principalSeries_setup :
    ∃ (F : Type) (instField : Field F) (instFintype : Fintype F)
      (ε : @Units F instField.toMonoid)
      (hε : ∀ x : @Units F instField.toMonoid, x ∈ Subgroup.zpowers ε)
      (hdvd : 3 ∣ @Fintype.card F instFintype - 1),
      @Fintype.card F instFintype = 7 ∧
      Odd (@Fintype.card F instFintype) ∧
      ¬ @IsSquare F instField.toMul (ε : F) ∧
      (∃ ω : (@Kq F instField ε)ˣ,
        (∀ z : (@Kq F instField ε)ˣ, z ∈ Subgroup.zpowers ω) ∧
          ω ^ (@Fintype.card F instFintype + 1) =
            Units.map (algebraMap F (@Kq F instField ε) : F →* @Kq F instField ε) ε) ∧
      (@principalSeriesRep F instField instFintype ε hε 2 0).IsIrreducible ∧
      Module.finrank ℂ (@principalSeriesSubspace F instField instFintype ε hε 2 0) = 8 ∧
      (@detKerSubgroup F instField instFintype ε hε 3 hdvd).index = 3 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨ε, hε⟩ := exists_generator_units (ZMod 7)
  have hnsq : Fact (¬ IsSquare (ε : ZMod 7)) :=
    fact_not_isSquare_generator (F := ZMod 7) (by decide) hε
  have hdvd : 3 ∣ Fintype.card (ZMod 7) - 1 := by decide
  refine ⟨ZMod 7, inferInstance, inferInstance, ε, hε, hdvd, ZMod.card 7, by decide, hnsq.out,
    @exists_generator_norm_eq (ZMod 7) _ _ ε hε hnsq, ?_, ?_, ?_⟩
  · exact isIrreducible_principalSeriesRep_zero_of_factor (ZMod 7) hε (ℓ := 3) (m := 2)
      (by decide) (by decide)
  · rw [finrank_principalSeriesSubspace, ZMod.card]
  · exact index_detKerSubgroup hε 3 hdvd

end NonVacuity

end Papers.arxiv_2604_01953
