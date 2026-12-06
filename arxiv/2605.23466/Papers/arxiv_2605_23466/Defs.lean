module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gessica Alecci, Ihsane Hadeg, Franziska
   Jahnke, Margarete Ketelsen, Isabella Negrini, "Definability via the tilting correspondence",
   arXiv:2605.23466, https://arxiv.org/abs/2605.23466. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Saturation.KeislerShelah
public import PaperLib.RingTheory.Perfectoid.HahnSeriesField
public import PaperLib.RingTheory.Perfectoid.TiltDefectless

/-!
# Preliminaries and $t$-Henselianity of Divisible-Tame Type (`arXiv:2605.23466v1`, §2 & §3.2)

This module formalizes the algebraic and model-theoretic preliminaries from Section 2 of
G. Alecci, I. Hadeg, F. Jahnke, M. Ketelsen, and I. Negrini, *Definability via the tilting
correspondence* (`arXiv:2605.23466v1`), together with the central residue-field notion of being
$t$-henselian of divisible-tame type (`IsTHenselianDivisibleTame`) and its invariance under
$\mathcal{L}_{\mathrm{ring}}$-elementary equivalence, ring isomorphism, and the tilting
correspondence.

## Main declarations

- **Valuation-theoretic preliminaries**:
  - `fundamental_inequality`: $\sum_i e_i f_i \le [L : K]$ across extensions of a valuation subring
    to a finite field extension.
  - `isTame_hahnSeries`: Hahn series fields $k(\!(\Gamma)\!)$ over a perfect characteristic-$p$
    field $k$ and $p$-divisible ordered abelian group $\Gamma$ are tame.
  - `isPerfectoidField_rankOneHahn`: rank-one Hahn series fields $k(\!(\Gamma)\!)$ over a perfect
    characteristic-$p$ field $k$ and $p$-divisible archimedean group $\Gamma \le \mathbb{R}$ are
    perfectoid.
- **Tilting similarity properties**:
  - `tilt_ringEquiv_of_charP`, `tilt_valueGroupOrderIso`,
    `tilt_exists_pseudouniformizer_quotientEquiv`, `tilt_residueFieldEquiv`,
    `tilt_isDefectless_iff`, `tilt_isDivisibleValueGroup_iff`.
- **Model-theoretic preliminaries**:
  - `los_diagonal_elementaryEmbedding`, `los_elementarilyEquivalent`, `los_valElemEquiv_ultrapower`,
    `keisler_shelah_ultrapower_equiv`, `exists_valElemEquiv_and_henselian_of_isZeroDefinable`.
- **$t$-Henselianity of divisible-tame type**:
  - `IsTHenselianDivisibleTame`, `isTHenselianDivisibleTame_def`,
    `IsTHenselianDivisibleTame.isTHenselian`, `IsTHenselianDivisibleTame.of_ringElemEquiv`,
    `isTHenselianDivisibleTame_iff_of_ringElemEquiv`, `isTHenselianDivisibleTame_iff_of_ringEquiv`,
    `tilt_isTHenselianDivisibleTame_residueField_iff`.

## Source correspondence

- `wine.tex` (`arXiv:2605.23466v1`):
  - Fact 2.1 (Fundamental inequality, `wine.tex:199-203`): `fundamental_inequality`.
  - Example 2.3 (Hahn series, `wine.tex:229-234`): `isTame_hahnSeries`.
  - Section 2.1.4 Perfectoid Hahn Example (`wine.tex:250-252`): `isPerfectoidField_rankOneHahn`.
  - Fact 2.6 (`wine.tex:276-287`): `tilt_ringEquiv_of_charP`,
    `tilt_valueGroupOrderIso`, `tilt_exists_pseudouniformizer_quotientEquiv`,
    `tilt_residueFieldEquiv`, `tilt_isDefectless_iff`.
  - Theorem 2.7 (`wine.tex:360-364`): `los_diagonal_elementaryEmbedding`,
    `los_elementarilyEquivalent`, `los_valElemEquiv_ultrapower`.
  - Theorem 2.8 (`wine.tex:368-375`):
    `keisler_shelah_ultrapower_equiv`.
  - Section 2.2.3 Zero-definability transfer (`wine.tex:391-394`):
    `exists_valElemEquiv_and_henselian_of_isZeroDefinable`.
  - Definition 3.2 (`wine.tex:511-516`): `IsTHenselianDivisibleTame`,
    `isTHenselianDivisibleTame_def`, `IsTHenselianDivisibleTame.isTHenselian`,
    `isTHenselianDivisibleTame_iff_of_ringElemEquiv`,
    `tilt_isTHenselianDivisibleTame_residueField_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_23466

open Filter FirstOrder FirstOrder.Language FirstOrder.ValuedField IsLocalRing PerfectoidField
open PaperLib PaperLib.FirstOrder.ValuedField PaperLib.PerfectoidField TauCeti.Perfectoid
open scoped HahnSeries

universe u v w w₁ w₂

/-! ### 1. Algebraic Preliminaries: Fundamental Inequality, Hahn Fields, and Tilting -/

/-- **Fundamental inequality**: for any valuation subring `A` of a field `K` and any finite
extension `L / K`, the sum of `e(B / A) * f(B / A)` over all prolongations `B` of `A` to `L` is at
most `[L : K]`. -/
theorem fundamental_inequality {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (A : ValuationSubring K) :
    ∑ B ∈ (A.finite_extensions (L := L)).toFinset,
      B.ramificationIndexOver K * B.residueDegreeOver K ≤ Module.finrank K L :=
  A.sum_ramificationIndexOver_mul_residueDegreeOver_le_finrank
    (A.finite_extensions (L := L)).toFinset
    (fun _ hB ↦ (Set.Finite.mem_toFinset _).mp hB)

/-- Over a perfect field `k` of prime characteristic `p` and a `p`-divisible linearly ordered
abelian group `Γ`, the Hahn series valuation subring on `k⟦Γ⟧` is tame. -/
theorem isTame_hahnSeries {p : ℕ} (Γ : Type u) (k : Type u)
    [LinearOrder Γ] [AddCommGroup Γ] [IsOrderedAddMonoid Γ] [Field k] [CharP k p] [PerfectField k]
    (hdiv : ∀ g : Γ, ∃ h : Γ, p • h = g) :
    (HahnSeries.valuation Γ k).valuationSubring.IsTame := by
  refine HahnSeries.isTame_valuationSubring Γ k fun q _ hq ↦ ?_
  have hpq : p = q := CharP.eq k ‹CharP k p› hq
  subst hpq
  exact hdiv

/-- Over a perfect field `k` of prime characteristic `p` and a `p`-divisible rank-one ordered
abelian group `Γ`, `RankOneHahn Γ k` is a perfectoid field at `p`. -/
theorem isPerfectoidField_rankOneHahn {p : ℕ} [Fact p.Prime] (Γ : Type v) (k : Type u)
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [RankOneAdditiveGroup Γ]
    [Field k] [CharP k p] [PerfectField k] (hdiv : ∀ g : Γ, ∃ h : Γ, p • h = g) :
    IsPerfectoidField p (RankOneHahn Γ k) :=
  RankOneHahn.isPerfectoidField hdiv

/-- If a perfectoid field `K` at `p` has characteristic `p`, its tilt `Tilt p K` is isomorphic to
`K` as a valued field. -/
theorem tilt_ringEquiv_of_charP (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] [CharP K p] :
    ∃ e : Tilt p K ≃+* K,
      (valuationSubring K).comap e.toRingHom = valuationSubring (Tilt p K) :=
  ⟨Tilt.ringEquivOfCharP p K,
    ValuationSubring.ext _ _ fun x ↦ Tilt.mem_valuationSubring_ringEquivOfCharP_iff p K x⟩

/-- Order-preserving multiplicative isomorphism between the value groups of a perfectoid field `K`
and its tilt `Tilt p K`. -/
noncomputable def tilt_valueGroupOrderIso (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    (valuationSubring (Tilt p K)).ValueGroupˣ ≃*o (valuationSubring K).ValueGroupˣ :=
  Tilt.valueGroupOrderIso p K

/-- For any characteristic-zero perfectoid field `K` at `p`, there exists a nonzero
pseudouniformizer `ϖ` in the maximal ideal of `valuationSubring (Tilt p K)` such that
`valuationSubring K ⧸ (p)` is ring-isomorphic to `valuationSubring (Tilt p K) ⧸ (ϖ)`. -/
theorem tilt_exists_pseudouniformizer_quotientEquiv (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] [CharZero K] :
    ∃ ϖ : valuationSubring (Tilt p K),
      (ϖ : Tilt p K) ≠ 0 ∧
      ϖ ∈ maximalIdeal (valuationSubring (Tilt p K)) ∧
      Nonempty ((valuationSubring K ⧸ Ideal.span {(p : valuationSubring K)}) ≃+*
        (valuationSubring (Tilt p K) ⧸ Ideal.span {ϖ})) :=
  Tilt.exists_pseudouniformizer_quotientEquiv p K
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

/-- Canonical ring isomorphism between the residue fields of `Tilt p K` and `K`. -/
noncomputable def tilt_residueFieldEquiv (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    ResidueField (valuationSubring (Tilt p K)) ≃+* ResidueField (valuationSubring K) :=
  Tilt.residueFieldEquiv p K

/-- A perfectoid field `K` at `p` is defectless if and only if its tilt `Tilt p K` is
defectless. -/
theorem tilt_isDefectless_iff (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    (valuationSubring (Tilt p K)).IsDefectless ↔ (valuationSubring K).IsDefectless :=
  Tilt.isDefectless_iff p K

/-- The value group of a perfectoid field `K` at `p` is divisible if and only if the value group of
its tilt `Tilt p K` is divisible. -/
theorem tilt_isDivisibleValueGroup_iff (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    (valuationSubring (Tilt p K)).IsDivisibleValueGroup ↔
      (valuationSubring K).IsDivisibleValueGroup := by
  let e := Tilt.valueGroupOrderIso p K
  rw [ValuationSubring.isDivisibleValueGroup_iff, ValuationSubring.isDivisibleValueGroup_iff]
  refine ⟨fun h n hn g ↦ ?_, fun h n hn g ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h n hn (e.symm g)
    exact ⟨e y, by rw [← map_pow, hy, e.apply_symm_apply]⟩
  · obtain ⟨y, hy⟩ := h n hn (e g)
    exact ⟨e.symm y, by rw [← map_pow, hy, e.symm_apply_apply]⟩

/-! ### 2. Model-Theoretic Preliminaries: Łoś, Keisler–Shelah, and $\emptyset$-Definability -/

/-- **Łoś's theorem (diagonal elementary embedding)**: for any nonempty first-order structure `M`
and ultrafilter `U` on `I`, the diagonal map `a ↦ [(a)_{i ∈ I}]` is an `L`-elementary embedding into
the ultrapower `Language.Ultrapower U M`. -/
def los_diagonal_elementaryEmbedding {L : Language.{u, v}} {I : Type w} (U : Ultrafilter I)
    (M : Type w₁) [L.Structure M] [Nonempty M] :
    M ↪ₑ[L] Language.Ultrapower U M where
  toFun a := ((fun _ : I ↦ a) : (U : Filter I).Product (fun _ : I ↦ M))
  map_formula' {n} φ x := by
    let seq : Fin n → I → M := fun j _ ↦ x j
    have hcast := Ultraproduct.realize_formula_cast (L := L) (M := fun _ : I ↦ M) (u := U) φ seq
    have hconst : (∀ᶠ _ : I in (U : Filter I), φ.Realize x) ↔ φ.Realize x :=
      eventually_const
    exact hcast.trans hconst

/-- **Łoś's theorem (elementary equivalence)**: every first-order structure `M` is elementarily
equivalent to any ultrapower `Language.Ultrapower U M`. -/
theorem los_elementarilyEquivalent {L : Language.{u, v}} {I : Type w} (U : Ultrafilter I)
    (M : Type w₁) [L.Structure M] :
    M ≅[L] Language.Ultrapower U M :=
  Language.Ultrapower.elementarilyEquivalent L M U

/-- Valued-field specialization of Łoś's theorem: `(K, A)` is $\mathcal{L}_{\mathrm{val}}$-
elementarily equivalent to `(UltrapowerField U K, ultrapower U A)`. -/
theorem los_valElemEquiv_ultrapower {I : Type v} (U : Ultrafilter I) {K : Type u} [Field K]
    (A : ValuationSubring K) :
    ValElemEquiv A (ultrapower U A) :=
  valElemEquiv_ultrapower U A

/-- **Keisler–Shelah isomorphism theorem**: any two elementarily equivalent `L`-structures admit an
ultrafilter `U` along which their ultrapowers are isomorphic. -/
theorem keisler_shelah_ultrapower_equiv {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (h : M ≅[L] N) :
    ∃ (I : Type (max u v w₁ w₂)) (U : Ultrafilter I),
      Nonempty (Language.Ultrapower U M ≃[L] Language.Ultrapower U N) :=
  PaperLib.FirstOrder.Language.ElementarilyEquivalent.exists_ultrapower_equiv h

/-- If a Henselian valuation subring `A` of `K` is $\emptyset$-definable in
$\mathcal{L}_{\mathrm{ring}}$, then in every field `L` elementarily equivalent to `K` the same
formula defines a Henselian valuation subring `B` satisfying `ValElemEquiv A B`. -/
theorem exists_valElemEquiv_and_henselian_of_isZeroDefinable {K : Type u} {L : Type v}
    [Field K] [Field L] {A : ValuationSubring K} [HenselianLocalRing A]
    (hDef : A.IsZeroDefinable) (hKL : RingElemEquiv K L) :
    ∃ B : ValuationSubring L, B.IsZeroDefinable ∧ ValElemEquiv A B ∧ HenselianLocalRing B := by
  obtain ⟨B, hBDef, hAB⟩ := hDef.exists_valElemEquiv_of_ringElemEquiv hKL
  exact ⟨B, hBDef, hAB, henselianLocalRing_of_valElemEquiv hAB inferInstance⟩

/-! ### 3. $t$-Henselian Fields of Divisible-Tame Type -/

/-- A field `K` is *$t$-henselian of divisible-tame type* if there exists a field `L` elementarily
equivalent to `K` in $\mathcal{L}_{\mathrm{ring}}$ admitting a nontrivial tame valuation subring
`A ≠ ⊤` with divisible value group. -/
@[expose] def IsTHenselianDivisibleTame (K : Type u) [Field K] : Prop :=
  ∃ (L : Type u) (_ : Field L) (A : ValuationSubring L),
    RingElemEquiv K L ∧ A ≠ ⊤ ∧ A.IsTame ∧ A.IsDivisibleValueGroup

/-- Definitional unfolding of `IsTHenselianDivisibleTame`. -/
theorem isTHenselianDivisibleTame_def (K : Type u) [Field K] :
    IsTHenselianDivisibleTame K =
      ∃ (L : Type u) (_ : Field L) (A : ValuationSubring L),
        RingElemEquiv K L ∧ A ≠ ⊤ ∧ A.IsTame ∧ A.IsDivisibleValueGroup :=
  rfl

/-- Every field that is $t$-henselian of divisible-tame type is $t$-henselian. -/
theorem IsTHenselianDivisibleTame.isTHenselian {K : Type u} [Field K]
    (h : IsTHenselianDivisibleTame K) : Field.IsTHenselian K := by
  rcases h with ⟨L, hL, A, hKL, hne, hTame, _⟩
  exact ⟨L, hL, A, hKL, hne, hTame.1⟩

/-- `IsTHenselianDivisibleTame` is preserved along $\mathcal{L}_{\mathrm{ring}}$-elementary
equivalence within the same universe. -/
theorem IsTHenselianDivisibleTame.of_ringElemEquiv {K L : Type u} [Field K] [Field L]
    (hK : IsTHenselianDivisibleTame K) (hKL : RingElemEquiv K L) :
    IsTHenselianDivisibleTame L := by
  rcases hK with ⟨M, hM, A, hKM, hne, hTame, hDiv⟩
  exact ⟨M, hM, A, hKL.symm.trans hKM, hne, hTame, hDiv⟩

/-- Equivalence of `IsTHenselianDivisibleTame` across $\mathcal{L}_{\mathrm{ring}}$-elementary
equivalence within the same universe. -/
theorem isTHenselianDivisibleTame_iff_of_ringElemEquiv {K L : Type u} [Field K] [Field L]
    (hKL : RingElemEquiv K L) :
    IsTHenselianDivisibleTame K ↔ IsTHenselianDivisibleTame L :=
  ⟨fun h ↦ h.of_ringElemEquiv hKL, fun h ↦ h.of_ringElemEquiv hKL.symm⟩

/-- Equivalence of `IsTHenselianDivisibleTame` across a ring isomorphism within the same
universe. -/
theorem isTHenselianDivisibleTame_iff_of_ringEquiv {K L : Type u} [Field K] [Field L]
    (e : K ≃+* L) :
    IsTHenselianDivisibleTame K ↔ IsTHenselianDivisibleTame L :=
  isTHenselianDivisibleTame_iff_of_ringElemEquiv (RingElemEquiv.of_ringEquiv e)

/-- The residue field of a perfectoid field `K` at `p` is $t$-henselian of divisible-tame type if
and only if the residue field of its tilt `Tilt p K` is $t$-henselian of divisible-tame type. -/
theorem tilt_isTHenselianDivisibleTame_residueField_iff (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    IsTHenselianDivisibleTame (ResidueField (valuationSubring (Tilt p K))) ↔
      IsTHenselianDivisibleTame (ResidueField (valuationSubring K)) :=
  isTHenselianDivisibleTame_iff_of_ringEquiv (Tilt.residueFieldEquiv p K)

end Papers.arxiv_2605_23466

end
