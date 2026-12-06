module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sholastica Luambano, David Ssevviiri,
   "Locally prime modules", arXiv:2602.18804, https://arxiv.org/abs/2602.18804v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sholastica Luambano and David Ssevviiri, "Locally prime modules", arXiv:2602.18804 (v1),
https://arxiv.org/abs/2602.18804v1. Original paper copyright (c) 2026 Sholastica Luambano and David
Ssevviiri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Localization.QuotientHom
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Papers.arxiv_2602_18804.CoprimeModules
public import Papers.arxiv_2602_18804.PrimeModules

import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Localization of Locally and Globally Prime and Coprime Modules

Formalizes the localization properties of locally and globally prime and coprime modules from
Section 5 of Sholastica Luambano and David Ssevviiri, *Locally prime modules*
(`arXiv:2602.18804v1`), over an arbitrary commutative ring `R` under standard Lean axioms,
together with a counterexample on polynomial and dual-number modules demonstrating that finite
generation of the ideal is indispensable for localizing `I`-primality and `(I, J)`-primality:

1. **Localization of locally coprime and locally prime modules**:
   - Unconditional localization of `I`-coprime and `(I, J)`-coprime modules at any multiplicative
     submonoid `S` and at any prime ideal `P`
     (`Papers.arxiv_2602_18804.IsIdealCoprime.localized`,
     `Papers.arxiv_2602_18804.IsIdealCoprime.localizedAtPrime`,
     `Papers.arxiv_2602_18804.IsIdealPairCoprime.localized`,
     `Papers.arxiv_2602_18804.IsIdealPairCoprime.localizedAtPrime`).
   - Sharp finite-generation localization of `I`-prime and `(I, J)`-prime modules under `I.FG`
     (resp. `I.FG` and `J.FG`) at any multiplicative submonoid `S` and at any prime ideal `P`
     (`Papers.arxiv_2602_18804.IsIdealPrime.localized`,
     `Papers.arxiv_2602_18804.IsIdealPrime.localizedAtPrime`,
     `Papers.arxiv_2602_18804.IsIdealPairPrime.localized`,
     `Papers.arxiv_2602_18804.IsIdealPairPrime.localizedAtPrime`).
2. **Counterexample without finite generation**:
   - Explicit counterexample `Papers.arxiv_2602_18804.PrimeLocalizationCounterexample` over
     `MvPolynomial (Option ℕ) ℚ` with coordinate modules `TrivSqZeroExt ℚ ℚ`, constructing a
     non-finitely-generated prime ideal `primeIdeal` and a module `CounterexampleModule` that is
     both `primeIdeal`-prime and `(primeIdeal, primeIdeal)`-prime before localization yet fails
     both properties after localizing at `primeIdeal`.
3. **Unconditional localization of globally prime and coprime modules**:
   - Unconditional localization of `IsCoprimeModule`, `IsWeaklyCoprimeModule`, `IsPrimeModule`,
     and `IsWeaklyPrimeModule` at any multiplicative submonoid `S` and at any prime ideal `P`,
     requiring no finite-generation or Noetherian hypotheses on `R`.

## Main declarations

- `Papers.arxiv_2602_18804.IsIdealCoprime.localized`,
  `Papers.arxiv_2602_18804.IsIdealCoprime.localizedAtPrime`,
  `Papers.arxiv_2602_18804.IsIdealPairCoprime.localized`,
  `Papers.arxiv_2602_18804.IsIdealPairCoprime.localizedAtPrime`:
  unconditional localization of `I`-coprime and `(I, J)`-coprime modules.
- `Papers.arxiv_2602_18804.IsIdealPrime.localized`,
  `Papers.arxiv_2602_18804.IsIdealPrime.localizedAtPrime`,
  `Papers.arxiv_2602_18804.IsIdealPairPrime.localized`,
  `Papers.arxiv_2602_18804.IsIdealPairPrime.localizedAtPrime`:
  localization of `I`-prime and `(I, J)`-prime modules for finitely generated ideals.
- `Papers.arxiv_2602_18804.PrimeLocalizationCounterexample`:
  `primeIdeal_eq_ker_evalY`, `instIsPrimePrimeIdeal`, `not_fg_primeIdeal`,
  `counterexample_isIdealPrime`, `counterexample_isIdealPairPrime`,
  `not_isIdealPrime_localized_counterexample`, and
  `not_isIdealPairPrime_localized_counterexample`, showing that `I`-primality and `(I, I)`-primality
  fail to localize at a non-finitely-generated prime ideal.
- `Papers.arxiv_2602_18804.IsCoprimeModule.localized`,
  `Papers.arxiv_2602_18804.IsCoprimeModule.localizedAtPrime`,
  `Papers.arxiv_2602_18804.IsWeaklyCoprimeModule.localized`,
  `Papers.arxiv_2602_18804.IsWeaklyCoprimeModule.localizedAtPrime`,
  `Papers.arxiv_2602_18804.IsPrimeModule.localized`,
  `Papers.arxiv_2602_18804.IsPrimeModule.localizedAtPrime`,
  `Papers.arxiv_2602_18804.IsWeaklyPrimeModule.localized`,
  `Papers.arxiv_2602_18804.IsWeaklyPrimeModule.localizedAtPrime`:
  unconditional localization of globally coprime, weakly coprime, prime, and weakly prime modules.

## Source correspondence

- `main.tex` (`arXiv:2602.18804v1`, Section 5):
  - Proposition 5.3 (lines 719–726):
    `Papers.arxiv_2602_18804.IsIdealCoprime.localized`,
    `Papers.arxiv_2602_18804.IsIdealCoprime.localizedAtPrime`,
    `Papers.arxiv_2602_18804.IsIdealPairCoprime.localized`,
    `Papers.arxiv_2602_18804.IsIdealPairCoprime.localizedAtPrime`,
    `Papers.arxiv_2602_18804.IsIdealPrime.localized`,
    `Papers.arxiv_2602_18804.IsIdealPrime.localizedAtPrime`,
    `Papers.arxiv_2602_18804.IsIdealPairPrime.localized`,
    `Papers.arxiv_2602_18804.IsIdealPairPrime.localizedAtPrime`, and
    `Papers.arxiv_2602_18804.PrimeLocalizationCounterexample`.
  - Corollary 5.1(3) (line 750):
    `Papers.arxiv_2602_18804.IsCoprimeModule.localized`,
    `Papers.arxiv_2602_18804.IsCoprimeModule.localizedAtPrime`,
    `Papers.arxiv_2602_18804.IsWeaklyCoprimeModule.localized`,
    `Papers.arxiv_2602_18804.IsWeaklyCoprimeModule.localizedAtPrime`,
    `Papers.arxiv_2602_18804.IsPrimeModule.localized`,
    `Papers.arxiv_2602_18804.IsPrimeModule.localizedAtPrime`,
    `Papers.arxiv_2602_18804.IsWeaklyPrimeModule.localized`,
    `Papers.arxiv_2602_18804.IsWeaklyPrimeModule.localizedAtPrime`.

## Formalization Notes

- Proposition 5.3 (lines 719–726; detailed in
  `README.md#formalization-notes`): the source states without a finite-generation hypothesis
  that `I`-primality and `(I, J)`-primality pass to every prime localization `M_P`, appealing to
  Rotman's Lemma 4.87 (`Hom_R(R ⧸ I, M)_P ≅ Hom_{R_P}(R_P ⧸ I_P, M_P)`), which requires `I`
  (and `J`) to be finitely generated. While the `I`-coprime and `(I, J)`-coprime parts of
  Proposition 5.3 and all four global parts of Corollary 5.1(3) hold unconditionally for arbitrary
  ideals and arbitrary localizations, the `I`-prime and `(I, J)`-prime parts fail in general
  without finite generation (witnessed in
  `Papers.arxiv_2602_18804.PrimeLocalizationCounterexample` over `MvPolynomial (Option ℕ) ℚ`),
  and hold whenever `I.FG` (resp. `I.FG` and `J.FG`).
-/

public section

namespace Papers.arxiv_2602_18804

open scoped Pointwise TensorProduct

/-! ### 1. Localization of locally prime and locally coprime modules -/

section LocalLocalization

variable {R : Type*} [CommRing R]

section GeneralSubmonoid

variable (S : Submonoid R) {M : Type*} [AddCommGroup M] [Module R M]

/-- For every ideal `I` of `R` (without finite generation) and any multiplicative submonoid `S`,
localizing an `I`-coprime `R`-module yields an `I.map (algebraMap R (Localization S))`-coprime
module. -/
theorem IsIdealCoprime.localized {I : Ideal R} [IsIdealCoprime I M] :
    IsIdealCoprime (I.map (algebraMap R (Localization S))) (LocalizedModule S M) := by
  rw [isIdealCoprime_iff_tensor_linearEquiv_or_subsingleton]
  have hiso : ((Localization S ⧸ I.map (algebraMap R (Localization S))) ⊗[Localization S]
      LocalizedModule S M) ≃ₗ[Localization S] LocalizedModule S ((R ⧸ I) ⊗[R] M) :=
    (LocalizedModule.quotTensorEquiv S M I).symm
  rcases isIdealCoprime_iff_tensor_linearEquiv_or_subsingleton.mp ‹_› with hne | hsub
  · left
    obtain ⟨e⟩ := hne
    exact ⟨hiso ≪≫ₗ
      IsLocalizedModule.mapEquiv S
        (LocalizedModule.mkLinearMap S ((R ⧸ I) ⊗[R] M))
        (LocalizedModule.mkLinearMap S M) (Localization S) e⟩
  · right
    exact hiso.toEquiv.subsingleton_congr.mpr
      (IsLocalizedModule.subsingleton_of_subsingleton S
        (LocalizedModule.mkLinearMap S ((R ⧸ I) ⊗[R] M)))

/-- Prime-localization specialization of
`Papers.arxiv_2602_18804.IsIdealCoprime.localized`. -/
theorem IsIdealCoprime.localizedAtPrime (P : Ideal R) [P.IsPrime] {I : Ideal R}
    [IsIdealCoprime I M] :
    IsIdealCoprime (I.map (algebraMap R (Localization.AtPrime P)))
      (LocalizedModule P.primeCompl M) :=
  IsIdealCoprime.localized P.primeCompl

/-- For any pair of ideals `I, J` of `R` (without finite generation) and any multiplicative
submonoid `S`, localizing an `(I, J)`-coprime `R`-module yields an
`(I.map (algebraMap R _), J.map (algebraMap R _))`-coprime module. -/
theorem IsIdealPairCoprime.localized {I J : Ideal R} [IsIdealPairCoprime I J M] :
    IsIdealPairCoprime (I.map (algebraMap R (Localization S)))
      (J.map (algebraMap R (Localization S))) (LocalizedModule S M) := by
  rw [isIdealPairCoprime_iff_tensor_linearEquiv]
  let f := algebraMap R (Localization S)
  have hmul : I.map f * J.map f = (I * J).map f := (Ideal.map_mul f I J).symm
  let eIJ := (TensorProduct.congr
      (Submodule.quotEquivOfEq _ _ hmul) (LinearEquiv.refl (Localization S) _)) ≪≫ₗ
    (LocalizedModule.quotTensorEquiv S M (I * J)).symm
  let eI := (LocalizedModule.quotTensorEquiv S M I).symm
  let eJ := (LocalizedModule.quotTensorEquiv S M J).symm
  rcases isIdealPairCoprime_iff_tensor_linearEquiv.mp ‹_› with hI | hJ
  · left
    obtain ⟨e⟩ := hI
    exact ⟨eIJ ≪≫ₗ
      IsLocalizedModule.mapEquiv S
        (LocalizedModule.mkLinearMap S ((R ⧸ (I * J)) ⊗[R] M))
        (LocalizedModule.mkLinearMap S ((R ⧸ I) ⊗[R] M)) (Localization S) e ≪≫ₗ
      eI.symm⟩
  · right
    obtain ⟨e⟩ := hJ
    exact ⟨eIJ ≪≫ₗ
      IsLocalizedModule.mapEquiv S
        (LocalizedModule.mkLinearMap S ((R ⧸ (I * J)) ⊗[R] M))
        (LocalizedModule.mkLinearMap S ((R ⧸ J) ⊗[R] M)) (Localization S) e ≪≫ₗ
      eJ.symm⟩

/-- Prime-localization specialization of
`Papers.arxiv_2602_18804.IsIdealPairCoprime.localized`. -/
theorem IsIdealPairCoprime.localizedAtPrime (P : Ideal R) [P.IsPrime] {I J : Ideal R}
    [IsIdealPairCoprime I J M] :
    IsIdealPairCoprime (I.map (algebraMap R (Localization.AtPrime P)))
      (J.map (algebraMap R (Localization.AtPrime P))) (LocalizedModule P.primeCompl M) :=
  IsIdealPairCoprime.localized P.primeCompl

/-- Sharp localization of `I`-primality: when `I` is finitely generated (`hI : I.FG`), localizing
an `I`-prime `R`-module at any submonoid `S` yields an `I.map (algebraMap R _)`-prime module. -/
theorem IsIdealPrime.localized {I : Ideal R} (hI : I.FG) [IsIdealPrime I M] :
    IsIdealPrime (I.map (algebraMap R (Localization S))) (LocalizedModule S M) := by
  rw [isIdealPrime_iff_homQuotient_subsingleton_or_equiv]
  let hiso := (LocalizedModule.quotientHomEquiv S M hI).symm
  rcases isIdealPrime_iff_homQuotient_subsingleton_or_equiv.mp ‹_› with hsub | hne
  · left
    exact hiso.toEquiv.subsingleton_congr.mpr
      (IsLocalizedModule.subsingleton_of_subsingleton S
        (LocalizedModule.mkLinearMap S ((R ⧸ I) →ₗ[R] M)))
  · right
    obtain ⟨e⟩ := hne
    exact ⟨hiso ≪≫ₗ
      IsLocalizedModule.mapEquiv S
        (LocalizedModule.mkLinearMap S ((R ⧸ I) →ₗ[R] M))
        (LocalizedModule.mkLinearMap S M) (Localization S) e⟩

/-- Prime-localization specialization of `Papers.arxiv_2602_18804.IsIdealPrime.localized` under
`hI : I.FG`. -/
theorem IsIdealPrime.localizedAtPrime (P : Ideal R) [P.IsPrime] {I : Ideal R} (hI : I.FG)
    [IsIdealPrime I M] :
    IsIdealPrime (I.map (algebraMap R (Localization.AtPrime P)))
      (LocalizedModule P.primeCompl M) :=
  IsIdealPrime.localized P.primeCompl hI

/-- Sharp localization of `(I, J)`-primality: when `I` and `J` are finitely generated, localizing
an `(I, J)`-prime `R`-module at any submonoid `S` yields an `(I.map _, J.map _)`-prime module. -/
theorem IsIdealPairPrime.localized {I J : Ideal R} (hI : I.FG) (hJ : J.FG)
    [IsIdealPairPrime I J M] :
    IsIdealPairPrime (I.map (algebraMap R (Localization S)))
      (J.map (algebraMap R (Localization S))) (LocalizedModule S M) := by
  rw [isIdealPairPrime_iff_homQuotient_mul_equiv_or]
  let f := algebraMap R (Localization S)
  have hmul : I.map f * J.map f = (I * J).map f := (Ideal.map_mul f I J).symm
  let eIJ := (Submodule.quotEquivOfEq _ _ hmul).arrowCongr
      (LinearEquiv.refl (Localization S) (LocalizedModule S M)) ≪≫ₗ
    (LocalizedModule.quotientHomEquiv S M (hI.mul hJ)).symm
  let eI := (LocalizedModule.quotientHomEquiv S M hI).symm
  let eJ := (LocalizedModule.quotientHomEquiv S M hJ).symm
  rcases isIdealPairPrime_iff_homQuotient_mul_equiv_or.mp ‹_› with hI | hJ
  · left
    obtain ⟨e⟩ := hI
    exact ⟨eIJ ≪≫ₗ
      IsLocalizedModule.mapEquiv S
        (LocalizedModule.mkLinearMap S ((R ⧸ (I * J)) →ₗ[R] M))
        (LocalizedModule.mkLinearMap S ((R ⧸ I) →ₗ[R] M)) (Localization S) e ≪≫ₗ
      eI.symm⟩
  · right
    obtain ⟨e⟩ := hJ
    exact ⟨eIJ ≪≫ₗ
      IsLocalizedModule.mapEquiv S
        (LocalizedModule.mkLinearMap S ((R ⧸ (I * J)) →ₗ[R] M))
        (LocalizedModule.mkLinearMap S ((R ⧸ J) →ₗ[R] M)) (Localization S) e ≪≫ₗ
      eJ.symm⟩

/-- Prime-localization specialization of `Papers.arxiv_2602_18804.IsIdealPairPrime.localized`
under `hI : I.FG` and `hJ : J.FG`. -/
theorem IsIdealPairPrime.localizedAtPrime (P : Ideal R) [P.IsPrime] {I J : Ideal R}
    (hI : I.FG) (hJ : J.FG) [IsIdealPairPrime I J M] :
    IsIdealPairPrime (I.map (algebraMap R (Localization.AtPrime P)))
      (J.map (algebraMap R (Localization.AtPrime P))) (LocalizedModule P.primeCompl M) :=
  IsIdealPairPrime.localized P.primeCompl hI hJ

end GeneralSubmonoid

/-! ### 2. Counterexample: `I`-primality and `(I, I)`-primality fail to localize without `FG` -/

namespace PrimeLocalizationCounterexample

/-- Polynomial ring `ℚ[y, x₀, x₁, …]` (`none` encodes `y`, `some n` encodes `xₙ`). -/
@[nolint defsWithUnderscore]
abbrev PolyRing : Type := MvPolynomial (Option ℕ) ℚ

/-- Evaluation homomorphism `ℚ[y, x₀, x₁, …] →ₐ[ℚ] ℚ[Y]` sending `y ↦ Y` and `xₙ ↦ 0`. -/
@[nolint defsWithUnderscore]
noncomputable def evalY : PolyRing →ₐ[ℚ] Polynomial ℚ :=
  MvPolynomial.aeval fun o : Option ℕ ↦ match o with
    | none => Polynomial.X
    | some _ => 0

/-- Definitional equality for `evalY`. -/
theorem evalY_def :
    evalY = MvPolynomial.aeval fun o : Option ℕ ↦ match o with
      | none => Polynomial.X
      | some _ => 0 := by
  rfl

/-- Evaluation of `evalY` at the indeterminate `y = X none`. -/
@[simp]
theorem evalY_X_none : evalY (MvPolynomial.X none) = Polynomial.X := by
  simp [evalY]

/-- Evaluation of `evalY` at the indeterminate `xₙ = X (some n)`. -/
@[simp]
theorem evalY_X_some (n : ℕ) : evalY (MvPolynomial.X (some n)) = 0 := by
  simp [evalY]

/-- Inclusion `ℚ[Y] →ₐ[ℚ] ℚ[y, x₀, x₁, …]` sending `Y ↦ y`. -/
@[nolint defsWithUnderscore]
noncomputable def liftY : Polynomial ℚ →ₐ[ℚ] PolyRing :=
  Polynomial.aeval (MvPolynomial.X none)

/-- Definitional equality for `liftY`. -/
theorem liftY_def : liftY = Polynomial.aeval (MvPolynomial.X none) := by
  rfl

/-- Evaluation of `liftY` at `Polynomial.X`. -/
@[simp]
theorem liftY_X : liftY Polynomial.X = MvPolynomial.X none := by
  simp [liftY]

/-- The non-finitely-generated prime ideal `P = (x₀, x₁, …)` in `ℚ[y, x₀, x₁, …]`. -/
@[nolint defsWithUnderscore]
noncomputable def primeIdeal : Ideal PolyRing :=
  Ideal.span (Set.range fun n : ℕ ↦ MvPolynomial.X (some n))

/-- Definitional equality for `primeIdeal`. -/
theorem primeIdeal_def :
    primeIdeal = Ideal.span (Set.range fun n : ℕ ↦ MvPolynomial.X (some n)) := by
  rfl

private lemma evalY_comp_liftY : evalY.comp liftY = AlgHom.id ℚ (Polynomial ℚ) := by
  apply Polynomial.algHom_ext
  change evalY (liftY Polynomial.X) = Polynomial.X
  simp

private lemma primeIdeal_eq_span_X_image :
    primeIdeal = Ideal.span (MvPolynomial.X '' Set.range Option.some : Set PolyRing) := by
  rw [primeIdeal]
  congr 1
  ext p
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨some n, ⟨n, rfl⟩, hn⟩, fun ⟨_, ⟨n, rfl⟩, hn⟩ ↦ ⟨n, hn⟩⟩

/-- The ideal `primeIdeal = (x₀, x₁, …)` equals `RingHom.ker evalY.toRingHom`. -/
theorem primeIdeal_eq_ker_evalY : primeIdeal = RingHom.ker evalY.toRingHom := by
  classical
  rw [primeIdeal_eq_span_X_image, MvPolynomial.span_X_image_eq_ker_aeval_ite_mem]
  ext p
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hid : (MvPolynomial.aeval (fun x : Option ℕ ↦
      if x ∈ (Set.range Option.some)ᶜ then MvPolynomial.X (R := ℚ) x else 0)) =
      liftY.comp evalY := by
    apply MvPolynomial.algHom_ext
    rintro (_ | n)
    · simp
    · simp
  have hval := congrArg (fun f : PolyRing →ₐ[ℚ] PolyRing ↦ f p) hid
  dsimp at hval
  have hcomp : evalY (liftY (evalY p)) = evalY p := by
    simpa [AlgHom.comp_apply] using
      congrArg (fun f : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ ↦ f (evalY p)) evalY_comp_liftY
  constructor
  · intro hp
    rw [hval] at hp
    have := congrArg evalY hp
    simpa [hcomp] using this
  · intro hp
    have hp0 : liftY (evalY p) = 0 := by rw [hp, map_zero]
    change (MvPolynomial.aeval (fun x : Option ℕ ↦
      if x ∈ (Set.range Option.some)ᶜ then MvPolynomial.X (R := ℚ) x else 0)) p = 0
    rw [hval]
    exact hp0

/-- `primeIdeal = (x₀, x₁, …)` is a prime ideal of `PolyRing`. -/
instance instIsPrimePrimeIdeal : primeIdeal.IsPrime := by
  rw [primeIdeal_eq_span_X_image]
  exact MvPolynomial.span_X_image_isPrime (Set.range Option.some)

private def optIdx : Option ℕ → ℕ
  | none => 0
  | some n => n + 1

/-- `primeIdeal = (x₀, x₁, …)` is not finitely generated. -/
theorem not_fg_primeIdeal : ¬ primeIdeal.FG := by
  classical
  rintro ⟨s, hs⟩
  let N : ℕ := s.sup fun p ↦ p.vars.sup optIdx
  have hmem : MvPolynomial.X (some N) ∈ Ideal.span (s : Set PolyRing) := by
    rw [hs]
    exact Ideal.subset_span ⟨N, rfl⟩
  let ev : PolyRing →ₐ[ℚ] ℚ := MvPolynomial.aeval fun o ↦ match o with
    | none => 0
    | some n => if n = N then 1 else 0
  have hev_zero : ∀ p ∈ s, ev p = 0 := by
    intro p hp
    have hpP : p ∈ primeIdeal := hs ▸ Ideal.subset_span hp
    rw [primeIdeal_eq_span_X_image, MvPolynomial.mem_ideal_span_X_image] at hpP
    rw [MvPolynomial.as_sum p, map_sum, Finset.sum_eq_zero]
    intro m hm
    rw [MvPolynomial.aeval_monomial, mul_eq_zero]
    right
    obtain ⟨o, ho, hmo⟩ := hpP m hm
    obtain ⟨n, rfl⟩ := ho
    have hvars : some n ∈ p.vars :=
      (MvPolynomial.mem_vars_iff_mem_support (p := p) (some n)).mpr
        ⟨m, hm, Finsupp.mem_support_iff.mpr hmo⟩
    have hn_le : n + 1 ≤ N :=
      le_trans (Finset.le_sup (f := optIdx) hvars)
        (Finset.le_sup (f := fun q : PolyRing ↦ q.vars.sup optIdx) hp)
    have hn_ne : n ≠ N := by omega
    refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hmo) ?_
    change ((if n = N then (1 : ℚ) else 0) ^ m (some n)) = 0
    simp [hn_ne, zero_pow hmo]
  have hev_span : ∀ q ∈ Ideal.span (s : Set PolyRing), ev q = 0 := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem p hp => exact hev_zero p hp
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul r a _ ha => simp [ha]
  have h10 : (1 : ℚ) = 0 := by
    simpa [ev] using hev_span (MvPolynomial.X (some N)) hmem
  exact one_ne_zero h10

/-- Coordinate-level ring homomorphism `PolyRing →+* TrivSqZeroExt ℚ ℚ`, sending `y ↦ k`,
`xₙ ↦ ε` for `n < k`, and `xₙ ↦ 1` for `n ≥ k`. -/
@[nolint defsWithUnderscore]
noncomputable def factorRingHom (k : ℕ) : PolyRing →+* TrivSqZeroExt ℚ ℚ :=
  (MvPolynomial.aeval fun o : Option ℕ ↦ match o with
    | none => TrivSqZeroExt.inl (k : ℚ)
    | some n => if n < k then TrivSqZeroExt.inr (1 : ℚ) else 1).toRingHom

/-- Definitional equality for `factorRingHom`. -/
theorem factorRingHom_def (k : ℕ) :
    factorRingHom k =
      (MvPolynomial.aeval fun o : Option ℕ ↦ match o with
        | none => TrivSqZeroExt.inl (k : ℚ)
        | some n => if n < k then TrivSqZeroExt.inr (1 : ℚ) else 1).toRingHom := by
  rfl

/-- Coordinate module `ℚ[ε] / (ε²)` equipped with the `PolyRing`-module action induced by
`factorRingHom k`. -/
@[expose, nolint defsWithUnderscore]
def FactorModule (_ : ℕ) : Type := TrivSqZeroExt ℚ ℚ

/-- Definitional equality for `FactorModule`. -/
theorem FactorModule_def (k : ℕ) : FactorModule k = TrivSqZeroExt ℚ ℚ :=
  rfl

/-- Additive group structure on `FactorModule k`, inherited from `TrivSqZeroExt ℚ ℚ`. -/
@[nolint defsWithUnderscore]
instance instAddCommGroupFactorModule (k : ℕ) : AddCommGroup (FactorModule k) :=
  inferInstanceAs (AddCommGroup (TrivSqZeroExt ℚ ℚ))

/-- `PolyRing`-module structure on `FactorModule k` via `factorRingHom k`. -/
@[nolint defsWithUnderscore]
noncomputable instance instModulePolyRingFactorModule (k : ℕ) :
    Module PolyRing (FactorModule k) :=
  Module.compHom (TrivSqZeroExt ℚ ℚ) (factorRingHom k)

private def toDualNum (k : ℕ) : FactorModule k ≃+ TrivSqZeroExt ℚ ℚ :=
  AddEquiv.refl (TrivSqZeroExt ℚ ℚ)

private lemma toDualNum_smul (k : ℕ) (p : PolyRing) (a : FactorModule k) :
    toDualNum k (p • a) = factorRingHom k p * toDualNum k a := by
  rfl

/-- The product module `M = ∏_{k : ℕ} FactorModule k` over `PolyRing`. -/
@[nolint defsWithUnderscore]
abbrev CounterexampleModule : Type := ∀ k : ℕ, FactorModule k

private lemma factorRingHom_X_some_eq_one {k n : ℕ} (hkn : k ≤ n) :
    factorRingHom k (MvPolynomial.X (some n)) = 1 := by
  have hlt : ¬ n < k := Nat.not_lt.mpr hkn
  simp [factorRingHom, hlt]

private lemma factorRingHom_X_some_eq_inr {k n : ℕ} (hnk : n < k) :
    factorRingHom k (MvPolynomial.X (some n)) = TrivSqZeroExt.inr 1 := by
  simp [factorRingHom, hnk]

/-- `CounterexampleModule` is `primeIdeal`-prime
(in fact `Submodule.torsionBySet _ _ primeIdeal = ⊥`). -/
theorem counterexample_isIdealPrime :
    IsIdealPrime primeIdeal CounterexampleModule := by
  rw [isIdealPrime_iff]
  intro f hf
  left
  ext k
  apply (toDualNum k).injective
  have hk := congrArg (toDualNum k)
    (congrFun (hf (MvPolynomial.X (some k)) (Ideal.subset_span ⟨k, rfl⟩)) k)
  rw [Pi.smul_apply, toDualNum_smul, factorRingHom_X_some_eq_one le_rfl, one_mul,
    Pi.zero_apply, map_zero] at hk
  exact hk

/-- `CounterexampleModule` is `(primeIdeal, primeIdeal)`-prime. -/
theorem counterexample_isIdealPairPrime :
    IsIdealPairPrime primeIdeal primeIdeal CounterexampleModule :=
  have : IsIdealPrime primeIdeal CounterexampleModule := counterexample_isIdealPrime
  inferInstance

private noncomputable def baseVec : CounterexampleModule :=
  fun k ↦ (toDualNum k).symm 1

private noncomputable def prodLinear (m : ℕ) : PolyRing :=
  ∏ j ∈ Finset.range (m + 1), (MvPolynomial.X none - MvPolynomial.C (j : ℚ))

private lemma prodLinear_notMem_primeIdeal (m : ℕ) : prodLinear m ∉ primeIdeal := by
  rw [primeIdeal_eq_ker_evalY, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    prodLinear, map_prod]
  intro hprod
  rw [Finset.prod_eq_zero_iff] at hprod
  obtain ⟨j, _, hj⟩ := hprod
  have hj0 : Polynomial.X - Polynomial.C (j : ℚ) = 0 := by
    have hev : evalY (MvPolynomial.X none - MvPolynomial.C (j : ℚ)) =
        Polynomial.X - Polynomial.C (j : ℚ) := by
      simp
    rwa [hev] at hj
  exact Polynomial.X_sub_C_ne_zero (j : ℚ) hj0

private lemma factorRingHom_prodLinear_eq_zero {k m : ℕ} (hkm : k ≤ m) :
    factorRingHom k (prodLinear m) = 0 := by
  rw [prodLinear, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)) ?_
  simp [factorRingHom, TrivSqZeroExt.inl_natCast]

private lemma fst_factorRingHom_eq_evalY_of_vars {k : ℕ} {t : PolyRing}
    (ht : ∀ o ∈ t.vars, match o with | none => True | some n => n < k) :
    (factorRingHom k t).fst = Polynomial.eval (k : ℚ) (evalY t) := by
  classical
  let proj : PolyRing →ₐ[ℚ] PolyRing :=
    MvPolynomial.aeval fun o : Option ℕ ↦ if o ∈ t.vars then MvPolynomial.X o else 0
  have ht₀ : proj t = t := MvPolynomial.aeval_ite_mem_eq_self t Set.Subset.rfl
  conv_lhs => rw [← ht₀]
  conv_rhs => rw [← ht₀]
  have hcomp : ((TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom.comp (factorRingHom k)).comp
        proj.toRingHom =
      ((Polynomial.evalRingHom (k : ℚ)).comp evalY.toRingHom).comp proj.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp [factorRingHom, evalY, proj, TrivSqZeroExt.algebraMap_eq_inl]
    · intro o
      by_cases hov : o ∈ t.vars
      · cases o with
        | none => simp [factorRingHom, proj, hov]
        | some n =>
          have hnk : n < k := ht (some n) hov
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X, proj]
          have hproj : (if some n ∈ t.vars then MvPolynomial.X (some n) else (0 : PolyRing)) =
              MvPolynomial.X (some n) := by simp [hov]
          rw [hproj, factorRingHom_X_some_eq_inr hnk]
          simp
      · simp [proj, hov]
  exact RingHom.congr_fun hcomp t

private lemma localized_baseVec_smul_X_zero_ne_zero :
    algebraMap PolyRing (Localization.AtPrime primeIdeal) (MvPolynomial.X (some 0)) •
      LocalizedModule.mkLinearMap primeIdeal.primeCompl CounterexampleModule baseVec ≠ 0 := by
  classical
  intro hzero
  rw [LocalizedModule.mkLinearMap_apply,
    ← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, one_mul] at hzero
  have hz : LocalizedModule.mk (MvPolynomial.X (some 0) • baseVec) (1 : primeIdeal.primeCompl) =
      LocalizedModule.mk (0 : CounterexampleModule) (1 : primeIdeal.primeCompl) :=
    hzero.trans (LocalizedModule.zero_mk (1 : primeIdeal.primeCompl)).symm
  rw [LocalizedModule.mk_eq] at hz
  obtain ⟨⟨t, ht⟩, hkt⟩ := hz
  simp only [one_smul, smul_zero, Submonoid.smul_def, smul_smul] at hkt
  have ht_eval : evalY t ≠ 0 := fun h0 ↦
    ht (by change t ∈ primeIdeal; rw [primeIdeal_eq_ker_evalY, RingHom.mem_ker]; exact h0)
  let N : ℕ := max 1 (t.vars.sup optIdx)
  have hroot : ∀ k : ℕ, N ≤ k → Polynomial.IsRoot (evalY t) (k : ℚ) := by
    intro k hk
    have hvars : ∀ o ∈ t.vars, match o with | none => True | some n => n < k := by
      rintro (_ | n) ho
      · trivial
      · have hle : optIdx (some n) ≤ t.vars.sup optIdx := Finset.le_sup ho
        have hsup : t.vars.sup optIdx ≤ N := le_max_right 1 _
        have hsn : n + 1 ≤ N := le_trans hle hsup
        exact lt_of_lt_of_le (Nat.lt_succ_self n) (le_trans hsn hk)
    have hk_eq := congrArg (toDualNum k) (congrFun hkt k)
    change toDualNum k ((t * MvPolynomial.X (some 0)) • baseVec k) =
      toDualNum k (0 : FactorModule k) at hk_eq
    have h1k : 0 < k := lt_of_lt_of_le (by omega) (le_trans (le_max_left _ _) hk)
    have hbase : toDualNum k (baseVec k) = 1 := rfl
    rw [toDualNum_smul, map_zero, hbase, mul_one, map_mul,
      factorRingHom_X_some_eq_inr h1k] at hk_eq
    have hsnd := congrArg TrivSqZeroExt.snd hk_eq
    rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, smul_eq_mul,
      MulOpposite.op_zero, zero_smul, add_zero, mul_one, TrivSqZeroExt.snd_zero,
      fst_factorRingHom_eq_evalY_of_vars hvars] at hsnd
    exact hsnd
  have hinf : Set.Infinite {x : ℚ | Polynomial.IsRoot (evalY t) x} := by
    refine Set.Infinite.mono (s := Set.range fun k : ℕ ↦ ((N + k : ℕ) : ℚ)) ?_ ?_
    · rintro _ ⟨k, rfl⟩
      exact hroot (N + k) (Nat.le_add_right N k)
    · exact Set.infinite_range_of_injective fun a b hab ↦ by
        have hab' : (N + a : ℕ) = N + b := Nat.cast_injective hab; omega
  exact hinf (Polynomial.finite_setOfPred_isRoot ht_eval)

/-- In `LocalizedModule primeIdeal.primeCompl CounterexampleModule`, every product `a * b` with
`a, b ∈ primeIdeal.map (algebraMap _ _)` annihilates `baseVec / 1`. -/
private lemma map_primeIdeal_mul_baseVec_eq_zero :
    ∀ a ∈ primeIdeal.map (algebraMap PolyRing (Localization.AtPrime primeIdeal)),
      ∀ b ∈ primeIdeal.map (algebraMap PolyRing (Localization.AtPrime primeIdeal)),
      (a * b) •
        LocalizedModule.mkLinearMap primeIdeal.primeCompl CounterexampleModule baseVec = 0 := by
  let P := primeIdeal.map (algebraMap PolyRing (Localization.AtPrime primeIdeal))
  let m₀ := LocalizedModule.mkLinearMap primeIdeal.primeCompl CounterexampleModule baseVec
  have hgen : ∀ n m : ℕ,
      (algebraMap PolyRing (Localization.AtPrime primeIdeal) (MvPolynomial.X (some n)) *
        algebraMap PolyRing (Localization.AtPrime primeIdeal) (MvPolynomial.X (some m))) •
          m₀ = 0 := by
    intro n m
    dsimp [m₀]
    rw [← map_mul, LocalizedModule.mkLinearMap_apply,
      ← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, one_mul]
    have hz : LocalizedModule.mk (R := PolyRing)
          (((MvPolynomial.X (some n) * MvPolynomial.X (some m) : PolyRing)) • baseVec)
          (1 : primeIdeal.primeCompl) =
        LocalizedModule.mk (R := PolyRing) (0 : CounterexampleModule)
          (1 : primeIdeal.primeCompl) := by
      rw [LocalizedModule.mk_eq]
      refine ⟨⟨prodLinear (max n m), prodLinear_notMem_primeIdeal (max n m)⟩, ?_⟩
      have hvec : ∀ k : ℕ, (prodLinear (max n m) •
          ((MvPolynomial.X (some n) * MvPolynomial.X (some m) : PolyRing) • baseVec)) k = 0 :=
          fun k ↦ by
        apply (toDualNum k).injective
        rw [Pi.smul_apply, toDualNum_smul, Pi.smul_apply, toDualNum_smul, map_mul, map_zero]
        by_cases hkn : k ≤ max n m
        · rw [factorRingHom_prodLinear_eq_zero hkn, zero_mul]
        · have hkmax : max n m < k := Nat.lt_of_not_ge hkn
          rw [factorRingHom_X_some_eq_inr (lt_of_le_of_lt (le_max_left n m) hkmax),
            factorRingHom_X_some_eq_inr (lt_of_le_of_lt (le_max_right n m) hkmax)]
          simp [TrivSqZeroExt.inr_mul_inr]
      simp only [one_smul, smul_zero, Submonoid.smul_def]
      exact funext hvec
    exact hz.trans (LocalizedModule.zero_mk (S := primeIdeal.primeCompl)
      (M := CounterexampleModule) 1)
  let annIdeal : Ideal (Localization.AtPrime primeIdeal) :=
    Submodule.colon (⊥ : Submodule (Localization.AtPrime primeIdeal)
        (LocalizedModule primeIdeal.primeCompl CounterexampleModule))
      ({m₀} : Set (LocalizedModule primeIdeal.primeCompl CounterexampleModule))
  have hmem_ann : ∀ x, x ∈ annIdeal ↔ x • m₀ = 0 := fun x ↦ by
    rw [← Submodule.mem_bot (Localization.AtPrime primeIdeal)]
    exact Submodule.mem_colon_singleton (N := (⊥ : Submodule (Localization.AtPrime primeIdeal)
      (LocalizedModule primeIdeal.primeCompl CounterexampleModule))) (x := m₀) (r := x)
  have hP_sub : ∀ n : ℕ, ∀ b ∈ P,
      algebraMap PolyRing (Localization.AtPrime primeIdeal) (MvPolynomial.X (some n)) * b ∈
        annIdeal := fun n b hb ↦ by
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      rw [hmem_ann]
      induction hc using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨m, rfl⟩ := hg
        exact hgen n m
      | zero => rw [map_zero, mul_zero, ← hmem_ann]; exact annIdeal.zero_mem
      | add x y _ _ hx hy =>
        rw [map_add, mul_add, ← hmem_ann]
        exact annIdeal.add_mem ((hmem_ann _).mpr hx) ((hmem_ann _).mpr hy)
      | smul r x _ hx =>
        rw [smul_eq_mul, map_mul, mul_left_comm, ← hmem_ann]
        exact annIdeal.mul_mem_left _ ((hmem_ann _).mpr hx)
    | zero => rw [mul_zero]; exact annIdeal.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact annIdeal.add_mem hx hy
    | smul r x _ hx => rw [smul_eq_mul, mul_left_comm]; exact annIdeal.mul_mem_left r hx
  have hright : ∀ c ∈ Ideal.span (Set.range fun i : ℕ ↦ MvPolynomial.X (some i)), ∀ b ∈ P,
      algebraMap PolyRing (Localization.AtPrime primeIdeal) c * b ∈ annIdeal := by
    intro c hc b hb
    induction hc using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨n, rfl⟩ := hg
      exact hP_sub n b hb
    | zero => rw [map_zero, zero_mul]; exact annIdeal.zero_mem
    | add x y _ _ hx hy => rw [map_add, add_mul]; exact annIdeal.add_mem hx hy
    | smul r x _ hx => rw [smul_eq_mul, map_mul, mul_assoc]; exact annIdeal.mul_mem_left _ hx
  intro a ha b hb
  rw [← hmem_ann]
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    exact hright c hc b hb
  | zero => rw [zero_mul]; exact annIdeal.zero_mem
  | add x y _ _ hx hy => rw [add_mul]; exact annIdeal.add_mem hx hy
  | smul r x _ hx => rw [smul_eq_mul, mul_assoc]; exact annIdeal.mul_mem_left r hx

/-- In `LocalizedModule primeIdeal.primeCompl CounterexampleModule`, `primeIdeal` does not
annihilate `baseVec / 1` (since `x₀ • (baseVec / 1) ≠ 0`), even though the localized ideal
annihilates `x₀ • (baseVec / 1)`. -/
theorem not_isIdealPrime_localized_counterexample :
    ¬ IsIdealPrime (primeIdeal.map (algebraMap PolyRing (Localization.AtPrime primeIdeal)))
      (LocalizedModule primeIdeal.primeCompl CounterexampleModule) := by
  rw [isIdealPrime_iff]
  intro h
  let m₀ := LocalizedModule.mkLinearMap primeIdeal.primeCompl CounterexampleModule baseVec
  let x₀ := algebraMap PolyRing (Localization.AtPrime primeIdeal) (MvPolynomial.X (some 0))
  have hx₀ : x₀ ∈ primeIdeal.map (algebraMap PolyRing (Localization.AtPrime primeIdeal)) :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨0, rfl⟩)
  have hann : ∀ a ∈ primeIdeal.map (algebraMap PolyRing (Localization.AtPrime primeIdeal)),
      a • (x₀ • m₀) = 0 := fun a ha ↦ by
    rw [← mul_smul]
    exact map_primeIdeal_mul_baseVec_eq_zero a ha x₀ hx₀
  rcases h (m := x₀ • m₀) hann with hzero | htop
  · exact localized_baseVec_smul_X_zero_ne_zero hzero
  · have hxm : x₀ • m₀ ∈
        primeIdeal.map (algebraMap PolyRing (Localization.AtPrime primeIdeal)) •
          (⊤ : Submodule (Localization.AtPrime primeIdeal)
            (LocalizedModule primeIdeal.primeCompl CounterexampleModule)) :=
      Submodule.smul_mem_smul hx₀ Submodule.mem_top
    rw [htop, Submodule.mem_bot] at hxm
    exact localized_baseVec_smul_X_zero_ne_zero hxm

/-- Even `(I_P, I_P)`-primality fails for `LocalizedModule primeIdeal.primeCompl` of the
counterexample module: `(I_P * I_P)` annihilates `baseVec / 1`, whereas `I_P` does not. -/
theorem not_isIdealPairPrime_localized_counterexample :
    ¬ IsIdealPairPrime (primeIdeal.map (algebraMap PolyRing (Localization.AtPrime primeIdeal)))
      (primeIdeal.map (algebraMap PolyRing (Localization.AtPrime primeIdeal)))
      (LocalizedModule primeIdeal.primeCompl CounterexampleModule) := by
  rw [isIdealPairPrime_iff]
  intro h
  let P := primeIdeal.map (algebraMap PolyRing (Localization.AtPrime primeIdeal))
  let m₀ := LocalizedModule.mkLinearMap primeIdeal.primeCompl CounterexampleModule baseVec
  let annIdeal : Ideal (Localization.AtPrime primeIdeal) :=
    Submodule.colon (⊥ : Submodule (Localization.AtPrime primeIdeal)
        (LocalizedModule primeIdeal.primeCompl CounterexampleModule))
      ({m₀} : Set (LocalizedModule primeIdeal.primeCompl CounterexampleModule))
  have hmul : ∀ c ∈ P * P, c • m₀ = 0 := fun c hc ↦ by
    have hle : P * P ≤ annIdeal := Submodule.mul_le.mpr fun a ha b hb ↦ by
      rw [Submodule.mem_colon_singleton (N := (⊥ : Submodule (Localization.AtPrime primeIdeal)
        (LocalizedModule primeIdeal.primeCompl CounterexampleModule))) (x := m₀) (r := a * b),
        Submodule.mem_bot]
      exact map_primeIdeal_mul_baseVec_eq_zero a ha b hb
    exact (Submodule.mem_bot _).mp (Submodule.mem_colon_singleton.mp (hle hc))
  rcases h (m := m₀) hmul with hI | hI
  · exact localized_baseVec_smul_X_zero_ne_zero
      (hI _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨0, rfl⟩)))
  · exact localized_baseVec_smul_X_zero_ne_zero
      (hI _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨0, rfl⟩)))

end PrimeLocalizationCounterexample

end LocalLocalization

/-! ### 3. Unconditional localization of globally prime and coprime modules -/

section UnconditionalGlobalLocalizations

variable {R : Type*} [CommRing R] (S : Submonoid R) {M : Type*} [AddCommGroup M] [Module R M]

/-- Localizing a globally coprime `R`-module at any multiplicative submonoid `S` yields a coprime
`Localization S`-module (unconditionally, without `[IsNoetherianRing R]`). -/
instance IsCoprimeModule.localized [IsCoprimeModule R M] :
    IsCoprimeModule (Localization S) (LocalizedModule S M) := by
  rw [isCoprimeModule_iff_forall_isIdealCoprime]
  intro I'
  have hmap : Ideal.map (algebraMap R (Localization S)) (I'.under R) = I' :=
    IsLocalization.map_under S (Localization S) I'
  rw [← hmap]
  exact IsIdealCoprime.localized S

/-- Prime-localization specialization of
`Papers.arxiv_2602_18804.IsCoprimeModule.localized`. -/
instance IsCoprimeModule.localizedAtPrime (P : Ideal R) [P.IsPrime] [IsCoprimeModule R M] :
    IsCoprimeModule (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
  IsCoprimeModule.localized P.primeCompl

/-- Localizing a weakly coprime `R`-module at any multiplicative submonoid `S` yields a weakly
coprime `Localization S`-module (unconditionally, without `[IsNoetherianRing R]`). -/
instance IsWeaklyCoprimeModule.localized [IsWeaklyCoprimeModule R M] :
    IsWeaklyCoprimeModule (Localization S) (LocalizedModule S M) := by
  rw [isWeaklyCoprimeModule_iff_forall_isIdealPairCoprime]
  intro I' J'
  have hI : Ideal.map (algebraMap R (Localization S)) (I'.under R) = I' :=
    IsLocalization.map_under S (Localization S) I'
  have hJ : Ideal.map (algebraMap R (Localization S)) (J'.under R) = J' :=
    IsLocalization.map_under S (Localization S) J'
  rw [← hI, ← hJ]
  exact IsIdealPairCoprime.localized S

/-- Prime-localization specialization of
`Papers.arxiv_2602_18804.IsWeaklyCoprimeModule.localized`. -/
instance IsWeaklyCoprimeModule.localizedAtPrime (P : Ideal R) [P.IsPrime]
    [IsWeaklyCoprimeModule R M] :
    IsWeaklyCoprimeModule (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
  IsWeaklyCoprimeModule.localized P.primeCompl

/-- Localizing a globally prime `R`-module at any multiplicative submonoid `S` yields a prime
`Localization S`-module (unconditionally, without `[IsNoetherianRing R]`). -/
instance IsPrimeModule.localized [IsPrimeModule R M] :
    IsPrimeModule (Localization S) (LocalizedModule S M) := by
  rw [isPrimeModule_iff_forall_smul_eq_zero]
  intro r' x' hr'x'
  obtain ⟨⟨r, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective S r'
  induction x' using LocalizedModule.induction_on with | h m s₂ =>
  have hmk : (IsLocalization.mk' (Localization S) r s₁) • LocalizedModule.mk m s₂ =
      LocalizedModule.mk (r • m) (s₁ * s₂) := by
    rw [← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk]
  have hz : LocalizedModule.mk (r • m) (s₁ * s₂) = LocalizedModule.mk 0 1 := by
    rw [← hmk, hr'x', LocalizedModule.zero_mk]
  rw [LocalizedModule.mk_eq] at hz
  obtain ⟨t, ht⟩ := hz
  simp only [one_smul, smul_zero, Submonoid.smul_def, smul_smul] at ht
  have hmul : (t.1 * r) • m = 0 := by simpa only [mul_assoc] using ht
  rcases (isPrimeModule_iff_forall_smul_eq_zero.mp ‹_›) (t.1 * r) m hmul with rfl | htop
  · left
    exact LocalizedModule.zero_mk s₂
  · right
    rw [eq_bot_iff]
    rintro _ ⟨y, _, rfl⟩
    induction y using LocalizedModule.induction_on with | h n s₃ =>
    rw [Submodule.mem_bot]
    change (IsLocalization.mk' (Localization S) r s₁) • LocalizedModule.mk n s₃ = 0
    rw [← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk]
    have htn : (t.1 * r) • n = 0 := by
      have hmem : (t.1 * r) • n ∈ (t.1 * r) • (⊤ : Submodule R M) :=
        Submodule.smul_mem_pointwise_smul n (t.1 * r) ⊤ Submodule.mem_top
      rwa [htop, Submodule.mem_bot] at hmem
    rw [← LocalizedModule.zero_mk (s₁ * s₃), LocalizedModule.mk_eq]
    refine ⟨t, ?_⟩
    simp only [smul_zero, Submonoid.smul_def, smul_smul, Submonoid.coe_mul]
    calc (t.1 * (s₁.1 * s₃.1 * r)) • n
        = ((s₁.1 * s₃.1) * (t.1 * r)) • n := by ring_nf
      _ = (s₁.1 * s₃.1) • ((t.1 * r) • n) := mul_smul _ _ _
      _ = 0 := by rw [htn, smul_zero]

/-- Prime-localization specialization of
`Papers.arxiv_2602_18804.IsPrimeModule.localized`. -/
instance IsPrimeModule.localizedAtPrime (P : Ideal R) [P.IsPrime] [IsPrimeModule R M] :
    IsPrimeModule (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
  IsPrimeModule.localized P.primeCompl

/-- Localizing a weakly prime `R`-module at any multiplicative submonoid `S` yields a weakly prime
`Localization S`-module (unconditionally, without `[IsNoetherianRing R]`). -/
instance IsWeaklyPrimeModule.localized [IsWeaklyPrimeModule R M] :
    IsWeaklyPrimeModule (Localization S) (LocalizedModule S M) := by
  refine ⟨fun I' J' x' hIJ ↦ ?_⟩
  induction x' using LocalizedModule.induction_on with | h m s₀ =>
  by_contra! hnot
  obtain ⟨⟨a', ha', ha0⟩, ⟨b', hb', hb0⟩⟩ := hnot
  have ha0' : a' • LocalizedModule.mk m s₀ ≠ 0 := ha0
  have hb0' : b' • LocalizedModule.mk m s₀ ≠ 0 := hb0
  obtain ⟨⟨a, sa⟩, rfl⟩ := IsLocalization.mk'_surjective S a'
  obtain ⟨⟨b, sb⟩, rfl⟩ := IsLocalization.mk'_surjective S b'
  have algebraMap_mem : ∀ {c : R} {sc : S} {K' : Ideal (Localization S)},
      IsLocalization.mk' (Localization S) c sc ∈ K' →
        algebraMap R (Localization S) c ∈ K' := fun {c sc K'} hc ↦ by
    have hmul := K'.mul_mem_left (algebraMap R (Localization S) sc.1) hc
    rw [IsLocalization.mk'_eq_mul_mk'_one] at hmul
    have hinv : algebraMap R (Localization S) sc.1 *
        IsLocalization.mk' (Localization S) 1 sc = 1 := by
      rw [← IsLocalization.mk'_one (M := S) (Localization S) sc.1, ← IsLocalization.mk'_mul,
        mul_one, one_mul, IsLocalization.mk'_self']
    simpa only [mul_left_comm, mul_assoc, hinv, mul_one] using hmul
  have hab_mem : algebraMap R (Localization S) (a * b) ∈ I' * J' := by
    rw [map_mul]
    exact Ideal.mul_mem_mul (algebraMap_mem ha') (algebraMap_mem hb')
  have hab_zero : (Localization.mk (a * b) 1 : Localization S) • LocalizedModule.mk m s₀ = 0 := by
    rw [Localization.mk_one_eq_algebraMap]
    exact hIJ _ hab_mem
  rw [LocalizedModule.mk_smul_mk, one_mul] at hab_zero
  have hz : LocalizedModule.mk ((a * b) • m) s₀ = LocalizedModule.mk 0 1 := by
    simpa [LocalizedModule.zero_mk] using hab_zero
  obtain ⟨t, ht⟩ := LocalizedModule.mk_eq.mp hz
  simp only [one_smul, smul_zero, Submonoid.smul_def, smul_smul] at ht
  have hmul_zero : ∀ c ∈ Ideal.span {t.1 * a} * Ideal.span {t.1 * b}, c • m = 0 := by
    intro c hc
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton] at hc
    obtain ⟨d, rfl⟩ := hc
    have hta : (t.1 * (a * b)) • m = 0 := by simpa only [mul_assoc] using ht
    calc (t.1 * a * (t.1 * b) * d) • m
        = (d * t.1) • ((t.1 * (a * b)) • m) := by rw [← mul_smul]; ring_nf
      _ = 0 := by rw [hta, smul_zero]
  have mk'_smul_eq_zero : ∀ {c : R} {sc : S},
      (t.1 * c) • m = 0 →
        IsLocalization.mk' (Localization S) c sc • LocalizedModule.mk m s₀ = 0 :=
    fun {c sc} htc ↦ by
      rw [← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk,
        ← LocalizedModule.zero_mk (sc * s₀), LocalizedModule.mk_eq]
      refine ⟨t, ?_⟩
      simp only [smul_zero, Submonoid.smul_def, smul_smul, Submonoid.coe_mul]
      calc (t.1 * (sc.1 * s₀.1 * c)) • m
          = (sc.1 * s₀.1) • ((t.1 * c) • m) := by rw [← mul_smul]; ring_nf
        _ = 0 := by rw [htc, smul_zero]
  rcases IsWeaklyPrimeModule.smul_eq_zero_or_smul_eq_zero hmul_zero with hA | hB
  · exact ha0' (mk'_smul_eq_zero (hA _ (Ideal.mem_span_singleton_self _)))
  · exact hb0' (mk'_smul_eq_zero (hB _ (Ideal.mem_span_singleton_self _)))

/-- Prime-localization specialization of
`Papers.arxiv_2602_18804.IsWeaklyPrimeModule.localized`. -/
instance IsWeaklyPrimeModule.localizedAtPrime (P : Ideal R) [P.IsPrime]
    [IsWeaklyPrimeModule R M] :
    IsWeaklyPrimeModule (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
  IsWeaklyPrimeModule.localized P.primeCompl

end UnconditionalGlobalLocalizations

end Papers.arxiv_2602_18804
