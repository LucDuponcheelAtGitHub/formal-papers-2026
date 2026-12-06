module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Hilario, Rodrigo Salomão, Renato Vidal
   Martins, "Maximal singular curves over finite fields from elliptic and hyperelliptic curves",
   arXiv:2609.22557 (v3), https://arxiv.org/abs/2609.22557. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2609_22557.AdmissiblePoints
public import Papers.arxiv_2609_22557.EllipticAndCone
public import Papers.arxiv_2609_22557.Gonality
public import Papers.arxiv_2609_22557.TafazolianMaximal

import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite Families of Maximal Canonical Trigonal Curves (Proposition 3.8)

Formalization of Proposition 3.8 (Section 3.5 of Hilario, Salomão,
and Martins, `arXiv:2609.22557v3`): for every integer `g ≥ 4` and every prime
`p ≡ -1 [ZMOD 2g + 1]`, over `k = GaloisField p 2` (`𝔽_{p²}`), the Rosa–Stöhr cone construction
applied to Tafazolian's maximal hyperelliptic curve `C̃_p : y² = x^{2g+1} + 1` produces a maximal
canonical Gorenstein curve `C'_p ⊂ ℙ^g` over `𝔽_{p²}` with unique non-split singularity `Q'`,
geometric genus `g`, arithmetic genus `g + 1`, `p² + 2gp + 2` rational points, and singular
gonality `3`. By Dirichlet's theorem on primes in arithmetic progressions, such curves exist over
infinitely many distinct finite fields `𝔽_{p²}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

namespace Papers.arxiv_2609_22557

/-! ### Section 1: Congruences and Arithmetic Sufficient Condition for `g ≥ 4` -/

/-- Equivalence between `m ∣ p + 1` and `(p : ℤ) ≡ -1 [ZMOD (m : ℕ)]`. -/
theorem dvd_succ_iff_zmodEq_neg_one (p m : ℕ) :
    m ∣ p + 1 ↔ (p : ℤ) ≡ -1 [ZMOD (m : ℕ)] := by
  rw [Int.modEq_iff_dvd, show (-1 : ℤ) - (p : ℤ) = -((p + 1 : ℕ) : ℤ) by push_cast; ring,
    Int.dvd_neg, Int.natCast_dvd_natCast]

/-- Divisibility `m ∣ p + 1` deduced from `(p : ℤ) ≡ -1 [ZMOD (m : ℕ)]`. -/
theorem dvd_succ_of_zmodEq_neg_one {p m : ℕ} (h : (p : ℤ) ≡ -1 [ZMOD (m : ℕ)]) :
    m ∣ p + 1 :=
  (dvd_succ_iff_zmodEq_neg_one p m).mpr h

/-- Equivalence between `p % (2 * g + 1) = 2 * g` and `(p : ℤ) ≡ -1 [ZMOD (2 * g + 1 : ℕ)]`. -/
theorem mod_eq_iff_zmodEq_neg_one (p g : ℕ) :
    p % (2 * g + 1) = 2 * g ↔ (p : ℤ) ≡ -1 [ZMOD (2 * g + 1 : ℕ)] := by
  rw [← dvd_succ_iff_zmodEq_neg_one]
  refine ⟨fun hmod ↦ ⟨p / (2 * g + 1) + 1, ?_⟩, fun ⟨q, hq⟩ ↦ ?_⟩
  · have hdiv := Nat.div_add_mod p (2 * g + 1)
    rw [mul_add, mul_one]
    omega
  · rcases q with _ | k
    · simp at hq
    · rw [mul_add, mul_one] at hq
      have hp_eq : p = 2 * g + (2 * g + 1) * k := by omega
      rw [hp_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- For `g ≥ 4`, `2 * g + 1 ∣ p + 1`, and `2 ≤ p`, we have `2 * g ≤ p`, `p ≠ 2`, and the
Remark 3.7 inequality `(2g + 3) p² + 2gp + 2g < p⁴` guaranteeing an admissible degree-two
place on `y² = x^{2g+1} + 1` over `𝔽_{p²}`. -/
theorem admissible_ineq_of_ge_four_of_dvd {g p : ℕ} (hg : 4 ≤ g)
    (hdvd : 2 * g + 1 ∣ p + 1) (hp : 2 ≤ p) :
    2 * g ≤ p ∧ p ≠ 2 ∧
      (2 * (g : ℤ) + 3) * (p : ℤ) ^ 2 + 2 * (g : ℤ) * p + 2 * (g : ℤ) < (p : ℤ) ^ 4 := by
  have hle : 2 * g + 1 ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hdvd
  have h2gp : 2 * g ≤ p := by omega
  have hp_ne2 : p ≠ 2 := by omega
  have hquad : (0 : ℤ) < (p : ℤ) ^ 2 - (p : ℤ) - 3 - 2 * (g : ℤ) := by
    have h1 : (0 : ℤ) ≤ ((p : ℤ) - 2 * (g : ℤ)) * ((p : ℤ) + 2 * (g : ℤ) - 1) :=
      mul_nonneg (by omega) (by omega)
    have h2 : (0 : ℤ) < (2 * (g : ℤ) - 3) * (2 * (g : ℤ) + 1) :=
      mul_pos (by omega) (by omega)
    nlinarith
  have hpos : (0 : ℤ) < (p : ℤ) ^ 2 + (p : ℤ) + 1 := by positivity
  have hid : (p : ℤ) ^ 4 -
      ((2 * (g : ℤ) + 3) * (p : ℤ) ^ 2 + 2 * (g : ℤ) * p + 2 * (g : ℤ)) =
      ((p : ℤ) ^ 2 + (p : ℤ) + 1) * ((p : ℤ) ^ 2 - (p : ℤ) - 3 - 2 * (g : ℤ)) +
        4 * (p : ℤ) + 3 := by
    ring
  have hpos2 : (0 : ℤ) < (p : ℤ) ^ 4 -
      ((2 * (g : ℤ) + 3) * (p : ℤ) ^ 2 + 2 * (g : ℤ) * p + 2 * (g : ℤ)) := by
    rw [hid]
    nlinarith
  exact ⟨h2gp, hp_ne2, by linarith⟩

/-! ### Section 2: Existence of Admissible Degree-Two Places and Proposition 3.8 -/

private theorem two_ne_zero_galoisField_sq {p : ℕ} [hp : Fact p.Prime] (hp_odd : p ≠ 2) :
    (2 : GaloisField p 2) ≠ 0 := by
  intro h2
  have _ : CharP (GaloisField p 2) p := inferInstance
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (GaloisField p 2) p 2).mp (by simpa using h2)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have h2le : 2 ≤ p := hp.out.two_le
  omega

/-- Existence of an admissible degree-two place `P` on `y² = x^{2g+1} + 1` over `𝔽_{p²}` for
`g ≥ 4` and any prime `p ≡ -1 [ZMOD 2g + 1]`. -/
theorem exists_admissible_place_tafazolian {g p : ℕ} (hg : 4 ≤ g) (hp : p.Prime)
    (hmod : (p : ℤ) ≡ -1 [ZMOD (2 * g + 1 : ℕ)]) :
    have _ : Fact p.Prime := ⟨hp⟩
    let k := GaloisField p 2
    let f : k[X] := Polynomial.X ^ (2 * g + 1) + 1
    have _ : Fact (Odd f.natDegree) := ⟨odd_natDegree_X_pow_add_one g⟩
    ∃ P : Place k (HyperellipticFF f), P.degree = 2 ∧
      ∃ (hx : coordX k (HyperellipticFF f) ∈ P.integers)
        (hy_int : hyperellipticY f ∈ P.integers),
        let α : P.ResidueField :=
          IsLocalRing.residue P.integers ⟨coordX k (HyperellipticFF f), hx⟩
        let β : P.ResidueField :=
          IsLocalRing.residue P.integers ⟨hyperellipticY f, hy_int⟩
        ∃ (hfin : Module.finrank k P.ResidueField = 2)
          (hα : α ∉ Set.range (algebraMap k P.ResidueField)),
          β ^ 2 = Polynomial.aeval α f ∧
            Polynomial.aeval α f ≠ 0 ∧
            P.restrict k (RatFunc k) =
              Place.adicOfIrreducible (irreducible_minpoly_quad hfin α) ∧
            1 ≤ P.ord (shiftedY hfin hα β (hyperellipticY f)) := by
  have _ : Fact p.Prime := ⟨hp⟩
  let k := GaloisField p 2
  let f : k[X] := Polynomial.X ^ (2 * g + 1) + 1
  have _ : Fact (Odd f.natDegree) := ⟨odd_natDegree_X_pow_add_one g⟩
  have _ : CharP k p := inferInstance
  have hdvd1 : 2 * g + 1 ∣ p + 1 := dvd_succ_of_zmodEq_neg_one hmod
  have hdvd : 2 * g + 1 ∣ p ^ 1 + 1 := by simpa only [pow_one] using hdvd1
  obtain ⟨_, hp_odd, hineq⟩ := admissible_ineq_of_ge_four_of_dvd hg hdvd1 hp.two_le
  have h2 : (2 : k) ≠ 0 := two_ne_zero_galoisField_sq hp_odd
  have hk : Nat.card k = p ^ (2 * 1) := by rw [GaloisField.card p 2 (by decide), mul_one]
  have hs : Nat.card k = p ^ 2 := GaloisField.card p 2 (by decide)
  obtain ⟨hf, -, -, hmax⟩ := tafazolian_rationalPlaces_pow_add_one hp hp_odd one_pos hk hdvd
  exact exists_admissible_degreeTwo_place_of_isMaximal h2 hf
    (natDegree_X_pow_add_one (Nat.succ_pos (2 * g))) (adjoin_hyperellipticY f)
    (hyperellipticY_sq f) hs hmax hineq

/-- **Proposition 3.8**: fix `g ≥ 4`. For every prime
`p ≡ -1 [ZMOD 2g + 1]`, over `k = 𝔽_{p²}`, there exists a maximal canonical Gorenstein curve
`C'_p ⊂ ℙ^g` whose normalization is `y² = x^{2g+1} + 1`, whose unique singularity `Q'` is a
non-split singularity with branch `P⁻`, and satisfying `g(C'_p) = g`, `p_a(C'_p) = g + 1`,
`#C'_p(𝔽_{p²}) = p² + 2gp + 2`, `gon(C'_p) = 3`, conductor `𝔪_{P⁻}`, and Maroni invariant `0`. -/
theorem proposition_infiniteFamilies {g : ℕ} (hg : 4 ≤ g) {p : ℕ} (hp : p.Prime)
    (hmod : (p : ℤ) ≡ -1 [ZMOD (2 * g + 1 : ℕ)]) :
    let _ : Fact p.Prime := ⟨hp⟩
    let k := GaloisField p 2
    let f : k[X] := Polynomial.X ^ (2 * g + 1) + 1
    let _ : Fact (Odd f.natDegree) := ⟨odd_natDegree_X_pow_add_one g⟩
    let Ctilde := twoChartModel (isFunctionField_hyperellipticFF f) (coordX_ne_zero (k := k))
    Squarefree f ∧
      genus k (HyperellipticFF f) = g ∧
      Nat.card {R : Place k (HyperellipticFF f) | R.degree = 1} = p ^ 2 + 1 + 2 * g * p ∧
      FunctionField.IsMaximal (isFunctionField_hyperellipticFF f) ∧
      ∃ (C' : Scheme.{0}) (_ : C'.Over (Spec (.of k))) (_ : C'.IsCurveOver k)
        (ι : C' ⟶ projectiveSpace k g) (ν : Ctilde ⟶ C')
        (iso : Ctilde ≅ curveNormalization C')
        (eC : C'.functionField ≃ₐ[k] HyperellipticFF f)
        (Q' : CodimensionOnePoint C') (Pconj : Place k (HyperellipticFF f)),
        ι.IsOver (Spec (.of k)) ∧
          IsClosedImmersion ι ∧
          IsFinite ν ∧
          iso.hom ≫ curveNormalizationHom C' = ν ∧
          (∀ hcl : IsClosed ({(Q' : C')} : Set C'),
            IsIso (ν ∣_ (⟨{(Q' : C')}ᶜ, hcl.isOpen_compl⟩ : C'.Opens))) ∧
          IsNonSplitSingularity k C' Q' ∧
          branches k C' Q' = {Pconj.map eC.symm} ∧
          singularLocus k C' = {Q'} ∧
          geometricGenus k C' = g ∧
          arithmeticGenus k C' = g + 1 ∧
          (C' ↘ Spec (.of k)).numberOfRationalPoints k = p ^ 2 + 2 * g * p + 2 ∧
          IsMaximalCurve k C' ∧
          singularGonality k C' = 3 ∧
          (∀ Q : CodimensionOnePoint C', IsGorensteinPoint k C' Q) ∧
          (∀ a : integralClosureLocal k C' Q',
            a ∈ conductorSubmodule k C' Q' ↔ eC a.1 = 0 ∨ 1 ≤ Pconj.ord (eC a.1)) ∧
          let hF := isFunctionField_hyperellipticFF f
          let Kcan : Divisor k (HyperellipticFF f) :=
            ((g : ℤ) - 1) • Divisor.poles hF
              (Units.mk0 (coordX k (HyperellipticFF f)) (coordX_ne_zero (k := k)))
          let Dcan : Divisor k (HyperellipticFF f) := Kcan + WeilDivisor.ofPoint Pconj
          (Place.orderSystem hF).divisorClass Kcan =
              canonicalClass hF (isIntegrallyClosedIn_hyperellipticFF f) ∧
            Divisor.dim Dcan = g + 1 ∧
            maroniInvariant k (riemannRochSpace Dcan) (coordX k (HyperellipticFF f)) = 0 ∧
            ∃ s : Fin (g + 1) → HyperellipticFF f,
              LinearIndependent k s ∧
                Submodule.span k (Set.range s) = riemannRochSpace Dcan ∧
                ν ≫ ι =
                  projMorphismOfTuple hF (coordX_ne_zero (k := k)) transcendental_coordX s 0 := by
  intro _ k f _ Ctilde
  have _ : CharP k p := inferInstance
  have hdvd1 : 2 * g + 1 ∣ p + 1 := dvd_succ_of_zmodEq_neg_one hmod
  have hdvd : 2 * g + 1 ∣ p ^ 1 + 1 := by simpa only [pow_one] using hdvd1
  obtain ⟨_, hp_odd, -⟩ := admissible_ineq_of_ge_four_of_dvd hg hdvd1 hp.two_le
  have h2 : (2 : k) ≠ 0 := two_ne_zero_galoisField_sq hp_odd
  have hk : Nat.card k = p ^ (2 * 1) := by rw [GaloisField.card p 2 (by decide), mul_one]
  have hs : Nat.card k = p ^ 2 := GaloisField.card p 2 (by decide)
  obtain ⟨hf, hgenus, hplaces_raw, hmax⟩ :=
    tafazolian_rationalPlaces_pow_add_one hp hp_odd one_pos hk hdvd
  have hplaces : Nat.card {R : Place k (HyperellipticFF f) | R.degree = 1} =
      p ^ 2 + 1 + 2 * g * p := by
    simpa only [mul_one, pow_one] using hplaces_raw
  obtain ⟨P, _, hx, hy_int, hfin, hα, hβ, hfα, hPr, ht⟩ :=
    exists_admissible_place_tafazolian hg hp hmod
  set α : P.ResidueField := IsLocalRing.residue P.integers ⟨coordX k (HyperellipticFF f), hx⟩
  set β : P.ResidueField := IsLocalRing.residue P.integers ⟨hyperellipticY f, hy_int⟩
  have hdeg : f.natDegree = 2 * g + 1 := natDegree_X_pow_add_one (Nat.succ_pos (2 * g))
  have hodd := odd_of_eq_two_mul_add_one hdeg
  have hgen := adjoin_hyperellipticY f
  have hy := hyperellipticY_sq f
  let _ : Ctilde.Over (Spec (.of k)) := inferInstance
  let C' := coneCurve hfin hα hdeg β hgen hy
  let _ : C'.Over (Spec (.of k)) := inferInstance
  let _ : C'.IsCurveOver k := isCurveOver_coneCurve hfin hα hg hdeg β hgen hy
  let ι := coneCurveι hfin hα hdeg β hgen hy
  let ν := toConeCurve hfin hα hdeg β hgen hy
  let iso := coneSmoothIsoNormalization hfin hα hg hdeg β hgen hy
  let hs0 : coneTuple hfin hα g β (hyperellipticY f) 0 ≠ 0 := by
    rw [coneTuple_zero hfin hα (by omega)]
    exact one_ne_zero
  let hbir := cone_birational_chart0 hfin hα hg β hgen
  let eC := imageCurveFunctionFieldEquiv (isFunctionField_hyperellipticFF f)
    (coordX_ne_zero (k := k)) transcendental_coordX (coneTuple hfin hα g β (hyperellipticY f))
    hs0 hs0 hbir
  let Q' := coneVertex hfin hα hg hdeg β hgen hy P
  let Pconj := conjugatePlace hodd hgen hy P
  have hfin_ν : IsFinite ν :=
    isFinite_toImageCurve (isFunctionField_hyperellipticFF f) (coordX_ne_zero (k := k))
      transcendental_coordX (coneTuple hfin hα g β (hyperellipticY f)) hs0 hs0 hbir
  obtain ⟨hiso_away, hns, hbr, hsing, hgeom, harith, hpts, hmax_imp, hgor, hcond, -, -, -, -,
      hmar⟩ :=
    theorem_cone hfin hα hg hdeg β hgen hy h2 hf hβ hfα hPr ht
  have hfloor : Nat.floor (2 * Real.sqrt (Nat.card k : ℝ)) = 2 * p := by
    rw [hs, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg p),
      show (2 : ℝ) * (p : ℝ) = ((2 * p : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have hmax_C' : IsMaximalCurve k C' := hmax_imp (by rw [hplaces, hfloor, hs]; ring)
  have hpts' : (C' ↘ Spec (.of k)).numberOfRationalPoints k = p ^ 2 + 2 * g * p + 2 := by
    rw [hpts, hplaces]
    ring
  have hgon : singularGonality k C' = 3 :=
    singularGonality_coneCurve hfin hα hg hdeg β hgen hy h2 hf hβ hfα hPr ht
  obtain ⟨hKcan, hDdim, hlin, hspan, -⟩ :=
    coneTuple_canonical_embedding hfin hα hg hdeg β hgen hy h2 hf hβ hfα hPr ht
  refine ⟨hf, hgenus, hplaces, hmax, C', inferInstance, inferInstance, ι, ν, iso, eC, Q', Pconj,
    inferInstance, inferInstance, hfin_ν,
      coneSmoothIsoNormalization_hom_comp hfin hα hg hdeg β hgen hy,
    fun hcl ↦ hiso_away, hns, hbr, hsing, hgeom, harith, hpts', hmax_C', hgon, hgor, hcond,
    hKcan, hDdim, hmar, coneTuple hfin hα g β (hyperellipticY f), hlin, hspan,
    toImageCurve_comp_imageCurveι _ _ _ _ _⟩

/-! ### Section 3: Infinitely Many Primes and Distinct Finite Fields -/

/-- By Dirichlet's theorem on primes in arithmetic progressions, there are infinitely many primes
`p ≡ -1 [ZMOD 2g + 1]` for every `g : ℕ`. -/
theorem infinite_setOf_prime_zmodEq_neg_one (g : ℕ) :
    Set.Infinite {p : ℕ | p.Prime ∧ (p : ℤ) ≡ -1 [ZMOD (2 * g + 1 : ℕ)]} := by
  refine Set.infinite_iff_exists_gt.mpr fun N ↦ ?_
  have hcop : IsCoprime (-1 : ℤ) ((2 * g + 1 : ℕ) : ℤ) := ⟨-1, 0, by ring⟩
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq N (Nat.succ_pos (2 * g)).ne' hcop
  exact ⟨p, ⟨hp_prime, hp_mod⟩, hp_gt⟩

/-- **Proposition 3.8 (infinite families over distinct finite fields)**: for every `g ≥ 4` and every
bound `N : ℕ`, there exists a prime `p > N` with `p ≡ -1 [ZMOD 2g + 1]` and `Nat.card 𝔽_{p²} = p²`
admitting a maximal canonical Gorenstein trigonal curve `C'_p ⊂ ℙ^g` over `𝔽_{p²}`. -/
theorem infiniteFamilies_infinitely_many_fields {g : ℕ} (hg : 4 ≤ g) :
    ∀ N : ℕ, ∃ (p : ℕ) (hp : p.Prime), p > N ∧ (p : ℤ) ≡ -1 [ZMOD (2 * g + 1 : ℕ)] ∧
      let _ : Fact p.Prime := ⟨hp⟩
      let k := GaloisField p 2
      Nat.card k = p ^ 2 ∧
        ∃ (C' : Scheme.{0}) (_ : C'.Over (Spec (.of k))) (_ : C'.IsCurveOver k)
          (ι : C' ⟶ projectiveSpace k g) (Q' : CodimensionOnePoint C'),
          ι.IsOver (Spec (.of k)) ∧
            IsClosedImmersion ι ∧
            IsNonSplitSingularity k C' Q' ∧
            singularLocus k C' = {Q'} ∧
            geometricGenus k C' = g ∧
            arithmeticGenus k C' = g + 1 ∧
            (C' ↘ Spec (.of k)).numberOfRationalPoints k = p ^ 2 + 2 * g * p + 2 ∧
            IsMaximalCurve k C' ∧
            singularGonality k C' = 3 ∧
            (∀ Q : CodimensionOnePoint C', IsGorensteinPoint k C' Q) := by
  intro N
  obtain ⟨p, ⟨hp_prime, hp_mod⟩, hp_gt⟩ :=
    Set.infinite_iff_exists_gt.mp (infinite_setOf_prime_zmodEq_neg_one g) N
  have _ : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨-, -, -, -, C', hOver, hCurve, ι, _, _, _, Q', _, hιOver, hιImm, -, -, -, hns, _,
      hsing, hgeom, harith, hpts, hmax, hgon, hgor, -⟩ :=
    proposition_infiniteFamilies hg hp_prime hp_mod
  exact ⟨p, hp_prime, hp_gt, hp_mod, GaloisField.card p 2 (by decide),
    C', hOver, hCurve, ι, Q', hιOver, hιImm, hns, hsing, hgeom, harith, hpts, hmax, hgon, hgor⟩

/-! ### Section 4: Concrete Non-Vacuity Witness (`g = 4`, `p = 17`) -/

/-- Non-vacuity witness for Proposition 3.8 at `g = 4`, `p = 17` (`9 ∣ 17 + 1`), producing a
maximal canonical Gorenstein trigonal curve `C'_{17} ⊂ ℙ⁴` over `𝔽_{289}` with `427` rational
points (`17² + 8·17 + 2 = 427`). -/
theorem infiniteFamilies_witness_g4_p17 :
    let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    let k := GaloisField 17 2
    let f : k[X] := Polynomial.X ^ (2 * 4 + 1) + 1
    let _ : Fact (Odd f.natDegree) := ⟨odd_natDegree_X_pow_add_one 4⟩
    Nat.card k = 289 ∧
      Nat.card {R : Place k (HyperellipticFF f) | R.degree = 1} = 426 ∧
      ∃ (C' : Scheme.{0}) (_ : C'.Over (Spec (.of k))) (_ : C'.IsCurveOver k)
        (ι : C' ⟶ projectiveSpace k 4) (Q' : CodimensionOnePoint C'),
        ι.IsOver (Spec (.of k)) ∧
          IsClosedImmersion ι ∧
          IsNonSplitSingularity k C' Q' ∧
          singularLocus k C' = {Q'} ∧
          geometricGenus k C' = 4 ∧
          arithmeticGenus k C' = 5 ∧
          (C' ↘ Spec (.of k)).numberOfRationalPoints k = 427 ∧
          IsMaximalCurve k C' ∧
          singularGonality k C' = 3 ∧
          (∀ Q : CodimensionOnePoint C', IsGorensteinPoint k C' Q) := by
  have _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  let k := GaloisField 17 2
  let f : k[X] := Polynomial.X ^ (2 * 4 + 1) + 1
  have _ : Fact (Odd f.natDegree) := ⟨odd_natDegree_X_pow_add_one 4⟩
  have hmod : (17 : ℤ) ≡ -1 [ZMOD (2 * 4 + 1 : ℕ)] :=
    (dvd_succ_iff_zmodEq_neg_one 17 (2 * 4 + 1)).mp (by decide)
  obtain ⟨-, -, hplaces, -, C', hOver, hCurve, ι, _, _, _, Q', _, hιOver, hιImm, -, -, -, hns, _,
      hsing, hgeom, harith, hpts, hmax, hgon, hgor, -⟩ :=
    proposition_infiniteFamilies (g := 4) le_rfl (by decide : Nat.Prime 17) hmod
  have hk : Nat.card k = 289 := by rw [GaloisField.card 17 2 (by decide)]; norm_num
  have hplaces' : Nat.card {R : Place k (HyperellipticFF f) | R.degree = 1} = 426 := by
    rw [hplaces]; norm_num
  have hpts' : (C' ↘ Spec (.of k)).numberOfRationalPoints k = 427 := by
    rw [hpts]; norm_num
  exact ⟨hk, hplaces', C', hOver, hCurve, ι, Q', hιOver, hιImm, hns, hsing, hgeom, harith, hpts',
    hmax, hgon, hgor⟩

end Papers.arxiv_2609_22557
