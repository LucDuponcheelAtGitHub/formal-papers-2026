module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piyush Kumar Jha, R. Thangadurai, "On
   Lehmer's Problem", arXiv:2610.33631, https://arxiv.org/abs/2610.33631. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33631.BlaschkeCyclotomic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Irreducible Reciprocal Polynomial Families Supporting Fixed Residue Classes

This module formalizes Sections 9 and 10 of Piyush Kumar Jha and R. Thangadurai, "On Lehmer's
Problem" (`arXiv:2610.33631v1`), proving irreducibility over $\mathbb{Q}$, non-cyclotomicity,
exact unit-circle and real reciprocal root distributions, sharp Mahler-measure enclosures, and
asymptotic Mahler-measure limits for the single-residue polynomial family $P_{d, A}$ and the
two-residue polynomial family $P_{d, A, B}$, together with infinite inhabitation of the classes
$\mathscr{P}_{m, r}$ and $\mathscr{P}_{m, a, b}$, proved entirely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_33631.eval_neg_one_singleClassFamilyPoly`,
  `Papers.arxiv_2610_33631.no_rootOfUnity_singleClassFamilyPoly`,
  `Papers.arxiv_2610_33631.hasNoCyclotomicFactors_singleClassFamilyPoly`,
  `Papers.arxiv_2610_33631.irreducible_singleClassFamilyPoly`,
  `Papers.arxiv_2610_33631.irreducible_map_rat_singleClassFamilyPoly`,
  `Papers.arxiv_2610_33631.isNonCyclotomic_singleClassFamilyPoly`,
  `Papers.arxiv_2610_33631.singleClassFamilyPoly_mem_classP`,
  `Papers.arxiv_2610_33631.mahlerMeasure_singleClassFamilyPoly_bounds`,
  `Papers.arxiv_2610_33631.tendsto_mahlerMeasure_singleClassFamilyPoly`,
  `Papers.arxiv_2610_33631.sInf_mahlerMeasure_singleClassFamilyPoly`,
  `Papers.arxiv_2610_33631.general_irreducibility`:
  irreducibility, non-cyclotomicity, Mahler-measure bounds $A - 1 < M(P_{d, A}) < A$, limit
  $\lim_{d \to \infty, \, 2 \mid d} M(P_{d, A}) = A - 1$, and infimum $A - 1$.
* `Papers.arxiv_2610_33631.twoClassAuxQuad`, `Papers.arxiv_2610_33631.twoClassAuxQuadRev`,
  `Papers.arxiv_2610_33631.mul_X_sq_sub_one_twoClassFamilyPoly_eq`,
  `Papers.arxiv_2610_33631.exists_roots_twoClassAuxQuad`,
  `Papers.arxiv_2610_33631.strictMonoOn_twoClassBlaschkePhase`:
  the auxiliary quadratics $q(X)$ and $q^*(X)$, sparse identity
  $(X^2 - 1) P_{d, A, B}(X) = X^{2 d} q(X) - q^*(X)$, real root enclosures, and strict
  monotonicity of the Blaschke phase $\Psi(t) = 2 d t + \theta_\alpha(t) - \theta_{\beta^{-1}}(t)$.
* `Papers.arxiv_2610_33631.natDegree_twoClassFamilyPoly`,
  `Papers.arxiv_2610_33631.monic_twoClassFamilyPoly`,
  `Papers.arxiv_2610_33631.isReciprocal_twoClassFamilyPoly`,
  `Papers.arxiv_2610_33631.eval_one_twoClassFamilyPoly`,
  `Papers.arxiv_2610_33631.eval_neg_one_twoClassFamilyPoly`,
  `Papers.arxiv_2610_33631.twoClassFamilyPoly_root_distribution`,
  `Papers.arxiv_2610_33631.no_rootOfUnity_twoClassFamilyPoly`,
  `Papers.arxiv_2610_33631.hasNoCyclotomicFactors_twoClassFamilyPoly`,
  `Papers.arxiv_2610_33631.irreducible_twoClassFamilyPoly`,
  `Papers.arxiv_2610_33631.irreducible_map_rat_twoClassFamilyPoly`,
  `Papers.arxiv_2610_33631.isNonCyclotomic_twoClassFamilyPoly`,
  `Papers.arxiv_2610_33631.twoClassFamilyPoly_mem_classP`,
  `Papers.arxiv_2610_33631.mahlerMeasure_twoClassFamilyPoly_bounds`,
  `Papers.arxiv_2610_33631.twoClassLimitRoot_bounds`,
  `Papers.arxiv_2610_33631.tendsto_mahlerMeasure_twoClassFamilyPoly`,
  `Papers.arxiv_2610_33631.tendsto_mahlerMeasure_twoClassFamilyPoly_even`,
  `Papers.arxiv_2610_33631.support_twoResidueClass_family`:
  root distribution, absence of cyclotomic factors when $\gcd(A - 1, B - 1) \ge 3$,
  irreducibility, Mahler-measure bounds $A - 1 < M(P_{d, A, B}) < A$, and convergence to
  $R_{A, B}$.
* `Papers.arxiv_2610_33631.singleResidueClass_infinite`,
  `Papers.arxiv_2610_33631.singleResidueClass_nonempty`,
  `Papers.arxiv_2610_33631.twoResidueClassDeg_nonempty`,
  `Papers.arxiv_2610_33631.twoResidueClass_infinite`,
  `Papers.arxiv_2610_33631.twoResidueClass_nonempty`:
  infinitude and nonemptiness of $\mathscr{P}_{m, r}$ ($m \ge 2$) and $\mathscr{P}_{m, a, b}$
  ($m \ge 3$) across all integer residue parameters.

## Source correspondence

* `Piyush-Thanga-corrected.tex`, Theorem 1.4 and Section 9 (lines 219–235 and 1998–2069):
  `hasNoCyclotomicFactors_singleClassFamilyPoly`, `irreducible_singleClassFamilyPoly`,
  `mahlerMeasure_singleClassFamilyPoly_bounds`, `tendsto_mahlerMeasure_singleClassFamilyPoly`,
  `sInf_mahlerMeasure_singleClassFamilyPoly`, `general_irreducibility`.
* `Piyush-Thanga-corrected.tex`, Lemma 10.1 (lines 2080–2099):
  `twoClassAuxQuad`, `twoClassAuxQuadRev`, `mul_X_sq_sub_one_twoClassFamilyPoly_eq`.
* `Piyush-Thanga-corrected.tex`, Lemma 10.2 (lines 2101–2112):
  `exists_roots_twoClassAuxQuad`.
* `Piyush-Thanga-corrected.tex`, Proposition 10.1 (lines 2115–2160):
  `strictMonoOn_twoClassBlaschkePhase`, `twoClassFamilyPoly_root_distribution`.
* `Piyush-Thanga-corrected.tex`, Proposition 10.2 (lines 2162–2188):
  `no_rootOfUnity_twoClassFamilyPoly`, `hasNoCyclotomicFactors_twoClassFamilyPoly`.
* `Piyush-Thanga-corrected.tex`, Theorem 1.5 and Section 10 (lines 246–255 and 2190–2261):
  `irreducible_twoClassFamilyPoly`, `mahlerMeasure_twoClassFamilyPoly_bounds`,
  `twoClassLimitRoot_bounds`, `tendsto_mahlerMeasure_twoClassFamilyPoly`,
  `tendsto_mahlerMeasure_twoClassFamilyPoly_even`, `support_twoResidueClass_family`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_33631

open Filter NumberField Polynomial Topology
open scoped IntermediateField

/-! ### Shared helpers: cyclotomic divisibility in `ℚ⟮ζ⟯` and two-off-circle irreducibility -/

private lemma intCast_eval_eq_aeval (P : ℤ[X]) (x : ℤ) :
    ((P.eval x : ℤ) : ℂ) = aeval (x : ℂ) P := by
  have h := Polynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom ℂ) x
  simp only [RingHom.comp_id, eval₂_id, Int.coe_castRingHom] at h
  rwa [aeval_def, algebraMap_int_eq]

private lemma eq_one_of_rootOfUnity_complex_aeval_dvd {ζ : ℂ}
    (hζ : ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) {c : ℤ} (hc : 3 ≤ c) (k : ℕ) (Q : ℤ[X])
    (hdvd : 1 - ζ ^ k = (c : ℂ) * aeval ζ Q) : ζ ^ k = 1 := by
  obtain ⟨n, hn, hpow⟩ := hζ
  have hintQ : IsIntegral ℚ ζ := ⟨X ^ n - 1, monic_X_pow_sub_C 1 hn.ne', by simp [hpow]⟩
  have : FiniteDimensional ℚ ℚ⟮ζ⟯ := IntermediateField.adjoin.finiteDimensional hintQ
  have : NumberField ℚ⟮ζ⟯ := {}
  let zK : ℚ⟮ζ⟯ := IntermediateField.AdjoinSimple.gen ℚ ζ
  have hzK_coe : algebraMap ℚ⟮ζ⟯ ℂ zK = ζ := IntermediateField.AdjoinSimple.algebraMap_gen ℚ ζ
  have hzK_pow : zK ^ n = 1 :=
    (algebraMap ℚ⟮ζ⟯ ℂ).injective (by rw [map_pow, map_one, hzK_coe, hpow])
  have hzK_int : IsIntegral ℤ zK := ⟨X ^ n - 1, monic_X_pow_sub_C 1 hn.ne', by simp [hzK_pow]⟩
  let zInt : 𝓞 ℚ⟮ζ⟯ := ⟨zK, hzK_int⟩
  let αInt : 𝓞 ℚ⟮ζ⟯ := aeval zInt Q
  let φ : 𝓞 ℚ⟮ζ⟯ →+* ℂ := (algebraMap ℚ⟮ζ⟯ ℂ).comp (algebraMap (𝓞 ℚ⟮ζ⟯) ℚ⟮ζ⟯)
  have hφ_zInt : φ zInt = ζ := hzK_coe
  have hφ_αInt : algebraMap ℚ⟮ζ⟯ ℂ (αInt : ℚ⟮ζ⟯) = aeval ζ Q := by
    change φ (Q.eval₂ (algebraMap ℤ (𝓞 ℚ⟮ζ⟯)) zInt) = Q.eval₂ (algebraMap ℤ ℂ) ζ
    rw [Polynomial.hom_eval₂, hφ_zInt]
    congr 1
  have hdvd_K : 1 - zK ^ k = (c : ℚ⟮ζ⟯) * (αInt : ℚ⟮ζ⟯) :=
    (algebraMap ℚ⟮ζ⟯ ℂ).injective
      (by rw [map_sub, map_one, map_pow, hzK_coe, map_mul, map_intCast, hφ_αInt, hdvd])
  have hzK_k_pow : (zK ^ k) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hzK_pow, one_pow]
  have heq_K : zK ^ k = 1 :=
    eq_one_of_rootOfUnity_sub_one_dvd_ringOfIntegers hc ⟨n, hn, hzK_k_pow⟩ ⟨αInt, hdvd_K⟩
  simpa only [map_pow, map_one, hzK_coe] using congrArg (algebraMap ℚ⟮ζ⟯ ℂ) heq_K

private lemma int_mul_eq_one {a b : ℤ} (h : a * b = 1) :
    (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := by
  have ha1 : -1 ≤ a := by
    by_contra! hc
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · nlinarith [show a ≤ -2 by omega, show b ≤ -1 by omega]
    · omega
    · nlinarith [show a ≤ -2 by omega, show 1 ≤ b by omega]
  have ha2 : a ≤ 1 := by
    by_contra! hc
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · nlinarith [show 2 ≤ a by omega, show b ≤ -1 by omega]
    · omega
    · nlinarith [show 2 ≤ a by omega, show 1 ≤ b by omega]
  interval_cases a <;> omega

private lemma norm_eval_zero_prod_X_sub_C (s : Multiset ℂ) :
    ‖((s.map fun a : ℂ ↦ (X - C a : ℂ[X])).prod).eval 0‖ = (s.map (‖·‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih => simp [eval_mul, ih]

private lemma prod_norm_off_unitCircle_eq_one {M : ℤ[X]} (hm : M.Monic)
    (h0 : M.coeff 0 = 1 ∨ M.coeff 0 = -1) :
    (((M.aroots ℂ).filter (fun z : ℂ ↦ ‖z‖ ≠ 1)).map (‖·‖)).prod = 1 := by
  let mC : ℂ[X] := M.map (Int.castRingHom ℂ)
  have hsp := (IsAlgClosed.splits mC).eq_prod_roots
  rw [(hm.map (Int.castRingHom ℂ)).leadingCoeff, map_one, one_mul] at hsp
  have heval0 : ‖mC.eval 0‖ = 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_map, Int.coe_castRingHom]
    rcases h0 with h1 | hneg1
    · simp [h1]
    · simp [hneg1]
  have hprod_all : ((M.aroots ℂ).map (‖·‖)).prod = 1 := by
    change (mC.roots.map (‖·‖)).prod = 1
    rw [← norm_eval_zero_prod_X_sub_C, ← hsp, heval0]
  have hpart := Multiset.filter_add_not (fun z : ℂ ↦ ‖z‖ ≠ 1) (M.aroots ℂ)
  have hprod_split := congrArg (fun s : Multiset ℂ ↦ (s.map (‖·‖)).prod) hpart
  rw [Multiset.map_add, Multiset.prod_add, hprod_all] at hprod_split
  have hon_one : (((M.aroots ℂ).filter (fun z : ℂ ↦ ¬ ‖z‖ ≠ 1)).map (‖·‖)).prod = 1 := by
    refine Multiset.prod_eq_one fun x hx ↦ ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    exact not_not.mp (Multiset.mem_filter.mp hz).2
  rwa [hon_one, mul_one] at hprod_split

private lemma mahlerMeasure_eq_one_of_filter_off_unitCircle_eq_zero {M : ℤ[X]} (hm : M.Monic)
    (hoff : (M.aroots ℂ).filter (fun z : ℂ ↦ ‖z‖ ≠ 1) = 0) :
    (M.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (hm.map (Int.castRingHom ℂ)).leadingCoeff,
    norm_one, one_mul]
  change ((M.aroots ℂ).map (fun a : ℂ ↦ max 1 ‖a‖)).prod = 1
  refine Multiset.prod_eq_one fun x hx ↦ ?_
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
  have hnorm : ‖z‖ = 1 := by
    by_contra hne
    have hmem : z ∈ (M.aroots ℂ).filter (fun w : ℂ ↦ ‖w‖ ≠ 1) :=
      Multiset.mem_filter.mpr ⟨hz, hne⟩
    simp [hoff] at hmem
  rw [hnorm, max_self]

private lemma false_of_monic_factor_two_off_unitCircle {P G₁ H₁ : ℤ[X]} (hm : P.Monic)
    (h0 : P.coeff 0 = 1) (hnc : HasNoCyclotomicFactors P)
    (hcount : ((P.aroots ℂ).countP (fun z : ℂ ↦ ‖z‖ ≠ 1)) = 2)
    (hGH₁ : P = G₁ * H₁) (hG₁_mon : G₁.Monic) (hH₁_mon : H₁.Monic)
    (hG₁_deg : 1 ≤ G₁.natDegree) (hH₁_deg : 1 ≤ H₁.natDegree) : False := by
  have hc0_prod : G₁.coeff 0 * H₁.coeff 0 = 1 := by rw [← mul_coeff_zero, ← hGH₁, h0]
  have hG₁_c0_cases : G₁.coeff 0 = 1 ∨ G₁.coeff 0 = -1 := by
    rcases int_mul_eq_one hc0_prod with ⟨h1, _⟩ | ⟨hneg1, _⟩
    · exact Or.inl h1
    · exact Or.inr hneg1
  have hG₁_c0_ne : G₁.coeff 0 ≠ 0 := by rcases hG₁_c0_cases with h1 | hneg1 <;> omega
  have hH₁_c0_ne : H₁.coeff 0 ≠ 0 := fun h0_H ↦ zero_ne_one (by rw [← hc0_prod, h0_H, mul_zero])
  have hG₁_nc : HasNoCyclotomicFactors G₁ := hasNoCyclotomicFactors_iff.mpr fun n hn hdvd ↦
    hasNoCyclotomicFactors_iff.mp hnc n hn (hdvd.trans ⟨H₁, hGH₁⟩)
  have hH₁_nc : HasNoCyclotomicFactors H₁ := hasNoCyclotomicFactors_iff.mpr fun n hn hdvd ↦
    hasNoCyclotomicFactors_iff.mp hnc n hn (hdvd.trans ⟨G₁, by rw [hGH₁, mul_comm]⟩)
  let S' : Multiset ℂ := (G₁.aroots ℂ).filter (fun z : ℂ ↦ ‖z‖ ≠ 1)
  let T' : Multiset ℂ := (H₁.aroots ℂ).filter (fun z : ℂ ↦ ‖z‖ ≠ 1)
  have hS'_ne : S' ≠ 0 := fun hS0 ↦ by
    have hm1 := mahlerMeasure_eq_one_of_filter_off_unitCircle_eq_zero hG₁_mon hS0
    linarith [one_lt_mahlerMeasure_of_hasNoCyclotomicFactors hG₁_mon hG₁_deg hG₁_c0_ne hG₁_nc]
  have hT'_ne : T' ≠ 0 := fun hT0 ↦ by
    have hm1 := mahlerMeasure_eq_one_of_filter_off_unitCircle_eq_zero hH₁_mon hT0
    linarith [one_lt_mahlerMeasure_of_hasNoCyclotomicFactors hH₁_mon hH₁_deg hH₁_c0_ne hH₁_nc]
  have hS'_pos : 1 ≤ S'.card := Nat.one_le_iff_ne_zero.mpr (Multiset.card_eq_zero.not.mpr hS'_ne)
  have hT'_pos : 1 ≤ T'.card := Nat.one_le_iff_ne_zero.mpr (Multiset.card_eq_zero.not.mpr hT'_ne)
  have hpq_ne : G₁.map (Int.castRingHom ℂ) * H₁.map (Int.castRingHom ℂ) ≠ 0 := by
    rw [← Polynomial.map_mul, ← hGH₁]
    exact (hm.map (Int.castRingHom ℂ)).ne_zero
  have haroots_add : P.aroots ℂ = G₁.aroots ℂ + H₁.aroots ℂ := by
    rw [aroots_def, aroots_def, aroots_def, algebraMap_int_eq, hGH₁, Polynomial.map_mul,
      roots_mul hpq_ne]
  have hST_sum : S'.card + T'.card = 2 := by
    have hcard := congrArg (fun m : Multiset ℂ ↦ (m.filter (fun z : ℂ ↦ ‖z‖ ≠ 1)).card) haroots_add
    rw [Multiset.filter_add, Multiset.card_add, ← Multiset.countP_eq_card_filter, hcount] at hcard
    exact hcard.symm
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp (by omega : S'.card = 1)
  have ha_ne1 : ‖a‖ ≠ 1 := (Multiset.mem_filter.mp (by simp [ha] : a ∈ S')).2
  have hprod := prod_norm_off_unitCircle_eq_one hG₁_mon hG₁_c0_cases
  change (S'.map (‖·‖)).prod = 1 at hprod
  exact ha_ne1 (by simpa [ha] using hprod)

private lemma irreducible_of_two_off_unitCircle_roots {P : ℤ[X]} (hm : P.Monic)
    (hd : 2 ≤ P.natDegree) (h0 : P.coeff 0 = 1) (hnc : HasNoCyclotomicFactors P)
    (hcount : ((P.aroots ℂ).countP (fun z : ℂ ↦ ‖z‖ ≠ 1)) = 2) :
    Irreducible P := by
  have hP_nu : ¬ IsUnit P := fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega
  refine irreducible_iff.mpr ⟨hP_nu, fun G H hGH ↦ ?_⟩
  by_contra hnot_or
  rw [not_or] at hnot_or
  obtain ⟨hG_nu, hH_nu⟩ := hnot_or
  have hlc_prod : G.leadingCoeff * H.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hGH, hm.leadingCoeff]
  have hdeg_pos {Q : ℤ[X]} (hQ_mon : Q.Monic) (hQ_ne1 : Q ≠ 1) : 1 ≤ Q.natDegree := by
    by_contra hlt
    have hdeg0 : Q.natDegree = 0 := by omega
    refine hQ_ne1 ?_
    rw [eq_C_of_natDegree_eq_zero hdeg0, ← hdeg0, ← leadingCoeff, hQ_mon.leadingCoeff, C_1]
  rcases int_mul_eq_one hlc_prod with ⟨hG1, hH1⟩ | ⟨hG1, hH1⟩
  · exact false_of_monic_factor_two_off_unitCircle hm h0 hnc hcount hGH hG1 hH1
      (hdeg_pos hG1 fun h ↦ hG_nu (h ▸ isUnit_one))
      (hdeg_pos hH1 fun h ↦ hH_nu (h ▸ isUnit_one))
  · have hG_mon : (-G).Monic := by rw [Monic, leadingCoeff_neg, hG1, neg_neg]
    have hH_mon : (-H).Monic := by rw [Monic, leadingCoeff_neg, hH1, neg_neg]
    have hneg_unit : IsUnit (-1 : ℤ[X]) := ⟨⟨-1, -1, by norm_num, by norm_num⟩, rfl⟩
    exact false_of_monic_factor_two_off_unitCircle hm h0 hnc hcount (by rw [neg_mul_neg, hGH])
      hG_mon hH_mon
      (hdeg_pos hG_mon fun h ↦ hG_nu (neg_eq_iff_eq_neg.mp h ▸ hneg_unit))
      (hdeg_pos hH_mon fun h ↦ hH_nu (neg_eq_iff_eq_neg.mp h ▸ hneg_unit))

/-! ### Part 1: Single-residue family `P_{d, A}` (Section 9) -/

/-- Evaluation $P_{d, A}(-1) = 2 - A$ for every even integer $d \ge 1$. -/
theorem eval_neg_one_singleClassFamilyPoly {d : ℕ} (hd : 1 ≤ d) (heven : Even d) (A : ℤ) :
    (singleClassFamilyPoly d A).eval (-1) = 2 - A := by
  have heval := congrArg (eval (-1 : ℤ)) (mul_X_sub_one_singleClassFamilyPoly hd A)
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_C] at heval
  rw [heven.neg_one_pow, heven.add_one.neg_one_pow] at heval
  linarith

/-- For even $d \ge 2$ and integer $A \ge 4$, no complex root of $P_{d, A}$ is a root of unity. -/
theorem no_rootOfUnity_singleClassFamilyPoly {d : ℕ} (hd : 2 ≤ d) (heven : Even d)
    {A : ℤ} (hA : 4 ≤ A) :
    ∀ z ∈ (singleClassFamilyPoly d A).aroots ℂ, ∀ n : ℕ, 0 < n → z ^ n ≠ 1 := by
  intro ζ hζ n hn hpow
  have hroot : aeval ζ (singleClassFamilyPoly d A) = 0 := (mem_aroots.mp hζ).2
  have hζ_ne1 : ζ ≠ 1 := by
    rintro rfl
    have heval1 : (((singleClassFamilyPoly d A).eval 1 : ℤ) : ℂ) = 0 := by
      rw [intCast_eval_eq_aeval]; simpa using hroot
    have hint1 : (singleClassFamilyPoly d A).eval 1 = 0 := Int.cast_eq_zero.mp heval1
    rw [eval_one_singleClassFamilyPoly (by omega : 1 ≤ d) A] at hint1
    have hd_sub : (1 : ℤ) ≤ ((d - 1 : ℕ) : ℤ) := by omega
    nlinarith
  have hsparse := congrArg (aeval ζ) (mul_X_sub_one_singleClassFamilyPoly (by omega : 1 ≤ d) A)
  rw [map_mul, hroot, mul_zero] at hsparse
  simp only [map_mul, map_sub, map_add, map_pow, aeval_X, map_one, aeval_C,
    algebraMap_int_eq, Int.coe_castRingHom] at hsparse
  have hrel : 1 - ζ ^ (d + 1) = ((A - 1 : ℤ) : ℂ) * aeval ζ (X ^ d - X : ℤ[X]) := by
    simp only [map_sub, map_pow, aeval_X]
    push_cast
    linear_combination hsparse
  have hpow_d1 : ζ ^ (d + 1) = 1 :=
    eq_one_of_rootOfUnity_complex_aeval_dvd ⟨n, hn, hpow⟩ (by omega : 3 ≤ A - 1) (d + 1)
      (X ^ d - X) hrel
  have hζd_eq : ζ ^ d = ζ := by
    rw [hpow_d1, sub_self] at hrel
    simp only [map_sub, map_pow, aeval_X] at hrel
    have hc_ne : ((A - 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hrel.symm).resolve_left hc_ne)
  have hζ_sq : ζ ^ 2 = 1 := by
    calc
      ζ ^ 2 = ζ ^ d * ζ := by rw [hζd_eq]; ring
      _ = ζ ^ (d + 1) := (pow_succ ζ d).symm
      _ = 1 := hpow_d1
  have hζ_eq_neg1 : ζ = -1 := by
    have hfac : (ζ - 1) * (ζ + 1) = 0 := by linear_combination hζ_sq
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ_ne1))
  rw [hζ_eq_neg1] at hroot
  have heval_neg1 : (((singleClassFamilyPoly d A).eval (-1) : ℤ) : ℂ) = 0 := by
    rw [intCast_eval_eq_aeval]; simpa using hroot
  have hint_neg1 : (singleClassFamilyPoly d A).eval (-1) = 0 := Int.cast_eq_zero.mp heval_neg1
  rw [eval_neg_one_singleClassFamilyPoly (by omega : 1 ≤ d) heven A] at hint_neg1
  omega

/-- For even $d \ge 2$ and integer $A \ge 4$, $P_{d, A}$ has no cyclotomic factors in
$\mathbb{Z}[X]$. -/
theorem hasNoCyclotomicFactors_singleClassFamilyPoly {d : ℕ} (hd : 2 ≤ d) (heven : Even d)
    {A : ℤ} (hA : 4 ≤ A) : HasNoCyclotomicFactors (singleClassFamilyPoly d A) :=
  (hasNoCyclotomicFactors_iff_no_rootOfUnity (monic_singleClassFamilyPoly (by omega) A)).mpr
    (no_rootOfUnity_singleClassFamilyPoly hd heven hA)

/-- For even $d \ge 2$ and integer $A \ge 4$, $P_{d, A}$ is irreducible in $\mathbb{Z}[X]$. -/
theorem irreducible_singleClassFamilyPoly {d : ℕ} (hd : 2 ≤ d) (heven : Even d)
    {A : ℤ} (hA : 4 ≤ A) : Irreducible (singleClassFamilyPoly d A) :=
  irreducible_of_two_off_unitCircle_roots
    (monic_singleClassFamilyPoly (by omega) A)
    (by rw [natDegree_singleClassFamilyPoly (by omega) A]; exact hd)
    (coeff_singleClassFamilyPoly_zero (by omega) A)
    (hasNoCyclotomicFactors_singleClassFamilyPoly hd heven hA)
    (singleClassFamilyPoly_root_distribution hd heven hA).2.2.2.1

/-- For even $d \ge 2$ and integer $A \ge 4$, $P_{d, A}$ is irreducible over $\mathbb{Q}$. -/
theorem irreducible_map_rat_singleClassFamilyPoly {d : ℕ} (hd : 2 ≤ d) (heven : Even d)
    {A : ℤ} (hA : 4 ≤ A) : Irreducible ((singleClassFamilyPoly d A).map (Int.castRingHom ℚ)) :=
  (monic_irreducible_int_iff_irreducible_rat (monic_singleClassFamilyPoly (by omega) A)).mp
    (irreducible_singleClassFamilyPoly hd heven hA)

/-- For even $d \ge 2$ and integer $A \ge 4$, $P_{d, A}$ is non-cyclotomic. -/
theorem isNonCyclotomic_singleClassFamilyPoly {d : ℕ} (hd : 2 ≤ d) (heven : Even d)
    {A : ℤ} (hA : 4 ≤ A) : IsNonCyclotomic (singleClassFamilyPoly d A) :=
  (hasNoCyclotomicFactors_iff_isNonCyclotomic (monic_singleClassFamilyPoly (by omega) A)
    (irreducible_singleClassFamilyPoly hd heven hA)).mp
    (hasNoCyclotomicFactors_singleClassFamilyPoly hd heven hA)

/-- For even $d \ge 2$ and integer $A \ge 4$, $P_{d, A}$ belongs to the class $\mathscr{P}$. -/
theorem singleClassFamilyPoly_mem_classP {d : ℕ} (hd : 2 ≤ d) (heven : Even d)
    {A : ℤ} (hA : 4 ≤ A) : singleClassFamilyPoly d A ∈ classP :=
  mem_classP_iff.mpr ⟨monic_singleClassFamilyPoly (by omega) A,
    irreducible_singleClassFamilyPoly hd heven hA, isReciprocal_singleClassFamilyPoly (by omega) A,
    isNonCyclotomic_singleClassFamilyPoly hd heven hA,
    by rw [natDegree_singleClassFamilyPoly (by omega) A]; exact hd⟩

/-- Strict Mahler-measure enclosure $A - 1 < M(P_{d, A}) < A$ for even $d \ge 2$ and $A \ge 4$. -/
theorem mahlerMeasure_singleClassFamilyPoly_bounds {d : ℕ} (hd : 2 ≤ d) (heven : Even d)
    {A : ℤ} (hA : 4 ≤ A) :
    (A : ℝ) - 1 < ((singleClassFamilyPoly d A).map (Int.castRingHom ℂ)).mahlerMeasure ∧
      ((singleClassFamilyPoly d A).map (Int.castRingHom ℂ)).mahlerMeasure < (A : ℝ) := by
  obtain ⟨ρ, ⟨-, -, hρ_gt, hρ_lt, -, hmahler⟩, -⟩ :=
    (singleClassFamilyPoly_root_distribution hd heven hA).2.2.2.2
  rw [intMahlerMeasure_eq] at hmahler
  exact ⟨by linarith, by linarith⟩

/-- As $k \to \infty$ through even degrees $d = 2 (k + 1)$, the Mahler measure $M(P_{d, A})$
converges to $A - 1$ for every integer $A \ge 4$. -/
theorem tendsto_mahlerMeasure_singleClassFamilyPoly {A : ℤ} (hA : 4 ≤ A) :
    Tendsto (fun k : ℕ ↦
      ((singleClassFamilyPoly (2 * (k + 1)) A).map (Int.castRingHom ℂ)).mahlerMeasure)
      atTop (𝓝 ((A : ℝ) - 1)) := by
  set c : ℝ := (A : ℝ) - 1
  have hc3 : (3 : ℝ) ≤ c := by
    dsimp [c]; have : (4 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    linarith
  have hc_pos : 0 < c := by linarith
  let r : ℕ → ℝ := fun k ↦
    ((singleClassFamilyPoly (2 * (k + 1)) A).map (Int.castRingHom ℂ)).mahlerMeasure
  have hdiff_nonneg (k : ℕ) : 0 ≤ r k - c := by
    have hb := (mahlerMeasure_singleClassFamilyPoly_bounds (d := 2 * (k + 1))
      (by omega) ⟨k + 1, by omega⟩ hA).1
    dsimp [r, c]; linarith
  have hdiff_le (k : ℕ) : r k - c ≤ (c * (c + 1) - 1) / c ^ 2 * (1 / c ^ 2) ^ k := by
    let d : ℕ := 2 * (k + 1)
    have hd2 : 2 ≤ d := by omega
    have heven : Even d := ⟨k + 1, by omega⟩
    obtain ⟨ρ, ⟨-, hρ_root, hρ_gt, hρ_lt, -, hmahler⟩, -⟩ :=
      (singleClassFamilyPoly_root_distribution hd2 heven hA).2.2.2.2
    rw [intMahlerMeasure_eq] at hmahler
    have hρ_eq : ρ = -r k := by dsimp [r, d] at hmahler ⊢; linarith
    have hr_gt_c : c < r k := by dsimp [c] at hρ_lt ⊢; linarith
    have hr_lt_A : r k < c + 1 := by dsimp [c] at hρ_gt ⊢; linarith
    have hsparse := congrArg (aeval ρ) (mul_X_sub_one_singleClassFamilyPoly (by omega : 1 ≤ d) A)
    rw [map_mul, hρ_root, mul_zero] at hsparse
    simp only [map_mul, map_sub, map_add, map_pow, aeval_X, map_one, aeval_C,
      algebraMap_int_eq, Int.coe_castRingHom] at hsparse
    change 0 = ρ ^ (d + 1) + c * ρ ^ d - c * ρ - 1 at hsparse
    rw [hρ_eq, heven.neg_pow, heven.add_one.neg_pow, pow_succ] at hsparse
    have hreq : (r k) ^ d * (r k - c) = c * r k - 1 := by linear_combination hsparse
    have hrd_pos : 0 < (r k) ^ d := pow_pos (by linarith) d
    have hcd_pos : 0 < c ^ d := pow_pos hc_pos d
    have hcd_le : c ^ d ≤ (r k) ^ d := pow_le_pow_left₀ hc_pos.le hr_gt_c.le d
    have hdiv1 : r k - c = (c * r k - 1) / (r k) ^ d :=
      eq_div_of_mul_eq hrd_pos.ne' (by linarith [hreq])
    rw [hdiv1]
    calc
      (c * r k - 1) / (r k) ^ d ≤ (c * (c + 1) - 1) / c ^ d :=
        div_le_div₀ (by nlinarith) (by nlinarith) hcd_pos hcd_le
      _ = (c * (c + 1) - 1) / c ^ 2 * (1 / c ^ 2) ^ k := by
        dsimp [d]; rw [pow_mul, pow_succ', one_div_pow, ← div_div, div_eq_mul_one_div]
  have hq_lt1 : (1 / c ^ 2 : ℝ) < 1 := by rw [div_lt_one (sq_pos_of_pos hc_pos)]; nlinarith
  have htend_zero : Tendsto (fun k : ℕ ↦ r k - c) atTop (𝓝 0) :=
    squeeze_zero hdiff_nonneg hdiff_le (by
      simpa [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_lt1).const_mul
          ((c * (c + 1) - 1) / c ^ 2))
  have heq_fun : r = fun k : ℕ ↦ c + (r k - c) := by funext k; ring
  change Tendsto r atTop (𝓝 c)
  rw [heq_fun]
  simpa [add_zero] using (tendsto_const_nhds (x := c)).add htend_zero

/-- For every integer $A \ge 4$, the infimum of $M(P_{d, A})$ over all even integers $d \ge 2$
equals $A - 1$. -/
theorem sInf_mahlerMeasure_singleClassFamilyPoly {A : ℤ} (hA : 4 ≤ A) :
    sInf {((singleClassFamilyPoly d A).map (Int.castRingHom ℂ)).mahlerMeasure |
      (d : ℕ) (_ : 2 ≤ d) (_ : Even d)} = (A : ℝ) - 1 := by
  let S : Set ℝ := {((singleClassFamilyPoly d A).map (Int.castRingHom ℂ)).mahlerMeasure |
    (d : ℕ) (_ : 2 ≤ d) (_ : Even d)}
  have hlb : ∀ x ∈ S, (A : ℝ) - 1 ≤ x := by
    rintro _ ⟨d, hd, heven, rfl⟩
    exact (mahlerMeasure_singleClassFamilyPoly_bounds hd heven hA).1.le
  refine le_antisymm ?_ (le_csInf ⟨_, 2, le_rfl, even_two, rfl⟩ hlb)
  by_contra! hgt
  obtain ⟨k, hk⟩ := ((tendsto_mahlerMeasure_singleClassFamilyPoly hA).eventually
    (gt_mem_nhds hgt)).exists
  have hmem : ((singleClassFamilyPoly (2 * (k + 1)) A).map (Int.castRingHom ℂ)).mahlerMeasure ∈ S :=
    ⟨2 * (k + 1), by omega, ⟨k + 1, by omega⟩, rfl⟩
  linarith [csInf_le ⟨(A : ℝ) - 1, hlb⟩ hmem]

/-- Complete irreducibility, root-distribution, and Mahler-measure theorem for the single-residue
family $P_{d, A}$ ($d \ge 2$ even, $A \ge 4$). -/
theorem general_irreducibility {d : ℕ} (hd : 2 ≤ d) (heven : Even d) {A : ℤ} (hA : 4 ≤ A) :
    Irreducible ((singleClassFamilyPoly d A).map (Int.castRingHom ℚ)) ∧
      IsNonCyclotomic (singleClassFamilyPoly d A) ∧
      singleClassFamilyPoly d A ∈ classP ∧
      ((singleClassFamilyPoly d A).aroots ℂ).Nodup ∧
      ((singleClassFamilyPoly d A).aroots ℂ).countP (fun z : ℂ ↦ ‖z‖ = 1) = d - 2 ∧
      ((singleClassFamilyPoly d A).aroots ℂ).countP (fun z : ℂ ↦ ‖z‖ ≠ 1) = 2 ∧
      (∃! ρ : ℝ, ρ < -1 ∧ aeval ρ (singleClassFamilyPoly d A) = 0 ∧
        -(A : ℝ) < ρ ∧ ρ < -((A : ℝ) - 1) ∧
        ((singleClassFamilyPoly d A).aroots ℂ).filter (fun z : ℂ ↦ ‖z‖ ≠ 1) =
          {(ρ : ℂ), (ρ⁻¹ : ℂ)} ∧
        intMahlerMeasure (singleClassFamilyPoly d A) = -ρ) ∧
      (A : ℝ) - 1 < ((singleClassFamilyPoly d A).map (Int.castRingHom ℂ)).mahlerMeasure ∧
      ((singleClassFamilyPoly d A).map (Int.castRingHom ℂ)).mahlerMeasure < (A : ℝ) ∧
      Tendsto (fun k : ℕ ↦
        ((singleClassFamilyPoly (2 * (k + 1)) A).map (Int.castRingHom ℂ)).mahlerMeasure)
        atTop (𝓝 ((A : ℝ) - 1)) ∧
      sInf {((singleClassFamilyPoly n A).map (Int.castRingHom ℂ)).mahlerMeasure |
        (n : ℕ) (_ : 2 ≤ n) (_ : Even n)} = (A : ℝ) - 1 := by
  obtain ⟨_, hnodup, hunit, hoff, hρ⟩ := singleClassFamilyPoly_root_distribution hd heven hA
  obtain ⟨hlo, hhi⟩ := mahlerMeasure_singleClassFamilyPoly_bounds hd heven hA
  exact ⟨irreducible_map_rat_singleClassFamilyPoly hd heven hA,
    isNonCyclotomic_singleClassFamilyPoly hd heven hA, singleClassFamilyPoly_mem_classP hd heven hA,
    hnodup, hunit, hoff, hρ, hlo, hhi, tendsto_mahlerMeasure_singleClassFamilyPoly hA,
    sInf_mahlerMeasure_singleClassFamilyPoly hA⟩

/-! ### Part 2: Two-residue family `P_{d, A, B}` (Section 10) -/

/-- The auxiliary quadratic $q(X) = X^2 + A X + (B - 1) \in \mathbb{Z}[X]$ associated to the
two-residue family $P_{d, A, B}$. -/
noncomputable def twoClassAuxQuad (A B : ℤ) : ℤ[X] :=
  X ^ 2 + C A * X + C (B - 1)

/-- Unfolding equation for `twoClassAuxQuad`. -/
theorem twoClassAuxQuad_def (A B : ℤ) : twoClassAuxQuad A B = X ^ 2 + C A * X + C (B - 1) := by
  rfl

/-- The degree-two reversal $q^*(X) = (B - 1) X^2 + A X + 1 \in \mathbb{Z}[X]$ of
`twoClassAuxQuad A B`. -/
noncomputable def twoClassAuxQuadRev (A B : ℤ) : ℤ[X] :=
  C (B - 1) * X ^ 2 + C A * X + 1

/-- Unfolding equation for `twoClassAuxQuadRev`. -/
theorem twoClassAuxQuadRev_def (A B : ℤ) :
    twoClassAuxQuadRev A B = C (B - 1) * X ^ 2 + C A * X + 1 := by
  rfl

/-- Sparse factorization $(X^2 - 1) P_{d, A, B}(X) = X^{2 d} q(X) - q^*(X)$ for $d \ge 1$. -/
theorem mul_X_sq_sub_one_twoClassFamilyPoly_eq {d : ℕ} (hd : 1 ≤ d) (A B : ℤ) :
    (X ^ 2 - 1) * twoClassFamilyPoly d A B =
      X ^ (2 * d) * twoClassAuxQuad A B - twoClassAuxQuadRev A B :=
  mul_X_sq_sub_one_twoClassFamilyPoly hd A B

/-- Constant coefficient $(P_{d, A, B})_0 = 1$ for every $d \ge 1$. -/
theorem coeff_twoClassFamilyPoly_zero {d : ℕ} (hd : 1 ≤ d) (A B : ℤ) :
    (twoClassFamilyPoly d A B).coeff 0 = 1 := by
  rw [twoClassFamilyPoly_def]
  have hd0 : 0 ≠ 2 * d := by omega
  simp only [coeff_add, coeff_X_pow, hd0, ↓reduceIte, coeff_C_mul, finsetSum_coeff, coeff_one,
    zero_add]
  have hodd : ∑ x ∈ Finset.range d, (if 0 = 2 * x + 1 then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  have heven : ∑ x ∈ Finset.Icc 1 (d - 1), (if 0 = 2 * x then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ by
      have := (Finset.mem_Icc.mp hx).1; omega
  rw [hodd, heven, mul_zero, mul_zero, add_zero, zero_add]

/-- Leading coefficient $(P_{d, A, B})_{2 d} = 1$ for every $d \ge 1$. -/
theorem coeff_twoClassFamilyPoly_top {d : ℕ} (hd : 1 ≤ d) (A B : ℤ) :
    (twoClassFamilyPoly d A B).coeff (2 * d) = 1 := by
  rw [twoClassFamilyPoly_def]
  have h1 : (1 : ℤ[X]).coeff (2 * d) = 0 := by
    rw [coeff_one]; exact ite_eq_right_iff.mpr fun h ↦ by omega
  simp only [coeff_add, coeff_X_pow, ↓reduceIte, coeff_C_mul, finsetSum_coeff]
  have hodd : ∑ x ∈ Finset.range d, (if 2 * d = 2 * x + 1 then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  have heven : ∑ x ∈ Finset.Icc 1 (d - 1), (if 2 * d = 2 * x then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ by
      have := (Finset.mem_Icc.mp hx).2; omega
  rw [hodd, heven, h1, mul_zero, mul_zero, add_zero, add_zero, add_zero]

/-- Odd-indexed coefficients $(P_{d, A, B})_{2 j + 1} = A$ for $0 \le j < d$. -/
theorem coeff_twoClassFamilyPoly_odd {d j : ℕ} (hj : j < d) (A B : ℤ) :
    (twoClassFamilyPoly d A B).coeff (2 * j + 1) = A := by
  rw [twoClassFamilyPoly_def]
  have htop : 2 * j + 1 ≠ 2 * d := by omega
  have h1 : (1 : ℤ[X]).coeff (2 * j + 1) = 0 := by
    rw [coeff_one]; exact ite_eq_right_iff.mpr fun h ↦ by omega
  simp only [coeff_add, coeff_X_pow, htop, ↓reduceIte, coeff_C_mul, finsetSum_coeff, zero_add]
  have heven : ∑ x ∈ Finset.Icc 1 (d - 1), (if 2 * j + 1 = 2 * x then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  rw [heven, h1, mul_zero, add_zero, add_zero, Finset.sum_eq_single j]
  · simp
  · exact fun x _ hxj ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr hj))

/-- Interior even-indexed coefficients $(P_{d, A, B})_{2 j} = B$ for $1 \le j \le d - 1$. -/
theorem coeff_twoClassFamilyPoly_even {d j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ d - 1) (A B : ℤ) :
    (twoClassFamilyPoly d A B).coeff (2 * j) = B := by
  rw [twoClassFamilyPoly_def]
  have htop : 2 * j ≠ 2 * d := by omega
  have h1 : (1 : ℤ[X]).coeff (2 * j) = 0 := by
    rw [coeff_one]; exact ite_eq_right_iff.mpr fun h ↦ by omega
  simp only [coeff_add, coeff_X_pow, htop, ↓reduceIte, coeff_C_mul, finsetSum_coeff, zero_add]
  have hodd : ∑ x ∈ Finset.range d, (if 2 * j = 2 * x + 1 then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  rw [hodd, h1, mul_zero, zero_add, add_zero, Finset.sum_eq_single j]
  · simp
  · exact fun x _ hxj ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_Icc.mpr ⟨hj1, hj2⟩))

/-- Coefficients of $P_{d, A, B}$ vanish strictly above degree $2 d$. -/
theorem coeff_twoClassFamilyPoly_of_gt {d k : ℕ} (hk : 2 * d < k) (A B : ℤ) :
    (twoClassFamilyPoly d A B).coeff k = 0 := by
  rw [twoClassFamilyPoly_def]
  have htop : k ≠ 2 * d := by omega
  have h1 : (1 : ℤ[X]).coeff k = 0 := by
    rw [coeff_one]; exact ite_eq_right_iff.mpr fun h ↦ by omega
  simp only [coeff_add, coeff_X_pow, htop, ↓reduceIte, coeff_C_mul, finsetSum_coeff, zero_add]
  have hodd : ∑ x ∈ Finset.range d, (if k = 2 * x + 1 then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ by
      have := Finset.mem_range.mp hx; omega
  have heven : ∑ x ∈ Finset.Icc 1 (d - 1), (if k = 2 * x then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ by
      have := (Finset.mem_Icc.mp hx).2; omega
  rw [hodd, heven, h1, mul_zero, mul_zero, add_zero, add_zero]

/-- Exact degree $\deg P_{d, A, B} = 2 d$ for every $d \ge 1$. -/
theorem natDegree_twoClassFamilyPoly {d : ℕ} (hd : 1 ≤ d) (A B : ℤ) :
    (twoClassFamilyPoly d A B).natDegree = 2 * d :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ coeff_twoClassFamilyPoly_of_gt hk A B)
    (by rw [coeff_twoClassFamilyPoly_top hd A B]; exact one_ne_zero)

/-- $P_{d, A, B}$ is monic for every $d \ge 1$. -/
theorem monic_twoClassFamilyPoly {d : ℕ} (hd : 1 ≤ d) (A B : ℤ) :
    (twoClassFamilyPoly d A B).Monic := by
  rw [Monic, leadingCoeff, natDegree_twoClassFamilyPoly hd A B]
  exact coeff_twoClassFamilyPoly_top hd A B

/-- $P_{d, A, B}$ is reciprocal for every $d \ge 1$. -/
theorem isReciprocal_twoClassFamilyPoly {d : ℕ} (hd : 1 ≤ d) (A B : ℤ) :
    IsReciprocal (twoClassFamilyPoly d A B) := by
  rw [isReciprocal_iff_coeff_symm_interior (monic_twoClassFamilyPoly hd A B)
    (coeff_twoClassFamilyPoly_zero hd A B)]
  intro k hk1 hk2
  rw [natDegree_twoClassFamilyPoly hd A B] at hk2 ⊢
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show 2 * d - (j + j) = 2 * (d - j) by omega, show j + j = 2 * j by omega,
      coeff_twoClassFamilyPoly_even (by omega) (by omega) A B,
      coeff_twoClassFamilyPoly_even (by omega) (by omega) A B]
  · rw [show 2 * d - (2 * j + 1) = 2 * (d - 1 - j) + 1 by omega,
      coeff_twoClassFamilyPoly_odd (by omega) A B, coeff_twoClassFamilyPoly_odd (by omega) A B]

/-- Evaluation $P_{d, A, B}(1) = 2 + d A + (d - 1) B$ for every $d \ge 1$. -/
theorem eval_one_twoClassFamilyPoly {d : ℕ} (hd : 1 ≤ d) (A B : ℤ) :
    (twoClassFamilyPoly d A B).eval 1 = 2 + (d : ℤ) * A + ((d - 1 : ℕ) : ℤ) * B := by
  rw [twoClassFamilyPoly_def, ← coe_evalRingHom]
  simp only [map_add, map_pow, map_mul, map_sum, map_one, coe_evalRingHom, eval_X, eval_C,
    one_pow, Finset.sum_const, Finset.card_range, Nat.card_Icc, nsmul_one]
  rw [show d - 1 + 1 - 1 = d - 1 by omega]; ring

/-- Evaluation $P_{d, A, B}(-1) = 2 - d A + (d - 1) B$ for every $d \ge 1$. -/
theorem eval_neg_one_twoClassFamilyPoly {d : ℕ} (hd : 1 ≤ d) (A B : ℤ) :
    (twoClassFamilyPoly d A B).eval (-1) = 2 - (d : ℤ) * A + ((d - 1 : ℕ) : ℤ) * B := by
  rw [twoClassFamilyPoly_def, ← coe_evalRingHom]
  simp only [map_add, map_pow, map_mul, map_sum, map_one, coe_evalRingHom, eval_X, eval_C]
  have h2d : (-1 : ℤ) ^ (2 * d) = 1 := (even_two_mul d).neg_one_pow
  have hodd : ∑ j ∈ Finset.range d, (-1 : ℤ) ^ (2 * j + 1) = -(d : ℤ) := by
    have hterm (j : ℕ) : (-1 : ℤ) ^ (2 * j + 1) = -1 := ((even_two_mul j).add_one).neg_one_pow
    simp [hterm]
  have heven : ∑ j ∈ Finset.Icc 1 (d - 1), (-1 : ℤ) ^ (2 * j) = ((d - 1 : ℕ) : ℤ) := by
    have hterm (j : ℕ) : (-1 : ℤ) ^ (2 * j) = 1 := (even_two_mul j).neg_one_pow
    simp only [hterm, Finset.sum_const, Nat.card_Icc, nsmul_one]
    rw [show d - 1 + 1 - 1 = d - 1 by omega]
  rw [h2d, hodd, heven]; ring

private lemma twoClassDisc_sqrt_spec {A B : ℤ} (hB : 1 ≤ B) (hAB : B < A) :
    let Δ : ℝ := (A : ℝ) ^ 2 - 4 * ((B : ℝ) - 1)
    0 < Δ ∧ (Real.sqrt Δ) ^ 2 = Δ ∧ (A : ℝ) - 2 < Real.sqrt Δ ∧ Real.sqrt Δ ≤ (A : ℝ) := by
  have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (show 2 ≤ A by omega)
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hAB_real : (B : ℝ) < (A : ℝ) := by exact_mod_cast hAB
  set Δ : ℝ := (A : ℝ) ^ 2 - 4 * ((B : ℝ) - 1)
  have hΔ_gt : ((A : ℝ) - 2) ^ 2 < Δ := by dsimp [Δ]; nlinarith
  have hΔ_pos : 0 < Δ := lt_of_le_of_lt (sq_nonneg _) hΔ_gt
  have hΔ_le : Δ ≤ (A : ℝ) ^ 2 := by dsimp [Δ]; linarith
  have hs_nonneg : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg Δ
  have hs_sq : (Real.sqrt Δ) ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  exact ⟨hΔ_pos, hs_sq, by nlinarith, by nlinarith⟩

private lemma exists_roots_twoClassAuxQuad_vieta {A B : ℤ} (hB : 1 ≤ B) (hAB : B < A) :
    ∃ α β : ℝ,
      (twoClassAuxQuad A B).map (Int.castRingHom ℝ) = (X - C α) * (X - C β) ∧
      α + β = -(A : ℝ) ∧ α * β = (B : ℝ) - 1 ∧
      -1 < α ∧ α ≤ 0 ∧ -(A : ℝ) ≤ β ∧ β < -(A : ℝ) + 1 ∧ |α| < 1 ∧ 1 < |β| := by
  have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (show 2 ≤ A by omega)
  obtain ⟨_, hs_sq, hs_gt, hs_le⟩ := twoClassDisc_sqrt_spec hB hAB
  set s : ℝ := Real.sqrt ((A : ℝ) ^ 2 - 4 * ((B : ℝ) - 1))
  let α : ℝ := (-(A : ℝ) + s) / 2
  let β : ℝ := (-(A : ℝ) - s) / 2
  have hsum : α + β = -(A : ℝ) := by dsimp [α, β]; ring
  have hmul : α * β = (B : ℝ) - 1 := by dsimp [α, β] at hs_sq ⊢; nlinarith
  have hfac : (twoClassAuxQuad A B).map (Int.castRingHom ℝ) = (X - C α) * (X - C β) := by
    rw [twoClassAuxQuad_def]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
      Int.coe_castRingHom, Int.cast_sub, Int.cast_one]
    rw [show (A : ℝ) = -(α + β) by linarith, ← hmul, map_neg, map_add, map_mul]; ring
  have hα_gt : -1 < α := by dsimp [α]; linarith
  have hα_le : α ≤ 0 := by dsimp [α]; linarith
  have hβ_ge : -(A : ℝ) ≤ β := by dsimp [β]; linarith
  have hβ_lt : β < -(A : ℝ) + 1 := by dsimp [β]; linarith
  exact ⟨α, β, hfac, hsum, hmul, hα_gt, hα_le, hβ_ge, hβ_lt,
    abs_lt.mpr ⟨hα_gt, by linarith⟩, by rw [abs_of_neg (by linarith)]; linarith⟩

/-- For integers $A > B \ge 1$, the auxiliary quadratic $q(X) = X^2 + A X + (B - 1)$ splits over
$\mathbb{R}$ with two real roots $\alpha, \beta$ satisfying $-1 < \alpha \le 0$ and
$-A \le \beta < -A + 1$ (so $|\alpha| < 1 < |\beta|$). -/
theorem exists_roots_twoClassAuxQuad {A B : ℤ} (hB : 1 ≤ B) (hAB : B < A) :
    ∃ α β : ℝ,
      (twoClassAuxQuad A B).map (Int.castRingHom ℝ) = (X - C α) * (X - C β) ∧
      -1 < α ∧ α ≤ 0 ∧ -(A : ℝ) ≤ β ∧ β < -(A : ℝ) + 1 ∧ |α| < 1 ∧ 1 < |β| := by
  obtain ⟨α, β, hfac, -, -, h1, h2, h3, h4, h5, h6⟩ := exists_roots_twoClassAuxQuad_vieta hB hAB
  exact ⟨α, β, hfac, h1, h2, h3, h4, h5, h6⟩

private lemma blaschke_deriv_pos_and_upper {α γ : ℝ} (hα : |α| < 1) (hγ : |γ| < 1 / 3) (t : ℝ) :
    0 < (1 - α ^ 2) / (1 - 2 * α * Real.cos t + α ^ 2) ∧
      (1 - γ ^ 2) / (1 - 2 * γ * Real.cos t + γ ^ 2) < 2 := by
  have hγ1 : |γ| < 1 := by linarith
  have hα_num : 0 < 1 - α ^ 2 := by nlinarith [(abs_lt.mp hα).1, (abs_lt.mp hα).2]
  have hα_den : 0 < 1 - 2 * α * Real.cos t + α ^ 2 := by
    have hcos : α * Real.cos t ≤ |α| :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le
        ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg α)).trans_eq (mul_one _)))
    nlinarith [sq_abs α, sq_pos_of_pos (sub_pos.mpr hα)]
  have hγ_den_ge : (1 - |γ|) ^ 2 ≤ 1 - 2 * γ * Real.cos t + γ ^ 2 := by
    have hcos : γ * Real.cos t ≤ |γ| :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le
        ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg γ)).trans_eq (mul_one _)))
    nlinarith [sq_abs γ]
  have h1γ_pos : 0 < 1 - |γ| := sub_pos.mpr hγ1
  have hnum_eq : 1 - γ ^ 2 = (1 - |γ|) * (1 + |γ|) := by nlinarith [sq_abs γ]
  have hle : (1 - γ ^ 2) / (1 - 2 * γ * Real.cos t + γ ^ 2) ≤ (1 + |γ|) / (1 - |γ|) := by
    calc
      (1 - γ ^ 2) / (1 - 2 * γ * Real.cos t + γ ^ 2) ≤
          ((1 - |γ|) * (1 + |γ|)) / (1 - |γ|) ^ 2 := by
        rw [← hnum_eq]
        exact div_le_div_of_nonneg_left (by rw [hnum_eq]; positivity)
          (sq_pos_of_pos h1γ_pos) hγ_den_ge
      _ = (1 + |γ|) / (1 - |γ|) := by rw [sq, mul_div_mul_left _ _ h1γ_pos.ne']
  exact ⟨div_pos hα_num hα_den, hle.trans_lt ((div_lt_iff₀ h1γ_pos).mpr (by linarith))⟩

/-- Strict monotonicity on $[0, 2 \pi]$ of the two-class Blaschke phase
$\Psi(t) = 2 d t + \theta_\alpha(t) - \theta_\gamma(t)$ whenever $d \ge 2$, $|\alpha| < 1$, and
$|\gamma| < 1 / 3$. -/
theorem strictMonoOn_twoClassBlaschkePhase {d : ℕ} (hd : 2 ≤ d) {α γ : ℝ} (hα : |α| < 1)
    (hγ : |γ| < 1 / 3) :
    StrictMonoOn (fun t : ℝ ↦ (2 * (d : ℝ)) * t + blaschkeArg α t - blaschkeArg γ t)
      (Set.Icc 0 (2 * Real.pi)) := by
  have hγ1 : |γ| < 1 := by linarith
  let Ψ : ℝ → ℝ := fun t ↦ (2 * (d : ℝ)) * t + blaschkeArg α t - blaschkeArg γ t
  have hΨ_deriv (t : ℝ) : HasDerivAt Ψ
      ((2 * (d : ℝ)) + (1 - α ^ 2) / (1 - 2 * α * Real.cos t + α ^ 2) -
        (1 - γ ^ 2) / (1 - 2 * γ * Real.cos t + γ ^ 2)) t :=
    ((((hasDerivAt_id t).const_mul (2 * (d : ℝ))).add (hasDerivAt_blaschkeArg hα t)).sub
      (hasDerivAt_blaschkeArg hγ1 t)).congr_deriv (by ring)
  have hΨ_cont : Continuous Ψ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hΨ_deriv t).continuousAt
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (2 * Real.pi)) hΨ_cont.continuousOn fun t _ ↦ ?_
  rw [(hΨ_deriv t).deriv]
  obtain ⟨hpos, hlt2⟩ := blaschke_deriv_pos_and_upper hα hγ t
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

private lemma exists_unitCircle_roots_twoClassFamilyPoly {d : ℕ} (hd : 2 ≤ d)
    {A B : ℤ} (hA : 4 ≤ A) (hB : 1 ≤ B) (hAB : B < A) :
    ∃ U : Finset ℂ, 2 * d - 2 ≤ U.card ∧
      (∀ z ∈ U, ‖z‖ = 1 ∧ aeval z (twoClassFamilyPoly d A B) = 0) := by
  obtain ⟨α, β, -, hvieta_sum, hvieta_mul, -, -, -, hβ_lt, hα_abs, _⟩ :=
    exists_roots_twoClassAuxQuad_vieta hB hAB
  have hA4 : (4 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hβ_lt_neg3 : β < -3 := by linarith
  have hβ_ne0 : β ≠ 0 := by linarith
  set γ : ℝ := β⁻¹
  have hγ_abs_lt_third : |γ| < 1 / 3 := by
    dsimp [γ]
    rw [abs_inv, abs_of_neg (by linarith), ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hγ_abs : |γ| < 1 := by linarith
  let Ψ : ℝ → ℝ := fun t ↦ (2 * (d : ℝ)) * t + blaschkeArg α t - blaschkeArg γ t
  have hΨ_cont : Continuous Ψ :=
    continuous_iff_continuousAt.mpr fun t ↦
      ((((hasDerivAt_id t).const_mul (2 * (d : ℝ))).add (hasDerivAt_blaschkeArg hα_abs t)).sub
        (hasDerivAt_blaschkeArg hγ_abs t)).continuousAt
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
  have hΨ2pi : Ψ (2 * Real.pi) = 2 * Real.pi * (2 * (d : ℝ)) := by
    dsimp [Ψ]; rw [blaschkeArg_two_pi hα_abs, blaschkeArg_two_pi hγ_abs]; ring
  have hexists_t (k : ℕ) (hk : k ∈ Finset.range (2 * d)) :
      ∃ t : ℝ, t ∈ Set.Ico 0 (2 * Real.pi) ∧ Ψ t = 2 * Real.pi * (k : ℝ) := by
    have hk_real : (k : ℝ) < 2 * (d : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
    have hmem : 2 * Real.pi * (k : ℝ) ∈ Set.Icc (Ψ 0) (Ψ (2 * Real.pi)) := by
      rw [hΨ0, hΨ2pi]; exact ⟨by positivity, by nlinarith [Real.pi_pos]⟩
    obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      hΨ_cont.continuousOn hmem
    refine ⟨t, ⟨ht_Icc.1, lt_of_le_of_ne ht_Icc.2 ?_⟩, ht_eq⟩
    rintro rfl; nlinarith [Real.pi_pos, hΨ2pi, ht_eq]
  classical
  let tFun : ℕ → ℝ := fun k ↦
    if hk : k ∈ Finset.range (2 * d) then (hexists_t k hk).choose else 0
  let wFun : ℕ → ℂ := fun k ↦ Complex.exp (Complex.I * (tFun k : ℂ))
  have htFun_spec {k : ℕ} (hk : k ∈ Finset.range (2 * d)) :
      tFun k ∈ Set.Ico 0 (2 * Real.pi) ∧ Ψ (tFun k) = 2 * Real.pi * (k : ℝ) := by
    simp only [tFun, hk, ↓reduceDIte]; exact (hexists_t k hk).choose_spec
  have hw_inj : Set.InjOn wFun (Finset.range (2 * d) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ hweq
    rw [Finset.mem_coe] at hk₁ hk₂
    obtain ⟨ht₁, hΨ₁⟩ := htFun_spec hk₁
    obtain ⟨ht₂, hΨ₂⟩ := htFun_spec hk₂
    have hexp_one : Complex.exp (Complex.I * ((tFun k₁ - tFun k₂ : ℝ) : ℂ)) = 1 := by
      push_cast; rw [mul_sub, Complex.exp_sub]
      exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mpr hweq
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_one
    have hdiff_C : (tFun k₁ - tFun k₂ : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ)) := by
      apply mul_left_cancel₀ Complex.I_ne_zero; push_cast at hm ⊢; linear_combination hm
    have hdiff : tFun k₁ - tFun k₂ = (m : ℝ) * (2 * Real.pi) := by exact_mod_cast hdiff_C
    have hm0 : m = 0 := by
      have hm_lt : (m : ℝ) < 1 := lt_of_mul_lt_mul_right
        (by linarith [ht₁.2, ht₂.1] : (m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi)) (by positivity)
      have hm_gt : (-1 : ℝ) < (m : ℝ) := lt_of_mul_lt_mul_right
        (by linarith [ht₁.1, ht₂.2] : (-1 : ℝ) * (2 * Real.pi) < (m : ℝ) * (2 * Real.pi))
        (by positivity)
      have hm_int_lt : m < 1 := by exact_mod_cast hm_lt
      have hm_int_gt : -1 < m := by exact_mod_cast hm_gt
      omega
    have hteq : tFun k₁ = tFun k₂ := by rw [hm0, Int.cast_zero, zero_mul] at hdiff; linarith
    have hkeq : (k₁ : ℝ) = (k₂ : ℝ) :=
      mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (by rw [← hΨ₁, hteq, hΨ₂])
    exact_mod_cast hkeq
  let W : Finset ℂ := (Finset.range (2 * d)).image wFun
  have hW_card : W.card = 2 * d := by rw [Finset.card_image_of_injOn hw_inj, Finset.card_range]
  have hW_spec (z : ℂ) (hz : z ∈ W) :
      ‖z‖ = 1 ∧ (z ^ 2 - 1) * aeval z (twoClassFamilyPoly d A B) = 0 := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_, hΨk⟩ := htFun_spec hk
    have hnorm : ‖wFun k‖ = 1 := by
      dsimp [wFun]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (tFun k)
    refine ⟨hnorm, ?_⟩
    have hrel_t : (2 * (d : ℝ)) * tFun k + blaschkeArg α (tFun k) =
        blaschkeArg γ (tFun k) + 2 * Real.pi * (k : ℝ) := by dsimp [Ψ] at hΨk; linarith
    have hexp_k : Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) = 1 := by
      have h : Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) =
          (k : ℕ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [h, Complex.exp_nat_mul_two_pi_mul_I]
    have hexp_eq :
        wFun k ^ (2 * d) * Complex.blaschkeFactor (α : ℂ) (wFun k) =
          Complex.blaschkeFactor (γ : ℂ) (wFun k) := by
      calc
        wFun k ^ (2 * d) * Complex.blaschkeFactor (α : ℂ) (wFun k) =
            Complex.exp (((2 * d : ℕ) : ℂ) * (Complex.I * (tFun k : ℂ))) *
              Complex.exp (Complex.I * (blaschkeArg α (tFun k) : ℂ)) := by
          rw [← exp_I_mul_blaschkeArg hα_abs, ← Complex.exp_nat_mul]
        _ = Complex.exp (Complex.I *
              (((2 * (d : ℝ)) * tFun k + blaschkeArg α (tFun k) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        _ = Complex.exp (Complex.I * (blaschkeArg γ (tFun k) : ℂ)) *
              Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) := by
          rw [hrel_t]; push_cast; rw [mul_add, Complex.exp_add]
        _ = Complex.blaschkeFactor (γ : ℂ) (wFun k) := by
          rw [hexp_k, mul_one, exp_I_mul_blaschkeArg hγ_abs]
    have hden_ne {u : ℝ} (hu : |u| < 1) : 1 - (u : ℂ) * wFun k ≠ 0 := fun h0 ↦ by
      have h1 : ‖(u : ℂ) * wFun k‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
      rw [norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs] at h1
      exact hu.ne h1
    rw [blaschkeFactor_ofReal, blaschkeFactor_ofReal, mul_div_assoc',
      div_eq_div_iff (hden_ne hα_abs) (hden_ne hγ_abs)] at hexp_eq
    have hβγ : (β : ℂ) * (γ : ℂ) = 1 := by dsimp [γ]; exact_mod_cast mul_inv_cancel₀ hβ_ne0
    have hsum_C : (A : ℂ) = -((α : ℂ) + (β : ℂ)) := by
      exact_mod_cast (neg_eq_iff_eq_neg.mpr hvieta_sum).symm
    have hmul_C : (B : ℂ) - 1 = (α : ℂ) * (β : ℂ) := by exact_mod_cast hvieta_mul.symm
    have hq_fac : aeval (wFun k) (twoClassAuxQuad A B) =
        (wFun k - (α : ℂ)) * (wFun k - (β : ℂ)) := by
      rw [twoClassAuxQuad_def]
      simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq,
        Int.coe_castRingHom, Int.cast_sub, Int.cast_one]
      rw [hsum_C, hmul_C]; ring
    have hqrev_fac : aeval (wFun k) (twoClassAuxQuadRev A B) =
        (1 - (α : ℂ) * wFun k) * (1 - (β : ℂ) * wFun k) := by
      rw [twoClassAuxQuadRev_def]
      simp only [map_add, map_mul, map_pow, map_one, aeval_X, aeval_C, algebraMap_int_eq,
        Int.coe_castRingHom, Int.cast_sub, Int.cast_one]
      rw [hsum_C, hmul_C]; ring
    have hsparse_eval :=
      congrArg (aeval (wFun k)) (mul_X_sq_sub_one_twoClassFamilyPoly_eq (by omega : 1 ≤ d) A B)
    simp only [map_mul, map_sub, map_pow, aeval_X, map_one] at hsparse_eval
    rw [hsparse_eval, hq_fac, hqrev_fac]
    linear_combination -(β : ℂ) * hexp_eq -
      (wFun k ^ (2 * d) * (wFun k - (α : ℂ)) * wFun k - (1 - (α : ℂ) * wFun k)) * hβγ
  let U : Finset ℂ := (W.erase 1).erase (-1)
  have hU_card : 2 * d - 2 ≤ U.card := by
    have h1 := Finset.pred_card_le_card_erase (s := W) (a := 1)
    have h2 := Finset.pred_card_le_card_erase (s := W.erase 1) (a := -1)
    dsimp [U]; rw [hW_card] at h1; omega
  refine ⟨U, hU_card, fun z hz ↦ ?_⟩
  have hz_ne_neg1 : z ≠ -1 := Finset.ne_of_mem_erase hz
  have hz_mem1 : z ∈ W.erase 1 := Finset.mem_of_mem_erase hz
  have hz_ne1 : z ≠ 1 := Finset.ne_of_mem_erase hz_mem1
  obtain ⟨hnorm, hprod⟩ := hW_spec z (Finset.mem_of_mem_erase hz_mem1)
  have hz2_ne : z ^ 2 - 1 ≠ 0 := by
    rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hz_ne1) fun h ↦ hz_ne_neg1 (eq_neg_of_add_eq_zero_left h)
  exact ⟨hnorm, (mul_eq_zero.mp hprod).resolve_left hz2_ne⟩

private lemma exists_real_neg_root_twoClassFamilyPoly {d : ℕ} (hd : 2 ≤ d)
    {A B : ℤ} (hA : 4 ≤ A) (hB : 1 ≤ B) (hAB : B < A) :
    ∃ ρ : ℝ, -(A : ℝ) < ρ ∧ ρ < -((A : ℝ) - 1) ∧ aeval ρ (twoClassFamilyPoly d A B) = 0 := by
  have hA_real : (4 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hB_real : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hAB_one : (B : ℝ) + 1 ≤ (A : ℝ) := by exact_mod_cast (show B + 1 ≤ A by omega)
  let F : ℝ → ℝ := fun x ↦
    x ^ (2 * d) * (x ^ 2 + (A : ℝ) * x + ((B : ℝ) - 1)) -
      (((B : ℝ) - 1) * x ^ 2 + (A : ℝ) * x + 1)
  have hF_cont : Continuous F := by dsimp [F]; fun_prop
  set t : ℝ := (A : ℝ) - 1
  have ht3 : 3 ≤ t := by dsimp [t]; linarith
  have hF_neg_t : F (-t) < 0 := by
    dsimp [F]
    rw [(even_two_mul d).neg_pow,
      show (-t) ^ 2 + (A : ℝ) * (-t) + ((B : ℝ) - 1) = -((A : ℝ) - (B : ℝ)) by dsimp [t]; ring,
      show (A : ℝ) = t + 1 by dsimp [t]; ring]
    have ht_pow : t ^ 4 ≤ t ^ (2 * d) := pow_le_pow_right₀ (by linarith) (by omega)
    have hmul_ge : 1 * t ^ 4 ≤ ((A : ℝ) - (B : ℝ)) * t ^ (2 * d) :=
      mul_le_mul (by linarith) ht_pow (pow_nonneg (by linarith) 4) (by linarith)
    nlinarith [sq_nonneg (t ^ 2 - 4), (by positivity : 0 ≤ ((B : ℝ) - 1) * (-t) ^ 2)]
  have hF_neg_A : 0 < F (-(A : ℝ)) := by
    dsimp [F]; rw [(even_two_mul d).neg_pow]
    have hA_pow : (A : ℝ) ^ 4 ≤ (A : ℝ) ^ (2 * d) := pow_le_pow_right₀ (by linarith) (by omega)
    have hmul_ge : (A : ℝ) ^ 4 * ((B : ℝ) - 1) ≤ (A : ℝ) ^ (2 * d) * ((B : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hA_pow (by linarith)
    have hA4_ge : (A : ℝ) ^ 2 ≤ (A : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith
  obtain ⟨ρ, hρ_Icc, hFρ⟩ := intermediate_value_Icc' (by dsimp [t]; linarith : -(A : ℝ) ≤ -t)
    hF_cont.continuousOn ⟨hF_neg_t.le, hF_neg_A.le⟩
  have hρ_gt : -(A : ℝ) < ρ := lt_of_le_of_ne hρ_Icc.1 fun h ↦ hF_neg_A.ne' (h ▸ hFρ)
  have hρ_lt : ρ < -t := lt_of_le_of_ne hρ_Icc.2 fun h ↦ hF_neg_t.ne (h ▸ hFρ)
  have hprod_eval :=
    congrArg (aeval ρ) (mul_X_sq_sub_one_twoClassFamilyPoly_eq (by omega : 1 ≤ d) A B)
  rw [twoClassAuxQuad_def, twoClassAuxQuadRev_def] at hprod_eval
  simp only [map_mul, map_sub, map_add, map_pow, aeval_X, map_one, aeval_C,
    algebraMap_int_eq, Int.coe_castRingHom] at hprod_eval
  change (ρ ^ 2 - 1) * aeval ρ (twoClassFamilyPoly d A B) = F ρ at hprod_eval
  rw [hFρ] at hprod_eval
  exact ⟨ρ, hρ_gt, hρ_lt, (mul_eq_zero.mp hprod_eval).resolve_left (by nlinarith [hρ_lt, ht3])⟩

/-- Complete complex root distribution of $P_{d, A, B}$ for integers $d \ge 2$, $A \ge 4$, and
$A > B \ge 1$: $P_{d, A, B}$ is separable over $\mathbb{C}$, has $2 d - 2$ roots on the unit
circle and $2$ roots off the unit circle, and possesses a unique real root $\rho < -1$ (satisfying
$-A < \rho < -(A - 1)$) such that the off-unit-circle roots are precisely $\rho$ and $\rho^{-1}$
and $M(P_{d, A, B}) = -\rho$. -/
theorem twoClassFamilyPoly_root_distribution {d : ℕ} (hd : 2 ≤ d)
    {A B : ℤ} (hA : 4 ≤ A) (hB : 1 ≤ B) (hAB : B < A) :
    ((twoClassFamilyPoly d A B).map (Int.castRingHom ℂ)).Separable ∧
      ((twoClassFamilyPoly d A B).aroots ℂ).Nodup ∧
      ((twoClassFamilyPoly d A B).aroots ℂ).countP (fun z : ℂ ↦ ‖z‖ = 1) = 2 * d - 2 ∧
      ((twoClassFamilyPoly d A B).aroots ℂ).countP (fun z : ℂ ↦ ‖z‖ ≠ 1) = 2 ∧
      ∃! ρ : ℝ, ρ < -1 ∧ aeval ρ (twoClassFamilyPoly d A B) = 0 ∧
        -(A : ℝ) < ρ ∧ ρ < -((A : ℝ) - 1) ∧
        ((twoClassFamilyPoly d A B).aroots ℂ).filter (fun z : ℂ ↦ ‖z‖ ≠ 1) =
          {(ρ : ℂ), (ρ⁻¹ : ℂ)} ∧
        intMahlerMeasure (twoClassFamilyPoly d A B) = -ρ := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hmon : (twoClassFamilyPoly d A B).Monic := monic_twoClassFamilyPoly hd1 A B
  have hdeg : (twoClassFamilyPoly d A B).natDegree = 2 * d :=
    natDegree_twoClassFamilyPoly hd1 A B
  have hrec : IsReciprocal (twoClassFamilyPoly d A B) := isReciprocal_twoClassFamilyPoly hd1 A B
  obtain ⟨U, hU_card_ge, hU_spec⟩ := exists_unitCircle_roots_twoClassFamilyPoly hd hA hB hAB
  obtain ⟨ρ, hρ_gt, hρ_lt, hρ_root⟩ := exists_real_neg_root_twoClassFamilyPoly hd hA hB hAB
  have hA_real : (4 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hρ_lt_neg1 : ρ < -1 := by linarith
  have hρ_ne_zero : ρ ≠ 0 := by linarith
  have hρ_norm : ‖(ρ : ℂ)‖ = -ρ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
  have hρ_norm_gt1 : 1 < ‖(ρ : ℂ)‖ := by rw [hρ_norm]; linarith
  have hρ_inv_norm_lt1 : ‖(ρ : ℂ)⁻¹‖ < 1 := by
    rw [norm_inv, hρ_norm]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hρ_root_C : aeval (ρ : ℂ) (twoClassFamilyPoly d A B) = 0 := by
    simpa [aeval_def, Polynomial.eval₂_hom] using congrArg Complex.ofRealHom hρ_root
  have hρ_inv_root_C : aeval (ρ : ℂ)⁻¹ (twoClassFamilyPoly d A B) = 0 := by
    have hroot_ρ : ((twoClassFamilyPoly d A B).map (Int.castRingHom ℂ)).IsRoot (ρ : ℂ) := by
      rwa [IsRoot.def, eval_map, ← algebraMap_int_eq, ← aeval_def]
    have hroot_inv := (hrec.isRoot_inv_iff (by exact_mod_cast hρ_ne_zero)).mpr hroot_ρ
    rwa [IsRoot.def, eval_map, ← algebraMap_int_eq, ← aeval_def] at hroot_inv
  have hρ_notMem_U : (ρ : ℂ) ∉ U := fun hm ↦ by linarith [(hU_spec _ hm).1, hρ_norm_gt1]
  have hρ_inv_notMem_U : (ρ : ℂ)⁻¹ ∉ U := fun hm ↦ by linarith [(hU_spec _ hm).1, hρ_inv_norm_lt1]
  have hρ_ne_inv : (ρ : ℂ) ≠ (ρ : ℂ)⁻¹ := fun heq ↦ by
    have := congrArg (‖·‖) heq; linarith [hρ_norm_gt1, hρ_inv_norm_lt1]
  let R : Finset ℂ := insert (ρ : ℂ) (insert (ρ : ℂ)⁻¹ U)
  have hR_def : R = insert (ρ : ℂ) (insert (ρ : ℂ)⁻¹ U) := rfl
  have hρ_notMem_ins : (ρ : ℂ) ∉ insert (ρ : ℂ)⁻¹ U := by
    rw [Finset.mem_insert, not_or]; exact ⟨hρ_ne_inv, hρ_notMem_U⟩
  have hR_card_eq : R.card = U.card + 2 := by
    rw [hR_def, Finset.card_insert_of_notMem hρ_notMem_ins,
      Finset.card_insert_of_notMem hρ_inv_notMem_U]
  have hR_sub : ∀ z ∈ R, z ∈ (twoClassFamilyPoly d A B).aroots ℂ := by
    intro z hz
    rw [mem_aroots]; refine ⟨hmon.ne_zero, ?_⟩
    rw [hR_def] at hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hρ_root_C
    · rcases Finset.mem_insert.mp hz' with rfl | hzU
      · exact hρ_inv_root_C
      · exact (hU_spec z hzU).2
  have hR_le : R.val ≤ (twoClassFamilyPoly d A B).aroots ℂ :=
    (Multiset.le_iff_subset R.nodup).mpr fun z hz ↦ hR_sub z hz
  have haroots_card : ((twoClassFamilyPoly d A B).aroots ℂ).card = 2 * d := by
    rw [aroots_def, IsAlgClosed.card_roots_map_eq_natDegree_of_injective _ Int.cast_injective, hdeg]
  have hR_card_le : R.card ≤ 2 * d := haroots_card ▸ Multiset.card_le_card hR_le
  have hU_card : U.card = 2 * d - 2 := by omega
  have hR_card : R.card = 2 * d := by omega
  have haroots_eq : (twoClassFamilyPoly d A B).aroots ℂ = R.val :=
    (Multiset.eq_of_le_of_card_le hR_le (by rw [haroots_card]; exact hR_card.symm.le)).symm
  have hsep : ((twoClassFamilyPoly d A B).map (Int.castRingHom ℂ)).Separable := by
    let pC : ℂ[X] := (twoClassFamilyPoly d A B).map (Int.castRingHom ℂ)
    have hsp := (IsAlgClosed.splits pC).eq_prod_roots
    rw [(hmon.map (Int.castRingHom ℂ)).leadingCoeff, map_one, one_mul] at hsp
    have hpC_roots : pC.roots = R.val := haroots_eq
    rw [hpC_roots] at hsp
    change pC.Separable; rw [hsp]
    exact separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h ↦ h
  have hR_val : R.val = (ρ : ℂ) ::ₘ (ρ : ℂ)⁻¹ ::ₘ U.val := by
    rw [hR_def, Finset.insert_val_of_notMem hρ_notMem_ins,
      Finset.insert_val_of_notMem hρ_inv_notMem_U]
  have hfilter_unit :
      ((twoClassFamilyPoly d A B).aroots ℂ).filter (fun z : ℂ ↦ ‖z‖ = 1) = U.val := by
    rw [haroots_eq, hR_val]
    simp only [Multiset.filter_cons, hρ_norm_gt1.ne', hρ_inv_norm_lt1.ne, ↓reduceIte, zero_add]
    exact Multiset.filter_eq_self.mpr fun z hz ↦ (hU_spec z hz).1
  have hfilter_off :
      ((twoClassFamilyPoly d A B).aroots ℂ).filter (fun z : ℂ ↦ ‖z‖ ≠ 1) =
        {(ρ : ℂ), (ρ : ℂ)⁻¹} := by
    rw [haroots_eq, hR_val]
    simp only [Multiset.filter_cons, ne_eq, hρ_norm_gt1.ne', hρ_inv_norm_lt1.ne,
      not_false_eq_true, ↓reduceIte]
    rw [Multiset.filter_eq_nil.mpr fun z hz ↦ not_not.mpr (hU_spec z hz).1]; rfl
  have hmahler : intMahlerMeasure (twoClassFamilyPoly d A B) = -ρ := by
    rw [intMahlerMeasure_eq, mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
      (hmon.map (Int.castRingHom ℂ)).leadingCoeff, norm_one, one_mul]
    change (((twoClassFamilyPoly d A B).aroots ℂ).map (fun a : ℂ ↦ max 1 ‖a‖)).prod = -ρ
    rw [haroots_eq, hR_val, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.prod_cons, hρ_norm, max_eq_right (by linarith), max_eq_left hρ_inv_norm_lt1.le]
    have hprod_U : (Multiset.map (fun a : ℂ ↦ max 1 ‖a‖) U.val).prod = 1 := by
      refine Multiset.prod_eq_one fun x hx ↦ ?_
      obtain ⟨z, hzU, rfl⟩ := Multiset.mem_map.mp hx
      rw [(hU_spec z hzU).1, max_self]
    rw [hprod_U, one_mul, mul_one]
  refine ⟨hsep, haroots_eq ▸ R.nodup, ?_, ?_, ρ, ?_, ?_⟩
  · rw [Multiset.countP_eq_card_filter, hfilter_unit]; exact hU_card
  · rw [Multiset.countP_eq_card_filter, hfilter_off]; rfl
  · refine ⟨hρ_lt_neg1, hρ_root, hρ_gt, hρ_lt, ?_, hmahler⟩
    simpa [Complex.ofReal_inv] using hfilter_off
  · rintro r ⟨hr_lt_neg1, hr_root, -⟩
    have hr_root_C : aeval (r : ℂ) (twoClassFamilyPoly d A B) = 0 := by
      simpa [aeval_def, Polynomial.eval₂_hom] using congrArg Complex.ofRealHom hr_root
    have hr_mem : (r : ℂ) ∈ R := by
      change (r : ℂ) ∈ R.val; rw [← haroots_eq, mem_aroots]; exact ⟨hmon.ne_zero, hr_root_C⟩
    have hr_norm : 1 < ‖(r : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
    rw [hR_def] at hr_mem
    rcases Finset.mem_insert.mp hr_mem with heq | hr_mem'
    · exact Complex.ofReal_injective heq
    · rcases Finset.mem_insert.mp hr_mem' with heq | hr_U
      · rw [heq] at hr_norm; linarith [hρ_inv_norm_lt1]
      · linarith [(hU_spec _ hr_U).1, hr_norm]

private lemma twoClassFamilyPoly_zero_eq (A B : ℤ) : twoClassFamilyPoly 0 A B = C 2 := by
  ext k
  rcases k with _ | k <;> simp [twoClassFamilyPoly_def, coeff_one]

private lemma mul_one_sub_X_twoClassFamilyPoly_one_one {d : ℕ} (hd : 1 ≤ d) :
    (1 - X) * twoClassFamilyPoly d 1 1 = 1 - X ^ (2 * d + 1) := by
  have hX1_ne : (X + 1 : ℤ[X]) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : ℤ[X] ↦ p.coeff 1) h0; simp [coeff_one] at this
  apply mul_left_cancel₀ hX1_ne
  have hid := mul_X_sq_sub_one_twoClassFamilyPoly hd 1 1
  simp only [sub_self, map_zero, map_one, add_zero, zero_mul, zero_add, one_mul] at hid
  calc
    (X + 1) * ((1 - X) * twoClassFamilyPoly d 1 1) =
        -((X ^ 2 - 1) * twoClassFamilyPoly d 1 1) := by ring
    _ = -(X ^ (2 * d) * (X ^ 2 + X) - (X + 1)) := by rw [hid]
    _ = (X + 1) * (1 - X ^ (2 * d + 1)) := by ring

/-- If $A > B \ge 1$ are integers with $\gcd(A - 1, B - 1) \ge 3$, then no complex root of
$P_{d, A, B}$ is a root of unity. -/
theorem no_rootOfUnity_twoClassFamilyPoly {d : ℕ} {A B : ℤ} (hB : 1 ≤ B) (hAB : B < A)
    (hgcd : 3 ≤ Int.gcd (A - 1) (B - 1)) :
    ∀ z ∈ (twoClassFamilyPoly d A B).aroots ℂ, ∀ n : ℕ, 0 < n → z ^ n ≠ 1 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · intro z hz
    rw [twoClassFamilyPoly_zero_eq, aroots_def, map_C] at hz; simp at hz
  · have hd1 : 1 ≤ d := by omega
    intro ζ hζ n hn hpow
    have hroot : aeval ζ (twoClassFamilyPoly d A B) = 0 := (mem_aroots.mp hζ).2
    have hζ_ne1 : ζ ≠ 1 := by
      rintro rfl
      have heval1 : (((twoClassFamilyPoly d A B).eval 1 : ℤ) : ℂ) = 0 := by
        rw [intCast_eval_eq_aeval]; simpa using hroot
      have hint1 : (twoClassFamilyPoly d A B).eval 1 = 0 := Int.cast_eq_zero.mp heval1
      rw [eval_one_twoClassFamilyPoly hd1 A B] at hint1
      nlinarith [show (1 : ℤ) ≤ (d : ℤ) by omega, (by positivity : (0 : ℤ) ≤ ((d - 1 : ℕ) : ℤ))]
    set g : ℤ := (Int.gcd (A - 1) (B - 1) : ℤ)
    have hg3 : 3 ≤ g := by dsimp [g]; omega
    obtain ⟨u, hu⟩ : g ∣ A - 1 := Int.gcd_dvd_left (A - 1) (B - 1)
    obtain ⟨v, hv⟩ : g ∣ B - 1 := Int.gcd_dvd_right (A - 1) (B - 1)
    let R : ℤ[X] := C u * (∑ j ∈ Finset.range d, X ^ (2 * j + 1)) +
      C v * (∑ j ∈ Finset.Icc 1 (d - 1), X ^ (2 * j))
    have hdiff_poly : twoClassFamilyPoly d A B - twoClassFamilyPoly d 1 1 = C g * R := by
      rw [twoClassFamilyPoly_def, twoClassFamilyPoly_def]; dsimp [R]
      have hCA : C A - C 1 = C g * C u := by rw [← map_sub, hu, map_mul]
      have hCB : C B - C 1 = C g * C v := by rw [← map_sub, hv, map_mul]
      linear_combination (∑ j ∈ Finset.range d, X ^ (2 * j + 1)) * hCA +
        (∑ j ∈ Finset.Icc 1 (d - 1), X ^ (2 * j)) * hCB
    have hmul_id : 1 - X ^ (2 * d + 1) =
        (1 - X) * twoClassFamilyPoly d A B + C g * (-(1 - X) * R) := by
      rw [← mul_one_sub_X_twoClassFamilyPoly_one_one hd1]
      linear_combination -(1 - X) * hdiff_poly
    have hrel_ζ : 1 - ζ ^ (2 * d + 1) = (g : ℂ) * aeval ζ (-(1 - X) * R) := by
      have heval := congrArg (aeval ζ) hmul_id
      rw [map_sub, map_one, map_pow, aeval_X, map_add, map_mul, hroot, mul_zero, zero_add,
        map_mul, aeval_C, algebraMap_int_eq, Int.coe_castRingHom] at heval
      exact heval
    have hpow_2d1 : ζ ^ (2 * d + 1) = 1 :=
      eq_one_of_rootOfUnity_complex_aeval_dvd ⟨n, hn, hpow⟩ hg3 (2 * d + 1) (-(1 - X) * R) hrel_ζ
    have hζ_norm : ‖ζ‖ = 1 := by
      have hnorm_pow : ‖ζ‖ ^ n = 1 := by rw [← norm_pow, hpow, norm_one]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [pow_lt_one₀ (norm_nonneg ζ) hlt hn.ne']
      · linarith [one_lt_pow₀ hgt hn.ne']
    have hsparse := congrArg (aeval ζ) (mul_X_sq_sub_one_twoClassFamilyPoly_eq hd1 A B)
    rw [map_mul, hroot, mul_zero, twoClassAuxQuad_def, twoClassAuxQuadRev_def] at hsparse
    simp only [map_sub, map_add, map_mul, map_pow, map_one, aeval_X, aeval_C,
      algebraMap_int_eq, Int.coe_castRingHom] at hsparse
    have hqq : (ζ ^ 2 + (A : ℂ) * ζ + ((B : ℂ) - 1)) -
        ζ * (((B : ℂ) - 1) * ζ ^ 2 + (A : ℂ) * ζ + 1) = 0 := by
      have hmul_ζ := congrArg (ζ * ·) hsparse.symm
      have hz2d : ζ * ζ ^ (2 * d) = 1 := by rw [mul_comm, ← pow_succ, hpow_2d1]
      rw [mul_zero, mul_sub, ← mul_assoc, hz2d, one_mul] at hmul_ζ
      exact hmul_ζ
    have hquad_zero :
        -(ζ - 1) * (((B : ℂ) - 1) * ζ ^ 2 + ((A : ℂ) + (B : ℂ) - 2) * ζ + ((B : ℂ) - 1)) = 0 := by
      linear_combination hqq
    have hquad :=
      (mul_eq_zero.mp hquad_zero).resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr hζ_ne1))
    have heq_mid : (((A + B - 2 : ℤ) : ℂ)) * ζ = -(((B - 1 : ℤ) : ℂ) * (ζ ^ 2 + 1)) := by
      push_cast; linear_combination hquad
    have hnorm_eq := congrArg (‖·‖) heq_mid
    rw [norm_mul, hζ_norm, mul_one, norm_neg, norm_mul, Complex.norm_intCast,
      Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast (show 0 ≤ A + B - 2 by omega)),
      abs_of_nonneg (by exact_mod_cast (show 0 ≤ B - 1 by omega))] at hnorm_eq
    have htri : ‖ζ ^ 2 + 1‖ ≤ 2 :=
      (norm_add_le _ _).trans_eq (by rw [norm_pow, hζ_norm, norm_one]; norm_num)
    have hle_rhs : ((B - 1 : ℤ) : ℝ) * ‖ζ ^ 2 + 1‖ ≤ 2 * ((B - 1 : ℤ) : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ ((B - 1 : ℤ) : ℝ) by exact_mod_cast (show 0 ≤ B - 1 by omega)]
    have hcontra : ((A + B - 2 : ℤ) : ℝ) ≤ 2 * ((B - 1 : ℤ) : ℝ) := by linarith
    push_cast at hcontra
    linarith [show (B : ℝ) < (A : ℝ) by exact_mod_cast hAB]

/-- If $A > B \ge 1$ are integers with $\gcd(A - 1, B - 1) \ge 3$, then $P_{d, A, B}$ has no
cyclotomic factors in $\mathbb{Z}[X]$. -/
theorem hasNoCyclotomicFactors_twoClassFamilyPoly {d : ℕ} {A B : ℤ} (hB : 1 ≤ B) (hAB : B < A)
    (hgcd : 3 ≤ Int.gcd (A - 1) (B - 1)) :
    HasNoCyclotomicFactors (twoClassFamilyPoly d A B) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [hasNoCyclotomicFactors_iff]
    intro n hn hdvd
    rw [twoClassFamilyPoly_zero_eq] at hdvd
    have hdeg_le := natDegree_le_of_dvd hdvd (by simp)
    rw [natDegree_C, Polynomial.natDegree_cyclotomic] at hdeg_le
    have hpos := Nat.totient_pos.mpr hn
    omega
  · exact (hasNoCyclotomicFactors_iff_no_rootOfUnity (monic_twoClassFamilyPoly (by omega) A B)).mpr
      (no_rootOfUnity_twoClassFamilyPoly hB hAB hgcd)

/-- For integers $d \ge 2$, $A \ge 4$, and $A > B \ge 1$ with $\gcd(A - 1, B - 1) \ge 3$,
$P_{d, A, B}$ is irreducible in $\mathbb{Z}[X]$. -/
theorem irreducible_twoClassFamilyPoly {d : ℕ} (hd : 2 ≤ d) {A B : ℤ} (hA : 4 ≤ A)
    (hB : 1 ≤ B) (hAB : B < A) (hgcd : 3 ≤ Int.gcd (A - 1) (B - 1)) :
    Irreducible (twoClassFamilyPoly d A B) :=
  irreducible_of_two_off_unitCircle_roots (monic_twoClassFamilyPoly (by omega) A B)
    (by rw [natDegree_twoClassFamilyPoly (by omega) A B]; omega)
    (coeff_twoClassFamilyPoly_zero (by omega) A B)
    (hasNoCyclotomicFactors_twoClassFamilyPoly hB hAB hgcd)
    (twoClassFamilyPoly_root_distribution hd hA hB hAB).2.2.2.1

/-- For integers $d \ge 2$, $A \ge 4$, and $A > B \ge 1$ with $\gcd(A - 1, B - 1) \ge 3$,
$P_{d, A, B}$ is irreducible over $\mathbb{Q}$. -/
theorem irreducible_map_rat_twoClassFamilyPoly {d : ℕ} (hd : 2 ≤ d) {A B : ℤ} (hA : 4 ≤ A)
    (hB : 1 ≤ B) (hAB : B < A) (hgcd : 3 ≤ Int.gcd (A - 1) (B - 1)) :
    Irreducible ((twoClassFamilyPoly d A B).map (Int.castRingHom ℚ)) :=
  (monic_irreducible_int_iff_irreducible_rat (monic_twoClassFamilyPoly (by omega) A B)).mp
    (irreducible_twoClassFamilyPoly hd hA hB hAB hgcd)

/-- For integers $d \ge 2$, $A \ge 4$, and $A > B \ge 1$ with $\gcd(A - 1, B - 1) \ge 3$,
$P_{d, A, B}$ is non-cyclotomic. -/
theorem isNonCyclotomic_twoClassFamilyPoly {d : ℕ} (hd : 2 ≤ d) {A B : ℤ} (hA : 4 ≤ A)
    (hB : 1 ≤ B) (hAB : B < A) (hgcd : 3 ≤ Int.gcd (A - 1) (B - 1)) :
    IsNonCyclotomic (twoClassFamilyPoly d A B) :=
  (hasNoCyclotomicFactors_iff_isNonCyclotomic (monic_twoClassFamilyPoly (by omega) A B)
    (irreducible_twoClassFamilyPoly hd hA hB hAB hgcd)).mp
    (hasNoCyclotomicFactors_twoClassFamilyPoly hB hAB hgcd)

/-- For integers $d \ge 2$, $A \ge 4$, and $A > B \ge 1$ with $\gcd(A - 1, B - 1) \ge 3$,
$P_{d, A, B}$ belongs to the class $\mathscr{P}$. -/
theorem twoClassFamilyPoly_mem_classP {d : ℕ} (hd : 2 ≤ d) {A B : ℤ} (hA : 4 ≤ A)
    (hB : 1 ≤ B) (hAB : B < A) (hgcd : 3 ≤ Int.gcd (A - 1) (B - 1)) :
    twoClassFamilyPoly d A B ∈ classP :=
  mem_classP_iff.mpr ⟨monic_twoClassFamilyPoly (by omega) A B,
    irreducible_twoClassFamilyPoly hd hA hB hAB hgcd,
    isReciprocal_twoClassFamilyPoly (by omega) A B,
    isNonCyclotomic_twoClassFamilyPoly hd hA hB hAB hgcd,
    by rw [natDegree_twoClassFamilyPoly (by omega) A B]; omega⟩

/-- Strict Mahler-measure enclosure $A - 1 < M(P_{d, A, B}) < A$ for $d \ge 2$, $A \ge 4$, and
$A > B \ge 1$. -/
theorem mahlerMeasure_twoClassFamilyPoly_bounds {d : ℕ} (hd : 2 ≤ d) {A B : ℤ} (hA : 4 ≤ A)
    (hB : 1 ≤ B) (hAB : B < A) :
    (A : ℝ) - 1 < ((twoClassFamilyPoly d A B).map (Int.castRingHom ℂ)).mahlerMeasure ∧
      ((twoClassFamilyPoly d A B).map (Int.castRingHom ℂ)).mahlerMeasure < (A : ℝ) := by
  obtain ⟨ρ, ⟨-, -, hρ_gt, hρ_lt, -, hmahler⟩, -⟩ :=
    (twoClassFamilyPoly_root_distribution hd hA hB hAB).2.2.2.2
  rw [intMahlerMeasure_eq] at hmahler
  exact ⟨by linarith, by linarith⟩

/-- For integers $A > B \ge 1$, the limiting Mahler measure $R_{A, B}$ satisfies
$A - 1 < R_{A, B} \le A$. -/
theorem twoClassLimitRoot_bounds {A B : ℤ} (hB : 1 ≤ B) (hAB : B < A) :
    (A : ℝ) - 1 < twoClassLimitRoot A B ∧ twoClassLimitRoot A B ≤ (A : ℝ) := by
  obtain ⟨_, _, hs_gt, hs_le⟩ := twoClassDisc_sqrt_spec hB hAB
  rw [twoClassLimitRoot_def]; exact ⟨by linarith, by linarith⟩

/-- As $d \to \infty$, the Mahler measure $M(P_{d, A, B})$ converges to
$R_{A, B} = \frac{A + \sqrt{A^2 - 4(B - 1)}}{2}$ whenever $A \ge 4$ and $A > B \ge 1$. -/
theorem tendsto_mahlerMeasure_twoClassFamilyPoly {A B : ℤ} (hA : 4 ≤ A) (hB : 1 ≤ B)
    (hAB : B < A) :
    Tendsto (fun d : ℕ ↦ ((twoClassFamilyPoly d A B).map (Int.castRingHom ℂ)).mahlerMeasure)
      atTop (𝓝 (twoClassLimitRoot A B)) := by
  have hA4 : (4 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  obtain ⟨_, hs_sq, hs_gt, _⟩ := twoClassDisc_sqrt_spec hB hAB
  set s : ℝ := Real.sqrt ((A : ℝ) ^ 2 - 4 * ((B : ℝ) - 1))
  let R : ℝ := twoClassLimitRoot A B
  let R' : ℝ := ((A : ℝ) - s) / 2
  have hR_def : R = ((A : ℝ) + s) / 2 := twoClassLimitRoot_def A B
  have hR'_lt1 : R' < 1 := by dsimp [R']; linarith
  have hquad_fac (x : ℝ) : x ^ 2 - (A : ℝ) * x + ((B : ℝ) - 1) = (x - R) * (x - R') := by
    rw [hR_def]; dsimp [R'] at hs_sq ⊢; nlinarith
  let r : ℕ → ℝ := fun d ↦ ((twoClassFamilyPoly d A B).map (Int.castRingHom ℂ)).mahlerMeasure
  let M_const : ℝ := ((B : ℝ) - 1) * (A : ℝ) ^ 2 + (A : ℝ) ^ 2 + 1
  have hdist_le : ∀ᶠ d : ℕ in atTop, dist (r d) R ≤ (M_const / 2) * (1 / 9 : ℝ) ^ d := by
    refine Filter.eventually_atTop.mpr ⟨2, fun d hd ↦ ?_⟩
    rw [Real.dist_eq]
    obtain ⟨ρ, ⟨-, hρ_root, hρ_gt, hρ_lt, -, hmahler⟩, -⟩ :=
      (twoClassFamilyPoly_root_distribution hd hA hB hAB).2.2.2.2
    rw [intMahlerMeasure_eq] at hmahler
    have hρ_eq : ρ = -r d := by dsimp [r] at hmahler ⊢; linarith
    have hr_gt3 : 3 < r d := by linarith
    have hr_lt : r d < (A : ℝ) := by linarith
    have hsparse :=
      congrArg (aeval ρ) (mul_X_sq_sub_one_twoClassFamilyPoly_eq (by omega : 1 ≤ d) A B)
    rw [map_mul, hρ_root, mul_zero, twoClassAuxQuad_def, twoClassAuxQuadRev_def] at hsparse
    simp only [map_sub, map_add, map_mul, map_pow, map_one, aeval_X, aeval_C,
      algebraMap_int_eq, Int.coe_castRingHom] at hsparse
    rw [hρ_eq, (even_two_mul d).neg_pow] at hsparse
    have hreq : (r d) ^ (2 * d) * ((r d - R) * (r d - R')) =
        ((B : ℝ) - 1) * (r d) ^ 2 - (A : ℝ) * r d + 1 := by
      rw [← hquad_fac (r d)]; linear_combination -hsparse
    have hpow_ge : (9 : ℝ) ^ d ≤ (r d) ^ (2 * d) := by
      rw [show (9 : ℝ) ^ d = (3 : ℝ) ^ (2 * d) by rw [pow_mul]; norm_num]
      exact pow_le_pow_left₀ (by norm_num) hr_gt3.le (2 * d)
    have hrhs_abs : |((B : ℝ) - 1) * (r d) ^ 2 - (A : ℝ) * r d + 1| ≤ M_const := by
      dsimp [M_const]
      have hmul_le : ((B : ℝ) - 1) * (r d) ^ 2 ≤ ((B : ℝ) - 1) * (A : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      rw [abs_le]; constructor <;> nlinarith
    have hr_pos : 0 < r d := by linarith
    have hrR'_pos : 0 < r d - R' := by linarith
    have hlhs_ge : 2 * (9 : ℝ) ^ d * |r d - R| ≤
        |((B : ℝ) - 1) * (r d) ^ 2 - (A : ℝ) * r d + 1| := by
      rw [← hreq, abs_mul, abs_mul, abs_of_pos (pow_pos hr_pos (2 * d)), abs_of_pos hrR'_pos]
      have h1 : 2 * (9 : ℝ) ^ d ≤ (r d) ^ (2 * d) * (r d - R') := by
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 9) d]
      linarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (r d - R))]
    have hle_div : |r d - R| ≤ M_const / (2 * (9 : ℝ) ^ d) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    rwa [show M_const / (2 * (9 : ℝ) ^ d) = (M_const / 2) * (1 / 9 : ℝ) ^ d by
      rw [one_div, inv_pow]; ring] at hle_div
  change Tendsto r atTop (𝓝 R)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) hdist_le ?_
  simpa [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 9 : ℝ) < 1)).const_mul (M_const / 2)

/-- Even-subsequence specialization $\lim_{k \to \infty} M(P_{2(k + 1), A, B}) = R_{A, B}$ for
$A \ge 4$ and $A > B \ge 1$. -/
theorem tendsto_mahlerMeasure_twoClassFamilyPoly_even {A B : ℤ} (hA : 4 ≤ A) (hB : 1 ≤ B)
    (hAB : B < A) :
    Tendsto (fun k : ℕ ↦
      ((twoClassFamilyPoly (2 * (k + 1)) A B).map (Int.castRingHom ℂ)).mahlerMeasure)
      atTop (𝓝 (twoClassLimitRoot A B)) :=
  (tendsto_mahlerMeasure_twoClassFamilyPoly hA hB hAB).comp
    (Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr ⟨N, fun _ hk ↦ by omega⟩)

/-- Complete irreducibility, root-distribution, and Mahler-measure theorem for the two-residue
family $P_{d, A, B}$ ($d \ge 2$ even, $A \ge 4$, $A > B \ge 1$, $\gcd(A - 1, B - 1) \ge 3$). -/
theorem support_twoResidueClass_family {d : ℕ} (hd : 2 ≤ d) (heven : Even d)
    {A B : ℤ} (hA : 4 ≤ A) (hB : 1 ≤ B) (hAB : B < A)
    (hgcd : 3 ≤ Int.gcd (A - 1) (B - 1)) :
    Irreducible ((twoClassFamilyPoly d A B).map (Int.castRingHom ℚ)) ∧
      IsNonCyclotomic (twoClassFamilyPoly d A B) ∧
      twoClassFamilyPoly d A B ∈ classP ∧
      ((twoClassFamilyPoly d A B).aroots ℂ).Nodup ∧
      ((twoClassFamilyPoly d A B).aroots ℂ).countP (fun z : ℂ ↦ ‖z‖ = 1) = 2 * d - 2 ∧
      ((twoClassFamilyPoly d A B).aroots ℂ).countP (fun z : ℂ ↦ ‖z‖ ≠ 1) = 2 ∧
      (∃! ρ : ℝ, ρ < -1 ∧ aeval ρ (twoClassFamilyPoly d A B) = 0 ∧
        -(A : ℝ) < ρ ∧ ρ < -((A : ℝ) - 1) ∧
        ((twoClassFamilyPoly d A B).aroots ℂ).filter (fun z : ℂ ↦ ‖z‖ ≠ 1) =
          {(ρ : ℂ), (ρ⁻¹ : ℂ)} ∧
        intMahlerMeasure (twoClassFamilyPoly d A B) = -ρ) ∧
      (A : ℝ) - 1 < ((twoClassFamilyPoly d A B).map (Int.castRingHom ℂ)).mahlerMeasure ∧
      ((twoClassFamilyPoly d A B).map (Int.castRingHom ℂ)).mahlerMeasure < (A : ℝ) ∧
      Tendsto (fun k : ℕ ↦
        ((twoClassFamilyPoly (2 * (k + 1)) A B).map (Int.castRingHom ℂ)).mahlerMeasure)
        atTop (𝓝 (twoClassLimitRoot A B)) ∧
      (A : ℝ) - 1 < twoClassLimitRoot A B ∧
      twoClassLimitRoot A B ≤ (A : ℝ) ∧
      twoClassLimitRoot A 1 = (A : ℝ) := by
  obtain ⟨m, rfl⟩ := heven
  obtain ⟨_, hnodup, hunit, hoff, hρ⟩ := twoClassFamilyPoly_root_distribution hd hA hB hAB
  obtain ⟨hlo, hhi⟩ := mahlerMeasure_twoClassFamilyPoly_bounds hd hA hB hAB
  obtain ⟨hR_lo, hR_hi⟩ := twoClassLimitRoot_bounds hB hAB
  exact ⟨irreducible_map_rat_twoClassFamilyPoly hd hA hB hAB hgcd,
    isNonCyclotomic_twoClassFamilyPoly hd hA hB hAB hgcd,
    twoClassFamilyPoly_mem_classP hd hA hB hAB hgcd, hnodup, hunit, hoff, hρ, hlo, hhi,
    tendsto_mahlerMeasure_twoClassFamilyPoly_even hA hB hAB,
    hR_lo, hR_hi, twoClassLimitRoot_one_right (by omega)⟩

/-! ### Part 3: Infinitude and nonemptiness of `\mathscr{P}_{m, r}` and `\mathscr{P}_{m, a, b}` -/

/-- For every modulus $m \ge 2$ and residue $r \in \mathbb{Z}$, the single-residue class
$\mathscr{P}_{m, r}$ is infinite. -/
theorem singleResidueClass_infinite {m : ℕ} (hm : 2 ≤ m) (r : ℤ) :
    (singleResidueClass m r).Infinite := by
  set A : ℤ := r % (m : ℤ) + 4 * (m : ℤ)
  have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
  have hrem_nonneg : 0 ≤ r % (m : ℤ) := Int.emod_nonneg r hm_pos.ne'
  have hA4 : 4 ≤ A := by dsimp [A]; omega
  have hA_mod : A ≡ r [ZMOD (m : ℤ)] :=
    (Int.modEq_iff_dvd.mpr ⟨-4, by dsimp [A]; ring⟩).trans (Int.mod_modEq r m)
  let f : ℕ → ℤ[X] := fun k ↦ singleClassFamilyPoly (2 * (k + 1)) A
  have hf_inj : Function.Injective f := fun k₁ k₂ heq ↦ by
    have hdeg := congrArg natDegree heq
    dsimp [f] at hdeg
    rw [natDegree_singleClassFamilyPoly (by omega) A,
      natDegree_singleClassFamilyPoly (by omega) A] at hdeg
    omega
  refine Set.infinite_of_injective_forall_mem hf_inj fun k ↦ mem_singleResidueClass_iff.mpr ?_
  refine ⟨singleClassFamilyPoly_mem_classP (by omega) ⟨k + 1, by omega⟩ hA4, fun j hj1 hj2 ↦ ?_⟩
  dsimp [f] at hj2 ⊢
  rw [natDegree_singleClassFamilyPoly (by omega) A] at hj2
  rwa [coeff_singleClassFamilyPoly_interior hj1 hj2 A]

/-- For every modulus $m \ge 2$ and residue $r \in \mathbb{Z}$, $\mathscr{P}_{m, r}$ is
nonempty. -/
theorem singleResidueClass_nonempty {m : ℕ} (hm : 2 ≤ m) (r : ℤ) :
    (singleResidueClass m r).Nonempty :=
  (singleResidueClass_infinite hm r).nonempty

private lemma exists_twoClass_params_modEq {m : ℕ} (hm : 3 ≤ m) (a b : ℤ) :
    ∃ A B : ℤ, 4 ≤ A ∧ 1 ≤ B ∧ B < A ∧ 3 ≤ Int.gcd (A - 1) (B - 1) ∧
      A ≡ a [ZMOD (m : ℤ)] ∧ B ≡ b [ZMOD (m : ℤ)] := by
  have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
  let g : ℕ := 3 * m + 1
  have hg_cast : (g : ℤ) = 3 * (m : ℤ) + 1 := by simp [g]
  set b₀ : ℤ := b % (m : ℤ)
  set a₀ : ℤ := a % (m : ℤ)
  have hb₀_nonneg : 0 ≤ b₀ := Int.emod_nonneg b hm_pos.ne'
  have hb₀_lt : b₀ < (m : ℤ) := Int.emod_lt_of_pos b hm_pos
  have ha₀_nonneg : 0 ≤ a₀ := Int.emod_nonneg a hm_pos.ne'
  have ha₀_lt : a₀ < (m : ℤ) := Int.emod_lt_of_pos a hm_pos
  set uB : ℤ := b₀ - 1 + (m : ℤ)
  set uA : ℤ := a₀ - 1 + 3 * (m : ℤ)
  have huB_pos : 2 ≤ uB := by dsimp [uB]; omega
  have hu_lt : uB < uA := by dsimp [uB, uA]; omega
  set B : ℤ := 1 + (g : ℤ) * uB
  set A : ℤ := 1 + (g : ℤ) * uA
  have hg_ge10 : (10 : ℤ) ≤ (g : ℤ) := by omega
  have hB1 : 1 ≤ B := by dsimp [B]; nlinarith
  have hBA : B < A := by dsimp [B, A]; nlinarith
  have hA4 : 4 ≤ A := by dsimp [B] at hB1; nlinarith
  have hdvd_A : g ∣ (A - 1).natAbs := ⟨uA.natAbs, by
    rw [show A - 1 = (g : ℤ) * uA by dsimp [A]; ring, Int.natAbs_mul, Int.natAbs_natCast]⟩
  have hdvd_B : g ∣ (B - 1).natAbs := ⟨uB.natAbs, by
    rw [show B - 1 = (g : ℤ) * uB by dsimp [B]; ring, Int.natAbs_mul, Int.natAbs_natCast]⟩
  have hgcd_pos : 0 < Int.gcd (A - 1) (B - 1) :=
    Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (by omega))
  have hg_le_gcd : g ≤ Int.gcd (A - 1) (B - 1) :=
    Nat.le_of_dvd hgcd_pos (Nat.dvd_gcd hdvd_A hdvd_B)
  have hA_mod : A ≡ a [ZMOD (m : ℤ)] :=
    (Int.modEq_iff_dvd.mpr ⟨-(3 * a₀ + 9 * (m : ℤ)), by
      dsimp [A, uA]; rw [hg_cast]; ring⟩).trans (Int.mod_modEq a m)
  have hB_mod : B ≡ b [ZMOD (m : ℤ)] :=
    (Int.modEq_iff_dvd.mpr ⟨-(3 * b₀ - 2 + 3 * (m : ℤ)), by
      dsimp [B, uB]; rw [hg_cast]; ring⟩).trans (Int.mod_modEq b m)
  exact ⟨A, B, hA4, hB1, hBA, by omega, hA_mod, hB_mod⟩

/-- For every modulus $m \ge 3$, integer $d \ge 2$, and residues $a, b \in \mathbb{Z}$, the
fixed-degree two-residue class $\mathscr{P}_{m, a, b}(d)$ is nonempty. -/
theorem twoResidueClassDeg_nonempty {m : ℕ} (hm : 3 ≤ m) {d : ℕ} (hd : 2 ≤ d) (a b : ℤ) :
    (twoResidueClassDeg m a b d).Nonempty := by
  obtain ⟨A, B, hA4, hB1, hBA, hgcd3, hA_mod, hB_mod⟩ := exists_twoClass_params_modEq hm a b
  exact ⟨twoClassFamilyPoly d A B, mem_twoResidueClassDeg_iff.mpr
    ⟨twoClassFamilyPoly_mem_classP hd hA4 hB1 hBA hgcd3,
      natDegree_twoClassFamilyPoly (by omega) A B,
      fun _ hj ↦ (coeff_twoClassFamilyPoly_odd hj A B).symm ▸ hA_mod,
      fun _ hj1 hj2 ↦ (coeff_twoClassFamilyPoly_even hj1 hj2 A B).symm ▸ hB_mod⟩⟩

/-- For every modulus $m \ge 3$ and residues $a, b \in \mathbb{Z}$, the two-residue class
$\mathscr{P}_{m, a, b}$ is infinite. -/
theorem twoResidueClass_infinite {m : ℕ} (hm : 3 ≤ m) {a b : ℤ} :
    (twoResidueClass m a b).Infinite := by
  obtain ⟨A, B, hA4, hB1, hBA, hgcd3, hA_mod, hB_mod⟩ := exists_twoClass_params_modEq hm a b
  let f : ℕ → ℤ[X] := fun k ↦ twoClassFamilyPoly (2 * (k + 1)) A B
  have hf_inj : Function.Injective f := fun k₁ k₂ heq ↦ by
    have hdeg := congrArg natDegree heq
    dsimp [f] at hdeg
    rw [natDegree_twoClassFamilyPoly (by omega) A B,
      natDegree_twoClassFamilyPoly (by omega) A B] at hdeg
    omega
  refine Set.infinite_of_injective_forall_mem hf_inj fun k ↦ mem_twoResidueClass_iff.mpr ?_
  refine ⟨2 * (k + 1), by omega, mem_twoResidueClassDeg_iff.mpr ?_⟩
  exact ⟨twoClassFamilyPoly_mem_classP (by omega) hA4 hB1 hBA hgcd3,
    natDegree_twoClassFamilyPoly (by omega) A B,
    fun _ hj ↦ (coeff_twoClassFamilyPoly_odd hj A B).symm ▸ hA_mod,
    fun _ hj1 hj2 ↦ (coeff_twoClassFamilyPoly_even hj1 hj2 A B).symm ▸ hB_mod⟩

/-- For every modulus $m \ge 3$ and residues $a, b \in \mathbb{Z}$, $\mathscr{P}_{m, a, b}$ is
nonempty. -/
theorem twoResidueClass_nonempty {m : ℕ} (hm : 3 ≤ m) {a b : ℤ} :
    (twoResidueClass m a b).Nonempty :=
  (twoResidueClass_infinite hm).nonempty

end Papers.arxiv_2610_33631
