module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Harrison Lemley and David Chew,
"The sum-product conjecture holds for fixed-field lattice product constructions",
arXiv:2610.26737 (v1), https://arxiv.org/abs/2610.26737. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicLogarithms
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic

import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Basic
import TauCeti.NumberTheory.Height.Basic
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.Height.SInteger
import TauCeti.NumberTheory.NumberField.Global.Places.Height

/-!
# Places, Weil Heights, Admissible Coefficients, and Multiplicative Lattice Families

Foundational definitions and preliminary height and lattice lemmas for fixed-field lattice product
constructions in a number field $F$, proved under standard Lean axioms:

1. **Places, local weights $n_v$, local absolute values $|x|_v$, and $\lambda_v(x)$**:
   `Papers.arxiv_2610_26737.placeWeight`, `Papers.arxiv_2610_26737.placeAbsVal`, and
   `Papers.arxiv_2610_26737.placeLog` on `TauCeti.GlobalNumberFields.Place F`, with ultrametricity
   at finite places, the bridge $|x|_v^{n_v} = \|x\|_v$ to
   `TauCeti.GlobalNumberFields.normalizedAbsValue`, the finite-place characterization of algebraic
   integers, root-of-unity triviality, and the rational-prime valuation formula $|x|_v =
   p^{-v_{\mathfrak{q}}(x) / e_{\mathfrak{q}}}$.
2. **Product formula, absolute logarithmic Weil height, and local/archimedean bounds**:
   the weighted logarithmic product formula, the local-sum representation of
   `NumberField.absLogHeight₁`, power/quotient/sum/torsion height identities, local logarithmic
   bounds $|\lambda_v(x)| \le \frac{d}{n_v} h(x) \le d\,h(x)$, the $\ell^1$ identity
   $2d\,h(x) = \sum_v n_v |\lambda_v(x)|$, the complex-embedding sum formula for algebraic
   integers, Kronecker's root-of-unity criterion, and the principal complex-logarithm bound
   $|\mathrm{Log}\,\sigma(x)| \le |\log|\sigma(x)|| + \pi \le d\,h(x) + \pi$.
3. **Admissible coefficient families and ratio heights**:
   `Papers.arxiv_2610_26737.IsAdmissibleCoeffSet`,
   `Papers.arxiv_2610_26737.IsAdmissibleCoeffFamily`, and `Papers.arxiv_2610_26737.ratioHeight`,
   together with unit-scaling invariance and logarithmic upper bounds $R(P_n) \le 2\log C_P +
   2\kappa\log\widehat{M}_n \ll \log\widehat{M}_n$.
4. **Multiplicative lattice families and torsion-free exponent coordinates**:
   finiteness of the torsion subgroup $\Gamma_{\mathrm{tors}}$, exponent map
   `Papers.arxiv_2610_26737.latticeExp`, chosen basis lifts
   `Papers.arxiv_2610_26737.latticeBasisGen`, unique torsion-times-basis decomposition via
   `Papers.arxiv_2610_26737.latticeTorsionPart`, full-dimensional multiplicative lattice families
   `Papers.arxiv_2610_26737.IsMulLatticeSetAt` and
   `Papers.arxiv_2610_26737.IsFullDimMulLatticeFamily` (with upper cardinality bound $|G| \ll
   Y^\rho$), and lattice product sets `Papers.arxiv_2610_26737.mulLatticeSet` and
   `Papers.arxiv_2610_26737.mulLatticeProd`.

Note that scalar product and sum inequalities `NumberField.absLogHeight₁_mul_le` /
`NumberField.absLogHeight₁_mul_le_of_isAlgebraic` and `NumberField.absLogHeight₁_add_le` /
`NumberField.absLogHeight₁_add_le_of_isAlgebraic` already live in
`PaperLib.NumberTheory.Height.PolyEval`, and `NumberField.absLogHeight₁_inv` lives in
`TauCeti.NumberTheory.Height.NumberField`; here we also record number-field specializations
`Papers.arxiv_2610_26737.absLogHeight₁_mul_le_add`, `Papers.arxiv_2610_26737.absLogHeight₁_div_le`,
and `Papers.arxiv_2610_26737.absLogHeight₁_add_le_add_log_two`.

## Main declarations

* `Papers.arxiv_2610_26737.placeWeight`, `Papers.arxiv_2610_26737.placeWeight_pos`,
  `Papers.arxiv_2610_26737.placeWeight_le_finrank`: local weights $n_v = e_{\mathfrak{q}}
  f_{\mathfrak{q}}$ at finite places and $n_v \in \{1, 2\}$ at infinite places, bounded between $1$
  and $[F : \mathbb{Q}]$.
* `Papers.arxiv_2610_26737.placeAbsVal`, `Papers.arxiv_2610_26737.placeAbsVal_inl_add_le_max`,
  `Papers.arxiv_2610_26737.placeAbsVal_pow_placeWeight`,
  `Papers.arxiv_2610_26737.forall_placeAbsVal_inl_le_one_iff`,
  `Papers.arxiv_2610_26737.placeAbsVal_eq_one_of_isOfFinOrder`,
  `Papers.arxiv_2610_26737.placeAbsVal_inl_eq_rpow_padicOrder`: local absolute values $|x|_v$
  bundled as `AbsoluteValue F ℝ`, ultrametric inequality, norm bridge, integrality criterion, and
  prime-order formula.
* `Papers.arxiv_2610_26737.placeLog`, `Papers.arxiv_2610_26737.placeLog_mul`,
  `Papers.arxiv_2610_26737.placeLog_div`, `Papers.arxiv_2610_26737.placeLog_zpow`,
  `Papers.arxiv_2610_26737.placeLog_eq_zero_of_isOfFinOrder`,
  `Papers.arxiv_2610_26737.placeWeight_mul_placeLog_eq`,
  `Papers.arxiv_2610_26737.placeLog_inl_eq_neg_div_mul_padicOrder`,
  `Papers.arxiv_2610_26737.hasFiniteSupport_placeLog`: logarithmic local values $\lambda_v(x) =
  \log|x|_v$.
* `Papers.arxiv_2610_26737.finsum_placeWeight_mul_placeLog_eq_zero`,
  `Papers.arxiv_2610_26737.absLogHeight₁_eq_finsum_placeWeight_mul_log_max`,
  `Papers.arxiv_2610_26737.absLogHeight₁_zpow`, `Papers.arxiv_2610_26737.absLogHeight₁_mul_le_add`,
  `Papers.arxiv_2610_26737.absLogHeight₁_div_le`,
  `Papers.arxiv_2610_26737.absLogHeight₁_add_le_add_log_two`,
  `Papers.arxiv_2610_26737.absLogHeight₁_mul_of_isOfFinOrder`,
  `Papers.arxiv_2610_26737.abs_placeLog_le_div_placeWeight_mul_absLogHeight₁`,
  `Papers.arxiv_2610_26737.abs_placeLog_le_finrank_mul_absLogHeight₁`,
  `Papers.arxiv_2610_26737.two_mul_finrank_mul_absLogHeight₁_eq_finsum`,
  `Papers.arxiv_2610_26737.absLogHeight₁_eq_sum_complexEmbedding_of_isIntegral`,
  `Papers.arxiv_2610_26737.absLogHeight₁_le_log_of_isIntegral_of_norm_le`,
  `Papers.arxiv_2610_26737.absLogHeight₁_eq_zero_iff_isOfFinOrder`,
  `Papers.arxiv_2610_26737.norm_complexLog_embedding_le`: product formula, Weil height formula,
  height identities, and principal complex-logarithm height estimate.
* `Papers.arxiv_2610_26737.IsAdmissibleCoeffSet`,
  `Papers.arxiv_2610_26737.IsAdmissibleCoeffSet.smul_units`,
  `Papers.arxiv_2610_26737.IsAdmissibleCoeffFamily`, `Papers.arxiv_2610_26737.ratioHeight`,
  `Papers.arxiv_2610_26737.ratioHeight_nonneg`,
  `Papers.arxiv_2610_26737.absLogHeight₁_div_le_ratioHeight`,
  `Papers.arxiv_2610_26737.ratioHeight_le_iff`, `Papers.arxiv_2610_26737.ratioHeight_smul_units`,
  `Papers.arxiv_2610_26737.ratioHeight_le_of_isAdmissibleCoeffSet`,
  `Papers.arxiv_2610_26737.exists_ratioHeight_le_mul_log_of_isAdmissibleCoeffFamily`: admissible
  coefficient sets/families and ratio heights $R(P)$.
* `Papers.arxiv_2610_26737.finite_torsion_subgroup`, `Papers.arxiv_2610_26737.latticeExp`,
  `Papers.arxiv_2610_26737.latticeBasisGen`, `Papers.arxiv_2610_26737.latticeTorsionPart`,
  `Papers.arxiv_2610_26737.eq_latticeTorsionPart_mul_prod_zpow`,
  `Papers.arxiv_2610_26737.isOfFinOrder_latticeTorsionPart`,
  `Papers.arxiv_2610_26737.eq_latticeTorsionPart_and_latticeExp_of_eq`,
  `Papers.arxiv_2610_26737.IsMulLatticeSetAt`,
  `Papers.arxiv_2610_26737.ncard_le_of_isMulLatticeSetAt`,
  `Papers.arxiv_2610_26737.IsFullDimMulLatticeFamily`, `Papers.arxiv_2610_26737.mulLatticeSet`,
  `Papers.arxiv_2610_26737.mulLatticeProd`, `Papers.arxiv_2610_26737.sdiff_zero_mulLatticeProd`,
  `Papers.arxiv_2610_26737.finite_mulLatticeProd`,
  `Papers.arxiv_2610_26737.ncard_ge_of_mem_sdiff_zero`: multiplicative lattice structure, unique
  torsion-basis representation, and product sets $A_n = P_n G_n$.

## Source correspondence

* `main.tex` (`arXiv:2610.26737v1`):
  * `\label{def:coefficients}`, `\label{eq:coefficient-hypothesis}`:
    `Papers.arxiv_2610_26737.IsAdmissibleCoeffSet`,
    `Papers.arxiv_2610_26737.IsAdmissibleCoeffFamily`.
  * `\label{def:lattice}`, `\label{eq:lattice-hypothesis}`:
    `Papers.arxiv_2610_26737.finite_torsion_subgroup`, `Papers.arxiv_2610_26737.latticeExp`,
    `Papers.arxiv_2610_26737.latticeBasisGen`, `Papers.arxiv_2610_26737.latticeTorsionPart`,
    `Papers.arxiv_2610_26737.eq_latticeTorsionPart_mul_prod_zpow`,
    `Papers.arxiv_2610_26737.eq_latticeTorsionPart_and_latticeExp_of_eq`,
    `Papers.arxiv_2610_26737.IsMulLatticeSetAt`,
    `Papers.arxiv_2610_26737.ncard_le_of_isMulLatticeSetAt`,
    `Papers.arxiv_2610_26737.IsFullDimMulLatticeFamily`, `Papers.arxiv_2610_26737.mulLatticeSet`,
    `Papers.arxiv_2610_26737.mulLatticeProd`, `Papers.arxiv_2610_26737.ncard_ge_of_mem_sdiff_zero`.
  * `\label{subsec:height}`: `Papers.arxiv_2610_26737.placeWeight`,
    `Papers.arxiv_2610_26737.placeAbsVal`, `Papers.arxiv_2610_26737.placeLog`,
    `Papers.arxiv_2610_26737.placeAbsVal_inl_add_le_max`,
    `Papers.arxiv_2610_26737.forall_placeAbsVal_inl_le_one_iff`,
    `Papers.arxiv_2610_26737.placeAbsVal_inl_eq_rpow_padicOrder`,
    `Papers.arxiv_2610_26737.placeLog_inl_eq_neg_div_mul_padicOrder`,
    `Papers.arxiv_2610_26737.hasFiniteSupport_placeLog`.
  * `\label{eq:product-formula}`: `Papers.arxiv_2610_26737.finsum_placeWeight_mul_placeLog_eq_zero`.
  * `\label{def:height}`, `\label{eq:height-definition}`:
    `Papers.arxiv_2610_26737.absLogHeight₁_eq_finsum_placeWeight_mul_log_max`.
  * `\label{lem:height-identities}`, `\label{eq:local-height-bound}`,
    `\label{eq:height-absolute-sum}`, `\label{eq:integral-height}`:
    `Papers.arxiv_2610_26737.absLogHeight₁_zpow`,
    `Papers.arxiv_2610_26737.absLogHeight₁_mul_le_add`,
    `Papers.arxiv_2610_26737.absLogHeight₁_div_le`,
    `Papers.arxiv_2610_26737.absLogHeight₁_add_le_add_log_two`,
    `Papers.arxiv_2610_26737.absLogHeight₁_mul_of_isOfFinOrder`,
    `Papers.arxiv_2610_26737.abs_placeLog_le_div_placeWeight_mul_absLogHeight₁`,
    `Papers.arxiv_2610_26737.abs_placeLog_le_finrank_mul_absLogHeight₁`,
    `Papers.arxiv_2610_26737.two_mul_finrank_mul_absLogHeight₁_eq_finsum`,
    `Papers.arxiv_2610_26737.absLogHeight₁_eq_sum_complexEmbedding_of_isIntegral`,
    `Papers.arxiv_2610_26737.absLogHeight₁_le_log_of_isIntegral_of_norm_le`,
    `Papers.arxiv_2610_26737.absLogHeight₁_eq_zero_iff_isOfFinOrder`.
  * `\label{eq:complex-log-height}`: `Papers.arxiv_2610_26737.norm_complexLog_embedding_le`.
  * `\label{lem:coefficient-height}`: `Papers.arxiv_2610_26737.ratioHeight`,
    `Papers.arxiv_2610_26737.ratioHeight_smul_units`,
    `Papers.arxiv_2610_26737.ratioHeight_le_of_isAdmissibleCoeffSet`,
    `Papers.arxiv_2610_26737.exists_ratioHeight_le_mul_log_of_isAdmissibleCoeffFamily`.

## Formalization notes

None.
-/

public section

open IsDedekindDomain
open scoped NumberField Pointwise

namespace Papers.arxiv_2610_26737

open NumberField

section PlacesAndHeight

variable {F : Type*} [Field F]

/-! ### Places, local weights, local absolute values, and local logarithms -/

/-- The local weight $n_v$ of a place $v$ of a number field $F$: $e_{\mathfrak{q}} f_{\mathfrak{q}}$
at a finite place $\mathfrak{q}$ and the local multiplicity ($1$ at a real place, $2$ at a complex
place) at an infinite place. -/
noncomputable def placeWeight (v : TauCeti.GlobalNumberFields.Place F) : ℕ :=
  match v with
  | .inl q => q.asIdeal.ramificationIdx ℤ * q.asIdeal.inertiaDeg ℤ
  | .inr w => w.mult

/-- Defining case split for `Papers.arxiv_2610_26737.placeWeight`. -/
theorem placeWeight_def (v : TauCeti.GlobalNumberFields.Place F) :
    placeWeight v =
      match v with
      | .inl q => q.asIdeal.ramificationIdx ℤ * q.asIdeal.inertiaDeg ℤ
      | .inr w => w.mult :=
  (rfl)

@[simp, grind =]
theorem placeWeight_inl (q : HeightOneSpectrum (𝓞 F)) :
    placeWeight (Sum.inl q : TauCeti.GlobalNumberFields.Place F) =
      q.asIdeal.ramificationIdx ℤ * q.asIdeal.inertiaDeg ℤ :=
  (rfl)

@[simp, grind =]
theorem placeWeight_inr (w : InfinitePlace F) :
    placeWeight (Sum.inr w : TauCeti.GlobalNumberFields.Place F) = w.mult :=
  (rfl)

variable [NumberField F]

/-- Every place of a number field has strictly positive local weight. -/
theorem placeWeight_pos (v : TauCeti.GlobalNumberFields.Place F) : 0 < placeWeight v := by
  cases v with
  | inl q =>
    have hprime_q : q.asIdeal.IsPrime := q.isPrime
    have hprime_p : (q.asIdeal.under ℤ).IsPrime := Ideal.IsPrime.under ℤ q.asIdeal
    have hlo : q.asIdeal.LiesOver (q.asIdeal.under ℤ) := ⟨rfl⟩
    exact Nat.mul_pos (q.asIdeal.ramificationIdx_pos ℤ) (q.asIdeal.inertiaDeg_pos ℤ)
  | inr w => exact Nat.pos_of_ne_zero w.mult_ne_zero

/-- The local weight at any place of $F$ is at most $[F : \mathbb{Q}]$. -/
theorem placeWeight_le_finrank (v : TauCeti.GlobalNumberFields.Place F) :
    placeWeight v ≤ Module.finrank ℚ F := by
  classical
  cases v with
  | inl q =>
    set p := q.asIdeal.under ℤ
    have hp_prime : p.IsPrime := Ideal.IsPrime.under ℤ q.asIdeal
    have hsum : ∑ P : p.primesOver (𝓞 F), P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ =
        Module.finrank ℚ F := by
      rw [Ideal.sum_ramification_inertia_eq_finrank p (𝓞 F), NumberField.RingOfIntegers.rank F]
    have hle := Finset.single_le_sum
      (f := fun P : p.primesOver (𝓞 F) ↦ P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨q.asIdeal, ⟨q.isPrime, ⟨rfl⟩⟩⟩)
    exact hle.trans_eq hsum
  | inr w =>
    rw [placeWeight_inr, ← InfinitePlace.sum_mult_eq]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)

private lemma adicAbv_rpow_add_le_max (q : HeightOneSpectrum (𝓞 F)) {r : ℝ} (hr : 0 ≤ r)
    (x y : F) :
    HeightOneSpectrum.adicAbv F q (x + y) ^ r ≤
      max (HeightOneSpectrum.adicAbv F q x ^ r) (HeightOneSpectrum.adicAbv F q y ^ r) := by
  have h1 := Real.rpow_le_rpow (AbsoluteValue.nonneg _ _)
    (HeightOneSpectrum.adicAbv_add_le_max F q x y) hr
  rcases le_total (HeightOneSpectrum.adicAbv F q x) (HeightOneSpectrum.adicAbv F q y) with hxy | hxy
  · rw [sup_eq_right.mpr hxy] at h1
    exact h1.trans (le_max_right _ _)
  · rw [sup_eq_left.mpr hxy] at h1
    exact h1.trans (le_max_left _ _)

/-- The local absolute value $|x|_v$ at a place $v$ of $F$: at a finite place $\mathfrak{q}$ this is
the $n_v$-th root of the $\mathfrak{q}$-adic absolute value (so that
$|x|_v = p^{-v_{\mathfrak{q}}(x) / e_{\mathfrak{q}}}$), and at an infinite place $w$ this is the
ordinary real or complex modulus $w(x)$. -/
noncomputable def placeAbsVal (v : TauCeti.GlobalNumberFields.Place F) : AbsoluteValue F ℝ :=
  match v with
  | .inl q =>
    { toFun x := HeightOneSpectrum.adicAbv F q x ^
        ((1 : ℝ) / (placeWeight (Sum.inl q : TauCeti.GlobalNumberFields.Place F) : ℝ))
      map_mul' x y := by
        rw [map_mul, Real.mul_rpow (AbsoluteValue.nonneg _ _) (AbsoluteValue.nonneg _ _)]
      nonneg' x := Real.rpow_nonneg (AbsoluteValue.nonneg _ _) _
      eq_zero' x := by
        have hne : (1 : ℝ) / (placeWeight (Sum.inl q : TauCeti.GlobalNumberFields.Place F) : ℝ) ≠
            0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (placeWeight_pos _).ne')
        rw [Real.rpow_eq_zero (AbsoluteValue.nonneg _ _) hne, AbsoluteValue.eq_zero]
      add_le' x y := by
        have hr : 0 ≤ (1 : ℝ) /
            (placeWeight (Sum.inl q : TauCeti.GlobalNumberFields.Place F) : ℝ) := by positivity
        exact (adicAbv_rpow_add_le_max q hr x y).trans
          (max_le_add_of_nonneg (Real.rpow_nonneg (AbsoluteValue.nonneg _ _) _)
            (Real.rpow_nonneg (AbsoluteValue.nonneg _ _) _)) }
  | .inr w => w.val

/-- Defining formula for `Papers.arxiv_2610_26737.placeAbsVal` applied to an element of $F$. -/
theorem placeAbsVal_def (v : TauCeti.GlobalNumberFields.Place F) (x : F) :
    placeAbsVal v x =
      match v with
      | .inl q => HeightOneSpectrum.adicAbv F q x ^
          ((1 : ℝ) / (placeWeight (Sum.inl q : TauCeti.GlobalNumberFields.Place F) : ℝ))
      | .inr w => w x := by
  cases v <;> rfl

@[simp, grind =]
theorem placeAbsVal_inl_apply (q : HeightOneSpectrum (𝓞 F)) (x : F) :
    placeAbsVal (Sum.inl q : TauCeti.GlobalNumberFields.Place F) x =
      HeightOneSpectrum.adicAbv F q x ^
        ((1 : ℝ) / (placeWeight (Sum.inl q : TauCeti.GlobalNumberFields.Place F) : ℝ)) :=
  (rfl)

@[simp, grind =]
theorem placeAbsVal_inr_apply (w : InfinitePlace F) (x : F) :
    placeAbsVal (Sum.inr w : TauCeti.GlobalNumberFields.Place F) x = w x :=
  (rfl)

/-- Ultrametric inequality $|x + y|_v \le \max(|x|_v, |y|_v)$ at every finite place. -/
theorem placeAbsVal_inl_add_le_max (q : HeightOneSpectrum (𝓞 F)) (x y : F) :
    placeAbsVal (Sum.inl q) (x + y) ≤
      max (placeAbsVal (Sum.inl q) x) (placeAbsVal (Sum.inl q) y) := by
  simp only [placeAbsVal_inl_apply]
  exact adicAbv_rpow_add_le_max q (by positivity) x y

/-- Raising $|x|_v$ to its local weight $n_v$ recovers the local normalized module
`TauCeti.GlobalNumberFields.normalizedAbsValue v x`. -/
theorem placeAbsVal_pow_placeWeight (v : TauCeti.GlobalNumberFields.Place F) (x : F) :
    placeAbsVal v x ^ placeWeight v = TauCeti.GlobalNumberFields.normalizedAbsValue v x := by
  cases v with
  | inl q =>
    rw [placeAbsVal_inl_apply, one_div,
      Real.rpow_inv_natCast_pow (AbsoluteValue.nonneg _ _) (placeWeight_pos _).ne',
      TauCeti.GlobalNumberFields.normalizedAbsValue_inl]
  | inr w =>
    rw [placeAbsVal_inr_apply, placeWeight_inr, TauCeti.GlobalNumberFields.normalizedAbsValue_inr]

/-- An element of $F$ is an algebraic integer if and only if $|x|_v \le 1$ at every finite place. -/
theorem forall_placeAbsVal_inl_le_one_iff (x : F) :
    (∀ q : HeightOneSpectrum (𝓞 F), placeAbsVal (Sum.inl q) x ≤ 1) ↔ IsIntegral ℤ x := by
  have hnorm : (∀ q : HeightOneSpectrum (𝓞 F), placeAbsVal (Sum.inl q) x ≤ 1) ↔
      ∀ q : HeightOneSpectrum (𝓞 F),
        TauCeti.GlobalNumberFields.normalizedAbsValue (Sum.inl q) x ≤ 1 := by
    refine forall_congr' fun q ↦ ?_
    rw [← placeAbsVal_pow_placeWeight (Sum.inl q) x,
      pow_le_one_iff_of_nonneg (AbsoluteValue.nonneg _ _) (placeWeight_pos _).ne']
  rw [hnorm, TauCeti.GlobalNumberFields.forall_normalizedAbsValue_inl_le_one_iff]
  refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.isIntegral_coe, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- Any element of finite multiplicative order in $F$ has local absolute value $1$ at every place,
finite or infinite. -/
theorem placeAbsVal_eq_one_of_isOfFinOrder {x : F} (hx : IsOfFinOrder x)
    (v : TauCeti.GlobalNumberFields.Place F) :
    placeAbsVal v x = 1 := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have h1 : placeAbsVal v x ^ n = 1 := by rw [← map_pow, hpow, map_one]
  exact (pow_eq_one_iff_of_nonneg (AbsoluteValue.nonneg _ _) hn.ne').mp h1

/-- At a finite place $\mathfrak{q}$ lying over the rational prime $p$, the local absolute value of
any nonzero $x \in F$ is $p^{-\mathrm{ord}_{\mathfrak{q}}(x) / e_{\mathfrak{q}}}$. -/
theorem placeAbsVal_inl_eq_rpow_padicOrder (q : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime)
    (hunder : Ideal.under ℤ q.asIdeal = Ideal.span {(p : ℤ)}) {x : F} (hx : x ≠ 0) :
    placeAbsVal (Sum.inl q) x =
      (p : ℝ) ^ (-(padicOrder q x : ℝ) / (q.asIdeal.ramificationIdx ℤ : ℝ)) := by
  have hprime_q : q.asIdeal.IsPrime := q.isPrime
  have hprime_p : (q.asIdeal.under ℤ).IsPrime := Ideal.IsPrime.under ℤ q.asIdeal
  have hlo : q.asIdeal.LiesOver (q.asIdeal.under ℤ) := ⟨rfl⟩
  have hnorm_p : (Ideal.under ℤ q.asIdeal).absNorm = p := by
    rw [hunder, Ideal.absNorm_span_singleton, Algebra.norm_self, MonoidHom.id_apply,
      Int.natAbs_natCast]
  have hnorm_q : q.asIdeal.absNorm = p ^ q.asIdeal.inertiaDeg ℤ := by
    rw [← Ideal.absNorm_pow_inertiaDeg (Ideal.under ℤ q.asIdeal) q.asIdeal, hnorm_p]
  have hadic : HeightOneSpectrum.adicAbv F q x =
      (q.asIdeal.absNorm : ℝ) ^ (-padicOrder q x) := by
    have hmk := (FinitePlace.mk q).apply_eq_absNorm_zpow hx
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, FinitePlace.maximalIdeal_mk] at hmk
    rw [hmk, padicOrder_def, neg_neg]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have he_ne : (q.asIdeal.ramificationIdx ℤ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (q.asIdeal.ramificationIdx_pos ℤ).ne'
  have hf_ne : (q.asIdeal.inertiaDeg ℤ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (q.asIdeal.inertiaDeg_pos ℤ).ne'
  rw [placeAbsVal_inl_apply, placeWeight_inl, hadic, hnorm_q, Nat.cast_pow, Nat.cast_mul,
    ← Real.rpow_intCast, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul hp_pos.le,
    ← Real.rpow_mul hp_pos.le]
  congr 1
  push_cast
  field_simp

/-- The local logarithm $\lambda_v(x) := \log |x|_v$ at a place $v$ of $F$ (equal to $0$ at $x = 0$
by `Real.log 0 = 0`). -/
noncomputable def placeLog (v : TauCeti.GlobalNumberFields.Place F) (x : F) : ℝ :=
  Real.log (placeAbsVal v x)

/-- Defining formula for `Papers.arxiv_2610_26737.placeLog`. -/
theorem placeLog_def (v : TauCeti.GlobalNumberFields.Place F) (x : F) :
    placeLog v x = Real.log (placeAbsVal v x) :=
  (rfl)

@[simp, grind =]
theorem placeLog_zero (v : TauCeti.GlobalNumberFields.Place F) : placeLog v 0 = 0 := by
  simp [placeLog_def]

@[simp, grind =]
theorem placeLog_one (v : TauCeti.GlobalNumberFields.Place F) : placeLog v 1 = 0 := by
  simp [placeLog_def]

@[simp, grind =]
theorem placeLog_neg (v : TauCeti.GlobalNumberFields.Place F) (x : F) :
    placeLog v (-x) = placeLog v x := by
  simp [placeLog_def]

@[simp, grind =]
theorem placeLog_inv (v : TauCeti.GlobalNumberFields.Place F) (x : F) :
    placeLog v x⁻¹ = -placeLog v x := by
  simp [placeLog_def]

/-- Additivity of $\lambda_v$ on products of nonzero elements. -/
theorem placeLog_mul (v : TauCeti.GlobalNumberFields.Place F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    placeLog v (x * y) = placeLog v x + placeLog v y := by
  rw [placeLog_def, map_mul,
    Real.log_mul (AbsoluteValue.pos _ hx).ne' (AbsoluteValue.pos _ hy).ne',
    ← placeLog_def, ← placeLog_def]

/-- Logarithmic quotient identity $\lambda_v(x / y) = \lambda_v(x) - \lambda_v(y)$ for nonzero
$x, y \in F$. -/
theorem placeLog_div (v : TauCeti.GlobalNumberFields.Place F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    placeLog v (x / y) = placeLog v x - placeLog v y := by
  rw [placeLog_def, map_div₀,
    Real.log_div (AbsoluteValue.pos _ hx).ne' (AbsoluteValue.pos _ hy).ne',
    ← placeLog_def, ← placeLog_def]

@[simp, grind =]
theorem placeLog_pow (v : TauCeti.GlobalNumberFields.Place F) (x : F) (n : ℕ) :
    placeLog v (x ^ n) = (n : ℝ) * placeLog v x := by
  simp [placeLog_def]

/-- Homogeneity $\lambda_v(x^b) = b\,\lambda_v(x)$ for all $x \in F$ and $b \in \mathbb{Z}$. -/
@[simp, grind =]
theorem placeLog_zpow (v : TauCeti.GlobalNumberFields.Place F) (x : F) (b : ℤ) :
    placeLog v (x ^ b) = (b : ℝ) * placeLog v x := by
  simp [placeLog_def]

/-- Elements of finite multiplicative order have vanishing local logarithm at every place. -/
theorem placeLog_eq_zero_of_isOfFinOrder {x : F} (hx : IsOfFinOrder x)
    (v : TauCeti.GlobalNumberFields.Place F) :
    placeLog v x = 0 := by
  rw [placeLog_def, placeAbsVal_eq_one_of_isOfFinOrder hx, Real.log_one]

/-- Weighting $\lambda_v(x)$ by $n_v$ gives the logarithm of the local normalized module
`TauCeti.GlobalNumberFields.normalizedAbsValue v x`. -/
theorem placeWeight_mul_placeLog_eq (v : TauCeti.GlobalNumberFields.Place F) (x : F) :
    (placeWeight v : ℝ) * placeLog v x =
      Real.log (TauCeti.GlobalNumberFields.normalizedAbsValue v x) := by
  rw [← placeAbsVal_pow_placeWeight, Real.log_pow, placeLog_def]

/-- At a finite place $\mathfrak{q}$ lying over the rational prime $p$, the local logarithm of a
nonzero $x \in F$ is $-(\log p / e_{\mathfrak{q}})\,\mathrm{ord}_{\mathfrak{q}}(x)$. -/
theorem placeLog_inl_eq_neg_div_mul_padicOrder (q : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime)
    (hunder : Ideal.under ℤ q.asIdeal = Ideal.span {(p : ℤ)}) {x : F} (hx : x ≠ 0) :
    placeLog (Sum.inl q) x =
      -(Real.log (p : ℝ) / (q.asIdeal.ramificationIdx ℤ : ℝ)) * (padicOrder q x : ℝ) := by
  rw [placeLog_def, placeAbsVal_inl_eq_rpow_padicOrder q hp hunder hx,
    Real.log_rpow (Nat.cast_pos.mpr hp.pos)]
  ring

/-- For any $x \in F$, $\lambda_v(x)$ is nonzero at only finitely many places $v$ of $F$. -/
theorem hasFiniteSupport_placeLog (x : F) :
    Function.HasFiniteSupport fun v : TauCeti.GlobalNumberFields.Place F ↦ placeLog v x := by
  refine (TauCeti.GlobalNumberFields.hasFiniteSupport_log_normalizedAbsValue x).subset fun v hv ↦ ?_
  rw [Function.mem_support] at hv ⊢
  rw [← placeWeight_mul_placeLog_eq]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (placeWeight_pos v).ne') hv

/-! ### Product formula, absolute logarithmic Weil height, and height bounds -/

/-- **Logarithmic product formula**: $\sum_v n_v \log |x|_v = 0$ for all $x \in F$ (with the sum
supported on finitely many places, and vanishing termwise at $x = 0$). -/
theorem finsum_placeWeight_mul_placeLog_eq_zero (x : F) :
    (∑ᶠ v : TauCeti.GlobalNumberFields.Place F, (placeWeight v : ℝ) * placeLog v x) = 0 := by
  simp_rw [placeWeight_mul_placeLog_eq]
  exact TauCeti.GlobalNumberFields.finsum_log_normalizedAbsValue x

private lemma posLog_eq_log_max_one {t : ℝ} (ht : 0 ≤ t) :
    Real.posLog t = Real.log (max 1 t) := by
  rw [Real.posLog_apply]
  rcases le_or_gt t 1 with hle | hgt
  · rw [max_eq_left hle, Real.log_one]
    rcases ht.eq_or_lt with rfl | _
    · simp
    · exact max_eq_left (Real.log_nonpos ht hle)
  · rw [max_eq_right hgt.le, max_eq_right (Real.log_pos hgt).le]

/-- **Absolute logarithmic Weil height via local absolute values**:
$h(x) = \frac{1}{[F : \mathbb{Q}]} \sum_v n_v \log \max(1, |x|_v)$ for all $x \in F$. -/
theorem absLogHeight₁_eq_finsum_placeWeight_mul_log_max (x : F) :
    absLogHeight₁ x =
      (1 / (Module.finrank ℚ F : ℝ)) *
        ∑ᶠ v : TauCeti.GlobalNumberFields.Place F,
          (placeWeight v : ℝ) * Real.log (max 1 (placeAbsVal v x)) := by
  have hterm (v : TauCeti.GlobalNumberFields.Place F) :
      (placeWeight v : ℝ) * Real.log (max 1 (placeAbsVal v x)) =
        Real.posLog (TauCeti.GlobalNumberFields.normalizedAbsValue v x) := by
    rw [posLog_eq_log_max_one (TauCeti.GlobalNumberFields.normalizedAbsValue_nonneg v x),
      ← placeAbsVal_pow_placeWeight, ← Real.log_pow]
    congr 1
    rcases le_total 1 (placeAbsVal v x) with h1 | h1
    · rw [max_eq_right h1, max_eq_right (one_le_pow₀ h1)]
    · rw [max_eq_left h1, max_eq_left (pow_le_one₀ (AbsoluteValue.nonneg _ _) h1), one_pow]
  simp_rw [hterm, ← TauCeti.GlobalNumberFields.logHeight₁_eq_finsum_posLog_normalizedAbsValue,
    absLogHeight₁_eq_div, one_div_mul_eq_div]

/-- Integer-power homogeneity $h(x^b) = |b|\,h(x)$ for all $x \in F$ and $b \in \mathbb{Z}$. -/
theorem absLogHeight₁_zpow (x : F) (b : ℤ) :
    absLogHeight₁ (x ^ b) = |(b : ℝ)| * absLogHeight₁ x := by
  rw [absLogHeight₁_eq_div, absLogHeight₁_eq_div, Height.logHeight₁_zpow, ← Int.cast_natCast,
    Int.natCast_natAbs, Int.cast_abs, mul_div_assoc]

/-- Subadditivity $h(x y) \le h(x) + h(y)$ of the absolute logarithmic Weil height on $F$. -/
theorem absLogHeight₁_mul_le_add (x y : F) :
    absLogHeight₁ (x * y) ≤ absLogHeight₁ x + absLogHeight₁ y := by
  rw [absLogHeight₁_eq_div, absLogHeight₁_eq_div, absLogHeight₁_eq_div, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

/-- Quotient height inequality $h(x / y) \le h(x) + h(y)$ on $F$ (including $y = 0$, where
$x / 0 = 0$ has height $0$). -/
theorem absLogHeight₁_div_le (x y : F) :
    absLogHeight₁ (x / y) ≤ absLogHeight₁ x + absLogHeight₁ y := by
  rw [div_eq_mul_inv, ← absLogHeight₁_inv y]
  exact absLogHeight₁_mul_le_add x y⁻¹

/-- Logarithmic sum inequality $h(x + y) \le h(x) + h(y) + \log 2$ on $F$. -/
theorem absLogHeight₁_add_le_add_log_two (x y : F) :
    absLogHeight₁ (x + y) ≤ absLogHeight₁ x + absLogHeight₁ y + Real.log 2 := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  rw [absLogHeight₁_eq_div, absLogHeight₁_eq_div, absLogHeight₁_eq_div]
  have hle := Height.logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at hle
  calc Height.logHeight₁ (x + y) / Module.finrank ℚ F
      ≤ (Module.finrank ℚ F * Real.log 2 + Height.logHeight₁ x + Height.logHeight₁ y) /
          Module.finrank ℚ F := div_le_div_of_nonneg_right hle hd.le
    _ = Height.logHeight₁ x / Module.finrank ℚ F +
          Height.logHeight₁ y / Module.finrank ℚ F + Real.log 2 := by
        field_simp
        ring

/-- Multiplying by a root of unity $\xi \in F$ leaves the absolute logarithmic Weil height
unchanged: $h(\xi x) = h(x)$. -/
theorem absLogHeight₁_mul_of_isOfFinOrder {ξ : F} (hξ : IsOfFinOrder ξ) (x : F) :
    absLogHeight₁ (ξ * x) = absLogHeight₁ x := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hξ
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    exact zero_ne_one ((zero_pow hn.ne').symm.trans hpow)
  have hξ_inv : IsOfFinOrder ξ⁻¹ :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [inv_pow, hpow, inv_one]⟩
  have h0 : absLogHeight₁ ξ = 0 := (absLogHeight₁_eq_zero_iff (.of_finite ℚ ξ)).mpr (.inr hξ)
  have h0_inv : absLogHeight₁ ξ⁻¹ = 0 :=
    (absLogHeight₁_eq_zero_iff (.of_finite ℚ ξ⁻¹)).mpr (.inr hξ_inv)
  refine le_antisymm ?_ ?_
  · linarith [absLogHeight₁_mul_le_add ξ x]
  · have hcancel : ξ⁻¹ * (ξ * x) = x := inv_mul_cancel_left₀ hξ0 x
    have hle := absLogHeight₁_mul_le_add ξ⁻¹ (ξ * x)
    rw [hcancel] at hle
    linarith

/-- Weighted Liouville bound $|\lambda_v(x)| \le \frac{[F : \mathbb{Q}]}{n_v}\,h(x)$ at any place
$v$ of $F$. -/
theorem abs_placeLog_le_div_placeWeight_mul_absLogHeight₁
    (v : TauCeti.GlobalNumberFields.Place F) (x : F) :
    |placeLog v x| ≤ ((Module.finrank ℚ F : ℝ) / (placeWeight v : ℝ)) * absLogHeight₁ x := by
  have hn : (0 : ℝ) < placeWeight v := Nat.cast_pos.mpr (placeWeight_pos v)
  have hd : (Module.finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hle := TauCeti.GlobalNumberFields.abs_log_normalizedAbsValue_le_logHeight₁ v x
  rw [← placeWeight_mul_placeLog_eq, abs_mul, abs_of_pos hn] at hle
  have hlog : Height.logHeight₁ x = (Module.finrank ℚ F : ℝ) * absLogHeight₁ x := by
    rw [absLogHeight₁_eq_div, mul_div_cancel₀ _ hd]
  rw [hlog] at hle
  rw [div_mul_eq_mul_div, le_div_iff₀' hn]
  exact hle

/-- Unweighted Liouville bound $|\lambda_v(x)| \le [F : \mathbb{Q}]\,h(x)$ at any place $v$ of
$F$. -/
theorem abs_placeLog_le_finrank_mul_absLogHeight₁
    (v : TauCeti.GlobalNumberFields.Place F) (x : F) :
    |placeLog v x| ≤ (Module.finrank ℚ F : ℝ) * absLogHeight₁ x := by
  refine (abs_placeLog_le_div_placeWeight_mul_absLogHeight₁ v x).trans ?_
  have hn1 : (1 : ℝ) ≤ placeWeight v := Nat.one_le_cast.mpr (placeWeight_pos v)
  have hd0 : 0 ≤ (Module.finrank ℚ F : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right (div_le_self hd0 hn1) (zero_le_absLogHeight₁ x)

/-- $\ell^1$ place identity $2 [F : \mathbb{Q}]\,h(x) = \sum_v n_v |\lambda_v(x)|$ for all
$x \in F$. -/
theorem two_mul_finrank_mul_absLogHeight₁_eq_finsum (x : F) :
    2 * (Module.finrank ℚ F : ℝ) * absLogHeight₁ x =
      ∑ᶠ v : TauCeti.GlobalNumberFields.Place F, (placeWeight v : ℝ) * |placeLog v x| := by
  have hd : (Module.finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hterm (v : TauCeti.GlobalNumberFields.Place F) :
      (placeWeight v : ℝ) * |placeLog v x| =
        |Real.log (TauCeti.GlobalNumberFields.normalizedAbsValue v x)| := by
    symm
    rw [← placeWeight_mul_placeLog_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  simp_rw [hterm,
    ← TauCeti.GlobalNumberFields.two_mul_logHeight₁_eq_finsum_abs_log_normalizedAbsValue,
    absLogHeight₁_eq_div]
  field_simp

/-- For an algebraic integer $x \in \mathcal{O}_F$, the absolute logarithmic Weil height is the
average of $\log \max(1, |\sigma(x)|)$ over all complex embeddings $\sigma : F \hookrightarrow
\mathbb{C}$. -/
theorem absLogHeight₁_eq_sum_complexEmbedding_of_isIntegral {x : F} (hx : IsIntegral ℤ x) :
    absLogHeight₁ x =
      (1 / (Module.finrank ℚ F : ℝ)) * ∑ σ : F →+* ℂ, Real.log (max 1 ‖σ x‖) := by
  classical
  have hx' : x ∈ (∅ : Set (HeightOneSpectrum (𝓞 F))).integer F :=
    (Set.mem_integer_empty_iff F).mpr ⟨⟨x, hx⟩, rfl⟩
  have hlog : Height.logHeight₁ x =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w x)) := by
    rw [logHeight₁_eq_of_mem_integer ∅ hx', finsum_mem_empty, add_zero]
    exact Finset.sum_congr rfl fun w _ ↦ by
      rw [posLog_eq_log_max_one (apply_nonneg w x)]
  have hfib : (∑ σ : F →+* ℂ, Real.log (max 1 ‖σ x‖)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w x)) := by
    rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk
      (fun σ : F →+* ℂ ↦ Real.log (max 1 ‖σ x‖))]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hcongr : ∀ σ ∈ Finset.univ.filter (fun σ : F →+* ℂ ↦ InfinitePlace.mk σ = w),
        Real.log (max 1 ‖σ x‖) = Real.log (max 1 (w x)) := by
      intro σ hσ
      rw [← (Finset.mem_filter.mp hσ).2, InfinitePlace.apply]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, InfinitePlace.card_filter_mk_eq,
      nsmul_eq_mul]
  rw [absLogHeight₁_eq_div, hlog, ← hfib, one_div_mul_eq_div]

/-- If $x \in \mathcal{O}_F$ satisfies $|\sigma(x)| \le T$ for every complex embedding $\sigma$ and
$T \ge 1$, then $h(x) \le \log T$. -/
theorem absLogHeight₁_le_log_of_isIntegral_of_norm_le {x : F} {T : ℝ} (hx : IsIntegral ℤ x)
    (hT : 1 ≤ T) (hσ : ∀ σ : F →+* ℂ, ‖σ x‖ ≤ T) :
    absLogHeight₁ x ≤ Real.log T := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  rw [absLogHeight₁_eq_sum_complexEmbedding_of_isIntegral hx]
  have hsum : (∑ σ : F →+* ℂ, Real.log (max 1 ‖σ x‖)) ≤
      (Module.finrank ℚ F : ℝ) * Real.log T := by
    calc (∑ σ : F →+* ℂ, Real.log (max 1 ‖σ x‖))
        ≤ ∑ _σ : F →+* ℂ, Real.log T :=
          Finset.sum_le_sum fun σ _ ↦
            Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 _)) (max_le hT (hσ σ))
      _ = (Module.finrank ℚ F : ℝ) * Real.log T := by
          rw [Finset.sum_const, Finset.card_univ, Embeddings.card F ℂ, nsmul_eq_mul]
  calc (1 / (Module.finrank ℚ F : ℝ)) * ∑ σ : F →+* ℂ, Real.log (max 1 ‖σ x‖)
      ≤ (1 / (Module.finrank ℚ F : ℝ)) * ((Module.finrank ℚ F : ℝ) * Real.log T) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = Real.log T := by field_simp

/-- Kronecker's criterion on a number field: a nonzero element $x \in F^\times$ satisfies $h(x) = 0$
if and only if $x$ is a root of unity (`IsOfFinOrder x`). -/
theorem absLogHeight₁_eq_zero_iff_isOfFinOrder {x : F} (hx : x ≠ 0) :
    absLogHeight₁ x = 0 ↔ IsOfFinOrder x := by
  rw [absLogHeight₁_eq_zero_iff (.of_finite ℚ x), or_iff_right hx]

/-- Principal complex logarithm bound: for every $x \in F^\times$ and every complex embedding
$\sigma : F \hookrightarrow \mathbb{C}$,
$\|\mathrm{Log}\,\sigma(x)\| \le |\log \|\sigma(x)\|| + \pi \le [F : \mathbb{Q}]\,h(x) + \pi$. -/
theorem norm_complexLog_embedding_le {x : F} (hx : x ≠ 0) (σ : F →+* ℂ) :
    ‖Complex.log (σ x)‖ ≤ |Real.log ‖σ x‖| + Real.pi ∧
      |Real.log ‖σ x‖| + Real.pi ≤ (Module.finrank ℚ F : ℝ) * absLogHeight₁ x + Real.pi := by
  have hσ0 : σ x ≠ 0 := (map_ne_zero σ).mpr hx
  have hlog_eq :
      Complex.log (σ x) = (Real.log ‖σ x‖ : ℂ) + (Complex.arg (σ x) : ℂ) * Complex.I := by
    rw [← Complex.re_add_im (Complex.log (σ x)), Complex.log_re, Complex.log_im]
  have hfirst : ‖Complex.log (σ x)‖ ≤ |Real.log ‖σ x‖| + Real.pi := by
    calc ‖Complex.log (σ x)‖
        = ‖(Real.log ‖σ x‖ : ℂ) + (Complex.arg (σ x) : ℂ) * Complex.I‖ := by rw [hlog_eq]
      _ ≤ ‖(Real.log ‖σ x‖ : ℂ)‖ + ‖(Complex.arg (σ x) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |Real.log ‖σ x‖| + |Complex.arg (σ x)| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_I, mul_one]
      _ ≤ |Real.log ‖σ x‖| + Real.pi := by gcongr; exact Complex.abs_arg_le_pi (σ x)
  have hw_eq : ‖σ x‖ = placeAbsVal (Sum.inr (InfinitePlace.mk σ)) x := by
    rw [placeAbsVal_inr_apply, InfinitePlace.apply]
  have hpos : 0 < placeAbsVal (Sum.inr (InfinitePlace.mk σ)) x := by
    rw [← hw_eq]
    exact norm_pos_iff.mpr hσ0
  have hsecond : |Real.log ‖σ x‖| ≤ (Module.finrank ℚ F : ℝ) * absLogHeight₁ x := by
    have h1 := abs_placeLog_le_finrank_mul_absLogHeight₁ (Sum.inr (InfinitePlace.mk σ)) x
    rwa [placeLog_def, ← Real.exp_log hpos, Real.log_exp, ← hw_eq] at h1
  exact ⟨hfirst, add_le_add_left hsecond Real.pi⟩

end PlacesAndHeight

/-! ### Admissible coefficient families and ratio height -/

section AdmissibleCoeff

variable {F : Type*} [Field F]

/-- A finite subset $P \subseteq F$ is $(C_P, \kappa)$-admissible if $P^* := P \setminus \{0\}$ is
nonempty and there is a common nonzero multiplier $w \in F^\times$ sending every $p \in P^*$ into
$\mathcal{O}_F$ with all complex conjugates bounded in modulus by
$C_P \max(2, |P^*|)^\kappa$. -/
def IsAdmissibleCoeffSet (C_P κ : ℝ) (P : Set F) : Prop :=
  P.Finite ∧ 1 ≤ (P \ {0}).ncard ∧
    ∃ w : Fˣ, ∀ p ∈ P \ {0}, IsIntegral ℤ ((w : F) * p) ∧
      ∀ σ : F →+* ℂ, ‖σ ((w : F) * p)‖ ≤ C_P * (max 2 (P \ {0}).ncard : ℝ) ^ κ

/-- Defining formula for `Papers.arxiv_2610_26737.IsAdmissibleCoeffSet`. -/
theorem isAdmissibleCoeffSet_def (C_P κ : ℝ) (P : Set F) :
    IsAdmissibleCoeffSet C_P κ P =
      (P.Finite ∧ 1 ≤ (P \ {0}).ncard ∧
        ∃ w : Fˣ, ∀ p ∈ P \ {0}, IsIntegral ℤ ((w : F) * p) ∧
          ∀ σ : F →+* ℂ, ‖σ ((w : F) * p)‖ ≤ C_P * (max 2 (P \ {0}).ncard : ℝ) ^ κ) :=
  (rfl)

@[simp, grind =]
theorem isAdmissibleCoeffSet_iff {C_P κ : ℝ} {P : Set F} :
    IsAdmissibleCoeffSet C_P κ P ↔
      P.Finite ∧ 1 ≤ (P \ {0}).ncard ∧
        ∃ w : Fˣ, ∀ p ∈ P \ {0}, IsIntegral ℤ ((w : F) * p) ∧
          ∀ σ : F →+* ℂ, ‖σ ((w : F) * p)‖ ≤ C_P * (max 2 (P \ {0}).ncard : ℝ) ^ κ :=
  Iff.rfl

private lemma smul_units_sdiff_zero (c : Fˣ) (P : Set F) :
    ((c : F) • P) \ {0} = (c : F) • (P \ {0}) := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hx0⟩
    exact ⟨p, ⟨hp, fun hp0 ↦ hx0 (by simp [hp0])⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hp0⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, mul_ne_zero c.ne_zero hp0⟩

private lemma ncard_smul_units_sdiff_zero (c : Fˣ) (P : Set F) :
    (((c : F) • P) \ {0}).ncard = (P \ {0}).ncard := by
  have himg : (c : F) • (P \ {0}) = (fun p : F ↦ (c : F) * p) '' (P \ {0}) := by
    ext x
    simp [Set.mem_smul_set]
  rw [smul_units_sdiff_zero, himg]
  exact Set.ncard_image_of_injective _ (mul_right_injective₀ c.ne_zero)

/-- Admissibility of a coefficient set with parameters $(C_P, \kappa)$ is invariant under scaling by
any unit $c \in F^\times$. -/
theorem IsAdmissibleCoeffSet.smul_units {C_P κ : ℝ} {P : Set F} (c : Fˣ)
    (hP : IsAdmissibleCoeffSet C_P κ P) :
    IsAdmissibleCoeffSet C_P κ ((c : F) • P) := by
  rcases hP with ⟨hfin, hcard, w, hw⟩
  refine ⟨hfin.smul_set, ?_, w * c⁻¹, ?_⟩
  · rwa [ncard_smul_units_sdiff_zero]
  · intro q hq
    rw [smul_units_sdiff_zero] at hq
    rcases hq with ⟨p, hp, rfl⟩
    rw [ncard_smul_units_sdiff_zero]
    have hmul : ((w * c⁻¹ : Fˣ) : F) * ((c : F) • p) = (w : F) * p := by
      simp [smul_eq_mul, mul_assoc]
    rw [hmul]
    exact hw p hp

/-- A sequence $(P_n)_{n \in \mathbb{N}}$ of subsets of $F$ is an admissible coefficient family if
there exist fixed constants $C_P \ge 1$ and $\kappa > 0$ such that every $P_n$ is
$(C_P, \kappa)$-admissible. -/
def IsAdmissibleCoeffFamily (P : ℕ → Set F) : Prop :=
  ∃ C_P ≥ 1, ∃ κ > 0, ∀ n, IsAdmissibleCoeffSet C_P κ (P n)

/-- Defining formula for `Papers.arxiv_2610_26737.IsAdmissibleCoeffFamily`. -/
theorem isAdmissibleCoeffFamily_def (P : ℕ → Set F) :
    IsAdmissibleCoeffFamily P =
      (∃ C_P ≥ 1, ∃ κ > 0, ∀ n, IsAdmissibleCoeffSet C_P κ (P n)) :=
  (rfl)

@[simp, grind =]
theorem isAdmissibleCoeffFamily_iff {P : ℕ → Set F} :
    IsAdmissibleCoeffFamily P ↔
      ∃ C_P ≥ 1, ∃ κ > 0, ∀ n, IsAdmissibleCoeffSet C_P κ (P n) :=
  Iff.rfl

end AdmissibleCoeff

section RatioHeight

variable {F : Type*} [Field F] [CharZero F]

/-- The ratio height $R(P) := \sup_{m, m' \in P \setminus \{0\}} h(m / m')$ of a subset
$P \subseteq F$. -/
noncomputable def ratioHeight (P : Set F) : ℝ :=
  sSup ((fun q : F × F ↦ absLogHeight₁ (q.1 / q.2)) '' ((P \ {0}) ×ˢ (P \ {0})))

/-- Defining formula for `Papers.arxiv_2610_26737.ratioHeight`. -/
theorem ratioHeight_def (P : Set F) :
    ratioHeight P =
      sSup ((fun q : F × F ↦ absLogHeight₁ (q.1 / q.2)) '' ((P \ {0}) ×ˢ (P \ {0}))) :=
  (rfl)

/-- The ratio height of any subset $P \subseteq F$ is nonnegative. -/
theorem ratioHeight_nonneg (P : Set F) : 0 ≤ ratioHeight P := by
  rw [ratioHeight_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨q, -, rfl⟩
  exact zero_le_absLogHeight₁ _

/-- For any finite set $P \subseteq F$ and nonzero elements $m, m' \in P \setminus \{0\}$,
$h(m / m') \le R(P)$. -/
theorem absLogHeight₁_div_le_ratioHeight {P : Set F} (hP : P.Finite) {m m' : F}
    (hm : m ∈ P \ {0}) (hm' : m' ∈ P \ {0}) :
    absLogHeight₁ (m / m') ≤ ratioHeight P := by
  rw [ratioHeight_def]
  have hbdd : BddAbove
      ((fun q : F × F ↦ absLogHeight₁ (q.1 / q.2)) '' ((P \ {0}) ×ˢ (P \ {0}))) :=
    ((hP.sdiff.prod hP.sdiff).image _).bddAbove
  exact le_csSup hbdd ⟨(m, m'), ⟨hm, hm'⟩, rfl⟩

/-- For a finite set $P \subseteq F$ with $P \setminus \{0\}$ nonempty, $R(P) \le B$ holds if and
only if $h(m / m') \le B$ for all $m, m' \in P \setminus \{0\}$. -/
theorem ratioHeight_le_iff {P : Set F} {B : ℝ} (hP : P.Finite) (hne : (P \ {0}).Nonempty) :
    ratioHeight P ≤ B ↔ ∀ m ∈ P \ {0}, ∀ m' ∈ P \ {0}, absLogHeight₁ (m / m') ≤ B := by
  rw [ratioHeight_def]
  have hbdd : BddAbove
      ((fun q : F × F ↦ absLogHeight₁ (q.1 / q.2)) '' ((P \ {0}) ×ˢ (P \ {0}))) :=
    ((hP.sdiff.prod hP.sdiff).image _).bddAbove
  rw [csSup_le_iff hbdd ((hne.prod hne).image _)]
  constructor
  · intro h m hm m' hm'
    exact h _ ⟨(m, m'), ⟨hm, hm'⟩, rfl⟩
  · rintro h _ ⟨⟨m, m'⟩, ⟨hm, hm'⟩, rfl⟩
    exact h m hm m' hm'

/-- Scaling $P$ by any nonzero scalar $c \in F^\times$ leaves the ratio height $R(P)$ unchanged. -/
@[simp]
theorem ratioHeight_smul_units (c : Fˣ) (P : Set F) :
    ratioHeight ((c : F) • P) = ratioHeight P := by
  rw [ratioHeight_def, ratioHeight_def, smul_units_sdiff_zero]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_prod, Set.mem_smul_set, smul_eq_mul, Prod.exists]
  constructor
  · rintro ⟨_, _, ⟨⟨m, hm, rfl⟩, ⟨m', hm', rfl⟩⟩, rfl⟩
    refine ⟨m, m', ⟨hm, hm'⟩, ?_⟩
    rw [mul_div_mul_left m m' c.ne_zero]
  · rintro ⟨m, m', ⟨hm, hm'⟩, rfl⟩
    refine ⟨(c : F) * m, (c : F) * m', ⟨⟨m, hm, rfl⟩, ⟨m', hm', rfl⟩⟩, ?_⟩
    rw [mul_div_mul_left m m' c.ne_zero]

end RatioHeight

section RatioHeightNumberField

variable {F : Type*} [Field F] [NumberField F]

/-- **Ratio height bound for an admissible coefficient set**: if $P \subseteq F$ is
$(C_P, \kappa)$-admissible with $C_P \ge 1$ and $\kappa > 0$, then
$R(P) \le 2\log C_P + 2\kappa \log \max(2, |P \setminus \{0\}|)$. -/
theorem ratioHeight_le_of_isAdmissibleCoeffSet {C_P κ : ℝ} {P : Set F} (hCP : 1 ≤ C_P)
    (hκ : 0 < κ) (hP : IsAdmissibleCoeffSet C_P κ P) :
    ratioHeight P ≤ 2 * Real.log C_P + 2 * κ * Real.log (max 2 (P \ {0}).ncard : ℝ) := by
  rcases hP with ⟨hfin, hcard, w, hw⟩
  have hne : (P \ {0}).Nonempty := (Set.ncard_pos hfin.sdiff).mp hcard
  set Mhat : ℝ := (max 2 (P \ {0}).ncard : ℝ)
  have hM2 : 2 ≤ Mhat := le_max_left 2 _
  have hM1 : 1 ≤ Mhat := by linarith
  have hMpos : 0 < Mhat := by linarith
  have hT1 : 1 ≤ C_P * Mhat ^ κ :=
    one_le_mul_of_one_le_of_one_le hCP (Real.one_le_rpow hM1 hκ.le)
  have hhq : ∀ m ∈ P \ {0},
      absLogHeight₁ ((w : F) * m) ≤ Real.log C_P + κ * Real.log Mhat := by
    intro m hm
    obtain ⟨hint, hemb⟩ := hw m hm
    calc absLogHeight₁ ((w : F) * m)
        ≤ Real.log (C_P * Mhat ^ κ) :=
          absLogHeight₁_le_log_of_isIntegral_of_norm_le hint hT1 hemb
      _ = Real.log C_P + κ * Real.log Mhat := by
          rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hMpos κ).ne',
            Real.log_rpow hMpos]
  rw [ratioHeight_le_iff hfin hne]
  intro m hm m' hm'
  have hdiv : m / m' = ((w : F) * m) / ((w : F) * m') :=
    (mul_div_mul_left m m' w.ne_zero).symm
  rw [hdiv]
  linarith [absLogHeight₁_div_le ((w : F) * m) ((w : F) * m'), hhq m hm, hhq m' hm']

/-- For any admissible coefficient family $(P_n)$, there exists $C > 0$ such that
$R(P_n) \le C \log \max(2, |P_n \setminus \{0\}|)$ for every $n$. -/
theorem exists_ratioHeight_le_mul_log_of_isAdmissibleCoeffFamily {P : ℕ → Set F}
    (hP : IsAdmissibleCoeffFamily P) :
    ∃ C > 0, ∀ n, ratioHeight (P n) ≤ C * Real.log (max 2 (P n \ {0}).ncard : ℝ) := by
  rcases hP with ⟨C_P, hCP, κ, hκ, hall⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogCP : 0 ≤ Real.log C_P := Real.log_nonneg hCP
  refine ⟨2 * Real.log C_P / Real.log 2 + 2 * κ, by positivity, fun n ↦ ?_⟩
  set Mhat : ℝ := (max 2 (P n \ {0}).ncard : ℝ)
  have hlog_le : Real.log 2 ≤ Real.log Mhat := Real.log_le_log two_pos (le_max_left 2 _)
  have hscale : 2 * Real.log C_P ≤ (2 * Real.log C_P / Real.log 2) * Real.log Mhat := by
    calc 2 * Real.log C_P
        = (2 * Real.log C_P / Real.log 2) * Real.log 2 :=
          (div_mul_cancel₀ _ hlog2.ne').symm
      _ ≤ (2 * Real.log C_P / Real.log 2) * Real.log Mhat :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
  linarith [ratioHeight_le_of_isAdmissibleCoeffSet hCP hκ (hall n)]

end RatioHeightNumberField

/-! ### Multiplicative lattice families and torsion/basis decomposition -/

section TorsionFinite

variable {F : Type*} [Field F] [NumberField F]

/-- The torsion subgroup $\Gamma_{\mathrm{tors}}$ of any subgroup $\Gamma \le F^\times$ of a number
field is finite, since its elements inject into the Northcott sublevel set
$\{z \in F \mid h_F(z) \le 0\}$. -/
theorem finite_torsion_subgroup (Γ : Subgroup Fˣ) : Finite (CommGroup.torsion Γ) := by
  have hfin : {z : F | Height.logHeight₁ z ≤ 0}.Finite :=
    finite_setOfPred_logHeight₁_le F 0
  have hsub_fin : Finite {z : F | Height.logHeight₁ z ≤ 0} := hfin.to_subtype
  let toSublevel : CommGroup.torsion Γ → {z : F | Height.logHeight₁ z ≤ 0} := fun x ↦
    ⟨(((x : Γ) : Fˣ) : F), by
      have hfinOrd : IsOfFinOrder (((x : Γ) : Fˣ) : F) :=
        ((Units.coeHom F).comp Γ.subtype).isOfFinOrder ((CommGroup.mem_torsion _).mp x.2)
      exact ((Height.logHeight₁_eq_zero_iff _).mpr (.inr hfinOrd)).le⟩
  refine Finite.of_injective toSublevel fun x y hxy ↦ ?_
  exact Subtype.ext (Subtype.ext (Units.ext (congrArg Subtype.val hxy)))

end TorsionFinite

section LatticeSets

variable {F : Type*} [Field F]

/-- The subset of $F$ underlying a subset $G \subseteq \Gamma$ of a subgroup
$\Gamma \le F^\times$. -/
def mulLatticeSet {Γ : Subgroup Fˣ} (G : Set Γ) : Set F :=
  (fun g : Γ ↦ ((g : Fˣ) : F)) '' G

/-- Defining formula for `Papers.arxiv_2610_26737.mulLatticeSet`. -/
theorem mulLatticeSet_def {Γ : Subgroup Fˣ} (G : Set Γ) :
    mulLatticeSet G = (fun g : Γ ↦ ((g : Fˣ) : F)) '' G :=
  (rfl)

@[simp, grind =]
theorem mem_mulLatticeSet_iff {Γ : Subgroup Fˣ} {G : Set Γ} {x : F} :
    x ∈ mulLatticeSet G ↔ ∃ g ∈ G, ((g : Fˣ) : F) = x :=
  Iff.rfl

@[simp, grind =]
theorem ncard_mulLatticeSet {Γ : Subgroup Fˣ} (G : Set Γ) :
    (mulLatticeSet G).ncard = G.ncard :=
  Set.ncard_image_of_injective G (Units.val_injective.comp Subtype.val_injective)

/-- If $G \subseteq \Gamma$ is finite, then `mulLatticeSet G` is a finite subset of $F$. -/
theorem finite_mulLatticeSet {Γ : Subgroup Fˣ} {G : Set Γ} (hG : G.Finite) :
    (mulLatticeSet G).Finite :=
  hG.image _

/-- Zero never belongs to `mulLatticeSet G`, since every element of $\Gamma$ is a unit in $F$. -/
theorem zero_notMem_mulLatticeSet {Γ : Subgroup Fˣ} (G : Set Γ) :
    (0 : F) ∉ mulLatticeSet G := by
  rintro ⟨g, -, hg⟩
  exact (g : Fˣ).ne_zero hg

/-- The lattice product set $P \cdot G \subseteq F$ formed from a coefficient set $P \subseteq F$
and a multiplicative subset $G \subseteq \Gamma$. -/
def mulLatticeProd {Γ : Subgroup Fˣ} (P : Set F) (G : Set Γ) : Set F :=
  P * mulLatticeSet G

/-- Defining formula for `Papers.arxiv_2610_26737.mulLatticeProd`. -/
theorem mulLatticeProd_def {Γ : Subgroup Fˣ} (P : Set F) (G : Set Γ) :
    mulLatticeProd P G = P * mulLatticeSet G :=
  (rfl)

@[simp, grind =]
theorem mem_mulLatticeProd_iff {Γ : Subgroup Fˣ} {P : Set F} {G : Set Γ} {a : F} :
    a ∈ mulLatticeProd P G ↔ ∃ p ∈ P, ∃ g ∈ G, p * ((g : Fˣ) : F) = a := by
  rw [mulLatticeProd_def, Set.mem_mul]
  constructor
  · rintro ⟨p, hp, _, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨p, hp, g, hg, rfl⟩
  · rintro ⟨p, hp, g, hg, rfl⟩
    exact ⟨p, hp, ((g : Fˣ) : F), ⟨g, hg, rfl⟩, rfl⟩

/-- Removing $0$ from $P \cdot G$ coincides with $(P \setminus \{0\}) \cdot G$, since every element
of $\Gamma$ is a unit in $F$. -/
@[simp]
theorem sdiff_zero_mulLatticeProd {Γ : Subgroup Fˣ} (P : Set F) (G : Set Γ) :
    mulLatticeProd P G \ {0} = mulLatticeProd (P \ {0}) G := by
  ext a
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, mem_mulLatticeProd_iff]
  constructor
  · rintro ⟨⟨p, hp, g, hg, rfl⟩, ha0⟩
    exact ⟨p, ⟨hp, fun hp0 ↦ ha0 (by simp [hp0])⟩, g, hg, rfl⟩
  · rintro ⟨p, ⟨hp, hp0⟩, g, hg, rfl⟩
    exact ⟨⟨p, hp, g, hg, rfl⟩, mul_ne_zero hp0 (g : Fˣ).ne_zero⟩

/-- If $P \subseteq F$ and $G \subseteq \Gamma$ are finite, then $P \cdot G$ is finite. -/
theorem finite_mulLatticeProd {Γ : Subgroup Fˣ} {P : Set F} {G : Set Γ} (hP : P.Finite)
    (hG : G.Finite) :
    (mulLatticeProd P G).Finite :=
  hP.mul (finite_mulLatticeSet hG)

/-- If $P \subseteq F$ and $G \subseteq \Gamma$ are finite and $P \setminus \{0\}$ contains at least
one nonzero element $m$, then $|G| \le |P \cdot G|$ via the injective map $g \mapsto m g$. -/
theorem ncard_ge_of_mem_sdiff_zero {Γ : Subgroup Fˣ} {P : Set F} {G : Set Γ} {m : F}
    (hm : m ∈ P \ {0}) (hP : P.Finite) (hG : G.Finite) :
    G.ncard ≤ (mulLatticeProd P G).ncard := by
  have hm0 : m ≠ 0 := hm.2
  have hinj : Function.Injective (fun g : Γ ↦ m * ((g : Fˣ) : F)) :=
    (mul_right_injective₀ hm0).comp (Units.val_injective.comp Subtype.val_injective)
  have hsub : (fun g : Γ ↦ m * ((g : Fˣ) : F)) '' G ⊆ mulLatticeProd P G := by
    rintro _ ⟨g, hg, rfl⟩
    exact mem_mulLatticeProd_iff.mpr ⟨m, hm.1, g, hg, rfl⟩
  calc G.ncard
      = ((fun g : Γ ↦ m * ((g : Fˣ) : F)) '' G).ncard :=
        (Set.ncard_image_of_injective G hinj).symm
    _ ≤ (mulLatticeProd P G).ncard :=
        Set.ncard_le_ncard hsub (finite_mulLatticeProd hP hG)

end LatticeSets

section LatticeCoordinates

variable {F : Type*} [Field F] {Γ : Subgroup Fˣ} {ρ : ℕ}
  (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ))

/-- The integer exponent vector $\psi(\pi(g)) \in \mathbb{Z}^\rho$ of $g \in \Gamma$ with respect to
a fixed isomorphism $\psi : \Gamma / \Gamma_{\mathrm{tors}} \xrightarrow{\sim} \mathbb{Z}^\rho$. -/
def latticeExp (g : Γ) : Fin ρ → ℤ :=
  Multiplicative.toAdd (ψ (QuotientGroup.mk g))

/-- Defining formula for `Papers.arxiv_2610_26737.latticeExp`. -/
theorem latticeExp_def (g : Γ) :
    latticeExp ψ g = Multiplicative.toAdd (ψ (QuotientGroup.mk g)) :=
  (rfl)

@[simp, grind =]
theorem latticeExp_one : latticeExp ψ 1 = 0 := by
  simp [latticeExp_def]

@[simp, grind =]
theorem latticeExp_mul (g h : Γ) :
    latticeExp ψ (g * h) = latticeExp ψ g + latticeExp ψ h := by
  simp [latticeExp_def]

@[simp, grind =]
theorem latticeExp_inv (g : Γ) :
    latticeExp ψ g⁻¹ = -latticeExp ψ g := by
  simp [latticeExp_def]

@[simp, grind =]
theorem latticeExp_div (g h : Γ) :
    latticeExp ψ (g / h) = latticeExp ψ g - latticeExp ψ h := by
  rw [div_eq_mul_inv, latticeExp_mul, latticeExp_inv, sub_eq_add_neg]

@[simp, grind =]
theorem latticeExp_pow (g : Γ) (n : ℕ) :
    latticeExp ψ (g ^ n) = n • latticeExp ψ g := by
  simp [latticeExp_def]

@[simp, grind =]
theorem latticeExp_zpow (g : Γ) (k : ℤ) :
    latticeExp ψ (g ^ k) = k • latticeExp ψ g := by
  simp [latticeExp_def]

@[simp]
theorem latticeExp_prod {ι : Type*} (s : Finset ι) (f : ι → Γ) :
    latticeExp ψ (∏ a ∈ s, f a) = ∑ a ∈ s, latticeExp ψ (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, latticeExp_mul, ih, Finset.sum_insert ha]

/-- An element $g \in \Gamma$ has exponent vector $0$ if and only if
$g \in \Gamma_{\mathrm{tors}}$. -/
theorem latticeExp_eq_zero_iff (g : Γ) :
    latticeExp ψ g = 0 ↔ g ∈ CommGroup.torsion Γ := by
  change Multiplicative.toAdd (ψ (QuotientGroup.mk g)) = Multiplicative.toAdd 1 ↔
    g ∈ CommGroup.torsion Γ
  rw [Multiplicative.toAdd.injective.eq_iff, ← map_one ψ, ψ.injective.eq_iff,
    QuotientGroup.eq_one_iff]

/-- Every torsion element of $\Gamma$ maps to $0$ under `Papers.arxiv_2610_26737.latticeExp`. -/
theorem latticeExp_of_mem_torsion {g : Γ} (hg : g ∈ CommGroup.torsion Γ) :
    latticeExp ψ g = 0 :=
  (latticeExp_eq_zero_iff ψ g).mpr hg

/-- A chosen representative $\gamma_i \in \Gamma$ lifting the $i$-th standard basis vector of
$\mathbb{Z}^\rho$ along $\psi \circ \pi$. -/
noncomputable def latticeBasisGen (i : Fin ρ) : Γ :=
  (QuotientGroup.mk_surjective (ψ.symm (Multiplicative.ofAdd (Pi.single i 1)))).choose

/-- The exponent vector of $\gamma_i$ is the $i$-th standard basis vector `Pi.single i 1`. -/
@[simp, grind =]
theorem latticeExp_latticeBasisGen (i : Fin ρ) :
    latticeExp ψ (latticeBasisGen ψ i) = Pi.single i 1 := by
  have hspec : (QuotientGroup.mk (latticeBasisGen ψ i) : Γ ⧸ CommGroup.torsion Γ) =
      ψ.symm (Multiplicative.ofAdd (Pi.single i 1)) :=
    (QuotientGroup.mk_surjective _).choose_spec
  rw [latticeExp_def, hspec, MulEquiv.apply_symm_apply, toAdd_ofAdd]

/-- For any integer vector $z \in \mathbb{Z}^\rho$, the product $\prod_{i=1}^\rho \gamma_i^{z_i}$
has exponent vector $z$. -/
theorem latticeExp_prod_latticeBasisGen_zpow (z : Fin ρ → ℤ) :
    latticeExp ψ (∏ i : Fin ρ, latticeBasisGen ψ i ^ z i) = z := by
  rw [latticeExp_prod]
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- The torsion factor $\xi \in \Gamma_{\mathrm{tors}}$ in the unique decomposition
$g = \xi \prod_{i=1}^\rho \gamma_i^{z_i}$ of $g \in \Gamma$. -/
noncomputable def latticeTorsionPart (g : Γ) : CommGroup.torsion Γ :=
  ⟨g * (∏ i : Fin ρ, latticeBasisGen ψ i ^ latticeExp ψ g i)⁻¹, by
    rw [← latticeExp_eq_zero_iff ψ, latticeExp_mul, latticeExp_inv,
      latticeExp_prod_latticeBasisGen_zpow, add_neg_cancel]⟩

/-- Defining formula for the underlying element of `Papers.arxiv_2610_26737.latticeTorsionPart`. -/
theorem latticeTorsionPart_coe (g : Γ) :
    (latticeTorsionPart ψ g : Γ) =
      g * (∏ i : Fin ρ, latticeBasisGen ψ i ^ latticeExp ψ g i)⁻¹ :=
  (rfl)

/-- Every $g \in \Gamma$ factors as $g = \xi \prod_{i=1}^\rho \gamma_i^{z_i}$, where
$\xi = \mathrm{latticeTorsionPart}\,\psi\,g \in \Gamma_{\mathrm{tors}}$ and
$z = \mathrm{latticeExp}\,\psi\,g$. -/
theorem eq_latticeTorsionPart_mul_prod_zpow (g : Γ) :
    g = (latticeTorsionPart ψ g : Γ) * ∏ i : Fin ρ, latticeBasisGen ψ i ^ latticeExp ψ g i := by
  rw [latticeTorsionPart_coe, inv_mul_cancel_right]

/-- Coerced to the ambient field $F$, `latticeTorsionPart ψ g` has finite multiplicative order. -/
theorem isOfFinOrder_latticeTorsionPart (g : Γ) :
    IsOfFinOrder (((latticeTorsionPart ψ g : Γ) : Fˣ) : F) :=
  ((Units.coeHom F).comp Γ.subtype).isOfFinOrder
    ((CommGroup.mem_torsion _).mp (latticeTorsionPart ψ g).2)

/-- **Uniqueness of the torsion-basis expression**: if $g = \xi \prod_{i=1}^\rho \gamma_i^{z_i}$
with $\xi \in \Gamma_{\mathrm{tors}}$ and $z \in \mathbb{Z}^\rho$, then
$\xi = \mathrm{latticeTorsionPart}\,\psi\,g$ and $z = \mathrm{latticeExp}\,\psi\,g$. -/
theorem eq_latticeTorsionPart_and_latticeExp_of_eq {g : Γ} {ξ : CommGroup.torsion Γ}
    {z : Fin ρ → ℤ} (hg : g = (ξ : Γ) * ∏ i : Fin ρ, latticeBasisGen ψ i ^ z i) :
    ξ = latticeTorsionPart ψ g ∧ z = latticeExp ψ g := by
  have hz : z = latticeExp ψ g := by
    have hexp := congrArg (latticeExp ψ) hg
    rw [latticeExp_mul, latticeExp_of_mem_torsion ψ ξ.2, zero_add,
      latticeExp_prod_latticeBasisGen_zpow] at hexp
    exact hexp.symm
  refine ⟨Subtype.ext ?_, hz⟩
  rw [latticeTorsionPart_coe, ← hz, hg, mul_inv_cancel_right]

/-- A finite subset $G \subseteq \Gamma$ is full-dimensional at scale $Y$ with parameters
$(c_G, C_G)$ if $\psi(\pi(G)) \subseteq [-C_G Y, C_G Y]^\rho$ and $|G| \ge c_G Y^\rho$. -/
def IsMulLatticeSetAt (c_G C_G Y : ℝ) (G : Set Γ) : Prop :=
  G.Finite ∧ (∀ g ∈ G, ∀ i : Fin ρ, |(latticeExp ψ g i : ℝ)| ≤ C_G * Y) ∧
    c_G * Y ^ ρ ≤ (G.ncard : ℝ)

/-- Defining formula for `Papers.arxiv_2610_26737.IsMulLatticeSetAt`. -/
theorem isMulLatticeSetAt_def (c_G C_G Y : ℝ) (G : Set Γ) :
    IsMulLatticeSetAt ψ c_G C_G Y G =
      (G.Finite ∧ (∀ g ∈ G, ∀ i : Fin ρ, |(latticeExp ψ g i : ℝ)| ≤ C_G * Y) ∧
        c_G * Y ^ ρ ≤ (G.ncard : ℝ)) :=
  (rfl)

@[simp, grind =]
theorem isMulLatticeSetAt_iff {c_G C_G Y : ℝ} {G : Set Γ} :
    IsMulLatticeSetAt ψ c_G C_G Y G ↔
      G.Finite ∧ (∀ g ∈ G, ∀ i : Fin ρ, |(latticeExp ψ g i : ℝ)| ≤ C_G * Y) ∧
        c_G * Y ^ ρ ≤ (G.ncard : ℝ) :=
  Iff.rfl

/-- A sequence $(G_n)_{n \in \mathbb{N}}$ of subsets of $\Gamma$ is a full-dimensional
multiplicative lattice family of scales $(Y_n)$ if $Y_n \ge 2$ for all $n$ and there exist fixed
constants $c_G > 0$ and $C_G \ge 1$ such that each $G_n$ satisfies
`IsMulLatticeSetAt ψ c_G C_G (Y n) (G n)`. -/
def IsFullDimMulLatticeFamily (Y : ℕ → ℝ) (G : ℕ → Set Γ) : Prop :=
  (∀ n, 2 ≤ Y n) ∧ ∃ c_G > 0, ∃ C_G ≥ 1, ∀ n, IsMulLatticeSetAt ψ c_G C_G (Y n) (G n)

/-- Defining formula for `Papers.arxiv_2610_26737.IsFullDimMulLatticeFamily`. -/
theorem isFullDimMulLatticeFamily_def (Y : ℕ → ℝ) (G : ℕ → Set Γ) :
    IsFullDimMulLatticeFamily ψ Y G =
      ((∀ n, 2 ≤ Y n) ∧ ∃ c_G > 0, ∃ C_G ≥ 1, ∀ n, IsMulLatticeSetAt ψ c_G C_G (Y n) (G n)) :=
  (rfl)

@[simp, grind =]
theorem isFullDimMulLatticeFamily_iff {Y : ℕ → ℝ} {G : ℕ → Set Γ} :
    IsFullDimMulLatticeFamily ψ Y G ↔
      (∀ n, 2 ≤ Y n) ∧ ∃ c_G > 0, ∃ C_G ≥ 1, ∀ n, IsMulLatticeSetAt ψ c_G C_G (Y n) (G n) :=
  Iff.rfl

end LatticeCoordinates

section LatticeUpperBound

variable {F : Type*} [Field F] [NumberField F] {Γ : Subgroup Fˣ} {ρ : ℕ}
  (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ))

/-- Because each exponent vector in $[-C_G Y, C_G Y]^\rho$ has at most $|\Gamma_{\mathrm{tors}}|$
preimages in $\Gamma$, any set $G \subseteq \Gamma$ satisfying the $(c_G, C_G, Y)$-box bound with
$C_G \ge 1$ and $Y \ge 2$ satisfies $|G| \le |\Gamma_{\mathrm{tors}}| \cdot (3 C_G Y)^\rho$. -/
theorem ncard_le_of_isMulLatticeSetAt {c_G C_G Y : ℝ} {G : Set Γ} (hCG : 1 ≤ C_G)
    (hY : 2 ≤ Y) (hG : IsMulLatticeSetAt ψ c_G C_G Y G) :
    (G.ncard : ℝ) ≤ (Nat.card (CommGroup.torsion Γ) : ℝ) * (3 * C_G * Y) ^ ρ := by
  classical
  rcases hG with ⟨_, hbox, -⟩
  have htor_fin : Finite (CommGroup.torsion Γ) := finite_torsion_subgroup Γ
  let _ : Fintype (CommGroup.torsion Γ) := Fintype.ofFinite (CommGroup.torsion Γ)
  set B : ℕ := ⌊C_G * Y⌋₊
  have hCY_nonneg : 0 ≤ C_G * Y := by positivity
  let box : Finset (Fin ρ → ℤ) := Fintype.piFinset fun _ : Fin ρ ↦ Finset.Icc (-↑B) (↑B)
  set univTor : Finset (CommGroup.torsion Γ) := Finset.univ
  let encode : Γ → CommGroup.torsion Γ × (Fin ρ → ℤ) :=
    fun g ↦ (latticeTorsionPart ψ g, latticeExp ψ g)
  have hencode_inj : Function.Injective encode := by
    intro g₁ g₂ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only [encode] at h1 h2
    rw [eq_latticeTorsionPart_mul_prod_zpow ψ g₁, eq_latticeTorsionPart_mul_prod_zpow ψ g₂,
      h1, h2]
  have hmaps : encode '' G ⊆ ↑(univTor ×ˢ box) := by
    rintro _ ⟨g, hg, rfl⟩
    rw [Finset.coe_product, Set.mem_prod]
    refine ⟨Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    dsimp only [encode]
    have hi := abs_le.mp (hbox g hg i)
    have hlt_up : ((latticeExp ψ g i : ℤ) : ℝ) < ((B + 1 : ℤ) : ℝ) := by
      push_cast
      exact hi.2.trans_lt (Nat.lt_floor_add_one (C_G * Y))
    have hlt_lo : ((-latticeExp ψ g i : ℤ) : ℝ) < ((B + 1 : ℤ) : ℝ) := by
      push_cast
      exact (neg_le.mp hi.1).trans_lt (Nat.lt_floor_add_one (C_G * Y))
    have hleB : latticeExp ψ g i < (B : ℤ) + 1 := Int.cast_lt.mp hlt_up
    have hgeB : -latticeExp ψ g i < (B : ℤ) + 1 := Int.cast_lt.mp hlt_lo
    omega
  have hcard_le : G.ncard ≤ Nat.card (CommGroup.torsion Γ) * (2 * B + 1) ^ ρ := by
    calc G.ncard
        = (encode '' G).ncard := (Set.ncard_image_of_injective G hencode_inj).symm
      _ ≤ (↑(univTor ×ˢ box) : Set (CommGroup.torsion Γ × (Fin ρ → ℤ))).ncard :=
          Set.ncard_le_ncard hmaps (Finset.finite_toSet _)
      _ = Nat.card (CommGroup.torsion Γ) * (2 * B + 1) ^ ρ := by
          rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_univ,
            Nat.card_eq_fintype_card, Fintype.card_piFinset_const, Int.card_Icc]
          congr 2
          omega
  calc (G.ncard : ℝ)
      ≤ (Nat.card (CommGroup.torsion Γ) : ℝ) * ((2 * B + 1 : ℕ) : ℝ) ^ ρ := by
        exact_mod_cast hcard_le
    _ ≤ (Nat.card (CommGroup.torsion Γ) : ℝ) * (3 * C_G * Y) ^ ρ := by
        gcongr
        have hB : (B : ℝ) ≤ C_G * Y := Nat.floor_le hCY_nonneg
        have h2 : 2 ≤ C_G * Y := by nlinarith
        push_cast
        linarith

end LatticeUpperBound

end Papers.arxiv_2610_26737
