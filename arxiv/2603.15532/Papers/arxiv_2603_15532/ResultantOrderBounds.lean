module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phi Dung Hoang, Hong Duc Nguyen, "On the
   separation Łojasiewicz exponents of real analytic sets in the real plane", arXiv:2603.15532 (v2),
   https://arxiv.org/abs/2603.15532. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15532.SeparationTheorem
public import Papers.arxiv_2603_15532.EffectiveSeparation
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Resultant Contact-Order Bounds for Bivariate Polynomials

Establishes the Bézout/resultant upper bound on contact orders between distinct Puiseux roots of
bivariate polynomials and deduces the quadratic bound $\mathscr{L}_+(V_u, V_v) \le d^2$ needed in
Section 4 (`\label{section4}`) of Phi-Dung Hoang and Hong-Duc Nguyen, *On the separation Łojasiewicz
exponents of real analytic sets in the real plane* (`arXiv:2603.15532v2`), proved under standard
Lean axioms:

1. **Bivariate degree tracking (`mvToPolyXY`, `TotalDegLe`)**: embeds
   $\mathbb{R}[X_0, X_1] \hookrightarrow (\mathbb{C}[Y])[X]$ and proves that total degree in
   $(X, Y)$ passes to divisors and $X$-derivatives.
2. **Puiseux evaluation in $Y$ (`evalYHom`)**: embeds $\mathbb{C}[Y] \hookrightarrow$ Puiseux
   series via $Y \mapsto y^1$ with $0 \le \mathrm{ord}$ and $\mathrm{ord}(q(y)) \le \deg q$,
   matching formal substitution `substPuiseux (polyEval2D p) γ` when $\mathrm{ord}\,\gamma > 0$.
3. **Sylvester resultant degree bound (`natDegree_resultant_le_mul`)**:
   $\deg_Y \mathrm{Res}_X(A, B) \le d_A d_B$ for $A, B \in (\mathbb{C}[Y])[X]$ of total degrees at
   most $d_A, d_B$.
4. **Contact-order bound (`puiseuxOrder_sub_le_mul_of_roots`) and $\mathscr{L}_+$ bound**:
   $\mathrm{ord}(\gamma_1 - \gamma_2) \le d_A d_B$ for distinct Puiseux roots of irreducible
   factors, and $\mathscr{L}_+(V_u, V_v) \le d^2$ for mini-regular bivariate polynomials of degree
   $\le d$.

## Main declarations

* `Papers.«arxiv-2603.15532».mvToPolyXY`, `Papers.«arxiv-2603.15532».TotalDegLe`
* `Papers.«arxiv-2603.15532».evalYHom`
* `Papers.«arxiv-2603.15532».eval_map_evalYHom_mvToPolyXY`,
  `Papers.«arxiv-2603.15532».exists_irreducible_factor_root`
* `Papers.«arxiv-2603.15532».natDegree_resultant_le_mul`
* `Papers.«arxiv-2603.15532».puiseuxOrder_sub_le_mul_of_roots`
* `Papers.«arxiv-2603.15532».separationLojasiewiczPlus_polyEval2D_le`

## Source correspondence

* `Separation_Loj_8.tex`, Section 4 (`\label{section4}`,
  lines 410–443): algebraic resultant contact-order bound for the effective separation exponent.

## Formalization notes

None in this module.
-/

public section

open Filter HahnSeries Metric Set Topology
open scoped Polynomial

namespace Papers.arxiv_2603_15532

/-! ### 1. Bivariate Polynomial Embedding and Total Degree -/

/-- Embed bivariate real polynomials `MvPolynomial (Fin 2) ℝ` into `(Polynomial ℂ)[X]`, sending
`X 0` to the outer variable `X` and `X 1` to the inner coefficient variable `C X`. -/
noncomputable def mvToPolyXY : MvPolynomial (Fin 2) ℝ →+* (Polynomial ℂ)[X] :=
  MvPolynomial.eval₂Hom
    (Polynomial.C.comp (Polynomial.C.comp Complex.ofRealHom))
    ![Polynomial.X, Polynomial.C Polynomial.X]

/-- Defining equation for `mvToPolyXY`. -/
theorem mvToPolyXY_def :
    mvToPolyXY =
      MvPolynomial.eval₂Hom
        (Polynomial.C.comp (Polynomial.C.comp Complex.ofRealHom))
        ![Polynomial.X, Polynomial.C Polynomial.X] := by rfl

/-- Evaluation of `mvToPolyXY` on a polynomial `p`. -/
@[simp]
theorem mvToPolyXY_apply (p : MvPolynomial (Fin 2) ℝ) :
    mvToPolyXY p =
      MvPolynomial.eval₂Hom
        (Polynomial.C.comp (Polynomial.C.comp Complex.ofRealHom))
        ![Polynomial.X, Polynomial.C Polynomial.X] p := by rfl

/-- Coefficient extraction for `mvToPolyXY p` at outer degree `i` and inner degree `j`. -/
theorem coeff_coeff_mvToPolyXY (p : MvPolynomial (Fin 2) ℝ) (i j : ℕ) :
    ((mvToPolyXY p).coeff i).coeff j =
      (p.coeff (Finsupp.single 0 i + Finsupp.single 1 j) : ℂ) := by
  induction p using MvPolynomial.induction_on' with
  | add f g ihf ihg =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ihf, ihg]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, Complex.ofReal_add]
  | monomial s a =>
    have hm : mvToPolyXY (MvPolynomial.monomial s a) =
        Polynomial.C (Polynomial.C (a : ℂ) * Polynomial.X ^ s 1) * Polynomial.X ^ s 0 := by
      rw [mvToPolyXY_apply, MvPolynomial.eval₂Hom_monomial]
      have hprod : (s.prod fun k e ↦
          ((![Polynomial.X, Polynomial.C Polynomial.X] k : (Polynomial ℂ)[X]) ^ e)) =
          Polynomial.X ^ s 0 * (Polynomial.C Polynomial.X) ^ s 1 := by
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
        rfl
      rw [hprod]
      simp only [RingHom.coe_comp, Function.comp_apply, Complex.ofRealHom_eq_coe,
        ← Polynomial.C_pow, Polynomial.C_mul]
      ring
    have hs_iff : s = Finsupp.single 0 i + Finsupp.single 1 j ↔ i = s 0 ∧ j = s 1 := by
      rw [Finsupp.ext_iff, Fin.forall_fin_two]
      simp [eq_comm]
    rw [hm, Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i = s 0
    · by_cases hj : j = s 1
      · have hs : s = Finsupp.single 0 i + Finsupp.single 1 j := hs_iff.mpr ⟨hi, hj⟩
        rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hi nh), Polynomial.coeff_C_mul_X_pow,
          ite_eq_left_iff.mpr (fun nh ↦ absurd hj nh),
          MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun nh ↦ absurd hs nh)]
      · have hs : s ≠ Finsupp.single 0 i + Finsupp.single 1 j := fun h ↦ hj (hs_iff.mp h).2
        rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hi nh), Polynomial.coeff_C_mul_X_pow,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
          MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hs),
          Complex.ofReal_zero]
    · have hs : s ≠ Finsupp.single 0 i + Finsupp.single 1 j := fun h ↦ hi (hs_iff.mp h).1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), Polynomial.coeff_zero,
        MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hs),
        Complex.ofReal_zero]

/-- `mvToPolyXY` is injective on zero: `mvToPolyXY p = 0 ↔ p = 0`. -/
theorem mvToPolyXY_eq_zero_iff (p : MvPolynomial (Fin 2) ℝ) : mvToPolyXY p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext s
  have hs : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
    ext k; fin_cases k <;> simp
  have hc := coeff_coeff_mvToPolyXY p (s 0) (s 1)
  rw [h, Polynomial.coeff_zero, Polynomial.coeff_zero, ← hs] at hc
  exact Complex.ofReal_eq_zero.mp hc.symm

/-- Predicate asserting that every nonzero monomial `(i, j)` of `P : (Polynomial ℂ)[X]` has
total degree `i + j ≤ d`. -/
def TotalDegLe (P : (Polynomial ℂ)[X]) (d : ℕ) : Prop :=
  ∀ i j : ℕ, (P.coeff i).coeff j ≠ 0 → i + j ≤ d

/-- Defining characterization of `TotalDegLe`. -/
theorem totalDegLe_iff (P : (Polynomial ℂ)[X]) (d : ℕ) :
    TotalDegLe P d ↔ ∀ i j : ℕ, (P.coeff i).coeff j ≠ 0 → i + j ≤ d := Iff.rfl

private noncomputable def totalXYDeg (P : (Polynomial ℂ)[X]) : ℕ :=
  P.support.sup fun i ↦ i + (P.coeff i).natDegree

private theorem totalDegLe_iff_totalXYDeg_le (P : (Polynomial ℂ)[X]) (d : ℕ) :
    TotalDegLe P d ↔ totalXYDeg P ≤ d := by
  constructor
  · intro h
    refine Finset.sup_le fun i hi ↦ h i (P.coeff i).natDegree ?_
    exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hi)
  · intro h i j hij
    have hi_ne : P.coeff i ≠ 0 := fun h0 ↦ hij (by simp [h0])
    have hj_le : j ≤ (P.coeff i).natDegree := Polynomial.le_natDegree_of_ne_zero hij
    have hi_le : i + (P.coeff i).natDegree ≤ totalXYDeg P :=
      Finset.le_sup (f := fun k ↦ k + (P.coeff k).natDegree) (Polynomial.mem_support_iff.mpr hi_ne)
    omega

private theorem totalXYDeg_mul_ge {A B : (Polynomial ℂ)[X]} (hA : A ≠ 0) (hB : B ≠ 0) :
    totalXYDeg A + totalXYDeg B ≤ totalXYDeg (A * B) := by
  classical
  let fA : ℕ → ℕ := fun i ↦ i + (A.coeff i).natDegree
  let fB : ℕ → ℕ := fun j ↦ j + (B.coeff j).natDegree
  have hSA_supp : A.support.Nonempty := Polynomial.support_nonempty.mpr hA
  have hSB_supp : B.support.Nonempty := Polynomial.support_nonempty.mpr hB
  let S_A := A.support.filter fun i ↦ fA i = totalXYDeg A
  let S_B := B.support.filter fun j ↦ fB j = totalXYDeg B
  have hSA : S_A.Nonempty := by
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hSA_supp fA
    refine ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩⟩
    change fA i = A.support.sup fA
    rw [← Finset.sup'_eq_sup hSA_supp, heq]
  have hSB : S_B.Nonempty := by
    obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup' hSB_supp fB
    refine ⟨j, Finset.mem_filter.mpr ⟨hj, ?_⟩⟩
    change fB j = B.support.sup fB
    rw [← Finset.sup'_eq_sup hSB_supp, heq]
  let i_A := S_A.max' hSA
  let i_B := S_B.max' hSB
  have hiA_mem := Finset.mem_filter.mp (Finset.max'_mem S_A hSA)
  have hiB_mem := Finset.mem_filter.mp (Finset.max'_mem S_B hSB)
  have hiA_ne : A.coeff i_A ≠ 0 := Polynomial.mem_support_iff.mp hiA_mem.1
  have hiB_ne : B.coeff i_B ≠ 0 := Polynomial.mem_support_iff.mp hiB_mem.1
  let q₀ := A.coeff i_A * B.coeff i_B
  have hq₀_ne : q₀ ≠ 0 := mul_ne_zero hiA_ne hiB_ne
  have hq₀_deg : q₀.natDegree = (A.coeff i_A).natDegree + (B.coeff i_B).natDegree :=
    Polynomial.natDegree_mul hiA_ne hiB_ne
  let R := ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (i_A + i_B)).erase (i_A, i_B),
    A.coeff p.1 * B.coeff p.2
  have hcoeff_eq : (A * B).coeff (i_A + i_B) = q₀ + R := by
    have hmem : (i_A, i_B) ∈ Finset.HasAntidiagonal.antidiagonal (i_A + i_B) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
  have hR_lt : ∀ p ∈ (Finset.HasAntidiagonal.antidiagonal (i_A + i_B)).erase (i_A, i_B),
      A.coeff p.1 * B.coeff p.2 ≠ 0 → (A.coeff p.1 * B.coeff p.2).natDegree < q₀.natDegree := by
    intro p hp hne
    obtain ⟨hp_ne, hp_mem⟩ := Finset.mem_erase.mp hp
    have hsum : p.1 + p.2 = i_A + i_B := Finset.HasAntidiagonal.mem_antidiagonal.mp hp_mem
    have hp1_ne : A.coeff p.1 ≠ 0 := left_ne_zero_of_mul hne
    have hp2_ne : B.coeff p.2 ≠ 0 := right_ne_zero_of_mul hne
    have hp1_supp : p.1 ∈ A.support := Polynomial.mem_support_iff.mpr hp1_ne
    have hp2_supp : p.2 ∈ B.support := Polynomial.mem_support_iff.mpr hp2_ne
    have hp1_le : fA p.1 ≤ fA i_A :=
      (Finset.le_sup (f := fA) hp1_supp).trans_eq hiA_mem.2.symm
    have hp2_le : fB p.2 ≤ fB i_B :=
      (Finset.le_sup (f := fB) hp2_supp).trans_eq hiB_mem.2.symm
    have hlt_side : p.1 + p.2 + (A.coeff p.1).natDegree + (B.coeff p.2).natDegree <
        i_A + i_B + q₀.natDegree := by
      have hgt : i_A < p.1 ∨ i_B < p.2 := by
        by_contra hnot; push Not at hnot; apply hp_ne; ext <;> dsimp only <;> omega
      rcases hgt with h1 | h2
      · have hstrict : fA p.1 < fA i_A := lt_of_le_of_ne hp1_le fun heq ↦ not_le_of_gt h1
          (Finset.le_max' S_A p.1 (Finset.mem_filter.mpr ⟨hp1_supp, heq.trans hiA_mem.2⟩))
        dsimp only [fA, fB] at hstrict hp2_le; omega
      · have hstrict : fB p.2 < fB i_B := lt_of_le_of_ne hp2_le fun heq ↦ not_le_of_gt h2
          (Finset.le_max' S_B p.2 (Finset.mem_filter.mpr ⟨hp2_supp, heq.trans hiB_mem.2⟩))
        dsimp only [fA, fB] at hstrict hp1_le; omega
    rw [Polynomial.natDegree_mul hp1_ne hp2_ne]; omega
  have hR_deg_of_ne : R ≠ 0 → R.natDegree < q₀.natDegree := by
    intro hR0
    by_cases hq0 : q₀.natDegree = 0
    · exfalso; apply hR0
      refine Finset.sum_eq_zero fun p hp ↦ by_contra fun hne ↦ ?_
      have := hR_lt p hp hne; omega
    · refine (Polynomial.natDegree_sum_le_of_forall_le
        ((Finset.HasAntidiagonal.antidiagonal (i_A + i_B)).erase (i_A, i_B))
        (n := q₀.natDegree - 1) (fun p ↦ A.coeff p.1 * B.coeff p.2) fun p hp ↦ ?_).trans_lt
        (Nat.sub_lt (Nat.pos_of_ne_zero hq0) zero_lt_one)
      by_cases hne : A.coeff p.1 * B.coeff p.2 = 0
      · simp [hne]
      · have := hR_lt p hp hne; omega
  have hAB_ne : (A * B).coeff (i_A + i_B) ≠ 0 := by
    by_cases hR0 : R = 0
    · rw [hcoeff_eq, hR0, add_zero]; exact hq₀_ne
    · have hR_deg := hR_deg_of_ne hR0
      intro h0
      have hneg : R = -q₀ := eq_neg_of_add_eq_zero_right (hcoeff_eq ▸ h0)
      rw [hneg, Polynomial.natDegree_neg] at hR_deg
      exact lt_irrefl _ hR_deg
  have hAB_deg : ((A * B).coeff (i_A + i_B)).natDegree = q₀.natDegree := by
    by_cases hR0 : R = 0
    · rw [hcoeff_eq, hR0, add_zero]
    · rw [hcoeff_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (hR_deg_of_ne hR0)]
  have hle_sup := Finset.le_sup (f := fun k ↦ k + ((A * B).coeff k).natDegree)
    (Polynomial.mem_support_iff.mpr hAB_ne)
  change i_A + i_B + ((A * B).coeff (i_A + i_B)).natDegree ≤ totalXYDeg (A * B) at hle_sup
  rw [hAB_deg, hq₀_deg] at hle_sup
  have hsum_eq : totalXYDeg A + totalXYDeg B =
      i_A + i_B + ((A.coeff i_A).natDegree + (B.coeff i_B).natDegree) := by
    have h1 : fA i_A = totalXYDeg A := hiA_mem.2
    have h2 : fB i_B = totalXYDeg B := hiB_mem.2
    dsimp only [fA, fB] at h1 h2; omega
  omega

/-- If `p : MvPolynomial (Fin 2) ℝ` has `totalDegree ≤ d`, then `TotalDegLe (mvToPolyXY p) d`. -/
theorem totalDegLe_mvToPolyXY {p : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : p.totalDegree ≤ d) :
    TotalDegLe (mvToPolyXY p) d := by
  intro i j hij
  rw [coeff_coeff_mvToPolyXY] at hij
  have hsupp : Finsupp.single 0 i + Finsupp.single 1 j ∈ p.support :=
    MvPolynomial.mem_support_iff.mpr (Complex.ofReal_ne_zero.mp hij)
  have hsum := (MvPolynomial.le_totalDegree hsupp).trans hd
  have hval : ((Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j).sum fun _ e ↦ e) = i + j := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  rw [hval] at hsum; exact hsum

/-- `TotalDegLe` passes to nonzero divisors: if `A ∣ P`, `P ≠ 0`, and `TotalDegLe P d`, then
`TotalDegLe A d`. -/
theorem totalDegLe_of_dvd {A P : (Polynomial ℂ)[X]} {d : ℕ}
    (hdvd : A ∣ P) (hP0 : P ≠ 0) (hP : TotalDegLe P d) : TotalDegLe A d := by
  obtain ⟨B, rfl⟩ := hdvd
  have hA0 : A ≠ 0 := left_ne_zero_of_mul hP0
  have hB0 : B ≠ 0 := right_ne_zero_of_mul hP0
  rw [totalDegLe_iff_totalXYDeg_le] at hP ⊢
  exact (Nat.le_add_right _ _).trans ((totalXYDeg_mul_ge hA0 hB0).trans hP)

/-- `TotalDegLe` is preserved by the formal derivative in `X`. -/
theorem totalDegLe_derivative {P : (Polynomial ℂ)[X]} {d : ℕ} (hP : TotalDegLe P d) :
    TotalDegLe P.derivative d := by
  intro i j hij
  rw [Polynomial.coeff_derivative] at hij
  have heq : (P.coeff (i + 1) * ((i : Polynomial ℂ) + 1)).coeff j =
      (P.coeff (i + 1)).coeff j * ((i + 1 : ℕ) : ℂ) := by
    rw [← Nat.cast_add_one, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, mul_comm]
  rw [heq] at hij
  have hnz : (P.coeff (i + 1)).coeff j ≠ 0 := left_ne_zero_of_mul hij
  have hle := hP (i + 1) j hnz
  omega

private theorem natDegree_le_of_totalDegLe {P : (Polynomial ℂ)[X]} {d : ℕ}
    (hP : TotalDegLe P d) : P.natDegree ≤ d := by
  by_cases hP0 : P = 0
  · simp [hP0]
  · have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hcoeff : (P.coeff P.natDegree).coeff (P.coeff P.natDegree).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hlead
    have hle := hP P.natDegree (P.coeff P.natDegree).natDegree hcoeff
    omega

/-! ### 2. Evaluation in `Y` into `PuiseuxSeries` -/

/-- Ring homomorphism `Polynomial ℂ →+* PuiseuxSeries` evaluating `Y` at `puiseuxY`. -/
noncomputable def evalYHom : Polynomial ℂ →+* PuiseuxSeries :=
  Polynomial.eval₂RingHom (algebraMap ℂ PuiseuxSeries) puiseuxY

/-- Defining equation for `evalYHom`. -/
theorem evalYHom_def :
    evalYHom = Polynomial.eval₂RingHom (algebraMap ℂ PuiseuxSeries) puiseuxY := by rfl

/-- Evaluation formula for `evalYHom`. -/
theorem evalYHom_apply (q : Polynomial ℂ) :
    evalYHom q = Polynomial.eval₂RingHom (algebraMap ℂ PuiseuxSeries) puiseuxY q := by rfl

private theorem puiseuxCoeff_evalYHom_eq_sum (q : Polynomial ℂ) (r : ℚ) :
    puiseuxCoeff (evalYHom q) r =
      ∑ j ∈ q.support, if (j : ℚ) = r then q.coeff j else 0 := by
  rw [evalYHom_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  have hterm : ∀ j : ℕ,
      (algebraMap ℂ PuiseuxSeries) (q.coeff j) * puiseuxY ^ j =
        TauCeti.puiseuxField.single ℂ (j : ℚ) (q.coeff j) := by
    intro j
    rw [show puiseuxY = TauCeti.puiseuxField.single ℂ 1 1 from rfl,
      TauCeti.puiseuxField.single_pow, mul_one, one_pow,
      TauCeti.puiseuxField.algebraMap_mul_single, mul_one]
  rw [puiseuxCoeff_def, AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hterm j, TauCeti.puiseuxField.coe_single, HahnSeries.coeff_single]
  by_cases hjr : (j : ℚ) = r
  · subst r; simp
  · simp [hjr, Ne.symm hjr]

/-- For `j : ℕ`, the `j`-th coefficient of `evalYHom q` is `q.coeff j`. -/
@[simp]
theorem puiseuxCoeff_evalYHom_natCast (q : Polynomial ℂ) (j : ℕ) :
    puiseuxCoeff (evalYHom q) (j : ℚ) = q.coeff j := by
  rw [puiseuxCoeff_evalYHom_eq_sum]
  have hinj : ∀ k : ℕ, (k : ℚ) = (j : ℚ) ↔ k = j := fun k ↦ Nat.cast_inj
  simp_rw [hinj]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Polynomial.notMem_support_iff.mp h).symm

/-- Every coefficient of `evalYHom q` at a non-natural rational exponent vanishes. -/
theorem puiseuxCoeff_evalYHom_of_forall_ne (q : Polynomial ℂ) {r : ℚ}
    (hr : ∀ j : ℕ, (j : ℚ) ≠ r) :
    puiseuxCoeff (evalYHom q) r = 0 := by
  rw [puiseuxCoeff_evalYHom_eq_sum]
  exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hr j)

/-- `evalYHom : Polynomial ℂ →+* PuiseuxSeries` is injective. -/
theorem evalYHom_injective : Function.Injective evalYHom := by
  intro q₁ q₂ h
  ext j
  rw [← puiseuxCoeff_evalYHom_natCast q₁ j, ← puiseuxCoeff_evalYHom_natCast q₂ j, h]

/-- Every element in the image of `evalYHom` has nonnegative Puiseux order. -/
theorem zero_le_puiseuxOrder_evalYHom (q : Polynomial ℂ) :
    (0 : WithTop ℚ) ≤ puiseuxOrder (evalYHom q) := by
  change ((0 : ℚ) : WithTop ℚ) ≤ _
  rw [coe_le_puiseuxOrder_iff]
  intro r hr
  exact puiseuxCoeff_evalYHom_of_forall_ne q fun j h ↦ by
    have : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
    linarith

/-- If `q ≠ 0`, then `puiseuxOrder (evalYHom q) ≤ q.natDegree`. -/
theorem puiseuxOrder_evalYHom_le_natDegree {q : Polynomial ℂ} (hq : q ≠ 0) :
    puiseuxOrder (evalYHom q) ≤ (q.natDegree : WithTop ℚ) := by
  change puiseuxOrder (evalYHom q) ≤ ((q.natDegree : ℚ) : WithTop ℚ)
  refine puiseuxOrder_le_of_coeff_ne_zero ?_
  rw [puiseuxCoeff_evalYHom_natCast]
  exact Polynomial.leadingCoeff_ne_zero.mpr hq

/-! ### 3. Substitution Bridge and UFD Factor Extraction -/

private theorem analyticAt_polyEval2D (p : MvPolynomial (Fin 2) ℝ) :
    AnalyticAt ℝ (Function.uncurry (polyEval2D p)) (0, 0) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    change AnalyticAt ℝ (fun _ : ℝ × ℝ ↦ polyEval2D (MvPolynomial.C a) _ _) (0, 0)
    simpa [polyEval2D_C] using analyticAt_const
  | add f g ihf ihg =>
    have hfun : Function.uncurry (polyEval2D (f + g)) =
        Function.uncurry (polyEval2D f) + Function.uncurry (polyEval2D g) := by
      ext ⟨x, y⟩; exact polyEval2D_add f g x y
    rw [hfun]
    exact ihf.add ihg
  | mul_X f i ih =>
    fin_cases i
    · change AnalyticAt ℝ (Function.uncurry (polyEval2D (f * MvPolynomial.X 0))) (0, 0)
      have hfun : Function.uncurry (polyEval2D (f * MvPolynomial.X 0)) =
          Function.uncurry (polyEval2D f) * fun p : ℝ × ℝ ↦ p.1 := by
        ext ⟨x, y⟩; rw [Function.uncurry_apply_pair, polyEval2D_mul, polyEval2D_X_zero]; rfl
      rw [hfun]
      exact ih.mul analyticAt_fst
    · change AnalyticAt ℝ (Function.uncurry (polyEval2D (f * MvPolynomial.X 1))) (0, 0)
      have hfun : Function.uncurry (polyEval2D (f * MvPolynomial.X 1)) =
          Function.uncurry (polyEval2D f) * fun p : ℝ × ℝ ↦ p.2 := by
        ext ⟨x, y⟩; rw [Function.uncurry_apply_pair, polyEval2D_mul, polyEval2D_X_one]; rfl
      rw [hfun]
      exact ih.mul analyticAt_snd

private theorem substPuiseux_snd (ϕ : PuiseuxSeries) :
    substPuiseux (fun _ y ↦ y) ϕ = puiseuxY := by
  have ht01 : taylorCoeff2D (fun _ y ↦ y) 0 1 = 1 := by simp [taylorCoeff2D_def]
  have ht_other : ∀ i j : ℕ, ¬ (i = 0 ∧ j = 1) → taylorCoeff2D (fun _ y ↦ y) i j = 0 := by
    intro i j hne
    by_cases hi0 : i = 0
    · subst hi0
      cases j with
      | zero => simp [taylorCoeff2D_def]
      | succ j' =>
        simp [taylorCoeff2D_def, iteratedDeriv_succ', iteratedDeriv_const,
          show j' ≠ 0 from fun h0 ↦ hne ⟨rfl, by omega⟩]
    · simp [taylorCoeff2D_def, iteratedDeriv_const, hi0]
  ext q
  rw [substPuiseux_def, puiseuxCoeff_shiftSeries, shiftCoeffAt_def]
  by_cases hq1 : q = 1
  · subst hq1
    have hB : 1 ≤ substTruncationBound ϕ 1 := by
      rw [substTruncationBound_def, one_mul]
      have hceil : 1 ≤ Int.ceil ((puiseuxCommonDen ϕ : ℕ) : ℚ) :=
        Int.one_le_ceil_iff.mpr (Nat.cast_pos.mpr (puiseuxCommonDen ϕ).pos)
      omega
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 1]
      · rw [ht01, Nat.sub_zero, pow_zero, one_mul, pow_one,
          show puiseuxY = TauCeti.puiseuxField.single ℂ 1 1 from rfl, puiseuxCoeff_single]
        simp
      · intro j _ hj1
        rw [ht_other 0 j (fun h ↦ hj1 h.2)]; simp
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hB)) hnot
    · intro i _ hi0
      exact Finset.sum_eq_zero fun j _ ↦ by rw [ht_other i j (fun h ↦ hi0 h.1)]; simp
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩) hnot
  · have hcoeff0 : puiseuxCoeff puiseuxY q = 0 := by
      rw [show puiseuxY = TauCeti.puiseuxField.single ℂ 1 1 from rfl, puiseuxCoeff_single,
        ite_eq_right_iff.mpr (fun nh ↦ absurd nh.symm hq1)]
    rw [hcoeff0]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h01 : i = 0 ∧ j = 1
    · rcases h01 with ⟨rfl, rfl⟩
      rw [Nat.sub_zero, pow_zero, one_mul, pow_one, hcoeff0, mul_zero]
    · rw [ht_other i j h01]; simp

/-- When `0 < puiseuxOrder γ`, evaluating `(mvToPolyXY p).map evalYHom` at `γ` coincides with
formal Puiseux substitution `substPuiseux (polyEval2D p) γ`. -/
theorem eval_map_evalYHom_mvToPolyXY (p : MvPolynomial (Fin 2) ℝ) {γ : PuiseuxSeries}
    (hγ : (0 : WithTop ℚ) < puiseuxOrder γ) :
    ((mvToPolyXY p).map evalYHom).eval γ = substPuiseux (polyEval2D p) γ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hpoly : mvToPolyXY (MvPolynomial.C a) = Polynomial.C (Polynomial.C (a : ℂ)) := by
      simp [mvToPolyXY_apply]
    rw [hpoly, Polynomial.map_C, Polynomial.eval_C, evalYHom_apply, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C]
    have h1 : (1 : PuiseuxSeries) = TauCeti.puiseuxField.single ℂ 0 1 := by
      ext q; simp [puiseuxCoeff_def, HahnSeries.coeff_one]
    have halg : algebraMap ℂ PuiseuxSeries (a : ℂ) =
        TauCeti.puiseuxField.single ℂ 0 (a : ℂ) := by
      rw [← mul_one (algebraMap ℂ PuiseuxSeries (a : ℂ)), h1,
        TauCeti.puiseuxField.algebraMap_mul_single, mul_one]
    have hfun : polyEval2D (MvPolynomial.C a) = fun _ _ ↦ a := by
      ext x y; exact polyEval2D_C a x y
    rw [halg, hfun]
    exact (substPuiseux_const a γ).symm
  | add f g ihf ihg =>
    have hfun : polyEval2D (f + g) = fun x y ↦ polyEval2D f x y + polyEval2D g x y := by
      ext x y; exact polyEval2D_add f g x y
    rw [map_add, Polynomial.map_add, Polynomial.eval_add, ihf, ihg, hfun,
      substPuiseux_add (analyticAt_polyEval2D f) (analyticAt_polyEval2D g) γ]
  | mul_X f i ih =>
    have hfun : polyEval2D (f * MvPolynomial.X i) =
        fun x y ↦ polyEval2D f x y * polyEval2D (MvPolynomial.X i) x y := by
      ext x y; exact polyEval2D_mul f (MvPolynomial.X i) x y
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, ih, hfun,
      substPuiseux_mul (polyEval2D f) (polyEval2D (MvPolynomial.X i))
        (analyticAt_polyEval2D f) (analyticAt_polyEval2D (MvPolynomial.X i)) hγ]
    congr 1
    fin_cases i
    · change ((mvToPolyXY (MvPolynomial.X 0)).map evalYHom).eval γ =
          substPuiseux (polyEval2D (MvPolynomial.X 0)) γ
      have hx : mvToPolyXY (MvPolynomial.X 0) = Polynomial.X := by simp [mvToPolyXY_apply]
      have hfunx : polyEval2D (MvPolynomial.X 0) = fun x _ ↦ x := by
        ext x y; exact polyEval2D_X_zero x y
      rw [hx, Polynomial.map_X, Polynomial.eval_X, hfunx]
      exact (substPuiseux_fst hγ).symm
    · change ((mvToPolyXY (MvPolynomial.X 1)).map evalYHom).eval γ =
          substPuiseux (polyEval2D (MvPolynomial.X 1)) γ
      have hy : mvToPolyXY (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
        simp [mvToPolyXY_apply]
      have hfuny : polyEval2D (MvPolynomial.X 1) = fun _ y ↦ y := by
        ext x y; exact polyEval2D_X_one x y
      rw [hy, Polynomial.map_C, Polynomial.eval_C, evalYHom_apply, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, hfuny]
      exact (substPuiseux_snd γ).symm

/-- Every Puiseux root `γ` (`0 < puiseuxOrder γ`) of a nonzero polynomial
`p : MvPolynomial (Fin 2) ℝ` of total degree at most `d` is a root of `(A.map evalYHom)` for
some irreducible factor `A` of `mvToPolyXY p` with `1 ≤ A.natDegree` and `TotalDegLe A d`. -/
theorem exists_irreducible_factor_root {p : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hp0 : p ≠ 0) (hd : p.totalDegree ≤ d) {γ : PuiseuxSeries}
    (hγ_pos : (0 : WithTop ℚ) < puiseuxOrder γ)
    (hγ_root : substPuiseux (polyEval2D p) γ = 0) :
    ∃ A : (Polynomial ℂ)[X],
      Irreducible A ∧ 1 ≤ A.natDegree ∧ TotalDegLe A d ∧ (A.map evalYHom).IsRoot γ := by
  classical
  let P : (Polynomial ℂ)[X] := mvToPolyXY p
  have hP0 : P ≠ 0 := (mvToPolyXY_eq_zero_iff p).not.mpr hp0
  have hP_deg : TotalDegLe P d := totalDegLe_mvToPolyXY hd
  have hP_eval : (P.map evalYHom).eval γ = 0 := by
    rw [eval_map_evalYHom_mvToPolyXY p hγ_pos, hγ_root]
  obtain ⟨u, hu_eq⟩ := UniqueFactorizationMonoid.factors_prod hP0
  have hmap_eq : P.map evalYHom =
      (u.1.map evalYHom) *
        ((UniqueFactorizationMonoid.factors P).map (Polynomial.map evalYHom)).prod := by
    conv_lhs => rw [← hu_eq, mul_comm, Polynomial.map_mul, Polynomial.map_multiset_prod]
  rw [hmap_eq, Polynomial.eval_mul, Polynomial.eval_multiset_prod, Multiset.map_map] at hP_eval
  have hu_ne : (u.1.map evalYHom).eval γ ≠ 0 := by
    have hu' : IsUnit ((u.1.map evalYHom).eval γ) :=
      IsUnit.map (Polynomial.evalRingHom γ) (IsUnit.map (Polynomial.mapRingHom evalYHom) u.isUnit)
    exact hu'.ne_zero
  have hprod0 : ((UniqueFactorizationMonoid.factors P).map
      fun a ↦ (a.map evalYHom).eval γ).prod = 0 := (mul_eq_zero.mp hP_eval).resolve_left hu_ne
  rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod0
  obtain ⟨A, hA_mem, hAz⟩ := hprod0
  have hA_irr : Irreducible A := UniqueFactorizationMonoid.irreducible_of_factor A hA_mem
  have hA_dvd : A ∣ P := by
    rw [← hu_eq]
    exact dvd_mul_of_dvd_left (Multiset.dvd_prod hA_mem) _
  have hA_deg : TotalDegLe A d := totalDegLe_of_dvd hA_dvd hP0 hP_deg
  have hA_root : (A.map evalYHom).IsRoot γ := by
    change (A.map evalYHom).eval γ = 0; exact hAz
  have hA1 : 1 ≤ A.natDegree := by
    by_contra hlt
    push Not at hlt
    have hdeg0 : A.natDegree = 0 := Nat.lt_one_iff.mp hlt
    have hAC : A = Polynomial.C (A.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : A.coeff 0 ≠ 0 := fun h0 ↦ hA_irr.ne_zero (by rw [hAC, h0, Polynomial.C_0])
    have hev : (A.map evalYHom).eval γ = evalYHom (A.coeff 0) := by
      conv_lhs => rw [hAC, Polynomial.map_C, Polynomial.eval_C]
    rw [Polynomial.IsRoot.def, hev] at hA_root
    exact hc0 (evalYHom_injective (hA_root.trans (map_zero evalYHom).symm))
  exact ⟨A, hA_irr, hA1, hA_deg, hA_root⟩

/-! ### 4. Sylvester Resultant Degree Bound -/

private theorem natDegree_sylvester_entry_le {A B : (Polynomial ℂ)[X]} {d_A d_B m n : ℕ}
    (hA : TotalDegLe A d_A) (hB : TotalDegLe B d_B)
    (i j : Fin (m + n)) (hne : A.sylvester B m n i j ≠ 0) :
    ((A.sylvester B m n i j).natDegree : ℤ) ≤
      j.addCases (fun j₁ ↦ (d_B : ℤ) + (j₁ : ℤ) - (i : ℤ))
        (fun j₂ ↦ (d_A : ℤ) + (j₂ : ℤ) - (i : ℤ)) := by
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc] at hne ⊢
    by_cases hmem : (j₁ : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) ≤ (j₁ : ℕ) + n
    · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hmem nh)] at hne ⊢
      have hc : (B.coeff ((i : ℕ) - (j₁ : ℕ))).coeff
          (B.coeff ((i : ℕ) - (j₁ : ℕ))).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hne
      have hle := hB ((i : ℕ) - (j₁ : ℕ)) (B.coeff ((i : ℕ) - (j₁ : ℕ))).natDegree hc
      have hsub : (((i : ℕ) - (j₁ : ℕ) : ℕ) : ℤ) = (i : ℤ) - (j₁ : ℤ) :=
        Int.ofNat_sub hmem.1
      omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem)] at hne; exact absurd rfl hne
  | right j₂ =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc] at hne ⊢
    by_cases hmem : (j₂ : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) ≤ (j₂ : ℕ) + m
    · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hmem nh)] at hne ⊢
      have hc : (A.coeff ((i : ℕ) - (j₂ : ℕ))).coeff
          (A.coeff ((i : ℕ) - (j₂ : ℕ))).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hne
      have hle := hA ((i : ℕ) - (j₂ : ℕ)) (A.coeff ((i : ℕ) - (j₂ : ℕ))).natDegree hc
      have hsub : (((i : ℕ) - (j₂ : ℕ) : ℕ) : ℤ) = (i : ℤ) - (j₂ : ℤ) :=
        Int.ofNat_sub hmem.1
      omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem)] at hne; exact absurd rfl hne

/-- If `A, B : (Polynomial ℂ)[X]` have total degrees at most `d_A, d_B` with `m ≤ d_A` and
`n ≤ d_B`, then `(A.resultant B m n).natDegree ≤ d_A * d_B`. -/
theorem natDegree_resultant_le_mul {A B : (Polynomial ℂ)[X]} {d_A d_B m n : ℕ}
    (hA : TotalDegLe A d_A) (hB : TotalDegLe B d_B) (hm : m ≤ d_A) (hn : n ≤ d_B) :
    (A.resultant B m n).natDegree ≤ d_A * d_B := by
  rw [Polynomial.resultant, Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ (n := d_A * d_B)
    (fun σ : Equiv.Perm (Fin (m + n)) ↦
      (Equiv.Perm.sign σ : ℤˣ) • ∏ i : Fin (m + n), A.sylvester B m n (σ i) i)
    fun σ _ ↦ ?_
  let t : Polynomial ℂ := ∏ i : Fin (m + n), A.sylvester B m n (σ i) i
  have hunit : ((Equiv.Perm.sign σ : ℤˣ) • t).natDegree ≤ t.natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul]
    · rw [h, Units.neg_smul, one_smul, Polynomial.natDegree_neg]
  refine hunit.trans ?_
  by_cases hprod0 : t = 0
  · simp [hprod0]
  have hfactors : ∀ i : Fin (m + n), A.sylvester B m n (σ i) i ≠ 0 := fun i hi ↦
    hprod0 (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have hdeg_z : (t.natDegree : ℤ) ≤ (d_A * d_B : ℕ) := by
    have hle_sum : (t.natDegree : ℤ) ≤
        ∑ i : Fin (m + n), ((A.sylvester B m n (σ i) i).natDegree : ℤ) := by
      exact_mod_cast Polynomial.natDegree_prod_le Finset.univ fun i ↦ A.sylvester B m n (σ i) i
    refine hle_sum.trans ?_
    have hsum_bd : (∑ i : Fin (m + n), ((A.sylvester B m n (σ i) i).natDegree : ℤ)) ≤
        ∑ i : Fin (m + n),
          i.addCases (fun j₁ ↦ (d_B : ℤ) + (j₁ : ℤ) - ((σ i : ℕ) : ℤ))
            (fun j₂ ↦ (d_A : ℤ) + (j₂ : ℤ) - ((σ i : ℕ) : ℤ)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := natDegree_sylvester_entry_le hA hB (σ i) i (hfactors i)
      induction i using Fin.addCases with
      | left j₁ => simpa using hi
      | right j₂ => simpa using hi
    have hrhs_eq : (∑ i : Fin (m + n),
        i.addCases (fun j₁ ↦ (d_B : ℤ) + (j₁ : ℤ) - ((σ i : ℕ) : ℤ))
          (fun j₂ ↦ (d_A : ℤ) + (j₂ : ℤ) - ((σ i : ℕ) : ℤ))) =
        (m : ℤ) * (d_B : ℤ) + (n : ℤ) * (d_A : ℤ) - (m : ℤ) * (n : ℤ) := by
      have hsplit1 : (∑ i : Fin (m + n),
          i.addCases (fun j₁ ↦ (d_B : ℤ) + (j₁ : ℤ) - ((σ i : ℕ) : ℤ))
            (fun j₂ ↦ (d_A : ℤ) + (j₂ : ℤ) - ((σ i : ℕ) : ℤ))) =
          (∑ i : Fin (m + n), i.addCases (fun j₁ ↦ (d_B : ℤ) + (j₁ : ℤ))
            (fun j₂ ↦ (d_A : ℤ) + (j₂ : ℤ))) -
            ∑ i : Fin (m + n), ((σ i : ℕ) : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        induction i using Fin.addCases <;> simp
      have hsum_σ : (∑ i : Fin (m + n), ((σ i : ℕ) : ℤ)) =
          ∑ k : Fin (m + n), ((k : ℕ) : ℤ) :=
        Equiv.sum_comp σ fun k : Fin (m + n) ↦ ((k : ℕ) : ℤ)
      have hsum_k : (∑ k : Fin (m + n), ((k : ℕ) : ℤ)) =
          (∑ j₁ : Fin m, (j₁ : ℤ)) + ((m : ℤ) * (n : ℤ) + ∑ j₂ : Fin n, (j₂ : ℤ)) := by
        rw [Fin.sum_univ_add]
        congr 1
        simp only [Fin.val_natAdd, Nat.cast_add]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_comm (n : ℤ) (m : ℤ)]
      have hsum_pos : (∑ i : Fin (m + n), i.addCases (fun j₁ ↦ (d_B : ℤ) + (j₁ : ℤ))
            (fun j₂ ↦ (d_A : ℤ) + (j₂ : ℤ))) =
          ((m : ℤ) * (d_B : ℤ) + ∑ j₁ : Fin m, (j₁ : ℤ)) +
            ((n : ℤ) * (d_A : ℤ) + ∑ j₂ : Fin n, (j₂ : ℤ)) := by
        rw [Fin.sum_univ_add]
        simp [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
      rw [hsplit1, hsum_σ, hsum_k, hsum_pos]
      ring
    have hnonneg : (0 : ℤ) ≤ ((d_A : ℤ) - (m : ℤ)) * ((d_B : ℤ) - (n : ℤ)) :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hm)) (sub_nonneg.mpr (by exact_mod_cast hn))
    have hident : (m : ℤ) * (d_B : ℤ) + (n : ℤ) * (d_A : ℤ) - (m : ℤ) * (n : ℤ) =
        ((d_A * d_B : ℕ) : ℤ) - ((d_A : ℤ) - (m : ℤ)) * ((d_B : ℤ) - (n : ℤ)) := by
      push_cast; ring
    exact hsum_bd.trans (by rw [hrhs_eq, hident]; linarith)
  exact_mod_cast hdeg_z

/-! ### 5. Vieta Negative-Order Lemma and Contact-Order Bounds -/

private theorem puiseuxOrder_multiset_prod' (s : Multiset PuiseuxSeries) :
    puiseuxOrder s.prod = (s.map puiseuxOrder).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [puiseuxOrder_def]
  | cons a s ih =>
    rw [Multiset.prod_cons, puiseuxOrder_mul, ih, Multiset.map_cons, Multiset.sum_cons]

private theorem puiseuxOrder_finset_prod {ι : Type*} (s : Finset ι) (g : ι → PuiseuxSeries) :
    puiseuxOrder (∏ i ∈ s, g i) = ∑ i ∈ s, puiseuxOrder (g i) := by
  change puiseuxOrder (s.val.map g).prod = (s.val.map fun i ↦ puiseuxOrder (g i)).sum
  rw [puiseuxOrder_multiset_prod', Multiset.map_map, Function.comp_def]

private theorem lt_puiseuxOrder_finset_sum' {ι : Type*} (s : Finset ι) (g : ι → PuiseuxSeries)
    {q : WithTop ℚ} (hq_ne : q ≠ ⊤) (hq : ∀ i ∈ s, q < puiseuxOrder (g i)) :
    q < puiseuxOrder (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [puiseuxOrder_zero] using lt_top_iff_ne_top.mpr hq_ne
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_lt_of_le (lt_min (hq a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hq i (Finset.mem_insert_of_mem hi)))) (min_le_puiseuxOrder_add _ _)

private theorem sum_negOrder_roots_ge {A : (Polynomial ℂ)[X]} (_hA : A ≠ 0) {n : ℕ}
    {a_n : PuiseuxSeries} {α : Fin n → PuiseuxSeries}
    (ha_n : a_n = evalYHom A.leadingCoeff)
    (hsplit : A.map evalYHom =
      Polynomial.C a_n * ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))) :
    (0 : WithTop ℚ) ≤ puiseuxOrder a_n + ∑ i : Fin n, min (puiseuxOrder (α i)) 0 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ puiseuxOrder (α i) < 0
  let k : ℕ := S.card
  by_cases hS : S = ∅
  · have hall : ∀ i : Fin n, 0 ≤ puiseuxOrder (α i) := by
      intro i; by_contra hlt; push Not at hlt
      have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      rw [hS] at this; simp at this
    rw [Finset.sum_eq_zero fun i _ ↦ min_eq_right (hall i), add_zero, ha_n]
    exact zero_le_puiseuxOrder_evalYHom _
  · have hk_le : k ≤ n := by simpa [k] using Finset.card_le_univ S
    have hnk_le : n - k ≤ (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; exact Nat.sub_le n k
    have hcard_sub : (Finset.univ : Finset (Fin n)).card - (n - k) = k := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    let T : Finset (Fin n) → PuiseuxSeries := fun U ↦ ∏ i ∈ U, (-α i)
    have hT_ord : ∀ U : Finset (Fin n), puiseuxOrder (T U) = ∑ i ∈ U, puiseuxOrder (α i) := by
      intro U; rw [puiseuxOrder_finset_prod]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]
    have hT_min : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k, U ≠ S →
        puiseuxOrder (T S) < puiseuxOrder (T U) := by
      intro U hU hne
      obtain ⟨_, hU_card⟩ := Finset.mem_powersetCard.mp hU
      let C := S ∩ U
      have hS_split : S = (S \ U) ∪ C := (Finset.sdiff_union_inter S U).symm
      have hU_split : U = (U \ S) ∪ C := by
        rw [show C = U ∩ S from Finset.inter_comm S U]
        exact (Finset.sdiff_union_inter U S).symm
      have hdisj1 : Disjoint (S \ U) C :=
        disjoint_sdiff_self_left.mono_right Finset.inter_subset_right
      have hdisj2 : Disjoint (U \ S) C :=
        disjoint_sdiff_self_left.mono_right Finset.inter_subset_left
      have hord_S : puiseuxOrder (T S) =
          (∑ i ∈ C, puiseuxOrder (α i)) + ∑ i ∈ S \ U, puiseuxOrder (α i) := by
        rw [hT_ord]; conv_lhs => rw [hS_split]
        rw [Finset.sum_union hdisj1, add_comm]
      have hord_U : puiseuxOrder (T U) =
          (∑ i ∈ C, puiseuxOrder (α i)) + ∑ i ∈ U \ S, puiseuxOrder (α i) := by
        rw [hT_ord]; conv_lhs => rw [hU_split]
        rw [Finset.sum_union hdisj2, add_comm]
      have hSU_ne : (S \ U).Nonempty := by
        by_contra hnot
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hnot
        exact hne (Finset.eq_of_subset_of_card_le hnot (by omega)).symm
      have hSU_lt : (∑ i ∈ S \ U, puiseuxOrder (α i)) < 0 := by
        obtain ⟨i₀, hi₀⟩ := hSU_ne
        have hi₀_lt : puiseuxOrder (α i₀) < 0 :=
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi₀).1).2
        have hle_other : ∑ i ∈ (S \ U).erase i₀, puiseuxOrder (α i) ≤ 0 := by
          refine Finset.sum_nonpos fun i hi ↦ ?_
          exact ((Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hi)).1).2).le
        have hother_ne : (∑ i ∈ (S \ U).erase i₀, puiseuxOrder (α i)) ≠ ⊤ := by
          rw [WithTop.sum_ne_top]
          intro i hi
          exact ((Finset.mem_filter.mp
            (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hi)).1).2.trans
              (WithTop.coe_lt_top 0)).ne
        rw [← Finset.add_sum_erase _ _ hi₀]
        exact (WithTop.add_lt_add_of_lt_of_le hother_ne hi₀_lt hle_other).trans_eq (add_zero 0)
      have hUS_ge : 0 ≤ ∑ i ∈ U \ S, puiseuxOrder (α i) := by
        refine Finset.sum_nonneg fun i hi ↦ ?_
        have hnotS : i ∉ S := (Finset.mem_sdiff.mp hi).2
        by_contra hlt; push Not at hlt
        exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
      have hC_ne_top : (∑ i ∈ C, puiseuxOrder (α i)) ≠ ⊤ := by
        rw [WithTop.sum_ne_top]
        intro i hi
        exact ((Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2.trans (WithTop.coe_lt_top 0)).ne
      rw [hord_S, hord_U]
      exact (WithTop.add_lt_add_left hC_ne_top hSU_lt).trans_le (add_le_add le_rfl hUS_ge)
    have hT_S_ne_top : puiseuxOrder (T S) ≠ ⊤ := by
      rw [hT_ord, WithTop.sum_ne_top]
      intro i hi
      exact ((Finset.mem_filter.mp hi).2.trans (WithTop.coe_lt_top 0)).ne
    have hcoeff_eq : (A.map evalYHom).coeff (n - k) =
        a_n * ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k, T U := by
      rw [hsplit, Polynomial.coeff_C_mul]
      congr 1
      have hprod_eq : (∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))) =
          ∏ i : Fin n, (Polynomial.X + Polynomial.C (-α i)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [sub_eq_add_neg, map_neg]
      rw [hprod_eq, Finset.prod_X_add_C_coeff Finset.univ (fun i ↦ -α i) hnk_le, hcard_sub]
    have hS_mem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩
    have hsum_ord : puiseuxOrder (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k, T U) =
        puiseuxOrder (T S) := by
      rw [← Finset.add_sum_erase _ _ hS_mem, puiseuxOrder_add_eq_left]
      exact lt_puiseuxOrder_finset_sum' _ _ hT_S_ne_top fun U hU ↦
        hT_min U (Finset.mem_of_mem_erase hU) (Finset.ne_of_mem_erase hU)
    have hmin_sum : (∑ i : Fin n, min (puiseuxOrder (α i)) 0) = puiseuxOrder (T S) := by
      rw [hT_ord, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin n ↦ puiseuxOrder (α i) < 0)]
      have h1 : (∑ i ∈ S, min (puiseuxOrder (α i)) 0) = ∑ i ∈ S, puiseuxOrder (α i) :=
        Finset.sum_congr rfl fun i hi ↦ min_eq_left (Finset.mem_filter.mp hi).2.le
      have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ puiseuxOrder (α i) < 0),
          min (puiseuxOrder (α i)) 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ min_eq_right (not_lt.mp (Finset.mem_filter.mp hi).2)
      change (∑ i ∈ S, min (puiseuxOrder (α i)) 0) + _ = _
      rw [h1, h2, add_zero]
    rw [hmin_sum, ← hsum_ord, ← puiseuxOrder_mul, ← hcoeff_eq, Polynomial.coeff_map]
    exact zero_le_puiseuxOrder_evalYHom _

private theorem exists_roots_indexing (P : (Polynomial ℂ)[X]) (hP : P ≠ 0) :
    ∃ α : Fin P.natDegree → PuiseuxSeries,
      P.map evalYHom =
        Polynomial.C (evalYHom P.leadingCoeff) *
          ∏ i : Fin P.natDegree, (Polynomial.X - Polynomial.C (α i)) ∧
      (∀ {M : Type} [CommMonoid M] (f : PuiseuxSeries → M),
        ((P.map evalYHom).roots.map f).prod = ∏ i : Fin P.natDegree, f (α i)) ∧
      ∀ γ : PuiseuxSeries, (P.map evalYHom).IsRoot γ → ∃ i : Fin P.natDegree, α i = γ := by
  let Q := P.map evalYHom
  have hQ_deg : Q.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective evalYHom_injective P
  have hQ_lead : Q.leadingCoeff = evalYHom P.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_injective evalYHom_injective P
  have hQ0 : Q ≠ 0 := by
    intro h0
    have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    have h0' : P.map evalYHom = 0 := h0
    have hk := congrArg (fun R : Polynomial PuiseuxSeries ↦ R.coeff P.natDegree) h0'
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
    exact hlead (evalYHom_injective (hk.trans (map_zero evalYHom).symm))
  have hcard : Q.roots.card = P.natDegree :=
    (IsAlgClosed.splits Q).natDegree_eq_card_roots.symm.trans hQ_deg
  let l := Q.roots.toList
  have hl_len : l.length = P.natDegree := Q.roots.length_toList.trans hcard
  let α : Fin P.natDegree → PuiseuxSeries := fun i ↦ l[Fin.cast hl_len.symm i]
  have hprod : ∀ {M : Type} [CommMonoid M] (f : PuiseuxSeries → M),
      ((P.map evalYHom).roots.map f).prod = ∏ i : Fin P.natDegree, f (α i) := by
    intro M _ f
    change (Q.roots.map f).prod = _
    rw [← Multiset.coe_toList Q.roots, Multiset.map_coe, Multiset.prod_coe,
      ← Fin.prod_univ_getElem (l.map f)]
    refine Fintype.prod_equiv (finCongr (by simp [hl_len])).symm _ _ fun i ↦ ?_
    simp [α]
  have hsplit : P.map evalYHom =
      Polynomial.C (evalYHom P.leadingCoeff) *
        ∏ i : Fin P.natDegree, (Polynomial.X - Polynomial.C (α i)) := by
    change Q = _
    rw [← (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (hcard.trans hQ_deg.symm)),
      hQ_lead]
    change Polynomial.C (evalYHom P.leadingCoeff) *
        ((P.map evalYHom).roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod = _
    rw [hprod]
  refine ⟨α, hsplit, hprod, fun γ hγ ↦ ?_⟩
  have hmem : γ ∈ l := Multiset.mem_toList.mpr ((Polynomial.mem_roots hQ0).mpr hγ)
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨⟨k, hl_len ▸ hk⟩, rfl⟩

private theorem min_order_add_min_order_le_sub (x y : PuiseuxSeries) :
    min (puiseuxOrder x) 0 + min (puiseuxOrder y) 0 ≤ puiseuxOrder (x - y) := by
  have hx : min (puiseuxOrder x) 0 + min (puiseuxOrder y) 0 ≤ puiseuxOrder x :=
    (add_le_add (min_le_left _ _) (min_le_right _ _)).trans_eq (add_zero _)
  have hy : min (puiseuxOrder x) 0 + min (puiseuxOrder y) 0 ≤ puiseuxOrder (-y) := by
    rw [puiseuxOrder_def (-y), AddValuation.map_neg, ← puiseuxOrder_def]
    exact (add_le_add (min_le_right _ _) (min_le_left _ _)).trans_eq (zero_add _)
  exact (le_min hx hy).trans (sub_eq_add_neg x y ▸ min_le_puiseuxOrder_add x (-y))

private theorem puiseuxOrder_sub_comm' (x y : PuiseuxSeries) :
    puiseuxOrder (x - y) = puiseuxOrder (y - x) := by
  rw [← neg_sub y x, puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]

/-- Resultant contact-order bound: if `A, B : (Polynomial ℂ)[X]` are irreducible of degrees `≥ 1`
and total degrees at most `d_A, d_B`, then any two distinct roots `γ₁ ≠ γ₂` of `A.map evalYHom`
and `B.map evalYHom` satisfy `puiseuxOrder (γ₁ - γ₂) ≤ d_A * d_B`. -/
theorem puiseuxOrder_sub_le_mul_of_roots {A B : (Polynomial ℂ)[X]} {d_A d_B : ℕ}
    (hA : Irreducible A) (hA1 : 1 ≤ A.natDegree) (hdA : TotalDegLe A d_A)
    (hB : Irreducible B) (hB1 : 1 ≤ B.natDegree) (hdB : TotalDegLe B d_B)
    {γ₁ γ₂ : PuiseuxSeries}
    (hγ₁ : (A.map evalYHom).IsRoot γ₁) (hγ₂ : (B.map evalYHom).IsRoot γ₂) (hne : γ₁ ≠ γ₂) :
    puiseuxOrder (γ₁ - γ₂) ≤ ((d_A * d_B : ℕ) : WithTop ℚ) := by
  classical
  let m := A.natDegree
  let n := B.natDegree
  let K := FractionRing (Polynomial ℂ)
  let φ := algebraMap (Polynomial ℂ) K
  have hA_prim : A.IsPrimitive := hA.isPrimitive (by omega)
  have hB_prim : B.IsPrimitive := hB.isPrimitive (by omega)
  have hA_K : Irreducible (A.map φ) :=
    (hA_prim.irreducible_iff_irreducible_map_fraction_map).mp hA
  have hB_K : Irreducible (B.map φ) :=
    (hB_prim.irreducible_iff_irreducible_map_fraction_map).mp hB
  obtain ⟨α, hA_split, hA_prod, hA_root⟩ := exists_roots_indexing A hA.ne_zero
  obtain ⟨β, hB_split, hB_prod, hB_root⟩ := exists_roots_indexing B hB.ne_zero
  have hsum_α :
      0 ≤ puiseuxOrder (evalYHom A.leadingCoeff) + ∑ i : Fin m, min (puiseuxOrder (α i)) 0 :=
    sum_negOrder_roots_ge hA.ne_zero rfl hA_split
  have hsum_β :
      0 ≤ puiseuxOrder (evalYHom B.leadingCoeff) + ∑ j : Fin n, min (puiseuxOrder (β j)) 0 :=
    sum_negOrder_roots_ge hB.ne_zero rfl hB_split
  by_cases hAB : Associated A B
  · let d := min d_A d_B
    have hAd_B : TotalDegLe A d_B := totalDegLe_of_dvd hAB.dvd hB.ne_zero hdB
    have hAd : TotalDegLe A d := fun i j hij ↦ le_min (hdA i j hij) (hAd_B i j hij)
    have hm_le : m ≤ d := natDegree_le_of_totalDegLe hAd
    let r := A.resultant A.derivative m (m - 1)
    have hcop : IsCoprime (A.map φ) (A.map φ).derivative :=
      (Polynomial.separable_def _).mp hA_K.separable
    have hr_ne : r ≠ 0 := by
      have hres_ne := Polynomial.resultant_ne_zero (A.map φ) (A.map φ).derivative hcop
      have hdegA : (A.map φ).natDegree = m :=
        Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial ℂ) K) A
      have hdegD : (A.map φ).derivative.natDegree = m - 1 := by
        rw [Polynomial.natDegree_derivative, hdegA]
      rw [hdegA, hdegD, Polynomial.derivative_map, Polynomial.resultant_map_map] at hres_ne
      intro h0
      exact hres_ne (by simp [r, h0])
    have hr_ord : puiseuxOrder (evalYHom r) ≤ ((d * d : ℕ) : WithTop ℚ) := by
      have hnat : r.natDegree ≤ d * d :=
        natDegree_resultant_le_mul hAd (totalDegLe_derivative hAd) hm_le (by omega)
      exact (puiseuxOrder_evalYHom_le_natDegree hr_ne).trans (by exact_mod_cast hnat)
    have hA_root2 : (A.map evalYHom).IsRoot γ₂ := by
      obtain ⟨u, hu⟩ := hAB
      have hB_eq : B.map evalYHom = A.map evalYHom * ((u : (Polynomial ℂ)[X]).map evalYHom) := by
        rw [← hu, Polynomial.map_mul]
      have hu_unit : IsUnit (((u : (Polynomial ℂ)[X]).map evalYHom).eval γ₂) :=
        IsUnit.map (Polynomial.evalRingHom γ₂)
          (IsUnit.map (Polynomial.mapRingHom evalYHom) u.isUnit)
      rw [Polynomial.IsRoot.def, hB_eq, Polynomial.eval_mul] at hγ₂
      exact (mul_eq_zero.mp hγ₂).resolve_right hu_unit.ne_zero
    obtain ⟨i₀, hi₀⟩ := hA_root γ₁ hγ₁
    obtain ⟨j₀, hj₀⟩ := hA_root γ₂ hA_root2
    have hij_ne : i₀ ≠ j₀ := fun h ↦ hne (hi₀.symm.trans (h ▸ hj₀))
    let a_m := evalYHom A.leadingCoeff
    have hres_eval : evalYHom r =
        a_m ^ (m - 1) * ∏ i : Fin m, (a_m * ∏ j ∈ Finset.univ.erase i, (α i - α j)) := by
      have hA_P_deg : (A.map evalYHom).natDegree = m :=
        Polynomial.natDegree_map_eq_of_injective evalYHom_injective A
      have hderiv_deg : (A.map evalYHom).derivative.natDegree ≤ m - 1 :=
        (Polynomial.natDegree_derivative_le _).trans (by rw [hA_P_deg])
      have hlead_P : (A.map evalYHom).leadingCoeff = a_m :=
        Polynomial.leadingCoeff_map_of_injective evalYHom_injective A
      rw [show evalYHom r = (A.map evalYHom).resultant (A.map evalYHom).derivative
          (A.map evalYHom).natDegree (m - 1) by
        rw [hA_P_deg, Polynomial.derivative_map, Polynomial.resultant_map_map]]
      rw [Polynomial.resultant_eq_prod_eval _ _ (m - 1) hderiv_deg
        (IsAlgClosed.splits (A.map evalYHom)), hlead_P, hA_prod]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      let Q : Polynomial PuiseuxSeries :=
        Polynomial.C a_m * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α j))
      have hfac : A.map evalYHom = (Polynomial.X - Polynomial.C (α i)) * Q := by
        rw [hA_split, mul_left_comm]
        congr 1
        exact (Finset.mul_prod_erase Finset.univ
          (fun j : Fin m ↦ Polynomial.X - Polynomial.C (α j)) (Finset.mem_univ i)).symm
      rw [hfac, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul,
        Polynomial.eval_add, Polynomial.eval_mul (p := Polynomial.X - Polynomial.C (α i)),
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
      dsimp only [Q]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rfl
    have hord_eq : puiseuxOrder (evalYHom r) =
        (1 + 2 * (m - 1)) • puiseuxOrder a_m +
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, puiseuxOrder (α i - α j) := by
      rw [hres_eval, puiseuxOrder_mul, puiseuxOrder_pow, puiseuxOrder_finset_prod]
      simp_rw [puiseuxOrder_mul, puiseuxOrder_finset_prod, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin]
      rw [← add_assoc, ← add_nsmul, show (m - 1) + m = 1 + 2 * (m - 1) by omega]
    let g : Fin m → WithTop ℚ := fun i ↦ min (puiseuxOrder (α i)) 0
    have hpair_ge : ∀ i : Fin m, ∀ j ∈ Finset.univ.erase i,
        ((if i = i₀ ∧ j = j₀ then puiseuxOrder (γ₁ - γ₂) else 0) +
          (if i = j₀ ∧ j = i₀ then puiseuxOrder (γ₁ - γ₂) else 0)) +
          (g i + g j) ≤ puiseuxOrder (α i - α j) := by
      intro i j _
      by_cases h1 : i = i₀ ∧ j = j₀
      · have h2 : ¬ (i = j₀ ∧ j = i₀) := fun h ↦ hij_ne (h1.1.symm.trans h.1)
        rw [ite_eq_left_iff.mpr (fun nh ↦ absurd h1 nh),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2), add_zero, h1.1, h1.2, hi₀, hj₀]
        have hle0 : g i₀ + g j₀ ≤ 0 := add_nonpos (min_le_right _ _) (min_le_right _ _)
        exact (add_le_add le_rfl hle0).trans_eq (add_zero _)
      · by_cases h2 : i = j₀ ∧ j = i₀
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_left_iff.mpr (fun nh ↦ absurd h2 nh), zero_add, h2.1, h2.2, hj₀, hi₀,
            puiseuxOrder_sub_comm' γ₂ γ₁]
          have hle0 : g j₀ + g i₀ ≤ 0 := add_nonpos (min_le_right _ _) (min_le_right _ _)
          exact (add_le_add le_rfl hle0).trans_eq (add_zero _)
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2), add_zero, zero_add]
          exact min_order_add_min_order_le_sub (α i) (α j)
    have hsum_pair_ge : 2 • puiseuxOrder (γ₁ - γ₂) + (2 * (m - 1)) • ∑ k : Fin m, g k ≤
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, puiseuxOrder (α i - α j) := by
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        Finset.sum_le_sum (hpair_ge i)
      simp_rw [Finset.sum_add_distrib] at h1
      have hsingle : ∀ a b : Fin m, a ≠ b →
          (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
            if i = a ∧ j = b then puiseuxOrder (γ₁ - γ₂) else 0) = puiseuxOrder (γ₁ - γ₂) := by
        intro a b hab
        rw [Finset.sum_eq_single a
          (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦
            ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hi))
          (fun h ↦ absurd (Finset.mem_univ a) h)]
        exact Finset.sum_eq_single b
          (fun j _ hj ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hj))
          (fun h ↦ absurd (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩) h) |>.trans
          (ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h))
      have hB_term1 : (∑ i : Fin m, ∑ _j ∈ Finset.univ.erase i, g i) =
          (m - 1) • ∑ i : Fin m, g i := by
        simp_rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum]
      have hB_term2 : (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, g j) =
          (m - 1) • ∑ j : Fin m, g j := by
        have heq : ∀ i : Fin m, (∑ j ∈ Finset.univ.erase i, g j) =
            ∑ j : Fin m, if j ≠ i then g j else 0 := fun i ↦ by
          rw [← Finset.filter_ne' Finset.univ i, Finset.sum_filter]
        simp_rw [heq]
        rw [Finset.sum_comm]
        have heq2 : ∀ j : Fin m, (∑ i : Fin m, if j ≠ i then g j else 0) =
            ∑ _i ∈ Finset.univ.erase j, g j := fun j ↦ by
          rw [← Finset.filter_ne' Finset.univ j, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [ne_comm]
        simp_rw [heq2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum]
      rw [hsingle i₀ j₀ hij_ne, hsingle j₀ i₀ hij_ne.symm, ← two_nsmul, hB_term1, hB_term2,
        ← add_nsmul, ← two_mul] at h1
      exact h1
    have h2_le : 2 • puiseuxOrder (γ₁ - γ₂) ≤ ((d * d : ℕ) : WithTop ℚ) := by
      refine le_trans ?_ (hord_eq ▸ hr_ord)
      calc 2 • puiseuxOrder (γ₁ - γ₂)
          = 2 • puiseuxOrder (γ₁ - γ₂) + 0 + (2 * (m - 1)) • 0 := by simp
        _ ≤ 2 • puiseuxOrder (γ₁ - γ₂) + puiseuxOrder a_m +
              (2 * (m - 1)) • (puiseuxOrder a_m + ∑ k : Fin m, g k) :=
            add_le_add (add_le_add le_rfl (zero_le_puiseuxOrder_evalYHom _))
              (nsmul_le_nsmul_right hsum_α _)
        _ = (1 + 2 * (m - 1)) • puiseuxOrder a_m +
              (2 • puiseuxOrder (γ₁ - γ₂) + (2 * (m - 1)) • ∑ k : Fin m, g k) := by
            rw [nsmul_add, add_nsmul, one_nsmul]; abel
        _ ≤ (1 + 2 * (m - 1)) • puiseuxOrder a_m +
              ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, puiseuxOrder (α i - α j) :=
            add_le_add le_rfl hsum_pair_ge
    have hdd_le : ((d * d : ℕ) : WithTop ℚ) ≤ ((d_A * d_B : ℕ) : WithTop ℚ) := by
      exact_mod_cast Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
    by_cases hneg : puiseuxOrder (γ₁ - γ₂) ≤ 0
    · exact hneg.trans (by exact_mod_cast Nat.zero_le _)
    · push Not at hneg
      have hle2 : puiseuxOrder (γ₁ - γ₂) ≤ 2 • puiseuxOrder (γ₁ - γ₂) := by
        rw [two_nsmul]
        exact le_add_of_nonneg_right hneg.le
      exact (hle2.trans h2_le).trans hdd_le
  · have hndvd : ¬ (A.map φ ∣ B.map φ) := by
      intro hdvd
      have hdvd' : A ∣ B := (hA_prim.dvd_iff_fraction_map_dvd_fraction_map K).mpr hdvd
      exact hAB (Irreducible.associated_of_dvd hA hB hdvd')
    have hcop : IsCoprime (A.map φ) (B.map φ) := by
      refine EuclideanDomain.isCoprime_of_dvd (fun h0 ↦ hA_K.ne_zero h0.1) fun z hz _ hzA hzB ↦ ?_
      have hunit : IsUnit z ∨ Associated z (A.map φ) := by
        obtain ⟨w, hw⟩ := hzA
        rcases hA_K.isUnit_or_isUnit hw with hu | hu
        · exact Or.inl hu
        · exact Or.inr ⟨hu.unit, by rw [hu.unit_spec, ← hw]⟩
      rcases hunit with hu | hass
      · exact hz hu
      · exact hndvd (hass.symm.dvd.trans hzB)
    let r := A.resultant B m n
    have hr_ne : r ≠ 0 := by
      have hres_ne := Polynomial.resultant_ne_zero (A.map φ) (B.map φ) hcop
      have hdegA : (A.map φ).natDegree = m :=
        Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial ℂ) K) A
      have hdegB : (B.map φ).natDegree = n :=
        Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial ℂ) K) B
      rw [hdegA, hdegB, Polynomial.resultant_map_map] at hres_ne
      intro h0
      exact hres_ne (by simp [r, h0])
    have hr_ord : puiseuxOrder (evalYHom r) ≤ ((d_A * d_B : ℕ) : WithTop ℚ) := by
      have hnat : r.natDegree ≤ d_A * d_B :=
        natDegree_resultant_le_mul hdA hdB
          (natDegree_le_of_totalDegLe hdA) (natDegree_le_of_totalDegLe hdB)
      exact (puiseuxOrder_evalYHom_le_natDegree hr_ne).trans (by exact_mod_cast hnat)
    let a_m := evalYHom A.leadingCoeff
    let b_n := evalYHom B.leadingCoeff
    have hres_eval : evalYHom r =
        a_m ^ n * ∏ i : Fin m, (b_n * ∏ j : Fin n, (α i - β j)) := by
      have hA_P_deg : (A.map evalYHom).natDegree = m :=
        Polynomial.natDegree_map_eq_of_injective evalYHom_injective A
      have hB_P_deg : (B.map evalYHom).natDegree = n :=
        Polynomial.natDegree_map_eq_of_injective evalYHom_injective B
      have hlead_P : (A.map evalYHom).leadingCoeff = a_m :=
        Polynomial.leadingCoeff_map_of_injective evalYHom_injective A
      rw [show evalYHom r = (A.map evalYHom).resultant (B.map evalYHom)
          (A.map evalYHom).natDegree n by
        rw [hA_P_deg, Polynomial.resultant_map_map]]
      rw [Polynomial.resultant_eq_prod_eval _ _ n hB_P_deg.le
        (IsAlgClosed.splits (A.map evalYHom)), hlead_P, hA_prod]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hB_split, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rfl
    obtain ⟨i₀, hi₀⟩ := hA_root γ₁ hγ₁
    obtain ⟨j₀, hj₀⟩ := hB_root γ₂ hγ₂
    have hord_eq : puiseuxOrder (evalYHom r) =
        n • puiseuxOrder a_m + m • puiseuxOrder b_n +
          ∑ i : Fin m, ∑ j : Fin n, puiseuxOrder (α i - β j) := by
      rw [hres_eval, puiseuxOrder_mul, puiseuxOrder_pow, puiseuxOrder_finset_prod]
      simp_rw [puiseuxOrder_mul, puiseuxOrder_finset_prod, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin]
      abel
    have hpair_ge : ∀ i : Fin m, ∀ j : Fin n,
        (if i = i₀ ∧ j = j₀ then puiseuxOrder (γ₁ - γ₂) else 0) +
          (min (puiseuxOrder (α i)) 0 + min (puiseuxOrder (β j)) 0) ≤
          puiseuxOrder (α i - β j) := by
      intro i j
      split_ifs with hij
      · rcases hij with ⟨rfl, rfl⟩
        rw [hi₀, hj₀]
        exact (add_le_add le_rfl (add_nonpos (min_le_right _ _) (min_le_right _ _))).trans_eq
          (add_zero _)
      · rw [zero_add]
        exact min_order_add_min_order_le_sub (α i) (β j)
    have hsum_pair_ge :
        puiseuxOrder (γ₁ - γ₂) +
          n • (∑ i : Fin m, min (puiseuxOrder (α i)) 0) +
          m • (∑ j : Fin n, min (puiseuxOrder (β j)) 0) ≤
          ∑ i : Fin m, ∑ j : Fin n, puiseuxOrder (α i - β j) := by
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpair_ge i j
      simp_rw [Finset.sum_add_distrib] at h1
      have hA_term : (∑ i : Fin m, ∑ j : Fin n,
          if i = i₀ ∧ j = j₀ then puiseuxOrder (γ₁ - γ₂) else 0) = puiseuxOrder (γ₁ - γ₂) := by
        rw [Finset.sum_eq_single i₀
          (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦
            ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hi))
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]
        exact Finset.sum_eq_single j₀
          (fun j _ hj ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hj))
          (fun h ↦ absurd (Finset.mem_univ j₀) h) |>.trans
          (ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h))
      have hB_term1 : (∑ i : Fin m, ∑ _j : Fin n, min (puiseuxOrder (α i)) 0) =
          n • ∑ i : Fin m, min (puiseuxOrder (α i)) 0 := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum]
      have hB_term2 : (∑ _i : Fin m, ∑ j : Fin n, min (puiseuxOrder (β j)) 0) =
          m • ∑ j : Fin n, min (puiseuxOrder (β j)) 0 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [hA_term, hB_term1, hB_term2, ← add_assoc] at h1
      exact h1
    refine le_trans ?_ (hord_eq ▸ hr_ord)
    calc puiseuxOrder (γ₁ - γ₂)
        = puiseuxOrder (γ₁ - γ₂) + n • 0 + m • 0 := by simp
      _ ≤ puiseuxOrder (γ₁ - γ₂) +
            n • (puiseuxOrder a_m + ∑ i : Fin m, min (puiseuxOrder (α i)) 0) +
            m • (puiseuxOrder b_n + ∑ j : Fin n, min (puiseuxOrder (β j)) 0) :=
          add_le_add (add_le_add le_rfl (nsmul_le_nsmul_right hsum_α _))
            (nsmul_le_nsmul_right hsum_β _)
      _ = n • puiseuxOrder a_m + m • puiseuxOrder b_n +
            (puiseuxOrder (γ₁ - γ₂) + n • (∑ i : Fin m, min (puiseuxOrder (α i)) 0) +
              m • (∑ j : Fin n, min (puiseuxOrder (β j)) 0)) := by
          simp_rw [nsmul_add]; abel
      _ ≤ n • puiseuxOrder a_m + m • puiseuxOrder b_n +
            ∑ i : Fin m, ∑ j : Fin n, puiseuxOrder (α i - β j) :=
          add_le_add le_rfl hsum_pair_ge

/-! ### 6. Quadratic Upper Bound on $\mathscr{L}_+(V_u, V_v)$ -/

private theorem orderDist_rhoApprox_le_and_ge_one {τ : PuiseuxSeries} {ρ : ℚ} {c : ℝ}
    (hc0 : c ≠ 0) (hρ1 : 1 ≤ ρ) {R : Finset PuiseuxSeries}
    (hγ1 : (1 : WithTop ℚ) ≤ puiseuxOrder (τ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ)))
    (hR1 : ∀ β ∈ R, (1 : WithTop ℚ) ≤ puiseuxOrder β)
    (hgen : ∀ β ∈ R, (c : ℂ) ≠ puiseuxCoeff (β - τ) ρ) :
    ∃ d_R : ℚ, 1 ≤ d_R ∧ d_R ≤ ρ ∧
      orderDist (τ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ)) R = (d_R : WithTop ℚ) := by
  let γ := τ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ)
  have hs_ord : puiseuxOrder (TauCeti.puiseuxField.single ℂ ρ (c : ℂ)) = (ρ : WithTop ℚ) :=
    puiseuxOrder_single ρ (Complex.ofReal_ne_zero.mpr hc0)
  have hle_ρ : ∀ β ∈ R, puiseuxOrder (γ - β) ≤ (ρ : WithTop ℚ) := by
    intro β hβ
    have hsub : γ - β = (τ - β) + TauCeti.puiseuxField.single ℂ ρ (c : ℂ) := by dsimp [γ]; ring
    rw [hsub]
    rcases lt_trichotomy (puiseuxOrder (τ - β)) (ρ : WithTop ℚ) with hlt | heq | hgt
    · rw [puiseuxOrder_add_eq_left (hs_ord ▸ hlt)]; exact hlt.le
    · refine puiseuxOrder_le_of_coeff_ne_zero ?_
      rw [puiseuxCoeff_add, puiseuxCoeff_single, ite_eq_left_iff.mpr (fun nh ↦ absurd rfl nh)]
      intro h0
      apply hgen β hβ
      rw [← neg_sub τ β, puiseuxCoeff_neg]
      exact eq_neg_of_add_eq_zero_right h0
    · rw [add_comm, puiseuxOrder_add_eq_left (hs_ord.symm ▸ hgt), hs_ord]
  by_cases hR : R.Nonempty
  · obtain ⟨β₀, hβ₀_mem, hβ₀_eq⟩ := Finset.exists_mem_eq_sup' hR (fun β ↦ puiseuxOrder (γ - β))
    have hdist_eq : orderDist γ R = puiseuxOrder (γ - β₀) := by
      rw [orderDist_of_nonempty hR, hβ₀_eq]
    have hne_top : puiseuxOrder (γ - β₀) ≠ ⊤ :=
      ((hle_ρ β₀ hβ₀_mem).trans_lt (WithTop.coe_lt_top ρ)).ne
    have hne0 : γ - β₀ ≠ 0 := by intro h0; apply hne_top; simp [h0]
    obtain ⟨d_R, hd_R⟩ := exists_puiseuxOrder_eq_coe hne0
    have h1_le : (1 : WithTop ℚ) ≤ (d_R : WithTop ℚ) := by
      rw [← hd_R, sub_eq_add_neg]
      refine le_trans (le_min hγ1 ?_) (min_le_puiseuxOrder_add γ (-β₀))
      rw [puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]
      exact hR1 β₀ hβ₀_mem
    have hle_ρ' : (d_R : WithTop ℚ) ≤ (ρ : WithTop ℚ) := hd_R ▸ hle_ρ β₀ hβ₀_mem
    exact ⟨d_R, WithTop.coe_le_coe.mp h1_le, WithTop.coe_le_coe.mp hle_ρ', hdist_eq.trans hd_R⟩
  · have hR0 : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
    subst hR0
    exact ⟨1, le_rfl, hρ1, orderDist_empty γ⟩

/-- Effective quadratic bound on $\mathscr{L}_+(V_u, V_v)$ for bivariate polynomials
`u, v : MvPolynomial (Fin 2) ℝ` of total degree at most `d ≥ 1` vanishing at `(0, 0)` and
mini-regular in `x`. -/
theorem separationLojasiewiczPlus_polyEval2D_le
    {u v : MvPolynomial (Fin 2) ℝ} {d m_u m_v : ℕ}
    (hd : 1 ≤ d) (hdu : u.totalDegree ≤ d) (hdv : v.totalDegree ≤ d)
    (_hu0 : polyEval2D u 0 0 = 0) (_hv0 : polyEval2D v 0 0 = 0)
    (hu_mini : IsMiniRegularInX (polyEval2D u) m_u)
    (hv_mini : IsMiniRegularInX (polyEval2D v) m_v) :
    separationLojasiewiczPlus (polyEval2D u) (polyEval2D v) ≤ (d ^ 2 : ℚ) := by
  classical
  rw [separationLojasiewiczPlus_def, separationExpPlus_def, Finset.fold_max_le]
  refine ⟨by exact_mod_cast one_le_pow₀ hd, fun q hq ↦ ?_⟩
  obtain ⟨γ, hγ_mem, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hγ_1, _, hγ_not_h, _⟩ := realPairApproxFinset_generic_convergent hu_mini hv_mini hγ_mem
  rw [realPairApproxFinset_def, Finset.mem_image] at hγ_mem
  obtain ⟨⟨γ₁, γ₂⟩, hpair_mem, hγ_eq⟩ := hγ_mem
  obtain ⟨hprod, hne, _⟩ := Finset.mem_filter.mp hpair_mem
  obtain ⟨hγ₁, hγ₂⟩ := Finset.mem_product.mp hprod
  let c := genericSeparationParam (polyEval2D u) (polyEval2D v)
  obtain ⟨ρ, hρ⟩ := exists_puiseuxOrder_eq_coe (sub_ne_zero.mpr hne)
  have hγ_form : γ = truncLt γ₁ ρ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ) := by
    dsimp only [c]
    rw [← hγ_eq, pairApprox_def, hρ]
    change rhoApprox _ _ _ = _
    rw [rhoApprox_def]
  have hfg_mini : IsMiniRegularInX (fun x y ↦ polyEval2D u x y * polyEval2D v x y) (m_u + m_v) :=
    hu_mini.mul hv_mini
  have hγ₁_1 : (1 : WithTop ℚ) ≤ puiseuxOrder γ₁ :=
    one_le_puiseuxOrder_of_mem_puiseuxRoots hfg_mini hγ₁
  have hγ₂_1 : (1 : WithTop ℚ) ≤ puiseuxOrder γ₂ :=
    one_le_puiseuxOrder_of_mem_puiseuxRoots hfg_mini hγ₂
  have hρ_1 : 1 ≤ ρ := by
    have h1 : (1 : WithTop ℚ) ≤ (ρ : WithTop ℚ) := by
      rw [← hρ, sub_eq_add_neg]
      refine le_trans (le_min hγ₁_1 ?_) (min_le_puiseuxOrder_add γ₁ (-γ₂))
      rw [puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]
      exact hγ₂_1
    exact WithTop.coe_le_coe.mp h1
  have hu_ne0 : u ≠ 0 := by
    rintro rfl
    apply hu_mini.2.2
    simp [taylorCoeff2D_def]
  have hv_ne0 : v ≠ 0 := by
    rintro rfl
    apply hv_mini.2.2
    simp [taylorCoeff2D_def]
  have hfactor : ∀ {δ : PuiseuxSeries},
      δ ∈ puiseuxRoots (fun x y ↦ polyEval2D u x y * polyEval2D v x y) →
      ∃ P : (Polynomial ℂ)[X], Irreducible P ∧ 1 ≤ P.natDegree ∧ TotalDegLe P d ∧
        (P.map evalYHom).IsRoot δ := by
    intro δ hδ
    rw [puiseuxRoots_mul hu_mini hv_mini, Finset.mem_union] at hδ
    rcases hδ with hδu | hδv
    · obtain ⟨hpos, hsub⟩ := (mem_puiseuxRoots_iff hu_mini).mp hδu
      exact exists_irreducible_factor_root hu_ne0 hdu hpos hsub
    · obtain ⟨hpos, hsub⟩ := (mem_puiseuxRoots_iff hv_mini).mp hδv
      exact exists_irreducible_factor_root hv_ne0 hdv hpos hsub
  obtain ⟨A, hA_irr, hA1, hAd, hA_root⟩ := hfactor hγ₁
  obtain ⟨B, hB_irr, hB1, hBd, hB_root⟩ := hfactor hγ₂
  have hρ_le_d2 : ρ ≤ (d ^ 2 : ℚ) := by
    have hle := puiseuxOrder_sub_le_mul_of_roots hA_irr hA1 hAd hB_irr hB1 hBd hA_root hB_root hne
    rw [hρ, ← WithTop.coe_natCast (α := ℚ), WithTop.coe_le_coe] at hle
    exact hle.trans_eq (by push_cast; ring)
  obtain ⟨hc0, hgen⟩ :=
    notMem_badGenericCoeffs_spec (genericSeparationParam_notMem (polyEval2D u) (polyEval2D v))
  have hRu1 : ∀ β ∈ realPuiseuxRoots (polyEval2D u), (1 : WithTop ℚ) ≤ puiseuxOrder β :=
    fun β hβ ↦ one_le_puiseuxOrder_of_mem_realPuiseuxRoots hu_mini hβ
  have hRv1 : ∀ β ∈ realPuiseuxRoots (polyEval2D v), (1 : WithTop ℚ) ≤ puiseuxOrder β :=
    fun β hβ ↦ one_le_puiseuxOrder_of_mem_realPuiseuxRoots hv_mini hβ
  have hγ_1' : (1 : WithTop ℚ) ≤
      puiseuxOrder (truncLt γ₁ ρ + TauCeti.puiseuxField.single ℂ ρ (c : ℂ)) := hγ_form ▸ hγ_1
  obtain ⟨du, hdu_1, hdu_ρ, hdu_eq⟩ := orderDist_rhoApprox_le_and_ge_one hc0 hρ_1 hγ_1' hRu1
    (fun β hβ ↦ hgen hγ₁ hγ₂ hne hρ β (Or.inl hβ))
  obtain ⟨dv, hdv_1, hdv_ρ, hdv_eq⟩ := orderDist_rhoApprox_le_and_ge_one hc0 hρ_1 hγ_1' hRv1
    (fun β hβ ↦ hgen hγ₁ hγ₂ hne hρ β (Or.inr (Or.inl hβ)))
  have hdu_eq' : orderDist γ (realPuiseuxRoots (polyEval2D u)) = (du : WithTop ℚ) :=
    hγ_form.symm ▸ hdu_eq
  have hdv_eq' : orderDist γ (realPuiseuxRoots (polyEval2D v)) = (dv : WithTop ℚ) :=
    hγ_form.symm ▸ hdv_eq
  let R_h : Finset PuiseuxSeries :=
    realPuiseuxRoots (polyEval2D u) ∩ realPuiseuxRoots (polyEval2D v)
  obtain ⟨dh, hdh_1, hdh_eq⟩ : ∃ dh : ℚ, 1 ≤ dh ∧ orderDist γ R_h = (dh : WithTop ℚ) := by
    by_cases hR : R_h.Nonempty
    · obtain ⟨β₀, hβ₀_mem, hβ₀_eq⟩ := Finset.exists_mem_eq_sup' hR (fun β ↦ puiseuxOrder (γ - β))
      have hne_β₀ : γ ≠ β₀ := fun heq ↦ hγ_not_h (heq ▸ hβ₀_mem)
      obtain ⟨dh, hdh⟩ := exists_puiseuxOrder_eq_coe (sub_ne_zero.mpr hne_β₀)
      have h1_le : (1 : WithTop ℚ) ≤ (dh : WithTop ℚ) := by
        rw [← hdh, sub_eq_add_neg]
        refine le_trans (le_min hγ_1 ?_) (min_le_puiseuxOrder_add γ (-β₀))
        rw [puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]
        exact hRu1 β₀ (Finset.inter_subset_left hβ₀_mem)
      exact ⟨dh, WithTop.coe_le_coe.mp h1_le, by rw [orderDist_of_nonempty hR, hβ₀_eq, hdh]⟩
    · exact ⟨1, le_rfl, by rw [Finset.not_nonempty_iff_eq_empty.mp hR, orderDist_empty]⟩
  have hdh_pos : (0 : ℚ) < dh := lt_of_lt_of_le zero_lt_one hdh_1
  rw [arcSeparationExp_eq_div hdu_eq' hdv_eq' hdh_eq hdh_pos.ne']
  have hmin_nonneg : 0 ≤ min du dv := le_trans zero_le_one (le_min hdu_1 hdv_1)
  exact (div_le_self hmin_nonneg hdh_1).trans ((min_le_left du dv).trans (hdu_ρ.trans hρ_le_d2))

end Papers.arxiv_2603_15532
