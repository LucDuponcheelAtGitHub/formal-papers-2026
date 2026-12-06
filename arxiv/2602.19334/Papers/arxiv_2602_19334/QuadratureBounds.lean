module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Victoria Grushkovskaya,
   Sebastian Eisner, "Implementation of Time-Varying Controllers for a Nonholonomic Mobile
   Robot: Experimental Studies", arXiv:2602.19334, https://arxiv.org/abs/2602.19334, DOI:
   https://doi.org/10.1007/978-3-032-32210-4_16. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Certified 1D Padé and Integer-Quadrature Enclosures

Provides the 1D Euler-reduced approximation `diagApprox1D`, Legendre-square Padé enclosures
$L_8(w) \le I(w, 1) \le U_9(w)$, a pure-integer certified 1D panel quadrature engine, and
certified rational-part enclosures for all six non-isotropic Table 1 rows and $V_2, V_4, V_{10}$
of `arXiv:2602.19334`.

## Main declarations

- `Papers.arxiv_2602_19334.QPoly`, `atanInt`, `facePolyX`, `facePolyY`, `facePolyZ`,
  `diagApprox1D`: 1D Euler-reduced integral and its components.
- `Papers.arxiv_2602_19334.atanInt_flip`: $I(\beta, d) = \pi/(2\sqrt{\beta d}) - I(d, \beta)$.
- `Papers.arxiv_2602_19334.diagApprox1D_rat_*`: certified rational-part enclosures for all 9
  non-isotropic parameter sets in Section 3 (Table `\ref{tab:V}` and Eq. `\eqref{V_alpha}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_19334

open MeasureTheory

/-! ### Public 1D definitions -/

/-- Even polynomial $Q(z) = \sum_{k=1}^5 \frac{c_k}{2k+3} z^{2k}$ from the 3-pyramid Euler
reduction of the degree-10 Taylor polynomial of $\sin^2 z$. -/
noncomputable def QPoly (z : ℝ) : ℝ :=
  z ^ 2 / 5 - z ^ 4 / 21 + 2 * z ^ 6 / 405 - z ^ 8 / 3465 + 2 * z ^ 10 / 184275

/-- Unfolding lemma for `QPoly`. -/
theorem QPoly_eq (z : ℝ) :
    QPoly z =
      z ^ 2 / 5 - z ^ 4 / 21 + 2 * z ^ 6 / 405 - z ^ 8 / 3465 + 2 * z ^ 10 / 184275 := by rfl

/-- Elementary integral $I(\beta, d) = \int_0^1 (\beta t^2 + d)^{-1}\,dt$. -/
noncomputable def atanInt (β d : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, 1 / (β * t ^ 2 + d)

/-- Unfolding lemma for `atanInt`. -/
theorem atanInt_eq (β d : ℝ) : atanInt β d = ∫ t in (0 : ℝ)..1, 1 / (β * t ^ 2 + d) := by rfl

/-- Face polynomial $P_x(A, C, z)$ in the 1D Euler-reduced integral. -/
noncomputable def facePolyX (A C z : ℝ) : ℝ :=
  2 * A * QPoly z - A / 3 - C * z ^ 2 * (1 / 3 - QPoly z)

/-- Face polynomial $P_y(B, C, z)$ in the 1D Euler-reduced integral. -/
noncomputable def facePolyY (B C z : ℝ) : ℝ := B / 3 - 2 * B * QPoly z - C * z ^ 2 * QPoly z

/-- Face polynomial $P_z(B, C, z)$ in the 1D Euler-reduced integral. -/
noncomputable def facePolyZ (B C z : ℝ) : ℝ := B * z ^ 2 * (1 / 3 - 2 * QPoly 1) - C * QPoly 1

/-- Unfolding lemma for `facePolyX`. -/
theorem facePolyX_eq (A C z : ℝ) :
    facePolyX A C z = 2 * A * QPoly z - A / 3 - C * z ^ 2 * (1 / 3 - QPoly z) := by rfl

/-- Unfolding lemma for `facePolyY`. -/
theorem facePolyY_eq (B C z : ℝ) :
    facePolyY B C z = B / 3 - 2 * B * QPoly z - C * z ^ 2 * QPoly z := by rfl

/-- Unfolding lemma for `facePolyZ`. -/
theorem facePolyZ_eq (B C z : ℝ) :
    facePolyZ B C z = B * z ^ 2 * (1 / 3 - 2 * QPoly 1) - C * QPoly 1 := by rfl

/-- 1D Euler-reduced integral $J_{P_5}(A, B, C)$ for squared weights $(A, B, C)$. -/
noncomputable def diagApprox1D (A B C : ℝ) : ℝ :=
  1 / 3 + QPoly 1 +
    (∫ z in (0 : ℝ)..1, facePolyX A C z * atanInt B (A + C * z ^ 2)) +
    (∫ z in (0 : ℝ)..1, facePolyY B C z * atanInt A (B + C * z ^ 2)) +
    (∫ z in (0 : ℝ)..1, facePolyZ B C z * atanInt A (C + B * z ^ 2))

/-- Unfolding lemma for `diagApprox1D`. -/
theorem diagApprox1D_eq (A B C : ℝ) :
    diagApprox1D A B C =
      1 / 3 + QPoly 1 +
        (∫ z in (0 : ℝ)..1, facePolyX A C z * atanInt B (A + C * z ^ 2)) +
        (∫ z in (0 : ℝ)..1, facePolyY B C z * atanInt A (B + C * z ^ 2)) +
        (∫ z in (0 : ℝ)..1, facePolyZ B C z * atanInt A (C + B * z ^ 2)) := by rfl

/-! ### Section 1: Pure-integer polynomial arithmetic and certified 1D quadrature -/

private def evalZ : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: as, x => (a : ℝ) + x * evalZ as x

private lemma continuous_evalZ (p : List ℤ) : Continuous (evalZ p) := by
  induction p with
  | nil => exact continuous_const
  | cons a as ih => change Continuous fun x : ℝ ↦ (a : ℝ) + x * evalZ as x; fun_prop

private def pAddZ : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: pAddZ as bs

private def pScaleZ (k : ℤ) (p : List ℤ) : List ℤ := p.map (k * ·)
private def pSubZ (a b : List ℤ) : List ℤ := pAddZ a (pScaleZ (-1) b)

private def pMulZ : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, bs => pAddZ (pScaleZ a bs) (0 :: pMulZ as bs)

private def pPowZ (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => pMulZ p (pPowZ p n)

private def pPadZ (p : List ℤ) (n : ℕ) : List ℤ := p ++ List.replicate (n - p.length) 0

private def pCompLinZ : List ℤ → ℤ → ℤ → List ℤ
  | [], _, _ => []
  | [c], _, _ => [c]
  | c :: cs, a, b => pAddZ [c * b ^ cs.length] (pMulZ [a, 1] (pCompLinZ cs a b))

private def pAbsSumZ : List ℤ → ℤ
  | [] => 0
  | a :: as => (a.natAbs : ℤ) + pAbsSumZ as

private def pDminZ : List ℤ → ℤ
  | [] => 0
  | a :: as => a - pAbsSumZ as

private def pDivTruncZ : ℕ → List ℤ → List ℤ → ℤ → List ℤ
  | 0, _, _, _ => []
  | n + 1, rem, d, d0 =>
    let q : ℤ := match rem with | [] => 0 | r :: _ => r / d0
    let rem' := match pSubZ rem (pScaleZ q d) with | [] => [] | _ :: tl => tl
    q :: pDivTruncZ n rem' d d0

private def deg4IntNum : List ℤ → ℤ
  | [s0, _, s2, _, s4] => 30 * s0 + 10 * s2 + 6 * s4
  | _ => 0

private def checkPanelZ (N D : List ℤ) (n i : ℕ) (K E : ℤ) : Bool × ℤ × ℤ :=
  let Nt := pCompLinZ N (2 * (i : ℤ) + 1) (2 * (n : ℤ))
  let Dt := pCompLinZ D (2 * (i : ℤ) + 1) (2 * (n : ℤ))
  let d0 := match Dt with | [] => 1 | c :: _ => c
  let Dmin := pDminZ Dt
  if Dmin ≤ 0 then (false, 0, 0)
  else
    let KNt := pScaleZ K Nt
    let S := pDivTruncZ 5 KNt Dt d0
    let R := pSubZ KNt (pMulZ S Dt)
    (true, deg4IntNum S, (pAbsSumZ R * E) / (K * Dmin) + 1)

private def sumPanelsAux (N D : List ℤ) (n : ℕ) (K E : ℤ) : ℕ → Bool × ℤ × ℤ
  | 0 => (true, 0, 0)
  | m + 1 =>
    let (ok1, v1, e1) := sumPanelsAux N D n K E m
    let (ok2, v2, e2) := checkPanelZ N D n m K E
    (ok1 && ok2, v1 + v2, e1 + e2)

private def sumPanelsZ (N D : List ℤ) (n : ℕ) (K E : ℤ) : Bool × ℤ × ℤ :=
  sumPanelsAux N D n K E n

private lemma evalZ_pAddZ (p q : List ℤ) (x : ℝ) :
    evalZ (pAddZ p q) x = evalZ p x + evalZ q x := by
  induction p generalizing q with
  | nil => simp [pAddZ, evalZ]
  | cons a as ih =>
    cases q with
    | nil => simp [pAddZ, evalZ]
    | cons b bs => simp only [pAddZ, evalZ, Int.cast_add, ih bs]; ring

private lemma evalZ_pScaleZ (k : ℤ) (p : List ℤ) (x : ℝ) :
    evalZ (pScaleZ k p) x = (k : ℝ) * evalZ p x := by
  induction p with
  | nil => simp [pScaleZ, evalZ]
  | cons a as ih => simp only [pScaleZ, List.map_cons, evalZ, Int.cast_mul] at *; rw [ih]; ring

private lemma evalZ_pSubZ (p q : List ℤ) (x : ℝ) :
    evalZ (pSubZ p q) x = evalZ p x - evalZ q x := by
  simp [pSubZ, evalZ_pAddZ, evalZ_pScaleZ, sub_eq_add_neg]

private lemma evalZ_pMulZ (p q : List ℤ) (x : ℝ) :
    evalZ (pMulZ p q) x = evalZ p x * evalZ q x := by
  induction p with
  | nil => simp [pMulZ, evalZ]
  | cons a as ih =>
    simp only [pMulZ, evalZ_pAddZ, evalZ_pScaleZ, evalZ, Int.cast_zero, zero_add, ih]; ring

private lemma evalZ_pPowZ (p : List ℤ) (n : ℕ) (x : ℝ) :
    evalZ (pPowZ p n) x = evalZ p x ^ n := by
  induction n with
  | zero => simp [pPowZ, evalZ]
  | succ n ih => simp [pPowZ, evalZ_pMulZ, ih, pow_succ']

private lemma evalZ_pPadZ (p : List ℤ) (n : ℕ) (x : ℝ) : evalZ (pPadZ p n) x = evalZ p x := by
  have happ : ∀ a b : List ℤ, evalZ (a ++ b) x = evalZ a x + x ^ a.length * evalZ b x := fun a b ↦
    by induction a with
      | nil => simp [evalZ]
      | cons c cs ih => simp only [List.cons_append, evalZ, ih, List.length_cons, pow_succ']; ring
  have hrep : ∀ k : ℕ, evalZ (List.replicate k 0) x = 0 := fun k ↦ by
    induction k with | zero => simp [evalZ] | succ k ih => simp [List.replicate_succ, evalZ, ih]
  simp [pPadZ, happ, hrep]

private lemma evalZ_pCompLinZ (p : List ℤ) (a b : ℤ) (hb : (b : ℝ) ≠ 0) (u : ℝ) (hp : p ≠ []) :
    evalZ (pCompLinZ p a b) u = (b : ℝ) ^ (p.length - 1) * evalZ p (((a : ℝ) + u) / (b : ℝ)) := by
  induction p with
  | nil => contradiction
  | cons c cs ih =>
    cases cs with
    | nil => simp [pCompLinZ, evalZ]
    | cons d ds =>
      have hih := ih (List.cons_ne_nil d ds)
      simp only [pCompLinZ, evalZ_pAddZ, evalZ_pMulZ, evalZ, Int.cast_mul, Int.cast_pow,
        Int.cast_one, mul_zero, add_zero, mul_one, List.length_cons, Nat.add_sub_cancel] at hih ⊢
      rw [hih]; field_simp [hb]; rw [pow_succ']; ring

private lemma pAbsSumZ_nonneg (p : List ℤ) : 0 ≤ pAbsSumZ p := by
  induction p with | nil => simp [pAbsSumZ] | cons a as ih => dsimp only [pAbsSumZ]; positivity

private lemma abs_evalZ_le_pAbsSumZ (p : List ℤ) {u : ℝ} (hu : |u| ≤ 1) :
    |evalZ p u| ≤ (pAbsSumZ p : ℝ) := by
  induction p with
  | nil => simp [evalZ, pAbsSumZ]
  | cons a as ih =>
    simp only [evalZ, pAbsSumZ, Int.cast_add, Int.cast_natCast]
    have ha : |(a : ℝ)| = (a.natAbs : ℝ) := by simp [Int.cast_abs]
    have hmul : |u * evalZ as u| ≤ (pAbsSumZ as : ℝ) := by
      rw [abs_mul]; nlinarith [abs_nonneg (evalZ as u)]
    linarith [abs_add_le (a : ℝ) (u * evalZ as u)]

private lemma pDminZ_le_evalZ (p : List ℤ) {u : ℝ} (hu : |u| ≤ 1) :
    (pDminZ p : ℝ) ≤ evalZ p u := by
  cases p with
  | nil => simp [pDminZ, evalZ]
  | cons a as =>
    simp only [pDminZ, evalZ, Int.cast_sub]
    have h1 := abs_evalZ_le_pAbsSumZ as hu
    have hmul : |u * evalZ as u| ≤ (pAbsSumZ as : ℝ) := by
      rw [abs_mul]; nlinarith [abs_nonneg (evalZ as u)]
    linarith [(abs_le.mp hmul).1]

private lemma pDivTruncZ_length (m : ℕ) (rem d : List ℤ) (d0 : ℤ) :
    (pDivTruncZ m rem d d0).length = m := by
  induction m generalizing rem with | zero => rfl | succ m ih => simp [pDivTruncZ, ih]

private lemma integral_evalZ_deg4 (S : List ℤ) (hS : S.length = 5) :
    (∫ u in (-1 : ℝ)..1, evalZ S u) = (deg4IntNum S : ℝ) / 15 := by
  have hpow : ∀ k : ℕ, (∫ u in (-1 : ℝ)..1, u ^ k) =
      if k % 2 = 0 then 2 / (k + 1 : ℝ) else 0 := fun k ↦ by
    have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t ^ (k + 1) / (k + 1 : ℝ)) (x ^ k) x := fun x _ ↦ by
      have hk : (k + 1 : ℝ) ≠ 0 := by positivity
      simpa [hk, mul_comm] using (hasDerivAt_pow (k + 1) x).div_const (k + 1 : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_pow k).intervalIntegrable _ _), one_pow]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), hodd.neg_one_pow]; ring
    · have heven : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), heven.neg_one_pow]; ring
  rcases S with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | _⟩⟩⟩⟩⟩
  · simp only [List.length_nil] at hS; omega
  · simp only [List.length_cons, List.length_nil] at hS; omega
  · simp only [List.length_cons, List.length_nil] at hS; omega
  · simp only [List.length_cons, List.length_nil] at hS; omega
  · simp only [List.length_cons, List.length_nil] at hS; omega
  · have hint : ∀ (c : ℝ) (k : ℕ), IntervalIntegrable (fun u : ℝ ↦ c * u ^ k) volume (-1) 1 :=
      fun c k ↦ (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _
    rw [show (fun u : ℝ ↦ evalZ [s0, s1, s2, s3, s4] u) =
        fun u : ℝ ↦ ((s0 : ℝ) * u ^ 0 + (s1 : ℝ) * u ^ 1) +
          ((s2 : ℝ) * u ^ 2 + (s3 : ℝ) * u ^ 3) + (s4 : ℝ) * u ^ 4 by ext u; simp [evalZ]; ring,
      intervalIntegral.integral_add
        (((hint _ 0).add (hint _ 1)).add ((hint _ 2).add (hint _ 3))) (hint _ 4),
      intervalIntegral.integral_add ((hint _ 0).add (hint _ 1)) ((hint _ 2).add (hint _ 3)),
      intervalIntegral.integral_add (hint _ 0) (hint _ 1),
      intervalIntegral.integral_add (hint _ 2) (hint _ 3)]
    simp only [intervalIntegral.integral_const_mul, hpow, deg4IntNum]; norm_num; ring
  · simp only [List.length_cons] at hS; omega

private lemma integral_rat_panel_bound {N D : List ℤ} (hlen : N.length = D.length) (hN : N ≠ [])
    {n i : ℕ} (hn : 0 < n) {K E : ℤ} (hK : 0 < K) (hE : 0 < E) {intS errNum : ℤ}
    (hcheck : checkPanelZ N D n i K E = (true, intS, errNum)) :
    (∀ z ∈ Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n), 0 < evalZ D z) ∧
      |(∫ z in ((i : ℝ) / n)..(((i : ℝ) + 1) / n), evalZ N z / evalZ D z) -
          (intS : ℝ) / (30 * (n : ℝ) * (K : ℝ))| ≤ (errNum : ℝ) / ((n : ℝ) * (E : ℝ)) := by
  have hD : D ≠ [] := fun h ↦ hN (List.eq_nil_of_length_eq_zero (by rw [hlen, h]; rfl))
  set a : ℤ := 2 * (i : ℤ) + 1; set b : ℤ := 2 * (n : ℤ)
  set Nt := pCompLinZ N a b; set Dt := pCompLinZ D a b
  set d0 := match Dt with | [] => (1 : ℤ) | c :: _ => c; set Dmin := pDminZ Dt
  have hDmin_pos : 0 < Dmin := by
    by_contra hle; push Not at hle
    have hfalse : checkPanelZ N D n i K E = (false, 0, 0) := by
      dsimp only [checkPanelZ]; exact ite_eq_left_iff.mpr fun h ↦ absurd hle h
    rw [hfalse] at hcheck; exact Bool.false_ne_true (by simpa using congrArg Prod.fst hcheck)
  have hcheck_eq : intS = deg4IntNum (pDivTruncZ 5 (pScaleZ K Nt) Dt d0) ∧
      errNum = (pAbsSumZ (pSubZ (pScaleZ K Nt)
        (pMulZ (pDivTruncZ 5 (pScaleZ K Nt) Dt d0) Dt)) * E) / (K * Dmin) + 1 := by
    dsimp only [checkPanelZ] at hcheck
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hDmin_pos))] at hcheck
    exact ⟨(Prod.mk.inj (Prod.mk.inj hcheck).2).1.symm,
      (Prod.mk.inj (Prod.mk.inj hcheck).2).2.symm⟩
  set S := pDivTruncZ 5 (pScaleZ K Nt) Dt d0; set R := pSubZ (pScaleZ K Nt) (pMulZ S Dt)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by dsimp only [b]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hK_pos : (0 : ℝ) < (K : ℝ) := Int.cast_pos.mpr hK
  have hE_pos : (0 : ℝ) < (E : ℝ) := Int.cast_pos.mpr hE
  have hDmin_posR : (0 : ℝ) < (Dmin : ℝ) := Int.cast_pos.mpr hDmin_pos
  have hposD : ∀ z ∈ Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n), 0 < evalZ D z := fun z hz ↦ by
    set u : ℝ := (b : ℝ) * z - (a : ℝ)
    have hu : |u| ≤ 1 := by
      rw [abs_le]
      have hz1 := mul_le_mul_of_nonneg_left hz.1 hn_pos.le
      have hz2 := mul_le_mul_of_nonneg_left hz.2 hn_pos.le
      rw [mul_div_cancel₀ _ hn_pos.ne'] at hz1 hz2
      dsimp only [u, a, b]; push_cast; constructor <;> linarith
    have hDt := evalZ_pCompLinZ D a b hb_pos.ne' u hD
    rw [show ((a : ℝ) + u) / (b : ℝ) = z by dsimp only [u]; field_simp [hb_pos.ne']; ring] at hDt
    have hDt_pos : 0 < evalZ Dt u := lt_of_lt_of_le hDmin_posR (pDminZ_le_evalZ Dt hu)
    rw [show evalZ Dt u = (b : ℝ) ^ (D.length - 1) * evalZ D z from hDt] at hDt_pos
    exact pos_of_mul_pos_right hDt_pos (pow_nonneg hb_pos.le _)
  refine ⟨hposD, ?_⟩
  have hsub_int : (∫ z in ((i : ℝ) / n)..(((i : ℝ) + 1) / n), evalZ N z / evalZ D z) =
      (1 / (2 * (n : ℝ))) * ∫ u in (-1 : ℝ)..1, evalZ Nt u / evalZ Dt u := by
    let f : ℝ → ℝ := fun z ↦ evalZ N z / evalZ D z
    have hcomp := intervalIntegral.integral_comp_mul_add (f := f) (a := (-1 : ℝ)) (b := 1)
      (c := 1 / (2 * (n : ℝ))) (d := (2 * (i : ℝ) + 1) / (2 * (n : ℝ))) (by positivity)
    rw [show (1 / (2 * (n : ℝ))) * (-1) + (2 * (i : ℝ) + 1) / (2 * (n : ℝ)) = (i : ℝ) / n by
          field_simp [hn_pos.ne']; ring,
      show (1 / (2 * (n : ℝ))) * 1 + (2 * (i : ℝ) + 1) / (2 * (n : ℝ)) = ((i : ℝ) + 1) / n by
          field_simp [hn_pos.ne']; ring,
      smul_eq_mul, one_div, inv_inv,
      show (2 * (n : ℝ))⁻¹ = 1 / (2 * (n : ℝ)) from (one_div _).symm] at hcomp
    have hcongr : (∫ u in (-1 : ℝ)..1,
          f ((1 / (2 * (n : ℝ))) * u + (2 * (i : ℝ) + 1) / (2 * (n : ℝ)))) =
        ∫ u in (-1 : ℝ)..1, evalZ Nt u / evalZ Dt u :=
      intervalIntegral.integral_congr fun u _ ↦ by
        dsimp only [f]
        rw [show (1 / (2 * (n : ℝ))) * u + (2 * (i : ℝ) + 1) / (2 * (n : ℝ)) =
              ((a : ℝ) + u) / (b : ℝ) by
            dsimp only [a, b]; push_cast; field_simp [hn_pos.ne']; ring,
          evalZ_pCompLinZ N a b hb_pos.ne' u hN, evalZ_pCompLinZ D a b hb_pos.ne' u hD,
          hlen, mul_div_mul_left _ _ (pow_pos hb_pos _).ne']
    rw [hcongr] at hcomp
    have h2n_ne : (2 * (n : ℝ)) ≠ 0 := by positivity
    calc _ = (1 / (2 * (n : ℝ))) * ((2 * (n : ℝ)) *
            ∫ z in ((i : ℝ) / n)..(((i : ℝ) + 1) / n), f z) := by
            dsimp only [f]; field_simp [h2n_ne]
      _ = _ := by rw [← hcomp]
  have hS_int : (∫ u in (-1 : ℝ)..1, evalZ S u / (K : ℝ)) = (intS : ℝ) / (15 * (K : ℝ)) := by
    rw [intervalIntegral.integral_div, integral_evalZ_deg4 S (pDivTruncZ_length 5 _ _ _),
      ← hcheck_eq.1, div_div]
  have hint_rat : IntervalIntegrable (fun u : ℝ ↦ evalZ Nt u / evalZ Dt u) volume (-1) 1 :=
    ((continuous_evalZ Nt).continuousOn.div (continuous_evalZ Dt).continuousOn fun u hu ↦
      (lt_of_lt_of_le hDmin_posR (pDminZ_le_evalZ Dt (abs_le.mpr hu))).ne')
        |>.intervalIntegrable_of_Icc (by norm_num)
  have hint_S : IntervalIntegrable (fun u : ℝ ↦ evalZ S u / (K : ℝ)) volume (-1) 1 :=
    ((continuous_evalZ S).div_const (K : ℝ)).intervalIntegrable _ _
  have hpt : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      |evalZ Nt u / evalZ Dt u - evalZ S u / (K : ℝ)| ≤ (errNum : ℝ) / (E : ℝ) := fun u hu ↦ by
    have hDt_pos : 0 < evalZ Dt u := lt_of_lt_of_le hDmin_posR (pDminZ_le_evalZ Dt (abs_le.mpr hu))
    have hR_eq : evalZ Nt u / evalZ Dt u - evalZ S u / (K : ℝ) =
        evalZ R u / ((K : ℝ) * evalZ Dt u) := by
      have h1 : evalZ R u = (K : ℝ) * evalZ Nt u - evalZ S u * evalZ Dt u := by
        dsimp only [R]; rw [evalZ_pSubZ, evalZ_pScaleZ, evalZ_pMulZ]
      rw [h1]; field_simp [hK_pos.ne', hDt_pos.ne']
    rw [hR_eq, abs_div, abs_of_pos (mul_pos hK_pos hDt_pos)]
    have h1 : |evalZ R u| / ((K : ℝ) * evalZ Dt u) ≤ (pAbsSumZ R : ℝ) / ((K : ℝ) * (Dmin : ℝ)) :=
      div_le_div₀ (by exact_mod_cast pAbsSumZ_nonneg R) (abs_evalZ_le_pAbsSumZ R (abs_le.mpr hu))
        (mul_pos hK_pos hDmin_posR)
        (mul_le_mul_of_nonneg_left (pDminZ_le_evalZ Dt (abs_le.mpr hu)) hK_pos.le)
    have h2 : (pAbsSumZ R : ℝ) / ((K : ℝ) * (Dmin : ℝ)) ≤ (errNum : ℝ) / (E : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hK_pos hDmin_posR) hE_pos]
      have hlt : pAbsSumZ R * E < ((pAbsSumZ R * E) / (K * Dmin) + 1) * (K * Dmin) := by
        have hdm := Int.mul_ediv_add_emod (pAbsSumZ R * E) (K * Dmin)
        have hml := Int.emod_lt_of_pos (pAbsSumZ R * E) (mul_pos hK hDmin_pos); nlinarith
      have hltR : ((pAbsSumZ R * E : ℤ) : ℝ) <
          ((((pAbsSumZ R * E) / (K * Dmin) + 1) * (K * Dmin) : ℤ) : ℝ) := Int.cast_lt.mpr hlt
      rw [hcheck_eq.2]; push_cast at hltR ⊢; linarith
    exact h1.trans h2
  have hdiff_int : |(∫ u in (-1 : ℝ)..1, evalZ Nt u / evalZ Dt u) -
        (intS : ℝ) / (15 * (K : ℝ))| ≤ 2 * ((errNum : ℝ) / (E : ℝ)) := by
    rw [← hS_int, ← intervalIntegral.integral_sub hint_rat hint_S]
    have hnorm := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun u : ℝ ↦ evalZ Nt u / evalZ Dt u - evalZ S u / (K : ℝ))
      (a := (-1 : ℝ)) (b := 1) (by norm_num)
    simp only [Real.norm_eq_abs] at hnorm
    calc _ ≤ _ := hnorm
      _ ≤ ∫ _ in (-1 : ℝ)..1, (errNum : ℝ) / (E : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num) (hint_rat.sub hint_S).abs
            intervalIntegrable_const hpt
      _ = 2 * ((errNum : ℝ) / (E : ℝ)) := by simp; ring
  rw [hsub_int,
    show (1 / (2 * (n : ℝ))) * (∫ u in (-1 : ℝ)..1, evalZ Nt u / evalZ Dt u) -
        (intS : ℝ) / (30 * (n : ℝ) * (K : ℝ)) =
      (1 / (2 * (n : ℝ))) * ((∫ u in (-1 : ℝ)..1, evalZ Nt u / evalZ Dt u) -
        (intS : ℝ) / (15 * (K : ℝ))) by field_simp [hn_pos.ne', hK_pos.ne']; ring,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (n : ℝ)))]
  calc _ ≤ (1 / (2 * (n : ℝ))) * (2 * ((errNum : ℝ) / (E : ℝ))) :=
        mul_le_mul_of_nonneg_left hdiff_int (by positivity)
    _ = (errNum : ℝ) / ((n : ℝ) * (E : ℝ)) := by field_simp [hn_pos.ne', hE_pos.ne']

private lemma integral_rat_unit_bound {N D : List ℤ} (hlen : N.length = D.length) (hN : N ≠ [])
    {n : ℕ} (hn : 0 < n) {K E valSum errSum : ℤ} (hK : 0 < K) (hE : 0 < E)
    (hsum : sumPanelsZ N D n K E = (true, valSum, errSum)) :
    |(∫ z in (0 : ℝ)..1, evalZ N z / evalZ D z) -
        (valSum : ℝ) / (30 * (n : ℝ) * (K : ℝ))| ≤ (errSum : ℝ) / ((n : ℝ) * (E : ℝ)) := by
  have hpref : ∀ (m : ℕ) {vs es : ℤ}, sumPanelsAux N D n K E m = (true, vs, es) →
      IntervalIntegrable (fun z : ℝ ↦ evalZ N z / evalZ D z) volume 0 ((m : ℝ) / n) ∧
        |(∫ z in (0 : ℝ)..((m : ℝ) / n), evalZ N z / evalZ D z) -
            (vs : ℝ) / (30 * (n : ℝ) * (K : ℝ))| ≤ (es : ℝ) / ((n : ℝ) * (E : ℝ)) := by
    intro m; induction m with
    | zero =>
      intro vs es hs; simp only [sumPanelsAux, Prod.mk.injEq] at hs
      rcases hs with ⟨_, rfl, rfl⟩
      simp only [Nat.cast_zero, zero_div]; exact ⟨IntervalIntegrable.refl, by simp⟩
    | succ m ih =>
      intro vs es hs; dsimp only [sumPanelsAux] at hs
      rcases h1 : sumPanelsAux N D n K E m with ⟨ok1, v1, e1⟩
      rcases h2 : checkPanelZ N D n m K E with ⟨ok2, v2, e2⟩
      rw [h1, h2] at hs; dsimp only at hs
      rcases Bool.and_eq_true_iff.mp (Prod.mk.inj hs).1 with ⟨rfl, rfl⟩
      have hv : vs = v1 + v2 := (Prod.mk.inj (Prod.mk.inj hs).2).1.symm
      have he : es = e1 + e2 := (Prod.mk.inj (Prod.mk.inj hs).2).2.symm
      have hprev := ih h1; have hpanel := integral_rat_panel_bound hlen hN hn hK hE h2
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hint_panel : IntervalIntegrable (fun z : ℝ ↦ evalZ N z / evalZ D z) volume
          ((m : ℝ) / n) (((m : ℝ) + 1) / n) :=
        ((continuous_evalZ N).continuousOn.div (continuous_evalZ D).continuousOn fun z hz ↦
          (hpanel.1 z hz).ne').intervalIntegrable_of_Icc
          (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
      rw [show (((m + 1 : ℕ) : ℝ) / (n : ℝ)) = ((m : ℝ) + 1) / (n : ℝ) by push_cast; rfl]
      refine ⟨hprev.1.trans hint_panel, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hprev.1 hint_panel, hv, he]; push_cast
      rw [show ((∫ z in (0 : ℝ)..((m : ℝ) / n), evalZ N z / evalZ D z) +
            ∫ z in ((m : ℝ) / n)..(((m : ℝ) + 1) / n), evalZ N z / evalZ D z) -
          ((v1 : ℝ) + (v2 : ℝ)) / (30 * (n : ℝ) * (K : ℝ)) =
          ((∫ z in (0 : ℝ)..((m : ℝ) / n), evalZ N z / evalZ D z) -
              (v1 : ℝ) / (30 * (n : ℝ) * (K : ℝ))) +
            ((∫ z in ((m : ℝ) / n)..(((m : ℝ) + 1) / n), evalZ N z / evalZ D z) -
              (v2 : ℝ) / (30 * (n : ℝ) * (K : ℝ))) by ring]
      calc _ ≤ _ + _ := abs_add_le _ _
        _ ≤ (e1 : ℝ) / ((n : ℝ) * (E : ℝ)) + (e2 : ℝ) / ((n : ℝ) * (E : ℝ)) :=
            add_le_add hprev.2 hpanel.2
        _ = ((e1 : ℝ) + (e2 : ℝ)) / ((n : ℝ) * (E : ℝ)) := by ring
  have h := (hpref n hsum).2; rwa [div_self (Nat.cast_pos.mpr hn).ne'] at h

/-! ### Section 2: `atanInt` complementarity and Padé bounds $L_8 \le I(w, 1) \le U_9$ -/

private lemma atanInt_eq_arctan {β d : ℝ} (hβ : 0 < β) (hd : 0 < d) :
    atanInt β d = Real.arctan (Real.sqrt (β / d)) / Real.sqrt (β * d) := by
  rw [atanInt_eq]; let c := Real.sqrt (β / d)
  have hden_ne : ∀ t : ℝ, β * t ^ 2 + d ≠ 0 := fun t ↦ (by positivity : 0 < β * t ^ 2 + d).ne'
  have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Real.arctan (c * x) / Real.sqrt (β * d))
        (1 / (β * t ^ 2 + d)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ c * x) c t := by simpa using (hasDerivAt_id' t).const_mul c
    refine (((Real.hasDerivAt_arctan (c * t)).comp t h1).div_const
      (Real.sqrt (β * d))).congr_deriv ?_
    have hc2 : c ^ 2 = β / d := Real.sq_sqrt (by positivity)
    have hcsq : c / Real.sqrt (β * d) = 1 / d := by
      dsimp only [c]; rw [Real.sqrt_div hβ.le, Real.sqrt_mul hβ.le]
      field_simp [(Real.sqrt_pos.mpr hβ).ne', (Real.sqrt_pos.mpr hd).ne']; rw [Real.sq_sqrt hd.le]
    have hden_eq : (1 + (c * t) ^ 2) * d = β * t ^ 2 + d := by
      rw [mul_pow, hc2]; field_simp [hd.ne']; ring
    rw [show 1 / (1 + (c * t) ^ 2) * c / Real.sqrt (β * d) =
      (1 / (1 + (c * t) ^ 2)) * (c / Real.sqrt (β * d)) by ring, hcsq]
    field_simp [hd.ne', hden_ne t]; linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((continuous_const.div (by fun_prop) hden_ne).intervalIntegrable _ _)]; simp [c]

/-- Complementarity identity $I(\beta, d) = \frac{\pi}{2\sqrt{\beta d}} - I(d, \beta)$
for positive parameters $\beta, d > 0$. -/
theorem atanInt_flip {β d : ℝ} (hβ : 0 < β) (hd : 0 < d) :
    atanInt β d = Real.pi / (2 * Real.sqrt (β * d)) - atanInt d β := by
  rw [atanInt_eq_arctan hβ hd, atanInt_eq_arctan hd hβ, mul_comm d β,
    show Real.sqrt (d / β) = (Real.sqrt (β / d))⁻¹ by
      rw [Real.sqrt_div hd.le, Real.sqrt_div hβ.le, inv_div],
    Real.arctan_inv_of_pos (Real.sqrt_pos.mpr (div_pos hβ hd))]
  ring

private noncomputable def L8Num (w : ℝ) : ℝ :=
  15159 * w ^ 3 + 147455 * w ^ 2 + 345345 * w + 225225
private noncomputable def L8Den (w : ℝ) : ℝ :=
  1225 * w ^ 4 + 44100 * w ^ 3 + 242550 * w ^ 2 + 420420 * w + 225225
private noncomputable def U9Num (w : ℝ) : ℝ :=
  16384 * w ^ 4 + 638055 * w ^ 3 + 3738735 * w ^ 2 + 6831825 * w + 3828825
private noncomputable def U9Den (w : ℝ) : ℝ :=
  99225 * w ^ 4 + 1455300 * w ^ 3 + 5675670 * w ^ 2 + 8108100 * w + 3828825
private noncomputable def padeGap (W : ℝ) : ℝ := 20070400 * W ^ 8 / (L8Den W * U9Den W)

private lemma continuous_U9Num : Continuous U9Num := by
  change Continuous fun w : ℝ ↦
    16384 * w ^ 4 + 638055 * w ^ 3 + 3738735 * w ^ 2 + 6831825 * w + 3828825; fun_prop

private lemma continuous_U9Den : Continuous U9Den := by
  change Continuous fun w : ℝ ↦
    99225 * w ^ 4 + 1455300 * w ^ 3 + 5675670 * w ^ 2 + 8108100 * w + 3828825; fun_prop

private lemma integral_pow_zero_one (k : ℕ) : (∫ t in (0 : ℝ)..1, t ^ k) = 1 / (k + 1 : ℝ) := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t ^ (k + 1) / (k + 1 : ℝ)) (x ^ k) x := fun x _ ↦ by
    have hk : (k + 1 : ℝ) ≠ 0 := by positivity
    simpa [hk, mul_comm] using (hasDerivAt_pow (k + 1) x).div_const (k + 1 : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_pow k).intervalIntegrable _ _),
    one_pow, zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero]

private lemma int_add_cont {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ t in (0 : ℝ)..1, (f t + g t)) = (∫ t in (0 : ℝ)..1, f t) + ∫ t in (0 : ℝ)..1, g t :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

private lemma integral_even_poly5 (a0 a1 a2 a3 a4 : ℝ) :
    (∫ t in (0 : ℝ)..1, a0 + a1 * t ^ 2 + a2 * t ^ 4 + a3 * t ^ 6 + a4 * t ^ 8) =
      a0 + a1 / 3 + a2 / 5 + a3 / 7 + a4 / 9 := by
  rw [show (fun t : ℝ ↦ a0 + a1 * t ^ 2 + a2 * t ^ 4 + a3 * t ^ 6 + a4 * t ^ 8) =
    fun t : ℝ ↦ (((a0 * t ^ 0 + a1 * t ^ 2) + a2 * t ^ 4) + a3 * t ^ 6) + a4 * t ^ 8 by
      ext t; ring]
  repeat rw [int_add_cont (by fun_prop) (by fun_prop)]
  simp only [intervalIntegral.integral_const_mul, integral_pow_zero_one]; norm_num; ring

private lemma L8_le_atanInt_one {w : ℝ} (hw : 0 ≤ w) : L8Num w / L8Den w ≤ atanInt w 1 := by
  rw [atanInt_eq]
  let c8 : ℝ := 35 * w ^ 4 + 1260 * w ^ 3 + 6930 * w ^ 2 + 12012 * w + 6435
  let p8 : ℝ → ℝ := fun t ↦ 6435 * t ^ 8 - 12012 * t ^ 6 + 6930 * t ^ 4 - 1260 * t ^ 2 + 35
  let q8 : ℝ → ℝ := fun t ↦ -6435 * w ^ 3 * t ^ 6 + (12012 * w ^ 3 + 6435 * w ^ 2) * t ^ 4 +
    (-6930 * w ^ 3 - 12012 * w ^ 2 - 6435 * w) * t ^ 2 +
    (1260 * w ^ 3 + 6930 * w ^ 2 + 12012 * w + 6435)
  have hc8_pos : 0 < c8 := by dsimp only [c8]; positivity
  have hden_pos : ∀ t : ℝ, 0 < w * t ^ 2 + 1 := fun t ↦ by positivity
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ c8 ^ 2 / (w * t ^ 2 + 1)) volume 0 1 :=
    (continuous_const.div (by fun_prop) fun t ↦ (hden_pos t).ne').intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    ((by fun_prop : Continuous fun t ↦ c8 * q8 t + w ^ 4 * (q8 t * p8 t)).intervalIntegrable _ _)
    hint_rhs fun t _ ↦ by
      rw [le_div_iff₀ (hden_pos t)]
      have : c8 ^ 2 - (c8 * q8 t + w ^ 4 * (q8 t * p8 t)) * (w * t ^ 2 + 1) = w ^ 8 * p8 t ^ 2 :=
        by dsimp only [c8, p8, q8]; ring
      linarith [show 0 ≤ w ^ 8 * p8 t ^ 2 by positivity]
  have horth : ∀ k : ℕ, k ≤ 3 → (∫ t in (0 : ℝ)..1, t ^ (2 * k) * p8 t) = 0 := fun k hk ↦ by
    rw [show (fun t : ℝ ↦ t ^ (2 * k) * p8 t) = fun t : ℝ ↦
      (((6435 * t ^ (2 * k + 8) + (-12012) * t ^ (2 * k + 6)) + 6930 * t ^ (2 * k + 4)) +
        (-1260) * t ^ (2 * k + 2)) + 35 * t ^ (2 * k) by ext t; dsimp only [p8]; ring]
    repeat rw [int_add_cont (by fun_prop) (by fun_prop)]
    simp only [intervalIntegral.integral_const_mul, integral_pow_zero_one]
    interval_cases k <;> norm_num
  have hqp : (∫ t in (0 : ℝ)..1, q8 t * p8 t) = 0 := by
    rw [show (fun t : ℝ ↦ q8 t * p8 t) = fun t : ℝ ↦
      (((-6435 * w ^ 3) * (t ^ 6 * p8 t) + (12012 * w ^ 3 + 6435 * w ^ 2) * (t ^ 4 * p8 t)) +
        (-6930 * w ^ 3 - 12012 * w ^ 2 - 6435 * w) * (t ^ 2 * p8 t)) +
        (1260 * w ^ 3 + 6930 * w ^ 2 + 12012 * w + 6435) * (t ^ 0 * p8 t) by
          ext t; dsimp only [q8]; ring]
    repeat rw [int_add_cont (by fun_prop) (by fun_prop)]
    simp only [intervalIntegral.integral_const_mul]
    rw [horth 3 (by omega), horth 2 (by omega), horth 1 (by omega), horth 0 (by omega)]; ring
  have hq8_int : (∫ t in (0 : ℝ)..1, q8 t) = L8Num w / 35 := by
    have h := integral_even_poly5 (1260 * w ^ 3 + 6930 * w ^ 2 + 12012 * w + 6435)
      (-6930 * w ^ 3 - 12012 * w ^ 2 - 6435 * w) (12012 * w ^ 3 + 6435 * w ^ 2) (-6435 * w ^ 3) 0
    rw [show q8 = fun t : ℝ ↦ (1260 * w ^ 3 + 6930 * w ^ 2 + 12012 * w + 6435) +
      (-6930 * w ^ 3 - 12012 * w ^ 2 - 6435 * w) * t ^ 2 +
      (12012 * w ^ 3 + 6435 * w ^ 2) * t ^ 4 + (-6435 * w ^ 3) * t ^ 6 + 0 * t ^ 8 by
        ext t; dsimp only [q8]; ring, h]
    dsimp only [L8Num]; ring
  rw [int_add_cont (by fun_prop) (by fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hq8_int, hqp,
    show (∫ t in (0 : ℝ)..1, c8 ^ 2 / (w * t ^ 2 + 1)) =
      c8 ^ 2 * ∫ t in (0 : ℝ)..1, 1 / (w * t ^ 2 + 1) by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring] at hmono
  rw [show L8Den w = 35 * c8 by dsimp only [L8Den, c8]; ring,
    div_le_iff₀ (by positivity : 0 < 35 * c8)]
  nlinarith [sq_pos_of_pos hc8_pos]

private lemma atanInt_one_le_U9 {w : ℝ} (hw : 0 ≤ w) : atanInt w 1 ≤ U9Num w / U9Den w := by
  rw [atanInt_eq]
  let c9 : ℝ := 315 * w ^ 4 + 4620 * w ^ 3 + 18018 * w ^ 2 + 25740 * w + 12155
  let p9 : ℝ → ℝ := fun t ↦
    12155 * t ^ 9 - 25740 * t ^ 7 + 18018 * t ^ 5 - 4620 * t ^ 3 + 315 * t
  let q9 : ℝ → ℝ := fun t ↦ 12155 * w ^ 4 * t ^ 8 + (-25740 * w ^ 4 - 12155 * w ^ 3) * t ^ 6 +
    (18018 * w ^ 4 + 25740 * w ^ 3 + 12155 * w ^ 2) * t ^ 4 +
    (-4620 * w ^ 4 - 18018 * w ^ 3 - 25740 * w ^ 2 - 12155 * w) * t ^ 2 +
    (315 * w ^ 4 + 4620 * w ^ 3 + 18018 * w ^ 2 + 25740 * w + 12155)
  let s9 : ℝ → ℝ := fun t ↦ -12155 * w ^ 3 * t ^ 6 + (25740 * w ^ 3 + 12155 * w ^ 2) * t ^ 4 +
    (-18018 * w ^ 3 - 25740 * w ^ 2 - 12155 * w) * t ^ 2 +
    (4620 * w ^ 3 + 18018 * w ^ 2 + 25740 * w + 12155)
  have hc9_pos : 0 < c9 := by dsimp only [c9]; positivity
  have hden_pos : ∀ t : ℝ, 0 < w * t ^ 2 + 1 := fun t ↦ by positivity
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ c9 ^ 2 / (w * t ^ 2 + 1)) volume 0 1 :=
    (continuous_const.div (by fun_prop) fun t ↦ (hden_pos t).ne').intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint_lhs
    ((by fun_prop : Continuous fun t ↦ c9 * q9 t + -(w ^ 5 * (t * p9 t * s9 t))).intervalIntegrable
      _ _) fun t _ ↦ by
      rw [div_le_iff₀ (hden_pos t)]
      have : (c9 * q9 t + -(w ^ 5 * (t * p9 t * s9 t))) * (w * t ^ 2 + 1) - c9 ^ 2 =
          w ^ 9 * p9 t ^ 2 := by dsimp only [c9, p9, q9, s9]; ring
      linarith [show 0 ≤ w ^ 9 * p9 t ^ 2 by positivity]
  have horth : ∀ k : ℕ, k ≤ 3 → (∫ t in (0 : ℝ)..1, t ^ (2 * k + 1) * p9 t) = 0 := fun k hk ↦ by
    rw [show (fun t : ℝ ↦ t ^ (2 * k + 1) * p9 t) = fun t : ℝ ↦
      (((12155 * t ^ (2 * k + 10) + (-25740) * t ^ (2 * k + 8)) + 18018 * t ^ (2 * k + 6)) +
        (-4620) * t ^ (2 * k + 4)) + 315 * t ^ (2 * k + 2) by ext t; dsimp only [p9]; ring]
    repeat rw [int_add_cont (by fun_prop) (by fun_prop)]
    simp only [intervalIntegral.integral_const_mul, integral_pow_zero_one]
    interval_cases k <;> norm_num
  have hs9_int : (∫ t in (0 : ℝ)..1, t * p9 t * s9 t) = 0 := by
    rw [show (fun t : ℝ ↦ t * p9 t * s9 t) = fun t : ℝ ↦
      (((-12155 * w ^ 3) * (t ^ 7 * p9 t) + (25740 * w ^ 3 + 12155 * w ^ 2) * (t ^ 5 * p9 t)) +
        (-18018 * w ^ 3 - 25740 * w ^ 2 - 12155 * w) * (t ^ 3 * p9 t)) +
        (4620 * w ^ 3 + 18018 * w ^ 2 + 25740 * w + 12155) * (t ^ 1 * p9 t) by
          ext t; dsimp only [s9]; ring]
    repeat rw [int_add_cont (by fun_prop) (by fun_prop)]
    simp only [intervalIntegral.integral_const_mul]
    rw [horth 3 (by omega), horth 2 (by omega), horth 1 (by omega), horth 0 (by omega)]; ring
  have hq9_int : (∫ t in (0 : ℝ)..1, q9 t) = U9Num w / 315 := by
    have h := integral_even_poly5 (315 * w ^ 4 + 4620 * w ^ 3 + 18018 * w ^ 2 + 25740 * w + 12155)
      (-4620 * w ^ 4 - 18018 * w ^ 3 - 25740 * w ^ 2 - 12155 * w)
      (18018 * w ^ 4 + 25740 * w ^ 3 + 12155 * w ^ 2) (-25740 * w ^ 4 - 12155 * w ^ 3)
      (12155 * w ^ 4)
    rw [show q9 = fun t : ℝ ↦ (315 * w ^ 4 + 4620 * w ^ 3 + 18018 * w ^ 2 + 25740 * w + 12155) +
      (-4620 * w ^ 4 - 18018 * w ^ 3 - 25740 * w ^ 2 - 12155 * w) * t ^ 2 +
      (18018 * w ^ 4 + 25740 * w ^ 3 + 12155 * w ^ 2) * t ^ 4 +
      (-25740 * w ^ 4 - 12155 * w ^ 3) * t ^ 6 + 12155 * w ^ 4 * t ^ 8 by
        ext t; dsimp only [q9]; ring, h]
    dsimp only [U9Num]; ring
  rw [int_add_cont (by fun_prop) (by fun_prop), intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hq9_int, hs9_int,
    show (∫ t in (0 : ℝ)..1, c9 ^ 2 / (w * t ^ 2 + 1)) =
      c9 ^ 2 * ∫ t in (0 : ℝ)..1, 1 / (w * t ^ 2 + 1) by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring] at hmono
  rw [show U9Den w = 315 * c9 by dsimp only [U9Den, c9]; ring,
    le_div_iff₀ (by positivity : 0 < 315 * c9)]
  nlinarith [sq_pos_of_pos hc9_pos]

private lemma abs_atanInt_one_sub_U9_le {w W : ℝ} (hw0 : 0 ≤ w) (hwW : w ≤ W) :
    |atanInt w 1 - U9Num w / U9Den w| ≤ padeGap W := by
  have hlo := L8_le_atanInt_one hw0; have hhi := atanInt_one_le_U9 hw0
  have hW0 : 0 ≤ W := le_trans hw0 hwW
  have hL8 : 0 < L8Den w := by dsimp only [L8Den]; positivity
  have hU9 : 0 < U9Den w := by dsimp only [U9Den]; positivity
  have hL8W : 0 < L8Den W := by dsimp only [L8Den]; positivity
  have hU9W : 0 < U9Den W := by dsimp only [U9Den]; positivity
  have hgap : U9Num w / U9Den w - L8Num w / L8Den w = padeGap w := by
    dsimp only [padeGap]; rw [div_sub_div _ _ hU9.ne' hL8.ne',
      show U9Num w * L8Den w - U9Den w * L8Num w = 20070400 * w ^ 8 by
        dsimp only [U9Num, U9Den, L8Num, L8Den]; ring, mul_comm (U9Den w)]
  have hmono_gap : padeGap w ≤ padeGap W := by
    dsimp only [padeGap]; rw [div_le_div_iff₀ (mul_pos hL8 hU9) (mul_pos hL8W hU9W)]
    have hpow : ∀ k : ℕ, k ≤ 4 → w ^ 4 * W ^ k ≤ W ^ 4 * w ^ k := fun k hk ↦ by
      rw [show w ^ 4 * W ^ k = (w ^ k * W ^ k) * w ^ (4 - k) by
            rw [mul_comm (w ^ k), mul_assoc, ← pow_add, Nat.add_sub_of_le hk]; ring,
          show W ^ 4 * w ^ k = (w ^ k * W ^ k) * W ^ (4 - k) by
            rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hk]; ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 hwW _) (by positivity)
    have p0 := hpow 0 (by omega); have p1 := hpow 1 (by omega); have p2 := hpow 2 (by omega)
    have p3 := hpow 3 (by omega); have p4 := hpow 4 (by omega)
    simp only [pow_zero, pow_one] at p0 p1
    have hD8 : w ^ 4 * L8Den W ≤ W ^ 4 * L8Den w := by dsimp only [L8Den]; linarith
    have hD9 : w ^ 4 * U9Den W ≤ W ^ 4 * U9Den w := by dsimp only [U9Den]; linarith
    nlinarith [mul_le_mul hD8 hD9 (by positivity) (by positivity)]
  rw [abs_le]; constructor <;> linarith

/-! ### Section 3: Face polynomial builders and certified face bounds -/

private def L_lcm : ℤ := 2027025
private def L3 : ℤ := 675675
private def Q1_int : ℤ := 318327
private def Q_int : List ℤ := [0, 0, 405405, 0, -96525, 0, 10010, 0, -585, 0, 22]

private def PxZ (A C : ℤ) : List ℤ :=
  pSubZ (pSubZ (pScaleZ (2 * A) Q_int) [A * L3]) (pMulZ [0, 0, C] (pSubZ [L3] Q_int))
private def PyZ (B C : ℤ) : List ℤ :=
  pSubZ (pSubZ [B * L3] (pScaleZ (2 * B) Q_int)) (pMulZ [0, 0, C] Q_int)
private def PzZ (B C : ℤ) : List ℤ := [-C * Q1_int, 0, B * (L3 - 2 * Q1_int)]

private def U9NumHomZ (numP denP : List ℤ) : List ℤ :=
  pAddZ (pScaleZ 3828825 (pPowZ denP 4))
    (pAddZ (pScaleZ 6831825 (pMulZ numP (pPowZ denP 3)))
      (pAddZ (pScaleZ 3738735 (pMulZ (pPowZ numP 2) (pPowZ denP 2)))
        (pAddZ (pScaleZ 638055 (pMulZ (pPowZ numP 3) denP)) (pScaleZ 16384 (pPowZ numP 4)))))

private def U9DenHomZ (numP denP : List ℤ) : List ℤ :=
  pAddZ (pScaleZ 3828825 (pPowZ denP 4))
    (pAddZ (pScaleZ 8108100 (pMulZ numP (pPowZ denP 3)))
      (pAddZ (pScaleZ 5675670 (pMulZ (pPowZ numP 2) (pPowZ denP 2)))
        (pAddZ (pScaleZ 1455300 (pMulZ (pPowZ numP 3) denP)) (pScaleZ 99225 (pPowZ numP 4)))))

private def padPairZ (N D : List ℤ) : List ℤ × List ℤ :=
  (pPadZ N (max N.length D.length), pPadZ D (max N.length D.length))

private def faceNonFlipZ (P_int : List ℤ) (β α γ : ℤ) : List ℤ × List ℤ :=
  padPairZ (pMulZ P_int (U9NumHomZ [β] [α, 0, γ]))
    (pScaleZ L_lcm (pMulZ [α, 0, γ] (U9DenHomZ [β] [α, 0, γ])))

private def faceFlipZ (P_int : List ℤ) (β α γ : ℤ) : List ℤ × List ℤ :=
  padPairZ (pScaleZ (-1) (pMulZ P_int (U9NumHomZ [α, 0, γ] [β])))
    (pScaleZ (L_lcm * β) (U9DenHomZ [α, 0, γ] [β]))

private lemma padPairZ_length (N D : List ℤ) :
    (padPairZ N D).1.length = (padPairZ N D).2.length := by
  dsimp only [padPairZ, pPadZ]; simp only [List.length_append, List.length_replicate]; omega

private lemma evalZ_U9_ratio (numP denP : List ℤ) (z : ℝ) (hd : 0 < evalZ denP z) :
    evalZ (U9NumHomZ numP denP) z / evalZ (U9DenHomZ numP denP) z =
      U9Num (evalZ numP z / evalZ denP z) / U9Den (evalZ numP z / evalZ denP z) := by
  simp only [U9NumHomZ, U9DenHomZ, U9Num, U9Den, evalZ_pAddZ, evalZ_pScaleZ, evalZ_pMulZ,
    evalZ_pPowZ]; push_cast; field_simp [hd.ne']; ring

private lemma evalZ_U9DenHomZ_pos (numP denP : List ℤ) (z : ℝ) (hn : 0 ≤ evalZ numP z)
    (hd : 0 < evalZ denP z) : 0 < evalZ (U9DenHomZ numP denP) z := by
  simp only [U9DenHomZ, evalZ_pAddZ, evalZ_pScaleZ, evalZ_pMulZ, evalZ_pPowZ]
  push_cast; positivity

private lemma integral_atanInt_U9_diff {P f g : ℝ → ℝ} (hP : Continuous P) (hf : Continuous f)
    (hg : Continuous g) (hfp : ∀ z, 0 < f z) (hgp : ∀ z, 0 < g z) {W B : ℝ}
    (hW : ∀ z ∈ Set.Icc (0 : ℝ) 1, f z / g z ≤ W)
    (hB : ∀ z ∈ Set.Icc (0 : ℝ) 1, |P z| / g z ≤ B) :
    |(∫ z in (0 : ℝ)..1, P z * atanInt (f z) (g z)) -
        ∫ z in (0 : ℝ)..1, P z * ((1 / g z) * (U9Num (f z / g z) / U9Den (f z / g z)))| ≤
      B * padeGap W := by
  have hat_c : Continuous (fun z : ℝ ↦ atanInt (f z) (g z)) := by
    rw [show (fun z : ℝ ↦ atanInt (f z) (g z)) =
        fun z : ℝ ↦ Real.arctan (Real.sqrt (f z / g z)) / Real.sqrt (f z * g z) from
      funext fun z ↦ atanInt_eq_arctan (hfp z) (hgp z)]
    refine (Real.continuous_arctan.comp
      (Real.continuous_sqrt.comp (hf.div hg fun z ↦ (hgp z).ne'))).div
      (Real.continuous_sqrt.comp (hf.mul hg)) fun z ↦ ?_
    exact (Real.sqrt_pos.mpr (mul_pos (hfp z) (hgp z))).ne'
  have hc1 : Continuous (fun z : ℝ ↦ P z * atanInt (f z) (g z)) := hP.mul hat_c
  have hwc : Continuous (fun z : ℝ ↦ f z / g z) := hf.div hg fun z ↦ (hgp z).ne'
  have hc2 : Continuous (fun z : ℝ ↦
      P z * ((1 / g z) * (U9Num (f z / g z) / U9Den (f z / g z)))) :=
    hP.mul ((continuous_const.div hg fun z ↦ (hgp z).ne').mul
      ((continuous_U9Num.comp hwc).div (continuous_U9Den.comp hwc) fun z ↦ by
        have : 0 ≤ f z / g z := div_nonneg (hfp z).le (hgp z).le
        exact (by dsimp only [U9Den]; positivity : 0 < U9Den (f z / g z)).ne'))
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have hnorm := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := fun z : ℝ ↦ P z * atanInt (f z) (g z) -
      P z * ((1 / g z) * (U9Num (f z / g z) / U9Den (f z / g z)))) (a := (0 : ℝ)) (b := 1)
    zero_le_one
  simp only [Real.norm_eq_abs] at hnorm
  calc _ ≤ _ := hnorm
    _ ≤ ∫ _ in (0 : ℝ)..1, B * padeGap W :=
        intervalIntegral.integral_mono_on zero_le_one ((hc1.sub hc2).abs.intervalIntegrable _ _)
          intervalIntegrable_const fun z hz ↦ by
          have hsc : atanInt (f z) (g z) = (1 / g z) * atanInt (f z / g z) 1 := by
            simp only [atanInt_eq, ← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun t _ ↦ by field_simp [(hgp z).ne']
          rw [hsc, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr (hgp z)),
            ← mul_assoc, ← div_eq_mul_one_div]
          exact mul_le_mul (hB z hz)
            (abs_atanInt_one_sub_U9_le (div_nonneg (hfp z).le (hgp z).le) (hW z hz))
            (abs_nonneg _) (le_trans (div_nonneg (abs_nonneg _) (hgp z).le) (hB z hz))
    _ = B * padeGap W := by simp

private lemma face_nf_bound {P : ℝ → ℝ} {P_int : List ℤ}
    (hP : ∀ z, evalZ P_int z = (L_lcm : ℝ) * P z) (hP_cont : Continuous P) {M_P : ℝ}
    (hMP : ∀ z ∈ Set.Icc (0 : ℝ) 1, |P z| ≤ M_P) {β α γ : ℤ}
    (hβ : 0 < β) (hα : 0 < α) (hγ : 0 ≤ γ) {W : ℝ} (hW : (β : ℝ) / (α : ℝ) ≤ W)
    {n : ℕ} (hn : 0 < n) {v e : ℤ}
    (hsum : sumPanelsZ (faceNonFlipZ P_int β α γ).1 (faceNonFlipZ P_int β α γ).2 n
      100000000 1000000000 = (true, v, e)) :
    |(∫ z in (0 : ℝ)..1, P z * atanInt (β : ℝ) ((α : ℝ) + (γ : ℝ) * z ^ 2)) -
        (0 + (v : ℝ) / (30 * (n : ℝ) * 100000000))| ≤
      M_P / (α : ℝ) * padeGap W + (e : ℝ) / ((n : ℝ) * 1000000000) := by
  have hβR : (0 : ℝ) < (β : ℝ) := Int.cast_pos.mpr hβ
  have hαR : (0 : ℝ) < (α : ℝ) := Int.cast_pos.mpr hα
  have hγR : (0 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ
  have hlen : (faceNonFlipZ P_int β α γ).1.length = (faceNonFlipZ P_int β α γ).2.length :=
    padPairZ_length _ _
  have hNne : (faceNonFlipZ P_int β α γ).1 ≠ [] := fun hnil ↦ by
    have hD0 : (faceNonFlipZ P_int β α γ).2 = [] :=
      List.eq_nil_of_length_eq_zero (by rw [← hlen, hnil]; rfl)
    have hDpos : 0 < evalZ (faceNonFlipZ P_int β α γ).2 0 := by
      have hdP : evalZ [α, 0, γ] 0 = (α : ℝ) := by simp [evalZ]
      have hbP : evalZ [β] 0 = (β : ℝ) := by simp [evalZ]
      dsimp only [faceNonFlipZ, padPairZ]; rw [evalZ_pPadZ, evalZ_pScaleZ, evalZ_pMulZ]
      have := evalZ_U9DenHomZ_pos [β] [α, 0, γ] 0 (by rw [hbP]; exact hβR.le) (by rwa [hdP])
      have : (0 : ℝ) < (L_lcm : ℝ) := by norm_num [L_lcm]
      rw [hdP]; positivity
    rw [hD0] at hDpos; simp [evalZ] at hDpos
  have hquad := integral_rat_unit_bound hlen hNne hn (by norm_num) (by norm_num) hsum
  simp only [Int.cast_ofNat] at hquad
  have hrat : (∫ z in (0 : ℝ)..1,
      evalZ (faceNonFlipZ P_int β α γ).1 z / evalZ (faceNonFlipZ P_int β α γ).2 z) =
      ∫ z in (0 : ℝ)..1, P z * ((1 / ((α : ℝ) + (γ : ℝ) * z ^ 2)) *
        (U9Num ((β : ℝ) / ((α : ℝ) + (γ : ℝ) * z ^ 2)) /
          U9Den ((β : ℝ) / ((α : ℝ) + (γ : ℝ) * z ^ 2)))) :=
    intervalIntegral.integral_congr fun z _ ↦ by
      have hdP : evalZ [α, 0, γ] z = (α : ℝ) + (γ : ℝ) * z ^ 2 := by simp [evalZ]; ring
      have hbP : evalZ [β] z = (β : ℝ) := by simp [evalZ]
      have hd_pos : 0 < (α : ℝ) + (γ : ℝ) * z ^ 2 := by positivity
      have hL : (L_lcm : ℝ) ≠ 0 := by norm_num [L_lcm]
      have hu := evalZ_U9_ratio [β] [α, 0, γ] z (by rwa [hdP]); rw [hdP, hbP] at hu
      have huD := evalZ_U9DenHomZ_pos [β] [α, 0, γ] z (by rw [hbP]; exact hβR.le) (by rwa [hdP])
      dsimp only [faceNonFlipZ, padPairZ]
      rw [evalZ_pPadZ, evalZ_pPadZ, evalZ_pMulZ, evalZ_pScaleZ, evalZ_pMulZ, hP z, hdP, ← hu]
      field_simp [hL, hd_pos.ne', huD.ne']
  rw [hrat] at hquad
  have hpade := integral_atanInt_U9_diff hP_cont continuous_const (by fun_prop) (fun _ ↦ hβR)
    (fun z ↦ by positivity : ∀ z : ℝ, 0 < (α : ℝ) + (γ : ℝ) * z ^ 2)
    (fun z _ ↦ (div_le_div_of_nonneg_left hβR.le hαR
      (by linarith [mul_nonneg hγR (sq_nonneg z)])).trans hW)
    (fun z hz ↦ div_le_div₀ (le_trans (abs_nonneg _) (hMP z hz)) (hMP z hz) hαR
      (by linarith [mul_nonneg hγR (sq_nonneg z)]))
  rw [zero_add, show (∫ z in (0 : ℝ)..1, P z * atanInt (β : ℝ) ((α : ℝ) + (γ : ℝ) * z ^ 2)) -
        (v : ℝ) / (30 * (n : ℝ) * 100000000) =
      ((∫ z in (0 : ℝ)..1, P z * atanInt (β : ℝ) ((α : ℝ) + (γ : ℝ) * z ^ 2)) -
        ∫ z in (0 : ℝ)..1, P z * ((1 / ((α : ℝ) + (γ : ℝ) * z ^ 2)) *
          (U9Num ((β : ℝ) / ((α : ℝ) + (γ : ℝ) * z ^ 2)) /
            U9Den ((β : ℝ) / ((α : ℝ) + (γ : ℝ) * z ^ 2))))) +
      ((∫ z in (0 : ℝ)..1, P z * ((1 / ((α : ℝ) + (γ : ℝ) * z ^ 2)) *
          (U9Num ((β : ℝ) / ((α : ℝ) + (γ : ℝ) * z ^ 2)) /
            U9Den ((β : ℝ) / ((α : ℝ) + (γ : ℝ) * z ^ 2))))) -
        (v : ℝ) / (30 * (n : ℝ) * 100000000)) by ring]
  linarith [abs_add_le
    ((∫ z in (0 : ℝ)..1, P z * atanInt (β : ℝ) ((α : ℝ) + (γ : ℝ) * z ^ 2)) -
      ∫ z in (0 : ℝ)..1, P z * ((1 / ((α : ℝ) + (γ : ℝ) * z ^ 2)) *
        (U9Num ((β : ℝ) / ((α : ℝ) + (γ : ℝ) * z ^ 2)) /
          U9Den ((β : ℝ) / ((α : ℝ) + (γ : ℝ) * z ^ 2)))))
    ((∫ z in (0 : ℝ)..1, P z * ((1 / ((α : ℝ) + (γ : ℝ) * z ^ 2)) *
        (U9Num ((β : ℝ) / ((α : ℝ) + (γ : ℝ) * z ^ 2)) /
          U9Den ((β : ℝ) / ((α : ℝ) + (γ : ℝ) * z ^ 2))))) -
      (v : ℝ) / (30 * (n : ℝ) * 100000000))]

private lemma faceFlipZ_rat_eq {P : ℝ → ℝ} {P_int : List ℤ}
    (hP : ∀ z, evalZ P_int z = (L_lcm : ℝ) * P z) {β α γ : ℤ}
    (hβ : 0 < β) (hα : 0 < α) (hγ : 0 < γ) (z : ℝ) :
    evalZ (faceFlipZ P_int β α γ).1 z / evalZ (faceFlipZ P_int β α γ).2 z =
      (-P z) * ((1 / (β : ℝ)) * (U9Num (((α : ℝ) + (γ : ℝ) * z ^ 2) / (β : ℝ)) /
        U9Den (((α : ℝ) + (γ : ℝ) * z ^ 2) / (β : ℝ)))) := by
  have hβR : (0 : ℝ) < (β : ℝ) := Int.cast_pos.mpr hβ
  have hαR : (0 : ℝ) < (α : ℝ) := Int.cast_pos.mpr hα
  have hγR : (0 : ℝ) < (γ : ℝ) := Int.cast_pos.mpr hγ
  have hdP : evalZ [α, 0, γ] z = (α : ℝ) + (γ : ℝ) * z ^ 2 := by simp [evalZ]; ring
  have hbP : evalZ [β] z = (β : ℝ) := by simp [evalZ]
  have hL : (L_lcm : ℝ) ≠ 0 := by norm_num [L_lcm]
  have hu := evalZ_U9_ratio [α, 0, γ] [β] z (by rwa [hbP]); rw [hdP, hbP] at hu
  have huD := evalZ_U9DenHomZ_pos [α, 0, γ] [β] z (by rw [hdP]; positivity) (by rwa [hbP])
  dsimp only [faceFlipZ, padPairZ]
  rw [evalZ_pPadZ, evalZ_pPadZ, evalZ_pScaleZ, evalZ_pMulZ, evalZ_pScaleZ, hP z, ← hu]
  push_cast; field_simp [hL, hβR.ne', huD.ne']

private lemma face_fl_bound {P : ℝ → ℝ} {P_int : List ℤ}
    (hP : ∀ z, evalZ P_int z = (L_lcm : ℝ) * P z) (hP_cont : Continuous P) {M_P : ℝ}
    (hMP : ∀ z ∈ Set.Icc (0 : ℝ) 1, |P z| ≤ M_P) {β α γ : ℤ}
    (hβ : 0 < β) (hα : 0 < α) (hγ : 0 < γ) {W : ℝ} (hW : ((α : ℝ) + (γ : ℝ)) / (β : ℝ) ≤ W)
    {n : ℕ} (hn : 0 < n) {v e : ℤ}
    (hsum : sumPanelsZ (faceFlipZ P_int β α γ).1 (faceFlipZ P_int β α γ).2 n
      100000000 1000000000 = (true, v, e)) :
    |(∫ z in (0 : ℝ)..1, P z * atanInt (β : ℝ) ((α : ℝ) + (γ : ℝ) * z ^ 2)) -
        ((Real.pi / (2 * Real.sqrt ((β : ℝ) * (γ : ℝ)))) *
          (∫ z in (0 : ℝ)..1, P z / Real.sqrt ((α : ℝ) / (γ : ℝ) + z ^ 2)) +
          (v : ℝ) / (30 * (n : ℝ) * 100000000))| ≤
      M_P / (β : ℝ) * padeGap W + (e : ℝ) / ((n : ℝ) * 1000000000) := by
  have hβR : (0 : ℝ) < (β : ℝ) := Int.cast_pos.mpr hβ
  have hαR : (0 : ℝ) < (α : ℝ) := Int.cast_pos.mpr hα
  have hγR : (0 : ℝ) < (γ : ℝ) := Int.cast_pos.mpr hγ
  have hlen : (faceFlipZ P_int β α γ).1.length = (faceFlipZ P_int β α γ).2.length :=
    padPairZ_length _ _
  have hNne : (faceFlipZ P_int β α γ).1 ≠ [] := fun hnil ↦ by
    have hD0 : (faceFlipZ P_int β α γ).2 = [] :=
      List.eq_nil_of_length_eq_zero (by rw [← hlen, hnil]; rfl)
    have hDpos : 0 < evalZ (faceFlipZ P_int β α γ).2 0 := by
      have hdP : evalZ [α, 0, γ] 0 = (α : ℝ) := by simp [evalZ]
      have hbP : evalZ [β] 0 = (β : ℝ) := by simp [evalZ]
      dsimp only [faceFlipZ, padPairZ]; rw [evalZ_pPadZ, evalZ_pScaleZ]
      have := evalZ_U9DenHomZ_pos [α, 0, γ] [β] 0 (by rw [hdP]; exact hαR.le) (by rwa [hbP])
      have : (0 : ℝ) < (L_lcm : ℝ) := by norm_num [L_lcm]
      push_cast; positivity
    rw [hD0] at hDpos; simp [evalZ] at hDpos
  have hquad := integral_rat_unit_bound hlen hNne hn (by norm_num) (by norm_num) hsum
  simp only [Int.cast_ofNat] at hquad
  rw [intervalIntegral.integral_congr fun z _ ↦ faceFlipZ_rat_eq hP hβ hα hγ z] at hquad
  have hpade := integral_atanInt_U9_diff (P := fun z ↦ -P z) (continuous_neg.comp hP_cont)
    (by fun_prop) continuous_const
    (fun z ↦ by positivity : ∀ z : ℝ, 0 < (α : ℝ) + (γ : ℝ) * z ^ 2) (fun _ ↦ hβR)
    (fun z hz ↦ (div_le_div_of_nonneg_right
      (by linarith [mul_le_of_le_one_right hγR.le (show z ^ 2 ≤ 1 by nlinarith [hz.1, hz.2])])
      hβR.le).trans hW)
    (fun z hz ↦ by rw [abs_neg]; exact div_le_div_of_nonneg_right (hMP z hz) hβR.le)
  have hsplit : (∫ z in (0 : ℝ)..1, P z * atanInt (β : ℝ) ((α : ℝ) + (γ : ℝ) * z ^ 2)) =
      (Real.pi / (2 * Real.sqrt ((β : ℝ) * (γ : ℝ)))) *
        (∫ z in (0 : ℝ)..1, P z / Real.sqrt ((α : ℝ) / (γ : ℝ) + z ^ 2)) +
      ∫ z in (0 : ℝ)..1, (-P z) * atanInt ((α : ℝ) + (γ : ℝ) * z ^ 2) (β : ℝ) := by
    have hc1 : Continuous (fun z : ℝ ↦ (Real.pi / (2 * Real.sqrt ((β : ℝ) * (γ : ℝ)))) *
        (P z / Real.sqrt ((α : ℝ) / (γ : ℝ) + z ^ 2))) :=
      continuous_const.mul (hP_cont.div (by fun_prop) fun z ↦
        (Real.sqrt_pos.mpr (by positivity)).ne')
    have hc2 : Continuous (fun z : ℝ ↦ (-P z) * atanInt ((α : ℝ) + (γ : ℝ) * z ^ 2) (β : ℝ)) := by
      refine (continuous_neg.comp hP_cont).mul ?_
      rw [show (fun z : ℝ ↦ atanInt ((α : ℝ) + (γ : ℝ) * z ^ 2) (β : ℝ)) =
          fun z : ℝ ↦ Real.arctan (Real.sqrt (((α : ℝ) + (γ : ℝ) * z ^ 2) / (β : ℝ))) /
            Real.sqrt (((α : ℝ) + (γ : ℝ) * z ^ 2) * (β : ℝ)) from
        funext fun z ↦ atanInt_eq_arctan (by positivity) hβR]
      exact (Real.continuous_arctan.comp (Real.continuous_sqrt.comp (by fun_prop))).div
        (by fun_prop) fun z ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [← intervalIntegral.integral_const_mul, ← int_add_cont hc1 hc2]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    rw [atanInt_flip hβR (by positivity : 0 < (α : ℝ) + (γ : ℝ) * z ^ 2), mul_sub,
      show Real.sqrt ((β : ℝ) * ((α : ℝ) + (γ : ℝ) * z ^ 2)) =
        Real.sqrt ((β : ℝ) * (γ : ℝ)) * Real.sqrt ((α : ℝ) / (γ : ℝ) + z ^ 2) by
          rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hγR.ne']]; ring
  rw [hsplit, add_sub_add_left_eq_sub,
    show (∫ z in (0 : ℝ)..1, (-P z) * atanInt ((α : ℝ) + (γ : ℝ) * z ^ 2) (β : ℝ)) -
        (v : ℝ) / (30 * (n : ℝ) * 100000000) =
      ((∫ z in (0 : ℝ)..1, (-P z) * atanInt ((α : ℝ) + (γ : ℝ) * z ^ 2) (β : ℝ)) -
        ∫ z in (0 : ℝ)..1, (-P z) * ((1 / (β : ℝ)) *
          (U9Num (((α : ℝ) + (γ : ℝ) * z ^ 2) / (β : ℝ)) /
            U9Den (((α : ℝ) + (γ : ℝ) * z ^ 2) / (β : ℝ))))) +
      ((∫ z in (0 : ℝ)..1, (-P z) * ((1 / (β : ℝ)) *
          (U9Num (((α : ℝ) + (γ : ℝ) * z ^ 2) / (β : ℝ)) /
            U9Den (((α : ℝ) + (γ : ℝ) * z ^ 2) / (β : ℝ))))) -
        (v : ℝ) / (30 * (n : ℝ) * 100000000)) by ring]
  linarith [abs_add_le
    ((∫ z in (0 : ℝ)..1, (-P z) * atanInt ((α : ℝ) + (γ : ℝ) * z ^ 2) (β : ℝ)) -
      ∫ z in (0 : ℝ)..1, (-P z) * ((1 / (β : ℝ)) *
        (U9Num (((α : ℝ) + (γ : ℝ) * z ^ 2) / (β : ℝ)) /
          U9Den (((α : ℝ) + (γ : ℝ) * z ^ 2) / (β : ℝ)))))
    ((∫ z in (0 : ℝ)..1, (-P z) * ((1 / (β : ℝ)) *
        (U9Num (((α : ℝ) + (γ : ℝ) * z ^ 2) / (β : ℝ)) /
          U9Den (((α : ℝ) + (γ : ℝ) * z ^ 2) / (β : ℝ))))) -
      (v : ℝ) / (30 * (n : ℝ) * 100000000))]

/-! ### Section 4: Certified rational-part enclosures for all 9 parameter sets -/

private lemma QPoly_bounds {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ QPoly z ∧ QPoly z ≤ 1 / 5 := by
  have hz2 : 0 ≤ z ^ 2 ∧ z ^ 2 ≤ 1 := ⟨sq_nonneg z, by nlinarith [hz.1, hz.2]⟩
  constructor
  · rw [show QPoly z = z ^ 2 * (1 / 5 - z ^ 2 / 21) +
      z ^ 6 * (2 / 405 - z ^ 2 / 3465) + 2 * z ^ 10 / 184275 by simp only [QPoly_eq]; ring]
    have h1a : 0 ≤ 1 / 5 - z ^ 2 / 21 := by linarith
    have h1b : 0 ≤ 2 / 405 - z ^ 2 / 3465 := by linarith
    positivity
  · rw [show QPoly z = z ^ 2 / 5 - z ^ 4 * (1 / 21 - 2 * z ^ 2 / 405) -
      z ^ 8 * (1 / 3465 - 2 * z ^ 2 / 184275) by simp only [QPoly_eq]; ring]
    have h2a : 0 ≤ z ^ 4 * (1 / 21 - 2 * z ^ 2 / 405) :=
      mul_nonneg (by positivity) (by linarith)
    have h2b : 0 ≤ z ^ 8 * (1 / 3465 - 2 * z ^ 2 / 184275) :=
      mul_nonneg (by positivity) (by linarith)
    linarith

private lemma faceX_meta (A C : ℤ) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    (∀ z, evalZ (PxZ A C) z = (L_lcm : ℝ) * facePolyX (A : ℝ) (C : ℝ) z) ∧
      Continuous (facePolyX (A : ℝ) (C : ℝ)) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1, |facePolyX (A : ℝ) (C : ℝ) z| ≤ ((A : ℝ) + (C : ℝ)) / 3) := by
  refine ⟨fun z ↦ by simp only [PxZ, Q_int, L_lcm, L3, facePolyX_eq, QPoly_eq, evalZ_pSubZ,
      evalZ_pScaleZ, evalZ_pMulZ, evalZ]; push_cast; ring, ?_, fun z hz ↦ ?_⟩
  · change Continuous fun z ↦ 2 * (A : ℝ) * QPoly z - (A : ℝ) / 3 - (C : ℝ) * z ^ 2 * (1 / 3 -
    QPoly z)
    have hQ : Continuous QPoly := by
      change Continuous fun z : ℝ ↦
        z ^ 2 / 5 - z ^ 4 / 21 + 2 * z ^ 6 / 405 - z ^ 8 / 3465 + 2 * z ^ 10 / 184275; fun_prop
    fun_prop
  · have hq := QPoly_bounds hz; have hAR : (0 : ℝ) ≤ A := by exact_mod_cast hA
    have hCR : (0 : ℝ) ≤ C := by exact_mod_cast hC
    have hz2 : 0 ≤ z ^ 2 ∧ z ^ 2 ≤ 1 := ⟨sq_nonneg z, by nlinarith [hz.1, hz.2]⟩
    have hc1 : 0 ≤ (C : ℝ) * (z ^ 2 * (1 / 3 - QPoly z)) :=
      mul_nonneg hCR (mul_nonneg hz2.1 (by linarith))
    have hc2 : (C : ℝ) * (z ^ 2 * (1 / 3 - QPoly z)) ≤ (C : ℝ) * (1 / 3) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hCR
    rw [facePolyX_eq, abs_le]; constructor <;> nlinarith

private lemma faceY_meta (B C : ℤ) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    (∀ z, evalZ (PyZ B C) z = (L_lcm : ℝ) * facePolyY (B : ℝ) (C : ℝ) z) ∧
      Continuous (facePolyY (B : ℝ) (C : ℝ)) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1, |facePolyY (B : ℝ) (C : ℝ) z| ≤ (B : ℝ) / 3 + (C : ℝ) / 5) := by
  refine ⟨fun z ↦ by simp only [PyZ, Q_int, L_lcm, L3, facePolyY_eq, QPoly_eq, evalZ_pSubZ,
      evalZ_pScaleZ, evalZ_pMulZ, evalZ]; push_cast; ring, ?_, fun z hz ↦ ?_⟩
  · change Continuous fun z ↦ (B : ℝ) / 3 - 2 * (B : ℝ) * QPoly z - (C : ℝ) * z ^ 2 * QPoly z
    have hQ : Continuous QPoly := by
      change Continuous fun z : ℝ ↦
        z ^ 2 / 5 - z ^ 4 / 21 + 2 * z ^ 6 / 405 - z ^ 8 / 3465 + 2 * z ^ 10 / 184275; fun_prop
    fun_prop
  · have hq := QPoly_bounds hz; have hBR : (0 : ℝ) ≤ B := by exact_mod_cast hB
    have hCR : (0 : ℝ) ≤ C := by exact_mod_cast hC
    have hz2 : 0 ≤ z ^ 2 ∧ z ^ 2 ≤ 1 := ⟨sq_nonneg z, by nlinarith [hz.1, hz.2]⟩
    have hc1 : 0 ≤ (C : ℝ) * (z ^ 2 * QPoly z) := mul_nonneg hCR (mul_nonneg hz2.1 hq.1)
    have hc2 : (C : ℝ) * (z ^ 2 * QPoly z) ≤ (C : ℝ) * (1 / 5) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hCR
    rw [facePolyY_eq, abs_le]; constructor <;> nlinarith

private lemma faceZ_meta (B C : ℤ) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    (∀ z, evalZ (PzZ B C) z = (L_lcm : ℝ) * facePolyZ (B : ℝ) (C : ℝ) z) ∧
      Continuous (facePolyZ (B : ℝ) (C : ℝ)) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1, |facePolyZ (B : ℝ) (C : ℝ) z| ≤ (B : ℝ) / 3 + (C : ℝ) / 5) := by
  refine ⟨fun z ↦ ?_, ?_, fun z hz ↦ ?_⟩
  · simp only [PzZ, L_lcm, L3, Q1_int, facePolyZ_eq, QPoly_eq, evalZ]; push_cast; ring
  · change Continuous fun z ↦ (B : ℝ) * z ^ 2 * (1 / 3 - 2 * QPoly 1) - (C : ℝ) * QPoly 1; fun_prop
  · have hq : QPoly 1 = 106109 / 675675 := by simp only [QPoly_eq]; norm_num
    have hBR : (0 : ℝ) ≤ B := by exact_mod_cast hB
    have hCR : (0 : ℝ) ≤ C := by exact_mod_cast hC
    have hz2 : 0 ≤ z ^ 2 ∧ z ^ 2 ≤ 1 := ⟨sq_nonneg z, by nlinarith [hz.1, hz.2]⟩
    rw [facePolyZ_eq, hq, abs_le]; constructor <;> nlinarith

private lemma combine3_pi {c x1 x2 x3 p1 p2 p3 a1 a2 a3 e1 e2 e3 v0 eub : ℝ}
    (h1 : |x1 - (p1 + a1)| ≤ e1) (h2 : |x2 - (p2 + a2)| ≤ e2) (h3 : |x3 - (p3 + a3)| ≤ e3)
    (he : |c + a1 + a2 + a3 - v0| + e1 + e2 + e3 ≤ eub) :
    |(c + x1 + x2 + x3) - (v0 + p1 + p2 + p3)| ≤ eub := by
  rw [show (c + x1 + x2 + x3) - (v0 + p1 + p2 + p3) =
      (c + a1 + a2 + a3 - v0) + (x1 - (p1 + a1)) + (x2 - (p2 + a2)) + (x3 - (p3 + a3)) by ring]
  have t1 := abs_add_le ((c + a1 + a2 + a3 - v0) + (x1 - (p1 + a1)) + (x2 - (p2 + a2)))
    (x3 - (p3 + a3))
  have t2 := abs_add_le ((c + a1 + a2 + a3 - v0) + (x1 - (p1 + a1))) (x2 - (p2 + a2))
  have t3 := abs_add_le (c + a1 + a2 + a3 - v0) (x1 - (p1 + a1)); linarith

/-- Certified rational-part enclosure for $(c_1, c_2, c_3) = (2, 1, 1)$ (weights $(4, 1, 1)$). -/
theorem diagApprox1D_rat_2_1_1 :
    |diagApprox1D 4 1 1 - (682497 / 2500000 +
      (Real.pi / 4) * (∫ z in (0 : ℝ)..1, facePolyY 1 1 z / Real.sqrt (1 + z ^ 2)) +
      (Real.pi / 4) * (∫ z in (0 : ℝ)..1, facePolyZ 1 1 z / Real.sqrt (1 + z ^ 2)))| ≤
      11 / 5000000 := by
  rw [diagApprox1D_eq]
  obtain ⟨hx1, hx2, hx3⟩ := faceX_meta 4 1 (by norm_num) (by norm_num)
  obtain ⟨hy1, hy2, hy3⟩ := faceY_meta 1 1 (by norm_num) (by norm_num)
  obtain ⟨hz1, hz2, hz3⟩ := faceZ_meta 1 1 (by norm_num) (by norm_num)
  have hx := face_nf_bound hx1 hx2 hx3 (β := 1) (α := 4) (γ := 1) (by norm_num) (by norm_num)
    (by norm_num) (W := 1 / 4) (by norm_num) (n := 4) (by norm_num)
    (v := -2510848812) (e := 6533) (by decide)
  have hy := face_fl_bound hy1 hy2 hy3 (β := 4) (α := 1) (γ := 1) (by norm_num) (by norm_num)
    (by norm_num) (W := 1 / 2) (by norm_num) (n := 4) (by norm_num)
    (v := -508028276) (e := 1831) (by decide)
  have hz := face_fl_bound hz1 hz2 hz3 (β := 4) (α := 1) (γ := 1) (by norm_num) (by norm_num)
    (by norm_num) (W := 1 / 2) (by norm_num) (n := 4) (by norm_num)
    (v := 410364936) (e := 123) (by decide)
  have hcomb := combine3_pi (c := 1 / 3 + QPoly 1) (v0 := 682497 / 2500000)
    (eub := 11 / 5000000) hx hy hz (by simp only [QPoly_eq, padeGap, L8Den, U9Den]; norm_num)
  simpa only [Int.cast_ofNat, Int.cast_one, add_zero, one_mul, mul_one, div_one,
    show (2 : ℝ) * Real.sqrt 4 = 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring] using hcomb

/-- Certified rational-part enclosure for $(c_1, c_2, c_3) = (1/2, 1, 1)$ (weights $(1, 4, 4)$). -/
theorem diagApprox1D_rat_half_1_1 :
    |diagApprox1D 1 4 4 - (64519813 / 100000000 +
      (Real.pi / 8) * (∫ z in (0 : ℝ)..1, facePolyX 1 4 z / Real.sqrt (1 / 4 + z ^ 2)))| ≤
      51 / 10000000 := by
  rw [diagApprox1D_eq]
  obtain ⟨hx1, hx2, hx3⟩ := faceX_meta 1 4 (by norm_num) (by norm_num)
  obtain ⟨hy1, hy2, hy3⟩ := faceY_meta 4 4 (by norm_num) (by norm_num)
  obtain ⟨hz1, hz2, hz3⟩ := faceZ_meta 4 4 (by norm_num) (by norm_num)
  have hx := face_fl_bound hx1 hx2 hx3 (β := 4) (α := 1) (γ := 4) (by norm_num) (by norm_num)
    (by norm_num) (W := 5 / 4) (by norm_num) (n := 5) (by norm_num)
    (v := 1673082402) (e := 5438) (by decide)
  have hy := face_nf_bound hy1 hy2 hy3 (β := 1) (α := 4) (γ := 4) (by norm_num) (by norm_num)
    (by norm_num) (W := 1 / 4) (by norm_num) (n := 6) (by norm_num)
    (v := 2793912664) (e := 7112) (by decide)
  have hz := face_nf_bound hz1 hz2 hz3 (β := 1) (α := 4) (γ := 4) (by norm_num) (by norm_num)
    (by norm_num) (W := 1 / 4) (by norm_num) (n := 5) (by norm_num)
    (v := -1678993234) (e := 5734) (by decide)
  have hcomb := combine3_pi (c := 1 / 3 + QPoly 1) (v0 := 64519813 / 100000000)
    (eub := 51 / 10000000) hx hy hz (by simp only [QPoly_eq, padeGap, L8Den, U9Den]; norm_num)
  simpa only [Int.cast_ofNat, Int.cast_one, add_zero,
    show (2 : ℝ) * Real.sqrt (4 * 4) = 8 by
      rw [show (4 : ℝ) * 4 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring] using hcomb

/-- Certified rational-part enclosure for $(c_1, c_2, c_3) = (1, 2, 1)$ (weights $(1, 4, 1)$). -/
theorem diagApprox1D_rat_1_2_1 :
    |diagApprox1D 1 4 1 - (67867421 / 100000000 +
      (Real.pi / 4) * (∫ z in (0 : ℝ)..1, facePolyX 1 1 z / Real.sqrt (1 + z ^ 2)))| ≤
      7 / 1250000 := by
  rw [diagApprox1D_eq]
  obtain ⟨hx1, hx2, hx3⟩ := faceX_meta 1 1 (by norm_num) (by norm_num)
  obtain ⟨hy1, hy2, hy3⟩ := faceY_meta 4 1 (by norm_num) (by norm_num)
  obtain ⟨hz1, hz2, hz3⟩ := faceZ_meta 4 1 (by norm_num) (by norm_num)
  have hx := face_fl_bound hx1 hx2 hx3 (β := 4) (α := 1) (γ := 1) (by norm_num) (by norm_num)
    (by norm_num) (W := 1 / 2) (by norm_num) (n := 4) (by norm_num)
    (v := 805392268) (e := 1975) (by decide)
  have hy := face_nf_bound hy1 hy2 hy3 (β := 1) (α := 4) (γ := 1) (by norm_num) (by norm_num)
    (by norm_num) (W := 1 / 4) (by norm_num) (n := 4) (by norm_num)
    (v := 2238825688) (e := 7351) (by decide)
  have hz := face_nf_bound hz1 hz2 hz3 (β := 1) (α := 1) (γ := 4) (by norm_num) (by norm_num)
    (by norm_num) (W := 1) (by norm_num) (n := 8) (by norm_num)
    (v := -1569250440) (e := 12235) (by decide)
  have hcomb := combine3_pi (c := 1 / 3 + QPoly 1) (v0 := 67867421 / 100000000)
    (eub := 7 / 1250000) hx hy hz (by simp only [QPoly_eq, padeGap, L8Den, U9Den]; norm_num)
  simpa only [Int.cast_ofNat, Int.cast_one, add_zero, one_mul, mul_one, div_one,
    show (2 : ℝ) * Real.sqrt 4 = 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring] using hcomb

/-- Certified rational-part enclosure for $(c_1, c_2, c_3) = (1, 1/2, 1)$ (weights $(4, 1, 4)$). -/
theorem diagApprox1D_rat_1_half_1 :
    |diagApprox1D 4 1 4 - (3278603 / 25000000 +
      (Real.pi / 8) * (∫ z in (0 : ℝ)..1, facePolyY 1 4 z / Real.sqrt (1 / 4 + z ^ 2)))| ≤
      37 / 10000000 := by
  rw [diagApprox1D_eq]
  obtain ⟨hx1, hx2, hx3⟩ := faceX_meta 4 4 (by norm_num) (by norm_num)
  obtain ⟨hy1, hy2, hy3⟩ := faceY_meta 1 4 (by norm_num) (by norm_num)
  obtain ⟨hz1, hz2, hz3⟩ := faceZ_meta 1 4 (by norm_num) (by norm_num)
  have hx := face_nf_bound hx1 hx2 hx3 (β := 1) (α := 4) (γ := 4) (by norm_num) (by norm_num)
    (by norm_num) (W := 1 / 4) (by norm_num) (n := 5) (by norm_num)
    (v := -3347264396) (e := 6837) (by decide)
  have hy := face_fl_bound hy1 hy2 hy3 (β := 4) (α := 1) (γ := 4) (by norm_num) (by norm_num)
    (by norm_num) (W := 5 / 4) (by norm_num) (n := 5) (by norm_num)
    (v := -320233666) (e := 3928) (by decide)
  have hz := face_nf_bound hz1 hz2 hz3 (β := 4) (α := 4) (γ := 1) (by norm_num) (by norm_num)
    (by norm_num) (W := 1) (by norm_num) (n := 4) (by norm_num)
    (v := -1376769828) (e := 390) (by decide)
  have hcomb := combine3_pi (c := 1 / 3 + QPoly 1) (v0 := 3278603 / 25000000)
    (eub := 37 / 10000000) hx hy hz (by simp only [QPoly_eq, padeGap, L8Den, U9Den]; norm_num)
  simpa only [Int.cast_ofNat, Int.cast_one, add_zero, one_mul,
    show (2 : ℝ) * Real.sqrt (4 * 4) = 8 by
      rw [show (4 : ℝ) * 4 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring] using hcomb

/-- Certified enclosure for $(c_1, c_2, c_3) = (1, 1, 2)$ (weights $(1, 1, 4)$, no flipped face). -/
theorem diagApprox1D_rat_1_1_2 :
    |diagApprox1D 1 1 4 - 4455123 / 20000000| ≤ 39 / 10000000 := by
  rw [diagApprox1D_eq]
  obtain ⟨hx1, hx2, hx3⟩ := faceX_meta 1 4 (by norm_num) (by norm_num)
  obtain ⟨hy1, hy2, hy3⟩ := faceY_meta 1 4 (by norm_num) (by norm_num)
  obtain ⟨hz1, hz2, hz3⟩ := faceZ_meta 1 4 (by norm_num) (by norm_num)
  have hx := face_nf_bound hx1 hx2 hx3 (β := 1) (α := 1) (γ := 4) (by norm_num) (by norm_num)
    (by norm_num) (W := 1) (by norm_num) (n := 8) (by norm_num)
    (v := -5237197750) (e := 2146) (by decide)
  have hy := face_nf_bound hy1 hy2 hy3 (β := 1) (α := 1) (γ := 4) (by norm_num) (by norm_num)
    (by norm_num) (W := 1) (by norm_num) (n := 12) (by norm_num)
    (v := 3058949404) (e := 3623) (by decide)
  have hz := face_nf_bound hz1 hz2 hz3 (β := 1) (α := 4) (γ := 1) (by norm_num) (by norm_num)
    (by norm_num) (W := 1 / 4) (by norm_num) (n := 4) (by norm_num)
    (v := -1612474892) (e := 538) (by decide)
  have hcomb := combine3_pi (c := 1 / 3 + QPoly 1) (v0 := 4455123 / 20000000)
    (eub := 39 / 10000000) hx hy hz (by simp only [QPoly_eq, padeGap, L8Den, U9Den]; norm_num)
  simpa only [Int.cast_ofNat, Int.cast_one, add_zero, one_mul] using hcomb

/-- Certified rational-part enclosure for $(c_1, c_2, c_3) = (1, 1, 1/2)$ (weights $(4, 4, 1)$). -/
theorem diagApprox1D_rat_1_1_half :
    |diagApprox1D 4 4 1 - (998909 / 2000000 +
      (Real.pi / 8) * (∫ z in (0 : ℝ)..1, facePolyZ 4 1 z / Real.sqrt (1 / 4 + z ^ 2)))| ≤
      1 / 200000 := by
  rw [diagApprox1D_eq]
  obtain ⟨hx1, hx2, hx3⟩ := faceX_meta 4 1 (by norm_num) (by norm_num)
  obtain ⟨hy1, hy2, hy3⟩ := faceY_meta 4 1 (by norm_num) (by norm_num)
  obtain ⟨hz1, hz2, hz3⟩ := faceZ_meta 4 1 (by norm_num) (by norm_num)
  have hx := face_nf_bound hx1 hx2 hx3 (β := 4) (α := 4) (γ := 1) (by norm_num) (by norm_num)
    (by norm_num) (W := 1) (by norm_num) (n := 4) (by norm_num)
    (v := -2138781300) (e := 4654) (by decide)
  have hy := face_nf_bound hy1 hy2 hy3 (β := 4) (α := 4) (γ := 1) (by norm_num) (by norm_num)
    (by norm_num) (W := 1) (by norm_num) (n := 4) (by norm_num)
    (v := 1904952594) (e := 5211) (by decide)
  have hz := face_fl_bound hz1 hz2 hz3 (β := 4) (α := 1) (γ := 4) (by norm_num) (by norm_num)
    (by norm_num) (W := 5 / 4) (by norm_num) (n := 4) (by norm_num)
    (v := 342785032) (e := 632) (by decide)
  have hcomb := combine3_pi (c := 1 / 3 + QPoly 1) (v0 := 998909 / 2000000)
    (eub := 1 / 200000) hx hy hz (by simp only [QPoly_eq, padeGap, L8Den, U9Den]; norm_num)
  simpa only [Int.cast_ofNat, Int.cast_one, add_zero, one_mul,
    show (2 : ℝ) * Real.sqrt (4 * 4) = 8 by
      rw [show (4 : ℝ) * 4 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring] using hcomb

/-- Certified rational-part enclosure for $V_2$ (scaled weights $(16, 1, 16)$). -/
theorem diagApprox1D_rat_V2 :
    |diagApprox1D 16 1 16 - (3767191 / 25000000 +
      (Real.pi / 32) * (∫ z in (0 : ℝ)..1, facePolyY 1 16 z / Real.sqrt (1 / 16 + z ^ 2)))| ≤
      7 / 2000000 := by
  rw [diagApprox1D_eq]
  obtain ⟨hx1, hx2, hx3⟩ := faceX_meta 16 16 (by norm_num) (by norm_num)
  obtain ⟨hy1, hy2, hy3⟩ := faceY_meta 1 16 (by norm_num) (by norm_num)
  obtain ⟨hz1, hz2, hz3⟩ := faceZ_meta 1 16 (by norm_num) (by norm_num)
  have hx := face_nf_bound hx1 hx2 hx3 (β := 1) (α := 16) (γ := 16) (by norm_num) (by norm_num)
    (by norm_num) (W := 1 / 16) (by norm_num) (n := 5) (by norm_num)
    (v := -3507785290) (e := 9142) (by decide)
  have hy := face_fl_bound hy1 hy2 hy3 (β := 16) (α := 1) (γ := 16) (by norm_num) (by norm_num)
    (by norm_num) (W := 17 / 16) (by norm_num) (n := 5) (by norm_num)
    (v := 227418454) (e := 4987) (by decide)
  have hz := face_nf_bound hz1 hz2 hz3 (β := 16) (α := 16) (γ := 1) (by norm_num) (by norm_num)
    (by norm_num) (W := 1) (by norm_num) (n := 4) (by norm_num)
    (v := -1451952516) (e := 91) (by decide)
  have hcomb := combine3_pi (c := 1 / 3 + QPoly 1) (v0 := 3767191 / 25000000)
    (eub := 7 / 2000000) hx hy hz (by simp only [QPoly_eq, padeGap, L8Den, U9Den]; norm_num)
  simpa only [Int.cast_ofNat, Int.cast_one, add_zero, one_mul,
    show (2 : ℝ) * Real.sqrt (16 * 16) = 32 by
      rw [show (16 : ℝ) * 16 = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring] using hcomb

/-- Certified rational-part enclosure for $V_4$ (scaled weights $(256, 1, 256)$). -/
theorem diagApprox1D_rat_V4 :
    |diagApprox1D 256 1 256 - (15692257 / 100000000 +
      (Real.pi / 512) * (∫ z in (0 : ℝ)..1, facePolyY 1 256 z / Real.sqrt (1 / 256 + z ^ 2)))| ≤
      23 / 10000000 := by
  rw [diagApprox1D_eq]
  obtain ⟨hx1, hx2, hx3⟩ := faceX_meta 256 256 (by norm_num) (by norm_num)
  obtain ⟨hy1, hy2, hy3⟩ := faceY_meta 1 256 (by norm_num) (by norm_num)
  obtain ⟨hz1, hz2, hz3⟩ := faceZ_meta 1 256 (by norm_num) (by norm_num)
  have hx := face_nf_bound hx1 hx2 hx3 (β := 1) (α := 256) (γ := 256) (by norm_num) (by norm_num)
    (by norm_num) (W := 1 / 256) (by norm_num) (n := 6) (by norm_num)
    (v := -4276929078) (e := 4028) (by decide)
  have hy := face_fl_bound hy1 hy2 hy3 (β := 256) (α := 1) (γ := 256) (by norm_num) (by norm_num)
    (by norm_num) (W := 257 / 256) (by norm_num) (n := 5) (by norm_num)
    (v := 410163710) (e := 5397) (by decide)
  have hz := face_nf_bound hz1 hz2 hz3 (β := 256) (α := 256) (γ := 1) (by norm_num) (by norm_num)
    (by norm_num) (W := 1) (by norm_num) (n := 4) (by norm_num)
    (v := -1478271784) (e := 144) (by decide)
  have hcomb := combine3_pi (c := 1 / 3 + QPoly 1) (v0 := 15692257 / 100000000)
    (eub := 23 / 10000000) hx hy hz (by simp only [QPoly_eq, padeGap, L8Den, U9Den]; norm_num)
  simpa only [Int.cast_ofNat, Int.cast_one, add_zero, one_mul,
    show (2 : ℝ) * Real.sqrt (256 * 256) = 512 by
      rw [show (256 : ℝ) * 256 = 256 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring] using hcomb

/-- Certified rational-part enclosure for $V_{10}$ (scaled weights $(10000, 1, 10000)$). -/
theorem diagApprox1D_rat_V10 :
    |diagApprox1D 10000 1 10000 - (1573297 / 10000000 +
      (Real.pi / 20000) *
        (∫ z in (0 : ℝ)..1, facePolyY 1 10000 z / Real.sqrt (1 / 10000 + z ^ 2)))| ≤
      23 / 10000000 := by
  rw [diagApprox1D_eq]
  obtain ⟨hx1, hx2, hx3⟩ := faceX_meta 10000 10000 (by norm_num) (by norm_num)
  obtain ⟨hy1, hy2, hy3⟩ := faceY_meta 1 10000 (by norm_num) (by norm_num)
  obtain ⟨hz1, hz2, hz3⟩ := faceZ_meta 1 10000 (by norm_num) (by norm_num)
  have hx := face_nf_bound hx1 hx2 hx3 (β := 1) (α := 10000) (γ := 10000) (by norm_num)
    (by norm_num) (by norm_num) (W := 1 / 10000) (by norm_num) (n := 6) (by norm_num)
    (v := -4281460088) (e := 4065) (by decide)
  have hy := face_fl_bound hy1 hy2 hy3 (β := 10000) (α := 1) (γ := 10000) (by norm_num)
    (by norm_num) (by norm_num) (W := 10001 / 10000) (by norm_num) (n := 5) (by norm_num)
    (v := 422250504) (e := 5403) (by decide)
  have hz := face_nf_bound hz1 hz2 hz3 (β := 10000) (α := 10000) (γ := 1) (by norm_num)
    (by norm_num) (by norm_num) (W := 1) (by norm_num) (n := 4) (by norm_num)
    (v := -1480035036) (e := 106) (by decide)
  have hcomb := combine3_pi (c := 1 / 3 + QPoly 1) (v0 := 1573297 / 10000000)
    (eub := 23 / 10000000) hx hy hz (by simp only [QPoly_eq, padeGap, L8Den, U9Den]; norm_num)
  simpa only [Int.cast_ofNat, Int.cast_one, add_zero, one_mul,
    show (2 : ℝ) * Real.sqrt (10000 * 10000) = 20000 by
      rw [show (10000 : ℝ) * 10000 = 10000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      ring] using hcomb

end Papers.arxiv_2602_19334

end
