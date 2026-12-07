module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Paolo Arnaudo, Alex
   Ratcliffe, Michał Spaliński, "Analytic approaches to perturbations of strongly coupled
   Yang-Mills plasma", arXiv:2606.12529 (v2), https://arxiv.org/abs/2606.12529. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12529.BorelAiry
public import Papers.arxiv_2606_12529.ContourPeriods
public import Papers.arxiv_2606_12529.Defs
public import Papers.arxiv_2606_12529.ExactWKB
public import Papers.arxiv_2606_12529.FaaDiBrunoBell
public import Papers.arxiv_2606_12529.HeunRecurrence
public import Papers.arxiv_2606_12529.HeunSW
public import Papers.arxiv_2606_12529.LargeQTaylor
public import Papers.arxiv_2606_12529.NekrasovShatashvili
public import Papers.arxiv_2606_12529.PeriodTheorem
public import Papers.arxiv_2606_12529.ResurgenceBell
public import Papers.arxiv_2606_12529.TransseriesE
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Joint-Hypothesis Non-Vacuity Witnesses

This module proves unconditional, non-degenerate joint-hypothesis witness theorems instantiating
every headline conditional theorem and paper-local predicate across `Papers.arxiv_2606_12529`.

## Main declarations

- `witness_heun_qnm_equiv`: non-degenerate witness for Section 2 QNM-to-Heun equivalence and
  `(z, q) ↦ (-z, i q)` symmetry.
- `witness_bilt_quantCond`: non-degenerate witness for the Section 3 BILT connection formula and
  QNM quantisation condition.
- `witness_sw_quantum_curve_ode`: non-degenerate witness for the Appendix A quantum Seiberg-Witten
  curve, quantum SW ODE, and normal-form Heun ODE equivalence.
- `witness_heun_gauge_and_floquet`: non-degenerate witness for the Appendix B.1 Fuchsian Heun
  gauge equivalence, all-depths three-term Floquet recurrence (`IsFloquetRecurrence` +
  `floquet_cf_equation_of_solution`), and `c_0, c_1, c_2` continued-fraction expansion.
- `witness_ns_matone_match`: non-degenerate witness for the Appendix C Nekrasov-Shatashvili
  `ε_2 → 0` limits and Matone match.
- `witness_riccati_solution`: non-degenerate witness for the Section 4.1 Riccati-Schrödinger
  equivalence (`IsRiccatiSolution`) and Riccati parity identities.
- `witness_exact_wkb_and_uniform_bessel`: non-degenerate witness (with non-Möbius Schwarzian map
  `ξMap(w) = w^3 / 3`) for the Appendix D.1-D.2 uniform WKB ODE transform, scaled Bessel `μ = 2`
  Hankel identity, and exact quantisation conditions.
- `witness_period_theorem_and_contour_pnp`: non-degenerate witness for the Appendix D.3 bivariate
  WKB polynomial theorem and Laurent period structure.
- `witness_resurgence_and_largeq_taylor`: non-degenerate witness for the Section 4.5/5.4
  perturbative/resummed `E_n` recurrences, Appendix E.2 `ℰ_±` transseries fixed-point recurrence,
  and Section 6.3 implicit polynomial Taylor recursion.
- `witness_borel_log_stokes_and_airy`: non-degenerate witness for the Section 5.1 logarithmic
  Stokes discontinuity theorem and Appendix F Airy ray Borel-Laplace differentiation.
-/

namespace Papers.arxiv_2606_12529

open Complex
open scoped Topology

public section

/-- Joint-hypothesis non-vacuity witness for the Section 2 QNM-to-Heun equivalence and
`z ↔ -z, q ↦ i q` symmetry with nonzero parameters and wavefunction
(`q = 2, s = 1, z = 2, ψ(2) = 1`). -/
theorem witness_heun_qnm_equiv :
    ∃ q s z : ℂ, ∃ ψ : ℂ → ℂ,
      q ≠ 0 ∧ s ≠ 0 ∧ z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 ∧ ψ z ≠ 0 ∧
      IsScalarQNMSolution q s ψ z ∧
      IsScalarQNMSolution (I * q) s (fun w ↦ ψ (-w)) (-z) ∧
      IsHeunNormalSolution (qnmHeunA0 q s) (qnmHeunA1 q s) qnmHeunAt qnmHeunAInf
        qnmHeunT (qnmHeunC q s) (fun y ↦ ψ (1 - 2 * y)) ((1 - z) / 2) := by
  let ψ : ℂ → ℂ := fun w ↦ 1 + (-23 / 96 : ℂ) * (w - 2) ^ 2
  have h1 : deriv ψ = fun w : ℂ ↦ (-23 / 48 : ℂ) * (w - 2) := by
    ext w
    have hd : HasDerivAt (fun x : ℂ ↦ 1 + (-23 / 96 : ℂ) * (x - 2) ^ 2)
        ((-23 / 96 : ℂ) * (2 * (w - 2) ^ 1 * 1)) w :=
      (((hasDerivAt_id w).sub_const (2 : ℂ)).pow 2).const_mul (-23 / 96 : ℂ) |>.const_add (1 : ℂ)
    exact hd.deriv.trans (by ring)
  have h2 : deriv (deriv ψ) 2 = (-23 / 48 : ℂ) := by
    rw [h1]
    exact (((hasDerivAt_id (2 : ℂ)).sub_const (2 : ℂ)).const_mul (-23 / 48 : ℂ)).deriv.trans
      (by ring)
  have hsol : IsScalarQNMSolution 2 1 ψ 2 := by
    rw [isScalarQNMSolution_iff, h2, scalarPotential_apply, scalarV0_apply, scalarV2_apply]
    dsimp [ψ]
    norm_num
  have hsym := isScalarQNMSolution_symmetry 2 1 ψ 2 hsol
  have hheun := (isHeunNormalSolution_comp_iff_isScalarQNMSolution 2 1
    (fun y ↦ ψ (1 - 2 * y)) 2 (by norm_num) (by norm_num) (by norm_num)).mpr
      (by simpa only [show ∀ w : ℂ, 1 - 2 * ((1 - w) / 2) = w from fun w ↦ by ring] using hsol)
  exact ⟨2, 1, 2, ψ, by norm_num, one_ne_zero, by norm_num, by norm_num, by norm_num,
    by dsimp [ψ]; norm_num, hsol, hsym, hheun⟩

/-- Joint-hypothesis non-vacuity witness for the Section 3 BILT connection formula and QNM
quantisation condition (`q = 1, s = 1, a = i/4 - 3/2, t = 1/2, dFₜ = 1, dF₀ = 1`). -/
theorem witness_bilt_quantCond :
    ∃ q s a t dFₜ dF₀ : ℂ,
      q ≠ 0 ∧ s ≠ 0 ∧ t ≠ 0 ∧ dFₜ ≠ 0 ∧ dF₀ ≠ 0 ∧
      (∀ n : ℕ, -(I * q * s / 2) ≠ -(n : ℂ)) ∧
      biltConnectionCoeff (qnmHeunA0 q s) qnmHeunAt a t dFₜ dF₀ 1 1 = 0 := by
  refine ⟨1, 1, I / 4 - 3 / 2, 1 / 2, 1, 1,
    one_ne_zero, one_ne_zero, by norm_num, one_ne_zero, one_ne_zero, ?_, ?_⟩
  · intro n hn
    have him := congrArg Complex.im hn
    simp at him
  · rw [biltConn_qnm_vanishes_iff_quantCond 1 1 (I / 4 - 3 / 2) (1 / 2) 1 1 (by norm_num)
      (fun n hn ↦ by have him := congrArg Complex.im hn; simp at him)]
    refine ⟨1, le_rfl, Or.inl ?_⟩
    push_cast
    ring

/-- Joint-hypothesis non-vacuity witness for the Appendix A quantum Seiberg-Witten curve,
quantum SW ODE, and normal-form Heun ODE equivalence with nonzero masses, `λ = 1`, and
nonzero quadratic wavefunction `ψ(1/2) = 1`. -/
theorem witness_sw_quantum_curve_ode :
    ∃ M₁ M₂ M₃ M₄ a₀ a₁ aₜ aInf st t hbar lam x : ℂ, ∃ ψ : ℂ → ℂ,
      M₁ ≠ 0 ∧ lam ≠ 0 ∧ t ≠ 0 ∧ t ≠ 1 ∧ hbar ≠ 0 ∧ st ^ 2 = t ∧
      1 - st * Complex.exp (-x) ∈ slitPlane ∧
      1 - st * Complex.exp x ∈ slitPlane ∧
      st * Complex.exp (-x) ≠ 0 ∧ st * Complex.exp (-x) ≠ 1 ∧ st * Complex.exp (-x) ≠ t ∧
      ψ (st * Complex.exp (-x)) ≠ 0 ∧
      a₀ ^ 2 = swHeunA0Sq M₁ M₂ hbar ∧
      a₁ ^ 2 = swHeunA1Sq M₁ M₂ M₃ M₄ t hbar ∧
      aₜ ^ 2 = swHeunAtSq M₁ M₂ M₃ M₄ t hbar ∧
      aInf ^ 2 = swHeunAInfSq M₃ M₄ hbar ∧
      IsSWQuantumCurveSolution M₁ M₂ M₃ M₄ st t hbar lam
        (fun u ↦ swGaugeFactor M₁ M₂ M₃ M₄ st t hbar u * ψ (st * Complex.exp (-u))) x ∧
      IsSWQuantumODESolution M₁ M₂ M₃ M₄ t hbar lam ψ (st * Complex.exp (-x)) ∧
      IsHeunNormalSolution a₀ a₁ aₜ aInf t (swHeunC M₁ M₂ M₃ M₄ t hbar lam) ψ
        (st * Complex.exp (-x)) := by
  let ψ : ℂ → ℂ := fun w ↦ 1 - (1 / 2 : ℂ) * (w - 1 / 2) ^ 2
  have h1 : deriv ψ = fun w : ℂ ↦ -(w - 1 / 2) := by
    ext w
    have hd : HasDerivAt (fun x : ℂ ↦ 1 - (1 / 2 : ℂ) * (x - 1 / 2) ^ 2)
        (0 - (1 / 2 : ℂ) * (2 * (w - 1 / 2) ^ 1 * 1)) w :=
      (hasDerivAt_const w (1 : ℂ)).sub
        ((((hasDerivAt_id w).sub_const (1 / 2 : ℂ)).pow 2).const_mul (1 / 2 : ℂ))
    exact hd.deriv.trans (by ring)
  have h2 : deriv (deriv ψ) (1 / 2) = -1 := by
    rw [h1]
    exact ((hasDerivAt_id (1 / 2 : ℂ)).sub_const (1 / 2 : ℂ)).neg.deriv.trans (by ring)
  have hode : IsSWQuantumODESolution 2 0 0 0 (1 / 4) 1 1 ψ (1 / 2) := by
    rw [isSWQuantumODESolution_iff, h2, swQuantumODEPotential_apply, swQuantumODENum_apply,
      swQuantumODEDenom_apply]
    dsimp [ψ]
    norm_num
  have hψ1 : ∀ᶠ w in 𝓝 ((1 / 2 : ℂ) * Complex.exp (-0)), DifferentiableAt ℂ ψ w := by
    dsimp [ψ]
    exact Filter.Eventually.of_forall (fun _ ↦ by fun_prop)
  have hψ2 : DifferentiableAt ℂ (deriv ψ) ((1 / 2 : ℂ) * Complex.exp (-0)) := by
    rw [h1]
    fun_prop
  have hs1 : 1 - (1 / 2 : ℂ) * Complex.exp (-0) ∈ slitPlane := Or.inl (by simp; norm_num)
  have hs2 : 1 - (1 / 2 : ℂ) * Complex.exp 0 ∈ slitPlane := Or.inl (by simp; norm_num)
  have hcurve := (isSWQuantumCurveSolution_iff_isSWQuantumODESolution 2 0 0 0 (1 / 2) (1 / 4) 1 1 0
    ψ (by norm_num) (by norm_num) one_ne_zero (by norm_num) hs1 hs2 hψ1 hψ2).mpr
      (by simpa using hode)
  have ha0 : (1 : ℂ) ^ 2 = swHeunA0Sq 2 0 1 := by simp [swHeunA0Sq_apply]; norm_num
  have ha1 : (-1 / 3 : ℂ) ^ 2 = swHeunA1Sq 2 0 0 0 (1 / 4) 1 := by
    simp [swHeunA1Sq_apply]; norm_num
  have hat : (-4 / 3 : ℂ) ^ 2 = swHeunAtSq 2 0 0 0 (1 / 4) 1 := by
    simp [swHeunAtSq_apply]; norm_num
  have haInf : (0 : ℂ) ^ 2 = swHeunAInfSq 0 0 1 := by simp [swHeunAInfSq_apply]
  have hheun := (isSWQuantumODESolution_iff_isHeunNormalSolution 2 0 0 0 1 (-1 / 3) (-4 / 3) 0
    (1 / 4) 1 1 (1 / 2) ψ (by norm_num) one_ne_zero (by norm_num) (by norm_num) (by norm_num)
    ha0 ha1 hat haInf).mp hode
  have hψ0 : ψ ((1 / 2 : ℂ) * Complex.exp (-0)) ≠ 0 := by
    dsimp [ψ]
    norm_num
  exact ⟨2, 0, 0, 0, 1, -1 / 3, -4 / 3, 0, 1 / 2, 1 / 4, 1, 1, 0, ψ,
    by norm_num, one_ne_zero, by norm_num, by norm_num, one_ne_zero, by norm_num,
    hs1, hs2, by simp, by simp, by simp, hψ0,
    ha0, ha1, hat, haInf, hcurve, by simpa using hode, by simpa using hheun⟩

private noncomputable def fwA (k : ℤ) : ℚ := ((2 * k + 3 : ℤ) : ℚ) ^ 2 / 4

private noncomputable def fwC (k : ℤ) : ℚ :=
  ((8 * k + 3 : ℤ) : ℚ) * ((8 * k + 5 : ℤ) : ℚ) / 64

private noncomputable def fwB (k : ℤ) : ℚ := fwA k + (1 / 2 : ℚ) * fwC k + 10

private theorem fwA_pos (k : ℤ) : 0 < fwA k := by
  have h : ((2 * k + 3 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 3 ≠ 0)
  rw [fwA]
  exact div_pos (sq_pos_of_ne_zero h) (by norm_num)

private theorem fwC_pos (k : ℤ) : 0 < fwC k := by
  have hz : 0 < (8 * k + 3) * (8 * k + 5) := by
    by_cases hk : k ≤ -1
    · exact mul_pos_of_neg_of_neg (by omega) (by omega)
    · exact mul_pos (by omega) (by omega)
  have hq : (0 : ℚ) < ((8 * k + 3 : ℤ) : ℚ) * ((8 * k + 5 : ℤ) : ℚ) := by
    exact_mod_cast hz
  rw [fwC]
  exact div_pos hq (by norm_num)

private noncomputable def fwDPos : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | n + 2 => (fwB (n + 1 : ℤ) * fwDPos (n + 1) - fwA (n + 1 : ℤ) * fwDPos n) /
      ((1 / 2 : ℚ) * fwC (n + 1 : ℤ))

private noncomputable def fwDNeg : ℕ → ℚ
  | 0 => (fwB 0 - (1 / 2 : ℚ) * fwC 0) / fwA 0
  | 1 => (fwB (-1) * ((fwB 0 - (1 / 2 : ℚ) * fwC 0) / fwA 0) -
      (1 / 2 : ℚ) * fwC (-1)) / fwA (-1)
  | n + 2 => (fwB (-(n + 2 : ℤ)) * fwDNeg (n + 1) -
      (1 / 2 : ℚ) * fwC (-(n + 2 : ℤ)) * fwDNeg n) / fwA (-(n + 2 : ℤ))

private noncomputable def fwD : ℤ → ℚ
  | Int.ofNat n => fwDPos n
  | Int.negSucc n => fwDNeg n

private theorem fwDPos_mono : ∀ n : ℕ, 1 ≤ fwDPos n ∧ fwDPos n ≤ fwDPos (n + 1)
  | 0 => ⟨le_rfl, le_rfl⟩
  | 1 => by
    refine ⟨le_rfl, ?_⟩
    change 1 ≤ (fwB 1 * 1 - fwA 1 * 1) / ((1 / 2 : ℚ) * fwC 1)
    rw [le_div_iff₀ (mul_pos (by norm_num) (fwC_pos 1)), fwB]
    linarith [fwA_pos 1]
  | n + 2 => by
    have ih := fwDPos_mono (n + 1)
    refine ⟨ih.1.trans ih.2, ?_⟩
    change fwDPos (n + 2) ≤ (fwB (n + 2 : ℤ) * fwDPos (n + 2) - fwA (n + 2 : ℤ) * fwDPos (n + 1)) /
      ((1 / 2 : ℚ) * fwC (n + 2 : ℤ))
    rw [le_div_iff₀ (mul_pos (by norm_num) (fwC_pos (n + 2 : ℤ)))]
    have hB : fwA (n + 2 : ℤ) + (1 / 2 : ℚ) * fwC (n + 2 : ℤ) ≤ fwB (n + 2 : ℤ) := by
      rw [fwB]
      norm_num
    nlinarith [ih.1, ih.2, fwA_pos (n + 2 : ℤ), fwC_pos (n + 2 : ℤ)]

private theorem fwDNeg_mono : ∀ n : ℕ,
    (if n = 0 then 1 else fwDNeg (n - 1)) ≤ fwDNeg n ∧ 1 ≤ fwDNeg n
  | 0 => by
    simp only [↓reduceIte, and_self]
    rw [fwDNeg, le_div_iff₀ (fwA_pos 0), fwB]
    linarith
  | 1 => by
    have ih := fwDNeg_mono 0
    simp only [↓reduceIte] at ih
    simp only [one_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
    have hprev : fwDNeg 0 ≤ fwDNeg 1 := by
      change fwDNeg 0 ≤ (fwB (-1) * fwDNeg 0 - (1 / 2 : ℚ) * fwC (-1)) / fwA (-1)
      rw [le_div_iff₀ (fwA_pos (-1))]
      have hB : fwA (-1) + (1 / 2 : ℚ) * fwC (-1) ≤ fwB (-1) := by
        rw [fwB]
        norm_num
      nlinarith [ih.2, fwC_pos (-1)]
    exact ⟨hprev, ih.2.trans hprev⟩
  | n + 2 => by
    have ih := fwDNeg_mono (n + 1)
    change (if n + 1 = 0 then 1 else fwDNeg n) ≤ fwDNeg (n + 1) ∧ 1 ≤ fwDNeg (n + 1) at ih
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ih
    change fwDNeg (n + 1) ≤ fwDNeg (n + 2) ∧ 1 ≤ fwDNeg (n + 2)
    have hprev : fwDNeg (n + 1) ≤ fwDNeg (n + 2) := by
      change fwDNeg (n + 1) ≤ (fwB (-(n + 2 : ℤ)) * fwDNeg (n + 1) -
        (1 / 2 : ℚ) * fwC (-(n + 2 : ℤ)) * fwDNeg n) / fwA (-(n + 2 : ℤ))
      rw [le_div_iff₀ (fwA_pos (-(n + 2 : ℤ)))]
      have hB : fwA (-(n + 2 : ℤ)) + (1 / 2 : ℚ) * fwC (-(n + 2 : ℤ)) ≤ fwB (-(n + 2 : ℤ)) := by
        rw [fwB]
        norm_num
      nlinarith [ih.1, ih.2, fwC_pos (-(n + 2 : ℤ))]
    exact ⟨hprev, ih.2.trans hprev⟩

private theorem fwD_ge_one (k : ℤ) : 1 ≤ fwD k := by
  cases k with
  | ofNat n => exact (fwDPos_mono n).1
  | negSucc n => exact (fwDNeg_mono n).2

private theorem fwD_rec (k : ℤ) :
    fwA k * fwD (k - 1) - fwB k * fwD k + (1 / 2 : ℚ) * fwC k * fwD (k + 1) = 0 := by
  have hA := fun m ↦ (fwA_pos m).ne'
  have hC := fun m ↦ (fwC_pos m).ne'
  rcases k with (_ | _ | n) | (_ | _ | n)
  · change fwA 0 * fwDNeg 0 - fwB 0 * 1 + (1 / 2 : ℚ) * fwC 0 * 1 = 0
    rw [fwDNeg]
    field_simp [hA 0]
    ring
  · change fwA 1 * 1 - fwB 1 * 1 +
      (1 / 2 : ℚ) * fwC 1 * ((fwB 1 * 1 - fwA 1 * 1) / ((1 / 2 : ℚ) * fwC 1)) = 0
    field_simp [hC 1]
    ring
  · have hm1 : Int.ofNat (n + 2) - 1 = Int.ofNat (n + 1) := by
      simp only [Int.ofNat_eq_natCast]; push_cast; ring
    have hp1 : Int.ofNat (n + 2) + 1 = Int.ofNat (n + 3) := by
      simp only [Int.ofNat_eq_natCast]; push_cast; ring
    rw [hm1, hp1]
    change fwA (n + 2 : ℤ) * fwDPos (n + 1) - fwB (n + 2 : ℤ) * fwDPos (n + 2) +
      (1 / 2 : ℚ) * fwC (n + 2 : ℤ) * ((fwB (n + 2 : ℤ) * fwDPos (n + 2) -
        fwA (n + 2 : ℤ) * fwDPos (n + 1)) / ((1 / 2 : ℚ) * fwC (n + 2 : ℤ))) = 0
    field_simp [hC (n + 2 : ℤ)]
    ring
  · have hm1 : Int.negSucc 0 - 1 = Int.negSucc 1 := rfl
    have hp1 : Int.negSucc 0 + 1 = Int.ofNat 0 := rfl
    rw [hm1, hp1]
    change fwA (-1) * fwDNeg 1 - fwB (-1) * fwDNeg 0 + (1 / 2 : ℚ) * fwC (-1) * 1 = 0
    rw [fwDNeg, fwDNeg]
    field_simp [hA (-1), hA 0]
    ring
  · have hm1 : Int.negSucc 1 - 1 = Int.negSucc 2 := rfl
    have hp1 : Int.negSucc 1 + 1 = Int.negSucc 0 := rfl
    rw [hm1, hp1]
    change fwA (-2) * ((fwB (-2) * fwDNeg 1 - (1 / 2 : ℚ) * fwC (-2) * fwDNeg 0) / fwA (-2)) -
      fwB (-2) * fwDNeg 1 + (1 / 2 : ℚ) * fwC (-2) * fwDNeg 0 = 0
    field_simp [hA (-2)]
    ring
  · have hm1 : Int.negSucc (n + 2) - 1 = Int.negSucc (n + 3) := rfl
    have hp1 : Int.negSucc (n + 2) + 1 = Int.negSucc (n + 1) := rfl
    rw [hm1, hp1]
    have hneg : Int.negSucc (n + 2) = -(n + 3 : ℤ) := rfl
    change fwA (Int.negSucc (n + 2)) * fwDNeg (n + 3) -
      fwB (Int.negSucc (n + 2)) * fwDNeg (n + 2) +
      (1 / 2 : ℚ) * fwC (Int.negSucc (n + 2)) * fwDNeg (n + 1) = 0
    rw [hneg]
    have hstep : fwDNeg (n + 3) =
        (fwB (-(n + 3 : ℤ)) * fwDNeg (n + 2) - (1 / 2 : ℚ) * fwC (-(n + 3 : ℤ)) * fwDNeg (n + 1)) /
          fwA (-(n + 3 : ℤ)) := rfl
    rw [hstep]
    generalize fwDNeg (n + 2) = x2
    generalize fwDNeg (n + 1) = x1
    have hAz := hA (-(n + 3 : ℤ))
    field_simp [hAz]
    ring

private theorem floquetA_witness_eq (k : ℤ) :
    floquetA (1 / 8) (-1 / 2) (-3 / 2) 0 (3 / 2) k = (fwA k : ℂ) := by
  rw [floquetA_apply, heunAlpha_apply, heunBeta_apply, floquetNu_apply, fwA]
  push_cast
  ring

private theorem floquetC_witness_eq (k : ℤ) :
    floquetC (1 / 8) (-3 / 2) (3 / 2) k = (fwC k : ℂ) := by
  rw [floquetC_apply, heunGamma_apply, floquetNu_apply, fwC]
  push_cast
  ring

private theorem floquetB_witness_eq (k : ℤ) :
    floquetB (1 / 8) (-1 / 2) (-3 / 2) 0 (1 / 2) (1409 / 64) (3 / 2) k = (fwB k : ℂ) := by
  rw [floquetB_apply, heunQ_apply, heunGamma_apply, heunDelta_apply, heunEps_apply, floquetNu_apply,
    fwB, fwA, fwC]
  push_cast
  ring

/-- Joint-hypothesis non-vacuity witness for the Appendix B.1 Fuchsian Heun gauge equivalence,
full three-term Floquet recurrence (`IsFloquetRecurrence` + `floquet_cf_equation_of_solution` for
all depths `N`), and continued-fraction coefficient expansion (`c_0, c_1, c_2`) with nonzero
parameters and solution `w(y) = 1 ≠ 0`. -/
theorem witness_heun_gauge_and_floquet (N : ℕ) :
    ∃ a₀ a₁ aₜ aInf a t c y : ℂ, ∃ w : ℂ → ℂ, ∃ d : ℤ → ℂ,
      ∃ cSer tailR tailL : PowerSeries ℂ,
      y ∈ slitPlane ∧ y - 1 ∈ slitPlane ∧ y - t ∈ slitPlane ∧
      a₀ ≠ 0 ∧ a₁ ≠ 0 ∧ c ≠ 0 ∧ t ≠ 0 ∧ a ≠ 0 ∧ 4 * a ^ 2 - 1 ≠ 0 ∧ a ^ 2 - 1 ≠ 0 ∧
      w y ≠ 0 ∧
      IsHeunNormalSolution a₀ a₁ aₜ aInf t c (fun z ↦ heunGaugeFactor a₀ a₁ aₜ t z * w z) y ∧
      IsFuchsianHeunSolution a₀ a₁ aₜ aInf t c w y ∧
      fuchsianHeunOp a₀ a₁ aₜ aInf t c w y = 0 ∧
      IsFloquetRecurrence a₀ a₁ aₜ aInf t c a d ∧
      (∀ k : ℤ, d k ≠ 0) ∧
      (∀ k : ℕ, k < N → floquetB a₀ a₁ aₜ aInf t c a (1 + k)
        - t * floquetC a₀ aₜ a (1 + k) * (d (1 + k + 1) / d (1 + k)) ≠ 0) ∧
      (∀ k : ℕ, k < N → floquetB a₀ a₁ aₜ aInf t c a (-1 - k)
        - floquetA a₀ a₁ aₜ aInf a (-1 - k) * (d (-1 - k - 1) / d (-1 - k)) ≠ 0) ∧
      floquetB a₀ a₁ aₜ aInf t c a 0 =
        floquetRightCF a₀ a₁ aₜ aInf t c a 1 (t * floquetC a₀ aₜ a N * (d (N + 1) / d N)) N +
        floquetLeftCF a₀ a₁ aₜ aInf t c a (-1)
          (floquetA a₀ a₁ aₜ aInf a (-N) * (d (-N - 1) / d (-N))) N ∧
      PowerSeries.coeff 0 cSer = heunC0 a₀ a ∧
      PowerSeries.coeff 1 cSer = heunC1 a₀ a₁ a ∧
      PowerSeries.coeff 2 cSer = heunC2 a₀ a₁ a ∧
      let B := floquetBPS a₀ a₁ a cSer
      let A := fun k ↦ floquetA a₀ a₁ 1 0 a k
      let C := fun k ↦ floquetC a₀ 1 a k
      let rhs :=
        PowerSeries.X * PowerSeries.C (C 0 * A 1)
            * (B 1 - PowerSeries.X * PowerSeries.C (C 1 * A 2) * (B 2 - PowerSeries.X * tailR)⁻¹)⁻¹
          + PowerSeries.X * PowerSeries.C (A 0 * C (-1))
            * (B (-1) - PowerSeries.X * PowerSeries.C (A (-1) * C (-2))
                * (B (-2) - PowerSeries.X * tailL)⁻¹)⁻¹
      (∀ i < 3, PowerSeries.coeff i (B 0) = PowerSeries.coeff i rhs) := by
  let a₀ : ℂ := 1 / 8
  let a₁ : ℂ := -1 / 2
  let aₜ : ℂ := -3 / 2
  let aInf : ℂ := 0
  let a : ℂ := 3 / 2
  let t : ℂ := 1 / 2
  let c : ℂ := 1409 / 64
  let y : ℂ := 889 / 529
  let d : ℤ → ℂ := fun k ↦ (fwD k : ℂ)
  let cSer : PowerSeries ℂ :=
    PowerSeries.C (heunC0 a₀ a) + PowerSeries.X * PowerSeries.C (heunC1 a₀ a₁ a) +
      PowerSeries.X ^ 2 * PowerSeries.C (heunC2 a₀ a₁ a)
  have hfuchs : IsFuchsianHeunSolution a₀ a₁ aₜ aInf t c (fun _ ↦ (1 : ℂ)) y := by
    rw [isFuchsianHeunSolution_iff, deriv_const', heunAlpha_apply, heunBeta_apply, heunQ_apply]
    dsimp [a₀, a₁, aₜ, aInf, t, c, y]
    norm_num
  have hderiv1 : DifferentiableAt ℂ (deriv (fun _ : ℂ ↦ (1 : ℂ))) y := by
    have heq : deriv (fun _ : ℂ ↦ (1 : ℂ)) = fun _ : ℂ ↦ (0 : ℂ) := by
      ext z
      exact deriv_const z (1 : ℂ)
    rw [heq]
    exact differentiableAt_const _
  have hnorm : IsHeunNormalSolution a₀ a₁ aₜ aInf t c
      (fun z ↦ heunGaugeFactor a₀ a₁ aₜ t z * (1 : ℂ)) y :=
    (isHeunNormalSolution_heunGaugeFactor_mul_iff a₀ a₁ aₜ aInf t c (fun _ ↦ 1)
      (Or.inl (by norm_num)) (Or.inl (by norm_num)) (Or.inl (by norm_num))
      (Filter.Eventually.of_forall (fun _ ↦ differentiableAt_const _))
      hderiv1).mpr hfuchs
  have hop : fuchsianHeunOp a₀ a₁ aₜ aInf t c (fun _ ↦ (1 : ℂ)) y = 0 :=
    (fuchsianHeunOp_eq_zero_iff a₀ a₁ aₜ aInf t c (fun _ ↦ 1)
      (by norm_num) (by norm_num) (by norm_num)).mpr hfuchs
  have hd : IsFloquetRecurrence a₀ a₁ aₜ aInf t c a d := by
    rw [isFloquetRecurrence_iff]
    intro k
    rw [floquetA_witness_eq, floquetB_witness_eq, floquetC_witness_eq]
    have hq := congrArg (Rat.cast : ℚ → ℂ) (fwD_rec k)
    simpa [a₀, a₁, aₜ, aInf, a, t, c, d] using hq
  have hd_nz : ∀ k : ℤ, d k ≠ 0 := fun k ↦ by
    have hk : (0 : ℚ) < fwD k := lt_of_lt_of_le zero_lt_one (fwD_ge_one k)
    exact Rat.cast_ne_zero.mpr hk.ne'
  have hdenR : ∀ k : ℕ, k < N → floquetB a₀ a₁ aₜ aInf t c a (1 + k)
      - t * floquetC a₀ aₜ a (1 + k) * (d (1 + k + 1) / d (1 + k)) ≠ 0 := by
    intro k _
    set m : ℤ := 1 + (k : ℤ)
    have hrec := (isFloquetRecurrence_iff a₀ a₁ aₜ aInf t c a d).mp hd m
    have hdm : d m ≠ 0 := hd_nz m
    have hsub : floquetB a₀ a₁ aₜ aInf t c a m -
        t * floquetC a₀ aₜ a m * (d (m + 1) / d m) =
        floquetA a₀ a₁ aₜ aInf a m * (d (m - 1) / d m) := by
      field_simp [hdm]
      linear_combination -hrec
    rw [hsub, floquetA_witness_eq]
    have hpos : (0 : ℚ) < fwA m * (fwD (m - 1) / fwD m) :=
      mul_pos (fwA_pos m) (div_pos (lt_of_lt_of_le zero_lt_one (fwD_ge_one _))
        (lt_of_lt_of_le zero_lt_one (fwD_ge_one _)))
    have hne : ((fwA m * (fwD (m - 1) / fwD m) : ℚ) : ℂ) ≠ 0 :=
      Rat.cast_ne_zero.mpr hpos.ne'
    simpa [d] using hne
  have hdenL : ∀ k : ℕ, k < N → floquetB a₀ a₁ aₜ aInf t c a (-1 - k)
      - floquetA a₀ a₁ aₜ aInf a (-1 - k) * (d (-1 - k - 1) / d (-1 - k)) ≠ 0 := by
    intro k _
    set m : ℤ := -1 - (k : ℤ)
    have hrec := (isFloquetRecurrence_iff a₀ a₁ aₜ aInf t c a d).mp hd m
    have hdm : d m ≠ 0 := hd_nz m
    have hsub : floquetB a₀ a₁ aₜ aInf t c a m -
        floquetA a₀ a₁ aₜ aInf a m * (d (m - 1) / d m) =
        t * floquetC a₀ aₜ a m * (d (m + 1) / d m) := by
      field_simp [hdm]
      linear_combination -hrec
    rw [hsub, floquetC_witness_eq]
    have hpos : (0 : ℚ) < (1 / 2 : ℚ) * fwC m * (fwD (m + 1) / fwD m) :=
      mul_pos (mul_pos (by norm_num) (fwC_pos m))
        (div_pos (lt_of_lt_of_le zero_lt_one (fwD_ge_one _))
          (lt_of_lt_of_le zero_lt_one (fwD_ge_one _)))
    have hne : (((1 / 2 : ℚ) * fwC m * (fwD (m + 1) / fwD m) : ℚ) : ℂ) ≠ 0 :=
      Rat.cast_ne_zero.mpr hpos.ne'
    simpa [t, d] using hne
  have hc0 : PowerSeries.coeff 0 cSer = heunC0 a₀ a := by
    simp only [cSer, map_add, PowerSeries.coeff_C, ↓reduceIte, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_X_pow_mul', show ¬(2 ≤ 0) by omega, add_zero]
  have hc1 : PowerSeries.coeff 1 cSer = heunC1 a₀ a₁ a := by
    simp only [cSer, map_add, PowerSeries.coeff_C, one_ne_zero, ↓reduceIte,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul',
      show ¬(2 ≤ 1) by omega, zero_add, add_zero]
  have hc2 : PowerSeries.coeff 2 cSer = heunC2 a₀ a₁ a := by
    have h0 : PowerSeries.coeff 2 (PowerSeries.C (heunC0 a₀ a)) = 0 := by
      simp only [PowerSeries.coeff_C, OfNat.ofNat_ne_zero, ↓reduceIte]
    have h1 : PowerSeries.coeff 2 (PowerSeries.X * PowerSeries.C (heunC1 a₀ a₁ a)) = 0 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, PowerSeries.coeff_succ_X_mul]
      simp only [PowerSeries.coeff_C, one_ne_zero, ↓reduceIte]
    have h2 : PowerSeries.coeff 2 (PowerSeries.X ^ 2 * PowerSeries.C (heunC2 a₀ a₁ a)) =
        heunC2 a₀ a₁ a := by
      rw [PowerSeries.coeff_X_pow_mul']
      simp only [le_refl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_C]
    change PowerSeries.coeff 2
      (PowerSeries.C (heunC0 a₀ a) + PowerSeries.X * PowerSeries.C (heunC1 a₀ a₁ a) +
        PowerSeries.X ^ 2 * PowerSeries.C (heunC2 a₀ a₁ a)) = heunC2 a₀ a₁ a
    rw [map_add, map_add, h0, h1, h2, zero_add, zero_add]
  refine ⟨a₀, a₁, aₜ, aInf, a, t, c, y, fun _ ↦ 1, d, cSer, 1, 1,
    Or.inl (by norm_num), Or.inl (by norm_num), Or.inl (by norm_num),
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    one_ne_zero, hnorm, hfuchs, hop, hd, hd_nz, hdenR, hdenL,
    floquet_cf_equation_of_solution a₀ a₁ aₜ aInf t c a hd N (fun k _ _ ↦ hd_nz k) hdenR hdenL,
    hc0, hc1, hc2,
    (floquet_expansion_matches_c0_c1_c2 a₀ a₁ a
      (by norm_num) (by norm_num) cSer 1 1).mpr ⟨hc0, hc1, hc2⟩⟩

/-- Joint-hypothesis non-vacuity witness for the Appendix C Nekrasov-Shatashvili `ε_2 → 0`
limits and exact 1- and 2-instanton Matone match (`a_0 = 1/3, a_1 = 1/5, a = 2`). -/
theorem witness_ns_matone_match :
    ∃ a₀ a₁ a : ℂ, a₀ ≠ 0 ∧ a₁ ≠ 0 ∧ a ≠ 0 ∧ 4 * a ^ 2 - 1 ≠ 0 ∧ a ^ 2 - 1 ≠ 0 ∧
      let aₜ : ℂ := 1; let aInf : ℂ := 0
      let m₁ := -aₜ - a₀; let m₂ := -aₜ + a₀; let m₃ := aInf + a₁; let m₄ := -aInf + a₁
      let u1Pref := -2 * (1 / 2 + a₁) * (1 / 2 - aₜ)
      Filter.Tendsto (fun ε₂ : ℂ ↦ ε₂ * nsInstantonCoeff1 a 1 ε₂ m₁ m₂ m₃ m₄)
        (𝓝[≠] 0) (𝓝 (nsF1 a m₁ m₂ m₃ m₄)) ∧
      Filter.Tendsto (fun ε₂ : ℂ ↦
          ε₂ * (nsInstantonCoeff2 a 1 ε₂ m₁ m₂ m₃ m₄ -
            nsInstantonCoeff1 a 1 ε₂ m₁ m₂ m₃ m₄ ^ 2 / 2))
        (𝓝[≠] 0) (𝓝 (nsF2 a m₁ m₂ m₃ m₄)) ∧
      (-1 / 4 - a ^ 2 + aₜ ^ 2 + a₀ ^ 2 = heunC0 a₀ a) ∧
      (nsF1 a m₁ m₂ m₃ m₄ - u1Pref = heunC1 a₀ a₁ a) ∧
      (2 * nsF2 a m₁ m₂ m₃ m₄ - u1Pref = heunC2 a₀ a₁ a) := by
  refine ⟨1 / 3, 1 / 5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  dsimp only
  refine ⟨tendsto_nsInstantonCoeff1 _ _ _ _ _ (by norm_num) (by norm_num),
    tendsto_nsInstantonCoeff2 _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num),
    ns_matone_matches_heunC0_c1_c2 (1 / 3) (1 / 5) 2 (by norm_num) (by norm_num) (by norm_num)⟩

/-- Joint-hypothesis non-vacuity witness for the Section 4.1 Riccati–Schrödinger equivalence
(`riccati_iff_schrodinger`) and Riccati parity identity (`riccati_even_eq_neg_deriv_odd_div` and
`riccati_even_eq_neg_half_logDeriv_odd`) with nonzero potential `V(0) = 1` and distinct nonzero
solutions `Splus(0) = 1, Sminus(0) = -1`. -/
theorem witness_riccati_solution :
    ∃ V Splus Sminus ψ F : ℂ → ℂ, ∃ z : ℂ,
      V z ≠ 0 ∧ Splus z ≠ 0 ∧ Sminus z ≠ 0 ∧ (Splus z - Sminus z) / 2 ≠ 0 ∧
      (∀ᶠ w in 𝓝 z, ψ w = Complex.exp (F w)) ∧
      (∀ᶠ w in 𝓝 z, HasDerivAt F (Splus w) w) ∧
      DifferentiableAt ℂ Splus z ∧ DifferentiableAt ℂ Sminus z ∧
      (deriv (deriv ψ) z - V z * ψ z = 0 ↔ IsRiccatiSolution V Splus z) ∧
      IsRiccatiSolution V Splus z ∧ IsRiccatiSolution V Sminus z ∧
      (Splus z + Sminus z) / 2 =
        -(deriv (fun w ↦ (Splus w - Sminus w) / 2) z) / (2 * ((Splus z - Sminus z) / 2)) ∧
      (Splus z + Sminus z) / 2 =
        -(1 / 2 : ℂ) * logDeriv (fun w ↦ (Splus w - Sminus w) / 2) z := by
  let V : ℂ → ℂ := fun _ ↦ 1
  let Splus : ℂ → ℂ := fun _ ↦ 1
  let Sminus : ℂ → ℂ := fun _ ↦ -1
  have h1 : IsRiccatiSolution V Splus 0 := by
    rw [isRiccatiSolution_iff]
    simp [V, Splus]
  have hm1 : IsRiccatiSolution V Sminus 0 := by
    rw [isRiccatiSolution_iff]
    simp [V, Sminus]
  have hodd : (Splus 0 - Sminus 0) / 2 ≠ 0 := by
    dsimp [Splus, Sminus]
    norm_num
  have hev1 : ∀ᶠ w in 𝓝 (0 : ℂ), Complex.exp w = Complex.exp (id w) :=
    Filter.Eventually.of_forall (fun _ ↦ rfl)
  have hev2 : ∀ᶠ w in 𝓝 (0 : ℂ), HasDerivAt id (Splus w) w :=
    Filter.Eventually.of_forall (fun w ↦ hasDerivAt_id w)
  exact ⟨V, Splus, Sminus, Complex.exp, id, 0,
    one_ne_zero, one_ne_zero, neg_ne_zero.mpr one_ne_zero, hodd,
    hev1, hev2, differentiableAt_const _, differentiableAt_const _,
    @riccati_iff_schrodinger id Splus V Complex.exp 0 hev1 hev2 (differentiableAt_const _),
    h1, hm1,
    @riccati_even_eq_neg_deriv_odd_div V Splus Sminus 0
      (differentiableAt_const _) (differentiableAt_const _) h1 hm1 hodd,
    @riccati_even_eq_neg_half_logDeriv_odd V Splus Sminus 0
      (differentiableAt_const _) (differentiableAt_const _) h1 hm1 hodd⟩

/-- Joint-hypothesis non-vacuity witness for the Appendix D.1–D.2 uniform WKB Schwarzian
identity (`uniform_wkb_ode_via_schwarzian` with non-Möbius `ξMap(w) = w^3 / 3` and nonzero
`φ, g, W, V`), scaled Bessel `μ = 2` ODE, Hankel connection identity, and exact quantisation
conditions. -/
theorem witness_exact_wkb_and_uniform_bessel :
    ∃ q ξ s α β z : ℂ, ∃ ξMap φ g W V : ℂ → ℂ,
      ξ ∈ slitPlane ∧ q * ξ ^ (1 / 2 : ℂ) ∈ slitPlane ∧ q ≠ 0 ∧ ξ ≠ 0 ∧
      1 - Complex.exp (-Real.pi * q * s) ≠ 0 ∧ 1 + Complex.exp β ≠ 0 ∧
      AnalyticAt ℂ ξMap z ∧ AnalyticAt ℂ φ (ξMap z) ∧
      ContinuousAt g z ∧ (∀ᶠ w in 𝓝 z, g w ^ 2 = deriv ξMap w) ∧ g z ≠ 0 ∧
      φ (ξMap z) ≠ 0 ∧ V z ≠ 0 ∧ W (ξMap z) ≠ 0 ∧
      V z = deriv ξMap z ^ 2 * W (ξMap z) - (1 / 2 : ℂ) * TauCeti.schwarzian ξMap z ∧
      deriv (deriv (fun w ↦ φ (ξMap w) / g w)) z - V z * (φ (ξMap z) / g z) =
        (deriv ξMap z ^ 2 / g z) * (deriv (deriv φ) (ξMap z) - W (ξMap z) * φ (ξMap z)) ∧
      -(1 / (2 * (Real.sqrt Real.pi : ℂ))) *
        (besselPhiPlus q ξ + Complex.I * besselPhiMinus q ξ) =
        ξ ^ (1 / 2 : ℂ) * Complex.besselJ 2 (q * ξ ^ (1 / 2 : ℂ)) ∧
      (plusConnMat α β q s 0 1 + Complex.I * plusConnMat α β q s 1 1 = 0 ↔
        Complex.exp (-α) + Complex.exp β + 1 = 0) := by
  let ξMap : ℂ → ℂ := fun w ↦ w ^ 3 / 3
  let φ : ℂ → ℂ := fun w ↦ 1 + (1 / 2 : ℂ) * (w - 1 / 3) ^ 2
  let g : ℂ → ℂ := id
  let W : ℂ → ℂ := fun _ ↦ 1
  let V : ℂ → ℂ := fun _ ↦ 3
  have hqs : 1 - Complex.exp (-Real.pi * (1 : ℂ) * 1) ≠ 0 := by
    intro heq
    have hexp : Complex.exp (-Real.pi * (1 : ℂ) * 1) = ((Real.exp (-Real.pi) : ℝ) : ℂ) := by
      rw [show -Real.pi * (1 : ℂ) * 1 = ((-Real.pi : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_exp]
    rw [hexp] at heq
    have hre := congrArg Complex.re heq
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)]
  have hd1 : deriv ξMap = fun w : ℂ ↦ w ^ 2 := by
    ext w
    exact (((hasDerivAt_pow 3 w).div_const (3 : ℂ)).congr_deriv (by ring)).deriv
  have hd2 : deriv (deriv ξMap) = fun w : ℂ ↦ 2 * w := by
    rw [hd1]
    ext w
    exact ((hasDerivAt_pow 2 w).congr_deriv (by ring)).deriv
  have hd2_it : iteratedDeriv 2 ξMap 1 = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact ((hasDerivAt_pow 2 (1 : ℂ)).congr_deriv (by norm_num)).deriv
  have hd3 : iteratedDeriv 3 ξMap 1 = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2]
    exact (((hasDerivAt_id (1 : ℂ)).const_mul (2 : ℂ)).congr_deriv (by norm_num)).deriv
  have hschw : TauCeti.schwarzian ξMap 1 = -4 := by
    rw [TauCeti.schwarzian_def, hd1, hd2_it, hd3]
    norm_num
  have hV : V 1 = deriv ξMap 1 ^ 2 * W (ξMap 1) - (1 / 2 : ℂ) * TauCeti.schwarzian ξMap 1 := by
    rw [hschw, hd1]
    dsimp [V, W]
    norm_num
  have hg_sq : ∀ᶠ w in 𝓝 (1 : ℂ), g w ^ 2 = deriv ξMap w :=
    Filter.Eventually.of_forall fun w ↦ by rw [hd1]; rfl
  refine ⟨1, 1, 1, 0, 0, 1, ξMap, φ, g, W, V,
    Or.inl (by norm_num), by simp, one_ne_zero, one_ne_zero, hqs, by simp,
    by dsimp [ξMap]; fun_prop, by dsimp [φ]; fun_prop, continuousAt_id, hg_sq, one_ne_zero,
    by dsimp [ξMap, φ]; norm_num, by norm_num, by norm_num, hV,
    uniform_wkb_ode_via_schwarzian (by dsimp [ξMap]; fun_prop) (by dsimp [φ]; fun_prop)
      continuousAt_id hg_sq one_ne_zero hV,
    bessel_hankel_mu_two_eq one_ne_zero one_ne_zero, eqc_plus_equiv hqs⟩

/-- Joint-hypothesis non-vacuity witness for the Appendix D.3 bivariate WKB polynomial theorem,
hypergeometric `P(k, m, n, A^2)` evaluation, and leading `α_0, β_0` period formulas
(`s = 0, z = 2, q = 1, A = 1/2`). -/
theorem witness_period_theorem_and_contour_pnp :
    ∃ s z q A : ℂ,
      z ∈ wkbBranchDomain s ∧ A ≠ 0 ∧ ‖A ^ 2‖ < 16 / 25 ∧
      wkbPlus scalarV2 (wkbSneg1Branch s) 1 z =
        (s ^ 2 * (5 * z ^ 2 - 1) + 3 * z ^ 4 - 4 * z ^ 2 + 1) /
          (4 * z * (z ^ 2 - 1) * (s ^ 2 + z ^ 2 - 1)) ∧
      wkbPlus scalarV2 (wkbSneg1Branch s) 2 z =
        evalBivarPoly (wkbPoly 1) (1 - s ^ 2) (z ^ 2) /
          (z ^ (3 / 2 : ℂ) * (z ^ 2 - (1 - s ^ 2)) ^ (5 / 2 : ℂ)) ∧
      wkbAlphaTermCoeff 1 0 * A ^ (2 * (0 : ℤ) - 3 * (1 : ℤ)) =
        wkbAlphaTermCoeff 1 0 * A ^ (-3 : ℤ) ∧
      q ≠ 0 := by
  have hz : (2 : ℂ) ∈ wkbBranchDomain 0 := by
    rw [mem_wkbBranchDomain_iff]
    refine ⟨Or.inl (by norm_num), Or.inl (by norm_num), by norm_num⟩
  refine ⟨0, 2, 1, 1 / 2, hz, by norm_num, by norm_num,
    wkbPlus_one_eq_paper hz, wkbPlus_two_eq hz, by norm_num, one_ne_zero⟩

/-- Joint-hypothesis non-vacuity witness for the Section 4.5/5.4 perturbative and resummed `E_n`
recurrences, Appendix E.2 `ℰ_±` transseries fixed-point recurrence, and Section 6.3 implicit
polynomial Taylor recursion with non-constant series (`ν = 1, ℰ = 1, x₀ = 1, q_* = 2, ω₀ = 1`). -/
theorem witness_resurgence_and_largeq_taylor :
    ∃ nu eps x₀ qStar ω₀ sign : ℂ, ∃ tDeriv : ℕ → ℕ → ℂ,
      ∃ alpha0Taylor : PowerSeries ℂ, ∃ beta0Deriv : ℕ → ℂ,
      ∃ F : Polynomial (Polynomial ℂ),
      nu ≠ 0 ∧ eps ≠ 0 ∧ x₀ ≠ 0 ∧ qStar ≠ 0 ∧ ω₀ ≠ 0 ∧
      tDeriv 0 1 ≠ 0 ∧ beta0Deriv 1 ≠ 0 ∧
      eps * (nu + tDeriv 0 1) ≠ 0 ∧
      PowerSeries.constantCoeff alpha0Taylor = 2 * Real.pi * Complex.I * x₀ ∧
      PowerSeries.coeff 1 alpha0Taylor ≠ 0 ∧
      Polynomial.eval₂ (Polynomial.evalRingHom qStar) ω₀ F = 0 ∧
      Polynomial.eval₂ (Polynomial.evalRingHom qStar) ω₀ (Polynomial.derivative F) ≠ 0 ∧
      (∃! E : PowerSeries ℂ,
        PowerSeries.constantCoeff E = 1 ∧ ∀ n, 1 ≤ n → wkbAlphaCoeff nu eps tDeriv E n = 0) ∧
      (∃! deltaE : PowerSeries ℂ,
        PowerSeries.constantCoeff deltaE = 0 ∧
          alpha0Taylor.subst deltaE =
            PowerSeries.C (2 * Real.pi * Complex.I * x₀) +
              sign • transLogSeries beta0Deriv deltaE) ∧
      (∃! ω : PowerSeries ℂ,
        PowerSeries.constantCoeff ω = ω₀ ∧ evalBivarPolyPowerSeries F qStar ω = 0) := by
  let tDeriv : ℕ → ℕ → ℂ := fun _ _ ↦ 1 / 2
  let alpha0Taylor : PowerSeries ℂ :=
    PowerSeries.C (2 * Real.pi * Complex.I) + PowerSeries.X
  let beta0Deriv : ℕ → ℂ := fun _ ↦ 1
  let F : Polynomial (Polynomial ℂ) :=
    Polynomial.C (1 - Polynomial.X) + Polynomial.X ^ 2
  have ha0 : PowerSeries.constantCoeff alpha0Taylor = 2 * Real.pi * Complex.I * 1 := by
    simp [alpha0Taylor]
  have ha1 : PowerSeries.coeff 1 alpha0Taylor ≠ 0 := by
    simp [alpha0Taylor]
  have hF0 : Polynomial.eval₂ (Polynomial.evalRingHom (2 : ℂ)) 1 F = 0 := by
    simp [F]
    norm_num
  have hF1 : Polynomial.eval₂ (Polynomial.evalRingHom (2 : ℂ)) 1 (Polynomial.derivative F) ≠ 0 := by
    have hd : Polynomial.derivative F = Polynomial.C 2 * Polynomial.X := by
      dsimp [F]
      rw [Polynomial.derivative_add, Polynomial.derivative_C, zero_add, Polynomial.derivative_X_pow]
      norm_num
    rw [hd]
    simp
  exact ⟨1, 1, 1, 2, 1, -1, tDeriv, alpha0Taylor, beta0Deriv, F,
    one_ne_zero, one_ne_zero, one_ne_zero, by norm_num, one_ne_zero,
    by norm_num, one_ne_zero, by norm_num, ha0, ha1, hF0, hF1,
    wkbESeries_exists_unique 1 1 tDeriv (by norm_num),
    wkbTransEDelta_fixedPoint_and_recurrence ha0 ha1 beta0Deriv (-1),
    implicitPolyTaylorSeries_exists_unique F 2 1 hF0 hF1⟩

/-- Joint-hypothesis non-vacuity witness for the Section 5.1 logarithmic Stokes discontinuity
theorem (`tendsto_paperBorelLaplace_log_stokes`) and Appendix F Airy ray Borel-Laplace
differentiation formulas with nonzero `B_G`, `reg`, and `paperBorelLaplace B_G θ x = 1 ≠ 0`. -/
theorem witness_borel_log_stokes_and_airy :
    ∃ θ rStar ε₀ M_reg M_G σ : ℝ, ∃ U_reg U_G : Set ℂ, ∃ B_G reg : ℂ → ℂ, ∃ x u κ₀ : ℂ,
      0 < rStar ∧ 0 < ε₀ ∧ ε₀ < Real.pi / 2 ∧
      IsOpen U_reg ∧ DifferentiableOn ℂ reg U_reg ∧
      (∀ t : ℝ, 0 ≤ t → ∀ α ∈ Set.Icc (-(θ + ε₀)) (-(θ - ε₀)),
        (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I) ∈ U_reg) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ α ∈ Set.Icc (-(θ + ε₀)) (-(θ - ε₀)),
        ‖reg ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I))‖ ≤ M_reg * Real.exp (σ * t)) ∧
      IsOpen U_G ∧ DifferentiableOn ℂ B_G U_G ∧
      (∀ t : ℝ, 0 ≤ t → ∀ α ∈ Set.Icc (-(θ + ε₀)) (-(θ - ε₀)),
        (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I) -
          (rStar : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) ∈ U_G) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ α ∈ Set.Icc (-(θ + ε₀)) (-(θ - ε₀)),
        ‖B_G ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I) -
          (rStar : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))‖ ≤ M_G * Real.exp (σ * t)) ∧
      x ≠ 0 ∧ σ < (x * Complex.exp (-Complex.I * (θ : ℂ))).re ∧
      B_G 0 ≠ 0 ∧ reg 0 ≠ 0 ∧ paperBorelLaplace B_G θ x ≠ 0 ∧
      (let u₀ := Complex.exp (-Complex.I * (θ : ℂ))
       let ξStar := (rStar : ℂ) * u₀
       Filter.Tendsto (fun ε : ℝ ↦ paperBorelLaplace (logBorelModel u₀ ξStar B_G reg) (θ + ε) x -
           paperBorelLaplace (logBorelModel u₀ ξStar B_G reg) (θ - ε) x)
         (𝓝[>] (0 : ℝ)) (𝓝 (Complex.exp (-x * ξStar) * paperBorelLaplace B_G θ x))) ∧
      κ₀ ∈ Complex.slitPlane ∧ σ < (κ₀ ^ (3 / 2 : ℂ) * u).re ∧
      HasDerivAt (airyRayLaplace B_G u)
        (-(3 / 2 : ℂ) * κ₀ ^ (1 / 2 : ℂ) * airyRayLaplace (fun ξ ↦ ξ * B_G ξ) u κ₀) κ₀ := by
  have hpi : (1 / 4 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hint : ∫ t : ℝ in Set.Ioi 0, Complex.exp (-(t : ℂ)) = 1 := by
    have hclm := ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
      (integrableOn_exp_neg_Ioi 0)
    have hfun : (fun x : ℝ ↦ Complex.ofRealCLM (Real.exp (-x))) =
        fun x : ℝ ↦ Complex.exp (-(x : ℂ)) := by
      ext x
      simp [Complex.ofReal_exp, Complex.ofReal_neg]
    rw [hfun, integral_exp_neg_Ioi_zero] at hclm
    exact hclm.trans Complex.ofReal_one
  have hbl : paperBorelLaplace (fun _ : ℂ ↦ (1 : ℂ)) 0 1 = 1 := by
    rw [paperBorelLaplace_apply]
    have hzero : ∀ t : ℝ, Complex.exp (-1 * (t : ℂ) * Complex.exp (-Complex.I * (0 : ℝ))) * 1 =
        Complex.exp (-(t : ℂ)) := fun t ↦ by
      simp
    simp_rw [hzero, hint]
    simp
  have hstokes := (tendsto_paperBorelLaplace_log_stokes (θ := 0) (rStar := 1) (ε₀ := 1 / 4)
    (M_reg := 1) (M_G := 1) (σ := 0) (U_reg := Set.univ) (U_G := Set.univ)
    (B_G := fun _ ↦ 1) (reg := fun _ ↦ 1) (x := 1) zero_lt_one (by norm_num) hpi
    isOpen_univ (fun _ _ _ _ ↦ trivial) (differentiableOn_const _) (fun _ _ _ _ ↦ by simp)
    isOpen_univ (fun _ _ _ _ ↦ trivial) (differentiableOn_const _) (fun _ _ _ _ ↦ by simp)
    one_ne_zero (by simp)).1
  have hair := hasDerivAt_airyRayLaplace (B := fun _ ↦ 1) (u := 1) (κ₀ := 1) (M := 1) (σ := 0)
    (Or.inl zero_lt_one) (by fun_prop) (fun _ _ ↦ by simp) (by simp)
  exact ⟨0, 1, 1 / 4, 1, 1, 0, Set.univ, Set.univ, fun _ ↦ 1, fun _ ↦ 1, 1, 1, 1,
    zero_lt_one, by norm_num, hpi, isOpen_univ, differentiableOn_const _,
    fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ by simp,
    isOpen_univ, differentiableOn_const _,
    fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ by simp,
    one_ne_zero, by simp, one_ne_zero, one_ne_zero, by rw [hbl]; exact one_ne_zero, hstokes,
    Or.inl zero_lt_one, by simp, hair⟩

end

end Papers.arxiv_2606_12529
