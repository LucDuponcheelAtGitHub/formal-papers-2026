module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeff Murugan, Hendrik J. R. van Zyl, "A
   Schwinger-Keldysh Formulation of Semiclassical Operator Dynamics", arXiv:2602.02106 (v2),
   https://arxiv.org/abs/2602.02106. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2602_02106.SU11Algebra
public import Papers.arxiv_2602_02106.TightBinding

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The $\mathfrak{su}(1,1)$ Model and Perelomov Coherent-State Dynamics

Section 5.2 (*The $\mathfrak{su}(1,1)$ model*, `arXiv:2602.02106v2`, `main.tex:579-730`), building
on the algebra and $2 \times 2$ disentangling infrastructure in `SU11Algebra` (with the unitary
$D^+(k)$ evolution group, Hilbert-space Schrödinger ODE, and Perelomov coherent-state series
developed in `SU11Evolution`):
* **Discrete Series $D^+(k)$** (Eqs. (5.23), (5.27), `main.tex:592-685`):
  `su11Lanczos`, `su11DeformedAction`, `su11Amplitude`, `su11SpreadProb_eq`,
  `hasSum_su11SpreadProb`, `su11CoherentState`, `isTightBindingWavefunction_su11`.
* **SK Generating Functional & Cumulants** (Eq. (5.36), `main.tex:646-730`): `su11PhaseOp`,
  `su11SKGenFun_eq_closedForm`, `su11LogGenFun`, `neg_I_mul_deriv_su11LogGenFun_zero`,
  `krylovComplexity_su11Amplitude`, `krylovVariance_su11Amplitude`,
  `tendsto_su11KrylovComplexity_lateTime`.

Source discrepancies: None. All results are proved under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2602_02106
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix

/-! ## 3. Unitary Discrete Series $D^+(k)$ on the Krylov Chain -/

/-- Exact Lanczos hopping sequence `b₀ = 0`, `b_{n+1} = α √((n + 1)(n + 2k))` of $D^+(k)$. -/
@[nolint defsWithUnderscore]
noncomputable def su11Lanczos (k α : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else α * Real.sqrt ((n : ℝ) * ((n : ℝ) - 1 + 2 * k))
/-- Unfolding equation for `su11Lanczos`. -/
theorem su11Lanczos_def (k α : ℝ) (n : ℕ) : su11Lanczos k α n =
    if n = 0 then 0 else α * Real.sqrt ((n : ℝ) * ((n : ℝ) - 1 + 2 * k)) := by rfl
/-- Boundary condition `b₀ = 0` for `su11Lanczos`. -/
@[simp] theorem su11Lanczos_zero (k α : ℝ) : su11Lanczos k α 0 = 0 := by rfl
/-- Successor formula `b_{n+1} = α √((n + 1)(n + 2k))` for `su11Lanczos`. -/
@[simp] theorem su11Lanczos_succ (k α : ℝ) (n : ℕ) :
    su11Lanczos k α (n + 1) = α * Real.sqrt ((n + 1 : ℝ) * ((n : ℝ) + 2 * k)) := by
  simp only [su11Lanczos_def, Nat.add_one_ne_zero, ↓reduceIte]; congr 2; push_cast; ring
/-- Asymptotic linear growth `su11Lanczos k α n / n → α` as `n → ∞`. -/
theorem tendsto_su11Lanczos_div_atTop (k α : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ su11Lanczos k α n / (n : ℝ)) Filter.atTop (nhds α) := by
  refine (show Filter.Tendsto (fun n : ℕ ↦ α * Real.sqrt (1 + (2 * k - 1) / (n : ℝ)))
      Filter.atTop (nhds α) by simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).sqrt).const_mul α).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  have hm : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  rw [su11Lanczos_succ, show ((m : ℝ) + 1) * ((m : ℝ) + 2 * k) = ((m + 1 : ℕ) : ℝ) ^ 2 *
    (1 + (2 * k - 1) / ((m + 1 : ℕ) : ℝ)) by push_cast; field_simp [hm.ne']; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm.le]; field_simp [hm.ne']
/-- Diagonal Cartan action `(L₀ φ)_n = (n + k) φ_n` of $D^+(k)$ on Krylov sequences. -/
@[nolint defsWithUnderscore]
noncomputable def su11CartanAction (k : ℝ) (φ : ℕ → ℂ) (n : ℕ) : ℂ := (((n : ℝ) + k : ℝ) : ℂ) * φ n
/-- Coordinate evaluation of `su11CartanAction`. -/
@[simp] theorem su11CartanAction_apply (k : ℝ) (φ : ℕ → ℂ) (n : ℕ) :
    su11CartanAction k φ n = (((n : ℝ) + k : ℝ) : ℂ) * φ n := by rfl
/-- Raising ladder action `(L₊ φ)_n = √(n(n - 1 + 2k)) φ_{n-1}` (`0` at `n = 0`) on sequences. -/
@[nolint defsWithUnderscore]
noncomputable def su11RaiseAction (k : ℝ) (φ : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (Real.sqrt ((n : ℝ) * ((n : ℝ) - 1 + 2 * k)) : ℂ) * φ (n - 1)
/-- Unfolding equation for `su11RaiseAction`. -/
theorem su11RaiseAction_def (k : ℝ) (φ : ℕ → ℂ) (n : ℕ) : su11RaiseAction k φ n =
    if n = 0 then 0 else (Real.sqrt ((n : ℝ) * ((n : ℝ) - 1 + 2 * k)) : ℂ) * φ (n - 1) := by rfl
/-- Boundary evaluation `su11RaiseAction k φ 0 = 0`. -/
@[simp] theorem su11RaiseAction_zero (k : ℝ) (φ : ℕ → ℂ) : su11RaiseAction k φ 0 = 0 := by rfl
/-- Successor evaluation of `su11RaiseAction`. -/
@[simp] theorem su11RaiseAction_succ (k : ℝ) (φ : ℕ → ℂ) (n : ℕ) :
    su11RaiseAction k φ (n + 1) = (Real.sqrt ((n + 1 : ℝ) * ((n : ℝ) + 2 * k)) : ℂ) * φ n := by
  simp only [su11RaiseAction_def, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  congr 3; push_cast; ring
/-- Lowering ladder action `(L₋ φ)_n = √((n + 1)(n + 2k)) φ_{n+1}` on Krylov sequences. -/
@[nolint defsWithUnderscore]
noncomputable def su11LowerAction (k : ℝ) (φ : ℕ → ℂ) (n : ℕ) : ℂ :=
  (Real.sqrt ((n + 1 : ℝ) * ((n : ℝ) + 2 * k)) : ℂ) * φ (n + 1)
/-- Coordinate evaluation of `su11LowerAction`. -/
@[simp] theorem su11LowerAction_apply (k : ℝ) (φ : ℕ → ℂ) (n : ℕ) :
    su11LowerAction k φ n = (Real.sqrt ((n + 1 : ℝ) * ((n : ℝ) + 2 * k)) : ℂ) * φ (n + 1) := by rfl
/-- General Cartan-drifted Liouvillian action `ℒ_{α,β} = α(L₊ + L₋) + β L₀` on sequences. -/
@[nolint defsWithUnderscore]
noncomputable def su11DeformedAction (k α β : ℝ) (φ : ℕ → ℂ) (n : ℕ) : ℂ :=
  (α : ℂ) * (su11RaiseAction k φ n + su11LowerAction k φ n) + (β : ℂ) * su11CartanAction k φ n
/-- Coordinate evaluation of `su11DeformedAction`. -/
@[simp] theorem su11DeformedAction_apply (k α β : ℝ) (φ : ℕ → ℂ) (n : ℕ) :
    su11DeformedAction k α β φ n = (α : ℂ) * (su11RaiseAction k φ n + su11LowerAction k φ n) +
      (β : ℂ) * su11CartanAction k φ n := by rfl
/-- Explicit tridiagonal form `(ℒ_{α,β} φ)_n = (tightBindingAction b φ)_n + β (n + k) φ_n`. -/
theorem su11DeformedAction_eq (k α β : ℝ) (φ : ℕ → ℂ) (n : ℕ) : su11DeformedAction k α β φ n =
    tightBindingAction (su11Lanczos k α) φ n + (β : ℂ) * (((n : ℝ) + k : ℝ) : ℂ) * φ n := by
  rcases n with _ | m <;> simp [tightBindingAction_apply] <;> ring
/-- At zero Cartan drift (`β = 0`), `su11DeformedAction` reduces to `tightBindingAction`. -/
theorem su11DeformedAction_zero_drift (k α : ℝ) (φ : ℕ → ℂ) (n : ℕ) :
    su11DeformedAction k α 0 φ n = tightBindingAction (su11Lanczos k α) φ n := by
  rw [su11DeformedAction_eq]; simp
/-- Lowest-weight condition `L₋ |O₀⟩ = 0` on the seed Krylov basis state. -/
theorem su11LowerAction_krylovState_zero (k : ℝ) : su11LowerAction k (krylovState 0) = 0 := by
  ext n; simp
/-- Diagonal Cartan eigenvalue `L₀ |O_n⟩ = (n + k) |O_n⟩` on every Krylov basis state. -/
theorem su11CartanAction_krylovState (k : ℝ) (n : ℕ) : su11CartanAction k (krylovState n) =
    (((n : ℝ) + k : ℝ) : ℂ) • (krylovState n : ℕ → ℂ) := by
  ext m; by_cases h : m = n <;> simp [h]
/-- Raising ladder action `L₊ |O_n⟩ = √((n + 1)(n + 2k)) |O_{n+1}⟩` on Krylov basis states. -/
theorem su11RaiseAction_krylovState (k : ℝ) (n : ℕ) : su11RaiseAction k (krylovState n) =
    (Real.sqrt ((n + 1 : ℝ) * ((n : ℝ) + 2 * k)) : ℂ) • (krylovState (n + 1) : ℕ → ℂ) := by
  ext (_ | d); · simp
  by_cases h : d = n <;> simp [h]
/-- Lowering ladder action `L₋ |O_{n+1}⟩ = √((n + 1)(n + 2k)) |O_n⟩` on excited basis states. -/
theorem su11LowerAction_krylovState_succ (k : ℝ) (n : ℕ) : su11LowerAction k (krylovState (n + 1)) =
    (Real.sqrt ((n + 1 : ℝ) * ((n : ℝ) + 2 * k)) : ℂ) • (krylovState n : ℕ → ℂ) := by
  ext m; by_cases h : m = n <;> simp [h]
/-- Sequence-space commutator `[L₀, L₊] φ = L₊ φ`. -/
theorem su11Action_lie_cartan_raise (k : ℝ) (φ : ℕ → ℂ) (n : ℕ) :
    su11CartanAction k (su11RaiseAction k φ) n - su11RaiseAction k (su11CartanAction k φ) n =
      su11RaiseAction k φ n := by
  rcases n with _ | m; · simp
  simp only [su11CartanAction_apply, su11RaiseAction_succ]; push_cast; ring
/-- Sequence-space commutator `[L₀, L₋] φ = -L₋ φ`. -/
theorem su11Action_lie_cartan_lower (k : ℝ) (φ : ℕ → ℂ) (n : ℕ) :
    su11CartanAction k (su11LowerAction k φ) n - su11LowerAction k (su11CartanAction k φ) n =
      -su11LowerAction k φ n := by
  simp only [su11CartanAction_apply, su11LowerAction_apply]; push_cast; ring
/-- Sequence-space commutator `[L₊, L₋] φ = -2 L₀ φ` for `0 ≤ k`. -/
theorem su11Action_lie_raise_lower {k : ℝ} (hk : 0 ≤ k) (φ : ℕ → ℂ) (n : ℕ) :
    su11RaiseAction k (su11LowerAction k φ) n - su11LowerAction k (su11RaiseAction k φ) n =
      -(2 : ℂ) * su11CartanAction k φ n := by
  have hsq {x : ℝ} (hx : 0 ≤ x) : (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]
  cases n with
  | zero => simp only [su11RaiseAction_zero, su11LowerAction_apply, su11RaiseAction_succ,
      su11CartanAction_apply, Nat.cast_zero, zero_add, zero_sub]
            rw [← mul_assoc, hsq (by positivity)]; push_cast; ring
  | succ m => simp only [su11RaiseAction_succ, su11LowerAction_apply, su11CartanAction_apply]
              rw [← mul_assoc, ← mul_assoc, hsq (by positivity), hsq (by positivity)]
              push_cast; ring
private lemma ring_choose_eq_ascPochhammer_div (a : ℝ) (n : ℕ) :
    Ring.choose (a + (n : ℝ) - 1) n = (ascPochhammer ℝ n).eval a / (n.factorial : ℝ) := by
  rw [← Ring.multichoose_eq, eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    mul_comm, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]
private lemma ring_choose_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < Ring.choose (a + (n : ℝ) - 1) n :=
  ring_choose_eq_ascPochhammer_div a n ▸
    div_pos (ascPochhammer_pos n a ha) (Nat.cast_pos.mpr (Nat.factorial_pos n))
private lemma ring_choose_succ_eq (a : ℝ) (n : ℕ) :
    Ring.choose (a + ((n + 1 : ℕ) : ℝ) - 1) (n + 1) =
      Ring.choose (a + (n : ℝ) - 1) n * (a + (n : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
  have hfac : (n.factorial : ℝ) ≠ 0 := mod_cast Nat.factorial_ne_zero n
  rw [ring_choose_eq_ascPochhammer_div, ring_choose_eq_ascPochhammer_div, ascPochhammer_succ_eval,
    Nat.factorial_succ, Nat.cast_mul]; field_simp [hfac, (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
private lemma ring_choose_absorb (a : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * Ring.choose (a + ((n + 1 : ℕ) : ℝ) - 1) (n + 1) =
      a * Ring.choose ((a + 1) + (n : ℝ) - 1) n := by
  have hfac : (n.factorial : ℝ) ≠ 0 := mod_cast Nat.factorial_ne_zero n
  rw [ring_choose_eq_ascPochhammer_div, ring_choose_eq_ascPochhammer_div,
    show (ascPochhammer ℝ (n + 1)).eval a = a * (ascPochhammer ℝ n).eval (a + 1) by
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one], Nat.factorial_succ,
    Nat.cast_mul]; field_simp [hfac, (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
private lemma tanh_sq_lt_one (x : ℝ) : Real.tanh x ^ 2 < 1 := by
  nlinarith [Real.neg_one_lt_tanh x, Real.tanh_lt_one x]
private lemma inv_cosh_rpow_four_mul (k x : ℝ) :
    (Real.cosh x ^ (4 * k))⁻¹ = (1 - Real.tanh x ^ 2) ^ (2 * k) := by
  rw [Real.one_sub_tanh_sq, Real.div_rpow zero_le_one (sq_nonneg _), Real.one_rpow,
    ← Real.rpow_natCast (Real.cosh x) 2, ← Real.rpow_mul (Real.cosh_pos x).le,
    show ((2 : ℕ) : ℝ) * (2 * k) = 4 * k by push_cast; ring, one_div]
private lemma tanh_sq_div_one_sub (x : ℝ) :
    Real.tanh x ^ 2 / (1 - Real.tanh x ^ 2) = Real.sinh x ^ 2 := by
  rw [Real.one_sub_tanh_sq, Real.tanh_eq_sinh_div_cosh, div_pow]; field_simp [(Real.cosh_pos x).ne']
/-- Exact Krylov-basis wave amplitudes of the $D^+(k)$ model. -/
@[nolint defsWithUnderscore]
noncomputable def su11Amplitude (k α t : ℝ) (n : ℕ) : ℂ :=
  ((Real.cosh (α * t) ^ (-2 * k) : ℝ) : ℂ) * (-Complex.I * (Real.tanh (α * t) : ℂ)) ^ n *
    (Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) : ℂ)
/-- Coordinate evaluation of `su11Amplitude`. -/
@[simp] theorem su11Amplitude_apply (k α t : ℝ) (n : ℕ) : su11Amplitude k α t n =
    ((Real.cosh (α * t) ^ (-2 * k) : ℝ) : ℂ) * (-Complex.I * (Real.tanh (α * t) : ℂ)) ^ n *
      (Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) : ℂ) := by rfl
/-- Initial condition `φ_n(0) = δ_{n,0}` matching `krylovState 0`. -/
theorem su11Amplitude_zero_time (k α : ℝ) (n : ℕ) : su11Amplitude k α 0 n = krylovState 0 n := by
  rcases n with _ | m <;> simp
/-- Perelomov coherent-state amplitude `(1 - |τ|²)^k τ^n √(choose(2k + n - 1, n))`. -/
theorem su11Amplitude_eq_perelomov (k α t : ℝ) (n : ℕ) :
    let τ : ℂ := -Complex.I * (Real.tanh (α * t) : ℂ)
    su11Amplitude k α t n = (((1 - ‖τ‖ ^ 2) ^ k : ℝ) : ℂ) * τ ^ n *
      (Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) : ℂ) := by
  intro τ; rw [su11Amplitude_apply]; congr 3
  rw [show ‖τ‖ ^ 2 = Real.tanh (α * t) ^ 2 by dsimp [τ]; rw [norm_mul, norm_neg, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs], Real.one_sub_tanh_sq,
    Real.div_rpow zero_le_one (sq_nonneg _), Real.one_rpow, ← Real.rpow_natCast (Real.cosh _) 2,
    ← Real.rpow_mul (Real.cosh_pos _).le, one_div, ← Real.rpow_neg (Real.cosh_pos _).le]
  congr 1; push_cast; ring
private lemma norm_su11Amplitude_sq (k α t : ℝ) (n : ℕ) : ‖su11Amplitude k α t n‖ ^ 2 =
    Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) ^ 2 * (Real.tanh (α * t) ^ 2) ^ n /
      Real.cosh (α * t) ^ (4 * k) := by
  have hc := Real.cosh_pos (α * t)
  rw [su11Amplitude_apply, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hc.le _), Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow,
    ← Real.rpow_natCast (Real.cosh (α * t) ^ (-2 * k)) 2, ← Real.rpow_mul hc.le,
    show -2 * k * ((2 : ℕ) : ℝ) = -(4 * k) by push_cast; ring, Real.rpow_neg hc.le, ← pow_mul,
    mul_comm n 2, pow_mul, sq_abs, div_eq_mul_inv]; ring
/-- Negative-binomial spread probability distribution of `su11Amplitude` for `0 < k`. -/
theorem su11SpreadProb_eq {k : ℝ} (hk : 0 < k) (α t : ℝ) (n : ℕ) :
    spreadProb (su11Amplitude k α t) n = Ring.choose (2 * k + (n : ℝ) - 1) n *
      Real.tanh (α * t) ^ (2 * n) / Real.cosh (α * t) ^ (4 * k) := by
  rw [spreadProb_apply, norm_su11Amplitude_sq,
    Real.sq_sqrt (ring_choose_pos (by positivity) n).le, ← pow_mul]
/-- Specialization of `su11SpreadProb_eq` to natural-number binomials when `2k = m` (`m ≥ 1`). -/
theorem su11SpreadProb_eq_natChoose {k : ℝ} {m : ℕ} (hm : 1 ≤ m) (hkm : 2 * k = (m : ℝ))
    (α t : ℝ) (n : ℕ) : spreadProb (su11Amplitude k α t) n =
      ((n + m - 1).choose n : ℝ) * Real.tanh (α * t) ^ (2 * n) / Real.cosh (α * t) ^ (4 * k) := by
  have hk : 0 < k := by linarith [show (0 : ℝ) < (m : ℝ) from Nat.cast_pos.mpr (by omega)]
  rw [su11SpreadProb_eq hk, show 2 * k + (n : ℝ) - 1 = ((n + m - 1 : ℕ) : ℝ) by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; linarith, Ring.choose_natCast]
private lemma hasSum_binomial_rpow (a : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun n : ℕ ↦ Ring.choose (a + (n : ℝ) - 1) n * u ^ n) (1 / (1 - u) ^ a) := by
  simpa [FormalMultilinearSeries.ofScalars, zero_add] using
    (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum (by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right,
        Real.norm_eq_abs, abs_of_nonneg hu0]; exact hu1)
/-- Exact normalization `∑_{n ≥ 0} P(n, t) = 1` of the $\mathfrak{su}(1,1)$ spread probabilities. -/
theorem hasSum_su11SpreadProb {k : ℝ} (hk : 0 < k) (α t : ℝ) :
    HasSum (spreadProb (su11Amplitude k α t)) 1 := by
  have hbin := (hasSum_binomial_rpow (2 * k) (sq_nonneg (Real.tanh (α * t)))
    (tanh_sq_lt_one (α * t))).mul_right (Real.cosh (α * t) ^ (4 * k))⁻¹
  rw [← inv_cosh_rpow_four_mul k (α * t), one_div, inv_inv,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos (Real.cosh_pos (α * t)) (4 * k)).ne'] at hbin
  exact hbin.congr_fun fun n ↦ by rw [su11SpreadProb_eq hk, pow_mul, div_eq_mul_inv]
/-- Total probability `∑' n, spreadProb (su11Amplitude k α t) n = 1` for `0 < k`. -/
theorem tsum_su11SpreadProb {k : ℝ} (hk : 0 < k) (α t : ℝ) :
    ∑' n, spreadProb (su11Amplitude k α t) n = 1 := (hasSum_su11SpreadProb hk α t).tsum_eq
/-- Square-summability `su11Amplitude k α t ∈ ℓ²(ℕ, ℂ)` of the Krylov wave amplitudes. -/
theorem su11Amplitude_memℓp (k α t : ℝ) : Memℓp (su11Amplitude k α t) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]; let u : ℝ := Real.tanh (α * t) ^ 2
  let p := FormalMultilinearSeries.ofScalars ℝ (fun m ↦ Ring.choose (2 * k + (m : ℝ) - 1) m)
  have hy : u ∈ Metric.eball (0 : ℝ) p.radius := Metric.eball_subset_eball
    (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (2 * k)).r_le (by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact tanh_sq_lt_one (α * t))
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    ((p.summable_norm_apply hy).mul_right (Real.cosh (α * t) ^ (4 * k))⁻¹)
  have hu_nn : 0 ≤ u ^ n := pow_nonneg (sq_nonneg _) n
  have hsqrt_le : Real.sqrt (Ring.choose (2 * k + (n : ℝ) - 1) n) ^ 2 ≤
      |Ring.choose (2 * k + (n : ℝ) - 1) n| := by
    rcases le_or_gt 0 (Ring.choose (2 * k + (n : ℝ) - 1) n) with h0 | hneg
    · rw [Real.sq_sqrt h0, abs_of_nonneg h0]
    · simp [Real.sqrt_eq_zero_of_nonpos hneg.le]
  have hp_eq : ‖p n (fun _ ↦ u)‖ = |Ring.choose (2 * k + (n : ℝ) - 1) n| * u ^ n := by
    rw [show p n (fun _ ↦ u) = Ring.choose (2 * k + (n : ℝ) - 1) n * u ^ n by
      simp [p, FormalMultilinearSeries.ofScalars], Real.norm_eq_abs, abs_mul, abs_of_nonneg hu_nn]
  change ‖su11Amplitude k α t n‖ ^ 2 ≤ ‖p n (fun _ ↦ u)‖ * (Real.cosh (α * t) ^ (4 * k))⁻¹
  rw [norm_su11Amplitude_sq, div_eq_mul_inv, hp_eq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt_le hu_nn)
    (inv_nonneg.mpr (Real.rpow_nonneg (Real.cosh_pos (α * t)).le _))
/-- Perelomov coherent state `|τ⟩ = (1 - |τ|²)^k exp(τ L₊) |O₀⟩` in `KrylovChain`. -/
@[nolint defsWithUnderscore]
noncomputable def su11CoherentState (k α t : ℝ) : KrylovChain :=
  ⟨su11Amplitude k α t, su11Amplitude_memℓp k α t⟩
/-- Unfolding equation for `su11CoherentState`. -/
theorem su11CoherentState_def (k α t : ℝ) :
    su11CoherentState k α t = ⟨su11Amplitude k α t, su11Amplitude_memℓp k α t⟩ := by rfl
/-- Coordinate evaluation of `su11CoherentState`. -/
@[simp] theorem su11CoherentState_apply (k α t : ℝ) (n : ℕ) :
    su11CoherentState k α t n = su11Amplitude k α t n := by rfl
/-- At `t = 0`, `su11CoherentState` coincides with the seed state `krylovState 0`. -/
theorem su11CoherentState_zero (k α : ℝ) : su11CoherentState k α 0 = krylovState 0 :=
  lp.ext <| funext <| su11Amplitude_zero_time k α
/-- For `0 < k`, `su11CoherentState k α t` has unit norm in `KrylovChain`. -/
theorem norm_su11CoherentState {k : ℝ} (hk : 0 < k) (α t : ℝ) : ‖su11CoherentState k α t‖ = 1 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < 2) (su11CoherentState k α t)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, su11CoherentState_apply, ← spreadProb_apply] at h
  have hsq : ‖su11CoherentState k α t‖ ^ 2 = 1 := h.trans (tsum_su11SpreadProb hk α t)
  nlinarith [norm_nonneg (su11CoherentState k α t)]
/-- Exact tight-binding Schrödinger evolution of `su11Amplitude k α` for `0 < k`. -/
theorem isTightBindingWavefunction_su11 {k : ℝ} (hk : 0 < k) (α : ℝ) :
    IsTightBindingWavefunction (su11Lanczos k α) (su11Amplitude k α) := by
  rw [isTightBindingWavefunction_iff]; intro t n
  let C : ℕ → ℝ := fun m ↦ Real.sqrt (Ring.choose (2 * k + (m : ℝ) - 1) m)
  let F : ℕ → ℝ → ℝ := fun m s ↦ Real.sinh (α * s) ^ m * Real.cosh (α * s) ^ (-(2 * k + (m : ℝ)))
  have hCF (s : ℝ) (m : ℕ) :
      su11Amplitude k α s m = ((C m : ℂ) * (-Complex.I) ^ m) * (F m s : ℂ) := by
    have hc := Real.cosh_pos (α * s)
    have hcast := congrArg (Complex.ofReal : ℝ → ℂ) (show Real.cosh (α * s) ^ (-2 * k) *
        Real.tanh (α * s) ^ m = F m s by dsimp [F]; rw [Real.tanh_eq_sinh_div_cosh, div_pow,
          div_eq_mul_inv, ← Real.rpow_natCast (Real.cosh _) m, ← Real.rpow_neg hc.le,
          mul_left_comm (Real.cosh (α * s) ^ (-2 * k)), ← Real.rpow_add hc]; congr 2; ring)
    rw [su11Amplitude_apply, show (Real.sqrt (Ring.choose (2 * k + (m : ℝ) - 1) m) : ℂ) = C m from
      rfl, mul_pow (-Complex.I) (Real.tanh (α * s) : ℂ) m, ← Complex.ofReal_pow]
    push_cast [-Complex.ofReal_tanh] at hcast ⊢; linear_combination ((-Complex.I) ^ m * C m) * hcast
  have hC_succ (d : ℕ) : ((d + 1 : ℕ) : ℝ) * C (d + 1) = su11Lanczos k 1 (d + 1) * C d ∧
      (2 * k + (d : ℝ)) * C d = su11Lanczos k 1 (d + 1) * C (d + 1) := by
    have hd : 0 < ((d + 1 : ℕ) : ℝ) := by positivity
    have hkd : 0 < 2 * k + (d : ℝ) := by positivity
    have hcd : 0 ≤ Ring.choose (2 * k + (d : ℝ) - 1) d := (ring_choose_pos (by positivity) d).le
    have hstep : C (d + 1) = C d * Real.sqrt (2 * k + (d : ℝ)) / Real.sqrt ((d + 1 : ℕ) : ℝ) := by
      dsimp [C]; rw [ring_choose_succ_eq (2 * k) d, Real.sqrt_div (mul_nonneg hcd hkd.le),
        Real.sqrt_mul hcd]
    have hprod : su11Lanczos k 1 (d + 1) =
        Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.sqrt (2 * k + (d : ℝ)) := by
      rw [su11Lanczos_succ, one_mul, ← Real.sqrt_mul hd.le]; congr 1; push_cast; ring
    have hs0 : Real.sqrt ((d + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    exact ⟨by rw [hstep, hprod]; field_simp [hs0]; rw [Real.sq_sqrt hd.le]; ring,
      by rw [hstep, hprod]; field_simp [hs0]; rw [Real.sq_sqrt hkd.le]; ring⟩
  have hlin : HasDerivAt (fun s : ℝ ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
  have hc_pos := Real.cosh_pos (α * t)
  have hF_deriv : HasDerivAt (F n)
      (α * ((n : ℝ) * F (n - 1) t - (2 * k + (n : ℝ)) * F (n + 1) t)) t := by
    refine (((Real.hasDerivAt_sinh (α * t)).comp t hlin |>.fun_pow n).mul
      (((Real.hasDerivAt_cosh (α * t)).comp t hlin).rpow_const (Or.inl hc_pos.ne'))).congr_deriv ?_
    have hc1 : (n : ℝ) * (Real.cosh (α * t) * Real.cosh (α * t) ^ (-(2 * k + (n : ℝ)))) =
        (n : ℝ) * Real.cosh (α * t) ^ (-(2 * k + ((n - 1 : ℕ) : ℝ))) := by
      rcases n with _ | d; · simp
      congr 1; have h1 := Real.rpow_add hc_pos 1 (-(2 * k + ((d + 1 : ℕ) : ℝ)))
      rw [Real.rpow_one] at h1; exact h1.symm.trans (by congr 1; push_cast; ring)
    dsimp [F]; rw [pow_succ, show Real.cosh (α * t) ^ (-(2 * k + (n : ℝ)) - 1) =
      Real.cosh (α * t) ^ (-(2 * k + ((n + 1 : ℕ) : ℝ))) by congr 1; push_cast; ring]
    linear_combination α * Real.sinh (α * t) ^ (n - 1) * hc1
  rw [show (fun s ↦ su11Amplitude k α s n) = fun s ↦ ((C n : ℂ) * (-Complex.I) ^ n) * (F n s : ℂ)
    from funext fun s ↦ hCF s n]
  refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hF_deriv).const_mul
    ((C n : ℂ) * (-Complex.I) ^ n)).congr_deriv ?_
  have hCn_up := congrArg (Complex.ofReal : ℝ → ℂ) (hC_succ n).2
  have hCn_dn : (((n : ℝ) * C n : ℝ) : ℂ) = (su11Lanczos k 1 n : ℂ) * (C (n - 1) : ℂ) := by
    rcases n with _ | d; · simp
    simpa [Nat.add_sub_cancel] using congrArg (Complex.ofReal : ℝ → ℂ) (hC_succ d).1
  have hb_scale (r : ℕ) : (su11Lanczos k α r : ℂ) = α * su11Lanczos k 1 r := by cases r <;> simp
  have hI_up : (-Complex.I) * (-Complex.I) ^ (n + 1) = -((-Complex.I) ^ n) := by
    rw [pow_succ' (-Complex.I) n, ← mul_assoc]; simp
  have hI_dn : (su11Lanczos k 1 n : ℂ) * ((-Complex.I) * (-Complex.I) ^ (n - 1)) =
      (su11Lanczos k 1 n : ℂ) * (-Complex.I) ^ n := by rcases n with _ | d <;> simp [pow_succ']
  rw [tightBindingAction_apply, hb_scale (n + 1), hb_scale n, hCF t (n + 1), hCF t (n - 1)]
  simp only [Complex.ofRealCLM_apply]; push_cast at hCn_up hCn_dn ⊢
  linear_combination (α : ℂ) * (-Complex.I) ^ n * (F (n - 1) t : ℂ) * hCn_dn -
    (α : ℂ) * (-Complex.I) ^ n * (F (n + 1) t : ℂ) * hCn_up -
    (α : ℂ) * (su11Lanczos k 1 (n + 1) : ℂ) * (C (n + 1) : ℂ) * (F (n + 1) t : ℂ) * hI_up -
    (α : ℂ) * (C (n - 1) : ℂ) * (F (n - 1) t : ℂ) * hI_dn

/-! ## 4. Schwinger--Keldysh Generating Functional, Cumulants, and Late-Time Growth -/

private lemma norm_exp_I_mul_real_nat (θ : ℝ) (n : ℕ) :
    ‖Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ))‖ = 1 := by
  rw [show Complex.I * (θ : ℂ) * (n : ℂ) = (((θ * n : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (θ * n)
private lemma su11Phase_memℓp (θ : ℝ) (ψ : KrylovChain) :
    Memℓp (fun n : ℕ ↦ Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ)) * ψ n) 2 :=
  (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr <|
    ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp ψ)).congr fun n ↦ by
      rw [norm_mul, norm_exp_I_mul_real_nat, one_mul]
private noncomputable def su11PhaseFun (θ : ℝ) (ψ : KrylovChain) : KrylovChain :=
  ⟨fun n ↦ Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ)) * ψ n, su11Phase_memℓp θ ψ⟩
private lemma su11PhaseFun_comp (θ₁ θ₂ : ℝ) (ψ : KrylovChain) :
    su11PhaseFun θ₁ (su11PhaseFun θ₂ ψ) = su11PhaseFun (θ₁ + θ₂) ψ :=
  lp.ext <| funext fun n ↦ by
    simp only [su11PhaseFun, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
/-- Unitary Krylov-position phase operator `exp(i θ n̂)` on `KrylovChain`. -/
@[nolint defsWithUnderscore]
noncomputable def su11PhaseOp (θ : ℝ) : KrylovChain ≃ₗᵢ[ℂ] KrylovChain where
  toFun := su11PhaseFun θ
  map_add' ψ₁ ψ₂ := lp.ext <| funext fun n ↦ mul_add _ _ _
  map_smul' c ψ := lp.ext <| funext fun n ↦ by simp [su11PhaseFun, mul_left_comm]
  invFun := su11PhaseFun (-θ)
  left_inv ψ := by rw [su11PhaseFun_comp, neg_add_cancel]; ext n; simp [su11PhaseFun]
  right_inv ψ := by rw [su11PhaseFun_comp, add_neg_cancel]; ext n; simp [su11PhaseFun]
  norm_map' ψ := by
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < 2) (su11PhaseFun θ ψ)
    have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < 2) ψ
    have hsq : ‖su11PhaseFun θ ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simpa [ENNReal.toReal_ofNat] using h1.trans ((tsum_congr fun n ↦ by
        dsimp [su11PhaseFun]; rw [norm_mul, norm_exp_I_mul_real_nat, one_mul]).trans h2.symm)
    change ‖su11PhaseFun θ ψ‖ = ‖ψ‖; nlinarith [norm_nonneg (su11PhaseFun θ ψ), norm_nonneg ψ]
/-- Coordinate evaluation of `su11PhaseOp`. -/
@[simp] theorem su11PhaseOp_apply (θ : ℝ) (ψ : KrylovChain) (n : ℕ) :
    su11PhaseOp θ ψ n = Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ)) * ψ n := by rfl
/-- Inverse of `su11PhaseOp θ` is `su11PhaseOp (-θ)`. -/
@[simp] theorem su11PhaseOp_symm (θ : ℝ) : (su11PhaseOp θ).symm = su11PhaseOp (-θ) := by ext; rfl
/-- Group law `su11PhaseOp θ₁ (su11PhaseOp θ₂ ψ) = su11PhaseOp (θ₁ + θ₂) ψ`. -/
theorem su11PhaseOp_comp_apply (θ₁ θ₂ : ℝ) (ψ : KrylovChain) :
    su11PhaseOp θ₁ (su11PhaseOp θ₂ ψ) = su11PhaseOp (θ₁ + θ₂) ψ := su11PhaseFun_comp θ₁ θ₂ ψ
/-- Symmetric final-time Schwinger--Keldysh counting functional on `KrylovChain`. -/
@[nolint defsWithUnderscore]
noncomputable def su11SKGenFun (k α t χ : ℝ) : ℂ :=
  ⟪su11PhaseOp (-χ / 2) (su11CoherentState k α t), su11PhaseOp (χ / 2) (su11CoherentState k α t)⟫_ℂ
/-- Unfolding equation for `su11SKGenFun`. -/
theorem su11SKGenFun_def (k α t χ : ℝ) : su11SKGenFun k α t χ =
    ⟪su11PhaseOp (-χ / 2) (su11CoherentState k α t),
      su11PhaseOp (χ / 2) (su11CoherentState k α t)⟫_ℂ := by rfl
/-- Coherent-state expectation representation `Z(χ) = ⟨τ | exp(i χ (L₀ - k)) | τ⟩`. -/
theorem su11SKGenFun_eq_inner_phaseOp (k α t χ : ℝ) : su11SKGenFun k α t χ =
    ⟪su11CoherentState k α t, su11PhaseOp χ (su11CoherentState k α t)⟫_ℂ := by
  rw [su11SKGenFun_def, show -χ / 2 = -(χ / 2) by ring, ← su11PhaseOp_symm,
    ← (su11PhaseOp (χ / 2)).inner_map_map, (su11PhaseOp (χ / 2)).apply_symm_apply,
    su11PhaseOp_comp_apply, add_halves]
/-- Characteristic-series expansion `Z(χ) = ∑_{n ≥ 0} P(n, t) exp(i χ n)` of `su11SKGenFun`. -/
theorem su11SKGenFun_eq_tsum (k α t χ : ℝ) : su11SKGenFun k α t χ =
    ∑' n : ℕ, (spreadProb (su11Amplitude k α t) n : ℂ) *
      Complex.exp (Complex.I * (χ : ℂ) * (n : ℂ)) := by
  rw [su11SKGenFun_eq_inner_phaseOp, lp.inner_eq_tsum]; exact tsum_congr fun n ↦ by
    rw [RCLike.inner_apply, su11PhaseOp_apply, su11CoherentState_apply, spreadProb_apply, mul_assoc,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
private lemma norm_exp_mul_tanh_sq_lt_one (α t χ : ℝ) :
    ‖Complex.exp (Complex.I * (χ : ℂ)) * ((Real.tanh (α * t) ^ 2 : ℝ) : ℂ)‖ < 1 := by
  rw [norm_mul, mul_comm Complex.I (χ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; exact tanh_sq_lt_one (α * t)
/-- For all `α, t, χ : ℝ`, `1 - exp(i χ) tanh²(α t)` lies in `Complex.slitPlane`. -/
theorem one_sub_exp_mul_tanh_sq_mem_slitPlane (α t χ : ℝ) :
    1 - Complex.exp (Complex.I * (χ : ℂ)) * (Real.tanh (α * t) ^ 2 : ℂ) ∈ Complex.slitPlane := by
  rw [sub_eq_add_neg]; refine Complex.mem_slitPlane_of_norm_lt_one ?_
  simpa [Complex.ofReal_pow] using norm_exp_mul_tanh_sq_lt_one α t χ
/-- Closed-form Schwinger--Keldysh generating functional for `0 < k`. -/
theorem su11SKGenFun_eq_closedForm {k : ℝ} (hk : 0 < k) (α t χ : ℝ) : su11SKGenFun k α t χ =
    ((1 - (Real.tanh (α * t) ^ 2 : ℂ)) /
      (1 - Complex.exp (Complex.I * (χ : ℂ)) * (Real.tanh (α * t) ^ 2 : ℂ))) ^ (2 * k : ℂ) := by
  set u : ℝ := Real.tanh (α * t) ^ 2; set z : ℂ := Complex.exp (Complex.I * (χ : ℂ)) * (u : ℂ)
  have hz_mem : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]
    exact norm_exp_mul_tanh_sq_lt_one α t χ
  have h1u_pos : 0 < 1 - u := sub_pos.mpr (tanh_sq_lt_one (α * t))
  have hbin := ((Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero
    ((2 * k : ℝ) : ℂ)).hasSum hz_mem).mul_right (((1 - u) ^ (2 * k) : ℝ) : ℂ)
  rw [zero_add, TauCeti.one_div_cpow_mul_ofReal_rpow (Complex.slitPlane_arg_ne_pi (by
    simpa [z, u, Complex.ofReal_pow] using one_sub_exp_mul_tanh_sq_mem_slitPlane α t χ))
    h1u_pos.le (2 * k)] at hbin
  rw [su11SKGenFun_eq_tsum, show ((1 - (Real.tanh (α * t) ^ 2 : ℂ)) /
      (1 - Complex.exp (Complex.I * (χ : ℂ)) * (Real.tanh (α * t) ^ 2 : ℂ))) ^ (2 * k : ℂ) =
      (((1 - u : ℝ) : ℂ) / (1 - z)) ^ ((2 * k : ℝ) : ℂ) by simp [z, u], ← hbin.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hterm : (FormalMultilinearSeries.ofScalars ℂ
      (fun m ↦ Ring.choose (((2 * k : ℝ) : ℂ) + (m : ℂ) - 1) m)) n (fun _ ↦ z) =
      ((Ring.choose (2 * k + (n : ℝ) - 1) n : ℝ) : ℂ) * z ^ n := by
    simp only [FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
      smul_eq_mul]; congr 1; rw [Complex.ofReal_choose]; congr 1; push_cast; ring
  have hzn : z ^ n = Complex.exp (Complex.I * (χ : ℂ) * (n : ℂ)) *
      ((Real.tanh (α * t) ^ (2 * n) : ℝ) : ℂ) := by
    dsimp [z, u]; rw [mul_pow, ← Complex.exp_nat_mul,
      show (n : ℂ) * (Complex.I * (χ : ℂ)) = Complex.I * (χ : ℂ) * (n : ℂ) by ring,
      ← Complex.ofReal_pow, ← pow_mul]
  rw [hterm, su11SpreadProb_eq hk, div_eq_mul_inv, inv_cosh_rpow_four_mul k (α * t), hzn]
  push_cast; ring
/-- Cumulant-generating function `2k [ln(1 - tanh²(α t)) - ln(1 - exp(i χ) tanh²(α t))]`. -/
@[nolint defsWithUnderscore]
noncomputable def su11LogGenFun (k α t χ : ℝ) : ℂ :=
  (2 * k : ℂ) * (Complex.log (1 - (Real.tanh (α * t) ^ 2 : ℂ)) -
    Complex.log (1 - Complex.exp (Complex.I * (χ : ℂ)) * (Real.tanh (α * t) ^ 2 : ℂ)))
/-- Unfolding equation for `su11LogGenFun`. -/
theorem su11LogGenFun_def (k α t χ : ℝ) : su11LogGenFun k α t χ =
    (2 * k : ℂ) * (Complex.log (1 - (Real.tanh (α * t) ^ 2 : ℂ)) -
      Complex.log (1 - Complex.exp (Complex.I * (χ : ℂ)) * (Real.tanh (α * t) ^ 2 : ℂ))) := by rfl
/-- Exponentiating `su11LogGenFun` recovers `su11SKGenFun` for all `α, t, χ : ℝ` when `0 < k`. -/
theorem exp_su11LogGenFun {k : ℝ} (hk : 0 < k) (α t χ : ℝ) :
    Complex.exp (su11LogGenFun k α t χ) = su11SKGenFun k α t χ := by
  set u : ℝ := Real.tanh (α * t) ^ 2; set w : ℂ := 1 - Complex.exp (Complex.I * (χ : ℂ)) * (u : ℂ)
  have hw_slit : w ∈ Complex.slitPlane := by
    simpa [w, u, Complex.ofReal_pow] using one_sub_exp_mul_tanh_sq_mem_slitPlane α t χ
  have h1u_pos : 0 < 1 - u := sub_pos.mpr (tanh_sq_lt_one (α * t))
  rw [su11LogGenFun_def, su11SKGenFun_eq_closedForm hk,
    show (1 : ℂ) - (Real.tanh (α * t) ^ 2 : ℂ) = ((1 - u : ℝ) : ℂ) by simp [u],
    show (1 : ℂ) - Complex.exp (Complex.I * (χ : ℂ)) * (Real.tanh (α * t) ^ 2 : ℂ) = w by
      simp [w, u], mul_sub, Complex.exp_sub,
    mul_comm (2 * (k : ℂ)), ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h1u_pos.ne'),
    mul_comm (2 * (k : ℂ)), ← Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hw_slit),
    show (2 : ℂ) * (k : ℂ) = ((2 * k : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow h1u_pos.le, div_eq_inv_mul, ← one_div]
  exact TauCeti.one_div_cpow_mul_ofReal_rpow (Complex.slitPlane_arg_ne_pi hw_slit)
    h1u_pos.le (2 * k)
/-- Exact first `χ`-derivative of `su11LogGenFun` for all `χ : ℝ`. -/
theorem hasDerivAt_su11LogGenFun (k α t χ : ℝ) :
    HasDerivAt (su11LogGenFun k α t) ((2 * k : ℂ) * Complex.I *
      ((Complex.exp (Complex.I * (χ : ℂ)) * (Real.tanh (α * t) ^ 2 : ℂ)) /
        (1 - Complex.exp (Complex.I * (χ : ℂ)) * (Real.tanh (α * t) ^ 2 : ℂ)))) χ := by
  set u : ℂ := (Real.tanh (α * t) ^ 2 : ℂ)
  have hI : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I χ := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := χ)).const_mul Complex.I
  have hlog := (Complex.hasDerivAt_log (one_sub_exp_mul_tanh_sq_mem_slitPlane α t χ)).comp χ
    ((hI.cexp.mul_const u).const_sub (1 : ℂ))
  rw [show su11LogGenFun k α t = fun s : ℝ ↦
      (2 * k : ℂ) * (Complex.log (1 - u) - Complex.log (1 - Complex.exp (Complex.I * (s : ℂ)) * u))
    from funext (su11LogGenFun_def k α t)]
  exact (hlog.const_sub (Complex.log (1 - u)) |>.const_mul (2 * k : ℂ)).congr_deriv
    (by simp only [div_eq_mul_inv]; ring)
/-- First cumulant `(-i) ∂_χ ln Z(χ)|_{χ=0} = 2k sinh²(α t)`. -/
theorem neg_I_mul_deriv_su11LogGenFun_zero (k α t : ℝ) :
    (-Complex.I) * deriv (su11LogGenFun k α t) 0 = ((2 * k * Real.sinh (α * t) ^ 2 : ℝ) : ℂ) := by
  rw [(hasDerivAt_su11LogGenFun k α t 0).deriv]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  have hcancel : (-Complex.I) * ((2 * (k : ℂ)) * Complex.I *
      ((Real.tanh (α * t) ^ 2 : ℂ) / (1 - (Real.tanh (α * t) ^ 2 : ℂ)))) =
      (2 * (k : ℂ)) * ((Real.tanh (α * t) ^ 2 : ℂ) / (1 - (Real.tanh (α * t) ^ 2 : ℂ))) := by
    ring_nf; simp [Complex.I_sq]
  have hdiv : (Real.tanh (α * t) ^ 2 : ℂ) / (1 - (Real.tanh (α * t) ^ 2 : ℂ)) =
      ((Real.sinh (α * t) ^ 2 : ℝ) : ℂ) := by exact_mod_cast tanh_sq_div_one_sub (α * t)
  rw [hcancel, hdiv]; push_cast [-Complex.ofReal_sinh]; ring
/-- Second cumulant `-∂²_χ ln Z(χ)|_{χ=0} = 2k sinh²(α t) cosh²(α t)`. -/
theorem neg_iteratedDeriv_two_su11LogGenFun_zero (k α t : ℝ) :
    -iteratedDeriv 2 (su11LogGenFun k α t) 0 =
      ((2 * k * Real.sinh (α * t) ^ 2 * Real.cosh (α * t) ^ 2 : ℝ) : ℂ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]; set u : ℂ := (Real.tanh (α * t) ^ 2 : ℂ)
  have hI : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I 0 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I
  have hN := hI.cexp.mul_const u
  have hD_ne : (1 : ℂ) - Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) * u ≠ 0 :=
    Complex.slitPlane_ne_zero (one_sub_exp_mul_tanh_sq_mem_slitPlane α t 0)
  have hquot : HasDerivAt (fun s : ℝ ↦ ((2 * k : ℂ) * Complex.I) *
      ((Complex.exp (Complex.I * (s : ℂ)) * u) /
        (1 - Complex.exp (Complex.I * (s : ℂ)) * u))) _ 0 :=
    (hN.div (hN.const_sub 1) hD_ne).const_mul ((2 * k : ℂ) * Complex.I)
  rw [funext fun s ↦ (hasDerivAt_su11LogGenFun k α t s).deriv, hquot.deriv]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hD_ne ⊢
  have halg : -(((2 * (k : ℂ)) * Complex.I) *
      ((Complex.I * u * (1 - u) - u * -(Complex.I * u)) / (1 - u) ^ 2)) =
      (2 * (k : ℂ)) * (u / (1 - u) ^ 2) := by field_simp [hD_ne]; ring_nf; simp [Complex.I_sq]
  have hR : Real.tanh (α * t) ^ 2 / (1 - Real.tanh (α * t) ^ 2) ^ 2 =
      Real.sinh (α * t) ^ 2 * Real.cosh (α * t) ^ 2 := by
    rw [Real.one_sub_tanh_sq, Real.tanh_eq_sinh_div_cosh, div_pow]
    field_simp [(Real.cosh_pos (α * t)).ne']
  have hu_div : u / (1 - u) ^ 2 = ((Real.sinh (α * t) ^ 2 * Real.cosh (α * t) ^ 2 : ℝ) : ℂ) := by
    dsimp only [u]; exact_mod_cast hR
  rw [halg, hu_div]; push_cast [-Complex.ofReal_sinh, -Complex.ofReal_cosh]; ring
private lemma hasSum_mul_binomial_rpow (a : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * Ring.choose (a + (n : ℝ) - 1) n * u ^ n)
      (a * u / (1 - u) ^ (a + 1)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  have h := (hasSum_binomial_rpow (a + 1) hu0 hu1).mul_left (a * u); rw [mul_one_div] at h
  exact h.congr_fun fun n ↦ by rw [pow_succ, ← mul_assoc, ring_choose_absorb a n]; ring
private lemma hasSum_descSq_binomial_rpow (a : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) * Ring.choose (a + (n : ℝ) - 1) n * u ^ n)
      (a * (a + 1) * u ^ 2 / (1 - u) ^ (a + 2)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  have h := (hasSum_mul_binomial_rpow (a + 1) hu0 hu1).mul_left (a * u)
  rw [show a * u * ((a + 1) * u / (1 - u) ^ (a + 1 + 1)) = a * (a + 1) * u ^ 2 / (1 - u) ^ (a + 2)
    by rw [show a + 1 + 1 = a + 2 by ring]; ring] at h
  exact h.congr_fun fun n ↦ by rw [show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring,
    mul_right_comm ((n + 1 : ℕ) : ℝ) (n : ℝ), ring_choose_absorb a n, pow_succ]; ring
/-- Exact Krylov complexity `K(t) = 2k sinh²(α t)` for the $\mathfrak{su}(1,1)$ model (`0 < k`). -/
theorem krylovComplexity_su11Amplitude {k : ℝ} (hk : 0 < k) (α t : ℝ) :
    krylovComplexity (su11Amplitude k α t) = 2 * k * Real.sinh (α * t) ^ 2 := by
  rw [krylovComplexity_apply]; set u : ℝ := Real.tanh (α * t) ^ 2
  have h1u_pos : 0 < 1 - u := sub_pos.mpr (tanh_sq_lt_one (α * t))
  have hs : HasSum (fun n : ℕ ↦ (n : ℝ) * ‖su11Amplitude k α t n‖ ^ 2) _ :=
    ((hasSum_mul_binomial_rpow (2 * k) (sq_nonneg _) (tanh_sq_lt_one (α * t))).mul_right
      (Real.cosh (α * t) ^ (4 * k))⁻¹).congr_fun fun n ↦ by
      have hp := su11SpreadProb_eq hk α t n; rw [spreadProb_apply] at hp
      rw [hp, pow_mul, div_eq_mul_inv]; ring
  rw [hs.tsum_eq, inv_cosh_rpow_four_mul k (α * t), Real.rpow_add h1u_pos, Real.rpow_one,
    show 2 * k * u / ((1 - u) ^ (2 * k) * (1 - u)) * (1 - u) ^ (2 * k) = 2 * k * (u / (1 - u)) by
      field_simp [(Real.rpow_pos_of_pos h1u_pos (2 * k)).ne'], tanh_sq_div_one_sub]
/-- Exact Krylov variance `Δn²(t) = 2k sinh²(α t) cosh²(α t)` for `0 < k`. -/
theorem krylovVariance_su11Amplitude {k : ℝ} (hk : 0 < k) (α t : ℝ) :
    krylovVariance (su11Amplitude k α t) =
      2 * k * Real.sinh (α * t) ^ 2 * Real.cosh (α * t) ^ 2 := by
  rw [krylovVariance_apply, krylovComplexity_su11Amplitude hk]; set u : ℝ := Real.tanh (α * t) ^ 2
  have h1u_pos : 0 < 1 - u := sub_pos.mpr (tanh_sq_lt_one (α * t))
  have hsum_sq : HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖su11Amplitude k α t n‖ ^ 2) _ :=
    (((hasSum_descSq_binomial_rpow (2 * k) (sq_nonneg _) (tanh_sq_lt_one (α * t))).add
      (hasSum_mul_binomial_rpow (2 * k) (sq_nonneg _) (tanh_sq_lt_one (α * t)))).mul_right
      (Real.cosh (α * t) ^ (4 * k))⁻¹).congr_fun fun n ↦ by
      have hp := su11SpreadProb_eq hk α t n; rw [spreadProb_apply] at hp
      rw [hp, pow_mul, div_eq_mul_inv]; ring
  rw [hsum_sq.tsum_eq, inv_cosh_rpow_four_mul k (α * t), Real.rpow_add h1u_pos (2 * k) 2,
    Real.rpow_two, Real.rpow_add h1u_pos (2 * k) 1, Real.rpow_one,
    show (2 * k * (2 * k + 1) * u ^ 2 / ((1 - u) ^ (2 * k) * (1 - u) ^ 2) +
        2 * k * u / ((1 - u) ^ (2 * k) * (1 - u))) * (1 - u) ^ (2 * k) =
      2 * k * (2 * k + 1) * (u / (1 - u)) ^ 2 + 2 * k * (u / (1 - u)) by
      field_simp [(Real.rpow_pos_of_pos h1u_pos (2 * k)).ne', h1u_pos.ne'], tanh_sq_div_one_sub]
  linear_combination -2 * k * Real.sinh (α * t) ^ 2 * Real.cosh_sq_sub_sinh_sq (α * t)
/-- Equality of the first Schwinger--Keldysh cumulant `(-i) ∂_χ ln Z(0)` with `krylovComplexity`. -/
theorem su11FirstCumulant_eq_krylovComplexity {k : ℝ} (hk : 0 < k) (α t : ℝ) :
    (-Complex.I) * deriv (su11LogGenFun k α t) 0 =
      (krylovComplexity (su11Amplitude k α t) : ℂ) := by
  rw [neg_I_mul_deriv_su11LogGenFun_zero, krylovComplexity_su11Amplitude hk]
/-- Equality of the second Schwinger--Keldysh cumulant `-∂²_χ ln Z(0)` with `krylovVariance`. -/
theorem su11SecondCumulant_eq_krylovVariance {k : ℝ} (hk : 0 < k) (α t : ℝ) :
    -iteratedDeriv 2 (su11LogGenFun k α t) 0 = (krylovVariance (su11Amplitude k α t) : ℂ) := by
  rw [neg_iteratedDeriv_two_su11LogGenFun_zero, krylovVariance_su11Amplitude hk]
/-- Late-time exponential Krylov growth `K(t) / ((k / 2) exp(2 α t)) → 1` as `t → +∞`. -/
theorem tendsto_su11KrylovComplexity_lateTime {k α : ℝ} (hk : 0 < k) (hα : 0 < α) :
    Filter.Tendsto
      (fun t ↦ krylovComplexity (su11Amplitude k α t) / ((k / 2) * Real.exp (2 * α * t)))
      Filter.atTop (nhds 1) := by
  refine (show Filter.Tendsto (fun t : ℝ ↦ (1 - Real.exp (-(2 * α * t))) ^ 2)
      Filter.atTop (nhds 1) by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (Filter.Tendsto.const_mul_atTop (by positivity : 0 < 2 * α) Filter.tendsto_id))).pow 2
    ).congr fun t ↦ ?_
  have hsub : Real.exp (α * t) - Real.exp (-(α * t)) =
      Real.exp (α * t) * (1 - Real.exp (-(2 * α * t))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have hsq : Real.exp (α * t) ^ 2 = Real.exp (2 * α * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [krylovComplexity_su11Amplitude hk, Real.sinh_eq, hsub, div_pow, mul_pow, hsq]
  field_simp [hk.ne', (Real.exp_pos (2 * α * t)).ne']


end Papers.arxiv_2602_02106
