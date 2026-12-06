module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Thibeault, Benjamin Claveau,
   Antoine Allard, Patrick Desrosiers, "Operator-theoretic approach to the partial integration
   of randomly coupled phase oscillators", arXiv:2607.02617, https://arxiv.org/abs/2607.02617.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02617.ModularGraph
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Magnus Expansion, Matone's Formula, and Watanabe-Strogatz Derivation

Lie-algebraic and group-theoretic results for cross-ratio motif integration under standard Lean
axioms (`arXiv:2607.02617`, Secs. I, III.B, SI SII–SIII): `𝔰𝔩_2(ℂ)`/`𝔰𝔲(1, 1)` and Witt brackets,
Magnus closure, `SU(1, 1)`/`PSU(1, 1)` disk automorphisms, Matone's formula, Riccati/Koopman flow,
and Watanabe-Strogatz maps. Repairs `[L_n, L_m] = (m - n) L_{n + m}`, Matone's exponent sign, and
Koopman pre-composition on `g_γ = f_γ ∘ r_γ`.
-/

public section
namespace Papers.arxiv_2607_02617
open Complex Matrix MeasureTheory Set
open scoped ComplexConjugate Matrix.Norms.Elementwise

/-! ### 1. `𝔰𝔩_2(ℂ)` and `𝔰𝔲(1, 1)` generators, Witt commutators, and Magnus expansion -/
/-- Matrix generator `L_{-1}` of `𝔰𝔩_2(ℂ)` with `-1` in entry `(0, 1)`. -/
def sl2MatNegOne : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, -1], ![0, 0]]
/-- Matrix generator `L_0` of `𝔰𝔩_2(ℂ)` with diagonal `(-1/2, 1/2)`. -/
noncomputable def sl2MatZero : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-1 / 2, 0], ![0, 1 / 2]]
/-- Matrix generator `L_1` of `𝔰𝔩_2(ℂ)` with `1` in entry `(1, 0)`. -/
def sl2MatOne : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![1, 0]]
private theorem mat2_ext {A B : Matrix (Fin 2) (Fin 2) ℂ} (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption
theorem sl2Mat_comm_negOne_zero :
    sl2MatNegOne * sl2MatZero - sl2MatZero * sl2MatNegOne = sl2MatNegOne := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sl2MatNegOne, sl2MatZero]
theorem sl2Mat_comm_negOne_one :
    sl2MatNegOne * sl2MatOne - sl2MatOne * sl2MatNegOne = (2 : ℂ) • sl2MatZero := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sl2MatNegOne, sl2MatZero, sl2MatOne]
theorem sl2Mat_comm_zero_one :
    sl2MatZero * sl2MatOne - sl2MatOne * sl2MatZero = sl2MatOne := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sl2MatZero, sl2MatOne]
private theorem hasDerivAt_coordUpdate {V : Type*} [Finite V] (y : V → ℂ) (j : V) (w : ℂ) :
    HasDerivAt (coordUpdate y j) (coordUpdate (0 : V → ℂ) j 1) w := by
  let _ := Fintype.ofFinite V
  simpa only [one_smul] using ((((hasDerivAt_id w).sub_const (y j)).smul_const
    (coordUpdate (0 : V → ℂ) j 1)).const_add y).congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun u ↦ by ext i; by_cases h : i = j <;> [subst h; skip] <;> simp [coordUpdate_ne, *])
private theorem zpow_mul_zpow_witt {z : ℂ} {n m : ℤ} (hz : z ≠ 0 ∨ (-1 ≤ n ∧ -1 ≤ m)) :
    z ^ (n + 1) * (((m + 1 : ℤ) : ℂ) * z ^ m) = ((m + 1 : ℤ) : ℂ) * z ^ (n + m + 1) := by
  rcases hz with hne | ⟨hn, hm⟩
  · rw [← mul_assoc, mul_comm (z ^ (n + 1)), mul_assoc, ← zpow_add₀ hne]; congr 2; omega
  · by_cases hm1 : m = -1; · subst hm1; simp
    lift m to ℕ using (by omega); lift n + 1 to ℕ using (by omega) with a ha
    rw [show n + ↑m + 1 = (a + m : ℕ) by omega]; simp only [zpow_natCast]; ring
theorem wittSubsetOp_comm {V : Type*} [Fintype V] (S : Finset V) (n m : ℤ) (f : (V → ℂ) → ℂ)
    (z : V → ℂ) (hf : ContDiffAt ℂ 2 f z) (hz : ∀ j ∈ S, z j ≠ 0 ∨ (-1 ≤ n ∧ -1 ≤ m)) :
    wittSubsetOp S n (wittSubsetOp S m f) z - wittSubsetOp S m (wittSubsetOp S n f) z =
      ((m - n : ℤ) : ℂ) * wittSubsetOp S (n + m) f z := by
  classical
  let e : V → (V → ℂ) := fun j ↦ coordUpdate (0 : V → ℂ) j 1
  have hpart : ∀ {y : V → ℂ}, DifferentiableAt ℂ f y → ∀ j : V,
      deriv (fun u ↦ f (coordUpdate y j u)) (y j) = fderiv ℂ f y (e j) := fun {y} hy j ↦
    ((show HasFDerivAt f (fderiv ℂ f y) (coordUpdate y j (y j)) by
      rw [coordUpdate_self]; exact hy.hasFDerivAt).comp_hasDerivAt (y j)
      (hasDerivAt_coordUpdate y j (y j))).deriv
  have hev := hf.eventually_differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℂ (fderiv ℂ f) z := (show ContDiffAt ℂ ((1 : ℕ) : WithTop ℕ∞)
    (fderiv ℂ f) z by simpa using hf.fderiv_right_succ (n := 1)).differentiableAt (by norm_num)
  have hsymm := hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hexpand : ∀ (a b : ℤ), (∀ j ∈ S, z j ≠ 0 ∨ 0 ≤ b + 1) → wittSubsetOp S a
      (wittSubsetOp S b f) z = (∑ j ∈ S, z j ^ (a + 1) * (((b + 1 : ℤ) : ℂ) * z j ^ b) *
      fderiv ℂ f z (e j)) + ∑ j ∈ S, ∑ k ∈ S, z j ^ (a + 1) * z k ^ (b + 1) *
      fderiv ℂ (fderiv ℂ f) z (e j) (e k) := fun a b hb ↦ by
    simp only [wittSubsetOp_apply, wittCoordOp_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hct : ContinuousAt (coordUpdate z j) (z j) :=
      (hasDerivAt_coordUpdate z j (z j)).continuousAt
    rw [ContinuousAt, coordUpdate_self] at hct
    have hcongr : (fun w ↦ ∑ k ∈ S, (coordUpdate z j w k) ^ (b + 1) *
        deriv (fun u ↦ f (coordUpdate (coordUpdate z j w) k u))
          (coordUpdate z j w k)) =ᶠ[nhds (z j)] fun w ↦ ∑ k ∈ S, (coordUpdate z j w k) ^ (b + 1) *
        fderiv ℂ f (coordUpdate z j w) (e k) := by
      filter_upwards [hct.eventually hev] with w hw
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hpart hw k]
    have hdsum : HasDerivAt (fun w ↦ ∑ k ∈ S, (coordUpdate z j w k) ^ (b + 1) *
        fderiv ℂ f (coordUpdate z j w) (e k)) (∑ k ∈ S, ((if k = j then ((b + 1 : ℤ) : ℂ) *
        z j ^ b * fderiv ℂ f z (e j) else 0) + z k ^ (b + 1) *
        fderiv ℂ (fderiv ℂ f) z (e j) (e k))) (z j) := HasDerivAt.fun_sum fun k hk ↦ by
      have hcomp : HasFDerivAt (fun y ↦ fderiv ℂ f y (e k)) ((ContinuousLinearMap.apply ℂ ℂ
          (e k)).comp (fderiv ℂ (fderiv ℂ f) z)) (coordUpdate z j (z j)) := by
        rw [coordUpdate_self]
        exact (ContinuousLinearMap.apply ℂ ℂ (e k)).hasFDerivAt.comp z hdf.hasFDerivAt
      have h2 : HasDerivAt (fun w ↦ fderiv ℂ f (coordUpdate z j w) (e k))
          (fderiv ℂ (fderiv ℂ f) z (e j) (e k)) (z j) := by
        convert hcomp.comp_hasDerivAt (z j) (hasDerivAt_coordUpdate z j (z j)) using 1 <;> rfl
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte, coordUpdate_same]
        convert (show HasDerivAt (fun w : ℂ ↦ w ^ (b + 1)) (((b + 1 : ℤ) : ℂ) * z k ^ b) (z k) by
          convert hasDerivAt_zpow (b + 1) (z k) (hb k hk) using 1; simp).mul h2 using 1
        simp [coordUpdate_self]
      · simp only [hkj, ↓reduceIte, zero_add, coordUpdate_ne _ _ hkj]
        exact h2.const_mul (z k ^ (b + 1))
    rw [Filter.EventuallyEq.deriv_eq hcongr, hdsum.deriv, Finset.mul_sum]; simp_rw [mul_add]
    rw [Finset.sum_add_distrib]; congr 1
    · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (fun hj' ↦ absurd hj hj')]
      simp [mul_assoc]
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexpand n m (fun j hj ↦ (hz j hj).imp id fun h ↦ by omega),
    hexpand m n (fun j hj ↦ (hz j hj).imp id fun h ↦ by omega),
    show (∑ j ∈ S, ∑ k ∈ S, z j ^ (n + 1) * z k ^ (m + 1) * fderiv ℂ (fderiv ℂ f) z (e j) (e k)) =
      ∑ j ∈ S, ∑ k ∈ S, z j ^ (m + 1) * z k ^ (n + 1) * fderiv ℂ (fderiv ℂ f) z (e j) (e k) by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun j _ ↦ by rw [hsymm.eq (e j) (e k)]; ring,
    add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, wittSubsetOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [wittCoordOp_apply, hpart (hf.differentiableAt (by norm_num)) j, zpow_mul_zpow_witt (hz j hj),
    show z j ^ (m + 1) * (((n + 1 : ℤ) : ℂ) * z j ^ n) = ((n + 1 : ℤ) : ℂ) * z j ^ (n + m + 1) by
      simpa [add_comm m n] using zpow_mul_zpow_witt ((hz j hj).imp id fun h ↦ ⟨h.2, h.1⟩)]
  push_cast; ring
/-- Real Lie algebra element `B L_{-1} + 2 i Y L_0 - conj(B) L_1` of `𝔰𝔲(1, 1)`. -/
noncomputable def su11LieElem (B : ℂ) (Y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  B • sl2MatNegOne + (2 * Complex.I * (Y : ℂ)) • sl2MatZero - conj B • sl2MatOne
theorem su11LieElem_eq_matrix (B : ℂ) (Y : ℝ) : su11LieElem B Y =
    Matrix.of ![![-Complex.I * (Y : ℂ), -B], ![-conj B, Complex.I * (Y : ℂ)]] := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [su11LieElem, sl2MatNegOne, sl2MatZero, sl2MatOne] <;> ring
theorem conj_mul_sub_div_two_I (z w : ℂ) :
    (conj z * w - z * conj w) / (2 * Complex.I) = ((conj z * w).im : ℂ) := by
  rw [show z * conj w = conj (conj z * w) by simp, Complex.sub_conj]
  field_simp [Complex.I_ne_zero]; push_cast; ring
theorem su11LieElem_comm (B₁ : ℂ) (Y₁ : ℝ) (B₂ : ℂ) (Y₂ : ℝ) :
    su11LieElem B₁ Y₁ * su11LieElem B₂ Y₂ - su11LieElem B₂ Y₂ * su11LieElem B₁ Y₁ =
      su11LieElem (2 * Complex.I * ((Y₂ : ℂ) * B₁ - (Y₁ : ℂ) * B₂)) (2 * (conj B₁ * B₂).im) := by
  have him : ((2 * (conj B₁ * B₂).im : ℝ) : ℂ) = (conj B₁ * B₂ - B₁ * conj B₂) / Complex.I := by
    push_cast; rw [← conj_mul_sub_div_two_I B₁ B₂]; field_simp [Complex.I_ne_zero]
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [su11LieElem_eq_matrix, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_mul, map_sub, conj_I, map_ofNat, conj_ofReal, him] <;>
    field_simp [Complex.I_ne_zero] <;> ring
/-- First Magnus coefficient `b_1(t) = ∫_0^t q(t_1) dt_1`. -/
noncomputable def magnusB1 (q : ℝ → ℂ) (t : ℝ) : ℂ := ∫ t₁ in (0 : ℝ)..t, q t₁
/-- First Magnus frequency coefficient `y_1(t) = (1 / 2) Ω t`. -/
noncomputable def magnusY1 (Ω t : ℝ) : ℝ := (1 / 2 : ℝ) * Ω * t
/-- Second Magnus coefficient `b_2(t) = (i Ω / 2) ∫_0^t ∫_0^{t_1} (q(t_1) - q(t_2)) dt_2 dt_1`. -/
noncomputable def magnusB2 (q : ℝ → ℂ) (Ω t : ℝ) : ℂ :=
  (Complex.I * (Ω : ℂ) / 2) * ∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..t₁, (q t₁ - q t₂)
/-- Second Magnus frequency coefficient `y_2(t) = ∫_0^t ∫_0^{t_1} Im(conj(q(t_1)) q(t_2))`. -/
noncomputable def magnusY2 (q : ℝ → ℂ) (t : ℝ) : ℝ :=
  ∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..t₁, (conj (q t₁) * q t₂).im
private noncomputable def su11LieCLM : (ℂ × ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun p := su11LieElem p.1 p.2
  map_add' _ _ := by refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [su11LieElem_eq_matrix] <;> ring
  map_smul' _ _ := by
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [su11LieElem_eq_matrix, Complex.real_smul] <;> ring
  cont := continuous_matrix fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [su11LieElem_eq_matrix, Matrix.of_apply] <;> fun_prop
private theorem intervalIntegral_su11LieCLM {f : ℝ → ℂ × ℝ} {a b : ℝ} (hf : Continuous f) :
    (∫ s in a..b, su11LieCLM (f s)) =
      su11LieCLM (∫ s in a..b, (f s).1, ∫ s in a..b, (f s).2) := by
  have hi : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  exact (su11LieCLM.intervalIntegral_comp_comm hi).trans (congrArg su11LieCLM (Prod.ext
    ((ContinuousLinearMap.fst ℝ ℂ ℝ).intervalIntegral_comp_comm hi).symm
    ((ContinuousLinearMap.snd ℝ ℂ ℝ).intervalIntegral_comp_comm hi).symm))
private theorem su11LieCLM_param_int {F : ℝ → ℝ → ℂ × ℝ} (hF : Continuous (Function.uncurry F))
    (t : ℝ) : (∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..t₁, su11LieCLM (F t₁ t₂)) =
      su11LieCLM (∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..t₁, (F t₁ t₂).1,
        ∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..t₁, (F t₁ t₂).2) := by
  have hc1 : Continuous fun t₁ ↦ ∫ t₂ in (0 : ℝ)..t₁, (F t₁ t₂).1 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
      (by fun_prop : Continuous (Function.uncurry fun t₁ t₂ ↦ (F t₁ t₂).1)) continuous_id
  have hc2 : Continuous fun t₁ ↦ ∫ t₂ in (0 : ℝ)..t₁, (F t₁ t₂).2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
      (by fun_prop : Continuous (Function.uncurry fun t₁ t₂ ↦ (F t₁ t₂).2)) continuous_id
  have h1 : ∀ t₁, (∫ t₂ in (0 : ℝ)..t₁, su11LieCLM (F t₁ t₂)) =
      su11LieCLM (∫ t₂ in (0 : ℝ)..t₁, (F t₁ t₂).1, ∫ t₂ in (0 : ℝ)..t₁, (F t₁ t₂).2) :=
    fun t₁ ↦ intervalIntegral_su11LieCLM (hF.comp (continuous_const.prodMk continuous_id))
  simp_rw [h1]; exact intervalIntegral_su11LieCLM (hc1.prodMk hc2)
theorem magnus_first_term_eq (q : ℝ → ℂ) (Ω t : ℝ) (hq : Continuous q) :
    (∫ t₁ in (0 : ℝ)..t, su11LieElem (q t₁) (Ω / 2)) =
      su11LieElem (magnusB1 q t) (magnusY1 Ω t) := by
  change (∫ t₁ in (0 : ℝ)..t, su11LieCLM (q t₁, Ω / 2)) = su11LieCLM (magnusB1 q t, magnusY1 Ω t)
  exact (intervalIntegral_su11LieCLM (hq.prodMk continuous_const)).trans
    (congrArg su11LieCLM (Prod.ext rfl (by simp [magnusY1]; ring)))
theorem magnus_second_term_eq (q : ℝ → ℂ) (Ω t : ℝ) (hq : Continuous q) :
    (1 / 2 : ℝ) • (∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..t₁,
      (su11LieElem (q t₁) (Ω / 2) * su11LieElem (q t₂) (Ω / 2) -
        su11LieElem (q t₂) (Ω / 2) * su11LieElem (q t₁) (Ω / 2))) =
      su11LieElem (magnusB2 q Ω t) (magnusY2 q t) := by
  let F : ℝ → ℝ → ℂ × ℝ :=
    fun t₁ t₂ ↦ (Complex.I * (Ω : ℂ) * (q t₁ - q t₂), 2 * (conj (q t₁) * q t₂).im)
  have hcomm : ∀ t₁ t₂, su11LieElem (q t₁) (Ω / 2) * su11LieElem (q t₂) (Ω / 2) -
      su11LieElem (q t₂) (Ω / 2) * su11LieElem (q t₁) (Ω / 2) = su11LieCLM (F t₁ t₂) :=
    fun _ _ ↦ (su11LieElem_comm _ _ _ _).trans (congrArg₂ su11LieElem (by push_cast; ring) rfl)
  simp_rw [hcomm]; rw [su11LieCLM_param_int (by dsimp [Function.uncurry, F]; fun_prop) t]
  refine (su11LieCLM.map_smul (1 / 2 : ℝ) (_, _)).symm.trans (congrArg₂ su11LieElem ?_ ?_)
  · simp only [Prod.smul_fst, F, intervalIntegral.integral_const_mul, Complex.real_smul, magnusB2]
    push_cast; ring
  · simp only [Prod.smul_snd, F, intervalIntegral.integral_const_mul, smul_eq_mul, magnusY2]; ring
/-- Real linear subspace `𝔰𝔲(1, 1) = {su11LieElem B Y | B ∈ ℂ, Y ∈ ℝ}` of `2 × 2` matrices. -/
noncomputable def su11LieSubspace : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
  LinearMap.range su11LieCLM.toLinearMap
@[simp] theorem mem_su11LieSubspace_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M ∈ su11LieSubspace ↔ ∃ (B : ℂ) (Y : ℝ), su11LieElem B Y = M := by
  simp [su11LieSubspace, su11LieCLM, Prod.exists]
theorem mem_su11LieSubspace_matrix_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M ∈ su11LieSubspace ↔ (M 0 0).re = 0 ∧ M 1 1 = -M 0 0 ∧ M 1 0 = conj (M 0 1) := by
  rw [mem_su11LieSubspace_iff]
  refine ⟨by rintro ⟨B, Y, rfl⟩; simp [su11LieElem_eq_matrix], fun ⟨hre, h11, h10⟩ ↦
    ⟨-M 0 1, -(M 0 0).im, mat2_ext (by apply Complex.ext <;> simp [su11LieElem_eq_matrix, hre])
      (by simp [su11LieElem_eq_matrix]) (by simp [su11LieElem_eq_matrix, h10])
      (by simp only [su11LieElem_eq_matrix, Matrix.of_apply, Matrix.cons_val_one, h11]
          apply Complex.ext <;> simp [hre])⟩⟩
theorem isClosed_su11LieSubspace :
    IsClosed (su11LieSubspace : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [show (su11LieSubspace : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
      {M | (M 0 0).re = 0} ∩ {M | M 1 1 = -M 0 0} ∩ {M | M 1 0 = conj (M 0 1)} by
    ext M; rw [SetLike.mem_coe, mem_su11LieSubspace_matrix_iff]; simp [and_assoc]]
  refine ((isClosed_eq ?_ continuous_const).inter (isClosed_eq ?_ ?_)).inter
    (isClosed_eq ?_ ?_) <;> fun_prop
theorem su11LieSubspace_comm_mem {X Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ su11LieSubspace) (hY : Y ∈ su11LieSubspace) : X * Y - Y * X ∈ su11LieSubspace := by
  rcases mem_su11LieSubspace_iff X |>.mp hX with ⟨B₁, Y₁, rfl⟩
  rcases mem_su11LieSubspace_iff Y |>.mp hY with ⟨B₂, Y₂, rfl⟩
  rw [su11LieElem_comm]; exact mem_su11LieSubspace_iff _ |>.mpr ⟨_, _, rfl⟩
/-- Third-order Magnus term `ℒ_3(t)` in `2 × 2` matrix form. -/
noncomputable def magnusThirdTerm (q : ℝ → ℂ) (Ω t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let R := fun s : ℝ ↦ su11LieElem (q s) (Ω / 2)
  let comm := fun A B : Matrix (Fin 2) (Fin 2) ℂ ↦ A * B - B * A
  (1 / 6 : ℝ) • ∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..t₁, ∫ t₃ in (0 : ℝ)..t₂,
    (comm (R t₁) (comm (R t₂) (R t₃)) + comm (R t₃) (comm (R t₂) (R t₁)))
theorem magnusThirdTerm_mem_su11LieSubspace (q : ℝ → ℂ) (Ω t : ℝ) (hq : Continuous q) :
    magnusThirdTerm q Ω t ∈ su11LieSubspace := by
  let R : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦ su11LieCLM (q s, Ω / 2)
  let comm := fun A B : Matrix (Fin 2) (Fin 2) ℂ ↦ A * B - B * A
  let H := fun (p : ℝ × ℝ) (t₃ : ℝ) ↦
    comm (R p.1) (comm (R p.2) (R t₃)) + comm (R t₃) (comm (R p.2) (R p.1))
  let P : (ℝ × ℝ) → ℝ → ℂ × ℝ := fun p t₃ ↦ (-H p t₃ 0 1, -(H p t₃ 0 0).im)
  have hR : ∀ s, R s ∈ su11LieSubspace := fun s ↦ mem_su11LieSubspace_iff _ |>.mpr ⟨_, _, rfl⟩
  have hP : ∀ t₁ t₂ t₃, H (t₁, t₂) t₃ = su11LieCLM (P (t₁, t₂) t₃) := fun t₁ t₂ t₃ ↦ by
    obtain ⟨B, Y, hBY⟩ := mem_su11LieSubspace_iff (H (t₁, t₂) t₃) |>.mp (su11LieSubspace.add_mem
      (su11LieSubspace_comm_mem (hR t₁) (su11LieSubspace_comm_mem (hR t₂) (hR t₃)))
      (su11LieSubspace_comm_mem (hR t₃) (su11LieSubspace_comm_mem (hR t₂) (hR t₁))))
    dsimp only [P]; rw [← hBY]; simp [su11LieCLM, su11LieElem_eq_matrix]
  have hcP : Continuous (Function.uncurry P) := open scoped Matrix.Norms.Frobenius in by
    have hcR : Continuous R := by dsimp [R]; fun_prop
    dsimp only [Function.uncurry, P, H, comm]; fun_prop
  let Q : ℝ → ℝ → ℂ × ℝ := fun t₁ t₂ ↦ ∫ t₃ in (0 : ℝ)..t₂, P (t₁, t₂) t₃
  have hcQ : Continuous (Function.uncurry Q) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume) hcP
      continuous_snd
  have hI3 : ∀ t₁ t₂, (∫ t₃ in (0 : ℝ)..t₂, H (t₁, t₂) t₃) = su11LieCLM (Q t₁ t₂) :=
    fun t₁ t₂ ↦ by
      simp_rw [hP]; exact su11LieCLM.intervalIntegral_comp_comm
        ((hcP.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t₂)
  change (1 / 6 : ℝ) • (∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..t₁, ∫ t₃ in (0 : ℝ)..t₂,
    H (t₁, t₂) t₃) ∈ su11LieSubspace
  simp_rw [hI3, su11LieCLM_param_int hcQ t]
  exact su11LieSubspace.smul_mem (1 / 6 : ℝ) (mem_su11LieSubspace_iff _ |>.mpr ⟨_, _, rfl⟩)
theorem tsum_su11LieElem {b : ℕ → ℂ} {y : ℕ → ℝ} (hb : Summable b) (hy : Summable y) :
    (∑' n : ℕ, su11LieElem (b n) (y n)) = su11LieElem (∑' n : ℕ, b n) (∑' n : ℕ, y n) := by
  simpa [su11LieCLM] using (su11LieCLM.hasSum (hb.hasSum.prodMk hy.hasSum)).tsum_eq

/-! ### 2. `SU(1, 1)`, `PSU(1, 1)`, and canonical `TauCeti` disk automorphisms -/
/-- Hyperbolic signature matrix `J = diag(1, -1)` defining `SU(1, 1)`. -/
def hyperbolicSignatureJ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]
private theorem sl2_inv_mul_coe (g : SpecialLinearGroup (Fin 2) ℂ) :
    ((g⁻¹ : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * g = 1 := by
  simpa only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one] using
    congrArg (fun x : SpecialLinearGroup (Fin 2) ℂ ↦ (x : Matrix (Fin 2) (Fin 2) ℂ))
      (inv_mul_cancel g)
private theorem mul_J_conjTranspose (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (A * B) * hyperbolicSignatureJ * (A * B)ᴴ = A * (B * hyperbolicSignatureJ * Bᴴ) * Aᴴ := by
  rw [conjTranspose_mul]; simp [Matrix.mul_assoc]
/-- The special indefinite unitary group `SU(1, 1) ≤ SL_2(ℂ)` defined by `g J gᴴ = J`. -/
def su11Subgroup : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℂ) * hyperbolicSignatureJ *
    (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = hyperbolicSignatureJ}
  mul_mem' {a b} ha hb := by
    change ((a * b : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
      hyperbolicSignatureJ *
      ((a * b : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = hyperbolicSignatureJ
    rw [SpecialLinearGroup.coe_mul, mul_J_conjTranspose, hb, ha]
  one_mem' := by simp
  inv_mem' {g} hg := by
    have h := mul_J_conjTranspose ((g⁻¹ : SpecialLinearGroup (Fin 2) ℂ) : Matrix _ _ ℂ) g
    rw [sl2_inv_mul_coe, Matrix.one_mul, conjTranspose_one, Matrix.mul_one, hg] at h; exact h.symm
@[simp] theorem mem_su11Subgroup_iff (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    g ∈ su11Subgroup ↔ (g : Matrix (Fin 2) (Fin 2) ℂ) * hyperbolicSignatureJ *
      (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = hyperbolicSignatureJ := by rfl
private theorem mul_conj_eq_norm_sq (z : ℂ) : z * conj z = ((‖z‖ : ℂ) ^ 2) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
theorem mem_su11Subgroup_iff_exists_uv (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    g ∈ su11Subgroup ↔ ∃ U V : ℂ, ‖U‖ ^ 2 - ‖V‖ ^ 2 = 1 ∧
      (g : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![U, V], ![conj V, conj U]] := by
  rw [mem_su11Subgroup_iff]; constructor
  · intro hg; let A : Matrix (Fin 2) (Fin 2) ℂ := g
    let B : Matrix (Fin 2) (Fin 2) ℂ := (g⁻¹ : SpecialLinearGroup (Fin 2) ℂ)
    have hJ : hyperbolicSignatureJ * Aᴴ * hyperbolicSignatureJ = B := by
      have hJ2 : hyperbolicSignatureJ * hyperbolicSignatureJ = 1 := by
        refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [hyperbolicSignatureJ]
      calc hyperbolicSignatureJ * Aᴴ * hyperbolicSignatureJ
          = (B * A) * (hyperbolicSignatureJ * Aᴴ * hyperbolicSignatureJ) := by
            rw [sl2_inv_mul_coe g, Matrix.one_mul]
        _ = B * (A * hyperbolicSignatureJ * Aᴴ) * hyperbolicSignatureJ := by
            simp only [Matrix.mul_assoc]
        _ = B := by rw [hg, Matrix.mul_assoc, hJ2, Matrix.mul_one]
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hJ
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hJ
    rw [show B = ((g⁻¹ : SpecialLinearGroup (Fin 2) ℂ) : Matrix _ _ ℂ) from rfl,
      SpecialLinearGroup.SL2_inv_expl g] at h00 h10
    simp only [hyperbolicSignatureJ, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      RCLike.star_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h10
    have hmat : A = Matrix.of ![![A 0 0, A 0 1], ![conj (A 0 1), conj (A 0 0)]] :=
      mat2_ext rfl rfl (by dsimp [A] at h10 ⊢; linear_combination h10)
        (by dsimp [A] at h00 ⊢; linear_combination -h00)
    have hd1 := g.prop
    rw [show (g : Matrix (Fin 2) (Fin 2) ℂ) = A from rfl, hmat, Matrix.det_fin_two_of,
      mul_conj_eq_norm_sq, mul_conj_eq_norm_sq] at hd1
    exact ⟨A 0 0, A 0 1, by exact_mod_cast hd1, hmat⟩
  · rintro ⟨U, V, hUV, hg⟩; rw [hg]
    have hUVc : (‖U‖ : ℂ) ^ 2 - (‖V‖ : ℂ) ^ 2 = 1 := by exact_mod_cast hUV
    refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp only [hyperbolicSignatureJ, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
        RCLike.star_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, conj_conj]
    · linear_combination mul_conj_eq_norm_sq U - mul_conj_eq_norm_sq V + hUVc
    · ring
    · ring
    · linear_combination -(mul_conj_eq_norm_sq U - mul_conj_eq_norm_sq V + hUVc)
/-- Construct an element of `su11Subgroup` from `(U, V)` satisfying `‖U‖^2 - ‖V‖^2 = 1`. -/
noncomputable def su11Mk (U V : ℂ) (hUV : ‖U‖ ^ 2 - ‖V‖ ^ 2 = 1) : su11Subgroup :=
  ⟨⟨Matrix.of ![![U, V], ![conj V, conj U]], by
      rw [Matrix.det_fin_two_of, mul_conj_eq_norm_sq, mul_conj_eq_norm_sq]; exact_mod_cast hUV⟩,
    mem_su11Subgroup_iff_exists_uv _ |>.mpr ⟨U, V, hUV, rfl⟩⟩
@[simp] theorem coe_su11Mk (U V : ℂ) (hUV : ‖U‖ ^ 2 - ‖V‖ ^ 2 = 1) :
    ((su11Mk U V hUV : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![U, V], ![conj V, conj U]] := by rfl
/-- Negation `g ↦ -g` on `SU(1, 1)` induced from `SL_2(ℂ)`. -/
instance instNegSu11Subgroup : Neg su11Subgroup where
  neg g := ⟨-g.1, by
    rw [mem_su11Subgroup_iff, SpecialLinearGroup.coe_neg, conjTranspose_neg, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.neg_mul, neg_neg]; exact g.2⟩
private theorem val_neg_su11Subgroup (g : su11Subgroup) : (-g).1 = -(g.1) := rfl
/-- The projective special unitary group `PSU(1, 1) = SU(1, 1) / Z(SU(1, 1))`. -/
abbrev psu11Group : Type := su11Subgroup ⧸ Subgroup.center su11Subgroup
private theorem eq_one_or_neg_one_of_conj_eq {U : ℂ} (hU : ‖U‖ ^ 2 - ‖(0 : ℂ)‖ ^ 2 = 1)
    (hc : conj U = U) : U = 1 ∨ U = -1 := by
  have hm := mul_conj_eq_norm_sq U; rw [hc] at hm
  have h1 : (‖U‖ : ℂ) ^ 2 = 1 := by simpa using congrArg (fun r : ℝ ↦ (r : ℂ)) hU
  exact sq_eq_one_iff.mp (by linear_combination hm + h1)
theorem center_su11Subgroup_eq : (Subgroup.center su11Subgroup : Set su11Subgroup) = {1, -1} := by
  ext z; simp only [SetLike.mem_coe, Subgroup.mem_center_iff, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, by
    rintro (rfl | rfl) g; · simp
    ext i j; simp [val_neg_su11Subgroup, SpecialLinearGroup.coe_neg]⟩
  rcases mem_su11Subgroup_iff_exists_uv z.1 |>.mp z.2 with ⟨U, V, hUV, hzmat⟩
  have h1 := congrArg (fun g : su11Subgroup ↦ ((g : SpecialLinearGroup (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ) 0 1) (hz (su11Mk Complex.I 0 (by simp)))
  simp only [Subgroup.coe_mul, SpecialLinearGroup.coe_mul, coe_su11Mk, hzmat, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, conj_I,
    map_zero] at h1
  have hV : V = 0 := (mul_eq_zero.mp (by linear_combination h1 / 2 : Complex.I * V = 0))
    |>.resolve_left Complex.I_ne_zero; subst hV
  have h2 := congrArg (fun g : su11Subgroup ↦ ((g : SpecialLinearGroup (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ) 0 1) (hz (su11Mk (Real.sqrt 2) 1 (by norm_num)))
  simp only [Subgroup.coe_mul, SpecialLinearGroup.coe_mul, coe_su11Mk, hzmat, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero,
    map_one] at h2
  rcases eq_one_or_neg_one_of_conj_eq hUV (by linear_combination h2) with rfl | rfl
  · left; ext i j; rw [hzmat]; fin_cases i <;> fin_cases j <;> simp
  · right; ext i j; rw [val_neg_su11Subgroup, SpecialLinearGroup.coe_neg, Subgroup.coe_one, hzmat]
    fin_cases i <;> fin_cases j <;> simp
theorem su11_projectivization_mk_eq {U V z₁ z₂ : ℂ} (hz₂ : z₂ ≠ 0)
    (hden : conj V * (z₁ / z₂) + conj U ≠ 0) :
    let w := Matrix.of ![![U, V], ![conj V, conj U]] *ᵥ ![z₁, z₂]
    have hw : w ≠ 0 := fun h ↦ hden (by
      have h1 := congrFun h 1
      simp only [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h1
      field_simp [hz₂]; linear_combination h1)
    Projectivization.mk ℂ w hw = Projectivization.mk ℂ ![diskAut U V (z₁ / z₂), 1] (by simp) := by
  intro w hw; have hw0 : w 0 = U * z₁ + V * z₂ := by simp [w]; ring
  have hw1_eq : w 1 = conj V * z₁ + conj U * z₂ := by simp [w]; ring
  have hw1 : w 1 ≠ 0 := fun h1 ↦
    hden (by rw [hw1_eq] at h1; field_simp [hz₂]; linear_combination h1)
  rw [Projectivization.mk_eq_mk_iff']; refine ⟨w 1, ?_⟩; ext i; fin_cases i
  · change w 1 * diskAut U V (z₁ / z₂) = w 0
    rw [hw0, hw1_eq, diskAut_apply]; rw [hw1_eq] at hw1; field_simp [hz₂, hw1]
  · simp
private theorem diskAut_norm_sq_identity (U V z : ℂ) :
    ‖conj V * z + conj U‖ ^ 2 - ‖U * z + V‖ ^ 2 = (‖U‖ ^ 2 - ‖V‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
theorem diskAut_den_ne_zero {U V z : ℂ} (hUV : ‖U‖ ^ 2 - ‖V‖ ^ 2 = 1) (hz : ‖z‖ ≤ 1) :
    conj V * z + conj U ≠ 0 := fun h0 ↦ by
  have hn : ‖U‖ = ‖V‖ * ‖z‖ := by
    simpa [norm_neg, norm_mul, Complex.norm_conj] using
      congrArg norm (eq_neg_of_add_eq_zero_right h0)
  nlinarith [norm_nonneg U, norm_nonneg V, mul_le_of_le_one_right (norm_nonneg V) hz]
theorem diskAut_mem_ball {U V z : ℂ} (hUV : ‖U‖ ^ 2 - ‖V‖ ^ 2 = 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : diskAut U V z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hz ⊢
  rw [diskAut_apply, norm_div, div_lt_one (norm_pos_iff.mpr (diskAut_den_ne_zero hUV hz.le))]
  have hid := diskAut_norm_sq_identity U V z; rw [hUV, one_mul] at hid
  nlinarith [norm_nonneg z, norm_nonneg (U * z + V), norm_nonneg (conj V * z + conj U)]
theorem diskAut_mem_sphere {U V z : ℂ} (hUV : ‖U‖ ^ 2 - ‖V‖ ^ 2 = 1)
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) : diskAut U V z ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [Metric.mem_sphere, dist_zero_right] at hz ⊢
  rw [diskAut_apply, norm_div,
    div_eq_one_iff_eq (norm_ne_zero_iff.mpr (diskAut_den_ne_zero hUV (by linarith)))]
  have hid := diskAut_norm_sq_identity U V z; rw [hz, one_pow, sub_self, mul_zero] at hid
  nlinarith [norm_nonneg (U * z + V), norm_nonneg (conj V * z + conj U)]
theorem diskAut_eq_unitDiscStandardAutomorphismEquiv {U V : ℂ} (hUV : ‖U‖ ^ 2 - ‖V‖ ^ 2 = 1)
    (z : Complex.UnitDisc) :
    have hU0 : U ≠ 0 := by intro h; simp [h] at hUV; linarith [sq_nonneg ‖V‖]
    have hcU0 : conj U ≠ 0 := star_ne_zero.mpr hU0
    have ha : ‖-V / U‖ < 1 := by
      rw [norm_div, norm_neg, div_lt_one (norm_pos_iff.mpr hU0)]
      nlinarith [norm_nonneg U, norm_nonneg V]
    diskAut U V (z : ℂ) =
      (TauCeti.unitDiscStandardAutomorphismEquiv (Circle.ofConjDivSelf (conj U) hcU0)
        (Complex.UnitDisc.mk (-V / U) ha) z : ℂ) := by
  intro hU0 hcU0 ha; have hden := diskAut_den_ne_zero hUV z.norm_lt_one.le
  rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, Complex.UnitDisc.coe_mk, diskAut_apply,
    map_div₀, map_neg]
  change (U * (z : ℂ) + V) / (conj V * (z : ℂ) + conj U) =
    (conj (conj U) / conj U) * (((z : ℂ) - -V / U) / (1 - -conj V / conj U * (z : ℂ)))
  rw [conj_conj]
  have hden2 : 1 - -conj V / conj U * (z : ℂ) ≠ 0 := fun h0 ↦
    hden (by field_simp [hcU0] at h0; linear_combination h0)
  field_simp [hU0, hcU0, hden, hden2]; ring
theorem diskAut_comp {U₁ V₁ U₂ V₂ z : ℂ} (h₂ : ‖U₂‖ ^ 2 - ‖V₂‖ ^ 2 = 1) (hz : ‖z‖ ≤ 1) :
    diskAut U₁ V₁ (diskAut U₂ V₂ z) =
      diskAut (U₁ * U₂ + V₁ * conj V₂) (U₁ * V₂ + V₁ * conj U₂) z := by
  have hden₂ := diskAut_den_ne_zero h₂ hz; simp only [diskAut_apply, map_add, map_mul, conj_conj]
  rw [← mul_div_assoc, div_add' _ _ _ hden₂, ← mul_div_assoc, div_add' _ _ _ hden₂,
    div_div_div_cancel_right₀ hden₂]; congr 1 <;> ring
theorem diskAut_eq_id_on_unitDisc_iff {U V : ℂ} (hUV : ‖U‖ ^ 2 - ‖V‖ ^ 2 = 1) :
    (∀ z : Complex.UnitDisc, diskAut U V (z : ℂ) = (z : ℂ)) ↔
      (U = 1 ∧ V = 0) ∨ (U = -1 ∧ V = 0) := by
  have hcU0 : conj U ≠ 0 :=
    star_ne_zero.mpr (by intro h; simp [h] at hUV; linarith [sq_nonneg ‖V‖])
  refine ⟨fun hid ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) z <;> simp [diskAut_apply]⟩
  have h0 := hid 0; simp only [Complex.UnitDisc.coe_zero, diskAut_apply, mul_zero, zero_add] at h0
  have hV : V = 0 := (div_eq_zero_iff.mp h0).resolve_right hcU0; subst hV
  have hh := hid (Complex.UnitDisc.mk (1 / 2) (by norm_num))
  simp only [Complex.UnitDisc.coe_mk, diskAut_apply, map_zero, zero_mul, add_zero] at hh
  refine (eq_one_or_neg_one_of_conj_eq hUV ?_).imp (fun h ↦ ⟨h, rfl⟩) (fun h ↦ ⟨h, rfl⟩)
  field_simp [hcU0] at hh; linear_combination -hh

/-! ### 3. Matone's closed-form exponential formula and hyperbolic constraint -/
private theorem sq_traceless_fin2 (α β γ : ℂ) :
    (Matrix.of ![![α, β], ![γ, -α]]) ^ 2 = (α ^ 2 + β * γ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [sq]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp <;> ring
private theorem exp_of_sq_eq_zero {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ^ 2 = 0) :
    NormedSpace.exp M = 1 + M := by
  rw [congrFun (NormedSpace.exp_eq_tsum ℂ) M, tsum_eq_sum (s := ({0, 1} : Finset ℕ))]; · simp
  intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le
    (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; omega : 2 ≤ n)
  rw [pow_add, hM, zero_mul, smul_zero]
private theorem exp_of_sq_eq_smul_one {K : Matrix (Fin 2) (Fin 2) ℂ} {w : ℂ} (hw : w ≠ 0)
    (hK : K ^ 2 = (w ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) : NormedSpace.exp K =
      Complex.cosh w • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Complex.sinh w / w) • K := by
  let P₁ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 + w⁻¹ • K)
  let P₂ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 + (-w)⁻¹ • K)
  have hpow : ∀ n : ℕ, K ^ n = (w ^ n) • P₁ + ((-w) ^ n) • P₂ := fun n ↦ by
    induction n using Nat.twoStepInduction with
    | zero => ext i j; simp [P₁, P₂, inv_neg]; ring
    | one => ext i j; simp [P₁, P₂, inv_neg]; field_simp [hw]; ring
    | more n ih _ =>
      rw [pow_add K n 2, hK, Matrix.mul_smul, Matrix.mul_one, ih, smul_add, smul_smul, smul_smul]
      ext i j; simp [P₁, P₂]; ring
  have hexp_hs : ∀ z : ℂ, HasSum (fun n : ℕ ↦ (n.factorial⁻¹ : ℚ) • z ^ n) (NormedSpace.exp z) :=
    fun z ↦ congrFun NormedSpace.exp_eq_tsum_rat z ▸
      (NormedSpace.expSeries_summable' (𝕂 := ℚ) z).hasSum
  have hhas : HasSum (fun n : ℕ ↦ (n.factorial⁻¹ : ℚ) • K ^ n)
      (NormedSpace.exp w • P₁ + NormedSpace.exp (-w) • P₂) :=
    (((hexp_hs w).smul_const P₁).add ((hexp_hs (-w)).smul_const P₂)).congr_fun fun n ↦ by
      rw [hpow n, smul_add, smul_assoc, smul_assoc]
  rw [congrFun NormedSpace.exp_eq_tsum_rat K, hhas.tsum_eq, ← Complex.exp_eq_exp_ℂ]
  ext i j; simp only [P₁, P₂, inv_neg, neg_smul, Complex.cosh, Complex.sinh, Matrix.add_apply,
    Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; field_simp [hw]; ring
theorem exp_smul_sl2MatNegOne (a : ℂ) :
    NormedSpace.exp (a • sl2MatNegOne) = Matrix.of ![![1, -a], ![0, 1]] := by
  rw [exp_of_sq_eq_zero (by rw [sq]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [sl2MatNegOne])]
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [sl2MatNegOne]
theorem exp_smul_sl2MatOne (c : ℂ) :
    NormedSpace.exp (c • sl2MatOne) = Matrix.of ![![1, 0], ![c, 1]] := by
  rw [exp_of_sq_eq_zero (by rw [sq]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [sl2MatOne])]
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [sl2MatOne]
theorem exp_smul_sl2MatZero (b : ℂ) : NormedSpace.exp (b • sl2MatZero) =
    Matrix.of ![![Complex.exp (-b / 2), 0], ![0, Complex.exp (b / 2)]] := by
  by_cases hb : b = 0; · subst hb; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
  rw [exp_of_sq_eq_smul_one (div_ne_zero hb two_ne_zero)
    (by rw [sq]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [sl2MatZero] <;> ring)]
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [sl2MatZero, Complex.cosh, Complex.sinh] <;>
    field_simp [hb] <;> ring
theorem sl2_gauss_exp_product (a b c : ℂ) :
    NormedSpace.exp (a • sl2MatNegOne) * NormedSpace.exp (b • sl2MatZero) *
      NormedSpace.exp (c • sl2MatOne) =
      Matrix.of ![![Complex.exp (-b / 2) - a * c * Complex.exp (b / 2), -a * Complex.exp (b / 2)],
        ![c * Complex.exp (b / 2), Complex.exp (b / 2)]] := by
  rw [exp_smul_sl2MatNegOne, exp_smul_sl2MatZero, exp_smul_sl2MatOne]
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp <;> ring
/-- Removable reciprocal hyperbolic sine `θ / sinh θ` (`1` at `θ = 0`). -/
noncomputable def complexInvSinhc (θ : ℂ) : ℂ := if θ = 0 then 1 else θ / Complex.sinh θ
@[simp] theorem complexInvSinhc_zero : complexInvSinhc 0 = 1 := by simp [complexInvSinhc]
theorem complexInvSinhc_of_ne_zero {θ : ℂ} (hθ : θ ≠ 0) :
    complexInvSinhc θ = θ / Complex.sinh θ := by simp [complexInvSinhc, hθ]
theorem complexInvSinhc_eq_log_eigenvalue_ratio {θ : ℂ} (hsinh : Complex.sinh θ ≠ 0)
    (him_le : -Real.pi < (2 * θ).im) (him_gt : (2 * θ).im ≤ Real.pi) :
    Complex.log (Complex.exp θ / Complex.exp (-θ)) / (Complex.exp θ - Complex.exp (-θ)) =
      complexInvSinhc θ := by
  rw [show Complex.exp θ / Complex.exp (-θ) = Complex.exp (2 * θ) by
      rw [← Complex.exp_sub]; congr 1; ring, Complex.log_exp him_le him_gt,
    show Complex.exp θ - Complex.exp (-θ) = 2 * Complex.sinh θ by simp [Complex.sinh]; ring,
    complexInvSinhc_of_ne_zero (fun h ↦ by simp [h] at hsinh)]; field_simp [hsinh]
theorem matone_exp_sl2 {𝒜 ℬ 𝒞 𝒟 θ : ℂ} (hdet : 𝒜 * 𝒟 - ℬ * 𝒞 = 1)
    (hcosh : Complex.cosh θ = (𝒜 + 𝒟) / 2) (hθ : θ = 0 ∨ Complex.sinh θ ≠ 0) :
    NormedSpace.exp ((-complexInvSinhc θ) •
      (ℬ • sl2MatNegOne + (𝒜 - 𝒟) • sl2MatZero - 𝒞 • sl2MatOne)) =
      Matrix.of ![![𝒜, ℬ], ![𝒞, 𝒟]] := by
  let M₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(𝒜 - 𝒟) / 2, ℬ], ![𝒞, -((𝒜 - 𝒟) / 2)]]
  have hM₀_sq : M₀ ^ 2 = (Complex.sinh θ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hc2 : Complex.cosh θ ^ 2 = ((𝒜 + 𝒟) / 2) ^ 2 := by rw [hcosh]
    rw [sq_traceless_fin2]; congr 1
    linear_combination -hc2 + Complex.cosh_sq_sub_sinh_sq θ - hdet
  have hsum : Complex.cosh θ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + M₀ =
      Matrix.of ![![𝒜, ℬ], ![𝒞, 𝒟]] := by
    rw [hcosh]; refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [M₀] <;> ring
  rw [show (-complexInvSinhc θ) • (ℬ • sl2MatNegOne + (𝒜 - 𝒟) • sl2MatZero - 𝒞 • sl2MatOne) =
    complexInvSinhc θ • M₀ by
    refine mat2_ext ?_ ?_ ?_ ?_ <;> dsimp [M₀, sl2MatNegOne, sl2MatZero, sl2MatOne] <;> ring]
  rcases hθ with rfl | hsinh
  · simp only [complexInvSinhc_zero, one_smul]
    rw [exp_of_sq_eq_zero (by simpa using hM₀_sq)]; simpa using hsum
  · have hθ0 : θ ≠ 0 := fun h ↦ by simp [h] at hsinh
    rw [complexInvSinhc_of_ne_zero hθ0, exp_of_sq_eq_smul_one hθ0
      (by rw [smul_pow, hM₀_sq, smul_smul]; congr 1; field_simp [hsinh]),
      smul_smul, div_mul_div_cancel₀ hθ0, div_self hsinh, one_smul, hsum]
theorem matone_exp_sl2_unnegated_eq_inv {𝒜 ℬ 𝒞 𝒟 θ : ℂ} (hdet : 𝒜 * 𝒟 - ℬ * 𝒞 = 1)
    (hcosh : Complex.cosh θ = (𝒜 + 𝒟) / 2) (hθ : θ = 0 ∨ Complex.sinh θ ≠ 0) :
    NormedSpace.exp (complexInvSinhc θ •
      (ℬ • sl2MatNegOne + (𝒜 - 𝒟) • sl2MatZero - 𝒞 • sl2MatOne)) =
      Matrix.of ![![𝒟, -ℬ], ![-𝒞, 𝒜]] := by
  convert matone_exp_sl2 (show 𝒟 * 𝒜 - (-ℬ) * (-𝒞) = 1 by linear_combination hdet)
    (by rw [add_comm]; exact hcosh) hθ using 2
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [sl2MatNegOne, sl2MatZero, sl2MatOne] <;> ring
theorem matone_exp_su11 {U V θ : ℂ} (hUV : ‖U‖ ^ 2 - ‖V‖ ^ 2 = 1)
    (hcosh : Complex.cosh θ = (U + conj U) / 2) (hθ : θ = 0 ∨ Complex.sinh θ ≠ 0) :
    NormedSpace.exp ((-V / conj U) • sl2MatNegOne) *
      NormedSpace.exp ((2 * Complex.log (conj U)) • sl2MatZero) *
      NormedSpace.exp ((conj V / conj U) • sl2MatOne) =
      NormedSpace.exp ((-complexInvSinhc θ) •
        (V • sl2MatNegOne + (U - conj U) • sl2MatZero - conj V • sl2MatOne)) := by
  have hdet : U * conj U - V * conj V = 1 := by
    rw [mul_conj_eq_norm_sq, mul_conj_eq_norm_sq]; exact_mod_cast hUV
  have hcU0 : conj U ≠ 0 :=
    star_ne_zero.mpr (by intro h; simp [h] at hUV; linarith [sq_nonneg ‖V‖])
  rw [matone_exp_sl2 hdet hcosh hθ, sl2_gauss_exp_product,
    show (2 * Complex.log (conj U)) / 2 = Complex.log (conj U) by ring,
    show -(2 * Complex.log (conj U)) / 2 = -Complex.log (conj U) by ring,
    Complex.exp_neg, Complex.exp_log hcU0]
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp
  · field_simp [hcU0]; linear_combination -hdet
  all_goals field_simp [hcU0]
/-- Principal-branch scaling function `ν(x)` (`k = 0`, matching `eq:matone` and Fig. S1) from
Matone's `PSU(1, 1)` parametrization. -/
noncomputable def matoneNu (x : ℝ) : ℝ :=
  if 1 < x then
    Real.log ((x + Real.sqrt (x ^ 2 - 1)) / (x - Real.sqrt (x ^ 2 - 1))) /
      (2 * Real.sqrt (x ^ 2 - 1))
  else if x = 1 then 1
  else if 0 ≤ x then Real.arccos x / Real.sqrt (1 - x ^ 2)
  else if -1 < x then -Real.arccos (-x) / Real.sqrt (1 - x ^ 2)
  else if x = -1 then -1
  else
    Real.log ((x + Real.sqrt (x ^ 2 - 1)) / (x - Real.sqrt (x ^ 2 - 1))) /
      (2 * Real.sqrt (x ^ 2 - 1))
@[simp] theorem matoneNu_one : matoneNu 1 = 1 := by simp [matoneNu]
@[simp] theorem matoneNu_neg_one : matoneNu (-1) = -1 := by norm_num [matoneNu]
@[simp] theorem matoneNu_zero : matoneNu 0 = Real.pi / 2 := by
  simp [matoneNu, Real.arccos_zero]
theorem matoneNu_pos {x : ℝ} (hx : 0 ≤ x) : 0 < matoneNu x := by
  unfold matoneNu; split_ifs with h1 h2
  · have hsq : 0 < x ^ 2 - 1 := by nlinarith
    have hden : 0 < x - Real.sqrt (x ^ 2 - 1) := by
      nlinarith [Real.sq_sqrt hsq.le, Real.sqrt_pos.mpr hsq]
    exact div_pos (Real.log_pos ((one_lt_div hden).mpr (by linarith [Real.sqrt_pos.mpr hsq])))
      (mul_pos two_pos (Real.sqrt_pos.mpr hsq))
  · positivity
  · exact div_pos (Real.arccos_one ▸ Real.strictAntiOn_arccos ⟨by linarith, by linarith⟩
      ⟨by norm_num, le_refl 1⟩ (lt_of_le_of_ne (not_lt.mp h1) h2))
      (Real.sqrt_pos.mpr (by nlinarith [lt_of_le_of_ne (not_lt.mp h1) h2]))
private theorem matoneNu_neg_of_pos {x : ℝ} (hx : 0 < x) : matoneNu (-x) = -matoneNu x := by
  have hnx0 : ¬ 1 < -x := by linarith
  have hnx1 : -x ≠ 1 := by linarith
  have hnx_nonneg : ¬ 0 ≤ -x := by linarith
  by_cases h1 : 1 < x
  · have hm1 : ¬ (-1 < -x) := by linarith
    have hm2 : -x ≠ -1 := by linarith
    simp only [matoneNu, hnx0, hnx1, hnx_nonneg, hm1, hm2, h1, ↓reduceIte]
    rw [show (-x) ^ 2 - 1 = x ^ 2 - 1 by ring,
      show (-x + Real.sqrt (x ^ 2 - 1)) / (-x - Real.sqrt (x ^ 2 - 1)) =
        -(x - Real.sqrt (x ^ 2 - 1)) / -(x + Real.sqrt (x ^ 2 - 1)) by congr 1 <;> ring,
      neg_div_neg_eq, ← inv_div (x + Real.sqrt (x ^ 2 - 1)) (x - Real.sqrt (x ^ 2 - 1)),
      Real.log_inv, neg_div]
  · by_cases he1 : x = 1
    · subst he1; simp
    · have hxlt : x < 1 := lt_of_le_of_ne (not_lt.mp h1) he1
      have hmx : -1 < -x := by linarith
      simp only [matoneNu, hnx0, hnx1, hnx_nonneg, hmx, h1, he1, hx.le, ↓reduceIte, neg_neg]
      rw [show 1 - (-x) ^ 2 = 1 - x ^ 2 by ring, neg_div]
theorem matoneNu_neg {x : ℝ} (hx : x ≠ 0) : matoneNu (-x) = -matoneNu x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have := matoneNu_neg_of_pos (neg_pos.mpr hlt)
    rw [neg_neg] at this; linarith
  · exact matoneNu_neg_of_pos hgt
theorem matoneNu_ne_zero (x : ℝ) : matoneNu x ≠ 0 := by
  by_cases hx : 0 ≤ x
  · exact (matoneNu_pos hx).ne'
  · rw [← neg_neg x, matoneNu_neg (neg_ne_zero.mpr (not_le.mp hx).ne)]
    exact neg_ne_zero.mpr (matoneNu_pos (by linarith)).ne'
/-- Continuous elliptic branch `arccos(x) / √(1 - x²)` extending `matoneNu` across `(-1, 1)`. -/
noncomputable def matoneNuElliptic (x : ℝ) : ℝ := Real.arccos x / Real.sqrt (1 - x ^ 2)
private theorem uv_norm_sq_of_matoneNu {B : ℂ} {X Y : ℝ} {ν : ℝ} (hnu : 0 < ν)
    (hcon : (X ^ 2 - 1) * ν ^ 2 + Y ^ 2 - ‖B‖ ^ 2 = 0) :
    ‖(X : ℂ) + Complex.I * (Y : ℂ) / (ν : ℂ)‖ ^ 2 - ‖B / (ν : ℂ)‖ ^ 2 = 1 := by
  rw [show (X : ℂ) + Complex.I * (Y : ℂ) / (ν : ℂ) =
      (X : ℂ) + ((Y / ν : ℝ) : ℂ) * Complex.I by push_cast; ring,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hnu.le, div_pow]; field_simp [ne_of_gt hnu]; linear_combination hcon
theorem matoneNu_hyperbolic_inversion {B : ℂ} {Y : ℝ} (hBY : Y ^ 2 ≤ ‖B‖ ^ 2) :
    let X := Real.cosh (Real.sqrt (‖B‖ ^ 2 - Y ^ 2))
    let U : ℂ := (X : ℂ) + Complex.I * (Y : ℂ) / (matoneNu X : ℂ)
    let V : ℂ := B / (matoneNu X : ℂ)
    (X ^ 2 - 1) * matoneNu X ^ 2 + Y ^ 2 - ‖B‖ ^ 2 = 0 ∧ ‖U‖ ^ 2 - ‖V‖ ^ 2 = 1 := by
  intro X U V; let r := Real.sqrt (‖B‖ ^ 2 - Y ^ 2)
  have hr_sq : r ^ 2 = ‖B‖ ^ 2 - Y ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hBY)
  have hcon : (X ^ 2 - 1) * matoneNu X ^ 2 + Y ^ 2 - ‖B‖ ^ 2 = 0 := by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (‖B‖ ^ 2 - Y ^ 2)) with hr0 | hr_pos
    · rw [show X = 1 by simp [X, ← hr0], matoneNu_one]
      have h0 : ‖B‖ ^ 2 - Y ^ 2 = 0 := by rw [← hr_sq, show r = 0 from hr0.symm]; norm_num
      linarith
    · have hXgt1 : 1 < X := Real.one_lt_cosh.mpr (ne_of_gt hr_pos)
      have hsh : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr_pos
      have hXsq : X ^ 2 - 1 = Real.sinh r ^ 2 := by
        dsimp [X]; linear_combination Real.cosh_sq_sub_sinh_sq r
      have hnu : matoneNu X = r / Real.sinh r := by
        simp only [matoneNu, hXgt1, ↓reduceIte]
        rw [hXsq, Real.sqrt_sq hsh.le, Real.cosh_add_sinh, Real.cosh_sub_sinh, ← Real.exp_sub,
          show r - -r = 2 * r by ring, Real.log_exp]; field_simp [ne_of_gt hsh]
      rw [hXsq, hnu]; field_simp [ne_of_gt hsh]; linear_combination hr_sq
  exact ⟨hcon, uv_norm_sq_of_matoneNu (matoneNu_pos (by linarith [Real.one_le_cosh r])) hcon⟩
theorem matoneNuElliptic_inversion {B : ℂ} {Y : ℝ} (hlo : ‖B‖ ^ 2 < Y ^ 2)
    (hhi : Y ^ 2 - ‖B‖ ^ 2 < Real.pi ^ 2) :
    let X := Real.cos (Real.sqrt (Y ^ 2 - ‖B‖ ^ 2))
    let U : ℂ := (X : ℂ) + Complex.I * (Y : ℂ) / (matoneNuElliptic X : ℂ)
    let V : ℂ := B / (matoneNuElliptic X : ℂ)
    (X ^ 2 - 1) * matoneNuElliptic X ^ 2 + Y ^ 2 - ‖B‖ ^ 2 = 0 ∧ ‖U‖ ^ 2 - ‖V‖ ^ 2 = 1 := by
  intro X U V; let r := Real.sqrt (Y ^ 2 - ‖B‖ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr hlo)
  have hr_sq : r ^ 2 = Y ^ 2 - ‖B‖ ^ 2 := Real.sq_sqrt (sub_pos.mpr hlo).le
  have hr_lt_pi : r < Real.pi := by nlinarith [Real.pi_pos, hr_pos]
  have hsin_pos : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr_pos hr_lt_pi
  have h1sub : 1 - X ^ 2 = Real.sin r ^ 2 := by
    dsimp [X]; linear_combination -(Real.sin_sq_add_cos_sq r)
  have hnu : matoneNuElliptic X = r / Real.sin r := by
    unfold matoneNuElliptic
    rw [h1sub, Real.sqrt_sq hsin_pos.le, Real.arccos_cos hr_pos.le hr_lt_pi.le]
  have hcon : (X ^ 2 - 1) * matoneNuElliptic X ^ 2 + Y ^ 2 - ‖B‖ ^ 2 = 0 := by
    rw [show X ^ 2 - 1 = -(Real.sin r ^ 2) by linarith, hnu]
    field_simp [ne_of_gt hsin_pos]; linear_combination -hr_sq
  have hnu_pos : 0 < matoneNuElliptic X := by rw [hnu]; exact div_pos hr_pos hsin_pos
  exact ⟨hcon, uv_norm_sq_of_matoneNu hnu_pos hcon⟩
theorem matoneNu_elliptic_inversion {B : ℂ} {Y : ℝ} (hlo : ‖B‖ ^ 2 < Y ^ 2)
    (hhi : Y ^ 2 - ‖B‖ ^ 2 < (Real.pi / 2) ^ 2) :
    let X := Real.cos (Real.sqrt (Y ^ 2 - ‖B‖ ^ 2))
    let U : ℂ := (X : ℂ) + Complex.I * (Y : ℂ) / (matoneNu X : ℂ)
    let V : ℂ := B / (matoneNu X : ℂ)
    (X ^ 2 - 1) * matoneNu X ^ 2 + Y ^ 2 - ‖B‖ ^ 2 = 0 ∧ ‖U‖ ^ 2 - ‖V‖ ^ 2 = 1 := by
  intro X U V; let r := Real.sqrt (Y ^ 2 - ‖B‖ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr hlo)
  have hr_sq : r ^ 2 = Y ^ 2 - ‖B‖ ^ 2 := Real.sq_sqrt (sub_pos.mpr hlo).le
  have hr_lt_half : r < Real.pi / 2 := by nlinarith [Real.pi_pos, hr_pos]
  have hXnonneg : 0 ≤ X := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hr_lt_half.le⟩
  have hXlt1 : X < 1 := Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
    ⟨hr_pos.le, by linarith [Real.pi_pos]⟩ hr_pos
  have heq : matoneNu X = matoneNuElliptic X := by
    simp only [matoneNu, matoneNuElliptic, hXlt1.not_gt, hXlt1.ne, hXnonneg, ↓reduceIte]
  dsimp only [X, U, V]; rw [heq]
  exact matoneNuElliptic_inversion hlo (lt_trans hhi (by nlinarith [Real.pi_pos]))
/-- Universal branch-free coordinates `(U, V)` of `NormedSpace.exp (-su11LieElem B Y)`. -/
noncomputable def su11ExpCoords (B : ℂ) (Y : ℝ) : ℂ × ℂ :=
  if Y ^ 2 < ‖B‖ ^ 2 then let r := Real.sqrt (‖B‖ ^ 2 - Y ^ 2)
    ((Real.cosh r : ℂ) + Complex.I * ((Y * Real.sinh r / r : ℝ) : ℂ),
      ((Real.sinh r / r : ℝ) : ℂ) * B)
  else if ‖B‖ ^ 2 = Y ^ 2 then (1 + Complex.I * (Y : ℂ), B)
  else let r := Real.sqrt (Y ^ 2 - ‖B‖ ^ 2)
    ((Real.cos r : ℂ) + Complex.I * ((Y * Real.sin r / r : ℝ) : ℂ),
      ((Real.sin r / r : ℝ) : ℂ) * B)
theorem su11ExpCoords_norm_sq_sub (B : ℂ) (Y : ℝ) :
    ‖(su11ExpCoords B Y).1‖ ^ 2 - ‖(su11ExpCoords B Y).2‖ ^ 2 = 1 := by
  have hU : ∀ a b : ℝ, ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
    rw [mul_comm Complex.I, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hV : ∀ s : ℝ, ‖(s : ℂ) * B‖ ^ 2 = s ^ 2 * ‖B‖ ^ 2 := fun s ↦ by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold su11ExpCoords; split_ifs with h1 h2
  · let r := Real.sqrt (‖B‖ ^ 2 - Y ^ 2)
    have hr0 : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr h1))
    change ‖(Real.cosh r : ℂ) + Complex.I * ((Y * Real.sinh r / r : ℝ) : ℂ)‖ ^ 2 -
      ‖((Real.sinh r / r : ℝ) : ℂ) * B‖ ^ 2 = 1
    rw [hU, hV]; field_simp [hr0]; linear_combination r ^ 2 * Real.cosh_sq_sub_sinh_sq r +
      Real.sinh r ^ 2 * Real.sq_sqrt (sub_pos.mpr h1).le
  · change ‖((1 : ℝ) : ℂ) + Complex.I * (Y : ℂ)‖ ^ 2 - ‖B‖ ^ 2 = 1; rw [hU, h2]; ring
  · have hlt : ‖B‖ ^ 2 < Y ^ 2 := lt_of_le_of_ne (not_lt.mp h1) h2
    let r := Real.sqrt (Y ^ 2 - ‖B‖ ^ 2)
    have hr0 : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr hlt))
    change ‖(Real.cos r : ℂ) + Complex.I * ((Y * Real.sin r / r : ℝ) : ℂ)‖ ^ 2 -
      ‖((Real.sin r / r : ℝ) : ℂ) * B‖ ^ 2 = 1
    rw [hU, hV]; field_simp [hr0]; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq r -
      Real.sin r ^ 2 * Real.sq_sqrt (sub_pos.mpr hlt).le
theorem exp_neg_su11LieElem_eq_su11ExpCoords (B : ℂ) (Y : ℝ) :
    NormedSpace.exp (-su11LieElem B Y) = Matrix.of ![![(su11ExpCoords B Y).1,
      (su11ExpCoords B Y).2], ![conj (su11ExpCoords B Y).2, conj (su11ExpCoords B Y).1]] := by
  let M := Matrix.of ![![Complex.I * (Y : ℂ), B], ![conj B, -(Complex.I * (Y : ℂ))]]
  have hM_eq : -su11LieElem B Y = M := by
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [M, su11LieElem_eq_matrix]
  have hMsq : M ^ 2 = (((‖B‖ ^ 2 - Y ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [sq_traceless_fin2, mul_pow, Complex.I_sq, mul_conj_eq_norm_sq]; congr 1; push_cast; ring
  rw [hM_eq]; unfold su11ExpCoords; split_ifs with h1 h2
  · set r := Real.sqrt (‖B‖ ^ 2 - Y ^ 2)
    have hr0 : (r : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr h1)))
    have hrsq : ((r : ℂ) ^ 2) = ((‖B‖ ^ 2 - Y ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (sub_pos.mpr h1).le
    rw [exp_of_sq_eq_smul_one hr0 (hrsq ▸ hMsq)]
    refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp [M, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh] <;> ring
  · rw [exp_of_sq_eq_zero (by rw [hMsq, h2, sub_self, Complex.ofReal_zero, zero_smul])]
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [M]
  · have hlt : ‖B‖ ^ 2 < Y ^ 2 := lt_of_le_of_ne (not_lt.mp h1) h2
    set r := Real.sqrt (Y ^ 2 - ‖B‖ ^ 2)
    have hr0 : (r : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr hlt)))
    have hwsq : (Complex.I * (r : ℂ)) ^ 2 = ((‖B‖ ^ 2 - Y ^ 2 : ℝ) : ℂ) := by
      have hrsq : ((r : ℂ) ^ 2) = ((Y ^ 2 - ‖B‖ ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast Real.sq_sqrt (sub_pos.mpr hlt).le
      rw [mul_pow, Complex.I_sq, hrsq]; push_cast; ring
    have hsh : Complex.sinh (Complex.I * (r : ℂ)) / (Complex.I * (r : ℂ)) =
        ((Real.sin r / r : ℝ) : ℂ) := by
      rw [mul_comm, Complex.sinh_mul_I, ← Complex.ofReal_sin]; push_cast
      field_simp [Complex.I_ne_zero, hr0]
    rw [exp_of_sq_eq_smul_one (mul_ne_zero Complex.I_ne_zero hr0) (hwsq ▸ hMsq),
      show Complex.cosh (Complex.I * (r : ℂ)) = (Real.cos r : ℂ) by
        rw [mul_comm, Complex.cosh_mul_I, Complex.ofReal_cos], hsh]
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [M, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring
theorem hasDerivAt_diskAut_su11ExpCoords {B : ℂ} {Y : ℝ} {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ 1) (s : ℝ) :
    let w : ℝ → ℂ := fun τ ↦ diskAut (su11ExpCoords ((τ : ℂ) * B) (τ * Y)).1
      (su11ExpCoords ((τ : ℂ) * B) (τ * Y)).2 z₀
    HasDerivAt w (B + 2 * Complex.I * (Y : ℂ) * w s - conj B * w s ^ 2) s := by
  intro w; let M : Matrix (Fin 2) (Fin 2) ℂ := -su11LieElem B Y
  have hexp : ∀ τ : ℝ, NormedSpace.exp (τ • M) = Matrix.of ![![(su11ExpCoords ((τ : ℂ) * B)
      (τ * Y)).1, (su11ExpCoords ((τ : ℂ) * B) (τ * Y)).2], ![conj (su11ExpCoords ((τ : ℂ) * B)
      (τ * Y)).2, conj (su11ExpCoords ((τ : ℂ) * B) (τ * Y)).1]] := fun τ ↦ by
    rw [show τ • M = -su11LieElem ((τ : ℂ) * B) (τ * Y) by
      refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [M, su11LieElem_eq_matrix, Complex.real_smul] <;> ring,
      exp_neg_su11LieElem_eq_su11ExpCoords]
  let f₀ : ℝ → ℂ := fun τ ↦ (NormedSpace.exp (τ • M)) 0 0 * z₀ + (NormedSpace.exp (τ • M)) 0 1
  let f₁ : ℝ → ℂ := fun τ ↦ (NormedSpace.exp (τ • M)) 1 0 * z₀ + (NormedSpace.exp (τ • M)) 1 1
  have hf₁_ne : f₁ s ≠ 0 := by
    simpa [f₁, hexp s] using
      diskAut_den_ne_zero (su11ExpCoords_norm_sq_sub ((s : ℂ) * B) (s * Y)) hz₀
  have hdf : ∀ i j : Fin 2, HasDerivAt (fun τ : ℝ ↦ (NormedSpace.exp (τ • M)) i j)
      ((M * NormedSpace.exp (s • M)) i j) s := open scoped Matrix.Norms.Frobenius in fun i j ↦
    ({ toFun := fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X i j, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl, cont := (continuous_apply j).comp (continuous_apply i) } :
      Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_smul_const' M s)
  have hdf₀ : HasDerivAt f₀ (Complex.I * (Y : ℂ) * f₀ s + B * f₁ s) s := by
    convert ((hdf 0 0).mul_const z₀).add (hdf 0 1) using 1
    simp [f₀, f₁, M, su11LieElem_eq_matrix, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hdf₁ : HasDerivAt f₁ (conj B * f₀ s - Complex.I * (Y : ℂ) * f₁ s) s := by
    convert ((hdf 1 0).mul_const z₀).add (hdf 1 1) using 1
    simp [f₀, f₁, M, su11LieElem_eq_matrix, Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [show w = fun τ ↦ f₀ τ / f₁ τ by ext τ; simp [w, f₀, f₁, hexp τ, diskAut_apply]]
  convert hdf₀.div hdf₁ hf₁_ne using 1; field_simp [hf₁_ne]; ring
theorem riccati_const_flow_at_one {B : ℂ} {Y : ℝ} {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ 1) {u : ℝ → ℂ}
    (hu0 : u 0 = z₀) (hu : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt u (B + 2 * Complex.I * (Y : ℂ) * u s - conj B * u s ^ 2) (Icc 0 1) s) :
    u 1 = diskAut (su11ExpCoords B Y).1 (su11ExpCoords B Y).2 z₀ := by
  let w : ℝ → ℂ := fun τ ↦ diskAut (su11ExpCoords ((τ : ℂ) * B) (τ * Y)).1
    (su11ExpCoords ((τ : ℂ) * B) (τ * Y)).2 z₀
  let c : ℝ → ℂ := fun τ ↦ 2 * Complex.I * (Y : ℂ) - conj B * (u τ + w τ)
  have hu_cont : ContinuousOn u (Icc 0 1) := fun s hs ↦ (hu s hs).continuousWithinAt
  have hw_cont : ContinuousOn w (Icc 0 1) :=
    fun s _ ↦ (hasDerivAt_diskAut_su11ExpCoords hz₀ s).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_const.sub (continuousOn_const.mul (hu_cont.add hw_cont)) : ContinuousOn c _)
  let K : NNReal := ⟨max M 0, le_max_right _ _⟩
  have hlip : ∀ s ∈ Ico (0 : ℝ) 1, LipschitzOnWith K (fun z : ℂ ↦ c s * z) univ := fun s hs ↦
    LipschitzOnWith.of_dist_le_mul fun z₁ _ z₂ _ ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hM s ⟨hs.1, hs.2.le⟩).trans (le_max_left M 0))
        (norm_nonneg _)
  have hd : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (u - w) (c s * ((u - w) s)) (Ici s) s :=
    fun s hs ↦ by
      have hu' : HasDerivWithinAt u (B + 2 * Complex.I * (Y : ℂ) * u s - conj B * u s ^ 2)
          (Ici s) s := (hu s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_inf_of_inter (Iic_mem_nhds hs.2) (Subset.refl _)
          fun _ hx ↦ ⟨le_trans hs.1 hx.2, hx.1⟩)
      convert hu'.sub (hasDerivAt_diskAut_su11ExpCoords hz₀ s).hasDerivWithinAt using 1
      dsimp [c]; ring
  have heq := ODE_solution_unique_of_mem_Icc_right (g := fun _ ↦ (0 : ℂ)) hlip
    (hu_cont.sub hw_cont) hd (fun _ _ ↦ mem_univ _) continuousOn_const
    (fun s _ ↦ by simpa using hasDerivWithinAt_const s (Ici s) (0 : ℂ)) (fun _ _ ↦ mem_univ _)
    (by simp [Pi.sub_apply, hu0, w, su11ExpCoords])
  simpa [Pi.sub_apply, sub_eq_zero, w] using heq (⟨zero_le_one, le_refl 1⟩ : (1 : ℝ) ∈ Icc 0 1)
/-- Restriction `r_C(z) = (z_j)_{j ∈ C}` of a configuration `z : V → ℂ` to a motif `C`. -/
def motifRestrict {V : Type*} (C : Finset V) (z : V → ℂ) : C → ℂ := fun j ↦ z j.1
/-- Motif-supported disk automorphism map replacing `z_j` by `diskAut U V_param (z_j)`. -/
noncomputable def motifDiskAutFlow {V : Type*} (C : Finset V) (U V_param : ℂ) (z : V → ℂ) :
    V → ℂ := fun j ↦ by classical exact if j ∈ C then diskAut U V_param (z j) else z j
@[simp] theorem motifDiskAutFlow_mem {V : Type*} (C : Finset V) (U V_param : ℂ) (z : V → ℂ)
    {j : V} (hj : j ∈ C) : motifDiskAutFlow C U V_param z j = diskAut U V_param (z j) := by
  classical simp [motifDiskAutFlow, hj]
theorem koopman_motif_precomp_flow {V : Type*} (C : Finset V) {fC : (C → ℂ) → ℂ}
    (hfC : Differentiable ℂ fC) {B : ℂ} {Y : ℝ} {z₀ : V → ℂ} (hz₀ : ∀ j ∈ C, ‖z₀ j‖ ≤ 1) :
    let g : (V → ℂ) → ℂ := fun z ↦ fC (motifRestrict C z)
    let Φ : ℝ → V → ℂ := fun s ↦ motifDiskAutFlow C (su11ExpCoords ((s : ℂ) * B) (s * Y)).1
      (su11ExpCoords ((s : ℂ) * B) (s * Y)).2 z₀
    (∀ s : ℝ, HasDerivAt (fun τ ↦ g (Φ τ)) (B * wittSubsetOp C (-1) g (Φ s) +
      (2 * Complex.I * (Y : ℂ)) * wittSubsetOp C 0 g (Φ s) -
      conj B * wittSubsetOp C 1 g (Φ s)) s) ∧
      g (Φ 1) =
        fC (fun j : C ↦ diskAut (su11ExpCoords B Y).1 (su11ExpCoords B Y).2 (z₀ j.1)) := by
  classical
  intro g Φ
  refine ⟨fun s ↦ ?_, by dsimp [g, Φ]; congr 1; ext j; simp [motifRestrict, j.2]⟩
  let rΦ : ℝ → C → ℂ := fun τ j ↦ diskAut (su11ExpCoords ((τ : ℂ) * B) (τ * Y)).1
    (su11ExpCoords ((τ : ℂ) * B) (τ * Y)).2 (z₀ j.1)
  have hrΦ : ∀ τ, motifRestrict C (Φ τ) = rΦ τ := fun τ ↦ by
    ext j; simp [motifRestrict, Φ, rΦ, j.2]
  have hfC_s : HasFDerivAt fC (fderiv ℂ fC (rΦ s)) (rΦ s) := (hfC (rΦ s)).hasFDerivAt
  have hd_comp : HasDerivAt (fC ∘ rΦ) (fderiv ℂ fC (rΦ s)
      (fun j : C ↦ B + 2 * Complex.I * (Y : ℂ) * rΦ s j - conj B * rΦ s j ^ 2)) s := by
    have hdr : HasFDerivAt rΦ (ContinuousLinearMap.pi fun j : C ↦
        (ContinuousLinearMap.id ℝ ℝ).smulRight
          (B + 2 * Complex.I * (Y : ℂ) * rΦ s j - conj B * rΦ s j ^ 2)) s :=
      hasFDerivAt_pi.mpr fun j ↦ (hasDerivAt_diskAut_su11ExpCoords (hz₀ j.1 j.2) s).hasFDerivAt
    convert ((hfC_s.restrictScalars ℝ).comp s hdr).hasDerivAt using 1; simp
  rw [show (fun τ ↦ g (Φ τ)) = fC ∘ rΦ by ext τ; simp [g, hrΦ]]; convert hd_comp using 1
  rw [show (fun j : C ↦ B + 2 * Complex.I * (Y : ℂ) * rΦ s j - conj B * rΦ s j ^ 2) =
    ∑ j : C, (B + 2 * Complex.I * (Y : ℂ) * rΦ s j - conj B * rΦ s j ^ 2) •
      Pi.single j (1 : ℂ) by ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
  have hpart_j : ∀ j : C, deriv (fun w : ℂ ↦ g (coordUpdate (Φ s) j.1 w)) (Φ s j.1) =
      fderiv ℂ fC (rΦ s) (Pi.single j 1) := fun j ↦ by
    have hlin : (fun w : ℂ ↦ g (coordUpdate (Φ s) j.1 w)) = fC ∘ Function.update (rΦ s) j := by
      ext w; dsimp [g, Function.comp_apply]; congr 1; ext k; by_cases hkj : k = j
      · subst hkj; simp [motifRestrict, rΦ, Φ]
      · simp [motifRestrict, coordUpdate_ne _ _ (fun h ↦ hkj (Subtype.ext h)),
          Function.update_of_ne hkj, rΦ, Φ, k.2]
    have hupd := (hasFDerivAt_update (𝕜 := ℂ) (i := j) (rΦ s) (rΦ s j)).hasDerivAt
    have hfC_u : HasFDerivAt fC (fderiv ℂ fC (rΦ s)) (Function.update (rΦ s) j (rΦ s j)) := by
      simpa only [Function.update_eq_self] using hfC_s
    rw [hlin, show Φ s j.1 = rΦ s j by simp [Φ, rΦ, j.2],
      (hfC_u.comp_hasDerivAt (rΦ s j) hupd).deriv]
    congr 1; ext k; simp only [ContinuousLinearMap.pi_apply, Pi.single_apply]; split_ifs <;> simp
  simp only [wittSubsetOp_apply, wittCoordOp_apply, map_smul, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← C.sum_attach, Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hpart_j j, show Φ s j.1 = rΦ s j by simp [Φ, rΦ, j.2]]; norm_num; ring

/-! ### 4. Operator-theoretic deduction of the Watanabe-Strogatz transformation -/
theorem ws_initial_reparam {a b U V w : ℂ} (hab : ‖a‖ ^ 2 - ‖b‖ ^ 2 = 1)
    (hUV : ‖U‖ ^ 2 - ‖V‖ ^ 2 = 1) (hw : ‖w‖ ≤ 1) :
    let u := a * U + conj b * V; let v := b * U + conj a * V
    ‖u‖ ^ 2 - ‖v‖ ^ 2 = 1 ∧ diskAut U V (diskAut a b w) = diskAut u v w := by
  intro u v; refine ⟨?_, by rw [diskAut_comp hab hw]; congr 1 <;> [dsimp [u]; dsimp [v]] <;> ring⟩
  simp only [u, v, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] at hab hUV ⊢
  nlinarith
theorem diskAut_eq_wsMap {u v : ℂ} (huv : ‖u‖ ^ 2 - ‖v‖ ^ 2 = 1) (w : ℂ) :
    let Z := v / conj u; let ζ := u / conj u
    ‖Z‖ < 1 ∧ ‖ζ‖ = 1 ∧ diskAut u v w = wsMap Z ζ w := by
  intro Z ζ; have hu0 : u ≠ 0 := by intro h; simp [h] at huv; linarith [sq_nonneg ‖v‖]
  have hcu0 : conj u ≠ 0 := star_ne_zero.mpr hu0
  refine ⟨by rw [norm_div, Complex.norm_conj, div_lt_one (norm_pos_iff.mpr hu0)]
             nlinarith [norm_nonneg u, norm_nonneg v],
    by rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hu0)], ?_⟩
  simp only [diskAut_apply, wsMap_apply, Z, ζ, map_div₀, conj_conj]
  rw [show u / conj u * w + v / conj u = (u * w + v) / conj u by field_simp [hcu0],
    show 1 + u / conj u * (conj v / u) * w = (conj v * w + conj u) / conj u by
      field_simp [hu0, hcu0]; ring, div_div_div_cancel_right₀ hcu0]
theorem diskAut_halfAngle_eq_wsMap {Z : ℂ} (hZ : ‖Z‖ < 1) (φ : ℝ) (w : ℂ) :
    let s := Real.sqrt (1 - ‖Z‖ ^ 2)
    let u := Complex.exp (Complex.I * (φ : ℂ) / 2) / (s : ℂ)
    let v := Complex.exp (-Complex.I * (φ : ℂ) / 2) * Z / (s : ℂ)
    let ζ := Complex.exp (Complex.I * (φ : ℂ))
    ‖u‖ ^ 2 - ‖v‖ ^ 2 = 1 ∧ diskAut u v w = wsMap Z ζ w := by
  intro s u v ζ; have hs_pos : 0 < 1 - ‖Z‖ ^ 2 := by nlinarith [norm_nonneg Z]
  have hsc0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hs_pos))
  have hne : ∀ c : ℝ, ‖Complex.exp (Complex.I * (c : ℂ))‖ = 1 := fun c ↦ by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I c
  have huv : ‖u‖ ^ 2 - ‖v‖ ^ 2 = 1 := by
    simp only [u, v, norm_div, norm_mul, show Complex.I * (φ : ℂ) / 2 =
      Complex.I * ((φ / 2 : ℝ) : ℂ) by push_cast; ring, show -Complex.I * (φ : ℂ) / 2 =
      Complex.I * ((-φ / 2 : ℝ) : ℂ) by push_cast; ring, hne, one_mul, Complex.norm_real, div_pow]
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
      show s ^ 2 = 1 - ‖Z‖ ^ 2 from Real.sq_sqrt hs_pos.le]; field_simp [ne_of_gt hs_pos]
  have hconju : conj u = Complex.exp (-Complex.I * (φ : ℂ) / 2) / (s : ℂ) := by
    simp only [u, map_div₀, ← Complex.exp_conj, conj_ofReal, map_mul, conj_I, map_ofNat]
  have hZ_eq : v / conj u = Z := by rw [hconju]; dsimp [v]; field_simp [hsc0, Complex.exp_ne_zero]
  have hζ : u / conj u = ζ := by
    rw [hconju]; dsimp [u, ζ]; rw [div_div_div_cancel_right₀ hsc0, ← Complex.exp_sub]
    congr 1; ring
  have hws := (diskAut_eq_wsMap huv w).2.2; rw [hZ_eq, hζ] at hws; exact ⟨huv, hws⟩
private theorem exp_add_one_ne_zero_and_cayley {α : ℝ} (hc : Real.cos (α / 2) ≠ 0) :
    Complex.exp (Complex.I * (α : ℂ)) + 1 ≠ 0 ∧
      (Complex.exp (Complex.I * (α : ℂ)) - 1) / (Complex.exp (Complex.I * (α : ℂ)) + 1) =
        Complex.I * (Real.tan (α / 2) : ℂ) := by
  let β : ℝ := α / 2; let e := Complex.exp ((β : ℂ) * Complex.I)
  let em := Complex.exp (-(β : ℂ) * Complex.I)
  have he : Complex.exp (Complex.I * (α : ℂ)) = e * e := by
    dsimp [e, β]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h1 : e * em = 1 := by dsimp [e, em]; rw [← Complex.exp_add]; simp
  have he_eu : e = (Real.cos β : ℂ) + (Real.sin β : ℂ) * Complex.I := by
    simp [e, Complex.exp_mul_I]
  have hem_eu : em = (Real.cos β : ℂ) - (Real.sin β : ℂ) * Complex.I := by
    simp [em, Complex.exp_mul_I]; ring
  have hnum : Complex.exp (Complex.I * (α : ℂ)) - 1 = e * (2 * Complex.I * (Real.sin β : ℂ)) := by
    rw [he, ← h1]; linear_combination e * he_eu - e * hem_eu
  have hden : Complex.exp (Complex.I * (α : ℂ)) + 1 = e * (2 * (Real.cos β : ℂ)) := by
    rw [he, ← h1]; linear_combination e * he_eu + e * hem_eu
  have hc0 : (Real.cos β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  refine ⟨by rw [hden]; exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero two_ne_zero hc0),
    ?_⟩
  change _ = Complex.I * (Real.tan β : ℂ)
  rw [hnum, hden, mul_div_mul_left _ _ (Complex.exp_ne_zero _), Real.tan_eq_sin_div_cos,
    Complex.ofReal_div]; field_simp [hc0]
theorem ws_real_tan_half_eq {ρ Θ Ψ ψ θ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hθ_cos : Real.cos ((θ - Θ) / 2) ≠ 0) (hψ_cos : Real.cos ((ψ - Ψ) / 2) ≠ 0)
    (hws : Complex.exp (Complex.I * (θ : ℂ)) =
      wsMap (-(ρ : ℂ) * Complex.exp (Complex.I * (Θ : ℂ)))
        (Complex.exp (Complex.I * ((Θ - Ψ : ℝ) : ℂ))) (Complex.exp (Complex.I * (ψ : ℂ)))) :
    let γ := 2 * ρ / (1 + ρ ^ 2)
    0 ≤ γ ∧ γ < 1 ∧
      Real.tan ((θ - Θ) / 2) = Real.sqrt ((1 + γ) / (1 - γ)) * Real.tan ((ψ - Ψ) / 2) := by
  intro γ; have h1p : 0 < 1 + ρ ^ 2 := by positivity
  refine ⟨div_nonneg (by linarith) h1p.le, by
    rw [div_lt_one h1p]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hρ1))], ?_⟩
  let u := Complex.exp (Complex.I * ((ψ - Ψ : ℝ) : ℂ))
  let v := Complex.exp (Complex.I * ((θ - Θ : ℝ) : ℂ))
  have hu_norm : ‖u‖ = 1 := by simpa [u, mul_comm] using Complex.norm_exp_ofReal_mul_I (ψ - Ψ)
  have hden_u : 1 - (ρ : ℂ) * u ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0, hu_norm, mul_one] at hn
    linarith
  have hv_eq : v = (u - (ρ : ℂ)) / (1 - (ρ : ℂ) * u) := by
    have hesub : ∀ a b : ℝ, Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (a : ℂ)) / Complex.exp (Complex.I * (b : ℂ)) :=
      fun a b ↦ by push_cast; rw [mul_sub, Complex.exp_sub]
    have hceΘ : conj (Complex.exp (Complex.I * (Θ : ℂ))) =
        (Complex.exp (Complex.I * (Θ : ℂ)))⁻¹ := by
      rw [← Complex.exp_conj, ← Complex.exp_neg]; congr 1; simp
    dsimp only [u, v]
    rw [hesub θ Θ, hws, wsMap_apply, hesub Θ Ψ, hesub ψ Ψ, map_mul, map_neg, conj_ofReal, hceΘ]
    field_simp [Complex.exp_ne_zero]; ring
  obtain ⟨_, htan_θ⟩ := exp_add_one_ne_zero_and_cayley hθ_cos
  obtain ⟨hu_add1, htan_ψ⟩ := exp_add_one_ne_zero_and_cayley hψ_cos
  change (v - 1) / (v + 1) = _ at htan_θ; change u + 1 ≠ 0 at hu_add1
  change (u - 1) / (u + 1) = _ at htan_ψ
  have h1mρ : (1 : ℂ) - (ρ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (ne_of_lt hρ1).symm)
  have hcayley : (v - 1) / (v + 1) = (((1 + ρ) / (1 - ρ) : ℝ) : ℂ) * ((u - 1) / (u + 1)) := by
    rw [hv_eq, show (u - (ρ : ℂ)) / (1 - (ρ : ℂ) * u) - 1 =
        ((1 + (ρ : ℂ)) * (u - 1)) / (1 - (ρ : ℂ) * u) by rw [div_sub_one hden_u]; congr 1; ring,
      show (u - (ρ : ℂ)) / (1 - (ρ : ℂ) * u) + 1 =
        ((1 - (ρ : ℂ)) * (u + 1)) / (1 - (ρ : ℂ) * u) by rw [div_add_one hden_u]; congr 1; ring,
      div_div_div_cancel_right₀ hden_u]; push_cast; field_simp [h1mρ, hu_add1]
  rw [htan_θ, htan_ψ] at hcayley; have him := congrArg Complex.im hcayley
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im] at him
  rw [show (1 + γ) / (1 - γ) = ((1 + ρ) / (1 - ρ)) ^ 2 by
      dsimp [γ]; rw [one_add_div (ne_of_gt h1p), one_sub_div (ne_of_gt h1p),
        div_div_div_cancel_right₀ (ne_of_gt h1p), div_pow]; congr 1 <;> ring,
    Real.sqrt_sq (div_nonneg (by linarith) (sub_pos.mpr hρ1).le)]; linarith

end Papers.arxiv_2607_02617
