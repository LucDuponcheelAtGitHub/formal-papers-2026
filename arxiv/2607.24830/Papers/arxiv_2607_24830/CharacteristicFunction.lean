module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taebong Kim, Youngsik Hong, Minsik Kim,
   Sunyoung Choi, Jaewon Jang, Minseo Kim, "A Numerical Realization of Suzuki's
   Weil-Quadratic-Form Operator: The Archimedean Spectral Law, its Universality, and an Operator
   Form of Weil's Positivity Criterion", arXiv:2607.24830 (v3),
   https://arxiv.org/abs/2607.24830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24830.FiniteElement
public import Papers.arxiv_2607_24830.PrimeSymbolShift
public import PaperLib.Analysis.Fourier.PaleyWienerEntire
public import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
public import Mathlib.Analysis.Complex.JensenFormula

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deficiency Element Reduction, Suzuki Characteristic Function, and Zero-Density Constraint

Formalizes Result R8 from Kim, Hong, Kim, Choi, Jang, and Kim (`arXiv:2607.24830v3`, Section 3.9)
under standard Lean axioms:

1. **Deficiency element reduction and discrete shifted FEM system**: `deficiency_ibp_identity` and
   `deficiency_adjoint_pairing_eq`; `femShiftedMatrix`, `femExpWeakLoad`, `femExpNodalLoad`,
   `femDeficiencyVec`, and `femDeficiencyFun`; Galerkin equivalence, symmetry, positive
   definiteness below `femLowestEig`, unique solvability of `(Q - lam M) v = b`, and conformal
   `H₀¹(-a, a)` lifting into `suzukiCharFun`.
2. **Suzuki characteristic function `W(a, θ; z)` and Paley–Wiener / Jensen constraint**:
   `suzukiCharFun`, `intervalIntegral_mul_exp_eq_angularInvFourier`, entireness, exponential-type
   `a` bound, zero-set invariance under `e^{φ(a, z)}` (`exp_mul_suzukiCharFun_eq_zero_iff`),
   explicit model deficiency evaluation `suzukiCharFun_exp_pi` (`W(a, π; z) = -4i sinh(a) cos(az)`
   with `W(a, π; 0) ≠ 0` and lattice zeros of spacing `π / a`), Jensen zero-count bounds, exact
   real-zero counting `modelCharFunZeroCount` on `[-R, R]` with density limit `a / π` as `R → ∞`,
   connection to `Complex.zetaZeroCount` (`riemannMeanZeroDensity`, `N(T) / T ~ log T / (2π)`),
   and `a → ∞` divergence of the zero-density ratio against both `N(T) / T` and `log T / (2π)`.

## Source correspondence (`arXiv:2607.24830v3`)

* Section 3.9 (Result R8 & constraint on Corollary 1.6): `deficiency_ibp_identity` through
  `eventually_modelCharFunZeroDensity_div_log_gt`.
-/

public section

namespace Papers.arxiv_2607_24830

open Asymptotics Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped BigOperators Interval Matrix Topology

/-! ### Deficiency Element Reduction and Discrete Shifted FEM System -/

section DeficiencyElementReduction

/-- Deficiency integration-by-parts identity: for `0 < a`, `w ∈ H¹(-a, a; ℂ)`
solving `w' = sign * w` on `(-a, a)`, and `u ∈ H₀¹(-a, a; ℂ)`,
`∫_{-a}^a w(x) star(u'(x)) dx = - sign * ∫_{-a}^a w(x) star(u(x)) dx`. -/
theorem deficiency_ibp_identity {a : ℝ} (ha : 0 < a) (sign : ℝ) {w u : ℝ → ℂ}
    (hw : TauCeti.IsInH1Interval (-a) a w) (hu : TauCeti.IsInH1ZeroInterval (-a) a u)
    (hode : ∀ x ∈ Set.Ioo (-a) a, deriv w x = (sign : ℂ) * w x) :
    ∫ x in (-a)..a, w x * star (deriv u x) =
      -((sign : ℂ) * ∫ x in (-a)..a, w x * star (u x)) := by
  have haa : -a ≤ a := by linarith
  have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star haa hw hu.isInH1Interval
  simp only [hu.left_eq_zero, hu.right_eq_zero, star_zero, mul_zero, sub_self] at hibp
  rw [eq_neg_of_add_eq_zero_right hibp, intervalIntegral.integral_of_le haa,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.setIntegral_congr_fun
      measurableSet_Ioo (fun x hx ↦ by rw [hode x hx]),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le haa]
  simp_rw [mul_assoc]; rw [intervalIntegral.integral_const_mul]

/-- Adjoint pairing consequence of `deficiency_ibp_identity` for `D_a = i d/dx`: if
`w' = sign * w` on `(-a, a)`, then `⟨i u', w⟩_{L²} = ⟨u, sign * i w⟩_{L²}` for
`u ∈ H₀¹(-a, a; ℂ)`. -/
theorem deficiency_adjoint_pairing_eq {a : ℝ} (ha : 0 < a) (sign : ℝ) {w u : ℝ → ℂ}
    (hw : TauCeti.IsInH1Interval (-a) a w) (hu : TauCeti.IsInH1ZeroInterval (-a) a u)
    (hode : ∀ x ∈ Set.Ioo (-a) a, deriv w x = (sign : ℂ) * w x) :
    ∫ x in (-a)..a, (Complex.I * deriv u x) * star (w x) =
      ∫ x in (-a)..a, u x * star ((sign : ℂ) * Complex.I * w x) := by
  have haa : -a ≤ a := by linarith
  have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star haa hu.isInH1Interval hw
  simp only [hu.left_eq_zero, hu.right_eq_zero, zero_mul, sub_self] at hibp
  rw [show (∫ x in (-a)..a, (Complex.I * deriv u x) * star (w x)) =
      Complex.I * ∫ x in (-a)..a, deriv u x * star (w x) from by
      simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul Complex.I _,
    eq_neg_of_add_eq_zero_left hibp,
    show (∫ x in (-a)..a, u x * star (deriv w x)) =
      (sign : ℂ) * ∫ x in (-a)..a, u x * star (w x) from by
      rw [intervalIntegral.integral_of_le haa, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦
          show u x * star (deriv w x) = (sign : ℂ) * (u x * star (w x)) by
            rw [hode x hx, star_mul, Complex.star_def, Complex.conj_ofReal]; ring),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le haa,
        intervalIntegral.integral_const_mul],
    show (∫ x in (-a)..a, u x * star ((sign : ℂ) * Complex.I * w x)) =
      -((sign : ℂ) * Complex.I) * ∫ x in (-a)..a, u x * star (w x) from by
      simp_rw [show ∀ x : ℝ, u x * star ((sign : ℂ) * Complex.I * w x) =
        -((sign : ℂ) * Complex.I) * (u x * star (w x)) from fun x ↦ by
          rw [star_mul, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]; ring]
      exact intervalIntegral.integral_const_mul _ _]
  ring

/-- Shifted `P₁` finite-element operator matrix `Q - λ M` on `(-a, a)` for `T_a = A_a - λ I`. -/
noncomputable def femShiftedMatrix (g : ℝ → ℝ) (a lam : ℝ) (N : ℕ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  femStiffnessMatrix g a N - lam • femMassMatrix a N
/-- Definitional unfolding of `femShiftedMatrix`. -/
theorem femShiftedMatrix_def (g : ℝ → ℝ) (a lam : ℝ) (N : ℕ) :
    femShiftedMatrix g a lam N = femStiffnessMatrix g a N - lam • femMassMatrix a N := by rfl
/-- Entrywise evaluation formula for `femShiftedMatrix`. -/
@[simp, grind =]
theorem femShiftedMatrix_apply (g : ℝ → ℝ) (a lam : ℝ) (N : ℕ) (i j : Fin (N - 1)) :
    femShiftedMatrix g a lam N i j =
      femStiffnessMatrix g a N i j - lam * femMassMatrix a N i j := by
  rw [femShiftedMatrix_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

/-- Weak-form exponential load vector `b_i = ∫_{-a}^a exp(sign * x) φ_i(x) dx` for `e^{±x}`. -/
noncomputable def femExpWeakLoad (a sign : ℝ) (N : ℕ) : Fin (N - 1) → ℝ :=
  fun i ↦ ∫ x in (-a)..a, Real.exp (sign * x) * femHatFun a N i x
/-- Definitional unfolding of `femExpWeakLoad`. -/
theorem femExpWeakLoad_def (a sign : ℝ) (N : ℕ) :
    femExpWeakLoad a sign N =
      fun i ↦ ∫ x in (-a)..a, Real.exp (sign * x) * femHatFun a N i x := by rfl
/-- Entrywise evaluation formula for `femExpWeakLoad`. -/
@[simp, grind =]
theorem femExpWeakLoad_apply (a sign : ℝ) (N : ℕ) (i : Fin (N - 1)) :
    femExpWeakLoad a sign N i =
      ∫ x in (-a)..a, Real.exp (sign * x) * femHatFun a N i x := by rfl

/-- Nodal-interpolant exponential load vector `M *ᵥ (j ↦ exp(sign * x_{j+1}))`. -/
noncomputable def femExpNodalLoad (a sign : ℝ) (N : ℕ) : Fin (N - 1) → ℝ :=
  femMassMatrix a N *ᵥ fun j ↦ Real.exp (sign * femNode a N (j.1 + 1))
/-- Definitional unfolding of `femExpNodalLoad`. -/
theorem femExpNodalLoad_def (a sign : ℝ) (N : ℕ) :
    femExpNodalLoad a sign N =
      femMassMatrix a N *ᵥ fun j ↦ Real.exp (sign * femNode a N (j.1 + 1)) := by rfl
/-- Entrywise evaluation formula for `femExpNodalLoad`. -/
@[simp, grind =]
theorem femExpNodalLoad_apply (a sign : ℝ) (N : ℕ) (i : Fin (N - 1)) :
    femExpNodalLoad a sign N i =
      ∑ j : Fin (N - 1), femMassMatrix a N i j * Real.exp (sign * femNode a N (j.1 + 1)) := by
  rw [femExpNodalLoad_def, Matrix.mulVec, dotProduct]

private lemma realWeilBilinearForm_femSum {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hg : Continuous g)
    (N : ℕ) (u v : Fin (N - 1) → ℝ) :
    realWeilBilinearForm g a (fun x ↦ ∑ i, u i * femHatFun a N i x)
        (fun x ↦ ∑ j, v j * femHatFun a N j x) =
      dotProduct u (femStiffnessMatrix g a N *ᵥ v) := by
  classical
  let φ : Fin (N - 1) → ℝ → ℂ := fun i x ↦ (femHatFun a N i x : ℂ)
  have hφ : ∀ i, TauCeti.IsInH1ZeroInterval (-a) a (φ i) := fun i ↦
    (isInRealH1Zero_iff a _).mp (isInRealH1Zero_femHatFun ha (by have := i.isLt; omega) i)
  have hH1 : ∀ (s : Finset (Fin (N - 1))) (c : Fin (N - 1) → ℝ),
      TauCeti.IsInH1ZeroInterval (-a) a (fun x ↦ ∑ i ∈ s, ((c i : ℂ) • φ i) x) := by
    intro s c; induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (TauCeti.isInH1ZeroInterval_zero (-a) a : TauCeti.IsInH1ZeroInterval (-a) a 0)
    | insert i s hi ih =>
      rw [show (fun x ↦ ∑ k ∈ insert i s, ((c k : ℂ) • φ k) x) = ((c i : ℂ) • φ i) +
          fun x ↦ ∑ k ∈ s, ((c k : ℂ) • φ k) x from funext fun _ ↦ Finset.sum_insert hi]
      exact ((hφ i).const_smul (c i : ℂ)).add ih
  have hL : ∀ (s : Finset (Fin (N - 1))) (c : Fin (N - 1) → ℝ) (w : ℝ → ℂ),
      TauCeti.IsInH1ZeroInterval (-a) a w →
      weilBilinearForm g a (fun x ↦ ∑ i ∈ s, ((c i : ℂ) • φ i) x) w =
        ∑ i ∈ s, (c i : ℂ) * weilBilinearForm g a (φ i) w := by
    intro s c w hw; induction s using Finset.induction_on with
    | empty => simp [weilBilinearForm_apply]
    | insert i s hi ih =>
      rw [show (fun x ↦ ∑ k ∈ insert i s, ((c k : ℂ) • φ k) x) = ((c i : ℂ) • φ i) +
          fun x ↦ ∑ k ∈ s, ((c k : ℂ) • φ k) x from funext fun _ ↦ Finset.sum_insert hi,
        weilBilinearForm_add_left ha hg ((hφ i).const_smul _) (hH1 s c) hw,
        weilBilinearForm_smul_left, ih, Finset.sum_insert hi]
  have hR : ∀ (s : Finset (Fin (N - 1))) (w : ℝ → ℂ) (c : Fin (N - 1) → ℝ),
      TauCeti.IsInH1ZeroInterval (-a) a w →
      weilBilinearForm g a w (fun x ↦ ∑ j ∈ s, ((c j : ℂ) • φ j) x) =
        ∑ j ∈ s, (c j : ℂ) * weilBilinearForm g a w (φ j) := by
    intro s w c hw; induction s using Finset.induction_on with
    | empty => simp [weilBilinearForm_apply]
    | insert j s hj ih =>
      rw [show (fun x ↦ ∑ k ∈ insert j s, ((c k : ℂ) • φ k) x) = ((c j : ℂ) • φ j) +
          fun x ↦ ∑ k ∈ s, ((c k : ℂ) • φ k) x from funext fun _ ↦ Finset.sum_insert hj,
        weilBilinearForm_add_right ha hg hw ((hφ j).const_smul _) (hH1 s c),
        weilBilinearForm_smul_right, Complex.star_def, Complex.conj_ofReal, ih,
        Finset.sum_insert hj]
  apply Complex.ofReal_injective
  rw [realWeilBilinearForm_eq_re,
    show (fun x : ℝ ↦ ((∑ i : Fin (N - 1), u i * femHatFun a N i x : ℝ) : ℂ)) =
      fun x ↦ ∑ i : Fin (N - 1), ((u i : ℂ) • φ i) x from funext fun _ ↦ by simp [φ],
    show (fun x : ℝ ↦ ((∑ j : Fin (N - 1), v j * femHatFun a N j x : ℝ) : ℂ)) =
      fun x ↦ ∑ j : Fin (N - 1), ((v j : ℂ) • φ j) x from funext fun _ ↦ by simp [φ],
    hL Finset.univ u _ (hH1 Finset.univ v)]
  simp_rw [hR Finset.univ _ v (hφ _)]; dsimp only [φ]
  simp_rw [← realWeilBilinearForm_eq_re]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1; simp only [dotProduct, Matrix.mulVec, femStiffnessMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- **Galerkin bilinear equivalence** for `femShiftedMatrix`:
`u ⬝ᵥ ((Q - λ M) *ᵥ v) = Q_W^a(∑ u_i φ_i, ∑ v_j φ_j) - λ (u ⬝ᵥ (M *ᵥ v))`. -/
theorem dotProduct_mulVec_femShiftedMatrix {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hg : Continuous g) (lam : ℝ) (N : ℕ) (u v : Fin (N - 1) → ℝ) :
    dotProduct u (femShiftedMatrix g a lam N *ᵥ v) =
      realWeilBilinearForm g a (fun x ↦ ∑ i, u i * femHatFun a N i x)
        (fun x ↦ ∑ j, v j * femHatFun a N j x) -
        lam * dotProduct u (femMassMatrix a N *ᵥ v) := by
  rw [femShiftedMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, realWeilBilinearForm_femSum ha hg N u v]

private lemma intervalIntegral_finset_sum_aux {ι : Type*} {a b : ℝ} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs_int : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : IntervalIntegrable (fun x : ℝ ↦ ∑ j ∈ s, f j x) volume a b := by
      clear ih hi hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert j t hj iht =>
        simp only [Finset.sum_insert hj]
        exact (hs_int j (Finset.mem_insert_self j t)).add
          (iht fun k hk ↦ hs_int k (Finset.mem_insert_of_mem hk))
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum, ih hs_int]

/-- Weak-load pairing identity:
`u ⬝ᵥ femExpWeakLoad a sign N = ∫_{-a}^a (∑ u_i φ_i)(x) e^{sign x} dx`. -/
theorem dotProduct_femExpWeakLoad (a sign : ℝ) (N : ℕ) (u : Fin (N - 1) → ℝ) :
    dotProduct u (femExpWeakLoad a sign N) =
      ∫ x in (-a)..a, (∑ i : Fin (N - 1), u i * femHatFun a N i x) * Real.exp (sign * x) := by
  have hint : ∀ i : Fin (N - 1), IntervalIntegrable
      (fun x : ℝ ↦ ((u i * (Real.exp (sign * x) * femHatFun a N i x) : ℝ) : ℂ)) volume (-a) a :=
    fun i ↦ (Complex.continuous_ofReal.comp (continuous_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_femHatFun a N i)))).intervalIntegrable (-a) a
  apply Complex.ofReal_injective; rw [dotProduct, Complex.ofReal_sum]
  simp_rw [femExpWeakLoad_apply, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_ofReal]
  rw [← intervalIntegral_finset_sum_aux Finset.univ _ fun i _ ↦ hint i]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [← Complex.ofReal_sum, Finset.sum_mul]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Symmetry of `femShiftedMatrix g a lam N` when `g` is continuous and even. -/
theorem isSymm_femShiftedMatrix {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hg : Continuous g)
    (hgeven : ∀ t, g (-t) = g t) (lam : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    (femShiftedMatrix g a lam N).IsSymm := Matrix.IsSymm.ext fun i j ↦ by
  have hQ := (congrFun (congrFun (isSymm_femStiffnessMatrix ha hg hgeven hN).eq j) i).symm
  have hM := (congrFun (congrFun (isSymm_femMassMatrix a N).eq j) i).symm
  simp only [Matrix.transpose_apply] at hQ hM
  rw [femShiftedMatrix_apply, femShiftedMatrix_apply, hQ, hM]

/-- Positive definiteness of `Q - λ M` below the lowest discrete eigenvalue: for `0 < a`,
continuous even `g`, `2 ≤ N`, and `lam < femLowestEig g a N`, `femShiftedMatrix g a lam N` is
positive definite. -/
theorem posDef_femShiftedMatrix_of_lt_femLowestEig {g : ℝ → ℝ} {a lam : ℝ} (ha : 0 < a)
    (hg : Continuous g) (hgeven : ∀ t, g (-t) = g t) {N : ℕ} (hN : 2 ≤ N)
    (hlam : lam < femLowestEig g a N) : (femShiftedMatrix g a lam N).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_femShiftedMatrix ha hg hgeven lam hN))
    fun c hc ↦ ?_
  rw [star_trivial, dotProduct_mulVec_femShiftedMatrix ha hg lam N c c,
    realWeilBilinearForm_femSum ha hg N c c]
  have hm : 0 < dotProduct c (femMassMatrix a N *ᵥ c) := by
    simpa only [star_trivial] using (posDef_femMassMatrix ha hN).dotProduct_mulVec_pos hc
  linarith [(lt_div_iff₀ hm).mp (hlam.trans_le (by
    rw [femLowestEig_def, ← femRayleighQuotient_femLift ha hg N c]
    exact csInf_le (bddBelow_femRayleighQuotient ha hg hN) ⟨c, hc, rfl⟩))]

/-- Invertibility (`IsUnit det`) of `femShiftedMatrix g a lam N` for
`lam < femLowestEig g a N`. -/
theorem isUnit_det_femShiftedMatrix_of_lt_femLowestEig {g : ℝ → ℝ} {a lam : ℝ} (ha : 0 < a)
    (hg : Continuous g) (hgeven : ∀ t, g (-t) = g t) {N : ℕ} (hN : 2 ≤ N)
    (hlam : lam < femLowestEig g a N) : IsUnit (femShiftedMatrix g a lam N).det :=
  IsUnit.mk0 _ (posDef_femShiftedMatrix_of_lt_femLowestEig ha hg hgeven hN hlam).det_pos.ne'

/-- Unique solvability of the discrete deficiency system `(Q - λ M) v = b` whenever
`lam < femLowestEig g a N`. -/
theorem existsUnique_mulVec_femShiftedMatrix_eq {g : ℝ → ℝ} {a lam : ℝ} (ha : 0 < a)
    (hg : Continuous g) (hgeven : ∀ t, g (-t) = g t) {N : ℕ} (hN : 2 ≤ N)
    (hlam : lam < femLowestEig g a N) (b : Fin (N - 1) → ℝ) :
    ∃! v : Fin (N - 1) → ℝ, femShiftedMatrix g a lam N *ᵥ v = b := by
  have hdet := isUnit_det_femShiftedMatrix_of_lt_femLowestEig ha hg hgeven hN hlam
  refine ⟨(femShiftedMatrix g a lam N)⁻¹ *ᵥ b,
    by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet],
    fun v hv ↦ (posDef_femShiftedMatrix_of_lt_femLowestEig ha hg hgeven hN hlam).mulVec_injective
      (by simp [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet])⟩

/-- Nodal coefficient vector `(Q - λ M)⁻¹ *ᵥ femExpNodalLoad a sign N` solving the discrete
deficiency equation `(Q - λ M) v = M e^{sign * x}`. -/
noncomputable def femDeficiencyVec (g : ℝ → ℝ) (a lam sign : ℝ) (N : ℕ) : Fin (N - 1) → ℝ :=
  (femShiftedMatrix g a lam N)⁻¹ *ᵥ femExpNodalLoad a sign N
/-- Definitional unfolding of `femDeficiencyVec`. -/
theorem femDeficiencyVec_def (g : ℝ → ℝ) (a lam sign : ℝ) (N : ℕ) :
    femDeficiencyVec g a lam sign N =
      (femShiftedMatrix g a lam N)⁻¹ *ᵥ femExpNodalLoad a sign N := by rfl
/-- Pointwise evaluation formula for `femDeficiencyVec`. -/
@[simp, grind =]
theorem femDeficiencyVec_apply (g : ℝ → ℝ) (a lam sign : ℝ) (N : ℕ) (i : Fin (N - 1)) :
    femDeficiencyVec g a lam sign N i =
      ((femShiftedMatrix g a lam N)⁻¹ *ᵥ femExpNodalLoad a sign N) i := by rfl

/-- When `lam < femLowestEig g a N`, `femDeficiencyVec` solves
`femShiftedMatrix g a lam N *ᵥ femDeficiencyVec g a lam sign N = femExpNodalLoad a sign N`. -/
theorem mulVec_femDeficiencyVec {g : ℝ → ℝ} {a lam : ℝ} (ha : 0 < a)
    (hg : Continuous g) (hgeven : ∀ t, g (-t) = g t) (sign : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hlam : lam < femLowestEig g a N) :
    femShiftedMatrix g a lam N *ᵥ femDeficiencyVec g a lam sign N = femExpNodalLoad a sign N := by
  have hdet := isUnit_det_femShiftedMatrix_of_lt_femLowestEig ha hg hgeven hN hlam
  rw [femDeficiencyVec_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Conforming `P₁` finite-element deficiency function lifted from `femDeficiencyVec`. -/
noncomputable def femDeficiencyFun (g : ℝ → ℝ) (a lam sign : ℝ) (N : ℕ) : ℝ → ℂ :=
  femLift a N (femDeficiencyVec g a lam sign N)
/-- Definitional unfolding of `femDeficiencyFun`. -/
theorem femDeficiencyFun_def (g : ℝ → ℝ) (a lam sign : ℝ) (N : ℕ) :
    femDeficiencyFun g a lam sign N = femLift a N (femDeficiencyVec g a lam sign N) := by rfl
/-- Pointwise evaluation formula for `femDeficiencyFun`. -/
@[simp, grind =]
theorem femDeficiencyFun_apply (g : ℝ → ℝ) (a lam sign : ℝ) (N : ℕ) (x : ℝ) :
    femDeficiencyFun g a lam sign N x = femLift a N (femDeficiencyVec g a lam sign N) x := by rfl

/-- The lifted discrete deficiency function `femDeficiencyFun` belongs to `H₀¹(-a, a; ℂ)`. -/
theorem isInH1Zero_femDeficiencyFun (g : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (lam sign : ℝ)
    {N : ℕ} (hN : 2 ≤ N) :
    TauCeti.IsInH1ZeroInterval (-a) a (femDeficiencyFun g a lam sign N) :=
  isInH1Zero_femLift ha hN (femDeficiencyVec g a lam sign N)

end DeficiencyElementReduction

/-! ### Suzuki Characteristic Function `W(a, θ; z)`, Exponential Type, and Jensen Bound -/

section SuzukiCharacteristicFunction

/-- Suzuki characteristic function `W(a, θ; z)`:
`W(a, θ; z) = (z - i) ∫_{-a}^a v_+(x) e^{izx} dx + e^{iθ} (z + i) ∫_{-a}^a v_-(x) e^{izx} dx`. -/
noncomputable def suzukiCharFun (a : ℝ) (vPos vNeg : ℝ → ℂ) (θ : ℝ) (z : ℂ) : ℂ :=
  (z - Complex.I) * (∫ x in (-a)..a, vPos x * Complex.exp (Complex.I * z * (x : ℂ))) +
    Complex.exp (Complex.I * (θ : ℂ)) * (z + Complex.I) *
      (∫ x in (-a)..a, vNeg x * Complex.exp (Complex.I * z * (x : ℂ)))
/-- Definitional unfolding of `suzukiCharFun`. -/
theorem suzukiCharFun_def (a : ℝ) (vPos vNeg : ℝ → ℂ) (θ : ℝ) (z : ℂ) :
    suzukiCharFun a vPos vNeg θ z =
      (z - Complex.I) * (∫ x in (-a)..a, vPos x * Complex.exp (Complex.I * z * (x : ℂ))) +
        Complex.exp (Complex.I * (θ : ℂ)) * (z + Complex.I) *
          (∫ x in (-a)..a, vNeg x * Complex.exp (Complex.I * z * (x : ℂ))) := by rfl
/-- Pointwise evaluation formula for `suzukiCharFun`. -/
@[simp, grind =]
theorem suzukiCharFun_apply (a : ℝ) (vPos vNeg : ℝ → ℂ) (θ : ℝ) (z : ℂ) :
    suzukiCharFun a vPos vNeg θ z =
      (z - Complex.I) * (∫ x in (-a)..a, vPos x * Complex.exp (Complex.I * z * (x : ℂ))) +
        Complex.exp (Complex.I * (θ : ℂ)) * (z + Complex.I) *
          (∫ x in (-a)..a, vNeg x * Complex.exp (Complex.I * z * (x : ℂ))) := by rfl

/-- Fourier-transform bridge identifying `∫ x in (-a)..a, v x * exp(i z x)` with
`MeasureTheory.angularInvFourier (zeroExtend a v) z`. -/
theorem intervalIntegral_mul_exp_eq_angularInvFourier {a : ℝ} (ha : 0 < a)
    (v : ℝ → ℂ) (z : ℂ) :
    (∫ x in (-a)..a, v x * Complex.exp (Complex.I * z * (x : ℂ))) =
      MeasureTheory.angularInvFourier (zeroExtend a v) z := by
  rw [MeasureTheory.angularInvFourier_apply,
    show (fun x : ℝ ↦ zeroExtend a v x * Complex.exp (Complex.I * (x : ℂ) * z)) =
      (Set.Icc (-a) a).indicator (fun x : ℝ ↦ v x * Complex.exp (Complex.I * z * (x : ℂ))) from by
        ext x; by_cases hx : x ∈ Set.Icc (-a) a
        · simp only [zeroExtend_apply, Set.indicator_of_mem hx]; ring_nf
        · simp [zeroExtend_apply, hx],
    MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]

private lemma integrable_zeroExtend {a : ℝ} {v : ℝ → ℂ} (hv : ContinuousOn v (Set.Icc (-a) a)) :
    Integrable (zeroExtend a v) volume :=
  (show zeroExtend a v = (Set.Icc (-a) a).indicator v from funext fun _ ↦ rfl) ▸
    (hv.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc

private lemma ae_zero_zeroExtend (a : ℝ) (v : ℝ → ℂ) :
    ∀ᵐ k ∂volume, a < |k| → zeroExtend a v k = 0 := Filter.Eventually.of_forall fun _ hk ↦ by
  rw [zeroExtend_apply, Set.indicator_of_notMem fun hm ↦ (abs_le.mpr hm).not_gt hk]

private lemma integral_norm_zeroExtend {a : ℝ} (ha : 0 < a) (v : ℝ → ℂ) :
    (∫ k : ℝ, ‖zeroExtend a v k‖) = ∫ x in (-a)..a, ‖v x‖ := by
  rw [show (fun k : ℝ ↦ ‖zeroExtend a v k‖) = (Set.Icc (-a) a).indicator (fun x ↦ ‖v x‖) from
      funext fun _ ↦ by rw [zeroExtend_apply, norm_indicator_eq_indicator_norm],
    MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]

/-- **Entireness of `W(a, θ; z)`**: if `0 < a` and `vPos, vNeg` are continuous on `[-a, a]`, then
`z ↦ suzukiCharFun a vPos vNeg θ z` is entire on `ℂ`. -/
theorem differentiable_suzukiCharFun {a : ℝ} (ha : 0 < a) {vPos vNeg : ℝ → ℂ}
    (hvPos : ContinuousOn vPos (Set.Icc (-a) a))
    (hvNeg : ContinuousOn vNeg (Set.Icc (-a) a)) (θ : ℝ) :
    Differentiable ℂ (suzukiCharFun a vPos vNeg θ) := by
  have h1 := MeasureTheory.differentiable_angularInvFourier_of_support
    (integrable_zeroExtend hvPos) (ae_zero_zeroExtend a vPos)
  have h2 := MeasureTheory.differentiable_angularInvFourier_of_support
    (integrable_zeroExtend hvNeg) (ae_zero_zeroExtend a vNeg)
  have heq : suzukiCharFun a vPos vNeg θ = fun z : ℂ ↦
      (z - Complex.I) * MeasureTheory.angularInvFourier (zeroExtend a vPos) z +
        Complex.exp (Complex.I * (θ : ℂ)) * (z + Complex.I) *
          MeasureTheory.angularInvFourier (zeroExtend a vNeg) z := funext fun z ↦ by
    rw [suzukiCharFun_apply, intervalIntegral_mul_exp_eq_angularInvFourier ha vPos z,
      intervalIntegral_mul_exp_eq_angularInvFourier ha vNeg z]
  rw [heq]; fun_prop

/-- **Paley–Wiener exponential-type `a` bound**: for `0 < a` and `vPos, vNeg` continuous on
`[-a, a]`, `‖W(a, θ; z)‖ ≤ (‖vPos‖_{L¹(-a,a)} + ‖vNeg‖_{L¹(-a,a)}) (1 + ‖z‖) exp(a |Im z|)`. -/
theorem norm_suzukiCharFun_le {a : ℝ} (ha : 0 < a) {vPos vNeg : ℝ → ℂ}
    (hvPos : ContinuousOn vPos (Set.Icc (-a) a))
    (hvNeg : ContinuousOn vNeg (Set.Icc (-a) a)) (θ : ℝ) (z : ℂ) :
    ‖suzukiCharFun a vPos vNeg θ z‖ ≤
      ((∫ x in (-a)..a, ‖vPos x‖) + (∫ x in (-a)..a, ‖vNeg x‖)) * (1 + ‖z‖) *
        Real.exp (a * |z.im|) := by
  have hI (v : ℝ → ℂ) (hv : ContinuousOn v (Set.Icc (-a) a)) :
      ‖∫ x in (-a)..a, v x * Complex.exp (Complex.I * z * (x : ℂ))‖ ≤
        (∫ x in (-a)..a, ‖v x‖) * Real.exp (a * |z.im|) := by
    rw [intervalIntegral_mul_exp_eq_angularInvFourier ha v z, ← integral_norm_zeroExtend ha]
    exact MeasureTheory.norm_angularInvFourier_le_of_support
      (integrable_zeroExtend hv) (ae_zero_zeroExtend a v) z
  rw [suzukiCharFun_apply]
  have hz1 : ‖z - Complex.I‖ ≤ 1 + ‖z‖ := by simpa [add_comm] using norm_sub_le z Complex.I
  have hz2 : ‖z + Complex.I‖ ≤ 1 + ‖z‖ := by simpa [add_comm] using norm_add_le z Complex.I
  have hexpθ : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
  calc ‖(z - Complex.I) * (∫ x in (-a)..a, vPos x * Complex.exp (Complex.I * z * (x : ℂ))) +
        Complex.exp (Complex.I * (θ : ℂ)) * (z + Complex.I) *
          (∫ x in (-a)..a, vNeg x * Complex.exp (Complex.I * z * (x : ℂ)))‖
      ≤ ‖z - Complex.I‖ * ‖∫ x in (-a)..a, vPos x * Complex.exp (Complex.I * z * (x : ℂ))‖ +
        ‖z + Complex.I‖ * ‖∫ x in (-a)..a, vNeg x * Complex.exp (Complex.I * z * (x : ℂ))‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_mul, norm_mul, hexpθ, one_mul]
    _ ≤ (1 + ‖z‖) * ((∫ x in (-a)..a, ‖vPos x‖) * Real.exp (a * |z.im|)) +
        (1 + ‖z‖) * ((∫ x in (-a)..a, ‖vNeg x‖) * Real.exp (a * |z.im|)) := by
        have := hI vPos hvPos; have := hI vNeg hvNeg; gcongr
    _ = ((∫ x in (-a)..a, ‖vPos x‖) + (∫ x in (-a)..a, ‖vNeg x‖)) * (1 + ‖z‖) *
          Real.exp (a * |z.im|) := by ring

private lemma analyticOnNhd_suzukiCharFun {a : ℝ} (ha : 0 < a) {vPos vNeg : ℝ → ℂ}
    (hvPos : ContinuousOn vPos (Set.Icc (-a) a))
    (hvNeg : ContinuousOn vNeg (Set.Icc (-a) a)) (θ : ℝ) (s : Set ℂ) :
    AnalyticOnNhd ℂ (suzukiCharFun a vPos vNeg θ) s :=
  fun z _ ↦ (differentiable_suzukiCharFun ha hvPos hvNeg θ).analyticAt z

private lemma sum_divisor_nonneg {a : ℝ} (ha : 0 < a) {vPos vNeg : ℝ → ℂ}
    (hvPos : ContinuousOn vPos (Set.Icc (-a) a))
    (hvNeg : ContinuousOn vNeg (Set.Icc (-a) a)) (θ r : ℝ) :
    (0 : ℝ) ≤ ((∑ᶠ u, MeromorphicOn.divisor (suzukiCharFun a vPos vNeg θ)
      (Metric.closedBall 0 r) u : ℤ) : ℝ) := by
  exact_mod_cast finsum_nonneg fun u ↦ MeromorphicOn.AnalyticOnNhd.divisor_nonneg
    (analyticOnNhd_suzukiCharFun ha hvPos hvNeg θ (Metric.closedBall 0 r)) u

private lemma norm_suzukiCharFun_le_on_sphere {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {vPos vNeg : ℝ → ℂ} (hvPos : ContinuousOn vPos (Set.Icc (-a) a))
    (hvNeg : ContinuousOn vNeg (Set.Icc (-a) a)) (θ : ℝ)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) |2 * r|) :
    ‖suzukiCharFun a vPos vNeg θ z‖ ≤
      max 1 (((∫ x in (-a)..a, ‖vPos x‖) + (∫ x in (-a)..a, ‖vNeg x‖)) *
        (1 + 2 * r) * Real.exp (2 * a * r)) := by
  have hz_eq : ‖z‖ = 2 * r := by
    simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos (by positivity : 0 < 2 * r)] using hz
  have hexp : Real.exp (a * |z.im|) ≤ Real.exp (2 * a * r) :=
    Real.exp_le_exp.mpr (by nlinarith [(Complex.abs_im_le_norm z).trans_eq hz_eq])
  have hC : 0 ≤ (∫ x in (-a)..a, ‖vPos x‖) + (∫ x in (-a)..a, ‖vNeg x‖) := add_nonneg
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _)
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _)
  exact ((hz_eq ▸ norm_suzukiCharFun_le ha hvPos hvNeg θ z).trans
    (mul_le_mul_of_nonneg_left hexp (by positivity))).trans (le_max_right _ _)

/-- **Jensen logarithmic zero-sum bound for `W(a, θ; z)`**: for `0 < a`, `0 < r`, and
`W(a, θ; 0) ≠ 0`,
`∑ᶠ u, divisor W (closedBall 0 (2r)) u * log (2r / ‖u‖) ≤ log (M / ‖W(a, θ; 0)‖)`. -/
theorem sum_divisor_suzukiCharFun_le {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {vPos vNeg : ℝ → ℂ} (hvPos : ContinuousOn vPos (Set.Icc (-a) a))
    (hvNeg : ContinuousOn vNeg (Set.Icc (-a) a)) (θ : ℝ)
    (h0 : suzukiCharFun a vPos vNeg θ 0 ≠ 0) :
    ∑ᶠ u, MeromorphicOn.divisor (suzukiCharFun a vPos vNeg θ)
        (Metric.closedBall 0 (2 * r)) u * Real.log (2 * r * ‖(0 : ℂ) - u‖⁻¹) ≤
      Real.log (max 1 (((∫ x in (-a)..a, ‖vPos x‖) + (∫ x in (-a)..a, ‖vNeg x‖)) *
        (1 + 2 * r) * Real.exp (2 * a * r)) / ‖suzukiCharFun a vPos vNeg θ 0‖) := by
  let M : ℝ := max 1 (((∫ x in (-a)..a, ‖vPos x‖) + (∫ x in (-a)..a, ‖vNeg x‖)) *
    (1 + 2 * r) * Real.exp (2 * a * r))
  have hA := analyticOnNhd_suzukiCharFun ha hvPos hvNeg θ (Metric.closedBall 0 |2 * r|)
  have hj := hA.circleAverage_log_norm h0
  rw [abs_of_pos (by positivity : 0 < 2 * r)] at hj
  have havg : Real.circleAverage (fun z : ℂ ↦ Real.log ‖suzukiCharFun a vPos vNeg θ z‖) 0
      (2 * r) ≤ Real.log M := Real.circleAverage_mono_on_of_le_circle
    ((hA.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm)
    fun z hz ↦ by
      rcases eq_zero_or_norm_pos (suzukiCharFun a vPos vNeg θ z) with hWz | hWz
      · rw [hWz, norm_zero, Real.log_zero]; exact Real.log_nonneg (le_max_left _ _)
      · exact Real.log_le_log hWz (norm_suzukiCharFun_le_on_sphere ha hr hvPos hvNeg θ hz)
  linarith [(Real.log_div (by positivity : M ≠ 0) (norm_ne_zero_iff.mpr h0)).symm]

/-- **Jensen zero-count bound for `W(a, θ; z)`**: the total zero multiplicity inside
`closedBall 0 r` is bounded by `log(M / ‖W(a, θ; 0)‖) / log 2`. -/
theorem sum_divisor_closedBall_suzukiCharFun_le_jensen {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {vPos vNeg : ℝ → ℂ} (hvPos : ContinuousOn vPos (Set.Icc (-a) a))
    (hvNeg : ContinuousOn vNeg (Set.Icc (-a) a)) (θ : ℝ)
    (h0 : suzukiCharFun a vPos vNeg θ 0 ≠ 0) :
    ((∑ᶠ u, MeromorphicOn.divisor (suzukiCharFun a vPos vNeg θ)
        (Metric.closedBall 0 r) u : ℤ) : ℝ) ≤
      Real.log (max 1 (((∫ x in (-a)..a, ‖vPos x‖) + (∫ x in (-a)..a, ‖vNeg x‖)) *
        (1 + 2 * r) * Real.exp (2 * a * r)) / ‖suzukiCharFun a vPos vNeg θ 0‖) /
        Real.log 2 := by
  have hb := AnalyticOnNhd.sum_divisor_le (c := 0) (r := r) (R := 2 * r)
    (M := max 1 (((∫ x in (-a)..a, ‖vPos x‖) + (∫ x in (-a)..a, ‖vNeg x‖)) *
      (1 + 2 * r) * Real.exp (2 * a * r)))
    (by simpa [abs_of_pos hr] using hr)
    (by rw [abs_of_pos hr, abs_of_pos (by positivity : 0 < 2 * r)]; linarith) (le_max_left _ _)
    (analyticOnNhd_suzukiCharFun ha hvPos hvNeg θ (Metric.closedBall 0 |2 * r|)) h0
    (fun z hz ↦ norm_suzukiCharFun_le_on_sphere ha hr hvPos hvNeg θ hz)
  rwa [abs_of_pos hr, (show (2 * r) / r = 2 by field_simp [hr.ne'])] at hb

/-- Entireness of `suzukiCharFun` evaluated on the lifted discrete deficiency pair
`femDeficiencyFun g a lam 1 N` and `femDeficiencyFun g a lam (-1) N`. -/
theorem differentiable_suzukiCharFun_femDeficiencyFun (g : ℝ → ℝ) {a : ℝ} (ha : 0 < a)
    (lam : ℝ) {N : ℕ} (hN : 2 ≤ N) (θ : ℝ) :
    Differentiable ℂ (suzukiCharFun a (femDeficiencyFun g a lam 1 N)
      (femDeficiencyFun g a lam (-1) N) θ) :=
  differentiable_suzukiCharFun ha
    (isInH1Zero_femDeficiencyFun g ha lam 1 hN).isInH1Interval.continuousOn
    (isInH1Zero_femDeficiencyFun g ha lam (-1) hN).isInH1Interval.continuousOn θ

/-- Zero-set invariance under non-vanishing exponential factors `e^{φ(a, z)}`:
`exp (φ z) * W(a, θ; z) = 0 ↔ W(a, θ; z) = 0`. -/
theorem exp_mul_suzukiCharFun_eq_zero_iff (φ : ℂ → ℂ) (a : ℝ) (vPos vNeg : ℝ → ℂ)
    (θ : ℝ) (z : ℂ) :
    Complex.exp (φ z) * suzukiCharFun a vPos vNeg θ z = 0 ↔
      suzukiCharFun a vPos vNeg θ z = 0 :=
  mul_eq_zero_iff_left (Complex.exp_ne_zero (φ z))

private lemma integral_exp_pos_mul (a : ℝ) (z : ℂ) :
    (z - Complex.I) *
        (∫ x in (-a)..a, Complex.exp (x : ℂ) * Complex.exp (Complex.I * z * (x : ℂ))) =
      -Complex.I * (Complex.exp ((1 + Complex.I * z) * (a : ℂ)) -
        Complex.exp ((1 + Complex.I * z) * (-a : ℂ))) := by
  let c : ℂ := 1 + Complex.I * z
  let F : ℝ → ℂ := fun x ↦ -Complex.I * Complex.exp (c * (x : ℂ))
  have hFd : ∀ x ∈ Set.uIcc (-a) a,
      HasDerivAt F ((z - Complex.I) *
        (Complex.exp (x : ℂ) * Complex.exp (Complex.I * z * (x : ℂ)))) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
      simpa only [Complex.ofReal_one, mul_one] using (hasDerivAt_id' x).ofReal_comp.const_mul c
    refine ((hlin.cexp).const_mul (-Complex.I)).congr_deriv ?_
    rw [← Complex.exp_add,
      show (x : ℂ) + Complex.I * z * (x : ℂ) = c * (x : ℂ) by dsimp [c]; ring]
    have hc : -Complex.I * c = z - Complex.I := by
      dsimp [c]; calc -Complex.I * (1 + Complex.I * z)
          = -Complex.I - (Complex.I * Complex.I) * z := by ring
        _ = z - Complex.I := by rw [Complex.I_mul_I]; ring
    linear_combination Complex.exp (c * (x : ℂ)) * hc
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hFd
      ((by fun_prop : Continuous fun x : ℝ ↦
        (z - Complex.I) * (Complex.exp (x : ℂ) *
          Complex.exp (Complex.I * z * (x : ℂ)))).intervalIntegrable (-a) a)]
  dsimp [F, c]; push_cast; ring

private lemma integral_exp_neg_mul (a : ℝ) (z : ℂ) :
    (z + Complex.I) *
        (∫ x in (-a)..a, Complex.exp (-(x : ℂ)) * Complex.exp (Complex.I * z * (x : ℂ))) =
      -Complex.I * (Complex.exp ((-1 + Complex.I * z) * (a : ℂ)) -
        Complex.exp ((-1 + Complex.I * z) * (-a : ℂ))) := by
  let c : ℂ := -1 + Complex.I * z
  let F : ℝ → ℂ := fun x ↦ -Complex.I * Complex.exp (c * (x : ℂ))
  have hFd : ∀ x ∈ Set.uIcc (-a) a,
      HasDerivAt F ((z + Complex.I) *
        (Complex.exp (-(x : ℂ)) * Complex.exp (Complex.I * z * (x : ℂ)))) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
      simpa only [Complex.ofReal_one, mul_one] using (hasDerivAt_id' x).ofReal_comp.const_mul c
    refine ((hlin.cexp).const_mul (-Complex.I)).congr_deriv ?_
    rw [← Complex.exp_add,
      show -(x : ℂ) + Complex.I * z * (x : ℂ) = c * (x : ℂ) by dsimp [c]; ring]
    have hc : -Complex.I * c = z + Complex.I := by
      dsimp [c]; calc -Complex.I * (-1 + Complex.I * z)
          = Complex.I - (Complex.I * Complex.I) * z := by ring
        _ = z + Complex.I := by rw [Complex.I_mul_I]; ring
    linear_combination Complex.exp (c * (x : ℂ)) * hc
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hFd
      ((by fun_prop : Continuous fun x : ℝ ↦
        (z + Complex.I) * (Complex.exp (-(x : ℂ)) *
          Complex.exp (Complex.I * z * (x : ℂ)))).intervalIntegrable (-a) a)]
  dsimp [F, c]; push_cast; ring

/-- Exact closed-form evaluation of `suzukiCharFun` on the model deficiency pair
`v_±(x) = exp(±x)` at extension angle `θ = π`:
`W(a, π; z) = -4 i sinh(a) cos(a z)`. -/
theorem suzukiCharFun_exp_pi (a : ℝ) (z : ℂ) :
    suzukiCharFun a (fun x : ℝ ↦ Complex.exp (x : ℂ)) (fun x : ℝ ↦ Complex.exp (-(x : ℂ)))
        Real.pi z =
      -4 * Complex.I * (Real.sinh a : ℂ) * Complex.cos ((a : ℂ) * z) := by
  rw [suzukiCharFun_apply, integral_exp_pos_mul a z, mul_assoc, integral_exp_neg_mul a z]
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi, Real.sin_pi]
    simp
  have hsinh : (Real.sinh a : ℂ) = (Complex.exp (a : ℂ) - Complex.exp (-(a : ℂ))) / 2 := by
    rw [Complex.ofReal_sinh, Complex.sinh]
  have hcos : Complex.cos ((a : ℂ) * z) =
      (Complex.exp ((a : ℂ) * z * Complex.I) + Complex.exp (-((a : ℂ) * z * Complex.I))) / 2 := by
    rw [Complex.cos, neg_mul]
  have he1 : Complex.exp ((1 + Complex.I * z) * (a : ℂ)) =
      Complex.exp (a : ℂ) * Complex.exp ((a : ℂ) * z * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he2 : Complex.exp ((1 + Complex.I * z) * (-a : ℂ)) =
      Complex.exp (-(a : ℂ)) * Complex.exp (-((a : ℂ) * z * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he3 : Complex.exp ((-1 + Complex.I * z) * (a : ℂ)) =
      Complex.exp (-(a : ℂ)) * Complex.exp ((a : ℂ) * z * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he4 : Complex.exp ((-1 + Complex.I * z) * (-a : ℂ)) =
      Complex.exp (a : ℂ) * Complex.exp (-((a : ℂ) * z * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hpi, hsinh, hcos, he1, he2, he3, he4]
  ring

private lemma sinh_pos_of_pos {a : ℝ} (ha : 0 < a) : 0 < Real.sinh a := by
  rw [Real.sinh_eq]
  have hlt : Real.exp (-a) < Real.exp a := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Non-vanishing at the origin `W(a, π; 0) ≠ 0` for `0 < a` on the model deficiency pair
`v_±(x) = exp(±x)` (witnessing the `h0` hypothesis of the Jensen zero-count bounds). -/
theorem suzukiCharFun_exp_pi_zero_ne_zero {a : ℝ} (ha : 0 < a) :
    suzukiCharFun a (fun x : ℝ ↦ Complex.exp (x : ℂ)) (fun x : ℝ ↦ Complex.exp (-(x : ℂ)))
      Real.pi 0 ≠ 0 := by
  rw [suzukiCharFun_exp_pi, mul_zero, Complex.cos_zero, mul_one]
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (sinh_pos_of_pos ha).ne')

/-- Uniform real zero lattice of the model characteristic function `W(a, π; z)` for `0 < a`:
`W(a, π; z) = 0 ↔ cos(a z) = 0` (whose real roots `π (k - 1/2) / a` have spacing `π / a` and
density `a / π`). -/
theorem suzukiCharFun_exp_pi_eq_zero_iff {a : ℝ} (ha : 0 < a) (z : ℂ) :
    suzukiCharFun a (fun x : ℝ ↦ Complex.exp (x : ℂ)) (fun x : ℝ ↦ Complex.exp (-(x : ℂ)))
        Real.pi z = 0 ↔
      Complex.cos ((a : ℂ) * z) = 0 := by
  rw [suzukiCharFun_exp_pi]
  exact mul_eq_zero_iff_left (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (sinh_pos_of_pos ha).ne'))

/-- Linear `O(a r)` Jensen zero-count bound for `W(a, θ; z)`: for `0 < a`, `0 < r`, and
`W(a, θ; 0) ≠ 0`, the zero count in `closedBall 0 r` is bounded above by
`(log(max 1 C / ‖W(a, θ; 0)‖) + 2 (a + 1) r) / log 2`. -/
theorem sum_divisor_closedBall_suzukiCharFun_le {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {vPos vNeg : ℝ → ℂ} (hvPos : ContinuousOn vPos (Set.Icc (-a) a))
    (hvNeg : ContinuousOn vNeg (Set.Icc (-a) a)) (θ : ℝ)
    (h0 : suzukiCharFun a vPos vNeg θ 0 ≠ 0) :
    ((∑ᶠ u, MeromorphicOn.divisor (suzukiCharFun a vPos vNeg θ)
        (Metric.closedBall 0 r) u : ℤ) : ℝ) ≤
      (Real.log (max 1 ((∫ x in (-a)..a, ‖vPos x‖) + (∫ x in (-a)..a, ‖vNeg x‖)) /
        ‖suzukiCharFun a vPos vNeg θ 0‖) + 2 * (a + 1) * r) / Real.log 2 := by
  let C : ℝ := (∫ x in (-a)..a, ‖vPos x‖) + (∫ x in (-a)..a, ‖vNeg x‖)
  let M : ℝ := max 1 (C * (1 + 2 * r) * Real.exp (2 * a * r))
  have hM : M ≤ max 1 C * Real.exp (2 * r) * Real.exp (2 * a * r) := by
    have h12r : 1 + 2 * r ≤ Real.exp (2 * r) := by linarith [Real.add_one_le_exp (2 * r)]
    have hC0 : 0 ≤ C := add_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦
      norm_nonneg _) (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _)
    exact max_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (Real.one_le_exp (by positivity))) (Real.one_le_exp (by positivity)))
      (by have := le_max_right 1 C; have := Real.exp_nonneg (2 * a * r); gcongr)
  have hlogM : Real.log M ≤ Real.log (max 1 C) + 2 * (a + 1) * r := by
    have hle := Real.log_le_log (by positivity : 0 < M) hM
    rw [Real.log_mul (by positivity) (by positivity)] at hle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_exp] at hle; linarith
  have hW0 : 0 < ‖suzukiCharFun a vPos vNeg θ 0‖ := norm_pos_iff.mpr h0
  refine (sum_divisor_closedBall_suzukiCharFun_le_jensen ha hr hvPos hvNeg θ h0).trans
    (div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le)
  rw [Real.log_div (by positivity : M ≠ 0) hW0.ne',
    Real.log_div (by positivity : max 1 C ≠ 0) hW0.ne']; linarith

/-- Big-O formulation of the Jensen zero-count bound: `N_W(r) = O(r)` as `r → ∞`. -/
theorem isBigO_sum_divisor_closedBall_suzukiCharFun {a : ℝ} (ha : 0 < a)
    {vPos vNeg : ℝ → ℂ} (hvPos : ContinuousOn vPos (Set.Icc (-a) a))
    (hvNeg : ContinuousOn vNeg (Set.Icc (-a) a)) (θ : ℝ)
    (h0 : suzukiCharFun a vPos vNeg θ 0 ≠ 0) :
    (fun r : ℝ ↦ ((∑ᶠ u, MeromorphicOn.divisor (suzukiCharFun a vPos vNeg θ)
        (Metric.closedBall 0 r) u : ℤ) : ℝ)) =O[Filter.atTop] (fun r : ℝ ↦ r) := by
  let K0 : ℝ := Real.log (max 1 ((∫ x in (-a)..a, ‖vPos x‖) + (∫ x in (-a)..a, ‖vNeg x‖)) /
    ‖suzukiCharFun a vPos vNeg θ 0‖)
  refine IsBigO.of_bound ((|K0| + 2 * (a + 1)) / Real.log 2) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  rw [Real.norm_of_nonneg (sum_divisor_nonneg ha hvPos hvNeg θ r), Real.norm_of_nonneg hr_pos.le]
  refine (sum_divisor_closedBall_suzukiCharFun_le ha hr_pos hvPos hvNeg θ h0).trans ?_
  rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by
    linarith [(le_abs_self K0).trans (le_mul_of_one_le_right (abs_nonneg K0) hr)])
    (Real.log_pos one_lt_two).le

/-- Set of real zeros of the model characteristic function `W(a, π; x)` in `[-R, R]`. -/
noncomputable def modelCharFunRealZeroSet (a R : ℝ) : Set ℝ :=
  {x : ℝ | x ∈ Set.Icc (-R) R ∧
    suzukiCharFun a (fun t : ℝ ↦ Complex.exp (t : ℂ)) (fun t : ℝ ↦ Complex.exp (-(t : ℂ)))
      Real.pi (x : ℂ) = 0}

/-- Definitional unfolding of `modelCharFunRealZeroSet`. -/
theorem modelCharFunRealZeroSet_def (a R : ℝ) :
    modelCharFunRealZeroSet a R = {x : ℝ | x ∈ Set.Icc (-R) R ∧
      suzukiCharFun a (fun t : ℝ ↦ Complex.exp (t : ℂ)) (fun t : ℝ ↦ Complex.exp (-(t : ℂ)))
        Real.pi (x : ℂ) = 0} := by rfl

/-- Membership characterization for `modelCharFunRealZeroSet`. -/
@[simp, grind =]
theorem mem_modelCharFunRealZeroSet_iff (a R x : ℝ) :
    x ∈ modelCharFunRealZeroSet a R ↔ x ∈ Set.Icc (-R) R ∧
      suzukiCharFun a (fun t : ℝ ↦ Complex.exp (t : ℂ)) (fun t : ℝ ↦ Complex.exp (-(t : ℂ)))
        Real.pi (x : ℂ) = 0 := by rfl

/-- Number of distinct real zeros of the model characteristic function `W(a, π; ·)` in
`[-R, R]`. -/
noncomputable def modelCharFunZeroCount (a R : ℝ) : ℕ :=
  (modelCharFunRealZeroSet a R).ncard

/-- Definitional unfolding of `modelCharFunZeroCount`. -/
theorem modelCharFunZeroCount_def (a R : ℝ) :
    modelCharFunZeroCount a R = (modelCharFunRealZeroSet a R).ncard := by rfl

/-- Empirical real zero density `modelCharFunZeroCount a R / (2 * R)` of `W(a, π; ·)` on
`[-R, R]`. -/
noncomputable def modelCharFunZeroDensity (a R : ℝ) : ℝ :=
  (modelCharFunZeroCount a R : ℝ) / (2 * R)

/-- Definitional unfolding of `modelCharFunZeroDensity`. -/
theorem modelCharFunZeroDensity_def (a R : ℝ) :
    modelCharFunZeroDensity a R = (modelCharFunZeroCount a R : ℝ) / (2 * R) := by rfl

/-- Pointwise evaluation formula for `modelCharFunZeroDensity`. -/
@[simp, grind =]
theorem modelCharFunZeroDensity_apply (a R : ℝ) :
    modelCharFunZeroDensity a R = (modelCharFunZeroCount a R : ℝ) / (2 * R) := by rfl

/-- Characterization of real zeros of `W(a, π; x)` in `[-R, R]` for `0 < a` as the uniform
lattice `x = ((k : ℝ) + 1 / 2) * π / a`. -/
theorem mem_modelCharFunRealZeroSet_iff_exists_int {a R x : ℝ} (ha : 0 < a) :
    x ∈ modelCharFunRealZeroSet a R ↔
      x ∈ Set.Icc (-R) R ∧ ∃ k : ℤ, x = ((k : ℝ) + 1 / 2) * Real.pi / a := by
  rw [mem_modelCharFunRealZeroSet_iff, suzukiCharFun_exp_pi_eq_zero_iff ha,
    show (a : ℂ) * (x : ℂ) = ((a * x : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cos, Complex.ofReal_eq_zero, Real.cos_eq_zero_iff]
  refine and_congr_right fun _ ↦ exists_congr fun k ↦ ?_
  constructor
  · intro h
    rw [show ((k : ℝ) + 1 / 2) * Real.pi / a = ((2 * (k : ℝ) + 1) * Real.pi / 2) / a by ring,
      ← h]
    field_simp [ha.ne']
  · intro h; rw [h]; field_simp [ha.ne']

private lemma modelCharFunRealZeroSet_eq_image {a R : ℝ} (ha : 0 < a) :
    modelCharFunRealZeroSet a R =
      (fun k : ℤ ↦ ((k : ℝ) + 1 / 2) * Real.pi / a) ''
        (Finset.Icc ⌈-(a * R / Real.pi) - 1 / 2⌉ ⌊a * R / Real.pi - 1 / 2⌋ : Set ℤ) := by
  ext x
  rw [mem_modelCharFunRealZeroSet_iff_exists_int ha, Set.mem_image]
  constructor
  · rintro ⟨hxIcc, k, rfl⟩
    refine ⟨k, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
    have hlo : -R ≤ ((k : ℝ) + 1 / 2) * Real.pi / a := hxIcc.1
    have hhi : ((k : ℝ) + 1 / 2) * Real.pi / a ≤ R := hxIcc.2
    rw [le_div_iff₀ ha] at hlo
    rw [div_le_iff₀ ha] at hhi
    have h1 : -(a * R / Real.pi) ≤ (k : ℝ) + 1 / 2 := by
      rw [neg_le, le_div_iff₀ Real.pi_pos]; linarith
    have h2 : (k : ℝ) + 1 / 2 ≤ a * R / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]; linarith
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_coe, Finset.mem_Icc, Int.ceil_le, Int.le_floor] at hk
    refine ⟨⟨?_, ?_⟩, k, rfl⟩
    · rw [le_div_iff₀ ha]
      have h1 : -(a * R / Real.pi) ≤ (k : ℝ) + 1 / 2 := by linarith [hk.1]
      rw [neg_le, le_div_iff₀ Real.pi_pos] at h1
      linarith
    · rw [div_le_iff₀ ha]
      have h2 : (k : ℝ) + 1 / 2 ≤ a * R / Real.pi := by linarith [hk.2]
      rw [le_div_iff₀ Real.pi_pos] at h2
      linarith

/-- Finiteness of the real zero set `modelCharFunRealZeroSet a R` for `0 < a`. -/
theorem finite_modelCharFunRealZeroSet {a : ℝ} (ha : 0 < a) (R : ℝ) :
    (modelCharFunRealZeroSet a R).Finite := by
  rw [modelCharFunRealZeroSet_eq_image ha]
  exact (Finset.finite_toSet _).image _

/-- Exact cardinality of the real zero set of `W(a, π; ·)` on `[-R, R]` for `0 < a`:
`modelCharFunZeroCount a R = #(Finset.Icc ⌈-(a * R / π) - 1/2⌉ ⌊a * R / π - 1/2⌋)`. -/
theorem modelCharFunZeroCount_eq_card_Icc {a : ℝ} (ha : 0 < a) (R : ℝ) :
    modelCharFunZeroCount a R =
      (Finset.Icc ⌈-(a * R / Real.pi) - 1 / 2⌉ ⌊a * R / Real.pi - 1 / 2⌋).card := by
  have hinj : Function.Injective (fun k : ℤ ↦ ((k : ℝ) + 1 / 2) * Real.pi / a) := by
    intro k₁ k₂ hk
    have hk' : ((k₁ : ℝ) + 1 / 2) * Real.pi = ((k₂ : ℝ) + 1 / 2) * Real.pi :=
      (div_left_inj₀ ha.ne').mp hk
    have hk'' : (k₁ : ℝ) + 1 / 2 = (k₂ : ℝ) + 1 / 2 :=
      (mul_left_inj' Real.pi_pos.ne').mp hk'
    exact Int.cast_injective (show (k₁ : ℝ) = k₂ by linarith)
  rw [modelCharFunZeroCount_def, modelCharFunRealZeroSet_eq_image ha,
    Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

/-- Comparison between the exact real zero count `modelCharFunZeroCount a R` and the Jensen
complex divisor sum inside `closedBall 0 R`. -/
theorem modelCharFunZeroCount_le_sum_divisor_closedBall {a : ℝ} (ha : 0 < a) (R : ℝ) :
    (modelCharFunZeroCount a R : ℝ) ≤
      ((∑ᶠ u, MeromorphicOn.divisor
          (suzukiCharFun a (fun x : ℝ ↦ Complex.exp (x : ℂ))
            (fun x : ℝ ↦ Complex.exp (-(x : ℂ))) Real.pi)
          (Metric.closedBall 0 R) u : ℤ) : ℝ) := by
  classical
  let W : ℂ → ℂ := suzukiCharFun a (fun x : ℝ ↦ Complex.exp (x : ℂ))
    (fun x : ℝ ↦ Complex.exp (-(x : ℂ))) Real.pi
  have hvPos : ContinuousOn (fun x : ℝ ↦ Complex.exp (x : ℂ)) (Set.Icc (-a) a) := by fun_prop
  have hvNeg : ContinuousOn (fun x : ℝ ↦ Complex.exp (-(x : ℂ))) (Set.Icc (-a) a) := by fun_prop
  have hA_univ : AnalyticOnNhd ℂ W Set.univ := analyticOnNhd_suzukiCharFun ha hvPos hvNeg Real.pi _
  have hA_ball : AnalyticOnNhd ℂ W (Metric.closedBall 0 R) :=
    analyticOnNhd_suzukiCharFun ha hvPos hvNeg Real.pi _
  have h0_ord : analyticOrderAt W 0 ≠ ⊤ := by
    rw [(hA_univ 0 trivial).analyticOrderAt_eq_zero.mpr (suzukiCharFun_exp_pi_zero_ne_zero ha)]
    simp
  have hfin_supp : (MeromorphicOn.divisor W (Metric.closedBall 0 R)).support.Finite :=
    hA_ball.meromorphicOn.divisor_support_finite_of_subset (isCompact_closedBall 0 R) Subset.rfl
  let F : Finset ℝ := (finite_modelCharFunRealZeroSet ha R).toFinset
  let Fℂ : Finset ℂ := F.image Complex.ofReal
  let S : Finset ℂ := hfin_supp.toFinset
  have hFℂ_card : Fℂ.card = modelCharFunZeroCount a R := by
    rw [Finset.card_image_of_injective F Complex.ofReal_injective, modelCharFunZeroCount_def,
      Set.ncard_eq_toFinset_card _ (finite_modelCharFunRealZeroSet ha R)]
  have hdiv_ge : ∀ u ∈ Fℂ, 1 ≤ MeromorphicOn.divisor W (Metric.closedBall 0 R) u := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    have hx_mem : x ∈ modelCharFunRealZeroSet a R :=
      (finite_modelCharFunRealZeroSet ha R).mem_toFinset.mp hx
    have hball : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
      simpa [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_le]
        using hx_mem.1
    have hord_ne0 : analyticOrderAt W (x : ℂ) ≠ 0 :=
      (hA_univ (x : ℂ) trivial).analyticOrderAt_eq_zero.not.mpr (not_not.mpr hx_mem.2)
    have hord_ne_top : analyticOrderAt W (x : ℂ) ≠ ⊤ :=
      hA_univ.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ trivial trivial h0_ord
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA_ball hball]
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hord_ne_top
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      apply hord_ne0
      rw [← hn, hn0]; rfl
    have huntop : (((analyticOrderAt W (x : ℂ)).map (↑) : WithTop ℤ)).untop₀ = (n : ℤ) := by
      rw [← hn]; rfl
    rw [huntop]
    exact_mod_cast hn_pos
  have hsub : Fℂ ⊆ S := fun u hu ↦
    hfin_supp.mem_toFinset.mpr (Function.mem_support.mpr (by linarith [hdiv_ge u hu]))
  have hle_int : (modelCharFunZeroCount a R : ℤ) ≤
      ∑ᶠ u, MeromorphicOn.divisor W (Metric.closedBall 0 R) u := by
    calc (modelCharFunZeroCount a R : ℤ)
        = (Fℂ.card : ℤ) := by rw [hFℂ_card]
      _ = ∑ _u ∈ Fℂ, (1 : ℤ) := by simp
      _ ≤ ∑ u ∈ Fℂ, MeromorphicOn.divisor W (Metric.closedBall 0 R) u :=
          Finset.sum_le_sum hdiv_ge
      _ ≤ ∑ u ∈ S, MeromorphicOn.divisor W (Metric.closedBall 0 R) u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦
            MeromorphicOn.AnalyticOnNhd.divisor_nonneg hA_ball u
      _ = ∑ᶠ u, MeromorphicOn.divisor W (Metric.closedBall 0 R) u := by
          symm
          exact finsum_eq_sum _ hfin_supp
  exact Int.cast_le.mpr hle_int

/-- Asymptotic real zero density of `W(a, π; ·)`: for every `0 < a`,
`modelCharFunZeroCount a R / (2 * R) → a / π` as `R → ∞`. -/
theorem tendsto_modelCharFunZeroDensity {a : ℝ} (ha : 0 < a) :
    Tendsto (modelCharFunZeroDensity a) atTop (𝓝 (a / Real.pi)) := by
  have hinv : Tendsto (fun R : ℝ ↦ (1 : ℝ) / (2 * R)) atTop (𝓝 0) := by
    rw [show (fun R : ℝ ↦ (1 : ℝ) / (2 * R)) = fun R : ℝ ↦ (1 / 2 : ℝ) * R⁻¹ from
      funext fun R ↦ by ring]
    simpa using tendsto_inv_atTop_zero.const_mul (1 / 2 : ℝ)
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hinv ε hε
  refine ⟨max R₀ 1, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1 |>.trans hR)
  have hR_R₀ : R₀ ≤ R := (le_max_left R₀ 1).trans hR
  let y : ℝ := a * R / Real.pi
  let lo : ℤ := ⌈-y - 1 / 2⌉
  let hi : ℤ := ⌊y - 1 / 2⌋
  have hlo_hi : lo ≤ hi + 1 := by
    rw [Int.ceil_le]
    have hlt := Int.sub_one_lt_floor (y - 1 / 2)
    have hy_nn : 0 ≤ y := div_nonneg (mul_nonneg ha.le hR_pos.le) Real.pi_pos.le
    push_cast
    linarith
  have hcard : (modelCharFunZeroCount a R : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
    rw [modelCharFunZeroCount_eq_card_Icc ha R]
    exact_mod_cast Int.card_Icc_of_le lo hi hlo_hi
  have hlo_ge : -y - 1 / 2 ≤ (lo : ℝ) := Int.le_ceil _
  have hlo_lt : (lo : ℝ) < -y - 1 / 2 + 1 := Int.ceil_lt_add_one _
  have hhi_le : (hi : ℝ) ≤ y - 1 / 2 := Int.floor_le _
  have hhi_gt : y - 1 / 2 - 1 < (hi : ℝ) := Int.sub_one_lt_floor _
  have habs_count : |(modelCharFunZeroCount a R : ℝ) - 2 * y| ≤ 1 := by
    rw [hcard, abs_sub_le_iff]
    constructor <;> linarith
  have hdist_le : dist (modelCharFunZeroDensity a R) (a / Real.pi) ≤ 1 / (2 * R) := by
    rw [Real.dist_eq, modelCharFunZeroDensity_apply,
      show a / Real.pi = (2 * y) / (2 * R) by dsimp [y]; field_simp [hR_pos.ne'],
      ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * R)]
    exact div_le_div_of_nonneg_right habs_count (by positivity)
  have hinv_lt : 1 / (2 * R) < ε := by
    have h := hR₀ R hR_R₀
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < 1 / (2 * R))] at h
    exact h
  exact hdist_le.trans_lt hinv_lt

/-- Mean zero density `N(T) / T` of nontrivial zeros of `riemannZeta` up to height `T`, defined
from `Complex.zetaZeroCount`. -/
noncomputable def riemannMeanZeroDensity (T : ℝ) : ℝ :=
  (Complex.zetaZeroCount T : ℝ) / T

/-- Definitional unfolding of `riemannMeanZeroDensity`. -/
theorem riemannMeanZeroDensity_def (T : ℝ) :
    riemannMeanZeroDensity T = (Complex.zetaZeroCount T : ℝ) / T := by rfl

/-- Pointwise evaluation formula for `riemannMeanZeroDensity`. -/
@[simp, grind =]
theorem riemannMeanZeroDensity_apply (T : ℝ) :
    riemannMeanZeroDensity T = (Complex.zetaZeroCount T : ℝ) / T := by rfl

/-- Asymptotic Riemann zero density from Riemann–von Mangoldt
(`Complex.tendsto_zetaZeroCount_div_main`):
`riemannMeanZeroDensity T / (log T / (2π)) → 1` as `T → ∞`. -/
theorem tendsto_riemannMeanZeroDensity_div_log :
    Tendsto (fun T : ℝ ↦ riemannMeanZeroDensity T / (Real.log T / (2 * Real.pi)))
      atTop (𝓝 1) := by
  refine Complex.tendsto_zetaZeroCount_div_main.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  have hT_pos : 0 < T := zero_lt_one.trans hT
  have hlog_pos : 0 < Real.log T := Real.log_pos hT
  rw [riemannMeanZeroDensity_apply]
  field_simp [hT_pos.ne', hlog_pos.ne', Real.pi_pos.ne']

/-- Unbounded growth of the Riemann mean zero density `N(T) / T → ∞` as `T → ∞`. -/
theorem tendsto_riemannMeanZeroDensity_atTop :
    Tendsto riemannMeanZeroDensity atTop atTop := by
  have hlog_div : Tendsto (fun T : ℝ ↦ Real.log T / (2 * Real.pi)) atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const Real.two_pi_pos
  refine (tendsto_riemannMeanZeroDensity_div_log.pos_mul_atTop zero_lt_one hlog_div).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  have hlog_pos : 0 < Real.log T := Real.log_pos hT
  have hden : Real.log T / (2 * Real.pi) ≠ 0 := (div_pos hlog_pos Real.two_pi_pos).ne'
  exact div_mul_cancel₀ _ hden

/-- Positivity of `riemannMeanZeroDensity T` for all sufficiently large `T`. -/
theorem eventually_riemannMeanZeroDensity_pos :
    ∀ᶠ T : ℝ in atTop, 0 < riemannMeanZeroDensity T :=
  tendsto_riemannMeanZeroDensity_atTop.eventually_gt_atTop 0

/-- Divergence of the asymptotic model zero density `a / π` relative to `riemannMeanZeroDensity T`
as `a → ∞` for fixed `T` with `0 < riemannMeanZeroDensity T`. -/
theorem tendsto_modelCharFunZeroDensity_div_riemannMeanZeroDensity {T : ℝ}
    (hT : 0 < riemannMeanZeroDensity T) :
    Tendsto (fun a : ℝ ↦ (a / Real.pi) / riemannMeanZeroDensity T) atTop atTop :=
  (tendsto_id.atTop_div_const Real.pi_pos).atTop_div_const hT

/-- Zero-density divergence for the actual characteristic function `W(a, π; ·)` against
`riemannMeanZeroDensity T`: for any fixed height `T` with `0 < riemannMeanZeroDensity T` and any
bound `M : ℝ`, for all sufficiently large `a`, the empirical zero-density ratio
`modelCharFunZeroDensity a R / riemannMeanZeroDensity T` exceeds `M` for all sufficiently large
`R`. -/
theorem eventually_modelCharFunZeroDensity_div_riemannMeanZeroDensity_gt {T : ℝ}
    (hT : 0 < riemannMeanZeroDensity T) (M : ℝ) :
    ∀ᶠ a : ℝ in atTop, ∀ᶠ R : ℝ in atTop,
      M < modelCharFunZeroDensity a R / riemannMeanZeroDensity T := by
  have h_lim := tendsto_modelCharFunZeroDensity_div_riemannMeanZeroDensity hT
  filter_upwards [eventually_gt_atTop (0 : ℝ), h_lim.eventually_gt_atTop M] with a ha hMa
  exact ((tendsto_modelCharFunZeroDensity ha).div_const (riemannMeanZeroDensity T)).eventually
    (eventually_gt_nhds hMa)

/-- Divergence of the asymptotic Paley–Wiener density `a / π` relative to the Riemann leading
density `log T / (2π)` at fixed `1 < T`. -/
theorem tendsto_modelCharFunZeroDensity_limit_div_log_atTop {T : ℝ} (hT : 1 < T) :
    Tendsto (fun a : ℝ ↦ (a / Real.pi) / (Real.log T / (2 * Real.pi))) atTop atTop :=
  (tendsto_id.atTop_div_const Real.pi_pos).atTop_div_const
    (div_pos (Real.log_pos hT) Real.two_pi_pos)

/-- Zero-density divergence for `W(a, π; ·)` against `log T / (2π)` at fixed `1 < T`: for any
`M : ℝ`, for all sufficiently large `a`, `modelCharFunZeroDensity a R / (log T / (2π)) > M` for all
sufficiently large `R`. -/
theorem eventually_modelCharFunZeroDensity_div_log_gt {T : ℝ} (hT : 1 < T) (M : ℝ) :
    ∀ᶠ a : ℝ in atTop, ∀ᶠ R : ℝ in atTop,
      M < modelCharFunZeroDensity a R / (Real.log T / (2 * Real.pi)) := by
  have h_lim := tendsto_modelCharFunZeroDensity_limit_div_log_atTop hT
  filter_upwards [eventually_gt_atTop (0 : ℝ), h_lim.eventually_gt_atTop M] with a ha hMa
  exact ((tendsto_modelCharFunZeroDensity ha).div_const (Real.log T / (2 * Real.pi))).eventually
    (eventually_gt_nhds hMa)

end SuzukiCharacteristicFunction
end Papers.arxiv_2607_24830
