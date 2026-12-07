module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Korda, "Lyapunov stability of
   polynomial vector fields is undecidable", arXiv:2609.22058 (v2),
   https://arxiv.org/abs/2609.22058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.Computability.EffectiveAlgebra.Polynomial.Multivariate
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_22058.FormulaSmooth
public import Papers.arxiv_2609_22058.MonitorBase
public import Papers.arxiv_2609_22058.MonitorRadicals
public import Papers.arxiv_2609_22058.RadicalChain
public import Papers.arxiv_2609_22058.RegisterMachine
public import Papers.arxiv_2609_22058.SymbolicPoly

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Global Defect Bounds (`lem:defects`)

Formalization of Lemma `lem:defects` (`\eqref{eq:defects}`) from Section 5 (`\label{sec:roots}`) of
Milan Korda, *"Lyapunov stability of polynomial vector fields is undecidable"*
(`arXiv:2609.22058v2`), under standard Lean axioms.

## Main declarations

* **Polynomial increment majorants (Tool 1)**: `subOnePlusSq`, `polyEtaLipCoeff`,
  `abs_aeval_sub_aeval_le_polyEtaLipCoeff`.
* **Radical majorants (Tool 2)**: `RadSystem.xiStarMajorant`,
  `RadSystem.one_le_aeval_xiStarMajorant`, `RadSystem.xiStar_le_aeval_xiStarMajorant`.
* **Triangular defect propagation**: `RadSystem.defectWeightMat`, `RadSystem.abs_sq_sub_xiStar_le`.
* **Global weight polynomial `W(x, w) ≥ 1`**: `radForcing`, `monitorForcedField_radForcing`,
  `monitorDefectWeightPoly`, `one_le_aeval_monitorDefectWeightPoly`,
  `forcingNorm_radForcing_le`, `abs_tildeO_sub_monitorOutput_le`,
  `computable_monitorDefectWeightPoly`.

## Source correspondence

- `arnold_arxiv_v2.tex` (`arXiv:2609.22058v2`), Section 5:
  - Lemma `lem:defects` (`\eqref{eq:defects}`): `monitorDefectWeightPoly`,
    `one_le_aeval_monitorDefectWeightPoly`, `forcingNorm_radForcing_le`,
    `abs_tildeO_sub_monitorOutput_le`, `computable_monitorDefectWeightPoly`.

-/

@[expose] public section

open Filter Function Real Set Topology
open scoped BigOperators

namespace Papers.arxiv_2609_22058

/-! ### 1. Polynomial Increment Majorants (Tool 1) -/

section PolyLipTool

/-- Substitution `x_α ↦ 1 + x_α^2`, `η_j ↦ η_j` used to bound `|x_α| ≤ 1 + x_α^2`. -/
noncomputable def subOnePlusSq (d₀ J : ℕ) : Fin (d₀ + J) → MvPolynomial (Fin (d₀ + J)) ℚ :=
  Fin.addCases (fun α ↦ 1 + MvPolynomial.X (Fin.castAdd J α) ^ 2)
    (fun j ↦ MvPolynomial.X (Fin.natAdd d₀ j))

@[simp] lemma subOnePlusSq_castAdd (d₀ J : ℕ) (α : Fin d₀) :
    subOnePlusSq d₀ J (Fin.castAdd J α) = 1 + MvPolynomial.X (Fin.castAdd J α) ^ 2 := by
  simp [subOnePlusSq]

@[simp] lemma subOnePlusSq_natAdd (d₀ J : ℕ) (j : Fin J) :
    subOnePlusSq d₀ J (Fin.natAdd d₀ j) = MvPolynomial.X (Fin.natAdd d₀ j) := by
  simp [subOnePlusSq]

@[simp] lemma aeval_subOnePlusSq {d₀ J : ℕ} (x : Fin d₀ → ℝ) (T : Fin J → ℝ)
    (p : MvPolynomial (Fin (d₀ + J)) ℚ) :
    MvPolynomial.aeval (RadSystem.joinXY x T) (MvPolynomial.aeval (subOnePlusSq d₀ J) p) =
      MvPolynomial.aeval (RadSystem.joinXY (fun α ↦ 1 + x α ^ 2) T) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, MvPolynomial.aeval_X, hp]
    refine Fin.addCases (fun α ↦ ?_) (fun j ↦ ?_) v
    · simp
    · simp

/-- Polynomial majorant `C_j(x, T)` for `|∂_{η_j} p(x, η)|` over `|η_i| ≤ T_i` (Tool 1). -/
noncomputable def polyEtaLipCoeff (d₀ J : ℕ) (p : MvPolynomial (Fin (d₀ + J)) ℚ) (j : Fin J) :
    MvPolynomial (Fin (d₀ + J)) ℚ :=
  MvPolynomial.aeval (subOnePlusSq d₀ J)
    (absCoeffs (MvPolynomial.pderiv (Fin.natAdd d₀ j) p))

lemma polyEtaLipCoeff_def (d₀ J : ℕ) (p : MvPolynomial (Fin (d₀ + J)) ℚ) (j : Fin J) :
    polyEtaLipCoeff d₀ J p j =
      MvPolynomial.aeval (subOnePlusSq d₀ J)
        (absCoeffs (MvPolynomial.pderiv (Fin.natAdd d₀ j) p)) := rfl

lemma nonneg_aeval_polyEtaLipCoeff (d₀ J : ℕ) (p : MvPolynomial (Fin (d₀ + J)) ℚ) (j : Fin J)
    (x : Fin d₀ → ℝ) {T : Fin J → ℝ} (hT : ∀ i, 0 ≤ T i) :
    0 ≤ MvPolynomial.aeval (RadSystem.joinXY x T) (polyEtaLipCoeff d₀ J p j) := by
  rw [polyEtaLipCoeff_def, aeval_subOnePlusSq]
  refine nonneg_aeval_of_nonneg_coeff _ (absCoeffs_nonneg_coeff _) fun v ↦ ?_
  refine Fin.addCases (fun α ↦ ?_) (fun i ↦ ?_) v
  · simp only [RadSystem.joinXY_castAdd]; positivity
  · simp only [RadSystem.joinXY_natAdd]; exact hT i

lemma polyEtaLipCoeff_eq_zero_of_vars_lt {d₀ J m : ℕ} {p : MvPolynomial (Fin (d₀ + J)) ℚ}
    (hp : ∀ v ∈ p.vars, v.val < d₀ + m) {j : Fin J} (hj : m ≤ j.val) :
    polyEtaLipCoeff d₀ J p j = 0 := by
  have hnot : Fin.natAdd d₀ j ∉ p.vars := fun hmem ↦ by
    have := hp _ hmem
    simp only [Fin.val_natAdd] at this
    omega
  rw [polyEtaLipCoeff_def, MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot, absCoeffs_zero,
    map_zero]

lemma computable_degree_polyEtaLipCoeff {d₀ J : ℕ}
    {p : ℕ → MvPolynomial (Fin (d₀ + J)) ℚ}
    (hpc : Computable p) (hpB : ∃ B : ℕ, ∀ n, (p n).totalDegree ≤ B) (j : Fin J) :
    Computable (fun n ↦ polyEtaLipCoeff d₀ J (p n) j) ∧
      ∃ B : ℕ, ∀ n, (polyEtaLipCoeff d₀ J (p n) j).totalDegree ≤ B := by
  obtain ⟨B, hB⟩ := hpB
  have heval_c : Computable (fun q : MvPolynomial (Fin (d₀ + J)) ℚ ↦
      MvPolynomial.eval₂ MvPolynomial.C (subOnePlusSq d₀ J) q) :=
    (MvPolynomial.computable₂_eval₂_fin (d₀ + J) (MvPolynomial.computable_C_fin (d₀ + J))).comp
      (Computable.const (subOnePlusSq d₀ J)) Computable.id
  have hinner_c : Computable (fun n ↦ absCoeffs (MvPolynomial.pderiv (Fin.natAdd d₀ j) (p n))) :=
    computable_absCoeffs.comp ((computable_pderiv (Fin.natAdd d₀ j)).comp hpc)
  refine ⟨(heval_c.comp hinner_c).of_eq fun n ↦ by
    simp [polyEtaLipCoeff_def, MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq],
    ⟨B * 2, fun n ↦ ?_⟩⟩
  rw [polyEtaLipCoeff_def]
  refine (totalDegree_aeval_le _ _ 2 fun v ↦ ?_).trans ?_
  · refine Fin.addCases (fun α ↦ ?_) (fun i ↦ ?_) v
    · simp only [subOnePlusSq_castAdd]
      exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
    · simp
  · refine Nat.mul_le_mul_right 2 ?_
    exact (totalDegree_absCoeffs_le _).trans
      ((MvPolynomial.totalDegree_pderiv_le _ _).trans (Nat.le_trans (Nat.sub_le _ _) (hB n)))

private lemma abs_le_one_add_sq (a : ℝ) : |a| ≤ 1 + a ^ 2 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (a - 1), sq_nonneg (a + 1)]

/-- Tool 1: mean-value polynomial increment bound `|p(x, η) - p(x, η')| ≤ ∑ C_j(x, T) |η_j - η'_j|`
for all `|η_i|, |η'_i| ≤ T_i`. -/
theorem abs_aeval_sub_aeval_le_polyEtaLipCoeff {d₀ J : ℕ}
    (p : MvPolynomial (Fin (d₀ + J)) ℚ) (x : Fin d₀ → ℝ) {η η' T : Fin J → ℝ}
    (hη : ∀ i, |η i| ≤ T i) (hη' : ∀ i, |η' i| ≤ T i) :
    |MvPolynomial.aeval (RadSystem.joinXY x η) p -
        MvPolynomial.aeval (RadSystem.joinXY x η') p| ≤
      ∑ j : Fin J,
        MvPolynomial.aeval (RadSystem.joinXY x T) (polyEtaLipCoeff d₀ J p j) * |η j - η' j| := by
  let Y : ℝ → Fin (d₀ + J) → ℝ := fun t ↦
    RadSystem.joinXY x (fun i ↦ (1 - t) * η' i + t * η i)
  let Y' : Fin (d₀ + J) → ℝ := Fin.addCases (fun _ ↦ 0) (fun i ↦ η i - η' i)
  have hY_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u ↦ MvPolynomial.aeval (Y u) p)
        (∑ v : Fin (d₀ + J), MvPolynomial.aeval (Y t) (MvPolynomial.pderiv v p) * Y' v)
        (Icc 0 1) t := by
    intro t _
    refine hasDerivWithinAt_aeval p fun v ↦ ?_
    refine Fin.addCases (fun α ↦ ?_) (fun i ↦ ?_) v
    · simp only [Y, Y', RadSystem.joinXY_castAdd, Fin.addCases_left]
      exact (hasDerivAt_const t (x α)).hasDerivWithinAt
    · simp only [Y, Y', RadSystem.joinXY_natAdd, Fin.addCases_right]
      have hd : HasDerivAt (fun u : ℝ ↦ (1 - u) * η' i + u * η i) (η i - η' i) t :=
        ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul_const (η' i)).add
          ((hasDerivAt_id' t).mul_const (η i))).congr_deriv (by ring)
      exact hd.hasDerivWithinAt
  have hY_bound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖∑ v : Fin (d₀ + J), MvPolynomial.aeval (Y t) (MvPolynomial.pderiv v p) * Y' v‖ ≤
        ∑ j : Fin J,
          MvPolynomial.aeval (RadSystem.joinXY x T) (polyEtaLipCoeff d₀ J p j) *
            |η j - η' j| := by
    intro t ht
    rw [Real.norm_eq_abs, Fin.sum_univ_add]
    have hzero : ∑ α : Fin d₀,
        MvPolynomial.aeval (Y t) (MvPolynomial.pderiv (Fin.castAdd J α) p) *
          Y' (Fin.castAdd J α) = 0 := by
      simp [Y']
    rw [hzero, zero_add]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    simp only [Y', Fin.addCases_right, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [polyEtaLipCoeff_def, aeval_subOnePlusSq]
    refine abs_aeval_le_aeval_absCoeffs _ fun v ↦ ?_
    refine Fin.addCases (fun α ↦ ?_) (fun i ↦ ?_) v
    · simp only [Y, RadSystem.joinXY_castAdd]
      exact abs_le_one_add_sq (x α)
    · simp only [Y, RadSystem.joinXY_natAdd]
      have ht0 : 0 ≤ t := ht.1
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      calc |(1 - t) * η' i + t * η i|
          ≤ |(1 - t) * η' i| + |t * η i| := abs_add_le _ _
        _ = (1 - t) * |η' i| + t * |η i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0]
        _ ≤ (1 - t) * T i + t * T i :=
            add_le_add (mul_le_mul_of_nonneg_left (hη' i) ht1)
              (mul_le_mul_of_nonneg_left (hη i) ht0)
        _ = T i := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hY_deriv hY_bound
    (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hY1 : Y 1 = RadSystem.joinXY x η := by
    ext v; refine Fin.addCases (fun α ↦ by simp [Y]) (fun i ↦ by simp [Y]) v
  have hY0 : Y 0 = RadSystem.joinXY x η' := by
    ext v; refine Fin.addCases (fun α ↦ by simp [Y]) (fun i ↦ by simp [Y]) v
  rw [hY1, hY0, Real.norm_eq_abs, norm_sub_rev] at hmvt
  simpa using hmvt

end PolyLipTool

/-! ### 2. Polynomial Majorants `S_j(x) ≥ ξ^*_j(x)` (Tool 2) -/

namespace RadSystem

private lemma aeval_comp_poly {σ τ : Type*} (x : τ → ℝ) (g : σ → MvPolynomial τ ℚ)
    (p : MvPolynomial σ ℚ) :
    MvPolynomial.aeval x (MvPolynomial.aeval g p) =
      MvPolynomial.aeval (fun v ↦ MvPolynomial.aeval x (g v)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, MvPolynomial.aeval_X, hp]

/-- Recursive auxiliary for Tool 2 polynomial majorants `S_j(x) ≥ ξ^*_j(x)`. -/
noncomputable def xiStarMajorantAux {d₀ J : ℕ} (rs : RadSystem d₀ J) :
    ℕ → MvPolynomial (Fin d₀) ℚ
  | j =>
    if hj : j < J then
      let subS : Fin (d₀ + J) → MvPolynomial (Fin d₀) ℚ :=
        Fin.addCases (fun α ↦ 1 + MvPolynomial.X α ^ 2)
          (fun i ↦ if _hi : i.val < j then xiStarMajorantAux rs i.val else 0)
      1 + MvPolynomial.aeval subS (absCoeffs (rs.DPoly ⟨j, hj⟩))
    else 0
termination_by j => j

/-- Polynomial majorant `S_j(x)` satisfying `1 ≤ S_j(x)` and `ξ^*_j(x) ≤ S_j(x)` (Tool 2). -/
noncomputable def xiStarMajorant {d₀ J : ℕ} (rs : RadSystem d₀ J) (j : Fin J) :
    MvPolynomial (Fin d₀) ℚ :=
  xiStarMajorantAux rs j.val

lemma one_le_aeval_xiStarMajorant {d₀ J : ℕ} (rs : RadSystem d₀ J)
    (x : Fin d₀ → ℝ) (j : Fin J) :
    1 ≤ MvPolynomial.aeval x (rs.xiStarMajorant j) := by
  have hind : ∀ (m : ℕ) (hm : m < J),
      1 ≤ MvPolynomial.aeval x (rs.xiStarMajorant ⟨m, hm⟩) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      rw [xiStarMajorant, xiStarMajorantAux]
      simp only [hm, ↓reduceDIte, map_add, map_one]
      have hnn : 0 ≤ MvPolynomial.aeval x
          (MvPolynomial.aeval
            (Fin.addCases (fun α ↦ 1 + MvPolynomial.X α ^ 2)
              (fun i : Fin J ↦ if _hi : i.val < m then xiStarMajorantAux rs i.val else 0))
            (absCoeffs (rs.DPoly ⟨m, hm⟩))) := by
        rw [aeval_comp_poly]
        refine nonneg_aeval_of_nonneg_coeff _ (absCoeffs_nonneg_coeff _) fun v ↦ ?_
        refine Fin.addCases (fun α ↦ ?_) (fun i ↦ ?_) v
        · simp only [Fin.addCases_left, map_add, map_one, map_pow, MvPolynomial.aeval_X]
          positivity
        · simp only [Fin.addCases_right]
          split_ifs with hi
          · exact zero_le_one.trans (ih i.val hi (lt_trans hi hm))
          · simp
      linarith
  exact hind j.val j.isLt

lemma xiStar_le_aeval_xiStarMajorant {d₀ J : ℕ} {rs : RadSystem d₀ J}
    (hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL)
    (x : Fin d₀ → ℝ) (j : Fin J) :
    rs.xiStar x j ≤ MvPolynomial.aeval x (rs.xiStarMajorant j) := by
  have hind : ∀ (m : ℕ) (hm : m < J),
      rs.xiStar x ⟨m, hm⟩ ≤ MvPolynomial.aeval x (rs.xiStarMajorant ⟨m, hm⟩) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      let wMajor : Fin J → ℝ := fun i ↦
        if hi : i.val < m then MvPolynomial.aeval x (rs.xiStarMajorant ⟨i.val, lt_trans hi hm⟩)
        else 0
      have hsq_le : rs.xiStar x ⟨m, hm⟩ ^ 2 ≤
          MvPolynomial.aeval (joinXY (fun α ↦ 1 + x α ^ 2) wMajor)
            (absCoeffs (rs.DPoly ⟨m, hm⟩)) := by
        rw [rs.xiStar_sq hL]
        have hcongr : MvPolynomial.aeval (joinXY x (rs.xiStar x)) (rs.DPoly ⟨m, hm⟩) =
            MvPolynomial.aeval
              (joinXY x fun i : Fin J ↦ if _hi : i.val < m then rs.xiStar x i else 0)
              (rs.DPoly ⟨m, hm⟩) := by
          refine MvPolynomial.eval₂Hom_congr' rfl (fun v hv _ ↦ ?_) rfl
          have hvlt := rs.vars_DPoly ⟨m, hm⟩ v hv
          dsimp at hvlt
          by_cases hvd : v.val < d₀
          · have hveq : v = Fin.castAdd J ⟨v.val, hvd⟩ := Fin.ext rfl
            rw [hveq, joinXY_castAdd, joinXY_castAdd]
          · have hveq : v = Fin.natAdd d₀ ⟨v.val - d₀, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hveq, joinXY_natAdd, joinXY_natAdd]
            have hlt : v.val - d₀ < m := by omega
            simp only [hlt, ↓reduceDIte]
        rw [hcongr]
        refine (le_abs_self _).trans (abs_aeval_le_aeval_absCoeffs _ fun v ↦ ?_)
        refine Fin.addCases (fun α ↦ ?_) (fun i ↦ ?_) v
        · simp only [joinXY_castAdd]; exact abs_le_one_add_sq (x α)
        · simp only [joinXY_natAdd, wMajor]
          split_ifs with hi
          · have hnn : 0 ≤ rs.xiStar x i := zero_le_one.trans (rs.one_le_xiStar hL x i)
            rw [abs_of_nonneg hnn]
            exact ih i.val hi (lt_trans hi hm)
          · simp
      have hmaj_eq : MvPolynomial.aeval x (rs.xiStarMajorant ⟨m, hm⟩) =
          1 + MvPolynomial.aeval (joinXY (fun α ↦ 1 + x α ^ 2) wMajor)
            (absCoeffs (rs.DPoly ⟨m, hm⟩)) := by
        rw [xiStarMajorant, xiStarMajorantAux]
        simp only [hm, ↓reduceDIte, map_add, map_one, aeval_comp_poly]
        congr 1
        refine MvPolynomial.eval₂Hom_congr' rfl (fun v _ _ ↦ ?_) rfl
        refine Fin.addCases (fun α ↦ by simp) (fun i ↦ ?_) v
        simp only [Fin.addCases_right, joinXY_natAdd, wMajor]
        split_ifs with hi <;> simp [xiStarMajorant]
      rw [hmaj_eq]
      have hxi_nn : 0 ≤ rs.xiStar x ⟨m, hm⟩ :=
        zero_le_one.trans (rs.one_le_xiStar hL x ⟨m, hm⟩)
      have hmaj_nn : 0 ≤ MvPolynomial.aeval (joinXY (fun α ↦ 1 + x α ^ 2) wMajor)
          (absCoeffs (rs.DPoly ⟨m, hm⟩)) :=
        (sq_nonneg _).trans hsq_le
      nlinarith
  exact hind j.val j.isLt

private lemma computable_fin_arrow {α : Type*} [Primcodable α] {k : ℕ}
    (g : Fin k → ℕ → α) (hg : ∀ i, Computable (g i)) :
    Computable (fun n (i : Fin k) ↦ g i n) :=
  ((Primrec.vector_get' (α := α) (n := k)).to_comp.comp
    (Computable.vector_ofFn hg)).of_eq fun _ ↦ by
    funext i; simp

lemma xiStarMajorant_param_spec {d₀ J : ℕ} (rs : ℕ → RadSystem d₀ J)
    (hD : ∀ j : Fin J,
      Computable (fun n ↦ (rs n).DPoly j) ∧
      ∃ B : ℕ, ∀ n, ((rs n).DPoly j).totalDegree ≤ B) :
    ∀ (m : ℕ) (hm : m < J),
      Computable (fun n ↦ (rs n).xiStarMajorant ⟨m, hm⟩) ∧
      ∃ B : ℕ, ∀ n, ((rs n).xiStarMajorant ⟨m, hm⟩).totalDegree ≤ B := by
  have heval_c : Computable (fun p : (Fin (d₀ + J) → MvPolynomial (Fin d₀) ℚ) ×
      MvPolynomial (Fin (d₀ + J)) ℚ ↦ MvPolynomial.eval₂ MvPolynomial.C p.1 p.2) :=
    MvPolynomial.computable₂_eval₂_fin (d₀ + J) (MvPolynomial.computable_C_fin d₀)
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    let subS : ℕ → Fin (d₀ + J) → MvPolynomial (Fin d₀) ℚ := fun n ↦
      Fin.addCases (fun α ↦ 1 + MvPolynomial.X α ^ 2)
        (fun i : Fin J ↦ if hi : i.val < m then (rs n).xiStarMajorant ⟨i.val, lt_trans hi hm⟩
          else 0)
    have hsub_c : Computable subS := by
      refine computable_fin_arrow (α := MvPolynomial (Fin d₀) ℚ) (k := d₀ + J)
        (fun v n ↦ subS n v) fun v ↦ ?_
      refine Fin.addCases (fun α ↦ ?_) (fun i ↦ ?_) v
      · simp only [subS, Fin.addCases_left]
        exact Computable.const (1 + MvPolynomial.X α ^ 2 : MvPolynomial (Fin d₀) ℚ)
      · simp only [subS, Fin.addCases_right]
        split_ifs with hi
        · exact (ih i.val hi (lt_trans hi hm)).1
        · exact Computable.const (0 : MvPolynomial (Fin d₀) ℚ)
    have hsub_deg : ∃ BS : ℕ, ∀ (n : ℕ) (v : Fin (d₀ + J)), (subS n v).totalDegree ≤ BS := by
      choose B_ih hB_ih using fun (i : Fin m) ↦ (ih i.val i.isLt (lt_trans i.isLt hm)).2
      refine ⟨max 2 (Finset.univ.sup B_ih), fun n v ↦ ?_⟩
      refine Fin.addCases (fun α ↦ ?_) (fun i ↦ ?_) v
      · simp only [subS, Fin.addCases_left]
        exact ((MvPolynomial.totalDegree_add _ _).trans (by simp)).trans (le_max_left _ _)
      · simp only [subS, Fin.addCases_right]
        split_ifs with hi
        · exact (hB_ih ⟨i.val, hi⟩ n).trans
            ((Finset.le_sup (Finset.mem_univ (⟨i.val, hi⟩ : Fin m))).trans (le_max_right _ _))
        · simp
    obtain ⟨BS, hBS⟩ := hsub_deg
    obtain ⟨hcD, BD, hBD⟩ := hD ⟨m, hm⟩
    have habs_c : Computable (fun n ↦ absCoeffs ((rs n).DPoly ⟨m, hm⟩)) :=
      computable_absCoeffs.comp hcD
    refine ⟨((Computable.const 1).add (heval_c.comp (hsub_c.pair habs_c))).of_eq fun n ↦ ?_,
      ⟨BD * BS, fun n ↦ ?_⟩⟩
    · rw [xiStarMajorant, xiStarMajorantAux]
      simp only [hm, ↓reduceDIte, MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, subS,
        xiStarMajorant]
    · rw [xiStarMajorant, xiStarMajorantAux]
      simp only [hm, ↓reduceDIte]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      refine (totalDegree_aeval_le _ _ BS fun v ↦ ?_).trans
        (Nat.mul_le_mul_right BS ((totalDegree_absCoeffs_le _).trans (hBD n)))
      refine Fin.addCases (fun α ↦ ?_) (fun i ↦ ?_) v
      · simpa [subS] using hBS n (Fin.castAdd J α)
      · simpa [subS, xiStarMajorant] using hBS n (Fin.natAdd d₀ i)

/-! ### 3. Triangular Defect Propagation `|w_j^2 - ξ^*_j(x)| ≤ ∑_{i ≤ j} W_{ji}(x, w) |R_i|` -/

/-- Upper bound polynomial `T_j(x, w) = w_j^2 + S_j(x)` for both `w_j^2` and `ξ^*_j(x)`. -/
noncomputable def upperRadPoly {d₀ J : ℕ} (rs : RadSystem d₀ J) (j : Fin J) :
    MvPolynomial (Fin (d₀ + J)) ℚ :=
  MvPolynomial.X (Fin.natAdd d₀ j) ^ 2 + liftBase J (rs.xiStarMajorant j)

/-- Substitution `x_α ↦ x_α`, `η_j ↦ T_j(x, w)`. -/
noncomputable def subUpperRad {d₀ J : ℕ} (rs : RadSystem d₀ J) :
    Fin (d₀ + J) → MvPolynomial (Fin (d₀ + J)) ℚ :=
  Fin.addCases (fun α ↦ MvPolynomial.X (Fin.castAdd J α)) (fun j ↦ rs.upperRadPoly j)

lemma aeval_subUpperRad {d₀ J : ℕ} (rs : RadSystem d₀ J)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) (p : MvPolynomial (Fin (d₀ + J)) ℚ) :
    MvPolynomial.aeval (WithLp.ofLp z) (MvPolynomial.aeval (rs.subUpperRad) p) =
      MvPolynomial.aeval (joinXY (projX z)
        (fun j ↦ MvPolynomial.aeval (WithLp.ofLp z) (rs.upperRadPoly j))) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, MvPolynomial.aeval_X, hp]
    refine Fin.addCases (fun α ↦ ?_) (fun j ↦ ?_) v
    · simp [subUpperRad, projX_def]
    · simp [subUpperRad]

lemma nonneg_aeval_upperRadPoly {d₀ J : ℕ} (rs : RadSystem d₀ J)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) (j : Fin J) :
    0 ≤ MvPolynomial.aeval (WithLp.ofLp z) (rs.upperRadPoly j) := by
  rw [upperRadPoly, map_add, map_pow, MvPolynomial.aeval_X, liftBase_def,
    MvPolynomial.aeval_rename]
  have hS := rs.one_le_aeval_xiStarMajorant (projX z) j
  have hcomp : WithLp.ofLp z ∘ Fin.castAdd J = projX z := rfl
  rw [hcomp]; linarith [sq_nonneg (WithLp.ofLp z (Fin.natAdd d₀ j))]

lemma sq_le_aeval_upperRadPoly {d₀ J : ℕ} (rs : RadSystem d₀ J)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) (j : Fin J) :
    |z (Fin.natAdd d₀ j) ^ 2| ≤ MvPolynomial.aeval (WithLp.ofLp z) (rs.upperRadPoly j) := by
  rw [abs_of_nonneg (sq_nonneg _), upperRadPoly, map_add, map_pow, MvPolynomial.aeval_X,
    liftBase_def, MvPolynomial.aeval_rename]
  have hS := rs.one_le_aeval_xiStarMajorant (projX z) j
  have hcomp : WithLp.ofLp z ∘ Fin.castAdd J = projX z := rfl
  rw [hcomp]; linarith

lemma xiStar_le_aeval_upperRadPoly {d₀ J : ℕ} {rs : RadSystem d₀ J}
    (hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) (j : Fin J) :
    |rs.xiStar (projX z) j| ≤ MvPolynomial.aeval (WithLp.ofLp z) (rs.upperRadPoly j) := by
  rw [abs_of_nonneg (zero_le_one.trans (rs.one_le_xiStar hL (projX z) j)),
    upperRadPoly, map_add, map_pow, MvPolynomial.aeval_X, liftBase_def,
    MvPolynomial.aeval_rename]
  have hS := rs.xiStar_le_aeval_xiStarMajorant hL (projX z) j
  have hcomp : WithLp.ofLp z ∘ Fin.castAdd J = projX z := rfl
  rw [hcomp]; linarith [sq_nonneg (WithLp.ofLp z (Fin.natAdd d₀ j))]

/-- One-step coupling polynomial `C_{j, i}(x, w) = polyEtaLipCoeff(D_j, i)(x, T(x, w))`. -/
noncomputable def defectStepPoly {d₀ J : ℕ} (rs : RadSystem d₀ J) (j i : Fin J) :
    MvPolynomial (Fin (d₀ + J)) ℚ :=
  MvPolynomial.aeval rs.subUpperRad (polyEtaLipCoeff d₀ J (rs.DPoly j) i)

/-- Triangular defect-propagation weight matrix `W_{j, i}(x, w)` (`i ≤ j`). -/
noncomputable def defectWeightMatAux {d₀ J : ℕ} (rs : RadSystem d₀ J) (i : Fin J) :
    ℕ → MvPolynomial (Fin (d₀ + J)) ℚ
  | j =>
    if hj : j < J then
      if i.val = j then 1
      else if _hi : i.val < j then
        ∑ r : Fin j,
          rs.defectStepPoly ⟨j, hj⟩ ⟨r.val, lt_trans r.isLt hj⟩ *
            defectWeightMatAux rs i r.val
      else 0
    else 0
termination_by j => j

/-- Triangular defect-propagation polynomial `W_{j, i}(x, w)` (`i ≤ j`). -/
noncomputable def defectWeightMat {d₀ J : ℕ} (rs : RadSystem d₀ J) (j i : Fin J) :
    MvPolynomial (Fin (d₀ + J)) ℚ :=
  defectWeightMatAux rs i j.val

lemma nonneg_aeval_defectStepPoly {d₀ J : ℕ} (rs : RadSystem d₀ J)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) (j i : Fin J) :
    0 ≤ MvPolynomial.aeval (WithLp.ofLp z) (rs.defectStepPoly j i) := by
  rw [defectStepPoly, aeval_subUpperRad]
  exact nonneg_aeval_polyEtaLipCoeff d₀ J (rs.DPoly j) i (projX z)
    (rs.nonneg_aeval_upperRadPoly z)

lemma nonneg_aeval_defectWeightMat {d₀ J : ℕ} (rs : RadSystem d₀ J)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) (j i : Fin J) :
    0 ≤ MvPolynomial.aeval (WithLp.ofLp z) (rs.defectWeightMat j i) := by
  have hind : ∀ (m : ℕ) (hm : m < J),
      0 ≤ MvPolynomial.aeval (WithLp.ofLp z) (rs.defectWeightMat ⟨m, hm⟩ i) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      rw [defectWeightMat, defectWeightMatAux]
      simp only [hm, ↓reduceDIte]
      split_ifs with heq hlt
      · simp
      · rw [map_sum]
        refine Finset.sum_nonneg fun r _ ↦ ?_
        rw [map_mul]
        exact mul_nonneg (rs.nonneg_aeval_defectStepPoly z _ _)
          (ih r.val r.isLt (lt_trans r.isLt hm))
      · simp
  exact hind j.val j.isLt

private lemma abs_sq_sub_sqrt_le_abs_fourth_sub {w D : ℝ} (hD : 1 ≤ D) :
    |w ^ 2 - Real.sqrt D| ≤ |w ^ 4 - D| := by
  have hsqrt_ge : 1 ≤ Real.sqrt D := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hD
  have hfac : w ^ 4 - D = (w ^ 2 - Real.sqrt D) * (w ^ 2 + Real.sqrt D) := by
    have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (zero_le_one.trans hD)
    calc w ^ 4 - D = (w ^ 2) ^ 2 - Real.sqrt D ^ 2 := by rw [hsq]; ring
      _ = (w ^ 2 - Real.sqrt D) * (w ^ 2 + Real.sqrt D) := by ring
  have hsum_ge : 1 ≤ w ^ 2 + Real.sqrt D := by linarith [sq_nonneg w]
  calc |w ^ 2 - Real.sqrt D|
      = |w ^ 2 - Real.sqrt D| * 1 := (mul_one _).symm
    _ ≤ |w ^ 2 - Real.sqrt D| * |w ^ 2 + Real.sqrt D| := by
        gcongr; rwa [abs_of_pos (zero_lt_one.trans_le hsum_ge)]
    _ = |(w ^ 2 - Real.sqrt D) * (w ^ 2 + Real.sqrt D)| := (abs_mul _ _).symm
    _ = |w ^ 4 - D| := by rw [← hfac]

private lemma abs_sqrt_sub_sqrt_le_abs_sub {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    |Real.sqrt u - Real.sqrt v| ≤ |u - v| := by
  have hsu : 1 ≤ Real.sqrt u := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu
  have hsv : 1 ≤ Real.sqrt v := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hv
  have hfac : u - v = (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) := by
    calc u - v = Real.sqrt u ^ 2 - Real.sqrt v ^ 2 := by
          rw [Real.sq_sqrt (zero_le_one.trans hu), Real.sq_sqrt (zero_le_one.trans hv)]
      _ = (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) := by ring
  have hsum_ge : 1 ≤ Real.sqrt u + Real.sqrt v := by linarith
  calc |Real.sqrt u - Real.sqrt v|
      = |Real.sqrt u - Real.sqrt v| * 1 := (mul_one _).symm
    _ ≤ |Real.sqrt u - Real.sqrt v| * |Real.sqrt u + Real.sqrt v| := by
        gcongr; rwa [abs_of_pos (zero_lt_one.trans_le hsum_ge)]
    _ = |(Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v)| := (abs_mul _ _).symm
    _ = |u - v| := by rw [← hfac]

private lemma abs_sq_sub_xiStar_step {d₀ J : ℕ} {rs : RadSystem d₀ J}
    (hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) (m : ℕ) (hm : m < J) :
    |z (Fin.natAdd d₀ ⟨m, hm⟩) ^ 2 - rs.xiStar (projX z) ⟨m, hm⟩| ≤
      |rs.defectR z ⟨m, hm⟩| +
        ∑ r : Fin m,
          MvPolynomial.aeval (WithLp.ofLp z)
            (rs.defectStepPoly ⟨m, hm⟩ ⟨r.val, lt_trans r.isLt hm⟩) *
            |z (Fin.natAdd d₀ ⟨r.val, lt_trans r.isLt hm⟩) ^ 2 -
              rs.xiStar (projX z) ⟨r.val, lt_trans r.isLt hm⟩| := by
  let jm : Fin J := ⟨m, hm⟩
  have hDj_ge : 1 ≤ MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD jm) :=
    rs.one_le_aeval_scriptD hL jm z
  have hDstar_ge : 1 ≤ MvPolynomial.aeval (joinXY (projX z) (rs.xiStar (projX z))) (rs.DPoly jm) :=
    rs.one_le_aeval_DPoly hL jm (projX z) (rs.xiStar (projX z))
  have hstep1 : |z (Fin.natAdd d₀ jm) ^ 2 -
      Real.sqrt (MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD jm))| ≤ |rs.defectR z jm| :=
    abs_sq_sub_sqrt_le_abs_fourth_sub hDj_ge
  have hstep2 : |Real.sqrt (MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD jm)) -
      rs.xiStar (projX z) jm| ≤
      |MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD jm) -
        MvPolynomial.aeval (joinXY (projX z) (rs.xiStar (projX z))) (rs.DPoly jm)| := by
    rw [rs.xiStar_eq_sqrt hL (projX z) jm]
    exact abs_sqrt_sub_sqrt_le_abs_sub hDj_ge hDstar_ge
  have hDj_eq : MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD jm) =
      MvPolynomial.aeval (joinXY (projX z) (fun r : Fin J ↦ z (Fin.natAdd d₀ r) ^ 2))
        (rs.DPoly jm) := by
    rw [scriptD_def, aeval_subSq]; rfl
  have hlip := abs_aeval_sub_aeval_le_polyEtaLipCoeff (rs.DPoly jm) (projX z)
    (rs.sq_le_aeval_upperRadPoly z) (rs.xiStar_le_aeval_upperRadPoly hL z)
  rw [← hDj_eq] at hlip
  have hrew : (∑ r : Fin J,
      MvPolynomial.aeval (joinXY (projX z)
        (fun l ↦ MvPolynomial.aeval (WithLp.ofLp z) (rs.upperRadPoly l)))
        (polyEtaLipCoeff d₀ J (rs.DPoly jm) r) *
        |z (Fin.natAdd d₀ r) ^ 2 - rs.xiStar (projX z) r|) =
      ∑ r : Fin J,
        MvPolynomial.aeval (WithLp.ofLp z) (rs.defectStepPoly jm r) *
          |z (Fin.natAdd d₀ r) ^ 2 - rs.xiStar (projX z) r| :=
    Finset.sum_congr rfl fun r _ ↦ by rw [defectStepPoly, aeval_subUpperRad]
  have htrunc : (∑ r : Fin J,
      MvPolynomial.aeval (WithLp.ofLp z) (rs.defectStepPoly jm r) *
        |z (Fin.natAdd d₀ r) ^ 2 - rs.xiStar (projX z) r|) =
      ∑ r : Fin m,
        MvPolynomial.aeval (WithLp.ofLp z) (rs.defectStepPoly jm ⟨r.val, lt_trans r.isLt hm⟩) *
          |z (Fin.natAdd d₀ ⟨r.val, lt_trans r.isLt hm⟩) ^ 2 -
            rs.xiStar (projX z) ⟨r.val, lt_trans r.isLt hm⟩| := by
    symm
    refine Finset.sum_of_injOn (fun r : Fin m ↦ (⟨r.val, lt_trans r.isLt hm⟩ : Fin J))
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun r _ hnot ↦ ?_)
      (fun _ _ ↦ rfl)
    have hge : m ≤ r.val := Nat.not_lt.mp fun hr ↦
      hnot ⟨⟨r.val, hr⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [defectStepPoly, polyEtaLipCoeff_eq_zero_of_vars_lt (rs.vars_DPoly jm) hge,
      map_zero, map_zero, zero_mul]
  calc |z (Fin.natAdd d₀ jm) ^ 2 - rs.xiStar (projX z) jm|
      ≤ |z (Fin.natAdd d₀ jm) ^ 2 -
          Real.sqrt (MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD jm))| +
        |Real.sqrt (MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD jm)) -
          rs.xiStar (projX z) jm| := abs_sub_le _ _ _
    _ ≤ |rs.defectR z jm| +
        |MvPolynomial.aeval (WithLp.ofLp z) (rs.scriptD jm) -
          MvPolynomial.aeval (joinXY (projX z) (rs.xiStar (projX z))) (rs.DPoly jm)| :=
        add_le_add hstep1 hstep2
    _ ≤ _ := by linarith [hlip, hrew, htrunc]

/-- Triangular defect bound `|w_j^2 - ξ^*_j(x)| ≤ ∑_i W_{j, i}(x, w) |R_i(x, w)|`. -/
theorem abs_sq_sub_xiStar_le {d₀ J : ℕ} {rs : RadSystem d₀ J}
    (hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL)
    (z : EuclideanSpace ℝ (Fin (d₀ + J))) (j : Fin J) :
    |z (Fin.natAdd d₀ j) ^ 2 - rs.xiStar (projX z) j| ≤
      ∑ i : Fin J,
        MvPolynomial.aeval (WithLp.ofLp z) (rs.defectWeightMat j i) * |rs.defectR z i| := by
  have hind : ∀ (m : ℕ) (hm : m < J),
      |z (Fin.natAdd d₀ ⟨m, hm⟩) ^ 2 - rs.xiStar (projX z) ⟨m, hm⟩| ≤
        ∑ i : Fin J,
          MvPolynomial.aeval (WithLp.ofLp z) (rs.defectWeightMat ⟨m, hm⟩ i) *
            |rs.defectR z i| := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      let jm : Fin J := ⟨m, hm⟩
      have hstep := abs_sq_sub_xiStar_step hL z m hm
      have hsum_ih : (∑ r : Fin m,
          MvPolynomial.aeval (WithLp.ofLp z) (rs.defectStepPoly jm ⟨r.val, lt_trans r.isLt hm⟩) *
            |z (Fin.natAdd d₀ ⟨r.val, lt_trans r.isLt hm⟩) ^ 2 -
              rs.xiStar (projX z) ⟨r.val, lt_trans r.isLt hm⟩|) ≤
          ∑ i : Fin J,
            (∑ r : Fin m,
              MvPolynomial.aeval (WithLp.ofLp z)
                (rs.defectStepPoly jm ⟨r.val, lt_trans r.isLt hm⟩) *
                MvPolynomial.aeval (WithLp.ofLp z)
                  (rs.defectWeightMat ⟨r.val, lt_trans r.isLt hm⟩ i)) *
              |rs.defectR z i| := by
        calc (∑ r : Fin m,
              MvPolynomial.aeval (WithLp.ofLp z)
                (rs.defectStepPoly jm ⟨r.val, lt_trans r.isLt hm⟩) *
                |z (Fin.natAdd d₀ ⟨r.val, lt_trans r.isLt hm⟩) ^ 2 -
                  rs.xiStar (projX z) ⟨r.val, lt_trans r.isLt hm⟩|)
            ≤ ∑ r : Fin m,
                MvPolynomial.aeval (WithLp.ofLp z)
                  (rs.defectStepPoly jm ⟨r.val, lt_trans r.isLt hm⟩) *
                  (∑ i : Fin J,
                    MvPolynomial.aeval (WithLp.ofLp z)
                      (rs.defectWeightMat ⟨r.val, lt_trans r.isLt hm⟩ i) *
                      |rs.defectR z i|) := by
              refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
                (ih r.val r.isLt (lt_trans r.isLt hm)) (rs.nonneg_aeval_defectStepPoly z _ _)
          _ = ∑ i : Fin J,
                (∑ r : Fin m,
                  MvPolynomial.aeval (WithLp.ofLp z)
                    (rs.defectStepPoly jm ⟨r.val, lt_trans r.isLt hm⟩) *
                    MvPolynomial.aeval (WithLp.ofLp z)
                      (rs.defectWeightMat ⟨r.val, lt_trans r.isLt hm⟩ i)) *
                  |rs.defectR z i| := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
      have hrhs_eq : |rs.defectR z jm| +
          ∑ i : Fin J,
            (∑ r : Fin m,
              MvPolynomial.aeval (WithLp.ofLp z)
                (rs.defectStepPoly jm ⟨r.val, lt_trans r.isLt hm⟩) *
                MvPolynomial.aeval (WithLp.ofLp z)
                  (rs.defectWeightMat ⟨r.val, lt_trans r.isLt hm⟩ i)) *
              |rs.defectR z i| =
          ∑ i : Fin J,
            MvPolynomial.aeval (WithLp.ofLp z) (rs.defectWeightMat jm i) * |rs.defectR z i| := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jm),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ jm)]
        have hdiag : |rs.defectR z jm| +
            (∑ r : Fin m,
              MvPolynomial.aeval (WithLp.ofLp z)
                (rs.defectStepPoly jm ⟨r.val, lt_trans r.isLt hm⟩) *
                MvPolynomial.aeval (WithLp.ofLp z)
                  (rs.defectWeightMat ⟨r.val, lt_trans r.isLt hm⟩ jm)) *
              |rs.defectR z jm| =
            MvPolynomial.aeval (WithLp.ofLp z) (rs.defectWeightMat jm jm) *
              |rs.defectR z jm| := by
          have hw_self : rs.defectWeightMat jm jm = 1 := by
            rw [defectWeightMat, defectWeightMatAux]; simp [jm, hm]
          have hzero_r : ∀ r : Fin m,
              MvPolynomial.aeval (WithLp.ofLp z)
                (rs.defectWeightMat ⟨r.val, lt_trans r.isLt hm⟩ jm) = 0 := by
            intro r
            rw [defectWeightMat, defectWeightMatAux]
            simp only [lt_trans r.isLt hm, ↓reduceDIte,
              show jm.val ≠ r.val by dsimp [jm]; omega,
              show ¬(jm.val < r.val) by dsimp [jm]; omega, ↓reduceIte, map_zero]
          simp [hw_self, hzero_r]
        rw [← add_assoc, hdiag]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ jm := (Finset.mem_erase.mp hi).1
        have hne_val : i.val ≠ m := fun h ↦ hne (Fin.ext h)
        rw [defectWeightMat, defectWeightMatAux]
        simp only [jm, hm, ↓reduceDIte, hne_val, ↓reduceIte]
        split_ifs with hlt
        · simp only [map_sum, map_mul, defectWeightMat]
        · have hzero_r : ∀ r : Fin m,
              MvPolynomial.aeval (WithLp.ofLp z)
                (rs.defectWeightMat ⟨r.val, lt_trans r.isLt hm⟩ i) = 0 := by
            intro r
            rw [defectWeightMat, defectWeightMatAux]
            simp only [lt_trans r.isLt hm, ↓reduceDIte,
              show i.val ≠ r.val by omega, show ¬(i.val < r.val) by omega, ↓reduceIte, map_zero]
          simp [hzero_r]
      exact (hstep.trans (add_le_add le_rfl hsum_ih)).trans_eq hrhs_eq
  exact hind j.val j.isLt

lemma subUpperRad_param_spec {d₀ J : ℕ} (rs : ℕ → RadSystem d₀ J)
    (hD : ∀ j : Fin J,
      Computable (fun n ↦ (rs n).DPoly j) ∧
      ∃ B : ℕ, ∀ n, ((rs n).DPoly j).totalDegree ≤ B) :
    Computable (fun n ↦ (rs n).subUpperRad) ∧
      ∃ BT : ℕ, ∀ (n : ℕ) (v : Fin (d₀ + J)), ((rs n).subUpperRad v).totalDegree ≤ BT := by
  have hS := xiStarMajorant_param_spec rs hD
  have hc : Computable (fun n ↦ (rs n).subUpperRad) := by
    refine computable_fin_arrow (α := MvPolynomial (Fin (d₀ + J)) ℚ) (k := d₀ + J)
      (fun v n ↦ (rs n).subUpperRad v) fun v ↦ ?_
    refine Fin.addCases (fun α ↦ ?_) (fun j ↦ ?_) v
    · simp only [subUpperRad, Fin.addCases_left]
      exact Computable.const (MvPolynomial.X (Fin.castAdd J α))
    · have hSj := (hS j.val j.isLt).1
      have hSlift : Computable (fun n ↦ liftBase J ((rs n).xiStarMajorant j)) :=
        (MvPolynomial.computable_rename_fin (Fin.castAdd J)).comp hSj
      simpa [subUpperRad, upperRadPoly] using
        (Computable.const (MvPolynomial.X (Fin.natAdd d₀ j) ^ 2)).add hSlift
  choose BS hBS using fun j : Fin J ↦ (hS j.val j.isLt).2
  refine ⟨hc, max 2 (Finset.univ.sup BS), fun n v ↦ ?_⟩
  refine Fin.addCases (fun α ↦ ?_) (fun j ↦ ?_) v
  · simp only [subUpperRad, Fin.addCases_left, MvPolynomial.totalDegree_X]; omega
  · simp only [subUpperRad, Fin.addCases_right, upperRadPoly]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp
    · exact ((MvPolynomial.totalDegree_rename_le _ _).trans (hBS j n)).trans
        ((Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _))

lemma defectWeightMat_param_spec {d₀ J : ℕ} (rs : ℕ → RadSystem d₀ J)
    (hD : ∀ j : Fin J,
      Computable (fun n ↦ (rs n).DPoly j) ∧
      ∃ B : ℕ, ∀ n, ((rs n).DPoly j).totalDegree ≤ B) :
    ∀ (m : ℕ) (hm : m < J) (i : Fin J),
      Computable (fun n ↦ (rs n).defectWeightMat ⟨m, hm⟩ i) ∧
      ∃ B : ℕ, ∀ n, ((rs n).defectWeightMat ⟨m, hm⟩ i).totalDegree ≤ B := by
  obtain ⟨hsub_c, BT, hBT⟩ := subUpperRad_param_spec rs hD
  have heval_c : Computable (fun p : (Fin (d₀ + J) → MvPolynomial (Fin (d₀ + J)) ℚ) ×
      MvPolynomial (Fin (d₀ + J)) ℚ ↦ MvPolynomial.eval₂ MvPolynomial.C p.1 p.2) :=
    MvPolynomial.computable₂_eval₂_fin (d₀ + J) (MvPolynomial.computable_C_fin (d₀ + J))
  have hstep : ∀ (j i : Fin J),
      Computable (fun n ↦ (rs n).defectStepPoly j i) ∧
      ∃ B : ℕ, ∀ n, ((rs n).defectStepPoly j i).totalDegree ≤ B := by
    intro j i
    obtain ⟨hcL, BL, hBL⟩ := computable_degree_polyEtaLipCoeff (hD j).1 (hD j).2 i
    refine ⟨(heval_c.comp (hsub_c.pair hcL)).of_eq fun n ↦ by
      simp [defectStepPoly, MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq],
      ⟨BL * BT, fun n ↦ ?_⟩⟩
    rw [defectStepPoly]
    exact (totalDegree_aeval_le _ _ BT (hBT n)).trans (Nat.mul_le_mul_right BT (hBL n))
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm i
    by_cases heq : i.val = m
    · refine ⟨(Computable.const 1).of_eq fun n ↦ ?_, ⟨0, fun n ↦ ?_⟩⟩
      · rw [defectWeightMat, defectWeightMatAux]; simp [hm, heq]
      · rw [defectWeightMat, defectWeightMatAux]; simp [hm, heq]
    · by_cases hlt : i.val < m
      · obtain ⟨hcs, Bs, hBs⟩ := computable_degree_fin_sum
          (g := fun (r : Fin m) n ↦
            (rs n).defectStepPoly ⟨m, hm⟩ ⟨r.val, lt_trans r.isLt hm⟩ *
              (rs n).defectWeightMat ⟨r.val, lt_trans r.isLt hm⟩ i)
          (fun r ↦ (hstep _ _).1.mul (ih r.val r.isLt (lt_trans r.isLt hm) i).1)
          (fun r ↦ by
            obtain ⟨B1, hB1⟩ := (hstep ⟨m, hm⟩ ⟨r.val, lt_trans r.isLt hm⟩).2
            obtain ⟨B2, hB2⟩ := (ih r.val r.isLt (lt_trans r.isLt hm) i).2
            exact ⟨B1 + B2, fun n ↦ (MvPolynomial.totalDegree_mul _ _).trans
              (Nat.add_le_add (hB1 n) (hB2 n))⟩)
        refine ⟨hcs.of_eq fun n ↦ ?_, ⟨Bs, fun n ↦ ?_⟩⟩
        · rw [defectWeightMat, defectWeightMatAux]
          simp [hm, heq, hlt, defectWeightMat]
        · rw [defectWeightMat, defectWeightMatAux]
          simp only [hm, ↓reduceDIte, heq, ↓reduceIte, hlt]
          exact hBs n
      · refine ⟨(Computable.const 0).of_eq fun n ↦ ?_, ⟨0, fun n ↦ ?_⟩⟩
        · rw [defectWeightMat, defectWeightMatAux]; simp [hm, heq, hlt]
        · rw [defectWeightMat, defectWeightMatAux]; simp [hm, heq, hlt]

end RadSystem

/-! ### 4. Global Defect Weight Polynomial `W(x, w) ≥ 1` (`lem:defects`) -/

section GlobalDefectWeight

/-- Forcing `φ = (f̃ - f)_{a, b}` along a curve `z : ℝ → ℝ^{d₀ + J}`. -/
noncomputable def radForcing {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (z : ℝ → EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U))) (t : ℝ) :
    (Fin (k + 3) → ℝ) × (Fin (k + 3) → ℝ) :=
  let x := WithLp.toLp 2 (RadSystem.projX (z t))
  (fun i ↦ (compileMonitorRadSystem U n).tildeF (z t) ⟨3 + i.val, by omega⟩ -
      monitorField U n x ⟨3 + i.val, by omega⟩,
   fun i ↦ (compileMonitorRadSystem U n).tildeF (z t) ⟨3 + (k + 3) + i.val, by omega⟩ -
      monitorField U n x ⟨3 + (k + 3) + i.val, by omega⟩)

/-- Along any curve `z`, the `x`-drift `(compileMonitorRadSystem U n).tildeF (z t)` equals the
forced monitor field `monitorForcedField U n (radForcing U n z) t (x t)`. -/
theorem monitorForcedField_radForcing {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (z : ℝ → EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U))) (t : ℝ) :
    monitorForcedField U n (radForcing U n z) t (WithLp.toLp 2 (RadSystem.projX (z t))) =
      WithLp.toLp 2 ((compileMonitorRadSystem U n).tildeF (z t)) := by
  have hclk := tildeF_clock_eq U n (z t)
  refine monitor_ext ?_ ?_ ?_ ?_ ?_
  · rw [monTheta_def, WithLp.ofLp_toLp]; exact hclk.1.symm
  · exact hclk.2.1.symm
  · exact hclk.2.2.symm
  · ext i
    rw [monA_monitorForcedField]
    have h0 := congrFun
      (monA_monitorForcedField U n (fun _ ↦ (0, 0)) 0 (WithLp.toLp 2 (RadSystem.projX (z t)))) i
    simp only [Pi.zero_apply, add_zero] at h0
    dsimp only
    rw [← h0, ← monitorField_def, radForcing]
    change monA (monitorField U n (WithLp.toLp 2 (RadSystem.projX (z t)))) i +
      ((compileMonitorRadSystem U n).tildeF (z t) ⟨3 + i.val, by omega⟩ -
        monitorField U n (WithLp.toLp 2 (RadSystem.projX (z t))) ⟨3 + i.val, by omega⟩) = _
    simp [monA_def]
  · ext i
    rw [monB_monitorForcedField]
    have h0 := congrFun
      (monB_monitorForcedField U n (fun _ ↦ (0, 0)) 0 (WithLp.toLp 2 (RadSystem.projX (z t)))) i
    simp only [Pi.zero_apply, add_zero] at h0
    dsimp only
    rw [← h0, ← monitorField_def, radForcing]
    change monB (monitorField U n (WithLp.toLp 2 (RadSystem.projX (z t)))) i +
      ((compileMonitorRadSystem U n).tildeF (z t) ⟨3 + (k + 3) + i.val, by omega⟩ -
        monitorField U n (WithLp.toLp 2 (RadSystem.projX (z t)))
          ⟨3 + (k + 3) + i.val, by omega⟩) = _
    simp [monB_def]

/-- Polynomial defect weight majorizing `|p(x, w²) - p(x, ξ*(x))| / ‖R(x, w)‖`. -/
noncomputable def polyDefectWeight {d₀ J : ℕ} (rs : RadSystem d₀ J)
    (p : MvPolynomial (Fin (d₀ + J)) ℚ) : MvPolynomial (Fin (d₀ + J)) ℚ :=
  ∑ i : Fin J, ∑ j : Fin J,
    MvPolynomial.aeval rs.subUpperRad (polyEtaLipCoeff d₀ J p j) * rs.defectWeightMat j i

private lemma nonneg_aeval_polyDefectWeight {d₀ J : ℕ} (rs : RadSystem d₀ J)
    (p : MvPolynomial (Fin (d₀ + J)) ℚ) (z : EuclideanSpace ℝ (Fin (d₀ + J))) :
    0 ≤ MvPolynomial.aeval (WithLp.ofLp z) (polyDefectWeight rs p) := by
  rw [polyDefectWeight, map_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [map_mul, rs.aeval_subUpperRad]
  exact mul_nonneg (nonneg_aeval_polyEtaLipCoeff d₀ J p j (RadSystem.projX z)
    (rs.nonneg_aeval_upperRadPoly z)) (rs.nonneg_aeval_defectWeightMat z j i)

private lemma abs_subSq_sub_xiStar_le_polyDefectWeight {d₀ J : ℕ} {rs : RadSystem d₀ J}
    (hL : ∀ x : Fin d₀ → ℝ, 1 ≤ MvPolynomial.aeval x rs.scaleL)
    (p : MvPolynomial (Fin (d₀ + J)) ℚ) (z : EuclideanSpace ℝ (Fin (d₀ + J))) :
    |MvPolynomial.aeval (WithLp.ofLp z) (MvPolynomial.aeval (RadSystem.subSq d₀ J) p) -
        MvPolynomial.aeval (RadSystem.joinXY (RadSystem.projX z)
          (rs.xiStar (RadSystem.projX z))) p| ≤
      MvPolynomial.aeval (WithLp.ofLp z) (polyDefectWeight rs p) * ‖rs.defectVec z‖ := by
  rw [RadSystem.aeval_subSq]
  have hlip := abs_aeval_sub_aeval_le_polyEtaLipCoeff p (RadSystem.projX z)
    (rs.sq_le_aeval_upperRadPoly z) (rs.xiStar_le_aeval_upperRadPoly hL z)
  calc |MvPolynomial.aeval (RadSystem.joinXY (RadSystem.projX z)
          (fun j ↦ z (Fin.natAdd d₀ j) ^ 2)) p -
        MvPolynomial.aeval (RadSystem.joinXY (RadSystem.projX z)
          (rs.xiStar (RadSystem.projX z))) p|
      ≤ ∑ j : Fin J,
          MvPolynomial.aeval (RadSystem.joinXY (RadSystem.projX z)
            (fun l ↦ MvPolynomial.aeval (WithLp.ofLp z) (rs.upperRadPoly l)))
            (polyEtaLipCoeff d₀ J p j) *
            |z (Fin.natAdd d₀ j) ^ 2 - rs.xiStar (RadSystem.projX z) j| := hlip
    _ ≤ ∑ j : Fin J,
          MvPolynomial.aeval (WithLp.ofLp z)
            (MvPolynomial.aeval rs.subUpperRad (polyEtaLipCoeff d₀ J p j)) *
            (∑ i : Fin J,
              MvPolynomial.aeval (WithLp.ofLp z) (rs.defectWeightMat j i) *
                |rs.defectR z i|) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [rs.aeval_subUpperRad]
          exact mul_le_mul_of_nonneg_left (rs.abs_sq_sub_xiStar_le hL z j)
            (nonneg_aeval_polyEtaLipCoeff d₀ J p j (RadSystem.projX z)
              (rs.nonneg_aeval_upperRadPoly z))
    _ = ∑ i : Fin J,
          (∑ j : Fin J,
            MvPolynomial.aeval (WithLp.ofLp z)
              (MvPolynomial.aeval rs.subUpperRad (polyEtaLipCoeff d₀ J p j)) *
              MvPolynomial.aeval (WithLp.ofLp z) (rs.defectWeightMat j i)) *
            |rs.defectR z i| := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
    _ ≤ ∑ i : Fin J,
          (∑ j : Fin J,
            MvPolynomial.aeval (WithLp.ofLp z)
              (MvPolynomial.aeval rs.subUpperRad (polyEtaLipCoeff d₀ J p j)) *
              MvPolynomial.aeval (WithLp.ofLp z) (rs.defectWeightMat j i)) *
            ‖rs.defectVec z‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine mul_le_mul_of_nonneg_left (rs.abs_defectR_le_norm_defectVec z i) ?_
          refine Finset.sum_nonneg fun j _ ↦ ?_
          rw [rs.aeval_subUpperRad]
          exact mul_nonneg (nonneg_aeval_polyEtaLipCoeff d₀ J p j (RadSystem.projX z)
            (rs.nonneg_aeval_upperRadPoly z)) (rs.nonneg_aeval_defectWeightMat z j i)
    _ = MvPolynomial.aeval (WithLp.ofLp z) (polyDefectWeight rs p) * ‖rs.defectVec z‖ := by
          rw [polyDefectWeight, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [map_sum, map_mul]

/-- Global polynomial defect weight `W(x, w) ≥ 1` (`\label{lem:defects}`). -/
noncomputable def monitorDefectWeightPoly {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    MvPolynomial (Fin (3 + 2 * (k + 3) + monitorNumRads U)) ℚ :=
  let rs := compileMonitorRadSystem U n
  1 + (∑ α : Fin (3 + 2 * (k + 3)), polyDefectWeight rs (rs.fieldNum α)) +
    polyDefectWeight rs rs.outNum

/-- `W(x, w) ≥ 1` pointwise on all of `ℝ^{d₀ + J}` (`\label{lem:defects}`). -/
theorem one_le_aeval_monitorDefectWeightPoly {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U))) :
    1 ≤ MvPolynomial.aeval (WithLp.ofLp z) (monitorDefectWeightPoly U n) := by
  rw [monitorDefectWeightPoly, map_add, map_add, map_one, map_sum]
  have hf_nn : 0 ≤ ∑ α : Fin (3 + 2 * (k + 3)),
      MvPolynomial.aeval (WithLp.ofLp z)
        (polyDefectWeight (compileMonitorRadSystem U n)
          ((compileMonitorRadSystem U n).fieldNum α)) :=
    Finset.sum_nonneg fun α _ ↦ nonneg_aeval_polyDefectWeight _ _ z
  have ho_nn : 0 ≤ MvPolynomial.aeval (WithLp.ofLp z)
      (polyDefectWeight (compileMonitorRadSystem U n) (compileMonitorRadSystem U n).outNum) :=
    nonneg_aeval_polyDefectWeight _ _ z
  linarith

private lemma aeval_polyDefectWeight_fieldNum_le {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U)))
    (α : Fin (3 + 2 * (k + 3))) :
    MvPolynomial.aeval (WithLp.ofLp z)
        (polyDefectWeight (compileMonitorRadSystem U n)
          ((compileMonitorRadSystem U n).fieldNum α)) ≤
      MvPolynomial.aeval (WithLp.ofLp z) (monitorDefectWeightPoly U n) := by
  rw [monitorDefectWeightPoly, map_add, map_add, map_one, map_sum]
  have hle : MvPolynomial.aeval (WithLp.ofLp z)
      (polyDefectWeight (compileMonitorRadSystem U n)
        ((compileMonitorRadSystem U n).fieldNum α)) ≤
      ∑ β : Fin (3 + 2 * (k + 3)),
        MvPolynomial.aeval (WithLp.ofLp z)
          (polyDefectWeight (compileMonitorRadSystem U n)
            ((compileMonitorRadSystem U n).fieldNum β)) :=
    Finset.single_le_sum (fun β _ ↦ nonneg_aeval_polyDefectWeight _ _ z) (Finset.mem_univ α)
  have ho_nn : 0 ≤ MvPolynomial.aeval (WithLp.ofLp z)
      (polyDefectWeight (compileMonitorRadSystem U n) (compileMonitorRadSystem U n).outNum) :=
    nonneg_aeval_polyDefectWeight _ _ z
  linarith

private lemma aeval_polyDefectWeight_outNum_le {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U))) :
    MvPolynomial.aeval (WithLp.ofLp z)
        (polyDefectWeight (compileMonitorRadSystem U n)
          (compileMonitorRadSystem U n).outNum) ≤
      MvPolynomial.aeval (WithLp.ofLp z) (monitorDefectWeightPoly U n) := by
  rw [monitorDefectWeightPoly, map_add, map_add, map_one, map_sum]
  have hf_nn : 0 ≤ ∑ α : Fin (3 + 2 * (k + 3)),
      MvPolynomial.aeval (WithLp.ofLp z)
        (polyDefectWeight (compileMonitorRadSystem U n)
          ((compileMonitorRadSystem U n).fieldNum α)) :=
    Finset.sum_nonneg fun α _ ↦ nonneg_aeval_polyDefectWeight _ _ z
  linarith

private lemma abs_tildeF_sub_smoothedMonitorField_le {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U)))
    (α : Fin (3 + 2 * (k + 3))) :
    |(compileMonitorRadSystem U n).tildeF z α -
        smoothedMonitorField U n (WithLp.toLp 2 (RadSystem.projX z)) α| ≤
      MvPolynomial.aeval (WithLp.ofLp z) (monitorDefectWeightPoly U n) *
        ‖(compileMonitorRadSystem U n).defectVec z‖ := by
  let rs := compileMonitorRadSystem U n
  let x := WithLp.toLp 2 (RadSystem.projX z)
  let xStar : EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U)) :=
    WithLp.toLp 2 (RadSystem.joinXY (RadSystem.projX z)
      (fun j ↦ Real.sqrt (rs.xiStar (RadSystem.projX z) j)))
  have hstar : ∀ j, xStar (Fin.natAdd (3 + 2 * (k + 3)) j) ^ 2 =
      rs.xiStar (RadSystem.projX xStar) j := fun j ↦ by
    have hpx : RadSystem.projX xStar = RadSystem.projX z := by
      ext β; simp [xStar, RadSystem.projX_def]
    simp only [xStar, hpx, RadSystem.joinXY_natAdd]
    exact Real.sq_sqrt (zero_le_one.trans
      (rs.one_le_xiStar (one_le_aeval_monitorScalePoly U n) _ j))
  have hsm_eq : smoothedMonitorField U n x α = rs.tildeF xStar α := by
    have h := congrFun (congrArg WithLp.ofLp
      (tildeF_eq_smoothedMonitorField_of_sq_w_eq_xiStar U n hstar)) α
    have hpx : RadSystem.projX xStar = RadSystem.projX z := by
      ext β; simp [xStar, RadSystem.projX_def]
    simpa [x, hpx] using h.symm
  have hpx_eq : RadSystem.projX xStar = RadSystem.projX z := by
    ext β; simp [xStar, RadSystem.projX_def]
  rw [hsm_eq, RadSystem.tildeF_def, RadSystem.tildeF_def, hpx_eq, ← sub_div, abs_div]
  set Lx := MvPolynomial.aeval (RadSystem.projX z) rs.scaleL
  have hLx_ge : 1 ≤ Lx := one_le_aeval_monitorScalePoly U n (RadSystem.projX z)
  have hpow_ge : 1 ≤ |Lx ^ rs.fieldPowL α| := by
    rw [abs_of_pos (pow_pos (zero_lt_one.trans_le hLx_ge) _)]
    exact one_le_pow₀ hLx_ge
  have hnum_eq : MvPolynomial.aeval (WithLp.ofLp xStar) (rs.tildeNumF α) =
      MvPolynomial.aeval (RadSystem.joinXY (RadSystem.projX z) (rs.xiStar (RadSystem.projX z)))
        (rs.fieldNum α) := by
    rw [RadSystem.tildeNumF_def, RadSystem.aeval_subSq]
    have hjoin : RadSystem.joinXY (fun β ↦ (WithLp.ofLp xStar)
        (Fin.castAdd (monitorNumRads U) β))
        (fun j ↦ (WithLp.ofLp xStar) (Fin.natAdd (3 + 2 * (k + 3)) j) ^ 2) =
        RadSystem.joinXY (RadSystem.projX z) (rs.xiStar (RadSystem.projX z)) := by
      ext v; refine Fin.addCases (fun β ↦ by simp [xStar]) (fun j ↦ ?_) v
      simp only [xStar, RadSystem.joinXY_natAdd]
      exact Real.sq_sqrt (zero_le_one.trans
        (rs.one_le_xiStar (one_le_aeval_monitorScalePoly U n) _ j))
    rw [hjoin]
  calc |MvPolynomial.aeval (WithLp.ofLp z) (rs.tildeNumF α) -
          MvPolynomial.aeval (WithLp.ofLp xStar) (rs.tildeNumF α)| / |Lx ^ rs.fieldPowL α|
      ≤ |MvPolynomial.aeval (WithLp.ofLp z) (rs.tildeNumF α) -
          MvPolynomial.aeval (WithLp.ofLp xStar) (rs.tildeNumF α)| :=
        div_le_self (abs_nonneg _) hpow_ge
    _ = |MvPolynomial.aeval (WithLp.ofLp z) (MvPolynomial.aeval (RadSystem.subSq _ _)
          (rs.fieldNum α)) -
        MvPolynomial.aeval (RadSystem.joinXY (RadSystem.projX z) (rs.xiStar (RadSystem.projX z)))
          (rs.fieldNum α)| := by rw [← RadSystem.tildeNumF_def, hnum_eq]
    _ ≤ MvPolynomial.aeval (WithLp.ofLp z) (polyDefectWeight rs (rs.fieldNum α)) *
          ‖rs.defectVec z‖ :=
        abs_subSq_sub_xiStar_le_polyDefectWeight (one_le_aeval_monitorScalePoly U n) _ z
    _ ≤ MvPolynomial.aeval (WithLp.ofLp z) (monitorDefectWeightPoly U n) *
          ‖rs.defectVec z‖ :=
        mul_le_mul_of_nonneg_right (aeval_polyDefectWeight_fieldNum_le U n z α) (norm_nonneg _)

/-- Global forcing bound `\nrm{\tilde f - f} \le \sigma(\theta) + W |R|` (`\eqref{eq:defects}`). -/
theorem forcingNorm_radForcing_le {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (z : ℝ → EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U))) (t : ℝ) :
    forcingNorm (radForcing U n z t) ≤
      monitorSigma (monTheta (WithLp.toLp 2 (RadSystem.projX (z t)))) +
        MvPolynomial.aeval (WithLp.ofLp (z t)) (monitorDefectWeightPoly U n) *
          ‖(compileMonitorRadSystem U n).defectVec (z t)‖ := by
  let x := WithLp.toLp 2 (RadSystem.projX (z t))
  have hnonneg : 0 ≤ monitorSigma (monTheta x) +
      MvPolynomial.aeval (WithLp.ofLp (z t)) (monitorDefectWeightPoly U n) *
        ‖(compileMonitorRadSystem U n).defectVec (z t)‖ := by
    have hW := one_le_aeval_monitorDefectWeightPoly U n (z t)
    linarith [monitorSigma_pos (monTheta x),
      mul_nonneg (zero_le_one.trans hW)
        (norm_nonneg ((compileMonitorRadSystem U n).defectVec (z t)))]
  have hcoord : ∀ α : Fin (3 + 2 * (k + 3)),
      |(compileMonitorRadSystem U n).tildeF (z t) α - monitorField U n x α| ≤
        monitorSigma (monTheta x) +
          MvPolynomial.aeval (WithLp.ofLp (z t)) (monitorDefectWeightPoly U n) *
            ‖(compileMonitorRadSystem U n).defectVec (z t)‖ := by
    intro α
    calc |(compileMonitorRadSystem U n).tildeF (z t) α - monitorField U n x α|
        ≤ |(compileMonitorRadSystem U n).tildeF (z t) α - smoothedMonitorField U n x α| +
            |smoothedMonitorField U n x α - monitorField U n x α| := abs_sub_le _ _ _
      _ ≤ MvPolynomial.aeval (WithLp.ofLp (z t)) (monitorDefectWeightPoly U n) *
            ‖(compileMonitorRadSystem U n).defectVec (z t)‖ + monitorSigma (monTheta x) :=
          add_le_add (abs_tildeF_sub_smoothedMonitorField_le U n (z t) α)
            (norm_smoothedMonitorField_sub_le U n x α)
      _ = _ := add_comm _ _
  rw [forcingNorm_def]
  refine max_le ?_ ?_ <;> rw [pi_norm_le_iff_of_nonneg hnonneg] <;> intro i
  · exact hcoord ⟨3 + i.val, by omega⟩
  · exact hcoord ⟨3 + (k + 3) + i.val, by omega⟩

/-- Global output bound `|\tilde o - o| \le \sigma(\theta) + W |R|` (`\eqref{eq:defects}`). -/
theorem abs_tildeO_sub_monitorOutput_le {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U))) :
    |(compileMonitorRadSystem U n).tildeO z -
        monitorOutput k (WithLp.toLp 2 (RadSystem.projX z))| ≤
      monitorSigma (monTheta (WithLp.toLp 2 (RadSystem.projX z))) +
        MvPolynomial.aeval (WithLp.ofLp z) (monitorDefectWeightPoly U n) *
          ‖(compileMonitorRadSystem U n).defectVec z‖ := by
  let rs := compileMonitorRadSystem U n
  let x := WithLp.toLp 2 (RadSystem.projX z)
  let xStar : EuclideanSpace ℝ (Fin (3 + 2 * (k + 3) + monitorNumRads U)) :=
    WithLp.toLp 2 (RadSystem.joinXY (RadSystem.projX z)
      (fun j ↦ Real.sqrt (rs.xiStar (RadSystem.projX z) j)))
  have hstar : ∀ j, xStar (Fin.natAdd (3 + 2 * (k + 3)) j) ^ 2 =
      rs.xiStar (RadSystem.projX xStar) j := fun j ↦ by
    have hpx : RadSystem.projX xStar = RadSystem.projX z := by
      ext β; simp [xStar, RadSystem.projX_def]
    simp only [xStar, hpx, RadSystem.joinXY_natAdd]
    exact Real.sq_sqrt (zero_le_one.trans
      (rs.one_le_xiStar (one_le_aeval_monitorScalePoly U n) _ j))
  have hsm_eq : smoothedMonitorOutput U n x = rs.tildeO xStar := by
    have h := tildeO_eq_smoothedMonitorOutput_of_sq_w_eq_xiStar U n hstar
    have hpx : RadSystem.projX xStar = RadSystem.projX z := by
      ext β; simp [xStar, RadSystem.projX_def]
    simpa [x, hpx] using h.symm
  have hpx_eq : RadSystem.projX xStar = RadSystem.projX z := by
    ext β; simp [xStar, RadSystem.projX_def]
  have htildeO : |rs.tildeO z - smoothedMonitorOutput U n x| ≤
      MvPolynomial.aeval (WithLp.ofLp z) (monitorDefectWeightPoly U n) * ‖rs.defectVec z‖ := by
    rw [hsm_eq, RadSystem.tildeO_def, RadSystem.tildeO_def, hpx_eq, ← sub_div, abs_div]
    set Lx := MvPolynomial.aeval (RadSystem.projX z) rs.scaleL
    have hLx_ge : 1 ≤ Lx := one_le_aeval_monitorScalePoly U n (RadSystem.projX z)
    have hpow_ge : 1 ≤ |Lx ^ rs.outPowL| := by
      rw [abs_of_pos (pow_pos (zero_lt_one.trans_le hLx_ge) _)]
      exact one_le_pow₀ hLx_ge
    have hnum_eq : MvPolynomial.aeval (WithLp.ofLp xStar) rs.tildeNumO =
        MvPolynomial.aeval (RadSystem.joinXY (RadSystem.projX z) (rs.xiStar (RadSystem.projX z)))
          rs.outNum := by
      rw [RadSystem.tildeNumO_def, RadSystem.aeval_subSq]
      have hjoin : RadSystem.joinXY (fun β ↦ (WithLp.ofLp xStar)
          (Fin.castAdd (monitorNumRads U) β))
          (fun j ↦ (WithLp.ofLp xStar) (Fin.natAdd (3 + 2 * (k + 3)) j) ^ 2) =
          RadSystem.joinXY (RadSystem.projX z) (rs.xiStar (RadSystem.projX z)) := by
        ext v; refine Fin.addCases (fun β ↦ by simp [xStar]) (fun j ↦ ?_) v
        simp only [xStar, RadSystem.joinXY_natAdd]
        exact Real.sq_sqrt (zero_le_one.trans
          (rs.one_le_xiStar (one_le_aeval_monitorScalePoly U n) _ j))
      rw [hjoin]
    calc |MvPolynomial.aeval (WithLp.ofLp z) rs.tildeNumO -
            MvPolynomial.aeval (WithLp.ofLp xStar) rs.tildeNumO| / |Lx ^ rs.outPowL|
        ≤ |MvPolynomial.aeval (WithLp.ofLp z) rs.tildeNumO -
            MvPolynomial.aeval (WithLp.ofLp xStar) rs.tildeNumO| :=
          div_le_self (abs_nonneg _) hpow_ge
      _ = |MvPolynomial.aeval (WithLp.ofLp z) (MvPolynomial.aeval (RadSystem.subSq _ _)
            rs.outNum) -
          MvPolynomial.aeval (RadSystem.joinXY (RadSystem.projX z) (rs.xiStar (RadSystem.projX z)))
            rs.outNum| := by rw [← RadSystem.tildeNumO_def, hnum_eq]
      _ ≤ MvPolynomial.aeval (WithLp.ofLp z) (polyDefectWeight rs rs.outNum) *
            ‖rs.defectVec z‖ :=
          abs_subSq_sub_xiStar_le_polyDefectWeight (one_le_aeval_monitorScalePoly U n) _ z
      _ ≤ MvPolynomial.aeval (WithLp.ofLp z) (monitorDefectWeightPoly U n) *
            ‖rs.defectVec z‖ :=
          mul_le_mul_of_nonneg_right (aeval_polyDefectWeight_outNum_le U n z) (norm_nonneg _)
  calc |rs.tildeO z - monitorOutput k x|
      ≤ |rs.tildeO z - smoothedMonitorOutput U n x| +
          |smoothedMonitorOutput U n x - monitorOutput k x| := abs_sub_le _ _ _
    _ ≤ MvPolynomial.aeval (WithLp.ofLp z) (monitorDefectWeightPoly U n) * ‖rs.defectVec z‖ +
          monitorSigma (monTheta x) :=
        add_le_add htildeO (abs_smoothedMonitorOutput_sub_le U n x)
    _ = _ := add_comm _ _

/-- `n ↦ monitorDefectWeightPoly U n` is computable with degree bounded independently of `n`
(`\label{lem:defects}`). -/
theorem computable_monitorDefectWeightPoly {k S : ℕ} (U : RegMachine k S) :
    Computable (monitorDefectWeightPoly U) ∧
      ∃ B : ℕ, ∀ n : ℕ, (monitorDefectWeightPoly U n).totalDegree ≤ B := by
  let d₀ := 3 + 2 * (k + 3)
  let J := monitorNumRads U
  obtain ⟨_, _, _, _, hfn, hon, _, hD, _, _, _, _⟩ := compileMonitorRadSystem_effective U
  obtain ⟨hsub_c, BT, hBT⟩ := RadSystem.subUpperRad_param_spec (compileMonitorRadSystem U) hD
  have hW_mat := RadSystem.defectWeightMat_param_spec (compileMonitorRadSystem U) hD
  have heval_c : Computable (fun p : (Fin (d₀ + J) → MvPolynomial (Fin (d₀ + J)) ℚ) ×
      MvPolynomial (Fin (d₀ + J)) ℚ ↦ MvPolynomial.eval₂ MvPolynomial.C p.1 p.2) :=
    MvPolynomial.computable₂_eval₂_fin (d₀ + J) (MvPolynomial.computable_C_fin (d₀ + J))
  have hpdw : ∀ (p : ℕ → MvPolynomial (Fin (d₀ + J)) ℚ),
      Computable p → (∃ B : ℕ, ∀ n, (p n).totalDegree ≤ B) →
      Computable (fun n ↦ polyDefectWeight (compileMonitorRadSystem U n) (p n)) ∧
      ∃ B : ℕ, ∀ n, (polyDefectWeight (compileMonitorRadSystem U n) (p n)).totalDegree ≤ B := by
    intro p hpc hpB
    refine computable_degree_fin_sum
      (g := fun (i : Fin J) n ↦ ∑ j : Fin J,
        MvPolynomial.aeval (compileMonitorRadSystem U n).subUpperRad
          (polyEtaLipCoeff d₀ J (p n) j) *
          (compileMonitorRadSystem U n).defectWeightMat j i)
      (fun i ↦ computable_degree_fin_sum
        (g := fun (j : Fin J) n ↦
          MvPolynomial.aeval (compileMonitorRadSystem U n).subUpperRad
            (polyEtaLipCoeff d₀ J (p n) j) *
            (compileMonitorRadSystem U n).defectWeightMat j i)
        (fun j ↦ by
          obtain ⟨hcL, _⟩ := computable_degree_polyEtaLipCoeff hpc hpB j
          obtain ⟨hcW, _⟩ := hW_mat j.val j.isLt i
          exact ((heval_c.comp (hsub_c.pair hcL)).of_eq fun n ↦ by
            simp [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]).mul hcW)
        (fun j ↦ by
          obtain ⟨_, BL, hBL⟩ := computable_degree_polyEtaLipCoeff hpc hpB j
          obtain ⟨_, BW, hBW⟩ := hW_mat j.val j.isLt i
          exact ⟨BL * BT + BW, fun n ↦ (MvPolynomial.totalDegree_mul _ _).trans
            (Nat.add_le_add ((totalDegree_aeval_le _ _ BT (hBT n)).trans
              (Nat.mul_le_mul_right BT (hBL n))) (hBW n))⟩) |>.1)
      (fun i ↦ computable_degree_fin_sum
        (g := fun (j : Fin J) n ↦
          MvPolynomial.aeval (compileMonitorRadSystem U n).subUpperRad
            (polyEtaLipCoeff d₀ J (p n) j) *
            (compileMonitorRadSystem U n).defectWeightMat j i)
        (fun j ↦ by
          obtain ⟨hcL, _⟩ := computable_degree_polyEtaLipCoeff hpc hpB j
          obtain ⟨hcW, _⟩ := hW_mat j.val j.isLt i
          exact ((heval_c.comp (hsub_c.pair hcL)).of_eq fun n ↦ by
            simp [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]).mul hcW)
        (fun j ↦ by
          obtain ⟨_, BL, hBL⟩ := computable_degree_polyEtaLipCoeff hpc hpB j
          obtain ⟨_, BW, hBW⟩ := hW_mat j.val j.isLt i
          exact ⟨BL * BT + BW, fun n ↦ (MvPolynomial.totalDegree_mul _ _).trans
            (Nat.add_le_add ((totalDegree_aeval_le _ _ BT (hBT n)).trans
              (Nat.mul_le_mul_right BT (hBL n))) (hBW n))⟩) |>.2)
  obtain ⟨hcf, Bf, hBf⟩ := computable_degree_fin_sum
    (g := fun (α : Fin d₀) n ↦ polyDefectWeight (compileMonitorRadSystem U n)
      ((compileMonitorRadSystem U n).fieldNum α))
    (fun α ↦ (hpdw _ (hfn α).1 (hfn α).2).1)
    (fun α ↦ (hpdw _ (hfn α).1 (hfn α).2).2)
  obtain ⟨hco, Bo, hBo⟩ := hpdw _ hon.1 hon.2
  refine ⟨(((Computable.const 1).add hcf).add hco).of_eq fun _ ↦ rfl,
    ⟨max Bf Bo, fun n ↦ ?_⟩⟩
  rw [monitorDefectWeightPoly]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le_max ((MvPolynomial.totalDegree_add _ _).trans (by simpa using hBf n)) (hBo n))

end GlobalDefectWeight

end Papers.arxiv_2609_22058
