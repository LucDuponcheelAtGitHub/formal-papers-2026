module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Weiwei Yang, Margaret Capetz,
   Baosen Zhang, "GridSFM: A Foundation Model for Solving AC Optimal Power Flow",
   arXiv:2609.30173 (v1), https://arxiv.org/abs/2609.30173. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30173.Witness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Erratum 2 Counterexample: Omitted Diagonal Self-Admittance Dominance

Compiling counterexample on a genuine `ACOPFGrid 1 2 1` network demonstrating why diagonal
self-admittance dominance `|Y_{ii}| ≤ ∑_{k ≠ i} |Y_{ik}|` (or inclusion of `|Y_{ii}|` in the
curvature bound `M`, as in `maxFullAdmittanceSum`) is required in `Assumption 1`, `Lemma 3`, and
`Theorem 1` even when `vUpperMax ≤ 2`:

- `erratumSelfAdmittanceGrid` has `vMin = 0`, `vMax = 2` (`vUpperMax = 2 ≤ 2`), large shunt
  `G₀₀ = G₁₁ = 100`, and small branch `B₀₁ = B₁₀ = 1 / 10`.
- `erratumSelfAdmittance_mainAssumption` verifies `vUpperMax ≤ 2` and `MainAssumption` at
  `xStar = (0, 1, ...)` with `R₀ = 1 / 2`, `σMin = 1 / 2`, `M = 3`, `δ = 1 / 6 ≤ 1 / 2` (despite
  boundary inequality `vLower 0` being active at `v₀ = 0`).
- `erratumSelfAdmittance_refutes_lemma3_and_thm1` refutes both `eq:reach-growth` and projection
  uniqueness at `xHat = xStar + (1 / 25) e_{p_0^g} ∈ B(xStar, δ / 2)`.

## Main declarations

- `Papers.arxiv_2609_30173.erratumSelfAdmittanceGrid`, `erratumSelfAdmittanceXStar`,
  `erratumSelfAdmittanceZeta`, `erratumSelfAdmittance_mainAssumption`,
  `erratumSelfAdmittance_refutes_lemma3_and_thm1`

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.30173v2`):
`\label{assumption:main}` / `\label{eq:Mdelta}` (`1447-1478`), `\label{thm:proj}` (`1520-1532`),
`\label{lem:reach}` (`1543-1552`), and Appendix A.3 (`2072-2081`).

## Formalization Notes

Documents Formalization Notes item 2; see `Papers/arxiv_2609_30173/README.md`.
-/

public section

namespace Papers.arxiv_2609_30173

open Optimization VariationalAnalysis
open scoped BigOperators Gradient InnerProductSpace Matrix

private theorem fin2_cases_zero (a b : ℝ) : Fin.cases a (fun _ ↦ b) (0 : Fin 2) = a := by rfl

private theorem fin2_cases_one (a b : ℝ) : Fin.cases a (fun _ ↦ b) (1 : Fin 2) = b := by
  rw [← Fin.succ_zero_eq_one, Fin.cases_succ]

attribute [local simp] fin2_cases_zero fin2_cases_one

/-! ### Private Gradient Helpers for 2-Bus `v₀` Coordinate -/

section PrivateHelpers

private theorem twoBus_grad_v0_tildeH_eq (grid : ACOPFGrid 1 2 1) (x : LiftedState 1 2 1)
    (k : IneqConIdx 1 2 1) :
    ∇ (grid.tildeH k) x (.v 0) =
      if k = .vLower 0 then -1 else if k = .vUpper 0 then 1 else 0 := by
  refine grad_coord_eq_of_line ((grid.differentiable_tildeH k) x) ?_
  cases k with
  | pGenLower g =>
      simp only [ACOPFGrid.tildeH_pGenLower]
      have hd := (hasDerivAt_const (0 : ℝ) (grid.pGenMin g)).sub
        (hasDerivAt_line_single x (.v 0) (.pGen g) 0)
      refine hd.congr_deriv ?_; simp
  | pGenUpper g =>
      simp only [ACOPFGrid.tildeH_pGenUpper]
      have hd := (hasDerivAt_line_single x (.v 0) (.pGen g) 0).sub
        (hasDerivAt_const (0 : ℝ) (grid.pGenMax g))
      refine hd.congr_deriv ?_; simp
  | qGenLower g =>
      simp only [ACOPFGrid.tildeH_qGenLower]
      have hd := (hasDerivAt_const (0 : ℝ) (grid.qGenMin g)).sub
        (hasDerivAt_line_single x (.v 0) (.qGen g) 0)
      refine hd.congr_deriv ?_; simp
  | qGenUpper g =>
      simp only [ACOPFGrid.tildeH_qGenUpper]
      have hd := (hasDerivAt_line_single x (.v 0) (.qGen g) 0).sub
        (hasDerivAt_const (0 : ℝ) (grid.qGenMax g))
      refine hd.congr_deriv ?_; simp
  | vLower i =>
      fin_cases i
      · simp only [ACOPFGrid.tildeH_vLower]
        have hd := (hasDerivAt_const (0 : ℝ) (grid.vMin 0)).sub
          (hasDerivAt_line_single x (.v 0) (.v 0) 0)
        refine hd.congr_deriv ?_; simp
      · simp only [ACOPFGrid.tildeH_vLower]
        have hd := (hasDerivAt_const (0 : ℝ) (grid.vMin 1)).sub
          (hasDerivAt_line_single x (.v 0) (.v 1) 0)
        refine hd.congr_deriv ?_; simp
  | vUpper i =>
      fin_cases i
      · simp only [ACOPFGrid.tildeH_vUpper]
        have hd := (hasDerivAt_line_single x (.v 0) (.v 0) 0).sub
          (hasDerivAt_const (0 : ℝ) (grid.vMax 0))
        refine hd.congr_deriv ?_; simp
      · simp only [ACOPFGrid.tildeH_vUpper]
        have hd := (hasDerivAt_line_single x (.v 0) (.v 1) 0).sub
          (hasDerivAt_const (0 : ℝ) (grid.vMax 1))
        refine hd.congr_deriv ?_; simp
  | branchApparent ℓ =>
      simp only [ACOPFGrid.tildeH_branchApparent]
      have hp := (hasDerivAt_line_single x (.v 0) (.pFlow ℓ) 0).pow 2
      have hq := (hasDerivAt_line_single x (.v 0) (.qFlow ℓ) 0).pow 2
      have hd := (hp.add hq).sub (hasDerivAt_const (0 : ℝ) (grid.sMax ℓ ^ 2))
      refine hd.congr_deriv ?_; simp

private theorem hasDerivAt_const_sub_quad (a b c : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c - (a * s ^ 2 + b * s)) (-b) 0 := by
  have hpoly : HasDerivAt (fun s : ℝ ↦ a * s ^ 2 + b * s) b 0 := by
    have h1 := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul a).add ((hasDerivAt_id (0 : ℝ)).mul_const b)
    have hfun : (fun s : ℝ ↦ a * s ^ 2 + b * s) = (fun s ↦ a * s ^ 2) + fun s ↦ s * b := by
      ext s; simp [mul_comm]
    rw [hfun]
    exact h1.congr_deriv (by ring)
  exact ((hasDerivAt_const (0 : ℝ) c).sub hpoly).congr_deriv (by ring)

private theorem abs_mul_tenth_le {v1 c : ℝ} (hv1 : |v1| ≤ 3 / 2) (hc : |c| ≤ 1) :
    |v1 * (1 / 10 : ℝ) * c| ≤ 3 / 20 := by
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  nlinarith [abs_nonneg v1, abs_nonneg c]

end PrivateHelpers

/-! ### Erratum 2 Counterexample (`vUpperMax = 2 ≤ 2`, Large Shunt `G₀₀ = 100`) -/

section ErratumSelfAdmittance

/-- 2-bus network with `vUpperMax = 2 ≤ 2`, `G₀₀ = G₁₁ = 100`, `B₀₁ = B₁₀ = 1 / 10` satisfying
`MainAssumption` (`R₀ = 1 / 2`, `σMin = 1 / 2`, `M = 3`, `δ = 1 / 6 ≤ 1 / 2`) while omitting
diagonal self-admittance `|Y_{ii}|` control, refuting Lemma 3 and Theorem 1(i). -/
noncomputable def erratumSelfAdmittanceGrid : ACOPFGrid 1 2 1 :=
  mkTwoBusGrid 100 0 0 (1 / 10 : ℝ) (-200) 200 (-100) 100 0 2 100
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun g p ↦ Fin.cases (p ^ 2) (fun _ ↦ 0) g)

/-- Definitional unfolding of `erratumSelfAdmittanceGrid`. -/
theorem erratumSelfAdmittanceGrid_def :
    erratumSelfAdmittanceGrid =
      mkTwoBusGrid 100 0 0 (1 / 10 : ℝ) (-200) 200 (-100) 100 0 2 100
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun g p ↦ Fin.cases (p ^ 2) (fun _ ↦ 0) g) := by
  rfl

/-- Target state `xStar` on `erratumSelfAdmittanceGrid` (`v₀ = 0, v₁ = 1`, `θ₁ = 0`,
`p₀^g = 0, p₁^g = 100`, reactive generation and flows `0`). -/
noncomputable def erratumSelfAdmittanceXStar : LiftedState 1 2 1 :=
  WithLp.toLp 2 fun
    | .v i => Fin.cases 0 (fun _ ↦ 1) i
    | .theta _ => 0
    | .pGen g => Fin.cases 0 (fun _ ↦ 100) g
    | .qGen _ => 0
    | .pFlow _ => 0
    | .qFlow _ => 0

@[simp]
theorem erratumSelfAdmittanceXStar_v (i : Fin 2) :
    erratumSelfAdmittanceXStar (.v i) = Fin.cases 0 (fun _ ↦ 1) i := by rfl

@[simp]
theorem erratumSelfAdmittanceXStar_theta (i : Fin 1) :
    erratumSelfAdmittanceXStar (.theta i) = 0 := by rfl

@[simp]
theorem erratumSelfAdmittanceXStar_pGen (g : Fin 2) :
    erratumSelfAdmittanceXStar (.pGen g) = Fin.cases 0 (fun _ ↦ 100) g := by rfl

@[simp]
theorem erratumSelfAdmittanceXStar_qGen (g : Fin 2) :
    erratumSelfAdmittanceXStar (.qGen g) = 0 := by rfl

@[simp]
theorem erratumSelfAdmittanceXStar_pFlow (ℓ : Fin 1) :
    erratumSelfAdmittanceXStar (.pFlow ℓ) = 0 := by rfl

@[simp]
theorem erratumSelfAdmittanceXStar_qFlow (ℓ : Fin 1) :
    erratumSelfAdmittanceXStar (.qFlow ℓ) = 0 := by rfl

/-- Competitor feasible state `ζ` on `erratumSelfAdmittanceGrid` closer to `xHat` than `xStar`. -/
noncomputable def erratumSelfAdmittanceZeta : LiftedState 1 2 1 :=
  WithLp.toLp 2 fun
    | .v i => Fin.cases (1 / 100 : ℝ) (fun _ ↦ 1) i
    | .theta _ => 0
    | .pGen g => Fin.cases (1 / 100 : ℝ) (fun _ ↦ 100) g
    | .qGen _ => -(1 / 1000 : ℝ)
    | .pFlow _ => 0
    | .qFlow _ => -(1 / 1000 : ℝ)

@[simp]
theorem erratumSelfAdmittanceZeta_v (i : Fin 2) :
    erratumSelfAdmittanceZeta (.v i) = Fin.cases (1 / 100 : ℝ) (fun _ ↦ 1) i := by rfl

@[simp]
theorem erratumSelfAdmittanceZeta_theta (i : Fin 1) :
    erratumSelfAdmittanceZeta (.theta i) = 0 := by rfl

@[simp]
theorem erratumSelfAdmittanceZeta_pGen (g : Fin 2) :
    erratumSelfAdmittanceZeta (.pGen g) = Fin.cases (1 / 100 : ℝ) (fun _ ↦ 100) g := by rfl

@[simp]
theorem erratumSelfAdmittanceZeta_qGen (g : Fin 2) :
    erratumSelfAdmittanceZeta (.qGen g) = -(1 / 1000 : ℝ) := by rfl

@[simp]
theorem erratumSelfAdmittanceZeta_pFlow (ℓ : Fin 1) :
    erratumSelfAdmittanceZeta (.pFlow ℓ) = 0 := by rfl

@[simp]
theorem erratumSelfAdmittanceZeta_qFlow (ℓ : Fin 1) :
    erratumSelfAdmittanceZeta (.qFlow ℓ) = -(1 / 1000 : ℝ) := by rfl

private theorem erratumSelfAdmittance_vUpperMax :
    erratumSelfAdmittanceGrid.vUpperMax = 2 := by
  rw [ACOPFGrid.vUpperMax_def, erratumSelfAdmittanceGrid_def]
  simp

private theorem erratumSelfAdmittance_maxOffDiagAdmittanceSum :
    erratumSelfAdmittanceGrid.maxOffDiagAdmittanceSum = 1 / 10 := by
  rw [ACOPFGrid.maxOffDiagAdmittanceSum_def, erratumSelfAdmittanceGrid_def]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · fin_cases i <;> simp [ACOPFGrid.admittanceMag_def]
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2)))
    simp [ACOPFGrid.admittanceMag_def]

private theorem erratumSelfAdmittance_curvatureBound :
    erratumSelfAdmittanceGrid.curvatureBound = 3 := by
  rw [ACOPFGrid.curvatureBound_def, ACOPFGrid.kappaFactor_def, erratumSelfAdmittance_vUpperMax,
    erratumSelfAdmittance_maxOffDiagAdmittanceSum]
  norm_num

private theorem erratumSelfAdmittance_reachScale :
    erratumSelfAdmittanceGrid.reachScale (1 / 2) = 1 / 6 := by
  rw [ACOPFGrid.reachScale_def, erratumSelfAdmittance_curvatureBound]
  norm_num

private theorem erratumSelfAdmittanceXStar_feasible :
    erratumSelfAdmittanceXStar ∈ erratumSelfAdmittanceGrid.feasibleSet := by
  rw [ACOPFGrid.mem_feasibleSet_iff, erratumSelfAdmittanceGrid_def]
  constructor
  · intro j
    rcases j with ℓ | ℓ | i | i
    · have h0 : ℓ = 0 := Subsingleton.elim ℓ 0
      subst h0
      simp [ACOPFGrid.tildeG_pFlowDef, ACOPFGrid.branchActiveFlow_def,
        ACOPFGrid.pairActiveFlow_def]
    · have h0 : ℓ = 0 := Subsingleton.elim ℓ 0
      subst h0
      simp [ACOPFGrid.tildeG_qFlowDef, ACOPFGrid.branchReactiveFlow_def,
        ACOPFGrid.pairReactiveFlow_def]
    · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl <;>
        simp [ACOPFGrid.tildeG_pBalance, ACOPFGrid.busGenSum_def,
          ACOPFGrid.nodalActiveInjection_def, ACOPFGrid.pairActiveFlow_def, Fin.sum_univ_two]
    · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl <;>
        simp [ACOPFGrid.tildeG_qBalance, ACOPFGrid.busGenSum_def,
          ACOPFGrid.nodalReactiveInjection_def, ACOPFGrid.pairReactiveFlow_def, Fin.sum_univ_two]
  · intro k
    cases k with
    | vLower i | vUpper i =>
        have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi with rfl | rfl <;> simp
    | pGenLower g =>
        have hg : g = 0 ∨ g = 1 := by fin_cases g <;> simp
        rcases hg with rfl | rfl
        · simp
        · simp; norm_num
    | pGenUpper g =>
        have hg : g = 0 ∨ g = 1 := by fin_cases g <;> simp
        rcases hg with rfl | rfl
        · simp
        · simp; norm_num
    | qGenLower _ | qGenUpper _ | branchApparent _ => simp

private theorem erratumSelfAdmittanceZeta_feasible :
    erratumSelfAdmittanceZeta ∈ erratumSelfAdmittanceGrid.feasibleSet := by
  rw [ACOPFGrid.mem_feasibleSet_iff, erratumSelfAdmittanceGrid_def]
  constructor
  · intro j
    rcases j with ℓ | ℓ | i | i
    · have h0 : ℓ = 0 := Subsingleton.elim ℓ 0
      subst h0
      simp [ACOPFGrid.tildeG_pFlowDef, ACOPFGrid.branchActiveFlow_def,
        ACOPFGrid.pairActiveFlow_def]
    · have h0 : ℓ = 0 := Subsingleton.elim ℓ 0
      subst h0
      simp [ACOPFGrid.tildeG_qFlowDef, ACOPFGrid.branchReactiveFlow_def,
        ACOPFGrid.pairReactiveFlow_def]
      norm_num
    · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl <;>
        simp [ACOPFGrid.tildeG_pBalance, ACOPFGrid.busGenSum_def,
          ACOPFGrid.nodalActiveInjection_def, ACOPFGrid.pairActiveFlow_def,
          Fin.sum_univ_two]
    · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl <;>
        simp [ACOPFGrid.tildeG_qBalance, ACOPFGrid.busGenSum_def,
          ACOPFGrid.nodalReactiveInjection_def, ACOPFGrid.pairReactiveFlow_def,
          Fin.sum_univ_two] <;> norm_num
  · intro k
    cases k with
    | vLower i =>
        have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi with rfl | rfl <;> simp
    | vUpper i =>
        have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi with rfl | rfl
        · simp; norm_num
        · simp
    | pGenLower g | pGenUpper g =>
        have hg : g = 0 ∨ g = 1 := by fin_cases g <;> simp
        rcases hg with rfl | rfl <;> (simp; norm_num)
    | qGenLower _ | qGenUpper _ | branchApparent _ => simp; norm_num

private theorem erratumSelfAdmittance_grad_v0_bound {x : LiftedState 1 2 1} (hv0 : x (.v 0) = 0)
    (hv1_bound : |x (.v 1)| ≤ 3 / 2) (j : EqConIdx 1 1) :
    |∇ (erratumSelfAdmittanceGrid.tildeG j) x (.v 0)| ≤ 3 / 20 := by
  have hba : ∀ s : ℝ, busAngle (x + s • EuclideanSpace.single (.v 0) (1 : ℝ)) = busAngle x := by
    intro s; ext m; refine Fin.cases (by simp) (fun k ↦ by simp) m
  have hgrad_sin : ∀ {j' : EqConIdx 1 1} (a c θ : ℝ),
      (fun s : ℝ ↦ erratumSelfAdmittanceGrid.tildeG j'
          (x + s • EuclideanSpace.single (.v 0) (1 : ℝ))) =
        (fun s : ℝ ↦ c - (a * s ^ 2 + (x (.v 1) * (1 / 10 : ℝ) * Real.sin θ) * s)) →
      |∇ (erratumSelfAdmittanceGrid.tildeG j') x (.v 0)| ≤ 3 / 20 := by
    intro j' a c θ hfun
    have hg : ∇ (erratumSelfAdmittanceGrid.tildeG j') x (.v 0) =
        -(x (.v 1) * (1 / 10 : ℝ) * Real.sin θ) := by
      refine grad_coord_eq_of_line ((erratumSelfAdmittanceGrid.differentiable_tildeG j') _) ?_
      rw [hfun]; exact hasDerivAt_const_sub_quad a _ c
    rw [hg, abs_neg]
    exact abs_mul_tenth_le hv1_bound (Real.abs_sin_le_one θ)
  have hgrad_cos : ∀ {j' : EqConIdx 1 1} (c θ : ℝ),
      (fun s : ℝ ↦ erratumSelfAdmittanceGrid.tildeG j'
          (x + s • EuclideanSpace.single (.v 0) (1 : ℝ))) =
        (fun s : ℝ ↦ c - (0 * s ^ 2 + (-(x (.v 1) * (1 / 10 : ℝ) * Real.cos θ)) * s)) →
      |∇ (erratumSelfAdmittanceGrid.tildeG j') x (.v 0)| ≤ 3 / 20 := by
    intro j' c θ hfun
    have hg : ∇ (erratumSelfAdmittanceGrid.tildeG j') x (.v 0) =
        -(-(x (.v 1) * (1 / 10 : ℝ) * Real.cos θ)) := by
      refine grad_coord_eq_of_line ((erratumSelfAdmittanceGrid.differentiable_tildeG j') _) ?_
      rw [hfun]; exact hasDerivAt_const_sub_quad 0 _ c
    rw [hg, neg_neg]
    exact abs_mul_tenth_le hv1_bound (Real.abs_cos_le_one θ)
  rcases j with ℓ | ℓ | i | i
  · have h0 : ℓ = 0 := Subsingleton.elim ℓ 0
    subst h0
    refine hgrad_sin 0 (x (.pFlow 0)) (busAngle x 0 - busAngle x 1) ?_
    ext s
    simp [ACOPFGrid.tildeG_pFlowDef, ACOPFGrid.branchActiveFlow_def,
      ACOPFGrid.pairActiveFlow_def, erratumSelfAdmittanceGrid_def, hv0, hba s]
    ring
  · have h0 : ℓ = 0 := Subsingleton.elim ℓ 0
    subst h0
    refine hgrad_cos (x (.qFlow 0)) (busAngle x 0 - busAngle x 1) ?_
    ext s
    simp [ACOPFGrid.tildeG_qFlowDef, ACOPFGrid.branchReactiveFlow_def,
      ACOPFGrid.pairReactiveFlow_def, erratumSelfAdmittanceGrid_def, hv0, hba s]
    ring
  · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · refine hgrad_sin 100 (x (.pGen 0)) (busAngle x 0 - busAngle x 1) ?_
      ext s
      simp [ACOPFGrid.tildeG_pBalance, ACOPFGrid.busGenSum_def,
        ACOPFGrid.nodalActiveInjection_def, ACOPFGrid.pairActiveFlow_def,
        erratumSelfAdmittanceGrid_def, Fin.sum_univ_two, hv0, hba s]
      ring
    · refine hgrad_sin 0 (x (.pGen 1) - 100 * x (.v 1) ^ 2) (busAngle x 1 - busAngle x 0) ?_
      ext s
      simp [ACOPFGrid.tildeG_pBalance, ACOPFGrid.busGenSum_def,
        ACOPFGrid.nodalActiveInjection_def, ACOPFGrid.pairActiveFlow_def,
        erratumSelfAdmittanceGrid_def, Fin.sum_univ_two, hv0, hba s]
      ring
  · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · refine hgrad_cos (x (.qGen 0)) (busAngle x 0 - busAngle x 1) ?_
      ext s
      simp [ACOPFGrid.tildeG_qBalance, ACOPFGrid.busGenSum_def,
        ACOPFGrid.nodalReactiveInjection_def, ACOPFGrid.pairReactiveFlow_def,
        erratumSelfAdmittanceGrid_def, Fin.sum_univ_two, hv0, hba s]
      ring
    · refine hgrad_cos (x (.qGen 1)) (busAngle x 1 - busAngle x 0) ?_
      ext s
      simp [ACOPFGrid.tildeG_qBalance, ACOPFGrid.busGenSum_def,
        ACOPFGrid.nodalReactiveInjection_def, ACOPFGrid.pairReactiveFlow_def,
        erratumSelfAdmittanceGrid_def, Fin.sum_univ_two, hv0, hba s]
      ring

private theorem erratumSelfAdmittance_licq {x : LiftedState 1 2 1}
    (hxF : x ∈ erratumSelfAdmittanceGrid.feasibleSet)
    (hxB : x ∈ Metric.closedBall erratumSelfAdmittanceXStar (1 / 2 : ℝ)) :
    (1 / 2 : ℝ) ≤ minSingularValue (erratumSelfAdmittanceGrid.activeJacobian x) := by
  have hdist : ‖x - erratumSelfAdmittanceXStar‖ ≤ 1 / 2 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hxB
  have hinact_ne : ∀ k : IneqConIdx 1 2 1, k ≠ .vLower 0 →
      erratumSelfAdmittanceGrid.tildeH k x ≠ 0 := by
    intro k hk
    apply ne_of_lt
    cases k with
    | pGenLower g =>
        have hg : g = 0 ∨ g = 1 := by fin_cases g <;> simp
        rcases hg with rfl | rfl
        · have h := (abs_le.mp ((coord_sub_abs_le_norm x erratumSelfAdmittanceXStar
            (.pGen 0)).trans hdist)).1
          rw [ACOPFGrid.tildeH_pGenLower, erratumSelfAdmittanceGrid_def, mkTwoBusGrid_pGenMin]
          rw [erratumSelfAdmittanceXStar_pGen, fin2_cases_zero] at h; linarith
        · have h := (abs_le.mp ((coord_sub_abs_le_norm x erratumSelfAdmittanceXStar
            (.pGen 1)).trans hdist)).1
          rw [ACOPFGrid.tildeH_pGenLower, erratumSelfAdmittanceGrid_def, mkTwoBusGrid_pGenMin]
          rw [erratumSelfAdmittanceXStar_pGen, fin2_cases_one] at h; linarith
    | pGenUpper g =>
        have hg : g = 0 ∨ g = 1 := by fin_cases g <;> simp
        rcases hg with rfl | rfl
        · have h := (abs_le.mp ((coord_sub_abs_le_norm x erratumSelfAdmittanceXStar
            (.pGen 0)).trans hdist)).2
          rw [ACOPFGrid.tildeH_pGenUpper, erratumSelfAdmittanceGrid_def, mkTwoBusGrid_pGenMax]
          rw [erratumSelfAdmittanceXStar_pGen, fin2_cases_zero] at h; linarith
        · have h := (abs_le.mp ((coord_sub_abs_le_norm x erratumSelfAdmittanceXStar
            (.pGen 1)).trans hdist)).2
          rw [ACOPFGrid.tildeH_pGenUpper, erratumSelfAdmittanceGrid_def, mkTwoBusGrid_pGenMax]
          rw [erratumSelfAdmittanceXStar_pGen, fin2_cases_one] at h; linarith
    | qGenLower g =>
        have h := (abs_le.mp ((coord_sub_abs_le_norm x erratumSelfAdmittanceXStar
          (.qGen g)).trans hdist)).1
        rw [ACOPFGrid.tildeH_qGenLower, erratumSelfAdmittanceGrid_def, mkTwoBusGrid_qGenMin]
        rw [erratumSelfAdmittanceXStar_qGen] at h; linarith
    | qGenUpper g =>
        have h := (abs_le.mp ((coord_sub_abs_le_norm x erratumSelfAdmittanceXStar
          (.qGen g)).trans hdist)).2
        rw [ACOPFGrid.tildeH_qGenUpper, erratumSelfAdmittanceGrid_def, mkTwoBusGrid_qGenMax]
        rw [erratumSelfAdmittanceXStar_qGen] at h; linarith
    | vLower i =>
        have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi with rfl | rfl
        · exact absurd rfl hk
        · have h := (abs_le.mp ((coord_sub_abs_le_norm x erratumSelfAdmittanceXStar
            (.v 1)).trans hdist)).1
          rw [ACOPFGrid.tildeH_vLower, erratumSelfAdmittanceGrid_def, mkTwoBusGrid_vMin]
          rw [erratumSelfAdmittanceXStar_v, fin2_cases_one] at h; linarith
    | vUpper i =>
        have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi with rfl | rfl
        · have h := (abs_le.mp ((coord_sub_abs_le_norm x erratumSelfAdmittanceXStar
            (.v 0)).trans hdist)).2
          rw [ACOPFGrid.tildeH_vUpper, erratumSelfAdmittanceGrid_def, mkTwoBusGrid_vMax]
          rw [erratumSelfAdmittanceXStar_v, fin2_cases_zero] at h; linarith
        · have h := (abs_le.mp ((coord_sub_abs_le_norm x erratumSelfAdmittanceXStar
            (.v 1)).trans hdist)).2
          rw [ACOPFGrid.tildeH_vUpper, erratumSelfAdmittanceGrid_def, mkTwoBusGrid_vMax]
          rw [erratumSelfAdmittanceXStar_v, fin2_cases_one] at h; linarith
    | branchApparent ℓ =>
        have h0 : ℓ = 0 := Subsingleton.elim ℓ 0
        subst h0
        have hp := abs_le.mp ((coord_sub_abs_le_norm x erratumSelfAdmittanceXStar
          (.pFlow 0)).trans hdist)
        have hq := abs_le.mp ((coord_sub_abs_le_norm x erratumSelfAdmittanceXStar
          (.qFlow 0)).trans hdist)
        rw [ACOPFGrid.tildeH_branchApparent, erratumSelfAdmittanceGrid_def, mkTwoBusGrid_sMax]
        rw [erratumSelfAdmittanceXStar_pFlow] at hp
        rw [erratumSelfAdmittanceXStar_qFlow] at hq
        nlinarith
  have hgen : erratumSelfAdmittanceGrid.genBus = twoBusGenBus := by
    rw [erratumSelfAdmittanceGrid_def, mkTwoBusGrid_genBus]
  by_cases hv0 : x (.v 0) = 0
  · refine le_minSingularValue_of_forall_norm_le fun w ↦ ?_
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    let a2 : ℝ := ∑ j : EqConIdx 1 1, (w (.inl j)) ^ 2
    let k0 : {k : IneqConIdx 1 2 1 // erratumSelfAdmittanceGrid.tildeH k x = 0} :=
      ⟨.vLower 0, by simp [ACOPFGrid.tildeH_vLower, erratumSelfAdmittanceGrid_def, hv0]⟩
    have hact_sub : ∀ k : {k : IneqConIdx 1 2 1 // erratumSelfAdmittanceGrid.tildeH k x = 0},
        k = k0 := fun k ↦ Subtype.ext (by_contra fun hne ↦ hinact_ne k.1 hne k.2)
    have hsum_w : ‖w‖ ^ 2 = a2 + (w (.inr k0)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Finset.sum_eq_single k0]
      · simp [a2, Real.norm_eq_abs, sq_abs]
      · intro k _ hk; exact absurd (hact_sub k) hk
      · intro hm; exact absurd (Finset.mem_univ k0) hm
    have hded_coord : ∀ j : EqConIdx 1 1,
        (erratumSelfAdmittanceGrid.activeJacobian x)ᵀ.toEuclideanLin w (eqConDedVar j) =
          w (.inl j) := by
      intro j
      change ((erratumSelfAdmittanceGrid.activeJacobian x)ᵀ *ᵥ w.ofLp) (eqConDedVar j) = _
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
        ACOPFGrid.activeJacobian_inl, ACOPFGrid.activeJacobian_inr]
      have hlin := eqConDedVar_isLinear j
      have hIneq0 : ∑ k : {k : IneqConIdx 1 2 1 // erratumSelfAdmittanceGrid.tildeH k x = 0},
          ∇ (erratumSelfAdmittanceGrid.tildeH k.1) x (eqConDedVar j) * w (.inr k) = 0 := by
        rw [Finset.sum_eq_single k0]
        · have hk0_zero :
              ∇ (erratumSelfAdmittanceGrid.tildeH k0.1) x (eqConDedVar j) = 0 := by
            refine grad_coord_eq_of_line
              ((erratumSelfAdmittanceGrid.differentiable_tildeH k0.1) x) ?_
            have hlinv : ∀ s : ℝ,
                (x + s • EuclideanSpace.single (eqConDedVar j) (1 : ℝ)) (.v 0) = x (.v 0) := by
              intro s
              cases hded : eqConDedVar j <;> simp [hded] at hlin ⊢
            have hfun : (fun s : ℝ ↦
                erratumSelfAdmittanceGrid.tildeH (.vLower 0)
                  (x + s • EuclideanSpace.single (eqConDedVar j) (1 : ℝ))) =
                fun _ : ℝ ↦ erratumSelfAdmittanceGrid.vMin 0 - x (.v 0) := by
              ext s
              simp only [ACOPFGrid.tildeH_vLower, hlinv s]
            change HasDerivAt (fun s : ℝ ↦ erratumSelfAdmittanceGrid.tildeH (.vLower 0)
                (x + s • EuclideanSpace.single (eqConDedVar j) (1 : ℝ))) 0 0
            rw [hfun]
            exact hasDerivAt_const 0 _
          simp [hk0_zero]
        · intro k _ hk; exact absurd (hact_sub k) hk
        · intro hm; exact absurd (Finset.mem_univ k0) hm
      rw [hIneq0, add_zero, Finset.sum_eq_single j]
      · simp [twoBus_grad_tildeG_linear erratumSelfAdmittanceGrid hgen x j hlin]
      · intro j' _ hj'
        have hne : eqConDedVar j ≠ eqConDedVar j' := eqConDedVar_inj.ne hj'.symm
        simp [twoBus_grad_tildeG_linear erratumSelfAdmittanceGrid hgen x j' hlin, hne]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    have hv1_bound : |x (.v 1)| ≤ 3 / 2 := by
      have h := abs_le.mp ((coord_sub_abs_le_norm x erratumSelfAdmittanceXStar (.v 1)).trans hdist)
      rw [erratumSelfAdmittanceXStar_v, fin2_cases_one] at h
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hgrad_v0_bound := fun j ↦ erratumSelfAdmittance_grad_v0_bound hv0 hv1_bound j
    let u := (erratumSelfAdmittanceGrid.activeJacobian x)ᵀ.toEuclideanLin w
    have hu_sum : a2 + (u (.v 0)) ^ 2 ≤ ‖u‖ ^ 2 := by
      have ha2 : a2 = ∑ j : EqConIdx 1 1, (u (eqConDedVar j)) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hded_coord j]
      rw [ha2, EuclideanSpace.norm_sq_eq]
      let S : Finset (LiftedVar 1 2 1) :=
        insert (.v 0) (Finset.image eqConDedVar Finset.univ)
      have hv0_not : (.v 0 : LiftedVar 1 2 1) ∉ Finset.image eqConDedVar Finset.univ := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j heq
        have hl := eqConDedVar_isLinear j
        rw [heq] at hl
        exact isLinearVar_v 0 hl
      have hS : (∑ v ∈ S, (u v) ^ 2) ≤ ∑ v : LiftedVar 1 2 1, (u v) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun _ _ _ ↦ sq_nonneg _)
      rw [Finset.sum_insert hv0_not, Finset.sum_image (fun a _ b _ h ↦ eqConDedVar_inj h)] at hS
      have hu_norm : ∀ y : LiftedVar 1 2 1, ‖u y‖ ^ 2 = (u y) ^ 2 := fun y ↦ by
        simp [Real.norm_eq_abs, sq_abs]
      simp_rw [hu_norm]
      linarith
    have hu_v0_eq : u (.v 0) =
        (∑ j : EqConIdx 1 1,
          ∇ (erratumSelfAdmittanceGrid.tildeG j) x (.v 0) * w (.inl j)) - w (.inr k0) := by
      change ((erratumSelfAdmittanceGrid.activeJacobian x)ᵀ *ᵥ w.ofLp) (.v 0) = _
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
        ACOPFGrid.activeJacobian_inl, ACOPFGrid.activeJacobian_inr]
      rw [Finset.sum_eq_single k0]
      · have hgv : ∇ (erratumSelfAdmittanceGrid.tildeH k0.1) x (.v 0) = -1 := by
          simp [twoBus_grad_v0_tildeH_eq, k0]
        rw [hgv]; ring
      · intro k _ hk; exact absurd (hact_sub k) hk
      · intro hm; exact absurd (Finset.mem_univ k0) hm
    have hcs_sq : (∑ j : EqConIdx 1 1,
        ∇ (erratumSelfAdmittanceGrid.tildeG j) x (.v 0) * w (.inl j)) ^ 2 ≤
        (4 / 25 : ℝ) * a2 := by
      have hcard : (Finset.univ : Finset (EqConIdx 1 1)).card = 6 := by decide
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (EqConIdx 1 1))
        (fun j ↦ ∇ (erratumSelfAdmittanceGrid.tildeG j) x (.v 0)) (fun j ↦ w (.inl j))
      have hcoef : ∑ j : EqConIdx 1 1,
          (∇ (erratumSelfAdmittanceGrid.tildeG j) x (.v 0)) ^ 2 ≤ 4 / 25 := by
        have hsum_b : ∑ j : EqConIdx 1 1,
            (∇ (erratumSelfAdmittanceGrid.tildeG j) x (.v 0)) ^ 2 ≤
            ∑ _ : EqConIdx 1 1, (3 / 20 : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hgrad_v0_bound j) 2
        have hsum_eq : (∑ _ : EqConIdx 1 1, (3 / 20 : ℝ) ^ 2) = 6 * (3 / 20 : ℝ) ^ 2 := by
          simp [hcard]
        linarith
      exact hcs.trans
        (mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have ha2_nonneg : 0 ≤ a2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hs_abs : |∑ j : EqConIdx 1 1,
        ∇ (erratumSelfAdmittanceGrid.tildeG j) x (.v 0) * w (.inl j)| ≤
        (2 / 5 : ℝ) * Real.sqrt a2 := by
      refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
      rw [sq_abs, mul_pow, Real.sq_sqrt ha2_nonneg]
      linarith
    have hu_v0_sq :
        (u (.v 0)) ^ 2 ≥ (w (.inr k0)) ^ 2 - (4 / 5 : ℝ) * |w (.inr k0)| * Real.sqrt a2 := by
      let S :=
        ∑ j : EqConIdx 1 1, ∇ (erratumSelfAdmittanceGrid.tildeG j) x (.v 0) * w (.inl j)
      have hquad : (u (.v 0)) ^ 2 = S ^ 2 - 2 * S * w (.inr k0) + (w (.inr k0)) ^ 2 := by
        rw [hu_v0_eq]; ring
      have hSw : -2 * S * w (.inr k0) ≥ -2 * |S| * |w (.inr k0)| := by
        have h1 : S * w (.inr k0) ≤ |S| * |w (.inr k0)| := by
          simpa only [abs_mul] using le_abs_self (S * w (.inr k0))
        linarith
      have hbound : 2 * |S| * |w (.inr k0)| ≤ (4 / 5 : ℝ) * |w (.inr k0)| * Real.sqrt a2 := by
        have h1 := mul_le_mul_of_nonneg_right hs_abs (abs_nonneg (w (.inr k0)))
        linarith
      nlinarith [sq_nonneg S]
    have hsqrt_ineq : ‖w‖ ^ 2 / 4 ≤ a2 + (u (.v 0)) ^ 2 := by
      rw [hsum_w]
      have ham : (4 / 5 : ℝ) * |w (.inr k0)| * Real.sqrt a2 ≤
          (1 / 2 : ℝ) * (w (.inr k0)) ^ 2 + (8 / 25 : ℝ) * a2 := by
        have hsq_n := sq_nonneg (|w (.inr k0)| - (4 / 5 : ℝ) * Real.sqrt a2)
        have hsq_r : Real.sqrt a2 ^ 2 = a2 := Real.sq_sqrt ha2_nonneg
        have hw_sq : |w (.inr k0)| ^ 2 = (w (.inr k0)) ^ 2 := sq_abs _
        nlinarith
      linarith [ha2_nonneg, sq_nonneg (w (.inr k0))]
    have hmul : (1 / 2 : ℝ) ^ 2 * ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 := by linarith
    simpa only [mul_pow] using hmul
  · have hv0_pos : 0 < x (.v 0) :=
      lt_of_le_of_ne (by
        have h := (erratumSelfAdmittanceGrid.mem_feasibleSet_iff.mp hxF).2 (.vLower 0)
        simpa [ACOPFGrid.tildeH_vLower, erratumSelfAdmittanceGrid_def] using h) (Ne.symm hv0)
    have h1 : 1 ≤ minSingularValue (erratumSelfAdmittanceGrid.activeJacobian x) := by
      refine twoBus_one_le_minSingularValue_of_inactive erratumSelfAdmittanceGrid hgen fun k ↦ ?_
      by_cases hk : k = .vLower 0
      · subst hk; simp [ACOPFGrid.tildeH_vLower, erratumSelfAdmittanceGrid_def, hv0_pos.ne']
      · exact hinact_ne k hk
    linarith

/-- `erratumSelfAdmittanceGrid` satisfies `vUpperMax = 2 ≤ 2` and `MainAssumption` with
`R₀ = 1 / 2`, `σMin = 1 / 2`, `M = 3`, `δ = 1 / 6 ≤ 1 / 2` (omitting only `|Y_{ii}|` control). -/
theorem erratumSelfAdmittance_mainAssumption :
    erratumSelfAdmittanceGrid.vUpperMax ≤ 2 ∧
      erratumSelfAdmittanceGrid.MainAssumption erratumSelfAdmittanceXStar (1 / 2) (1 / 2) := by
  refine ⟨by rw [erratumSelfAdmittance_vUpperMax],
    { xStar_feasible := erratumSelfAdmittanceXStar_feasible
      xStar_localMin := IsMinOn.isLocalMinOn fun x _ ↦ ?_
      R₀_pos := by norm_num
      σMin_pos := by norm_num
      curvatureBound_pos := by rw [erratumSelfAdmittance_curvatureBound]; norm_num
      licq_bound := fun x ⟨hxF, hxB⟩ ↦ erratumSelfAdmittance_licq hxF hxB
      reachScale_le_R₀ := by rw [erratumSelfAdmittance_reachScale]; norm_num }⟩
  change erratumSelfAdmittanceGrid.liftedCost erratumSelfAdmittanceXStar ≤
    erratumSelfAdmittanceGrid.liftedCost x
  rw [ACOPFGrid.liftedCost_def, ACOPFGrid.liftedCost_def, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [erratumSelfAdmittanceGrid_def, mkTwoBusGrid_genCost, erratumSelfAdmittanceXStar_pGen,
    fin2_cases_zero, fin2_cases_one]
  nlinarith [sq_nonneg (x (.pGen 0))]

/-- Explicit counterexample to Lemma 3 (`eq:reach-growth`) and Theorem 1(i) (`∃! ξ ...`) on
`erratumSelfAdmittanceGrid` even though `vUpperMax = 2 ≤ 2` and `MainAssumption` hold. -/
theorem erratumSelfAdmittance_refutes_lemma3_and_thm1 :
    let δ := erratumSelfAdmittanceGrid.reachScale (1 / 2)
    let xHat := erratumSelfAdmittanceXStar +
      (1 / 25 : ℝ) • EuclideanSpace.single (.pGen 0) (1 : ℝ)
    erratumSelfAdmittanceGrid.vUpperMax ≤ 2 ∧
      erratumSelfAdmittanceGrid.MainAssumption erratumSelfAdmittanceXStar (1 / 2) (1 / 2) ∧
      xHat ∈ Metric.ball erratumSelfAdmittanceXStar (δ / 2) ∧
      erratumSelfAdmittanceZeta ∈
        erratumSelfAdmittanceGrid.feasibleSet ∩
          Metric.closedBall erratumSelfAdmittanceXStar (1 / 2) ∧
      erratumSelfAdmittanceGrid.IsProjStationaryPoint xHat erratumSelfAdmittanceXStar ∧
      ¬ (‖xHat - erratumSelfAdmittanceXStar‖ ^ 2 +
          (1 - ‖xHat - erratumSelfAdmittanceXStar‖ / δ) *
            ‖erratumSelfAdmittanceZeta - erratumSelfAdmittanceXStar‖ ^ 2 ≤
          ‖xHat - erratumSelfAdmittanceZeta‖ ^ 2) ∧
      ¬ (∃! ξ : LiftedState 1 2 1,
          ξ ∈ erratumSelfAdmittanceGrid.feasibleSet ∩
            Metric.closedBall erratumSelfAdmittanceXStar (1 / 2) ∧
            ‖xHat - ξ‖ < δ ∧ erratumSelfAdmittanceGrid.IsProjStationaryPoint xHat ξ) := by
  let δ := erratumSelfAdmittanceGrid.reachScale (1 / 2)
  let xHat :=
    erratumSelfAdmittanceXStar + (1 / 25 : ℝ) • EuclideanSpace.single (.pGen 0) (1 : ℝ)
  have hxHatNormSq : ‖xHat - erratumSelfAdmittanceXStar‖ ^ 2 = 1 / 625 := by
    rw [show xHat - erratumSelfAdmittanceXStar =
        (1 / 25 : ℝ) • EuclideanSpace.single (.pGen 0) (1 : ℝ) from add_sub_cancel_left _ _,
      EuclideanSpace.norm_sq_eq, sum_liftedVar, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp
    norm_num
  have hxHatBall : xHat ∈ Metric.ball erratumSelfAdmittanceXStar (δ / 2) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hxHatNorm : ‖xHat - erratumSelfAdmittanceXStar‖ = 1 / 25 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [hxHatNormSq]; norm_num
    have hδ : δ = 1 / 6 := erratumSelfAdmittance_reachScale
    rw [hxHatNorm, hδ]
    norm_num
  have hzetaNormSq :
      ‖erratumSelfAdmittanceZeta - erratumSelfAdmittanceXStar‖ ^ 2 = 203 / 1000000 := by
    rw [EuclideanSpace.norm_sq_eq, sum_liftedVar, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp
    norm_num
  have hzetaBall : erratumSelfAdmittanceZeta ∈
      Metric.closedBall erratumSelfAdmittanceXStar (1 / 2 : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [hzetaNormSq]; norm_num
  have hGrad_pBal0 :
      ∇ (erratumSelfAdmittanceGrid.tildeG (.pBalance 0)) erratumSelfAdmittanceXStar =
        EuclideanSpace.single (.pGen 0) (1 : ℝ) := by
    ext v
    refine grad_coord_eq_of_line
      ((erratumSelfAdmittanceGrid.differentiable_tildeG (.pBalance 0)) _) ?_
    have hconst : ∀ f : ℝ → ℝ, (∀ s, f s = 0) → HasDerivAt f 0 0 := fun f hf ↦ by
      rw [show f = fun _ ↦ (0 : ℝ) from funext hf]
      exact hasDerivAt_const 0 0
    have hzero : ∀ v' : LiftedVar 1 2 1, v' ≠ .pGen 0 →
        (EuclideanSpace.single (LiftedVar.pGen 0) (1 : ℝ)) v' = 0 :=
      fun v' hv' ↦ by simp [hv'.symm]
    cases v with
    | pGen g =>
        have hg : g = 0 ∨ g = 1 := by fin_cases g <;> simp
        rcases hg with rfl | rfl
        · have hfun : (fun s : ℝ ↦ erratumSelfAdmittanceGrid.tildeG (.pBalance 0)
              (erratumSelfAdmittanceXStar + s • EuclideanSpace.single (.pGen 0) (1 : ℝ))) =
              fun s ↦ s := by
            ext s
            simp [ACOPFGrid.tildeG_pBalance, ACOPFGrid.busGenSum_def,
              ACOPFGrid.nodalActiveInjection_def, ACOPFGrid.pairActiveFlow_def,
              erratumSelfAdmittanceGrid_def]
          rw [hfun]
          have hid : HasDerivAt (fun s : ℝ ↦ s) 1 0 := hasDerivAt_id' (0 : ℝ)
          simpa using hid
        · rw [hzero (.pGen 1) (by simp)]
          refine hconst _ fun s ↦ ?_
          simp [ACOPFGrid.tildeG_pBalance, ACOPFGrid.busGenSum_def,
            ACOPFGrid.nodalActiveInjection_def, ACOPFGrid.pairActiveFlow_def,
            erratumSelfAdmittanceGrid_def]
    | v i =>
        have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi with rfl | rfl
        · have hfun : (fun s : ℝ ↦ erratumSelfAdmittanceGrid.tildeG (.pBalance 0)
              (erratumSelfAdmittanceXStar + s • EuclideanSpace.single (.v 0) (1 : ℝ))) =
              fun s : ℝ ↦ -100 * s ^ 2 := by
            ext s
            simp [ACOPFGrid.tildeG_pBalance, ACOPFGrid.busGenSum_def,
              ACOPFGrid.nodalActiveInjection_def, ACOPFGrid.pairActiveFlow_def,
              erratumSelfAdmittanceGrid_def, Fin.sum_univ_two]
            ring
          rw [hfun]
          simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (-100 : ℝ)).congr_deriv (by ring)
        · rw [hzero (.v 1) (by simp)]
          refine hconst _ fun s ↦ ?_
          simp [ACOPFGrid.tildeG_pBalance, ACOPFGrid.busGenSum_def,
            ACOPFGrid.nodalActiveInjection_def, ACOPFGrid.pairActiveFlow_def,
            erratumSelfAdmittanceGrid_def]
    | theta i =>
        have h0 : i = 0 := Subsingleton.elim i 0
        subst h0
        rw [hzero (.theta 0) (by simp)]
        refine hconst _ fun s ↦ ?_
        simp [ACOPFGrid.tildeG_pBalance, ACOPFGrid.busGenSum_def,
          ACOPFGrid.nodalActiveInjection_def, ACOPFGrid.pairActiveFlow_def,
          erratumSelfAdmittanceGrid_def]
    | qGen g =>
        rw [hzero (.qGen g) (by simp)]
        refine hconst _ fun s ↦ ?_
        simp [ACOPFGrid.tildeG_pBalance, ACOPFGrid.busGenSum_def,
          ACOPFGrid.nodalActiveInjection_def, ACOPFGrid.pairActiveFlow_def,
          erratumSelfAdmittanceGrid_def]
    | pFlow ℓ =>
        rw [hzero (.pFlow ℓ) (by simp)]
        refine hconst _ fun s ↦ ?_
        simp [ACOPFGrid.tildeG_pBalance, ACOPFGrid.busGenSum_def,
          ACOPFGrid.nodalActiveInjection_def, ACOPFGrid.pairActiveFlow_def,
          erratumSelfAdmittanceGrid_def]
    | qFlow ℓ =>
        rw [hzero (.qFlow ℓ) (by simp)]
        refine hconst _ fun s ↦ ?_
        simp [ACOPFGrid.tildeG_pBalance, ACOPFGrid.busGenSum_def,
          ACOPFGrid.nodalActiveInjection_def, ACOPFGrid.pairActiveFlow_def,
          erratumSelfAdmittanceGrid_def]
  have hstatStar :
      erratumSelfAdmittanceGrid.IsProjStationaryPoint xHat erratumSelfAdmittanceXStar := by
    rw [ACOPFGrid.isProjStationaryPoint_iff]
    refine ⟨erratumSelfAdmittanceXStar_feasible,
      fun j ↦ if j = .pBalance 0 then 1 / 25 else 0, 0, fun _ ↦ le_rfl, fun _ ↦ by simp, ?_⟩
    simp [xHat, hGrad_pBal0]
  have hinner : ⟪xHat - erratumSelfAdmittanceXStar,
      erratumSelfAdmittanceZeta - erratumSelfAdmittanceXStar⟫_ℝ = 1 / 2500 := by
    rw [show xHat - erratumSelfAdmittanceXStar =
        (1 / 25 : ℝ) • EuclideanSpace.single (.pGen 0) (1 : ℝ) from add_sub_cancel_left _ _,
      inner_smul_left, PiLp.inner_apply]
    simp [RCLike.inner_apply, conj_trivial, PiLp.single_apply]
    norm_num
  have hxHatZeta_lt :
      ‖xHat - erratumSelfAdmittanceZeta‖ ^ 2 < ‖xHat - erratumSelfAdmittanceXStar‖ ^ 2 := by
    have hexp : ‖xHat - erratumSelfAdmittanceZeta‖ ^ 2 =
        ‖xHat - erratumSelfAdmittanceXStar‖ ^ 2 -
          2 * ⟪xHat - erratumSelfAdmittanceXStar,
            erratumSelfAdmittanceZeta - erratumSelfAdmittanceXStar⟫_ℝ +
          ‖erratumSelfAdmittanceZeta - erratumSelfAdmittanceXStar‖ ^ 2 := by
      have hsub : xHat - erratumSelfAdmittanceZeta =
          (xHat - erratumSelfAdmittanceXStar) -
            (erratumSelfAdmittanceZeta - erratumSelfAdmittanceXStar) := by abel
      rw [hsub, norm_sub_sq_real]
    rw [hexp, hinner, hzetaNormSq]
    linarith
  have hnot_lem3 :
      ¬ (‖xHat - erratumSelfAdmittanceXStar‖ ^ 2 +
          (1 - ‖xHat - erratumSelfAdmittanceXStar‖ / δ) *
            ‖erratumSelfAdmittanceZeta - erratumSelfAdmittanceXStar‖ ^ 2 ≤
          ‖xHat - erratumSelfAdmittanceZeta‖ ^ 2) := by
    intro hle
    have hδ_pos : 0 < δ := erratumSelfAdmittance_mainAssumption.2.reachScale_pos
    have hx_lt_δ : ‖xHat - erratumSelfAdmittanceXStar‖ < δ := by
      have hx_half : ‖xHat - erratumSelfAdmittanceXStar‖ < δ / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hxHatBall
      linarith
    have hcoef_pos : 0 < 1 - ‖xHat - erratumSelfAdmittanceXStar‖ / δ := by
      rwa [sub_pos, div_lt_one hδ_pos]
    have hzeta_pos : 0 < ‖erratumSelfAdmittanceZeta - erratumSelfAdmittanceXStar‖ ^ 2 := by
      rw [hzetaNormSq]; positivity
    have hprod_pos : 0 < (1 - ‖xHat - erratumSelfAdmittanceXStar‖ / δ) *
        ‖erratumSelfAdmittanceZeta - erratumSelfAdmittanceXStar‖ ^ 2 := mul_pos hcoef_pos hzeta_pos
    linarith
  have hnot_uniq :
      ¬ (∃! ξ : LiftedState 1 2 1,
          ξ ∈ erratumSelfAdmittanceGrid.feasibleSet ∩
            Metric.closedBall erratumSelfAdmittanceXStar (1 / 2) ∧
            ‖xHat - ξ‖ < δ ∧ erratumSelfAdmittanceGrid.IsProjStationaryPoint xHat ξ) := by
    rintro ⟨ξ₀, _, huniq⟩
    obtain ⟨y, hy⟩ := nonempty_nearestPts_of_isClosed
      ⟨erratumSelfAdmittanceXStar, erratumSelfAdmittanceXStar_feasible⟩
      erratumSelfAdmittanceGrid.isClosed_feasibleSet xHat
    rcases mem_nearestPts_iff.mp hy with ⟨hyF, hyDist⟩
    have hy_le_zeta : ‖xHat - y‖ ≤ ‖xHat - erratumSelfAdmittanceZeta‖ := by
      simpa only [dist_eq_norm] using
        hyDist erratumSelfAdmittanceZeta erratumSelfAdmittanceZeta_feasible
    have hy_ne : y ≠ erratumSelfAdmittanceXStar := by
      intro heq
      rw [heq] at hy_le_zeta
      have hsq : ‖xHat - erratumSelfAdmittanceXStar‖ ^ 2 ≤
          ‖xHat - erratumSelfAdmittanceZeta‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hy_le_zeta 2
      linarith
    have hy_in_R₀ : y ∈ erratumSelfAdmittanceGrid.feasibleSet ∩
        Metric.closedBall erratumSelfAdmittanceXStar (1 / 2) := by
      refine ⟨hyF, Metric.mem_closedBall.mpr ?_⟩
      have htri := dist_triangle y xHat erratumSelfAdmittanceXStar
      rw [dist_comm y xHat] at htri
      have hxHat_lt : dist xHat erratumSelfAdmittanceXStar < δ / 2 := Metric.mem_ball.mp hxHatBall
      have hxy : dist xHat y ≤ dist xHat erratumSelfAdmittanceXStar :=
        hyDist erratumSelfAdmittanceXStar erratumSelfAdmittanceXStar_feasible
      have hδR : δ ≤ 1 / 2 := erratumSelfAdmittance_mainAssumption.2.reachScale_le_R₀
      linarith
    have hy_stat : erratumSelfAdmittanceGrid.IsProjStationaryPoint xHat y :=
      erratumSelfAdmittanceGrid.isProjStationaryPoint_of_mem_nearestPts hy
        (by linarith [erratumSelfAdmittance_mainAssumption.2.licq_bound y hy_in_R₀])
    have hx_lt_δ : ‖xHat - erratumSelfAdmittanceXStar‖ < δ := by
      have hxHat_lt : ‖xHat - erratumSelfAdmittanceXStar‖ < δ / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hxHatBall
      linarith [erratumSelfAdmittance_mainAssumption.2.reachScale_pos]
    have hy_lt_δ : ‖xHat - y‖ < δ := by
      have hxHat_lt : dist xHat erratumSelfAdmittanceXStar < δ / 2 := Metric.mem_ball.mp hxHatBall
      have hxy : dist xHat y ≤ dist xHat erratumSelfAdmittanceXStar :=
        hyDist erratumSelfAdmittanceXStar erratumSelfAdmittanceXStar_feasible
      rw [dist_eq_norm] at hxy
      linarith [erratumSelfAdmittance_mainAssumption.2.reachScale_pos]
    have h1 := huniq y ⟨hy_in_R₀, hy_lt_δ, hy_stat⟩
    have h2 := huniq erratumSelfAdmittanceXStar
      ⟨⟨erratumSelfAdmittanceXStar_feasible, Metric.mem_closedBall_self (by positivity)⟩,
        hx_lt_δ, hstatStar⟩
    exact hy_ne (h1.trans h2.symm)
  exact ⟨erratumSelfAdmittance_vUpperMax.le, erratumSelfAdmittance_mainAssumption.2,
    hxHatBall, ⟨erratumSelfAdmittanceZeta_feasible, hzetaBall⟩, hstatStar, hnot_lem3, hnot_uniq⟩

end ErratumSelfAdmittance

end Papers.arxiv_2609_30173
