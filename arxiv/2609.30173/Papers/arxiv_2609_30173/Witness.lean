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

public import Papers.arxiv_2609_30173.ArchitectureFinetuning
public import Papers.arxiv_2609_30173.ElasticTopology
public import Papers.arxiv_2609_30173.ExactPenalty
public import Papers.arxiv_2609_30173.NetworkDesign
public import Papers.arxiv_2609_30173.ReachProjection

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Shared 2-Bus AC-OPF Constructor and Joint Non-Vacuity Witness

Concrete non-degenerate 2-bus, 2-generator, 1-branch AC-OPF testbed and joint satisfaction of all
main theoretical results in `arXiv:2609.30173v2`:

1. **Two-bus network constructor and Jacobian helpers**: `mkTwoBusGrid` with full `@[simp]`
   projection API, coordinate-wise gradient extraction `grad_coord_eq_of_line`, and uniform
   active-Jacobian singular-value lower bound `twoBus_one_le_minSingularValue_of_inactive` whenever
   no inequality constraint is active.
2. **Joint non-vacuity witness (`witnessGrid`, `witnessXStar`)**: a passive lossless zero-shunt
   2-bus network (`B₀₁ = B₁₀ = 1`, `B₀₀ = B₁₁ = -1`, `vMin = 1/2`, `vMax = 3/2 ≤ 2`, quadratic
   generation cost `c_g(p) = p^2 + p`, `R₀ = 1 / 4`, `σMin = 1`) simultaneously instantiating
   `MainAssumption`, `localExactness_at_target` (Lemma 2), `lemma3_reach_growth_zeroShunt`
   (Lemma 3), `thm1_projection_zeroShunt` (Theorem 1), `contractibleSpace_elasticFeasibleSet`
   (Lemma 1), and `tildeG_restoreFromPowerFlow_eq_zero`.

## Main declarations

- `Papers.arxiv_2609_30173.twoBusGenBus`, `oneBranchSrc`, `oneBranchDst`, `mkTwoBusGrid`
- `Papers.arxiv_2609_30173.coord_sub_abs_le_norm`, `hasDerivAt_line_single`,
  `grad_coord_eq_of_line`, `twoBus_one_le_minSingularValue_of_inactive`
- `Papers.arxiv_2609_30173.witnessGrid`, `witnessXStar`, `witness_vUpperMax`,
  `witness_zeroShunt`, `witnessMainAssumption`, `witness_joint_theorems`

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.30173v2`), verifying joint
consistency of `\label{assumption:main}`, and `\label{eq:pf-residual}`.

## Formalization Notes

None in this module; see `Papers/arxiv_2609_30173/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2609_30173

open Optimization VariationalAnalysis
open scoped BigOperators Gradient InnerProductSpace Matrix

/-! ### 1. Shared 2-Bus Network Builders and Jacobian Singular-Value Helpers -/

section Helpers

/-- Canonical generator-to-bus injection placing generator `g` at bus `g` on a 2-bus network. -/
def twoBusGenBus : Fin 2 ↪ Fin 2 := Function.Embedding.refl _

@[simp]
theorem twoBusGenBus_apply (g : Fin 2) : twoBusGenBus g = g := by rfl

/-- Voltage angle at bus `1` in a 2-bus lifted state equals `x (.theta 0)`. -/
@[simp]
theorem twoBus_busAngle_one (x : LiftedState 1 2 1) : busAngle x 1 = x (.theta 0) := by
  rw [← Fin.succ_zero_eq_one, busAngle_succ]

/-- Source bus `0` of the unique branch in a 2-bus, 1-branch network. -/
def oneBranchSrc : Fin 1 → Fin 2 := fun _ ↦ 0

@[simp]
theorem oneBranchSrc_apply (ℓ : Fin 1) : oneBranchSrc ℓ = 0 := by rfl

/-- Destination bus `1` of the unique branch in a 2-bus, 1-branch network. -/
def oneBranchDst : Fin 1 → Fin 2 := fun _ ↦ 1

@[simp]
theorem oneBranchDst_apply (ℓ : Fin 1) : oneBranchDst ℓ = 1 := by rfl

private theorem oneBranch_ne (ℓ : Fin 1) : oneBranchSrc ℓ ≠ oneBranchDst ℓ := by
  fin_cases ℓ; decide

private theorem oneBranch_inj (ℓ₁ ℓ₂ : Fin 1)
    (_ : ({oneBranchSrc ℓ₁, oneBranchDst ℓ₁} : Finset (Fin 2)) =
      {oneBranchSrc ℓ₂, oneBranchDst ℓ₂}) : ℓ₁ = ℓ₂ :=
  Subsingleton.elim ℓ₁ ℓ₂

private theorem twoBus_offDiag_zero_vacuous {G B : Matrix (Fin 2) (Fin 2) ℝ}
    (i k : Fin 2) (hik : i ≠ k)
    (hno : ∀ ℓ : Fin 1,
      ¬((oneBranchSrc ℓ = i ∧ oneBranchDst ℓ = k) ∨
        (oneBranchSrc ℓ = k ∧ oneBranchDst ℓ = i))) :
    G i k = 0 ∧ B i k = 0 := by
  exfalso
  apply hno 0
  fin_cases i <;> fin_cases k <;> simp_all [oneBranchSrc, oneBranchDst]

/-- Canonical 2-bus, 2-generator, 1-branch AC-OPF grid constructor parameterized by symmetric
admittance entries, box limits, and generation cost. -/
def mkTwoBusGrid (gDiag gOff bDiag bOff pMin pMax qMin qMax vMinVal vMaxVal sMaxVal : ℝ)
    (hp : pMin ≤ pMax) (hq : qMin ≤ qMax) (hv0 : 0 ≤ vMinVal) (hv : vMinVal ≤ vMaxVal)
    (hs : 0 ≤ sMaxVal) (cost : Fin 2 → ℝ → ℝ) : ACOPFGrid 1 2 1 where
  genBus := twoBusGenBus
  branchSrc := oneBranchSrc
  branchDst := oneBranchDst
  branch_ne := oneBranch_ne
  branch_undirected_inj := oneBranch_inj
  G := Matrix.of fun i k ↦ if i = k then gDiag else gOff
  B := Matrix.of fun i k ↦ if i = k then bDiag else bOff
  offDiag_zero_of_no_branch := twoBus_offDiag_zero_vacuous
  admittanceMag_sq_symm := fun i k ↦ by
    by_cases h : i = k <;> simp [h, eq_comm]
  pDemand := fun _ ↦ 0
  qDemand := fun _ ↦ 0
  pGenMin := fun _ ↦ pMin
  pGenMax := fun _ ↦ pMax
  pGenMin_le := fun _ ↦ hp
  qGenMin := fun _ ↦ qMin
  qGenMax := fun _ ↦ qMax
  qGenMin_le := fun _ ↦ hq
  vMin := fun _ ↦ vMinVal
  vMax := fun _ ↦ vMaxVal
  vMin_nonneg := fun _ ↦ hv0
  vMin_le := fun _ ↦ hv
  sMax := fun _ ↦ sMaxVal
  sMax_nonneg := fun _ ↦ hs
  genCost := cost

section MkTwoBusSimp
variable (gDiag gOff bDiag bOff pMin pMax qMin qMax vMinVal vMaxVal sMaxVal : ℝ)
variable (hp : pMin ≤ pMax) (hq : qMin ≤ qMax) (hv0 : 0 ≤ vMinVal) (hv : vMinVal ≤ vMaxVal)
variable (hs : 0 ≤ sMaxVal) (cost : Fin 2 → ℝ → ℝ)

@[simp]
theorem mkTwoBusGrid_genBus :
    (mkTwoBusGrid gDiag gOff bDiag bOff pMin pMax qMin qMax vMinVal vMaxVal sMaxVal
      hp hq hv0 hv hs cost).genBus = twoBusGenBus := by rfl

@[simp]
theorem mkTwoBusGrid_branchSrc :
    (mkTwoBusGrid gDiag gOff bDiag bOff pMin pMax qMin qMax vMinVal vMaxVal sMaxVal
      hp hq hv0 hv hs cost).branchSrc = oneBranchSrc := by rfl

@[simp]
theorem mkTwoBusGrid_branchDst :
    (mkTwoBusGrid gDiag gOff bDiag bOff pMin pMax qMin qMax vMinVal vMaxVal sMaxVal
      hp hq hv0 hv hs cost).branchDst = oneBranchDst := by rfl

@[simp]
theorem mkTwoBusGrid_G (i k : Fin 2) :
    (mkTwoBusGrid gDiag gOff bDiag bOff pMin pMax qMin qMax vMinVal vMaxVal sMaxVal
      hp hq hv0 hv hs cost).G i k = if i = k then gDiag else gOff := by rfl

@[simp]
theorem mkTwoBusGrid_B (i k : Fin 2) :
    (mkTwoBusGrid gDiag gOff bDiag bOff pMin pMax qMin qMax vMinVal vMaxVal sMaxVal
      hp hq hv0 hv hs cost).B i k = if i = k then bDiag else bOff := by rfl

@[simp]
theorem mkTwoBusGrid_pDemand (i : Fin 2) :
    (mkTwoBusGrid gDiag gOff bDiag bOff pMin pMax qMin qMax vMinVal vMaxVal sMaxVal
      hp hq hv0 hv hs cost).pDemand i = 0 := by rfl

@[simp]
theorem mkTwoBusGrid_qDemand (i : Fin 2) :
    (mkTwoBusGrid gDiag gOff bDiag bOff pMin pMax qMin qMax vMinVal vMaxVal sMaxVal
      hp hq hv0 hv hs cost).qDemand i = 0 := by rfl

@[simp]
theorem mkTwoBusGrid_pGenMin (g : Fin 2) :
    (mkTwoBusGrid gDiag gOff bDiag bOff pMin pMax qMin qMax vMinVal vMaxVal sMaxVal
      hp hq hv0 hv hs cost).pGenMin g = pMin := by rfl

@[simp]
theorem mkTwoBusGrid_pGenMax (g : Fin 2) :
    (mkTwoBusGrid gDiag gOff bDiag bOff pMin pMax qMin qMax vMinVal vMaxVal sMaxVal
      hp hq hv0 hv hs cost).pGenMax g = pMax := by rfl

@[simp]
theorem mkTwoBusGrid_qGenMin (g : Fin 2) :
    (mkTwoBusGrid gDiag gOff bDiag bOff pMin pMax qMin qMax vMinVal vMaxVal sMaxVal
      hp hq hv0 hv hs cost).qGenMin g = qMin := by rfl

@[simp]
theorem mkTwoBusGrid_qGenMax (g : Fin 2) :
    (mkTwoBusGrid gDiag gOff bDiag bOff pMin pMax qMin qMax vMinVal vMaxVal sMaxVal
      hp hq hv0 hv hs cost).qGenMax g = qMax := by rfl

@[simp]
theorem mkTwoBusGrid_vMin (i : Fin 2) :
    (mkTwoBusGrid gDiag gOff bDiag bOff pMin pMax qMin qMax vMinVal vMaxVal sMaxVal
      hp hq hv0 hv hs cost).vMin i = vMinVal := by rfl

@[simp]
theorem mkTwoBusGrid_vMax (i : Fin 2) :
    (mkTwoBusGrid gDiag gOff bDiag bOff pMin pMax qMin qMax vMinVal vMaxVal sMaxVal
      hp hq hv0 hv hs cost).vMax i = vMaxVal := by rfl

@[simp]
theorem mkTwoBusGrid_sMax (ℓ : Fin 1) :
    (mkTwoBusGrid gDiag gOff bDiag bOff pMin pMax qMin qMax vMinVal vMaxVal sMaxVal
      hp hq hv0 hv hs cost).sMax ℓ = sMaxVal := by rfl

@[simp]
theorem mkTwoBusGrid_genCost (g : Fin 2) (p : ℝ) :
    (mkTwoBusGrid gDiag gOff bDiag bOff pMin pMax qMin qMax vMinVal vMaxVal sMaxVal
      hp hq hv0 hv hs cost).genCost g p = cost g p := by rfl

end MkTwoBusSimp

/-- Coordinate-wise difference is bounded by Euclidean distance in `EuclideanSpace ℝ ι`. -/
theorem coord_sub_abs_le_norm {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι)
    (v : ι) : |x v - y v| ≤ ‖x - y‖ := by
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) v

/-- Directional derivative along a single coordinate basis vector `EuclideanSpace.single v₀ 1`. -/
theorem hasDerivAt_line_single {ι : Type*} [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) (v₀ v : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (x + s • EuclideanSpace.single v₀ (1 : ℝ)) v)
      (if v = v₀ then 1 else 0) t := by
  have hfun : (fun s : ℝ ↦ (x + s • EuclideanSpace.single v₀ (1 : ℝ)) v) =
      fun s : ℝ ↦ x v + s * (if v = v₀ then 1 else 0) := by
    ext s
    simp [eq_comm]
  rw [hfun]
  simpa using ((hasDerivAt_id t).mul_const (if v = v₀ then (1 : ℝ) else 0)).const_add (x v)

/-- Extraction of the `v₀`-th component of `∇f(x)` from the 1D directional derivative along
`EuclideanSpace.single v₀ 1`. -/
theorem grad_coord_eq_of_line {n_b n_g n_ℓ : ℕ} {f : LiftedState n_b n_g n_ℓ → ℝ}
    {x : LiftedState n_b n_g n_ℓ} {v₀ : LiftedVar n_b n_g n_ℓ} {c : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hderiv : HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.single v₀ (1 : ℝ))) c 0) :
    ∇ f x v₀ = c := by
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single v₀ (1 : ℝ))
      (EuclideanSpace.single v₀ (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single v₀ (1 : ℝ))).const_add x
  have hf_at : HasFDerivAt f (fderiv ℝ f x)
      (x + (0 : ℝ) • EuclideanSpace.single v₀ (1 : ℝ)) := by
    simpa using hf.hasFDerivAt
  have hf0 : HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.single v₀ (1 : ℝ)))
      (fderiv ℝ f x (EuclideanSpace.single v₀ (1 : ℝ))) 0 :=
    hf_at.comp_hasDerivAt (0 : ℝ) hγ
  have hinner : ⟪∇ f x, EuclideanSpace.single v₀ (1 : ℝ)⟫_ℝ = ∇ f x v₀ := by
    rw [real_inner_comm]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← hinner, inner_gradient_left]
  exact hf0.unique hderiv

/-- Dedicated linear variable (`p̃₀`, `q̃₀`, `p₀ᵍ`, `p₁ᵍ`, `q₀ᵍ`, `q₁ᵍ`) associated with each
equality constraint in a 2-bus, 2-generator, 1-branch AC-OPF grid. -/
def eqConDedVar : EqConIdx 1 1 → LiftedVar 1 2 1
  | .pFlowDef 0 => .pFlow 0
  | .qFlowDef 0 => .qFlow 0
  | .pBalance 0 => .pGen 0
  | .pBalance 1 => .pGen 1
  | .qBalance 0 => .qGen 0
  | .qBalance 1 => .qGen 1

/-- Injectivity of `eqConDedVar`. -/
theorem eqConDedVar_inj : Function.Injective eqConDedVar := by
  intro a b hab
  rcases a with ℓ | ℓ | i | i <;> rcases b with ℓ' | ℓ' | i' | i'
  all_goals try fin_cases ℓ
  all_goals try fin_cases ℓ'
  all_goals try fin_cases i
  all_goals try fin_cases i'
  all_goals simp_all [eqConDedVar]

/-- Predicate picking out the flow and generation coordinates appearing linearly in `tildeG`. -/
def isLinearVar : LiftedVar 1 2 1 → Prop
  | .pFlow _ => True
  | .qFlow _ => True
  | .pGen _ => True
  | .qGen _ => True
  | _ => False

@[simp]
theorem isLinearVar_v (i : Fin 2) : ¬ isLinearVar (.v i) := by
  simp [isLinearVar]

@[simp]
theorem isLinearVar_theta (i : Fin 1) : ¬ isLinearVar (.theta i) := by
  simp [isLinearVar]

/-- Every dedicated equality variable satisfies `isLinearVar`. -/
theorem eqConDedVar_isLinear (j : EqConIdx 1 1) : isLinearVar (eqConDedVar j) := by
  rcases j with ℓ | ℓ | i | i
  · fin_cases ℓ; trivial
  · fin_cases ℓ; trivial
  · fin_cases i <;> trivial
  · fin_cases i <;> trivial

/-- Along any linear variable `v`, `∇ g̃_j(x)` equals the identity indicator
`if v = eqConDedVar j then 1 else 0`. -/
theorem twoBus_grad_tildeG_linear (grid : ACOPFGrid 1 2 1)
    (hgen : grid.genBus = twoBusGenBus) (x : LiftedState 1 2 1) (j : EqConIdx 1 1)
    {v : LiftedVar 1 2 1} (hv : isLinearVar v) :
    ∇ (grid.tildeG j) x v = if v = eqConDedVar j then 1 else 0 := by
  have hangle : ∀ s : ℝ, busAngle (x + s • EuclideanSpace.single v (1 : ℝ)) = busAngle x := by
    intro s
    ext i
    refine Fin.cases (by simp) (fun k ↦ ?_) i
    cases v <;> simp [isLinearVar] at hv ⊢
  have hv_unchanged : ∀ s : ℝ, ∀ m : Fin 2,
      (x + s • EuclideanSpace.single v (1 : ℝ)) (.v m) = x (.v m) := by
    intro s m
    cases v <;> simp [isLinearVar] at hv ⊢
  refine grad_coord_eq_of_line ((grid.differentiable_tildeG j) x) ?_
  rcases j with ℓ | ℓ | i | i
  · have h0 : ℓ = 0 := Subsingleton.elim ℓ 0
    subst h0
    have hfun :
        (fun s : ℝ ↦ grid.tildeG (.pFlowDef 0) (x + s • EuclideanSpace.single v (1 : ℝ))) =
          fun s : ℝ ↦ (x + s • EuclideanSpace.single v (1 : ℝ)) (.pFlow 0) -
            grid.branchActiveFlow (fun m ↦ x (.v m)) (busAngle x) 0 := by
      ext s
      simp [ACOPFGrid.tildeG_pFlowDef, hangle s, hv_unchanged s]
    rw [hfun]
    have hd := (hasDerivAt_line_single x v (.pFlow 0) 0).sub
      (hasDerivAt_const (0 : ℝ) (grid.branchActiveFlow (fun m ↦ x (.v m)) (busAngle x) 0))
    refine hd.congr_deriv ?_
    by_cases h : v = .pFlow 0 <;> simp [eqConDedVar, h, Ne.symm]
  · have h0 : ℓ = 0 := Subsingleton.elim ℓ 0
    subst h0
    have hfun :
        (fun s : ℝ ↦ grid.tildeG (.qFlowDef 0) (x + s • EuclideanSpace.single v (1 : ℝ))) =
          fun s : ℝ ↦ (x + s • EuclideanSpace.single v (1 : ℝ)) (.qFlow 0) -
            grid.branchReactiveFlow (fun m ↦ x (.v m)) (busAngle x) 0 := by
      ext s
      simp [ACOPFGrid.tildeG_qFlowDef, hangle s, hv_unchanged s]
    rw [hfun]
    have hd := (hasDerivAt_line_single x v (.qFlow 0) 0).sub
      (hasDerivAt_const (0 : ℝ) (grid.branchReactiveFlow (fun m ↦ x (.v m)) (busAngle x) 0))
    refine hd.congr_deriv ?_
    by_cases h : v = .qFlow 0 <;> simp [eqConDedVar, h, Ne.symm]
  · have hbus : ∀ s : ℝ,
        grid.busGenSum (fun g ↦ (x + s • EuclideanSpace.single v (1 : ℝ)) (.pGen g)) i =
          (x + s • EuclideanSpace.single v (1 : ℝ)) (.pGen i) := by
      intro s
      rw [ACOPFGrid.busGenSum_def, Fin.sum_univ_two, hgen]
      fin_cases i <;> simp [twoBusGenBus]
    have hfun :
        (fun s : ℝ ↦ grid.tildeG (.pBalance i) (x + s • EuclideanSpace.single v (1 : ℝ))) =
          fun s : ℝ ↦ (x + s • EuclideanSpace.single v (1 : ℝ)) (.pGen i) - grid.pDemand i -
            grid.nodalActiveInjection (fun m ↦ x (.v m)) (busAngle x) i := by
      ext s
      rw [ACOPFGrid.tildeG_pBalance, hbus s]
      simp [hangle s, hv_unchanged s]
    rw [hfun]
    have hded : eqConDedVar (.pBalance i) = .pGen i := by fin_cases i <;> rfl
    rw [hded]
    have hd := ((hasDerivAt_line_single x v (.pGen i) 0).sub
      (hasDerivAt_const (0 : ℝ) (grid.pDemand i))).sub
      (hasDerivAt_const (0 : ℝ) (grid.nodalActiveInjection (fun m ↦ x (.v m)) (busAngle x) i))
    refine hd.congr_deriv ?_
    by_cases h : v = .pGen i <;> simp [h, Ne.symm]
  · have hbus : ∀ s : ℝ,
        grid.busGenSum (fun g ↦ (x + s • EuclideanSpace.single v (1 : ℝ)) (.qGen g)) i =
          (x + s • EuclideanSpace.single v (1 : ℝ)) (.qGen i) := by
      intro s
      rw [ACOPFGrid.busGenSum_def, Fin.sum_univ_two, hgen]
      fin_cases i <;> simp [twoBusGenBus]
    have hfun :
        (fun s : ℝ ↦ grid.tildeG (.qBalance i) (x + s • EuclideanSpace.single v (1 : ℝ))) =
          fun s : ℝ ↦ (x + s • EuclideanSpace.single v (1 : ℝ)) (.qGen i) - grid.qDemand i -
            grid.nodalReactiveInjection (fun m ↦ x (.v m)) (busAngle x) i := by
      ext s
      rw [ACOPFGrid.tildeG_qBalance, hbus s]
      simp [hangle s, hv_unchanged s]
    rw [hfun]
    have hded : eqConDedVar (.qBalance i) = .qGen i := by fin_cases i <;> rfl
    rw [hded]
    have hd := ((hasDerivAt_line_single x v (.qGen i) 0).sub
      (hasDerivAt_const (0 : ℝ) (grid.qDemand i))).sub
      (hasDerivAt_const (0 : ℝ) (grid.nodalReactiveInjection (fun m ↦ x (.v m)) (busAngle x) i))
    refine hd.congr_deriv ?_
    by_cases h : v = .qGen i <;> simp [h, Ne.symm]

/-- Uniform `1 ≤ σ_{min}(J(x))` bound at any state `x` with no active inequality constraints in
a 2-bus, 2-generator, 1-branch AC-OPF grid with `genBus = twoBusGenBus`. -/
theorem twoBus_one_le_minSingularValue_of_inactive (grid : ACOPFGrid 1 2 1)
    (hgen : grid.genBus = twoBusGenBus) {x : LiftedState 1 2 1}
    (hinact : ∀ k : IneqConIdx 1 2 1, grid.tildeH k x ≠ 0) :
    1 ≤ minSingularValue (grid.activeJacobian x) := by
  refine le_minSingularValue_of_forall_norm_le fun w ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hsum_empty :
      (∑ k : {k : IneqConIdx 1 2 1 // grid.tildeH k x = 0}, ‖w (.inr k)‖ ^ 2) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ False.elim (hinact k.1 k.2)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
    hsum_empty, add_zero]
  have hw_eq : (∑ j : EqConIdx 1 1, ‖w (.inl j)‖ ^ 2) =
      ∑ j : EqConIdx 1 1, ((grid.activeJacobian x)ᵀ.toEuclideanLin w (eqConDedVar j)) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoord : ((grid.activeJacobian x)ᵀ.toEuclideanLin w) (eqConDedVar j) = w (.inl j) := by
      change ((grid.activeJacobian x)ᵀ *ᵥ w.ofLp) (eqConDedVar j) = _
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
        ACOPFGrid.activeJacobian_inl]
      have hineq_zero :
          (∑ k : {k : IneqConIdx 1 2 1 // grid.tildeH k x = 0},
            grid.activeJacobian x (.inr k) (eqConDedVar j) * w (.inr k)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ False.elim (hinact k.1 k.2)
      rw [hineq_zero, add_zero]
      rw [Finset.sum_eq_single j]
      · simp [twoBus_grad_tildeG_linear grid hgen x j (eqConDedVar_isLinear j)]
      · intro j' _ hj'
        have hne : eqConDedVar j ≠ eqConDedVar j' := eqConDedVar_inj.ne hj'.symm
        simp [twoBus_grad_tildeG_linear grid hgen x j' (eqConDedVar_isLinear j), hne]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    simp [hcoord, Real.norm_eq_abs, sq_abs]
  rw [hw_eq]
  have hle_sum :
      (∑ v ∈ Finset.image eqConDedVar Finset.univ,
        ((grid.activeJacobian x)ᵀ.toEuclideanLin w v) ^ 2) ≤
        ∑ v : LiftedVar 1 2 1, ((grid.activeJacobian x)ᵀ.toEuclideanLin w v) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  rw [Finset.sum_image (fun a _ b _ h ↦ eqConDedVar_inj h)] at hle_sum
  refine hle_sum.trans_eq ?_
  exact Finset.sum_congr rfl fun v _ ↦ by simp [Real.norm_eq_abs, sq_abs]

end Helpers

/-! ### 2. Non-Degenerate Joint Non-Vacuity Witness (`ACOPFGrid 1 2 1`) -/

section Witness

/-- Non-degenerate 2-bus, 2-generator, 1-branch lossless passive zero-shunt AC-OPF grid
(`B₀₁ = B₁₀ = 1`, `B₀₀ = B₁₁ = -1`, `vMin = 1/2`, `vMax = 3/2`, quadratic generation cost
`c_g(p) = p^2 + p` with nonzero gradient at `p = 0`). -/
noncomputable def witnessGrid : ACOPFGrid 1 2 1 :=
  mkTwoBusGrid 0 0 (-1) 1 (-10) 10 (-10) 10 (1 / 2) (3 / 2) 10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ p ↦ p ^ 2 + p)

/-- Definitional unfolding of `witnessGrid`. -/
theorem witnessGrid_def :
    witnessGrid =
      mkTwoBusGrid 0 0 (-1) 1 (-10) 10 (-10) 10 (1 / 2) (3 / 2) 10
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun _ p ↦ p ^ 2 + p) := by rfl

/-- Target lifted operating point `xStar` on `witnessGrid`: unit voltages `v₀ = v₁ = 1`, zero angle
`θ₁ = 0`, zero active dispatch/flow, and reactive branch flow `q̃₀ = -1`. -/
noncomputable def witnessXStar : LiftedState 1 2 1 :=
  WithLp.toLp 2 fun
    | .v _ => 1
    | .theta _ => 0
    | .pGen _ => 0
    | .qGen _ => 0
    | .pFlow _ => 0
    | .qFlow _ => -1

@[simp]
theorem witnessXStar_v (i : Fin 2) : witnessXStar (.v i) = 1 := by rfl

@[simp]
theorem witnessXStar_theta (i : Fin 1) : witnessXStar (.theta i) = 0 := by rfl

@[simp]
theorem witnessXStar_pGen (g : Fin 2) : witnessXStar (.pGen g) = 0 := by rfl

@[simp]
theorem witnessXStar_qGen (g : Fin 2) : witnessXStar (.qGen g) = 0 := by rfl

@[simp]
theorem witnessXStar_pFlow (ℓ : Fin 1) : witnessXStar (.pFlow ℓ) = 0 := by rfl

@[simp]
theorem witnessXStar_qFlow (ℓ : Fin 1) : witnessXStar (.qFlow ℓ) = -1 := by rfl

/-- Exact maximum upper voltage limit `vUpperMax = 3 / 2` on `witnessGrid`. -/
theorem witness_vUpperMax : witnessGrid.vUpperMax = 3 / 2 := by
  rw [ACOPFGrid.vUpperMax_def, witnessGrid_def]
  simp

private theorem witness_maxOffDiagAdmittanceSum :
    witnessGrid.maxOffDiagAdmittanceSum = 1 := by
  rw [ACOPFGrid.maxOffDiagAdmittanceSum_def, witnessGrid_def]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · fin_cases i <;> simp [ACOPFGrid.admittanceMag_def]
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2)))
    simp [ACOPFGrid.admittanceMag_def]

private theorem witness_curvatureBound : witnessGrid.curvatureBound = 25 := by
  rw [ACOPFGrid.curvatureBound_def, ACOPFGrid.kappaFactor_def, witness_vUpperMax,
    witness_maxOffDiagAdmittanceSum]
  norm_num

private theorem witness_reachScale : witnessGrid.reachScale 1 = 1 / 25 := by
  rw [ACOPFGrid.reachScale_def, witness_curvatureBound]

/-- Passive zero-shunt admittance cancellation holds at every bus of `witnessGrid`. -/
theorem witness_zeroShunt (i : Fin 2) :
    witnessGrid.G i i = -∑ k ∈ Finset.univ.erase i, witnessGrid.G i k ∧
      witnessGrid.B i i = -∑ k ∈ Finset.univ.erase i, witnessGrid.B i k := by
  rw [witnessGrid_def]
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- Every bus of `witnessGrid` hosts a generator and thus belongs to `controlledBuses`. -/
theorem witness_mem_controlledBuses (i : Fin 2) : i ∈ witnessGrid.controlledBuses := by
  have hg : witnessGrid.genBus i = i := by
    rw [witnessGrid_def, mkTwoBusGrid_genBus, twoBusGenBus_apply]
  exact hg ▸ witnessGrid.genBus_mem_controlledBuses i

private theorem witnessXStar_feasible : witnessXStar ∈ witnessGrid.feasibleSet := by
  rw [ACOPFGrid.mem_feasibleSet_iff, witnessGrid_def]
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
    · fin_cases i <;>
        simp [ACOPFGrid.tildeG_pBalance, ACOPFGrid.busGenSum_def,
          ACOPFGrid.nodalActiveInjection_def, ACOPFGrid.pairActiveFlow_def, Fin.sum_univ_two]
    · fin_cases i <;>
        simp [ACOPFGrid.tildeG_qBalance, ACOPFGrid.busGenSum_def,
          ACOPFGrid.nodalReactiveInjection_def, ACOPFGrid.pairReactiveFlow_def, Fin.sum_univ_two]
  · intro k
    cases k with
    | pGenLower _ | pGenUpper _ | qGenLower _ | qGenUpper _ | branchApparent _ => simp
    | vLower _ | vUpper _ => simp; norm_num

private theorem witnessXStar_globalMin :
    IsMinOn witnessGrid.liftedCost witnessGrid.feasibleSet witnessXStar := by
  intro x hx
  have hEq := (witnessGrid.mem_feasibleSet_iff.mp hx).1
  have hp0 := hEq (.pBalance 0)
  have hp1 := hEq (.pBalance 1)
  have hbus0 : witnessGrid.busGenSum (fun g ↦ x (.pGen g)) 0 = x (.pGen 0) := by
    simp [ACOPFGrid.busGenSum_def, witnessGrid_def]
  have hbus1 : witnessGrid.busGenSum (fun g ↦ x (.pGen g)) 1 = x (.pGen 1) := by
    simp [ACOPFGrid.busGenSum_def, witnessGrid_def]
  have hinj0 : witnessGrid.nodalActiveInjection (fun m ↦ x (.v m)) (busAngle x) 0 =
      x (.v 0) * x (.v 1) * Real.sin (busAngle x 0 - busAngle x 1) := by
    simp [ACOPFGrid.nodalActiveInjection_def, ACOPFGrid.pairActiveFlow_def, witnessGrid_def,
      Fin.sum_univ_two]
  have hinj1 : witnessGrid.nodalActiveInjection (fun m ↦ x (.v m)) (busAngle x) 1 =
      x (.v 1) * x (.v 0) * Real.sin (busAngle x 1 - busAngle x 0) := by
    simp [ACOPFGrid.nodalActiveInjection_def, ACOPFGrid.pairActiveFlow_def, witnessGrid_def,
      Fin.sum_univ_two]
  rw [ACOPFGrid.tildeG_pBalance, hbus0, hinj0] at hp0
  rw [ACOPFGrid.tildeG_pBalance, hbus1, hinj1] at hp1
  have hpd0 : witnessGrid.pDemand 0 = 0 := by simp [witnessGrid_def]
  have hpd1 : witnessGrid.pDemand 1 = 0 := by simp [witnessGrid_def]
  rw [hpd0] at hp0
  rw [hpd1] at hp1
  have hpSum : x (.pGen 0) + x (.pGen 1) = 0 := by
    have hsin :
        Real.sin (busAngle x 1 - busAngle x 0) =
          -Real.sin (busAngle x 0 - busAngle x 1) := by
      rw [← Real.sin_neg]; ring_nf
    rw [hsin] at hp1
    ring_nf at hp0 hp1
    linarith
  change witnessGrid.liftedCost witnessXStar ≤ witnessGrid.liftedCost x
  rw [ACOPFGrid.liftedCost_def, ACOPFGrid.liftedCost_def, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [witnessGrid_def]
  nlinarith [sq_nonneg (x (.pGen 0)), sq_nonneg (x (.pGen 1))]

private theorem witness_ineq_inactive {x : LiftedState 1 2 1}
    (hx : x ∈ Metric.closedBall witnessXStar (1 / 4 : ℝ)) (k : IneqConIdx 1 2 1) :
    witnessGrid.tildeH k x < 0 := by
  have hdist : ‖x - witnessXStar‖ ≤ 1 / 4 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  cases k with
  | pGenLower g =>
      have h := (abs_le.mp ((coord_sub_abs_le_norm x witnessXStar (.pGen g)).trans hdist)).1
      rw [ACOPFGrid.tildeH_pGenLower, witnessGrid_def, mkTwoBusGrid_pGenMin]
      rw [witnessXStar_pGen] at h; linarith
  | pGenUpper g =>
      have h := (abs_le.mp ((coord_sub_abs_le_norm x witnessXStar (.pGen g)).trans hdist)).2
      rw [ACOPFGrid.tildeH_pGenUpper, witnessGrid_def, mkTwoBusGrid_pGenMax]
      rw [witnessXStar_pGen] at h; linarith
  | qGenLower g =>
      have h := (abs_le.mp ((coord_sub_abs_le_norm x witnessXStar (.qGen g)).trans hdist)).1
      rw [ACOPFGrid.tildeH_qGenLower, witnessGrid_def, mkTwoBusGrid_qGenMin]
      rw [witnessXStar_qGen] at h; linarith
  | qGenUpper g =>
      have h := (abs_le.mp ((coord_sub_abs_le_norm x witnessXStar (.qGen g)).trans hdist)).2
      rw [ACOPFGrid.tildeH_qGenUpper, witnessGrid_def, mkTwoBusGrid_qGenMax]
      rw [witnessXStar_qGen] at h; linarith
  | vLower i =>
      have h := (abs_le.mp ((coord_sub_abs_le_norm x witnessXStar (.v i)).trans hdist)).1
      rw [ACOPFGrid.tildeH_vLower, witnessGrid_def, mkTwoBusGrid_vMin]
      rw [witnessXStar_v] at h; linarith
  | vUpper i =>
      have h := (abs_le.mp ((coord_sub_abs_le_norm x witnessXStar (.v i)).trans hdist)).2
      rw [ACOPFGrid.tildeH_vUpper, witnessGrid_def, mkTwoBusGrid_vMax]
      rw [witnessXStar_v] at h; linarith
  | branchApparent ℓ =>
      have h0 : ℓ = 0 := Subsingleton.elim ℓ 0
      subst h0
      have hp := abs_le.mp ((coord_sub_abs_le_norm x witnessXStar (.pFlow 0)).trans hdist)
      have hq := abs_le.mp ((coord_sub_abs_le_norm x witnessXStar (.qFlow 0)).trans hdist)
      rw [ACOPFGrid.tildeH_branchApparent, witnessGrid_def, mkTwoBusGrid_sMax]
      rw [witnessXStar_pFlow] at hp
      rw [witnessXStar_qFlow] at hq
      nlinarith

/-- Concrete non-degenerate joint satisfaction of `MainAssumption` on `witnessGrid` with
`R₀ = 1 / 4`, `σMin = 1`, `M = 25`, `δ = 1 / 25 ≤ R₀`. -/
theorem witnessMainAssumption : witnessGrid.MainAssumption witnessXStar (1 / 4) 1 where
  xStar_feasible := witnessXStar_feasible
  xStar_localMin := witnessXStar_globalMin.isLocalMinOn
  R₀_pos := by norm_num
  σMin_pos := by norm_num
  curvatureBound_pos := by rw [witness_curvatureBound]; norm_num
  licq_bound := fun x ⟨_, hxB⟩ ↦ twoBus_one_le_minSingularValue_of_inactive witnessGrid
    (by rw [witnessGrid_def, mkTwoBusGrid_genBus])
    (fun k ↦ (witness_ineq_inactive hxB k).ne)
  reachScale_le_R₀ := by rw [witness_reachScale]; norm_num

private theorem witness_liftedCost_contDiffAt (x : LiftedState 1 2 1) :
    ContDiffAt ℝ 1 witnessGrid.liftedCost x := by
  have hfun : witnessGrid.liftedCost =
      fun y : LiftedState 1 2 1 ↦
        (y (.pGen 0) ^ 2 + y (.pGen 0)) + (y (.pGen 1) ^ 2 + y (.pGen 1)) := by
    ext y
    simp [Fin.sum_univ_two, witnessGrid_def]
  rw [hfun]
  exact (((((EuclideanSpace.proj (𝕜 := ℝ) (.pGen 0) :
      LiftedState 1 2 1 →L[ℝ] ℝ).contDiff.pow 2).add
      (EuclideanSpace.proj (𝕜 := ℝ) (.pGen 0) : LiftedState 1 2 1 →L[ℝ] ℝ).contDiff).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (.pGen 1) :
      LiftedState 1 2 1 →L[ℝ] ℝ).contDiff.pow 2).add
      (EuclideanSpace.proj (𝕜 := ℝ) (.pGen 1) :
        LiftedState 1 2 1 →L[ℝ] ℝ).contDiff))).contDiffAt

private theorem witness_liftedCost_grad_norm_le {x : LiftedState 1 2 1}
    (hx : x ∈ Metric.closedBall witnessXStar (1 / 4)) :
    ‖∇ witnessGrid.liftedCost x‖ ≤ 3 := by
  have hdist : ‖x - witnessXStar‖ ≤ 1 / 4 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hdiff : DifferentiableAt ℝ witnessGrid.liftedCost x :=
    (witness_liftedCost_contDiffAt x).differentiableAt one_ne_zero
  have hgrad_coord : ∀ v : LiftedVar 1 2 1,
      ∇ witnessGrid.liftedCost x v =
        if v = .pGen 0 then 2 * x (.pGen 0) + 1
        else if v = .pGen 1 then 2 * x (.pGen 1) + 1
        else 0 := by
    intro v
    refine grad_coord_eq_of_line hdiff ?_
    have hfun :
        (fun s : ℝ ↦ witnessGrid.liftedCost (x + s • EuclideanSpace.single v (1 : ℝ))) =
          fun s : ℝ ↦
            ((x + s • EuclideanSpace.single v (1 : ℝ)) (.pGen 0) ^ 2 +
              (x + s • EuclideanSpace.single v (1 : ℝ)) (.pGen 0)) +
            ((x + s • EuclideanSpace.single v (1 : ℝ)) (.pGen 1) ^ 2 +
              (x + s • EuclideanSpace.single v (1 : ℝ)) (.pGen 1)) := by
      ext s
      simp [Fin.sum_univ_two, witnessGrid_def]
    rw [hfun]
    have d0 := hasDerivAt_line_single x v (.pGen 0) 0
    have d1 := hasDerivAt_line_single x v (.pGen 1) 0
    have htot := ((d0.pow 2).add d0).add ((d1.pow 2).add d1)
    refine htot.congr_deriv ?_
    cases v with
    | pGen g => fin_cases g <;> simp
    | v _ | theta _ | qGen _ | pFlow _ | qFlow _ => simp
  have hp0 := abs_le.mp ((coord_sub_abs_le_norm x witnessXStar (.pGen 0)).trans hdist)
  have hp1 := abs_le.mp ((coord_sub_abs_le_norm x witnessXStar (.pGen 1)).trans hdist)
  rw [witnessXStar_pGen] at hp0 hp1
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, sum_liftedVar]
  have hsum_zero : ∀ {n : ℕ} (f : Fin n → LiftedVar 1 2 1),
      (∀ i, f i ≠ .pGen 0 ∧ f i ≠ .pGen 1) →
      ∑ i : Fin n, ‖∇ witnessGrid.liftedCost x (f i)‖ ^ 2 = 0 := fun f hf ↦
    Finset.sum_eq_zero fun i _ ↦ by
      simp [hgrad_coord (f i), (hf i).1, (hf i).2]
  have hv0 : (∑ i : Fin 2, ‖∇ witnessGrid.liftedCost x (.v i)‖ ^ 2) = 0 :=
    hsum_zero (fun i ↦ .v i) (by simp)
  have hth : (∑ j : Fin 1, ‖∇ witnessGrid.liftedCost x (.theta j)‖ ^ 2) = 0 :=
    hsum_zero (fun j ↦ .theta j) (by simp)
  have hqg : (∑ g : Fin 2, ‖∇ witnessGrid.liftedCost x (.qGen g)‖ ^ 2) = 0 :=
    hsum_zero (fun g ↦ .qGen g) (by simp)
  have hpf : (∑ ℓ : Fin 1, ‖∇ witnessGrid.liftedCost x (.pFlow ℓ)‖ ^ 2) = 0 :=
    hsum_zero (fun ℓ ↦ .pFlow ℓ) (by simp)
  have hqf : (∑ ℓ : Fin 1, ‖∇ witnessGrid.liftedCost x (.qFlow ℓ)‖ ^ 2) = 0 :=
    hsum_zero (fun ℓ ↦ .qFlow ℓ) (by simp)
  rw [hv0, hth, hqg, hpf, hqf, Fin.sum_univ_two]
  simp [hgrad_coord, Real.norm_eq_abs, sq_abs]
  nlinarith

/-- Joint verification of all main theoretical results (`Lemma 1`, `Lemma 2`, `Lemma 3`,
`Theorem 1`, and power-flow restoration) on the single non-degenerate network `witnessGrid`. -/
theorem witness_joint_theorems :
    witnessGrid.vUpperMax ≤ 2 ∧
      witnessGrid.MainAssumption witnessXStar (1 / 4) 1 ∧
      IsLocalMin (witnessGrid.reducedElasticObjective 4 4) witnessXStar ∧
      IsLocalMinOn (witnessGrid.elasticObjective 4 4)
        witnessGrid.elasticFeasibleSet (witnessXStar, 0, 0) ∧
      (∀ ξ ∈ witnessGrid.feasibleSet ∩ Metric.closedBall witnessXStar (1 / 4),
        ∀ ζ ∈ witnessGrid.feasibleSet ∩ Metric.closedBall witnessXStar (1 / 4),
        ∀ xHat : LiftedState 1 2 1, witnessGrid.IsProjStationaryPoint xHat ξ →
          ‖xHat - ξ‖ ^ 2 + (1 - ‖xHat - ξ‖ / witnessGrid.reachScale 1) * ‖ζ - ξ‖ ^ 2 ≤
            ‖xHat - ζ‖ ^ 2) ∧
      witnessGrid.LocalProjWellPosed witnessXStar (1 / 4) (witnessGrid.reachScale 1) ∧
      ContractibleSpace witnessGrid.elasticFeasibleSet ∧
      (∀ j : EqConIdx 1 1,
        witnessGrid.tildeG j (witnessGrid.restoreFromPowerFlow 0 (fun _ ↦ 0) (fun _ ↦ 1)
          (fun _ ↦ 0) (fun j ↦ absurd (witness_mem_controlledBuses j.1) j.2)) =
          0) := by
  have hv2 : witnessGrid.vUpperMax ≤ 2 := by rw [witness_vUpperMax]; norm_num
  have hExact := witnessGrid.localExactness_at_target witnessMainAssumption
    (fun x _ ↦ witness_liftedCost_contDiffAt x) (by norm_num)
    (fun _ hx ↦ witness_liftedCost_grad_norm_le hx) (by norm_num : (3 : ℝ) / 1 < min 4 4)
  refine ⟨hv2, witnessMainAssumption, hExact.1, hExact.2,
    fun ξ hξ ζ hζ xHat hstat ↦
      witnessGrid.lemma3_reach_growth_zeroShunt witnessMainAssumption hv2 witness_zeroShunt
        hξ hζ hstat,
    witnessGrid.thm1_projection_zeroShunt witnessMainAssumption hv2 witness_zeroShunt,
    witnessGrid.contractibleSpace_elasticFeasibleSet, fun j ↦ ?_⟩
  refine witnessGrid.tildeG_restoreFromPowerFlow_eq_zero 0
    (by rw [witnessGrid_def, mkTwoBusGrid_genBus, twoBusGenBus_apply])
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) _ ?_ j
  ext idx
  rcases idx with i | vfree
  · have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    have hang1 : restoredAngle (fun _ : Fin 1 ↦ (0 : ℝ)) 1 = 0 := by
      rw [← Fin.succ_zero_eq_one, restoredAngle_succ]
    simp [witnessGrid_def, ACOPFGrid.busGenSum_def, hang1,
      ACOPFGrid.nodalActiveInjection_def, ACOPFGrid.pairActiveFlow_def, Fin.sum_univ_two]
  · exact absurd (witness_mem_controlledBuses vfree.1) vfree.2

end Witness

end Papers.arxiv_2609_30173
