module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duleabom An, Chungmok Lee, Sophie N.
   Parragh, "Accelerated Benders decomposition for bi-objective mixed integer programming",
   arXiv:2610.04070, https://arxiv.org/abs/2610.04070. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Farkas
public import Papers.arxiv_2610_04070.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benders Cut Reuse, Polyhedral Dual Structure, and Dichotomic Trade-offs

Formalization of Benders cut validity, strong duality, optimality cut reuse across scalarization
weights via augmented dual simplex bases, Pareto efficiency, and Aneja--Nair dichotomic search
trade-offs for bi-objective mixed integer linear programming (`arXiv:2610.04070`):

1. **Dual subproblem polyhedron, recession cone, and Farkas feasibility equivalence**: polyhedral
   representation `dualSubPolyhedron` via `TauCeti.polyhedron`, convexity, zero membership under
   standard nonnegativity, recession-cone equivalence `isDualRecessionRay_iff_recession`,
   Farkas subproblem feasibility equivalence `farkas_subproblem_feasible_iff`, and weight
   independence of Benders feasibility cuts.
2. **Benders optimality cuts, master relaxation, and exactness**: recourse value function
   `BiobjectiveMILP.recourseValue`, validity of dual-feasible optimality cuts via
   `Optimization.IsBendersCut`, master feasibility and lower-bound underestimation via
   `Optimization.bendersMasterLowerBound_le_true_obj`, subproblem strong duality, and master
   exactness on tight optimality cuts via `Optimization.benders_exact_of_tight_cut`.
3. **Simplex-basis optimality cut reuse and extreme-point characterization**: convex combination
   decomposition of basis dual and slack vectors, feasibility characterization, extreme-point
   membership via `TauCeti.mem_extremePoints_polyhedron_iff`, cross-weight optimality cut reuse,
   and convexity of the valid weight set `basisValidWeights`.
4. **Pareto efficiency, dichotomic trade-offs, and benchmark cut-reuse witnesses**: Pareto and weak
   Pareto efficiency of weighted-sum minimizers, strict non-domination at the Aneja--Nair
   dichotomic weight, and an explicit benchmark cut-reuse and lower-bound tightening witness on
   `benchmarkMILP` and `benchmarkMixedBasis`.

## Main declarations

- `Papers.arxiv_2610_04070.dualSubPolyhedron`, `dualSubFunctional`, `dualSubRhs`,
  `dualSubPolyhedron_eq_polyhedron`, `convex_dualSubPolyhedron`, `zero_mem_dualSubPolyhedron`,
  `isDualRecessionRay_iff_recession`, `farkas_subproblem_feasible_iff`,
  `feasibilityCut_weight_independent`
- `Papers.arxiv_2610_04070.BiobjectiveMILP.recourseValue`, `optimalityCut_isBendersCut`,
  `master_feasible_of_primal_feasible`, `master_lowerBound_le_weightedTotalObj`,
  `subproblem_strong_duality`, `master_exact_of_optimal_cut`
- `Papers.arxiv_2610_04070.basis_convex_combination_eq`, `isDualSubFeasible_basis_iff`,
  `basis_dualVec_mem_extremePoints`, `basis_reused_optimalityCut_valid`, `basisValidWeights`,
  `convex_basisValidWeights`, `Icc_subset_basisValidWeights_of_endpoints`
- `Papers.arxiv_2610_04070.paretoEfficient_of_weightedTotalObj_min`,
  `weaklyParetoEfficient_of_weightedTotalObj_min`, `dichotomic_strict_tradeoff`,
  `benchmarkMixedBasis_cut_reuse_witness`

## Source correspondence

Formalizes Sections 2 and 3 of Duleabom An, Chungmok Lee, and Sophie N. Parragh, "Accelerated
Benders decomposition for bi-objective mixed integer programming" (`arXiv:2610.04070`).

## Formalization Notes

None.
-/

public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2610_04070

/-! ### 1. Dual subproblem polyhedron, recession cone, and Farkas feasibility equivalence -/

section DualPolyhedronAndFarkas

variable {m n l : Type*}

/-- Feasible polyhedron `{π | P.IsDualSubFeasible w π}` of the weighted dual subproblem at weight
`w : ℝ`. -/
def dualSubPolyhedron [Fintype m] (P : BiobjectiveMILP m n l) (w : ℝ) : Set (m → ℝ) :=
  {π | P.IsDualSubFeasible w π}

/-- Definitional equality for `dualSubPolyhedron`. -/
lemma dualSubPolyhedron_def [Fintype m] (P : BiobjectiveMILP m n l) (w : ℝ) :
    dualSubPolyhedron P w = {π | P.IsDualSubFeasible w π} := by rfl

/-- Membership characterization for `dualSubPolyhedron`. -/
@[simp, grind =] lemma mem_dualSubPolyhedron_iff [Fintype m]
    (P : BiobjectiveMILP m n l) (w : ℝ) (π : m → ℝ) :
    π ∈ dualSubPolyhedron P w ↔ P.IsDualSubFeasible w π := Iff.rfl

/-- Linear functionals on `m → ℝ` defining the half-spaces of the dual subproblem polyhedron
over `m ⊕ l`: coordinate projections `π ↦ π i` on `Sum.inl i` and negated dual constraints
`π ↦ -(P.Eᵀ *ᵥ π) k` on `Sum.inr k`. -/
def dualSubFunctional [Fintype m] (P : BiobjectiveMILP m n l) :
    m ⊕ l → Module.Dual ℝ (m → ℝ)
  | Sum.inl i => LinearMap.proj i
  | Sum.inr k =>
    { toFun := fun π ↦ -(P.Eᵀ *ᵥ π) k
      map_add' := fun π₁ π₂ ↦ by rw [Matrix.mulVec_add, Pi.add_apply, neg_add]
      map_smul' := fun a π ↦ by simp [Matrix.mulVec_smul] }

/-- Definitional equality for `dualSubFunctional`. -/
lemma dualSubFunctional_def [Fintype m] (P : BiobjectiveMILP m n l) :
    dualSubFunctional P = fun idx : m ⊕ l ↦ match idx with
      | Sum.inl i => LinearMap.proj i
      | Sum.inr k =>
        { toFun := fun π ↦ -(P.Eᵀ *ᵥ π) k
          map_add' := fun π₁ π₂ ↦ by rw [Matrix.mulVec_add, Pi.add_apply, neg_add]
          map_smul' := fun a π ↦ by simp [Matrix.mulVec_smul] } := by
  ext idx π; cases idx <;> rfl

/-- Evaluation of `dualSubFunctional P` on dual variable nonnegativity indices `Sum.inl i`. -/
@[simp, grind =] lemma dualSubFunctional_apply_inl [Fintype m]
    (P : BiobjectiveMILP m n l) (i : m) (π : m → ℝ) :
    dualSubFunctional P (Sum.inl i) π = π i := by rfl

/-- Evaluation of `dualSubFunctional P` on dual constraint indices `Sum.inr k`. -/
@[simp, grind =] lemma dualSubFunctional_apply_inr [Fintype m]
    (P : BiobjectiveMILP m n l) (k : l) (π : m → ℝ) :
    dualSubFunctional P (Sum.inr k) π = -(P.Eᵀ *ᵥ π) k := by rfl

/-- Right-hand side bounds on `m ⊕ l` for the `TauCeti.polyhedron` representation of the dual
subproblem polyhedron at weight `w : ℝ`. -/
def dualSubRhs (P : BiobjectiveMILP m n l) (w : ℝ) : m ⊕ l → ℝ
  | Sum.inl _ => 0
  | Sum.inr k => -P.weightedSecondCost w k

/-- Definitional equality for `dualSubRhs`. -/
lemma dualSubRhs_def (P : BiobjectiveMILP m n l) (w : ℝ) :
    dualSubRhs P w = fun idx : m ⊕ l ↦ match idx with
      | Sum.inl _ => 0
      | Sum.inr k => -P.weightedSecondCost w k := by
  ext idx; cases idx <;> rfl

/-- Evaluation of `dualSubRhs P w` on `Sum.inl i`. -/
@[simp, grind =] lemma dualSubRhs_apply_inl (P : BiobjectiveMILP m n l) (w : ℝ) (i : m) :
    dualSubRhs P w (Sum.inl i) = 0 := by rfl

/-- Evaluation of `dualSubRhs P w` on `Sum.inr k`. -/
@[simp, grind =] lemma dualSubRhs_apply_inr (P : BiobjectiveMILP m n l) (w : ℝ) (k : l) :
    dualSubRhs P w (Sum.inr k) = -P.weightedSecondCost w k := by rfl

/-- Representation of `dualSubPolyhedron P w` as a `TauCeti.polyhedron` indexed by `m ⊕ l`. -/
theorem dualSubPolyhedron_eq_polyhedron [Fintype m] (P : BiobjectiveMILP m n l) (w : ℝ) :
    dualSubPolyhedron P w = TauCeti.polyhedron (dualSubFunctional P) (dualSubRhs P w) := by
  ext π
  rw [mem_dualSubPolyhedron_iff, P.isDualSubFeasible_iff, TauCeti.mem_polyhedron, Sum.forall]
  refine and_congr (forall_congr' fun _ ↦ Iff.rfl) (forall_congr' fun k ↦ ?_)
  simp

/-- Convexity of the dual subproblem feasible polyhedron `dualSubPolyhedron P w`. -/
theorem convex_dualSubPolyhedron [Fintype m] (P : BiobjectiveMILP m n l) (w : ℝ) :
    Convex ℝ (dualSubPolyhedron P w) := by
  rw [dualSubPolyhedron_eq_polyhedron]
  exact TauCeti.convex_polyhedron

/-- Under standard nonnegativity `P.IsStandardNonneg` and weight `w ∈ Set.Icc 0 1`, the zero
multiplier vector `0` belongs to `dualSubPolyhedron P w`. -/
theorem zero_mem_dualSubPolyhedron [Fintype m] {P : BiobjectiveMILP m n l}
    (hP : P.IsStandardNonneg) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    (0 : m → ℝ) ∈ dualSubPolyhedron P w := by
  rw [mem_dualSubPolyhedron_iff, P.isDualSubFeasible_iff]
  refine ⟨fun _ ↦ le_rfl, fun k ↦ ?_⟩
  simpa using P.weightedSecondCost_nonneg hP hw.1 hw.2 k

/-- Whenever `dualSubPolyhedron P w` is nonempty, `P.IsDualRecessionRay r` characterizes the
recession directions of `dualSubPolyhedron P w`. -/
theorem isDualRecessionRay_iff_recession [Fintype m] {P : BiobjectiveMILP m n l} {w : ℝ}
    (hne : (dualSubPolyhedron P w).Nonempty) (r : m → ℝ) :
    P.IsDualRecessionRay r ↔
      ∀ π ∈ dualSubPolyhedron P w, ∀ t : ℝ, 0 ≤ t → π + t • r ∈ dualSubPolyhedron P w := by
  rw [P.isDualRecessionRay_iff]
  constructor
  · rintro ⟨hr0, hEr⟩ π hπ t ht
    rw [mem_dualSubPolyhedron_iff, P.isDualSubFeasible_iff] at hπ ⊢
    refine ⟨fun i ↦ add_nonneg (hπ.1 i) (mul_nonneg ht (hr0 i)), fun k ↦ ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : (P.Eᵀ *ᵥ π) k ≤ P.weightedSecondCost w k := hπ.2 k
    have h2 : t * (P.Eᵀ *ᵥ r) k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (hEr k)
    linarith
  · intro hrec
    rcases hne with ⟨π₀, hπ₀⟩
    rw [mem_dualSubPolyhedron_iff, P.isDualSubFeasible_iff] at hπ₀
    refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
    · by_contra! hri
      have hpos : 0 < -r i := neg_pos.mpr hri
      let t : ℝ := (π₀ i + 1) / (-r i)
      have ht : 0 ≤ t := div_nonneg (by linarith [hπ₀.1 i]) hpos.le
      have hmem := hrec π₀
        ((mem_dualSubPolyhedron_iff P w π₀).mpr ((P.isDualSubFeasible_iff w π₀).mpr hπ₀)) t ht
      rw [mem_dualSubPolyhedron_iff, P.isDualSubFeasible_iff] at hmem
      have hi := hmem.1 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      have htr : t * r i = -(π₀ i + 1) := by
        dsimp [t]
        field_simp [hri.ne]
      linarith
    · by_contra! hEk
      let t : ℝ := (P.weightedSecondCost w k - (P.Eᵀ *ᵥ π₀) k + 1) / (P.Eᵀ *ᵥ r) k
      have ht : 0 ≤ t := div_nonneg (by linarith [hπ₀.2 k]) hEk.le
      have hmem := hrec π₀
        ((mem_dualSubPolyhedron_iff P w π₀).mpr ((P.isDualSubFeasible_iff w π₀).mpr hπ₀)) t ht
      rw [mem_dualSubPolyhedron_iff, P.isDualSubFeasible_iff] at hmem
      have hk := hmem.2 k
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
      have htE : t * (P.Eᵀ *ᵥ r) k = P.weightedSecondCost w k - (P.Eᵀ *ᵥ π₀) k + 1 := by
        dsimp [t]
        field_simp [hEk.ne']
      linarith

/-- Farkas feasibility equivalence for the second-stage subproblem: for fixed `y : n → ℕ`, there
exists `x : l → ℝ` with `P.IsGePrimalFeasible y x` if and only if every dual recession ray
`r : m → ℝ` satisfies `(P.d - P.D *ᵥ natToReal y) ⬝ᵥ r ≤ 0`. -/
theorem farkas_subproblem_feasible_iff [Fintype m] [Fintype n] [Fintype l]
    (P : BiobjectiveMILP m n l) (y : n → ℕ) :
    (∃ x : l → ℝ, P.IsGePrimalFeasible y x) ↔
      ∀ r : m → ℝ, P.IsDualRecessionRay r → (P.d - P.D *ᵥ natToReal y) ⬝ᵥ r ≤ 0 := by
  have hprimal :
      (∃ x : l → ℝ, P.IsGePrimalFeasible y x) ↔
        ∃ x : l → ℝ, 0 ≤ x ∧ (-P.E) *ᵥ x ≤ -(P.d - P.D *ᵥ natToReal y) := by
    refine exists_congr fun x ↦ ?_
    rw [P.isGePrimalFeasible_iff, and_comm]
    refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
    simp only [Matrix.neg_mulVec, Pi.neg_apply, Pi.sub_apply, Pi.add_apply, neg_le_neg_iff,
      sub_le_iff_le_add']
  rw [hprimal, (-P.E).exists_nonneg_mulVec_le_iff (-(P.d - P.D *ᵥ natToReal y))]
  refine forall_congr' fun r ↦ ?_
  rw [P.isDualRecessionRay_iff, Matrix.transpose_neg, Matrix.neg_mulVec, neg_dotProduct]
  have hr0 : (0 ≤ r) ↔ ∀ i, 0 ≤ r i := Iff.rfl
  have hEr : (0 ≤ -(P.Eᵀ *ᵥ r)) ↔ ∀ k, (P.Eᵀ *ᵥ r) k ≤ 0 := by
    simp [Pi.le_def]
  have hdot : (0 ≤ -((P.d - P.D *ᵥ natToReal y) ⬝ᵥ r)) ↔
      (P.d - P.D *ᵥ natToReal y) ⬝ᵥ r ≤ 0 := neg_nonneg
  rw [hr0, hEr, hdot, and_imp]

/-- Weight independence of Benders feasibility cuts: any dual recession ray `r` yields
`(P.d - P.D *ᵥ natToReal y) ⬝ᵥ r ≤ 0` for every primal-feasible `(y, x)`, independent of the
scalarization weight. -/
theorem feasibilityCut_weight_independent [Fintype m] [Fintype n] [Fintype l]
    {P : BiobjectiveMILP m n l} {r : m → ℝ} {y : n → ℕ} {x : l → ℝ}
    (hr : P.IsDualRecessionRay r) (hx : P.IsGePrimalFeasible y x) :
    (P.d - P.D *ᵥ natToReal y) ⬝ᵥ r ≤ 0 :=
  P.dualRecessionRay_dotProduct_nonpos hx hr

/-- Adding a dual recession ray `r` (whether obtained from another weight's dual subproblem or
directly) preserves `P.IsMasterFeasible` at any weight whenever `(y, x)` is primal feasible. -/
theorem isMasterFeasible_insert_recessionRay [Fintype m] [Fintype n] [Fintype l]
    {ιP ιQ : Type*} {P : BiobjectiveMILP m n l} {πCut : ιP → m → ℝ} {rCut : ιQ → m → ℝ}
    {r : m → ℝ} {y : n → ℕ} {x : l → ℝ} {η : ℝ}
    (hm : P.IsMasterFeasible πCut rCut y η)
    (hr : P.IsDualRecessionRay r) (hx : P.IsGePrimalFeasible y x) :
    P.IsMasterFeasible πCut (Option.elim' r rCut) y η := by
  rw [P.isMasterFeasible_iff] at hm ⊢
  refine ⟨hm.1, fun q ↦ ?_⟩
  cases q with
  | none => exact feasibilityCut_weight_independent hr hx
  | some q' => exact hm.2 q'

end DualPolyhedronAndFarkas

/-! ### 2. Benders optimality cuts, master relaxation, and exactness -/

section MasterRelaxationAndExactness

namespace BiobjectiveMILP

variable {m n l : Type*}

/-- Second-stage recourse value function `v^w(y) = inf {weightedSecondCost w ⬝ᵥ x |
E x ≥ d - D y, x ≥ 0}` for weight `w : ℝ` and first-stage integer vector `y : n → ℕ`. -/
noncomputable def recourseValue [Fintype n] [Fintype l]
    (P : BiobjectiveMILP m n l) (w : ℝ) (y : n → ℕ) : ℝ :=
  sInf ((fun x : l → ℝ ↦ P.weightedSecondCost w ⬝ᵥ x) '' {x | P.IsGePrimalFeasible y x})

/-- Definitional equality for `BiobjectiveMILP.recourseValue`. -/
lemma recourseValue_def [Fintype n] [Fintype l]
    (P : BiobjectiveMILP m n l) (w : ℝ) (y : n → ℕ) :
    P.recourseValue w y = sInf ((fun x : l → ℝ ↦ P.weightedSecondCost w ⬝ᵥ x) ''
      {x | P.IsGePrimalFeasible y x}) := by rfl

/-- Evaluation lemma for `BiobjectiveMILP.recourseValue`. -/
@[simp, grind =] lemma recourseValue_apply [Fintype n] [Fintype l]
    (P : BiobjectiveMILP m n l) (w : ℝ) (y : n → ℕ) :
    P.recourseValue w y = sInf ((fun x : l → ℝ ↦ P.weightedSecondCost w ⬝ᵥ x) ''
      {x | P.IsGePrimalFeasible y x}) := by rfl

end BiobjectiveMILP

variable {m n l : Type*}

/-- Every dual-feasible multiplier `π` at weight `w` defines a valid Benders optimality cut
`y ↦ P.dualSubObj y π` underestimating `P.recourseValue w` on the feasible first-stage set
`{y : n → ℕ | ∃ x, P.IsGePrimalFeasible y x}`. -/
theorem optimalityCut_isBendersCut [Fintype m] [Fintype n] [Fintype l]
    {P : BiobjectiveMILP m n l} {w : ℝ} {π : m → ℝ} (hπ : P.IsDualSubFeasible w π) :
    Optimization.IsBendersCut
      {y : n → ℕ | ∃ x, P.IsGePrimalFeasible y x}
      (P.recourseValue w)
      (fun y ↦ P.dualSubObj y π) := by
  rw [Optimization.isBendersCut_iff]
  rintro y ⟨x₀, hx₀⟩
  rw [P.recourseValue_apply]
  refine le_csInf ⟨P.weightedSecondCost w ⬝ᵥ x₀, x₀, hx₀, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact P.dualSubObj_le_weightedSecondCost_dotProduct hx hπ

/-- Any primal-feasible pair `(y, x)` lifts with `η = P.weightedSecondCost w ⬝ᵥ x` to a
master-feasible pair attaining `P.masterObj w y η = P.weightedTotalObj w y x` under any family of
dual-feasible optimality cuts and dual-recession feasibility cuts. -/
theorem master_feasible_of_primal_feasible [Fintype m] [Fintype n] [Fintype l]
    {ιP ιQ : Type*} {P : BiobjectiveMILP m n l} {w : ℝ}
    {πCut : ιP → m → ℝ} {rCut : ιQ → m → ℝ} {y : n → ℕ} {x : l → ℝ}
    (hπ : ∀ p, P.IsDualSubFeasible w (πCut p))
    (hr : ∀ q, P.IsDualRecessionRay (rCut q))
    (hx : P.IsGePrimalFeasible y x) :
    P.IsMasterFeasible πCut rCut y (P.weightedSecondCost w ⬝ᵥ x) ∧
      P.masterObj w y (P.weightedSecondCost w ⬝ᵥ x) = P.weightedTotalObj w y x := by
  rw [P.isMasterFeasible_iff]
  refine ⟨⟨fun p ↦ ?_, fun q ↦ P.dualRecessionRay_dotProduct_nonpos hx (hr q)⟩, ?_⟩
  · rw [← P.dualSubObj_apply]
    exact P.dualSubObj_le_weightedSecondCost_dotProduct hx (hπ p)
  · rw [P.masterObj_apply, P.weightedTotalObj_apply]

/-- Under valid dual-feasible optimality cuts and dual-recession feasibility cuts, the Benders
master lower bound underestimates `P.weightedTotalObj w y x` for every primal-feasible `(y, x)`.
-/
theorem master_lowerBound_le_weightedTotalObj [Fintype m] [Fintype n] [Fintype l]
    {ιP ιQ : Type*} {P : BiobjectiveMILP m n l} {w : ℝ}
    {πCut : ιP → m → ℝ} {rCut : ιQ → m → ℝ} {y : n → ℕ} {x : l → ℝ}
    (hπ : ∀ p, P.IsDualSubFeasible w (πCut p))
    (hr : ∀ q, P.IsDualRecessionRay (rCut q))
    (hBdd : BddBelow {z | ∃ y' η, P.IsMasterFeasible πCut rCut y' η ∧
      z = P.masterObj w y' η})
    (hx : P.IsGePrimalFeasible y x) :
    Optimization.bendersMasterLowerBound
      {y' : n → ℕ | ∀ q, (P.d - P.D *ᵥ natToReal y') ⬝ᵥ rCut q ≤ 0}
      (fun y' ↦ P.weightedFirstCost w ⬝ᵥ natToReal y')
      (fun p y' ↦ P.dualSubObj y' (πCut p)) ≤ P.weightedTotalObj w y x := by
  let DomAll : Set (n → ℕ) :=
    {y' : n → ℕ | ∀ q, (P.d - P.D *ᵥ natToReal y') ⬝ᵥ rCut q ≤ 0}
  let c : (n → ℕ) → ℝ := fun y' ↦ P.weightedFirstCost w ⬝ᵥ natToReal y'
  let cuts : ιP → (n → ℕ) → ℝ := fun p y' ↦ P.dualSubObj y' (πCut p)
  have hBdd' : BddBelow {z | ∃ y' η, Optimization.BendersMasterFeasible DomAll cuts y' η ∧
      z = c y' + η} := by
    rcases hBdd with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    rintro z ⟨y', η, hy', rfl⟩
    exact hb ⟨y', η, (P.isMasterFeasible_iff_bendersMasterFeasible πCut rCut y' η).mpr
      (by simpa [DomAll, cuts, P.dualSubObj_apply] using hy'), (P.masterObj_apply w y' η).symm⟩
  by_cases hne : Nonempty ιP
  · rcases hne with ⟨p₀⟩
    let Dom : Set (n → ℕ) := {y' : n → ℕ | ∃ x', P.IsGePrimalFeasible y' x'}
    have hSub : Dom ⊆ DomAll := fun y' ⟨x', hx'⟩ q ↦
      feasibilityCut_weight_independent (hr q) hx'
    have hBddDom : BddBelow {z | ∃ y' η, Optimization.BendersMasterFeasible Dom cuts y' η ∧
        z = c y' + η} := by
      rcases hBdd' with ⟨b, hb⟩
      refine ⟨b, ?_⟩
      rintro z ⟨y', η, ⟨hyDom, hyCuts⟩, rfl⟩
      exact hb ⟨y', η, ⟨hSub hyDom, hyCuts⟩, rfl⟩
    have hCuts : Optimization.IsBendersCutFamily Dom (P.recourseValue w) cuts :=
      fun p ↦ optimalityCut_isBendersCut (hπ p)
    have hTrue := Optimization.bendersMasterLowerBound_le_true_obj hCuts hBddDom ⟨x, hx⟩
    have hMono : Optimization.bendersMasterLowerBound DomAll c cuts ≤
        Optimization.bendersMasterLowerBound Dom c cuts := by
      rw [Optimization.bendersMasterLowerBound_apply, Optimization.bendersMasterLowerBound_apply]
      refine csInf_le_csInf hBdd' ?_ ?_
      · refine ⟨c y + P.weightedSecondCost w ⬝ᵥ x, y, P.weightedSecondCost w ⬝ᵥ x,
          ⟨⟨x, hx⟩, fun p ↦ P.dualSubObj_le_weightedSecondCost_dotProduct hx (hπ p)⟩, rfl⟩
      · rintro z ⟨y', η, ⟨hyDom, hyCuts⟩, rfl⟩
        exact ⟨y', η, ⟨hSub hyDom, hyCuts⟩, rfl⟩
    have hRecLe : P.recourseValue w y ≤ P.weightedSecondCost w ⬝ᵥ x := by
      rw [P.recourseValue_apply]
      refine csInf_le ⟨P.dualSubObj y (πCut p₀), ?_⟩ ⟨x, hx, rfl⟩
      rintro _ ⟨x', hx', rfl⟩
      exact P.dualSubObj_le_weightedSecondCost_dotProduct hx' (hπ p₀)
    have hSum : c y + P.recourseValue w y ≤ P.weightedTotalObj w y x := by
      rw [P.weightedTotalObj_apply]
      exact add_le_add_right hRecLe (c y)
    exact hMono.trans (hTrue.trans hSum)
  · rw [Optimization.bendersMasterLowerBound_apply]
    have hFeas := (master_feasible_of_primal_feasible hπ hr hx).1
    have hObj := (master_feasible_of_primal_feasible hπ hr hx).2
    rw [← hObj, P.masterObj_apply]
    have hFeas' : Optimization.BendersMasterFeasible DomAll cuts y
        (P.weightedSecondCost w ⬝ᵥ x) := by
      simpa [DomAll, cuts, P.dualSubObj_apply] using
        (P.isMasterFeasible_iff_bendersMasterFeasible πCut rCut y
          (P.weightedSecondCost w ⬝ᵥ x)).mp hFeas
    exact csInf_le hBdd' ⟨y, P.weightedSecondCost w ⬝ᵥ x, hFeas', rfl⟩

/-- Subproblem strong duality: if `x*` minimizes `P.weightedSecondCost w ⬝ᵥ x` over the primal
subproblem feasible set `{x | P.IsGePrimalFeasible y* x}`, then there exists an optimal dual
subproblem multiplier `π*` achieving zero duality gap. -/
theorem subproblem_strong_duality [Fintype m] [Fintype n] [Fintype l]
    {P : BiobjectiveMILP m n l} {w : ℝ} {yStar : n → ℕ} {xStar : l → ℝ}
    (hx : P.IsGePrimalFeasible yStar xStar)
    (hMin : IsMinOn (fun x : l → ℝ ↦ P.weightedSecondCost w ⬝ᵥ x)
      {x | P.IsGePrimalFeasible yStar x} xStar) :
    ∃ πStar : m → ℝ, P.IsDualSubOptimal w yStar πStar ∧
      P.dualSubObj yStar πStar = P.weightedSecondCost w ⬝ᵥ xStar := by
  have hxOpt : LinearProgramming.IsIneqPrimalOptimal
      P.E (P.d - P.D *ᵥ natToReal yStar) (P.weightedSecondCost w) xStar := by
    rw [LinearProgramming.isIneqPrimalOptimal_iff]
    refine ⟨(P.isGePrimalFeasible_iff_isIneqPrimalFeasible yStar xStar).mp hx, fun x' hx' ↦ ?_⟩
    exact hMin ((P.isGePrimalFeasible_iff_isIneqPrimalFeasible yStar x').mpr hx')
  obtain ⟨πStar, hπOpt, hEq⟩ :=
    LinearProgramming.exists_isIneqDualOptimal_of_isIneqPrimalOptimal hxOpt
  exact ⟨πStar, (P.isDualSubOptimal_iff_isIneqDualOptimal w yStar πStar).mpr hπOpt,
    by simpa [P.dualSubObj_apply] using hEq⟩

/-- Exactness of the Benders master relaxation on a tight optimality cut: if `(y*, η*)` minimizes
`P.masterObj w` over `P.IsMasterFeasible πCut rCut`, `x*` minimizes the subproblem at `y*`, and
some cut `πCut p` attains zero duality gap at `y*`, then `η* = P.weightedSecondCost w ⬝ᵥ x*` and
`(y*, x*)` globally minimizes `P.weightedTotalObj w` over all primal-feasible `(y, x)`. -/
theorem master_exact_of_optimal_cut [Fintype m] [Fintype n] [Fintype l]
    {ιP ιQ : Type*} {P : BiobjectiveMILP m n l} {w : ℝ}
    {πCut : ιP → m → ℝ} {rCut : ιQ → m → ℝ}
    {yStar : n → ℕ} {ηStar : ℝ} {xStar : l → ℝ}
    (hπ : ∀ p, P.IsDualSubFeasible w (πCut p))
    (hr : ∀ q, P.IsDualRecessionRay (rCut q))
    (hmFeas : P.IsMasterFeasible πCut rCut yStar ηStar)
    (hmMin : IsMinOn (fun q : (n → ℕ) × ℝ ↦ P.masterObj w q.1 q.2)
      {q | P.IsMasterFeasible πCut rCut q.1 q.2} (yStar, ηStar))
    (hxFeas : P.IsGePrimalFeasible yStar xStar)
    (hxMin : IsMinOn (fun x : l → ℝ ↦ P.weightedSecondCost w ⬝ᵥ x)
      {x | P.IsGePrimalFeasible yStar x} xStar)
    (hTight : ∃ p, P.dualSubObj yStar (πCut p) = P.weightedSecondCost w ⬝ᵥ xStar) :
    ηStar = P.weightedSecondCost w ⬝ᵥ xStar ∧
      IsMinOn (fun q : (n → ℕ) × (l → ℝ) ↦ P.weightedTotalObj w q.1 q.2)
        {q | P.IsGePrimalFeasible q.1 q.2} (yStar, xStar) := by
  have hCuts : Optimization.IsBendersCutFamily
      {y : n → ℕ | ∃ x, P.IsGePrimalFeasible y x}
      (P.recourseValue w) (fun p y ↦ P.dualSubObj y (πCut p)) :=
    fun p ↦ optimalityCut_isBendersCut (hπ p)
  have hFeasDom : Optimization.BendersMasterFeasible
      {y : n → ℕ | ∃ x, P.IsGePrimalFeasible y x}
      (fun p y ↦ P.dualSubObj y (πCut p)) yStar ηStar := by
    rw [Optimization.bendersMasterFeasible_iff]
    refine ⟨⟨xStar, hxFeas⟩, fun p ↦ ?_⟩
    rw [P.dualSubObj_apply]
    exact ((P.isMasterFeasible_iff πCut rCut yStar ηStar).mp hmFeas).1 p
  have hMinDom : IsMinOn
      (fun q : (n → ℕ) × ℝ ↦
        Optimization.bendersMasterObj (fun y ↦ P.weightedFirstCost w ⬝ᵥ natToReal y) q.1 q.2)
      (Optimization.bendersMasterFeasibleSet
        {y : n → ℕ | ∃ x, P.IsGePrimalFeasible y x}
        (fun p y ↦ P.dualSubObj y (πCut p)))
      (yStar, ηStar) := by
    rintro ⟨y, η⟩ hMem
    rw [Optimization.mem_bendersMasterFeasibleSet_iff,
      Optimization.bendersMasterFeasible_iff] at hMem
    rcases hMem with ⟨⟨x, hx⟩, hCutsY⟩
    have hmY : (y, η) ∈ {q : (n → ℕ) × ℝ | P.IsMasterFeasible πCut rCut q.1 q.2} := by
      change P.IsMasterFeasible πCut rCut y η
      exact (P.isMasterFeasible_iff πCut rCut y η).mpr
        ⟨fun p ↦ by rw [← P.dualSubObj_apply]; exact hCutsY p,
          fun q ↦ feasibilityCut_weight_independent (hr q) hx⟩
    have hLe := isMinOn_iff.mp hmMin (y, η) hmY
    rw [P.masterObj_apply, P.masterObj_apply] at hLe
    exact hLe
  have hRecStar : P.recourseValue w yStar = P.weightedSecondCost w ⬝ᵥ xStar := by
    rw [P.recourseValue_apply]
    exact Optimization.sInf_eq_value_of_isMinOn hxMin hxFeas
  have hTightDom : ∃ p, P.dualSubObj yStar (πCut p) = P.recourseValue w yStar := by
    rcases hTight with ⟨p, hp⟩
    exact ⟨p, hp.trans hRecStar.symm⟩
  obtain ⟨hη, hMinY⟩ :=
    Optimization.benders_exact_of_tight_cut hCuts hFeasDom hMinDom hTightDom
  refine ⟨hη.trans hRecStar, ?_⟩
  rintro ⟨y, x⟩ hx
  rcases hTight with ⟨p₀, _⟩
  have hRecLe : P.recourseValue w y ≤ P.weightedSecondCost w ⬝ᵥ x := by
    rw [P.recourseValue_apply]
    refine csInf_le ⟨P.dualSubObj y (πCut p₀), ?_⟩ ⟨x, hx, rfl⟩
    rintro _ ⟨x', hx', rfl⟩
    exact P.dualSubObj_le_weightedSecondCost_dotProduct hx' (hπ p₀)
  have hyDom : y ∈ {y' : n → ℕ | ∃ x', P.IsGePrimalFeasible y' x'} := ⟨x, hx⟩
  have hYLe := isMinOn_iff.mp hMinY y hyDom
  change P.weightedTotalObj w yStar xStar ≤ P.weightedTotalObj w y x
  rw [P.weightedTotalObj_apply, P.weightedTotalObj_apply, ← hRecStar]
  exact hYLe.trans (add_le_add_right hRecLe (P.weightedFirstCost w ⬝ᵥ natToReal y))

end MasterRelaxationAndExactness

/-! ### 3. Simplex-basis optimality cut reuse and extreme-point characterization -/

section SimplexBasisCutReuse

variable {m n l : Type*} [Fintype m] [Fintype l] [DecidableEq l]

/-- Convex combination decomposition of the basis dual multiplier and slack vectors at weight `w`:
`B.dualVec (P.weightedSecondCost w) = w • B.dualVec P.c₁ + (1 - w) • B.dualVec P.c₂` and
`P.Eᵀ *ᵥ (w • B.dualVec P.c₁ + (1 - w) • B.dualVec P.c₂) +
(w • B.slackVec P.c₁ + (1 - w) • B.slackVec P.c₂) = P.weightedSecondCost w`. -/
theorem basis_convex_combination_eq (P : BiobjectiveMILP m n l) (B : SimplexBasis P.E) (w : ℝ) :
    B.dualVec (P.weightedSecondCost w) = w • B.dualVec P.c₁ + (1 - w) • B.dualVec P.c₂ ∧
      P.Eᵀ *ᵥ (w • B.dualVec P.c₁ + (1 - w) • B.dualVec P.c₂) +
        (w • B.slackVec P.c₁ + (1 - w) • B.slackVec P.c₂) = P.weightedSecondCost w := by
  have hdual := B.dualVec_weightedSecondCost P w
  have hslack := B.slackVec_weightedSecondCost P w
  have hsys := B.transpose_mulVec_dualVec_add_slackVec (P.weightedSecondCost w)
  rw [hdual, hslack] at hsys
  exact ⟨hdual, hsys⟩

/-- Dual subproblem feasibility of the convex-combination basis multiplier
`w • B.dualVec P.c₁ + (1 - w) • B.dualVec P.c₂` at weight `w` holds if and only if both the
convex-combination dual variables and the convex-combination dual slacks are coordinatewise
nonnegative. -/
theorem isDualSubFeasible_basis_iff (P : BiobjectiveMILP m n l) (B : SimplexBasis P.E) (w : ℝ) :
    P.IsDualSubFeasible w (w • B.dualVec P.c₁ + (1 - w) • B.dualVec P.c₂) ↔
      (∀ i, 0 ≤ w * B.dualVec P.c₁ i + (1 - w) * B.dualVec P.c₂ i) ∧
        (∀ k, 0 ≤ w * B.slackVec P.c₁ k + (1 - w) * B.slackVec P.c₂ k) := by
  rw [P.isDualSubFeasible_iff]
  have hsys := (basis_convex_combination_eq P B w).2
  refine and_congr Iff.rfl (forall_congr' fun k ↦ ?_)
  have hk := congrFun hsys k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
  constructor <;> intro h <;> linarith

/-- Whenever the basis dual multiplier and slack convex combinations are nonnegative at weight `w`,
`w • B.dualVec P.c₁ + (1 - w) • B.dualVec P.c₂` is an extreme point (vertex) of
`dualSubPolyhedron P w`. -/
theorem basis_dualVec_mem_extremePoints (P : BiobjectiveMILP m n l) (B : SimplexBasis P.E) (w : ℝ)
    (hπ : ∀ i, 0 ≤ w * B.dualVec P.c₁ i + (1 - w) * B.dualVec P.c₂ i)
    (hs : ∀ k, 0 ≤ w * B.slackVec P.c₁ k + (1 - w) * B.slackVec P.c₂ k) :
    w • B.dualVec P.c₁ + (1 - w) • B.dualVec P.c₂ ∈
      Set.extremePoints ℝ (dualSubPolyhedron P w) := by
  classical
  rw [dualSubPolyhedron_eq_polyhedron, TauCeti.mem_extremePoints_polyhedron_iff]
  have hFeas : w • B.dualVec P.c₁ + (1 - w) • B.dualVec P.c₂ ∈
      TauCeti.polyhedron (dualSubFunctional P) (dualSubRhs P w) := by
    rw [← dualSubPolyhedron_eq_polyhedron, mem_dualSubPolyhedron_iff]
    exact (isDualSubFeasible_basis_iff P B w).mpr ⟨hπ, hs⟩
  refine ⟨hFeas, fun v hv ↦ ?_⟩
  let π : m → ℝ := w • B.dualVec P.c₁ + (1 - w) • B.dualVec P.c₂
  let s : l → ℝ := w • B.slackVec P.c₁ + (1 - w) • B.slackVec P.c₂
  have hπEq : π = B.dualVec (P.weightedSecondCost w) :=
    (basis_convex_combination_eq P B w).1.symm
  have hsEq : s = B.slackVec (P.weightedSecondCost w) :=
    (B.slackVec_weightedSecondCost P w).symm
  have hsys : P.Eᵀ *ᵥ π + s = P.weightedSecondCost w :=
    (basis_convex_combination_eq P B w).2
  let u : m ⊕ l → ℝ := Sum.elim v (-(P.Eᵀ *ᵥ v))
  have hu_nonbasic : ∀ idx : m ⊕ l, idx ∉ Set.range B.cols → u idx = 0 := by
    intro idx hidx
    rcases idx with i | k
    · have hπi : π i = 0 := by
        rw [hπEq, B.dualVec_apply]
        exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun hc ↦ absurd ⟨c, hc⟩ hidx
      have hact : Sum.inl i ∈
          TauCeti.activeSet (dualSubFunctional P) (dualSubRhs P w) π := by
        rw [TauCeti.mem_activeSet, dualSubFunctional_apply_inl, dualSubRhs_apply_inl]
        exact hπi
      have hvi := hv (Sum.inl i) hact
      simpa [u] using hvi
    · have hsk : s k = 0 := by
        rw [hsEq, B.slackVec_apply]
        exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun hc ↦ absurd ⟨c, hc⟩ hidx
      have hk := congrFun hsys k
      rw [Pi.add_apply, hsk, add_zero] at hk
      have hact : Sum.inr k ∈
          TauCeti.activeSet (dualSubFunctional P) (dualSubRhs P w) π := by
        rw [TauCeti.mem_activeSet, dualSubFunctional_apply_inr, dualSubRhs_apply_inr, hk]
      have hvk := hv (Sum.inr k) hact
      rw [dualSubFunctional_apply_inr] at hvk
      simpa [u] using hvk
  have hAugZero : augDualMatrix P.E *ᵥ u = 0 := by
    ext k
    simp [augDualMatrix_apply_inl, augDualMatrix_apply_inr, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, u]
  let uBasic : l → ℝ := fun c ↦ u (B.cols c)
  have hBasisZero : basisMatrix P.E B.cols *ᵥ uBasic = 0 := by
    ext k
    have hImg : ∑ c : l, basisMatrix P.E B.cols k c * uBasic c =
        ∑ idx ∈ Finset.univ.image B.cols, augDualMatrix P.E k idx * u idx := by
      rw [Finset.sum_image (fun c₁ _ c₂ _ h ↦ B.injective h)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [basisMatrix_apply]
    have hAll : ∑ idx ∈ Finset.univ.image B.cols, augDualMatrix P.E k idx * u idx =
        ∑ idx : m ⊕ l, augDualMatrix P.E k idx * u idx := by
      refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hNotMem ↦ ?_
      have hNotRange : idx ∉ Set.range B.cols := fun ⟨c, hc⟩ ↦
        hNotMem (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩)
      rw [hu_nonbasic idx hNotRange, mul_zero]
    change (∑ c : l, basisMatrix P.E B.cols k c * uBasic c) = 0
    rw [hImg, hAll]
    exact congrFun hAugZero k
  have huBasicZero : uBasic = 0 := by
    have hMul := congrArg ((basisMatrix P.E B.cols)⁻¹ *ᵥ ·) hBasisZero
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ B.isUnit_det, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hMul
    exact hMul
  ext i
  by_cases hi : Sum.inl i ∈ Set.range B.cols
  · rcases hi with ⟨c, hc⟩
    have huc := congrFun huBasicZero c
    dsimp [uBasic] at huc
    rw [hc] at huc
    simpa [u] using huc
  · simpa [u] using hu_nonbasic (Sum.inl i) hi

/-- Cross-weight validity of reused simplex-basis optimality cuts: whenever the basis dual and
slack convex combinations are nonnegative at a new weight `w'`, the reconstructed multiplier
`w' • B.dualVec P.c₁ + (1 - w') • B.dualVec P.c₂` defines a valid Benders optimality cut for every
primal-feasible `(y, x)` at weight `w'`. -/
theorem basis_reused_optimalityCut_valid [Fintype n]
    (P : BiobjectiveMILP m n l) (B : SimplexBasis P.E) (w' : ℝ)
    (hπ : ∀ i, 0 ≤ w' * B.dualVec P.c₁ i + (1 - w') * B.dualVec P.c₂ i)
    (hs : ∀ k, 0 ≤ w' * B.slackVec P.c₁ k + (1 - w') * B.slackVec P.c₂ k)
    {y : n → ℕ} {x : l → ℝ} (hx : P.IsGePrimalFeasible y x) :
    (P.d - P.D *ᵥ natToReal y) ⬝ᵥ (w' • B.dualVec P.c₁ + (1 - w') • B.dualVec P.c₂) ≤
      P.weightedSecondCost w' ⬝ᵥ x := by
  have hDual : P.IsDualSubFeasible w' (w' • B.dualVec P.c₁ + (1 - w') • B.dualVec P.c₂) :=
    (isDualSubFeasible_basis_iff P B w').mpr ⟨hπ, hs⟩
  rw [← P.dualSubObj_apply]
  exact P.dualSubObj_le_weightedSecondCost_dotProduct hx hDual

/-- Set of scalarization weights `w : ℝ` for which the simplex basis `B` produces a dual-feasible
multiplier vector `B.dualVec (P.weightedSecondCost w)`. -/
noncomputable def basisValidWeights
    (P : BiobjectiveMILP m n l) (B : SimplexBasis P.E) : Set ℝ :=
  {w : ℝ | P.IsDualSubFeasible w (B.dualVec (P.weightedSecondCost w))}

/-- Definitional equality for `basisValidWeights`. -/
lemma basisValidWeights_def (P : BiobjectiveMILP m n l) (B : SimplexBasis P.E) :
    basisValidWeights P B =
      {w : ℝ | P.IsDualSubFeasible w (B.dualVec (P.weightedSecondCost w))} := by rfl

/-- Membership characterization for `basisValidWeights`. -/
@[simp, grind =] lemma mem_basisValidWeights_iff
    (P : BiobjectiveMILP m n l) (B : SimplexBasis P.E) (w : ℝ) :
    w ∈ basisValidWeights P B ↔ P.IsDualSubFeasible w (B.dualVec (P.weightedSecondCost w)) :=
  Iff.rfl

/-- Convexity of the valid weight set `basisValidWeights P B` for any simplex basis `B`. -/
theorem convex_basisValidWeights (P : BiobjectiveMILP m n l) (B : SimplexBasis P.E) :
    Convex ℝ (basisValidWeights P B) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_basisValidWeights_iff, P.isDualSubFeasible_iff] at hw₁ hw₂ ⊢
  simp only [smul_eq_mul]
  have hCost : P.weightedSecondCost (a * w₁ + b * w₂) =
      a • P.weightedSecondCost w₁ + b • P.weightedSecondCost w₂ := by
    ext k
    simp only [P.weightedSecondCost_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : 1 - (a * w₁ + b * w₂) = a * (1 - w₁) + b * (1 - w₂) := by
      linear_combination -hab
    rw [h1]
    ring
  have hDual : B.dualVec (P.weightedSecondCost (a * w₁ + b * w₂)) =
      a • B.dualVec (P.weightedSecondCost w₁) + b • B.dualVec (P.weightedSecondCost w₂) := by
    rw [hCost, B.dualVec_add, B.dualVec_smul, B.dualVec_smul]
  rw [hDual]
  refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i))
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hCost]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : a * (P.Eᵀ *ᵥ B.dualVec (P.weightedSecondCost w₁)) k ≤
        a * P.weightedSecondCost w₁ k := mul_le_mul_of_nonneg_left (hw₁.2 k) ha
    have h2 : b * (P.Eᵀ *ᵥ B.dualVec (P.weightedSecondCost w₂)) k ≤
        b * P.weightedSecondCost w₂ k := mul_le_mul_of_nonneg_left (hw₂.2 k) hb
    linarith

/-- Whenever both endpoint cost vectors `P.c₁` and `P.c₂` yield nonnegative dual and slack
vectors under `B`, every weight `w ∈ Set.Icc 0 1` belongs to `basisValidWeights P B`. -/
theorem Icc_subset_basisValidWeights_of_endpoints
    (P : BiobjectiveMILP m n l) (B : SimplexBasis P.E)
    (hπ₁ : ∀ i, 0 ≤ B.dualVec P.c₁ i) (hπ₂ : ∀ i, 0 ≤ B.dualVec P.c₂ i)
    (hs₁ : ∀ k, 0 ≤ B.slackVec P.c₁ k) (hs₂ : ∀ k, 0 ≤ B.slackVec P.c₂ k) :
    Set.Icc (0 : ℝ) 1 ⊆ basisValidWeights P B := by
  intro w hw
  rw [mem_basisValidWeights_iff, (basis_convex_combination_eq P B w).1,
    isDualSubFeasible_basis_iff]
  have hw0 : 0 ≤ w := hw.1
  have hw1 : 0 ≤ 1 - w := sub_nonneg.mpr hw.2
  exact ⟨fun i ↦ add_nonneg (mul_nonneg hw0 (hπ₁ i)) (mul_nonneg hw1 (hπ₂ i)),
    fun k ↦ add_nonneg (mul_nonneg hw0 (hs₁ k)) (mul_nonneg hw1 (hs₂ k))⟩

end SimplexBasisCutReuse

/-! ### 4. Pareto efficiency, dichotomic search trade-off, and benchmark witnesses -/

section ParetoAndDichotomic

variable {m n l : Type*}

/-- Every feasible minimizer `(y*, x*)` of the weighted-sum objective `P.weightedTotalObj w`
for an interior weight `w ∈ Set.Ioo 0 1` is Pareto efficient for `P.biObj` over the primal
feasible set `{p : (n → ℕ) × (l → ℝ) | P.IsGePrimalFeasible p.1 p.2}`. -/
theorem paretoEfficient_of_weightedTotalObj_min [Fintype n] [Fintype l]
    {P : BiobjectiveMILP m n l} {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    {yStar : n → ℕ} {xStar : l → ℝ}
    (hFeas : P.IsGePrimalFeasible yStar xStar)
    (hMin : IsMinOn (fun p : (n → ℕ) × (l → ℝ) ↦ P.weightedTotalObj w p.1 p.2)
      {p | P.IsGePrimalFeasible p.1 p.2} (yStar, xStar)) :
    Multiobjective.IsEfficient {p : (n → ℕ) × (l → ℝ) | P.IsGePrimalFeasible p.1 p.2}
      (fun p ↦ P.biObj p.1 p.2) (yStar, xStar) := by
  have hwPos : ∀ i : Fin 2, 0 < (![w, 1 - w] : Fin 2 → ℝ) i := by
    intro i; fin_cases i
    · exact hw.1
    · exact sub_pos.mpr hw.2
  have hMin' : IsMinOn
      (Multiobjective.weightedObj ![w, 1 - w]
        (fun p : (n → ℕ) × (l → ℝ) ↦ P.biObj p.1 p.2))
      {p | P.IsGePrimalFeasible p.1 p.2} (yStar, xStar) := by
    rintro ⟨y, x⟩ hp
    change Multiobjective.weightedObj ![w, 1 - w]
        (fun p : (n → ℕ) × (l → ℝ) ↦ P.biObj p.1 p.2) (yStar, xStar) ≤
      Multiobjective.weightedObj ![w, 1 - w]
        (fun p : (n → ℕ) × (l → ℝ) ↦ P.biObj p.1 p.2) (y, x)
    rw [← P.weightedTotalObj_eq_weightedObj_prod, ← P.weightedTotalObj_eq_weightedObj_prod]
    exact isMinOn_iff.mp hMin (y, x) hp
  exact Multiobjective.isEfficient_of_isMinOn_weightedObj hFeas hwPos hMin'

/-- Every feasible minimizer `(y*, x*)` of the weighted-sum objective `P.weightedTotalObj w`
for a closed-interval weight `w ∈ Set.Icc 0 1` is weakly Pareto efficient for `P.biObj` over
`{p : (n → ℕ) × (l → ℝ) | P.IsGePrimalFeasible p.1 p.2}`. -/
theorem weaklyParetoEfficient_of_weightedTotalObj_min [Fintype n] [Fintype l]
    {P : BiobjectiveMILP m n l} {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    {yStar : n → ℕ} {xStar : l → ℝ}
    (hFeas : P.IsGePrimalFeasible yStar xStar)
    (hMin : IsMinOn (fun p : (n → ℕ) × (l → ℝ) ↦ P.weightedTotalObj w p.1 p.2)
      {p | P.IsGePrimalFeasible p.1 p.2} (yStar, xStar)) :
    Multiobjective.IsWeaklyEfficient {p : (n → ℕ) × (l → ℝ) | P.IsGePrimalFeasible p.1 p.2}
      (fun p ↦ P.biObj p.1 p.2) (yStar, xStar) := by
  have hwNonneg : ∀ i : Fin 2, 0 ≤ (![w, 1 - w] : Fin 2 → ℝ) i := by
    intro i; fin_cases i
    · exact hw.1
    · exact sub_nonneg.mpr hw.2
  have hwPos : ∃ i₀ : Fin 2, 0 < (![w, 1 - w] : Fin 2 → ℝ) i₀ := by
    rcases lt_or_ge 0 w with hw0 | hw0
    · exact ⟨0, hw0⟩
    · refine ⟨1, ?_⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
  have hMin' : IsMinOn
      (Multiobjective.weightedObj ![w, 1 - w]
        (fun p : (n → ℕ) × (l → ℝ) ↦ P.biObj p.1 p.2))
      {p | P.IsGePrimalFeasible p.1 p.2} (yStar, xStar) := by
    rintro ⟨y, x⟩ hp
    change Multiobjective.weightedObj ![w, 1 - w]
        (fun p : (n → ℕ) × (l → ℝ) ↦ P.biObj p.1 p.2) (yStar, xStar) ≤
      Multiobjective.weightedObj ![w, 1 - w]
        (fun p : (n → ℕ) × (l → ℝ) ↦ P.biObj p.1 p.2) (y, x)
    rw [← P.weightedTotalObj_eq_weightedObj_prod, ← P.weightedTotalObj_eq_weightedObj_prod]
    exact isMinOn_iff.mp hMin (y, x) hp
  exact Multiobjective.isWeaklyEfficient_of_isMinOn_weightedObj hFeas hwNonneg hwPos hMin'

/-- Aneja--Nair dichotomic search trade-off theorem: given two strictly ordered trade-off solutions
`(y₁, x₁)` and `(y₂, x₂)` with `P.obj₁ y₁ x₁ < P.obj₁ y₂ x₂` and `P.obj₂ y₂ x₂ < P.obj₂ y₁ x₁`,
the dichotomic weight `w* = dichotomicWeight (P.biObj y₁ x₁) (P.biObj y₂ x₂)` lies in
`Set.Ioo 0 1`, equalizes the weighted objective at `(y₁, x₁)` and `(y₂, x₂)`, and guarantees
that any `(y*, x*)` strictly improving the `w*`-weighted objective is dominated by neither
`(y₁, x₁)` nor `(y₂, x₂)` in both objectives. -/
theorem dichotomic_strict_tradeoff [Fintype n] [Fintype l]
    {P : BiobjectiveMILP m n l} {y₁ y₂ yStar : n → ℕ} {x₁ x₂ xStar : l → ℝ}
    (h1 : P.obj₁ y₁ x₁ < P.obj₁ y₂ x₂) (h2 : P.obj₂ y₂ x₂ < P.obj₂ y₁ x₁)
    (hStrict : P.weightedTotalObj (dichotomicWeight (P.biObj y₁ x₁) (P.biObj y₂ x₂))
      yStar xStar <
      P.weightedTotalObj (dichotomicWeight (P.biObj y₁ x₁) (P.biObj y₂ x₂)) y₁ x₁) :
    let wStar := dichotomicWeight (P.biObj y₁ x₁) (P.biObj y₂ x₂)
    wStar ∈ Set.Ioo (0 : ℝ) 1 ∧
      P.weightedTotalObj wStar y₁ x₁ = P.weightedTotalObj wStar y₂ x₂ ∧
      ¬ (P.obj₁ y₁ x₁ ≤ P.obj₁ yStar xStar ∧ P.obj₂ y₁ x₁ ≤ P.obj₂ yStar xStar) ∧
      ¬ (P.obj₁ y₂ x₂ ≤ P.obj₁ yStar xStar ∧ P.obj₂ y₂ x₂ ≤ P.obj₂ yStar xStar) := by
  intro wStar
  have h0' : (P.biObj y₁ x₁) 0 < (P.biObj y₂ x₂) 0 := by
    simpa [BiobjectiveMILP.biObj_def] using h1
  have h1' : (P.biObj y₂ x₂) 1 < (P.biObj y₁ x₁) 1 := by
    simpa [BiobjectiveMILP.biObj_def] using h2
  have hwIoo : wStar ∈ Set.Ioo (0 : ℝ) 1 := dichotomicWeight_mem_Ioo h0' h1'
  have hden : ((P.biObj y₂ x₂) 0 - (P.biObj y₁ x₁) 0) +
      ((P.biObj y₁ x₁) 1 - (P.biObj y₂ x₂) 1) ≠ 0 := by
    linarith
  have hEq : P.weightedTotalObj wStar y₁ x₁ = P.weightedTotalObj wStar y₂ x₂ := by
    rw [P.weightedTotalObj_eq_weightedObj, P.weightedTotalObj_eq_weightedObj]
    exact weightedObj_dichotomicWeight_eq hden
  refine ⟨hwIoo, hEq, ?_, ?_⟩
  · rintro ⟨hle1, hle2⟩
    rw [P.weightedTotalObj_eq_add, P.weightedTotalObj_eq_add] at hStrict
    have ha : wStar * P.obj₁ y₁ x₁ ≤ wStar * P.obj₁ yStar xStar :=
      mul_le_mul_of_nonneg_left hle1 hwIoo.1.le
    have hb : (1 - wStar) * P.obj₂ y₁ x₁ ≤ (1 - wStar) * P.obj₂ yStar xStar :=
      mul_le_mul_of_nonneg_left hle2 (sub_nonneg.mpr hwIoo.2.le)
    linarith
  · rintro ⟨hle1, hle2⟩
    have hStrict2 : P.weightedTotalObj wStar yStar xStar < P.weightedTotalObj wStar y₂ x₂ :=
      hEq ▸ hStrict
    rw [P.weightedTotalObj_eq_add, P.weightedTotalObj_eq_add] at hStrict2
    have ha : wStar * P.obj₁ y₂ x₂ ≤ wStar * P.obj₁ yStar xStar :=
      mul_le_mul_of_nonneg_left hle1 hwIoo.1.le
    have hb : (1 - wStar) * P.obj₂ y₂ x₂ ≤ (1 - wStar) * P.obj₂ yStar xStar :=
      mul_le_mul_of_nonneg_left hle2 (sub_nonneg.mpr hwIoo.2.le)
    linarith

end ParetoAndDichotomic

section BenchmarkCutReuse

private lemma benchmarkMixedBasis_basicValues (rhs : Fin 2 → ℝ) :
    benchmarkMixedBasis.basicValues rhs 0 = rhs 0 / 2 ∧
      benchmarkMixedBasis.basicValues rhs 1 = rhs 1 - rhs 0 / 2 := by
  have hmul := benchmarkMixedBasis.mulVec_basicValues rhs
  have h0 : (basisMatrix benchmarkMILP.E benchmarkMixedBasis.cols *ᵥ
      benchmarkMixedBasis.basicValues rhs) 0 = rhs 0 := congrFun hmul 0
  have h1 : (basisMatrix benchmarkMILP.E benchmarkMixedBasis.cols *ᵥ
      benchmarkMixedBasis.basicValues rhs) 1 = rhs 1 := congrFun hmul 1
  have hb00 : basisMatrix benchmarkMILP.E benchmarkMixedBasis.cols 0 0 = 2 := by
    rw [basisMatrix_apply, augDualMatrix_def]; rfl
  have hb01 : basisMatrix benchmarkMILP.E benchmarkMixedBasis.cols 0 1 = 0 := by
    rw [basisMatrix_apply, augDualMatrix_def]; rfl
  have hb10 : basisMatrix benchmarkMILP.E benchmarkMixedBasis.cols 1 0 = 1 := by
    rw [basisMatrix_apply, augDualMatrix_def]; rfl
  have hb11 : basisMatrix benchmarkMILP.E benchmarkMixedBasis.cols 1 1 = 1 := by
    rw [basisMatrix_apply, augDualMatrix_def]; rfl
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb00, hb01] at h0
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb10, hb11] at h1
  constructor <;> linarith

private lemma benchmarkMixedBasis_dualVec (rhs : Fin 2 → ℝ) :
    benchmarkMixedBasis.dualVec rhs = ![rhs 0 / 2, 0] := by
  obtain ⟨hv0, _⟩ := benchmarkMixedBasis_basicValues rhs
  ext i
  rw [SimplexBasis.dualVec_apply, Fin.sum_univ_two]
  rcases i with ⟨_ | _ | i, hi⟩
  · have hc0 : benchmarkMixedBasis.cols 0 = Sum.inl ⟨0, hi⟩ := by rfl
    have hc1 : benchmarkMixedBasis.cols 1 ≠ Sum.inl ⟨0, hi⟩ := by decide +revert
    rw [ite_eq_left hc0, ite_eq_right hc1, add_zero, hv0]
    rfl
  · have hc0 : benchmarkMixedBasis.cols 0 ≠ Sum.inl ⟨1, hi⟩ := by decide +revert
    have hc1 : benchmarkMixedBasis.cols 1 ≠ Sum.inl ⟨1, hi⟩ := by decide +revert
    rw [ite_eq_right hc0, ite_eq_right hc1, add_zero]
    rfl
  · omega

private lemma benchmarkMixedBasis_slackVec (rhs : Fin 2 → ℝ) :
    benchmarkMixedBasis.slackVec rhs = ![0, rhs 1 - rhs 0 / 2] := by
  obtain ⟨_, hv1⟩ := benchmarkMixedBasis_basicValues rhs
  ext k
  rw [SimplexBasis.slackVec_apply, Fin.sum_univ_two]
  rcases k with ⟨_ | _ | k, hk⟩
  · have hc0 : benchmarkMixedBasis.cols 0 ≠ Sum.inr ⟨0, hk⟩ := by decide +revert
    have hc1 : benchmarkMixedBasis.cols 1 ≠ Sum.inr ⟨0, hk⟩ := by decide +revert
    rw [ite_eq_right hc0, ite_eq_right hc1, add_zero]
    rfl
  · have hc0 : benchmarkMixedBasis.cols 0 ≠ Sum.inr ⟨1, hk⟩ := by decide +revert
    have hc1 : benchmarkMixedBasis.cols 1 = Sum.inr ⟨1, hk⟩ := by rfl
    rw [ite_eq_right hc0, ite_eq_left hc1, zero_add, hv1]
    rfl
  · omega

/-- Positive non-vacuity and cut-reuse witness on `benchmarkMILP` and `benchmarkMixedBasis`:
`benchmarkMixedBasis` is valid across the entire weight interval `Set.Icc 0 1` (including `1 / 2`),
generates extreme-point dual multipliers in `dualSubPolyhedron benchmarkMILP w` for every
`w ∈ Set.Icc 0 1`, reconstructs `![1, 0]` at `w = 1 / 2`, and strictly raises the Benders master
lower bound at `w = 1 / 2` from `0` to `4` when added to the zero dual cut. -/
theorem benchmarkMixedBasis_cut_reuse_witness :
    let Dom : Set (Fin 2 → ℕ) := Set.univ
    let c : (Fin 2 → ℕ) → ℝ := fun y ↦ benchmarkMILP.weightedFirstCost (1 / 2) ⬝ᵥ natToReal y
    let πB : Fin 2 → ℝ :=
      benchmarkMixedBasis.dualVec (benchmarkMILP.weightedSecondCost (1 / 2))
    let cuts₀ : Fin 1 → (Fin 2 → ℕ) → ℝ :=
      fun _ y ↦ benchmarkMILP.dualSubObj y (0 : Fin 2 → ℝ)
    let cuts₁ : Option (Fin 1) → (Fin 2 → ℕ) → ℝ :=
      Option.elim' (fun y ↦ benchmarkMILP.dualSubObj y πB) cuts₀
    (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      Set.Icc (0 : ℝ) 1 ⊆ basisValidWeights benchmarkMILP benchmarkMixedBasis ∧
      (∀ w ∈ Set.Icc (0 : ℝ) 1,
        benchmarkMixedBasis.dualVec (benchmarkMILP.weightedSecondCost w) ∈
          Set.extremePoints ℝ (dualSubPolyhedron benchmarkMILP w)) ∧
      πB = ![1, 0] ∧
      Optimization.IsBendersCutFamily
        {y | ∃ x, benchmarkMILP.IsGePrimalFeasible y x}
        (benchmarkMILP.recourseValue (1 / 2)) cuts₀ ∧
      Optimization.IsBendersCutFamily
        {y | ∃ x, benchmarkMILP.IsGePrimalFeasible y x}
        (benchmarkMILP.recourseValue (1 / 2)) cuts₁ ∧
      Optimization.bendersMasterLowerBound Dom c cuts₀ <
        Optimization.bendersMasterLowerBound Dom c cuts₁ := by
  intro Dom c πB cuts₀ cuts₁
  have hc₁ : benchmarkMILP.c₁ = ![3, 2] := by rfl
  have hc₂ : benchmarkMILP.c₂ = ![1, 4] := by rfl
  have hf₁ : benchmarkMILP.f₁ = ![2, 1] := by rfl
  have hf₂ : benchmarkMILP.f₂ = ![1, 3] := by rfl
  have hD : benchmarkMILP.D = Matrix.of ![![1, 0], ![0, 1]] := by rfl
  have hd : benchmarkMILP.d = ![4, 5] := by rfl
  have hπ₁ : ∀ i, 0 ≤ benchmarkMixedBasis.dualVec benchmarkMILP.c₁ i := by
    rw [benchmarkMixedBasis_dualVec, hc₁]
    intro i; fin_cases i <;> norm_num
  have hπ₂ : ∀ i, 0 ≤ benchmarkMixedBasis.dualVec benchmarkMILP.c₂ i := by
    rw [benchmarkMixedBasis_dualVec, hc₂]
    intro i; fin_cases i <;> norm_num
  have hs₁ : ∀ k, 0 ≤ benchmarkMixedBasis.slackVec benchmarkMILP.c₁ k := by
    rw [benchmarkMixedBasis_slackVec, hc₁]
    intro k; fin_cases k <;> norm_num
  have hs₂ : ∀ k, 0 ≤ benchmarkMixedBasis.slackVec benchmarkMILP.c₂ k := by
    rw [benchmarkMixedBasis_slackVec, hc₂]
    intro k; fin_cases k <;> norm_num
  have hSub : Set.Icc (0 : ℝ) 1 ⊆ basisValidWeights benchmarkMILP benchmarkMixedBasis :=
    Icc_subset_basisValidWeights_of_endpoints benchmarkMILP benchmarkMixedBasis hπ₁ hπ₂ hs₁ hs₂
  have hwHalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hExt : ∀ w ∈ Set.Icc (0 : ℝ) 1,
      benchmarkMixedBasis.dualVec (benchmarkMILP.weightedSecondCost w) ∈
        Set.extremePoints ℝ (dualSubPolyhedron benchmarkMILP w) := by
    intro w hw
    rw [(basis_convex_combination_eq benchmarkMILP benchmarkMixedBasis w).1]
    exact basis_dualVec_mem_extremePoints benchmarkMILP benchmarkMixedBasis w
      (fun i ↦ add_nonneg (mul_nonneg hw.1 (hπ₁ i)) (mul_nonneg (sub_nonneg.mpr hw.2) (hπ₂ i)))
      (fun k ↦ add_nonneg (mul_nonneg hw.1 (hs₁ k)) (mul_nonneg (sub_nonneg.mpr hw.2) (hs₂ k)))
  have hπB : πB = ![1, 0] := by
    dsimp only [πB]
    rw [benchmarkMixedBasis_dualVec]
    ext i; fin_cases i <;> dsimp only
    · simp [hc₁, hc₂]
      norm_num
    · rfl
  have hZeroFeas : benchmarkMILP.IsDualSubFeasible (1 / 2) (0 : Fin 2 → ℝ) :=
    (mem_dualSubPolyhedron_iff benchmarkMILP (1 / 2) 0).mp
      (zero_mem_dualSubPolyhedron benchmarkMILP_isStandardNonneg hwHalf)
  have hπBFeas : benchmarkMILP.IsDualSubFeasible (1 / 2) πB :=
    (mem_basisValidWeights_iff benchmarkMILP benchmarkMixedBasis (1 / 2)).mp (hSub hwHalf)
  have hCuts₀ : Optimization.IsBendersCutFamily
      {y | ∃ x, benchmarkMILP.IsGePrimalFeasible y x}
      (benchmarkMILP.recourseValue (1 / 2)) cuts₀ :=
    fun _ ↦ optimalityCut_isBendersCut hZeroFeas
  have hCuts₁ : Optimization.IsBendersCutFamily
      {y | ∃ x, benchmarkMILP.IsGePrimalFeasible y x}
      (benchmarkMILP.recourseValue (1 / 2)) cuts₁ := by
    intro q
    cases q with
    | none => exact optimalityCut_isBendersCut hπBFeas
    | some _ => exact optimalityCut_isBendersCut hZeroFeas
  have hc0 : benchmarkMILP.weightedFirstCost (1 / 2) 0 = 3 / 2 := by
    simp [hf₁, hf₂]; norm_num
  have hc1 : benchmarkMILP.weightedFirstCost (1 / 2) 1 = 2 := by
    simp [hf₁, hf₂]; norm_num
  have hcy : ∀ y : Fin 2 → ℕ, c y = (3 / 2 : ℝ) * (y 0 : ℝ) + 2 * (y 1 : ℝ) := by
    intro y
    simp only [c, dotProduct, Fin.sum_univ_two, hc0, hc1, natToReal_apply]
  have hcNonneg : ∀ y : Fin 2 → ℕ, 0 ≤ c y := by
    intro y
    rw [hcy]
    positivity
  have hLB₀ : Optimization.bendersMasterLowerBound Dom c cuts₀ = 0 := by
    rw [Optimization.bendersMasterLowerBound_apply]
    have hFeas0 : Optimization.BendersMasterFeasible Dom cuts₀ 0 0 := by
      rw [Optimization.bendersMasterFeasible_iff]
      refine ⟨Set.mem_univ 0, fun _ ↦ ?_⟩
      simp [cuts₀]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨0, 0, hFeas0, ?_⟩
      · rintro z ⟨y, η, hy, rfl⟩
        rw [Optimization.bendersMasterFeasible_iff] at hy
        have hη : 0 ≤ η := by simpa [cuts₀] using hy.2 0
        linarith [hcNonneg y]
      · simp [c]
    · refine le_csInf ⟨0, 0, 0, hFeas0, by simp [c]⟩ ?_
      rintro z ⟨y, η, hy, rfl⟩
      rw [Optimization.bendersMasterFeasible_iff] at hy
      have hη : 0 ≤ η := by simpa [cuts₀] using hy.2 0
      linarith [hcNonneg y]
  have hCutB : ∀ y : Fin 2 → ℕ, benchmarkMILP.dualSubObj y πB = 4 - (y 0 : ℝ) := by
    intro y
    rw [benchmarkMILP.dualSubObj_apply, hπB]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.sub_apply, hd, hD,
      natToReal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hLB₁ : Optimization.bendersMasterLowerBound Dom c cuts₁ = 4 := by
    rw [Optimization.bendersMasterLowerBound_apply]
    have hFeas0 : Optimization.BendersMasterFeasible Dom cuts₁ 0 4 := by
      rw [Optimization.bendersMasterFeasible_iff]
      refine ⟨Set.mem_univ 0, fun q ↦ ?_⟩
      cases q with
      | none =>
        change benchmarkMILP.dualSubObj 0 πB ≤ 4
        rw [hCutB]
        simp
      | some _ =>
        simp [cuts₁, cuts₀]
    have hLower : ∀ z ∈ {z | ∃ y η, Optimization.BendersMasterFeasible Dom cuts₁ y η ∧
        z = c y + η}, (4 : ℝ) ≤ z := by
      rintro z ⟨y, η, hy, rfl⟩
      rw [Optimization.bendersMasterFeasible_iff] at hy
      have h0 : 0 ≤ η := by
        simpa [cuts₁, cuts₀] using hy.2 (some 0)
      have hB : 4 - (y 0 : ℝ) ≤ η := by
        have hnone := hy.2 none
        change benchmarkMILP.dualSubObj y πB ≤ η at hnone
        rwa [hCutB] at hnone
      have hy0 : (0 : ℝ) ≤ (y 0 : ℝ) := Nat.cast_nonneg _
      have hy1 : (0 : ℝ) ≤ (y 1 : ℝ) := Nat.cast_nonneg _
      rw [hcy y]
      linarith
    refine le_antisymm ?_ (le_csInf ⟨4, 0, 4, hFeas0, by simp [c]⟩ hLower)
    exact csInf_le ⟨4, hLower⟩ ⟨0, 4, hFeas0, by simp [c]⟩
  refine ⟨hwHalf, hSub, hExt, hπB, hCuts₀, hCuts₁, ?_⟩
  linarith

end BenchmarkCutReuse

end Papers.arxiv_2610_04070
