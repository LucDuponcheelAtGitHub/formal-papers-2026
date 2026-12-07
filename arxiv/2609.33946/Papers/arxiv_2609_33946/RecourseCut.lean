module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Ranjan Pathy and Hamed Rahimian,
   "An Intersection Cutting Plane Algorithm for Chance-Constrained Programs with Finite Support",
   arXiv:2609.33946 (v1), https://arxiv.org/abs/2609.33946. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33946.ModularCut
public import Papers.arxiv_2609_33946.SubmodularCut

import PaperLib.Optimization.IntegerProgramming.Basic
import PaperLib.Optimization.LinearProgramming.UnrestrictedDual

/-!
# Recourse Intersection Cuts, Farkas Well-Posedness, and Shifted Submodular Cuts

Formalizes Section 5 of Soumya Ranjan Pathy and Hamed Rahimian, *An Intersection Cutting Plane
Algorithm for Chance-Constrained Programs with Finite Support* (`arXiv:2609.33946v1`), covering:

- **Dual cones and recourse sets**: `dualCone`, `mem_dualCone_recessionCone_recourse_deterministic`,
  `recourseChanceSet` ($G'$), `recourseVal` ($u^\omega(\alpha)$ in Eq. (17)), and
  `recourseSliceSet` ($F'(\alpha)$).
- **Single-scenario LP well-posedness**: finite matrix presentation of
  any `TauCeti.IsConvexPolyhedron Xbar`, dual feasibility via homogeneous Farkas duality
  (`Matrix.farkas_homogeneous`), and simultaneous primal/dual attainment via unrestricted-variable
  LP strong duality
  (`LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible`) in
  `recourseVal_feasible_bddBelow_attained` and `recourseVal_le_dotProduct`.
- **Slice containment and intersection cut transfer**:
  `recourseChanceSet_subset_iInter_recourseSliceSet`,
  `convexHull_recourseChanceSet_subset_iInter`, `valid_recourseChanceSet_of_slice`, and
  `recourseModularIntersectionCut_valid_and_violated`.
- **Discrepancy 4 counterexample and shifted-value repair**:
  `exists_recourseVal_neg_and_not_submodular_fin_two` showing that `recourseVal` can be negative
  even with `Xbar = ℝ_+^2` and `α ∈ C*`, causing Eq. (18) to violate
  `y ≥ 0` in Eq. (8) and `submodularReqFn (recourseVal ...)` to fail
  submodularity; followed by the constant-shifted repair `shiftedRecourseVal` and valid
  `recourseShiftedSubmodularIntersectionCut_valid_and_violated`.

## Main declarations (in `namespace Papers.arxiv_2609_33946`)

- `dualCone`, `mem_dualCone_recessionCone_recourse_deterministic`, `recourseChanceSet`,
  `recourseVal`, `recourseSliceSet`.
- `recourseVal_feasible_bddBelow_attained`, `recourseVal_le_dotProduct`,
  `recourseChanceSet_subset_iInter_recourseSliceSet`,
  `convexHull_recourseChanceSet_subset_iInter`, `valid_recourseChanceSet_of_slice`,
  `recourseModularIntersectionCut_valid_and_violated`.
- `exists_recourseVal_neg_and_not_submodular_fin_two`, `shiftedRecourseVal`,
  `shiftedRecourseVal_nonneg`, `isSubmodular_submodularReqFn_shiftedRecourseVal`,
  `recourseChanceSet_mem_mixingKnapsackSet_shifted`,
  `recourseShiftedSubmodularIntersectionCut_valid_and_violated`.

## Formalization Notes

Documents and resolves one discrepancy in `main_R0.tex` (`arXiv:2609.33946v1`):
- Section 5 (Eq. (18), lines 704–716) maps
  $(y, \beta) := (\alpha^\top x, \beta)$ and $h^\omega := u^\omega(\alpha)$ directly to
  Eq. (8) (`y ≥ 0`) and the submodular cut machinery (`0 ≤ h` for
  `isSubmodular_submodularReqFn`), which fails when $u^\omega(\alpha) < 0$
  (`exists_recourseVal_neg_and_not_submodular_fin_two`). Subtracting `uMin = min_ω u^ω(α)` restores
  both `0 ≤ h̃` and `0 ≤ ỹ` (`recourseChanceSet_mem_mixingKnapsackSet_shifted`) and yields valid
  shifted submodular intersection cuts.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2609_33946

open Optimization.Combinatorial

/-! ### Section 5: Dual Cones, Recourse Mixing Sets, and LP Well-Posedness -/

section RecourseLP

variable {m n d : Type*}

/-- Dual cone `C* = {α : n → ℝ | ∀ r ∈ C, 0 ≤ α ⬝ᵥ r}` of a subset `C ⊆ ℝ^n`. -/
def dualCone [Fintype n] (C : Set (n → ℝ)) : PointedCone ℝ (n → ℝ) where
  carrier := {α | ∀ r ∈ C, 0 ≤ α ⬝ᵥ r}
  zero_mem' := fun _ _ ↦ by simp
  add_mem' := fun {α β} hα hβ r hr ↦ by
    rw [add_dotProduct]
    exact add_nonneg (hα r hr) (hβ r hr)
  smul_mem' := fun c α hα r hr ↦ by
    change 0 ≤ ((c : ℝ) • α) ⬝ᵥ r
    rw [smul_dotProduct, smul_eq_mul]
    exact mul_nonneg c.2 (hα r hr)

lemma dualCone_def [Fintype n] (C : Set (n → ℝ)) :
    (dualCone C : Set (n → ℝ)) = {α | ∀ r ∈ C, 0 ≤ α ⬝ᵥ r} := by
  rw [dualCone]; rfl

@[simp, grind =]
lemma mem_dualCone_iff [Fintype n] {C : Set (n → ℝ)} {α : n → ℝ} :
    α ∈ dualCone C ↔ ∀ r ∈ C, 0 ≤ α ⬝ᵥ r := by
  change α ∈ (dualCone C : Set (n → ℝ)) ↔ _
  rw [dualCone_def]; rfl

/-- Explicit deterministic-matrix dual-cone characterization (`main_R0.tex`, line 648):
`α ∈ dualCone (Set.recessionCone ℝ (recourseScenarioSet T W rhs))` iff `Tᵀ *ᵥ σ = α` for some
`σ ≥ 0` with `σ ᵥ* W ≤ 0`. -/
theorem mem_dualCone_recessionCone_recourse_deterministic [Fintype m] [Fintype n] [Fintype d]
    {T : Matrix m n ℝ} {W : Matrix m d ℝ} {rhs : m → ℝ}
    (hne : (recourseScenarioSet T W rhs).Nonempty) (α : n → ℝ) :
    α ∈ dualCone (Set.recessionCone ℝ (recourseScenarioSet T W rhs) : Set (n → ℝ)) ↔
      ∃ σ : m → ℝ, 0 ≤ σ ∧ σ ᵥ* W ≤ 0 ∧ Tᵀ *ᵥ σ = α :=
  mem_dualCone_recessionCone_recourseScenarioSet_iff hne α

/-- Recourse chance-constrained feasible set `G'` over outer polyhedral relaxation `Xbar`. -/
def recourseChanceSet {Ω : Type*} [Fintype Ω] (Xbar : Set (n → ℝ)) (P : Ω → Set (n → ℝ))
    (p : Ω → ℝ) (ε : ℝ) : Set ((n → ℝ) × (Ω → ℝ)) :=
  {q | IsDetEquivFeasible Xbar P p ε q.1 q.2}

lemma recourseChanceSet_def {Ω : Type*} [Fintype Ω] (Xbar : Set (n → ℝ)) (P : Ω → Set (n → ℝ))
    (p : Ω → ℝ) (ε : ℝ) :
    recourseChanceSet Xbar P p ε = {q | IsDetEquivFeasible Xbar P p ε q.1 q.2} := by
  rw [recourseChanceSet]

@[simp, grind =]
lemma mem_recourseChanceSet_iff {Ω : Type*} [Fintype Ω] {Xbar : Set (n → ℝ)}
    {P : Ω → Set (n → ℝ)} {p : Ω → ℝ} {ε : ℝ} {x : n → ℝ} {β : Ω → ℝ} :
    (x, β) ∈ recourseChanceSet Xbar P p ε ↔ IsDetEquivFeasible Xbar P p ε x β := by
  rw [recourseChanceSet_def]; rfl

/-- Single-scenario recourse projection LP optimal value `u^ω(α) = inf {α ⬝ᵥ x | x ∈ P_ω ∩ Xbar}`
from Eq. (17). -/
noncomputable def recourseVal [Fintype n] [Fintype d] (T : Matrix m n ℝ) (W : Matrix m d ℝ)
    (rhs : m → ℝ) (Xbar : Set (n → ℝ)) (α : n → ℝ) : ℝ :=
  sInf ((α ⬝ᵥ ·) '' (recourseScenarioSet T W rhs ∩ Xbar))

lemma recourseVal_def [Fintype n] [Fintype d] (T : Matrix m n ℝ) (W : Matrix m d ℝ)
    (rhs : m → ℝ) (Xbar : Set (n → ℝ)) (α : n → ℝ) :
    recourseVal T W rhs Xbar α =
      sInf ((α ⬝ᵥ ·) '' (recourseScenarioSet T W rhs ∩ Xbar)) := by
  rw [recourseVal]

/-- Single-direction relaxation set `F'(α)` from Section 5 (`main_R0.tex`, line 694). -/
def recourseSliceSet {Ω : Type*} [Fintype Ω] [Fintype n] [Fintype d]
    (Xbar : Set (n → ℝ)) (T : Ω → Matrix m n ℝ) (W : Ω → Matrix m d ℝ)
    (rhs : Ω → m → ℝ) (p : Ω → ℝ) (ε : ℝ) (α : n → ℝ) : Set ((n → ℝ) × (Ω → ℝ)) :=
  {q | q.1 ∈ Xbar ∧ (∀ ω, Optimization.IsBinary (q.2 ω)) ∧
    (∀ ω, q.2 ω = 0 → recourseVal (T ω) (W ω) (rhs ω) Xbar α ≤ α ⬝ᵥ q.1) ∧
    ∑ ω, p ω * q.2 ω ≤ ε}

lemma recourseSliceSet_def {Ω : Type*} [Fintype Ω] [Fintype n] [Fintype d]
    (Xbar : Set (n → ℝ)) (T : Ω → Matrix m n ℝ) (W : Ω → Matrix m d ℝ)
    (rhs : Ω → m → ℝ) (p : Ω → ℝ) (ε : ℝ) (α : n → ℝ) :
    recourseSliceSet Xbar T W rhs p ε α =
      {q | q.1 ∈ Xbar ∧ (∀ ω, Optimization.IsBinary (q.2 ω)) ∧
        (∀ ω, q.2 ω = 0 → recourseVal (T ω) (W ω) (rhs ω) Xbar α ≤ α ⬝ᵥ q.1) ∧
        ∑ ω, p ω * q.2 ω ≤ ε} := by
  rw [recourseSliceSet]

@[simp, grind =]
lemma mem_recourseSliceSet_iff {Ω : Type*} [Fintype Ω] [Fintype n] [Fintype d]
    {Xbar : Set (n → ℝ)} {T : Ω → Matrix m n ℝ} {W : Ω → Matrix m d ℝ}
    {rhs : Ω → m → ℝ} {p : Ω → ℝ} {ε : ℝ} {α : n → ℝ} {x : n → ℝ} {β : Ω → ℝ} :
    (x, β) ∈ recourseSliceSet Xbar T W rhs p ε α ↔
      x ∈ Xbar ∧ (∀ ω, Optimization.IsBinary (β ω)) ∧
        (∀ ω, β ω = 0 → recourseVal (T ω) (W ω) (rhs ω) Xbar α ≤ α ⬝ᵥ x) ∧
        ∑ ω, p ω * β ω ≤ ε := by
  rw [recourseSliceSet_def]; rfl

private lemma isConvexPolyhedron_exists_matrix [Fintype n] {Xbar : Set (n → ℝ)}
    (hpoly : TauCeti.IsConvexPolyhedron Xbar) :
    ∃ (k : ℕ) (Abar : Matrix (Fin k) n ℝ) (bbar : Fin k → ℝ),
      Xbar = {x | bbar ≤ Abar *ᵥ x} := by
  classical
  obtain ⟨k, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hpoly
  let Abar : Matrix (Fin k) n ℝ := Matrix.of fun i j ↦ -((g i).contLinear (Pi.single j 1))
  let bbar : Fin k → ℝ := fun i ↦ g i 0
  refine ⟨k, Abar, bbar, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Pi.le_def]
  refine forall_congr' fun i ↦ ?_
  have hlin : g i x = (g i).contLinear x + g i 0 := by
    simpa [vadd_eq_add] using (g i).toAffineMap.map_vadd 0 x
  have hdot : (g i).contLinear x = ∑ j : n, x j * (g i).contLinear (Pi.single j 1) := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hmul : (Abar *ᵥ x) i = -(g i).contLinear x := by
    rw [hdot, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Abar, mul_comm]
  rw [hlin, hmul]
  change (g i).contLinear x + g i 0 ≤ 0 ↔ g i 0 ≤ -(g i).contLinear x
  constructor <;> intro h <;> linarith

/-- **Single-scenario LP well-posedness**: for any convex polyhedral
outer relaxation `Xbar` (`TauCeti.IsConvexPolyhedron Xbar`) with `(P_ω ∩ Xbar).Nonempty` and
`rec(P_ω ∩ Xbar) ⊆ C`, and any `α ∈ dualCone C`, problem (Eq. (17)) is feasible,
bounded below, and attained at an optimal solution `x₀ ∈ P_ω ∩ Xbar`, with `u^ω(α) ≤ α ⬝ᵥ x` valid
for every `x ∈ P_ω ∩ Xbar`. -/
theorem recourseVal_feasible_bddBelow_attained [Finite m] [Fintype n] [Fintype d]
    {T : Matrix m n ℝ} {W : Matrix m d ℝ} {rhs : m → ℝ} {Xbar : Set (n → ℝ)}
    (hpoly : TauCeti.IsConvexPolyhedron Xbar)
    (hne : (recourseScenarioSet T W rhs ∩ Xbar).Nonempty)
    {C : Set (n → ℝ)}
    (hrec : (Set.recessionCone ℝ (recourseScenarioSet T W rhs ∩ Xbar) : Set (n → ℝ)) ⊆ C)
    {α : n → ℝ} (hα : α ∈ dualCone C) :
    (recourseScenarioSet T W rhs ∩ Xbar).Nonempty ∧
      BddBelow ((α ⬝ᵥ ·) '' (recourseScenarioSet T W rhs ∩ Xbar)) ∧
      IsLeast ((α ⬝ᵥ ·) '' (recourseScenarioSet T W rhs ∩ Xbar))
        (recourseVal T W rhs Xbar α) ∧
      (∃ x₀ ∈ recourseScenarioSet T W rhs ∩ Xbar,
        α ⬝ᵥ x₀ = recourseVal T W rhs Xbar α) ∧
      (∀ x ∈ recourseScenarioSet T W rhs ∩ Xbar,
        recourseVal T W rhs Xbar α ≤ α ⬝ᵥ x) := by
  classical
  have := Fintype.ofFinite m
  obtain ⟨k, Abar, bbar, hXbar⟩ := isConvexPolyhedron_exists_matrix hpoly
  let M : Matrix ((m ⊕ d) ⊕ Fin k) (n ⊕ d) ℝ := Matrix.of fun r c ↦
    match r, c with
    | .inl (.inl i), .inl j => T i j
    | .inl (.inl i), .inr l => W i l
    | .inl (.inr l'), .inl _ => 0
    | .inl (.inr l'), .inr l => if l' = l then 1 else 0
    | .inr s, .inl j => Abar s j
    | .inr _, .inr _ => 0
  let rhsM : (m ⊕ d) ⊕ Fin k → ℝ := Sum.elim (Sum.elim rhs 0) bbar
  let cvec : n ⊕ d → ℝ := Sum.elim α 0
  have hM_tw (z : n ⊕ d → ℝ) (i : m) :
      (M *ᵥ z) (.inl (.inl i)) = (T *ᵥ (z ∘ Sum.inl)) i + (W *ᵥ (z ∘ Sum.inr)) i := by
    simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hM_y (z : n ⊕ d → ℝ) (l : d) : (M *ᵥ z) (.inl (.inr l)) = z (.inr l) := by
    simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hM_xbar (z : n ⊕ d → ℝ) (s : Fin k) :
      (M *ᵥ z) (.inr s) = (Abar *ᵥ (z ∘ Sum.inl)) s := by
    simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hc_dot (z : n ⊕ d → ℝ) : cvec ⬝ᵥ z = α ⬝ᵥ (z ∘ Sum.inl) := by
    simp [cvec, dotProduct, Fintype.sum_sum_type]
  have hfeas_iff (x : n → ℝ) (y : d → ℝ) :
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible M rhsM (Sum.elim x y) ↔
        x ∈ Xbar ∧ 0 ≤ y ∧ rhs ≤ T *ᵥ x + W *ᵥ y := by
    rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
    constructor
    · intro hM
      refine ⟨?_, fun l ↦ ?_, fun i ↦ ?_⟩
      · rw [hXbar]; intro s; simpa [rhsM, hM_xbar] using hM (.inr s)
      · simpa [rhsM, hM_y] using hM (.inl (.inr l))
      · simpa [rhsM, hM_tw] using hM (.inl (.inl i))
    · rintro ⟨hxX, hy0, hTW⟩ ((i | l) | s)
      · simpa [rhsM, hM_tw] using hTW i
      · simpa [rhsM, hM_y] using hy0 l
      · rw [hXbar] at hxX; simpa [rhsM, hM_xbar] using hxX s
  have hP_feas : ∃ z : n ⊕ d → ℝ,
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible M rhsM z := by
    obtain ⟨x₀, hx₀P, hx₀X⟩ := hne
    obtain ⟨y₀, hy₀, hTW₀⟩ := mem_recourseScenarioSet_iff.mp hx₀P
    exact ⟨Sum.elim x₀ y₀, (hfeas_iff x₀ y₀).mpr ⟨hx₀X, hy₀, hTW₀⟩⟩
  have hhom : ∀ v : n ⊕ d → ℝ, (-M) *ᵥ v ≤ 0 → (-cvec) ⬝ᵥ v ≤ 0 := by
    intro v hv
    have hv_nonneg : ∀ r, 0 ≤ (M *ᵥ v) r := fun r ↦ by
      have hr := hv r
      rw [Matrix.neg_mulVec, Pi.neg_apply] at hr
      exact neg_nonpos.mp hr
    let vx : n → ℝ := v ∘ Sum.inl
    let vy : d → ℝ := v ∘ Sum.inr
    have hvy0 : 0 ≤ vy := fun l ↦ by
      have hl := hv_nonneg (.inl (.inr l))
      rw [hM_y] at hl
      exact hl
    have hTWv : 0 ≤ T *ᵥ vx + W *ᵥ vy := fun i ↦ by
      have hi := hv_nonneg (.inl (.inl i))
      rw [hM_tw] at hi
      exact hi
    have hAbarv : 0 ≤ Abar *ᵥ vx := fun s ↦ by
      have hs := hv_nonneg (.inr s)
      rw [hM_xbar] at hs
      exact hs
    have hv_rec : vx ∈ Set.recessionCone ℝ (recourseScenarioSet T W rhs ∩ Xbar) := by
      rw [Set.mem_recessionCone]
      rintro x ⟨hxP, hxX⟩ t ht
      obtain ⟨y, hy0, hTW⟩ := mem_recourseScenarioSet_iff.mp hxP
      refine ⟨mem_recourseScenarioSet_iff.mpr
        ⟨y + t • vy, fun l ↦ add_nonneg (hy0 l) (mul_nonneg ht (hvy0 l)), fun i ↦ ?_⟩, ?_⟩
      · have hi1 : rhs i ≤ (T *ᵥ x) i + (W *ᵥ y) i := hTW i
        have hi2 : 0 ≤ (T *ᵥ vx) i + (W *ᵥ vy) i := hTWv i
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith
      · rw [hXbar] at hxX ⊢
        intro s
        have hs1 : bbar s ≤ (Abar *ᵥ x) s := hxX s
        have hs2 : 0 ≤ (Abar *ᵥ vx) s := hAbarv s
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith
    have hdot := hα vx (hrec hv_rec)
    rw [neg_dotProduct, hc_dot]
    exact neg_nonpos.mpr hdot
  obtain ⟨u, hu0, hMu⟩ := ((-M).farkas_homogeneous (-cvec)).mpr hhom
  have hD_feas : ∃ u : (m ⊕ d) ⊕ Fin k → ℝ,
      LinearProgramming.IsUnrestrictedIneqDualFeasible M cvec u := by
    refine ⟨u, ?_, hu0⟩
    rw [Matrix.transpose_neg, Matrix.neg_mulVec] at hMu
    exact neg_inj.mp hMu
  obtain ⟨zopt, -, hzopt, -, -⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible
      hP_feas hD_feas
  let xopt : n → ℝ := zopt ∘ Sum.inl
  let yopt : d → ℝ := zopt ∘ Sum.inr
  have hzopt_eq : zopt = Sum.elim xopt yopt := (Sum.elim_comp_inl_inr zopt).symm
  have hxopt_sub : LinearProgramming.IsUnrestrictedIneqPrimalFeasible M rhsM (Sum.elim xopt yopt) :=
    hzopt_eq ▸ hzopt.isUnrestrictedIneqPrimalFeasible
  obtain ⟨hxoptX, hyopt0, hTWopt⟩ := (hfeas_iff xopt yopt).mp hxopt_sub
  have hxopt_mem : xopt ∈ recourseScenarioSet T W rhs ∩ Xbar :=
    ⟨mem_recourseScenarioSet_iff.mpr ⟨yopt, hyopt0, hTWopt⟩, hxoptX⟩
  have hleast_val : ∀ x ∈ recourseScenarioSet T W rhs ∩ Xbar, α ⬝ᵥ xopt ≤ α ⬝ᵥ x := by
    rintro x ⟨hxP, hxX⟩
    obtain ⟨y, hy0, hTW⟩ := mem_recourseScenarioSet_iff.mp hxP
    have hle := hzopt.le_dotProduct ((hfeas_iff x y).mpr ⟨hxX, hy0, hTW⟩)
    simpa only [hc_dot, xopt, Sum.elim_comp_inl] using hle
  have hleast : IsLeast ((α ⬝ᵥ ·) '' (recourseScenarioSet T W rhs ∩ Xbar)) (α ⬝ᵥ xopt) :=
    ⟨⟨xopt, hxopt_mem, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hleast_val x hx⟩
  have hval_eq : recourseVal T W rhs Xbar α = α ⬝ᵥ xopt := by
    rw [recourseVal_def]
    exact hleast.csInf_eq
  refine ⟨hne, ⟨α ⬝ᵥ xopt, hleast.2⟩, hval_eq.symm ▸ hleast, ⟨xopt, hxopt_mem, hval_eq.symm⟩,
    fun x hx ↦ hval_eq.symm ▸ hleast_val x hx⟩

/-- Validity of `recourseVal T W rhs Xbar α ≤ α ⬝ᵥ x` on `P_ω ∩ Xbar`.
-/
theorem recourseVal_le_dotProduct [Finite m] [Fintype n] [Fintype d]
    {T : Matrix m n ℝ} {W : Matrix m d ℝ} {rhs : m → ℝ} {Xbar : Set (n → ℝ)}
    (hpoly : TauCeti.IsConvexPolyhedron Xbar)
    (hne : (recourseScenarioSet T W rhs ∩ Xbar).Nonempty)
    {C : Set (n → ℝ)}
    (hrec : (Set.recessionCone ℝ (recourseScenarioSet T W rhs ∩ Xbar) : Set (n → ℝ)) ⊆ C)
    {α : n → ℝ} (hα : α ∈ dualCone C) {x : n → ℝ}
    (hx : x ∈ recourseScenarioSet T W rhs ∩ Xbar) :
    recourseVal T W rhs Xbar α ≤ α ⬝ᵥ x :=
  (recourseVal_feasible_bddBelow_attained hpoly hne hrec hα).2.2.2.2 x hx

/-- Single-direction inclusion `recourseChanceSet ⊆ recourseSliceSet` for any `α ∈ dualCone C`. -/
theorem recourseChanceSet_subset_recourseSliceSet {Ω : Type*} [Fintype Ω]
    [Finite m] [Fintype n] [Fintype d]
    {Xbar : Set (n → ℝ)} (hpoly : TauCeti.IsConvexPolyhedron Xbar)
    {T : Ω → Matrix m n ℝ} {W : Ω → Matrix m d ℝ} {rhs : Ω → m → ℝ}
    (hne : ∀ ω, (recourseScenarioSet (T ω) (W ω) (rhs ω) ∩ Xbar).Nonempty)
    {C : Set (n → ℝ)}
    (hrec : ∀ ω, (Set.recessionCone ℝ (recourseScenarioSet (T ω) (W ω) (rhs ω) ∩ Xbar) :
      Set (n → ℝ)) ⊆ C)
    (p : Ω → ℝ) (ε : ℝ) {α : n → ℝ} (hα : α ∈ dualCone C) :
    recourseChanceSet Xbar (fun ω ↦ recourseScenarioSet (T ω) (W ω) (rhs ω)) p ε ⊆
      recourseSliceSet Xbar T W rhs p ε α := by
  rintro ⟨x, β⟩ hq
  rw [mem_recourseChanceSet_iff, isDetEquivFeasible_iff] at hq
  obtain ⟨hxX, hbin, himp, hbudget⟩ := hq
  rw [mem_recourseSliceSet_iff]
  refine ⟨hxX, hbin, fun ω h0 ↦ ?_, hbudget⟩
  exact recourseVal_le_dotProduct hpoly (hne ω) (hrec ω) hα ⟨himp ω h0, hxX⟩

/-- Intersection inclusion `G' ⊆ ⋂_{α ∈ C*} F'(α)` from Section 5 (`main_R0.tex`, line 690). -/
theorem recourseChanceSet_subset_iInter_recourseSliceSet {Ω : Type*} [Fintype Ω]
    [Finite m] [Fintype n] [Fintype d]
    {Xbar : Set (n → ℝ)} (hpoly : TauCeti.IsConvexPolyhedron Xbar)
    {T : Ω → Matrix m n ℝ} {W : Ω → Matrix m d ℝ} {rhs : Ω → m → ℝ}
    (hne : ∀ ω, (recourseScenarioSet (T ω) (W ω) (rhs ω) ∩ Xbar).Nonempty)
    {C : Set (n → ℝ)}
    (hrec : ∀ ω, (Set.recessionCone ℝ (recourseScenarioSet (T ω) (W ω) (rhs ω) ∩ Xbar) :
      Set (n → ℝ)) ⊆ C)
    (p : Ω → ℝ) (ε : ℝ) :
    recourseChanceSet Xbar (fun ω ↦ recourseScenarioSet (T ω) (W ω) (rhs ω)) p ε ⊆
      ⋂ α ∈ (dualCone C : Set (n → ℝ)), recourseSliceSet Xbar T W rhs p ε α := by
  intro q hq
  rw [Set.mem_iInter₂]
  intro α hα
  exact recourseChanceSet_subset_recourseSliceSet hpoly hne hrec p ε hα hq

/-- Convex-hull inclusion `conv(G') ⊆ conv(F'(α))` for every `α ∈ dualCone C`. -/
theorem convexHull_recourseChanceSet_subset_iInter {Ω : Type*} [Fintype Ω]
    [Finite m] [Fintype n] [Fintype d]
    {Xbar : Set (n → ℝ)} (hpoly : TauCeti.IsConvexPolyhedron Xbar)
    {T : Ω → Matrix m n ℝ} {W : Ω → Matrix m d ℝ} {rhs : Ω → m → ℝ}
    (hne : ∀ ω, (recourseScenarioSet (T ω) (W ω) (rhs ω) ∩ Xbar).Nonempty)
    {C : Set (n → ℝ)}
    (hrec : ∀ ω, (Set.recessionCone ℝ (recourseScenarioSet (T ω) (W ω) (rhs ω) ∩ Xbar) :
      Set (n → ℝ)) ⊆ C)
    (p : Ω → ℝ) (ε : ℝ) {α : n → ℝ} (hα : α ∈ dualCone C) :
    convexHull ℝ (recourseChanceSet Xbar (fun ω ↦ recourseScenarioSet (T ω) (W ω) (rhs ω)) p ε) ⊆
      convexHull ℝ (recourseSliceSet Xbar T W rhs p ε α) :=
  convexHull_mono (recourseChanceSet_subset_recourseSliceSet hpoly hne hrec p ε hα)

/-- Valid-inequality transfer for recourse: any linear inequality valid on `recourseSliceSet ... α`
(or its convex hull) remains valid on `convexHull ℝ (recourseChanceSet ...)` (`main_R0.tex`, line
702). -/
theorem valid_recourseChanceSet_of_slice {Ω : Type*} [Fintype Ω]
    [Finite m] [Fintype n] [Fintype d]
    {Xbar : Set (n → ℝ)} (hpoly : TauCeti.IsConvexPolyhedron Xbar)
    {T : Ω → Matrix m n ℝ} {W : Ω → Matrix m d ℝ} {rhs : Ω → m → ℝ}
    (hne : ∀ ω, (recourseScenarioSet (T ω) (W ω) (rhs ω) ∩ Xbar).Nonempty)
    {C : Set (n → ℝ)}
    (hrec : ∀ ω, (Set.recessionCone ℝ (recourseScenarioSet (T ω) (W ω) (rhs ω) ∩ Xbar) :
      Set (n → ℝ)) ⊆ C)
    (p : Ω → ℝ) (ε : ℝ) {α : n → ℝ} (hα : α ∈ dualCone C) {a : n → ℝ} {γ : Ω → ℝ} {c : ℝ}
    (hvalid : ∀ x β, (x, β) ∈ recourseSliceSet Xbar T W rhs p ε α → c ≤ a ⬝ᵥ x + γ ⬝ᵥ β)
    {x : n → ℝ} {β : Ω → ℝ}
    (hmem : (x, β) ∈ convexHull ℝ
      (recourseChanceSet Xbar (fun ω ↦ recourseScenarioSet (T ω) (W ω) (rhs ω)) p ε)) :
    c ≤ a ⬝ᵥ x + γ ⬝ᵥ β := by
  let ℓ : ((n → ℝ) × (Ω → ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ a ⬝ᵥ q.1 + γ ⬝ᵥ q.2
      map_add' := fun q₁ q₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]; ring
      map_smul' := fun r q ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul, RingHom.id_apply]
        ring }
  have hconv : Convex ℝ (ℓ ⁻¹' Set.Ici c) := (convex_Ici c).linear_preimage ℓ
  have hsub : recourseSliceSet Xbar T W rhs p ε α ⊆ ℓ ⁻¹' Set.Ici c := fun ⟨x', β'⟩ hq ↦
    hvalid x' β' hq
  exact convexHull_min hsub hconv (convexHull_recourseChanceSet_subset_iInter hpoly hne hrec p ε hα
    hmem)

/-- **Modular intersection cut for the recourse CCP**: since the modular intersection cut uses only
`IsDetEquivFeasible` probability cover forcing (`cover_forcing_of_isDetEquivFeasible`) and requires
no nonnegativity of `y` or `u^ω(α)`, it applies directly to `recourseChanceSet`. -/
theorem recourseModularIntersectionCut_valid_and_violated {Ω : Type*} [Fintype Ω]
    {X : Set (n → ℝ)} {T : Ω → Matrix m n ℝ} {W : Ω → Matrix m d ℝ}
    {rhs : Ω → m → ℝ} [Fintype n] [Fintype d] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {ε : ℝ}
    {K : Finset Ω} (hcov : IsProbCover p ε K) {xbar : n → ℝ} {βbar : Ω → ℝ}
    (hlt : (K.card : ℝ) - 1 < ∑ ω ∈ K, βbar ω) {P : Set ((n → ℝ) × (Ω → ℝ))}
    {J : Type*} [Fintype J] {rx : J → n → ℝ} {rβ : J → Ω → ℝ}
    {φ : J → ((n → ℝ) × (Ω → ℝ)) → ℝ} (hnn : ∀ q ∈ P, ∀ j, 0 ≤ φ j q)
    (hrep : ∀ q ∈ P, q = (xbar, βbar) + ∑ j, φ j q • (rx j, rβ j))
    (hqbar0 : ∀ j, φ j (xbar, βbar) = 0) :
    (∀ q ∈ P ∩ recourseChanceSet X (fun ω ↦ recourseScenarioSet (T ω) (W ω) (rhs ω)) p ε,
        1 ≤ ∑ j, max 0 ((∑ ω ∈ K, rβ j ω) / (((K.card : ℝ) - 1) - ∑ ω ∈ K, βbar ω)) *
          φ j q) ∧
      ∑ j, max 0 ((∑ ω ∈ K, rβ j ω) / (((K.card : ℝ) - 1) - ∑ ω ∈ K, βbar ω)) *
        φ j (xbar, βbar) < 1 := by
  have hma := modularIntersectionCut_valid_and_violated (X := X)
    (P_scen := fun ω ↦ recourseScenarioSet (T ω) (W ω) (rhs ω)) hp hcov hlt hnn hrep hqbar0
  exact ⟨fun q ⟨hqP, hqG⟩ ↦ hma.1 q hqP hqG, hma.2⟩

end RecourseLP

/-! ### Discrepancy 4: Negative Recourse Optimal Values and Shifted Submodular Cut Repair -/

section Discrepancy4AndRepair

/-- **Discrepancy 4 counterexample**: even with `Xbar = {x : Fin 2 → ℝ | ∀ j, 0 ≤ x j}` (the full
nonnegative orthant), deterministic `(T, W)`, `0 < p ω ≤ ε`, `∑ p = 1`, `0 < ε < 1`, **A1**,
**A2** (`C = {r | 0 ≤ r 0 - r 1}`), and `α = ![1, -1] ∈ dualCone C`:
1. `recourseVal T W rhs Xbar α = -1 < 0` for every scenario `ω`,
2. the feasible point `(![0, 1], ![0, 0]) ∈ recourseChanceSet Xbar ...` maps under `(α ⬝ᵥ x, β)`
   to `(-1, ![0, 0]) ∉ mixingKnapsackSet (fun ω ↦ recourseVal ...) p ε` (violating `y ≥ 0` in
   Eq. (8)), and
3. `submodularReqFn (fun ω ↦ recourseVal ...)` fails `TauCeti.IsSubmodular`. -/
theorem exists_recourseVal_neg_and_not_submodular_fin_two :
    ∃ (Xbar : Set (Fin 2 → ℝ)) (T : Matrix (Fin 1) (Fin 2) ℝ) (W : Matrix (Fin 1) (Fin 1) ℝ)
      (rhs : Fin 2 → Fin 1 → ℝ) (p : Fin 2 → ℝ) (ε : ℝ) (C : PointedCone ℝ (Fin 2 → ℝ))
      (α : Fin 2 → ℝ) (x₀ : Fin 2 → ℝ) (β₀ : Fin 2 → ℝ),
      TauCeti.IsConvexPolyhedron Xbar ∧ Xbar ⊆ {x : Fin 2 → ℝ | ∀ j, 0 ≤ x j} ∧
      (∀ ω, 0 < p ω ∧ p ω ≤ ε) ∧ ∑ ω, p ω = 1 ∧ 0 < ε ∧ ε < 1 ∧
      HasNonemptyScenarios (fun ω ↦ recourseScenarioSet T W (rhs ω)) ∧
      HasCommonRecessionCone (fun ω ↦ recourseScenarioSet T W (rhs ω)) C ∧
      (∀ ω, (recourseScenarioSet T W (rhs ω) ∩ Xbar).Nonempty) ∧
      (∀ ω, (Set.recessionCone ℝ (recourseScenarioSet T W (rhs ω) ∩ Xbar) : Set (Fin 2 → ℝ)) ⊆ C) ∧
      α ∈ dualCone (C : Set (Fin 2 → ℝ)) ∧
      (∀ ω, recourseVal T W (rhs ω) Xbar α = -1) ∧
      (x₀, β₀) ∈ recourseChanceSet Xbar (fun ω ↦ recourseScenarioSet T W (rhs ω)) p ε ∧
      (α ⬝ᵥ x₀, β₀) ∉ mixingKnapsackSet (fun ω ↦ recourseVal T W (rhs ω) Xbar α) p ε ∧
      ¬ TauCeti.IsSubmodular
        (submodularReqFn (fun ω ↦ recourseVal T W (rhs ω) Xbar α)) := by
  let Xbar : Set (Fin 2 → ℝ) := {x | ∀ j, 0 ≤ x j}
  let T : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1]]
  let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(-1 : ℝ)]]
  let rhs : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ -1
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let ε : ℝ := 1 / 2
  let C : PointedCone ℝ (Fin 2 → ℝ) :=
    { carrier := {r | 0 ≤ r 0 - r 1}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv ↦ by
        change 0 ≤ u 0 - u 1 at hu
        change 0 ≤ v 0 - v 1 at hv
        change 0 ≤ (u 0 + v 0) - (u 1 + v 1)
        linarith
      smul_mem' := fun c u hu ↦ by
        change 0 ≤ u 0 - u 1 at hu
        change 0 ≤ (c : ℝ) * u 0 - (c : ℝ) * u 1
        rw [← mul_sub]
        exact mul_nonneg c.2 hu }
  let α : Fin 2 → ℝ := ![(1 : ℝ), -1]
  let x₀ : Fin 2 → ℝ := ![(0 : ℝ), 1]
  let β₀ : Fin 2 → ℝ := 0
  have hpoly : TauCeti.IsConvexPolyhedron Xbar := by
    have heq : Xbar = Optimization.LatticeFree.halfspaceInter
        (fun i : Fin 2 ↦ -Pi.single i (1 : ℝ)) (fun _ ↦ 0) := by
      ext x
      simp only [Xbar, Optimization.LatticeFree.mem_halfspaceInter_iff, neg_dotProduct,
        neg_nonpos, Set.mem_ofPred_eq]
      constructor <;> intro h i
      · rw [single_dotProduct, one_mul]; exact h i
      · have hi := h i; rwa [single_dotProduct, one_mul] at hi
    rw [heq]
    exact Optimization.LatticeFree.isConvexPolyhedron_halfspaceInter _ _
  have hrecSet_eq :
      ∀ ω : Fin 2, recourseScenarioSet T W (rhs ω) = {x : Fin 2 → ℝ | -1 ≤ x 0 - x 1} :=
    fun ω ↦ by
      ext x
      rw [mem_recourseScenarioSet_iff]
      constructor
      · rintro ⟨y, hy0, hTW⟩
        have h0 : rhs ω 0 ≤ (T *ᵥ x + W *ᵥ y) 0 := hTW 0
        have hy00 : 0 ≤ y 0 := hy0 0
        have hTW0 : (T *ᵥ x + W *ᵥ y) 0 = (x 0 - x 1) - y 0 := by
          simp [T, W, dotProduct, Fin.sum_univ_two]
          ring
        rw [hTW0] at h0
        have hrhs : rhs ω 0 = -1 := rfl
        rw [hrhs] at h0
        change (-1 : ℝ) ≤ x 0 - x 1
        linarith
      · intro hx
        refine ⟨0, fun _ ↦ le_rfl, fun i ↦ ?_⟩
        fin_cases i
        have hTW0 : (T *ᵥ x + W *ᵥ (0 : Fin 1 → ℝ)) 0 = x 0 - x 1 := by
          simp [T, W, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
        change rhs ω 0 ≤ (T *ᵥ x + W *ᵥ (0 : Fin 1 → ℝ)) 0
        rw [hTW0]
        exact hx
  have hA1 : HasNonemptyScenarios (fun ω ↦ recourseScenarioSet T W (rhs ω)) :=
    hasNonemptyScenarios_iff.mpr fun ω ↦ by
      rw [hrecSet_eq ω]
      exact ⟨0, by norm_num⟩
  have hA2 : HasCommonRecessionCone (fun ω ↦ recourseScenarioSet T W (rhs ω)) C :=
    hasCommonRecessionCone_iff.mpr fun ω ↦ by
    refine SetLike.ext fun r ↦ ?_
    rw [Set.mem_recessionCone, hrecSet_eq ω]
    change (∀ x : Fin 2 → ℝ, -1 ≤ x 0 - x 1 → ∀ t : ℝ, 0 ≤ t →
      -1 ≤ (x + t • r) 0 - (x + t • r) 1) ↔ 0 ≤ r 0 - r 1
    constructor
    · intro hr
      have hx0 : (-1 : ℝ) ≤ (0 : Fin 2 → ℝ) 0 - (0 : Fin 2 → ℝ) 1 := by norm_num
      have h1 := hr 0 hx0 1 zero_le_one
      by_contra hneg
      have hr_neg : r 0 - r 1 < 0 := lt_of_not_ge hneg
      have ht := hr 0 hx0 ((-2) / (r 0 - r 1))
        (div_nonneg_of_nonpos (by norm_num) hr_neg.le)
      simp only [zero_add, Pi.smul_apply, smul_eq_mul] at ht
      rw [← mul_sub, div_mul_cancel₀ _ hr_neg.ne] at ht
      linarith
    · intro hr x hx t ht
      have hstep : (x + t • r) 0 - (x + t • r) 1 = (x 0 - x 1) + t * (r 0 - r 1) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hstep]
      nlinarith
  have hne_inter : ∀ ω, (recourseScenarioSet T W (rhs ω) ∩ Xbar).Nonempty := fun ω ↦ by
    rw [hrecSet_eq ω]
    exact ⟨0, by norm_num, fun j ↦ le_rfl⟩
  have hrec_inter : ∀ ω, (Set.recessionCone ℝ (recourseScenarioSet T W (rhs ω) ∩ Xbar) :
      Set (Fin 2 → ℝ)) ⊆ C := fun ω r hr ↦ by
    have h1 := (Set.mem_recessionCone.mp hr x₀ ⟨by rw [hrecSet_eq ω]; norm_num [x₀],
      fun j ↦ by fin_cases j <;> norm_num [x₀]⟩)
    change 0 ≤ r 0 - r 1
    by_contra hneg
    have hr_neg : r 0 - r 1 < 0 := lt_of_not_ge hneg
    have ht := (h1 ((-2) / (r 0 - r 1))
      (div_nonneg_of_nonpos (by norm_num) hr_neg.le)).1
    rw [hrecSet_eq ω] at ht
    change (-1 : ℝ) ≤ (x₀ + ((-2) / (r 0 - r 1)) • r) 0 - (x₀ + ((-2) / (r 0 - r 1)) • r) 1 at ht
    have hstep : (x₀ + ((-2) / (r 0 - r 1)) • r) 0 - (x₀ + ((-2) / (r 0 - r 1)) • r) 1 =
        (x₀ 0 - x₀ 1) + ((-2) / (r 0 - r 1)) * (r 0 - r 1) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hstep, div_mul_cancel₀ _ hr_neg.ne] at ht
    norm_num [x₀] at ht
  have hα_dual : α ∈ dualCone (C : Set (Fin 2 → ℝ)) := fun r hr ↦ by
    change 0 ≤ r 0 - r 1 at hr
    have hdot : α ⬝ᵥ r = r 0 - r 1 := by
      simp [α, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
    rwa [hdot]
  have hval_neg : ∀ ω, recourseVal T W (rhs ω) Xbar α = -1 := fun ω ↦ by
    have hleast : IsLeast ((α ⬝ᵥ ·) '' (recourseScenarioSet T W (rhs ω) ∩ Xbar)) (-1) := by
      refine ⟨⟨x₀, ⟨?_, fun j ↦ by fin_cases j <;> norm_num [x₀]⟩, ?_⟩, ?_⟩
      · rw [hrecSet_eq ω]; norm_num [x₀]
      · norm_num [α, x₀, dotProduct, Fin.sum_univ_two]
      · rintro _ ⟨x, ⟨hxP, -⟩, rfl⟩
        rw [hrecSet_eq ω] at hxP
        have hdot : α ⬝ᵥ x = x 0 - x 1 := by
          simp [α, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
        change (-1 : ℝ) ≤ α ⬝ᵥ x
        rw [hdot]
        exact hxP
    rw [recourseVal_def]
    exact hleast.csInf_eq
  have hx₀_feas :
      (x₀, β₀) ∈ recourseChanceSet Xbar (fun ω ↦ recourseScenarioSet T W (rhs ω)) p ε := by
    rw [mem_recourseChanceSet_iff, isDetEquivFeasible_iff]
    refine ⟨fun j ↦ by fin_cases j <;> norm_num [x₀], fun _ ↦ Or.inl rfl, fun ω _ ↦ ?_,
      by simp [β₀, ε]⟩
    rw [hrecSet_eq ω]
    norm_num [x₀]
  have hnot_mk :
      (α ⬝ᵥ x₀, β₀) ∉ mixingKnapsackSet (fun ω ↦ recourseVal T W (rhs ω) Xbar α) p ε := by
    intro hmem
    have hy0 := (mem_mixingKnapsackSet_iff.mp hmem).1
    norm_num [α, x₀, dotProduct, Fin.sum_univ_two] at hy0
  have hnot_submod :
      ¬ TauCeti.IsSubmodular (submodularReqFn (fun ω ↦ recourseVal T W (rhs ω) Xbar α)) := by
    have hfun : (fun ω ↦ recourseVal T W (rhs ω) Xbar α) = ![(-1 : ℝ), -1] := by
      ext ω; rw [hval_neg ω]; fin_cases ω <;> rfl
    rw [hfun]
    intro hsub
    have hbad := hsub.apply ({0} : Finset (Fin 2)) {1}
    have hu : ({0} : Finset (Fin 2)) ⊔ {1} = {0, 1} := by decide
    have hi : ({0} : Finset (Fin 2)) ⊓ {1} = ∅ := by decide
    rw [hu, hi] at hbad
    have h01 : submodularReqFn ![(-1 : ℝ), -1] {0, 1} = -1 := by
      rw [submodularReqFn_of_nonempty _ (by decide),
        Finset.sup'_insert (H := Finset.singleton_nonempty 1)]
      simp
    rw [h01, submodularReqFn_empty, submodularReqFn_singleton, submodularReqFn_singleton] at hbad
    norm_num at hbad
  exact ⟨Xbar, T, W, rhs, p, ε, C, α, x₀, β₀, hpoly, fun _ hx ↦ hx,
    fun _ ↦ by norm_num [p, ε], by norm_num [p, Fin.sum_univ_two], by norm_num [ε],
    by norm_num [ε], hA1, hA2, hne_inter, hrec_inter, hα_dual, hval_neg, hx₀_feas, hnot_mk,
    hnot_submod⟩

variable {m n d : Type*}

/-- Shifted single-scenario recourse requirement `h̃ ω = u^ω(α) - min_{ω'} u^{ω'}(α) ≥ 0`
repairing Discrepancy 4. -/
noncomputable def shiftedRecourseVal {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype n] [Fintype d]
    (T : Ω → Matrix m n ℝ) (W : Ω → Matrix m d ℝ) (rhs : Ω → m → ℝ)
    (Xbar : Set (n → ℝ)) (α : n → ℝ) (ω : Ω) : ℝ :=
  let u : Ω → ℝ := fun ω' ↦ recourseVal (T ω') (W ω') (rhs ω') Xbar α
  u ω - Finset.univ.inf' Finset.univ_nonempty u

lemma shiftedRecourseVal_def {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype n] [Fintype d]
    (T : Ω → Matrix m n ℝ) (W : Ω → Matrix m d ℝ) (rhs : Ω → m → ℝ)
    (Xbar : Set (n → ℝ)) (α : n → ℝ) (ω : Ω) :
    shiftedRecourseVal T W rhs Xbar α ω =
      recourseVal (T ω) (W ω) (rhs ω) Xbar α -
        Finset.univ.inf' Finset.univ_nonempty
          (fun ω' ↦ recourseVal (T ω') (W ω') (rhs ω') Xbar α) := by
  rw [shiftedRecourseVal]

/-- `shiftedRecourseVal` is always nonnegative on every scenario `ω`. -/
theorem shiftedRecourseVal_nonneg {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype n] [Fintype d]
    (T : Ω → Matrix m n ℝ) (W : Ω → Matrix m d ℝ) (rhs : Ω → m → ℝ)
    (Xbar : Set (n → ℝ)) (α : n → ℝ) (ω : Ω) :
    0 ≤ shiftedRecourseVal T W rhs Xbar α ω := by
  rw [shiftedRecourseVal_def, sub_nonneg]
  exact Finset.inf'_le (fun ω' ↦ recourseVal (T ω') (W ω') (rhs ω') Xbar α) (Finset.mem_univ ω)

/-- With shifted values `shiftedRecourseVal`, the requirement set function is submodular. -/
theorem isSubmodular_submodularReqFn_shiftedRecourseVal {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] [Fintype n] [Fintype d]
    (T : Ω → Matrix m n ℝ) (W : Ω → Matrix m d ℝ) (rhs : Ω → m → ℝ)
    (Xbar : Set (n → ℝ)) (α : n → ℝ) :
    TauCeti.IsSubmodular (submodularReqFn (shiftedRecourseVal T W rhs Xbar α)) :=
  isSubmodular_submodularReqFn (shiftedRecourseVal_nonneg T W rhs Xbar α)

/-- **Shifted mixing-set mapping**: under `∑ p = 1` and `ε < 1`, every feasible solution
`(x, β) ∈ recourseChanceSet Xbar ...` maps `(α ⬝ᵥ x - min_ω u^ω(α), β)` into
`mixingKnapsackSet (shiftedRecourseVal T W rhs Xbar α) p ε` (with both `0 ≤ ỹ` and `0 ≤ h̃`). -/
theorem recourseChanceSet_mem_mixingKnapsackSet_shifted {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [Finite m] [Fintype n] [Fintype d]
    {Xbar : Set (n → ℝ)} (hpoly : TauCeti.IsConvexPolyhedron Xbar)
    {T : Ω → Matrix m n ℝ} {W : Ω → Matrix m d ℝ} {rhs : Ω → m → ℝ}
    (hne : ∀ ω, (recourseScenarioSet (T ω) (W ω) (rhs ω) ∩ Xbar).Nonempty)
    {C : Set (n → ℝ)}
    (hrec : ∀ ω, (Set.recessionCone ℝ (recourseScenarioSet (T ω) (W ω) (rhs ω) ∩ Xbar) :
      Set (n → ℝ)) ⊆ C)
    {p : Ω → ℝ} (hsum : ∑ ω, p ω = 1) {ε : ℝ} (hε : ε < 1) {α : n → ℝ} (hα : α ∈ dualCone C)
    {x : n → ℝ} {β : Ω → ℝ}
    (hfeas :
      (x, β) ∈ recourseChanceSet Xbar (fun ω ↦ recourseScenarioSet (T ω) (W ω) (rhs ω)) p ε) :
    (α ⬝ᵥ x - Finset.univ.inf' Finset.univ_nonempty
      (fun ω' ↦ recourseVal (T ω') (W ω') (rhs ω') Xbar α), β) ∈
      mixingKnapsackSet (shiftedRecourseVal T W rhs Xbar α) p ε := by
  let uMin := Finset.univ.inf' Finset.univ_nonempty
    (fun ω' ↦ recourseVal (T ω') (W ω') (rhs ω') Xbar α)
  rw [mem_recourseChanceSet_iff, isDetEquivFeasible_iff] at hfeas
  obtain ⟨hxX, hbin, himp, hbudget⟩ := hfeas
  have hex_zero : ∃ ω₀, β ω₀ = 0 := by
    by_contra hnone
    push Not at hnone
    have hall1 : ∀ ω, β ω = 1 := fun ω ↦ (hbin ω).eq_one_of_ne_zero (hnone ω)
    have h1 : ∑ ω, p ω * β ω = 1 := by simp [hall1, hsum]
    linarith
  obtain ⟨ω₀, hω₀⟩ := hex_zero
  have hu₀ := recourseVal_le_dotProduct hpoly (hne ω₀) (hrec ω₀) hα ⟨himp ω₀ hω₀, hxX⟩
  have hmin_le : uMin ≤ recourseVal (T ω₀) (W ω₀) (rhs ω₀) Xbar α :=
    Finset.inf'_le (fun ω' ↦ recourseVal (T ω') (W ω') (rhs ω') Xbar α) (Finset.mem_univ ω₀)
  rw [mem_mixingKnapsackSet_iff]
  refine ⟨sub_nonneg.mpr (hmin_le.trans hu₀), hbin, fun ω h0 ↦ ?_, hbudget⟩
  rw [shiftedRecourseVal_def]
  exact sub_le_sub_right (recourseVal_le_dotProduct hpoly (hne ω) (hrec ω) hα ⟨himp ω h0, hxX⟩)
    uMin

/-- **Shifted Submodular Intersection Cut for Recourse CCPs (repairing Discrepancy 4)**: for any
`π ∈ epmSet (shiftedRecourseVal T W rhs Xbar α)` and fractional point `(xbar, βbar)` with
`α ⬝ᵥ xbar - uMin < π ⬝ᵥ (1 - βbar)`, the shifted submodular intersection cut is valid for all
`(x, β) ∈ P ∩ recourseChanceSet ...` and strictly violated at `(xbar, βbar)`. -/
theorem recourseShiftedSubmodularIntersectionCut_valid_and_violated {Ω : Type*} [Fintype Ω]
    [Nonempty Ω] [Finite m] [Fintype n] [Fintype d]
    {Xbar : Set (n → ℝ)} (hpoly : TauCeti.IsConvexPolyhedron Xbar)
    {T : Ω → Matrix m n ℝ} {W : Ω → Matrix m d ℝ} {rhs : Ω → m → ℝ}
    (hne : ∀ ω, (recourseScenarioSet (T ω) (W ω) (rhs ω) ∩ Xbar).Nonempty)
    {C : Set (n → ℝ)}
    (hrec : ∀ ω, (Set.recessionCone ℝ (recourseScenarioSet (T ω) (W ω) (rhs ω) ∩ Xbar) :
      Set (n → ℝ)) ⊆ C)
    {p : Ω → ℝ} (hsum : ∑ ω, p ω = 1) {ε : ℝ} (hε : ε < 1) {α : n → ℝ} (hα : α ∈ dualCone C)
    {π : Ω → ℝ} (hπ : π ∈ epmSet (shiftedRecourseVal T W rhs Xbar α))
    {xbar : n → ℝ} {βbar : Ω → ℝ}
    (hlt : α ⬝ᵥ xbar - Finset.univ.inf' Finset.univ_nonempty
      (fun ω' ↦ recourseVal (T ω') (W ω') (rhs ω') Xbar α) < π ⬝ᵥ fun ω ↦ 1 - βbar ω)
    {P : Set ((n → ℝ) × (Ω → ℝ))} {J : Type*} [Fintype J] {rx : J → n → ℝ}
    {rβ : J → Ω → ℝ} {φ : J → ((n → ℝ) × (Ω → ℝ)) → ℝ}
    (hnn : ∀ q ∈ P, ∀ j, 0 ≤ φ j q)
    (hrep : ∀ q ∈ P, q = (xbar, βbar) + ∑ j, φ j q • (rx j, rβ j))
    (hqbar0 : ∀ j, φ j (xbar, βbar) = 0) :
    let uMin := Finset.univ.inf' Finset.univ_nonempty
      (fun ω' ↦ recourseVal (T ω') (W ω') (rhs ω') Xbar α)
    (∀ q ∈ P ∩ recourseChanceSet Xbar (fun ω ↦ recourseScenarioSet (T ω) (W ω) (rhs ω)) p ε,
        1 ≤ ∑ j, max 0 ((α ⬝ᵥ rx j + π ⬝ᵥ rβ j) /
          ((π ⬝ᵥ fun ω ↦ 1 - βbar ω) - (α ⬝ᵥ xbar - uMin))) * φ j q) ∧
      ∑ j, max 0 ((α ⬝ᵥ rx j + π ⬝ᵥ rβ j) /
        ((π ⬝ᵥ fun ω ↦ 1 - βbar ω) - (α ⬝ᵥ xbar - uMin))) * φ j (xbar, βbar) < 1 := by
  let uMin := Finset.univ.inf' Finset.univ_nonempty
    (fun ω' ↦ recourseVal (T ω') (W ω') (rhs ω') Xbar α)
  let htilde := shiftedRecourseVal T W rhs Xbar α
  let ybar : ℝ := α ⬝ᵥ xbar - uMin
  have hB : IsClosedConvexSFree (submodularHypercubeEpi htilde) (submodularHalfspace π) :=
    isClosedConvexSFree_submodularHalfspace hπ
  have hqbar_int : (ybar, fun ω ↦ 1 - βbar ω) ∈ interior (submodularHalfspace π) :=
    mem_interior_submodularHalfspace_iff.mpr hlt
  have hT_congr : ∀ q ∈ P,
      (α ⬝ᵥ q.1 - uMin, fun ω ↦ 1 - q.2 ω) =
        (ybar, fun ω ↦ 1 - βbar ω) + ∑ j, φ j q • (α ⬝ᵥ rx j, -rβ j) := by
    intro q hqP
    have hq_eq := hrep q hqP
    have hx_eq : q.1 = xbar + ∑ j, φ j q • rx j := by
      simpa [Prod.fst_sum] using congrArg Prod.fst hq_eq
    have hβ_eq : q.2 = βbar + ∑ j, φ j q • rβ j := by
      simpa [Prod.snd_sum] using congrArg Prod.snd hq_eq
    ext1
    · change α ⬝ᵥ q.1 - uMin = (α ⬝ᵥ xbar - uMin) + (∑ j, φ j q • (α ⬝ᵥ rx j, -rβ j)).1
      rw [hx_eq, dotProduct_add, Prod.fst_sum]
      simp only [Prod.smul_fst, smul_eq_mul, dotProduct_sum, dotProduct_smul]
      ring
    · ext ω
      have hω : q.2 ω = βbar ω + ∑ j, φ j q * rβ j ω := by
        simpa [Finset.sum_apply, smul_eq_mul] using congrFun hβ_eq ω
      change 1 - q.2 ω = (1 - βbar ω) + (∑ j, φ j q • (α ⬝ᵥ rx j, -rβ j)).2 ω
      rw [Prod.snd_sum, Finset.sum_apply]
      simp only [Prod.smul_snd, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_neg,
        Finset.sum_neg_distrib]
      rw [hω]
      ring
  refine ⟨fun q ⟨hqP, hqG⟩ ↦ ?_, by simp [hqbar0]⟩
  have hmk : (α ⬝ᵥ q.1 - uMin, q.2) ∈ mixingKnapsackSet htilde p ε :=
    recourseChanceSet_mem_mixingKnapsackSet_shifted hpoly hne hrec hsum hε hα hqG
  have hT_epi : (α ⬝ᵥ q.1 - uMin, fun ω ↦ 1 - q.2 ω) ∈ submodularHypercubeEpi htilde :=
    (mem_mixingKnapsackSet_iff_mem_submodularHypercubeEpi.mp hmk).2.1
  rw [isClosedConvexSFree_iff] at hB
  have hvalid := Optimization.LatticeFree.intersectionCut_valid_of_conic hB.1 hB.2.1 hB.2.2
    hqbar_int (r := fun j ↦ (α ⬝ᵥ rx j, -rβ j)) (hnn q hqP)
    (by simpa only [← hT_congr q hqP] using hT_epi)
  have hcoef : ∀ j,
      Optimization.LatticeFree.invStepLength (submodularHalfspace π)
          (ybar, fun ω ↦ 1 - βbar ω) (α ⬝ᵥ rx j, -rβ j) =
        max 0 ((α ⬝ᵥ rx j + π ⬝ᵥ rβ j) / ((π ⬝ᵥ fun ω ↦ 1 - βbar ω) - ybar)) := fun j ↦ by
    rw [invStepLength_submodularHalfspace hlt, dotProduct_neg, sub_neg_eq_add]
  simpa only [hcoef, ybar] using hvalid

end Discrepancy4AndRepair

end Papers.arxiv_2609_33946
