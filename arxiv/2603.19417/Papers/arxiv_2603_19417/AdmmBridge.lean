module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaizhao Sun, Baihao Wu, Kun Yuan, Wotao
   Yin, "Automating Reformulation for Parallel ADMM", arXiv:2603.19417 (v1),
   https://arxiv.org/abs/2603.19417. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ADMM.Basic
public import Papers.arxiv_2603_19417.BipartiteADMM
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# ADMM Saddle-Point Bridge and Continuous Bipartite `PiLp 2` Operators

This module connects the paper's `TwoBlockProblem` formulation to the canonical `ADMM`
saddle-point and subproblem API (`PaperLib.Optimization.ADMM.Basic`) and defines the
continuous `PiLp 2` left/right coupling operators and their exact nodal Hilbert adjoints for
Kaizhao Sun, Baihao Wu, Kun Yuan, and Wotao Yin, *Automating Reformulation for Parallel ADMM*
(`arXiv:2603.19417v1`).

## Main declarations

- `Papers.«arxiv-2603.19417».TwoBlockProblem.leftErealObj`,
  `Papers.«arxiv-2603.19417».TwoBlockProblem.rightErealObj`,
  `Papers.«arxiv-2603.19417».admmAugLagrangian_twoBlockProblem_eq`,
  `Papers.«arxiv-2603.19417».isADMMStep_iff_admm`,
  `Papers.«arxiv-2603.19417».isMinOn_univ_iff_isAdmmXMin`,
  `Papers.«arxiv-2603.19417».isOptimal_of_isAdmmSaddlePoint_twoBlock`: bridge between
  `TwoBlockProblem` and `ADMM.{admmAugLagrangian, IsAdmmXMin, IsAdmmZMin, admmDualUpdate,
  IsAdmmSaddlePoint}`.
- `Papers.«arxiv-2603.19417».bipartiteLeftCLM`,
  `Papers.«arxiv-2603.19417».bipartiteRightCLM`,
  `Papers.«arxiv-2603.19417».bipartitePiLpTwoBlock`,
  `Papers.«arxiv-2603.19417».bipartitePiLpTwoBlock_isFeasible_iff`,
  `Papers.«arxiv-2603.19417».bipartiteLeftCLM_adjoint_ofLp`,
  `Papers.«arxiv-2603.19417».bipartiteRightCLM_adjoint_ofLp`,
  `Papers.«arxiv-2603.19417».isOptimal_of_isAdmmSaddlePoint_bipartiteGraphProblem`: `PiLp 2`
  continuous linear coupling operators, exact feasibility correspondence with
  `bipartiteToTwoBlockProblem`, nodal adjoint formulas, and general extended-real ADMM saddle-point
  optimality for `GraphProblem`.

## Source correspondence

- `main.tex` Eqs. (2) and (4) (lines 245--267):
  `admmAugLagrangian_twoBlockProblem_eq`, `isADMMStep_iff_admm`,
  `isMinOn_univ_iff_isAdmmXMin`, `isOptimal_of_isAdmmSaddlePoint_twoBlock`.
- `main.tex` Eq. (12) (lines 598--621):
  `bipartiteLeftCLM`, `bipartiteRightCLM`, `bipartitePiLpTwoBlock`,
  `bipartitePiLpTwoBlock_isFeasible_iff`, `bipartiteLeftCLM_adjoint_ofLp`,
  `bipartiteRightCLM_adjoint_ofLp`, `isOptimal_of_isAdmmSaddlePoint_bipartiteGraphProblem`.
-/

public section

namespace Papers.arxiv_2603_19417

open scoped InnerProductSpace

/-! ### Canonical ADMM Bridge for `TwoBlockProblem` -/

section AdmmBridge

variable {XType ZType YType : Type*}
  [NormedAddCommGroup XType] [InnerProductSpace ℝ XType]
  [NormedAddCommGroup ZType] [InnerProductSpace ℝ ZType]
  [NormedAddCommGroup YType] [InnerProductSpace ℝ YType]

/-- Extended-real left objective `(p.f x : EReal) + VariationalAnalysis.charIndicator p.X x` for
`ADMM`. -/
noncomputable def TwoBlockProblem.leftErealObj (p : TwoBlockProblem XType ZType YType)
    (x : XType) : EReal :=
  (p.f x : EReal) + VariationalAnalysis.charIndicator p.X x

/-- Extended-real right objective `(p.h z : EReal) + VariationalAnalysis.charIndicator p.Z z` for
`ADMM`. -/
noncomputable def TwoBlockProblem.rightErealObj (p : TwoBlockProblem XType ZType YType)
    (z : ZType) : EReal :=
  (p.h z : EReal) + VariationalAnalysis.charIndicator p.Z z

theorem TwoBlockProblem.leftErealObj_of_mem {p : TwoBlockProblem XType ZType YType}
    {x : XType} (hx : x ∈ p.X) : p.leftErealObj x = (p.f x : EReal) := by
  simp [leftErealObj, hx]

theorem TwoBlockProblem.leftErealObj_of_notMem {p : TwoBlockProblem XType ZType YType}
    {x : XType} (hx : x ∉ p.X) : p.leftErealObj x = ⊤ := by
  rw [leftErealObj, VariationalAnalysis.charIndicator_of_notMem hx, EReal.coe_add_top]

theorem TwoBlockProblem.rightErealObj_of_mem {p : TwoBlockProblem XType ZType YType}
    {z : ZType} (hz : z ∈ p.Z) : p.rightErealObj z = (p.h z : EReal) := by
  simp [rightErealObj, hz]

theorem TwoBlockProblem.rightErealObj_of_notMem {p : TwoBlockProblem XType ZType YType}
    {z : ZType} (hz : z ∉ p.Z) : p.rightErealObj z = ⊤ := by
  rw [rightErealObj, VariationalAnalysis.charIndicator_of_notMem hz, EReal.coe_add_top]

theorem TwoBlockProblem.leftErealObj_ne_bot (p : TwoBlockProblem XType ZType YType)
    (x : XType) : p.leftErealObj x ≠ ⊥ := by
  classical
  by_cases hx : x ∈ p.X
  · rw [p.leftErealObj_of_mem hx]; exact EReal.coe_ne_bot _
  · rw [p.leftErealObj_of_notMem hx]; simp

theorem TwoBlockProblem.rightErealObj_ne_bot (p : TwoBlockProblem XType ZType YType)
    (z : ZType) : p.rightErealObj z ≠ ⊥ := by
  classical
  by_cases hz : z ∈ p.Z
  · rw [p.rightErealObj_of_mem hz]; exact EReal.coe_ne_bot _
  · rw [p.rightErealObj_of_notMem hz]; simp

/-- Exact agreement between `ADMM.admmAugLagrangian` and `p.augLagrangian` on `p.X × p.Z`. -/
theorem admmAugLagrangian_twoBlockProblem_eq (p : TwoBlockProblem XType ZType YType)
    {A : XType →L[ℝ] YType} {B : ZType →L[ℝ] YType}
    (hA : p.A = A.toLinearMap) (hB : p.B = B.toLinearMap) (ρ : ℝ)
    {x : XType} (hx : x ∈ p.X) {z : ZType} (hz : z ∈ p.Z) (lam : YType) :
    ADMM.admmAugLagrangian p.leftErealObj p.rightErealObj A B p.b ρ x z lam =
      (p.augLagrangian ρ x z lam : EReal) := by
  rw [ADMM.admmAugLagrangian_eq, p.leftErealObj_of_mem hx, p.rightErealObj_of_mem hz,
    TwoBlockProblem.augLagrangian_def]
  have hAx : A x = p.A x := by rw [hA]; rfl
  have hBz : B z = p.B z := by rw [hB]; rfl
  rw [hAx, hBz, ← EReal.coe_add, ← EReal.coe_add, add_assoc (p.f x + p.h z)]

/-- Equivalence of `TwoBlockProblem.IsADMMStep` with `ADMM` subproblem optimality and
`ADMM.admmDualUpdate`. -/
theorem isADMMStep_iff_admm (p : TwoBlockProblem XType ZType YType)
    {A : XType →L[ℝ] YType} {B : ZType →L[ℝ] YType}
    (hA : p.A = A.toLinearMap) (hB : p.B = B.toLinearMap) (ρ : ℝ)
    (cur next : XType × ZType × YType) (hcz : cur.2.1 ∈ p.Z) :
    p.IsADMMStep ρ cur next ↔
      next.1 ∈ p.X ∧
        (∀ y, ADMM.admmAugLagrangian p.leftErealObj p.rightErealObj A B p.b ρ
            next.1 cur.2.1 cur.2.2 ≤
          ADMM.admmAugLagrangian p.leftErealObj p.rightErealObj A B p.b ρ
            y cur.2.1 cur.2.2) ∧
        next.2.1 ∈ p.Z ∧
        ADMM.IsAdmmZMin p.rightErealObj A B p.b ρ next.1 cur.2.2 next.2.1 ∧
        next.2.2 = ADMM.admmDualUpdate A B p.b ρ next.1 next.2.1 cur.2.2 := by
  rw [TwoBlockProblem.isADMMStep_iff]
  have hAx : ∀ x, A x = p.A x := fun x ↦ by rw [hA]; rfl
  have hBz : ∀ z, B z = p.B z := fun z ↦ by rw [hB]; rfl
  constructor
  · rintro ⟨hx, hminx, hz, hminz, hlam⟩
    refine ⟨hx, fun y ↦ ?_, hz, ?_, ?_⟩
    · by_cases hy : y ∈ p.X
      · rw [admmAugLagrangian_twoBlockProblem_eq p hA hB ρ hx hcz,
          admmAugLagrangian_twoBlockProblem_eq p hA hB ρ hy hcz, EReal.coe_le_coe_iff]
        exact hminx hy
      · conv_rhs =>
          rw [ADMM.admmAugLagrangian_eq, p.leftErealObj_of_notMem hy,
            EReal.top_add_of_ne_bot (p.rightErealObj_ne_bot _), EReal.top_add_coe]
        exact le_top
    · rw [ADMM.isAdmmZMin_iff_augLagrangian (p.leftErealObj_ne_bot next.1)
        (by rw [p.leftErealObj_of_mem hx]; exact EReal.coe_ne_top _)]
      intro w
      by_cases hw : w ∈ p.Z
      · rw [admmAugLagrangian_twoBlockProblem_eq p hA hB ρ hx hz,
          admmAugLagrangian_twoBlockProblem_eq p hA hB ρ hx hw, EReal.coe_le_coe_iff]
        exact hminz hw
      · conv_rhs =>
          rw [ADMM.admmAugLagrangian_eq, p.rightErealObj_of_notMem hw,
            EReal.add_top_of_ne_bot (p.leftErealObj_ne_bot _), EReal.top_add_coe]
        exact le_top
    · rw [ADMM.admmDualUpdate_def, hAx, hBz]
      exact hlam
  · rintro ⟨hx, hminx, hz, hminz, hlam⟩
    refine ⟨hx, fun y hy ↦ ?_, hz, fun w hw ↦ ?_, ?_⟩
    · have hle := hminx y
      rwa [admmAugLagrangian_twoBlockProblem_eq p hA hB ρ hx hcz,
        admmAugLagrangian_twoBlockProblem_eq p hA hB ρ hy hcz, EReal.coe_le_coe_iff] at hle
    · rw [ADMM.isAdmmZMin_iff_augLagrangian (p.leftErealObj_ne_bot next.1)
        (by rw [p.leftErealObj_of_mem hx]; exact EReal.coe_ne_top _)] at hminz
      have hle := hminz w
      rwa [admmAugLagrangian_twoBlockProblem_eq p hA hB ρ hx hz,
        admmAugLagrangian_twoBlockProblem_eq p hA hB ρ hx hw, EReal.coe_le_coe_iff] at hle
    · rw [ADMM.admmDualUpdate_def, hAx, hBz] at hlam
      exact hlam

/-- When `p.X = Set.univ`, `x`-minimality in `TwoBlockProblem.IsADMMStep` is equivalent to
`ADMM.IsAdmmXMin`. -/
theorem isMinOn_univ_iff_isAdmmXMin (p : TwoBlockProblem XType ZType YType)
    {A : XType →L[ℝ] YType} {B : ZType →L[ℝ] YType}
    (hA : p.A = A.toLinearMap) (hB : p.B = B.toLinearMap)
    (hX : p.X = Set.univ) (ρ : ℝ) {z : ZType} (hz : z ∈ p.Z) (lam : YType) (x : XType) :
    IsMinOn (fun u ↦ p.augLagrangian ρ u z lam) p.X x ↔
      ADMM.IsAdmmXMin p.f A B p.b ρ z lam x := by
  have hx' : ∀ u, u ∈ p.X := fun u ↦ hX ▸ Set.mem_univ u
  have hLfun : (fun u ↦ (p.f u : EReal)) = p.leftErealObj :=
    funext fun u ↦ (p.leftErealObj_of_mem (hx' u)).symm
  rw [ADMM.isAdmmXMin_iff_augLagrangian (p.rightErealObj_ne_bot z)
    (by rw [p.rightErealObj_of_mem hz]; exact EReal.coe_ne_top _), hLfun]
  constructor
  · intro hmin y
    rw [admmAugLagrangian_twoBlockProblem_eq p hA hB ρ (hx' x) hz lam,
      admmAugLagrangian_twoBlockProblem_eq p hA hB ρ (hx' y) hz lam, EReal.coe_le_coe_iff]
    exact hmin (hx' y)
  · intro hmin y hy
    have hle := hmin y
    rwa [admmAugLagrangian_twoBlockProblem_eq p hA hB ρ (hx' x) hz lam,
      admmAugLagrangian_twoBlockProblem_eq p hA hB ρ hy hz lam, EReal.coe_le_coe_iff] at hle

/-- Every saddle point `(xStar, zStar, lamStar)` of the `ADMM.admmLagrangian` associated with
`p : TwoBlockProblem` yields a feasible global optimum `p.IsOptimal xStar zStar`, and remains a
saddle point of `ADMM.admmAugLagrangian` for all `0 ≤ ρ`. -/
theorem isOptimal_of_isAdmmSaddlePoint_twoBlock (p : TwoBlockProblem XType ZType YType)
    {A : XType →L[ℝ] YType} {B : ZType →L[ℝ] YType}
    (hA : p.A = A.toLinearMap) (hB : p.B = B.toLinearMap)
    (hdom : ∃ x₀ z₀, x₀ ∈ p.X ∧ z₀ ∈ p.Z)
    {xStar : XType} {zStar : ZType} {lamStar : YType}
    (hsad : ADMM.IsAdmmSaddlePoint p.leftErealObj p.rightErealObj A B p.b xStar zStar lamStar) :
    p.IsOptimal xStar zStar ∧ ∀ ρ, 0 ≤ ρ →
      (∀ lam, ADMM.admmAugLagrangian p.leftErealObj p.rightErealObj A B p.b ρ
          xStar zStar lam ≤
        ADMM.admmAugLagrangian p.leftErealObj p.rightErealObj A B p.b ρ
          xStar zStar lamStar) ∧
      (∀ x z, ADMM.admmAugLagrangian p.leftErealObj p.rightErealObj A B p.b ρ
          xStar zStar lamStar ≤
        ADMM.admmAugLagrangian p.leftErealObj p.rightErealObj A B p.b ρ x z lamStar) := by
  obtain ⟨x₀, z₀, hx₀, hz₀⟩ := hdom
  have hdom' : ∃ x z, p.leftErealObj x ≠ ⊤ ∧ p.rightErealObj z ≠ ⊤ :=
    ⟨x₀, z₀, by rw [p.leftErealObj_of_mem hx₀]; exact EReal.coe_ne_top _,
      by rw [p.rightErealObj_of_mem hz₀]; exact EReal.coe_ne_top _⟩
  have hpf := hsad.primal_feasible p.leftErealObj_ne_bot p.rightErealObj_ne_bot hdom'
  have hxStar : xStar ∈ p.X := by
    by_contra hnx
    exact hpf.2.1 (p.leftErealObj_of_notMem hnx)
  have hzStar : zStar ∈ p.Z := by
    by_contra hnz
    exact hpf.2.2.2.1 (p.rightErealObj_of_notMem hnz)
  have hfeas : p.IsFeasible xStar zStar := by
    rw [TwoBlockProblem.isFeasible_iff]
    refine ⟨?_, hxStar, hzStar⟩
    have h1 : A xStar = p.A xStar := by rw [hA]; rfl
    have h2 : B zStar = p.B zStar := by rw [hB]; rfl
    rw [← h1, ← h2]
    exact hpf.2.2.2.2
  refine ⟨(TwoBlockProblem.isOptimal_iff p xStar zStar).mpr ⟨hfeas, fun x' z' hfeas' ↦ ?_⟩,
    fun ρ hρ ↦ hsad.augLagrangian_saddle p.leftErealObj_ne_bot p.rightErealObj_ne_bot hdom' hρ⟩
  rcases (TwoBlockProblem.isFeasible_iff p x' z').mp hfeas' with ⟨hcon', hx', hz'⟩
  have hcon'' : A x' + B z' = p.b := by
    have h1 : A x' = p.A x' := by rw [hA]; rfl
    have h2 : B z' = p.B z' := by rw [hB]; rfl
    rwa [h1, h2]
  have hopt := hsad.primal_optimal p.leftErealObj_ne_bot p.rightErealObj_ne_bot hdom' hcon''
  rw [p.leftErealObj_of_mem hxStar, p.rightErealObj_of_mem hzStar,
    p.leftErealObj_of_mem hx', p.rightErealObj_of_mem hz',
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hopt
  simp only [TwoBlockProblem.objective_apply]
  exact hopt

end AdmmBridge

/-! ### Continuous Bipartite `PiLp 2` Two-Block Operators and Adjoints -/

section BipartitePiLpOperators

variable {W : Type*} {H : SimpleGraph W} {L R : Set W}
  {X : W → Type*} {Ye : H.edgeSet → Type*}
  [∀ w, NormedAddCommGroup (X w)] [∀ w, InnerProductSpace ℝ (X w)]
  [∀ e, NormedAddCommGroup (Ye e)] [∀ e, InnerProductSpace ℝ (Ye e)]

section LeftCLM

variable [Fintype H.edgeSet] [Fintype L]

/-- Continuous linear left coupling operator `A : PiLp 2 X_L →L[ℝ] PiLp 2 Ye` mapping
`x ↦ (e ↦ Q_L^e (x_{left(e)}))`. -/
noncomputable def bipartiteLeftCLM (hLR : H.IsFullBipartition L R)
    (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e) :
    PiLp 2 (fun i : L ↦ X i.1) →L[ℝ] PiLp 2 Ye :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        WithLp.toLp 2 (fun e ↦ Q e (leftEndpoint hLR e).1 (x.ofLp (leftEndpoint hLR e)))
      map_add' := fun x₁ x₂ ↦ by
        ext e
        exact map_add (Q e (leftEndpoint hLR e).1) _ _
      map_smul' := fun c x ↦ by
        ext e
        exact map_smul (Q e (leftEndpoint hLR e).1) c _ }
    (Real.sqrt (∑ e : H.edgeSet, ‖Q e (leftEndpoint hLR e).1‖ ^ 2))
    (fun x ↦ by
      refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
      have hx : ∀ i : L, ‖x.ofLp i‖ ^ 2 ≤ ‖x‖ ^ 2 := fun i ↦ by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x.ofLp j‖) (Finset.mem_univ i)
      have hsq : ‖WithLp.toLp 2
            (fun e ↦ Q e (leftEndpoint hLR e).1 (x.ofLp (leftEndpoint hLR e)))‖ ^ 2 ≤
          (∑ e : H.edgeSet, ‖Q e (leftEndpoint hLR e).1‖ ^ 2) * ‖x‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
        refine Finset.sum_le_sum fun e _ ↦ ?_
        calc
          ‖Q e (leftEndpoint hLR e).1 (x.ofLp (leftEndpoint hLR e))‖ ^ 2
            ≤ (‖Q e (leftEndpoint hLR e).1‖ * ‖x.ofLp (leftEndpoint hLR e)‖) ^ 2 :=
              sq_le_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _),
                  abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
                exact (Q e (leftEndpoint hLR e).1).le_opNorm _)
          _ = ‖Q e (leftEndpoint hLR e).1‖ ^ 2 * ‖x.ofLp (leftEndpoint hLR e)‖ ^ 2 := by ring
          _ ≤ ‖Q e (leftEndpoint hLR e).1‖ ^ 2 * ‖x‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (hx (leftEndpoint hLR e)) (sq_nonneg _)
      have hroot : (Real.sqrt (∑ e : H.edgeSet, ‖Q e (leftEndpoint hLR e).1‖ ^ 2) * ‖x‖) ^ 2 =
          (∑ e : H.edgeSet, ‖Q e (leftEndpoint hLR e).1‖ ^ 2) * ‖x‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hle := hsq.trans_eq hroot.symm
      rw [sq, sq] at hle
      exact hle)

@[simp]
theorem bipartiteLeftCLM_ofLp_apply (hLR : H.IsFullBipartition L R)
    (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (x : PiLp 2 (fun i : L ↦ X i.1)) (e : H.edgeSet) :
    (bipartiteLeftCLM hLR Q x).ofLp e =
      Q e (leftEndpoint hLR e).1 (x.ofLp (leftEndpoint hLR e)) := by
  rfl

/-- Exact nodal formula for the Hilbert adjoint `(bipartiteLeftCLM hLR Q).adjoint`: component `i`
sums `(Q e i.1).adjoint (r.ofLp e)` over `e ∈ incidentLeftEdges hLR i`. -/
theorem bipartiteLeftCLM_adjoint_ofLp [∀ w, CompleteSpace (X w)] [∀ e, CompleteSpace (Ye e)]
    (hLR : H.IsFullBipartition L R)
    (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (r : PiLp 2 Ye) (i : L) :
    ((bipartiteLeftCLM hLR Q).adjoint r).ofLp i =
      ∑ e ∈ incidentLeftEdges hLR i, (Q e i.1).adjoint (r.ofLp e) := by
  classical
  have hsingle : ∀ v : X i.1,
      ⟪((bipartiteLeftCLM hLR Q).adjoint r).ofLp i, v⟫_ℝ =
        ⟪∑ e ∈ incidentLeftEdges hLR i, (Q e i.1).adjoint (r.ofLp e), v⟫_ℝ := by
    intro v
    let dx : PiLp 2 (fun i' : L ↦ X i'.1) := WithLp.toLp 2 (Pi.single i v : ∀ i' : L, X i'.1)
    have hL' : ⟪(bipartiteLeftCLM hLR Q).adjoint r, dx⟫_ℝ =
        ⟪((bipartiteLeftCLM hLR Q).adjoint r).ofLp i, v⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine (Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [dx, Pi.single_eq_of_ne hi'])
        (fun h ↦ absurd (Finset.mem_univ i) h)).trans ?_
      simp [dx]
    rw [← hL', ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
    have hterm : ∀ e : H.edgeSet,
        ⟪r.ofLp e, (bipartiteLeftCLM hLR Q dx).ofLp e⟫_ℝ =
          if e ∈ incidentLeftEdges hLR i then ⟪(Q e i.1).adjoint (r.ofLp e), v⟫_ℝ else 0 := by
      intro e
      rw [bipartiteLeftCLM_ofLp_apply]
      by_cases he : e ∈ incidentLeftEdges hLR i
      · have hle : leftEndpoint hLR e = i := (mem_incidentLeftEdges_iff hLR i e).mp he
        simp only [he, ↓reduceIte, dx]
        rw [← ContinuousLinearMap.adjoint_inner_left, hle]
        simp
      · have hne : leftEndpoint hLR e ≠ i := fun h ↦ he ((mem_incidentLeftEdges_iff hLR i e).mpr h)
        simp [he, dx, Pi.single_eq_of_ne hne]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  exact ext_inner_right ℝ hsingle

end LeftCLM

section RightCLM

variable [Fintype H.edgeSet] [Fintype R]

/-- Continuous linear right coupling operator `B : PiLp 2 X_R →L[ℝ] PiLp 2 Ye` mapping
`z ↦ (e ↦ Q_R^e (z_{right(e)}))`. -/
noncomputable def bipartiteRightCLM (hLR : H.IsFullBipartition L R)
    (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e) :
    PiLp 2 (fun j : R ↦ X j.1) →L[ℝ] PiLp 2 Ye :=
  LinearMap.mkContinuous
    { toFun := fun z ↦
        WithLp.toLp 2 (fun e ↦ Q e (rightEndpoint hLR e).1 (z.ofLp (rightEndpoint hLR e)))
      map_add' := fun z₁ z₂ ↦ by
        ext e
        exact map_add (Q e (rightEndpoint hLR e).1) _ _
      map_smul' := fun c z ↦ by
        ext e
        exact map_smul (Q e (rightEndpoint hLR e).1) c _ }
    (Real.sqrt (∑ e : H.edgeSet, ‖Q e (rightEndpoint hLR e).1‖ ^ 2))
    (fun z ↦ by
      refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
      have hz : ∀ j : R, ‖z.ofLp j‖ ^ 2 ≤ ‖z‖ ^ 2 := fun j ↦ by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.single_le_sum (fun j' _ ↦ sq_nonneg ‖z.ofLp j'‖) (Finset.mem_univ j)
      have hsq : ‖WithLp.toLp 2
            (fun e ↦ Q e (rightEndpoint hLR e).1 (z.ofLp (rightEndpoint hLR e)))‖ ^ 2 ≤
          (∑ e : H.edgeSet, ‖Q e (rightEndpoint hLR e).1‖ ^ 2) * ‖z‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
        refine Finset.sum_le_sum fun e _ ↦ ?_
        calc
          ‖Q e (rightEndpoint hLR e).1 (z.ofLp (rightEndpoint hLR e))‖ ^ 2
            ≤ (‖Q e (rightEndpoint hLR e).1‖ * ‖z.ofLp (rightEndpoint hLR e)‖) ^ 2 :=
              sq_le_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _),
                  abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
                exact (Q e (rightEndpoint hLR e).1).le_opNorm _)
          _ = ‖Q e (rightEndpoint hLR e).1‖ ^ 2 * ‖z.ofLp (rightEndpoint hLR e)‖ ^ 2 := by ring
          _ ≤ ‖Q e (rightEndpoint hLR e).1‖ ^ 2 * ‖z‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (hz (rightEndpoint hLR e)) (sq_nonneg _)
      have hroot : (Real.sqrt (∑ e : H.edgeSet, ‖Q e (rightEndpoint hLR e).1‖ ^ 2) * ‖z‖) ^ 2 =
          (∑ e : H.edgeSet, ‖Q e (rightEndpoint hLR e).1‖ ^ 2) * ‖z‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hle := hsq.trans_eq hroot.symm
      rw [sq, sq] at hle
      exact hle)

@[simp]
theorem bipartiteRightCLM_ofLp_apply (hLR : H.IsFullBipartition L R)
    (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (z : PiLp 2 (fun j : R ↦ X j.1)) (e : H.edgeSet) :
    (bipartiteRightCLM hLR Q z).ofLp e =
      Q e (rightEndpoint hLR e).1 (z.ofLp (rightEndpoint hLR e)) := by
  rfl

/-- Exact nodal formula for `(bipartiteRightCLM hLR Q).adjoint`. -/
theorem bipartiteRightCLM_adjoint_ofLp [∀ w, CompleteSpace (X w)] [∀ e, CompleteSpace (Ye e)]
    (hLR : H.IsFullBipartition L R)
    (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (r : PiLp 2 Ye) (j : R) :
    ((bipartiteRightCLM hLR Q).adjoint r).ofLp j =
      ∑ e ∈ incidentRightEdges hLR j, (Q e j.1).adjoint (r.ofLp e) := by
  classical
  have hsingle : ∀ v : X j.1,
      ⟪((bipartiteRightCLM hLR Q).adjoint r).ofLp j, v⟫_ℝ =
        ⟪∑ e ∈ incidentRightEdges hLR j, (Q e j.1).adjoint (r.ofLp e), v⟫_ℝ := by
    intro v
    let dz : PiLp 2 (fun j' : R ↦ X j'.1) := WithLp.toLp 2 (Pi.single j v : ∀ j' : R, X j'.1)
    have hR' : ⟪(bipartiteRightCLM hLR Q).adjoint r, dz⟫_ℝ =
        ⟪((bipartiteRightCLM hLR Q).adjoint r).ofLp j, v⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine (Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [dz, Pi.single_eq_of_ne hj'])
        (fun h ↦ absurd (Finset.mem_univ j) h)).trans ?_
      simp [dz]
    rw [← hR', ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
    have hterm : ∀ e : H.edgeSet,
        ⟪r.ofLp e, (bipartiteRightCLM hLR Q dz).ofLp e⟫_ℝ =
          if e ∈ incidentRightEdges hLR j then ⟪(Q e j.1).adjoint (r.ofLp e), v⟫_ℝ else 0 := by
      intro e
      rw [bipartiteRightCLM_ofLp_apply]
      by_cases he : e ∈ incidentRightEdges hLR j
      · have hre : rightEndpoint hLR e = j := (mem_incidentRightEdges_iff hLR j e).mp he
        simp only [he, ↓reduceIte, dz]
        rw [← ContinuousLinearMap.adjoint_inner_left, hre]
        simp
      · have hne : rightEndpoint hLR e ≠ j :=
          fun h ↦ he ((mem_incidentRightEdges_iff hLR j e).mpr h)
        simp [he, dz, Pi.single_eq_of_ne hne]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  exact ext_inner_right ℝ hsingle

end RightCLM

section PiLpProblem

variable [Fintype H.edgeSet] [Fintype L] [Fintype R]

/-- `PiLp 2`-space `TwoBlockProblem` associated with a bipartite `GraphProblem` whose edge maps
are continuous linear maps `Q e w`. -/
noncomputable def bipartitePiLpTwoBlock (hLR : H.IsFullBipartition L R)
    (f : ∀ w, X w → ℝ) (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (domX : ∀ w, Set (X w)) :
    TwoBlockProblem (PiLp 2 (fun i : L ↦ X i.1)) (PiLp 2 (fun j : R ↦ X j.1)) (PiLp 2 Ye) where
  f x := ∑ i : L, f i.1 (x.ofLp i)
  h z := ∑ j : R, f j.1 (z.ofLp j)
  X := { x | ∀ i : L, x.ofLp i ∈ domX i.1 }
  Z := { z | ∀ j : R, z.ofLp j ∈ domX j.1 }
  A := (bipartiteLeftCLM hLR Q).toLinearMap
  B := (bipartiteRightCLM hLR Q).toLinearMap
  b := WithLp.toLp 2 b

@[simp]
theorem bipartitePiLpTwoBlock_f_apply (hLR : H.IsFullBipartition L R)
    (f : ∀ w, X w → ℝ) (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (domX : ∀ w, Set (X w))
    (x : PiLp 2 (fun i : L ↦ X i.1)) :
    (bipartitePiLpTwoBlock hLR f Q b domX).f x = ∑ i : L, f i.1 (x.ofLp i) := by
  rfl

@[simp]
theorem bipartitePiLpTwoBlock_h_apply (hLR : H.IsFullBipartition L R)
    (f : ∀ w, X w → ℝ) (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (domX : ∀ w, Set (X w))
    (z : PiLp 2 (fun j : R ↦ X j.1)) :
    (bipartitePiLpTwoBlock hLR f Q b domX).h z = ∑ j : R, f j.1 (z.ofLp j) := by
  rfl

@[simp]
theorem bipartitePiLpTwoBlock_A_ofLp (hLR : H.IsFullBipartition L R)
    (f : ∀ w, X w → ℝ) (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (domX : ∀ w, Set (X w))
    (x : PiLp 2 (fun i : L ↦ X i.1)) (e : H.edgeSet) :
    ((bipartitePiLpTwoBlock hLR f Q b domX).A x).ofLp e =
      Q e (leftEndpoint hLR e).1 (x.ofLp (leftEndpoint hLR e)) := by
  rfl

@[simp]
theorem bipartitePiLpTwoBlock_B_ofLp (hLR : H.IsFullBipartition L R)
    (f : ∀ w, X w → ℝ) (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (domX : ∀ w, Set (X w))
    (z : PiLp 2 (fun j : R ↦ X j.1)) (e : H.edgeSet) :
    ((bipartitePiLpTwoBlock hLR f Q b domX).B z).ofLp e =
      Q e (rightEndpoint hLR e).1 (z.ofLp (rightEndpoint hLR e)) := by
  rfl

@[simp]
theorem bipartitePiLpTwoBlock_b_ofLp (hLR : H.IsFullBipartition L R)
    (f : ∀ w, X w → ℝ) (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (domX : ∀ w, Set (X w)) (e : H.edgeSet) :
    (bipartitePiLpTwoBlock hLR f Q b domX).b.ofLp e = b e := by
  rfl

theorem mem_bipartitePiLpTwoBlock_X_iff (hLR : H.IsFullBipartition L R)
    (f : ∀ w, X w → ℝ) (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (domX : ∀ w, Set (X w))
    (x : PiLp 2 (fun i : L ↦ X i.1)) :
    x ∈ (bipartitePiLpTwoBlock hLR f Q b domX).X ↔ ∀ i : L, x.ofLp i ∈ domX i.1 := by
  rfl

theorem mem_bipartitePiLpTwoBlock_Z_iff (hLR : H.IsFullBipartition L R)
    (f : ∀ w, X w → ℝ) (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (domX : ∀ w, Set (X w))
    (z : PiLp 2 (fun j : R ↦ X j.1)) :
    z ∈ (bipartitePiLpTwoBlock hLR f Q b domX).Z ↔ ∀ j : R, z.ofLp j ∈ domX j.1 := by
  rfl

/-- Exact feasibility equivalence between `bipartitePiLpTwoBlock` and
`bipartiteToTwoBlockProblem`. -/
theorem bipartitePiLpTwoBlock_isFeasible_iff (hLR : H.IsFullBipartition L R)
    (f : ∀ w, X w → ℝ) (g : ∀ w, X w → EReal)
    (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e)
    (b : ∀ e : H.edgeSet, Ye e) (domX : ∀ w, Set (X w))
    (x : PiLp 2 (fun i : L ↦ X i.1)) (z : PiLp 2 (fun j : R ↦ X j.1)) :
    let gp : GraphProblem W H X Ye := ⟨f, g, fun e w ↦ (Q e w).toLinearMap, b⟩
    (bipartitePiLpTwoBlock hLR f Q b domX).IsFeasible x z ↔
      (bipartiteToTwoBlockProblem hLR gp domX).IsFeasible x.ofLp z.ofLp := by
  intro gp
  rw [TwoBlockProblem.isFeasible_iff, TwoBlockProblem.isFeasible_iff]
  have hLHS : (bipartitePiLpTwoBlock hLR f Q b domX).A x +
        (bipartitePiLpTwoBlock hLR f Q b domX).B z =
      (bipartiteToTwoBlockProblem hLR gp domX).A x.ofLp +
        (bipartiteToTwoBlockProblem hLR gp domX).B z.ofLp := by
    apply WithLp.ofLp_injective 2
    funext e
    simp [gp]
  have hRHS : (bipartitePiLpTwoBlock hLR f Q b domX).b =
      (bipartiteToTwoBlockProblem hLR gp domX).b := by
    apply WithLp.ofLp_injective 2
    funext e
    simp [gp]
  rw [hLHS, hRHS]
  exact and_congr Iff.rfl (by
    simp only [mem_bipartitePiLpTwoBlock_X_iff, mem_bipartitePiLpTwoBlock_Z_iff,
      mem_bipartiteToTwoBlockProblem_X_iff, mem_bipartiteToTwoBlockProblem_Z_iff])

private lemma admmBridge_sum_ne_bot {α : Type*} (s : Finset α) (φ : α → EReal)
    (hφ : ∀ a ∈ s, φ a ≠ ⊥) : (∑ a ∈ s, φ a) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr ⟨hφ a (Finset.mem_insert_self a t),
      ih (fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb))⟩

private lemma admmBridge_sum_ne_top {α : Type*} (s : Finset α) (φ : α → EReal)
    (hφ : ∀ a ∈ s, φ a ≠ ⊤) : (∑ a ∈ s, φ a) ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_top (hφ a (Finset.mem_insert_self a t))
      (ih (fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb)))

/-- Direct `ADMM.IsAdmmSaddlePoint` optimality bridge for any bipartite `GraphProblem` with
arbitrary extended-real nodal nonsmooth terms `g : ∀ w, X w → EReal` (without specializing `g` to
`VariationalAnalysis.charIndicator`), matching Eq. (12). -/
theorem isOptimal_of_isAdmmSaddlePoint_bipartiteGraphProblem [Fintype W]
    (hLR : H.IsFullBipartition L R) (f : ∀ w, X w → ℝ) (g : ∀ w, X w → EReal)
    (Q : ∀ (e : H.edgeSet) (w : W), X w →L[ℝ] Ye e) (b : ∀ e : H.edgeSet, Ye e)
    (hg_bot : ∀ w v, g w v ≠ ⊥)
    {x₀ : PiLp 2 (fun i : L ↦ X i.1)} {z₀ : PiLp 2 (fun j : R ↦ X j.1)}
    (hx₀ : ∀ i : L, g i.1 (x₀.ofLp i) ≠ ⊤) (hz₀ : ∀ j : R, g j.1 (z₀.ofLp j) ≠ ⊤)
    {xStar : PiLp 2 (fun i : L ↦ X i.1)} {zStar : PiLp 2 (fun j : R ↦ X j.1)}
    {lamStar : PiLp 2 Ye}
    (hsad :
      let gp : GraphProblem W H X Ye := ⟨f, g, fun e w ↦ (Q e w).toLinearMap, b⟩
      ADMM.IsAdmmSaddlePoint
        (fun x ↦ bipartiteLeftErealObj gp x.ofLp)
        (fun z ↦ bipartiteRightErealObj gp z.ofLp)
        (bipartiteLeftCLM hLR Q) (bipartiteRightCLM hLR Q)
        (WithLp.toLp 2 b) xStar zStar lamStar) :
    let gp : GraphProblem W H X Ye := ⟨f, g, fun e w ↦ (Q e w).toLinearMap, b⟩
    gp.IsOptimal (bipartiteCombine hLR xStar.ofLp zStar.ofLp) ∧ ∀ ρ, 0 ≤ ρ →
      (∀ lam, ADMM.admmAugLagrangian
          (fun x ↦ bipartiteLeftErealObj gp x.ofLp)
          (fun z ↦ bipartiteRightErealObj gp z.ofLp)
          (bipartiteLeftCLM hLR Q) (bipartiteRightCLM hLR Q) (WithLp.toLp 2 b) ρ
          xStar zStar lam ≤
        ADMM.admmAugLagrangian
          (fun x ↦ bipartiteLeftErealObj gp x.ofLp)
          (fun z ↦ bipartiteRightErealObj gp z.ofLp)
          (bipartiteLeftCLM hLR Q) (bipartiteRightCLM hLR Q) (WithLp.toLp 2 b) ρ
          xStar zStar lamStar) ∧
      (∀ x z, ADMM.admmAugLagrangian
          (fun x ↦ bipartiteLeftErealObj gp x.ofLp)
          (fun z ↦ bipartiteRightErealObj gp z.ofLp)
          (bipartiteLeftCLM hLR Q) (bipartiteRightCLM hLR Q) (WithLp.toLp 2 b) ρ
          xStar zStar lamStar ≤
        ADMM.admmAugLagrangian
          (fun x ↦ bipartiteLeftErealObj gp x.ofLp)
          (fun z ↦ bipartiteRightErealObj gp z.ofLp)
          (bipartiteLeftCLM hLR Q) (bipartiteRightCLM hLR Q) (WithLp.toLp 2 b) ρ x z lamStar) := by
  classical
  intro gp
  have hL_bot : ∀ x : PiLp 2 (fun i : L ↦ X i.1), bipartiteLeftErealObj gp x.ofLp ≠ ⊥ := by
    intro x; rw [bipartiteLeftErealObj_def]
    exact admmBridge_sum_ne_bot Finset.univ _ fun (i : L) _ ↦
      EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hg_bot i.1 (x.ofLp i)⟩
  have hR_bot : ∀ z : PiLp 2 (fun j : R ↦ X j.1), bipartiteRightErealObj gp z.ofLp ≠ ⊥ := by
    intro z; rw [bipartiteRightErealObj_def]
    exact admmBridge_sum_ne_bot Finset.univ _ fun (j : R) _ ↦
      EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hg_bot j.1 (z.ofLp j)⟩
  have hdom : ∃ (x : PiLp 2 (fun i : L ↦ X i.1)) (z : PiLp 2 (fun j : R ↦ X j.1)),
      bipartiteLeftErealObj gp x.ofLp ≠ ⊤ ∧ bipartiteRightErealObj gp z.ofLp ≠ ⊤ :=
    ⟨x₀, z₀,
      by rw [bipartiteLeftErealObj_def]
         exact admmBridge_sum_ne_top Finset.univ _
           (fun (i : L) _ ↦ EReal.add_ne_top (EReal.coe_ne_top _) (hx₀ i)),
      by rw [bipartiteRightErealObj_def]
         exact admmBridge_sum_ne_top Finset.univ _
           (fun (j : R) _ ↦ EReal.add_ne_top (EReal.coe_ne_top _) (hz₀ j))⟩
  have hpf := hsad.primal_feasible hL_bot hR_bot hdom
  let p := bipartiteToTwoBlockProblem hLR gp (fun _ ↦ Set.univ)
  have hcon_eq : ∀ (x : ∀ i : L, X i.1) (z : ∀ j : R, X j.1),
      (bipartiteLeftCLM hLR Q) (WithLp.toLp 2 x) +
          (bipartiteRightCLM hLR Q) (WithLp.toLp 2 z) = WithLp.toLp 2 b ↔
        p.A x + p.B z = p.b := by
    intro x z
    have hA : (bipartiteLeftCLM hLR Q) (WithLp.toLp 2 x) = p.A x := by
      apply WithLp.ofLp_injective 2; funext e; simp [p, gp]
    have hB : (bipartiteRightCLM hLR Q) (WithLp.toLp 2 z) = p.B z := by
      apply WithLp.ofLp_injective 2; funext e; simp [p, gp]
    have hb : WithLp.toLp 2 b = p.b := by
      apply WithLp.ofLp_injective 2; funext e; simp [p, gp]
    rw [hA, hB, hb]
  refine ⟨(bipartiteEreal_isOptimal_iff hLR gp xStar.ofLp zStar.ofLp).mp ⟨?_, fun x' z' hcon' ↦ ?_⟩,
    fun ρ hρ ↦ hsad.augLagrangian_saddle hL_bot hR_bot hdom hρ⟩
  · exact (hcon_eq xStar.ofLp zStar.ofLp).mp hpf.2.2.2.2
  · have hcon'' := (hcon_eq x' z').mpr hcon'
    exact hsad.primal_optimal hL_bot hR_bot hdom hcon''

end PiLpProblem

end BipartitePiLpOperators

end Papers.arxiv_2603_19417
