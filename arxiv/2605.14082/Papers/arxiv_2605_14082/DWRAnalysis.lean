module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aashutosh Sharma, Andreas Bartel, Manuel
   Schaller, "Goal-Oriented Time Adaptivity for Linear Port-Hamiltonian Differential-Algebraic
   Equations of Index 1", arXiv:2605.14082, https://arxiv.org/abs/2605.14082. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14082.Defs
public import Papers.arxiv_2605_14082.ContinuousSystem
public import Papers.arxiv_2605_14082.ContinuousAdjoint
public import Papers.arxiv_2605_14082.DiscretePrimal
public import Papers.arxiv_2605_14082.DiscreteAdjoint
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# A Posteriori Error Estimation and DWR Identity (Section 4.1)

This module formalizes Section 4.1 of Sharma, Bartel, and Schaller (`arXiv:2605.14082`):
* Broken dG(0) residual form `𝒜_dG`, broken reduced QoI `𝒥`, Lagrangian `ℒ`, primal and dual
  residuals `ρ`, `ρ*` (`eq:lagrangian`, `eq:residuals-def`).
* Exact trapezoidal-rule remainder identity (`trapezoidal_remainder_identity`), Theorem 4.1
  (`thm:error-rep`, `eq:DWR-identity`) on both `BrokenH1 G r` (`theorem_dwr_error_rep`) and
  actual continuous primal/adjoint solutions (`isWeakSol_dgResidualForm_eq_zero`,
  `isStrongAdjointSol_dgBilinearForm_eq`, `theorem_dwr_error_rep_of_sol`), and the uniform cubic
  remainder scaling (`cubic_remainder_bound`).
* Lemma 4.2 (`lem:explicit-primal`), Lemma 4.3 (`lem:explicit-dual`), and Erratum 4
  (`dual_residual_literal_sign_counterexample`).

Section 4.2 (piecewise-linear adjoint reconstruction, computable/algebraic indicators, and
Algorithm 1 Dörfler marking) is formalized in `Papers.arxiv_2605_14082.DWREstimator`. All
results use standard Lean axioms only.
-/

namespace Papers.arxiv_2605_14082
open Matrix MeasureTheory
open scoped InnerProductSpace BigOperators
public section
variable {n m r N : ℕ} {T : ℝ}
/-! ### 1. Broken dG(0) Residual Form, Broken QoI, and Lagrangian (Eqs. (37)–(38)) -/
/-- Previous-interval left limit `v(t_i⁻)` for `i > 0`, and initial datum `x₁₀` at `i = 0`. -/
def prevLim {N r : ℕ} {T : ℝ} {G : TimeGrid N T} (x₁₀ : StateVec r)
    (v : BrokenH1 G r) (i : Fin N) : StateVec r :=
  if h : 0 < i.val then v.leftLim ⟨i.val - 1, by omega⟩ else x₁₀
theorem prevLim_def {N r : ℕ} {T : ℝ} {G : TimeGrid N T} (x₁₀ : StateVec r) (v : BrokenH1 G r)
    (i : Fin N) : prevLim x₁₀ v i =
      if h : 0 < i.val then v.leftLim ⟨i.val - 1, by omega⟩ else x₁₀ := by rfl
/-- Previous discrete value `x_k^{i-1}` for `i > 0`, and `x₁₀` at `i = 0`. -/
def prevDiscrete {N r : ℕ} (x₁₀ : StateVec r) (xk : DiscreteSpace N r) (i : Fin N) : StateVec r :=
  if h : 0 < i.val then xk ⟨i.val - 1, by omega⟩ else x₁₀
theorem prevDiscrete_def {N r : ℕ} (x₁₀ : StateVec r) (xk : DiscreteSpace N r) (i : Fin N) :
    prevDiscrete x₁₀ xk i = if h : 0 < i.val then xk ⟨i.val - 1, by omega⟩ else x₁₀ := by rfl
@[simp] theorem prevLim_ofDiscrete {N r : ℕ} {T : ℝ} (G : TimeGrid N T) (x₁₀ : StateVec r)
    (xk : DiscreteSpace N r) (i : Fin N) :
    prevLim x₁₀ (BrokenH1.ofDiscrete G xk) i = prevDiscrete x₁₀ xk i := by
  rw [prevLim_def, prevDiscrete_def]; split_ifs <;> simp
/-- Broken dG(0) primal residual form `𝒜_dG(v)(w)` on `BrokenH1 G r` with initial coupling. -/
noncomputable def dgResidualForm (red : ReducedPHSystem r) (G : TimeGrid N T) (x₁₀ : StateVec r)
    (F : ℝ → StateVec r) (v w : BrokenH1 G r) : ℝ :=
  (∑ i : Fin N, ∫ t in G.nodes i.castSucc..G.nodes i.succ,
      ⟪matApply red.E₁₁ (v.deriv i t) + matApply red.S (v.piece i t) - F t, w.piece i t⟫_ℝ) +
    ∑ i : Fin N, ⟪matApply red.E₁₁ (v.rightLim i - prevLim x₁₀ v i), w.rightLim i⟫_ℝ
theorem dgResidualForm_def (red : ReducedPHSystem r) (G : TimeGrid N T) (x₁₀ : StateVec r)
    (F : ℝ → StateVec r) (v w : BrokenH1 G r) :
    dgResidualForm red G x₁₀ F v w = (∑ i : Fin N, ∫ t in G.nodes i.castSucc..G.nodes i.succ,
        ⟪matApply red.E₁₁ (v.deriv i t) + matApply red.S (v.piece i t) - F t, w.piece i t⟫_ℝ) +
      ∑ i : Fin N, ⟪matApply red.E₁₁ (v.rightLim i - prevLim x₁₀ v i), w.rightLim i⟫_ℝ := by rfl
/-- Linear part (Fréchet derivative) `𝒜_dG'(v, w)` of `dgResidualForm` on `BrokenH1 G r`. -/
noncomputable def dgBilinearForm (red : ReducedPHSystem r) (G : TimeGrid N T)
    (v w : BrokenH1 G r) : ℝ :=
  brokenBilinearForm red G v w +
    ∑ i : Fin N, ⟪matApply red.E₁₁ (v.rightLim i - prevLim 0 v i), w.rightLim i⟫_ℝ
theorem dgBilinearForm_def (red : ReducedPHSystem r) (G : TimeGrid N T) (v w : BrokenH1 G r) :
    dgBilinearForm red G v w = brokenBilinearForm red G v w +
      ∑ i : Fin N, ⟪matApply red.E₁₁ (v.rightLim i - prevLim 0 v i), w.rightLim i⟫_ℝ := by rfl
private lemma restrict_memLp {q : ℕ} (G : TimeGrid N T) {f : ℝ → StateVec q}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 T))) (i : Fin N) :
    MemLp f 2 (volume.restrict (Set.Ioc (G.nodes i.castSucc) (G.nodes i.succ))) :=
  hf.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc (G.node_nonneg i.castSucc)
    (G.node_le_T i.succ)) le_rfl)
private lemma memLp_matApply_dwr {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) {μ : Measure ℝ}
    {f : ℝ → StateVec q} (hf : MemLp f 2 μ) : MemLp (fun s => matApply M (f s)) 2 μ := by
  let L := M.toEuclideanLin.toContinuousLinearMap
  rw [show (fun s => matApply M (f s)) = L ∘ f by ext s i; rw [matApply_def]; rfl]
  exact L.comp_memLp' hf
private lemma intervalIntegrable_inner_dwr {q : ℕ} {a b : ℝ} (hab : a ≤ b) {f g : ℝ → StateVec q}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc a b)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc a b))) :
    IntervalIntegrable (fun t => ⟪f t, g t⟫_ℝ) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr <| (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => abs_real_inner_le_norm (f t) (g t))
private lemma intervalIntegrable_dgInt (red : ReducedPHSystem r) (G : TimeGrid N T)
    (v w : BrokenH1 G r) (i : Fin N) : IntervalIntegrable (fun t =>
      ⟪matApply red.E₁₁ (v.deriv i t) + matApply red.S (v.piece i t), w.piece i t⟫_ℝ)
      volume (G.nodes i.castSucc) (G.nodes i.succ) := by
  have hab := G.node_le_succ i; simpa only [Pi.add_apply] using intervalIntegrable_inner_dwr hab
    ((memLp_matApply_dwr red.E₁₁ (isH1On_def _ _ _ _ ▸ v.h1 i).1).add
      (memLp_matApply_dwr red.S ((v.h1 i).memLp hab))) ((w.h1 i).memLp hab)
private lemma intervalIntegrable_F_piece (G : TimeGrid N T) {F : ℝ → StateVec r}
    (hF : MemLp F 2 (volume.restrict (Set.Ioc 0 T))) (w : BrokenH1 G r) (i : Fin N) :
    IntervalIntegrable (fun t => ⟪F t, w.piece i t⟫_ℝ) volume (G.nodes i.castSucc)
      (G.nodes i.succ) := intervalIntegrable_inner_dwr (G.node_le_succ i)
        (restrict_memLp G hF i) ((w.h1 i).memLp (G.node_le_succ i))
/-- For globally `H¹` `x` with `x 0 = x₁₀`, all jumps vanish and `dgResidualForm = residualForm`. -/
theorem dgResidualForm_ofH1 (red : ReducedPHSystem r) (G : TimeGrid N T) (x₁₀ : StateVec r)
    {F x x' w w' : ℝ → StateVec r} (hx : IsH1On 0 T x x') (hx0 : x 0 = x₁₀)
    (hw : IsH1On 0 T w w') (hF : MemLp F 2 (volume.restrict (Set.Ioc 0 T))) :
    dgResidualForm red G x₁₀ F (BrokenH1.ofH1 G hx) (BrokenH1.ofH1 G hw) =
      residualForm red T F x x' w := by
  have hjp : ∑ i : Fin N, ⟪matApply red.E₁₁ ((BrokenH1.ofH1 G hx).rightLim i -
        prevLim x₁₀ (BrokenH1.ofH1 G hx) i), (BrokenH1.ofH1 G hw).rightLim i⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [prevLim_def]; simp only [BrokenH1.ofH1_rightLim, BrokenH1.ofH1_leftLim]; split_ifs with h
      · rw [show (⟨i.val - 1, by omega⟩ : Fin N).succ = i.castSucc by ext; simp; omega]; simp
      · rw [show i.castSucc = 0 by ext; simp; omega, G.node_zero, hx0]; simp
  rw [dgResidualForm_def, residualForm_def, hjp, add_zero]
  simp only [BrokenH1.ofH1_piece, BrokenH1.ofH1_deriv]; refine G.sum_intervalIntegral fun i => by
    simpa only [inner_sub_left, BrokenH1.ofH1_piece, BrokenH1.ofH1_deriv] using
      (intervalIntegrable_dgInt red G (BrokenH1.ofH1 G hx) (BrokenH1.ofH1 G hw) i).sub
        (intervalIntegrable_F_piece G hF (BrokenH1.ofH1 G hw) i)
/-- Exact difference identity `𝒜_dG(v)(w) - 𝒜_dG(u)(w) = 𝒜_dG'(v - u, w)`. -/
theorem dgResidualForm_sub (red : ReducedPHSystem r) (G : TimeGrid N T) (x₁₀ : StateVec r)
    {F : ℝ → StateVec r} (hF : MemLp F 2 (volume.restrict (Set.Ioc 0 T))) (v u w : BrokenH1 G r) :
    dgResidualForm red G x₁₀ F v w - dgResidualForm red G x₁₀ F u w =
      dgBilinearForm red G (v.sub u) w := by
  rw [dgResidualForm_def, dgResidualForm_def, dgBilinearForm_def, brokenBilinearForm_def,
    add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · have hv := (intervalIntegrable_dgInt red G v w i).sub (intervalIntegrable_F_piece G hF w i)
    have hu := (intervalIntegrable_dgInt red G u w i).sub (intervalIntegrable_F_piece G hF w i)
    simp_rw [← inner_sub_left] at hv hu; rw [← intervalIntegral.integral_sub hv hu]
    exact intervalIntegral.integral_congr fun t _ => by
      simp only [BrokenH1.sub_deriv, BrokenH1.sub_piece, matApply_sub, inner_sub_left,
        inner_add_left]; ring
  · rw [prevLim_def, prevLim_def, prevLim_def]
    split_ifs <;> simp only [BrokenH1.sub_rightLim, BrokenH1.sub_leftLim, sub_zero, matApply_sub,
      inner_sub_left] <;> ring
/-- Linearity of `dgBilinearForm` in its first argument (`sub`). -/
theorem dgBilinearForm_sub_left (red : ReducedPHSystem r) (G : TimeGrid N T)
    (v₁ v₂ w : BrokenH1 G r) :
    dgBilinearForm red G (v₁.sub v₂) w = dgBilinearForm red G v₁ w - dgBilinearForm red G v₂ w := by
  have h := dgResidualForm_sub red G 0 (memLp_const 0) v₁ v₂ w
  have hz : ∀ u, dgResidualForm red G 0 (fun _ => 0) u w = dgBilinearForm red G u w :=
    fun u => by rw [dgResidualForm_def, dgBilinearForm_def, brokenBilinearForm_def]; simp
  rw [hz v₁, hz v₂] at h; exact h.symm
/-- Linearity of `dgResidualForm` in its second argument (`sub`). -/
theorem dgResidualForm_sub_right (red : ReducedPHSystem r) (G : TimeGrid N T) (x₁₀ : StateVec r)
    {F : ℝ → StateVec r} (hF : MemLp F 2 (volume.restrict (Set.Ioc 0 T)))
    (v w₁ w₂ : BrokenH1 G r) : dgResidualForm red G x₁₀ F v (w₁.sub w₂) =
      dgResidualForm red G x₁₀ F v w₁ - dgResidualForm red G x₁₀ F v w₂ := by
  rw [dgResidualForm_def, dgResidualForm_def, dgResidualForm_def, add_sub_add_comm,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => by simp [inner_sub_right])
  have h1 := (intervalIntegrable_dgInt red G v w₁ i).sub (intervalIntegrable_F_piece G hF w₁ i)
  have h2 := (intervalIntegrable_dgInt red G v w₂ i).sub (intervalIntegrable_F_piece G hF w₂ i)
  simp_rw [← inner_sub_left] at h1 h2; rw [← intervalIntegral.integral_sub h1 h2]
  exact intervalIntegral.integral_congr fun t _ => by simp [inner_sub_right]
/-- On `DiscreteSpace N r`, `dgResidualForm` vanishes on all `φk ∈ X_k` iff `IsPrimalDG0Sol`. -/
theorem dgResidualForm_ofDiscrete_eq_zero_iff (red : ReducedPHSystem r) (G : TimeGrid N T)
    (x₁₀ : StateVec r) {F : ℝ → StateVec r} (hF : MemLp F 2 (volume.restrict (Set.Ioc 0 T)))
    (xk : DiscreteSpace N r) : (∀ φk : DiscreteSpace N r, dgResidualForm red G x₁₀ F
        (BrokenH1.ofDiscrete G xk) (BrokenH1.ofDiscrete G φk) = 0) ↔
      IsPrimalDG0Sol red G x₁₀ F xk := by
  have heval : ∀ φk : DiscreteSpace N r,
      dgResidualForm red G x₁₀ F (BrokenH1.ofDiscrete G xk) (BrokenH1.ofDiscrete G φk) =
        ∑ i : Fin N, ⟪matApply red.E₁₁ (xk i) + G.step i • matApply red.S (xk i) -
            (matApply red.E₁₁ (prevDiscrete x₁₀ xk i) +
              ∫ t in G.nodes i.castSucc..G.nodes i.succ, F t), φk i⟫_ℝ := fun φk => by
    rw [dgResidualForm_def, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    have hFi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (G.node_le_succ i)).mpr
      ((restrict_memLp G hF i).integrable one_le_two)
    have hpull : ∫ t in G.nodes i.castSucc..G.nodes i.succ, ⟪F t, φk i⟫_ℝ =
        ⟪∫ t in G.nodes i.castSucc..G.nodes i.succ, F t, φk i⟫_ℝ := by
      simpa only [innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ (φk i)).intervalIntegral_comp_comm hFi
    have hFi_in : IntervalIntegrable (fun t => ⟪F t, φk i⟫_ℝ) volume (G.nodes i.castSucc)
        (G.nodes i.succ) := by simpa only [BrokenH1.ofDiscrete_piece] using
          intervalIntegrable_F_piece G hF (BrokenH1.ofDiscrete G φk) i
    simp only [BrokenH1.ofDiscrete_deriv, BrokenH1.ofDiscrete_piece, BrokenH1.ofDiscrete_rightLim,
      prevLim_ofDiscrete, matApply_zero, zero_add]; simp_rw [inner_sub_left]
    rw [intervalIntegral.integral_sub intervalIntegrable_const hFi_in,
      intervalIntegral.integral_const, smul_eq_mul, hpull, ← TimeGrid.step_def]
    simp only [matApply_sub, inner_sub_left, inner_add_left, inner_smul_left, conj_trivial]; ring
  rw [isPrimalDG0Sol_iff]; refine ⟨fun h i => ?_, fun h φk => ?_⟩
  · let res := matApply red.E₁₁ (xk i) + G.step i • matApply red.S (xk i) -
      (matApply red.E₁₁ (prevDiscrete x₁₀ xk i) + ∫ t in G.nodes i.castSucc..G.nodes i.succ, F t)
    have h0 := h (fun j => if j = i then res else 0)
    rw [heval, Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (by simp)] at h0
    simp only [↓reduceIte] at h0; change ⟪res, res⟫_ℝ = 0 at h0
    rw [inner_self_eq_zero] at h0; dsimp only [res] at h0; rw [prevDiscrete_def] at h0
    exact sub_eq_zero.mp h0
  · rw [heval]; exact Finset.sum_eq_zero fun i _ => by
      rw [h i, ← prevDiscrete_def, sub_self, inner_zero_left]
/-- Broken local energy-balance residual `𝒢_i(v)` on `BrokenH1 G r` (Eq. (34)). -/
noncomputable def brokenLocalResidual {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (x₁₀ : StateVec r) (u : ℝ → StateVec m) (v : BrokenH1 G r)
    (i : Fin N) : ℝ :=
  (∫ t in G.nodes i.castSucc..G.nodes i.succ, ks.powerImbalance (u t) (v.piece i t)) +
    ks.toReduced.reducedH (v.leftLim i) - ks.toReduced.reducedH (prevLim x₁₀ v i)
theorem brokenLocalResidual_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (x₁₀ : StateVec r) (u : ℝ → StateVec m) (v : BrokenH1 G r) (i : Fin N) :
    brokenLocalResidual ks G x₁₀ u v i = (∫ t in G.nodes i.castSucc..G.nodes i.succ,
        ks.powerImbalance (u t) (v.piece i t)) + ks.toReduced.reducedH (v.leftLim i) -
      ks.toReduced.reducedH (prevLim x₁₀ v i) := by rfl
/-- Broken reduced goal functional `𝒥(v) = ∑_i (𝒢_i(v))²` on `BrokenH1 G r`. -/
noncomputable def brokenReducedQoI {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (x₁₀ : StateVec r) (u : ℝ → StateVec m) (v : BrokenH1 G r) : ℝ :=
  ∑ i : Fin N, (brokenLocalResidual ks G x₁₀ u v i) ^ 2
theorem brokenReducedQoI_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (x₁₀ : StateVec r) (u : ℝ → StateVec m) (v : BrokenH1 G r) :
    brokenReducedQoI ks G x₁₀ u v = ∑ i : Fin N, (brokenLocalResidual ks G x₁₀ u v i) ^ 2 := by rfl
/-- On globally `H¹` `x` with `x 0 = x₁₀`, `brokenReducedQoI` agrees with `ks.reducedQoI`. -/
theorem brokenReducedQoI_ofH1 {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (x₁₀ : StateVec r) (u : ℝ → StateVec m) {x x' : ℝ → StateVec r}
    (hx : IsH1On 0 T x x') (hx0 : x 0 = x₁₀) :
    brokenReducedQoI ks G x₁₀ u (BrokenH1.ofH1 G hx) = ks.reducedQoI G u x := by
  rw [brokenReducedQoI_def, ks.reducedQoI_def]
  refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
  rw [brokenLocalResidual_def, ks.localReducedResidual_def, prevLim_def]
  simp only [BrokenH1.ofH1_piece, BrokenH1.ofH1_leftLim]; split_ifs with h
  · rw [show (⟨i.val - 1, by omega⟩ : Fin N).succ = i.castSucc by ext; simp; omega]
  · rw [show i.castSucc = 0 by ext; simp; omega, G.node_zero, hx0]
/-- First directional derivative `𝒢_i'(v)(w)` of `brokenLocalResidual` on `BrokenH1 G r`. -/
noncomputable def dBrokenLocalResidual {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (u : ℝ → StateVec m) (v w : BrokenH1 G r) (i : Fin N) : ℝ :=
  (∫ t in G.nodes i.castSucc..G.nodes i.succ,
      ⟪ks.gradPowerImbalance (u t) (v.piece i t), w.piece i t⟫_ℝ) +
    ⟪matApply ks.E₁₁ (v.leftLim i), w.leftLim i⟫_ℝ - if h : 0 < i.val then
      ⟪matApply ks.E₁₁ (v.leftLim ⟨i.val - 1, by omega⟩), w.leftLim ⟨i.val - 1, by omega⟩⟫_ℝ
    else 0
theorem dBrokenLocalResidual_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (u : ℝ → StateVec m) (v w : BrokenH1 G r) (i : Fin N) :
    dBrokenLocalResidual ks G u v w i = (∫ t in G.nodes i.castSucc..G.nodes i.succ,
        ⟪ks.gradPowerImbalance (u t) (v.piece i t), w.piece i t⟫_ℝ) +
      ⟪matApply ks.E₁₁ (v.leftLim i), w.leftLim i⟫_ℝ - if h : 0 < i.val then
        ⟪matApply ks.E₁₁ (v.leftLim ⟨i.val - 1, by omega⟩), w.leftLim ⟨i.val - 1, by omega⟩⟫_ℝ
      else 0 := by rfl
/-- Pure quadratic part `q_i(e)` of `𝒢_i(v + s e)` in `s²`. -/
noncomputable def qBrokenLocalResidual {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (e : BrokenH1 G r) (i : Fin N) : ℝ :=
  (∫ t in G.nodes i.castSucc..G.nodes i.succ, ⟪matApply ks.qSensitivity (e.piece i t),
      matApply sys.R (matApply ks.qSensitivity (e.piece i t))⟫_ℝ) +
    ks.toReduced.reducedH (e.leftLim i) - ks.toReduced.reducedH (prevLim 0 e i)
theorem qBrokenLocalResidual_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (e : BrokenH1 G r) (i : Fin N) :
    qBrokenLocalResidual ks G e i = (∫ t in G.nodes i.castSucc..G.nodes i.succ,
        ⟪matApply ks.qSensitivity (e.piece i t),
          matApply sys.R (matApply ks.qSensitivity (e.piece i t))⟫_ℝ) +
      ks.toReduced.reducedH (e.leftLim i) - ks.toReduced.reducedH (prevLim 0 e i) := by rfl
/-- First Gâteaux derivative `𝒥'(v)(w) = 2 ∑_i 𝒢_i(v) 𝒢_i'(v)(w)` of `brokenReducedQoI`. -/
noncomputable def dBrokenQoI {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (x₁₀ : StateVec r) (u : ℝ → StateVec m) (v w : BrokenH1 G r) : ℝ :=
  2 * ∑ i : Fin N, brokenLocalResidual ks G x₁₀ u v i * dBrokenLocalResidual ks G u v w i
theorem dBrokenQoI_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) (G : TimeGrid N T)
    (x₁₀ : StateVec r) (u : ℝ → StateVec m) (v w : BrokenH1 G r) :
    dBrokenQoI ks G x₁₀ u v w = 2 * ∑ i : Fin N,
      brokenLocalResidual ks G x₁₀ u v i * dBrokenLocalResidual ks G u v w i := by rfl
/-- Third Gâteaux derivative `𝒥'''(v)(e, e, e) = 12 ∑_i q_i(e) 𝒢_i'(v)(e)` (Theorem 4.1). -/
noncomputable def d3BrokenQoI {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (u : ℝ → StateVec m) (v e : BrokenH1 G r) : ℝ :=
  12 * ∑ i : Fin N, qBrokenLocalResidual ks G e i * dBrokenLocalResidual ks G u v e i
theorem d3BrokenQoI_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) (G : TimeGrid N T)
    (u : ℝ → StateVec m) (v e : BrokenH1 G r) : d3BrokenQoI ks G u v e =
      12 * ∑ i : Fin N, qBrokenLocalResidual ks G e i * dBrokenLocalResidual ks G u v e i := by rfl
/-- Discrete adjoint RHS vector `R_i` from Eq. (34) (`eq:discrete-source`), with `𝒢_N := 0`. -/
noncomputable def discreteAdjointSource {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (x₁₀ : StateVec r) (u : ℝ → StateVec m) (xk : DiscreteSpace N r) :
    DiscreteSpace N r := fun i =>
  (2 * brokenLocalResidual ks G x₁₀ u (BrokenH1.ofDiscrete G xk) i) •
      (∫ t in G.nodes i.castSucc..G.nodes i.succ, ks.gradPowerImbalance (u t) (xk i)) +
    (2 * (brokenLocalResidual ks G x₁₀ u (BrokenH1.ofDiscrete G xk) i - if h : i.val + 1 < N then
        brokenLocalResidual ks G x₁₀ u (BrokenH1.ofDiscrete G xk) ⟨i.val + 1, h⟩ else 0)) •
      matApply ks.E₁₁ (xk i)
theorem discreteAdjointSource_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (x₁₀ : StateVec r) (u : ℝ → StateVec m) (xk : DiscreteSpace N r) :
    discreteAdjointSource ks G x₁₀ u xk = fun i =>
      (2 * brokenLocalResidual ks G x₁₀ u (BrokenH1.ofDiscrete G xk) i) •
          (∫ t in G.nodes i.castSucc..G.nodes i.succ, ks.gradPowerImbalance (u t) (xk i)) +
        (2 * (brokenLocalResidual ks G x₁₀ u (BrokenH1.ofDiscrete G xk) i - if h : i.val + 1 < N
          then brokenLocalResidual ks G x₁₀ u (BrokenH1.ofDiscrete G xk) ⟨i.val + 1, h⟩ else 0)) •
          matApply ks.E₁₁ (xk i) := by rfl
private lemma memLp_x₂Hat_dwr {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) {a b : ℝ}
    {u : ℝ → StateVec m} {x₁ : ℝ → StateVec r} (hu : MemLp u 2 (volume.restrict (Set.Ioc a b)))
    (hx₁ : MemLp x₁ 2 (volume.restrict (Set.Ioc a b))) :
    MemLp (fun t => ks.x₂Hat (x₁ t) (u t)) 2 (volume.restrict (Set.Ioc a b)) := by
  rw [show (fun t => ks.x₂Hat (x₁ t) (u t)) = fun t => matApply (-ks.A₂₂⁻¹)
      ((fun s => matApply ks.A₂₁ (x₁ s)) t + (fun s => matApply ks.B₂ (u s)) t) by
    ext t i; rw [ks.x₂Hat_def, matApply_neg_matrix]]
  exact memLp_matApply_dwr _ ((memLp_matApply_dwr ks.A₂₁ hx₁).add (memLp_matApply_dwr ks.B₂ hu))
private lemma memLp_gradPowerImbalance_dwr {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    {a b : ℝ} {u : ℝ → StateVec m} {x₁ : ℝ → StateVec r}
    (hu : MemLp u 2 (volume.restrict (Set.Ioc a b)))
    (hx₁ : MemLp x₁ 2 (volume.restrict (Set.Ioc a b))) :
    MemLp (fun t => ks.gradPowerImbalance (u t) (x₁ t)) 2 (volume.restrict (Set.Ioc a b)) := by
  have hq := memLp_matApply_dwr sys.Q
    ((memLp_matApply_dwr ks.V hx₁).add (memLp_matApply_dwr ks.W (memLp_x₂Hat_dwr ks hu hx₁)))
  rw [show (fun t => ks.gradPowerImbalance (u t) (x₁ t)) =
      (fun t => -matApply ks.outputSensitivityᵀ (u t)) + fun t => (2 : ℝ) •
        matApply (ks.qSensitivityᵀ * sys.R) (matApply sys.Q (matApply ks.V (x₁ t) +
          matApply ks.W (ks.x₂Hat (x₁ t) (u t)))) by ext t i; rw [ks.gradPowerImbalance_def]; rfl]
  exact (memLp_matApply_dwr ks.outputSensitivityᵀ hu).neg.add
    ((memLp_matApply_dwr _ hq).const_smul (2 : ℝ))
private lemma intervalIntegrable_powerImbalance_dwr {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) {a b : ℝ} (hab : a ≤ b) {u : ℝ → StateVec m} {x₁ : ℝ → StateVec r}
    (hu : MemLp u 2 (volume.restrict (Set.Ioc a b)))
    (hx₁ : MemLp x₁ 2 (volume.restrict (Set.Ioc a b))) :
    IntervalIntegrable (fun t => ks.powerImbalance (u t) (x₁ t)) volume a b := by
  have hx₂ := memLp_x₂Hat_dwr ks hu hx₁
  have hy : MemLp (fun t => ks.reducedOutput (x₁ t) (u t)) 2 (volume.restrict (Set.Ioc a b)) := by
    rw [show (fun t => ks.reducedOutput (x₁ t) (u t)) =
        (fun t => matApply ks.B₁ᵀ (x₁ t)) + fun t => matApply ks.B₂ᵀ (ks.x₂Hat (x₁ t) (u t)) by
      ext t i; rw [ks.reducedOutput_def]; rfl]
    exact (memLp_matApply_dwr ks.B₁ᵀ hx₁).add (memLp_matApply_dwr ks.B₂ᵀ hx₂)
  have hq := memLp_matApply_dwr sys.Q
    ((memLp_matApply_dwr ks.V hx₁).add (memLp_matApply_dwr ks.W hx₂))
  rw [show (fun t => ks.powerImbalance (u t) (x₁ t)) =
      fun t => (-fun s => ⟪ks.reducedOutput (x₁ s) (u s), u s⟫_ℝ) t +
        ⟪matApply sys.Q (matApply ks.V (x₁ t) + matApply ks.W (ks.x₂Hat (x₁ t) (u t))),
          matApply sys.R (matApply sys.Q (matApply ks.V (x₁ t) +
            matApply ks.W (ks.x₂Hat (x₁ t) (u t))))⟫_ℝ by
    ext t; rw [ks.powerImbalance_def, ks.reducedDissipation_def]; rfl]
  exact (intervalIntegrable_inner_dwr hab hy hu).neg.add
    (intervalIntegrable_inner_dwr hab hq (memLp_matApply_dwr sys.R hq))
/-- Exact gradient verification (Eq. (34)): `dBrokenQoI` equals inner product against `R_i`. -/
theorem dBrokenQoI_ofDiscrete_eq_inner_source {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (x₁₀ : StateVec r) {u : ℝ → StateVec m}
    (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 T))) (xk φk : DiscreteSpace N r) :
    dBrokenQoI ks G x₁₀ u (BrokenH1.ofDiscrete G xk) (BrokenH1.ofDiscrete G φk) =
      ∑ i : Fin N, ⟪discreteAdjointSource ks G x₁₀ u xk i, φk i⟫_ℝ := by
  let g i := brokenLocalResidual ks G x₁₀ u (BrokenH1.ofDiscrete G xk) i
  have hshift : ∑ i : Fin N, g i * (if h : 0 < i.val then
        ⟪matApply ks.E₁₁ (xk ⟨i.val - 1, by omega⟩), φk ⟨i.val - 1, by omega⟩⟫_ℝ else 0) =
      ∑ i : Fin N, (if h : i.val + 1 < N then g ⟨i.val + 1, h⟩ else 0) *
        ⟪matApply ks.E₁₁ (xk i), φk i⟫_ℝ := by
    rcases N with _ | M; · simp
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, mul_zero, zero_add,
      show ¬ (Fin.last M).val + 1 < M + 1 by simp, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [Fin.val_succ, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel,
        show j.castSucc.val + 1 < M + 1 by simp [j.isLt]]; rfl
  have hint_pull : ∀ i : Fin N, ∫ t in G.nodes i.castSucc..G.nodes i.succ,
        ⟪ks.gradPowerImbalance (u t) (xk i), φk i⟫_ℝ =
      ⟪∫ t in G.nodes i.castSucc..G.nodes i.succ, ks.gradPowerImbalance (u t) (xk i), φk i⟫_ℝ :=
    fun i => by
      simpa only [innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ (φk i)).intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (G.node_le_succ i)).mpr
            ((memLp_gradPowerImbalance_dwr ks (restrict_memLp G hu i)
              (memLp_const (xk i))).integrable one_le_two))
  rw [dBrokenQoI_def, show ∑ i : Fin N, g i * dBrokenLocalResidual ks G u
        (BrokenH1.ofDiscrete G xk) (BrokenH1.ofDiscrete G φk) i =
      (∑ i : Fin N, g i * ⟪∫ t in G.nodes i.castSucc..G.nodes i.succ,
          ks.gradPowerImbalance (u t) (xk i), φk i⟫_ℝ) +
      (∑ i : Fin N, g i * ⟪matApply ks.E₁₁ (xk i), φk i⟫_ℝ) -
      ∑ i : Fin N, g i * (if h : 0 < i.val then
        ⟪matApply ks.E₁₁ (xk ⟨i.val - 1, by omega⟩), φk ⟨i.val - 1, by omega⟩⟫_ℝ else 0) by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [dBrokenLocalResidual_def]
      simp only [BrokenH1.ofDiscrete_piece, BrokenH1.ofDiscrete_leftLim, hint_pull]; ring,
    hshift, mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [discreteAdjointSource_def]; simp only [inner_add_left, inner_smul_left, conj_trivial]
  dsimp only [g]; ring
/-- **Lagrangian** `ℒ(v, z) = 𝒥(v) - 𝒜_dG(v)(z)` (Eq. (37), `eq:lagrangian`). -/
noncomputable def lagrangian {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (x₁₀ : StateVec r) (u : ℝ → StateVec m) (F : ℝ → StateVec r)
    (v z : BrokenH1 G r) : ℝ :=
  brokenReducedQoI ks G x₁₀ u v - dgResidualForm ks.toReduced G x₁₀ F v z
theorem lagrangian_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) (G : TimeGrid N T)
    (x₁₀ : StateVec r) (u : ℝ → StateVec m) (F : ℝ → StateVec r) (v z : BrokenH1 G r) :
    lagrangian ks G x₁₀ u F v z =
      brokenReducedQoI ks G x₁₀ u v - dgResidualForm ks.toReduced G x₁₀ F v z := by rfl
/-- **Primal residual** `ρ(x_k)(w) = -𝒜_dG(x_k)(w)` (Eq. (38), `eq:residuals-def`). -/
noncomputable def primalResidual (red : ReducedPHSystem r) (G : TimeGrid N T) (x₁₀ : StateVec r)
    (F : ℝ → StateVec r) (xk : DiscreteSpace N r) (w : BrokenH1 G r) : ℝ :=
  -dgResidualForm red G x₁₀ F (BrokenH1.ofDiscrete G xk) w
theorem primalResidual_def (red : ReducedPHSystem r) (G : TimeGrid N T) (x₁₀ : StateVec r)
    (F : ℝ → StateVec r) (xk : DiscreteSpace N r) (w : BrokenH1 G r) :
    primalResidual red G x₁₀ F xk w =
      -dgResidualForm red G x₁₀ F (BrokenH1.ofDiscrete G xk) w := by rfl
/-- **Dual residual** `ρ*(x_k, z_k)(v) = 𝒥'(x_k)(v) - 𝒜_dG'(v, z_k)` (Eq. (38)). -/
noncomputable def dualResidual {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (x₁₀ : StateVec r) (u : ℝ → StateVec m) (xk zk : DiscreteSpace N r)
    (v : BrokenH1 G r) : ℝ := dBrokenQoI ks G x₁₀ u (BrokenH1.ofDiscrete G xk) v -
      dgBilinearForm ks.toReduced G v (BrokenH1.ofDiscrete G zk)
theorem dualResidual_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) (G : TimeGrid N T)
    (x₁₀ : StateVec r) (u : ℝ → StateVec m) (xk zk : DiscreteSpace N r) (v : BrokenH1 G r) :
    dualResidual ks G x₁₀ u xk zk v = dBrokenQoI ks G x₁₀ u (BrokenH1.ofDiscrete G xk) v -
      dgBilinearForm ks.toReduced G v (BrokenH1.ofDiscrete G zk) := by rfl
/-- `IsDiscreteAdjointSol` is equivalent to vanishing of `dualResidual` on all `ψk ∈ X_k`. -/
theorem dualResidual_ofDiscrete_eq_zero_iff {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (x₁₀ : StateVec r) {u : ℝ → StateVec m}
    (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 T))) (xk zk : DiscreteSpace N r) :
    (∀ ψk : DiscreteSpace N r, dualResidual ks G x₁₀ u xk zk (BrokenH1.ofDiscrete G ψk) = 0) ↔
      IsDiscreteAdjointSol ks.toReduced G (discreteAdjointSource ks G x₁₀ u xk) zk := by
  have hbil : ∀ ψk : DiscreteSpace N r,
      dgBilinearForm ks.toReduced G (BrokenH1.ofDiscrete G ψk) (BrokenH1.ofDiscrete G zk) =
        ∑ i : Fin N, ⟪ψk i, adjointBlockOp ks.toReduced G zk i⟫_ℝ := fun ψk => by
    rw [← inner_primalBlockOp_eq_adjointBlockOp ks.toReduced G ψk zk, dgBilinearForm_def,
      brokenBilinearForm_def, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [primalBlockOp_def]; simp only [BrokenH1.ofDiscrete_deriv, BrokenH1.ofDiscrete_piece,
      BrokenH1.ofDiscrete_rightLim, prevLim_ofDiscrete, prevDiscrete_def, matApply_zero, zero_add,
      intervalIntegral.integral_const, smul_eq_mul, ← TimeGrid.step_def, matApply_add_matrix,
      matApply_smul_matrix, matApply_sub, inner_add_left, inner_sub_left, inner_smul_left,
      conj_trivial]; split_ifs <;> simp <;> ring
  rw [isDiscreteAdjointSol_def]; refine ⟨fun h => funext fun i => ?_, fun h ψk => ?_⟩
  · let d := discreteAdjointSource ks G x₁₀ u xk i - adjointBlockOp ks.toReduced G zk i
    have h0 := h (fun j => if j = i then d else 0)
    rw [dualResidual_def, dBrokenQoI_ofDiscrete_eq_inner_source ks G x₁₀ hu xk, hbil,
      ← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (by simp)]
      at h0
    simp only [↓reduceIte] at h0; rw [real_inner_comm d, ← inner_sub_right,
      show discreteAdjointSource ks G x₁₀ u xk i - adjointBlockOp ks.toReduced G zk i = d from rfl,
      inner_self_eq_zero] at h0; exact (sub_eq_zero.mp h0).symm
  · rw [dualResidual_def, dBrokenQoI_ofDiscrete_eq_inner_source ks G x₁₀ hu xk, hbil, h,
      Finset.sum_congr rfl fun i _ => real_inner_comm _ (ψk i), sub_self]

/-! ### 2. Trapezoidal Rule Remainder Identity and Theorem 4.1 (`thm:error-rep`) -/
/-- **Exact trapezoidal-rule remainder identity** for any `C³` scalar function on `[0, 1]`:
`Φ(1) - Φ(0) = (1/2) (Φ'(0) + Φ'(1)) + (1/2) ∫₀¹ Φ'''(s) s (s - 1) ds`. -/
theorem trapezoidal_remainder_identity {Φ Φ' Φ'' Φ''' : ℝ → ℝ}
    (h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Φ (Φ' s) s)
    (h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Φ' (Φ'' s) s)
    (h3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Φ'' (Φ''' s) s)
    (hcont3 : ContinuousOn Φ''' (Set.Icc (0 : ℝ) 1)) : Φ 1 - Φ 0 = (1 / 2 : ℝ) * (Φ' 0 + Φ' 1) +
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, Φ''' s * (s * (s - 1)) := by
  have hu : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hi1 : IntervalIntegrable Φ' volume 0 1 := ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    fun s hs => (h2 s hs).continuousAt.continuousWithinAt
  have hi2 : IntervalIntegrable Φ'' volume 0 1 := ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    fun s hs => (h3 s hs).continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => h1 s (hu ▸ hs)) hi1
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := fun s : ℝ => s - 1 / 2)
    (u' := fun _ => (1 : ℝ)) (v := Φ') (v' := Φ'')
    (fun s _ => (hasDerivAt_id' s).sub_const (1 / 2)) (fun s hs => h2 s (hu ▸ hs))
    intervalIntegrable_const hi2
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun s : ℝ => (1 / 2 : ℝ) * (s * (s - 1))) (u' := fun s => s - 1 / 2)
    (v := Φ'') (v' := Φ''') (fun s _ => by
      convert ((hasDerivAt_id' s).fun_mul ((hasDerivAt_id' s).sub_const 1)).const_mul (1 / 2)
        using 1; ring) (fun s hs => h3 s (hu ▸ hs))
    ((continuous_id.sub continuous_const).intervalIntegrable 0 1)
    (hcont3.intervalIntegrable_of_Icc zero_le_one)
  simp only [one_mul, mul_zero, sub_self, zero_mul, zero_sub] at hibp1 hibp2; rw [hftc] at hibp1
  rw [show ∫ s in (0 : ℝ)..1, (1 / 2 : ℝ) * (s * (s - 1)) * Φ''' s =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, Φ''' s * (s * (s - 1)) by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ => by ring] at hibp2; linarith
private lemma brokenLocalResidual_line_poly {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (x₁₀ : StateVec r) {u : ℝ → StateVec m}
    (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 T))) (v e : BrokenH1 G r) (i : Fin N) (s : ℝ) :
    brokenLocalResidual ks G x₁₀ u (v.add (e.smul s)) i = brokenLocalResidual ks G x₁₀ u v i +
      dBrokenLocalResidual ks G u v e i * s + qBrokenLocalResidual ks G e i * s ^ 2 := by
  have hab := G.node_le_succ i; have hu_i := restrict_memLp G hu i
  have hv_i := (v.h1 i).memLp hab; have he_i := (e.h1 i).memLp hab
  have hEt : ks.E₁₁ᵀ = ks.E₁₁ := ks.posDef_E₁₁.isHermitian.eq
  have hH_add : ∀ x d : StateVec r, ks.toReduced.reducedH (x + s • d) =
      ks.toReduced.reducedH x + s * ⟪matApply ks.E₁₁ x, d⟫_ℝ +
        s ^ 2 * ks.toReduced.reducedH d := fun x d => by
    rw [ReducedPHSystem.reducedH_def, ReducedPHSystem.reducedH_def, ReducedPHSystem.reducedH_def,
      ks.toReduced_E₁₁, energyNormSq_add ks.posDef_E₁₁.isHermitian x (s • d),
      show ⟪matApply ks.E₁₁ (s • d), x⟫_ℝ = s * ⟪matApply ks.E₁₁ x, d⟫_ℝ by
        rw [matApply_smul, inner_smul_left, conj_trivial, inner_matApply_left, hEt,
          real_inner_comm], show energyNormSq ks.E₁₁ (s • d) = s ^ 2 * energyNormSq ks.E₁₁ d by
        rw [energyNormSq_def, energyNormSq_def, matApply_smul, inner_smul_left, inner_smul_right,
          conj_trivial]; ring]; ring
  rw [brokenLocalResidual_def, brokenLocalResidual_def, dBrokenLocalResidual_def,
    qBrokenLocalResidual_def, show prevLim x₁₀ (v.add (e.smul s)) i =
      prevLim x₁₀ v i + s • prevLim 0 e i by rw [prevLim_def, prevLim_def, prevLim_def]; split_ifs
        <;> simp]
  simp only [BrokenH1.add_piece, BrokenH1.smul_piece, BrokenH1.add_leftLim, BrokenH1.smul_leftLim]
  simp_rw [show ∀ t : ℝ, ks.powerImbalance (u t) (v.piece i t + s • e.piece i t) =
      (ks.powerImbalance (u t) (v.piece i t) +
        s * ⟪ks.gradPowerImbalance (u t) (v.piece i t), e.piece i t⟫_ℝ) +
        s ^ 2 * ⟪matApply ks.qSensitivity (e.piece i t),
          matApply sys.R (matApply ks.qSensitivity (e.piece i t))⟫_ℝ from fun t => by
    rw [ks.powerImbalance_add (u t) (v.piece i t) (s • e.piece i t), inner_smul_right,
      matApply_smul, matApply_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring]
  have h0 := intervalIntegrable_powerImbalance_dwr ks hab hu_i hv_i
  have h1 := intervalIntegrable_inner_dwr hab (memLp_gradPowerImbalance_dwr ks hu_i hv_i) he_i
  have h2 := intervalIntegrable_inner_dwr hab (memLp_matApply_dwr ks.qSensitivity he_i)
    (memLp_matApply_dwr sys.R (memLp_matApply_dwr ks.qSensitivity he_i))
  rw [intervalIntegral.integral_add (h0.add (h1.const_mul s)) (h2.const_mul (s ^ 2)),
    intervalIntegral.integral_add h0 (h1.const_mul s), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hH_add (v.leftLim i) (e.leftLim i),
    hH_add (prevLim x₁₀ v i) (prevLim 0 e i),
    show ⟪matApply ks.E₁₁ (prevLim x₁₀ v i), prevLim 0 e i⟫_ℝ = if h : 0 < i.val then
        ⟪matApply ks.E₁₁ (v.leftLim ⟨i.val - 1, by omega⟩), e.leftLim ⟨i.val - 1, by omega⟩⟫_ℝ
      else 0 by rw [prevLim_def, prevLim_def]; split_ifs <;> simp]; ring
private lemma dBrokenLocalResidual_line {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) {u : ℝ → StateVec m} (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 T)))
    (v e : BrokenH1 G r) (i : Fin N) (s : ℝ) :
    dBrokenLocalResidual ks G u (v.add (e.smul s)) e i =
      dBrokenLocalResidual ks G u v e i + 2 * qBrokenLocalResidual ks G e i * s := by
  have hab := G.node_le_succ i; have hu_i := restrict_memLp G hu i
  have hv_i := (v.h1 i).memLp hab; have he_i := (e.h1 i).memLp hab
  have hRt : sys.Rᵀ = sys.R := sys.posSemidef_R.isHermitian.eq
  have hgrad_add : ∀ t : ℝ,
      ⟪ks.gradPowerImbalance (u t) (v.piece i t + s • e.piece i t), e.piece i t⟫_ℝ =
        ⟪ks.gradPowerImbalance (u t) (v.piece i t), e.piece i t⟫_ℝ +
          (2 * s) * ⟪matApply ks.qSensitivity (e.piece i t),
            matApply sys.R (matApply ks.qSensitivity (e.piece i t))⟫_ℝ := fun t => by
    rw [ks.gradPowerImbalance_def, ks.gradPowerImbalance_def,
      show matApply sys.Q (matApply ks.V (v.piece i t + s • e.piece i t) +
          matApply ks.W (ks.x₂Hat (v.piece i t + s • e.piece i t) (u t))) =
        matApply sys.Q (matApply ks.V (v.piece i t) + matApply ks.W (ks.x₂Hat (v.piece i t) (u t)))
          + s • matApply ks.qSensitivity (e.piece i t) by
        simp only [ks.x₂Hat_def, ks.qSensitivity_def, Matrix.mul_sub, matApply_sub_matrix,
          matApply_add, matApply_smul, matApply_neg, matApply_mul, smul_sub]; abel]
    simp only [matApply_add, matApply_smul, inner_add_left, inner_smul_left, conj_trivial,
      matApply_mul, inner_matApply_left, Matrix.transpose_transpose, hRt]; ring
  rw [dBrokenLocalResidual_def, dBrokenLocalResidual_def, qBrokenLocalResidual_def]
  simp only [BrokenH1.add_piece, BrokenH1.smul_piece, BrokenH1.add_leftLim, BrokenH1.smul_leftLim,
    hgrad_add]
  rw [intervalIntegral.integral_add
      (intervalIntegrable_inner_dwr hab (memLp_gradPowerImbalance_dwr ks hu_i hv_i) he_i)
      ((intervalIntegrable_inner_dwr hab (memLp_matApply_dwr ks.qSensitivity he_i)
        (memLp_matApply_dwr sys.R (memLp_matApply_dwr ks.qSensitivity he_i))).const_mul (2 * s)),
    intervalIntegral.integral_const_mul, matApply_add, matApply_smul, inner_add_left,
    inner_smul_left, conj_trivial, ReducedPHSystem.reducedH_def, ReducedPHSystem.reducedH_def,
    ks.toReduced_E₁₁, energyNormSq_def, energyNormSq_def, prevLim_def]
  split_ifs
  · simp only [matApply_add, matApply_smul, inner_add_left, inner_smul_left, conj_trivial]; ring
  · simp only [matApply_zero, inner_zero_left]; ring
/-- **Theorem 4.1 (`thm:error-rep`, Eq. (39), `eq:DWR-identity`)**:
Exact DWR error representation for the quartic goal functional `𝒥` on `BrokenH1 G r`. -/
theorem theorem_dwr_error_rep {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (x₁₀ : StateVec r) {u : ℝ → StateVec m} {F : ℝ → StateVec r}
    (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 T)))
    (hF : MemLp F 2 (volume.restrict (Set.Ioc 0 T)))
    (x₁ z : BrokenH1 G r) (xk zk : DiscreteSpace N r)
    (hx₁ : ∀ w : BrokenH1 G r, dgResidualForm ks.toReduced G x₁₀ F x₁ w = 0)
    (hz : ∀ w : BrokenH1 G r, dgBilinearForm ks.toReduced G w z = dBrokenQoI ks G x₁₀ u x₁ w)
    (hxk : ∀ φk : DiscreteSpace N r,
      primalResidual ks.toReduced G x₁₀ F xk (BrokenH1.ofDiscrete G φk) = 0)
    (hzk : ∀ ψk : DiscreteSpace N r,
      dualResidual ks G x₁₀ u xk zk (BrokenH1.ofDiscrete G ψk) = 0) (φk ψk : DiscreteSpace N r) :
    let e := x₁.sub (BrokenH1.ofDiscrete G xk)
    brokenReducedQoI ks G x₁₀ u x₁ - brokenReducedQoI ks G x₁₀ u (BrokenH1.ofDiscrete G xk) =
      (1 / 2 : ℝ) * primalResidual ks.toReduced G x₁₀ F xk (z.sub (BrokenH1.ofDiscrete G φk)) +
      (1 / 2 : ℝ) * dualResidual ks G x₁₀ u xk zk (x₁.sub (BrokenH1.ofDiscrete G ψk)) +
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
        d3BrokenQoI ks G u ((BrokenH1.ofDiscrete G xk).add (e.smul s)) e * (s * (s - 1)) := by
  intro e; let xkB := BrokenH1.ofDiscrete G xk; let g₀ i := brokenLocalResidual ks G x₁₀ u xkB i
  let g₁ i := dBrokenLocalResidual ks G u xkB e i; let g₂ i := qBrokenLocalResidual ks G e i
  let Φ (s : ℝ) := brokenReducedQoI ks G x₁₀ u (xkB.add (e.smul s))
  let Φ' (s : ℝ) := ∑ i : Fin N, 2 * (g₀ i + g₁ i * s + g₂ i * s ^ 2) * (g₁ i + 2 * g₂ i * s)
  let Φ'' (s : ℝ) := ∑ i : Fin N,
    (2 * (g₁ i + 2 * g₂ i * s) ^ 2 + 4 * g₂ i * (g₀ i + g₁ i * s + g₂ i * s ^ 2))
  let Φ''' (s : ℝ) := ∑ i : Fin N, 12 * g₂ i * (g₁ i + 2 * g₂ i * s)
  have hΦ_eq : Φ = fun s => ∑ i : Fin N, (g₀ i + g₁ i * s + g₂ i * s ^ 2) ^ 2 := funext fun s => by
    rw [show Φ s = brokenReducedQoI ks G x₁₀ u (xkB.add (e.smul s)) from rfl, brokenReducedQoI_def]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (· ^ 2) (brokenLocalResidual_line_poly ks G x₁₀ hu xkB e i s)
  have hq_d : ∀ (i : Fin N) (s : ℝ), HasDerivAt (fun t : ℝ => g₀ i + g₁ i * t + g₂ i * t ^ 2)
      (g₁ i + 2 * g₂ i * s) s := fun i s => by
    convert ((hasDerivAt_const s (g₀ i)).fun_add ((hasDerivAt_id' s).const_mul (g₁ i))).fun_add
      ((hasDerivAt_pow 2 s).const_mul (g₂ i)) using 1; ring
  have hl_d : ∀ (i : Fin N) (s : ℝ), HasDerivAt (fun t : ℝ => g₁ i + 2 * g₂ i * t) (2 * g₂ i) s :=
    fun i s => by
      convert (hasDerivAt_const s (g₁ i)).fun_add ((hasDerivAt_id' s).const_mul (2 * g₂ i)) using 1
      ring
  have htrap := trapezoidal_remainder_identity (Φ := Φ) (Φ' := Φ') (Φ'' := Φ'') (Φ''' := Φ''')
    (fun s _ => by
      rw [hΦ_eq]; refine HasDerivAt.fun_sum fun i _ => ?_
      convert (hq_d i s).fun_pow 2 using 1; norm_num)
    (fun s _ => HasDerivAt.fun_sum fun i _ => by
      convert ((hq_d i s).const_mul 2).fun_mul (hl_d i s) using 1; ring)
    (fun s _ => HasDerivAt.fun_sum fun i _ => by
      convert (((hl_d i s).fun_pow 2).const_mul 2).fun_add ((hq_d i s).const_mul (4 * g₂ i)) using 1
      norm_num; ring) (by fun_prop : Continuous Φ''').continuousOn
  have hp1 : (xkB.add (e.smul 1)).piece = x₁.piece ∧ (xkB.add (e.smul 1)).leftLim = x₁.leftLim :=
    ⟨by funext i t; simp [e, xkB], by funext i; simp [e, xkB]⟩
  have hΦ_congr : ∀ {s : ℝ} {v : BrokenH1 G r}, (xkB.add (e.smul s)).piece = v.piece →
      (xkB.add (e.smul s)).leftLim = v.leftLim → Φ s = brokenReducedQoI ks G x₁₀ u v :=
    fun hp hl => by
      rw [show Φ _ = brokenReducedQoI ks G x₁₀ u _ from rfl, brokenReducedQoI_def,
        brokenReducedQoI_def]
      exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (by
        rw [brokenLocalResidual_def, brokenLocalResidual_def, prevLim_def, prevLim_def, hp, hl])
  have hΦ'0 : Φ' 0 = dualResidual ks G x₁₀ u xk zk (x₁.sub (BrokenH1.ofDiscrete G ψk)) := by
    have hbil0 : dgBilinearForm ks.toReduced G e (BrokenH1.ofDiscrete G zk) = 0 := by
      rw [← dgResidualForm_sub ks.toReduced G x₁₀ hF x₁ xkB (BrokenH1.ofDiscrete G zk), hx₁]
      have hzk0 := hxk zk; rw [primalResidual_def, neg_eq_zero] at hzk0; rw [hzk0, sub_self]
    have hsub_d : ∀ w₁ w₂ : BrokenH1 G r, dualResidual ks G x₁₀ u xk zk (w₁.sub w₂) =
        dualResidual ks G x₁₀ u xk zk w₁ - dualResidual ks G x₁₀ u xk zk w₂ := fun w₁ w₂ => by
      rw [dualResidual_def, dualResidual_def, dualResidual_def,
        dgBilinearForm_sub_left ks.toReduced G w₁ w₂,
        show dBrokenQoI ks G x₁₀ u xkB (w₁.sub w₂) =
            dBrokenQoI ks G x₁₀ u xkB w₁ - dBrokenQoI ks G x₁₀ u xkB w₂ by
          rw [dBrokenQoI_def, dBrokenQoI_def, dBrokenQoI_def, ← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_; rw [← mul_sub]; congr 1
          have hab := G.node_le_succ i
          have hgi := memLp_gradPowerImbalance_dwr ks (restrict_memLp G hu i) ((xkB.h1 i).memLp hab)
          have hint_sub : ∫ t in G.nodes i.castSucc..G.nodes i.succ,
                ⟪ks.gradPowerImbalance (u t) (xkB.piece i t), (w₁.sub w₂).piece i t⟫_ℝ =
              (∫ t in G.nodes i.castSucc..G.nodes i.succ,
                ⟪ks.gradPowerImbalance (u t) (xkB.piece i t), w₁.piece i t⟫_ℝ) -
              ∫ t in G.nodes i.castSucc..G.nodes i.succ,
                ⟪ks.gradPowerImbalance (u t) (xkB.piece i t), w₂.piece i t⟫_ℝ := by
            rw [← intervalIntegral.integral_sub (intervalIntegrable_inner_dwr hab hgi
              ((w₁.h1 i).memLp hab)) (intervalIntegrable_inner_dwr hab hgi ((w₂.h1 i).memLp hab))]
            exact intervalIntegral.integral_congr fun t _ => by simp [inner_sub_right]
          rw [dBrokenLocalResidual_def, dBrokenLocalResidual_def, dBrokenLocalResidual_def,
            hint_sub]
          split_ifs <;> simp only [BrokenH1.sub_leftLim, inner_sub_right] <;> ring]; ring
    rw [show Φ' 0 = dBrokenQoI ks G x₁₀ u xkB e by
        rw [dBrokenQoI_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      ← sub_zero (dBrokenQoI ks G x₁₀ u xkB e), ← hbil0, ← dualResidual_def,
      hsub_d x₁ xkB, hsub_d x₁ (BrokenH1.ofDiscrete G ψk), hzk xk, hzk ψk]
  have hΦ'1 : Φ' 1 = primalResidual ks.toReduced G x₁₀ F xk (z.sub (BrokenH1.ofDiscrete G φk)) := by
    have hdd1 : Φ' 1 = dBrokenQoI ks G x₁₀ u x₁ e := by
      rw [dBrokenQoI_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      have hl1 := brokenLocalResidual_line_poly ks G x₁₀ hu xkB e i 1
      have hd1i := dBrokenLocalResidual_line ks G hu xkB e i 1
      rw [brokenLocalResidual_def, prevLim_def, hp1.1, hp1.2, ← prevLim_def,
        ← brokenLocalResidual_def] at hl1
      rw [dBrokenLocalResidual_def, hp1.1, hp1.2, ← dBrokenLocalResidual_def] at hd1i
      dsimp only [g₀, g₁, g₂]; rw [hl1, hd1i]; ring
    rw [hdd1, ← hz e, ← dgResidualForm_sub ks.toReduced G x₁₀ hF x₁ xkB z, hx₁, zero_sub,
      ← primalResidual_def, show primalResidual ks.toReduced G x₁₀ F xk
          (z.sub (BrokenH1.ofDiscrete G φk)) = primalResidual ks.toReduced G x₁₀ F xk z -
          primalResidual ks.toReduced G x₁₀ F xk (BrokenH1.ofDiscrete G φk) by
        rw [primalResidual_def, primalResidual_def, primalResidual_def,
          dgResidualForm_sub_right ks.toReduced G x₁₀ hF]; ring, hxk φk, sub_zero]
  rw [hΦ_congr (s := 0) (v := xkB) (by funext i t; simp) (by funext i; simp),
    hΦ_congr (s := 1) (v := x₁) hp1.1 hp1.2, hΦ'0, hΦ'1] at htrap
  rw [htrap, intervalIntegral.integral_congr fun s _ => by
    rw [show Φ''' s = d3BrokenQoI ks G u (xkB.add (e.smul s)) e by
      rw [d3BrokenQoI_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [dBrokenLocalResidual_line ks G hu xkB e i s]; dsimp only [g₁, g₂]; ring]]; ring

/-- Any continuous weak primal solution `x₁` (`IsWeakSol`) satisfies the broken dG(0) residual
equation `dgResidualForm red G x₁₀ F (BrokenH1.ofH1 G hx₁) w = 0` for every `w ∈ Z`. -/
theorem isWeakSol_dgResidualForm_eq_zero (red : ReducedPHSystem r) (G : TimeGrid N T)
    (x₁₀ : StateVec r) {F x₁ x₁' : ℝ → StateVec r}
    (hF : MemLp F 2 (volume.restrict (Set.Ioc 0 T)))
    (hsol : red.IsWeakSol T x₁₀ F x₁ x₁') (w : BrokenH1 G r) :
    dgResidualForm red G x₁₀ F (BrokenH1.ofH1 G (ReducedPHSystem.isWeakSol_iff.mp hsol).1) w =
      0 := by
  rcases ReducedPHSystem.isWeakSol_iff.mp hsol with ⟨hx₁, hx₀, hweak⟩
  have hjp : ∑ i : Fin N, ⟪matApply red.E₁₁ ((BrokenH1.ofH1 G hx₁).rightLim i -
        prevLim x₁₀ (BrokenH1.ofH1 G hx₁) i), w.rightLim i⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [prevLim_def]; simp only [BrokenH1.ofH1_rightLim, BrokenH1.ofH1_leftLim]; split_ifs with h
      · rw [show (⟨i.val - 1, by omega⟩ : Fin N).succ = i.castSucc by ext; simp; omega]; simp
      · rw [show i.castSucc = 0 by exact Fin.ext (by simp; omega), G.node_zero, hx₀]; simp
  rw [dgResidualForm_def, hjp, add_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  let a := G.nodes i.castSucc; let b := G.nodes i.succ; have hab := G.node_le_succ i
  let φ : ℝ → StateVec r := Set.indicator (Set.Ioc a b) (w.piece i)
  have hsub : Set.Ioc a b ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc (G.node_nonneg _) (G.node_le_T _)
  have hw_lp : MemLp (w.piece i) 2 (volume.restrict (Set.Ioc a b)) := (w.h1 i).memLp hab
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ((w.h1 i).continuousOn hab)
  have hmeas : AEStronglyMeasurable φ (volume.restrict (Set.Ioc 0 T)) := by
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
    exact hw_lp.aestronglyMeasurable
  have hφ_lp : MemLp φ 2 (volume.restrict (Set.Ioc 0 T)) :=
    MemLp.of_bound hmeas (max C 0) (Filter.Eventually.of_forall fun t => by
      dsimp only [φ, Set.indicator]; split_ifs with ht
      · exact (hC t (Set.Ioc_subset_Icc_self ht)).trans (le_max_left _ _)
      · rw [norm_zero]; exact le_max_right _ _)
  have hind_eq : ∀ g : ℝ → StateVec r, ∫ t in (0 : ℝ)..T, ⟪g t, φ t⟫_ℝ =
      ∫ t in a..b, ⟪g t, w.piece i t⟫_ℝ := fun g => by
    rw [intervalIntegral.integral_of_le G.T_nonneg, intervalIntegral.integral_of_le hab,
      show (fun t => ⟪g t, φ t⟫_ℝ) = Set.indicator (Set.Ioc a b) (fun t => ⟪g t, w.piece i t⟫_ℝ)
        by ext t; dsimp only [φ, Set.indicator]; split_ifs <;> simp,
      setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
  have heq := hweak φ hφ_lp
  rw [hind_eq, hind_eq] at heq
  simp only [BrokenH1.ofH1_deriv, BrokenH1.ofH1_piece]
  have hi1 : IntervalIntegrable (fun t => ⟪matApply red.E₁₁ (x₁' t) + matApply red.S (x₁ t),
      w.piece i t⟫_ℝ) volume a b := by
    simpa only [BrokenH1.ofH1_deriv, BrokenH1.ofH1_piece] using
      intervalIntegrable_dgInt red G (BrokenH1.ofH1 G hx₁) w i
  have hi2 : IntervalIntegrable (fun t => ⟪F t, w.piece i t⟫_ℝ) volume a b :=
    intervalIntegrable_F_piece G hF w i
  rw [show (fun t => ⟪matApply red.E₁₁ (x₁' t) + matApply red.S (x₁ t) - F t, w.piece i t⟫_ℝ) =
      fun t => ⟪matApply red.E₁₁ (x₁' t) + matApply red.S (x₁ t), w.piece i t⟫_ℝ -
        ⟪F t, w.piece i t⟫_ℝ by ext t; exact inner_sub_left _ _ _,
    intervalIntegral.integral_sub hi1 hi2, heq, sub_self]

/-- Any strong continuous adjoint solution `z` (`IsStrongAdjointSol`) solves the broken adjoint
variational equation `dgBilinearForm ks.toReduced G w z = dBrokenQoI ks G x₁₀ u
(BrokenH1.ofH1 G hx₁) w` for every `w ∈ Z`. -/
theorem isStrongAdjointSol_dgBilinearForm_eq {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (hN : 0 < N) (x₁₀ : StateVec r) {u : ℝ → StateVec m}
    {x₁ x₁' : ℝ → StateVec r} (hx₁ : IsH1On 0 T x₁ x₁') (hx₀ : x₁ 0 = x₁₀) {z : BrokenH1 G r}
    (hz : IsStrongAdjointSol ks G hN u x₁ z) (w : BrokenH1 G r) :
    dgBilinearForm ks.toReduced G w z = dBrokenQoI ks G x₁₀ u (BrokenH1.ofH1 G hx₁) w := by
  rcases N with _ | M; · omega
  rcases isStrongAdjointSol_iff.mp hz with ⟨hz_ode, hz_jmp, hz_term⟩
  have hEt : ks.E₁₁ᵀ = ks.E₁₁ := ks.posDef_E₁₁.isHermitian.eq
  have hterm : ∀ i : Fin (M + 1),
      ∫ t in G.nodes i.castSucc..G.nodes i.succ,
          ⟪matApply ks.E₁₁ (w.deriv i t) + matApply ks.S (w.piece i t), z.piece i t⟫_ℝ =
        (∫ t in G.nodes i.castSucc..G.nodes i.succ,
          ⟪w.piece i t, -matApply ks.E₁₁ (z.deriv i t) + matApply ks.Sᵀ (z.piece i t)⟫_ℝ) +
        (⟪w.leftLim i, matApply ks.E₁₁ (z.leftLim i)⟫_ℝ -
          ⟪w.rightLim i, matApply ks.E₁₁ (z.rightLim i)⟫_ℝ) := fun i => by
    let a := G.nodes i.castSucc; let b := G.nodes i.succ; have hab := G.node_le_succ i
    have hw_i := w.h1 i; have hz_i := z.h1 i
    have hibp := IsH1On.integral_inner_add_integral_inner hab ks.E₁₁ hw_i hz_i
    have hL : ∫ t in a..b,
          ⟪matApply ks.E₁₁ (w.deriv i t) + matApply ks.S (w.piece i t), z.piece i t⟫_ℝ =
        (∫ t in a..b, ⟪matApply ks.E₁₁ (w.deriv i t), z.piece i t⟫_ℝ) +
          ∫ t in a..b, ⟪matApply ks.S (w.piece i t), z.piece i t⟫_ℝ := by
      simp_rw [inner_add_left]
      exact intervalIntegral.integral_add
        (intervalIntegrable_inner_dwr hab (memLp_matApply_dwr ks.E₁₁ (isH1On_def _ _ _ _ ▸ hw_i).1)
          (hz_i.memLp hab))
        (intervalIntegrable_inner_dwr hab (memLp_matApply_dwr ks.S (hw_i.memLp hab))
          (hz_i.memLp hab))
    have hR : ∫ t in a..b,
          ⟪w.piece i t, -matApply ks.E₁₁ (z.deriv i t) + matApply ks.Sᵀ (z.piece i t)⟫_ℝ =
        -(∫ t in a..b, ⟪matApply ks.E₁₁ (w.piece i t), z.deriv i t⟫_ℝ) +
          ∫ t in a..b, ⟪matApply ks.S (w.piece i t), z.piece i t⟫_ℝ := by
      simp_rw [inner_add_right]
      rw [intervalIntegral.integral_add
        (by
          simpa only [Pi.neg_apply] using intervalIntegrable_inner_dwr hab (hw_i.memLp hab)
            (memLp_matApply_dwr ks.E₁₁ (isH1On_def _ _ _ _ ▸ hz_i).1).neg)
        (intervalIntegrable_inner_dwr hab (hw_i.memLp hab)
          (memLp_matApply_dwr ks.Sᵀ (hz_i.memLp hab)))]
      congr 1
      · rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun t _ => by
          rw [inner_neg_right, inner_matApply_left, hEt]
      · exact intervalIntegral.integral_congr fun t _ => (inner_matApply_left _ _ _).symm
    rw [← z.leftLim_def i, ← z.rightLim_def i, ← w.leftLim_def i, ← w.rightLim_def i] at hibp
    rw [show ⟪matApply ks.E₁₁ (w.leftLim i), z.leftLim i⟫_ℝ =
        ⟪w.leftLim i, matApply ks.E₁₁ (z.leftLim i)⟫_ℝ by rw [inner_matApply_left, hEt],
      show ⟪matApply ks.E₁₁ (w.rightLim i), z.rightLim i⟫_ℝ =
        ⟪w.rightLim i, matApply ks.E₁₁ (z.rightLim i)⟫_ℝ by rw [inner_matApply_left, hEt]] at hibp
    rw [hL, hR]; linarith
  have hjp_lhs : ∑ i : Fin (M + 1),
      ⟪matApply ks.E₁₁ (w.rightLim i - prevLim 0 w i), z.rightLim i⟫_ℝ =
      (∑ i : Fin (M + 1), ⟪w.rightLim i, matApply ks.E₁₁ (z.rightLim i)⟫_ℝ) -
        ∑ i : Fin M, ⟪w.leftLim i.castSucc, matApply ks.E₁₁ (z.rightLim i.succ)⟫_ℝ := by
    have hsplit : ∑ i : Fin (M + 1), ⟪prevLim 0 w i, matApply ks.E₁₁ (z.rightLim i)⟫_ℝ =
        ∑ i : Fin M, ⟪w.leftLim i.castSucc, matApply ks.E₁₁ (z.rightLim i.succ)⟫_ℝ := by
      rw [Fin.sum_univ_succ]; simp only [prevLim_def, Fin.val_zero, lt_self_iff_false, ↓reduceDIte,
        inner_zero_left, zero_add, Fin.val_succ, Nat.zero_lt_succ, Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun i _ => rfl
    simp_rw [matApply_sub, inner_sub_left, inner_matApply_left, hEt]
    rw [Finset.sum_sub_distrib, hsplit]
  have hbd_L : ∑ i : Fin (M + 1), ⟪w.leftLim i, matApply ks.E₁₁ (z.leftLim i)⟫_ℝ =
      (∑ i : Fin M, ⟪w.leftLim i.castSucc, matApply ks.E₁₁ (z.leftLim i.castSucc)⟫_ℝ) +
        ⟪w.leftLim (Fin.last M), matApply ks.E₁₁ (z.leftLim (Fin.last M))⟫_ℝ :=
    Fin.sum_univ_castSucc _
  have hj_sub : (∑ i : Fin M, ⟪w.leftLim i.castSucc, matApply ks.E₁₁ (z.leftLim i.castSucc)⟫_ℝ) -
      (∑ i : Fin M, ⟪w.leftLim i.castSucc, matApply ks.E₁₁ (z.rightLim i.succ)⟫_ℝ) =
      -(∑ i : Fin M, ⟪w.leftLim i.castSucc, matApply ks.E₁₁ (z.jump i.val (by omega))⟫_ℝ) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [z.jump_def, show (⟨i.val + 1, by omega⟩ : Fin (M + 1)) = i.succ from Fin.ext rfl,
      show (⟨i.val, by omega⟩ : Fin (M + 1)) = i.castSucc from Fin.ext rfl,
      matApply_sub, inner_sub_right]
    ring
  have hlhs : dgBilinearForm ks.toReduced G w z =
      (∑ i : Fin (M + 1), ∫ t in G.nodes i.castSucc..G.nodes i.succ,
        ⟪w.piece i t, -matApply ks.E₁₁ (z.deriv i t) + matApply ks.Sᵀ (z.piece i t)⟫_ℝ) +
      ⟪w.leftLim (Fin.last M), matApply ks.E₁₁ (z.leftLim (Fin.last M))⟫_ℝ -
      ∑ i : Fin M, ⟪w.leftLim i.castSucc, matApply ks.E₁₁ (z.jump i.val (by omega))⟫_ℝ := by
    rw [dgBilinearForm_def, brokenBilinearForm_def, ks.toReduced_E₁₁, ks.toReduced_S,
      Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hjp_lhs, hbd_L]
    linarith [hj_sub]
  have hode_int : ∀ i : Fin (M + 1), ∫ t in G.nodes i.castSucc..G.nodes i.succ,
        ⟪w.piece i t, -matApply ks.E₁₁ (z.deriv i t) + matApply ks.Sᵀ (z.piece i t)⟫_ℝ =
      2 * ks.localReducedResidual G u x₁ i * ∫ t in G.nodes i.castSucc..G.nodes i.succ,
        ⟪ks.gradPowerImbalance (u t) (x₁ t), w.piece i t⟫_ℝ := fun i => by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (G.node_le_succ i),
      intervalIntegral.integral_of_le (G.node_le_succ i)]
    refine integral_congr_ae ?_
    filter_upwards [hz_ode i] with t ht
    rw [ht, adjointForcing_def, inner_smul_right, real_inner_comm]
  have hterm_eq : ⟪w.leftLim (Fin.last M), matApply ks.E₁₁ (z.leftLim (Fin.last M))⟫_ℝ =
      2 * ks.localReducedResidual G u x₁ (Fin.last M) *
        ⟪matApply ks.E₁₁ (x₁ (G.nodes (Fin.last M).succ)), w.leftLim (Fin.last M)⟫_ℝ := by
    have ht := hz_term
    rw [show (⟨M + 1 - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin (M + 1)) = Fin.last M by ext; simp]
      at ht
    rw [ht, adjointTerminal_def,
      show (⟨M + 1 - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin (M + 1)) = Fin.last M by ext; simp,
      Fin.succ_last, G.node_last, inner_smul_right, real_inner_comm]
  have hjmp_eq : ∑ i : Fin M, ⟪w.leftLim i.castSucc, matApply ks.E₁₁ (z.jump i.val (by omega))⟫_ℝ =
      ∑ i : Fin M, (2 * (ks.localReducedResidual G u x₁ i.succ -
          ks.localReducedResidual G u x₁ i.castSucc)) *
        ⟪matApply ks.E₁₁ (x₁ (G.nodes i.castSucc.succ)), w.leftLim i.castSucc⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hz_jmp i.val (by omega), adjointJump_def, inner_smul_right, real_inner_comm]
    rfl
  have hloc : ∀ i : Fin (M + 1),
      brokenLocalResidual ks G x₁₀ u (BrokenH1.ofH1 G hx₁) i =
        ks.localReducedResidual G u x₁ i := fun i => by
    rw [brokenLocalResidual_def, ks.localReducedResidual_def, prevLim_def]
    simp only [BrokenH1.ofH1_piece, BrokenH1.ofH1_leftLim]; split_ifs with h
    · rw [show (⟨i.val - 1, by omega⟩ : Fin (M + 1)).succ = i.castSucc by ext; simp; omega]
    · have hi0 : i = 0 := Fin.ext (Nat.eq_zero_of_not_pos h)
      rw [hi0, Fin.castSucc_zero, G.node_zero, hx₀]
  have hshift :
      (∑ i : Fin (M + 1), 2 * ks.localReducedResidual G u x₁ i *
          ⟪matApply ks.E₁₁ (x₁ (G.nodes i.succ)), w.leftLim i⟫_ℝ) -
      (∑ i : Fin (M + 1), 2 * ks.localReducedResidual G u x₁ i * (if h : 0 < i.val then
          ⟪matApply ks.E₁₁ (x₁ (G.nodes (⟨i.val - 1, by omega⟩ : Fin (M + 1)).succ)),
            w.leftLim ⟨i.val - 1, by omega⟩⟫_ℝ else 0)) =
      ⟪w.leftLim (Fin.last M), matApply ks.E₁₁ (z.leftLim (Fin.last M))⟫_ℝ -
        ∑ i : Fin M, ⟪w.leftLim i.castSucc, matApply ks.E₁₁ (z.jump i.val (by omega))⟫_ℝ := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, mul_zero, zero_add,
      Fin.val_succ, Nat.zero_lt_succ, Nat.add_sub_cancel]
    have hsum_eq :
        (∑ x : Fin M, 2 * ks.localReducedResidual G u x₁ x.castSucc *
            ⟪matApply ks.E₁₁ (x₁ (G.nodes x.castSucc.succ)), w.leftLim x.castSucc⟫_ℝ) -
        (∑ x : Fin M, 2 * ks.localReducedResidual G u x₁ x.succ *
            ⟪matApply ks.E₁₁ (x₁ (G.nodes (⟨x.val, by omega⟩ : Fin (M + 1)).succ)),
              w.leftLim ⟨x.val, by omega⟩⟫_ℝ) =
        -(∑ i : Fin M, (2 * (ks.localReducedResidual G u x₁ i.succ -
            ks.localReducedResidual G u x₁ i.castSucc)) *
          ⟪matApply ks.E₁₁ (x₁ (G.nodes i.castSucc.succ)), w.leftLim i.castSucc⟫_ℝ) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (⟨i.val, by omega⟩ : Fin (M + 1)) = i.castSucc from Fin.ext rfl]; ring
    linarith [hterm_eq, hjmp_eq, hsum_eq]
  rw [hlhs, dBrokenQoI_def, Finset.mul_sum, show ∑ i : Fin (M + 1),
      2 * (brokenLocalResidual ks G x₁₀ u (BrokenH1.ofH1 G hx₁) i *
        dBrokenLocalResidual ks G u (BrokenH1.ofH1 G hx₁) w i) =
      (∑ i : Fin (M + 1), 2 * ks.localReducedResidual G u x₁ i *
        ∫ t in G.nodes i.castSucc..G.nodes i.succ,
          ⟪ks.gradPowerImbalance (u t) (x₁ t), w.piece i t⟫_ℝ) +
      ((∑ i : Fin (M + 1), 2 * ks.localReducedResidual G u x₁ i *
          ⟪matApply ks.E₁₁ (x₁ (G.nodes i.succ)), w.leftLim i⟫_ℝ) -
        ∑ i : Fin (M + 1), 2 * ks.localReducedResidual G u x₁ i * (if h : 0 < i.val then
          ⟪matApply ks.E₁₁ (x₁ (G.nodes (⟨i.val - 1, by omega⟩ : Fin (M + 1)).succ)),
            w.leftLim ⟨i.val - 1, by omega⟩⟫_ℝ else 0)) by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hloc i, dBrokenLocalResidual_def]
    simp only [BrokenH1.ofH1_piece, BrokenH1.ofH1_leftLim]; split_ifs with h
    · rw [show (⟨i.val - 1, by omega⟩ : Fin (M + 1)).succ = i.castSucc by ext; simp; omega]; ring
    · ring]
  rw [hshift, Finset.sum_congr rfl fun i _ => hode_int i]; ring

/-- **End-to-end Theorem 4.1 (`thm:error-rep`) for continuous primal and adjoint solutions**:
for `(x₁, z)` solving `IsWeakSol` and `IsStrongAdjointSol` and `(xk, zk)` solving the primal and
adjoint dG(0) schemes, the QoI error `J(x₁) - J(x_k)` decomposes into primal residual, dual
residual, and cubic remainder. -/
theorem theorem_dwr_error_rep_of_sol {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (hN : 0 < N) (x₁₀ : StateVec r) {u : ℝ → StateVec m}
    {F x₁ x₁' : ℝ → StateVec r}
    (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 T)))
    (hF : MemLp F 2 (volume.restrict (Set.Ioc 0 T)))
    (hsol : ks.toReduced.IsWeakSol T x₁₀ F x₁ x₁') {z : BrokenH1 G r}
    (hz : IsStrongAdjointSol ks G hN u x₁ z) {xk zk : DiscreteSpace N r}
    (hxk : IsPrimalDG0Sol ks.toReduced G x₁₀ F xk)
    (hzk : IsDiscreteAdjointSol ks.toReduced G (discreteAdjointSource ks G x₁₀ u xk) zk)
    (φk ψk : DiscreteSpace N r) :
    let hx₁ := (ReducedPHSystem.isWeakSol_iff.mp hsol).1
    let e := (BrokenH1.ofH1 G hx₁).sub (BrokenH1.ofDiscrete G xk)
    ks.reducedQoI G u x₁ - brokenReducedQoI ks G x₁₀ u (BrokenH1.ofDiscrete G xk) =
      (1 / 2 : ℝ) * primalResidual ks.toReduced G x₁₀ F xk (z.sub (BrokenH1.ofDiscrete G φk)) +
      (1 / 2 : ℝ) * dualResidual ks G x₁₀ u xk zk
        ((BrokenH1.ofH1 G hx₁).sub (BrokenH1.ofDiscrete G ψk)) +
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
        d3BrokenQoI ks G u ((BrokenH1.ofDiscrete G xk).add (e.smul s)) e * (s * (s - 1)) := by
  intro hx₁ e
  have hsol' := ReducedPHSystem.isWeakSol_iff.mp hsol
  rw [← brokenReducedQoI_ofH1 ks G x₁₀ u hx₁ hsol'.2.1]
  exact theorem_dwr_error_rep ks G x₁₀ hu hF (BrokenH1.ofH1 G hx₁) z xk zk
    (isWeakSol_dgResidualForm_eq_zero ks.toReduced G x₁₀ hF hsol)
    (isStrongAdjointSol_dgBilinearForm_eq ks G hN x₁₀ hx₁ hsol'.2.1 hz)
    (fun φ => by
      rw [primalResidual_def, neg_eq_zero]
      exact (dgResidualForm_ofDiscrete_eq_zero_iff ks.toReduced G x₁₀ hF xk).mpr hxk φ)
    ((dualResidual_ofDiscrete_eq_zero_iff ks G x₁₀ hu xk zk).mpr hzk) φk ψk

/-- Broken energy-type norm squared on `BrokenH1 G r` combining subinterval `L²` norms and left
nodal values `v(t_{i+1}⁻)`. -/
noncomputable def brokenNormSq (G : TimeGrid N T) (v : BrokenH1 G r) : ℝ :=
  (∑ i : Fin N, ∫ t in G.nodes i.castSucc..G.nodes i.succ, ‖v.piece i t‖ ^ 2) +
    ∑ i : Fin N, ‖v.leftLim i‖ ^ 2
theorem brokenNormSq_def (G : TimeGrid N T) (v : BrokenH1 G r) : brokenNormSq G v =
    (∑ i : Fin N, ∫ t in G.nodes i.castSucc..G.nodes i.succ, ‖v.piece i t‖ ^ 2) +
      ∑ i : Fin N, ‖v.leftLim i‖ ^ 2 := by rfl
theorem brokenNormSq_nonneg (G : TimeGrid N T) (v : BrokenH1 G r) : 0 ≤ brokenNormSq G v :=
  add_nonneg (Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg (G.node_le_succ i)
    fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
/-- Broken norm `‖v‖_Z = √(brokenNormSq G v)` on `BrokenH1 G r`. -/
noncomputable def brokenNorm (G : TimeGrid N T) (v : BrokenH1 G r) : ℝ :=
  Real.sqrt (brokenNormSq G v)
theorem brokenNorm_def (G : TimeGrid N T) (v : BrokenH1 G r) :
    brokenNorm G v = Real.sqrt (brokenNormSq G v) := by rfl
theorem brokenNorm_nonneg (G : TimeGrid N T) (v : BrokenH1 G r) : 0 ≤ brokenNorm G v :=
  Real.sqrt_nonneg _
private lemma cs_intervalIntegral {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun t => f t ^ 2) volume a b)
    (hg : IntervalIntegrable (fun t => g t ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun t => |f t * g t|) volume a b) : ∫ t in a..b, |f t * g t| ≤
      Real.sqrt (∫ t in a..b, f t ^ 2) * Real.sqrt (∫ t in a..b, g t ^ 2) := by
  set A := ∫ t in a..b, f t ^ 2; set B := ∫ t in a..b, g t ^ 2; set I := ∫ t in a..b, |f t * g t|
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _
  have hq : ∀ c : ℝ, 0 ≤ c ^ 2 * A - 2 * c * I + B := fun c => by
    have hnn : 0 ≤ ∫ t in a..b, (c ^ 2 * f t ^ 2 - 2 * c * |f t * g t| + g t ^ 2) :=
      intervalIntegral.integral_nonneg hab fun t _ => by
        rw [abs_mul]; nlinarith [sq_nonneg (c * |f t| - |g t|), sq_abs (f t), sq_abs (g t)]
    rwa [intervalIntegral.integral_add ((hf.const_mul _).sub (hfg.const_mul _)) hg,
      intervalIntegral.integral_sub (hf.const_mul _) (hfg.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
  by_cases hA0 : A = 0
  · suffices I = 0 by rw [this]; positivity
    by_contra hne; have hpos : 0 < I := lt_of_le_of_ne hI (Ne.symm hne)
    have hbad := hq ((B + 1) / (2 * I))
    rw [hA0, mul_zero, zero_sub, show 2 * ((B + 1) / (2 * I)) * I = B + 1 by
      field_simp [hpos.ne']] at hbad; linarith
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0); have hmin := hq (I / A)
    rw [show (I / A) ^ 2 * A - 2 * (I / A) * I = -(I ^ 2 / A) by
      field_simp [hApos.ne']; ring] at hmin
    rw [← Real.sqrt_mul hA, ← Real.sqrt_sq hI]
    exact Real.sqrt_le_sqrt (((div_le_iff₀ hApos).mp (by linarith)).trans_eq (mul_comm B A))
/-- **Cubic scaling of the DWR remainder `ℛ^{(3)}`** (Theorem 4.1, `O(‖e‖_X³)`):
there exists `C ≥ 0` depending only on `ks` such that
`|(1/2) ∫₀¹ 𝒥'''(x_k + s e)(e, e, e) s (s - 1) ds| ≤ C (‖u‖_{L²} + ‖x_k‖_Z + ‖e‖_Z) ‖e‖_Z³`. -/
theorem cubic_remainder_bound {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} {T : ℝ} (G : TimeGrid N T) {u : ℝ → StateVec m}
        (_hu : MemLp u 2 (volume.restrict (Set.Ioc 0 T))) (xk : DiscreteSpace N r)
        (e : BrokenH1 G r), let uNorm := Real.sqrt (∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2)
        |(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
            d3BrokenQoI ks G u ((BrokenH1.ofDiscrete G xk).add (e.smul s)) e * (s * (s - 1))| ≤
          C * (uNorm + brokenNorm G (BrokenH1.ofDiscrete G xk) + brokenNorm G e) *
            (brokenNorm G e) ^ 3 := by
  let Lq := ks.qSensitivity.toEuclideanLin.toContinuousLinearMap
  let LR := sys.R.toEuclideanLin.toContinuousLinearMap
  let LE := ks.E₁₁.toEuclideanLin.toContinuousLinearMap
  let M1 := -ks.outputSensitivityᵀ +
    (2 : ℝ) • (ks.qSensitivityᵀ * sys.R * sys.Q * ks.W * (-ks.A₂₂⁻¹) * ks.B₂)
  let M2 := (2 : ℝ) • (ks.qSensitivityᵀ * sys.R * ks.qSensitivity)
  let L1 := M1.toEuclideanLin.toContinuousLinearMap
  let L2 := M2.toEuclideanLin.toContinuousLinearMap
  let Cq : ℝ := ‖Lq‖ * ‖LR‖ * ‖Lq‖ + ‖LE‖; let Cd : ℝ := ‖L1‖ + ‖L2‖ + 2 * ‖LE‖
  have hclm : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (v : StateVec q),
      matApply M v = M.toEuclideanLin.toContinuousLinearMap v := fun _ _ => by
    rw [matApply_def]; rfl
  refine ⟨Cq * max Cd Cq, by positivity, fun {N T} G u hu xk e => ?_⟩
  intro uNorm; let xkB := BrokenH1.ofDiscrete G xk
  let g₁ i := dBrokenLocalResidual ks G u xkB e i; let g₂ i := qBrokenLocalResidual ks G e i
  have hbe := brokenNorm_nonneg G e; have hbx := brokenNorm_nonneg G xkB
  have huN : 0 ≤ uNorm := Real.sqrt_nonneg _
  have hexact : (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
      d3BrokenQoI ks G u (xkB.add (e.smul s)) e * (s * (s - 1)) =
      -(∑ i : Fin N, g₂ i * (g₁ i + g₂ i)) := by
    have hrew : (fun s : ℝ => d3BrokenQoI ks G u (xkB.add (e.smul s)) e * (s * (s - 1))) =
        fun s => (12 * ∑ i : Fin N, g₂ i * g₁ i) * (s * (s - 1)) +
          (24 * ∑ i : Fin N, g₂ i ^ 2) * (s ^ 2 * (s - 1)) := funext fun s => by
      rw [d3BrokenQoI_def, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
        Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [dBrokenLocalResidual_line ks G hu xkB e i s]; dsimp only [g₁, g₂]; ring
    have hi1 : ∫ s in (0 : ℝ)..1, s * (s - 1) = -1 / 6 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t ^ 3 / 3 - t ^ 2 / 2)
        (fun s _ => by
          convert ((hasDerivAt_pow 3 s).div_const 3).fun_sub
            ((hasDerivAt_pow 2 s).div_const 2) using 1; ring)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)]; norm_num
    have hi2 : ∫ s in (0 : ℝ)..1, s ^ 2 * (s - 1) = -1 / 12 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t ^ 4 / 4 - t ^ 3 / 3)
        (fun s _ => by
          convert ((hasDerivAt_pow 4 s).div_const 4).fun_sub
            ((hasDerivAt_pow 3 s).div_const 3) using 1; ring)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)]; norm_num
    have hsg : ∑ i : Fin N, g₂ i * (g₁ i + g₂ i) = (∑ i, g₂ i * g₁ i) + ∑ i, g₂ i ^ 2 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hi1, hi2, hsg]; ring
  have hsq : ∀ {q : ℕ} {a b : ℝ}, a ≤ b → ∀ {f : ℝ → StateVec q},
      MemLp f 2 (volume.restrict (Set.Ioc a b)) →
      IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume a b := fun {_ _ _} hab {f} hf => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn,
      show (fun t => ‖f t‖ ^ 2) = (fun t => ‖f t‖) * (fun t => ‖f t‖) from funext fun _ => sq _]
    exact hf.norm.integrable_mul hf.norm
  have hgrad_decomp : ∀ um x, ks.gradPowerImbalance um x = L1 um + L2 x := fun um x => by
    rw [ks.gradPowerImbalance_def, ks.x₂Hat_def, ← hclm M1 um, ← hclm M2 x]
    simp only [M1, M2, ks.qSensitivity_def, Matrix.mul_sub, matApply_add_matrix,
      matApply_sub_matrix, matApply_smul_matrix, matApply_neg_matrix, matApply_add, matApply_neg,
      matApply_mul]
    ext c; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul]; ring
  have hq_sum : ∑ i : Fin N, |g₂ i| ≤ Cq * brokenNormSq G e := by
    have hH_le : ∀ v : StateVec r, |ks.toReduced.reducedH v| ≤ (1 / 2 : ℝ) * ‖LE‖ * ‖v‖ ^ 2 :=
      fun v => by
        rw [ReducedPHSystem.reducedH_def, ks.toReduced_E₁₁, energyNormSq_def, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hclm ks.E₁₁ v]
        exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm (LE v) v).trans
          (mul_le_mul_of_nonneg_right (LE.le_opNorm v) (norm_nonneg v))) (by norm_num)).trans_eq
          (by ring)
    have hterm : ∀ i : Fin N, |g₂ i| ≤ ‖Lq‖ * ‖LR‖ * ‖Lq‖ *
        (∫ t in G.nodes i.castSucc..G.nodes i.succ, ‖e.piece i t‖ ^ 2) +
        (1 / 2 : ℝ) * ‖LE‖ * ‖e.leftLim i‖ ^ 2 + (1 / 2 : ℝ) * ‖LE‖ * ‖prevLim 0 e i‖ ^ 2 :=
      fun i => by
        let a := G.nodes i.castSucc; let b := G.nodes i.succ
        have hab := G.node_le_succ i; have he_i := (e.h1 i).memLp hab
        have hint_le : |∫ t in a..b, ⟪matApply ks.qSensitivity (e.piece i t),
              matApply sys.R (matApply ks.qSensitivity (e.piece i t))⟫_ℝ| ≤
            ‖Lq‖ * ‖LR‖ * ‖Lq‖ * (∫ t in a..b, ‖e.piece i t‖ ^ 2) := by
          rw [← intervalIntegral.integral_const_mul]
          refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
            (intervalIntegral.integral_mono_on hab (intervalIntegrable_inner_dwr hab
              (memLp_matApply_dwr ks.qSensitivity he_i)
              (memLp_matApply_dwr sys.R (memLp_matApply_dwr ks.qSensitivity he_i))).abs
              ((hsq hab he_i).const_mul _) fun t _ => ?_)
          rw [hclm ks.qSensitivity _, hclm sys.R _]; have h2 := Lq.le_opNorm (e.piece i t)
          exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul h2 ((LR.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left h2 (norm_nonneg LR))) (norm_nonneg _) (by positivity)
            ).trans_eq (by ring))
        rw [show g₂ i = qBrokenLocalResidual ks G e i from rfl, qBrokenLocalResidual_def]
        exact (abs_sub _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add hint_le (hH_le _))) (hH_le _))
    have hprev : ∑ i : Fin N, ‖prevLim 0 e i‖ ^ 2 ≤ ∑ i : Fin N, ‖e.leftLim i‖ ^ 2 := by
      rcases N with _ | M; · simp
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [prevLim_def, Fin.val_zero, lt_self_iff_false, ↓reduceDIte, norm_zero,
        zero_pow two_ne_zero, zero_add, Fin.val_succ, Nat.zero_lt_succ, Nat.add_sub_cancel]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hsum : ∑ i : Fin N, |g₂ i| ≤ (‖Lq‖ * ‖LR‖ * ‖Lq‖) *
        (∑ i : Fin N, ∫ t in G.nodes i.castSucc..G.nodes i.succ, ‖e.piece i t‖ ^ 2) +
        (1 / 2 : ℝ) * ‖LE‖ * (∑ i : Fin N, ‖e.leftLim i‖ ^ 2) +
        (1 / 2 : ℝ) * ‖LE‖ * (∑ i : Fin N, ‖prevLim 0 e i‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ => hterm i
    have h2 : 0 ≤ ∑ i : Fin N, ∫ t in G.nodes i.castSucc..G.nodes i.succ, ‖e.piece i t‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg (G.node_le_succ i)
        fun _ _ => sq_nonneg _
    have h3 : 0 ≤ ∑ i : Fin N, ‖e.leftLim i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [brokenNormSq_def]; dsimp only [Cq]
    nlinarith [norm_nonneg LE, show 0 ≤ ‖Lq‖ * ‖LR‖ * ‖Lq‖ by positivity,
      mul_le_mul_of_nonneg_left hprev (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖LE‖)]
  have hbi : ∀ (v : BrokenH1 G r) (i : Fin N), Real.sqrt
      (∫ t in G.nodes i.castSucc..G.nodes i.succ, ‖v.piece i t‖ ^ 2) ≤ brokenNorm G v := fun v i =>
    by rw [brokenNorm_def, brokenNormSq_def]; exact Real.sqrt_le_sqrt ((Finset.single_le_sum
        (f := fun j : Fin N => ∫ t in G.nodes j.castSucc..G.nodes j.succ, ‖v.piece j t‖ ^ 2)
        (fun j _ => intervalIntegral.integral_nonneg (G.node_le_succ j) fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_right
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  have hbl : ∀ (v : BrokenH1 G r) (j : Fin N), ‖v.leftLim j‖ ≤ brokenNorm G v := fun v j => by
    rw [brokenNorm_def, brokenNormSq_def, ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt ((Finset.single_le_sum (f := fun k : Fin N => ‖v.leftLim k‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans (le_add_of_nonneg_left (Finset.sum_nonneg
        fun k _ => intervalIntegral.integral_nonneg (G.node_le_succ k) fun _ _ => sq_nonneg _)))
  have hE_bd : ∀ j : Fin N, |⟪matApply ks.E₁₁ (xkB.leftLim j), e.leftLim j⟫_ℝ| ≤
      ‖LE‖ * brokenNorm G xkB * brokenNorm G e := fun j => by
    rw [hclm ks.E₁₁ _]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul ((LE.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hbl xkB j) (norm_nonneg LE))) (hbl e j) (norm_nonneg _)
      (mul_nonneg (norm_nonneg LE) hbx))
  have hd_le : ∀ i : Fin N, |g₁ i| ≤ Cd * (uNorm + brokenNorm G xkB) * brokenNorm G e := fun i => by
    let a := G.nodes i.castSucc; let b := G.nodes i.succ
    have hab := G.node_le_succ i; have hu_i := restrict_memLp G hu i
    have hw_i := (xkB.h1 i).memLp hab; have he_i := (e.h1 i).memLp hab
    have hu_le : ∫ t in a..b, ‖u t‖ ^ 2 ≤ ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 := by
      rw [← G.sum_intervalIntegral fun j => hsq (G.node_le_succ j) (restrict_memLp G hu j)]
      exact Finset.single_le_sum (f := fun j : Fin N =>
        ∫ t in G.nodes j.castSucc..G.nodes j.succ, ‖u t‖ ^ 2) (fun j _ =>
          intervalIntegral.integral_nonneg (G.node_le_succ j) fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    have hip : ∀ {q : ℕ} {f : ℝ → StateVec q}, MemLp f 2 (volume.restrict (Set.Ioc a b)) →
        IntervalIntegrable (fun t => |‖f t‖ * ‖e.piece i t‖|) volume a b := fun hf => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn]
      simpa only [Pi.mul_apply] using (hf.norm.integrable_mul he_i.norm).abs
    have hiu := hip hu_i; have hiw := hip hw_i
    have hcs1 := (cs_intervalIntegral hab (hsq hab hu_i) (hsq hab he_i) hiu).trans
      (mul_le_mul (Real.sqrt_le_sqrt hu_le) (hbi e i) (Real.sqrt_nonneg _) huN)
    have hcs2 := (cs_intervalIntegral hab (hsq hab hw_i) (hsq hab he_i) hiw).trans
      (mul_le_mul (hbi xkB i) (hbi e i) (Real.sqrt_nonneg _) hbx)
    have h1 : |∫ t in a..b, ⟪ks.gradPowerImbalance (u t) (xkB.piece i t), e.piece i t⟫_ℝ| ≤
        ‖L1‖ * (∫ t in a..b, |‖u t‖ * ‖e.piece i t‖|) +
        ‖L2‖ * (∫ t in a..b, |‖xkB.piece i t‖ * ‖e.piece i t‖|) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hiu.const_mul _) (hiw.const_mul _)]
      refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
        (intervalIntegral.integral_mono_on hab (intervalIntegrable_inner_dwr hab
          (memLp_gradPowerImbalance_dwr ks hu_i hw_i) he_i).abs
          ((hiu.const_mul _).add (hiw.const_mul _)) fun t _ => by
          rw [hgrad_decomp, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
            abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
            ((norm_add_le _ _).trans (add_le_add (L1.le_opNorm _) (L2.le_opNorm _)))
            (norm_nonneg _)).trans_eq (by ring)))
    have hprev_bd : |if h : 0 < i.val then ⟪matApply ks.E₁₁ (xkB.leftLim ⟨i.val - 1, by omega⟩),
          e.leftLim ⟨i.val - 1, by omega⟩⟫_ℝ else 0| ≤
        ‖LE‖ * brokenNorm G xkB * brokenNorm G e := by
      split_ifs with h; · exact hE_bd ⟨i.val - 1, by omega⟩
      · rw [abs_zero]; positivity
    dsimp only [g₁, Cd]; rw [dBrokenLocalResidual_def]
    have htri := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add h1 (hE_bd i))) hprev_bd)
    linarith [mul_le_mul_of_nonneg_left hcs1 (norm_nonneg L1),
      mul_le_mul_of_nonneg_left hcs2 (norm_nonneg L2), show 0 ≤ (‖L1‖ * brokenNorm G xkB +
        (‖L2‖ + 2 * ‖LE‖) * uNorm) * brokenNorm G e by positivity]
  have hM : Cd * (uNorm + brokenNorm G xkB) * brokenNorm G e + Cq * brokenNormSq G e ≤
      max Cd Cq * (uNorm + brokenNorm G xkB + brokenNorm G e) * brokenNorm G e := by
    rw [show brokenNormSq G e = brokenNorm G e * brokenNorm G e by
      rw [brokenNorm_def, Real.mul_self_sqrt (brokenNormSq_nonneg G e)]]
    linarith [mul_le_mul_of_nonneg_right (le_max_left Cd Cq) (mul_nonneg (add_nonneg huN hbx) hbe),
      mul_le_mul_of_nonneg_right (le_max_right Cd Cq) (mul_nonneg hbe hbe)]
  rw [hexact, abs_neg]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _)
    ).trans ((Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (((abs_add_le _ _).trans
      (add_le_add (hd_le i) ((Finset.single_le_sum (f := fun j => |g₂ j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)).trans hq_sum))).trans hM) (abs_nonneg _)).trans
    ((Finset.sum_mul _ _ _).symm.trans_le ((mul_le_mul_of_nonneg_right hq_sum (by positivity)
      ).trans_eq (by rw [show (brokenNorm G e) ^ 3 = brokenNormSq G e * brokenNorm G e by
        rw [show (brokenNorm G e) ^ 3 = (brokenNorm G e) ^ 2 * brokenNorm G e by ring,
          brokenNorm_def, Real.sq_sqrt (brokenNormSq_nonneg G e)]]; ring))))
/-! ### 3. Lemma 4.2: Explicit Primal Residual (`lem:explicit-primal`, Eqs. (40)–(41)) -/
/-- Interior primal residual component `ℛ_int^i(w) = ∫_{I_i} ⟨F(t) - S x_k^i, w(t)⟩ dt`. -/
noncomputable def primalResInt (red : ReducedPHSystem r) (G : TimeGrid N T)
    (F : ℝ → StateVec r) (xk : DiscreteSpace N r) (w : BrokenH1 G r) (i : Fin N) : ℝ :=
  ∫ t in G.nodes i.castSucc..G.nodes i.succ, ⟪F t - matApply red.S (xk i), w.piece i t⟫_ℝ
theorem primalResInt_def (red : ReducedPHSystem r) (G : TimeGrid N T) (F : ℝ → StateVec r)
    (xk : DiscreteSpace N r) (w : BrokenH1 G r) (i : Fin N) : primalResInt red G F xk w i =
      ∫ t in G.nodes i.castSucc..G.nodes i.succ, ⟪F t - matApply red.S (xk i), w.piece i t⟫_ℝ := by
  rfl
/-- Nodal jump primal residual component `ℛ_jump^i(w) = -⟨E₁₁ [x_k]_i, w(t_i⁺)⟩`. -/
noncomputable def primalResJump (red : ReducedPHSystem r) (G : TimeGrid N T) (x₁₀ : StateVec r)
    (xk : DiscreteSpace N r) (w : BrokenH1 G r) (i : Fin N) : ℝ :=
  -⟪matApply red.E₁₁ (xk i - prevDiscrete x₁₀ xk i), w.rightLim i⟫_ℝ
theorem primalResJump_def (red : ReducedPHSystem r) (G : TimeGrid N T) (x₁₀ : StateVec r)
    (xk : DiscreteSpace N r) (w : BrokenH1 G r) (i : Fin N) : primalResJump red G x₁₀ xk w i =
      -⟪matApply red.E₁₁ (xk i - prevDiscrete x₁₀ xk i), w.rightLim i⟫_ℝ := by rfl
/-- **Lemma 4.2 (`lem:explicit-primal`, Eqs. (40)–(41))**:
Explicit interior-and-jump decomposition of the primal residual `ρ(x_k)(w)` for any `w ∈ Z`. -/
theorem lemma_explicit_primal (red : ReducedPHSystem r) (G : TimeGrid N T) (x₁₀ : StateVec r)
    (F : ℝ → StateVec r) (xk : DiscreteSpace N r) (w : BrokenH1 G r) :
    primalResidual red G x₁₀ F xk w =
      ∑ i : Fin N, (primalResInt red G F xk w i + primalResJump red G x₁₀ xk w i) := by
  rw [primalResidual_def, dgResidualForm_def, Finset.sum_add_distrib, neg_add,
    ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => by rw [primalResJump_def]; simp)
  rw [primalResInt_def, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun t _ => by
    simp only [BrokenH1.ofDiscrete_deriv, BrokenH1.ofDiscrete_piece, matApply_zero, zero_add,
      ← inner_neg_left, neg_sub]
/-! ### 4. Lemma 4.3: Explicit Dual Residual (`lem:explicit-dual`) & Erratum 4 -/
/-- Discrete-state adjoint forcing `f_z^i(t) = 2 𝒢_i(x_k) ∇_{x₁} g(u(t), x_k^i)` (Eq. (21a)). -/
noncomputable def brokenAdjointForcing {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (x₁₀ : StateVec r) (u : ℝ → StateVec m) (xk : DiscreteSpace N r)
    (i : Fin N) (t : ℝ) : StateVec r :=
  (2 * brokenLocalResidual ks G x₁₀ u (BrokenH1.ofDiscrete G xk) i) •
    ks.gradPowerImbalance (u t) (xk i)
theorem brokenAdjointForcing_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (x₁₀ : StateVec r) (u : ℝ → StateVec m) (xk : DiscreteSpace N r)
    (i : Fin N) (t : ℝ) : brokenAdjointForcing ks G x₁₀ u xk i t =
      (2 * brokenLocalResidual ks G x₁₀ u (BrokenH1.ofDiscrete G xk) i) •
        ks.gradPowerImbalance (u t) (xk i) := by rfl
/-- Discrete-state interior adjoint jump `j_z(t_{i+1}) = 2 (𝒢_{i+1}(x_k) - 𝒢_i(x_k)) E₁₁ x_k^i`. -/
noncomputable def brokenAdjointJump {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (x₁₀ : StateVec r) (u : ℝ → StateVec m) (xk : DiscreteSpace N r)
    (i : ℕ) (hi : i + 1 < N) : StateVec r :=
  (2 * (brokenLocalResidual ks G x₁₀ u (BrokenH1.ofDiscrete G xk) ⟨i + 1, hi⟩ -
      brokenLocalResidual ks G x₁₀ u (BrokenH1.ofDiscrete G xk) ⟨i, Nat.lt_of_succ_lt hi⟩)) •
    matApply ks.E₁₁ (xk ⟨i, Nat.lt_of_succ_lt hi⟩)
theorem brokenAdjointJump_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (x₁₀ : StateVec r) (u : ℝ → StateVec m) (xk : DiscreteSpace N r)
    (i : ℕ) (hi : i + 1 < N) : brokenAdjointJump ks G x₁₀ u xk i hi =
      (2 * (brokenLocalResidual ks G x₁₀ u (BrokenH1.ofDiscrete G xk) ⟨i + 1, hi⟩ -
          brokenLocalResidual ks G x₁₀ u (BrokenH1.ofDiscrete G xk) ⟨i, Nat.lt_of_succ_lt hi⟩)) •
        matApply ks.E₁₁ (xk ⟨i, Nat.lt_of_succ_lt hi⟩) := by rfl
/-- Discrete-state terminal adjoint datum `b_z(T) = 2 𝒢_{N-1}(x_k) E₁₁ x_k^{N-1}` (Eq. (21c)). -/
noncomputable def brokenAdjointTerminal {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (hN : 0 < N) (x₁₀ : StateVec r) (u : ℝ → StateVec m)
    (xk : DiscreteSpace N r) : StateVec r :=
  (2 * brokenLocalResidual ks G x₁₀ u (BrokenH1.ofDiscrete G xk) ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)
    • matApply ks.E₁₁ (xk ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)
theorem brokenAdjointTerminal_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (hN : 0 < N) (x₁₀ : StateVec r) (u : ℝ → StateVec m)
    (xk : DiscreteSpace N r) : brokenAdjointTerminal ks G hN x₁₀ u xk =
      (2 * brokenLocalResidual ks G x₁₀ u (BrokenH1.ofDiscrete G xk)
          ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) •
        matApply ks.E₁₁ (xk ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) := by rfl
/-- Interior dual residual component `ℛ_int^{*,i}(v) = ∫_{I_i} ⟨f_z(t) - Sᵀ z_k^i, v(t)⟩ dt`. -/
noncomputable def dualResInt {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (x₁₀ : StateVec r) (u : ℝ → StateVec m) (xk zk : DiscreteSpace N r)
    (v : ℝ → StateVec r) (i : Fin N) : ℝ :=
  ∫ t in G.nodes i.castSucc..G.nodes i.succ,
    ⟪brokenAdjointForcing ks G x₁₀ u xk i t - matApply ks.Sᵀ (zk i), v t⟫_ℝ
theorem dualResInt_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) (G : TimeGrid N T)
    (x₁₀ : StateVec r) (u : ℝ → StateVec m) (xk zk : DiscreteSpace N r) (v : ℝ → StateVec r)
    (i : Fin N) : dualResInt ks G x₁₀ u xk zk v i = ∫ t in G.nodes i.castSucc..G.nodes i.succ,
      ⟪brokenAdjointForcing ks G x₁₀ u xk i t - matApply ks.Sᵀ (zk i), v t⟫_ℝ := by rfl
/-- Corrected interior jump dual residual component (Erratum 4):
`ℛ_jump^{*,i}(v) = ⟨E₁₁ (z_k^{i+1} - z_k^i) - j_z(t_{i+1}), v(t_{i+1})⟩`. -/
noncomputable def dualResJump {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (x₁₀ : StateVec r) (u : ℝ → StateVec m) (xk zk : DiscreteSpace N r)
    (v : ℝ → StateVec r) (i : Fin (N - 1)) : ℝ :=
  ⟪matApply ks.E₁₁ (zk ⟨i.val + 1, by omega⟩ - zk ⟨i.val, by omega⟩) -
      brokenAdjointJump ks G x₁₀ u xk i.val (by omega), v (G.nodes ⟨i.val + 1, by omega⟩)⟫_ℝ
theorem dualResJump_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) (G : TimeGrid N T)
    (x₁₀ : StateVec r) (u : ℝ → StateVec m) (xk zk : DiscreteSpace N r) (v : ℝ → StateVec r)
    (i : Fin (N - 1)) : dualResJump ks G x₁₀ u xk zk v i =
      ⟪matApply ks.E₁₁ (zk ⟨i.val + 1, by omega⟩ - zk ⟨i.val, by omega⟩) -
          brokenAdjointJump ks G x₁₀ u xk i.val (by omega), v (G.nodes ⟨i.val + 1, by omega⟩)⟫_ℝ :=
  by rfl
/-- Literal Eq. (43) jump component `⟨E₁₁ (z_k^i - z_k^{i+1}) - j_z(t_{i+1}), v(t_{i+1})⟩` with the
reversed discrete jump sign (refuted in Erratum 4). -/
noncomputable def literalDualResJump {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (x₁₀ : StateVec r) (u : ℝ → StateVec m) (xk zk : DiscreteSpace N r)
    (v : ℝ → StateVec r) (i : Fin (N - 1)) : ℝ :=
  ⟪matApply ks.E₁₁ (zk ⟨i.val, by omega⟩ - zk ⟨i.val + 1, by omega⟩) -
      brokenAdjointJump ks G x₁₀ u xk i.val (by omega), v (G.nodes ⟨i.val + 1, by omega⟩)⟫_ℝ
theorem literalDualResJump_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (x₁₀ : StateVec r) (u : ℝ → StateVec m) (xk zk : DiscreteSpace N r)
    (v : ℝ → StateVec r) (i : Fin (N - 1)) : literalDualResJump ks G x₁₀ u xk zk v i =
      ⟪matApply ks.E₁₁ (zk ⟨i.val, by omega⟩ - zk ⟨i.val + 1, by omega⟩) -
          brokenAdjointJump ks G x₁₀ u xk i.val (by omega), v (G.nodes ⟨i.val + 1, by omega⟩)⟫_ℝ :=
  by rfl
/-- Terminal boundary dual residual component `ℛ_bdy^*(v) = ⟨b_z(T) - E₁₁ z_k^{N-1}, v(T)⟩`. -/
noncomputable def dualResBdy {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (hN : 0 < N) (x₁₀ : StateVec r) (u : ℝ → StateVec m)
    (xk zk : DiscreteSpace N r) (v : ℝ → StateVec r) : ℝ :=
  ⟪brokenAdjointTerminal ks G hN x₁₀ u xk -
      matApply ks.E₁₁ (zk ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩), v T⟫_ℝ
theorem dualResBdy_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) (G : TimeGrid N T)
    (hN : 0 < N) (x₁₀ : StateVec r) (u : ℝ → StateVec m) (xk zk : DiscreteSpace N r)
    (v : ℝ → StateVec r) : dualResBdy ks G hN x₁₀ u xk zk v =
      ⟪brokenAdjointTerminal ks G hN x₁₀ u xk -
          matApply ks.E₁₁ (zk ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩), v T⟫_ℝ := by rfl

/-- **Lemma 4.3 (`lem:explicit-dual`, Eqs. (42)–(43), repaired jump sign per Erratum 4)**:
For `0 < N` and any `v ∈ H¹(0, T; ℝʳ)`, the dual residual decomposes into interior, corrected
interior-jump, and terminal boundary contributions. -/
theorem lemma_explicit_dual {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (hN : 0 < N) (x₁₀ : StateVec r) {u : ℝ → StateVec m}
    (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 T))) (xk zk : DiscreteSpace N r)
    {v v' : ℝ → StateVec r} (hv : IsH1On 0 T v v') :
    dualResidual ks G x₁₀ u xk zk (BrokenH1.ofH1 G hv) =
      (∑ i : Fin N, dualResInt ks G x₁₀ u xk zk v i) +
      (∑ i : Fin (N - 1), dualResJump ks G x₁₀ u xk zk v i) +
      dualResBdy ks G hN x₁₀ u xk zk v := by
  let g i := brokenLocalResidual ks G x₁₀ u (BrokenH1.ofDiscrete G xk) i
  let fz := brokenAdjointForcing ks G x₁₀ u xk; let jz := brokenAdjointJump ks G x₁₀ u xk
  let bz := brokenAdjointTerminal ks G hN x₁₀ u xk
  have hEt : ks.E₁₁ᵀ = ks.E₁₁ := ks.posDef_E₁₁.isHermitian.eq
  have hbil : dgBilinearForm ks.toReduced G (BrokenH1.ofH1 G hv) (BrokenH1.ofDiscrete G zk) =
      (∑ i : Fin N, ∫ t in G.nodes i.castSucc..G.nodes i.succ, ⟪v t, matApply ks.Sᵀ (zk i)⟫_ℝ) +
      ⟪v T, matApply ks.E₁₁ (zk ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)⟫_ℝ -
      ∑ i : Fin (N - 1), ⟪v (G.nodes ⟨i.val + 1, by omega⟩),
        matApply ks.E₁₁ (zk ⟨i.val + 1, by omega⟩ - zk ⟨i.val, by omega⟩)⟫_ℝ := by
    have hjp : ∑ i : Fin N, ⟪matApply ks.toReduced.E₁₁ ((BrokenH1.ofH1 G hv).rightLim i -
          prevLim 0 (BrokenH1.ofH1 G hv) i), (BrokenH1.ofDiscrete G zk).rightLim i⟫_ℝ =
        ⟪v 0, matApply ks.E₁₁ (zk ⟨0, hN⟩)⟫_ℝ := by
      rcases N with _ | M; · omega
      rw [Fin.sum_univ_succ, Finset.sum_eq_zero (fun i _ => by
        rw [prevLim_def]; simp only [Fin.val_succ, Nat.zero_lt_succ, ↓reduceDIte,
          Nat.add_sub_cancel, BrokenH1.ofH1_rightLim, BrokenH1.ofH1_leftLim]
        rw [show (⟨i.val, by omega⟩ : Fin (M + 1)).succ = i.succ.castSucc by ext; simp]; simp),
        add_zero, prevLim_def]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, BrokenH1.ofH1_rightLim,
        BrokenH1.ofDiscrete_rightLim, sub_zero, ks.toReduced_E₁₁, Fin.castSucc_zero, G.node_zero]
      rw [inner_matApply_left, hEt]; rfl
    rw [dgBilinearForm_def, brokenBilinearForm_ibp ks.toReduced G hN hv (BrokenH1.ofDiscrete G zk),
      hjp]; simp only [ks.toReduced_E₁₁, ks.toReduced_S, BrokenH1.ofDiscrete_deriv,
      BrokenH1.ofDiscrete_piece, BrokenH1.ofDiscrete_leftLim, BrokenH1.ofDiscrete_rightLim,
      BrokenH1.jump_def, matApply_zero, neg_zero, zero_add]; ring
  have hJ : dBrokenQoI ks G x₁₀ u (BrokenH1.ofDiscrete G xk) (BrokenH1.ofH1 G hv) =
      (∑ i : Fin N, ∫ t in G.nodes i.castSucc..G.nodes i.succ, ⟪fz i t, v t⟫_ℝ) -
      (∑ i : Fin (N - 1), ⟪jz i.val (by omega), v (G.nodes ⟨i.val + 1, by omega⟩)⟫_ℝ) +
      ⟪bz, v T⟫_ℝ := by
    have hshift : (∑ i : Fin N, 2 * g i * ⟪matApply ks.E₁₁ (xk i), v (G.nodes i.succ)⟫_ℝ) -
        (∑ i : Fin N, 2 * g i * (if h : 0 < i.val then ⟪matApply ks.E₁₁ (xk ⟨i.val - 1, by omega⟩),
            v (G.nodes (⟨i.val - 1, by omega⟩ : Fin N).succ)⟫_ℝ else 0)) =
        -(∑ i : Fin (N - 1), ⟪jz i.val (by omega), v (G.nodes ⟨i.val + 1, by omega⟩)⟫_ℝ) +
        ⟪bz, v T⟫_ℝ := by
      rcases N with _ | M; · omega
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, mul_zero, zero_add,
        Fin.val_succ, Nat.zero_lt_succ, Nat.add_sub_cancel, Fin.succ_last, G.node_last]
      rw [add_sub_right_comm, ← Finset.sum_sub_distrib,
        show (∑ i : Fin M, (2 * g i.castSucc *
              ⟪matApply ks.E₁₁ (xk i.castSucc), v (G.nodes i.castSucc.succ)⟫_ℝ -
            2 * g i.succ * ⟪matApply ks.E₁₁ (xk ⟨i.val, by omega⟩),
              v (G.nodes (⟨i.val, by omega⟩ : Fin (M + 1)).succ)⟫_ℝ)) =
          -(∑ i : Fin M, ⟪jz i.val (by omega), v (G.nodes ⟨i.val + 1, by omega⟩)⟫_ℝ) by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [show jz i.val (by omega) = _ from brokenAdjointJump_def .., inner_smul_left,
            conj_trivial, show (⟨i.val, by omega⟩ : Fin (M + 1)) = i.castSucc by ext; rfl,
            show (⟨i.val + 1, by omega⟩ : Fin (M + 1)) = i.succ by ext; rfl,
            show (⟨i.val + 1, by omega⟩ : Fin (M + 2)) = i.castSucc.succ by ext; simp]
          dsimp only [g]; ring,
        show 2 * g (Fin.last M) * ⟪matApply ks.E₁₁ (xk (Fin.last M)), v T⟫_ℝ = ⟪bz, v T⟫_ℝ by
          rw [show bz = _ from brokenAdjointTerminal_def .., inner_smul_left, conj_trivial,
            show (⟨M + 1 - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin (M + 1)) = Fin.last M by
              ext; simp]]; rfl
    have hsplit : 2 * ∑ i : Fin N, g i * dBrokenLocalResidual ks G u
          (BrokenH1.ofDiscrete G xk) (BrokenH1.ofH1 G hv) i =
        (∑ i : Fin N, ∫ t in G.nodes i.castSucc..G.nodes i.succ, ⟪fz i t, v t⟫_ℝ) +
        ((∑ i : Fin N, 2 * g i * ⟪matApply ks.E₁₁ (xk i), v (G.nodes i.succ)⟫_ℝ) -
          (∑ i : Fin N, 2 * g i * (if h : 0 < i.val then
            ⟪matApply ks.E₁₁ (xk ⟨i.val - 1, by omega⟩),
              v (G.nodes (⟨i.val - 1, by omega⟩ : Fin N).succ)⟫_ℝ else 0))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dBrokenLocalResidual_def, show ∫ t in G.nodes i.castSucc..G.nodes i.succ, ⟪fz i t, v t⟫_ℝ
          = (2 * g i) * ∫ t in G.nodes i.castSucc..G.nodes i.succ,
            ⟪ks.gradPowerImbalance (u t) (xk i), v t⟫_ℝ by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun t _ => by
            rw [show fz i t = _ from brokenAdjointForcing_def .., inner_smul_left, conj_trivial]]
      simp only [BrokenH1.ofDiscrete_piece, BrokenH1.ofDiscrete_leftLim, BrokenH1.ofH1_piece,
        BrokenH1.ofH1_leftLim]; ring
    rw [dBrokenQoI_def, show (∑ i, brokenLocalResidual ks G x₁₀ u (BrokenH1.ofDiscrete G xk) i *
      dBrokenLocalResidual ks G u (BrokenH1.ofDiscrete G xk) (BrokenH1.ofH1 G hv) i) =
      ∑ i, g i * dBrokenLocalResidual ks G u (BrokenH1.ofDiscrete G xk) (BrokenH1.ofH1 G hv) i
      from rfl, hsplit, hshift]; ring
  have hint_c : (∑ i : Fin N, ∫ t in G.nodes i.castSucc..G.nodes i.succ, ⟪fz i t, v t⟫_ℝ) -
      (∑ i : Fin N, ∫ t in G.nodes i.castSucc..G.nodes i.succ, ⟪v t, matApply ks.Sᵀ (zk i)⟫_ℝ) =
      ∑ i : Fin N, dualResInt ks G x₁₀ u xk zk v i := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    have hab := G.node_le_succ i
    have hv_i := (hv.mono G.T_nonneg (G.node_nonneg i.castSucc) hab (G.node_le_T i.succ)).memLp hab
    have h1 : IntervalIntegrable (fun t => ⟪fz i t, v t⟫_ℝ) volume (G.nodes i.castSucc)
        (G.nodes i.succ) := by simpa only [fz, brokenAdjointForcing_def, Pi.smul_apply] using
          intervalIntegrable_inner_dwr hab ((memLp_gradPowerImbalance_dwr ks (restrict_memLp G hu i)
            (memLp_const (xk i))).const_smul (2 * g i)) hv_i
    rw [dualResInt_def, ← intervalIntegral.integral_sub h1
      (intervalIntegrable_inner_dwr hab hv_i (memLp_const (matApply ks.Sᵀ (zk i))))]
    exact intervalIntegral.integral_congr fun t _ => by
      rw [inner_sub_left, real_inner_comm (matApply ks.Sᵀ (zk i)) (v t)]
  have hjp_c : (∑ i : Fin (N - 1), ⟪v (G.nodes ⟨i.val + 1, by omega⟩),
          matApply ks.E₁₁ (zk ⟨i.val + 1, by omega⟩ - zk ⟨i.val, by omega⟩)⟫_ℝ) -
      (∑ i : Fin (N - 1), ⟪jz i.val (by omega), v (G.nodes ⟨i.val + 1, by omega⟩)⟫_ℝ) =
      ∑ i : Fin (N - 1), dualResJump ks G x₁₀ u xk zk v i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by
      rw [dualResJump_def, inner_sub_left, real_inner_comm (matApply ks.E₁₁ _) (v _)]
  have hbdy_c : ⟪bz, v T⟫_ℝ - ⟪v T, matApply ks.E₁₁ (zk ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)⟫_ℝ =
      dualResBdy ks G hN x₁₀ u xk zk v := by
    rw [dualResBdy_def, inner_sub_left, real_inner_comm (matApply ks.E₁₁ _) (v T)]
  rw [dualResidual_def, hJ, hbil]; linarith
/-- **Erratum 4 (`lem:explicit-dual`, Eq. `eq:dual-residual-components` jump sign counterexample)**:
An explicit 1D differential (`n = 2, r = 1`), `N = 2` pH-DAE witness on `[0, 2]` with `E₁₁ = 1`,
`S = 0`, `u ≡ 0 ∈ L²(0, 2)`, `x_k = 0`, `z_k = ![0, 1]`, and `v(t) = t (2 - t) ∈ H¹₀(0, 2)` for
which the actual dual residual equals `+1` whereas the literal Eq. formula evaluates to `-1`. -/
theorem dual_residual_literal_sign_counterexample :
    ∃ (sys : LinearPHDAE 2 1 1) (ks : KernelSplitting sys) (G : TimeGrid 2 2)
      (x₁₀ : StateVec 1) (u : ℝ → StateVec 1) (xk zk : DiscreteSpace 2 1)
      (v v' : ℝ → StateVec 1) (hv : IsH1On 0 2 v v'),
      MemLp u 2 (volume.restrict (Set.Ioc 0 2)) ∧
      dualResidual ks G x₁₀ u xk zk (BrokenH1.ofH1 G hv) = 1 ∧
      (∑ i : Fin 2, dualResInt ks G x₁₀ u xk zk v i) +
      (∑ i : Fin 1, literalDualResJump ks G x₁₀ u xk zk v i) +
      dualResBdy ks G (by norm_num) x₁₀ u xk zk v = -1 := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
  let b0 : Fin 2 → ℝ := Pi.single (M := fun _ => ℝ) (0 : Fin 2) (1 : ℝ)
  have hE_rank : E.rank = 1 := by
    let fE : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := (LinearMap.proj (R := ℝ) (0 : Fin 2)).smulRight b0
    rw [Matrix.rank, show E.mulVecLin = fE by ext w i; fin_cases i <;>
        simp [E, fE, b0, Matrix.mulVec, dotProduct],
      show LinearMap.range fE = Submodule.span ℝ {b0} by
        ext y; simp only [LinearMap.mem_range, Submodule.mem_span_singleton, fE]
        exact ⟨fun ⟨w, hw⟩ => ⟨w 0, hw⟩, fun ⟨c, hc⟩ => ⟨fun _ : Fin 2 => c, hc⟩⟩,
      finrank_span_singleton (by intro h; have := congrFun h 0; simp [b0] at this)]
  have hpsd : ∀ d0 d1 : ℝ, 0 ≤ d0 → 0 ≤ d1 → Matrix.PosSemidef !![d0, 0; 0, d1] :=
    fun d0 d1 h0 h1 => by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun w => by
        simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec]; nlinarith [sq_nonneg (w 0),
          sq_nonneg (w 1)]⟩
  let sys : LinearPHDAE 2 1 1 :=
    { E := E, J := 0, R := R, Q := 1, B := 0, rank_E := hE_rank, hr_lt := by norm_num,
      isUnit_Q := isUnit_one, skew_J := by simp,
      posSemidef_EQ := by
        rw [Matrix.mul_one, show Eᵀ = E by ext i j; fin_cases i <;> fin_cases j <;> simp [E]]
        exact hpsd 1 0 zero_le_one le_rfl,
      posSemidef_R := hpsd 0 1 le_rfl zero_le_one }
  let V : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]; let W : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
  let ks : KernelSplitting sys :=
    { V := V, W := W, EW_zero := by ext i j; fin_cases i <;> fin_cases j <;>
        simp [sys, E, W, Matrix.mul_apply, Fin.sum_univ_two],
      VW_inj := fun v₁ v₂ h =>
        ⟨by ext i; fin_cases i; simpa [V, W, dotProduct] using congrFun h 0,
         by ext i; fin_cases i; simpa [V, W, dotProduct] using congrFun h 1⟩,
      isUnit_A₂₂ := by
        rw [show Wᵀ * sys.Qᵀ * (sys.J - sys.R) * sys.Q * W = (-1 : Matrix (Fin 1) (Fin 1) ℝ) by
          ext i j; fin_cases i; fin_cases j; simp [sys, W, R, Matrix.mul_apply, Fin.sum_univ_two]]
        exact isUnit_one.neg }
  have hE11 : ks.E₁₁ = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [KernelSplitting.E₁₁_def, sys, ks, E, V, Matrix.mul_apply, Fin.sum_univ_two]
  have hS0 : ks.S = 0 := by
    rw [ks.S_def, show ks.A₁₁ = 0 by ext i j; fin_cases i; fin_cases j; simp [
        KernelSplitting.A₁₁_def, sys, ks, R, V, Matrix.mul_apply, Fin.sum_univ_two],
      show ks.A₁₂ = 0 by ext i j; fin_cases i; fin_cases j; simp [
        KernelSplitting.A₁₂_def, sys, ks, R, V, W, Matrix.mul_apply, Fin.sum_univ_two]]; simp
  let G : TimeGrid 2 2 :=
    { nodes := ![0, 1, 2], node_zero := rfl, node_last := rfl,
      strictMono := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all }
  let e0 : StateVec 1 := EuclideanSpace.single 0 (1 : ℝ)
  let zk : DiscreteSpace 2 1 := fun i => if i.val = 0 then 0 else e0
  let v (t : ℝ) : StateVec 1 := (t * (2 - t)) • e0; let v' (t : ℝ) : StateVec 1 := (2 - 2 * t) • e0
  have hv : IsH1On 0 2 v v' := by
    rw [isH1On_def]
    have hcont' : ContinuousOn v' (Set.Icc (0 : ℝ) 2) := (by fun_prop : Continuous v').continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont'
    refine ⟨MemLp.of_bound ((hcont'.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc) C (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
                               exact hC t (Set.Ioc_subset_Icc_self ht)), fun t _ => ?_⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ =>
      (by convert (hasDerivAt_id' s).fun_mul ((hasDerivAt_const s (2 : ℝ)).fun_sub
        (hasDerivAt_id' s)) using 1; ring : HasDerivAt (fun x : ℝ => x * (2 - x)) (2 - 2 * s) s
      ).smul_const e0) ((by fun_prop : Continuous v').intervalIntegrable 0 t)]; simp [v]
  have hG0 : ∀ i : Fin 2, brokenLocalResidual ks G 0 (fun _ => 0)
      (BrokenH1.ofDiscrete G (0 : DiscreteSpace 2 1)) i = 0 := fun i => by
    have hpi : ks.powerImbalance 0 0 = 0 := by
      rw [ks.powerImbalance_def, ks.reducedDissipation_def, ks.x₂Hat_def]; simp
    have hH0 : ks.toReduced.reducedH 0 = 0 := by simp [ReducedPHSystem.reducedH_def]
    rw [brokenLocalResidual_def]; simp only [BrokenH1.ofDiscrete_piece, BrokenH1.ofDiscrete_leftLim,
      prevLim_ofDiscrete, prevDiscrete_def, Pi.zero_apply, hpi, hH0, intervalIntegral.integral_zero,
      add_zero]; split_ifs <;> simp [hH0]
  have hint0 : ∑ i : Fin 2, dualResInt ks G 0 (fun _ => 0) 0 zk v i = 0 := Finset.sum_eq_zero
    fun i _ => by rw [dualResInt_def, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))
      fun t _ => by rw [brokenAdjointForcing_def, hG0 i, hS0]; simp, intervalIntegral.integral_zero]
  have hbdy0 : dualResBdy ks G (by norm_num) 0 (fun _ => 0) 0 zk v = 0 := by
    rw [dualResBdy_def]; simp [v]
  refine ⟨sys, ks, G, 0, fun _ => 0, 0, zk, v, v', hv, memLp_const 0, ?_, ?_⟩
  · rw [lemma_explicit_dual ks G (by norm_num) 0 (memLp_const 0) 0 zk hv, hint0, hbdy0, zero_add,
      add_zero, Fin.sum_univ_one, dualResJump_def, brokenAdjointJump_def, hG0, hG0, hE11]
    simp [zk, G, v, e0]; norm_num
  · rw [hint0, hbdy0, zero_add, add_zero, Fin.sum_univ_one, literalDualResJump_def,
      brokenAdjointJump_def, hG0, hG0, hE11]; simp [zk, G, v, e0]; norm_num

end

end Papers.arxiv_2605_14082
