module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Lebeurrier, Titouan Vayer, Rémi
   Gribonval, "Path-conditioned training: a principled way to rescale ReLU neural networks",
   arXiv:2602.19799 (v1), https://arxiv.org/abs/2602.19799. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2602_19799.PathCondOpt
public import Papers.arxiv_2602_19799.PathLifting

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Closed-Form Coordinate Descent, Incremental Rescaling, and Gram Diagonal Autodiff

This module formalizes closed-form coordinate minimization of `pathCondObj`, the sparsity bound
`nnz(B) ≤ 2p`, the idealized teleportation-gradient algorithm, the path-conditioned rescaling
algorithm and its incremental `O(p)`-per-sweep implementation, the autodiff formula for `diag(G)`,
and `‖Φ(1)‖₁ = |P|` from Lebeurrier, Vayer, and Gribonval (`arXiv:2602.19799v2`), under standard
Lean axioms.

## Main declarations

- `coordRho`, `coordA`, `coordB`, `coordC`, `coordD`, `coordQuadEval`, `coordPosRoot`,
  `existsUnique_pos_root_coordQuadEval`, `hasDerivAt_pathCondObj_update`,
  `deriv_pathCondObj_update_eq_zero_iff`, `pathCondObj_update_log_coordPosRoot_le`,
  `pathCondObj_update_eq_iff`: closed-form 1D coordinate minimization.
- `dagIncidenceNnz`, `sum_card_in_add_out_eq_nnz`, `nnz_dagIncidenceMatrix_le_two_mul_card`,
  `idealTeleportGradStep`, `idealTeleportHalf`, `idealTeleportSeq`, `idealTeleportHalfSeq`,
  `IsOptimalIdealRescaling`, `idealTeleportSeq_zero`, `idealTeleportSeq_succ`,
  `pathLift_teleport_eq`, `evalDagNet_teleport_out_eq`, `dagNetOut_teleport_eq`,
  `idealTeleportHalfSeq_pathLift_eq`, `idealTeleportHalfSeq_dagNetOut_eq`,
  `isOptimalIdealRescaling_iff_gram`, `isOptimalIdealRescaling_iff_reduced`: sparsity and
  idealized teleportation-gradient algorithm.
- `pathCondCoordStep`, `pathCondSweep`, `pathCondIter`, `pathCondOptimalRescale`,
  `algLiteralRescale`, `DetailedState`, `DetailedInvariant`, `detailedInitState`,
  `detailedCoordStep`, `detailedCoordStep_equiv_and_invariant`, `detailedSweepStep`,
  `detailedSweepWithDelta`, `detailedSweep`, `detailedSweepDelta`, `detailedIter`,
  `detailedIterTol`, `detailedSweepDelta_nonneg`, `detailedSweep_equiv_and_invariant`,
  `detailedIter_equiv_and_invariant`, `detailedIter_from_init_equiv`,
  `detailedIterTol_invariant_and_antitone`, `detailedIterTol_eq_detailedIter_of_nonpos`,
  `detailedOptimalRescale_eq_and_admissible`: rescaling and incremental `O(p)` algorithms.
- `dagGramDiag`, `dagGramDiag_eq_sum_prod_sq`, `sum_pathLift_sq_eq_sum_pathLift_sqParam`,
  `hasFDerivAt_sum_pathLift_sqParam`, `hasFDerivAt_sum_abs_pathLift_sqParam`,
  `sum_abs_pathLift_one_eq_card`: Gram diagonal autodiff and path counting.

## Source correspondence

- §4 (`alg:ideal`, lines 535–549): `idealTeleportGradStep`, `idealTeleportHalf`,
  `idealTeleportSeq`, `idealTeleportHalfSeq`, `IsOptimalIdealRescaling`, `idealTeleportSeq_zero`,
  `idealTeleportSeq_succ`, `pathLift_teleport_eq`, `evalDagNet_teleport_out_eq`,
  `dagNetOut_teleport_eq`, `idealTeleportHalfSeq_pathLift_eq`,
  `idealTeleportHalfSeq_dagNetOut_eq`, `isOptimalIdealRescaling_iff_gram`,
  `isOptimalIdealRescaling_iff_reduced`.
- §4 (`lemma:calculate_degree_pol`, lines 593–606) and Appendix F (`lemma:calculate_degree_pol_2`,
  `eq:grad_h`, lines 1590–1657): `coordRho` through `pathCondObj_update_eq_iff`.
- §4 (`alg:rescaling_algorithm` and sparsity, lines 610–647): `dagIncidenceNnz` through
  `algLiteralRescale`.
- Appendix G (`sec:G_matrix`, `eq:diag_g`, lines 1661–1693): `dagGramDiag` through
  `hasFDerivAt_sum_abs_pathLift_sqParam`.
- Appendix H (`sec:appendix_algo`, `alg:detailed_rescaling`, lines 1698–1790): `DetailedState`
  through `detailedOptimalRescale_eq_and_admissible`.
- Appendix I (`sec:arch_stats`, lines 1795–1817): `sum_abs_pathLift_one_eq_card`.

## Formalization Notes

- `alg:rescaling_algorithm` (§4, line 629) and `alg:detailed_rescaling` (Appendix H, line 1789)
  return $D = e^{Bu} = D'$, whereas under $D' = D^{-2}$ (`prop:equiv_convex_problem`, Appendix F,
  line 1449) the optimal rescaling is $D = (D')^{-1/2} = e^{-\frac{1}{2} Bu}$; both
  `pathCondOptimalRescale` and `algLiteralRescale` are formalized and proved admissible.
- (Boundary/applicability note): Classical Fréchet differentiability of $\|\Phi(\omega)\|_1$ at
  $\omega = \theta^2$ (`sec:G_matrix`, Appendix G, line 1684) requires $\forall i, \theta_i \neq 0$
  because $\sum_p |\Phi_p(\omega)|$ is non-differentiable when some $\theta_i = 0$
  (`counterexample_sum_abs_pathLift_not_differentiable_at_zero` in
  `InitializationRegimes.lean`), whereas $\sum_p \Phi_p(\omega)$ is Fréchet differentiable
  unconditionally for all $\theta$.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_19799
open Finset Function Matrix
open scoped BigOperators

/-! ### 1. Closed-Form Coordinate Minimization -/

private theorem mulVec_update_eq {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℝ) (u : κ → ℝ) (h : κ) (t : ℝ) (i : ι) :
    (B *ᵥ Function.update u h t) i = (B *ᵥ u) i - B i h * u h + B i h * t := by
  simp only [Matrix.mulVec, dotProduct]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ h), Function.update_self,
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]]
  ring

private theorem sum_dagParam_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic) (h : HiddenNeuron G)
    (f : DagParam G → ℝ) : ∑ i : DagParam G, f i = (∑ i ∈ outParamSet G h, f i) +
      (∑ i ∈ inParamSet G h, f i) + ∑ i ∈ otherParamSet G h, f i := by
  have hother : otherParamSet G h = Finset.univ \ (inParamSet G h ∪ outParamSet G h) := by
    ext i; simp [otherParamSet_def, not_or]
  have huniv : (Finset.univ : Finset (DagParam G)) =
      (inParamSet G h ∪ outParamSet G h) ∪ otherParamSet G h := by
    rw [hother, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  rw [huniv, Finset.sum_union (hother ▸ Finset.disjoint_sdiff),
    Finset.sum_union (inParamSet_disjoint_outParamSet G hG h)]; ring

section CoordinateMinimization
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

/-- Residual exponential factor `exp((B u)_i - B_{i,h} u_h)` independent of `u h`. -/
def coordRho (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) (i : DagParam G) : ℝ :=
  Real.exp ((dagIncidenceMatrix G *ᵥ u) i - dagIncidenceMatrix G i h * u h)
theorem coordRho_def (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) (i : DagParam G) :
    coordRho G u h i =
      Real.exp ((dagIncidenceMatrix G *ᵥ u) i - dagIncidenceMatrix G i h * u h) := by rfl
theorem coordRho_pos (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) (i : DagParam G) :
    0 < coordRho G u h i := Real.exp_pos _
@[simp] theorem coordRho_update (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) (t : ℝ)
    (i : DagParam G) : coordRho G (Function.update u h t) h i = coordRho G u h i := by
  simp only [coordRho_def, mulVec_update_eq, Function.update_self]; congr 1; ring

theorem exp_mulVec_update_eq_coordRho (hG : G.IsAcyclic) (u : HiddenNeuron G → ℝ)
    (h : HiddenNeuron G) (t : ℝ) (i : DagParam G) :
    Real.exp ((dagIncidenceMatrix G *ᵥ Function.update u h t) i) =
      if i ∈ outParamSet G h then coordRho G u h i * Real.exp t
      else if i ∈ inParamSet G h then coordRho G u h i * Real.exp (-t)
      else coordRho G u h i := by
  rw [mulVec_update_eq, Real.exp_add, ← coordRho_def]
  rcases mem_inParamSet_or_outParamSet_or_otherParamSet G h i with hin | hout | hother
  · simp [Finset.disjoint_left.mp (inParamSet_disjoint_outParamSet G hG h) hin, hin]
  · simp [hout, dagIncidenceMatrix_of_mem_outParamSet G hG hout]
  · obtain ⟨hni, hno⟩ := (mem_otherParamSet_iff G).mp hother; simp [hno, hni, hother]

/-- Net degree imbalance `|in_h| - |out_h|` of hidden neuron `h`. -/
def coordA (h : HiddenNeuron G) : ℝ := ((inParamSet G h).card : ℝ) - ((outParamSet G h).card : ℝ)
theorem coordA_def (h : HiddenNeuron G) :
    coordA G h = ((inParamSet G h).card : ℝ) - ((outParamSet G h).card : ℝ) := by rfl
/-- Outgoing-parameter weighted residual sum `∑_{i ∈ out_h} ρ_{i,h} g_i`. -/
def coordB (g : DagParam G → ℝ) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) : ℝ :=
  ∑ i ∈ outParamSet G h, coordRho G u h i * g i
theorem coordB_def (g : DagParam G → ℝ) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) :
    coordB G g u h = ∑ i ∈ outParamSet G h, coordRho G u h i * g i := by rfl
/-- Incoming-parameter weighted residual sum `∑_{i ∈ in_h} ρ_{i,h} g_i`. -/
def coordC (g : DagParam G → ℝ) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) : ℝ :=
  ∑ i ∈ inParamSet G h, coordRho G u h i * g i
theorem coordC_def (g : DagParam G → ℝ) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) :
    coordC G g u h = ∑ i ∈ inParamSet G h, coordRho G u h i * g i := by rfl
/-- Unrelated-parameter weighted residual sum `∑_{i ∈ other_h} ρ_{i,h} g_i`. -/
def coordD (g : DagParam G → ℝ) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) : ℝ :=
  ∑ i ∈ otherParamSet G h, coordRho G u h i * g i
theorem coordD_def (g : DagParam G → ℝ) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) :
    coordD G g u h = ∑ i ∈ otherParamSet G h, coordRho G u h i * g i := by rfl
@[simp] theorem coordB_update (g : DagParam G → ℝ) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G)
    (t : ℝ) : coordB G g (Function.update u h t) h = coordB G g u h := by simp [coordB_def]
@[simp] theorem coordC_update (g : DagParam G → ℝ) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G)
    (t : ℝ) : coordC G g (Function.update u h t) h = coordC G g u h := by simp [coordC_def]
@[simp] theorem coordD_update (g : DagParam G → ℝ) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G)
    (t : ℝ) : coordD G g (Function.update u h t) h = coordD G g u h := by simp [coordD_def]

theorem neg_card_lt_coordA_and_coordA_lt_card (hG : G.IsAcyclic) (h : HiddenNeuron G) :
    -(Fintype.card (DagParam G) : ℝ) < coordA G h ∧
      coordA G h < (Fintype.card (DagParam G) : ℝ) := by
  have hin : (0 : ℝ) < (inParamSet G h).card := Nat.cast_pos.mpr (card_inParamSet_pos G h)
  have hout : (0 : ℝ) < (outParamSet G h).card := Nat.cast_pos.mpr (card_outParamSet_pos G h)
  have hsum : ((inParamSet G h).card : ℝ) + (outParamSet G h).card ≤ Fintype.card (DagParam G) :=
    by exact_mod_cast (Finset.card_union_of_disjoint (inParamSet_disjoint_outParamSet G hG h) ▸
      Finset.card_le_univ (inParamSet G h ∪ outParamSet G h))
  rw [coordA_def]; constructor <;> linarith

theorem coordB_pos {g : DagParam G → ℝ} (hg : ∀ i, 0 < g i) (u : HiddenNeuron G → ℝ)
    (h : HiddenNeuron G) : 0 < coordB G g u h :=
  Finset.sum_pos (fun i _ ↦ mul_pos (coordRho_pos G u h i) (hg i))
    (Finset.card_pos.mp (card_outParamSet_pos G h))
theorem coordC_pos {g : DagParam G → ℝ} (hg : ∀ i, 0 < g i) (u : HiddenNeuron G → ℝ)
    (h : HiddenNeuron G) : 0 < coordC G g u h :=
  Finset.sum_pos (fun i _ ↦ mul_pos (coordRho_pos G u h i) (hg i))
    (Finset.card_pos.mp (card_inParamSet_pos G h))
theorem coordD_nonneg {g : DagParam G → ℝ} (hg : ∀ i, 0 < g i) (u : HiddenNeuron G → ℝ)
    (h : HiddenNeuron G) : 0 ≤ coordD G g u h :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (coordRho_pos G u h i).le (hg i).le

/-- Degree-two polynomial `B_h (A_h + p) X^2 + A_h D_h X + C_h (A_h - p)` for coordinate `h`. -/
def coordQuadEval (g : DagParam G → ℝ) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) (X : ℝ) :
    ℝ := coordB G g u h * (coordA G h + Fintype.card (DagParam G)) * X ^ 2 +
  coordA G h * coordD G g u h * X + coordC G g u h * (coordA G h - Fintype.card (DagParam G))
theorem coordQuadEval_def (g : DagParam G → ℝ) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G)
    (X : ℝ) : coordQuadEval G g u h X =
      coordB G g u h * (coordA G h + Fintype.card (DagParam G)) * X ^ 2 +
        coordA G h * coordD G g u h * X +
        coordC G g u h * (coordA G h - Fintype.card (DagParam G)) := by rfl
/-- Explicit positive quadratic root `r_h` for the coordinate update at hidden neuron `h`. -/
def coordPosRoot (g : DagParam G → ℝ) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) : ℝ :=
  (-(coordA G h * coordD G g u h) +
    Real.sqrt ((coordA G h * coordD G g u h) ^ 2 -
      4 * (coordB G g u h * (coordA G h + Fintype.card (DagParam G))) *
        (coordC G g u h * (coordA G h - Fintype.card (DagParam G))))) /
    (2 * (coordB G g u h * (coordA G h + Fintype.card (DagParam G))))
theorem coordPosRoot_def (g : DagParam G → ℝ) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) :
    coordPosRoot G g u h = (-(coordA G h * coordD G g u h) +
      Real.sqrt ((coordA G h * coordD G g u h) ^ 2 -
        4 * (coordB G g u h * (coordA G h + Fintype.card (DagParam G))) *
          (coordC G g u h * (coordA G h - Fintype.card (DagParam G))))) /
      (2 * (coordB G g u h * (coordA G h + Fintype.card (DagParam G)))) := by rfl

private theorem coordQuadEval_sign_info (hG : G.IsAcyclic) {g : DagParam G → ℝ}
    (hg : ∀ i, 0 < g i) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) :
    0 < coordPosRoot G g u h ∧ ∀ {X : ℝ}, 0 < X →
      (X < coordPosRoot G g u h → coordQuadEval G g u h X < 0) ∧
      (coordPosRoot G g u h < X → 0 < coordQuadEval G g u h X) ∧
      (coordQuadEval G g u h X = 0 ↔ X = coordPosRoot G g u h) := by
  obtain ⟨hA_gt, hA_lt⟩ := neg_card_lt_coordA_and_coordA_lt_card G hG h
  set a := coordB G g u h * (coordA G h + Fintype.card (DagParam G))
  set b := coordA G h * coordD G g u h
  set c := coordC G g u h * (coordA G h - Fintype.card (DagParam G))
  have ha : 0 < a := mul_pos (coordB_pos G hg u h) (by linarith)
  have hc : c < 0 := mul_neg_of_pos_of_neg (coordC_pos G hg u h) (by linarith)
  set s := Real.sqrt (b ^ 2 - 4 * a * c)
  have habs_lt : |b| < s :=
    Real.sqrt_sq_eq_abs b ▸ Real.sqrt_lt_sqrt (sq_nonneg b) (by nlinarith)
  have hr : 0 < coordPosRoot G g u h := div_pos (by linarith [le_abs_self b]) (by linarith)
  have h2ar : 2 * a * coordPosRoot G g u h = -b + s := mul_div_cancel₀ (-b + s) (by linarith)
  have hsq : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt (by nlinarith [sq_nonneg b])
  refine ⟨hr, fun {X} hX ↦ ?_⟩
  have hfac : 4 * a * coordQuadEval G g u h X =
      2 * a * (X - coordPosRoot G g u h) * (2 * a * X + (b + s)) := by
    rw [mul_sub, h2ar]; change 4 * a * (a * X ^ 2 + b * X + c) = _; linear_combination hsq
  have hpos2 : 0 < 2 * a * X + (b + s) := by nlinarith [neg_le_abs b]
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_, ⟨fun h0 ↦ ?_, fun hEq ↦ ?_⟩⟩
  · have hp : 4 * a * coordQuadEval G g u h X < 0 :=
      hfac ▸ mul_neg_of_neg_of_pos (by nlinarith) hpos2
    nlinarith
  · have hp : 0 < 4 * a * coordQuadEval G g u h X := hfac ▸ mul_pos (by nlinarith) hpos2
    nlinarith
  · rw [h0, mul_zero] at hfac
    linarith [(mul_eq_zero.mp ((mul_eq_zero.mp hfac.symm).resolve_right hpos2.ne')).resolve_left
      (by linarith)]
  · subst hEq; rw [sub_self, mul_zero, zero_mul] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left (by linarith)

theorem coordPosRoot_pos (hG : G.IsAcyclic) {g : DagParam G → ℝ} (hg : ∀ i, 0 < g i)
    (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) : 0 < coordPosRoot G g u h :=
  (coordQuadEval_sign_info G hG hg u h).1
theorem coordQuadEval_pos_iff_eq_coordPosRoot (hG : G.IsAcyclic) {g : DagParam G → ℝ}
    (hg : ∀ i, 0 < g i) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) {X : ℝ} (hX : 0 < X) :
    coordQuadEval G g u h X = 0 ↔ X = coordPosRoot G g u h :=
  ((coordQuadEval_sign_info G hG hg u h).2 hX).2.2
theorem existsUnique_pos_root_coordQuadEval (hG : G.IsAcyclic) {g : DagParam G → ℝ}
    (hg : ∀ i, 0 < g i) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) :
    ∃! X : ℝ, 0 < X ∧ coordQuadEval G g u h X = 0 :=
  ⟨coordPosRoot G g u h, ⟨coordPosRoot_pos G hG hg u h,
    (coordQuadEval_pos_iff_eq_coordPosRoot G hG hg u h (coordPosRoot_pos G hG hg u h)).mpr rfl⟩,
    fun _ ⟨hX, h0⟩ ↦ (coordQuadEval_pos_iff_eq_coordPosRoot G hG hg u h hX).mp h0⟩

private theorem coordDenom_pos {g : DagParam G → ℝ} (hg : ∀ i, 0 < g i)
    (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) (t : ℝ) :
    0 < Real.exp t * coordB G g u h + Real.exp (-t) * coordC G g u h + coordD G g u h := by
  linarith [mul_pos (Real.exp_pos t) (coordB_pos G hg u h),
    mul_pos (Real.exp_pos (-t)) (coordC_pos G hg u h), coordD_nonneg G hg u h]

private theorem pathCondObj_update_formula (hG : G.IsAcyclic) (g : DagParam G → ℝ)
    (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) (t : ℝ) :
    pathCondObj (dagIncidenceMatrix G) g (Function.update u h t) =
      (Fintype.card (DagParam G) : ℝ) * Real.log (Real.exp t * coordB G g u h +
        Real.exp (-t) * coordC G g u h + coordD G g u h) + coordA G h * t -
        ∑ i : DagParam G, ((dagIncidenceMatrix G *ᵥ u) i - dagIncidenceMatrix G i h * u h) := by
  rw [pathCondObj_def]
  have hexp_sum : ∑ i : DagParam G,
      Real.exp ((dagIncidenceMatrix G *ᵥ Function.update u h t) i) * g i =
        Real.exp t * coordB G g u h + Real.exp (-t) * coordC G g u h + coordD G g u h := by
    rw [sum_dagParam_partition G hG h, coordB_def, coordC_def, coordD_def,
      Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i hi ↦ ?_) (Finset.sum_congr rfl fun i hi ↦ ?_))
      (Finset.sum_congr rfl fun i hi ↦ ?_)
    · rw [exp_mulVec_update_eq_coordRho G hG u h t i]; simp [hi, mul_left_comm, mul_comm]
    · have hno := Finset.disjoint_left.mp (inParamSet_disjoint_outParamSet G hG h) hi
      rw [exp_mulVec_update_eq_coordRho G hG u h t i]; simp [hno, hi, mul_left_comm, mul_comm]
    · obtain ⟨hni, hno⟩ := (mem_otherParamSet_iff G).mp hi
      rw [exp_mulVec_update_eq_coordRho G hG u h t i]; simp [hno, hni]
  have hcol_sum : ∑ i : DagParam G, dagIncidenceMatrix G i h = -coordA G h := by
    rw [sum_dagParam_partition G hG h, coordA_def,
      Finset.sum_congr rfl fun i hi ↦ dagIncidenceMatrix_of_mem_outParamSet G hG hi,
      Finset.sum_congr rfl fun i hi ↦ dagIncidenceMatrix_of_mem_inParamSet G hi,
      Finset.sum_congr rfl fun i hi ↦ dagIncidenceMatrix_of_mem_otherParamSet G hi]; simp; ring
  have hlin_sum : ∑ i : DagParam G, (dagIncidenceMatrix G *ᵥ Function.update u h t) i =
      (∑ i : DagParam G, ((dagIncidenceMatrix G *ᵥ u) i - dagIncidenceMatrix G i h * u h)) -
        coordA G h * t := by
    simp_rw [mulVec_update_eq, Finset.sum_add_distrib, ← Finset.sum_mul, hcol_sum]; ring
  rw [hexp_sum, hlin_sum]; ring

theorem hasDerivAt_pathCondObj_update (hG : G.IsAcyclic) {g : DagParam G → ℝ}
    (hg : ∀ i, 0 < g i) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) (t : ℝ) :
    HasDerivAt (fun s ↦ pathCondObj (dagIncidenceMatrix G) g (Function.update u h s))
      ((Fintype.card (DagParam G) : ℝ) *
          (Real.exp t * coordB G g u h - Real.exp (-t) * coordC G g u h) /
        (Real.exp t * coordB G g u h + Real.exp (-t) * coordC G g u h + coordD G g u h) +
        coordA G h) t := by
  rw [funext (pathCondObj_update_formula G hG g u h)]
  have hd1 : HasDerivAt (fun s ↦ Real.exp s * coordB G g u h) (Real.exp t * coordB G g u h) t := by
    simpa using (Real.hasDerivAt_exp t).mul_const (coordB G g u h)
  have hd2 : HasDerivAt (fun s ↦ Real.exp (-s) * coordC G g u h)
      (-(Real.exp (-t) * coordC G g u h)) t :=
    (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).mul_const
      (coordC G g u h)).congr_deriv (by ring)
  have hd_in : HasDerivAt
      (fun s ↦ Real.exp s * coordB G g u h + Real.exp (-s) * coordC G g u h + coordD G g u h)
      (Real.exp t * coordB G g u h - Real.exp (-t) * coordC G g u h) t := by
    simpa [sub_eq_add_neg] using (hd1.add hd2).add_const (coordD G g u h)
  have hd_log := (hd_in.log (coordDenom_pos G hg u h t).ne').const_mul
    (Fintype.card (DagParam G) : ℝ)
  have hd_lin := ((hasDerivAt_id t).const_mul (coordA G h)).congr_deriv (mul_one _)
  exact ((hd_log.add hd_lin).sub_const _).congr_deriv (by ring)

private theorem deriv_pathCondObj_update_eq_quad_div (hG : G.IsAcyclic) {g : DagParam G → ℝ}
    (hg : ∀ i, 0 < g i) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) (t : ℝ) :
    deriv (fun s ↦ pathCondObj (dagIncidenceMatrix G) g (Function.update u h s)) t =
      coordQuadEval G g u h (Real.exp t) / (Real.exp t *
        (Real.exp t * coordB G g u h + Real.exp (-t) * coordC G g u h + coordD G g u h)) := by
  rw [(hasDerivAt_pathCondObj_update G hG hg u h t).deriv]
  have hD_pos := coordDenom_pos G hg u h t
  have hexp_mul : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  rw [div_add' _ _ _ hD_pos.ne', eq_div_iff (mul_pos (Real.exp_pos t) hD_pos).ne',
    div_mul_eq_mul_div, div_eq_iff hD_pos.ne', coordQuadEval_def]
  linear_combination -(coordC G g u h * ((Fintype.card (DagParam G) : ℝ) - coordA G h) *
    (Real.exp t * coordB G g u h + Real.exp (-t) * coordC G g u h + coordD G g u h)) * hexp_mul
theorem deriv_pathCondObj_update_eq_zero_iff (hG : G.IsAcyclic) {g : DagParam G → ℝ}
    (hg : ∀ i, 0 < g i) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) (t : ℝ) :
    deriv (fun s ↦ pathCondObj (dagIncidenceMatrix G) g (Function.update u h s)) t = 0 ↔
      t = Real.log (coordPosRoot G g u h) := by
  rw [deriv_pathCondObj_update_eq_quad_div G hG hg u h t, div_eq_zero_iff,
    or_iff_left (mul_pos (Real.exp_pos t) (coordDenom_pos G hg u h t)).ne',
    coordQuadEval_pos_iff_eq_coordPosRoot G hG hg u h (Real.exp_pos t)]
  have hr_pos := coordPosRoot_pos G hG hg u h
  exact ⟨fun hEq ↦ by rw [← hEq, Real.log_exp], fun hEq ↦ by rw [hEq, Real.exp_log hr_pos]⟩
private theorem pathCondObj_update_lt_of_ne (hG : G.IsAcyclic) {g : DagParam G → ℝ}
    (hg : ∀ i, 0 < g i) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) {t : ℝ}
    (hne : t ≠ Real.log (coordPosRoot G g u h)) :
    pathCondObj (dagIncidenceMatrix G) g
        (Function.update u h (Real.log (coordPosRoot G g u h))) <
      pathCondObj (dagIncidenceMatrix G) g (Function.update u h t) := by
  set φ : ℝ → ℝ := fun s ↦ pathCondObj (dagIncidenceMatrix G) g (Function.update u h s)
  set t₀ : ℝ := Real.log (coordPosRoot G g u h)
  have hcont : Continuous φ := continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_pathCondObj_update G hG hg u h s).continuousAt
  obtain ⟨hr_pos, hsign⟩ := coordQuadEval_sign_info G hG hg u h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine strictAntiOn_of_deriv_neg (convex_Iic t₀) hcont.continuousOn (fun x hx ↦ ?_)
      (Set.mem_Iic.mpr hlt.le) (Set.mem_Iic.mpr le_rfl) hlt
    rw [interior_Iic, Set.mem_Iio] at hx; rw [deriv_pathCondObj_update_eq_quad_div G hG hg u h x]
    exact div_neg_of_neg_of_pos ((hsign (Real.exp_pos x)).1
      (by simpa [t₀, Real.exp_log hr_pos] using Real.exp_lt_exp.mpr hx))
      (mul_pos (Real.exp_pos x) (coordDenom_pos G hg u h x))
  · refine strictMonoOn_of_deriv_pos (convex_Ici t₀) hcont.continuousOn (fun x hx ↦ ?_)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt
    rw [interior_Ici, Set.mem_Ioi] at hx; rw [deriv_pathCondObj_update_eq_quad_div G hG hg u h x]
    exact div_pos ((hsign (Real.exp_pos x)).2.1
      (by simpa [t₀, Real.exp_log hr_pos] using Real.exp_lt_exp.mpr hx))
      (mul_pos (Real.exp_pos x) (coordDenom_pos G hg u h x))
theorem pathCondObj_update_log_coordPosRoot_le (hG : G.IsAcyclic) {g : DagParam G → ℝ}
    (hg : ∀ i, 0 < g i) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) (t : ℝ) :
    pathCondObj (dagIncidenceMatrix G) g
        (Function.update u h (Real.log (coordPosRoot G g u h))) ≤
      pathCondObj (dagIncidenceMatrix G) g (Function.update u h t) :=
  if hEq : t = Real.log (coordPosRoot G g u h) then by rw [hEq]
  else (pathCondObj_update_lt_of_ne G hG hg u h hEq).le
theorem pathCondObj_update_eq_iff (hG : G.IsAcyclic) {g : DagParam G → ℝ}
    (hg : ∀ i, 0 < g i) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) (t : ℝ) :
    pathCondObj (dagIncidenceMatrix G) g (Function.update u h t) =
      pathCondObj (dagIncidenceMatrix G) g
        (Function.update u h (Real.log (coordPosRoot G g u h))) ↔
      t = Real.log (coordPosRoot G g u h) :=
  ⟨fun heq ↦ by by_contra hne; exact (pathCondObj_update_lt_of_ne G hG hg u h hne).ne' heq,
   fun hEq ↦ by rw [hEq]⟩
end CoordinateMinimization

/-! ### 2. Incidence Matrix Sparsity and Rescaling Algorithms -/

section SparsityAndAlgorithms
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

/-- Number of nonzero entries `nnz(B)` of `dagIncidenceMatrix G`. -/
def dagIncidenceNnz : ℕ := (Finset.univ.filter fun p : DagParam G × HiddenNeuron G ↦
  dagIncidenceMatrix G p.1 p.2 ≠ 0).card
theorem dagIncidenceNnz_def : dagIncidenceNnz G = (Finset.univ.filter
    fun p : DagParam G × HiddenNeuron G ↦ dagIncidenceMatrix G p.1 p.2 ≠ 0).card := by rfl
theorem sum_card_in_add_out_eq_nnz (hG : G.IsAcyclic) :
    ∑ h : HiddenNeuron G, ((inParamSet G h).card + (outParamSet G h).card) =
      dagIncidenceNnz G := by
  rw [dagIncidenceNnz_def]; have hprod : (Finset.univ : Finset (DagParam G × HiddenNeuron G)) =
      (Finset.univ : Finset (DagParam G)) ×ˢ (Finset.univ : Finset (HiddenNeuron G)) := rfl
  have hcard : ((Finset.univ : Finset (DagParam G × HiddenNeuron G)).filter
      (fun p ↦ dagIncidenceMatrix G p.1 p.2 ≠ 0)).card = ∑ h : HiddenNeuron G,
        (Finset.univ.filter (fun i : DagParam G ↦ dagIncidenceMatrix G i h ≠ 0)).card := by
    rw [hprod, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
    exact Finset.sum_congr rfl fun h _ ↦ by rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
  rw [hcard]; refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← Finset.card_union_of_disjoint (inParamSet_disjoint_outParamSet G hG h)]
  congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases mem_inParamSet_or_outParamSet_or_otherParamSet G h i with hin | hout | hother
  · simp [hin]
  · simp [hout, dagIncidenceMatrix_of_mem_outParamSet G hG hout]
  · obtain ⟨hni, hno⟩ := (mem_otherParamSet_iff G).mp hother; simp [hni, hno, hother]
theorem sum_card_in_add_out_le_two_mul_card :
    ∑ h : HiddenNeuron G, ((inParamSet G h).card + (outParamSet G h).card) ≤
      2 * Fintype.card (DagParam G) := by
  have hrw : ∀ s : HiddenNeuron G → Finset (DagParam G), ∑ h : HiddenNeuron G, (s h).card =
      ∑ i : DagParam G, (Finset.univ.filter (fun h : HiddenNeuron G ↦ i ∈ s h)).card := fun s ↦ by
    simp_rw [Finset.card_eq_sum_ones]; have h1 : ∀ h, ∑ i ∈ s h, 1 =
        ∑ i : DagParam G, if i ∈ s h then 1 else 0 := fun h ↦ by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [h1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (sum_filter _ _).symm
  rw [Finset.sum_add_distrib, hrw (inParamSet G), hrw (outParamSet G), ← Finset.sum_add_distrib]
  have hle : ∀ i : DagParam G,
      (Finset.univ.filter (fun h : HiddenNeuron G ↦ i ∈ inParamSet G h)).card +
        (Finset.univ.filter (fun h : HiddenNeuron G ↦ i ∈ outParamSet G h)).card ≤ 2 := fun i ↦ by
    have hin : (Finset.univ.filter (fun h : HiddenNeuron G ↦ i ∈ inParamSet G h)).card ≤ 1 :=
      Finset.card_le_one.mpr fun h₁ hh₁ h₂ hh₂ ↦ by
        rw [Finset.mem_filter] at hh₁ hh₂; rcases i with e | h₀
        · exact Subtype.ext (((mem_inParamSet_inl G).mp hh₁.2).symm.trans
            ((mem_inParamSet_inl G).mp hh₂.2))
        · exact ((mem_inParamSet_inr G).mp hh₁.2).symm.trans ((mem_inParamSet_inr G).mp hh₂.2)
    have hout : (Finset.univ.filter (fun h : HiddenNeuron G ↦ i ∈ outParamSet G h)).card ≤ 1 :=
      Finset.card_le_one.mpr fun h₁ hh₁ h₂ hh₂ ↦ by
        rw [Finset.mem_filter] at hh₁ hh₂; rcases i with e | h₀
        · exact Subtype.ext (((mem_outParamSet_inl G).mp hh₁.2).symm.trans
            ((mem_outParamSet_inl G).mp hh₂.2))
        · exact False.elim (notMem_outParamSet_inr G hh₁.2)
    omega
  exact (Finset.sum_le_sum fun i _ ↦ hle i).trans
    (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm])
theorem nnz_dagIncidenceMatrix_le_two_mul_card (hG : G.IsAcyclic) :
    dagIncidenceNnz G ≤ 2 * Fintype.card (DagParam G) ∧ ∑ h : HiddenNeuron G,
      ((inParamSet G h).card + (outParamSet G h).card) ≤ 2 * Fintype.card (DagParam G) :=
  sum_card_in_add_out_eq_nnz G hG ▸
    ⟨sum_card_in_add_out_le_two_mul_card G, sum_card_in_add_out_le_two_mul_card G⟩

/-- Combined teleportation-and-gradient step `θ_{k+1} = D_k θ_k - μ_k ∇L(D_k θ_k)`. -/
def idealTeleportGradStep {ι : Type*} (d θ gradL : ι → ℝ) (μ : ℝ) : ι → ℝ :=
  fun i ↦ d i * θ i - μ * gradL i
theorem idealTeleportGradStep_def {ι : Type*} (d θ gradL : ι → ℝ) (μ : ℝ) :
    idealTeleportGradStep d θ gradL μ = fun i ↦ d i * θ i - μ * gradL i := by rfl
@[simp] theorem idealTeleportGradStep_apply {ι : Type*} (d θ gradL : ι → ℝ) (μ : ℝ) (i : ι) :
    idealTeleportGradStep d θ gradL μ i = d i * θ i - μ * gradL i := by rfl
theorem pathLift_teleport_eq (hG : G.IsAcyclic) {d : DagParam G → ℝ}
    (hd : d ∈ admissibleRescalingSet G) (θ : DagParam G → ℝ) :
    pathLift G (fun i ↦ d i * θ i) = pathLift G θ := by
  obtain ⟨g, hg, rfl⟩ := (rescalingGroup_eq_admissibleRescalingSet G hG d).mpr hd
  exact pathLift_rescale G hG hg θ
theorem evalDagNet_teleport_out_eq (hG : G.IsAcyclic) {d : DagParam G → ℝ}
    (hd : d ∈ admissibleRescalingSet G) (θ : DagParam G → ℝ) (x : V → ℝ) {v : V}
    (hv : v ∈ outNeurons G) :
    evalDagNet G hG (fun i ↦ d i * θ i) x v = evalDagNet G hG θ x v := by
  obtain ⟨g, hg, rfl⟩ := (rescalingGroup_eq_admissibleRescalingSet G hG d).mpr hd
  exact evalDagNet_rescale_of_mem_outNeurons G hG hg θ x hv
theorem dagNetOut_teleport_eq (hG : G.IsAcyclic) {d : DagParam G → ℝ}
    (hd : d ∈ admissibleRescalingSet G) (θ : DagParam G → ℝ) :
    dagNetOut G hG (fun i ↦ d i * θ i) = dagNetOut G hG θ := by
  ext x v; exact evalDagNet_teleport_out_eq G hG hd θ x v.2

/-- Teleportation half-step `θ_{k+1/2} = D_k θ_k` of the idealized rescaling algorithm. -/
def idealTeleportHalf (d θ : DagParam G → ℝ) : DagParam G → ℝ :=
  fun i ↦ d i * θ i

/-- Definitional unfolding of `idealTeleportHalf`. -/
theorem idealTeleportHalf_def (d θ : DagParam G → ℝ) :
    idealTeleportHalf G d θ = fun i ↦ d i * θ i := by rfl

/-- Pointwise evaluation of `idealTeleportHalf`. -/
@[simp] theorem idealTeleportHalf_apply (d θ : DagParam G → ℝ) (i : DagParam G) :
    idealTeleportHalf G d θ i = d i * θ i := by rfl

/-- Iterative sequence `(θ_k)_{k ≥ 0}` of the idealized rescaling algorithm: starting from `θ₀`,
each iteration applies the teleportation half-step `θ_{k+1/2} = D_k θ_k` followed by the gradient
step `θ_{k+1} = θ_{k+1/2} - μ_k ∇L(θ_{k+1/2})`. -/
def idealTeleportSeq (dSched : ℕ → (DagParam G → ℝ) → (DagParam G → ℝ)) (μSched : ℕ → ℝ)
    (gradL : (DagParam G → ℝ) → (DagParam G → ℝ)) (θ₀ : DagParam G → ℝ) :
    ℕ → (DagParam G → ℝ)
  | 0 => θ₀
  | k + 1 =>
    let θk := idealTeleportSeq dSched μSched gradL θ₀ k
    let dk := dSched k θk
    idealTeleportGradStep dk θk (gradL (idealTeleportHalf G dk θk)) (μSched k)

/-- Teleported half-step iterate `θ_{k+1/2} = D_k θ_k` along `idealTeleportSeq`. -/
def idealTeleportHalfSeq (dSched : ℕ → (DagParam G → ℝ) → (DagParam G → ℝ)) (μSched : ℕ → ℝ)
    (gradL : (DagParam G → ℝ) → (DagParam G → ℝ)) (θ₀ : DagParam G → ℝ) (k : ℕ) :
    DagParam G → ℝ :=
  idealTeleportHalf G (dSched k (idealTeleportSeq G dSched μSched gradL θ₀ k))
    (idealTeleportSeq G dSched μSched gradL θ₀ k)

/-- Definitional unfolding of `idealTeleportHalfSeq`. -/
theorem idealTeleportHalfSeq_def (dSched : ℕ → (DagParam G → ℝ) → (DagParam G → ℝ))
    (μSched : ℕ → ℝ) (gradL : (DagParam G → ℝ) → (DagParam G → ℝ)) (θ₀ : DagParam G → ℝ)
    (k : ℕ) :
    idealTeleportHalfSeq G dSched μSched gradL θ₀ k =
      idealTeleportHalf G (dSched k (idealTeleportSeq G dSched μSched gradL θ₀ k))
        (idealTeleportSeq G dSched μSched gradL θ₀ k) := by rfl

/-- Base case of `idealTeleportSeq`: the initial iterate is `θ₀`. -/
@[simp] theorem idealTeleportSeq_zero (dSched : ℕ → (DagParam G → ℝ) → (DagParam G → ℝ))
    (μSched : ℕ → ℝ) (gradL : (DagParam G → ℝ) → (DagParam G → ℝ)) (θ₀ : DagParam G → ℝ) :
    idealTeleportSeq G dSched μSched gradL θ₀ 0 = θ₀ := by rfl

/-- Recursive step of `idealTeleportSeq`: `θ_{k+1} = θ_{k+1/2} - μ_k ∇L(θ_{k+1/2})`. -/
theorem idealTeleportSeq_succ (dSched : ℕ → (DagParam G → ℝ) → (DagParam G → ℝ))
    (μSched : ℕ → ℝ) (gradL : (DagParam G → ℝ) → (DagParam G → ℝ)) (θ₀ : DagParam G → ℝ)
    (k : ℕ) :
    idealTeleportSeq G dSched μSched gradL θ₀ (k + 1) =
      fun i ↦ idealTeleportHalfSeq G dSched μSched gradL θ₀ k i -
        μSched k * gradL (idealTeleportHalfSeq G dSched μSched gradL θ₀ k) i := by
  rfl

/-- Optimality predicate for `(α, d)` in the idealized rescaling criterion: `α > 0`,
`d ∈ admissibleRescalingSet G`, and `(α, d)` minimizes the generalized logdet Bregman divergence
`logdetPlusDiv (α • dagPathKernel G (d * θ)) I` over all `α' > 0` and admissible `d₁`. -/
def IsOptimalIdealRescaling (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (α : ℝ)
    (d : DagParam G → ℝ) : Prop :=
  ∃ hα : 0 < α, d ∈ admissibleRescalingSet G ∧
    let _ := fintypeOutputPath G hG
    ∀ (α' : ℝ) (hα' : 0 < α') (d₁ : DagParam G → ℝ), d₁ ∈ admissibleRescalingSet G →
      logdetPlusDiv
          ((posSemidef_dagPathKernel G hG (fun i ↦ d i * θ i)).smul hα.le).isHermitian
          Matrix.isHermitian_one ≤
        logdetPlusDiv
          ((posSemidef_dagPathKernel G hG (fun i ↦ d₁ i * θ i)).smul hα'.le).isHermitian
          Matrix.isHermitian_one

/-- Definitional unfolding of `IsOptimalIdealRescaling`. -/
theorem isOptimalIdealRescaling_def (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (α : ℝ)
    (d : DagParam G → ℝ) :
    IsOptimalIdealRescaling G hG θ α d ↔
      ∃ hα : 0 < α, d ∈ admissibleRescalingSet G ∧
        let _ := fintypeOutputPath G hG
        ∀ (α' : ℝ) (hα' : 0 < α') (d₁ : DagParam G → ℝ), d₁ ∈ admissibleRescalingSet G →
          logdetPlusDiv
              ((posSemidef_dagPathKernel G hG (fun i ↦ d i * θ i)).smul hα.le).isHermitian
              Matrix.isHermitian_one ≤
            logdetPlusDiv
              ((posSemidef_dagPathKernel G hG (fun i ↦ d₁ i * θ i)).smul hα'.le).isHermitian
              Matrix.isHermitian_one := by
  rfl

/-- Along `idealTeleportSeq`, whenever the step-`k` rescaling is admissible, the teleported
half-step preserves the path-lifting vector: `Φ(θ_{k+1/2}) = Φ(θ_k)`. -/
theorem idealTeleportHalfSeq_pathLift_eq (hG : G.IsAcyclic)
    (dSched : ℕ → (DagParam G → ℝ) → (DagParam G → ℝ)) (μSched : ℕ → ℝ)
    (gradL : (DagParam G → ℝ) → (DagParam G → ℝ)) (θ₀ : DagParam G → ℝ) (k : ℕ)
    (hd : dSched k (idealTeleportSeq G dSched μSched gradL θ₀ k) ∈ admissibleRescalingSet G) :
    pathLift G (idealTeleportHalfSeq G dSched μSched gradL θ₀ k) =
      pathLift G (idealTeleportSeq G dSched μSched gradL θ₀ k) :=
  pathLift_teleport_eq G hG hd _

/-- Along `idealTeleportSeq`, whenever the step-`k` rescaling is admissible, the teleported
half-step preserves all network outputs: `f_{θ_{k+1/2}}(x) = f_{θ_k}(x)`. -/
theorem idealTeleportHalfSeq_dagNetOut_eq (hG : G.IsAcyclic)
    (dSched : ℕ → (DagParam G → ℝ) → (DagParam G → ℝ)) (μSched : ℕ → ℝ)
    (gradL : (DagParam G → ℝ) → (DagParam G → ℝ)) (θ₀ : DagParam G → ℝ) (k : ℕ)
    (hd : dSched k (idealTeleportSeq G dSched μSched gradL θ₀ k) ∈ admissibleRescalingSet G)
    (x : V → ℝ) :
    dagNetOut G hG (idealTeleportHalfSeq G dSched μSched gradL θ₀ k) x =
      dagNetOut G hG (idealTeleportSeq G dSched μSched gradL θ₀ k) x :=
  congrFun (dagNetOut_teleport_eq G hG hd _) x

/-- Equivalence between `IsOptimalIdealRescaling` and minimization of the reduced logdet
objective via `dag_min_logdetPlusDiv_iff_min_reduced`. -/
theorem isOptimalIdealRescaling_iff_reduced (hG : G.IsAcyclic) (θ : DagParam G → ℝ) {r : ℕ}
    {U : Matrix (OutputPath G) (Fin r) ℝ} {sigma : Fin r → ℝ}
    {V' : Matrix (DagParam G) (Fin r) ℝ}
    (hσ : ∀ k, 0 < sigma k)
    (hU : let _ := fintypeOutputPath G hG; Uᵀ * U = 1)
    (hV : V'ᵀ * V' = 1)
    (hSVD : pathLiftJacobian G θ = U * Matrix.diagonal sigma * V'ᵀ) (hr_pos : 0 < r)
    {α : ℝ} (hα : 0 < α) {d : DagParam G → ℝ} (hd : d ∈ admissibleRescalingSet G) :
    let _ := fintypeOutputPath G hG
    IsOptimalIdealRescaling G hG θ α d ↔
      (∀ d' ∈ admissibleRescalingSet G,
        (r : ℝ) *
            Real.log (∑ i, (d i)⁻¹ ^ 2 * ((pathLiftJacobian G θ)ᵀ * pathLiftJacobian G θ) i i) -
          Real.log (V'ᵀ * Matrix.diagonal (fun i ↦ (d i)⁻¹ ^ 2) * V').det ≤
        (r : ℝ) *
            Real.log (∑ i, d' i * ((pathLiftJacobian G θ)ᵀ * pathLiftJacobian G θ) i i) -
          Real.log (V'ᵀ * Matrix.diagonal d' * V').det) ∧
      α = (r : ℝ) /
        (∑ i, (d i)⁻¹ ^ 2 * ((pathLiftJacobian G θ)ᵀ * pathLiftJacobian G θ) i i) := by
  intro _
  rw [isOptimalIdealRescaling_def]
  exact ⟨fun ⟨_, _, hmin⟩ ↦
      (dag_min_logdetPlusDiv_iff_min_reduced G hG θ hσ hU hV hSVD hr_pos hα hd).mp hmin,
    fun hred ↦ ⟨hα, hd,
      (dag_min_logdetPlusDiv_iff_min_reduced G hG θ hσ hU hV hSVD hr_pos hα hd).mpr hred⟩⟩

/-- Equivalence between `IsOptimalIdealRescaling` (defined on the path kernel `P_{Dθ}`) and
minimization of `logdetPlusDiv (α • G_{Dθ}) I` over the Gram matrix
`G_{Dθ} = ∂Φ(Dθ)ᵀ ∂Φ(Dθ)` (`alg:ideal`, line 543). -/
theorem isOptimalIdealRescaling_iff_gram (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (α : ℝ)
    (d : DagParam G → ℝ) :
    IsOptimalIdealRescaling G hG θ α d ↔
      ∃ hα : 0 < α, d ∈ admissibleRescalingSet G ∧
        let _ := fintypeOutputPath G hG
        ∀ (α' : ℝ) (hα' : 0 < α') (d₁ : DagParam G → ℝ), d₁ ∈ admissibleRescalingSet G →
          logdetPlusDiv
              ((posSemidef_transpose_mul_self
                  (pathLiftJacobian G (fun i ↦ d i * θ i))).smul hα.le).isHermitian
              Matrix.isHermitian_one ≤
            logdetPlusDiv
              ((posSemidef_transpose_mul_self
                  (pathLiftJacobian G (fun i ↦ d₁ i * θ i))).smul hα'.le).isHermitian
              Matrix.isHermitian_one := by
  rw [isOptimalIdealRescaling_def]
  exact exists_congr fun hα ↦ and_congr_right fun hd ↦
    forall₂_congr fun α' hα' ↦ forall₂_congr fun d₁ hd₁ ↦ by
      rw [dag_logdetPlusDiv_pathKernel_eq_gram G hG θ hα hd,
        dag_logdetPlusDiv_pathKernel_eq_gram G hG θ hα' hd₁]


/-- Exact closed-form coordinate-descent update at hidden neuron `h`. -/
def pathCondCoordStep (g : DagParam G → ℝ) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) :
    HiddenNeuron G → ℝ := Function.update u h (Real.log (coordPosRoot G g u h))
theorem pathCondCoordStep_def (g : DagParam G → ℝ) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) :
    pathCondCoordStep G g u h = Function.update u h (Real.log (coordPosRoot G g u h)) := by rfl
/-- One full coordinate-descent sweep through an ordered list of hidden neurons. -/
def pathCondSweep (g : DagParam G → ℝ) (order : List (HiddenNeuron G))
    (u : HiddenNeuron G → ℝ) : HiddenNeuron G → ℝ := order.foldl (pathCondCoordStep G g) u
theorem pathCondSweep_def (g : DagParam G → ℝ) (order : List (HiddenNeuron G))
    (u : HiddenNeuron G → ℝ) : pathCondSweep G g order u = order.foldl (pathCondCoordStep G g) u :=
  by rfl
@[simp] theorem pathCondSweep_nil (g : DagParam G → ℝ) (u : HiddenNeuron G → ℝ) :
    pathCondSweep G g [] u = u := by rfl
@[simp] theorem pathCondSweep_cons (g : DagParam G → ℝ) (h : HiddenNeuron G)
    (order : List (HiddenNeuron G)) (u : HiddenNeuron G → ℝ) : pathCondSweep G g (h :: order) u =
      pathCondSweep G g order (pathCondCoordStep G g u h) := by rfl
/-- Result of running `nIter` sweeps of `pathCondSweep` starting from `u^{(0)} = 0`. -/
def pathCondIter (g : DagParam G → ℝ) (order : List (HiddenNeuron G)) (nIter : ℕ) :
    HiddenNeuron G → ℝ := (pathCondSweep G g order)^[nIter] 0
theorem pathCondIter_def (g : DagParam G → ℝ) (order : List (HiddenNeuron G)) (nIter : ℕ) :
    pathCondIter G g order nIter = (pathCondSweep G g order)^[nIter] 0 := by rfl
@[simp] theorem pathCondIter_zero (g : DagParam G → ℝ) (order : List (HiddenNeuron G)) :
    pathCondIter G g order 0 = 0 := by rfl
theorem pathCondIter_succ (g : DagParam G → ℝ) (order : List (HiddenNeuron G)) (n : ℕ) :
    pathCondIter G g order (n + 1) = pathCondSweep G g order (pathCondIter G g order n) := by
  rw [pathCondIter_def, pathCondIter_def, Function.iterate_succ_apply']
theorem pathCondObj_pathCondCoordStep_le (hG : G.IsAcyclic) {g : DagParam G → ℝ}
    (hg : ∀ i, 0 < g i) (u : HiddenNeuron G → ℝ) (h : HiddenNeuron G) :
    pathCondObj (dagIncidenceMatrix G) g (pathCondCoordStep G g u h) ≤
      pathCondObj (dagIncidenceMatrix G) g u := by
  rw [pathCondCoordStep_def]; simpa only [Function.update_eq_self] using
    pathCondObj_update_log_coordPosRoot_le G hG hg u h (u h)
theorem pathCondObj_pathCondSweep_le (hG : G.IsAcyclic) {g : DagParam G → ℝ}
    (hg : ∀ i, 0 < g i) (order : List (HiddenNeuron G)) (u : HiddenNeuron G → ℝ) :
    pathCondObj (dagIncidenceMatrix G) g (pathCondSweep G g order u) ≤
      pathCondObj (dagIncidenceMatrix G) g u := by
  induction order generalizing u with
  | nil => rw [pathCondSweep_nil]
  | cons h tl ih =>
    rw [pathCondSweep_cons]
    exact (ih (pathCondCoordStep G g u h)).trans (pathCondObj_pathCondCoordStep_le G hG hg u h)
theorem pathCondObj_pathCondIter_antitone (hG : G.IsAcyclic) {g : DagParam G → ℝ}
    (hg : ∀ i, 0 < g i) (order : List (HiddenNeuron G)) :
    Antitone (fun n ↦ pathCondObj (dagIncidenceMatrix G) g (pathCondIter G g order n)) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [pathCondIter_succ]; exact pathCondObj_pathCondSweep_le G hG hg order _

/-- Optimal parameter rescaling `D = (D')^{-1/2} = exp(-(1/2) * B u)` for logdet Bregman. -/
def pathCondOptimalRescale (u : HiddenNeuron G → ℝ) : DagParam G → ℝ :=
  fun i ↦ Real.exp (-(1 / 2 : ℝ) * (dagIncidenceMatrix G *ᵥ u) i)
theorem pathCondOptimalRescale_def (u : HiddenNeuron G → ℝ) :
    pathCondOptimalRescale G u =
      fun i ↦ Real.exp (-(1 / 2 : ℝ) * (dagIncidenceMatrix G *ᵥ u) i) := by rfl
@[simp] theorem pathCondOptimalRescale_apply (u : HiddenNeuron G → ℝ) (i : DagParam G) :
    pathCondOptimalRescale G u i = Real.exp (-(1 / 2 : ℝ) * (dagIncidenceMatrix G *ᵥ u) i) := by
  rfl
/-- Literal exponential rescaling `exp(B u)` output in the rescaling pseudocode. -/
def algLiteralRescale (u : HiddenNeuron G → ℝ) : DagParam G → ℝ :=
  fun i ↦ Real.exp ((dagIncidenceMatrix G *ᵥ u) i)
theorem algLiteralRescale_def (u : HiddenNeuron G → ℝ) :
    algLiteralRescale G u = fun i ↦ Real.exp ((dagIncidenceMatrix G *ᵥ u) i) := by rfl
@[simp] theorem algLiteralRescale_apply (u : HiddenNeuron G → ℝ) (i : DagParam G) :
    algLiteralRescale G u i = Real.exp ((dagIncidenceMatrix G *ᵥ u) i) := by rfl
theorem pathCondOptimalRescale_mem_admissibleRescalingSet (hG : G.IsAcyclic)
    (u : HiddenNeuron G → ℝ) : pathCondOptimalRescale G u ∈ admissibleRescalingSet G := by
  refine (mem_admissibleRescalingSet_iff_exists_exp_mulVec G hG _).mpr ⟨(-(1 / 2 : ℝ)) • u, ?_⟩
  ext i; rw [pathCondOptimalRescale_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
theorem algLiteralRescale_mem_admissibleRescalingSet (hG : G.IsAcyclic)
    (u : HiddenNeuron G → ℝ) : algLiteralRescale G u ∈ admissibleRescalingSet G :=
  (mem_admissibleRescalingSet_iff_exists_exp_mulVec G hG _).mpr ⟨u, algLiteralRescale_def G u⟩

/-- State `(u, v, E)` maintained by the linear-time incremental coordinate-descent algorithm. -/
structure DetailedState where
  /-- Primal log-rescaling variables indexed by hidden neurons. -/
  u : HiddenNeuron G → ℝ
  /-- Dual variables `v = B u` indexed by network parameters. -/
  v : DagParam G → ℝ
  /-- Cached global auxiliary sum `E = ∑_i exp(v_i) g_i`. -/
  E : ℝ
/-- Structural invariant `v = B u` and `E = ∑_i exp(v_i) g_i` of `DetailedState`. -/
def DetailedInvariant (g : DagParam G → ℝ) (s : DetailedState G) : Prop :=
  s.v = dagIncidenceMatrix G *ᵥ s.u ∧ s.E = ∑ i : DagParam G, Real.exp (s.v i) * g i
theorem detailedInvariant_iff (g : DagParam G → ℝ) (s : DetailedState G) :
    DetailedInvariant G g s ↔
      s.v = dagIncidenceMatrix G *ᵥ s.u ∧ s.E = ∑ i : DagParam G, Real.exp (s.v i) * g i := by rfl
/-- Initial state `(0, 0, ∑_i g_i)` of the incremental coordinate-descent algorithm. -/
def detailedInitState (g : DagParam G → ℝ) : DetailedState G := ⟨0, 0, ∑ i : DagParam G, g i⟩
theorem detailedInitState_def (g : DagParam G → ℝ) :
    detailedInitState G g = { u := 0, v := 0, E := ∑ i : DagParam G, g i } := by rfl
theorem detailedInitState_invariant (g : DagParam G → ℝ) :
    DetailedInvariant G g (detailedInitState G g) := by
  rw [detailedInvariant_iff, detailedInitState_def]; simp
/-- Incrementally recovered unrelated-parameter sum `D_h = E - S_out - S_in`. -/
def detailedIncD (g : DagParam G → ℝ) (s : DetailedState G) (h : HiddenNeuron G) : ℝ :=
  s.E - (∑ i ∈ outParamSet G h, Real.exp (s.v i) * g i) -
    ∑ i ∈ inParamSet G h, Real.exp (s.v i) * g i
/-- Incrementally computed outgoing coefficient `B_h = ∑_{i ∈ out_h} exp(v_i - u_h) g_i`. -/
def detailedIncB (g : DagParam G → ℝ) (s : DetailedState G) (h : HiddenNeuron G) : ℝ :=
  ∑ i ∈ outParamSet G h, Real.exp (s.v i - s.u h) * g i
/-- Incrementally computed incoming coefficient `C_h = ∑_{i ∈ in_h} exp(v_i + u_h) g_i`. -/
def detailedIncC (g : DagParam G → ℝ) (s : DetailedState G) (h : HiddenNeuron G) : ℝ :=
  ∑ i ∈ inParamSet G h, Real.exp (s.v i + s.u h) * g i
private def detailedDelta (g : DagParam G → ℝ) (s : DetailedState G) (h : HiddenNeuron G) : ℝ :=
  let a := detailedIncB G g s h * (coordA G h + Fintype.card (DagParam G))
  let b := coordA G h * detailedIncD G g s h
  let c := detailedIncC G g s h * (coordA G h - Fintype.card (DagParam G))
  Real.log ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) - s.u h
/-- Single-neuron `O(|out_h| + |in_h|)` incremental state update maintaining `(u, v, E)`. -/
def detailedCoordStep (g : DagParam G → ℝ) (s : DetailedState G) (h : HiddenNeuron G) :
    DetailedState G :=
  let δ := detailedDelta G g s h
  let v' : DagParam G → ℝ := fun i ↦
    if i ∈ outParamSet G h then s.v i + δ
    else if i ∈ inParamSet G h then s.v i - δ else s.v i
  { u := Function.update s.u h (s.u h + δ), v := v'
    E := detailedIncD G g s h + (∑ i ∈ outParamSet G h, Real.exp (v' i) * g i) +
      ∑ i ∈ inParamSet G h, Real.exp (v' i) * g i }

theorem detailedCoordStep_equiv_and_invariant (hG : G.IsAcyclic) (g : DagParam G → ℝ)
    {s : DetailedState G} (hs : DetailedInvariant G g s) (h : HiddenNeuron G) :
    detailedIncD G g s h = coordD G g s.u h ∧ detailedIncB G g s h = coordB G g s.u h ∧
      detailedIncC G g s h = coordC G g s.u h ∧
      (detailedCoordStep G g s h).u = pathCondCoordStep G g s.u h ∧
      DetailedInvariant G g (detailedCoordStep G g s h) := by
  obtain ⟨hv, hE⟩ := (detailedInvariant_iff G g s).mp hs
  have hD : detailedIncD G g s h = coordD G g s.u h := by
    dsimp only [detailedIncD]; rw [hE, sum_dagParam_partition G hG h]
    have hother : ∑ i ∈ otherParamSet G h, Real.exp (s.v i) * g i = coordD G g s.u h :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [coordRho_def, dagIncidenceMatrix_of_mem_otherParamSet G hi, zero_mul, sub_zero, ← hv]
    rw [hother]; ring
  have hB : detailedIncB G g s h = coordB G g s.u h := Finset.sum_congr rfl fun i hi ↦ by
    rw [coordRho_def, dagIncidenceMatrix_of_mem_outParamSet G hG hi, one_mul, ← hv]
  have hC : detailedIncC G g s h = coordC G g s.u h := Finset.sum_congr rfl fun i hi ↦ by
    rw [coordRho_def, dagIncidenceMatrix_of_mem_inParamSet G hi, neg_one_mul, sub_neg_eq_add, ← hv]
  have hu_step : (detailedCoordStep G g s h).u = pathCondCoordStep G g s.u h := by
    dsimp only [detailedCoordStep, detailedDelta]
    rw [pathCondCoordStep_def, coordPosRoot_def, hD, hB, hC]; congr 1; ring
  refine ⟨hD, hB, hC, hu_step, (detailedInvariant_iff G g _).mpr ⟨?_, ?_⟩⟩
  · ext i; dsimp only [detailedCoordStep]; rw [mulVec_update_eq, ← hv]
    rcases mem_inParamSet_or_outParamSet_or_otherParamSet G h i with hin | hout | hother
    · have hno := Finset.disjoint_left.mp (inParamSet_disjoint_outParamSet G hG h) hin
      rw [dagIncidenceMatrix_of_mem_inParamSet G hin]; simp only [hno, hin, ↓reduceIte]; ring
    · rw [dagIncidenceMatrix_of_mem_outParamSet G hG hout]; simp only [hout, ↓reduceIte]; ring
    · obtain ⟨hni, hno⟩ := (mem_otherParamSet_iff G).mp hother
      rw [dagIncidenceMatrix_of_mem_otherParamSet G hother]; simp only [hno, hni, ↓reduceIte]; ring
  · dsimp only [detailedCoordStep]; rw [sum_dagParam_partition G hG h]
    have hother_eq : detailedIncD G g s h = ∑ i ∈ otherParamSet G h,
        Real.exp ((if i ∈ outParamSet G h then s.v i + detailedDelta G g s h
          else if i ∈ inParamSet G h then s.v i - detailedDelta G g s h else s.v i)) * g i := by
      rw [hD, coordD_def]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hni, hno⟩ := (mem_otherParamSet_iff G).mp hi
      rw [coordRho_def, dagIncidenceMatrix_of_mem_otherParamSet G hi, zero_mul, sub_zero, ← hv]
      simp [hno, hni]
    rw [hother_eq]; ring

/-- One inner-loop neuron update of the incremental rescaling algorithm, updating `(u, v, E)` via
`detailedCoordStep` and accumulating the coordinate change `Δ ← Δ + |u_h^{new} - u_h^{old}|`. -/
def detailedSweepStep (g : DagParam G → ℝ) (stDelta : DetailedState G × ℝ)
    (h : HiddenNeuron G) : DetailedState G × ℝ :=
  let st' := detailedCoordStep G g stDelta.1 h
  (st', stDelta.2 + |st'.u h - stDelta.1.u h|)

/-- Definitional unfolding of `detailedSweepStep`. -/
theorem detailedSweepStep_def (g : DagParam G → ℝ) (stDelta : DetailedState G × ℝ)
    (h : HiddenNeuron G) :
    detailedSweepStep G g stDelta h =
      (detailedCoordStep G g stDelta.1 h,
        stDelta.2 + |(detailedCoordStep G g stDelta.1 h).u h - stDelta.1.u h|) := by rfl

/-- First projection of `detailedSweepStep` is `detailedCoordStep`. -/
@[simp] theorem detailedSweepStep_fst (g : DagParam G → ℝ) (stDelta : DetailedState G × ℝ)
    (h : HiddenNeuron G) :
    (detailedSweepStep G g stDelta h).1 = detailedCoordStep G g stDelta.1 h := by rfl

/-- One full incremental sweep over `order`, returning the updated `DetailedState` together with
the accumulated coordinate change `Δ = ∑_h |δ_h|`. -/
def detailedSweepWithDelta (g : DagParam G → ℝ) (order : List (HiddenNeuron G))
    (st : DetailedState G) : DetailedState G × ℝ :=
  order.foldl (detailedSweepStep G g) (st, 0)

/-- Definitional unfolding of `detailedSweepWithDelta`. -/
theorem detailedSweepWithDelta_def (g : DagParam G → ℝ) (order : List (HiddenNeuron G))
    (st : DetailedState G) :
    detailedSweepWithDelta G g order st = order.foldl (detailedSweepStep G g) (st, 0) := by rfl

/-- State produced by one full incremental sweep over `order`. -/
def detailedSweep (g : DagParam G → ℝ) (order : List (HiddenNeuron G))
    (st : DetailedState G) : DetailedState G :=
  (detailedSweepWithDelta G g order st).1

/-- Definitional unfolding of `detailedSweep`. -/
theorem detailedSweep_def (g : DagParam G → ℝ) (order : List (HiddenNeuron G))
    (st : DetailedState G) :
    detailedSweep G g order st = (detailedSweepWithDelta G g order st).1 := by rfl

/-- Accumulated `ℓ₁` coordinate change `Δ` across one full incremental sweep over `order`. -/
def detailedSweepDelta (g : DagParam G → ℝ) (order : List (HiddenNeuron G))
    (st : DetailedState G) : ℝ :=
  (detailedSweepWithDelta G g order st).2

/-- Definitional unfolding of `detailedSweepDelta`. -/
theorem detailedSweepDelta_def (g : DagParam G → ℝ) (order : List (HiddenNeuron G))
    (st : DetailedState G) :
    detailedSweepDelta G g order st = (detailedSweepWithDelta G g order st).2 := by rfl

private theorem foldl_detailedSweepStep_fst (g : DagParam G → ℝ) (order : List (HiddenNeuron G))
    (st : DetailedState G) (δ : ℝ) :
    (order.foldl (detailedSweepStep G g) (st, δ)).1 =
      order.foldl (detailedCoordStep G g) st := by
  induction order generalizing st δ with
  | nil => rfl
  | cons h tl ih =>
    simp only [List.foldl_cons, detailedSweepStep_def]
    exact ih (detailedCoordStep G g st h) _

private theorem foldl_detailedSweepStep_snd_nonneg (g : DagParam G → ℝ)
    (order : List (HiddenNeuron G)) (st : DetailedState G) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ (order.foldl (detailedSweepStep G g) (st, δ)).2 := by
  induction order generalizing st δ with
  | nil => exact hδ
  | cons h tl ih =>
    simp only [List.foldl_cons, detailedSweepStep_def]
    exact ih (detailedCoordStep G g st h) (add_nonneg hδ (abs_nonneg _))

/-- The accumulated coordinate change `Δ` returned by a sweep is nonnegative. -/
theorem detailedSweepDelta_nonneg (g : DagParam G → ℝ) (order : List (HiddenNeuron G))
    (st : DetailedState G) : 0 ≤ detailedSweepDelta G g order st :=
  foldl_detailedSweepStep_snd_nonneg G g order st le_rfl

/-- Result of running `nIter` sweeps of `detailedSweep` starting from state `st`. -/
def detailedIter (g : DagParam G → ℝ) (order : List (HiddenNeuron G)) (nIter : ℕ)
    (st : DetailedState G) : DetailedState G :=
  (detailedSweep G g order)^[nIter] st

/-- Definitional unfolding of `detailedIter`. -/
theorem detailedIter_def (g : DagParam G → ℝ) (order : List (HiddenNeuron G)) (nIter : ℕ)
    (st : DetailedState G) :
    detailedIter G g order nIter st = (detailedSweep G g order)^[nIter] st := by rfl

/-- Zero iterations of `detailedIter` leave the state unchanged. -/
@[simp] theorem detailedIter_zero (g : DagParam G → ℝ) (order : List (HiddenNeuron G))
    (st : DetailedState G) : detailedIter G g order 0 st = st := by rfl

/-- One additional iteration of `detailedIter` applies `detailedSweep`. -/
theorem detailedIter_succ (g : DagParam G → ℝ) (order : List (HiddenNeuron G)) (n : ℕ)
    (st : DetailedState G) :
    detailedIter G g order (n + 1) st =
      detailedSweep G g order (detailedIter G g order n st) := by
  rw [detailedIter_def, detailedIter_def, Function.iterate_succ_apply']

/-- Tolerance-stopped incremental rescaling loop: runs up to `nIter` sweeps of `detailedSweep`,
terminating early after any sweep whose accumulated change `Δ` satisfies `Δ < ε`. -/
def detailedIterTol (g : DagParam G → ℝ) (order : List (HiddenNeuron G)) (ε : ℝ) :
    ℕ → DetailedState G → DetailedState G
  | 0, st => st
  | n + 1, st =>
    let res := detailedSweepWithDelta G g order st
    if res.2 < ε then res.1 else detailedIterTol g order ε n res.1

/-- Zero iterations of `detailedIterTol` leave the state unchanged. -/
@[simp] theorem detailedIterTol_zero (g : DagParam G → ℝ) (order : List (HiddenNeuron G))
    (ε : ℝ) (st : DetailedState G) : detailedIterTol G g order ε 0 st = st := by rfl

/-- One step of `detailedIterTol`: runs one sweep and stops early if `Δ < ε`. -/
theorem detailedIterTol_succ (g : DagParam G → ℝ) (order : List (HiddenNeuron G)) (ε : ℝ)
    (n : ℕ) (st : DetailedState G) :
    detailedIterTol G g order ε (n + 1) st =
      if detailedSweepDelta G g order st < ε then detailedSweep G g order st
      else detailedIterTol G g order ε n (detailedSweep G g order st) := by
  rfl

/-- One full incremental sweep agrees with `pathCondSweep` on `u` and preserves
`DetailedInvariant`. -/
theorem detailedSweep_equiv_and_invariant (hG : G.IsAcyclic) (g : DagParam G → ℝ)
    {st : DetailedState G} (hs : DetailedInvariant G g st) (order : List (HiddenNeuron G)) :
    (detailedSweep G g order st).u = pathCondSweep G g order st.u ∧
      DetailedInvariant G g (detailedSweep G g order st) := by
  rw [detailedSweep_def, detailedSweepWithDelta_def, foldl_detailedSweepStep_fst]
  induction order generalizing st with
  | nil => exact ⟨rfl, hs⟩
  | cons h tl ih =>
    have hstep := detailedCoordStep_equiv_and_invariant G hG g hs h
    have hnext := ih hstep.2.2.2.2
    rw [List.foldl_cons, pathCondSweep_cons, ← hstep.2.2.2.1]
    exact hnext

/-- Running `nIter` incremental sweeps agrees with iterating `pathCondSweep` `nIter` times on `u`
and preserves `DetailedInvariant`. -/
theorem detailedIter_equiv_and_invariant (hG : G.IsAcyclic) (g : DagParam G → ℝ)
    {st : DetailedState G} (hs : DetailedInvariant G g st) (order : List (HiddenNeuron G))
    (nIter : ℕ) :
    (detailedIter G g order nIter st).u = (pathCondSweep G g order)^[nIter] st.u ∧
      DetailedInvariant G g (detailedIter G g order nIter st) := by
  induction nIter with
  | zero => exact ⟨rfl, hs⟩
  | succ n ih =>
    rw [detailedIter_succ, Function.iterate_succ_apply']
    have hsw := detailedSweep_equiv_and_invariant G hG g ih.2 order
    rw [ih.1] at hsw
    exact hsw

/-- Starting from `detailedInitState`, `nIter` incremental sweeps produce the exact same primal
vector `u` as `pathCondIter`. -/
theorem detailedIter_from_init_equiv (hG : G.IsAcyclic) (g : DagParam G → ℝ)
    (order : List (HiddenNeuron G)) (nIter : ℕ) :
    (detailedIter G g order nIter (detailedInitState G g)).u =
      pathCondIter G g order nIter := by
  rw [(detailedIter_equiv_and_invariant G hG g (detailedInitState_invariant G g) order nIter).1,
    detailedInitState_def, pathCondIter_def]

/-- For any tolerance `ε` and iteration budget `nIter`, `detailedIterTol` preserves
`DetailedInvariant` and never increases `pathCondObj`. -/
theorem detailedIterTol_invariant_and_antitone (hG : G.IsAcyclic) {g : DagParam G → ℝ}
    (hg : ∀ i, 0 < g i) (order : List (HiddenNeuron G)) (ε : ℝ) (nIter : ℕ)
    {st : DetailedState G} (hs : DetailedInvariant G g st) :
    DetailedInvariant G g (detailedIterTol G g order ε nIter st) ∧
      pathCondObj (dagIncidenceMatrix G) g (detailedIterTol G g order ε nIter st).u ≤
        pathCondObj (dagIncidenceMatrix G) g st.u := by
  induction nIter generalizing st with
  | zero => exact ⟨hs, le_rfl⟩
  | succ n ih =>
    rw [detailedIterTol_succ]
    obtain ⟨hu_sw, hinv_sw⟩ := detailedSweep_equiv_and_invariant G hG g hs order
    have hle_sw : pathCondObj (dagIncidenceMatrix G) g (detailedSweep G g order st).u ≤
        pathCondObj (dagIncidenceMatrix G) g st.u := by
      rw [hu_sw]
      exact pathCondObj_pathCondSweep_le G hG hg order st.u
    split_ifs with hlt
    · exact ⟨hinv_sw, hle_sw⟩
    · obtain ⟨hinv_n, hle_n⟩ := ih hinv_sw
      exact ⟨hinv_n, hle_n.trans hle_sw⟩

/-- When `ε ≤ 0`, the early-stopping test `Δ < ε` never triggers, so `detailedIterTol` coincides
with `detailedIter`. -/
theorem detailedIterTol_eq_detailedIter_of_nonpos (g : DagParam G → ℝ)
    (order : List (HiddenNeuron G)) {ε : ℝ} (hε : ε ≤ 0) (nIter : ℕ) (st : DetailedState G) :
    detailedIterTol G g order ε nIter st = detailedIter G g order nIter st := by
  induction nIter generalizing st with
  | zero => rfl
  | succ n ih =>
    have hge : ¬ detailedSweepDelta G g order st < ε :=
      not_lt.mpr (hε.trans (detailedSweepDelta_nonneg G g order st))
    rw [detailedIterTol_succ, ite_eq_right hge, ih (detailedSweep G g order st),
      detailedIter_def, detailedIter_def, Function.iterate_succ_apply]

/-- Under `DetailedInvariant`, the dual vector `st.v = B *ᵥ st.u` recovers both the optimal
logdet Bregman rescaling `exp(-(1/2) * st.v)` and the literal pseudocode rescaling `exp(st.v)`,
and both belong to `admissibleRescalingSet G`. -/
theorem detailedOptimalRescale_eq_and_admissible (hG : G.IsAcyclic) (g : DagParam G → ℝ)
    {st : DetailedState G} (hs : DetailedInvariant G g st) :
    (fun i ↦ Real.exp (-(1 / 2 : ℝ) * st.v i)) = pathCondOptimalRescale G st.u ∧
      (fun i ↦ Real.exp (-(1 / 2 : ℝ) * st.v i)) ∈ admissibleRescalingSet G ∧
      (fun i ↦ Real.exp (st.v i)) = algLiteralRescale G st.u ∧
      (fun i ↦ Real.exp (st.v i)) ∈ admissibleRescalingSet G := by
  obtain ⟨hv, _⟩ := (detailedInvariant_iff G g st).mp hs
  have hopt : (fun i ↦ Real.exp (-(1 / 2 : ℝ) * st.v i)) = pathCondOptimalRescale G st.u := by
    ext i; rw [hv, pathCondOptimalRescale_apply]
  have hlit : (fun i ↦ Real.exp (st.v i)) = algLiteralRescale G st.u := by
    ext i; rw [hv, algLiteralRescale_apply]
  exact ⟨hopt, hopt ▸ pathCondOptimalRescale_mem_admissibleRescalingSet G hG st.u,
    hlit, hlit ▸ algLiteralRescale_mem_admissibleRescalingSet G hG st.u⟩
end SparsityAndAlgorithms

/-! ### 3. Gram Diagonal via Automatic Differentiation and Path Counting -/

section GramDiagonalAndPathCount
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

/-- Diagonal `G_{i,i} = (∂Φ(θ)ᵀ ∂Φ(θ))_{i,i}` of the path-lifting Gram matrix. -/
def dagGramDiag (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (i : DagParam G) : ℝ :=
  let _ := fintypeOutputPath G hG; ((pathLiftJacobian G θ)ᵀ * pathLiftJacobian G θ) i i
theorem dagGramDiag_def (hG : G.IsAcyclic) (θ : DagParam G → ℝ) : dagGramDiag G hG θ = fun i ↦
    let _ := fintypeOutputPath G hG; ((pathLiftJacobian G θ)ᵀ * pathLiftJacobian G θ) i i := by rfl
@[simp] theorem dagGramDiag_apply (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (i : DagParam G) :
    dagGramDiag G hG θ i =
      (let _ := fintypeOutputPath G hG; ((pathLiftJacobian G θ)ᵀ * pathLiftJacobian G θ) i i) := by
  rfl

theorem dagGramDiag_eq_sum_prod_sq (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (i : DagParam G) :
    dagGramDiag G hG θ i = ∑ p ∈ (@Finset.univ (OutputPath G) (fintypeOutputPath G hG)).filter
        (fun p ↦ i ∈ p.paramFinset G), ∏ k ∈ (p.paramFinset G).erase i, (θ k) ^ 2 := by
  let _ := fintypeOutputPath G hG; rw [dagGramDiag_apply]; dsimp only; rw [Matrix.mul_apply]
  have hterm : ∀ p : OutputPath G, (pathLiftJacobian G θ)ᵀ i p * pathLiftJacobian G θ p i =
      if i ∈ p.paramFinset G then ∏ k ∈ (p.paramFinset G).erase i, (θ k) ^ 2 else 0 := fun p ↦ by
    rw [Matrix.transpose_apply, pathLiftJacobian_def]; dsimp only
    split_ifs with hi <;> [rw [← sq, Finset.prod_pow]; ring]
  simp_rw [hterm, ← Finset.sum_filter]

theorem sum_pathLift_sq_eq_sum_pathLift_sqParam (hG : G.IsAcyclic) (θ : DagParam G → ℝ) :
    let _ := fintypeOutputPath G hG
    (∑ p : OutputPath G, (pathLift G θ p) ^ 2) =
      ∑ p : OutputPath G, pathLift G (fun i ↦ (θ i) ^ 2) p := by
  intro _; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [pathLift_apply, pathLift_apply, pathLiftEntry_eq_prod G hG, pathLiftEntry_eq_prod G hG,
    Finset.prod_pow]

theorem sum_abs_pathLift_of_nonneg (hG : G.IsAcyclic) {ω : DagParam G → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    let _ := fintypeOutputPath G hG
    (∑ p : OutputPath G, |pathLift G ω p|) = ∑ p : OutputPath G, pathLift G ω p := by
  intro _; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [pathLift_apply, pathLiftEntry_eq_prod G hG]
  exact abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hω i)

/-- Unconditional Fréchet differentiability of `ω ↦ ∑ p, Φ_p(ω)` at `ω = θ²`: its gradient equals
`dagGramDiag G hG θ` for every parameter vector `θ`. -/
theorem hasFDerivAt_sum_pathLift_sqParam (hG : G.IsAcyclic) (θ : DagParam G → ℝ) :
    let _ := fintypeOutputPath G hG
    HasFDerivAt (fun ω : DagParam G → ℝ ↦ ∑ p : OutputPath G, pathLift G ω p)
      (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (dagGramDiag G hG θ)))
      (fun i ↦ (θ i) ^ 2) := by
  intro _; let ω : DagParam G → ℝ := fun i ↦ (θ i) ^ 2
  let S : (OutputPath G → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (fun _ : OutputPath G ↦ (1 : ℝ)))
  have hcomp := S.hasFDerivAt.comp ω (pathLift_hasFDerivAt G hG ω)
  have hS_eq : (⇑S ∘ fun θ' ↦ pathLift G θ') =
      fun ω' : DagParam G → ℝ ↦ ∑ p : OutputPath G, pathLift G ω' p := by
    ext ω'; simp [S, dotProduct]
  rw [hS_eq] at hcomp; refine hcomp.congr_fderiv ?_; ext v
  change ∑ p : OutputPath G, (1 : ℝ) * (∑ i : DagParam G, pathLiftJacobian G ω p i * v i) =
    ∑ i : DagParam G, dagGramDiag G hG θ i * v i
  simp_rw [one_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul]; congr 1; rw [dagGramDiag_eq_sum_prod_sq G hG θ i]
  have hterm : ∀ p : OutputPath G, pathLiftJacobian G ω p i =
      if i ∈ p.paramFinset G then ∏ k ∈ (p.paramFinset G).erase i, (θ k) ^ 2 else 0 :=
    fun p ↦ congrFun₂ (pathLiftJacobian_def G ω) p i
  simp_rw [hterm, ← Finset.sum_filter]

/-- Fréchet derivative of `ω ↦ ∑ p, |Φ_p(ω)|` at `ω = θ²` equals `dagGramDiag G hG θ`. The
non-vanishing hypothesis `hθ : ∀ i, θ i ≠ 0` is strictly necessary because `∑ p, |Φ_p(ω)|` is
non-differentiable when some `θ_i = 0` (witnessed on `chain3Digraph` by
`counterexample_sum_abs_pathLift_not_differentiable_at_zero` in `InitializationRegimes.lean`),
whereas `hasFDerivAt_sum_pathLift_sqParam` holds unconditionally for all `θ`. -/
theorem hasFDerivAt_sum_abs_pathLift_sqParam (hG : G.IsAcyclic) {θ : DagParam G → ℝ}
    (hθ : ∀ i, θ i ≠ 0) :
    let _ := fintypeOutputPath G hG
    HasFDerivAt (fun ω : DagParam G → ℝ ↦ ∑ p : OutputPath G, |pathLift G ω p|)
      (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (dagGramDiag G hG θ)))
      (fun i ↦ (θ i) ^ 2) := by
  intro _
  have hopen : IsOpen { ω : DagParam G → ℝ | ∀ i, 0 < ω i } := by
    have heq : { ω : DagParam G → ℝ | ∀ i, 0 < ω i } =
        ⋂ i : DagParam G, (fun ω : DagParam G → ℝ ↦ ω i) ⁻¹' Set.Ioi 0 := by ext ω; simp
    rw [heq]; exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)
  have hev : ∀ᶠ ω in nhds (fun i ↦ (θ i) ^ 2),
      (∑ p : OutputPath G, |pathLift G ω p|) = ∑ p : OutputPath G, pathLift G ω p := by
    filter_upwards [hopen.mem_nhds fun i ↦ sq_pos_of_ne_zero (hθ i)] with ω hω
    exact sum_abs_pathLift_of_nonneg G hG fun i ↦ (hω i).le
  exact (hasFDerivAt_sum_pathLift_sqParam G hG θ).congr_of_eventuallyEq hev

/-- Evaluating the `ℓ₁` path-lifting norm at the all-ones parameter vector counts the output paths
of `G`: `‖Φ(1)‖₁ = |OutputPath G|`. -/
theorem sum_abs_pathLift_one_eq_card (hG : G.IsAcyclic) :
    let _ := fintypeOutputPath G hG
    (∑ p : OutputPath G, |pathLift G (fun _ ↦ 1) p|) =
      (@Fintype.card (OutputPath G) (fintypeOutputPath G hG) : ℝ) := by
  intro _
  have h1 : ∀ p : OutputPath G, |pathLift G (fun _ ↦ 1) p| = 1 := fun p ↦ by
    rw [pathLift_apply, pathLiftEntry_eq_prod G hG, Finset.prod_const_one, abs_one]
  simp_rw [h1]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
end GramDiagonalAndPathCount
end Papers.arxiv_2602_19799
end
end
