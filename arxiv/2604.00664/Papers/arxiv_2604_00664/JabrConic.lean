module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabor Riccardi, Ambrogio Maria Bernardelli,
   Stefano Gualandi, "Theoretical Perspectives on Jabr-Type Convex Relaxations for AC Optimal
   Power Flow", arXiv:2604.00664 (v1), https://arxiv.org/abs/2604.00664. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2604_00664.JabrRelaxation

import Mathlib.Analysis.Convex.Function

/-!
# Section 2.2: Jabr–SOCP Relaxation, Conic Bridges, Convexity, and Concrete Witnesses

Formalization of Section 2.2 (Jabr–SOCP relaxation) and concrete non-vacuity and separation
witnesses of Gabor Riccardi, Ambrogio Maria Bernardelli, and Stefano Gualandi, *Theoretical
Perspectives on Jabr-Type Convex Relaxations for AC Optimal Power Flow*, `arXiv:2604.00664v1`,
proved under standard Lean axioms:

1. **Jabr–SOCP relaxation and conic bridges**: `IsJabrSOCPFeasible`, `jabrSOCP_ineq_iff_rotated_sq`,
   linear embeddings `jabrBranchRotatedVec` and `jabrBranchLorentzVec`, characterizations via
   `ProperCone.rotatedSecondOrderCone` and `ProperCone.secondOrderCone`, and thermal-limit
   characterization `thermal_limit_iff_mem_secondOrderCone`.
2. **Convexity**: `convex_jabrSOCPFeasible` and `convexOn_jabrObjective` over arbitrary finite
   networks with convex generator costs.
3. **Concrete non-vacuity and strict separation witnesses**: 2-bus multisource tree
   `twoBusRadialNet` with feasible polar witness `twoBusPolarWitness` and strict interior
   Jabr–SOCP witness `strictSOCPWitness`, plus 3-bus meshed cycle `threeBusCycleNet` (`K₃`) with
   Jabr-equality witness `threeCycleJabrWitness` proving meshed non-exactness
   (`not_exists_polar_for_threeCycleJabrWitness`).

## Source correspondence

- Section 2.2, `\label{constr:jabr-ineq}` (`main.tex` lines 354–369): `IsJabrSOCPFeasible`,
  `IsJabrEqFeasible.isJabrSOCPFeasible`, `IsPolarACOPFFeasible.isJabrSOCPFeasible`,
  `jabrSOCP_ineq_iff_rotated_sq`, `jabrBranchRotatedVec`, `jabrBranchLorentzVec`,
  `mem_rotatedSecondOrderCone_jabrBranchRotatedVec_iff`,
  `mem_secondOrderCone_jabrBranchLorentzVec_iff`, `thermal_limit_iff_mem_secondOrderCone`,
  `convex_jabrSOCPFeasible`, `convexOn_jabrObjective`.
- Non-vacuity and separation witnesses (`main.tex` lines 338, 369, 421): `twoBusRadialNet`,
  `isTree_twoBusRadialNet`, `twoBusPolarWitness`, `isPolarACOPFFeasible_twoBusPolarWitness`,
  `strictSOCPWitness`, `isJabrSOCPFeasible_strictSOCPWitness`, `threeBusCycleNet`,
  `not_isAcyclic_threeBusCycleNet`, `threeCycleJabrWitness`,
  `isJabrEqFeasible_threeCycleJabrWitness`, `not_exists_polar_for_threeCycleJabrWitness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00664

/-! ### Jabr–SOCP Relaxation, Conic Bridges, and Convexity -/

/-- Feasibility predicate for the Jabr–SOCP relaxation (`c_{km}^2 + s_{km}^2 ≤ c_k c_m`). -/
def IsJabrSOCPFeasible {B G : Type*} (net : ACOPFNetwork B G) (j : JabrState B G) : Prop :=
  IsJabrBaseFeasible net j ∧
    ∀ k m : B, net.graph.Adj k m → (j.cLine k m) ^ 2 + (j.sLine k m) ^ 2 ≤ j.cDiag k * j.cDiag m

theorem isJabrSOCPFeasible_def {B G : Type*} (net : ACOPFNetwork B G) (j : JabrState B G) :
    IsJabrSOCPFeasible net j = (IsJabrBaseFeasible net j ∧ ∀ k m : B, net.graph.Adj k m →
      (j.cLine k m) ^ 2 + (j.sLine k m) ^ 2 ≤ j.cDiag k * j.cDiag m) := by rfl

@[simp, grind =] theorem isJabrSOCPFeasible_iff {B G : Type*} (net : ACOPFNetwork B G)
    (j : JabrState B G) :
    IsJabrSOCPFeasible net j ↔ IsJabrBaseFeasible net j ∧ ∀ k m : B, net.graph.Adj k m →
      (j.cLine k m) ^ 2 + (j.sLine k m) ^ 2 ≤ j.cDiag k * j.cDiag m := by rfl

/-- Every Jabr-equality feasible state is Jabr–SOCP feasible. -/
theorem IsJabrEqFeasible.isJabrSOCPFeasible {B G : Type*} {net : ACOPFNetwork B G}
    {j : JabrState B G} (hj : IsJabrEqFeasible net j) : IsJabrSOCPFeasible net j := by
  rw [isJabrEqFeasible_iff] at hj
  exact ⟨hj.1, fun k m hadj ↦ (hj.2 k m hadj).le⟩

/-- Every polar ACOPF feasible state maps into the Jabr–SOCP feasible set when `0 ≤ η < π / 2`
and `[-η, η]` contains `[thetaMin, thetaMax]`. -/
theorem IsPolarACOPFFeasible.isJabrSOCPFeasible {B G : Type*} {net : ACOPFNetwork B G}
    {s : PolarState B G} (hs : IsPolarACOPFFeasible net s)
    (heta : ∀ k m : B, net.graph.Adj k m → 0 ≤ net.eta k m ∧ net.eta k m < Real.pi / 2)
    (hrelax : ∀ k m : B, net.graph.Adj k m →
      -net.eta k m ≤ net.thetaMin k m ∧ net.thetaMax k m ≤ net.eta k m) :
    IsJabrSOCPFeasible net s.toJabrState :=
  (hs.isJabrEqFeasible heta hrelax).isJabrSOCPFeasible

/-- Algebraic equivalence between `c_{km}^2 + s_{km}^2 ≤ c_k c_m` and the four-dimensional rotated
second-order cone inequality `c_{km}^2 + s_{km}^2 + ((c_m - c_k) / 2)^2 ≤ ((c_m + c_k) / 2)^2`. -/
theorem jabrSOCP_ineq_iff_rotated_sq (ck cm ckm skm : ℝ) :
    ckm ^ 2 + skm ^ 2 ≤ ck * cm ↔
      ckm ^ 2 + skm ^ 2 + ((cm - ck) / 2) ^ 2 ≤ ((cm + ck) / 2) ^ 2 := by
  constructor <;> intro h <;> linarith

/-- Linear map packaging `((cDiag k / √2, cDiag m / √2), (cLine k m, sLine k m))` into the ambient
space of `ProperCone.rotatedSecondOrderCone (ℝ²)`. -/
noncomputable def jabrBranchRotatedVec {B G : Type*} (k m : B) :
    JabrState B G →ₗ[ℝ] WithLp 2 (WithLp 2 (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) where
  toFun j := WithLp.toLp 2 (WithLp.toLp 2 (j.cDiag k / Real.sqrt 2, j.cDiag m / Real.sqrt 2),
    !₂[j.cLine k m, j.sLine k m])
  map_add' _ _ := by
    refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
    · exact (WithLp.equiv 2 _).injective (Prod.ext (by simp [add_div]) (by simp [add_div]))
    · ext i; fin_cases i <;> simp
  map_smul' _ _ := by
    refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
    · exact (WithLp.equiv 2 _).injective
        (Prod.ext (by simp [mul_div_assoc]) (by simp [mul_div_assoc]))
    · ext i; fin_cases i <;> simp

/-- Linear map packaging `(cDiag m + cDiag k) / 2` and
`(cLine k m, sLine k m, (cDiag m - cDiag k) / 2)` into the Lorentz cone space `WithLp 2 (ℝ × ℝ³)`.
-/
noncomputable def jabrBranchLorentzVec {B G : Type*} (k m : B) :
    JabrState B G →ₗ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) where
  toFun j := WithLp.toLp 2 ((j.cDiag m + j.cDiag k) / 2,
    !₂[j.cLine k m, j.sLine k m, (j.cDiag m - j.cDiag k) / 2])
  map_add' _ _ := by
    refine (WithLp.equiv 2 _).injective (Prod.ext (by simp; ring) ?_)
    ext i; fin_cases i <;> simp; ring
  map_smul' _ _ := by
    refine (WithLp.equiv 2 _).injective (Prod.ext (by simp; ring) ?_)
    ext i; fin_cases i <;> simp; ring

private lemma norm_sq_fin_two (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_fin_three (a b c : ℝ) :
    ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]

/-- **Rotated second-order cone characterization of the Jabr branch inequality**. -/
theorem mem_rotatedSecondOrderCone_jabrBranchRotatedVec_iff {B G : Type*} (j : JabrState B G)
    (k m : B) :
    jabrBranchRotatedVec k m j ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔
      0 ≤ j.cDiag k ∧ 0 ≤ j.cDiag m ∧
        (j.cLine k m) ^ 2 + (j.sLine k m) ^ 2 ≤ j.cDiag k * j.cDiag m := by
  rw [ProperCone.mem_rotatedSecondOrderCone_iff]
  have hrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  simp only [jabrBranchRotatedVec, LinearMap.coe_mk, AddHom.coe_mk, WithLp.toLp_fst,
    WithLp.toLp_snd, norm_sq_fin_two, div_nonneg_iff]
  rw [show 2 * (j.cDiag k / Real.sqrt 2) * (j.cDiag m / Real.sqrt 2) = j.cDiag k * j.cDiag m by
    calc 2 * (j.cDiag k / Real.sqrt 2) * (j.cDiag m / Real.sqrt 2)
        = (2 / (Real.sqrt 2 * Real.sqrt 2)) * (j.cDiag k * j.cDiag m) := by ring
      _ = j.cDiag k * j.cDiag m := by rw [hsq2, div_self two_ne_zero, one_mul]]
  refine ⟨fun ⟨hk, hm, hineq⟩ ↦ ⟨?_, ?_, hineq⟩,
    fun ⟨hk, hm, hineq⟩ ↦ ⟨.inl ⟨hk, hrt2.le⟩, .inl ⟨hm, hrt2.le⟩, hineq⟩⟩
  · rcases hk with ⟨hk, _⟩ | ⟨_, hle⟩ <;> [exact hk; linarith]
  · rcases hm with ⟨hm, _⟩ | ⟨_, hle⟩ <;> [exact hm; linarith]

/-- **Four-dimensional Lorentz cone characterization of the Jabr branch inequality**. -/
theorem mem_secondOrderCone_jabrBranchLorentzVec_iff {B G : Type*} (j : JabrState B G)
    (k m : B) :
    jabrBranchLorentzVec k m j ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)) ↔
      0 ≤ j.cDiag k ∧ 0 ≤ j.cDiag m ∧
        (j.cLine k m) ^ 2 + (j.sLine k m) ^ 2 ≤ j.cDiag k * j.cDiag m := by
  rw [ProperCone.mem_secondOrderCone_iff]
  simp only [jabrBranchLorentzVec, LinearMap.coe_mk, AddHom.coe_mk, WithLp.toLp_fst,
    WithLp.toLp_snd]
  set v : EuclideanSpace ℝ (Fin 3) := !₂[j.cLine k m, j.sLine k m, (j.cDiag m - j.cDiag k) / 2]
  have hnorm_sq : ‖v‖ ^ 2 =
      (j.cLine k m) ^ 2 + (j.sLine k m) ^ 2 + ((j.cDiag m - j.cDiag k) / 2) ^ 2 :=
    norm_sq_fin_three _ _ _
  refine ⟨fun hle ↦ ?_, fun ⟨hk, hm, hineq⟩ ↦ ?_⟩
  · have hsum_nonneg : 0 ≤ (j.cDiag m + j.cDiag k) / 2 := (norm_nonneg v).trans hle
    have hsq : ‖v‖ ^ 2 ≤ ((j.cDiag m + j.cDiag k) / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg v) hle 2
    rw [hnorm_sq] at hsq
    have hcoord : ((j.cDiag m - j.cDiag k) / 2) ^ 2 ≤ ((j.cDiag m + j.cDiag k) / 2) ^ 2 := by
      nlinarith [sq_nonneg (j.cLine k m), sq_nonneg (j.sLine k m)]
    have habs : |(j.cDiag m - j.cDiag k) / 2| ≤ (j.cDiag m + j.cDiag k) / 2 := by
      have h1 := sq_le_sq.mp hcoord; rwa [abs_of_nonneg hsum_nonneg] at h1
    rw [abs_le] at habs
    exact ⟨by linarith, by linarith, (jabrSOCP_ineq_iff_rotated_sq _ _ _ _).mpr hsq⟩
  · refine (sq_le_sq₀ (norm_nonneg v) (by linarith)).mp ?_
    rw [hnorm_sq]; exact (jabrSOCP_ineq_iff_rotated_sq _ _ _ _).mp hineq

/-- Lorentz second-order cone characterization of the thermal limit `P_{km}^2 + Q_{km}^2 ≤ U_{km}`
when `0 ≤ U_{km}`. -/
theorem thermal_limit_iff_mem_secondOrderCone {B G : Type*} {net : ACOPFNetwork B G}
    (j : JabrState B G) {k m : B} (hu : 0 ≤ net.uMax k m) :
    (j.pFlow k m) ^ 2 + (j.qFlow k m) ^ 2 ≤ net.uMax k m ↔
      WithLp.toLp 2 (Real.sqrt (net.uMax k m), !₂[j.pFlow k m, j.qFlow k m]) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  rw [ProperCone.mem_secondOrderCone_iff, WithLp.toLp_fst, WithLp.toLp_snd,
    ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), norm_sq_fin_two, Real.sq_sqrt hu]

private lemma busBranchSum_combo {B G : Type*} [Finite B] (net : ACOPFNetwork B G)
    (a b : ℝ) (f₁ f₂ : B → B → ℝ) (k : B) :
    busBranchSum net (a • f₁ + b • f₂) k =
      a * busBranchSum net f₁ k + b * busBranchSum net f₂ k := by
  simp only [busBranchSum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _), ← mul_finsum, ← mul_finsum]

private lemma busGenSum_combo {B G : Type*} [Finite G] (net : ACOPFNetwork B G)
    (a b : ℝ) (g₁ g₂ : G → ℝ) (k : B) :
    busGenSum net (a • g₁ + b • g₂) k =
      a * busGenSum net g₁ k + b * busGenSum net g₂ k := by
  simp only [busGenSum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _), ← mul_finsum, ← mul_finsum]

/-- **Convexity of the Jabr–SOCP feasible region** over any finite-bus, finite-generator network. -/
theorem convex_jabrSOCPFeasible {B G : Type*} [Finite B] [Finite G] (net : ACOPFNetwork B G) :
    Convex ℝ {j : JabrState B G | IsJabrSOCPFeasible net j} := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨bx, hQx⟩
  rcases hy with ⟨by_, hQy⟩
  refine ⟨⟨fun k ↦ ?_, fun k ↦ ?_, fun k m hadj ↦ ?_, fun k m hadj ↦ ?_, fun g ↦ ?_, fun g ↦ ?_,
    fun k ↦ ?_, fun k m hadj ↦ ?_, fun k m hadj ↦ ?_, fun k m hadj ↦ ?_, fun k ↦ ?_,
    fun k m hadj ↦ ?_⟩, fun k m hadj ↦ ?_⟩
  · change busBranchSum net (a • x.pFlow + b • y.pFlow) k + net.pLoad k -
      busGenSum net (a • x.pGen + b • y.pGen) k = 0
    rw [busBranchSum_combo, busGenSum_combo]
    linear_combination a * bx.active_balance k + b * by_.active_balance k - net.pLoad k * hab
  · change busBranchSum net (a • x.qFlow + b • y.qFlow) k + net.qLoad k -
      busGenSum net (a • x.qGen + b • y.qGen) k = 0
    rw [busBranchSum_combo, busGenSum_combo]
    linear_combination a * bx.reactive_balance k + b * by_.reactive_balance k - net.qLoad k * hab
  · simp only [JabrState.add_pFlow, JabrState.smul_pFlow, JabrState.add_cDiag,
      JabrState.smul_cDiag, JabrState.add_cLine, JabrState.smul_cLine, JabrState.add_sLine,
      JabrState.smul_sLine, bx.active_flow k m hadj, by_.active_flow k m hadj]; ring
  · simp only [JabrState.add_qFlow, JabrState.smul_qFlow, JabrState.add_cDiag,
      JabrState.smul_cDiag, JabrState.add_cLine, JabrState.smul_cLine, JabrState.add_sLine,
      JabrState.smul_sLine, bx.reactive_flow k m hadj, by_.reactive_flow k m hadj]; ring
  · simp only [JabrState.add_pGen, JabrState.smul_pGen]
    have hmin : net.pMin g = a * net.pMin g + b * net.pMin g := by rw [← add_mul, hab, one_mul]
    have hmax : a * net.pMax g + b * net.pMax g = net.pMax g := by rw [← add_mul, hab, one_mul]
    exact ⟨by nlinarith [(bx.pGen_bounds g).1, (by_.pGen_bounds g).1],
      by nlinarith [(bx.pGen_bounds g).2, (by_.pGen_bounds g).2]⟩
  · simp only [JabrState.add_qGen, JabrState.smul_qGen]
    have hmin : net.qMin g = a * net.qMin g + b * net.qMin g := by rw [← add_mul, hab, one_mul]
    have hmax : a * net.qMax g + b * net.qMax g = net.qMax g := by rw [← add_mul, hab, one_mul]
    exact ⟨by nlinarith [(bx.qGen_bounds g).1, (by_.qGen_bounds g).1],
      by nlinarith [(bx.qGen_bounds g).2, (by_.qGen_bounds g).2]⟩
  · simp only [JabrState.add_cDiag, JabrState.smul_cDiag]
    have hmin : (net.vMin k) ^ 2 = a * (net.vMin k) ^ 2 + b * (net.vMin k) ^ 2 := by
      rw [← add_mul, hab, one_mul]
    have hmax : a * (net.vMax k) ^ 2 + b * (net.vMax k) ^ 2 = (net.vMax k) ^ 2 := by
      rw [← add_mul, hab, one_mul]
    exact ⟨by nlinarith [(bx.cDiag_bounds k).1, (by_.cDiag_bounds k).1],
      by nlinarith [(bx.cDiag_bounds k).2, (by_.cDiag_bounds k).2]⟩
  · simp only [JabrState.add_pFlow, JabrState.smul_pFlow, JabrState.add_qFlow, JabrState.smul_qFlow]
    have hdiff : 0 ≤ a * b * ((x.pFlow k m - y.pFlow k m) ^ 2 +
        (x.qFlow k m - y.qFlow k m) ^ 2) :=
      mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hconv_sq : (a * x.pFlow k m + b * y.pFlow k m) ^ 2 +
        (a * x.qFlow k m + b * y.qFlow k m) ^ 2 ≤
        (a + b) * (a * ((x.pFlow k m) ^ 2 + (x.qFlow k m) ^ 2) +
          b * ((y.pFlow k m) ^ 2 + (y.qFlow k m) ^ 2)) := by linarith
    rw [hab, one_mul] at hconv_sq
    nlinarith [hab, bx.thermal_limit k m hadj, by_.thermal_limit k m hadj]
  · simp only [JabrState.add_sLine, JabrState.smul_sLine, JabrState.add_cLine, JabrState.smul_cLine]
    exact ⟨by nlinarith [(bx.tan_wedge k m hadj).1, (by_.tan_wedge k m hadj).1],
      by nlinarith [(bx.tan_wedge k m hadj).2, (by_.tan_wedge k m hadj).2]⟩
  · simp only [JabrState.add_cLine, JabrState.smul_cLine]
    exact add_nonneg (mul_nonneg ha (bx.cLine_nonneg k m hadj))
      (mul_nonneg hb (by_.cLine_nonneg k m hadj))
  · simp only [JabrState.add_cDiag, JabrState.smul_cDiag]
    exact add_nonneg (mul_nonneg ha (bx.cDiag_nonneg k)) (mul_nonneg hb (by_.cDiag_nonneg k))
  · simp only [JabrState.add_cLine, JabrState.smul_cLine, JabrState.add_sLine, JabrState.smul_sLine]
    rw [(bx.line_symm k m hadj).1, (by_.line_symm k m hadj).1,
      (bx.line_symm k m hadj).2, (by_.line_symm k m hadj).2]
    exact ⟨rfl, by ring⟩
  · have hx_c := (mem_rotatedSecondOrderCone_jabrBranchRotatedVec_iff x k m).mpr
      ⟨bx.cDiag_nonneg k, bx.cDiag_nonneg m, hQx k m hadj⟩
    have hy_c := (mem_rotatedSecondOrderCone_jabrBranchRotatedVec_iff y k m).mpr
      ⟨by_.cDiag_nonneg k, by_.cDiag_nonneg m, hQy k m hadj⟩
    have hcomb : jabrBranchRotatedVec k m (a • x + b • y) ∈
        (ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2)) : Set _) := by
      rw [map_add, map_smul, map_smul]
      exact (ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2))).convex
        hx_c hy_c ha hb hab
    exact ((mem_rotatedSecondOrderCone_jabrBranchRotatedVec_iff _ k m).mp hcomb).2.2

/-- Convexity of the Jabr–SOCP objective when each generator cost `net.cost g` is convex on `ℝ`. -/
theorem convexOn_jabrObjective {B G : Type*} [Finite B] [Finite G] (net : ACOPFNetwork B G)
    (hcost : ∀ g : G, ConvexOn ℝ Set.univ (net.cost g)) :
    ConvexOn ℝ {j : JabrState B G | IsJabrSOCPFeasible net j} (jabrObjective net) := by
  cases nonempty_fintype G
  refine ⟨convex_jabrSOCPFeasible net, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [jabrObjective_eq_sum, JabrState.add_pGen, JabrState.smul_pGen, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  simpa only [smul_eq_mul] using (hcost g).2 trivial trivial ha hb hab

/-! ### Concrete Radial Non-Vacuity, Meshed Non-Exactness, and Strict SOCP Witnesses -/

/-- Non-degenerate 2-bus multisource radial ACOPF network (`K₂` tree, positive loads and active
generation at both buses, lossless susceptive line `B_{01} = -4`, and angle bound `η = π / 4`). -/
noncomputable def twoBusRadialNet : ACOPFNetwork (Fin 2) (Fin 2) where
  graph := SimpleGraph.completeGraph (Fin 2)
  genBus := id
  gBus _ := 0
  bBus _ := 4
  gLine _ _ := 0
  bLine k m := if k = m then 0 else -4
  pLoad k := if k = 0 then 1 / 2 else 5 / 2
  qLoad _ := 0
  pMin _ := 0
  pMax _ := 5
  qMin _ := -5
  qMax _ := 5
  vMin _ := 9 / 10
  vMax _ := 11 / 10
  thetaMin _ _ := -(Real.pi / 4)
  thetaMax _ _ := Real.pi / 4
  eta _ _ := Real.pi / 4
  uMax _ _ := 10
  cost _ p := p ^ 2

/-- `twoBusRadialNet` is a tree (`SimpleGraph.IsTree`). -/
theorem isTree_twoBusRadialNet : twoBusRadialNet.graph.IsTree := by
  refine ⟨⟨fun u v ↦ ?_⟩, SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩
  rcases eq_or_ne u v with rfl | hne
  · exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable (by simp [twoBusRadialNet, hne])

/-- Explicit nontrivial polar ACOPF feasible state on `twoBusRadialNet` with phase difference
`π / 6`. -/
noncomputable def twoBusPolarWitness : PolarState (Fin 2) (Fin 2) where
  vMag _ := 1
  delta k := if k = 0 then Real.pi / 6 else 0
  pGen g := if g = 0 then 5 / 2 else 1 / 2
  qGen _ := 2 * Real.sqrt 3 - 4
  pFlow k m := if k = m then 0 else if k = 0 then 2 else -2
  qFlow k m := if k = m then 0 else 2 * Real.sqrt 3 - 4

/-- Joint non-vacuity of the polar ACOPF, Jabr equality, and Jabr–SOCP formulations on
`twoBusRadialNet`. -/
theorem isPolarACOPFFeasible_twoBusPolarWitness :
    IsPolarACOPFFeasible twoBusRadialNet twoBusPolarWitness := by
  classical
  have hrt3_lb : (3 / 2 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrt3_ub : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have htherm : (2 : ℝ) ^ 2 + (2 * Real.sqrt 3 - 4) ^ 2 ≤ 10 := by
    have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num); nlinarith
  have hnb (k : Fin 2) : twoBusRadialNet.graph.neighborFinset k = Finset.univ.erase k := by
    ext m; rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    simp [twoBusRadialNet, ne_comm]
  rw [isPolarACOPFFeasible_iff]
  refine ⟨⟨fun _ ↦ by norm_num [twoBusPolarWitness], fun k ↦ ?_, fun k ↦ ?_,
    fun k m hadj ↦ ?_, fun k m hadj ↦ ?_, fun g ↦ ?_, fun g ↦ ?_, fun _ ↦ ?_,
    fun k m hadj ↦ ?_⟩, fun k m hadj ↦ ?_⟩
  · rw [busBranchSum_eq_sum_neighborFinset, busGenSum_eq_sum_filter, hnb,
      Finset.sum_erase_eq_sub (Finset.mem_univ k), Finset.sum_filter]
    fin_cases k <;> simp [twoBusRadialNet, twoBusPolarWitness, Fin.sum_univ_two] <;> norm_num
  · rw [busBranchSum_eq_sum_neighborFinset, busGenSum_eq_sum_filter, hnb,
      Finset.sum_erase_eq_sub (Finset.mem_univ k), Finset.sum_filter]
    fin_cases k <;> simp [twoBusRadialNet, twoBusPolarWitness, Fin.sum_univ_two]
  · have hne : k ≠ m := hadj.ne
    fin_cases k <;> fin_cases m <;> [exact (hne rfl).elim; skip; skip; exact (hne rfl).elim] <;>
      simp [twoBusRadialNet, twoBusPolarWitness] <;> norm_num
  · have hne : k ≠ m := hadj.ne
    fin_cases k <;> fin_cases m <;> [exact (hne rfl).elim; skip; skip; exact (hne rfl).elim] <;>
      simp [twoBusRadialNet, twoBusPolarWitness] <;> ring
  · fin_cases g <;> simp [twoBusRadialNet, twoBusPolarWitness] <;> norm_num
  · fin_cases g <;> simp only [twoBusRadialNet, twoBusPolarWitness] <;>
      exact ⟨by linarith, by linarith⟩
  · simp [twoBusRadialNet, twoBusPolarWitness]; norm_num
  · have hne : k ≠ m := hadj.ne
    fin_cases k <;> fin_cases m <;> [exact (hne rfl).elim; skip; skip; exact (hne rfl).elim] <;>
      simpa [twoBusRadialNet, twoBusPolarWitness] using htherm
  · have hne : k ≠ m := hadj.ne
    fin_cases k <;> fin_cases m <;> [exact (hne rfl).elim; skip; skip; exact (hne rfl).elim] <;>
      simp [twoBusRadialNet, twoBusPolarWitness] <;> constructor <;> linarith [Real.pi_pos]

/-- Strict interior Jabr–SOCP witness on `twoBusRadialNet` violating the Jabr quadratic equality. -/
noncomputable def strictSOCPWitness : JabrState (Fin 2) (Fin 2) where
  cDiag _ := 1
  cLine k m := if k = m then 1 else 1 / 2
  sLine _ _ := 0
  pGen k := if k = 0 then 1 / 2 else 5 / 2
  qGen _ := -2
  pFlow _ _ := 0
  qFlow k m := if k = m then 0 else -2

/-- `strictSOCPWitness` satisfies `IsJabrSOCPFeasible` while violating `IsJabrEqFeasible`. -/
theorem isJabrSOCPFeasible_strictSOCPWitness :
    IsJabrSOCPFeasible twoBusRadialNet strictSOCPWitness ∧
      ¬ IsJabrEqFeasible twoBusRadialNet strictSOCPWitness := by
  classical
  have hnb (k : Fin 2) : twoBusRadialNet.graph.neighborFinset k = Finset.univ.erase k := by
    ext m; rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    simp [twoBusRadialNet, ne_comm]
  refine ⟨⟨⟨fun k ↦ ?_, fun k ↦ ?_, fun k m hadj ↦ ?_, fun k m hadj ↦ ?_, fun g ↦ ?_,
    fun g ↦ ?_, fun _ ↦ ?_, fun k m hadj ↦ ?_, fun k m hadj ↦ ?_, fun k m _ ↦ ?_,
    fun _ ↦ by norm_num [strictSOCPWitness], fun k m hadj ↦ ?_⟩, fun k m hadj ↦ ?_⟩, fun heq ↦ ?_⟩
  · rw [busBranchSum_eq_sum_neighborFinset, busGenSum_eq_sum_filter, hnb,
      Finset.sum_erase_eq_sub (Finset.mem_univ k), Finset.sum_filter]
    fin_cases k <;> simp [twoBusRadialNet, strictSOCPWitness]
  · rw [busBranchSum_eq_sum_neighborFinset, busGenSum_eq_sum_filter, hnb,
      Finset.sum_erase_eq_sub (Finset.mem_univ k), Finset.sum_filter]
    fin_cases k <;> simp [twoBusRadialNet, strictSOCPWitness, Fin.sum_univ_two]
  · have hne : k ≠ m := hadj.ne
    fin_cases k <;> fin_cases m <;> [exact (hne rfl).elim; skip; skip; exact (hne rfl).elim] <;>
      simp [twoBusRadialNet, strictSOCPWitness]
  · have hne : k ≠ m := hadj.ne
    fin_cases k <;> fin_cases m <;> [exact (hne rfl).elim; skip; skip; exact (hne rfl).elim] <;>
      simp [twoBusRadialNet, strictSOCPWitness] <;> norm_num
  · fin_cases g <;> simp [twoBusRadialNet, strictSOCPWitness] <;> norm_num
  · fin_cases g <;> simp [twoBusRadialNet, strictSOCPWitness] <;> norm_num
  · simp [twoBusRadialNet, strictSOCPWitness]; norm_num
  · have hne : k ≠ m := hadj.ne
    fin_cases k <;> fin_cases m <;> [exact (hne rfl).elim; skip; skip; exact (hne rfl).elim] <;>
      simp [twoBusRadialNet, strictSOCPWitness] <;> norm_num
  · have hne : k ≠ m := hadj.ne
    fin_cases k <;> fin_cases m <;> [exact (hne rfl).elim; skip; skip; exact (hne rfl).elim] <;>
      simp [twoBusRadialNet, strictSOCPWitness, Real.tan_pi_div_four]
  · fin_cases k <;> fin_cases m <;> simp [strictSOCPWitness]
  · fin_cases k <;> fin_cases m <;> simp [strictSOCPWitness]
  · have hne : k ≠ m := hadj.ne
    fin_cases k <;> fin_cases m <;> [exact (hne rfl).elim; skip; skip; exact (hne rfl).elim] <;>
      simp [strictSOCPWitness] <;> norm_num
  · have hadj01 : twoBusRadialNet.graph.Adj 0 1 := by simp [twoBusRadialNet]
    rw [isJabrEqFeasible_iff] at heq
    have hquad := heq.2 0 1 hadj01
    simp [strictSOCPWitness] at hquad; norm_num at hquad

/-- Non-degenerate 3-bus meshed cycle network (`K₃` on `Fin 3`). -/
noncomputable def threeBusCycleNet : ACOPFNetwork (Fin 3) (Fin 3) where
  graph := SimpleGraph.completeGraph (Fin 3)
  genBus := id
  gBus _ := 0
  bBus _ := 4
  gLine _ _ := 0
  bLine k m := if k = m then 0 else -2
  pLoad _ := 0
  qLoad _ := 0
  pMin _ := -10
  pMax _ := 10
  qMin _ := -10
  qMax _ := 10
  vMin _ := 9 / 10
  vMax _ := 11 / 10
  thetaMin _ _ := -(Real.pi / 4)
  thetaMax _ _ := Real.pi / 4
  eta _ _ := Real.pi / 4
  uMax _ _ := 20
  cost _ p := p ^ 2

/-- `threeBusCycleNet` is meshed (`¬ IsAcyclic`), containing the 3-cycle `0 → 1 → 2 → 0`. -/
theorem not_isAcyclic_threeBusCycleNet : ¬ threeBusCycleNet.graph.IsAcyclic := by
  have h01 : threeBusCycleNet.graph.Adj 0 1 := by simp [threeBusCycleNet]
  have h12 : threeBusCycleNet.graph.Adj 1 2 := by simp [threeBusCycleNet]
  have h20 : threeBusCycleNet.graph.Adj 2 0 := by simp [threeBusCycleNet]
  let c : threeBusCycleNet.graph.Walk 0 0 := .cons h01 (.cons h12 (.cons h20 .nil))
  have hc : c.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨SimpleGraph.Walk.IsPath.mk' (by simp [c]), by simp [c]⟩
  exact fun hacyc ↦ hacyc c hc

private def cycThreeSign (k m : Fin 3) : ℝ :=
  if k = m then 0 else if m = k + 1 then 1 else -1

/-- Jabr-equality feasible circulating-flow state on `threeBusCycleNet` with unit bus voltages and
uniform directed edge angle `+π / 6` around `0 → 1 → 2 → 0`. -/
noncomputable def threeCycleJabrWitness : JabrState (Fin 3) (Fin 3) where
  cDiag _ := 1
  cLine k m := if k = m then 1 else Real.sqrt 3 / 2
  sLine k m := (1 / 2) * cycThreeSign k m
  pGen _ := 0
  qGen _ := 2 * Real.sqrt 3 - 8
  pFlow k m := cycThreeSign k m
  qFlow k m := if k = m then 0 else Real.sqrt 3 - 4

/-- `threeCycleJabrWitness` is feasible for the Jabr equality relaxation on `threeBusCycleNet`. -/
theorem isJabrEqFeasible_threeCycleJabrWitness :
    IsJabrEqFeasible threeBusCycleNet threeCycleJabrWitness := by
  classical
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_gt1 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hrt3_lt2 : Real.sqrt 3 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have htherm : (1 : ℝ) + (Real.sqrt 3 - 4) ^ 2 ≤ 20 := by nlinarith
  have hnb (k : Fin 3) : threeBusCycleNet.graph.neighborFinset k = Finset.univ.erase k := by
    ext m; rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    simp [threeBusCycleNet, ne_comm]
  rw [isJabrEqFeasible_iff]
  refine ⟨⟨fun k ↦ ?_, fun k ↦ ?_, fun k m hadj ↦ ?_, fun k m hadj ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
    fun _ ↦ ?_, fun k m hadj ↦ ?_, fun k m hadj ↦ ?_, fun k m _ ↦ ?_,
    fun _ ↦ by norm_num [threeCycleJabrWitness], fun k m hadj ↦ ?_⟩, fun k m hadj ↦ ?_⟩
  · rw [busBranchSum_eq_sum_neighborFinset, busGenSum_eq_sum_filter, hnb,
      Finset.sum_erase_eq_sub (Finset.mem_univ k), Finset.sum_filter]
    fin_cases k <;> simp [threeBusCycleNet, threeCycleJabrWitness, cycThreeSign,
      Fin.sum_univ_three]
  · rw [busBranchSum_eq_sum_neighborFinset, busGenSum_eq_sum_filter, hnb,
      Finset.sum_erase_eq_sub (Finset.mem_univ k), Finset.sum_filter]
    fin_cases k <;> simp [threeBusCycleNet, threeCycleJabrWitness, Fin.sum_univ_three] <;> ring
  · have hne : k ≠ m := hadj.ne
    fin_cases k <;> fin_cases m <;>
      simp [threeBusCycleNet, threeCycleJabrWitness, cycThreeSign] at hne ⊢
  · have hne : k ≠ m := hadj.ne
    fin_cases k <;> fin_cases m <;>
      simp [threeBusCycleNet, threeCycleJabrWitness, cycThreeSign] at hne ⊢ <;> ring
  · simp [threeBusCycleNet, threeCycleJabrWitness]
  · simp only [threeBusCycleNet, threeCycleJabrWitness]; exact ⟨by linarith, by linarith⟩
  · simp [threeBusCycleNet, threeCycleJabrWitness]; norm_num
  · have hne : k ≠ m := hadj.ne
    fin_cases k <;> fin_cases m <;>
      simp [threeBusCycleNet, threeCycleJabrWitness, cycThreeSign] at hne ⊢ <;> linarith
  · have hne : k ≠ m := hadj.ne
    fin_cases k <;> fin_cases m <;>
      (try exact (hne rfl).elim) <;>
      simp only [threeBusCycleNet, threeCycleJabrWitness, cycThreeSign, Real.tan_pi_div_four] <;>
      dsimp <;> exact ⟨by linarith, by linarith⟩
  · fin_cases k <;> fin_cases m <;> dsimp [threeCycleJabrWitness] <;> positivity
  · have hne : k ≠ m := hadj.ne
    fin_cases k <;> fin_cases m <;>
      simp [threeCycleJabrWitness, cycThreeSign] at hne ⊢
  · have hne : k ≠ m := hadj.ne
    fin_cases k <;> fin_cases m <;>
      simp [threeCycleJabrWitness, cycThreeSign] at hne ⊢ <;> nlinarith

/-- **Non-exactness of the Jabr equality relaxation on meshed networks**: no `PolarState` matches
the network variables of `threeCycleJabrWitness` under `PolarState.toJabrState`. -/
theorem not_exists_polar_for_threeCycleJabrWitness :
    ¬ ∃ s : PolarState (Fin 3) (Fin 3),
      threeBusCycleNet.projectJabr s.toJabrState =
        threeBusCycleNet.projectJabr threeCycleJabrWitness := by
  rintro ⟨s, hproj⟩
  rw [ACOPFNetwork.projectJabr_eq_iff] at hproj
  obtain ⟨hd, -, -, hl⟩ := hproj
  have hv1 : (s.vMag 1) ^ 2 = 1 := by simpa [threeCycleJabrWitness] using hd 1
  obtain ⟨hc01, hs01, -, -⟩ := hl 0 1 (by simp [threeBusCycleNet])
  obtain ⟨hc12, hs12, -, -⟩ := hl 1 2 (by simp [threeBusCycleNet])
  obtain ⟨hc20, -, -, -⟩ := hl 2 0 (by simp [threeBusCycleNet])
  have hs01_val : cycThreeSign 0 1 = 1 := by norm_num [cycThreeSign]
  have hs12_val : cycThreeSign 1 2 = 1 := by norm_num [cycThreeSign]
  simp only [PolarState.toJabrState_cLine, PolarState.toJabrState_sLine, threeCycleJabrWitness,
    hs01_val, hs12_val, Fin.reduceEq, ↓reduceIte] at hc01 hs01 hc12 hs12 hc20
  have hcos_sum : Real.cos (s.delta 2 - s.delta 0) =
      Real.cos (s.delta 0 - s.delta 1) * Real.cos (s.delta 1 - s.delta 2) -
        Real.sin (s.delta 0 - s.delta 1) * Real.sin (s.delta 1 - s.delta 2) := by
    rw [show s.delta 2 - s.delta 0 = -((s.delta 0 - s.delta 1) + (s.delta 1 - s.delta 2)) by ring,
      Real.cos_neg, Real.cos_add]
  have hcycle_id : (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) - (1 / 2 * 1) * (1 / 2 * 1) =
      Real.sqrt 3 / 2 := by
    calc (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) - (1 / 2 * 1) * (1 / 2 * 1)
        = (s.vMag 0 * s.vMag 1 * Real.cos (s.delta 0 - s.delta 1)) *
            (s.vMag 1 * s.vMag 2 * Real.cos (s.delta 1 - s.delta 2)) -
          (s.vMag 0 * s.vMag 1 * Real.sin (s.delta 0 - s.delta 1)) *
            (s.vMag 1 * s.vMag 2 * Real.sin (s.delta 1 - s.delta 2)) := by
          rw [hc01, hc12, hs01, hs12]
      _ = (s.vMag 1) ^ 2 * (s.vMag 2 * s.vMag 0 *
            (Real.cos (s.delta 0 - s.delta 1) * Real.cos (s.delta 1 - s.delta 2) -
              Real.sin (s.delta 0 - s.delta 1) * Real.sin (s.delta 1 - s.delta 2))) := by ring
      _ = s.vMag 2 * s.vMag 0 * Real.cos (s.delta 2 - s.delta 0) := by
          rw [hv1, one_mul, ← hcos_sum]
      _ = Real.sqrt 3 / 2 := hc20
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [show Real.sqrt 3 = 1 by nlinarith]

end Papers.arxiv_2604_00664
