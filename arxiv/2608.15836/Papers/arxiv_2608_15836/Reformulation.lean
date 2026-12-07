module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Jackiewicz, Adam Kasperski, Pawel
   Zielinski, "Recoverable robust representatives selection problem under interval continuous
   budgeted uncertainty", arXiv:2608.15836, https://arxiv.org/abs/2608.15836. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2608_15836.Defs
public import Papers.arxiv_2608_15836.Integrality

import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimax interchange, strong LP duality, and MIP reformulation for RR-RS

Formalizes the minimax interchange, inner LP strong duality, and equivalence
between the three-level RR-RS problem and the mixed-integer program
(Eqs. (8)–(14)) from Section 2 of `arXiv:2608.15836`, together with the
corresponding unbounded reformulation (Eqs. (43)–(49) and
Eqs. (50)–(55)) from Section 5.

## Main results

* `inner_max_eq_dual_min`: strong LP duality for the inner uncertainty-set maximization problem.
* `adversarial_eq_minimax_and_lp`: simultaneous equality of the adversarial value, minimax
  interchange, and adversarial LP (Eqs. (15)–(20)), with
  attainment at an extreme point of `advPolyhedron`.
* `mip_clamp_beta_le`: clamping `β` to `[0, 1]` preserves feasibility and weakly lowers cost.
* `rrrs_eq_mip_min`: exact equivalence of RR-RS and MIP
  (Eqs. (8)–(14)).
* `unboundedAdversarial_eq_lp`, `unboundedRRRS_eq_mip_min`: Section 5 unbounded counterparts.
-/

public section

namespace Papers.arxiv_2608_15836

open Matrix

section StrongDualityAndMinimax

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Inner LP strong duality for a fixed `y` with `y ≤ 1` (Section 2, lines 175--183):
`\max_{c ∈ U(Γ)} cᵀy = \min_{α ≥ 0, β ≥ 0, y ≤ α + β} (c_nomᵀy + Δᵀα + β Γ)`. -/
theorem inner_max_eq_dual_min {inst : RRRSInstance K} {y : ItemIdx inst → K}
    (hy1 : ∀ p, y p ≤ 1) :
    ∃ v : K,
      IsGreatest ((fun c ↦ itemDot inst c y) '' uncertaintySet inst) v ∧
      IsLeast {w | ∃ (α : ItemIdx inst → K) (β : K),
        (∀ p, 0 ≤ α p) ∧ 0 ≤ β ∧ (∀ p, y p ≤ α p + β) ∧
        w = itemDot inst (nomCostVec inst) y + itemDot inst (devVec inst) α + β * inst.gamma}
        v := by
  classical
  let A : Matrix (ItemIdx inst ⊕ Unit) (ItemIdx inst) K :=
    fun row p ↦ match row with
      | Sum.inl q => if q = p then 1 else 0
      | Sum.inr () => 1
  let b : ItemIdx inst ⊕ Unit → K := Sum.elim (devVec inst) (fun _ ↦ inst.gamma)
  have hP : ∃ δ : ItemIdx inst → K, 0 ≤ δ ∧ A *ᵥ δ ≤ b := by
    refine ⟨0, le_rfl, fun row ↦ ?_⟩
    cases row with
    | inl q =>
      simp only [Matrix.mulVec_zero, Pi.zero_apply, b, Sum.elim_inl, devVec_apply]
      exact inst.hdelta q.1 q.2
    | inr u =>
      cases u
      simp only [Matrix.mulVec_zero, Pi.zero_apply, b, Sum.elim_inr]
      exact inst.hgamma
  have hD : ∃ u : ItemIdx inst ⊕ Unit → K, 0 ≤ u ∧ y ≤ u ᵥ* A := by
    let u : ItemIdx inst ⊕ Unit → K := Sum.elim 0 (fun _ ↦ 1)
    refine ⟨u, fun row ↦ ?_, fun p ↦ ?_⟩
    · cases row with
      | inl _ => exact le_rfl
      | inr _ => exact zero_le_one
    · have huA : (u ᵥ* A) p = 1 := by
        simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, u, A]
      rw [huA]; exact hy1 p
  obtain ⟨v₀, hmax, hmin⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg A b y hP hD
  have hAu : ∀ δ : ItemIdx inst → K, A *ᵥ δ ≤ b ↔
      (∀ p, δ p ≤ inst.delta p.1 p.2) ∧ ∑ p : ItemIdx inst, δ p ≤ inst.gamma := by
    intro δ
    constructor
    · intro hle
      refine ⟨fun p ↦ ?_, ?_⟩
      · have hp := hle (Sum.inl p)
        have h1 : (A *ᵥ δ) (Sum.inl p) = δ p := by
          simp only [Matrix.mulVec, dotProduct, A]
          rw [Finset.sum_eq_single p]
          · simp
          · intro q _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1] at hp; simpa [b, devVec_apply] using hp
      · have hg := hle (Sum.inr ())
        have h2 : (A *ᵥ δ) (Sum.inr ()) = ∑ p : ItemIdx inst, δ p := by
          simp [Matrix.mulVec, dotProduct, A]
        rw [h2] at hg; exact hg
    · rintro ⟨h1, h2⟩ row
      cases row with
      | inl p =>
        have hp : (A *ᵥ δ) (Sum.inl p) = δ p := by
          simp only [Matrix.mulVec, dotProduct, A]
          rw [Finset.sum_eq_single p]
          · simp
          · intro q _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hp]; simpa [b, devVec_apply] using h1 p
      | inr u =>
        cases u
        have hg : (A *ᵥ δ) (Sum.inr ()) = ∑ p : ItemIdx inst, δ p := by
          simp [Matrix.mulVec, dotProduct, A]
        rw [hg]; exact h2
  have huA_eval : ∀ u : ItemIdx inst ⊕ Unit → K, ∀ p : ItemIdx inst,
      (u ᵥ* A) p = u (Sum.inl p) + u (Sum.inr ()) := by
    intro u p
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, Fintype.sum_unique, mul_one]
    congr 1
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨itemDot inst (nomCostVec inst) y + v₀, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · obtain ⟨δ, ⟨hδ0, hδA⟩, hδv⟩ := hmax.1
      rw [hAu] at hδA
      refine ⟨fun p ↦ inst.cNom p.1 p.2 + δ p, ?_, ?_⟩
      · rw [mem_uncertaintySet_iff]
        exact ⟨δ, fun p ↦ ⟨hδ0 p, hδA.1 p⟩, hδA.2, fun _ ↦ rfl⟩
      · dsimp only
        have hdot : itemDot inst (fun p ↦ inst.cNom p.1 p.2 + δ p) y =
            itemDot inst (nomCostVec inst) y + y ⬝ᵥ δ := by
          simp only [itemDot_eq_sum, nomCostVec_apply, dotProduct, add_mul, Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
        rw [hdot]; exact congrArg (itemDot inst (nomCostVec inst) y + ·) hδv
    · rintro _ ⟨c, hc, rfl⟩
      rw [mem_uncertaintySet_iff] at hc
      obtain ⟨δ, hδ, hsum, hc_eq⟩ := hc
      dsimp only
      have hdot : itemDot inst c y = itemDot inst (nomCostVec inst) y + y ⬝ᵥ δ := by
        simp only [itemDot_eq_sum, nomCostVec_apply, dotProduct, hc_eq, add_mul,
          Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
      rw [hdot]
      have hle : y ⬝ᵥ δ ≤ v₀ := hmax.2 ⟨δ, ⟨fun p ↦ (hδ p).1,
        (hAu δ).mpr ⟨fun p ↦ (hδ p).2, hsum⟩⟩, rfl⟩
      linarith
  · refine ⟨?_, ?_⟩
    · obtain ⟨u, ⟨hu0, huy⟩, huv⟩ := hmin.1
      refine ⟨fun p ↦ u (Sum.inl p), u (Sum.inr ()), fun p ↦ hu0 (Sum.inl p), hu0 (Sum.inr ()),
        fun p ↦ by simpa [huA_eval] using huy p, ?_⟩
      have hdot : u ⬝ᵥ b = itemDot inst (devVec inst) (fun p ↦ u (Sum.inl p)) +
          u (Sum.inr ()) * inst.gamma := by
        simp only [dotProduct, Fintype.sum_sum_type, b, Sum.elim_inl, Sum.elim_inr,
          Fintype.sum_unique, itemDot_eq_sum]
        congr 1; refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
      dsimp only at huv
      rw [← huv, hdot]; ring
    · rintro _ ⟨α, β, hα0, hβ0, hyb, rfl⟩
      let u : ItemIdx inst ⊕ Unit → K := Sum.elim α (fun _ ↦ β)
      have hu_mem : u ⬝ᵥ b ∈ (· ⬝ᵥ b) '' {u | 0 ≤ u ∧ y ≤ u ᵥ* A} := by
        refine ⟨u, ⟨fun row ↦ ?_, fun p ↦ ?_⟩, rfl⟩
        · cases row with
          | inl p => exact hα0 p
          | inr _ => exact hβ0
        · rw [huA_eval]; exact hyb p
      have hle := hmin.2 hu_mem
      have hdot : u ⬝ᵥ b = itemDot inst (devVec inst) α + β * inst.gamma := by
        simp only [dotProduct, Fintype.sum_sum_type, u, b, Sum.elim_inl, Sum.elim_inr,
          Fintype.sum_unique, itemDot_eq_sum]
        congr 1; refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
      rw [hdot] at hle; linarith

/-- Helper: weak duality bound `cᵀy ≤ advRecourseObj z` for `c ∈ U(Γ)` and `z ∈ advPolyhedron`.
-/
private theorem itemDot_le_advRecourseObj {inst : RRRSInstance K} {x c : ItemIdx inst → K}
    {z : AdvVar inst → K} (hc : c ∈ uncertaintySet inst) (hz : z ∈ advPolyhedron inst x) :
    itemDot inst c (advY z) ≤ advRecourseObj inst z := by
  rw [mem_uncertaintySet_iff] at hc
  rw [mem_advPolyhedron_iff] at hz
  obtain ⟨δ, hδ, hsum, hc_eq⟩ := hc
  obtain ⟨_, _, hbound, _, hα0, hβ0⟩ := hz
  have h1 : itemDot inst c (advY z) =
      itemDot inst (nomCostVec inst) (advY z) + ∑ p, δ p * advY z p := by
    simp only [itemDot_eq_sum, nomCostVec_apply, hc_eq, add_mul, Finset.sum_add_distrib]
  have h2 : ∑ p : ItemIdx inst, δ p * advY z p ≤
      itemDot inst (devVec inst) (advAlpha z) + advBeta z * inst.gamma := by
    have hpt : ∀ p, δ p * advY z p ≤
        inst.delta p.1 p.2 * advAlpha z p + advBeta z * δ p := fun p ↦ by
      have hA : δ p * advY z p ≤ δ p * (advAlpha z p + advBeta z) :=
        mul_le_mul_of_nonneg_left (hbound p) (hδ p).1
      have hB : δ p * advAlpha z p ≤ inst.delta p.1 p.2 * advAlpha z p :=
        mul_le_mul_of_nonneg_right (hδ p).2 (hα0 p)
      linarith
    calc ∑ p, δ p * advY z p
        ≤ ∑ p, (inst.delta p.1 p.2 * advAlpha z p + advBeta z * δ p) :=
          Finset.sum_le_sum fun p _ ↦ hpt p
      _ = itemDot inst (devVec inst) (advAlpha z) + advBeta z * ∑ p, δ p := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, itemDot_eq_sum]
          congr 1; refine Finset.sum_congr rfl fun p _ ↦ by rw [devVec_apply]
      _ ≤ itemDot inst (devVec inst) (advAlpha z) + advBeta z * inst.gamma := by gcongr
  rw [h1, advRecourseObj_eq]; linarith

/-- Helper: extract an optimal extreme point of `advPolyhedron inst x` from an optimal point. -/
private theorem exists_optimal_extremePoint_advPolyhedron {inst : RRRSInstance K}
    {x : ItemIdx inst → K} {v : K}
    (hLP : IsLeast ((fun z ↦ advRecourseObj inst z) '' advPolyhedron inst x) v) :
    ∃ z ∈ Set.extremePoints K (advPolyhedron inst x), advRecourseObj inst z = v := by
  classical
  let A : Matrix (Fin inst.n ⊕ Fin inst.n ⊕ Unit ⊕ ItemIdx inst) (AdvVar inst) K :=
    fun row var ↦
      match row, var with
      | Sum.inl i, Sum.inl p => if p.1 = i then 1 else 0
      | Sum.inr (Sum.inl i), Sum.inl p => if p.1 = i then -1 else 0
      | Sum.inr (Sum.inr (Sum.inl ())), Sum.inl p => -x p
      | Sum.inr (Sum.inr (Sum.inr p)), Sum.inl q => if p = q then 1 else 0
      | Sum.inr (Sum.inr (Sum.inr p)), Sum.inr (Sum.inl q) => if p = q then -1 else 0
      | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr (Sum.inr ()) => -1
      | _, _ => 0
  let b' : Fin inst.n ⊕ Fin inst.n ⊕ Unit ⊕ ItemIdx inst → K := fun row ↦
    match row with
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl _) => -1
    | Sum.inr (Sum.inr (Sum.inl ())) => -(inst.r : K)
    | Sum.inr (Sum.inr (Sum.inr _)) => 0
  let cObj : AdvVar inst → K := fun var ↦
    match var with
    | Sum.inl p => inst.cNom p.1 p.2
    | Sum.inr (Sum.inl p) => inst.delta p.1 p.2
    | Sum.inr (Sum.inr ()) => inst.gamma
  have hset : {z : AdvVar inst → K | 0 ≤ z ∧ A *ᵥ z ≤ b'} = advPolyhedron inst x := by
    ext z
    rw [Set.mem_ofPred_eq, mem_advPolyhedron_iff]
    have hA_eval :
        (∀ i, (A *ᵥ z) (Sum.inl i) = ∑ j : Fin (inst.m i), advY z ⟨i, j⟩) ∧
        (∀ i, (A *ᵥ z) (Sum.inr (Sum.inl i)) = -(∑ j : Fin (inst.m i), advY z ⟨i, j⟩)) ∧
        (A *ᵥ z) (Sum.inr (Sum.inr (Sum.inl ()))) = -overlap inst x (advY z) ∧
        (∀ p, (A *ᵥ z) (Sum.inr (Sum.inr (Sum.inr p))) =
          advY z p - advAlpha z p - advBeta z) := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, fun p ↦ ?_⟩
      · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A,
          zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_sigma]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, one_mul, advY_eq_apply]
        · intro i' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A,
          zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_sigma]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, neg_mul, one_mul, Finset.sum_neg_distrib, advY_eq_apply]
        · intro i' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [overlap_eq_sum]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A,
          zero_mul, Finset.sum_const_zero, add_zero, neg_mul, Finset.sum_neg_distrib,
          advY_eq_apply]
      · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, A]
        have h1 : ∑ q : ItemIdx inst, (if p = q then (1 : K) else 0) * z (Sum.inl q) =
            advY z p := by
          rw [Finset.sum_eq_single p]
          · simp [advY_eq_apply]
          · intro q _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : ∑ q : ItemIdx inst,
            (if p = q then (-1 : K) else 0) * z (Sum.inr (Sum.inl q)) = -advAlpha z p := by
          rw [Finset.sum_eq_single p]
          · simp [advAlpha_eq_apply]
          · intro q _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, h2, ← advBeta_eq_apply z]; ring
    constructor
    · rintro ⟨hz0, hAz⟩
      refine ⟨fun i ↦ ?_, ?_, fun p ↦ ?_,
        fun p ↦ by rw [advY_eq_apply]; exact hz0 (Sum.inl p),
        fun p ↦ by rw [advAlpha_eq_apply]; exact hz0 (Sum.inr (Sum.inl p)),
        by rw [advBeta_eq_apply]; exact hz0 (Sum.inr (Sum.inr ()))⟩
      · have h1 := hAz (Sum.inl i); rw [hA_eval.1 i] at h1
        have h2 := hAz (Sum.inr (Sum.inl i)); rw [hA_eval.2.1 i] at h2
        simp only [b'] at h1 h2; linarith
      · have h3 := hAz (Sum.inr (Sum.inr (Sum.inl ()))); rw [hA_eval.2.2.1] at h3
        simp only [b'] at h3; linarith
      · have h4 := hAz (Sum.inr (Sum.inr (Sum.inr p))); rw [hA_eval.2.2.2 p] at h4
        simp only [b'] at h4; linarith
    · rintro ⟨heq, hcard, hbound, hy0, hα0, hβ0⟩
      refine ⟨fun var ↦ ?_, fun row ↦ ?_⟩
      · rcases var with p | (p | ⟨⟩)
        · change 0 ≤ z (Sum.inl p); rw [← advY_eq_apply z p]; exact hy0 p
        · change 0 ≤ z (Sum.inr (Sum.inl p)); rw [← advAlpha_eq_apply z p]; exact hα0 p
        · change 0 ≤ z (Sum.inr (Sum.inr ())); rw [← advBeta_eq_apply z]; exact hβ0
      · rcases row with i | (i | (⟨⟩ | p))
        · rw [hA_eval.1 i, heq i]
        · rw [hA_eval.2.1 i, heq i]
        · rw [hA_eval.2.2.1]; simp only [b']; linarith
        · rw [hA_eval.2.2.2 p]; simp only [b']; linarith [hbound p]
  have hcObj_eq : ∀ z : AdvVar inst → K, cObj ⬝ᵥ z = advRecourseObj inst z := by
    intro z
    rw [advRecourseObj_eq, itemDot_eq_sum, itemDot_eq_sum]
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, cObj,
      nomCostVec_apply, devVec_apply, advY_eq_apply, advAlpha_eq_apply, advBeta_eq_apply]
    ring
  obtain ⟨z₀, hz₀_mem, hz₀_val⟩ := hLP.1
  dsimp only at hz₀_val
  rw [← hset] at hz₀_mem
  have hopt : ∀ z, 0 ≤ z → A *ᵥ z ≤ b' → cObj ⬝ᵥ z₀ ≤ cObj ⬝ᵥ z := by
    intro z hz0 hAz
    rw [hcObj_eq, hcObj_eq, hz₀_val]
    exact hLP.2 ⟨z, hset ▸ ⟨hz0, hAz⟩, rfl⟩
  obtain ⟨z_ext, hz_ext_mem, hcz_ext⟩ :=
    exists_optimal_extremePoint_of_nonneg_le A b' cObj hz₀_mem.1 hz₀_mem.2 hopt
  rw [hset] at hz_ext_mem
  exact ⟨z_ext, hz_ext_mem, by rw [← hcObj_eq, hcz_ext, hcObj_eq, hz₀_val]⟩

/-- For a fixed `x ∈ X`, the adversarial value `\max_{c ∈ U(Γ)} \min_{y ∈ X(x, r)} cᵀy`, the
minimax-interchanged value, and the adversarial LP
(Eqs. (15)–(20)) all exist, coincide, and are attained at a vertex (extreme
point) of `advPolyhedron inst x` (Section 2 of `arXiv:2608.15836`). -/
theorem adversarial_eq_minimax_and_lp {inst : RRRSInstance K} {x : ItemIdx inst → K}
    (hx : x ∈ firstStageSet inst) :
    ∃ v : K,
      IsAdversarialVal inst x v ∧
      IsLeast ((fun z ↦ advRecourseObj inst z) '' advPolyhedron inst x) v ∧
      IsLeast {w | ∃ y ∈ relaxedNeighborhood inst x inst.r,
        IsGreatest ((fun c ↦ itemDot inst c y) '' uncertaintySet inst) w} v ∧
      ∃ z ∈ Set.extremePoints K (advPolyhedron inst x), advRecourseObj inst z = v := by
  classical
  have hx' := mem_firstStageSet_iff.mp hx
  let M : Matrix (ItemIdx inst ⊕ ItemIdx inst ⊕ Unit ⊕ ItemIdx inst ⊕ Unit)
      (Fin inst.n ⊕ Unit ⊕ ItemIdx inst) K := fun row col ↦
    match row, col with
    | Sum.inl p, Sum.inl i => if p.1 = i then 1 else 0
    | Sum.inl p, Sum.inr (Sum.inl ()) => x p
    | Sum.inl p, Sum.inr (Sum.inr q) => if p = q then -1 else 0
    | Sum.inr (Sum.inl p), Sum.inr (Sum.inr q) => if p = q then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl ())), Sum.inr (Sum.inr _) => 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))), Sum.inr (Sum.inr q) => if p = q then -1 else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), Sum.inr (Sum.inl ()) => -1
    | _, _ => 0
  let b : ItemIdx inst ⊕ ItemIdx inst ⊕ Unit ⊕ ItemIdx inst ⊕ Unit → K := fun row ↦
    match row with
    | Sum.inl p => inst.cNom p.1 p.2
    | Sum.inr (Sum.inl p) => inst.delta p.1 p.2
    | Sum.inr (Sum.inr (Sum.inl ())) => inst.gamma
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => 0
  let cP : Fin inst.n ⊕ Unit ⊕ ItemIdx inst → K := fun col ↦
    match col with
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl ()) => (inst.r : K)
    | Sum.inr (Sum.inr _) => 0
  have hM_eval : ∀ (ξ : Fin inst.n ⊕ Unit ⊕ ItemIdx inst → K),
      (∀ p, (M *ᵥ ξ) (Sum.inl p) =
        ξ (Sum.inl p.1) + x p * ξ (Sum.inr (Sum.inl ())) - ξ (Sum.inr (Sum.inr p))) ∧
      (∀ p, (M *ᵥ ξ) (Sum.inr (Sum.inl p)) = ξ (Sum.inr (Sum.inr p))) ∧
      (M *ᵥ ξ) (Sum.inr (Sum.inr (Sum.inl ()))) =
        ∑ q : ItemIdx inst, ξ (Sum.inr (Sum.inr q)) ∧
      (∀ p, (M *ᵥ ξ) (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) = -ξ (Sum.inr (Sum.inr p))) ∧
      (M *ᵥ ξ) (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) = -ξ (Sum.inr (Sum.inl ())) := by
    intro ξ
    refine ⟨fun p ↦ ?_, fun p ↦ ?_, ?_, fun p ↦ ?_, ?_⟩
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, M]
      have h1 : ∑ i : Fin inst.n, (if p.1 = i then (1 : K) else 0) * ξ (Sum.inl i) =
          ξ (Sum.inl p.1) := by
        rw [Finset.sum_eq_single p.1]
        · simp
        · intro i _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : ∑ q : ItemIdx inst,
          (if p = q then (-1 : K) else 0) * ξ (Sum.inr (Sum.inr q)) =
          -ξ (Sum.inr (Sum.inr p)) := by
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2]; ring
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M,
        zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M]
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M,
        zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M]
  have hwM_eval : ∀ (w : ItemIdx inst ⊕ ItemIdx inst ⊕ Unit ⊕ ItemIdx inst ⊕ Unit → K),
      (∀ i : Fin inst.n, (w ᵥ* M) (Sum.inl i) = ∑ j : Fin (inst.m i), w (Sum.inl ⟨i, j⟩)) ∧
      (w ᵥ* M) (Sum.inr (Sum.inl ())) =
        (∑ p : ItemIdx inst, w (Sum.inl p) * x p) -
        w (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) ∧
      (∀ p : ItemIdx inst, (w ᵥ* M) (Sum.inr (Sum.inr p)) =
        -w (Sum.inl p) + w (Sum.inr (Sum.inl p)) + w (Sum.inr (Sum.inr (Sum.inl ()))) -
        w (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) := by
    intro w
    refine ⟨fun i ↦ ?_, ?_, fun p ↦ ?_⟩
    · simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, M,
        mul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_sigma]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, M,
        mul_zero, Finset.sum_const_zero, zero_add, mul_neg, mul_one]
      ring
    · simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, M,
        mul_zero, Finset.sum_const_zero, add_zero, mul_one]
      have h1 : ∑ q : ItemIdx inst, w (Sum.inl q) * (if q = p then (-1 : K) else 0) =
          -w (Sum.inl p) := by
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : ∑ q : ItemIdx inst, w (Sum.inr (Sum.inl q)) * (if q = p then (1 : K) else 0) =
          w (Sum.inr (Sum.inl p)) := by
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h3 : ∑ q : ItemIdx inst,
          w (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))) * (if q = p then (-1 : K) else 0) =
          -w (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) := by
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2, h3]; ring
  have hP : ∃ ξ : Fin inst.n ⊕ Unit ⊕ ItemIdx inst → K, M *ᵥ ξ ≤ b := by
    refine ⟨0, fun row ↦ ?_⟩
    rcases row with p | (p | (⟨⟩ | (p | ⟨⟩)))
    · simp only [Matrix.mulVec_zero, Pi.zero_apply, b]; exact inst.hcNom p.1 p.2
    · simp only [Matrix.mulVec_zero, Pi.zero_apply, b]; exact inst.hdelta p.1 p.2
    · simp only [Matrix.mulVec_zero, Pi.zero_apply, b]; exact inst.hgamma
    · simp [b]
    · simp [b]
  have hD : ∃ w : ItemIdx inst ⊕ ItemIdx inst ⊕ Unit ⊕ ItemIdx inst ⊕ Unit → K,
      0 ≤ w ∧ w ᵥ* M = cP := by
    let w : ItemIdx inst ⊕ ItemIdx inst ⊕ Unit ⊕ ItemIdx inst ⊕ Unit → K := fun row ↦
      match row with
      | Sum.inl p => x p
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr (Sum.inl ())) => 1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => 1 - x p
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => (inst.n : K) - (inst.r : K)
    refine ⟨w, fun row ↦ ?_, ?_⟩
    · rcases row with p | (_ | (⟨⟩ | (p | ⟨⟩)))
      · rcases hx'.1 p with h0 | h1
        · simp [w, h0]
        · simp [w, h1]
      · exact le_rfl
      · exact zero_le_one
      · rcases hx'.1 p with h0 | h1
        · simp [w, h0]
        · simp [w, h1]
      · have hrn : (inst.r : K) ≤ (inst.n : K) := by exact_mod_cast inst.hr
        change 0 ≤ (inst.n : K) - (inst.r : K); linarith
    · funext col
      rcases col with i | (⟨⟩ | p)
      · rw [(hwM_eval w).1 i]; exact hx'.2 i
      · rw [(hwM_eval w).2.1]
        have hsq : ∀ p, x p * x p = x p := fun p ↦ by
          rcases hx'.1 p with h0 | h1
          · simp [h0]
          · simp [h1]
        simp only [w, hsq, sum_eq_n_of_mem_firstStageSet hx, cP]; ring
      · rw [(hwM_eval w).2.2 p]; simp only [w, cP]; ring
  obtain ⟨v, hP_max, hD_min⟩ := Matrix.exists_isGreatest_isLeast_dotProduct M b cP hP hD
  have hLP_min : IsLeast ((fun z ↦ advRecourseObj inst z) '' advPolyhedron inst x) v := by
    refine ⟨?_, ?_⟩
    · obtain ⟨w, ⟨hw0, hwM⟩, hwv⟩ := hD_min.1
      let z : AdvVar inst → K :=
        advPack (fun p ↦ w (Sum.inl p)) (fun p ↦ w (Sum.inr (Sum.inl p)))
          (w (Sum.inr (Sum.inr (Sum.inl ()))))
      refine ⟨z, ?_, ?_⟩
      · rw [mem_advPolyhedron_iff]
        refine ⟨fun i ↦ ?_, ?_, fun p ↦ ?_,
          fun p ↦ by rw [advY_pack]; exact hw0 (Sum.inl p),
          fun p ↦ by rw [advAlpha_pack]; exact hw0 (Sum.inr (Sum.inl p)),
          by rw [advBeta_pack]; exact hw0 (Sum.inr (Sum.inr (Sum.inl ())))⟩
        · have hi := congr_fun hwM (Sum.inl i)
          rw [(hwM_eval w).1 i] at hi
          simpa only [z, advY_pack] using hi
        · have hmu := congr_fun hwM (Sum.inr (Sum.inl ()))
          rw [(hwM_eval w).2.1] at hmu; simp only [cP] at hmu
          have hvs : 0 ≤ w (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) :=
            hw0 (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
          have hov : overlap inst x (advY z) = ∑ p : ItemIdx inst, w (Sum.inl p) * x p := by
            rw [overlap_eq_sum]
            refine Finset.sum_congr rfl fun p _ ↦ by rw [advY_pack, mul_comm]
          linarith
        · have hp := congr_fun hwM (Sum.inr (Sum.inr p))
          rw [(hwM_eval w).2.2 p] at hp; simp only [cP] at hp
          have hup : 0 ≤ w (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) :=
            hw0 (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))
          simp only [z, advY_pack, advAlpha_pack, advBeta_pack]; linarith
      · dsimp only at hwv ⊢
        rw [← hwv, advRecourseObj_eq, itemDot_eq_sum, itemDot_eq_sum]
        simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, b, mul_zero,
          Finset.sum_const_zero, add_zero, z, advY_pack, advAlpha_pack, advBeta_pack,
          nomCostVec_apply, devVec_apply]
        have h1 : ∑ p : ItemIdx inst, inst.cNom p.1 p.2 * w (Sum.inl p) =
            ∑ p : ItemIdx inst, w (Sum.inl p) * inst.cNom p.1 p.2 :=
          Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
        have h2 : ∑ p : ItemIdx inst, inst.delta p.1 p.2 * w (Sum.inr (Sum.inl p)) =
            ∑ p : ItemIdx inst, w (Sum.inr (Sum.inl p)) * inst.delta p.1 p.2 :=
          Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
        linarith
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_advPolyhedron_iff] at hz
      obtain ⟨heq, hcard, hbound, hy0, hα0, hβ0⟩ := hz
      let w : ItemIdx inst ⊕ ItemIdx inst ⊕ Unit ⊕ ItemIdx inst ⊕ Unit → K := fun row ↦
        match row with
        | Sum.inl p => advY z p
        | Sum.inr (Sum.inl p) => advAlpha z p
        | Sum.inr (Sum.inr (Sum.inl ())) => advBeta z
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => advAlpha z p + advBeta z - advY z p
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => overlap inst x (advY z) - (inst.r : K)
      have hw_mem : w ⬝ᵥ b ∈ (· ⬝ᵥ b) '' {w | 0 ≤ w ∧ w ᵥ* M = cP} := by
        refine ⟨w, ⟨fun row ↦ ?_, ?_⟩, rfl⟩
        · rcases row with p | (p | (⟨⟩ | (p | ⟨⟩)))
          · exact hy0 p
          · exact hα0 p
          · exact hβ0
          · change 0 ≤ advAlpha z p + advBeta z - advY z p; linarith [hbound p]
          · change 0 ≤ overlap inst x (advY z) - (inst.r : K); linarith
        · funext col
          rcases col with i | (⟨⟩ | p)
          · rw [(hwM_eval w).1 i]; exact heq i
          · rw [(hwM_eval w).2.1]
            have hov : ∑ p : ItemIdx inst, advY z p * x p = overlap inst x (advY z) := by
              rw [overlap_eq_sum]; refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
            simp only [w, cP, hov]; ring
          · rw [(hwM_eval w).2.2 p]; simp only [w, cP]; ring
      have hle := hD_min.2 hw_mem
      have hwb : w ⬝ᵥ b = advRecourseObj inst z := by
        rw [advRecourseObj_eq, itemDot_eq_sum, itemDot_eq_sum]
        simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, w, b, mul_zero,
          Finset.sum_const_zero, add_zero, nomCostVec_apply, devVec_apply]
        have h1 : ∑ p : ItemIdx inst, advY z p * inst.cNom p.1 p.2 =
            ∑ p : ItemIdx inst, inst.cNom p.1 p.2 * advY z p :=
          Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
        have h2 : ∑ p : ItemIdx inst, advAlpha z p * inst.delta p.1 p.2 =
            ∑ p : ItemIdx inst, inst.delta p.1 p.2 * advAlpha z p :=
          Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
        linarith
      rwa [hwb] at hle
  have hAdv : IsAdversarialVal inst x v := by
    rw [isAdversarialVal_iff]
    refine ⟨?_, ?_⟩
    · obtain ⟨ξ, hMξ, hcv⟩ := hP_max.1
      have hev := hM_eval ξ
      let δ : ItemIdx inst → K := fun p ↦ ξ (Sum.inr (Sum.inr p))
      let c : ItemIdx inst → K := fun p ↦ inst.cNom p.1 p.2 + δ p
      have hc_mem : c ∈ uncertaintySet inst := by
        rw [mem_uncertaintySet_iff]
        refine ⟨δ, fun p ↦ ⟨?_, ?_⟩, ?_, fun _ ↦ rfl⟩
        · have h := hMξ (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))
          rw [hev.2.2.2.1 p] at h; simp only [b] at h; linarith
        · have h := hMξ (Sum.inr (Sum.inl p))
          rw [hev.2.1 p] at h; exact h
        · have h := hMξ (Sum.inr (Sum.inr (Sum.inl ())))
          rw [hev.2.2.1] at h; exact h
      obtain ⟨u, hinc_u, hrel_u⟩ := incremental_relaxation_eq hx c
      have hu_ge : v ≤ u := by
        obtain ⟨y, hy, rfl⟩ := hrel_u.1
        rw [mem_relaxedNeighborhood_iff] at hy
        dsimp only at hcv ⊢
        rw [← hcv, itemDot_eq_sum]
        have hmu0 : 0 ≤ ξ (Sum.inr (Sum.inl ())) := by
          have h := hMξ (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
          rw [hev.2.2.2.2] at h; simp only [b] at h; linarith
        have hle_pt : ∀ p : ItemIdx inst,
            (ξ (Sum.inl p.1) + x p * ξ (Sum.inr (Sum.inl ()))) * y p ≤ c p * y p := by
          intro p
          have h := hMξ (Sum.inl p)
          rw [hev.1 p] at h; simp only [b] at h
          exact mul_le_mul_of_nonneg_right (by dsimp only [c, δ]; linarith) (hy.1 p).1
        have hsum_le := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hle_pt p
        have hLHS : ∑ p : ItemIdx inst,
            (ξ (Sum.inl p.1) + x p * ξ (Sum.inr (Sum.inl ()))) * y p =
            (∑ i : Fin inst.n, ξ (Sum.inl i)) +
              ξ (Sum.inr (Sum.inl ())) * overlap inst x y := by
          simp only [add_mul, Finset.sum_add_distrib]
          congr 1
          · rw [Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only
            rw [← Finset.mul_sum, hy.2.1 i, mul_one]
          · rw [overlap_eq_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ by ring
        have hcP_val : cP ⬝ᵥ ξ =
            (∑ i : Fin inst.n, ξ (Sum.inl i)) + (inst.r : K) * ξ (Sum.inr (Sum.inl ())) := by
          simp [dotProduct, Fintype.sum_sum_type, cP]
        have hr_le : (inst.r : K) * ξ (Sum.inr (Sum.inl ())) ≤
            ξ (Sum.inr (Sum.inl ())) * overlap inst x y := by
          rw [mul_comm (ξ _)]
          exact mul_le_mul_of_nonneg_right hy.2.2 hmu0
        linarith
      have hu_le : u ≤ v := by
        obtain ⟨z, hz, hzv⟩ := hLP_min.1
        have hz' := mem_advPolyhedron_iff.mp hz
        have hy_rel : advY z ∈ relaxedNeighborhood inst x inst.r := by
          rw [mem_relaxedNeighborhood_iff]
          refine ⟨fun ⟨i, j⟩ ↦ ⟨hz'.2.2.2.1 ⟨i, j⟩, ?_⟩, hz'.1, hz'.2.1⟩
          have hle := Finset.single_le_sum (fun k _ ↦ hz'.2.2.2.1 ⟨i, k⟩) (Finset.mem_univ j)
          linarith [hz'.1 i]
        have hu_le_y : u ≤ itemDot inst c (advY z) := hrel_u.2 ⟨advY z, hy_rel, rfl⟩
        have hc_le_z := itemDot_le_advRecourseObj hc_mem hz
        dsimp only at hzv; linarith
      exact ⟨c, hc_mem, (le_antisymm hu_le hu_ge) ▸ hinc_u⟩
    · rintro w ⟨c, hc_mem, hinc_w⟩
      obtain ⟨u, hinc_u, hrel_u⟩ := incremental_relaxation_eq hx c
      have hwu : w = u := hinc_w.unique hinc_u
      subst hwu
      obtain ⟨z, hz, hzv⟩ := hLP_min.1
      have hz' := mem_advPolyhedron_iff.mp hz
      have hy_rel : advY z ∈ relaxedNeighborhood inst x inst.r := by
        rw [mem_relaxedNeighborhood_iff]
        refine ⟨fun ⟨i, j⟩ ↦ ⟨hz'.2.2.2.1 ⟨i, j⟩, ?_⟩, hz'.1, hz'.2.1⟩
        have hle := Finset.single_le_sum (fun k _ ↦ hz'.2.2.2.1 ⟨i, k⟩) (Finset.mem_univ j)
        linarith [hz'.1 i]
      have hu_le_y : w ≤ itemDot inst c (advY z) := hrel_u.2 ⟨advY z, hy_rel, rfl⟩
      have hc_le_z := itemDot_le_advRecourseObj hc_mem hz
      dsimp only at hzv; linarith
  have hMinimax : IsLeast {w | ∃ y ∈ relaxedNeighborhood inst x inst.r,
      IsGreatest ((fun c ↦ itemDot inst c y) '' uncertaintySet inst) w} v := by
    refine ⟨?_, ?_⟩
    · obtain ⟨z, hz, hzv⟩ := hLP_min.1
      have hz' := mem_advPolyhedron_iff.mp hz
      have hy_rel : advY z ∈ relaxedNeighborhood inst x inst.r := by
        rw [mem_relaxedNeighborhood_iff]
        refine ⟨fun ⟨i, j⟩ ↦ ⟨hz'.2.2.2.1 ⟨i, j⟩, ?_⟩, hz'.1, hz'.2.1⟩
        have hle := Finset.single_le_sum (fun k _ ↦ hz'.2.2.2.1 ⟨i, k⟩) (Finset.mem_univ j)
        linarith [hz'.1 i]
      obtain ⟨w₀, hw₀_max, hw₀_min⟩ :=
        inner_max_eq_dual_min (fun p ↦ ((mem_relaxedNeighborhood_iff.mp hy_rel).1 p).2)
      have hw₀_le : w₀ ≤ v := by
        dsimp only at hzv
        rw [← hzv, advRecourseObj_eq]
        exact hw₀_min.2 ⟨advAlpha z, advBeta z, hz'.2.2.2.2.1, hz'.2.2.2.2.2, hz'.2.2.1, rfl⟩
      have hv_le : v ≤ w₀ := by
        obtain ⟨α', β', hα', hβ', hbd', hw₀_eq⟩ := hw₀_min.1
        have hy_eq : advY (advPack (advY z) α' β') = advY z := funext fun p ↦ advY_pack _ _ _ p
        have hα_eq : advAlpha (advPack (advY z) α' β') = α' := funext fun p ↦ advAlpha_pack _ _ _ p
        have hz_new : advPack (advY z) α' β' ∈ advPolyhedron inst x := by
          rw [mem_advPolyhedron_iff]
          simp only [advY_pack, advAlpha_pack, advBeta_pack]
          rw [hy_eq]
          exact ⟨hz'.1, hz'.2.1, hbd', hz'.2.2.2.1, hα', hβ'⟩
        have hle := hLP_min.2 ⟨advPack (advY z) α' β', hz_new, rfl⟩
        have hobj : advRecourseObj inst (advPack (advY z) α' β') = w₀ := by
          rw [advRecourseObj_eq, hy_eq, hα_eq, advBeta_pack, ← hw₀_eq]
        dsimp only at hle; linarith
      exact ⟨advY z, hy_rel, (le_antisymm hw₀_le hv_le) ▸ hw₀_max⟩
    · rintro w ⟨y, hy_rel, hw_max⟩
      have hy' := mem_relaxedNeighborhood_iff.mp hy_rel
      obtain ⟨w₀, hw₀_max, hw₀_min⟩ := inner_max_eq_dual_min (fun p ↦ (hy'.1 p).2)
      have heqw : w = w₀ := hw_max.unique hw₀_max
      subst heqw
      obtain ⟨α', β', hα', hβ', hbd', hw₀_eq⟩ := hw₀_min.1
      have hy_eq : advY (advPack y α' β') = y := funext fun p ↦ advY_pack _ _ _ p
      have hα_eq : advAlpha (advPack y α' β') = α' := funext fun p ↦ advAlpha_pack _ _ _ p
      have hz_new : advPack y α' β' ∈ advPolyhedron inst x := by
        rw [mem_advPolyhedron_iff]
        simp only [advY_pack, advAlpha_pack, advBeta_pack]
        rw [hy_eq]
        exact ⟨hy'.2.1, hy'.2.2, hbd', fun p ↦ (hy'.1 p).1, hα', hβ'⟩
      have hle := hLP_min.2 ⟨advPack y α' β', hz_new, rfl⟩
      have hobj : advRecourseObj inst (advPack y α' β') = w := by
        rw [advRecourseObj_eq, hy_eq, hα_eq, advBeta_pack, ← hw₀_eq]
      dsimp only at hle; linarith
  exact ⟨v, hAdv, hLP_min, hMinimax, exists_optimal_extremePoint_advPolyhedron hLP_min⟩

/-- Clamping `β` to `min β 1` preserves MIP feasibility and does not increase the objective
(Section 2 observation `β ∈ [0, 1]`, line 195). -/
theorem mip_clamp_beta_le {inst : RRRSInstance K} {x y α : ItemIdx inst → K} {β : K}
    (hf : MipFeasible inst x y α β) :
    MipFeasible inst x y α (min β 1) ∧
      mipObj inst x y α (min β 1) ≤ mipObj inst x y α β := by
  rw [mipFeasible_iff] at hf ⊢
  obtain ⟨hx, heq, hcard, hyb, hα, hβ⟩ := hf
  have hy1 : ∀ p : ItemIdx inst, y p ≤ 1 := fun ⟨i, j⟩ ↦ by
    have hle := Finset.single_le_sum (fun k _ ↦ (hyb ⟨i, k⟩).1) (Finset.mem_univ j)
    linarith [heq i]
  refine ⟨⟨hx, heq, hcard, fun p ↦ ⟨(hyb p).1, ?_⟩, hα, le_min hβ zero_le_one⟩, ?_⟩
  · by_cases h : β ≤ 1
    · rw [min_eq_left h]; exact (hyb p).2
    · rw [min_eq_right (le_of_not_ge h)]; linarith [hy1 p, hα p]
  · rw [mipObj_eq, mipObj_eq]
    have hle : min β 1 * inst.gamma ≤ β * inst.gamma :=
      mul_le_mul_of_nonneg_right (min_le_left β 1) inst.hgamma
    linarith

/-- Equivalence between the three-level RR-RS problem and the mixed-integer
program (Eqs. (8)–(14)) (Section 2 of `arXiv:2608.15836`). -/
theorem rrrs_eq_mip_min (inst : RRRSInstance K) :
    ∃ v : K,
      IsRRRSVal inst v ∧
      IsLeast {w | ∃ x y α β, MipFeasible inst x y α β ∧ w = mipObj inst x y α β} v := by
  classical
  have hex_adv : ∀ σ : ∀ i : Fin inst.n, Fin (inst.m i),
      ∃ w : K, IsAdversarialVal inst (choiceToVec inst σ) w := fun σ ↦ by
    obtain ⟨w, hw, _, _, _⟩ :=
      adversarial_eq_minimax_and_lp (choiceToVec_mem_firstStageSet inst σ)
    exact ⟨w, hw⟩
  choose advFun hadvFun using hex_adv
  let totalFun : (∀ i : Fin inst.n, Fin (inst.m i)) → K := fun σ ↦
    itemDot inst (firstStageCostVec inst) (choiceToVec inst σ) + advFun σ
  have hne : (Finset.univ : Finset (∀ i : Fin inst.n, Fin (inst.m i))).Nonempty :=
    ⟨fun i ↦ ⟨0, inst.hm i⟩, Finset.mem_univ _⟩
  obtain ⟨σ₀, _, hσ₀_min⟩ := Finset.exists_min_image Finset.univ totalFun hne
  refine ⟨totalFun σ₀, ?_, ?_⟩
  · rw [isRRRSVal_iff]
    refine ⟨⟨choiceToVec inst σ₀, choiceToVec_mem_firstStageSet inst σ₀,
        advFun σ₀, hadvFun σ₀, rfl⟩, ?_⟩
    rintro w ⟨x, hx, adv, hadv, rfl⟩
    obtain ⟨σ, rfl, _⟩ := existsUnique_choice_of_mem_firstStageSet hx
    have heq : adv = advFun σ := hadv.unique (hadvFun σ)
    rw [heq]
    exact hσ₀_min σ (Finset.mem_univ σ)
  · refine ⟨?_, ?_⟩
    · obtain ⟨v₀, hadv₀, hLP₀, _, _⟩ :=
        adversarial_eq_minimax_and_lp (choiceToVec_mem_firstStageSet inst σ₀)
      have hv₀ : v₀ = advFun σ₀ := hadv₀.unique (hadvFun σ₀)
      obtain ⟨z₀, hz₀_mem, hz₀_val⟩ := hLP₀.1
      refine ⟨choiceToVec inst σ₀, advY z₀, advAlpha z₀, advBeta z₀, ?_, ?_⟩
      · rw [mipFeasible_iff_advPolyhedron]
        exact ⟨choiceToVec_mem_firstStageSet inst σ₀, by simpa using hz₀_mem⟩
      · dsimp only at hz₀_val
        rw [mipObj_eq_advObj, advObj_eq_add, hz₀_val, hv₀]
    · rintro _ ⟨x, y, α, β, hfeas, rfl⟩
      rw [mipFeasible_iff_advPolyhedron] at hfeas
      obtain ⟨hx, hz_mem⟩ := hfeas
      obtain ⟨σ, rfl, _⟩ := existsUnique_choice_of_mem_firstStageSet hx
      obtain ⟨vσ, hadvσ, hLPσ, _, _⟩ :=
        adversarial_eq_minimax_and_lp (choiceToVec_mem_firstStageSet inst σ)
      have hvσ : vσ = advFun σ := hadvσ.unique (hadvFun σ)
      have hle_lp : advFun σ ≤ advRecourseObj inst (advPack y α β) :=
        hvσ ▸ hLPσ.2 ⟨advPack y α β, hz_mem, rfl⟩
      have hle_σ : totalFun σ₀ ≤ totalFun σ := hσ₀_min σ (Finset.mem_univ σ)
      rw [mipObj_eq_add_advRecourseObj]
      linarith

end StrongDualityAndMinimax

section UnboundedReformulation

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Helper: weak duality bound `cᵀy ≤ unboundedAdvObj z` for `c ∈ U_∞(Γ)`. -/
private theorem itemDot_le_unboundedAdvObj {inst : RRRSInstance K} {x c : ItemIdx inst → K}
    {z : UnboundedAdvVar inst → K} (hc : c ∈ unboundedUncertaintySet inst)
    (hz : z ∈ unboundedAdvPolyhedron inst x) :
    itemDot inst c (uadvY z) ≤ unboundedAdvObj inst z := by
  rw [mem_unboundedUncertaintySet_iff] at hc
  rw [mem_unboundedAdvPolyhedron_iff] at hz
  obtain ⟨δ, hδ, hsum, hc_eq⟩ := hc
  obtain ⟨_, _, hbound, _, hβ0⟩ := hz
  have h1 : itemDot inst c (uadvY z) =
      itemDot inst (nomCostVec inst) (uadvY z) + ∑ p, δ p * uadvY z p := by
    simp only [itemDot_eq_sum, nomCostVec_apply, hc_eq, add_mul, Finset.sum_add_distrib]
  have h2 : ∑ p : ItemIdx inst, δ p * uadvY z p ≤ uadvBeta z * inst.gamma := by
    calc ∑ p, δ p * uadvY z p
        ≤ ∑ p, δ p * uadvBeta z :=
          Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hbound p) (hδ p)
      _ = uadvBeta z * ∑ p, δ p := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ uadvBeta z * inst.gamma := mul_le_mul_of_nonneg_left hsum hβ0
  rw [h1, unboundedAdvObj_eq]; linarith

/-- Helper: extract an optimal extreme point of `unboundedAdvPolyhedron inst x`. -/
private theorem exists_optimal_extremePoint_unboundedAdvPolyhedron {inst : RRRSInstance K}
    {x : ItemIdx inst → K} {v : K}
    (hLP : IsLeast ((fun z ↦ unboundedAdvObj inst z) '' unboundedAdvPolyhedron inst x) v) :
    ∃ z ∈ Set.extremePoints K (unboundedAdvPolyhedron inst x), unboundedAdvObj inst z = v := by
  classical
  let A : Matrix (Fin inst.n ⊕ Fin inst.n ⊕ Unit ⊕ ItemIdx inst) (UnboundedAdvVar inst) K :=
    fun row var ↦
      match row, var with
      | Sum.inl i, Sum.inl p => if p.1 = i then 1 else 0
      | Sum.inr (Sum.inl i), Sum.inl p => if p.1 = i then -1 else 0
      | Sum.inr (Sum.inr (Sum.inl ())), Sum.inl p => -x p
      | Sum.inr (Sum.inr (Sum.inr p)), Sum.inl q => if p = q then 1 else 0
      | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr () => -1
      | _, _ => 0
  let b' : Fin inst.n ⊕ Fin inst.n ⊕ Unit ⊕ ItemIdx inst → K := fun row ↦
    match row with
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl _) => -1
    | Sum.inr (Sum.inr (Sum.inl ())) => -(inst.r : K)
    | Sum.inr (Sum.inr (Sum.inr _)) => 0
  let cObj : UnboundedAdvVar inst → K := fun var ↦
    match var with
    | Sum.inl p => inst.cNom p.1 p.2
    | Sum.inr () => inst.gamma
  have hset : {z : UnboundedAdvVar inst → K | 0 ≤ z ∧ A *ᵥ z ≤ b'} =
      unboundedAdvPolyhedron inst x := by
    ext z
    rw [Set.mem_ofPred_eq, mem_unboundedAdvPolyhedron_iff]
    have hA_eval :
        (∀ i, (A *ᵥ z) (Sum.inl i) = ∑ j : Fin (inst.m i), uadvY z ⟨i, j⟩) ∧
        (∀ i, (A *ᵥ z) (Sum.inr (Sum.inl i)) = -(∑ j : Fin (inst.m i), uadvY z ⟨i, j⟩)) ∧
        (A *ᵥ z) (Sum.inr (Sum.inr (Sum.inl ()))) = -overlap inst x (uadvY z) ∧
        (∀ p, (A *ᵥ z) (Sum.inr (Sum.inr (Sum.inr p))) = uadvY z p - uadvBeta z) := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, fun p ↦ ?_⟩
      · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, A,
          zero_mul, add_zero, Fintype.sum_sigma]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, one_mul, uadvY_eq_apply]
        · intro i' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, A,
          zero_mul, add_zero, Fintype.sum_sigma]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, neg_mul, one_mul, Finset.sum_neg_distrib, uadvY_eq_apply]
        · intro i' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [overlap_eq_sum]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, A,
          zero_mul, add_zero, neg_mul, Finset.sum_neg_distrib, uadvY_eq_apply]
      · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, A]
        have h1 : ∑ q : ItemIdx inst, (if p = q then (1 : K) else 0) * z (Sum.inl q) =
            uadvY z p := by
          rw [Finset.sum_eq_single p]
          · simp [uadvY_eq_apply]
          · intro q _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, ← uadvBeta_eq_apply z]; ring
    constructor
    · rintro ⟨hz0, hAz⟩
      refine ⟨fun i ↦ ?_, ?_, fun p ↦ ?_,
        fun p ↦ by rw [uadvY_eq_apply]; exact hz0 (Sum.inl p),
        by rw [uadvBeta_eq_apply]; exact hz0 (Sum.inr ())⟩
      · have h1 := hAz (Sum.inl i); rw [hA_eval.1 i] at h1
        have h2 := hAz (Sum.inr (Sum.inl i)); rw [hA_eval.2.1 i] at h2
        simp only [b'] at h1 h2; linarith
      · have h3 := hAz (Sum.inr (Sum.inr (Sum.inl ()))); rw [hA_eval.2.2.1] at h3
        simp only [b'] at h3; linarith
      · have h4 := hAz (Sum.inr (Sum.inr (Sum.inr p))); rw [hA_eval.2.2.2 p] at h4
        simp only [b'] at h4; linarith
    · rintro ⟨heq, hcard, hbound, hy0, hβ0⟩
      refine ⟨fun var ↦ ?_, fun row ↦ ?_⟩
      · rcases var with p | ⟨⟩
        · change 0 ≤ z (Sum.inl p); rw [← uadvY_eq_apply z p]; exact hy0 p
        · change 0 ≤ z (Sum.inr ()); rw [← uadvBeta_eq_apply z]; exact hβ0
      · rcases row with i | (i | (⟨⟩ | p))
        · rw [hA_eval.1 i, heq i]
        · rw [hA_eval.2.1 i, heq i]
        · rw [hA_eval.2.2.1]; simp only [b']; linarith
        · rw [hA_eval.2.2.2 p]; simp only [b']; linarith [hbound p]
  have hcObj_eq : ∀ z : UnboundedAdvVar inst → K, cObj ⬝ᵥ z = unboundedAdvObj inst z := by
    intro z
    rw [unboundedAdvObj_eq, itemDot_eq_sum]
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, cObj, nomCostVec_apply,
      uadvY_eq_apply, uadvBeta_eq_apply]
    ring
  obtain ⟨z₀, hz₀_mem, hz₀_val⟩ := hLP.1
  dsimp only at hz₀_val
  rw [← hset] at hz₀_mem
  have hopt : ∀ z, 0 ≤ z → A *ᵥ z ≤ b' → cObj ⬝ᵥ z₀ ≤ cObj ⬝ᵥ z := by
    intro z hz0 hAz
    rw [hcObj_eq, hcObj_eq, hz₀_val]
    exact hLP.2 ⟨z, hset ▸ ⟨hz0, hAz⟩, rfl⟩
  obtain ⟨z_ext, hz_ext_mem, hcz_ext⟩ :=
    exists_optimal_extremePoint_of_nonneg_le A b' cObj hz₀_mem.1 hz₀_mem.2 hopt
  rw [hset] at hz_ext_mem
  exact ⟨z_ext, hz_ext_mem, by rw [← hcObj_eq, hcz_ext, hcObj_eq, hz₀_val]⟩

/-- For a fixed `x ∈ X`, the unbounded adversarial value (`Δ = ∞`, Section 5) coincides with the
optimal value of the unbounded adversarial LP (Eqs. (50)–(55)), and is
attained at an extreme point (vertex) of `unboundedAdvPolyhedron inst x`. -/
theorem unboundedAdversarial_eq_lp {inst : RRRSInstance K} {x : ItemIdx inst → K}
    (hx : x ∈ firstStageSet inst) :
    ∃ v : K,
      IsUnboundedAdversarialVal inst x v ∧
      IsLeast ((fun z ↦ unboundedAdvObj inst z) '' unboundedAdvPolyhedron inst x) v ∧
      ∃ z ∈ Set.extremePoints K (unboundedAdvPolyhedron inst x),
        unboundedAdvObj inst z = v := by
  classical
  have hx' := mem_firstStageSet_iff.mp hx
  let M : Matrix (ItemIdx inst ⊕ Unit ⊕ ItemIdx inst ⊕ Unit)
      (Fin inst.n ⊕ Unit ⊕ ItemIdx inst) K := fun row col ↦
    match row, col with
    | Sum.inl p, Sum.inl i => if p.1 = i then 1 else 0
    | Sum.inl p, Sum.inr (Sum.inl ()) => x p
    | Sum.inl p, Sum.inr (Sum.inr q) => if p = q then -1 else 0
    | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr _) => 1
    | Sum.inr (Sum.inr (Sum.inl p)), Sum.inr (Sum.inr q) => if p = q then -1 else 0
    | Sum.inr (Sum.inr (Sum.inr ())), Sum.inr (Sum.inl ()) => -1
    | _, _ => 0
  let b : ItemIdx inst ⊕ Unit ⊕ ItemIdx inst ⊕ Unit → K := fun row ↦
    match row with
    | Sum.inl p => inst.cNom p.1 p.2
    | Sum.inr (Sum.inl ()) => inst.gamma
    | Sum.inr (Sum.inr (Sum.inl _)) => 0
    | Sum.inr (Sum.inr (Sum.inr ())) => 0
  let cP : Fin inst.n ⊕ Unit ⊕ ItemIdx inst → K := fun col ↦
    match col with
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl ()) => (inst.r : K)
    | Sum.inr (Sum.inr _) => 0
  have hM_eval : ∀ (ξ : Fin inst.n ⊕ Unit ⊕ ItemIdx inst → K),
      (∀ p, (M *ᵥ ξ) (Sum.inl p) =
        ξ (Sum.inl p.1) + x p * ξ (Sum.inr (Sum.inl ())) - ξ (Sum.inr (Sum.inr p))) ∧
      (M *ᵥ ξ) (Sum.inr (Sum.inl ())) = ∑ q : ItemIdx inst, ξ (Sum.inr (Sum.inr q)) ∧
      (∀ p, (M *ᵥ ξ) (Sum.inr (Sum.inr (Sum.inl p))) = -ξ (Sum.inr (Sum.inr p))) ∧
      (M *ᵥ ξ) (Sum.inr (Sum.inr (Sum.inr ()))) = -ξ (Sum.inr (Sum.inl ())) := by
    intro ξ
    refine ⟨fun p ↦ ?_, ?_, fun p ↦ ?_, ?_⟩
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, M]
      have h1 : ∑ i : Fin inst.n, (if p.1 = i then (1 : K) else 0) * ξ (Sum.inl i) =
          ξ (Sum.inl p.1) := by
        rw [Finset.sum_eq_single p.1]
        · simp
        · intro i _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : ∑ q : ItemIdx inst,
          (if p = q then (-1 : K) else 0) * ξ (Sum.inr (Sum.inr q)) =
          -ξ (Sum.inr (Sum.inr p)) := by
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2]; ring
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M]
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M,
        zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M]
  have hwM_eval : ∀ (w : ItemIdx inst ⊕ Unit ⊕ ItemIdx inst ⊕ Unit → K),
      (∀ i : Fin inst.n, (w ᵥ* M) (Sum.inl i) = ∑ j : Fin (inst.m i), w (Sum.inl ⟨i, j⟩)) ∧
      (w ᵥ* M) (Sum.inr (Sum.inl ())) =
        (∑ p : ItemIdx inst, w (Sum.inl p) * x p) - w (Sum.inr (Sum.inr (Sum.inr ()))) ∧
      (∀ p : ItemIdx inst, (w ᵥ* M) (Sum.inr (Sum.inr p)) =
        -w (Sum.inl p) + w (Sum.inr (Sum.inl ())) - w (Sum.inr (Sum.inr (Sum.inl p)))) := by
    intro w
    refine ⟨fun i ↦ ?_, ?_, fun p ↦ ?_⟩
    · simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, M,
        mul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_sigma]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, M,
        mul_zero, Finset.sum_const_zero, zero_add, mul_neg, mul_one]
      ring
    · simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, M,
        mul_zero, Finset.sum_const_zero, add_zero, mul_one]
      have h1 : ∑ q : ItemIdx inst, w (Sum.inl q) * (if q = p then (-1 : K) else 0) =
          -w (Sum.inl p) := by
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : ∑ q : ItemIdx inst,
          w (Sum.inr (Sum.inr (Sum.inl q))) * (if q = p then (-1 : K) else 0) =
          -w (Sum.inr (Sum.inr (Sum.inl p))) := by
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2]; ring
  have hP : ∃ ξ : Fin inst.n ⊕ Unit ⊕ ItemIdx inst → K, M *ᵥ ξ ≤ b := by
    refine ⟨0, fun row ↦ ?_⟩
    rcases row with p | (⟨⟩ | (p | ⟨⟩))
    · simp only [Matrix.mulVec_zero, Pi.zero_apply, b]; exact inst.hcNom p.1 p.2
    · simp only [Matrix.mulVec_zero, Pi.zero_apply, b]; exact inst.hgamma
    · simp [b]
    · simp [b]
  have hD : ∃ w : ItemIdx inst ⊕ Unit ⊕ ItemIdx inst ⊕ Unit → K, 0 ≤ w ∧ w ᵥ* M = cP := by
    let w : ItemIdx inst ⊕ Unit ⊕ ItemIdx inst ⊕ Unit → K := fun row ↦
      match row with
      | Sum.inl p => x p
      | Sum.inr (Sum.inl ()) => 1
      | Sum.inr (Sum.inr (Sum.inl p)) => 1 - x p
      | Sum.inr (Sum.inr (Sum.inr ())) => (inst.n : K) - (inst.r : K)
    refine ⟨w, fun row ↦ ?_, ?_⟩
    · rcases row with p | (⟨⟩ | (p | ⟨⟩))
      · rcases hx'.1 p with h0 | h1
        · simp [w, h0]
        · simp [w, h1]
      · exact zero_le_one
      · rcases hx'.1 p with h0 | h1
        · simp [w, h0]
        · simp [w, h1]
      · have hrn : (inst.r : K) ≤ (inst.n : K) := by exact_mod_cast inst.hr
        change 0 ≤ (inst.n : K) - (inst.r : K); linarith
    · funext col
      rcases col with i | (⟨⟩ | p)
      · rw [(hwM_eval w).1 i]; exact hx'.2 i
      · rw [(hwM_eval w).2.1]
        have hsq : ∀ p, x p * x p = x p := fun p ↦ by
          rcases hx'.1 p with h0 | h1
          · simp [h0]
          · simp [h1]
        simp only [w, hsq, sum_eq_n_of_mem_firstStageSet hx, cP]; ring
      · rw [(hwM_eval w).2.2 p]; simp only [w, cP]; ring
  obtain ⟨v, hP_max, hD_min⟩ := Matrix.exists_isGreatest_isLeast_dotProduct M b cP hP hD
  have hLP_min :
      IsLeast ((fun z ↦ unboundedAdvObj inst z) '' unboundedAdvPolyhedron inst x) v := by
    refine ⟨?_, ?_⟩
    · obtain ⟨w, ⟨hw0, hwM⟩, hwv⟩ := hD_min.1
      let z : UnboundedAdvVar inst → K :=
        uadvPack (fun p ↦ w (Sum.inl p)) (w (Sum.inr (Sum.inl ())))
      refine ⟨z, ?_, ?_⟩
      · rw [mem_unboundedAdvPolyhedron_iff]
        refine ⟨fun i ↦ ?_, ?_, fun p ↦ ?_,
          fun p ↦ by rw [uadvY_pack]; exact hw0 (Sum.inl p),
          by rw [uadvBeta_pack]; exact hw0 (Sum.inr (Sum.inl ()))⟩
        · have hi := congr_fun hwM (Sum.inl i); rw [(hwM_eval w).1 i] at hi
          simpa only [z, uadvY_pack] using hi
        · have hmu := congr_fun hwM (Sum.inr (Sum.inl ()))
          rw [(hwM_eval w).2.1] at hmu; simp only [cP] at hmu
          have hvs : 0 ≤ w (Sum.inr (Sum.inr (Sum.inr ()))) := hw0 (Sum.inr (Sum.inr (Sum.inr ())))
          have hov : overlap inst x (uadvY z) = ∑ p : ItemIdx inst, w (Sum.inl p) * x p := by
            rw [overlap_eq_sum]
            refine Finset.sum_congr rfl fun p _ ↦ by rw [uadvY_pack, mul_comm]
          linarith
        · have hp := congr_fun hwM (Sum.inr (Sum.inr p))
          rw [(hwM_eval w).2.2 p] at hp; simp only [cP] at hp
          have hup : 0 ≤ w (Sum.inr (Sum.inr (Sum.inl p))) := hw0 (Sum.inr (Sum.inr (Sum.inl p)))
          simp only [z, uadvY_pack, uadvBeta_pack]; linarith
      · dsimp only at hwv ⊢
        rw [← hwv, unboundedAdvObj_eq, itemDot_eq_sum]
        simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, b, mul_zero,
          Finset.sum_const_zero, add_zero, z, uadvY_pack, uadvBeta_pack, nomCostVec_apply]
        have h1 : ∑ p : ItemIdx inst, inst.cNom p.1 p.2 * w (Sum.inl p) =
            ∑ p : ItemIdx inst, w (Sum.inl p) * inst.cNom p.1 p.2 :=
          Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
        linarith
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_unboundedAdvPolyhedron_iff] at hz
      obtain ⟨heq, hcard, hbound, hy0, hβ0⟩ := hz
      let w : ItemIdx inst ⊕ Unit ⊕ ItemIdx inst ⊕ Unit → K := fun row ↦
        match row with
        | Sum.inl p => uadvY z p
        | Sum.inr (Sum.inl ()) => uadvBeta z
        | Sum.inr (Sum.inr (Sum.inl p)) => uadvBeta z - uadvY z p
        | Sum.inr (Sum.inr (Sum.inr ())) => overlap inst x (uadvY z) - (inst.r : K)
      have hw_mem : w ⬝ᵥ b ∈ (· ⬝ᵥ b) '' {w | 0 ≤ w ∧ w ᵥ* M = cP} := by
        refine ⟨w, ⟨fun row ↦ ?_, ?_⟩, rfl⟩
        · rcases row with p | (⟨⟩ | (p | ⟨⟩))
          · exact hy0 p
          · exact hβ0
          · change 0 ≤ uadvBeta z - uadvY z p; linarith [hbound p]
          · change 0 ≤ overlap inst x (uadvY z) - (inst.r : K); linarith
        · funext col
          rcases col with i | (⟨⟩ | p)
          · rw [(hwM_eval w).1 i]; exact heq i
          · rw [(hwM_eval w).2.1]
            have hov : ∑ p : ItemIdx inst, uadvY z p * x p = overlap inst x (uadvY z) := by
              rw [overlap_eq_sum]; refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
            simp only [w, cP, hov]; ring
          · rw [(hwM_eval w).2.2 p]; simp only [w, cP]; ring
      have hle := hD_min.2 hw_mem
      have hwb : w ⬝ᵥ b = unboundedAdvObj inst z := by
        rw [unboundedAdvObj_eq, itemDot_eq_sum]
        simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, w, b, mul_zero,
          Finset.sum_const_zero, add_zero, nomCostVec_apply]
        have h1 : ∑ p : ItemIdx inst, uadvY z p * inst.cNom p.1 p.2 =
            ∑ p : ItemIdx inst, inst.cNom p.1 p.2 * uadvY z p :=
          Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
        linarith
      rwa [hwb] at hle
  have hAdv : IsUnboundedAdversarialVal inst x v := by
    rw [isUnboundedAdversarialVal_iff]
    refine ⟨?_, ?_⟩
    · obtain ⟨ξ, hMξ, hcv⟩ := hP_max.1
      have hev := hM_eval ξ
      let δ : ItemIdx inst → K := fun p ↦ ξ (Sum.inr (Sum.inr p))
      let c : ItemIdx inst → K := fun p ↦ inst.cNom p.1 p.2 + δ p
      have hc_mem : c ∈ unboundedUncertaintySet inst := by
        rw [mem_unboundedUncertaintySet_iff]
        refine ⟨δ, fun p ↦ ?_, ?_, fun _ ↦ rfl⟩
        · have h := hMξ (Sum.inr (Sum.inr (Sum.inl p)))
          rw [hev.2.2.1 p] at h; simp only [b] at h; linarith
        · have h := hMξ (Sum.inr (Sum.inl ()))
          rw [hev.2.1] at h; exact h
      obtain ⟨u, hinc_u, hrel_u⟩ := incremental_relaxation_eq hx c
      have hu_ge : v ≤ u := by
        obtain ⟨y, hy, rfl⟩ := hrel_u.1
        rw [mem_relaxedNeighborhood_iff] at hy
        dsimp only at hcv ⊢
        rw [← hcv, itemDot_eq_sum]
        have hmu0 : 0 ≤ ξ (Sum.inr (Sum.inl ())) := by
          have h := hMξ (Sum.inr (Sum.inr (Sum.inr ())))
          rw [hev.2.2.2] at h; simp only [b] at h; linarith
        have hle_pt : ∀ p : ItemIdx inst,
            (ξ (Sum.inl p.1) + x p * ξ (Sum.inr (Sum.inl ()))) * y p ≤ c p * y p := by
          intro p
          have h := hMξ (Sum.inl p)
          rw [hev.1 p] at h; simp only [b] at h
          exact mul_le_mul_of_nonneg_right (by dsimp only [c, δ]; linarith) (hy.1 p).1
        have hsum_le := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hle_pt p
        have hLHS : ∑ p : ItemIdx inst,
            (ξ (Sum.inl p.1) + x p * ξ (Sum.inr (Sum.inl ()))) * y p =
            (∑ i : Fin inst.n, ξ (Sum.inl i)) +
              ξ (Sum.inr (Sum.inl ())) * overlap inst x y := by
          simp only [add_mul, Finset.sum_add_distrib]
          congr 1
          · rw [Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only
            rw [← Finset.mul_sum, hy.2.1 i, mul_one]
          · rw [overlap_eq_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ by ring
        have hcP_val : cP ⬝ᵥ ξ =
            (∑ i : Fin inst.n, ξ (Sum.inl i)) + (inst.r : K) * ξ (Sum.inr (Sum.inl ())) := by
          simp [dotProduct, Fintype.sum_sum_type, cP]
        have hr_le : (inst.r : K) * ξ (Sum.inr (Sum.inl ())) ≤
            ξ (Sum.inr (Sum.inl ())) * overlap inst x y := by
          rw [mul_comm (ξ _)]
          exact mul_le_mul_of_nonneg_right hy.2.2 hmu0
        linarith
      have hu_le : u ≤ v := by
        obtain ⟨z, hz, hzv⟩ := hLP_min.1
        have hz' := mem_unboundedAdvPolyhedron_iff.mp hz
        have hy_rel : uadvY z ∈ relaxedNeighborhood inst x inst.r := by
          rw [mem_relaxedNeighborhood_iff]
          refine ⟨fun ⟨i, j⟩ ↦ ⟨hz'.2.2.2.1 ⟨i, j⟩, ?_⟩, hz'.1, hz'.2.1⟩
          have hle := Finset.single_le_sum (fun k _ ↦ hz'.2.2.2.1 ⟨i, k⟩) (Finset.mem_univ j)
          linarith [hz'.1 i]
        have hu_le_y : u ≤ itemDot inst c (uadvY z) := hrel_u.2 ⟨uadvY z, hy_rel, rfl⟩
        have hc_le_z := itemDot_le_unboundedAdvObj hc_mem hz
        dsimp only at hzv; linarith
      exact ⟨c, hc_mem, (le_antisymm hu_le hu_ge) ▸ hinc_u⟩
    · rintro w ⟨c, hc_mem, hinc_w⟩
      obtain ⟨u, hinc_u, hrel_u⟩ := incremental_relaxation_eq hx c
      have hwu : w = u := hinc_w.unique hinc_u
      subst hwu
      obtain ⟨z, hz, hzv⟩ := hLP_min.1
      have hz' := mem_unboundedAdvPolyhedron_iff.mp hz
      have hy_rel : uadvY z ∈ relaxedNeighborhood inst x inst.r := by
        rw [mem_relaxedNeighborhood_iff]
        refine ⟨fun ⟨i, j⟩ ↦ ⟨hz'.2.2.2.1 ⟨i, j⟩, ?_⟩, hz'.1, hz'.2.1⟩
        have hle := Finset.single_le_sum (fun k _ ↦ hz'.2.2.2.1 ⟨i, k⟩) (Finset.mem_univ j)
        linarith [hz'.1 i]
      have hu_le_y : w ≤ itemDot inst c (uadvY z) := hrel_u.2 ⟨uadvY z, hy_rel, rfl⟩
      have hc_le_z := itemDot_le_unboundedAdvObj hc_mem hz
      dsimp only at hzv; linarith
  exact ⟨v, hAdv, hLP_min, exists_optimal_extremePoint_unboundedAdvPolyhedron hLP_min⟩

/-- Equivalence between the unbounded RR-RS problem and the unbounded MIP
(Eqs. (43)–(49), Section 5 of `arXiv:2608.15836`). -/
theorem unboundedRRRS_eq_mip_min (inst : RRRSInstance K) :
    ∃ v : K,
      IsUnboundedRRRSVal inst v ∧
      IsLeast {w | ∃ x y β, UnboundedMipFeasible inst x y β ∧
        w = unboundedMipObj inst x y β} v := by
  classical
  have hex_adv : ∀ σ : ∀ i : Fin inst.n, Fin (inst.m i),
      ∃ w : K, IsUnboundedAdversarialVal inst (choiceToVec inst σ) w := fun σ ↦ by
    obtain ⟨w, hw, _, _⟩ := unboundedAdversarial_eq_lp (choiceToVec_mem_firstStageSet inst σ)
    exact ⟨w, hw⟩
  choose advFun hadvFun using hex_adv
  let totalFun : (∀ i : Fin inst.n, Fin (inst.m i)) → K := fun σ ↦
    itemDot inst (firstStageCostVec inst) (choiceToVec inst σ) + advFun σ
  have hne : (Finset.univ : Finset (∀ i : Fin inst.n, Fin (inst.m i))).Nonempty :=
    ⟨fun i ↦ ⟨0, inst.hm i⟩, Finset.mem_univ _⟩
  obtain ⟨σ₀, _, hσ₀_min⟩ := Finset.exists_min_image Finset.univ totalFun hne
  refine ⟨totalFun σ₀, ?_, ?_⟩
  · rw [isUnboundedRRRSVal_iff]
    refine ⟨⟨choiceToVec inst σ₀, choiceToVec_mem_firstStageSet inst σ₀,
        advFun σ₀, hadvFun σ₀, rfl⟩, ?_⟩
    rintro w ⟨x, hx, adv, hadv, rfl⟩
    obtain ⟨σ, rfl, _⟩ := existsUnique_choice_of_mem_firstStageSet hx
    have heq : adv = advFun σ := hadv.unique (hadvFun σ)
    rw [heq]
    exact hσ₀_min σ (Finset.mem_univ σ)
  · refine ⟨?_, ?_⟩
    · obtain ⟨v₀, hadv₀, hLP₀, _⟩ :=
        unboundedAdversarial_eq_lp (choiceToVec_mem_firstStageSet inst σ₀)
      have hv₀ : v₀ = advFun σ₀ := hadv₀.unique (hadvFun σ₀)
      obtain ⟨z₀, hz₀_mem, hz₀_val⟩ := hLP₀.1
      refine ⟨choiceToVec inst σ₀, uadvY z₀, uadvBeta z₀, ?_, ?_⟩
      · rw [unboundedMipFeasible_iff_unboundedAdvPolyhedron]
        exact ⟨choiceToVec_mem_firstStageSet inst σ₀, by simpa using hz₀_mem⟩
      · dsimp only at hz₀_val
        rw [unboundedMipObj_eq_add_unboundedAdvObj]
        simp only [uadvPack_eta, hz₀_val, hv₀, totalFun]
    · rintro _ ⟨x, y, β, hfeas, rfl⟩
      rw [unboundedMipFeasible_iff_unboundedAdvPolyhedron] at hfeas
      obtain ⟨hx, hz_mem⟩ := hfeas
      obtain ⟨σ, rfl, _⟩ := existsUnique_choice_of_mem_firstStageSet hx
      obtain ⟨vσ, hadvσ, hLPσ, _⟩ :=
        unboundedAdversarial_eq_lp (choiceToVec_mem_firstStageSet inst σ)
      have hvσ : vσ = advFun σ := hadvσ.unique (hadvFun σ)
      have hle_lp : advFun σ ≤ unboundedAdvObj inst (uadvPack y β) :=
        hvσ ▸ hLPσ.2 ⟨uadvPack y β, hz_mem, rfl⟩
      have hle_σ : totalFun σ₀ ≤ totalFun σ := hσ₀_min σ (Finset.mem_univ σ)
      rw [unboundedMipObj_eq_add_unboundedAdvObj]
      linarith

end UnboundedReformulation

end Papers.arxiv_2608_15836
