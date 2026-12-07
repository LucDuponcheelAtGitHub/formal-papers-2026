module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Tom Needham, Nathan
   Willey, "Certifiably Correct Fréchet Means in Orbit Spaces", arXiv:2610.24191 (v2),
   https://arxiv.org/abs/2610.24191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24191.SDPRelaxation

import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Conic.SemidefiniteCone
import Mathlib.Analysis.Convex.Combination

/-!
# Weight-Parameterized Fréchet SDP, Raw Conic Dual, and Slater Strong Duality

This file formalizes the weight-parameterized primal SDP, raw conic dual program, equivalence with
the minimax group-block dual program, and conic Slater strong duality (with primal attainment) from
Appendix A (`Appendix.tex`) of Mixon, Needham, and Willey,
*Certifiably Correct Fréchet Means in Orbit Spaces* (`arXiv:2610.24191v2`), under standard Lean
axioms:

* Weight-parameterized primal (`weightPrimalCost`, `weightPrimalMatrix`, `weightPrimalObj`,
  `IsWeightPrimalFeasible`), exact feasibility equivalence with `IsFrechetSDPFeasible`, and
  optimal-value correspondence `sSup_frechetSDP_eq_weightPrimal`.
* Raw conic dual (`IsRawConicDualFeasible`, `rawConicDualObj`) and infimum equivalence with
  `frechetSDPDualObj` (`sInf_rawConicDualObj_eq_sInf_frechetSDPDualObj`).
* Conic Slater bridge via `PaperLib.Optimization.Conic.Duality`: strict dual feasibility at
  $(\beta_0, I_{nd})$ (`hasDualSlater_weightConic`), strong duality (`frechetSDP_strong_duality`),
  and primal attainment (`exists_frechetSDP_primal_optimal`).

## Main declarations

* `weightPrimalCost`, `weightPrimalMatrix`, `weightPrimalObj`, `IsWeightPrimalFeasible`,
  `isFrechetSDPFeasible_iff_exists_weightPrimalFeasible`, `sSup_frechetSDP_eq_weightPrimal`
* `IsRawConicDualFeasible`, `rawConicDualObj`, `weightPrimalCost_add_frobInner_eq`,
  `sInf_rawConicDualObj_eq_sInf_frechetSDPDualObj`
* `frechetSDP_strong_duality`, `exists_frechetSDP_primal_optimal`

## Source correspondence

* Appendix A.1 (`Appendix.tex:24-248`): `weightPrimalCost`, `weightPrimalMatrix`,
  `weightPrimalObj`, `IsWeightPrimalFeasible`,
  `isFrechetSDPFeasible_iff_exists_weightPrimalFeasible`, `sSup_frechetSDP_eq_weightPrimal`,
  `IsRawConicDualFeasible`, `rawConicDualObj`, `weightPrimalCost_add_frobInner_eq`,
  `sInf_rawConicDualObj_eq_sInf_frechetSDPDualObj`.
* Appendix A.2 (`Appendix.tex:284-303`) & `\label{lem.dual}`: `frechetSDP_strong_duality`,
  `exists_frechetSDP_primal_optimal`.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2610_24191

open scoped Matrix Kronecker InnerProductSpace Topology

/-! ## Weight-Parameterized Primal, Raw Conic Dual, and Slater Strong Duality -/

/-- Pairwise alignment cost vector $c_\ell^{ij} = \langle x_i, g_\ell x_j \rangle$ of the
weight-parameterized primal SDP. -/
noncomputable def weightPrimalCost {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (u : UpperPair n × G) : ℝ :=
  ⟪x u.1.1.1, orthMatToLIE u.2.1 (x u.1.1.2)⟫_ℝ

theorem weightPrimalCost_def {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    weightPrimalCost (G := G) x =
      fun u ↦ ⟪x u.1.1.1, orthMatToLIE u.2.1 (x u.1.1.2)⟫_ℝ := by rfl

@[simp, grind =]
theorem weightPrimalCost_apply {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (u : UpperPair n × G) :
    weightPrimalCost x u = ⟪x u.1.1.1, orthMatToLIE u.2.1 (x u.1.1.2)⟫_ℝ := by rfl

theorem frobInner_stackedDataGram_upperPairGroupMatrix {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (p : UpperPair n) (g : G) :
    frobInner (stackedDataGram x) (upperPairGroupMatrix p g) =
      2 * weightPrimalCost x (p, g) := by
  rw [frobInner_comm, frobInner_upperPairGroupMatrix_of_isSymm p g (isSymm_stackedDataGram x),
    blockExtract_stackedDataGram, frobInner_vecMulVec_right, ← orthMatToLIE_apply,
    weightPrimalCost_apply]

/-- Symmetric block matrix $I_{n d} + \sum_{i < j} \sum_{g \in G} \lambda_g^{ij} g_g^{ij}$
constructed from convex-combination weights $\lambda$. -/
def weightPrimalMatrix {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} [Fintype G]
    (lam : UpperPair n × G → ℝ) : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  1 + ∑ u : UpperPair n × G, lam u • upperPairGroupMatrix u.1 u.2

theorem weightPrimalMatrix_def {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    [Fintype G] (lam : UpperPair n × G → ℝ) :
    weightPrimalMatrix lam =
      1 + ∑ u : UpperPair n × G, lam u • upperPairGroupMatrix u.1 u.2 := by rfl

theorem isSymm_weightPrimalMatrix {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    [Fintype G] (lam : UpperPair n × G → ℝ) :
    (weightPrimalMatrix lam).IsSymm :=
  Matrix.isSymm_one.add <| isSymm_sum _ _ fun u _ ↦
    (isSymm_upperPairGroupMatrix u.1 u.2).smul (lam u)

@[simp]
theorem blockExtract_weightPrimalMatrix_diag {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} [Fintype G]
    (lam : UpperPair n × G → ℝ) (i : Fin n) :
    blockExtract (weightPrimalMatrix lam) i i = 1 := by
  simp [weightPrimalMatrix_def, blockExtract_sum, blockExtract_upperPairGroupMatrix_diag]

theorem blockExtract_weightPrimalMatrix_lt {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} [Fintype G]
    (lam : UpperPair n × G → ℝ) (p : UpperPair n) :
    blockExtract (weightPrimalMatrix lam) p.1.1 p.1.2 = ∑ g : G, lam (p, g) • g.1.1 := by
  rw [weightPrimalMatrix_def, blockExtract_add, blockExtract_one_of_ne p.2.ne, zero_add,
    blockExtract_sum, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p]
  · refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [blockExtract_smul, blockExtract_upperPairGroupMatrix_self]
  · intro q _ hqp
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    rw [blockExtract_smul, blockExtract_upperPairGroupMatrix_of_lt_ne q p hqp g, smul_zero]
  · intro hp; exact absurd (Finset.mem_univ p) hp

/-- Linear objective
$\langle c, \lambda \rangle = \sum_{i < j} \sum_{g \in G} c_g^{ij} \lambda_g^{ij}$
of the reduced weight-parameterized primal SDP. -/
noncomputable def weightPrimalObj {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    [Fintype G] (x : Fin n → EuclideanSpace ℝ (Fin d)) (lam : UpperPair n × G → ℝ) : ℝ :=
  ∑ u : UpperPair n × G, weightPrimalCost x u * lam u

theorem weightPrimalObj_def {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    [Fintype G] (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    weightPrimalObj (G := G) x =
      fun lam ↦ ∑ u : UpperPair n × G, weightPrimalCost x u * lam u := by rfl

@[simp, grind =]
theorem weightPrimalObj_apply {d n : ℕ} {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    [Fintype G] (x : Fin n → EuclideanSpace ℝ (Fin d)) (lam : UpperPair n × G → ℝ) :
    weightPrimalObj x lam = ∑ u : UpperPair n × G, weightPrimalCost x u * lam u := by rfl

/-- Primal objective decomposition in terms of convex-hull weights $\lambda$:
$\langle x x^\top, Y(\lambda) \rangle_F = \sum_{i=1}^n \|x_i\|^2 + 2 \langle c, \lambda \rangle$. -/
theorem frobInner_stackedDataGram_weightPrimalMatrix {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} [Fintype G]
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (lam : UpperPair n × G → ℝ) :
    frobInner (stackedDataGram x) (weightPrimalMatrix lam) =
      (∑ i : Fin n, ‖x i‖ ^ 2) + 2 * weightPrimalObj x lam := by
  rw [weightPrimalMatrix_def, frobInner_add_right, frobInner_one_right, trace_stackedDataGram,
    frobInner_sum_right, weightPrimalObj_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun ⟨p, g⟩ _ ↦ ?_
  rw [frobInner_smul_right, frobInner_stackedDataGram_upperPairGroupMatrix]
  ring

/-- Feasibility of weights $\lambda \ge 0$ in the reduced weight-parameterized primal SDP:
nonnegative weights summing to $1$ on each pair $i < j$ such that $Y(\lambda) \succeq 0$. -/
def IsWeightPrimalFeasible {d n : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Fintype G]
    (lam : UpperPair n × G → ℝ) : Prop :=
  (∀ u : UpperPair n × G, 0 ≤ lam u) ∧
    (∀ p : UpperPair n, ∑ g : G, lam (p, g) = 1) ∧
    (weightPrimalMatrix lam).PosSemidef

theorem isWeightPrimalFeasible_def {d n : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    [Fintype G] :
    IsWeightPrimalFeasible G (n := n) = fun lam ↦
      (∀ u : UpperPair n × G, 0 ≤ lam u) ∧
        (∀ p : UpperPair n, ∑ g : G, lam (p, g) = 1) ∧
        (weightPrimalMatrix lam).PosSemidef := by rfl

@[simp, grind =]
theorem isWeightPrimalFeasible_iff {d n : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    [Fintype G] (lam : UpperPair n × G → ℝ) :
    IsWeightPrimalFeasible G lam ↔
      (∀ u : UpperPair n × G, 0 ≤ lam u) ∧
        (∀ p : UpperPair n, ∑ g : G, lam (p, g) = 1) ∧
        (weightPrimalMatrix lam).PosSemidef := by rfl

private theorem mem_convexHull_group_iff_weights {d : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Fintype G]
    (M : Matrix (Fin d) (Fin d) ℝ) :
    M ∈ convexHull ℝ ((fun g : G ↦ g.1.1) '' Set.univ) ↔
      ∃ w : G → ℝ, (∀ g : G, 0 ≤ w g) ∧ (∑ g : G, w g = 1) ∧ ∑ g : G, w g • g.1.1 = M := by
  classical
  constructor
  · intro hM
    let s : Finset (Matrix (Fin d) (Fin d) ℝ) := Finset.univ.image (fun g : G ↦ g.1.1)
    have hs : (s : Set (Matrix (Fin d) (Fin d) ℝ)) = (fun g : G ↦ g.1.1) '' Set.univ := by
      simp [s]
    rw [← hs, Finset.mem_convexHull'] at hM
    obtain ⟨w', hw'0, hw'1, hw'sum⟩ := hM
    have hinj : Function.Injective (fun g : G ↦ g.1.1) :=
      fun g₁ g₂ h ↦ Subtype.ext (Subtype.ext h)
    refine ⟨fun g ↦ w' g.1.1, fun g ↦ hw'0 g.1.1 (Finset.mem_image_of_mem _ (Finset.mem_univ g)),
      ?_, ?_⟩
    · rw [← hw'1, Finset.sum_image fun _ _ _ _ h ↦ hinj h]
    · rw [← hw'sum, Finset.sum_image fun _ _ _ _ h ↦ hinj h]
  · rintro ⟨w, hw0, hw1, rfl⟩
    have hcm := Finset.centerMass_mem_convexHull (s := (fun g : G ↦ g.1.1) '' Set.univ)
      Finset.univ (w := w) (fun g _ ↦ hw0 g) (by linarith)
      (z := fun g : G ↦ g.1.1) (fun g _ ↦ ⟨g, Set.mem_univ g, rfl⟩)
    simpa [Finset.centerMass, hw1] using hcm

/-- Exact parameterization of the Fréchet mean SDP feasible set by convex-hull weights $\lambda$. -/
theorem isFrechetSDPFeasible_iff_exists_weightPrimalFeasible {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Fintype G]
    (Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    IsFrechetSDPFeasible G Y ↔
      ∃ lam : UpperPair n × G → ℝ, IsWeightPrimalFeasible G lam ∧ weightPrimalMatrix lam = Y := by
  rw [isFrechetSDPFeasible_iff_lt]
  constructor
  · rintro ⟨hpsd, hdiag, hlt⟩
    have hex : ∀ p : UpperPair n, ∃ w : G → ℝ,
        (∀ g : G, 0 ≤ w g) ∧ (∑ g : G, w g = 1) ∧
          ∑ g : G, w g • g.1.1 = blockExtract Y p.1.1 p.1.2 := fun p ↦
      (mem_convexHull_group_iff_weights G _).mp (hlt p.1.1 p.1.2 p.2)
    choose w hw0 hw1 hwsum using hex
    let lam : UpperPair n × G → ℝ := fun u ↦ w u.1 u.2
    have hYeq : weightPrimalMatrix lam = Y := by
      have hsymmY : Y.IsSymm := Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian
      have hsymmL : (weightPrimalMatrix lam).IsSymm := isSymm_weightPrimalMatrix lam
      apply blockMatrix_ext
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · let p : UpperPair n := ⟨(i, j), hij⟩
        exact (blockExtract_weightPrimalMatrix_lt lam p).trans (hwsum p)
      · rw [blockExtract_weightPrimalMatrix_diag, hdiag i]
      · let p : UpperPair n := ⟨(j, i), hji⟩
        rw [blockExtract_symm_of_isSymm hsymmL j i, blockExtract_symm_of_isSymm hsymmY j i,
          blockExtract_weightPrimalMatrix_lt lam p, hwsum p]
    exact ⟨lam, ⟨fun u ↦ hw0 u.1 u.2, hw1, hYeq.symm ▸ hpsd⟩, hYeq⟩
  · rintro ⟨lam, ⟨hnn, hsum1, hpsd⟩, rfl⟩
    refine ⟨hpsd, blockExtract_weightPrimalMatrix_diag lam, fun i j hij ↦ ?_⟩
    let p : UpperPair n := ⟨(i, j), hij⟩
    rw [blockExtract_weightPrimalMatrix_lt lam p, mem_convexHull_group_iff_weights]
    exact ⟨fun g ↦ lam (p, g), fun g ↦ hnn (p, g), hsum1 p, rfl⟩

theorem weightPrimalFeasible_nonempty {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Fintype G] :
    ({lam : UpperPair n × G → ℝ | IsWeightPrimalFeasible G lam}).Nonempty := by
  obtain ⟨lam, hlam, -⟩ :=
    (isFrechetSDPFeasible_iff_exists_weightPrimalFeasible G (allOnesBlockId n d)).mp
      (isFrechetSDPFeasible_allOnesBlockId G)
  exact ⟨lam, hlam⟩

/-- Optimal-value relation between the Fréchet mean SDP and the reduced weight-parameterized
primal SDP. -/
theorem sSup_frechetSDP_eq_weightPrimal {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Fintype G]
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    sSup ((frobInner (stackedDataGram x)) '' {Y | IsFrechetSDPFeasible G Y}) =
      (∑ i : Fin n, ‖x i‖ ^ 2) +
        2 * sSup (weightPrimalObj x '' {lam | IsWeightPrimalFeasible G lam}) := by
  have hYne : ({Y | IsFrechetSDPFeasible G Y}).Nonempty :=
    ⟨allOnesBlockId n d, isFrechetSDPFeasible_allOnesBlockId G⟩
  have hLne : ({lam | IsWeightPrimalFeasible G lam}).Nonempty :=
    weightPrimalFeasible_nonempty (n := n) G
  have hLbdd : BddAbove (weightPrimalObj x '' {lam | IsWeightPrimalFeasible G lam}) := by
    obtain ⟨M, hM⟩ := bddAbove_image_frechetSDP G x
    refine ⟨(M - ∑ i : Fin n, ‖x i‖ ^ 2) / 2, ?_⟩
    rintro _ ⟨lam, hlam, rfl⟩
    have hle : frobInner (stackedDataGram x) (weightPrimalMatrix lam) ≤ M :=
      hM ⟨weightPrimalMatrix lam,
        (isFrechetSDPFeasible_iff_exists_weightPrimalFeasible G _).mpr ⟨lam, hlam, rfl⟩, rfl⟩
    rw [frobInner_stackedDataGram_weightPrimalMatrix] at hle
    linarith
  apply le_antisymm
  · refine csSup_le (hYne.image _) ?_
    rintro _ ⟨Y, hY, rfl⟩
    obtain ⟨lam, hlam, rfl⟩ := (isFrechetSDPFeasible_iff_exists_weightPrimalFeasible G Y).mp hY
    rw [frobInner_stackedDataGram_weightPrimalMatrix]
    have hle : weightPrimalObj x lam ≤
        sSup (weightPrimalObj x '' {lam' | IsWeightPrimalFeasible G lam'}) :=
      le_csSup hLbdd ⟨lam, hlam, rfl⟩
    linarith
  · have hbound : sSup (weightPrimalObj x '' {lam | IsWeightPrimalFeasible G lam}) ≤
        (sSup ((frobInner (stackedDataGram x)) '' {Y | IsFrechetSDPFeasible G Y}) -
          ∑ i : Fin n, ‖x i‖ ^ 2) / 2 := by
      refine csSup_le (hLne.image _) ?_
      rintro _ ⟨lam, hlam, rfl⟩
      have hY : IsFrechetSDPFeasible G (weightPrimalMatrix lam) :=
        (isFrechetSDPFeasible_iff_exists_weightPrimalFeasible G _).mpr ⟨lam, hlam, rfl⟩
      have hle := le_csSup (bddAbove_image_frechetSDP G x) ⟨weightPrimalMatrix lam, hY, rfl⟩
      rw [frobInner_stackedDataGram_weightPrimalMatrix] at hle
      linarith
    linarith

/-- Raw conic dual feasibility for $(\beta, V)$: $V \succeq 0$ and
$\beta^{ij} \ge c_\ell^{ij} + \langle g_\ell^{ij}, V \rangle_F$ for all $i < j$ and $\ell \in G$. -/
def IsRawConicDualFeasible {d n : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (beta : UpperPair n → ℝ)
    (V : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) : Prop :=
  V.PosSemidef ∧
    ∀ (p : UpperPair n) (g : G),
      weightPrimalCost x (p, g) + frobInner (upperPairGroupMatrix p g) V ≤ beta p

theorem isRawConicDualFeasible_def {d n : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsRawConicDualFeasible G x = fun beta V ↦
      V.PosSemidef ∧
        ∀ (p : UpperPair n) (g : G),
          weightPrimalCost x (p, g) + frobInner (upperPairGroupMatrix p g) V ≤ beta p := by rfl

@[simp, grind =]
theorem isRawConicDualFeasible_iff {d n : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (beta : UpperPair n → ℝ)
    (V : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    IsRawConicDualFeasible G x beta V ↔
      V.PosSemidef ∧
        ∀ (p : UpperPair n) (g : G),
          weightPrimalCost x (p, g) + frobInner (upperPairGroupMatrix p g) V ≤ beta p := by rfl

/-- Objective $\beta^\top \mathbf{1} + \mathrm{Tr}(V)$ of the raw conic dual SDP. -/
def rawConicDualObj {d n : ℕ} (beta : UpperPair n → ℝ)
    (V : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) : ℝ :=
  (∑ p : UpperPair n, beta p) + V.trace

theorem rawConicDualObj_def {d n : ℕ} :
    rawConicDualObj (d := d) (n := n) =
      fun beta V ↦ (∑ p : UpperPair n, beta p) + V.trace := by rfl

@[simp, grind =]
theorem rawConicDualObj_apply {d n : ℕ} (beta : UpperPair n → ℝ)
    (V : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    rawConicDualObj beta V = (∑ p : UpperPair n, beta p) + V.trace := by rfl

/-- Sparse-block identity $c_\ell^{ij} + \langle g_\ell^{ij}, V \rangle_F =
\frac{1}{2} \langle x x^\top + 2 V, g_\ell^{ij} \rangle_F$. -/
theorem weightPrimalCost_add_frobInner_eq {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (p : UpperPair n) (g : G)
    (V : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    weightPrimalCost x (p, g) + frobInner (upperPairGroupMatrix p g) V =
      (2 : ℝ)⁻¹ * frobInner (stackedDataGram x + (2 : ℝ) • V) (upperPairGroupMatrix p g) := by
  rw [frobInner_add_left, frobInner_smul_left, frobInner_stackedDataGram_upperPairGroupMatrix,
    frobInner_comm V]
  ring

private noncomputable def rawDualMinBeta {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) (p : UpperPair n) : ℝ :=
  ⨆ g : G, frobInner g.1.1 (blockExtract (stackedDataGram x + (2 : ℝ) • V) p.1.1 p.1.2)

private theorem isRawConicDualFeasible_rawDualMinBeta {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ} (hV : V.PosSemidef) :
    IsRawConicDualFeasible G x (rawDualMinBeta G x V) V := by
  have hVs : V.IsSymm := Matrix.isHermitian_iff_isSymm.mp hV.isHermitian
  have hWs : (stackedDataGram x + (2 : ℝ) • V).IsSymm :=
    (isSymm_stackedDataGram x).add (hVs.smul 2)
  refine ⟨hV, fun p g ↦ ?_⟩
  rw [weightPrimalCost_add_frobInner_eq, frobInner_comm _ (upperPairGroupMatrix p g),
    frobInner_upperPairGroupMatrix_of_isSymm p g hWs]
  have hhalf : (2 : ℝ)⁻¹ * (2 *
        frobInner g.1.1 (blockExtract (stackedDataGram x + (2 : ℝ) • V) p.1.1 p.1.2)) =
      frobInner g.1.1 (blockExtract (stackedDataGram x + (2 : ℝ) • V) p.1.1 p.1.2) := by ring
  rw [hhalf]
  let φ : G → ℝ :=
    fun g' ↦ frobInner g'.1.1 (blockExtract (stackedDataGram x + (2 : ℝ) • V) p.1.1 p.1.2)
  exact le_ciSup (f := φ) (Set.toFinite (Set.range φ)).bddAbove g

private theorem rawConicDualObj_rawDualMinBeta_le {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {beta : UpperPair n → ℝ} {V : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ}
    (hfeas : IsRawConicDualFeasible G x beta V) :
    rawConicDualObj (rawDualMinBeta G x V) V ≤ rawConicDualObj beta V := by
  have hVs : V.IsSymm := Matrix.isHermitian_iff_isSymm.mp hfeas.1.isHermitian
  have hWs : (stackedDataGram x + (2 : ℝ) • V).IsSymm :=
    (isSymm_stackedDataGram x).add (hVs.smul 2)
  rw [rawConicDualObj_apply, rawConicDualObj_apply]
  refine add_le_add_left (Finset.sum_le_sum fun p _ ↦ ?_) _
  refine ciSup_le fun g ↦ ?_
  have hbg := hfeas.2 p g
  rw [weightPrimalCost_add_frobInner_eq, frobInner_comm _ (upperPairGroupMatrix p g),
    frobInner_upperPairGroupMatrix_of_isSymm p g hWs] at hbg
  linarith

private theorem frechetSDPDualObj_eq_const_add_two_rawDualMinBeta {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {V : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ} (hV : V.PosSemidef) :
    frechetSDPDualObj G (stackedDataGram x + (2 : ℝ) • V) =
      (∑ i : Fin n, ‖x i‖ ^ 2) + 2 * rawConicDualObj (rawDualMinBeta G x V) V := by
  have hVs : V.IsSymm := Matrix.isHermitian_iff_isSymm.mp hV.isHermitian
  have hWs : (stackedDataGram x + (2 : ℝ) • V).IsSymm :=
    (isSymm_stackedDataGram x).add (hVs.smul 2)
  rw [frechetSDPDualObj_eq_trace_add_two_sum G hWs, Matrix.trace_add, trace_stackedDataGram,
    Matrix.trace_smul, smul_eq_mul, rawConicDualObj_apply]
  dsimp [rawDualMinBeta]
  ring

/-- Equivalence of the raw conic dual infimum (after restoring the additive constant
$\sum_{i=1}^n \|x_i\|^2$ and factor $2$) with the minimax group-block dual infimum
$\inf_{W \succeq x x^\top} \max_{H \in \mathcal{H}} \langle H, W \rangle_F$. -/
theorem sInf_rawConicDualObj_eq_sInf_frechetSDPDualObj {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin n, ‖x i‖ ^ 2) +
        2 * sInf ((fun q : (UpperPair n → ℝ) × Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ ↦
            rawConicDualObj q.1 q.2) '' {q | IsRawConicDualFeasible G x q.1 q.2}) =
      sInf (frechetSDPDualObj G '' {W | IsFrechetSDPDualFeasible x W}) := by
  let Sraw := (fun q : (UpperPair n → ℝ) × Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ ↦
    rawConicDualObj q.1 q.2) '' {q | IsRawConicDualFeasible G x q.1 q.2}
  let Sdual := frechetSDPDualObj G '' {W | IsFrechetSDPDualFeasible x W}
  have h0psd : (0 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ).PosSemidef :=
    Matrix.PosSemidef.zero
  have hRawNe : Sraw.Nonempty :=
    ⟨rawConicDualObj (rawDualMinBeta G x 0) 0,
      ⟨(rawDualMinBeta G x 0, 0), isRawConicDualFeasible_rawDualMinBeta G x h0psd, rfl⟩⟩
  have hDualNe : Sdual.Nonempty :=
    ⟨frechetSDPDualObj G (stackedDataGram x),
      ⟨stackedDataGram x, isFrechetSDPDualFeasible_stackedDataGram x, rfl⟩⟩
  have hDualBdd : BddBelow Sdual := by
    refine ⟨frobInner (stackedDataGram x) (allOnesBlockId n d), ?_⟩
    rintro _ ⟨W, hW, rfl⟩
    exact frechetSDP_weak_duality_of_mem G (isFrechetSDPFeasible_allOnesBlockId G) hW
  have hRawBdd : BddBelow Sraw := by
    obtain ⟨L, hL⟩ := hDualBdd
    refine ⟨(L - ∑ i : Fin n, ‖x i‖ ^ 2) / 2, ?_⟩
    rintro _ ⟨⟨beta, V⟩, hfeas, rfl⟩
    have hW : IsFrechetSDPDualFeasible x (stackedDataGram x + (2 : ℝ) • V) := by
      rw [isFrechetSDPDualFeasible_iff, add_sub_cancel_left]
      exact hfeas.1.smul (by norm_num : (0 : ℝ) ≤ 2)
    have hWle := hL ⟨stackedDataGram x + (2 : ℝ) • V, hW, rfl⟩
    rw [frechetSDPDualObj_eq_const_add_two_rawDualMinBeta G x hfeas.1] at hWle
    have hmin := rawConicDualObj_rawDualMinBeta_le G x hfeas
    linarith
  apply le_antisymm
  · refine le_csInf hDualNe ?_
    rintro _ ⟨W, hW, rfl⟩
    let V : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ := (2 : ℝ)⁻¹ • (W - stackedDataGram x)
    have hV : V.PosSemidef :=
      ((isFrechetSDPDualFeasible_iff x W).mp hW).smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    have hVW : stackedDataGram x + (2 : ℝ) • V = W := by
      simp [V, smul_smul]
    have hle : sInf Sraw ≤ rawConicDualObj (rawDualMinBeta G x V) V :=
      csInf_le hRawBdd ⟨(rawDualMinBeta G x V, V),
        isRawConicDualFeasible_rawDualMinBeta G x hV, rfl⟩
    have heq := frechetSDPDualObj_eq_const_add_two_rawDualMinBeta G x hV
    rw [hVW] at heq
    linarith
  · have hbound : (sInf Sdual - ∑ i : Fin n, ‖x i‖ ^ 2) / 2 ≤ sInf Sraw := by
      refine le_csInf hRawNe ?_
      rintro _ ⟨⟨beta, V⟩, hfeas, rfl⟩
      have hW : IsFrechetSDPDualFeasible x (stackedDataGram x + (2 : ℝ) • V) := by
        rw [isFrechetSDPDualFeasible_iff, add_sub_cancel_left]
        exact hfeas.1.smul (by norm_num : (0 : ℝ) ≤ 2)
      have hle : sInf Sdual ≤ frechetSDPDualObj G (stackedDataGram x + (2 : ℝ) • V) :=
        csInf_le hDualBdd ⟨stackedDataGram x + (2 : ℝ) • V, hW, rfl⟩
      rw [frechetSDPDualObj_eq_const_add_two_rawDualMinBeta G x hfeas.1] at hle
      have hmin := rawConicDualObj_rawDualMinBeta_le G x hfeas
      linarith
    linarith

section ConicSlaterBridge

private abbrev WeightPrimalSpace (d n : ℕ)
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) : Type :=
  WithLp 2 (EuclideanSpace ℝ (UpperPair n × G) × Matrix.SymmFrobenius (Fin n × Fin d))

private abbrev WeightConstraintSpace (d n : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (UpperPair n) × Matrix.SymmFrobenius (Fin n × Fin d))

private noncomputable def weightConicCone (d n : ℕ)
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Fintype G] :
    ProperCone ℝ (WeightPrimalSpace d n G) :=
  (ProperCone.nonnegOrthant (UpperPair n × G)).prodLp (ProperCone.psdCone (Fin n × Fin d))

private noncomputable def weightConstraintLM (d n : ℕ)
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Fintype G] :
    WeightPrimalSpace d n G →ₗ[ℝ] WeightConstraintSpace d n where
  toFun z := WithLp.toLp 2
    (WithLp.toLp 2 (fun p : UpperPair n ↦ ∑ g : G, z.fst.ofLp (p, g)),
     z.snd - ∑ u : UpperPair n × G, z.fst.ofLp u •
       Matrix.SymmFrobenius.ofIsSymm (upperPairGroupMatrix u.1 u.2)
         (isSymm_upperPairGroupMatrix u.1 u.2))
  map_add' z₁ z₂ := by
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext ?_ ?_
    · ext p
      simp [Finset.sum_add_distrib]
    · change (z₁.snd + z₂.snd) -
          ∑ u : UpperPair n × G, (z₁.fst.ofLp u + z₂.fst.ofLp u) •
            Matrix.SymmFrobenius.ofIsSymm (upperPairGroupMatrix u.1 u.2)
              (isSymm_upperPairGroupMatrix u.1 u.2) =
        (z₁.snd - ∑ u : UpperPair n × G, z₁.fst.ofLp u •
            Matrix.SymmFrobenius.ofIsSymm (upperPairGroupMatrix u.1 u.2)
              (isSymm_upperPairGroupMatrix u.1 u.2)) +
          (z₂.snd - ∑ u : UpperPair n × G, z₂.fst.ofLp u •
            Matrix.SymmFrobenius.ofIsSymm (upperPairGroupMatrix u.1 u.2)
              (isSymm_upperPairGroupMatrix u.1 u.2))
      simp_rw [add_smul, Finset.sum_add_distrib]
      abel
  map_smul' r z := by
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext ?_ ?_
    · ext p
      simp [Finset.mul_sum]
    · change r • z.snd -
          ∑ u : UpperPair n × G, (r * z.fst.ofLp u) •
            Matrix.SymmFrobenius.ofIsSymm (upperPairGroupMatrix u.1 u.2)
              (isSymm_upperPairGroupMatrix u.1 u.2) =
        r • (z.snd - ∑ u : UpperPair n × G, z.fst.ofLp u •
            Matrix.SymmFrobenius.ofIsSymm (upperPairGroupMatrix u.1 u.2)
              (isSymm_upperPairGroupMatrix u.1 u.2))
      simp_rw [mul_smul, ← Finset.smul_sum, smul_sub]

private noncomputable def weightConstraintCLM (d n : ℕ)
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Fintype G] :
    WeightPrimalSpace d n G →L[ℝ] WeightConstraintSpace d n where
  toLinearMap := weightConstraintLM d n G
  cont := LinearMap.continuous_of_finiteDimensional (weightConstraintLM d n G)

private noncomputable def weightConstraintRHS (d n : ℕ) : WeightConstraintSpace d n :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun _ : UpperPair n ↦ (1 : ℝ)),
    Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one)

private noncomputable def weightCostVec {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : WeightPrimalSpace d n G :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun u : UpperPair n × G ↦ -weightPrimalCost x u), 0)

private theorem inner_symmFrobenius_eq_frobInner {ι : Type*} [Fintype ι]
    (A B : Matrix.SymmFrobenius ι) :
    inner ℝ A B = frobInner A.toMatrix B.toMatrix := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, frobInner_apply, A.transpose_toMatrix]

private theorem inner_weightCostVec_eq {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)} [Fintype G]
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (z : WeightPrimalSpace d n G) :
    inner ℝ (weightCostVec (G := G) x) z = -weightPrimalObj x z.fst.ofLp := by
  rw [WithLp.prod_inner_apply]
  dsimp [weightCostVec]
  rw [inner_zero_left, add_zero, PiLp.inner_apply, weightPrimalObj_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  ring

private theorem inner_weightConstraintRHS_eq {d n : ℕ}
    (beta : UpperPair n → ℝ) (V : Matrix.SymmFrobenius (Fin n × Fin d)) :
    inner ℝ (weightConstraintRHS d n) (WithLp.toLp 2 (WithLp.toLp 2 (-beta), -V)) =
      -rawConicDualObj beta V.toMatrix := by
  rw [WithLp.prod_inner_apply]
  dsimp [weightConstraintRHS]
  rw [PiLp.inner_apply, inner_symmFrobenius_eq_frobInner,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_neg, frobInner_neg_right, frobInner_one_left,
    rawConicDualObj_apply]
  simp only [WithLp.ofLp_neg, Pi.neg_apply, RCLike.inner_apply, RCLike.conj_to_real, mul_one,
    Finset.sum_neg_distrib]
  ring

private theorem weightConstraintCLM_adjoint_neg {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Fintype G]
    (beta : UpperPair n → ℝ) (V : Matrix.SymmFrobenius (Fin n × Fin d)) :
    (weightConstraintCLM d n G).adjoint (WithLp.toLp 2 (WithLp.toLp 2 (-beta), -V)) =
      WithLp.toLp 2
        (WithLp.toLp 2 (fun u : UpperPair n × G ↦
          -beta u.1 + frobInner (upperPairGroupMatrix u.1 u.2) V.toMatrix),
         -V) := by
  let y : WeightConstraintSpace d n := WithLp.toLp 2 (WithLp.toLp 2 (-beta), -V)
  let w : WeightPrimalSpace d n G := WithLp.toLp 2
    (WithLp.toLp 2 (fun u : UpperPair n × G ↦
      -beta u.1 + frobInner (upperPairGroupMatrix u.1 u.2) V.toMatrix), -V)
  refine ext_inner_left ℝ fun z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℝ (weightConstraintLM d n G z) y = inner ℝ z w
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  dsimp [weightConstraintLM, y, w]
  rw [PiLp.inner_apply, PiLp.inner_apply, inner_sub_left, sum_inner]
  simp only [WithLp.ofLp_neg, Pi.neg_apply, RCLike.inner_apply, RCLike.conj_to_real,
    inner_smul_left, inner_neg_right, inner_symmFrobenius_eq_frobInner,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm, Finset.sum_neg_distrib, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    mul_comm (z.fst.ofLp _)]
  ring

private theorem mem_primalFeasible_weightConic_iff {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Fintype G]
    (z : WeightPrimalSpace d n G) :
    z ∈ (weightConicCone d n G).primalFeasible (weightConstraintCLM d n G)
        (weightConstraintRHS d n) ↔
      IsWeightPrimalFeasible G z.fst.ofLp ∧ z.snd.toMatrix = weightPrimalMatrix z.fst.ofLp := by
  rw [ProperCone.mem_primalFeasible_iff]
  constructor
  · rintro ⟨hzK, hAz⟩
    have hzK' : (∀ u, 0 ≤ z.fst.ofLp u) ∧ z.snd.toMatrix.PosSemidef := by
      simpa [weightConicCone, ProperCone.mem_prodLp_iff, ProperCone.mem_nonnegOrthant_iff,
        ProperCone.mem_psdCone_iff] using hzK
    have hAz1 : ∀ p : UpperPair n, ∑ g : G, z.fst.ofLp (p, g) = 1 := fun p ↦ by
      have h := congrArg (fun w : WeightConstraintSpace d n ↦ w.fst.ofLp p) hAz
      simpa [weightConstraintCLM, weightConstraintLM, weightConstraintRHS] using h
    have hAz2 : z.snd.toMatrix = weightPrimalMatrix z.fst.ofLp := by
      have h := congrArg (fun w : WeightConstraintSpace d n ↦ w.snd.toMatrix) hAz
      simp only [weightConstraintCLM, ContinuousLinearMap.coe_mk', weightConstraintLM,
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.toLp_snd, map_sub, map_sum, map_smul,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, weightConstraintRHS] at h
      rw [weightPrimalMatrix_def]
      exact sub_eq_iff_eq_add.mp h
    exact ⟨⟨hzK'.1, hAz1, hAz2 ▸ hzK'.2⟩, hAz2⟩
  · rintro ⟨⟨hnn, hsum1, hpsd⟩, hmat⟩
    refine ⟨?_, ?_⟩
    · simp [weightConicCone, ProperCone.mem_prodLp_iff, ProperCone.mem_nonnegOrthant_iff,
        ProperCone.mem_psdCone_iff, hnn, hmat ▸ hpsd]
    · apply (WithLp.equiv 2 _).injective
      refine Prod.ext ?_ ?_
      · ext p
        simp [weightConstraintCLM, weightConstraintLM, weightConstraintRHS, hsum1 p]
      · simp only [WithLp.equiv_apply, weightConstraintCLM, ContinuousLinearMap.coe_mk',
          weightConstraintLM, LinearMap.coe_mk, AddHom.coe_mk, weightConstraintRHS]
        ext a b
        have h' := congrFun (congrFun hmat a) b
        simp only [map_sub, map_sum, map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
          weightPrimalMatrix_def, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
          Matrix.smul_apply] at h' ⊢
        linarith

private theorem hasDualSlater_weightConic {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Fintype G]
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (weightConicCone d n G).HasDualSlater (weightConstraintCLM d n G) (weightCostVec x) := by
  rw [ProperCone.hasDualSlater_iff]
  let beta0 : UpperPair n → ℝ := fun p ↦ 1 + ∑ g : G, |weightPrimalCost x (p, g)|
  let V0 : Matrix.SymmFrobenius (Fin n × Fin d) :=
    Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one
  refine ⟨WithLp.toLp 2 (WithLp.toLp 2 (-beta0), -V0), ?_⟩
  rw [weightConicCone, ProperCone.innerDual_prodLp,
    (ProperCone.isSelfDual_nonnegOrthant (UpperPair n × G)).innerDual_eq,
    ProperCone.innerDual_psdCone, ProperCone.mem_interior_prodLp_iff,
    ProperCone.mem_interior_nonnegOrthant_iff, ProperCone.mem_interior_psdCone_iff]
  rw [weightConstraintCLM_adjoint_neg]
  refine ⟨fun u ↦ ?_, ?_⟩
  · have htr : frobInner (upperPairGroupMatrix u.1 u.2) V0.toMatrix = 0 := by
      rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, frobInner_upperPairGroupMatrix_one]
    have hle : weightPrimalCost x u ≤ ∑ g : G, |weightPrimalCost x (u.1, g)| :=
      (le_abs_self _).trans <|
        Finset.single_le_sum (f := fun g : G ↦ |weightPrimalCost x (u.1, g)|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u.2)
    have hcomp :
        (weightCostVec (G := G) x - WithLp.toLp 2
          (WithLp.toLp 2 (fun u' : UpperPair n × G ↦
            -beta0 u'.1 + frobInner (upperPairGroupMatrix u'.1 u'.2) V0.toMatrix),
           -V0)).fst.ofLp u =
        beta0 u.1 - weightPrimalCost x u := by
      change -weightPrimalCost x u -
          (-beta0 u.1 + frobInner (upperPairGroupMatrix u.1 u.2) V0.toMatrix) =
        beta0 u.1 - weightPrimalCost x u
      rw [htr]
      ring
    rw [hcomp]
    dsimp [beta0]
    linarith
  · have hpos : Matrix.PosDef (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) := Matrix.PosDef.one
    simpa [weightCostVec, V0] using hpos

/-- **Strong duality** for the Fréchet mean semidefinite program (Slater's condition on the conic
dual for every finite $G \le O(d)$). -/
theorem frechetSDP_strong_duality {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    sSup ((frobInner (stackedDataGram x)) '' {Y | IsFrechetSDPFeasible G Y}) =
      sInf (frechetSDPDualObj G '' {W | IsFrechetSDPDualFeasible x W}) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let K := weightConicCone d n G
  let A := weightConstraintCLM d n G
  let b := weightConstraintRHS d n
  let c := weightCostVec (G := G) x
  have hSlater : K.HasDualSlater A c := hasDualSlater_weightConic G x
  have hPne_lam : ({lam : UpperPair n × G → ℝ | IsWeightPrimalFeasible G lam}).Nonempty :=
    weightPrimalFeasible_nonempty (n := n) G
  obtain ⟨lam0, hlam0⟩ := hPne_lam
  let z0 : WeightPrimalSpace d n G :=
    WithLp.toLp 2 (WithLp.toLp 2 lam0,
      Matrix.SymmFrobenius.ofIsSymm (weightPrimalMatrix lam0) (isSymm_weightPrimalMatrix lam0))
  have hz0 : z0 ∈ K.primalFeasible A b := (mem_primalFeasible_weightConic_iff G z0).mpr
    ⟨by simpa [z0] using hlam0, rfl⟩
  obtain ⟨zStar, hzStar_opt, hzStar_eq⟩ :=
    hSlater.exists_isPrimalOptimal_of_primalFeasible_nonempty ⟨z0, hz0⟩
  have hzStar_feas := (ProperCone.isPrimalOptimal_iff.mp hzStar_opt).1
  have hzStar_min := (ProperCone.isPrimalOptimal_iff.mp hzStar_opt).2
  obtain ⟨hlamStar, _⟩ := (mem_primalFeasible_weightConic_iff G zStar).mp hzStar_feas
  have hMax_lam : ∀ lam : UpperPair n × G → ℝ, IsWeightPrimalFeasible G lam →
      weightPrimalObj x lam ≤ weightPrimalObj x zStar.fst.ofLp := by
    intro lam hlam
    let z : WeightPrimalSpace d n G :=
      WithLp.toLp 2 (WithLp.toLp 2 lam,
        Matrix.SymmFrobenius.ofIsSymm (weightPrimalMatrix lam) (isSymm_weightPrimalMatrix lam))
    have hz : z ∈ K.primalFeasible A b := (mem_primalFeasible_weightConic_iff G z).mpr
      ⟨by simpa [z] using hlam, rfl⟩
    have hle := hzStar_min z hz
    rw [inner_weightCostVec_eq, inner_weightCostVec_eq] at hle
    simpa [z] using neg_le_neg_iff.mp hle
  have hSup_lam :
      sSup (weightPrimalObj x '' {lam | IsWeightPrimalFeasible G lam}) =
        weightPrimalObj x zStar.fst.ofLp := by
    apply le_antisymm
    · refine csSup_le (Set.Nonempty.image (weightPrimalObj x) ⟨lam0, hlam0⟩) ?_
      rintro _ ⟨lam, hlam, rfl⟩
      exact hMax_lam lam hlam
    · refine le_csSup ⟨weightPrimalObj x zStar.fst.ofLp, ?_⟩ ⟨zStar.fst.ofLp, hlamStar, rfl⟩
      rintro _ ⟨lam, hlam, rfl⟩
      exact hMax_lam lam hlam
  let Sraw := (fun q : (UpperPair n → ℝ) × Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ ↦
    rawConicDualObj q.1 q.2) '' {q | IsRawConicDualFeasible G x q.1 q.2}
  have h0psd : (0 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ).PosSemidef :=
    Matrix.PosSemidef.zero
  have hRawNe : Sraw.Nonempty :=
    ⟨rawConicDualObj (rawDualMinBeta G x 0) 0,
      ⟨(rawDualMinBeta G x 0, 0), isRawConicDualFeasible_rawDualMinBeta G x h0psd, rfl⟩⟩
  have hRawLb : ∀ v ∈ Sraw, weightPrimalObj x zStar.fst.ofLp ≤ v := by
    rintro _ ⟨⟨beta, V⟩, hfeas, rfl⟩
    let Vs : Matrix.SymmFrobenius (Fin n × Fin d) :=
      Matrix.SymmFrobenius.ofIsSymm V (Matrix.isHermitian_iff_isSymm.mp hfeas.1.isHermitian)
    let y : WeightConstraintSpace d n := WithLp.toLp 2 (WithLp.toLp 2 (-beta), -Vs)
    have hy_dual : y ∈ K.dualFeasible A c := by
      rw [ProperCone.mem_dualFeasible_iff]
      simp only [K, A, c, weightConicCone, ProperCone.innerDual_prodLp,
        (ProperCone.isSelfDual_nonnegOrthant _).innerDual_eq, ProperCone.innerDual_psdCone,
        ProperCone.mem_prodLp_iff, ProperCone.mem_nonnegOrthant_iff, ProperCone.mem_psdCone_iff]
      rw [weightConstraintCLM_adjoint_neg]
      refine ⟨fun u ↦ ?_, ?_⟩
      · have hc :
            (weightCostVec (G := G) x - WithLp.toLp 2
              (WithLp.toLp 2 (fun u' : UpperPair n × G ↦
                -beta u'.1 + frobInner (upperPairGroupMatrix u'.1 u'.2) Vs.toMatrix),
               -Vs)).fst.ofLp u =
            beta u.1 - (weightPrimalCost x u + frobInner (upperPairGroupMatrix u.1 u.2) V) := by
          simp [weightCostVec, Vs]
          ring
        rw [hc]
        exact sub_nonneg.mpr (hfeas.2 u.1 u.2)
      · simpa [weightCostVec, Vs] using hfeas.1
    have hweak := ProperCone.weak_duality_of_mem hzStar_feas hy_dual
    rw [inner_weightCostVec_eq, inner_weightConstraintRHS_eq] at hweak
    exact neg_le_neg_iff.mp hweak
  have hRawBdd : BddBelow Sraw := ⟨weightPrimalObj x zStar.fst.ofLp, hRawLb⟩
  have hRaw_le : sInf Sraw ≤ weightPrimalObj x zStar.fst.ofLp := by
    have hDualLe : K.dualOptVal A b c ≤ (-sInf Sraw : EReal) := by
      rw [ProperCone.dualOptVal_le_iff]
      intro y hy
      rw [ProperCone.mem_dualFeasible_iff] at hy
      have hy' : (c - A.adjoint y) ∈
          (ProperCone.nonnegOrthant (UpperPair n × G)).prodLp
            (ProperCone.psdCone (Fin n × Fin d)) := by
        simpa [K, weightConicCone, ProperCone.innerDual_prodLp,
          (ProperCone.isSelfDual_nonnegOrthant _).innerDual_eq,
          ProperCone.innerDual_psdCone] using hy
      let beta : UpperPair n → ℝ := -y.fst.ofLp
      let V : Matrix.SymmFrobenius (Fin n × Fin d) := -y.snd
      have hy_eq : y = WithLp.toLp 2 (WithLp.toLp 2 (-beta), -V) := by
        apply (WithLp.equiv 2 _).injective
        refine Prod.ext ?_ ?_
        · ext p; simp [beta]
        · simp [V]
      rw [hy_eq, weightConstraintCLM_adjoint_neg] at hy'
      have hfeas : IsRawConicDualFeasible G x beta V.toMatrix := by
        rw [ProperCone.mem_prodLp_iff, ProperCone.mem_nonnegOrthant_iff,
          ProperCone.mem_psdCone_iff] at hy'
        refine ⟨by simpa [c, weightCostVec] using hy'.2, fun p g ↦ ?_⟩
        have hcomp := hy'.1 (p, g)
        have hc :
            (c - WithLp.toLp 2
              (WithLp.toLp 2 (fun u : UpperPair n × G ↦
                -beta u.1 + frobInner (upperPairGroupMatrix u.1 u.2) V.toMatrix),
               -V)).fst.ofLp (p, g) =
            beta p - (weightPrimalCost x (p, g) +
              frobInner (upperPairGroupMatrix p g) V.toMatrix) := by
          simp [c, weightCostVec]
          ring
        rw [hc] at hcomp
        linarith
      have hinf_le : sInf Sraw ≤ rawConicDualObj beta V.toMatrix :=
        csInf_le hRawBdd ⟨(beta, V.toMatrix), hfeas, rfl⟩
      rw [hy_eq, inner_weightConstraintRHS_eq]
      exact EReal.coe_le_coe_iff.mpr (neg_le_neg hinf_le)
    rw [← hzStar_eq, inner_weightCostVec_eq] at hDualLe
    exact neg_le_neg_iff.mp (EReal.coe_le_coe_iff.mp hDualLe)
  have hEq : weightPrimalObj x zStar.fst.ofLp = sInf Sraw :=
    le_antisymm (le_csInf hRawNe hRawLb) hRaw_le
  rw [sSup_frechetSDP_eq_weightPrimal G x, hSup_lam, hEq,
    sInf_rawConicDualObj_eq_sInf_frechetSDPDualObj G x]

/-- Primal attainment for the Fréchet mean SDP for every finite subgroup $G \le O(d)$. -/
theorem exists_frechetSDP_primal_optimal {d n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G]
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ,
      IsFrechetSDPFeasible G Y ∧
        ∀ Y' : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ,
          IsFrechetSDPFeasible G Y' →
            frobInner (stackedDataGram x) Y' ≤ frobInner (stackedDataGram x) Y := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let K := weightConicCone d n G
  let A := weightConstraintCLM d n G
  let b := weightConstraintRHS d n
  let c := weightCostVec (G := G) x
  obtain ⟨lam0, hlam0⟩ := weightPrimalFeasible_nonempty (n := n) G
  let z0 : WeightPrimalSpace d n G :=
    WithLp.toLp 2 (WithLp.toLp 2 lam0,
      Matrix.SymmFrobenius.ofIsSymm (weightPrimalMatrix lam0) (isSymm_weightPrimalMatrix lam0))
  have hz0 : z0 ∈ K.primalFeasible A b := (mem_primalFeasible_weightConic_iff G z0).mpr
    ⟨by simpa [z0] using hlam0, rfl⟩
  obtain ⟨zStar, hzStar_opt, -⟩ :=
    (hasDualSlater_weightConic G x).exists_isPrimalOptimal_of_primalFeasible_nonempty ⟨z0, hz0⟩
  have hzStar_feas := (ProperCone.isPrimalOptimal_iff.mp hzStar_opt).1
  have hzStar_min := (ProperCone.isPrimalOptimal_iff.mp hzStar_opt).2
  obtain ⟨hlamStar, _⟩ := (mem_primalFeasible_weightConic_iff G zStar).mp hzStar_feas
  refine ⟨weightPrimalMatrix zStar.fst.ofLp,
    (isFrechetSDPFeasible_iff_exists_weightPrimalFeasible G _).mpr ⟨_, hlamStar, rfl⟩,
    fun Y' hY' ↦ ?_⟩
  obtain ⟨lam', hlam', rfl⟩ := (isFrechetSDPFeasible_iff_exists_weightPrimalFeasible G Y').mp hY'
  rw [frobInner_stackedDataGram_weightPrimalMatrix, frobInner_stackedDataGram_weightPrimalMatrix]
  let z' : WeightPrimalSpace d n G :=
    WithLp.toLp 2 (WithLp.toLp 2 lam',
      Matrix.SymmFrobenius.ofIsSymm (weightPrimalMatrix lam') (isSymm_weightPrimalMatrix lam'))
  have hz' : z' ∈ K.primalFeasible A b := (mem_primalFeasible_weightConic_iff G z').mpr
    ⟨by simpa [z'] using hlam', rfl⟩
  have hle := hzStar_min z' hz'
  rw [inner_weightCostVec_eq, inner_weightCostVec_eq] at hle
  have hobj : weightPrimalObj x lam' ≤ weightPrimalObj x zStar.fst.ofLp := by
    simpa [z'] using neg_le_neg_iff.mp hle
  linarith

end ConicSlaterBridge

end Papers.arxiv_2610_24191
