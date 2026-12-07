module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Martin and Giuseppe Belgioioso, "Learning to accelerate Krasnosel'skii-Mann fixed-point
iterations with guarantees", arXiv:2601.07665 (v1), https://arxiv.org/abs/2601.07665. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Convex.FenchelRockafellar
public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.MonotoneOperator.SumTheorem
public import PaperLib.Optimization.VariationalAnalysis.MovingSetQVI
public import Papers.arxiv_2601_07665.Splitting

/-!
# Section 4: Best-Approximation Douglas–Rachford Experiments and L2O Architecture

This module formalizes Section 4 (Experiments) of Andrea Martin and Giuseppe Belgioioso,
*Learning to accelerate Krasnosel'skii–Mann fixed-point iterations with guarantees*
(`arXiv:2601.07665v2`, `main.tex:317–391`):

- **Best-approximation projection onto $\mathcal{C}_1 \cap \mathcal{C}_2$**:
  the operator $A_p(x) = \mathrm{N}_{\mathcal{C}_1}(x) + (x - p)$ (`baOperatorA`), its maximal
  monotonicity (`isMaximalMonotone_baOperatorA` and Rockafellar sum-theorem proof
  `isMaximalMonotone_baOperatorA_via_sumTheorem` for Footnote 3 at `main.tex:349`), its explicit
  resolvent $J_{A_p}(u) = \mathrm{proj}_{\mathcal{C}_1}(\frac{1}{2} u + \frac{1}{2} p)$
  (`resolvent_baOperatorA_one`), variational optimality
  (`isMinOn_half_norm_sub_sq_of_zero_mem_baInclusion`), and bidirectional equivalence with
  $\mathrm{proj}_{\mathcal{C}_1 \cap \mathcal{C}_2}(p)$ under constraint qualification
  (`eq_nearestPointProj_inter_of_zero_mem_baInclusion`,
  `zero_mem_baInclusion_of_eq_nearestPointProj_inter`, and
  `mem_zeroSet_baInclusion_iff_eq_nearestPointProj_inter`).
- **Best-approximation Douglas–Rachford (baDR) splitting and L2O augmentation**:
  `baDRX`, `baDRY`, `baDROp`, exact specialization `baDROp_eq_davisYinOp` of Davis–Yin splitting,
  `perturbedBaDRZ`, `perturbedBaDRX`, `perturbedBaDRY`, `baDRUpdateRule` feasibility and causal
  trajectory generation, and convergence to $\mathrm{proj}_{\mathcal{C}_1 \cap \mathcal{C}_2}(p)$
  (`tendsto_perturbedBaDR_nearestPointProj_inter`).
- **Exponentially decayed `tanh`-modulated neural-network perturbation and SAA meta-loss**
  (`main.tex:352–380`):
  `l2oDecaySeq`, `l2oTanhVec`, `norm_l2oTanhVec_le`, `l2oTanhPerturbation`, automatic $\ell_1$
  summability `isSummableSeq_l2oTanhPerturbation`, end-to-end convergence guarantee
  `tendsto_perturbedBaDR_l2oTanhPerturbation`, `saaMetaLoss`, and its exact $1 \dots T$ indexing
  correspondence `saaMetaLoss_eq_paperIndexing` and connection to `residualMetaLoss`
  (`saaMetaLoss_one_one_le_residualMetaLoss`).
- **Concrete Section 4 non-vacuity witness on `EuclideanSpace ℝ (Fin 3)`**:
  ball $\mathcal{C}_1 = \overline{\mathbb{B}}(0, 1/2)$ and hyperplane
  $\mathcal{C}_2 = \{x \mid x_2 = 0\}$ with anchor $p = (1/2, 1/2, 1/2) \in [0.25, 0.75]^3$ and
  nonzero `l2oTanhPerturbation` (`exists_baDR_sphere_plane_l2o_witness`).

## Main declarations

- `baOperatorA`, `isMaximalMonotone_baOperatorA`, `isMaximalMonotone_baOperatorA_via_sumTheorem`
- `subdifferential_erealIndicator_eq_convexNormalCone`, `resolvent_baOperatorA_one`
- `isMinOn_half_norm_sub_sq_of_zero_mem_baInclusion`
- `eq_nearestPointProj_inter_of_zero_mem_baInclusion`,
  `zero_mem_baInclusion_of_eq_nearestPointProj_inter`,
  `mem_zeroSet_baInclusion_iff_eq_nearestPointProj_inter`
- `baDRX`, `baDRY`, `baDROp`, `baDROp_eq_davisYinOp`
- `perturbedBaDRZ`, `perturbedBaDRX`, `perturbedBaDRY`, `baDRUpdateRule`
- `tendsto_perturbedBaDR_nearestPointProj_inter`, `isFeasibleIterationRule_baDRUpdateRule`
- `l2oDecaySeq`, `l2oTanhVec`, `norm_l2oTanhVec_le`, `l2oTanhPerturbation`
- `isSummableSeq_l2oTanhPerturbation`, `tendsto_perturbedBaDR_l2oTanhPerturbation`
- `saaMetaLoss`, `saaMetaLoss_nonneg`, `saaMetaLoss_eq_paperIndexing`,
  `saaMetaLoss_one_one_le_residualMetaLoss`
- `exists_baDR_sphere_plane_l2o_witness`
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2601_07665

/-! ### Best-Approximation Operator Splitting and Footnote 3 (`main.tex:339–351`) -/

section BestApproximationExperiments

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The operator $A_p(x) = \mathrm{N}_{\mathcal{C}_1}(x) + (x - p)$ from Section 4 (`main.tex:349`)
used to formulate best-approximation projection onto $\mathcal{C}_1 \cap \mathcal{C}_2$ as the
monotone inclusion `\label{eq:monotone-inclusion-projecting-intersection}`. -/
def baOperatorA (C₁ : Set H) (p : H) : H → Set H :=
  MonotoneOperator.opAdd (VariationalAnalysis.convexNormalCone C₁)
    (MonotoneOperator.ofFun fun x ↦ x - p)

/-- Definitional formula for `baOperatorA`. -/
theorem baOperatorA_def (C₁ : Set H) (p : H) :
    baOperatorA C₁ p =
      MonotoneOperator.opAdd (VariationalAnalysis.convexNormalCone C₁)
        (MonotoneOperator.ofFun fun x ↦ x - p) := by
  unfold baOperatorA
  rfl

@[simp, grind =]
theorem mem_baOperatorA_iff {C₁ : Set H} {p x w : H} :
    w ∈ baOperatorA C₁ p x ↔ ∃ u ∈ VariationalAnalysis.convexNormalCone C₁ x, u + (x - p) = w := by
  simp [baOperatorA, MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff]

omit [InnerProductSpace ℝ H] in
/-- First shadow evaluation $x = \mathrm{proj}_{\mathcal{C}_2}(z)$ of the best-approximation
Douglas–Rachford algorithm. -/
noncomputable def baDRX (C₂ : Set H) (z : H) : H :=
  Metric.nearestPointProj C₂ z

omit [InnerProductSpace ℝ H] in
/-- Definitional formula for `baDRX`. -/
theorem baDRX_def (C₂ : Set H) (z : H) :
    baDRX C₂ z = Metric.nearestPointProj C₂ z := by
  unfold baDRX
  rfl

omit [InnerProductSpace ℝ H] in
@[simp, grind =]
theorem baDRX_apply (C₂ : Set H) (z : H) :
    baDRX C₂ z = Metric.nearestPointProj C₂ z := by
  unfold baDRX
  rfl

/-- Second shadow evaluation
$y = \mathrm{proj}_{\mathcal{C}_1}(\mathrm{proj}_{\mathcal{C}_2}(z) -
\frac{1}{2} z + \frac{1}{2} p)$
of the best-approximation Douglas–Rachford algorithm. -/
noncomputable def baDRY (C₁ C₂ : Set H) (p z : H) : H :=
  Metric.nearestPointProj C₁ (baDRX C₂ z - (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • p)

/-- Definitional formula for `baDRY`. -/
theorem baDRY_def (C₁ C₂ : Set H) (p z : H) :
    baDRY C₁ C₂ p z =
      Metric.nearestPointProj C₁ (baDRX C₂ z - (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • p) := by
  unfold baDRY
  rfl

@[simp, grind =]
theorem baDRY_apply (C₁ C₂ : Set H) (p z : H) :
    baDRY C₁ C₂ p z =
      Metric.nearestPointProj C₁
        (Metric.nearestPointProj C₂ z - (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • p) := by
  unfold baDRY baDRX
  rfl

/-- Fixed-point operator $T_{\mathrm{baDR}}(z) = z + y - x$ of the best-approximation
Douglas–Rachford algorithm. -/
noncomputable def baDROp (C₁ C₂ : Set H) (p z : H) : H :=
  z + baDRY C₁ C₂ p z - baDRX C₂ z

/-- Definitional formula for `baDROp`. -/
theorem baDROp_def (C₁ C₂ : Set H) (p z : H) :
    baDROp C₁ C₂ p z = z + baDRY C₁ C₂ p z - baDRX C₂ z := by
  unfold baDROp
  rfl

@[simp, grind =]
theorem baDROp_apply (C₁ C₂ : Set H) (p z : H) :
    baDROp C₁ C₂ p z = z + baDRY C₁ C₂ p z - baDRX C₂ z := by
  unfold baDROp
  rfl

/-- **Section 4, Variational Optimality of Solutions to the Monotone Inclusion**: every zero
$x^\star$ of
$A_p + \mathrm{N}_{\mathcal{C}_2}$ globally minimizes $y \mapsto \frac{1}{2}\|y - p\|^2$ over
$y \in \mathcal{C}_1 \cap \mathcal{C}_2$. -/
theorem isMinOn_half_norm_sub_sq_of_zero_mem_baInclusion {C₁ C₂ : Set H} {p xStar : H}
    (hxStar : xStar ∈ MonotoneOperator.zeroSet
      (threeOpSum (baOperatorA C₁ p) (VariationalAnalysis.convexNormalCone C₂) 0)) :
    IsMinOn (fun y : H ↦ (1 / 2 : ℝ) * ‖y - p‖ ^ 2) (C₁ ∩ C₂) xStar := by
  rw [mem_zeroSet_threeOpSum_iff] at hxStar
  obtain ⟨_, huA, u₂, hu₂, hsum⟩ := hxStar
  rw [mem_baOperatorA_iff] at huA
  obtain ⟨u₁, hu₁, rfl⟩ := huA
  rw [VariationalAnalysis.mem_convexNormalCone_iff] at hu₁ hu₂
  have hp_sub : p - xStar = u₁ + u₂ := by
    calc p - xStar = (u₁ + u₂) - (u₁ + (xStar - p) + u₂ + (0 : H → H) xStar) := by
          simp only [Pi.zero_apply]; abel
      _ = u₁ + u₂ := by rw [hsum, sub_zero]
  intro y hy
  change (1 / 2 : ℝ) * ‖xStar - p‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖y - p‖ ^ 2
  have hinner : ⟪p - xStar, y - xStar⟫_ℝ ≤ 0 := by
    rw [hp_sub, inner_add_left]
    exact add_nonpos (hu₁.2 y hy.1) (hu₂.2 y hy.2)
  have hexp : ‖y - p‖ ^ 2 =
      ‖y - xStar‖ ^ 2 - 2 * ⟪p - xStar, y - xStar⟫_ℝ + ‖xStar - p‖ ^ 2 := by
    calc ‖y - p‖ ^ 2 = ‖(y - xStar) - (p - xStar)‖ ^ 2 := by congr 2; abel
      _ = ‖y - xStar‖ ^ 2 - 2 * ⟪y - xStar, p - xStar⟫_ℝ + ‖p - xStar‖ ^ 2 :=
        norm_sub_sq_real _ _
      _ = ‖y - xStar‖ ^ 2 - 2 * ⟪p - xStar, y - xStar⟫_ℝ + ‖xStar - p‖ ^ 2 := by
        rw [real_inner_comm (y - xStar) (p - xStar), norm_sub_rev p xStar]
  nlinarith [sq_nonneg ‖y - xStar‖]

/-- **Indicator subdifferential equals the convex normal cone**: for any set $C \subseteq H$ and
$x \in H$, $\partial \iota_C(x) = \mathrm{N}_C(x)$. -/
theorem subdifferential_erealIndicator_eq_convexNormalCone (C : Set H) (x : H) :
    TauCeti.subdifferential (innerₗ H) (TauCeti.erealIndicator C) x =
      VariationalAnalysis.convexNormalCone C x := by
  ext v
  rw [TauCeti.mem_subdifferential_iff, VariationalAnalysis.mem_convexNormalCone_iff]
  constructor
  · rintro ⟨_, hx_top, hle⟩
    have hxC : x ∈ C := by
      by_contra hnot
      exact hx_top (TauCeti.erealIndicator_of_notMem hnot)
    refine ⟨hxC, fun y hy ↦ ?_⟩
    have h := hle y
    rw [TauCeti.erealIndicator_of_mem hxC, TauCeti.erealIndicator_of_mem hy, zero_add,
      innerₗ_apply_apply, ← EReal.coe_zero, EReal.coe_le_coe_iff, real_inner_comm] at h
    exact h
  · rintro ⟨hxC, hle⟩
    refine ⟨TauCeti.erealIndicator_ne_bot C x, ?_, fun y ↦ ?_⟩
    · rw [TauCeti.erealIndicator_of_mem hxC]
      exact EReal.coe_ne_top 0
    · by_cases hy : y ∈ C
      · rw [TauCeti.erealIndicator_of_mem hxC, TauCeti.erealIndicator_of_mem hy, zero_add,
          innerₗ_apply_apply, ← EReal.coe_zero, EReal.coe_le_coe_iff, real_inner_comm]
        exact hle y hy
      · rw [TauCeti.erealIndicator_of_notMem hy]
        exact le_top

variable [CompleteSpace H]

/-- For any nonempty, closed, convex set $\mathcal{C}_1 \subseteq H$ and anchor $p \in H$, the
operator `baOperatorA C₁ p` is maximally monotone (Section 4, `main.tex:349`). -/
theorem isMaximalMonotone_baOperatorA {C₁ : Set H} (hC₁_ne : C₁.Nonempty)
    (hC₁_closed : IsClosed C₁) (hC₁_conv : Convex ℝ C₁) (p : H) :
    MonotoneOperator.IsMaximalMonotone (baOperatorA C₁ p) := by
  have hmono_aff : MonotoneOperator.IsSetMonotone (MonotoneOperator.ofFun fun x : H ↦ x - p) := by
    intro x y u v hu hv
    rw [MonotoneOperator.mem_ofFun_iff] at hu hv
    subst hu hv
    rw [show (x - p) - (y - p) = x - y by abel, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hmono : MonotoneOperator.IsSetMonotone (baOperatorA C₁ p) :=
    MonotoneOperator.isSetMonotone_opAdd (MonotoneOperator.isSetMonotone_convexNormalCone C₁)
      hmono_aff
  refine hmono.isMaximalMonotone_of_surjective_id_add fun y ↦ ?_
  set m : H := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • p
  set x : H := Metric.nearestPointProj C₁ m
  have hsub_mem : m - x ∈ VariationalAnalysis.convexNormalCone C₁ x :=
    VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hC₁_ne hC₁_closed hC₁_conv m
  have h2_mem : (2 : ℝ) • (m - x) ∈ VariationalAnalysis.convexNormalCone C₁ x :=
    VariationalAnalysis.smul_mem_convexNormalCone zero_le_two hsub_mem
  refine ⟨x, mem_baOperatorA_iff.mpr ⟨(2 : ℝ) • (m - x), h2_mem, ?_⟩⟩
  dsimp only [m]
  module

/-- **Footnote 3 (`main.tex:349`), Rockafellar Subdifferential + Full-Domain Sum Theorem Proof**:
derives maximal monotonicity of `baOperatorA C₁ p` from Rockafellar's subdifferential theorem
(`MonotoneOperator.isMaximalMonotone_subdifferential` on $\iota_{\mathcal{C}_1}$) and Rockafellar's
sum theorem (`MonotoneOperator.IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ_right`, where
$\mathrm{dom}(x \mapsto x - p) = H$ yields
$\mathrm{dom}_{A_1} \cap \mathrm{int}\,\mathrm{dom}_{A_2} \neq \emptyset$). -/
theorem isMaximalMonotone_baOperatorA_via_sumTheorem {C₁ : Set H} (hC₁_ne : C₁.Nonempty)
    (hC₁_closed : IsClosed C₁) (hC₁_conv : Convex ℝ C₁) (p : H) :
    MonotoneOperator.IsMaximalMonotone (baOperatorA C₁ p) := by
  obtain ⟨x₀, hx₀⟩ := hC₁_ne
  have hprop : VariationalAnalysis.IsProperPotential (TauCeti.erealIndicator C₁) :=
    VariationalAnalysis.isProperPotential_iff.mpr
      ⟨fun z ↦ TauCeti.erealIndicator_ne_bot C₁ z,
        ⟨x₀, by rw [TauCeti.erealIndicator_of_mem hx₀]; exact EReal.coe_ne_top 0⟩⟩
  have hconv : Convex ℝ {q : H × ℝ | TauCeti.erealIndicator C₁ q.1 ≤ (q.2 : EReal)} :=
    TauCeti.convex_epigraph_erealIndicator_iff.mpr hC₁_conv
  have hlsc : LowerSemicontinuous (TauCeti.erealIndicator C₁) :=
    TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr hC₁_closed
  have hsub_max :
      MonotoneOperator.IsMaximalMonotone
        (TauCeti.subdifferential (innerₗ H) (TauCeti.erealIndicator C₁)) :=
    MonotoneOperator.isMaximalMonotone_subdifferential hprop hconv hlsc
  have hcone_eq :
      VariationalAnalysis.convexNormalCone C₁ =
        TauCeti.subdifferential (innerₗ H) (TauCeti.erealIndicator C₁) :=
    funext fun x ↦ (subdifferential_erealIndicator_eq_convexNormalCone C₁ x).symm
  have hshift_mono : IsMonotoneOperator (fun x : H ↦ x - p) := by
    intro x y
    rw [show (x - p) - (y - p) = x - y by abel, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hshift_max : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun fun x : H ↦ x - p) :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hshift_mono (by continuity)
  rw [baOperatorA_def, hcone_eq]
  exact hsub_max.opAdd_of_effectiveDomain_eq_univ_right hshift_max
    (MonotoneOperator.effectiveDomain_ofFun fun x : H ↦ x - p)

/-- **Explicit resolvent of $A_p = \mathrm{N}_{\mathcal{C}_1} + (\mathrm{Id} - p)$ at $\gamma = 1$**
(Section 4, `main.tex:349–357`):
$$J_{A_p}(u) = \mathrm{proj}_{\mathcal{C}_1}\!\left(\tfrac{1}{2} u + \tfrac{1}{2} p\right).$$ -/
@[simp, grind =]
theorem resolvent_baOperatorA_one {C₁ : Set H} (hC₁_ne : C₁.Nonempty)
    (hC₁_closed : IsClosed C₁) (hC₁_conv : Convex ℝ C₁) (p u : H) :
    MonotoneOperator.resolvent (baOperatorA C₁ p) 1 u =
      Metric.nearestPointProj C₁ ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • p) := by
  symm
  rw [(isMaximalMonotone_baOperatorA hC₁_ne hC₁_closed hC₁_conv p).eq_resolvent_iff zero_lt_one]
  set m : H := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • p
  set x : H := Metric.nearestPointProj C₁ m
  have hsub_mem : m - x ∈ VariationalAnalysis.convexNormalCone C₁ x :=
    VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hC₁_ne hC₁_closed hC₁_conv m
  have h2_mem : (2 : ℝ) • (m - x) ∈ VariationalAnalysis.convexNormalCone C₁ x :=
    VariationalAnalysis.smul_mem_convexNormalCone zero_le_two hsub_mem
  refine ⟨(2 : ℝ) • (m - x) + (x - p),
    mem_baOperatorA_iff.mpr ⟨(2 : ℝ) • (m - x), h2_mem, rfl⟩, ?_⟩
  dsimp only [m]
  module

/-- **Section 4, Monotone Inclusion to Best-Approximation Projection**: every zero $x^\star$ of
$A_p + \mathrm{N}_{\mathcal{C}_2}$ belongs to $\mathcal{C}_1 \cap \mathcal{C}_2$ and equals the
best-approximation projection $\mathrm{proj}_{\mathcal{C}_1 \cap \mathcal{C}_2}(p)$. -/
theorem eq_nearestPointProj_inter_of_zero_mem_baInclusion {C₁ C₂ : Set H}
    (hC₁_closed : IsClosed C₁) (hC₁_conv : Convex ℝ C₁)
    (hC₂_closed : IsClosed C₂) (hC₂_conv : Convex ℝ C₂)
    {p xStar : H}
    (hxStar : xStar ∈ MonotoneOperator.zeroSet
      (threeOpSum (baOperatorA C₁ p) (VariationalAnalysis.convexNormalCone C₂) 0)) :
    xStar ∈ C₁ ∩ C₂ ∧ xStar = Metric.nearestPointProj (C₁ ∩ C₂) p := by
  rw [mem_zeroSet_threeOpSum_iff] at hxStar
  obtain ⟨_, huA, u₂, hu₂, hsum⟩ := hxStar
  rw [mem_baOperatorA_iff] at huA
  obtain ⟨u₁, hu₁, rfl⟩ := huA
  rw [VariationalAnalysis.mem_convexNormalCone_iff] at hu₁ hu₂
  have hx_inter : xStar ∈ C₁ ∩ C₂ := ⟨hu₁.1, hu₂.1⟩
  have hinter_ne : (C₁ ∩ C₂).Nonempty := ⟨xStar, hx_inter⟩
  have hinter_closed : IsClosed (C₁ ∩ C₂) := hC₁_closed.inter hC₂_closed
  have hinter_conv : Convex ℝ (C₁ ∩ C₂) := hC₁_conv.inter hC₂_conv
  have hp_sub : p - xStar = u₁ + u₂ := by
    calc p - xStar = (u₁ + u₂) - (u₁ + (xStar - p) + u₂ + (0 : H → H) xStar) := by
          simp only [Pi.zero_apply]; abel
      _ = u₁ + u₂ := by rw [hsum, sub_zero]
  have hcone_inter : p - xStar ∈ VariationalAnalysis.convexNormalCone (C₁ ∩ C₂) xStar := by
    rw [VariationalAnalysis.mem_convexNormalCone_iff]
    refine ⟨hx_inter, fun y hy ↦ ?_⟩
    rw [hp_sub, inner_add_left]
    exact add_nonpos (hu₁.2 y hy.1) (hu₂.2 y hy.2)
  have hproj := (VariationalAnalysis.mem_convexNormalCone_iff_proj_eq hinter_ne hinter_closed
    hinter_conv hx_inter).mp hcone_inter
  rw [add_sub_cancel] at hproj
  exact ⟨hx_inter, hproj.symm⟩

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma erealIndicator_inter_eq_add (C₁ C₂ : Set H) :
    TauCeti.erealIndicator (C₁ ∩ C₂) =
      TauCeti.erealIndicator C₁ + TauCeti.erealIndicator C₂ := by
  funext x
  by_cases h₁ : x ∈ C₁ <;> by_cases h₂ : x ∈ C₂ <;> simp [h₁, h₂]

private lemma convexNormalCone_inter_eq_add_of_inter_interior {C₁ C₂ : Set H}
    (hC₁_conv : Convex ℝ C₁) (hC₂_conv : Convex ℝ C₂)
    (hcq : (C₁ ∩ interior C₂).Nonempty) (x : H) :
    VariationalAnalysis.convexNormalCone (C₁ ∩ C₂) x =
      VariationalAnalysis.convexNormalCone C₁ x + VariationalAnalysis.convexNormalCone C₂ x := by
  obtain ⟨x₀, hx₀C₁, hx₀int⟩ := hcq
  have hmem_nhds : C₂ ∈ 𝓝 x₀ := mem_interior_iff_mem_nhds.mp hx₀int
  have hqual : ∃ w₀ : H,
      TauCeti.erealIndicator C₁ w₀ ≠ ⊤ ∧ TauCeti.erealIndicator C₂ w₀ ≠ ⊤ ∧
        ∃ M : ℝ, ∀ᶠ w in 𝓝 w₀, TauCeti.erealIndicator C₂ w ≤ (M : EReal) := by
    refine ⟨x₀, ?_, ?_, 0, ?_⟩
    · rw [TauCeti.erealIndicator_of_mem hx₀C₁]; exact EReal.coe_ne_top 0
    · rw [TauCeti.erealIndicator_of_mem (interior_subset hx₀int)]; exact EReal.coe_ne_top 0
    · filter_upwards [hmem_nhds] with w hw
      rw [TauCeti.erealIndicator_of_mem hw, EReal.coe_zero]
  have hsum := TauCeti.subdifferential_innerₗ_add_eq
    (TauCeti.convex_epigraph_erealIndicator_iff.mpr hC₁_conv)
    (TauCeti.convex_epigraph_erealIndicator_iff.mpr hC₂_conv)
    (TauCeti.erealIndicator_ne_bot C₁) (TauCeti.erealIndicator_ne_bot C₂) hqual x
  rw [← subdifferential_erealIndicator_eq_convexNormalCone, erealIndicator_inter_eq_add, hsum,
    subdifferential_erealIndicator_eq_convexNormalCone,
    subdifferential_erealIndicator_eq_convexNormalCone]

/-- **Section 4, Converse (Best-Approximation Projection to Monotone Inclusion)**: under the
constraint qualification
$\mathrm{int}(\mathcal{C}_1) \cap \mathcal{C}_2 \neq \emptyset$ or
$\mathcal{C}_1 \cap \mathrm{int}(\mathcal{C}_2) \neq \emptyset$, the best-approximation
projection $x^\star = \mathrm{proj}_{\mathcal{C}_1 \cap \mathcal{C}_2}(p)$ solves the monotone
inclusion `0 ∈ baOperatorA C₁ p xStar + N_{C₂}(xStar)`. -/
theorem zero_mem_baInclusion_of_eq_nearestPointProj_inter {C₁ C₂ : Set H}
    (hC₁_closed : IsClosed C₁) (hC₁_conv : Convex ℝ C₁)
    (hC₂_closed : IsClosed C₂) (hC₂_conv : Convex ℝ C₂)
    (hcq : (interior C₁ ∩ C₂).Nonempty ∨ (C₁ ∩ interior C₂).Nonempty)
    {p xStar : H} (hxStar : xStar = Metric.nearestPointProj (C₁ ∩ C₂) p) :
    xStar ∈ MonotoneOperator.zeroSet
      (threeOpSum (baOperatorA C₁ p) (VariationalAnalysis.convexNormalCone C₂) 0) := by
  have hinter_ne : (C₁ ∩ C₂).Nonempty := by
    rcases hcq with ⟨w, hw1, hw2⟩ | ⟨w, hw1, hw2⟩
    · exact ⟨w, interior_subset hw1, hw2⟩
    · exact ⟨w, hw1, interior_subset hw2⟩
  have hinter_closed : IsClosed (C₁ ∩ C₂) := hC₁_closed.inter hC₂_closed
  have hinter_conv : Convex ℝ (C₁ ∩ C₂) := hC₁_conv.inter hC₂_conv
  have hsub : p - xStar ∈ VariationalAnalysis.convexNormalCone (C₁ ∩ C₂) xStar := by
    have h := VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
      hinter_ne hinter_closed hinter_conv p
    rwa [← hxStar] at h
  have hcone_split : p - xStar ∈
      VariationalAnalysis.convexNormalCone C₁ xStar +
        VariationalAnalysis.convexNormalCone C₂ xStar := by
    rcases hcq with hcq1 | hcq2
    · have hcq1' : (C₂ ∩ interior C₁).Nonempty := by
        obtain ⟨w, hw1, hw2⟩ := hcq1
        exact ⟨w, hw2, hw1⟩
      have hsw := convexNormalCone_inter_eq_add_of_inter_interior hC₂_conv hC₁_conv hcq1' xStar
      rw [Set.inter_comm, add_comm] at hsw
      rw [← hsw]
      exact hsub
    · have h := convexNormalCone_inter_eq_add_of_inter_interior hC₁_conv hC₂_conv hcq2 xStar
      rw [← h]
      exact hsub
  obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := hcone_split
  change u₁ + u₂ = p - xStar at hsum
  rw [mem_zeroSet_threeOpSum_iff]
  refine ⟨u₁ + (xStar - p), mem_baOperatorA_iff.mpr ⟨u₁, hu₁, rfl⟩, u₂, hu₂, ?_⟩
  simp only [Pi.zero_apply]
  calc (u₁ + (xStar - p)) + u₂ + 0 = (u₁ + u₂) + (xStar - p) := by abel
    _ = (p - xStar) + (xStar - p) := by rw [hsum]
    _ = 0 := by abel

/-- **Section 4, Exact Bidirectional Reformulation** under constraint qualification:
$x^\star \in \mathrm{zer}(A_p + \mathrm{N}_{\mathcal{C}_2}) \iff
x^\star = \mathrm{proj}_{\mathcal{C}_1 \cap \mathcal{C}_2}(p)$. -/
theorem mem_zeroSet_baInclusion_iff_eq_nearestPointProj_inter {C₁ C₂ : Set H}
    (hC₁_closed : IsClosed C₁) (hC₁_conv : Convex ℝ C₁)
    (hC₂_closed : IsClosed C₂) (hC₂_conv : Convex ℝ C₂)
    (hcq : (interior C₁ ∩ C₂).Nonempty ∨ (C₁ ∩ interior C₂).Nonempty)
    {p xStar : H} :
    xStar ∈ MonotoneOperator.zeroSet
        (threeOpSum (baOperatorA C₁ p) (VariationalAnalysis.convexNormalCone C₂) 0) ↔
      xStar = Metric.nearestPointProj (C₁ ∩ C₂) p :=
  ⟨fun h ↦ (eq_nearestPointProj_inter_of_zero_mem_baInclusion
      hC₁_closed hC₁_conv hC₂_closed hC₂_conv h).2,
   fun h ↦ zero_mem_baInclusion_of_eq_nearestPointProj_inter
      hC₁_closed hC₁_conv hC₂_closed hC₂_conv hcq h⟩

/-- **Section 4, Exact Specialization of Davis–Yin Splitting to Best-Approximation DR**
(`\label{eq:baDR}`, `main.tex:344–361`): for nonempty, closed, convex sets
$\mathcal{C}_1, \mathcal{C}_2 \subseteq H$ and anchor $p \in H$, the Davis–Yin operator
`davisYinOp (baOperatorA C₁ p) (VariationalAnalysis.convexNormalCone C₂) 0 1` coincides with
`baDROp C₁ C₂ p`. -/
theorem baDROp_eq_davisYinOp {C₁ C₂ : Set H} (hC₁_ne : C₁.Nonempty) (hC₁_closed : IsClosed C₁)
    (hC₁_conv : Convex ℝ C₁) (hC₂_ne : C₂.Nonempty) (hC₂_closed : IsClosed C₂)
    (hC₂_conv : Convex ℝ C₂) (p : H) :
    baDROp C₁ C₂ p =
      davisYinOp (baOperatorA C₁ p) (VariationalAnalysis.convexNormalCone C₂) 0 1 := by
  funext z
  rw [baDROp_apply, davisYinOp_apply,
    MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj hC₂_ne hC₂_closed hC₂_conv
      zero_lt_one,
    resolvent_baOperatorA_one hC₁_ne hC₁_closed hC₁_conv, baDRY_apply, baDRX_apply,
    Pi.zero_apply, smul_zero, sub_zero]
  congr 2
  congr 1
  module

omit [CompleteSpace H] in
/-- Governing sequence $z^t$ of the L2O-augmented best-approximation Douglas–Rachford iteration
(`\label{eq:baDR-l2o}` with $v_x^t = 0$, $v_y^t = 0$). -/
noncomputable def perturbedBaDRZ (C₁ C₂ : Set H) (p : H) (v_z : ℕ → H) (z₀ : H) : ℕ → H :=
  perturbedDavisYinZ (baOperatorA C₁ p) (VariationalAnalysis.convexNormalCone C₂) 0 1 0 0 v_z z₀

omit [CompleteSpace H] in
/-- Definitional formula for `perturbedBaDRZ`. -/
theorem perturbedBaDRZ_def (C₁ C₂ : Set H) (p : H) (v_z : ℕ → H) (z₀ : H) :
    perturbedBaDRZ C₁ C₂ p v_z z₀ =
      perturbedDavisYinZ (baOperatorA C₁ p) (VariationalAnalysis.convexNormalCone C₂)
        0 1 0 0 v_z z₀ := by
  unfold perturbedBaDRZ
  rfl

omit [CompleteSpace H] in
/-- First shadow sequence $x^t = \mathrm{proj}_{\mathcal{C}_2}(z^t)$ of `\label{eq:baDR-l2o}`. -/
noncomputable def perturbedBaDRX (C₁ C₂ : Set H) (p : H) (v_z : ℕ → H) (z₀ : H) (t : ℕ) : H :=
  perturbedDavisYinX (baOperatorA C₁ p) (VariationalAnalysis.convexNormalCone C₂) 0 1 0 0 v_z z₀ t

omit [CompleteSpace H] in
/-- Definitional formula for `perturbedBaDRX`. -/
theorem perturbedBaDRX_def (C₁ C₂ : Set H) (p : H) (v_z : ℕ → H) (z₀ : H) (t : ℕ) :
    perturbedBaDRX C₁ C₂ p v_z z₀ t =
      perturbedDavisYinX (baOperatorA C₁ p) (VariationalAnalysis.convexNormalCone C₂)
        0 1 0 0 v_z z₀ t := by
  unfold perturbedBaDRX
  rfl

omit [CompleteSpace H] in
/-- Second shadow sequence
$y^t = \mathrm{proj}_{\mathcal{C}_1}(x^t - \frac{1}{2} z^t + \frac{1}{2} p)$ of
`\label{eq:baDR-l2o}`. -/
noncomputable def perturbedBaDRY (C₁ C₂ : Set H) (p : H) (v_z : ℕ → H) (z₀ : H) (t : ℕ) : H :=
  perturbedDavisYinY (baOperatorA C₁ p) (VariationalAnalysis.convexNormalCone C₂) 0 1 0 0 v_z z₀ t

omit [CompleteSpace H] in
/-- Definitional formula for `perturbedBaDRY`. -/
theorem perturbedBaDRY_def (C₁ C₂ : Set H) (p : H) (v_z : ℕ → H) (z₀ : H) (t : ℕ) :
    perturbedBaDRY C₁ C₂ p v_z z₀ t =
      perturbedDavisYinY (baOperatorA C₁ p) (VariationalAnalysis.convexNormalCone C₂)
        0 1 0 0 v_z z₀ t := by
  unfold perturbedBaDRY
  rfl

omit [CompleteSpace H] in
/-- For a ball $\mathcal{C}_1 = \overline{\mathbb{B}}(0, r)$ ($r > 0$), the Section 4 baDR
projection step $y = \mathrm{proj}_{\mathcal{C}_1}(w)$ evaluates explicitly via radial clamping
(`Optimization.nearestPointProj_closedBall_zero`). -/
theorem baDRY_closedBall_eq {r : ℝ} (hr : 0 < r) (C₂ : Set H) (p z : H) :
    let w := baDRX C₂ z - (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • p
    baDRY (Metric.closedBall 0 r) C₂ p z =
      if ‖w‖ ≤ r then w else (r / ‖w‖) • w := by
  intro w
  rw [baDRY_def]
  exact Optimization.nearestPointProj_closedBall_zero hr w

/-- Explicit projection formula $x^t = \mathrm{proj}_{\mathcal{C}_2}(z^t)$ for
`perturbedBaDRX`. -/
theorem perturbedBaDRX_eq_nearestPointProj {C₁ C₂ : Set H} (hC₂_ne : C₂.Nonempty)
    (hC₂_closed : IsClosed C₂) (hC₂_conv : Convex ℝ C₂) (p : H) (v_z : ℕ → H) (z₀ : H) (t : ℕ) :
    perturbedBaDRX C₁ C₂ p v_z z₀ t =
      Metric.nearestPointProj C₂ (perturbedBaDRZ C₁ C₂ p v_z z₀ t) := by
  rw [perturbedBaDRX_def, perturbedDavisYinX_apply,
    MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj hC₂_ne hC₂_closed hC₂_conv
      zero_lt_one,
    Pi.zero_apply, add_zero, perturbedBaDRZ_def]

/-- Explicit projection formula
$y^t = \mathrm{proj}_{\mathcal{C}_1}(x^t - \frac{1}{2} z^t + \frac{1}{2} p)$ for
`perturbedBaDRY`. -/
theorem perturbedBaDRY_eq_nearestPointProj {C₁ C₂ : Set H} (hC₁_ne : C₁.Nonempty)
    (hC₁_closed : IsClosed C₁) (hC₁_conv : Convex ℝ C₁) (p : H) (v_z : ℕ → H) (z₀ : H) (t : ℕ) :
    perturbedBaDRY C₁ C₂ p v_z z₀ t =
      Metric.nearestPointProj C₁
        (perturbedBaDRX C₁ C₂ p v_z z₀ t -
          (1 / 2 : ℝ) • perturbedBaDRZ C₁ C₂ p v_z z₀ t + (1 / 2 : ℝ) • p) := by
  rw [perturbedBaDRY_def, perturbedDavisYinY_apply,
    resolvent_baOperatorA_one hC₁_ne hC₁_closed hC₁_conv]
  simp only [Pi.zero_apply, smul_zero, sub_zero, add_zero]
  congr 1
  rw [perturbedBaDRX_def, perturbedBaDRZ_def]
  module

/-- **Section 4, Convergence of L2O-Perturbed Best-Approximation Douglas–Rachford**: in a
finite-dimensional real
inner product space $H$, for nonempty, closed, convex sets
$\mathcal{C}_1, \mathcal{C}_2 \subseteq H$ and anchor $p \in H$ such that the monotone inclusion
`\label{eq:monotone-inclusion-projecting-intersection}` admits a solution, and for any summable
perturbation $\bm{v}_z \in \ell_1$ and initial state $z^0 \in H$, the governing sequence converges
to a unique fixed point and both shadow sequences converge to
$\mathrm{proj}_{\mathcal{C}_1 \cap \mathcal{C}_2}(p)$. -/
theorem tendsto_perturbedBaDR_nearestPointProj_inter [FiniteDimensional ℝ H]
    {C₁ C₂ : Set H} (hC₁_ne : C₁.Nonempty) (hC₁_closed : IsClosed C₁) (hC₁_conv : Convex ℝ C₁)
    (hC₂_ne : C₂.Nonempty) (hC₂_closed : IsClosed C₂) (hC₂_conv : Convex ℝ C₂)
    {p : H}
    (hzer : (MonotoneOperator.zeroSet
      (threeOpSum (baOperatorA C₁ p) (VariationalAnalysis.convexNormalCone C₂) 0)).Nonempty)
    {v_z : ℕ → H} (hv_z : IsSummableSeq v_z) (z₀ : H) :
    Tendsto (perturbedBaDRX C₁ C₂ p v_z z₀) atTop
        (𝓝 (Metric.nearestPointProj (C₁ ∩ C₂) p)) ∧
      Tendsto (perturbedBaDRY C₁ C₂ p v_z z₀) atTop
        (𝓝 (Metric.nearestPointProj (C₁ ∩ C₂) p)) := by
  have hA : MonotoneOperator.IsMaximalMonotone (baOperatorA C₁ p) :=
    isMaximalMonotone_baOperatorA hC₁_ne hC₁_closed hC₁_conv p
  have hB : MonotoneOperator.IsMaximalMonotone (VariationalAnalysis.convexNormalCone C₂) :=
    MonotoneOperator.isMaximalMonotone_convexNormalCone hC₂_ne hC₂_closed hC₂_conv
  have hC0 : IsCocoercive 1 (0 : H → H) := fun _ _ ↦ by simp
  have hγ1 : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) (2 * 1) := ⟨zero_lt_one, by norm_num⟩
  obtain ⟨zStar, ⟨-, hxStar_zero, -, hx_lim, hy_lim⟩, -⟩ :=
    davis_yin_plus_v_convergence hA hB zero_lt_one hC0 hzer hγ1
      isSummableSeq_zero isSummableSeq_zero hv_z z₀
  have hxStar_eq :
      MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone C₂) 1 zStar =
        Metric.nearestPointProj (C₁ ∩ C₂) p :=
    (eq_nearestPointProj_inter_of_zero_mem_baInclusion hC₁_closed hC₁_conv hC₂_closed hC₂_conv
      hxStar_zero).2
  rw [hxStar_eq] at hx_lim hy_lim
  exact ⟨hx_lim, hy_lim⟩

omit [CompleteSpace H] in
/-- Dynamic `UpdateRule` representation of the perturbed best-approximation DR iteration
`\label{eq:baDR-l2o}` with residual perturbation `v_z : H → ℕ → H` (`main.tex:363–374`). -/
noncomputable def baDRUpdateRule (C₁ C₂ : Set H) (v_z : H → ℕ → H) : UpdateRule H H :=
  fun p _ z t ↦ baDROp C₁ C₂ p (z t) + v_z p t

omit [CompleteSpace H] in
/-- Definitional formula for `baDRUpdateRule`. -/
theorem baDRUpdateRule_def (C₁ C₂ : Set H) (v_z : H → ℕ → H) (p : H)
    (T : H → H) (z : ℕ → H) (t : ℕ) :
    baDRUpdateRule C₁ C₂ v_z p T z t = baDROp C₁ C₂ p (z t) + v_z p t := by
  unfold baDRUpdateRule
  rfl

omit [CompleteSpace H] in
/-- `baDRUpdateRule` is a causal update rule. -/
theorem isCausalUpdateRule_baDRUpdateRule (C₁ C₂ : Set H) (v_z : H → ℕ → H) :
    IsCausalUpdateRule (baDRUpdateRule C₁ C₂ v_z) := by
  rw [isCausalUpdateRule_def]
  intro p T z₁ z₂ t hagree
  simp only [baDRUpdateRule_def, hagree t (le_refl t)]

/-- Trajectory generated by `baDRUpdateRule` coincides with `perturbedBaDRZ`. -/
theorem generatesTrajectory_baDRUpdateRule {C₁ C₂ : Set H}
    (hC₁_ne : C₁.Nonempty) (hC₁_closed : IsClosed C₁) (hC₁_conv : Convex ℝ C₁)
    (hC₂_ne : C₂.Nonempty) (hC₂_closed : IsClosed C₂) (hC₂_conv : Convex ℝ C₂)
    (v_z : H → ℕ → H) (p z₀ : H) :
    GeneratesTrajectory (baDRUpdateRule C₁ C₂ v_z) p (baDROp C₁ C₂) z₀
      (perturbedBaDRZ C₁ C₂ p (v_z p) z₀) := by
  rw [generatesTrajectory_iff]
  refine ⟨by rw [perturbedBaDRZ_def, perturbedDavisYinZ_zero], fun t ↦ ?_⟩
  rw [baDRUpdateRule_def, perturbedBaDRZ_def, perturbedDavisYinZ_succ_eq_davisYinOp_add,
    baDROp_eq_davisYinOp hC₁_ne hC₁_closed hC₁_conv hC₂_ne hC₂_closed hC₂_conv,
    perturbedDavisYinCompactV_def]
  simp only [perturbedDavisYinX_apply, Pi.zero_apply, add_zero, smul_zero, sub_zero, sub_self]

/-- Feasibility of `baDRUpdateRule` for `\label{eq:optimal-iteration-design-problem}` over all
anchors $p$ where the best-approximation inclusion admits a solution and $\bm{v}_z(p) \in \ell_1$.
-/
theorem isFeasibleIterationRule_baDRUpdateRule [FiniteDimensional ℝ H]
    {C₁ C₂ : Set H} (hC₁_ne : C₁.Nonempty) (hC₁_closed : IsClosed C₁) (hC₁_conv : Convex ℝ C₁)
    (hC₂_ne : C₂.Nonempty) (hC₂_closed : IsClosed C₂) (hC₂_conv : Convex ℝ C₂)
    {ΘSet : Set H}
    (hzer : ∀ p ∈ ΘSet, (MonotoneOperator.zeroSet
      (threeOpSum (baOperatorA C₁ p) (VariationalAnalysis.convexNormalCone C₂) 0)).Nonempty)
    {v_z : H → ℕ → H} (hv_z : ∀ p ∈ ΘSet, IsSummableSeq (v_z p)) :
    IsFeasibleIterationRule ΘSet (baDROp C₁ C₂) (baDRUpdateRule C₁ C₂ v_z) := by
  have hC : IsCausalUpdateRule (baDRUpdateRule C₁ C₂ v_z) :=
    isCausalUpdateRule_baDRUpdateRule C₁ C₂ v_z
  have hA : ∀ p, MonotoneOperator.IsMaximalMonotone (baOperatorA C₁ p) :=
    isMaximalMonotone_baOperatorA hC₁_ne hC₁_closed hC₁_conv
  have hB : MonotoneOperator.IsMaximalMonotone (VariationalAnalysis.convexNormalCone C₂) :=
    MonotoneOperator.isMaximalMonotone_convexNormalCone hC₂_ne hC₂_closed hC₂_conv
  have hC0 : IsCocoercive 1 (0 : H → H) := fun _ _ ↦ by simp
  have hγ1 : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) (2 * 1) := ⟨zero_lt_one, by norm_num⟩
  rw [isFeasibleIterationRule_iff, isAsymptoticallyRegularRule_iff_seq, isConvergentRule_iff]
  refine ⟨⟨hC, fun p hp z₀ z hz ↦ ?_⟩, ⟨hC, fun p hp z₀ z hz ↦ ?_⟩⟩
  · have huniq : z = perturbedBaDRZ C₁ C₂ p (v_z p) z₀ :=
      hC.unique_trajectory hz (generatesTrajectory_baDRUpdateRule
        hC₁_ne hC₁_closed hC₁_conv hC₂_ne hC₂_closed hC₂_conv v_z p z₀)
    rw [huniq, perturbedBaDRZ_def]
    exact (existsUnique_mem_and_tendsto_toWeakSpace_perturbedDavisYinZ
      (hA p) hB zero_lt_one hC0 (hzer p hp) hγ1
      isSummableSeq_zero isSummableSeq_zero (hv_z p hp) z₀).1
  · have huniq : z = perturbedBaDRZ C₁ C₂ p (v_z p) z₀ :=
      hC.unique_trajectory hz (generatesTrajectory_baDRUpdateRule
        hC₁_ne hC₁_closed hC₁_conv hC₂_ne hC₂_closed hC₂_conv v_z p z₀)
    obtain ⟨zStar, ⟨hzStar_mem, -, hzStar_lim, -, -⟩, -⟩ :=
      davis_yin_plus_v_convergence (hA p) hB zero_lt_one hC0 (hzer p hp) hγ1
        isSummableSeq_zero isSummableSeq_zero (hv_z p hp) z₀
    rw [huniq, perturbedBaDRZ_def]
    rw [← baDROp_eq_davisYinOp hC₁_ne hC₁_closed hC₁_conv hC₂_ne hC₂_closed hC₂_conv p]
      at hzStar_mem
    exact isConvergentToFixSeq_of_tendsto hzStar_mem hzStar_lim

end BestApproximationExperiments

/-! ### Section 4: Exponentially Decayed `tanh` Perturbation Architecture and SAA Meta-Loss -/

section L2OTanhAndMetaLoss

/-- The scalar exponential decay envelope $\varphi_m \rho^t$ from the L2O perturbation architecture
$v_z^t = (\varphi_m \rho^t) \tanh(\delta^t)$ in Section 4 (`main.tex:375`). -/
def l2oDecaySeq (φ_m ρ : ℝ) (t : ℕ) : ℝ :=
  φ_m * ρ ^ t

/-- Definitional formula for `l2oDecaySeq`. -/
theorem l2oDecaySeq_def (φ_m ρ : ℝ) (t : ℕ) :
    l2oDecaySeq φ_m ρ t = φ_m * ρ ^ t := by
  unfold l2oDecaySeq
  rfl

@[simp, grind =]
theorem l2oDecaySeq_apply (φ_m ρ : ℝ) (t : ℕ) :
    l2oDecaySeq φ_m ρ t = φ_m * ρ ^ t := by
  unfold l2oDecaySeq
  rfl

/-- Componentwise hyperbolic tangent activation $\tanh(\delta) \in \mathbb{R}^\iota$ on
`EuclideanSpace ℝ ι` (Section 4, `main.tex:375`). -/
noncomputable def l2oTanhVec {ι : Type*} (δ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i : ι ↦ Real.tanh (δ.ofLp i))

/-- Definitional formula for `l2oTanhVec`. -/
theorem l2oTanhVec_def {ι : Type*} (δ : EuclideanSpace ℝ ι) :
    l2oTanhVec δ = WithLp.toLp 2 (fun i : ι ↦ Real.tanh (δ.ofLp i)) := by
  unfold l2oTanhVec
  rfl

@[simp, grind =]
theorem l2oTanhVec_ofLp {ι : Type*} (δ : EuclideanSpace ℝ ι) (i : ι) :
    (l2oTanhVec δ).ofLp i = Real.tanh (δ.ofLp i) := by
  unfold l2oTanhVec
  rfl

/-- Uniform Euclidean norm bound $\|\tanh(\delta)\|_2 \le \sqrt{|\iota|}$ on
`EuclideanSpace ℝ ι` (`[Fintype ι]`), reflecting $|\tanh(s)| \le 1$. -/
theorem norm_l2oTanhVec_le {ι : Type*} [Fintype ι] (δ : EuclideanSpace ℝ ι) :
    ‖l2oTanhVec δ‖ ≤ Real.sqrt (Fintype.card ι) := by
  have hsq : ‖l2oTanhVec δ‖ ^ 2 ≤ (Fintype.card ι : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : ι, ‖(l2oTanhVec δ).ofLp i‖ ^ 2
        ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [l2oTanhVec_ofLp, Real.norm_eq_abs, sq_abs, sq_le_one_iff_abs_le_one]
          exact (abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).le
      _ = (Fintype.card ι : ℝ) := by simp
  exact Real.le_sqrt_of_sq_le hsq

/-- The L2O exponentially decayed `tanh`-modulated perturbation sequence
$v_z^t = (\varphi_m \rho^t) \tanh(\delta^t)$ from Section 4 (`main.tex:375`), where
$\delta^t = \mathrm{NN}_\varphi(z^{t:0}, \varphi_\delta)$ is the neural network output at
step $t$. -/
noncomputable def l2oTanhPerturbation {ι : Type*} (φ_m ρ : ℝ)
    (δ : ℕ → EuclideanSpace ℝ ι) (t : ℕ) : EuclideanSpace ℝ ι :=
  l2oDecaySeq φ_m ρ t • l2oTanhVec (δ t)

/-- Definitional formula for `l2oTanhPerturbation`. -/
theorem l2oTanhPerturbation_def {ι : Type*} (φ_m ρ : ℝ)
    (δ : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    l2oTanhPerturbation φ_m ρ δ t = l2oDecaySeq φ_m ρ t • l2oTanhVec (δ t) := by
  unfold l2oTanhPerturbation
  rfl

@[simp, grind =]
theorem l2oTanhPerturbation_apply {ι : Type*} (φ_m ρ : ℝ)
    (δ : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    l2oTanhPerturbation φ_m ρ δ t = (φ_m * ρ ^ t) • l2oTanhVec (δ t) := by
  unfold l2oTanhPerturbation l2oDecaySeq
  rfl

/-- **Automatic $\ell_1$ summability of the L2O `tanh`-modulated perturbation** (Section 4,
`main.tex:375`): for any magnitude $\varphi_m \in \mathbb{R}$, decay factor $\rho \in [0, 1)$, and
arbitrary neural-network output sequence $\delta : \mathbb{N} \to \mathbb{R}^\iota$, the
perturbation sequence `l2oTanhPerturbation φ_m ρ δ` belongs to $\ell_1$ with
$\|\bm{v}_z\|_1 \le \frac{|\varphi_m| \sqrt{|\iota|}}{1 - \rho}$. -/
theorem isSummableSeq_l2oTanhPerturbation {ι : Type*} [Fintype ι] (φ_m : ℝ) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (δ : ℕ → EuclideanSpace ℝ ι) :
    IsSummableSeq (l2oTanhPerturbation φ_m ρ δ) ∧
      l1SeqNorm (l2oTanhPerturbation φ_m ρ δ) ≤
        (|φ_m| * Real.sqrt (Fintype.card ι)) / (1 - ρ) := by
  set M : ℝ := |φ_m| * Real.sqrt (Fintype.card ι)
  have hbd : ∀ t : ℕ, ‖l2oTanhPerturbation φ_m ρ δ t‖ ≤ M * ρ ^ t := fun t ↦ by
    rw [l2oTanhPerturbation_apply, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg hρ0 t)]
    calc (|φ_m| * ρ ^ t) * ‖l2oTanhVec (δ t)‖
        ≤ (|φ_m| * ρ ^ t) * Real.sqrt (Fintype.card ι) :=
          mul_le_mul_of_nonneg_left (norm_l2oTanhVec_le (δ t)) (by positivity)
      _ = M * ρ ^ t := by ring
  have hgeom : Summable (fun t : ℕ ↦ M * ρ ^ t) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left M
  have hv_sum : IsSummableSeq (l2oTanhPerturbation φ_m ρ δ) :=
    IsSummableSeq.of_norm_le hgeom hbd
  have htsum : (∑' t : ℕ, M * ρ ^ t) = M / (1 - ρ) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]
  have hl1 : l1SeqNorm (l2oTanhPerturbation φ_m ρ δ) ≤ M / (1 - ρ) := by
    rw [← htsum]
    exact l1SeqNorm_le_tsum_of_norm_le hgeom hbd
  exact ⟨hv_sum, hl1⟩

/-- **End-to-End Convergence Guarantee for L2O-Augmented Best-Approximation DR**
(`\label{eq:baDR-l2o}`, Section 4, `main.tex:364–375`): for any nonempty, closed, convex sets
$\mathcal{C}_1, \mathcal{C}_2 \subseteq \mathbb{R}^\iota$ and anchor $p \in \mathbb{R}^\iota$ for
which `\label{eq:monotone-inclusion-projecting-intersection}` admits a solution, any magnitude
$\varphi_m \in \mathbb{R}$, any decay factor $\rho \in (0, 1)$, any neural-network output
sequence $\delta : \mathbb{N} \to \mathbb{R}^\iota$, and any initial state
$z^0 \in \mathbb{R}^\iota$, both shadow sequences $x^t$ and $y^t$ of `\label{eq:baDR-l2o}` with
$v_z^t = (\varphi_m \rho^t) \tanh(\delta^t)$ converge to
$\mathrm{proj}_{\mathcal{C}_1 \cap \mathcal{C}_2}(p)$. -/
theorem tendsto_perturbedBaDR_l2oTanhPerturbation {ι : Type*} [Fintype ι]
    {C₁ C₂ : Set (EuclideanSpace ℝ ι)} (hC₁_ne : C₁.Nonempty) (hC₁_closed : IsClosed C₁)
    (hC₁_conv : Convex ℝ C₁) (hC₂_ne : C₂.Nonempty) (hC₂_closed : IsClosed C₂)
    (hC₂_conv : Convex ℝ C₂) {p : EuclideanSpace ℝ ι}
    (hzer : (MonotoneOperator.zeroSet
      (threeOpSum (baOperatorA C₁ p) (VariationalAnalysis.convexNormalCone C₂) 0)).Nonempty)
    (φ_m : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (δ : ℕ → EuclideanSpace ℝ ι) (z₀ : EuclideanSpace ℝ ι) :
    Tendsto (perturbedBaDRX C₁ C₂ p (l2oTanhPerturbation φ_m ρ δ) z₀) atTop
        (𝓝 (Metric.nearestPointProj (C₁ ∩ C₂) p)) ∧
      Tendsto (perturbedBaDRY C₁ C₂ p (l2oTanhPerturbation φ_m ρ δ) z₀) atTop
        (𝓝 (Metric.nearestPointProj (C₁ ∩ C₂) p)) :=
  tendsto_perturbedBaDR_nearestPointProj_inter hC₁_ne hC₁_closed hC₁_conv hC₂_ne hC₂_closed hC₂_conv
    hzer (isSummableSeq_l2oTanhPerturbation φ_m hρ.1.le hρ.2 δ).1 z₀

/-- The discounted sample-average approximation (SAA) meta-loss:
$$\mathcal{L}_{M, K}(\varphi) =
\frac{1}{M} \sum_{i=1}^M \sum_{t=0}^K \alpha^{K-t}
\left\|x_\varphi^{t+1}(\theta_i, x_i^0) - x_\varphi^t(\theta_i, x_i^0)\right\|$$
over $M$ sampled problem instances, horizon $K \in \mathbb{N}$, and discount factor
$\alpha \in (0, 1]$. -/
noncomputable def saaMetaLoss {E : Type*} [NormedAddCommGroup E] (M K : ℕ) (γ : ℝ)
    (x : Fin M → ℕ → E) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ t ∈ Finset.range (K + 1), γ ^ (K - t) * ‖x i (t + 1) - x i t‖

/-- Definitional formula for `saaMetaLoss`. -/
theorem saaMetaLoss_def {E : Type*} [NormedAddCommGroup E] (M K : ℕ) (γ : ℝ)
    (x : Fin M → ℕ → E) :
    saaMetaLoss M K γ x =
      (M : ℝ)⁻¹ *
        ∑ i : Fin M, ∑ t ∈ Finset.range (K + 1), γ ^ (K - t) * ‖x i (t + 1) - x i t‖ := by
  unfold saaMetaLoss
  rfl

/-- For any discount factor $\gamma \ge 0$, the SAA meta-loss `saaMetaLoss M K γ x` is nonnegative.
-/
theorem saaMetaLoss_nonneg {E : Type*} [NormedAddCommGroup E] (M K : ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    (x : Fin M → ℕ → E) :
    0 ≤ saaMetaLoss M K γ x := by
  rw [saaMetaLoss_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (pow_nonneg hγ _) (norm_nonneg _)

/-- Exact equivalence with the paper's $1$-based unroll indexing (`\label{eq:meta-loss-saa}`,
`main.tex:378`): for any $T \ge 1$, the $t \in \{1, \dots, T\}$ sum
$\frac{1}{M} \sum_{i=1}^M \sum_{t=1}^T \alpha^{T-t} \|z^t_i - z^{t-1}_i\|$ equals
`saaMetaLoss M (T - 1) α x`. -/
theorem saaMetaLoss_eq_paperIndexing {E : Type*} [NormedAddCommGroup E]
    {M T : ℕ} (hT : 1 ≤ T) (α : ℝ) (x : Fin M → ℕ → E) :
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        ∑ t ∈ Finset.Icc 1 T, α ^ (T - t) * ‖x i t - x i (t - 1)‖ =
      saaMetaLoss M (T - 1) α x := by
  rw [saaMetaLoss_def, show (T - 1) + 1 = T by omega]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hshift : Finset.Icc 1 T = (Finset.range T).map ⟨(· + 1), Nat.succ_injective⟩ := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨t - 1, by omega, by omega⟩,
      fun ⟨k, hk, hkt⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hshift, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, Nat.add_sub_cancel]
  rw [show T - (k + 1) = (T - 1) - k by omega]

/-- At unit discount factor $\gamma = 1$ on a single instance ($M = 1$) generated by an update rule
$\bm{S}_\theta$, `saaMetaLoss 1 K 1 x` equals the finite-horizon cumulative step residual
$\sum_{t=0}^K \|x^{t+1} - x^t\| \le \mathtt{MetaLoss}(\bm{S}_\theta, T_\theta, \bm{x})$ bounded
above by `residualMetaLoss`. -/
theorem saaMetaLoss_one_one_le_residualMetaLoss {Θ E : Type*} [NormedAddCommGroup E]
    {S : UpdateRule Θ E} {θ : Θ} {T : Θ → E → E} {x₀ : E} (K : ℕ)
    (x : Fin 1 → ℕ → E) (hgen : GeneratesTrajectory S θ T x₀ (x 0))
    (hx : IsSummableSeq (fun t ↦ x 0 t - shiftSeq (x 0) t)) :
    saaMetaLoss 1 K 1 x = ∑ t ∈ Finset.range (K + 1), ‖x 0 (t + 1) - x 0 t‖ ∧
      saaMetaLoss 1 K 1 x ≤ residualMetaLoss S θ T (x 0) := by
  have heq : saaMetaLoss 1 K 1 x = ∑ t ∈ Finset.range (K + 1), ‖x 0 (t + 1) - x 0 t‖ := by
    simp [saaMetaLoss_def]
  refine ⟨heq, ?_⟩
  rw [heq, residualMetaLoss_eq_l1SeqNorm_sub_shiftSeq hgen]
  have hrev : (∑ t ∈ Finset.range (K + 1), ‖x 0 (t + 1) - x 0 t‖) =
      ∑ t ∈ Finset.range (K + 1), ‖x 0 t - shiftSeq (x 0) t‖ :=
    Finset.sum_congr rfl fun t _ ↦ by
      rw [shiftSeq_apply]
      exact norm_sub_rev (x 0 (t + 1)) (x 0 t)
  rw [hrev]
  exact hx.sum_range_norm_le_l1SeqNorm (K + 1)

end L2OTanhAndMetaLoss

/-! ### Concrete Section 4 Non-Vacuity Witness on `ℝ^3` (`main.tex:363`) -/

section Section4Witness

/-- **Concrete Section 4 Witness on `EuclideanSpace ℝ (Fin 3)`**: for the closed ball
$\mathcal{C}_1 = \overline{\mathbb{B}}(0, 1/2)$ and hyperplane
$\mathcal{C}_2 = \{x \in \mathbb{R}^3 \mid x_2 = 0\}$, the constraint qualification
$\mathrm{int}(\mathcal{C}_1) \cap \mathcal{C}_2 \neq \emptyset$ holds ($0$ witnesses it), and
for anchor $p = (1/2, 1/2, 1/2) \in [0.25, 0.75]^3$, $\varphi_m = 1$, $\rho = 1/2$, and nonzero
neural-network perturbation $\delta$, the exact projection
$x^\star = (\frac{\sqrt{2}}{4}, \frac{\sqrt{2}}{4}, 0)$ satisfies $x^\star \neq p$, solves the
monotone inclusion $0 \in A_p(x^\star) + \mathrm{N}_{\mathcal{C}_2}(x^\star)$, has nonzero
initial L2O perturbation $v_z^0 \neq 0$, and both L2O-augmented baDR shadow sequences
`perturbedBaDRX` and `perturbedBaDRY` converge to $x^\star$. -/
theorem exists_baDR_sphere_plane_l2o_witness :
    ∃ (C₁ C₂ : Set (EuclideanSpace ℝ (Fin 3))) (p xStar z₀ : EuclideanSpace ℝ (Fin 3))
      (φ_m ρ : ℝ) (δ : ℕ → EuclideanSpace ℝ (Fin 3)),
      C₁.Nonempty ∧ IsClosed C₁ ∧ Convex ℝ C₁ ∧
      C₂.Nonempty ∧ IsClosed C₂ ∧ Convex ℝ C₂ ∧
      (interior C₁ ∩ C₂).Nonempty ∧
      (∀ i : Fin 3, p.ofLp i ∈ Set.Icc (0.25 : ℝ) 0.75) ∧
      xStar ∈ C₁ ∩ C₂ ∧ xStar ≠ p ∧
      xStar = Metric.nearestPointProj (C₁ ∩ C₂) p ∧
      xStar ∈ MonotoneOperator.zeroSet
        (threeOpSum (baOperatorA C₁ p) (VariationalAnalysis.convexNormalCone C₂) 0) ∧
      ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
      l2oTanhPerturbation φ_m ρ δ 0 ≠ 0 ∧
      Tendsto (perturbedBaDRX C₁ C₂ p (l2oTanhPerturbation φ_m ρ δ) z₀) atTop (𝓝 xStar) ∧
      Tendsto (perturbedBaDRY C₁ C₂ p (l2oTanhPerturbation φ_m ρ δ) z₀) atTop (𝓝 xStar) := by
  let C₁ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 (1 / 2)
  let C₂ : Set (EuclideanSpace ℝ (Fin 3)) := {x : EuclideanSpace ℝ (Fin 3) | x.ofLp 2 = 0}
  let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2]
  let c : ℝ := Real.sqrt 2 / 4
  let xStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![c, c, 0]
  let z₀ : EuclideanSpace ℝ (Fin 3) := 0
  let φ_m : ℝ := 1
  let ρ : ℝ := 1 / 2
  let δ : ℕ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![1, 0, 0]
  have hC₁_ne : C₁.Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  have hC₁_closed : IsClosed C₁ := Metric.isClosed_closedBall
  have hC₁_conv : Convex ℝ C₁ := convex_closedBall 0 (1 / 2)
  have hC₂_ne : C₂.Nonempty := ⟨0, rfl⟩
  have hC₂_closed : IsClosed C₂ :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2) continuous_const
  have hC₂_conv : Convex ℝ C₂ := by
    intro x hx y hy a b _ _ _
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, C₂] at hx hy ⊢
    rw [hx, hy]
    ring
  have hcq : (interior C₁ ∩ C₂).Nonempty := by
    refine ⟨0, ?_, rfl⟩
    rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num)]
    exact Metric.mem_ball_self (by norm_num)
  have hp_box : ∀ i : Fin 3, p.ofLp i ∈ Set.Icc (0.25 : ℝ) 0.75 := fun i ↦ by
    fin_cases i <;> constructor <;> norm_num [p]
  have hc_sq : c ^ 2 = 1 / 8 := by
    dsimp only [c]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hxStar_norm : ‖xStar‖ = 1 / 2 := by
    have hsq : ‖xStar‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [xStar, Real.norm_eq_abs, sq_abs]
      norm_num [hc_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hxStar_mem : xStar ∈ C₁ ∩ C₂ :=
    ⟨by simp [C₁, Metric.mem_closedBall, dist_zero_right, hxStar_norm], rfl⟩
  have hxStar_ne : xStar ≠ p := by
    intro h
    have h2 : xStar.ofLp 2 = p.ofLp 2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) h
    norm_num [xStar, p] at h2
  have hxStar_proj : xStar = Metric.nearestPointProj (C₁ ∩ C₂) p := by
    have hinter_ne : (C₁ ∩ C₂).Nonempty := ⟨0, ⟨Metric.mem_closedBall_self (by norm_num), rfl⟩⟩
    have hinter_closed : IsClosed (C₁ ∩ C₂) := hC₁_closed.inter hC₂_closed
    have hinter_conv : Convex ℝ (C₁ ∩ C₂) := hC₁_conv.inter hC₂_conv
    have hcone : p - xStar ∈ VariationalAnalysis.convexNormalCone (C₁ ∩ C₂) xStar := by
      rw [VariationalAnalysis.mem_convexNormalCone_iff]
      refine ⟨hxStar_mem, fun y ⟨hy₁, hy₂⟩ ↦ ?_⟩
      have hy_sq : y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 ≤ 1 / 4 := by
        have hbn : ‖y‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          have hy_norm : ‖y‖ ≤ 1 / 2 := by
            simpa [C₁, Metric.mem_closedBall, dist_zero_right] using hy₁
          nlinarith [norm_nonneg y]
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] at hbn
        have hy2_zero : y.ofLp 2 = 0 := hy₂
        simp only [Real.norm_eq_abs, sq_abs, hy2_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero] at hbn
        linarith
      have hsum_le : y.ofLp 0 + y.ofLp 1 ≤ 2 * c := by
        have hquad : (y.ofLp 0 + y.ofLp 1) ^ 2 ≤ (2 * c) ^ 2 := by
          nlinarith [sq_nonneg (y.ofLp 0 - y.ofLp 1), hc_sq]
        exact (abs_le_of_sq_le_sq' hquad (by positivity)).2
      have hhalf_c : 0 ≤ 1 / 2 - c := by
        have hsq : c ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith [hc_sq]
        linarith [(abs_le_of_sq_le_sq' hsq (by norm_num)).2]
      have hinner : ⟪p - xStar, y - xStar⟫_ℝ =
          (1 / 2 - c) * (y.ofLp 0 + y.ofLp 1 - 2 * c) := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        have hy2_zero : y.ofLp 2 = 0 := hy₂
        simp only [p, xStar, PiLp.sub_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
          hy2_zero]
        norm_num
        ring
      rw [hinner]
      exact mul_nonpos_of_nonneg_of_nonpos hhalf_c (sub_nonpos.mpr hsum_le)
    have hproj := (VariationalAnalysis.mem_convexNormalCone_iff_proj_eq hinter_ne hinter_closed
      hinter_conv hxStar_mem).mp hcone
    rw [add_sub_cancel] at hproj
    exact hproj.symm
  have hzer_mem : xStar ∈ MonotoneOperator.zeroSet
      (threeOpSum (baOperatorA C₁ p) (VariationalAnalysis.convexNormalCone C₂) 0) :=
    zero_mem_baInclusion_of_eq_nearestPointProj_inter hC₁_closed hC₁_conv hC₂_closed hC₂_conv
      (Or.inl hcq) hxStar_proj
  have hρ : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [ρ], by norm_num [ρ]⟩
  have hv_nz : l2oTanhPerturbation φ_m ρ δ 0 ≠ 0 := by
    intro h0
    have h0' : (l2oTanhPerturbation φ_m ρ δ 0).ofLp 0 = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h0
    simp only [l2oTanhPerturbation_apply, pow_zero, mul_one, PiLp.smul_apply, smul_eq_mul,
      l2oTanhVec_ofLp, φ_m, one_mul, δ, Matrix.cons_val_zero] at h0'
    have hpos : (0 : ℝ) < Real.tanh 1 := by
      have hexp : Real.exp (-1) < Real.exp 1 := Real.exp_strictMono (by norm_num)
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
      exact div_pos (div_pos (sub_pos.mpr hexp) zero_lt_two) (Real.cosh_pos 1)
    linarith
  have hconv := tendsto_perturbedBaDR_l2oTanhPerturbation hC₁_ne hC₁_closed hC₁_conv hC₂_ne
    hC₂_closed hC₂_conv ⟨xStar, hzer_mem⟩ φ_m hρ δ z₀
  rw [← hxStar_proj] at hconv
  exact ⟨C₁, C₂, p, xStar, z₀, φ_m, ρ, δ, hC₁_ne, hC₁_closed, hC₁_conv, hC₂_ne, hC₂_closed,
    hC₂_conv, hcq, hp_box, hxStar_mem, hxStar_ne, hxStar_proj, hzer_mem, hρ, hv_nz,
    hconv.1, hconv.2⟩

end Section4Witness

end Papers.arxiv_2601_07665
