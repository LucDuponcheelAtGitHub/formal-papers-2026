module

/-
Source paper attribution (adapted work):
* Authors: Jayanth Bhargav, Mahsa Ghasemi, Shreyas Sundaram
* Title: A Unified Framework for Joint Sensor Placement and Scheduling for Intrusion Detection
* Source: arXiv:2606.19695 (v1), https://arxiv.org/abs/2606.19695
* Copyright: Copyright © 2026 Jayanth Bhargav, Mahsa Ghasemi, Shreyas Sundaram
* License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
* Disclaimer: Provided without warranties; see CC BY 4.0 Section 5.
* Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
* Non-endorsement: The original authors and licensors do not endorse this adaptation.
-/

public import PaperLib.Optimization.Combinatorial.Submodular
public import PaperLib.Optimization.GameTheory.WeightedMajority
public import PaperLib.Optimization.SubmodularityRatio.AdditiveWeakSubmodularity
public import Papers.arxiv_2606_19695.OrientationScheduling

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projected Scheduling Games, Matrix Perturbation Identities, and Weak Submodularity

This module formalizes Section 4.2 Definitions 2–3 and Lemma 1 (`sensorPlacement.tex:35-94`) and
Appendix C (*Proof of Lemma 1*, `appendix.tex:93-539`) of `arXiv:2606.19695v1`:

1. **Appendix C Identities 1–2 (Projected scheduling games and game-value invariance,
   `appendix.tex:95-361`)**:
   - Orientation restriction `restrictOrientation` ($\alpha|_{\mathcal{S}} :
     (\mathcal{S}' \to \Theta) \to (\mathcal{S} \to \Theta)$) and canonical coordinate splitting
     `equivSplitOrientation` for $\mathcal{S} \subseteq \mathcal{S}'$.
   - Per-sensor projected matrix `perSensorProjectedMatrix` ($\mathbf{A}_q$) and subset projected
     matrix `projectedPayoffMatrix` ($\mathbf{A}^{\mathcal{S}} = \sum_{q \in \mathcal{S}}
     \mathbf{A}_q \in \mathbb{R}^{|\Theta|^{|\mathcal{S}'|} \times |J|}$).
   - **Identity 1 (`appendix.tex:198-241`)**:
     `projectedPayoffMatrix_eq_defenderPayoffMatrix_restrict`, strategy projection
     `projectStrategy` ($\pi_{\mathcal{S}}$), uniform strategy lift `liftStrategy`
     ($\mathrm{Lift}_{\mathcal{S}}$), and right-inverse law `projectStrategy_liftStrategy`
     ($\pi_{\mathcal{S}}(\mathrm{Lift}_{\mathcal{S}}(\bar{x})) = \bar{x}$).
   - **Identity 2 (`appendix.tex:243-287`)**:
     `expectedGamePayoff_projectedPayoffMatrix_eq`, `expectedGamePayoff_liftStrategy_eq`, and
     `matrixGameValue_projectedPayoffMatrix_eq_schedulingGameValue`
     ($v(\mathbf{A}^{\mathcal{S}}) = v(\mathcal{S})$), together with relabeling invariance
     `schedulingGameValue_eq_of_subGameMatrix_equiv`.
   - Concrete $2$-sensor $2$-orientation projection example (`appendix.tex:289-361`):
     `projectedPayoffMatrix_fin2_singleton_zero`.
2. **Appendix C Identities 3–4 (Monotonicity and $\ell_\infty$ perturbation of game values,
   `appendix.tex:364-403, 480-485`)**:
   - **Identity 3 (`appendix.tex:364-403`)**: `matrixGameValue_mono`
     ($\mathbf{M} \le \mathbf{M}' \implies v(\mathbf{M}) \le v(\mathbf{M}')$).
   - **Identity 4 (`appendix.tex:480-485`)**: `matrixGameValue_le_add_of_entrywise_le` and
     `abs_matrixGameValue_sub_le_of_entrywise_le`
     ($|v(\mathbf{M}) - v(\mathbf{M}')| \le \|\mathbf{M} - \mathbf{M}'\|_\infty$).
3. **Section 4.2 Definitions 2–3, Equations `(11)`–`(13)`, Lemma 1 & Appendix C
   (`sensorPlacement.tex:35-94`, `appendix.tex:405-539`)**:
   - Definition 2 (`IsMonotoneSetFn`), Definition 3 (`IsAdditiveWeakSubmodular`,
     `weakSubmodularityConst`, `boundedWeakSubmodularityConst`, `sdiffWeakSubmodularityConst`),
     per-sensor maximum contribution $\xi(s_q)$ (Equation `(12)`,
     `sensorMaxContribution`), and top-$B$ sum bound `topBSensorContributionSumBound`
     (Equation `(13)`).
   - **Lemma 1 (`sensorPlacement.tex:76-94`, Appendix C
     `appendix.tex:407-539`)**: `schedulingGameValue_empty`, `schedulingGameValue_nonneg`,
     `schedulingGameValue_mono`, `schedulingGameValue_superadditive`,
     `schedulingGameValue_sub_le_sum_sdiff`,
     `marginalReturn_schedulingGameValue_sub_le_sdiff`,
     `marginalReturn_schedulingGameValue_insert_sub_le`,
     `marginalReturn_schedulingGameValue_sub_le`,
     `isAdditiveWeakSubmodular_schedulingGameValue`,
     `boundedWeakSubmodularityConst_schedulingGameValue_le`,
     `boundedWeakSubmodularityConst_schedulingGameValue_le_topB`, and
     `sdiffWeakSubmodularityConst_schedulingGameValue_le_topB`.
-/

public section

namespace Papers.arxiv_2606_19695

/-! ### Appendix C: Projected scheduling games and Identities 1–4 -/

section ProjectedGames

variable {Q Θ J : Type*}

/-- Restriction of a joint pure orientation $i' : \mathcal{S}' \to \Theta$ to a sensor subset
$\mathcal{S} \subseteq \mathcal{S}'$ (`appendix.tex:188`, denoted $\pi_{\mathcal{S}}(i')$). -/
@[expose] def restrictOrientation {S S' : Finset Q} (h : S ⊆ S') (i' : S' → Θ) : S → Θ :=
  fun q ↦ i' ⟨q.1, h q.2⟩

/-- Definitional formula for `restrictOrientation`. -/
theorem restrictOrientation_apply {S S' : Finset Q} (h : S ⊆ S') (i' : S' → Θ) (q : S) :
    restrictOrientation h i' q = i' ⟨q.1, h q.2⟩ :=
  rfl

variable [DecidableEq Q]

/-- Canonical equivalence splitting a joint orientation $i' : \mathcal{S}' \to \Theta$ into its
restriction to $\mathcal{S} \subseteq \mathcal{S}'$ and its restriction to
$\mathcal{S}' \setminus \mathcal{S}$ (`appendix.tex:207-224`). -/
@[expose] def equivSplitOrientation {S S' : Finset Q} (h : S ⊆ S') :
    (S' → Θ) ≃ (S → Θ) × (↥(S' \ S) → Θ) where
  toFun i' := (restrictOrientation h i', fun q ↦ i' ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩)
  invFun p q :=
    if hq : q.1 ∈ S then
      p.1 ⟨q.1, hq⟩
    else
      p.2 ⟨q.1, Finset.mem_sdiff.mpr ⟨q.2, hq⟩⟩
  left_inv i' := by
    ext q
    dsimp [restrictOrientation]
    split_ifs <;> rfl
  right_inv := by
    rintro ⟨i₁, i₂⟩
    ext q
    · simp [restrictOrientation, q.2]
    · simp [(Finset.mem_sdiff.mp q.2).2]

@[simp, grind =]
theorem fst_equivSplitOrientation {S S' : Finset Q} (h : S ⊆ S') (i' : S' → Θ) :
    (equivSplitOrientation h i').1 = restrictOrientation h i' :=
  rfl

@[simp, grind =]
theorem restrictOrientation_equivSplitOrientation_symm {S S' : Finset Q} (h : S ⊆ S')
    (i : S → Θ) (r : ↥(S' \ S) → Θ) :
    restrictOrientation h ((equivSplitOrientation h).symm (i, r)) = i :=
  congr_arg Prod.fst ((equivSplitOrientation h).apply_symm_apply (i, r))

/-- **Per-sensor projected game matrix $\mathbf{A}^q \in \mathbb{R}^{|\Theta|^{|\mathcal{S}'|}
\times |J|}$ (`appendix.tex:161-175`)**: for an ambient sensor set $\mathcal{S}'$, sensor $q$,
joint orientation $i' : \mathcal{S}' \to \Theta$, and path $j \in J$,
$\mathbf{A}^q_{i' j} = A^q_{i'(q), j}$ when $q \in \mathcal{S}'$ (and $0$ otherwise). -/
@[expose] noncomputable def perSensorProjectedMatrix
    (M : SensingModel Q Θ J) {S' : Finset Q} (q : Q) (i' : S' → Θ) (j : J) : ℝ :=
  if hq : q ∈ S' then subGameMatrix M q (i' ⟨q, hq⟩) j else 0

/-- Definitional formula for `perSensorProjectedMatrix`. -/
theorem perSensorProjectedMatrix_def
    (M : SensingModel Q Θ J) {S' : Finset Q} (q : Q) (i' : S' → Θ) (j : J) :
    perSensorProjectedMatrix M q i' j =
      if hq : q ∈ S' then subGameMatrix M q (i' ⟨q, hq⟩) j else 0 :=
  rfl

/-- When $q \in \mathcal{S}'$, `perSensorProjectedMatrix` evaluates to
$A^q_{i'(q), j}$ (`appendix.tex:170-175`). -/
theorem perSensorProjectedMatrix_of_mem
    (M : SensingModel Q Θ J) {S' : Finset Q} {q : Q} (hq : q ∈ S') (i' : S' → Θ) (j : J) :
    perSensorProjectedMatrix M q i' j = subGameMatrix M q (i' ⟨q, hq⟩) j := by
  simp only [perSensorProjectedMatrix_def M, hq, ↓reduceDIte]

/-- Every entry of `perSensorProjectedMatrix` is nonnegative. -/
theorem perSensorProjectedMatrix_nonneg
    (M : SensingModel Q Θ J) {S' : Finset Q} (q : Q) (i' : S' → Θ) (j : J) :
    0 ≤ perSensorProjectedMatrix M q i' j := by
  rw [perSensorProjectedMatrix_def]
  split_ifs with hq
  · exact subGameMatrix_nonneg M q (i' ⟨q, hq⟩) j
  · exact le_rfl

/-- **Projected game matrix $\mathbf{A}^{\mathcal{S}} = \sum_{q \in \mathcal{S}} \mathbf{A}^q
\in \mathbb{R}^{|\Theta|^{|\mathcal{S}'|} \times |J|}$ (`appendix.tex:176-182`)**: the payoff
matrix of sensor subset $\mathcal{S}$ lifted to the joint orientation space of $\mathcal{S}'$. -/
@[expose] noncomputable def projectedPayoffMatrix
    (M : SensingModel Q Θ J) (S S' : Finset Q) (i' : S' → Θ) (j : J) : ℝ :=
  ∑ q ∈ S, perSensorProjectedMatrix M q i' j

/-- Definitional formula for `projectedPayoffMatrix`. -/
theorem projectedPayoffMatrix_def
    (M : SensingModel Q Θ J) (S S' : Finset Q) (i' : S' → Θ) (j : J) :
    projectedPayoffMatrix M S S' i' j = ∑ q ∈ S, perSensorProjectedMatrix M q i' j :=
  rfl

/-- **Identity 1, part (a) (`appendix.tex:198-221`)**: for any
$\mathcal{S} \subseteq \mathcal{S}'$, joint orientation $i' : \mathcal{S}' \to \Theta$, and path
$j \in J$, the projected payoff entry $\mathbf{A}^{\mathcal{S}}_{i' j}$ depends only on the
restricted orientation $i'|_{\mathcal{S}}$ and equals
$A^{\mathcal{S}}_{i'|_{\mathcal{S}}, j}$. -/
theorem projectedPayoffMatrix_eq_defenderPayoffMatrix_restrict
    (M : SensingModel Q Θ J) {S S' : Finset Q} (h : S ⊆ S') (i' : S' → Θ) (j : J) :
    projectedPayoffMatrix M S S' i' j =
      defenderPayoffMatrix M S (restrictOrientation h i') j := by
  rw [projectedPayoffMatrix_def, defenderPayoffMatrix_eq_sum_subGameMatrix, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [perSensorProjectedMatrix_of_mem M (h q.2), restrictOrientation_apply]

/-- On the full ambient sensor set $\mathcal{S}' = \mathcal{S}$, the projected matrix
$\mathbf{A}^{\mathcal{S}'}$ coincides identically with $A^{\mathcal{S}'}$ (`appendix.tex:157`). -/
@[simp, grind =]
theorem projectedPayoffMatrix_self
    (M : SensingModel Q Θ J) (S : Finset Q) (i : S → Θ) (j : J) :
    projectedPayoffMatrix M S S i j = defenderPayoffMatrix M S i j :=
  projectedPayoffMatrix_eq_defenderPayoffMatrix_restrict M Finset.Subset.rfl i j

/-- **Concrete $2$-sensor $2$-orientation projection example (`appendix.tex:289-361`)**:
for $Q = \mathrm{Fin}\ 2$, $\Theta = \mathrm{Fin}\ 2$, and $\mathcal{S} = \{0\} \subseteq
\mathcal{S}' = \{0, 1\}$, the projected matrix $\mathbf{A}^{\{0\}}$ evaluates at every joint
orientation $i' : \mathcal{S}' \to \mathrm{Fin}\ 2$ and path $j \in J$ to $A^0_{i'(0), j}$
(duplicating each row of $A^0$ across sensor $1$'s two orientations). -/
theorem projectedPayoffMatrix_fin2_singleton_zero
    (M : SensingModel (Fin 2) (Fin 2) J)
    (i' : ↥(Finset.univ : Finset (Fin 2)) → Fin 2) (j : J) :
    projectedPayoffMatrix M {0} Finset.univ i' j =
      subGameMatrix M 0 (i' ⟨0, Finset.mem_univ 0⟩) j := by
  rw [projectedPayoffMatrix_def, Finset.sum_singleton,
    perSensorProjectedMatrix_of_mem M (Finset.mem_univ 0)]

variable [Fintype Θ]

/-- **Identity 1, part (b): Strategy projection $\pi_{\mathcal{S}} : \Delta(\mathcal{S}' \to \Theta)
\to \Delta(\mathcal{S} \to \Theta)$ (`appendix.tex:183-194`)**:
$(\pi_{\mathcal{S}}(x))_i = \sum_{r : \mathcal{S}' \setminus \mathcal{S} \to \Theta}
x_{\mathrm{split}^{-1}(i, r)} = \sum_{i' : i'|_{\mathcal{S}} = i} x_{i'}$. -/
@[expose] noncomputable def projectStrategy {S S' : Finset Q} (h : S ⊆ S')
    (x : Convexity.StdSimplex ℝ (S' → Θ)) : Convexity.StdSimplex ℝ (S → Θ) :=
  mkStdSimplex
    (fun i ↦ ∑ r : ↥(S' \ S) → Θ, x.weights ((equivSplitOrientation h).symm (i, r)))
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ x.weights_nonneg _)
    (by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (equivSplitOrientation h).symm _ _ (fun _ ↦ rfl)).trans
        x.total_of_fintype)

/-- Coordinate formula for `projectStrategy`. -/
@[simp, grind =]
theorem weights_projectStrategy_apply {S S' : Finset Q} (h : S ⊆ S')
    (x : Convexity.StdSimplex ℝ (S' → Θ)) (i : S → Θ) :
    (projectStrategy h x).weights i =
      ∑ r : ↥(S' \ S) → Θ, x.weights ((equivSplitOrientation h).symm (i, r)) :=
  rfl

/-- **Fiber summation formula for `projectStrategy` (`appendix.tex:190-221`)**: for any function
$g : (\mathcal{S} \to \Theta) \to \mathbb{R}$,
$$\sum_{i' : \mathcal{S}' \to \Theta} x_{i'} \, g(i'|_{\mathcal{S}}) =
  \sum_{i : \mathcal{S} \to \Theta} (\pi_{\mathcal{S}}(x))_i \, g(i).$$ -/
theorem sum_weights_mul_restrict_eq_projectStrategy {S S' : Finset Q} (h : S ⊆ S')
    (x : Convexity.StdSimplex ℝ (S' → Θ)) (g : (S → Θ) → ℝ) :
    ∑ i' : S' → Θ, x.weights i' * g (restrictOrientation h i') =
      ∑ i : S → Θ, (projectStrategy h x).weights i * g i := by
  have hbij := (Fintype.sum_equiv (equivSplitOrientation h).symm
    (fun p : (S → Θ) × (↥(S' \ S) → Θ) ↦
      x.weights ((equivSplitOrientation h).symm p) *
        g (restrictOrientation h ((equivSplitOrientation h).symm p)))
    (fun i' : S' → Θ ↦ x.weights i' * g (restrictOrientation h i'))
    (fun _ ↦ rfl)).symm
  rw [hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [restrictOrientation_equivSplitOrientation_symm, weights_projectStrategy_apply,
    Finset.sum_mul]

/-- **Identity 1, part (c): Uniform strategy lift $\mathrm{Lift}_{\mathcal{S}} :
\Delta(\mathcal{S} \to \Theta) \to \Delta(\mathcal{S}' \to \Theta)$ (`appendix.tex:224-241`)**:
embeds a mixed strategy $\bar{x} \in \Delta(\mathcal{S} \to \Theta)$ into
$\Delta(\mathcal{S}' \to \Theta)$ by distributing weight uniformly across the
$|\Theta|^{|\mathcal{S}' \setminus \mathcal{S}|}$ completions on
$\mathcal{S}' \setminus \mathcal{S}$. -/
@[expose] noncomputable def liftStrategy [Nonempty Θ] {S S' : Finset Q} (h : S ⊆ S')
    (xbar : Convexity.StdSimplex ℝ (S → Θ)) : Convexity.StdSimplex ℝ (S' → Θ) :=
  mkStdSimplex
    (fun i' ↦ xbar.weights (restrictOrientation h i') /
      (Fintype.card (↥(S' \ S) → Θ) : ℝ))
    (fun _ ↦ div_nonneg (xbar.weights_nonneg _) (Nat.cast_nonneg _))
    (by
      have hcard_ne : (Fintype.card (↥(S' \ S) → Θ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hbij := (Fintype.sum_equiv (equivSplitOrientation h).symm
        (fun p : (S → Θ) × (↥(S' \ S) → Θ) ↦
          xbar.weights (restrictOrientation h ((equivSplitOrientation h).symm p)) /
            (Fintype.card (↥(S' \ S) → Θ) : ℝ))
        (fun i' : S' → Θ ↦
          xbar.weights (restrictOrientation h i') /
            (Fintype.card (↥(S' \ S) → Θ) : ℝ))
        (fun _ ↦ rfl)).symm
      rw [hbij, Fintype.sum_prod_type]
      simp_rw [restrictOrientation_equivSplitOrientation_symm, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_div_cancel₀ _ hcard_ne]
      exact xbar.total_of_fintype)

/-- Coordinate formula for `liftStrategy`. -/
@[simp, grind =]
theorem weights_liftStrategy_apply [Nonempty Θ] {S S' : Finset Q} (h : S ⊆ S')
    (xbar : Convexity.StdSimplex ℝ (S → Θ)) (i' : S' → Θ) :
    (liftStrategy h xbar).weights i' =
      xbar.weights (restrictOrientation h i') / (Fintype.card (↥(S' \ S) → Θ) : ℝ) :=
  rfl

/-- **Identity 1, part (d) (`appendix.tex:234-241`)**: projecting the lifted strategy recovers the
original mixed strategy:
$$\pi_{\mathcal{S}}(\mathrm{Lift}_{\mathcal{S}}(\bar{x})) = \bar{x}.$$ -/
@[simp, grind =]
theorem projectStrategy_liftStrategy [Nonempty Θ] {S S' : Finset Q} (h : S ⊆ S')
    (xbar : Convexity.StdSimplex ℝ (S → Θ)) :
    projectStrategy h (liftStrategy h xbar) = xbar := by
  ext i
  have hcard_ne : (Fintype.card (↥(S' \ S) → Θ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [weights_projectStrategy_apply]
  simp_rw [weights_liftStrategy_apply, restrictOrientation_equivSplitOrientation_symm,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard_ne]

variable [Fintype J]

/-- **Identity 2, part (a) (`appendix.tex:243-266`)**: for any $\mathcal{S} \subseteq \mathcal{S}'$,
$x \in \Delta(\mathcal{S}' \to \Theta)$, and $y \in \Delta(J)$,
$$x^\top \mathbf{A}^{\mathcal{S}} y = (\pi_{\mathcal{S}}(x))^\top A^{\mathcal{S}} y.$$ -/
theorem expectedGamePayoff_projectedPayoffMatrix_eq
    (M : SensingModel Q Θ J) {S S' : Finset Q} (h : S ⊆ S')
    (x : Convexity.StdSimplex ℝ (S' → Θ)) (y : Convexity.StdSimplex ℝ J) :
    expectedGamePayoff (projectedPayoffMatrix M S S') x y =
      expectedGamePayoff (defenderPayoffMatrix M S) (projectStrategy h x) y := by
  rw [expectedGamePayoff_def, expectedGamePayoff_def]
  simp_rw [projectedPayoffMatrix_eq_defenderPayoffMatrix_restrict M h, mul_assoc, ← Finset.mul_sum]
  exact sum_weights_mul_restrict_eq_projectStrategy h x
    (fun i ↦ ∑ j : J, defenderPayoffMatrix M S i j * y.weights j)

/-- **Identity 2, part (b) (`appendix.tex:267-274`)**: for any $\mathcal{S} \subseteq \mathcal{S}'$,
$\bar{x} \in \Delta(\mathcal{S} \to \Theta)$, and $y \in \Delta(J)$,
$$(\mathrm{Lift}_{\mathcal{S}}(\bar{x}))^\top \mathbf{A}^{\mathcal{S}} y =
  \bar{x}^\top A^{\mathcal{S}} y.$$ -/
theorem expectedGamePayoff_liftStrategy_eq [Nonempty Θ]
    (M : SensingModel Q Θ J) {S S' : Finset Q} (h : S ⊆ S')
    (xbar : Convexity.StdSimplex ℝ (S → Θ)) (y : Convexity.StdSimplex ℝ J) :
    expectedGamePayoff (projectedPayoffMatrix M S S') (liftStrategy h xbar) y =
      expectedGamePayoff (defenderPayoffMatrix M S) xbar y := by
  rw [expectedGamePayoff_projectedPayoffMatrix_eq M h, projectStrategy_liftStrategy]

/-- **Identity 2, part (c) (`appendix.tex:275-287`)**: for any
$\mathcal{S} \subseteq \mathcal{S}'$, the zero-sum Nash equilibrium value of the projected game
matrix $\mathbf{A}^{\mathcal{S}} \in \mathbb{R}^{|\Theta|^{|\mathcal{S}'|} \times |J|}$ equals the
scheduling game value $v(\mathcal{S})$ of the original game matrix
$A^{\mathcal{S}} \in \mathbb{R}^{|\Theta|^{|\mathcal{S}|} \times |J|}$:
$$v(\mathbf{A}^{\mathcal{S}}) = v(\mathcal{S}).$$ -/
theorem matrixGameValue_projectedPayoffMatrix_eq_schedulingGameValue
    [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) {S S' : Finset Q} (h : S ⊆ S') :
    matrixGameValue (projectedPayoffMatrix M S S') = schedulingGameValue M S := by
  obtain ⟨xStar, yStar, hNE_proj, hval_proj⟩ :=
    exists_isZeroSumNashEquilibrium_and_value (projectedPayoffMatrix M S S')
  obtain ⟨xbarStar, ybarStar, hNE_orig, hval_orig⟩ :=
    exists_isZeroSumNashEquilibrium_and_value (defenderPayoffMatrix M S)
  rw [schedulingGameValue_def]
  refine le_antisymm ?_ ?_
  · have h1 : matrixGameValue (projectedPayoffMatrix M S S') ≤
        expectedGamePayoff (projectedPayoffMatrix M S S') xStar ybarStar := by
      rw [hval_proj]
      exact hNE_proj.2 ybarStar
    have h2 : expectedGamePayoff (projectedPayoffMatrix M S S') xStar ybarStar ≤
        matrixGameValue (defenderPayoffMatrix M S) := by
      rw [expectedGamePayoff_projectedPayoffMatrix_eq M h, hval_orig]
      exact hNE_orig.1 (projectStrategy h xStar)
    exact h1.trans h2
  · have h1 : matrixGameValue (defenderPayoffMatrix M S) ≤
        expectedGamePayoff (defenderPayoffMatrix M S) xbarStar yStar := by
      rw [hval_orig]
      exact hNE_orig.2 yStar
    have h2 : expectedGamePayoff (defenderPayoffMatrix M S) xbarStar yStar ≤
        matrixGameValue (projectedPayoffMatrix M S S') := by
      rw [← expectedGamePayoff_liftStrategy_eq M h, hval_proj]
      exact hNE_proj.1 (liftStrategy h xbarStar)
    exact h1.trans h2

/-- **Relabeling invariance of `schedulingGameValue`**: if two sensor placements
$\mathcal{S}_1, \mathcal{S}_2 \subseteq \mathcal{Q}$ admit a bijection
$e : \mathcal{S}_1 \simeq \mathcal{S}_2$ preserving per-sensor sub-game matrices
($A^{e(q)} = A^q$ for all $q \in \mathcal{S}_1$), then they induce the same scheduling game value
$v(\mathcal{S}_1) = v(\mathcal{S}_2)$. -/
theorem schedulingGameValue_eq_of_subGameMatrix_equiv [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) {S₁ S₂ : Finset Q} (e : S₁ ≃ S₂)
    (he : ∀ q : S₁, subGameMatrix M (e q).1 = subGameMatrix M q.1) :
    schedulingGameValue M S₁ = schedulingGameValue M S₂ := by
  let φ : (S₁ → Θ) ≃ (S₂ → Θ) := Equiv.arrowCongr e (Equiv.refl Θ)
  have hA : ∀ (i : S₁ → Θ) (j : J),
      defenderPayoffMatrix M S₂ (φ i) j = defenderPayoffMatrix M S₁ i j := by
    intro i j
    rw [defenderPayoffMatrix_eq_sum_subGameMatrix, defenderPayoffMatrix_eq_sum_subGameMatrix]
    refine (Fintype.sum_equiv e
      (fun q : S₁ ↦ subGameMatrix M q.1 (i q) j)
      (fun q' : S₂ ↦ subGameMatrix M q'.1 (φ i q') j) fun q ↦ ?_).symm
    have hq : φ i (e q) = i q := by simp [φ]
    rw [hq, he q]
  let push : Convexity.StdSimplex ℝ (S₁ → Θ) → Convexity.StdSimplex ℝ (S₂ → Θ) :=
    fun x ↦ mkStdSimplex (fun i₂ ↦ x.weights (φ.symm i₂))
      (fun _ ↦ x.weights_nonneg _)
      ((Fintype.sum_equiv φ.symm _ _ fun _ ↦ rfl).trans x.total_of_fintype)
  let pull : Convexity.StdSimplex ℝ (S₂ → Θ) → Convexity.StdSimplex ℝ (S₁ → Θ) :=
    fun x ↦ mkStdSimplex (fun i₁ ↦ x.weights (φ i₁))
      (fun _ ↦ x.weights_nonneg _)
      ((Fintype.sum_equiv φ _ _ fun _ ↦ rfl).trans x.total_of_fintype)
  have hpush : ∀ (x : Convexity.StdSimplex ℝ (S₁ → Θ)) (y : Convexity.StdSimplex ℝ J),
      expectedGamePayoff (defenderPayoffMatrix M S₂) (push x) y =
        expectedGamePayoff (defenderPayoffMatrix M S₁) x y := by
    intro x y
    rw [expectedGamePayoff_def, expectedGamePayoff_def]
    refine (Fintype.sum_equiv φ
      (fun i₁ ↦ ∑ j : J, x.weights i₁ * defenderPayoffMatrix M S₁ i₁ j * y.weights j)
      (fun i₂ ↦ ∑ j : J, (push x).weights i₂ * defenderPayoffMatrix M S₂ i₂ j * y.weights j)
      fun i₁ ↦ ?_).symm
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [push, hA i₁ j]
  have hpull : ∀ (x : Convexity.StdSimplex ℝ (S₂ → Θ)) (y : Convexity.StdSimplex ℝ J),
      expectedGamePayoff (defenderPayoffMatrix M S₁) (pull x) y =
        expectedGamePayoff (defenderPayoffMatrix M S₂) x y := by
    intro x y
    rw [expectedGamePayoff_def, expectedGamePayoff_def]
    refine Fintype.sum_equiv φ
      (fun i₁ ↦ ∑ j : J, (pull x).weights i₁ * defenderPayoffMatrix M S₁ i₁ j * y.weights j)
      (fun i₂ ↦ ∑ j : J, x.weights i₂ * defenderPayoffMatrix M S₂ i₂ j * y.weights j)
      fun i₁ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [pull, hA i₁ j]
  obtain ⟨x₁, y₁, hNE₁, hval₁⟩ :=
    exists_isZeroSumNashEquilibrium_and_value (defenderPayoffMatrix M S₁)
  obtain ⟨x₂, y₂, hNE₂, hval₂⟩ :=
    exists_isZeroSumNashEquilibrium_and_value (defenderPayoffMatrix M S₂)
  rw [schedulingGameValue_def, schedulingGameValue_def]
  refine le_antisymm ?_ ?_
  · calc
      matrixGameValue (defenderPayoffMatrix M S₁)
          = expectedGamePayoff (defenderPayoffMatrix M S₁) x₁ y₁ := hval₁
      _ ≤ expectedGamePayoff (defenderPayoffMatrix M S₁) x₁ y₂ := hNE₁.2 y₂
      _ = expectedGamePayoff (defenderPayoffMatrix M S₂) (push x₁) y₂ := (hpush x₁ y₂).symm
      _ ≤ expectedGamePayoff (defenderPayoffMatrix M S₂) x₂ y₂ := hNE₂.1 (push x₁)
      _ = matrixGameValue (defenderPayoffMatrix M S₂) := hval₂.symm
  · calc
      matrixGameValue (defenderPayoffMatrix M S₂)
          = expectedGamePayoff (defenderPayoffMatrix M S₂) x₂ y₂ := hval₂
      _ ≤ expectedGamePayoff (defenderPayoffMatrix M S₂) x₂ y₁ := hNE₂.2 y₁
      _ = expectedGamePayoff (defenderPayoffMatrix M S₁) (pull x₂) y₁ := (hpull x₂ y₁).symm
      _ ≤ expectedGamePayoff (defenderPayoffMatrix M S₁) x₁ y₁ := hNE₁.1 (pull x₂)
      _ = matrixGameValue (defenderPayoffMatrix M S₁) := hval₁.symm

end ProjectedGames

/-! ### Appendix C Identities 3–4: Monotonicity and $\ell_\infty$ perturbation of game values -/

section MatrixValuePerturbation

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Bilinear payoff monotonicity in the game matrix: if $A_{i j} \le A'_{i j}$ for all $i, j$, then
$x^\top A y \le x^\top A' y$ for all mixed strategies $x \in \Delta(I)$ and $y \in \Delta(J)$. -/
theorem expectedGamePayoff_mono {A A' : I → J → ℝ} (h : ∀ i j, A i j ≤ A' i j)
    (x : Convexity.StdSimplex ℝ I) (y : Convexity.StdSimplex ℝ J) :
    expectedGamePayoff A x y ≤ expectedGamePayoff A' x y := by
  rw [expectedGamePayoff_eq_matrixBilinearPayoff_swap,
    expectedGamePayoff_eq_matrixBilinearPayoff_swap]
  exact GameTheory.matrixBilinearPayoff_mono (fun j i ↦ h i j) y x

variable [Nonempty I] [Nonempty J]

/-- **Identity 3 (`appendix.tex:363-404`)**: if $\mathbf{M}_{i j} \le \mathbf{M}'_{i j}$ for all
$i \in I$ and $j \in J$, then the zero-sum matrix game values satisfy
$$v(\mathbf{M}) \le v(\mathbf{M}').$$ -/
theorem matrixGameValue_mono {A A' : I → J → ℝ} (h : ∀ i j, A i j ≤ A' i j) :
    matrixGameValue A ≤ matrixGameValue A' := by
  rw [matrixGameValue_eq_maximinValue_swap, matrixGameValue_eq_maximinValue_swap]
  exact GameTheory.maximinValue_matrixBilinearPayoff_mono (fun j i ↦ h i j)

/-- **Identity 4, one-sided shift bound (`appendix.tex:449-476`)**: if
$\mathbf{M}_{i j} \le \mathbf{M}'_{i j} + c$ for all $i \in I$ and $j \in J$, then
$$v(\mathbf{M}) \le v(\mathbf{M}') + c.$$ -/
theorem matrixGameValue_le_add_of_entrywise_le {A A' : I → J → ℝ} {c : ℝ}
    (h : ∀ i j, A i j ≤ A' i j + c) :
    matrixGameValue A ≤ matrixGameValue A' + c := by
  rw [matrixGameValue_eq_maximinValue_swap, matrixGameValue_eq_maximinValue_swap]
  exact GameTheory.maximinValue_matrixBilinearPayoff_le_add_of_entrywise_le (fun j i ↦ h i j)

/-- **Identity 4 (`appendix.tex:449-485`)**: if $|\mathbf{M}_{i j} - \mathbf{M}'_{i j}| \le c$ for
all $i \in I$ and $j \in J$, then the zero-sum matrix game values satisfy
$$|v(\mathbf{M}) - v(\mathbf{M}')| \le c.$$ -/
theorem abs_matrixGameValue_sub_le_of_entrywise_le {A A' : I → J → ℝ} {c : ℝ}
    (h : ∀ i j, |A i j - A' i j| ≤ c) :
    |matrixGameValue A - matrixGameValue A'| ≤ c := by
  rw [matrixGameValue_eq_maximinValue_swap, matrixGameValue_eq_maximinValue_swap]
  exact GameTheory.abs_maximinValue_matrixBilinearPayoff_sub_le_of_entrywise_le (fun j i ↦ h i j)

end MatrixValuePerturbation

/-! ### Section 4.2 & Appendix C: Weak submodularity and Lemma 1 -/

section WeakSubmodularity

/-- **Monotone set function definition (`sensorPlacement.tex:35-37`)**: a set function
$f : 2^{\mathcal{Q}} \to \mathbb{R}$ is monotone non-decreasing if
$f(\mathcal{S}) \le f(\mathcal{T})$ for all $\mathcal{S} \subseteq \mathcal{T} \subseteq
\mathcal{Q}$. -/
abbrev IsMonotoneSetFn {E : Type*} (f : Finset E → ℝ) : Prop :=
  Optimization.IsMonotoneSetFn f

/-- `IsMonotoneSetFn f` is equivalent to Mathlib's `Monotone f`. -/
theorem isMonotoneSetFn_iff_monotone {E : Type*} (f : Finset E → ℝ) :
    IsMonotoneSetFn f ↔ Monotone f :=
  Optimization.isMonotoneSetFn_iff_monotone f

/-- **Additive weak-submodularity definition (Definition 3, Equation `(11)`,
`sensorPlacement.tex:39-60`)**: a set function $f : 2^{\mathcal{Q}} \to \mathbb{R}$ is additively
$\epsilon$-weakly submodular if for all $\mathcal{S} \subseteq \mathcal{T} \subseteq \mathcal{Q}$
and all $i \in \mathcal{Q} \setminus \mathcal{T}$, the marginal return difference satisfies
$$f(i \mid \mathcal{T}) - f(i \mid \mathcal{S}) \le \epsilon.$$ -/
abbrev IsAdditiveWeakSubmodular {E : Type*} [DecidableEq E] (f : Finset E → ℝ) (ε : ℝ) : Prop :=
  Optimization.IsAdditiveWeakSubmodular f ε

/-- Definitional formula for `IsAdditiveWeakSubmodular`. -/
theorem isAdditiveWeakSubmodular_def {E : Type*} [DecidableEq E]
    (f : Finset E → ℝ) (ε : ℝ) :
    IsAdditiveWeakSubmodular f ε =
      (∀ ⦃S T : Finset E⦄, S ⊆ T → ∀ ⦃i : E⦄, i ∉ T →
        marginalReturn f i T - marginalReturn f i S ≤ ε) :=
  Optimization.isAdditiveWeakSubmodular_def f ε

/-- Cardinality-bounded additive weak submodularity predicate on pairs
$\mathcal{S} \subseteq \mathcal{T}$ with $|\mathcal{T}| \le B$ and $i \notin \mathcal{T}$
(`sensorPlacement.tex:85-94`, Appendix C `appendix.tex:530-538`). -/
abbrev IsBoundedWeakSubmodular {E : Type*} [DecidableEq E]
    (f : Finset E → ℝ) (B : ℕ) (ε : ℝ) : Prop :=
  Optimization.IsBoundedWeakSubmodular f B ε

/-- Finite index set of triples $(\mathcal{S}, \mathcal{T}, i)$ with
$\mathcal{S} \subseteq \mathcal{T}$, $|\mathcal{T}| \le B$, and $i \notin \mathcal{T}$. -/
abbrev weakSubmodularTriples (E : Type*) [Fintype E] [DecidableEq E] (B : ℕ) :
    Finset (Finset E × Finset E × E) :=
  Optimization.boundedWeakSubmodularTriples E B

theorem mem_weakSubmodularTriples_iff {E : Type*} [Fintype E] [DecidableEq E] {B : ℕ}
    {p : Finset E × Finset E × E} :
    p ∈ weakSubmodularTriples E B ↔ p.1 ⊆ p.2.1 ∧ p.2.1.card ≤ B ∧ p.2.2 ∉ p.2.1 :=
  Optimization.mem_boundedWeakSubmodularTriples_iff

/-- **Cardinality-$B$ additive weak-submodularity constant (Definition 3, Equation `(11)`,
`sensorPlacement.tex:52-64, 85-94`, `appendix.tex:530-538`)**:
$$\epsilon_{f, B} = \max_{\mathcal{S} \subseteq \mathcal{T},\, |\mathcal{T}| \le B,\,
i \in \mathcal{Q} \setminus \mathcal{T}} (f(i \mid \mathcal{T}) - f(i \mid \mathcal{S})),$$
defaulting to $0$ when the ground set is empty. -/
noncomputable abbrev boundedWeakSubmodularityConst {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (B : ℕ) : ℝ :=
  Optimization.boundedWeakSubmodularityConst f B

/-- Global weak-submodularity constant $\epsilon_f = \epsilon_{f, |\mathcal{Q}|}$
(Equation `(11)`, `sensorPlacement.tex:52-58`). -/
noncomputable abbrev weakSubmodularityConst {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) : ℝ :=
  Optimization.weakSubmodularityConst f

/-- Every valid triple $(\mathcal{S}, \mathcal{T}, i)$ with $\mathcal{S} \subseteq \mathcal{T}$,
$|\mathcal{T}| \le B$, and $i \notin \mathcal{T}$ is bounded by
`boundedWeakSubmodularityConst f B`. -/
theorem marginalReturn_sub_le_boundedWeakSubmodularityConst
    {E : Type*} [Fintype E] [DecidableEq E] (f : Finset E → ℝ) {B : ℕ}
    {S T : Finset E} (hST : S ⊆ T) (hTB : T.card ≤ B) {i : E} (hi : i ∉ T) :
    marginalReturn f i T - marginalReturn f i S ≤ boundedWeakSubmodularityConst f B :=
  Optimization.marginalReturn_sub_le_boundedWeakSubmodularityConst f hST hTB hi

/-- `boundedWeakSubmodularityConst f B` is always nonnegative on a nonempty ground set $E$. -/
theorem boundedWeakSubmodularityConst_nonneg
    {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E] (f : Finset E → ℝ) (B : ℕ) :
    0 ≤ boundedWeakSubmodularityConst f B :=
  Optimization.boundedWeakSubmodularityConst_nonneg f B

/-- Any upper bound $c \ge 0$ on $f(i \mid \mathcal{T}) - f(i \mid \mathcal{S})$ for all
$\mathcal{S} \subseteq \mathcal{T}$ with $|\mathcal{T}| \le B$ and $i \notin \mathcal{T}$ bounds
`boundedWeakSubmodularityConst f B`. -/
theorem boundedWeakSubmodularityConst_le {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (B : ℕ) {c : ℝ} (hc0 : 0 ≤ c)
    (h : IsBoundedWeakSubmodular f B c) :
    boundedWeakSubmodularityConst f B ≤ c :=
  Optimization.boundedWeakSubmodularityConst_le f B hc0 h

/-- Finite index set of triples $(\mathcal{S}, \mathcal{T}, i)$ with
$\mathcal{S} \subseteq \mathcal{T}$, $|\mathcal{T} \setminus \mathcal{S}| \le B$, and
$i \notin \mathcal{T}$. This set-difference domain is what arises directly in the greedy
telescoping proofs of Theorem 3 and Corollary 1, while still admitting the exact top-$B$ upper
bound $2 \sum_{q \in \mathcal{S}^B} \xi(s_q)$ of Lemma 1 (Equation `(13)`). -/
abbrev sdiffWeakSubmodularTriples (E : Type*) [Fintype E] [DecidableEq E] (B : ℕ) :
    Finset (Finset E × Finset E × E) :=
  Optimization.sdiffWeakSubmodularTriples E B

theorem mem_sdiffWeakSubmodularTriples_iff {E : Type*} [Fintype E] [DecidableEq E] {B : ℕ}
    {p : Finset E × Finset E × E} :
    p ∈ sdiffWeakSubmodularTriples E B ↔
      p.1 ⊆ p.2.1 ∧ (p.2.1 \ p.1).card ≤ B ∧ p.2.2 ∉ p.2.1 :=
  Optimization.mem_sdiffWeakSubmodularTriples_iff

/-- **Set-difference cardinality-$B$ additive weak-submodularity constant**:
$$\epsilon^{\Delta}_{f, B} = \max_{\mathcal{S} \subseteq \mathcal{T},\,
|\mathcal{T} \setminus \mathcal{S}| \le B,\, i \in \mathcal{Q} \setminus \mathcal{T}}
(f(i \mid \mathcal{T}) - f(i \mid \mathcal{S})),$$
defaulting to $0$ when the ground set is empty. -/
noncomputable abbrev sdiffWeakSubmodularityConst {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (B : ℕ) : ℝ :=
  Optimization.sdiffWeakSubmodularityConst f B

/-- Every valid triple $(\mathcal{S}, \mathcal{T}, i)$ with $\mathcal{S} \subseteq \mathcal{T}$,
$|\mathcal{T} \setminus \mathcal{S}| \le B$, and $i \notin \mathcal{T}$ is bounded by
`sdiffWeakSubmodularityConst f B`. -/
theorem marginalReturn_sub_le_sdiffWeakSubmodularityConst
    {E : Type*} [Fintype E] [DecidableEq E] (f : Finset E → ℝ) {B : ℕ}
    {S T : Finset E} (hST : S ⊆ T) (hcard : (T \ S).card ≤ B) {i : E} (hi : i ∉ T) :
    marginalReturn f i T - marginalReturn f i S ≤ sdiffWeakSubmodularityConst f B :=
  Optimization.marginalReturn_sub_le_sdiffWeakSubmodularityConst f hST hcard hi

/-- `sdiffWeakSubmodularityConst f B` is nonnegative on any ground set $E$ (even when empty, where
it defaults to $0$). -/
theorem sdiffWeakSubmodularityConst_nonneg
    {E : Type*} [Fintype E] [DecidableEq E] (f : Finset E → ℝ) (B : ℕ) :
    0 ≤ sdiffWeakSubmodularityConst f B :=
  Optimization.sdiffWeakSubmodularityConst_nonneg f B

/-- Any upper bound $c \ge 0$ on $f(i \mid \mathcal{T}) - f(i \mid \mathcal{S})$ for all
$\mathcal{S} \subseteq \mathcal{T}$ with $|\mathcal{T} \setminus \mathcal{S}| \le B$ and
$i \notin \mathcal{T}$ bounds `sdiffWeakSubmodularityConst f B`. -/
theorem sdiffWeakSubmodularityConst_le {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (B : ℕ) {c : ℝ} (hc0 : 0 ≤ c)
    (h : ∀ ⦃S T : Finset E⦄, S ⊆ T → (T \ S).card ≤ B → ∀ ⦃i : E⦄, i ∉ T →
      marginalReturn f i T - marginalReturn f i S ≤ c) :
    sdiffWeakSubmodularityConst f B ≤ c :=
  Optimization.sdiffWeakSubmodularityConst_le f B hc0 h

/-- `boundedWeakSubmodularityConst f B ≤ sdiffWeakSubmodularityConst f B` since
$|\mathcal{T}| \le B$ implies $|\mathcal{T} \setminus \mathcal{S}| \le B$. -/
theorem boundedWeakSubmodularityConst_le_sdiffWeakSubmodularityConst
    {E : Type*} [Fintype E] [DecidableEq E] (f : Finset E → ℝ) (B : ℕ) :
    boundedWeakSubmodularityConst f B ≤ sdiffWeakSubmodularityConst f B :=
  Optimization.boundedWeakSubmodularityConst_le_sdiffWeakSubmodularityConst f B

variable {Q Θ J : Type*} [Fintype Θ] [Fintype J]

/-- **Per-sensor maximum payoff contribution $\xi(s_q) = \max_{\theta \in \Theta} \max_{j \in J}
A^q_{\theta j}$ (Equation `(12)`, `sensorPlacement.tex:67-73`,
`appendix.tex:518-523`)**. -/
@[expose] noncomputable def sensorMaxContribution [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (q : Q) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun k : Θ ↦ Finset.univ.sup' Finset.univ_nonempty (fun j : J ↦ subGameMatrix M q k j))

/-- Definitional formula for `sensorMaxContribution`. -/
theorem sensorMaxContribution_def [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (q : Q) :
    sensorMaxContribution M q =
      Finset.univ.sup' Finset.univ_nonempty
        (fun k : Θ ↦ Finset.univ.sup' Finset.univ_nonempty
          (fun j : J ↦ subGameMatrix M q k j)) :=
  rfl

/-- Every entry $A^q_{k j}$ of sensor $q$'s sub-game matrix is at most
`sensorMaxContribution M q`. -/
theorem subGameMatrix_le_sensorMaxContribution [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (q : Q) (k : Θ) (j : J) :
    subGameMatrix M q k j ≤ sensorMaxContribution M q := by
  rw [sensorMaxContribution_def]
  refine (Finset.le_sup' (fun j' : J ↦ subGameMatrix M q k j') (Finset.mem_univ j)).trans ?_
  exact Finset.le_sup'
    (fun k' : Θ ↦ Finset.univ.sup' Finset.univ_nonempty (fun j' : J ↦ subGameMatrix M q k' j'))
    (Finset.mem_univ k)

/-- `sensorMaxContribution M q` is nonnegative. -/
theorem sensorMaxContribution_nonneg [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (q : Q) :
    0 ≤ sensorMaxContribution M q := by
  obtain ⟨k₀⟩ := ‹Nonempty Θ›
  obtain ⟨j₀⟩ := ‹Nonempty J›
  exact (subGameMatrix_nonneg M q k₀ j₀).trans (subGameMatrix_le_sensorMaxContribution M q k₀ j₀)

/-- **Subset sensor-contribution sum bound (Equation `(13)`,
`sensorPlacement.tex:86-94`, `appendix.tex:525-538`)**: $2 \sum_{q \in U} \xi(s_q)$ over a sensor
subset $U \subseteq Q$. -/
@[expose] noncomputable def sensorContributionSumBound [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (U : Finset Q) : ℝ :=
  2 * ∑ q ∈ U, sensorMaxContribution M q

/-- Definitional formula for `sensorContributionSumBound`. -/
theorem sensorContributionSumBound_def [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (U : Finset Q) :
    sensorContributionSumBound M U = 2 * ∑ q ∈ U, sensorMaxContribution M q :=
  rfl

/-- `sensorContributionSumBound M U` is nonnegative. -/
theorem sensorContributionSumBound_nonneg [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (U : Finset Q) :
    0 ≤ sensorContributionSumBound M U := by
  rw [sensorContributionSumBound_def]
  exact mul_nonneg zero_le_two (Finset.sum_nonneg fun q _ ↦ sensorMaxContribution_nonneg M q)

/-- **Top-$B$ sensor contribution sum bound (Equation `(13)`,
`sensorPlacement.tex:88-93`, `appendix.tex:527-538`)**:
$$2 \sum_{s \in \mathcal{S}^B} \xi(s) = \max_{\substack{\mathcal{T} \subseteq \mathcal{Q} \\
|\mathcal{T}| \le B}} 2 \sum_{q \in \mathcal{T}} \xi(s_q).$$ -/
noncomputable def topBSensorContributionSumBound [Fintype Q] [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (B : ℕ) : ℝ :=
  ({T ∈ (Finset.univ : Finset (Finset Q)) | T.card ≤ B}).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, Nat.zero_le B⟩⟩
    (sensorContributionSumBound M)

/-- Every subset $T \subseteq \mathcal{Q}$ with $|T| \le B$ has
`sensorContributionSumBound M T ≤ topBSensorContributionSumBound M B`. -/
theorem sensorContributionSumBound_le_topBSensorContributionSumBound
    [Fintype Q] [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) {B : ℕ} {T : Finset Q} (hTB : T.card ≤ B) :
    sensorContributionSumBound M T ≤ topBSensorContributionSumBound M B :=
  Finset.le_sup' (sensorContributionSumBound M)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTB⟩)

/-- `topBSensorContributionSumBound M B` is nonnegative. -/
theorem topBSensorContributionSumBound_nonneg [Fintype Q] [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (B : ℕ) :
    0 ≤ topBSensorContributionSumBound M B :=
  (sensorContributionSumBound_nonneg M ∅).trans
    (sensorContributionSumBound_le_topBSensorContributionSumBound M (Nat.zero_le B))

/-- **Explicit top-$B$ sensor subset $\mathcal{S}^B$ (`sensorPlacement.tex:92-93`,
`appendix.tex:527-538`)**: there exists a subset $\mathcal{S}^B \subseteq \mathcal{Q}$ with
$|\mathcal{S}^B| \le B$ (and $|\mathcal{S}^B| = B$ whenever $B \le |\mathcal{Q}|$) attaining
`topBSensorContributionSumBound M B = 2 * ∑ q ∈ S_B, sensorMaxContribution M q`. -/
theorem exists_topB_subset_eq [Fintype Q] [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (B : ℕ) :
    ∃ S_B : Finset Q, S_B.card ≤ B ∧
      (B ≤ Fintype.card Q → S_B.card = B) ∧
      topBSensorContributionSumBound M B = 2 * ∑ q ∈ S_B, sensorMaxContribution M q := by
  classical
  let fam : Finset (Finset Q) := {T ∈ (Finset.univ : Finset (Finset Q)) | T.card ≤ B}
  have hne : fam.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, Nat.zero_le B⟩⟩
  obtain ⟨T₀, hT₀_mem, hT₀_eq⟩ := Finset.exists_mem_eq_sup' hne (sensorContributionSumBound M)
  have hT₀_card : T₀.card ≤ B := (Finset.mem_filter.mp hT₀_mem).2
  by_cases hBQ : B ≤ Fintype.card Q
  · have hrem : B - T₀.card ≤ ((Finset.univ : Finset Q) \ T₀).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T₀), Finset.card_univ]
      omega
    obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hrem
    have hdisj : Disjoint T₀ R := by
      rw [Finset.disjoint_right]
      intro q hqR
      exact (Finset.mem_sdiff.mp (hR_sub hqR)).2
    let S_B : Finset Q := T₀ ∪ R
    have hSB_card : S_B.card = B := by
      rw [Finset.card_union_of_disjoint hdisj, hR_card]
      omega
    have hle1 : topBSensorContributionSumBound M B ≤ sensorContributionSumBound M S_B := by
      change fam.sup' hne (sensorContributionSumBound M) ≤ sensorContributionSumBound M S_B
      rw [hT₀_eq, sensorContributionSumBound_def, sensorContributionSumBound_def]
      have hsum : ∑ q ∈ T₀, sensorMaxContribution M q ≤ ∑ q ∈ S_B, sensorMaxContribution M q :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun q _ _ ↦ sensorMaxContribution_nonneg M q)
      linarith
    have hle2 : sensorContributionSumBound M S_B ≤ topBSensorContributionSumBound M B :=
      sensorContributionSumBound_le_topBSensorContributionSumBound M hSB_card.le
    refine ⟨S_B, hSB_card.le, fun _ ↦ hSB_card, ?_⟩
    rw [← sensorContributionSumBound_def]
    exact le_antisymm hle1 hle2
  · refine ⟨T₀, hT₀_card, fun h ↦ False.elim (hBQ h), ?_⟩
    change fam.sup' hne (sensorContributionSumBound M) = _
    rw [hT₀_eq, sensorContributionSumBound_def]

variable [DecidableEq Q]

/-- Every entry of `perSensorProjectedMatrix M q` is at most `sensorMaxContribution M q`. -/
theorem perSensorProjectedMatrix_le_sensorMaxContribution [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) {S' : Finset Q} (q : Q) (i' : S' → Θ) (j : J) :
    perSensorProjectedMatrix M q i' j ≤ sensorMaxContribution M q := by
  rw [perSensorProjectedMatrix_def]
  split_ifs with hq
  · exact subGameMatrix_le_sensorMaxContribution M q (i' ⟨q, hq⟩) j
  · exact sensorMaxContribution_nonneg M q

/-- At the empty sensor placement $\mathcal{S} = \emptyset$, the defender payoff matrix is
identically zero and the scheduling game value is $v(\emptyset) = 0$. -/
@[simp, grind =]
theorem schedulingGameValue_empty [Nonempty J] (M : SensingModel Q Θ J) :
    schedulingGameValue M ∅ = 0 := by
  obtain ⟨xStar, yStar, _, hval⟩ :=
    exists_isZeroSumNashEquilibrium_and_value (defenderPayoffMatrix M ∅)
  rw [schedulingGameValue_def, hval, expectedGamePayoff_def]
  have hzero : ∀ (i : (∅ : Finset Q) → Θ) (j : J), defenderPayoffMatrix M ∅ i j = 0 := by
    intro i j
    rw [defenderPayoffMatrix_eq_sum_subGameMatrix]
    simp
  simp [hzero]

/-- For every sensor placement $\mathcal{S} \subseteq \mathcal{Q}$, the scheduling game value
$v(\mathcal{S})$ is nonnegative. -/
theorem schedulingGameValue_nonneg [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (S : Finset Q) :
    0 ≤ schedulingGameValue M S := by
  obtain ⟨xStar, yStar, _, hval⟩ :=
    exists_isZeroSumNashEquilibrium_and_value (defenderPayoffMatrix M S)
  rw [schedulingGameValue_def, hval, expectedGamePayoff_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg
    (mul_nonneg (xStar.weights_nonneg i) (defenderPayoffMatrix_nonneg M S i j))
    (yStar.weights_nonneg j)

/-- **Lemma 1, part (i): Monotonicity of the scheduling game value $v(\mathcal{S})$
(`sensorPlacement.tex:76-84`, Appendix C `appendix.tex:407-447`)**:
for any sensor placements $\mathcal{S} \subseteq \mathcal{S}' \subseteq \mathcal{Q}$,
$$v(\mathcal{S}) \le v(\mathcal{S}').$$ -/
theorem schedulingGameValue_mono [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) :
    Monotone (schedulingGameValue M) := by
  intro S S' hSS'
  rw [← matrixGameValue_projectedPayoffMatrix_eq_schedulingGameValue M hSS',
    ← matrixGameValue_projectedPayoffMatrix_eq_schedulingGameValue M (Finset.Subset.refl S')]
  refine matrixGameValue_mono fun i' j ↦ ?_
  rw [projectedPayoffMatrix_def, projectedPayoffMatrix_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg hSS'
    (fun q _ _ ↦ perSensorProjectedMatrix_nonneg M q i' j)

/-- `schedulingGameValue M` satisfies monotonicity (`IsMonotoneSetFn`). -/
theorem isMonotoneSetFn_schedulingGameValue [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) :
    IsMonotoneSetFn (schedulingGameValue M) :=
  schedulingGameValue_mono M

/-- **Superadditivity of the scheduling game value $v(\mathcal{S})$ on disjoint placements**:
for any disjoint sensor subsets $A, B \subseteq \mathcal{Q}$,
$$v(A) + v(B) \le v(A \cup B),$$
obtained by playing the product of optimal defender mixed strategies on $A$ and $B$ independently
against an optimal intruder strategy on $A \cup B$. -/
theorem schedulingGameValue_superadditive [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) {A B : Finset Q} (hdisj : Disjoint A B) :
    schedulingGameValue M A + schedulingGameValue M B ≤ schedulingGameValue M (A ∪ B) := by
  obtain ⟨xA, yA, hNE_A, hval_A⟩ :=
    exists_isZeroSumNashEquilibrium_and_value (defenderPayoffMatrix M A)
  obtain ⟨xB, yB, hNE_B, hval_B⟩ :=
    exists_isZeroSumNashEquilibrium_and_value (defenderPayoffMatrix M B)
  obtain ⟨xAB, yAB, hNE_AB, hval_AB⟩ :=
    exists_isZeroSumNashEquilibrium_and_value (defenderPayoffMatrix M (A ∪ B))
  let e : (↥(A ∪ B) → Θ) ≃ (A → Θ) × (B → Θ) :=
    { toFun := fun i ↦
        (restrictOrientation Finset.subset_union_left i,
          restrictOrientation Finset.subset_union_right i)
      invFun := fun p q ↦
        if hqA : q.1 ∈ A then
          p.1 ⟨q.1, hqA⟩
        else
          p.2 ⟨q.1, (Finset.mem_union.mp q.2).resolve_left hqA⟩
      left_inv := fun i ↦ by
        ext q
        dsimp [restrictOrientation]
        split_ifs <;> rfl
      right_inv := by
        rintro ⟨iA, iB⟩
        ext q
        · simp [restrictOrientation, q.2]
        · have hnotA : q.1 ∉ A := Finset.disjoint_right.mp hdisj q.2
          simp [restrictOrientation, hnotA] }
  let xProd : Convexity.StdSimplex ℝ (↥(A ∪ B) → Θ) :=
    mkStdSimplex
      (fun i ↦ xA.weights (e i).1 * xB.weights (e i).2)
      (fun i ↦ mul_nonneg (xA.weights_nonneg _) (xB.weights_nonneg _))
      (by
        rw [Fintype.sum_equiv e _
          (fun p : (A → Θ) × (B → Θ) ↦ xA.weights p.1 * xB.weights p.2) (fun _ ↦ rfl),
          Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, xB.total_of_fintype, mul_one]
        exact xA.total_of_fintype)
  have hmat : ∀ (i : ↥(A ∪ B) → Θ) (j : J),
      defenderPayoffMatrix M (A ∪ B) i j =
        defenderPayoffMatrix M A (e i).1 j + defenderPayoffMatrix M B (e i).2 j := by
    intro i j
    rw [← projectedPayoffMatrix_self, projectedPayoffMatrix_def, Finset.sum_union hdisj,
      ← projectedPayoffMatrix_def, ← projectedPayoffMatrix_def,
      projectedPayoffMatrix_eq_defenderPayoffMatrix_restrict M Finset.subset_union_left,
      projectedPayoffMatrix_eq_defenderPayoffMatrix_restrict M Finset.subset_union_right]
    rfl
  have hexp :
      expectedGamePayoff (defenderPayoffMatrix M (A ∪ B)) xProd yAB =
        expectedGamePayoff (defenderPayoffMatrix M A) xA yAB +
          expectedGamePayoff (defenderPayoffMatrix M B) xB yAB := by
    rw [expectedGamePayoff_def, expectedGamePayoff_def, expectedGamePayoff_def]
    rw [Fintype.sum_equiv e _
      (fun p : (A → Θ) × (B → Θ) ↦
        ∑ j : J, (xA.weights p.1 * xB.weights p.2) *
          (defenderPayoffMatrix M A p.1 j + defenderPayoffMatrix M B p.2 j) * yAB.weights j)
      (fun i ↦ by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [xProd, weights_mkStdSimplex_apply, hmat i j])]
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type]
    congr 1
    · refine Finset.sum_congr rfl fun iA _ ↦ ?_
      have h1 : ∀ iB : B → Θ,
          ∑ j : J,
              xA.weights iA * xB.weights iB * defenderPayoffMatrix M A iA j * yAB.weights j =
            xB.weights iB *
              ∑ j : J, xA.weights iA * defenderPayoffMatrix M A iA j * yAB.weights j :=
        fun iB ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [h1, ← Finset.sum_mul, xB.total_of_fintype, one_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun iB _ ↦ ?_
      have h2 : ∀ iA : A → Θ,
          ∑ j : J,
              xA.weights iA * xB.weights iB * defenderPayoffMatrix M B iB j * yAB.weights j =
            xA.weights iA *
              ∑ j : J, xB.weights iB * defenderPayoffMatrix M B iB j * yAB.weights j :=
        fun iA ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [h2, ← Finset.sum_mul, xA.total_of_fintype, one_mul]
  rw [schedulingGameValue_def, schedulingGameValue_def, schedulingGameValue_def]
  have hleA : matrixGameValue (defenderPayoffMatrix M A) ≤
      expectedGamePayoff (defenderPayoffMatrix M A) xA yAB := by
    rw [hval_A]
    exact hNE_A.2 yAB
  have hleB : matrixGameValue (defenderPayoffMatrix M B) ≤
      expectedGamePayoff (defenderPayoffMatrix M B) xB yAB := by
    rw [hval_B]
    exact hNE_B.2 yAB
  have hleAB : expectedGamePayoff (defenderPayoffMatrix M (A ∪ B)) xProd yAB ≤
      matrixGameValue (defenderPayoffMatrix M (A ∪ B)) := by
    rw [hval_AB]
    exact hNE_AB.1 xProd
  linarith

/-- **Subset increment bound for $v$ (Appendix C `appendix.tex:486-523`)**: for any
$\mathcal{S} \subseteq \mathcal{T} \subseteq \mathcal{Q}$,
$$v(\mathcal{T}) - v(\mathcal{S}) \le \sum_{q \in \mathcal{T} \setminus \mathcal{S}} \xi(s_q).$$ -/
theorem schedulingGameValue_sub_le_sum_sdiff [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) {S T : Finset Q} (hST : S ⊆ T) :
    schedulingGameValue M T - schedulingGameValue M S ≤
      ∑ q ∈ T \ S, sensorMaxContribution M q := by
  rw [← matrixGameValue_projectedPayoffMatrix_eq_schedulingGameValue M hST,
    ← matrixGameValue_projectedPayoffMatrix_eq_schedulingGameValue M (Finset.Subset.refl T)]
  have hentry : ∀ (i' : T → Θ) (j : J),
      projectedPayoffMatrix M T T i' j ≤
        projectedPayoffMatrix M S T i' j + ∑ q ∈ T \ S, sensorMaxContribution M q := by
    intro i' j
    rw [projectedPayoffMatrix_def, projectedPayoffMatrix_def, ← Finset.sum_sdiff hST, add_comm]
    exact add_le_add_right
      (Finset.sum_le_sum fun q _ ↦ perSensorProjectedMatrix_le_sensorMaxContribution M q i' j) _
  linarith [matrixGameValue_le_add_of_entrywise_le hentry]

/-- **Lemma 1, part (ii): Sharpened set-difference marginal return bound
(Appendix C `appendix.tex:487-523`)**: for any
$\mathcal{S} \subseteq \mathcal{T} \subseteq \mathcal{Q}$ and $i \in \mathcal{Q} \setminus
\mathcal{T}$,
$$v(i \mid \mathcal{T}) - v(i \mid \mathcal{S}) \le
  2 \sum_{q \in \mathcal{T} \setminus \mathcal{S}} \xi(s_q).$$ -/
theorem marginalReturn_schedulingGameValue_sub_le_sdiff [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) {S T : Finset Q} (hST : S ⊆ T) {i : Q} (hi : i ∉ T) :
    marginalReturn (schedulingGameValue M) i T -
      marginalReturn (schedulingGameValue M) i S ≤
        2 * ∑ q ∈ T \ S, sensorMaxContribution M q := by
  have hins : insert i S ⊆ insert i T := Finset.insert_subset_insert i hST
  have hsdiff_eq : insert i T \ insert i S = T \ S := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨ rfl | hqT, hnot ⟩
      · exact False.elim (hnot (Or.inl rfl))
      · exact ⟨hqT, fun hqS ↦ hnot (Or.inr hqS)⟩
    · rintro ⟨hqT, hqS⟩
      exact ⟨Or.inr hqT, fun h ↦ h.elim (fun hqi ↦ hi (hqi ▸ hqT)) hqS⟩
  have h1 := schedulingGameValue_sub_le_sum_sdiff M hins
  rw [hsdiff_eq] at h1
  have h2 : 0 ≤ schedulingGameValue M T - schedulingGameValue M S :=
    sub_nonneg.mpr (schedulingGameValue_mono M hST)
  have hsum_nonneg : 0 ≤ ∑ q ∈ T \ S, sensorMaxContribution M q :=
    Finset.sum_nonneg fun q _ ↦ sensorMaxContribution_nonneg M q
  rw [marginalReturn_def, marginalReturn_def]
  linarith

/-- **Single-sensor step weak-submodularity bound (Appendix C `appendix.tex:504-523`)**: for any
placement $\mathcal{S} \subseteq \mathcal{Q}$, sensor $j \in \mathcal{Q}$, and sensor
$i \notin \mathcal{S} \cup \{j\}$,
$$v(i \mid \mathcal{S} \cup \{j\}) - v(i \mid \mathcal{S}) \le 2 \, \xi(s_j).$$ -/
theorem marginalReturn_schedulingGameValue_insert_sub_le [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (S : Finset Q) (j : Q) {i : Q} (hi : i ∉ insert j S) :
    marginalReturn (schedulingGameValue M) i (insert j S) -
      marginalReturn (schedulingGameValue M) i S ≤
        2 * sensorMaxContribution M j := by
  have h1 := marginalReturn_schedulingGameValue_sub_le_sdiff M (Finset.subset_insert j S) hi
  have hsub : insert j S \ S ⊆ {j} := by
    intro q hq
    rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hq).1 with rfl | hqS
    · exact Finset.mem_singleton_self q
    · exact False.elim ((Finset.mem_sdiff.mp hq).2 hqS)
  have h2 : ∑ q ∈ insert j S \ S, sensorMaxContribution M q ≤ sensorMaxContribution M j := by
    calc
      ∑ q ∈ insert j S \ S, sensorMaxContribution M q
          ≤ ∑ q ∈ ({j} : Finset Q), sensorMaxContribution M q :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun q _ _ ↦ sensorMaxContribution_nonneg M q)
      _ = sensorMaxContribution M j := Finset.sum_singleton _ _
  linarith

/-- **Lemma 1, part (ii): Subset-sum weak-submodularity bound (Equation `(13)`,
`sensorPlacement.tex:76-94`, Appendix C `appendix.tex:525-538`)**: for any
$\mathcal{S} \subseteq \mathcal{T} \subseteq \mathcal{Q}$ and
$i \in \mathcal{Q} \setminus \mathcal{T}$,
$$v(i \mid \mathcal{T}) - v(i \mid \mathcal{S}) \le
  2 \sum_{q \in \mathcal{T}} \xi(s_q).$$ -/
theorem marginalReturn_schedulingGameValue_sub_le [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) {S T : Finset Q} (hST : S ⊆ T) {i : Q} (hi : i ∉ T) :
    marginalReturn (schedulingGameValue M) i T -
      marginalReturn (schedulingGameValue M) i S ≤
        sensorContributionSumBound M T := by
  rw [sensorContributionSumBound_def]
  have h1 := marginalReturn_schedulingGameValue_sub_le_sdiff M hST hi
  have h2 : ∑ q ∈ T \ S, sensorMaxContribution M q ≤ ∑ q ∈ T, sensorMaxContribution M q :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun q _ _ ↦ sensorMaxContribution_nonneg M q)
  linarith

/-- **Global additive weak-submodularity of $v(\mathcal{S})$ (Lemma 1,
`sensorPlacement.tex:76-94`)**: on a finite candidate sensor set $\mathcal{Q}$, $v(\mathcal{S})$ is
additively weakly submodular with constant $2 \sum_{q \in \mathcal{Q}} \xi(s_q)$. -/
theorem isAdditiveWeakSubmodular_schedulingGameValue [Fintype Q] [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) :
    IsAdditiveWeakSubmodular (schedulingGameValue M)
      (sensorContributionSumBound M Finset.univ) := by
  intro S T hST i hi
  refine (marginalReturn_schedulingGameValue_sub_le M hST hi).trans ?_
  rw [sensorContributionSumBound_def, sensorContributionSumBound_def]
  have hsub : ∑ q ∈ T, sensorMaxContribution M q ≤
      ∑ q ∈ (Finset.univ : Finset Q), sensorMaxContribution M q :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      (fun q _ _ ↦ sensorMaxContribution_nonneg M q)
  linarith

/-- **Lemma 1, part (ii) parametric upper bound (Equation `(13)`,
`sensorPlacement.tex:85-94`, Appendix C `appendix.tex:525-538`)**: if every subset
$\mathcal{T} \subseteq \mathcal{Q}$ of size $|\mathcal{T}| \le B$ satisfies
$2 \sum_{q \in \mathcal{T}} \xi(s_q) \le C$, then the cardinality-$B$ weak-submodularity constant
satisfies $\epsilon_{v, B} \le C$. -/
theorem boundedWeakSubmodularityConst_schedulingGameValue_le
    [Fintype Q] [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (B : ℕ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ T : Finset Q, T.card ≤ B → sensorContributionSumBound M T ≤ C) :
    boundedWeakSubmodularityConst (schedulingGameValue M) B ≤ C := by
  refine boundedWeakSubmodularityConst_le (schedulingGameValue M) B hC0 ?_
  intro S T hST hTB i hi
  exact (marginalReturn_schedulingGameValue_sub_le M hST hi).trans (hC T hTB)

/-- **Lemma 1, part (ii) exact top-$B$ bound on $\epsilon_{v, B}$ (Equation `(13)`,
`sensorPlacement.tex:85-94`, Appendix C `appendix.tex:525-538`)**:
$$\epsilon_{v, B} \le 2 \sum_{s \in \mathcal{S}^B} \xi(s) =
  \mathrm{topBSensorContributionSumBound}\ M\ B.$$ -/
theorem boundedWeakSubmodularityConst_schedulingGameValue_le_topB
    [Fintype Q] [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (B : ℕ) :
    boundedWeakSubmodularityConst (schedulingGameValue M) B ≤
      topBSensorContributionSumBound M B :=
  boundedWeakSubmodularityConst_schedulingGameValue_le M B
    (topBSensorContributionSumBound_nonneg M B)
    (fun _ hTB ↦ sensorContributionSumBound_le_topBSensorContributionSumBound M hTB)

/-- **Lemma 1, part (ii) exact top-$B$ bound on $\epsilon^{\Delta}_{v, B}$
(Equation `(13)`, `sensorPlacement.tex:85-94`, Appendix C `appendix.tex:504-538`)**:
the set-difference cardinality-$B$ weak-submodularity constant also satisfies
$$\epsilon^{\Delta}_{v, B} \le 2 \sum_{s \in \mathcal{S}^B} \xi(s) =
  \mathrm{topBSensorContributionSumBound}\ M\ B.$$ -/
theorem sdiffWeakSubmodularityConst_schedulingGameValue_le_topB
    [Fintype Q] [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (B : ℕ) :
    sdiffWeakSubmodularityConst (schedulingGameValue M) B ≤
      topBSensorContributionSumBound M B := by
  refine sdiffWeakSubmodularityConst_le (schedulingGameValue M) B
    (topBSensorContributionSumBound_nonneg M B) ?_
  intro S T hST hcard i hi
  calc
    marginalReturn (schedulingGameValue M) i T - marginalReturn (schedulingGameValue M) i S
        ≤ 2 * ∑ q ∈ T \ S, sensorMaxContribution M q :=
          marginalReturn_schedulingGameValue_sub_le_sdiff M hST hi
    _ = sensorContributionSumBound M (T \ S) :=
          (sensorContributionSumBound_def M (T \ S)).symm
    _ ≤ topBSensorContributionSumBound M B :=
          sensorContributionSumBound_le_topBSensorContributionSumBound M hcard

end WeakSubmodularity

attribute [nolint defsWithUnderscore]
  restrictOrientation
  equivSplitOrientation
  perSensorProjectedMatrix
  projectedPayoffMatrix
  projectStrategy
  liftStrategy
  IsMonotoneSetFn
  IsAdditiveWeakSubmodular
  IsBoundedWeakSubmodular
  weakSubmodularTriples
  boundedWeakSubmodularityConst
  weakSubmodularityConst
  sdiffWeakSubmodularTriples
  sdiffWeakSubmodularityConst
  sensorMaxContribution
  sensorContributionSumBound
  topBSensorContributionSumBound

end Papers.arxiv_2606_19695

end
