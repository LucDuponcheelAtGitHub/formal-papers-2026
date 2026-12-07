/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Moser, "Jacob's ladders and wander from
   Hardy-Littlewood integral (1918) to the $\zeta$-Platonic cube form of equivalent of the
   Fermat-Wiles theorem", arXiv:2610.37723v1, https://arxiv.org/abs/2610.37723v1. Original paper
   copyright (c) 2026 Jan Moser, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37723.CubeGeometry
public import Papers.arxiv_2610_37723.HardyLittlewoodEvolution
public import Papers.arxiv_2610_37723.RectSignalPartition

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2610_37723.JacobsLadder

/-!
# The $\zeta$-Platonic Cube Form of the Equivalent of the Fermat–Wiles Theorem

This module formalizes Sections 5.1 and 5.2 of Jan Moser's preprint `arXiv:2610.37723v1`
(`JL83.tex`), constructing the $\zeta$-Platonic cubes $\{\mathscr{C}_p(n)\}_{p=1}^{q(n)}$ in
the positive octant $O^1_{tyz} \subset \mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`) with 2D
Euclidean Hausdorff surface area (`μHE[2]`), and proving Theorems 2–5, Corollary 1, Lemma 2, and
the eq. (5.8) erratum without extra paper-level assumptions for every admissible ladder cutoff
$\mu$.

## Main declarations

* `Papers.arxiv_2610_37723.zetaPlatonicCube`,
  `Papers.arxiv_2610_37723.zetaPlatonicCube_subset_positiveOctant`,
  `Papers.arxiv_2610_37723.zetaPlatonicCube_disjoint`,
  `Papers.arxiv_2610_37723.projTY_zetaPlatonicCube_subset_signalRectA2`,
  `Papers.arxiv_2610_37723.zetaPlatonicCube_subset_signalRectA2_prod`,
  `Papers.arxiv_2610_37723.surfaceArea3D_zetaPlatonicCube`,
  `Papers.arxiv_2610_37723.zetaPlatonicCube_area_eq_sum_subSquareA3`, and
  `Papers.arxiv_2610_37723.squareCountQ_mul_zetaPlatonicCube_area_eq_area2D_A3`: the
  $\zeta$-Platonic cubes $\mathscr{C}_p(n)$ with disjointness, orthogonal projection into
  $\mathcal{A}_2(n)$, and area conservation (eqs. (5.4)–(5.11)).
* `Papers.arxiv_2610_37723.not_eq_5_8_printed_union`: formal disproof of the misprinted union
  $\mathscr{C}_p(n) \cup \mathscr{C}_{p'}(n) = \emptyset$ in eq. (5.8).
* `Papers.arxiv_2610_37723.theorem2_zetaPlatonicCube_sum_isEquivalent`: Theorem 2 (`mydef12`,
  eq. (5.12)), showing $\sum_{T < t_n < \overset{1}{T}(T)} q(n)|\mathscr{C}_1(n)| \sim (1 - c)T$.
* `Papers.arxiv_2610_37723.theorem3_zetaPlatonicCube_functional`: Theorem 3 (`mydef13`,
  eq. (5.14)), evaluating the $\zeta$-Platonic cube functional at any fixed $x > 0$.
* `Papers.arxiv_2610_37723.corollary1_zetaPlatonicCube_fermatRational`: Corollary 1 (`mydef41`,
  eq. (5.15)), evaluating the $\zeta$-Platonic cube functional at Fermat rationals
  $(a^m + b^m)/c^m$.
* `Papers.arxiv_2610_37723.ZetaPlatonicCubeFermatWilesCondition`,
  `Papers.arxiv_2610_37723.theorem4_zetaPlatonicCube_fermatWiles_equiv`, and
  `Papers.arxiv_2610_37723.theorem4_zetaPlatonicCube_fermatWiles`: Theorem 4 (`mydef14`,
  eq. (5.16)), proving equivalence with `FermatLastTheorem` and conditional deduction of the
  $\zeta$-Platonic cube Fermat–Wiles condition.
* `Papers.arxiv_2610_37723.lemma2_zetaPlatonicCube_normalized_sum_isEquivalent`: Lemma 2
  (`mydef52`, eq. (5.18)), showing
  $\sum_{n=1}^{N(T)} \frac{q(n)}{N(T)} |\mathscr{C}_1(n)| \sim 2\pi$.
* `Papers.arxiv_2610_37723.referencePlatonicCube`,
  `Papers.arxiv_2610_37723.referencePlatonicCube_area`,
  `Papers.arxiv_2610_37723.theorem5_platonicCube_asymptotic_decomposition`,
  `Papers.arxiv_2610_37723.theorem5_zetaPlatonicCube_edge_asymp`,
  `Papers.arxiv_2610_37723.theorem5_zetaPlatonicCube_edge_asymp_uniform`, and
  `Papers.arxiv_2610_37723.theorem5_zetaPlatonicCube_edge_asymp_uniform_log`: Theorem 5
  (`mydef15`, eqs. (5.19)–(5.20)), expressing the asymptotic decomposition of
  $|\mathscr{C}[\sqrt{\pi/3}]| = 2\pi$ via $\zeta$-Platonic cubes of edge length
  $\sim \frac{\pi}{3 \ln t_{\nu+n}}$ uniformly over $n = 1, \dots, N(T)$ and for arbitrary
  index families.
* `Papers.arxiv_2610_37723.zetaPlatonicCube_geometric_consistency` and
  `Papers.arxiv_2610_37723.standardLadderCutoff_joint_nonvacuity`: joint intended-domain
  non-vacuity and geometric consistency on `RiemannZeta.standardLadderCutoff`.

## Source correspondence

* Equations (5.4)–(5.11): Section 1 declarations (with underlying cube geometry and `μHE[2]` area
  in `CubeGeometry.lean`).
* Theorems 2–5 (`mydef12`–`mydef15`), Corollary 1 (`mydef41`), Lemma 2 (`mydef52`):
  Section 2 declarations.

## Formalization notes

* Equation (5.7) (`JL83.tex:865`) misprints $\mathcal{A}_n(n)$ for $\mathcal{A}_2(n)$.
* Equation (5.8) (`JL83.tex:870-874`) prints $\mathscr{C}_p(n) \cup \mathscr{C}_{p'}(n) =
  \emptyset$ instead of $\mathscr{C}_p(n) \cap \mathscr{C}_{p'}(n) = \emptyset$; disproved in
  `not_eq_5_8_printed_union`, with pairwise disjointness proved in `zetaPlatonicCube_disjoint`.
* Text at `JL83.tex:986` misprints the reference edge as $a = \frac{\pi}{3}$ instead of
  $\sqrt{\frac{\pi}{3}}$ (eq. (5.19) and Theorem 5 are unaffected).
-/

open Asymptotics Filter MeasureTheory Set Topology

namespace Papers.arxiv_2610_37723

public section

/-! ### 1. The $\zeta$-Platonic cubes $\mathscr{C}_p(n)$ in $O^1_{tyz}$ -/

/-- The $(p+1)$-st $\zeta$-Platonic cube
$\mathscr{C}_{p+1}(n) \subset O^1_{tyz} \subset \mathbb{R}^3$ of edge length
$\alpha_n = \frac{1}{6}(t_{n+1} - t_n)$, placed over
$[t_n, t_n + \alpha_n] \times [y_n^p, y_n^{p+1}]$ at height $z_n^p = 2 p \alpha_n$
(eqs. (5.4)–(5.9)). -/
noncomputable def zetaPlatonicCube (tLocal : ℕ → ℝ) (n p : ℕ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  platonicCubeSurface
    (WithLp.toLp 2 ![tLocal n, gridHeightPoint tLocal n p, 2 * gridHeightPoint tLocal n p])
    (subdivStep tLocal n)

/-- Defining formula for `zetaPlatonicCube`. -/
theorem zetaPlatonicCube_def (tLocal : ℕ → ℝ) (n p : ℕ) :
    zetaPlatonicCube tLocal n p =
      platonicCubeSurface
        (WithLp.toLp 2 ![tLocal n, gridHeightPoint tLocal n p, 2 * gridHeightPoint tLocal n p])
        (subdivStep tLocal n) := by
  rw [zetaPlatonicCube]

/-- Inclusion $\mathscr{C}_{p+1}(n) \subset O^1_{tyz}$ (eq. (5.4)). -/
theorem zetaPlatonicCube_subset_positiveOctant {tLocal : ℕ → ℝ} {n : ℕ}
    (ht0 : 0 ≤ tLocal n) (hle : tLocal n ≤ tLocal (n + 1)) (p : ℕ) :
    zetaPlatonicCube tLocal n p ⊆ positiveOctant3D := by
  rw [zetaPlatonicCube_def]
  refine platonicCubeSurface_subset_positiveOctant (mem_positiveOctant3D_iff.mpr fun i ↦ ?_)
  fin_cases i
  · exact ht0
  · simp only [gridHeightPoint_def]
    exact mul_nonneg (Nat.cast_nonneg p) (subdivStep_nonneg hle)
  · simp only [gridHeightPoint_def]
    exact mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg p) (subdivStep_nonneg hle))

/-- Pairwise disjointness $\mathscr{C}_{p+1}(n) \cap \mathscr{C}_{p'+1}(n) = \emptyset$ for
$p \ne p'$ when $t_n < t_{n+1}$ (eq. (5.8), corrected from $\cup$ to $\cap$). -/
theorem zetaPlatonicCube_disjoint {tLocal : ℕ → ℝ} {n : ℕ}
    (hlt : tLocal n < tLocal (n + 1)) {p p' : ℕ} (hpp' : p ≠ p') :
    Disjoint (zetaPlatonicCube tLocal n p) (zetaPlatonicCube tLocal n p') := by
  rw [Set.disjoint_left]
  intro v hvp hvp'
  have hstep : 0 < subdivStep tLocal n := subdivStep_pos hlt
  have h2 := platonicCubeSurface_coord_bounds (by simpa only [zetaPlatonicCube_def] using hvp) 2
  have h2' := platonicCubeSurface_coord_bounds (by simpa only [zetaPlatonicCube_def] using hvp') 2
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    gridHeightPoint_def] at h2 h2'
  rcases Nat.lt_or_lt_of_ne hpp' with hlt_p | hlt_p
  · have hp1 : ((p + 1 : ℕ) : ℝ) ≤ (p' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt_p
    have hsep : 2 * ((p : ℝ) * subdivStep tLocal n) + subdivStep tLocal n <
        2 * ((p' : ℝ) * subdivStep tLocal n) := by
      have : (2 * (p : ℝ) + 1) * subdivStep tLocal n < (2 * (p' : ℝ)) * subdivStep tLocal n :=
        mul_lt_mul_of_pos_right (by push_cast at hp1; linarith) hstep
      linarith
    linarith [h2.2, h2'.1]
  · have hp1 : ((p' + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt_p
    have hsep : 2 * ((p' : ℝ) * subdivStep tLocal n) + subdivStep tLocal n <
        2 * ((p : ℝ) * subdivStep tLocal n) := by
      have : (2 * (p' : ℝ) + 1) * subdivStep tLocal n < (2 * (p : ℝ)) * subdivStep tLocal n :=
        mul_lt_mul_of_pos_right (by push_cast at hp1; linarith) hstep
      linarith
    linarith [h2'.2, h2.1]

/-- Erratum for Equation (5.8) (`JL83.tex:870-874`): the paper misprints
$\mathscr{C}_p(n) \cup \mathscr{C}_{p'}(n) = \emptyset$ in place of
$\mathscr{C}_p(n) \cap \mathscr{C}_{p'}(n) = \emptyset$. Because every $\zeta$-Platonic cube
surface is nonempty when $t_n \le t_{n+1}$, their union is never empty. -/
theorem not_eq_5_8_printed_union (tLocal : ℕ → ℝ) (n p p' : ℕ) (hle : tLocal n ≤ tLocal (n + 1)) :
    zetaPlatonicCube tLocal n p ∪ zetaPlatonicCube tLocal n p' ≠ ∅ := by
  have hne : (zetaPlatonicCube tLocal n p).Nonempty := by
    rw [zetaPlatonicCube_def]
    exact platonicCubeSurface_nonempty (subdivStep_nonneg hle)
  exact (hne.mono Set.subset_union_left).ne_empty

/-- Orthogonal projection property (eq. (5.9)): for $p < q(n)$ and $t_n < t_{n+1}$,
$[\mathscr{C}_{p+1}(n)]_\perp \subset \mathcal{A}_2(n)$. -/
theorem projTY_zetaPlatonicCube_subset_signalRectA2 {tLocal : ℕ → ℝ} {n : ℕ}
    (hlt : tLocal n < tLocal (n + 1)) {p : ℕ} (hp : p < squareCountQ tLocal n) :
    projTY '' zetaPlatonicCube tLocal n p ⊆ signalRectA2 tLocal n := by
  rintro _ ⟨v, hv, rfl⟩
  have hstep : 0 < subdivStep tLocal n := subdivStep_pos hlt
  have h0 := platonicCubeSurface_coord_bounds (by simpa only [zetaPlatonicCube_def] using hv) 0
  have h1 := platonicCubeSurface_coord_bounds (by simpa only [zetaPlatonicCube_def] using hv) 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, gridHeightPoint_def] at h0 h1
  rw [signalRectA2_def, mem_rect2D_iff, projTY_def]
  refine ⟨⟨h0.1, ?_⟩, ⟨?_, ?_⟩⟩
  · have h6 : subdivStep tLocal n ≤ tLocal (n + 1) - tLocal n := by
      rw [subdivStep_def]
      linarith
    linarith [h0.2]
  · exact le_trans (mul_nonneg (Nat.cast_nonneg p) (le_of_lt hstep)) h1.1
  · have hp1 : ((p + 1 : ℕ) : ℝ) ≤ (squareCountQ tLocal n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hp
    have hrem := (hardyZ_sq_sub_subdivStep_mul_q_bound hlt).1
    have hmul : ((p + 1 : ℕ) : ℝ) * subdivStep tLocal n ≤
        (squareCountQ tLocal n : ℝ) * subdivStep tLocal n :=
      mul_le_mul_of_nonneg_right hp1 (le_of_lt hstep)
    push_cast at hmul
    linarith [h1.2]

/-- Localization property (eq. (5.7)): for $p < q(n)$ and $t_n < t_{n+1}$,
$\mathscr{C}_{p+1}(n) \subset \mathcal{A}_2(n) \times [0, +\infty)$. -/
theorem zetaPlatonicCube_subset_signalRectA2_prod {tLocal : ℕ → ℝ} {n : ℕ}
    (hlt : tLocal n < tLocal (n + 1)) {p : ℕ} (hp : p < squareCountQ tLocal n) :
    zetaPlatonicCube tLocal n p ⊆
      {v : EuclideanSpace ℝ (Fin 3) | projTY v ∈ signalRectA2 tLocal n ∧ 0 ≤ v 2} := by
  intro v hv
  refine ⟨projTY_zetaPlatonicCube_subset_signalRectA2 hlt hp ⟨v, hv, rfl⟩, ?_⟩
  have h2 := platonicCubeSurface_coord_bounds (by simpa only [zetaPlatonicCube_def] using hv) 2
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, gridHeightPoint_def] at h2
  have hnn : 0 ≤ 2 * ((p : ℝ) * subdivStep tLocal n) :=
    mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg p) (subdivStep_nonneg (le_of_lt hlt)))
  exact le_trans hnn h2.1

/-- Surface area of each $\zeta$-Platonic cube $\mathscr{C}_{p+1}(n)$ via `μHE[2]`:
$|\mathscr{C}_{p+1}(n)| = 6 \alpha_n^2 = \frac{1}{6}(t_{n+1} - t_n)^2$. -/
theorem surfaceArea3D_zetaPlatonicCube {tLocal : ℕ → ℝ} {n : ℕ} (hle : tLocal n ≤ tLocal (n + 1))
    (p : ℕ) :
    surfaceArea3D (zetaPlatonicCube tLocal n p) = 6 * subdivStep tLocal n ^ 2 := by
  rw [zetaPlatonicCube_def]
  exact surfaceArea3D_platonicCubeSurface (subdivStep_nonneg hle)

/-- Area conservation (eq. (5.5)):
$|\mathscr{C}_{p+1}(n)| = \sum_{r=1}^6 |\mathcal{A}_3^{r,p+1}(n)|$. -/
theorem zetaPlatonicCube_area_eq_sum_subSquareA3 {tLocal : ℕ → ℝ} {n : ℕ}
    (hle : tLocal n ≤ tLocal (n + 1)) (p : ℕ) :
    surfaceArea3D (zetaPlatonicCube tLocal n p) =
      ∑ r : Fin 6, area2D (subSquareA3 tLocal n r p) := by
  rw [surfaceArea3D_zetaPlatonicCube hle p]
  simp only [area2D_subSquareA3 hle, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, subdivStep_def]
  ring

/-- Total cube-surface area identity (eq. (5.11)):
$\sum_{p=0}^{q(n)-1} |\mathscr{C}_{p+1}(n)| = q(n) |\mathscr{C}_1(n)| = |\mathcal{A}_3(n)|$. -/
theorem squareCountQ_mul_zetaPlatonicCube_area_eq_area2D_A3 {tLocal : ℕ → ℝ} {n : ℕ}
    (hle : tLocal n ≤ tLocal (n + 1)) :
    (∑ p ∈ Finset.range (squareCountQ tLocal n), surfaceArea3D (zetaPlatonicCube tLocal n p)) =
      (squareCountQ tLocal n : ℝ) * surfaceArea3D (zetaPlatonicCube tLocal n 0) ∧
    (squareCountQ tLocal n : ℝ) * surfaceArea3D (zetaPlatonicCube tLocal n 0) =
      area2D (squareUnionA3 tLocal n) := by
  constructor
  · have hterm : ∀ p ∈ Finset.range (squareCountQ tLocal n),
        surfaceArea3D (zetaPlatonicCube tLocal n p) = 6 * subdivStep tLocal n ^ 2 :=
      fun p _ ↦ surfaceArea3D_zetaPlatonicCube hle p
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      surfaceArea3D_zetaPlatonicCube hle 0]
  · rw [surfaceArea3D_zetaPlatonicCube hle 0, area2D_squareUnionA3 hle, subdivStep_def]
    ring

/-! ### 2. Theorems 2–5, Corollary 1, and Lemma 2 -/

/-- **Theorem 2** (`mydef12`, eq. (5.12)): for every admissible cutoff $\mu$, the
$\zeta$-Platonic cube form of the almost linear formula holds:
$\sum_{T < t_n < \overset{1}{T}(T)} q(n) |\mathscr{C}_1(n)| \sim (1 - c) T$ as $T \to \infty$. -/
theorem theorem2_zetaPlatonicCube_sum_isEquivalent {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) :
    (fun T : ℝ ↦
      ∑ n ∈ Finset.Icc 1 (localGramCount μ T),
        (squareCountQ (localGramPoint T) n : ℝ) *
          surfaceArea3D (zetaPlatonicCube (localGramPoint T) n 0)) ~[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * T := by
  have h1 := theorem1_squareUnionA3_sum_isEquivalent hμ
  refine h1.congr_left ?_
  filter_upwards [eventually_localGram_partition hμ] with T ⟨_, _, _, _, _, _, _, _, hmono⟩
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact (squareCountQ_mul_zetaPlatonicCube_area_eq_area2D_A3
    (le_of_lt (hmono (Nat.lt_succ_self n)))).2.symm

/-- **Theorem 3** (`mydef13`, eq. (5.14)): for every admissible cutoff $\mu$, the
$\zeta$-Platonic cube form of the first $\zeta$-functional holds:
$\lim_{\tau \to \infty} \frac{1}{\tau}
\sum_{t_n > \frac{x}{1-c}\tau}^{t_n < [\frac{x}{1-c}\tau]^1} q(n) |\mathscr{C}_1(n)| = x$
for every fixed $x > 0$. -/
theorem theorem3_zetaPlatonicCube_functional {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun τ : ℝ ↦
        (1 / τ) *
          ∑ n ∈ Finset.Icc 1 (localGramCount μ (x / (1 - Real.eulerMascheroniConstant) * τ)),
            (squareCountQ (localGramPoint (x / (1 - Real.eulerMascheroniConstant) * τ)) n : ℝ) *
              surfaceArea3D
                (zetaPlatonicCube
                  (localGramPoint (x / (1 - Real.eulerMascheroniConstant) * τ)) n 0))
      atTop (nhds x) := by
  have hthm2 := theorem2_zetaPlatonicCube_sum_isEquivalent hμ
  have hc_pos := one_sub_eulerMascheroniConstant_pos
  have hc_ne := one_sub_eulerMascheroniConstant_ne_zero
  have hdiv_tendsto :
      Tendsto
        (fun T : ℝ ↦
          (∑ n ∈ Finset.Icc 1 (localGramCount μ T),
            (squareCountQ (localGramPoint T) n : ℝ) *
              surfaceArea3D (zetaPlatonicCube (localGramPoint T) n 0)) /
            ((1 - Real.eulerMascheroniConstant) * T))
        atTop (nhds 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp hthm2
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact mul_ne_zero hc_ne (ne_of_gt hT)
  have hscale_atTop :
      Tendsto (fun τ : ℝ ↦ x / (1 - Real.eulerMascheroniConstant) * τ) atTop atTop :=
    Tendsto.const_mul_atTop (div_pos hx hc_pos) tendsto_id
  have hcomp := (hdiv_tendsto.comp hscale_atTop).const_mul x
  rw [mul_one] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  simp only [Function.comp_def]
  field_simp [hc_ne, hτ_ne]

/-- **Corollary 1** (`mydef41`, eq. (5.15)): for every admissible cutoff $\mu$ and every Fermat
rational $\frac{a^m + b^m}{c^m}$ ($a, b, c \ge 1$, $m \in \mathbb{N}$, in particular $m \ge 3$),
$\lim_{\tau \to \infty} \frac{1}{\tau} \sum q(n) |\mathscr{C}_1(n)| = \frac{a^m + b^m}{c^m}$. -/
theorem corollary1_zetaPlatonicCube_fermatRational {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (m : ℕ) :
    Tendsto
      (fun τ : ℝ ↦
        (1 / τ) *
          ∑ n ∈ Finset.Icc 1
              (localGramCount μ (fermatRational a b c m / (1 - Real.eulerMascheroniConstant) * τ)),
            (squareCountQ
              (localGramPoint
                (fermatRational a b c m / (1 - Real.eulerMascheroniConstant) * τ)) n : ℝ) *
              surfaceArea3D
                (zetaPlatonicCube
                  (localGramPoint
                    (fermatRational a b c m / (1 - Real.eulerMascheroniConstant) * τ)) n 0))
      atTop (nhds (fermatRational a b c m)) :=
  theorem3_zetaPlatonicCube_functional hμ (fermatRational_pos ha hb hc m)

/-- The $\zeta$-Platonic cube Fermat–Wiles condition (eq. (5.16)): for every Fermat rational
$\frac{a^m + b^m}{c^m}$ ($a, b, c \ge 1$, $m \ge 3$), the $\zeta$-Platonic cube functional limit
is not equal to $1$. -/
def ZetaPlatonicCubeFermatWilesCondition (μ : ℝ → ℝ) : Prop :=
  ∀ a b c m : ℕ, 0 < a → 0 < b → 0 < c → 3 ≤ m →
    ¬ Tendsto
      (fun τ : ℝ ↦
        (1 / τ) *
          ∑ n ∈ Finset.Icc 1
              (localGramCount μ (fermatRational a b c m / (1 - Real.eulerMascheroniConstant) * τ)),
            (squareCountQ
              (localGramPoint
                (fermatRational a b c m / (1 - Real.eulerMascheroniConstant) * τ)) n : ℝ) *
              surfaceArea3D
                (zetaPlatonicCube
                  (localGramPoint
                    (fermatRational a b c m / (1 - Real.eulerMascheroniConstant) * τ)) n 0))
      atTop (nhds 1)

/-- Unfolding equivalence for `ZetaPlatonicCubeFermatWilesCondition`. -/
@[simp]
theorem zetaPlatonicCubeFermatWilesCondition_iff (μ : ℝ → ℝ) :
    ZetaPlatonicCubeFermatWilesCondition μ ↔
      ∀ a b c m : ℕ, 0 < a → 0 < b → 0 < c → 3 ≤ m →
        ¬ Tendsto
          (fun τ : ℝ ↦
            (1 / τ) *
              ∑ n ∈ Finset.Icc 1
                  (localGramCount μ
                    (fermatRational a b c m / (1 - Real.eulerMascheroniConstant) * τ)),
                (squareCountQ
                  (localGramPoint
                    (fermatRational a b c m / (1 - Real.eulerMascheroniConstant) * τ)) n : ℝ) *
                  surfaceArea3D
                    (zetaPlatonicCube
                      (localGramPoint
                        (fermatRational a b c m /
                          (1 - Real.eulerMascheroniConstant) * τ)) n 0))
          atTop (nhds 1) := by
  rw [ZetaPlatonicCubeFermatWilesCondition]

/-- **Theorem 4, Equivalence Form** (`mydef14`, eq. (5.16)): for every admissible cutoff $\mu$,
the $\zeta$-Platonic cube condition (eq. (5.16)) is equivalent to Fermat's Last Theorem
(`FermatLastTheorem`). -/
theorem theorem4_zetaPlatonicCube_fermatWiles_equiv {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) :
    ZetaPlatonicCubeFermatWilesCondition μ ↔ FermatLastTheorem := by
  rw [zetaPlatonicCubeFermatWilesCondition_iff, FermatLastTheorem]
  constructor
  · intro hzeta m hm a b c ha hb hc heq
    apply hzeta a b c m (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)
      (Nat.pos_of_ne_zero hc) hm
    have hlim := corollary1_zetaPlatonicCube_fermatRational hμ
      (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hc) m
    have h1 : fermatRational a b c m = 1 :=
      (fermatRational_eq_one_iff (Nat.pos_of_ne_zero hc) m).mpr heq
    convert hlim using 2
    exact h1.symm
  · intro hflt a b c m ha hb hc hm hlim1
    have hlim := corollary1_zetaPlatonicCube_fermatRational hμ ha hb hc m
    have h1 : fermatRational a b c m = 1 := tendsto_nhds_unique hlim hlim1
    have heq : a ^ m + b ^ m = c ^ m := (fermatRational_eq_one_iff hc m).mp h1
    exact hflt m hm a b c (Nat.ne_of_gt ha) (Nat.ne_of_gt hb) (Nat.ne_of_gt hc) heq

/-- **Theorem 4, Conditional Form** (`mydef14`, eq. (5.16)): assuming `FermatLastTheorem`,
the $\zeta$-Platonic cube Fermat–Wiles condition holds for every admissible cutoff $\mu$. -/
theorem theorem4_zetaPlatonicCube_fermatWiles {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) (hflt : FermatLastTheorem) :
    ZetaPlatonicCubeFermatWilesCondition μ :=
  (theorem4_zetaPlatonicCube_fermatWiles_equiv hμ).mpr hflt

/-- **Lemma 2** (`mydef52`, eq. (5.18)): for every admissible cutoff $\mu$,
$\sum_{n=1}^{N(T)} \frac{q(n)}{N(T)} |\mathscr{C}_1(n)| \sim 2\pi$ as $T \to \infty$. -/
theorem lemma2_zetaPlatonicCube_normalized_sum_isEquivalent {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) :
    (fun T : ℝ ↦
      ∑ n ∈ Finset.Icc 1 (localGramCount μ T),
        ((squareCountQ (localGramPoint T) n : ℝ) / (localGramCount μ T : ℝ)) *
          surfaceArea3D (zetaPlatonicCube (localGramPoint T) n 0)) ~[atTop]
      fun _ : ℝ ↦ 2 * Real.pi := by
  have hthm2 := theorem2_zetaPlatonicCube_sum_isEquivalent hμ
  have hN := localGramCount_isEquivalent hμ
  have hdiv := Asymptotics.IsEquivalent.div hthm2 hN
  have hc_ne := one_sub_eulerMascheroniConstant_ne_zero
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hfactor : ∀ᶠ T : ℝ in atTop,
      ((1 - Real.eulerMascheroniConstant) * T) /
        (((1 - Real.eulerMascheroniConstant) / (2 * Real.pi)) * T) = 2 * Real.pi := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hT_ne : T ≠ 0 := ne_of_gt hT
    field_simp [hc_ne, hpi_ne, hT_ne]
  have hsum_eq : ∀ T : ℝ,
      (∑ n ∈ Finset.Icc 1 (localGramCount μ T),
        ((squareCountQ (localGramPoint T) n : ℝ) / (localGramCount μ T : ℝ)) *
          surfaceArea3D (zetaPlatonicCube (localGramPoint T) n 0)) =
      (∑ n ∈ Finset.Icc 1 (localGramCount μ T),
        (squareCountQ (localGramPoint T) n : ℝ) *
          surfaceArea3D (zetaPlatonicCube (localGramPoint T) n 0)) /
        (localGramCount μ T : ℝ) := by
    intro T
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  exact (hdiv.congr_right hfactor).congr_left (Eventually.of_forall fun T ↦ (hsum_eq T).symm)

/-- Reference Platonic cube $\mathscr{C}[\sqrt{\pi/3}] \subset O^1_{tyz}$ of edge length
$a = \sqrt{\pi/3}$ (eq. (5.19)). -/
noncomputable def referencePlatonicCube : Set (EuclideanSpace ℝ (Fin 3)) :=
  platonicCubeSurface 0 (Real.sqrt (Real.pi / 3))

/-- Defining formula for `referencePlatonicCube`. -/
theorem referencePlatonicCube_def :
    referencePlatonicCube = platonicCubeSurface 0 (Real.sqrt (Real.pi / 3)) := by
  rw [referencePlatonicCube]

/-- Inclusion $\mathscr{C}[\sqrt{\pi/3}] \subset O^1_{tyz}$. -/
theorem referencePlatonicCube_subset_positiveOctant :
    referencePlatonicCube ⊆ positiveOctant3D := by
  rw [referencePlatonicCube_def]
  exact platonicCubeSurface_subset_positiveOctant (mem_positiveOctant3D_iff.mpr fun _ ↦ le_rfl)

/-- Exact 2D Hausdorff surface area $|\mathscr{C}[\sqrt{\pi/3}]| = 2\pi$ (eq. (5.19)). -/
theorem referencePlatonicCube_area :
    surfaceArea3D referencePlatonicCube = 2 * Real.pi := by
  rw [referencePlatonicCube_def,
    surfaceArea3D_platonicCubeSurface (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]
  ring

/-- **Theorem 5, Asymptotic Decomposition** (`mydef15`, eq. (5.20)): for every admissible cutoff
$\mu$,
$|\mathscr{C}[\sqrt{\pi/3}]| \sim \sum_{n=1}^{N(T)} \frac{q(n)}{N(T)} |\mathscr{C}_1(n)|$ as
$T \to \infty$. -/
theorem theorem5_platonicCube_asymptotic_decomposition {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) :
    (fun _ : ℝ ↦ surfaceArea3D referencePlatonicCube) ~[atTop]
      fun T : ℝ ↦
        ∑ n ∈ Finset.Icc 1 (localGramCount μ T),
          ((squareCountQ (localGramPoint T) n : ℝ) / (localGramCount μ T : ℝ)) *
            surfaceArea3D (zetaPlatonicCube (localGramPoint T) n 0) := by
  have hlem2 := lemma2_zetaPlatonicCube_normalized_sum_isEquivalent hμ
  have hconst : (fun _ : ℝ ↦ surfaceArea3D referencePlatonicCube) = fun _ : ℝ ↦ 2 * Real.pi :=
    funext fun _ ↦ referencePlatonicCube_area
  rw [hconst]
  exact hlem2.symm

/-- **Theorem 5, Infinitesimal Edge Asymptotic** (`mydef15`, eq. (5.20)): for any $T$-dependent
local index family $n : \mathbb{R} \to \mathbb{N}$ (e.g., constant $n$, $n = N(T)$, or any good
index witness), the edge length
$\alpha_{n(T)}(T) = \frac{1}{6}(t_{\nu+n(T)+1} - t_{\nu+n(T)})$ of the $\zeta$-Platonic cubes
satisfies $\alpha_{n(T)}(T) \sim \frac{\pi}{3 \ln t_{\nu+n(T)}}$ as $T \to \infty$. -/
theorem theorem5_zetaPlatonicCube_edge_asymp (idx : ℝ → ℕ) :
    (fun T : ℝ ↦ subdivStep (localGramPoint T) (idx T)) ~[atTop]
      fun T : ℝ ↦ Real.pi / (3 * Real.log (localGramPoint T (idx T))) := by
  have h1 := Asymptotics.IsEquivalent.mul
    (Asymptotics.IsEquivalent.refl (u := fun _ ↦ (1 / 6 : ℝ)))
    (localGramPoint_succ_sub_isEquivalent_div_log_local idx)
  refine (h1.congr_left ?_).congr_right ?_
  · exact Eventually.of_forall fun T ↦ (subdivStep_def (localGramPoint T) (idx T)).symm
  · exact Eventually.of_forall fun T ↦ by dsimp only [Pi.mul_apply]; ring

/-- **Theorem 5, Uniform Infinitesimal Edge Asymptotic** (`mydef15`, eq. (5.20)): for every
$\varepsilon > 0$, eventually as $T \to \infty$, uniformly for all $n \in \mathbb{N}$ (in
particular $n = 1, \dots, N(T)$),
$|\alpha_n(T) - \frac{\pi}{3 \ln t_{\nu+n}}| \le \varepsilon \frac{\pi}{3 \ln t_{\nu+n}}$. -/
theorem theorem5_zetaPlatonicCube_edge_asymp_uniform :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ n : ℕ,
      |subdivStep (localGramPoint T) n - Real.pi / (3 * Real.log (localGramPoint T n))| ≤
        ε * (Real.pi / (3 * Real.log (localGramPoint T n))) := by
  intro ε hε
  filter_upwards [localGramPoint_succ_sub_uniform_div_log_local ε hε] with T hU n
  rw [subdivStep_def]
  have hid1 : (1 / 6 : ℝ) * (localGramPoint T (n + 1) - localGramPoint T n) -
      Real.pi / (3 * Real.log (localGramPoint T n)) =
      (1 / 6 : ℝ) * ((localGramPoint T (n + 1) - localGramPoint T n) -
        2 * Real.pi / Real.log (localGramPoint T n)) := by ring
  have hid2 : Real.pi / (3 * Real.log (localGramPoint T n)) =
      (1 / 6 : ℝ) * (2 * Real.pi / Real.log (localGramPoint T n)) := by ring
  rw [hid1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), hid2]
  calc
    (1 / 6 : ℝ) * |(localGramPoint T (n + 1) - localGramPoint T n) -
        2 * Real.pi / Real.log (localGramPoint T n)|
      ≤ (1 / 6 : ℝ) * (ε * (2 * Real.pi / Real.log (localGramPoint T n))) :=
        mul_le_mul_of_nonneg_left (hU n) (by norm_num)
    _ = ε * ((1 / 6 : ℝ) * (2 * Real.pi / Real.log (localGramPoint T n))) := by ring

/-- **Theorem 5, Uniform Edge Asymptotic vs $\ln T$** (`mydef15`, eq. (5.20)): for every
admissible cutoff $\mu$ and $\varepsilon > 0$, eventually as $T \to \infty$, uniformly across all
$n \in \{1, \dots, N(T)\}$,
$|\alpha_n(T) - \frac{\pi}{3 \ln T}| \le \varepsilon \frac{\pi}{3 \ln T}$. -/
theorem theorem5_zetaPlatonicCube_edge_asymp_uniform_log {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ n ∈ Finset.Icc 1 (localGramCount μ T),
      |subdivStep (localGramPoint T) n - Real.pi / (3 * Real.log T)| ≤
        ε * (Real.pi / (3 * Real.log T)) := by
  intro ε hε
  filter_upwards [localGramPoint_succ_sub_uniform_div_log hμ ε hε] with T hU n hn
  rw [subdivStep_def]
  have hid1 : (1 / 6 : ℝ) * (localGramPoint T (n + 1) - localGramPoint T n) -
      Real.pi / (3 * Real.log T) =
      (1 / 6 : ℝ) * ((localGramPoint T (n + 1) - localGramPoint T n) -
        2 * Real.pi / Real.log T) := by ring
  have hid2 : Real.pi / (3 * Real.log T) =
      (1 / 6 : ℝ) * (2 * Real.pi / Real.log T) := by ring
  rw [hid1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), hid2]
  calc
    (1 / 6 : ℝ) * |(localGramPoint T (n + 1) - localGramPoint T n) - 2 * Real.pi / Real.log T|
      ≤ (1 / 6 : ℝ) * (ε * (2 * Real.pi / Real.log T)) :=
        mul_le_mul_of_nonneg_left (hU n hn) (by norm_num)
    _ = ε * ((1 / 6 : ℝ) * (2 * Real.pi / Real.log T)) := by ring

/-! ### 3. Joint intended-domain non-vacuity and geometric consistency checks -/

/-- Non-vacuity of the $\zeta$-Platonic cube geometric and area-conservation construction: for
any nondegenerate step $t_n < t_{n+1}$ with $0 \le t_n$, the cubes $\mathscr{C}_{p+1}(n)$ lie in
$O^1_{tyz}$, are pairwise disjoint, project into $\mathcal{A}_2(n)$, and satisfy
$q(n)|\mathscr{C}_1(n)| = |\mathcal{A}_3(n)|$ under `μHE[2]`. -/
theorem zetaPlatonicCube_geometric_consistency {tLocal : ℕ → ℝ} {n : ℕ}
    (ht0 : 0 ≤ tLocal n) (hlt : tLocal n < tLocal (n + 1)) :
    (∀ p : ℕ, zetaPlatonicCube tLocal n p ⊆ positiveOctant3D) ∧
    (∀ p p' : ℕ, p ≠ p' →
      Disjoint (zetaPlatonicCube tLocal n p) (zetaPlatonicCube tLocal n p')) ∧
    (∀ p < squareCountQ tLocal n,
      projTY '' zetaPlatonicCube tLocal n p ⊆ signalRectA2 tLocal n) ∧
    (squareCountQ tLocal n : ℝ) * surfaceArea3D (zetaPlatonicCube tLocal n 0) =
      area2D (squareUnionA3 tLocal n) :=
  ⟨fun p ↦ zetaPlatonicCube_subset_positiveOctant ht0 (le_of_lt hlt) p,
   fun _ _ hne ↦ zetaPlatonicCube_disjoint hlt hne,
   fun _ hp ↦ projTY_zetaPlatonicCube_subset_signalRectA2 hlt hp,
   (squareCountQ_mul_zetaPlatonicCube_area_eq_area2D_A3 (le_of_lt hlt)).2⟩

/-- Joint intended-domain non-vacuity witness on the canonical cutoff
`RiemannZeta.standardLadderCutoff` ($\mu(y) = 8 y \ln y$): verifies admissibility, non-vacuous
local Gram grids with $N(T) \ge 1$ and $T$-dependent good indices ($q(n(T)) \ge 1$) with strictly
positive cube surface area `surfaceArea3D (zetaPlatonicCube (localGramPoint T) n 0) > 0`,
edge asymptotic along the $T$-dependent good-index family, and Theorem 4. -/
theorem standardLadderCutoff_joint_nonvacuity :
    RiemannZeta.IsAdmissibleLadderCutoff RiemannZeta.standardLadderCutoff ∧
    (∀ᶠ T : ℝ in atTop,
      1 ≤ localGramCount RiemannZeta.standardLadderCutoff T ∧
      ∃ n ∈ Finset.Icc 1 (localGramCount RiemannZeta.standardLadderCutoff T),
        1 ≤ squareCountQ (localGramPoint T) n ∧
        0 < surfaceArea3D (zetaPlatonicCube (localGramPoint T) n 0) ∧
        (zetaPlatonicCube (localGramPoint T) n 0).Nonempty ∧
        (zetaPlatonicCube (localGramPoint T) n 0 ⊆ positiveOctant3D) ∧
        (projTY '' zetaPlatonicCube (localGramPoint T) n 0 ⊆
          signalRectA2 (localGramPoint T) n)) ∧
    (∃ idx : ℝ → ℕ,
      (∀ᶠ T : ℝ in atTop,
        idx T ∈ Finset.Icc 1 (localGramCount RiemannZeta.standardLadderCutoff T) ∧
        1 ≤ squareCountQ (localGramPoint T) (idx T)) ∧
      ((fun T : ℝ ↦ subdivStep (localGramPoint T) (idx T)) ~[atTop]
        fun T : ℝ ↦ Real.pi / (3 * Real.log (localGramPoint T (idx T))))) ∧
    (ZetaPlatonicCubeFermatWilesCondition RiemannZeta.standardLadderCutoff ↔
      FermatLastTheorem) := by
  have hμ : RiemannZeta.IsAdmissibleLadderCutoff RiemannZeta.standardLadderCutoff :=
    RiemannZeta.isAdmissibleLadderCutoff_standard
  classical
  let idxGood : ℝ → ℕ := fun T ↦
    if h : ∃ n ∈ Finset.Icc 1 (localGramCount RiemannZeta.standardLadderCutoff T),
        1 ≤ squareCountQ (localGramPoint T) n then
      Classical.choose h
    else
      1
  have hidx_good : ∀ᶠ T : ℝ in atTop,
      idxGood T ∈ Finset.Icc 1 (localGramCount RiemannZeta.standardLadderCutoff T) ∧
      1 ≤ squareCountQ (localGramPoint T) (idxGood T) := by
    filter_upwards [eventually_exists_goodIndex hμ] with T ⟨_, n, hn, _, hqn⟩
    have hex : ∃ m ∈ Finset.Icc 1 (localGramCount RiemannZeta.standardLadderCutoff T),
        1 ≤ squareCountQ (localGramPoint T) m := ⟨n, hn, hqn⟩
    dsimp only [idxGood]
    split_ifs
    exact Classical.choose_spec hex
  refine ⟨hμ, ?_, ⟨idxGood, hidx_good, theorem5_zetaPlatonicCube_edge_asymp idxGood⟩,
    theorem4_zetaPlatonicCube_fermatWiles_equiv hμ⟩
  filter_upwards [eventually_localGram_partition hμ,
    eventually_exists_goodIndex hμ] with
    T ⟨_, hN1, h36, _, _, _, _, _, hmono⟩ ⟨_, n, hn_mem, _, hqn⟩
  have htn_nn : 0 ≤ localGramPoint T n := by
    have := hmono.monotone (Nat.zero_le n)
    linarith
  have hlt : localGramPoint T n < localGramPoint T (n + 1) := hmono (Nat.lt_succ_self n)
  have hstep_pos : 0 < subdivStep (localGramPoint T) n := subdivStep_pos hlt
  have harea_pos : 0 < surfaceArea3D (zetaPlatonicCube (localGramPoint T) n 0) := by
    rw [surfaceArea3D_zetaPlatonicCube hlt.le 0]
    positivity
  have hne : (zetaPlatonicCube (localGramPoint T) n 0).Nonempty := by
    rw [zetaPlatonicCube_def]
    exact platonicCubeSurface_nonempty hstep_pos.le
  refine ⟨hN1, n, hn_mem, hqn, harea_pos, hne,
    zetaPlatonicCube_subset_positiveOctant htn_nn hlt.le 0,
    projTY_zetaPlatonicCube_subset_signalRectA2 hlt hqn⟩

end

end Papers.arxiv_2610_37723
