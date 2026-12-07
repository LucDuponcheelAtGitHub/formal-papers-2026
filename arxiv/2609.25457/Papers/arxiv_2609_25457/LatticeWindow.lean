module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2609_25457.Basic

import TauCeti.Analysis.Normed.Lp.PiLp

/-!
# $\ell_q$ Norms, Lattice Windows, and Nearest-Neighbor Lattice Graphs

Formalizes the $\ell_q$ norms, distances, finite windows $P_{d,q}(R)$, window counts $N_{d,q}(R)$,
nearest-neighbor lattice graph on $\mathbb{Z}^d$, induced subgraphs, and connectivity of windows
from Section 1 of Francesco Cellarosi, *Density of large holes among power-free lattice points*
(`arXiv:2609.25457v2`, `power_free_lattice_holes_v56.tex`),
under standard Lean axioms.

## Main declarations

- **$\ell_q$ norms & distances**: `lqNorm`, `lqNorm_top`, `lqNorm_of_ne_top`, `lqNorm_one`,
  `lqNorm_two`, `lqNorm_nonneg`, `lqNorm_neg`, `lqNorm_intCast_eq`, `lqNorm_add_le`,
  `lqNorm_top_le_lqNorm`, `lqNorm_le_one`, `lqNorm_antitone`, `lqDist`, `lqSetDist`,
  `lqSetDist_gt_iff`.
- **Windows**: `windowFinset`, `window`, `windowCount`, `mem_windowFinset_iff`, `mem_window_iff`,
  `windowFinset_mono_q`, `windowFinset_mono_R`, `zero_mem_windowFinset`.
- **Lattice graph**: `latticeGraph`, `latticeGraph_adj_iff_pm_single`,
  `latticeGraph_adj_iff_lqNorm_two`, `latticeGraph_adj_iff_lqDist_two`, `inducedLatticeGraph`,
  `window_preconnected`.

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{def:representatives}` (`\label{eq:window}`, nearest-neighbor adjacency, window
  connectivity): `lqNorm`, `lqDist`, `lqSetDist`, `windowFinset`, `window`, `windowCount`,
  `latticeGraph`, `latticeGraph_adj_iff_lqNorm_two`, `inducedLatticeGraph`,
  `window_preconnected`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25457

open Filter Finset
open scoped ENNReal

/-! ### $\ell_q$ norms, distances, and windows -/

section LqNorm

/-- The $\ell_q$ norm on $\mathbb{R}^d$ via Mathlib's `PiLp q (fun _ : Fin d ↦ ℝ)`. -/
noncomputable def lqNorm (d : ℕ) (q : ℝ≥0∞) (x : Fin d → ℝ) : ℝ := ‖WithLp.toLp q x‖

theorem lqNorm_def (d : ℕ) (q : ℝ≥0∞) (x : Fin d → ℝ) : lqNorm d q x = ‖WithLp.toLp q x‖ := rfl

@[simp, grind =]
theorem lqNorm_top (d : ℕ) (x : Fin d → ℝ) : lqNorm d ⊤ x = ⨆ i : Fin d, |x i| := by
  simp only [lqNorm, PiLp.norm_eq_ciSup, Real.norm_eq_abs]

theorem lqNorm_of_ne_top {d : ℕ} {q : ℝ≥0∞} (hq0 : 0 < q) (hq : q ≠ ⊤) (x : Fin d → ℝ) :
    lqNorm d q x = (∑ i : Fin d, |x i| ^ q.toReal) ^ (1 / q.toReal) := by
  simp only [lqNorm, PiLp.norm_eq_sum (ENNReal.toReal_pos hq0.ne' hq), Real.norm_eq_abs]

@[simp, grind =]
theorem lqNorm_one (d : ℕ) (x : Fin d → ℝ) : lqNorm d 1 x = ∑ i : Fin d, |x i| := by
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  simp only [lqNorm, PiLp.norm_eq_of_L1, Real.norm_eq_abs]

theorem lqNorm_two (d : ℕ) (x : Fin d → ℝ) : lqNorm d 2 x = √(∑ i : Fin d, x i ^ 2) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  simp only [lqNorm, PiLp.norm_eq_of_L2, Real.norm_eq_abs, sq_abs]

theorem lqNorm_nonneg (d : ℕ) (q : ℝ≥0∞) (x : Fin d → ℝ) : 0 ≤ lqNorm d q x :=
  PiLp.norm_nonneg' (WithLp.toLp q x)

@[simp, grind =]
theorem lqNorm_zero (d : ℕ) (q : ℝ≥0∞) : lqNorm d q 0 = 0 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [lqNorm, PiLp.norm_eq_card]
  · rcases eq_or_ne q ⊤ with rfl | hqt
    · simp [lqNorm_top]
    · rw [lqNorm_of_ne_top (pos_iff_ne_zero.mpr hq0) hqt]
      simp [(ENNReal.toReal_pos hq0 hqt).ne']

theorem lqNorm_mono {d : ℕ} (q : ℝ≥0∞) {x y : Fin d → ℝ}
    (h : ∀ i : Fin d, |x i| ≤ |y i|) : lqNorm d q x ≤ lqNorm d q y :=
  PiLp.norm_mono (x := WithLp.toLp q x) (y := WithLp.toLp q y) fun i ↦ by simpa using h i

theorem lqNorm_abs (d : ℕ) (q : ℝ≥0∞) (x : Fin d → ℝ) :
    lqNorm d q (fun i ↦ |x i|) = lqNorm d q x := PiLp.norm_norm (WithLp.toLp q x)

@[simp, grind =]
theorem lqNorm_neg (d : ℕ) (q : ℝ≥0∞) (x : Fin d → ℝ) : lqNorm d q (-x) = lqNorm d q x :=
  le_antisymm (lqNorm_mono q fun i ↦ by simp) (lqNorm_mono q fun i ↦ by simp)

theorem lqNorm_intCast_eq (d : ℕ) (q : ℝ≥0∞) (x : Fin d → ℤ) :
    lqNorm d q (fun i ↦ (x i : ℝ)) = lqNorm d q (fun i ↦ ((x i).natAbs : ℝ)) := by
  rw [← lqNorm_abs, ← lqNorm_abs (x := fun i ↦ ((x i).natAbs : ℝ))]
  congr 1 with i
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Triangle inequality for the $\ell_q$ norm ($1 \le q \le \infty$). -/
theorem lqNorm_add_le {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (x y : Fin d → ℝ) :
    lqNorm d q (x + y) ≤ lqNorm d q x + lqNorm d q y := by
  have : Fact (1 ≤ q) := ⟨hq⟩; exact norm_add_le (WithLp.toLp q x) (WithLp.toLp q y)

/-- Dominance of the $\ell_q$ norm over the $\ell_\infty$ norm ($1 \le q \le \infty$). -/
theorem lqNorm_top_le_lqNorm {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (x : Fin d → ℝ) :
    lqNorm d ⊤ x ≤ lqNorm d q x := by
  have : Fact (1 ≤ q) := ⟨hq⟩; rw [lqNorm_top]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [lqNorm_nonneg]
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact ciSup_le fun i ↦ PiLp.norm_apply_le (WithLp.toLp q x) i

/-- Monotonicity of $\ell_q$ norms: $\|x\|_{q_2} \le \|x\|_{q_1}$ for
$1 \le q_1 \le q_2 \le \infty$. -/
theorem lqNorm_antitone {d : ℕ} {q₁ q₂ : ℝ≥0∞} (hq₁ : 1 ≤ q₁) (hq : q₁ ≤ q₂)
    (x : Fin d → ℝ) : lqNorm d q₂ x ≤ lqNorm d q₁ x := by
  rcases eq_or_ne q₂ ⊤ with rfl | hq₂_top
  · exact lqNorm_top_le_lqNorm hq₁ x
  · have hq₁_top : q₁ ≠ ⊤ := (lt_of_le_of_lt hq (lt_top_iff_ne_top.mpr hq₂_top)).ne
    have hq₁_pos : 0 < q₁ := lt_of_lt_of_le zero_lt_one hq₁
    have hq₂_pos : 0 < q₂ := lt_of_lt_of_le hq₁_pos hq
    have hq₁_rpos : 0 < q₁.toReal := ENNReal.toReal_pos hq₁_pos.ne' hq₁_top
    have hq₂_rpos : 0 < q₂.toReal := ENNReal.toReal_pos hq₂_pos.ne' hq₂_top
    let S := lqNorm d q₁ x
    have hS_nn : 0 ≤ S := lqNorm_nonneg d q₁ x
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · have hx0 : x = 0 := funext fun i ↦ by
        have htop : lqNorm d ⊤ x ≤ 0 := (lqNorm_top_le_lqNorm hq₁ x).trans hS0.symm.le
        rw [lqNorm_top] at htop
        exact abs_eq_zero.mp (le_antisymm
          ((le_ciSup (Set.finite_range _).bddAbove i).trans htop) (abs_nonneg _))
      rw [hx0, lqNorm_zero, lqNorm_zero]
    · have hle_one : ∀ i : Fin d, |x i| / S ≤ 1 := fun i ↦ by
        have htop := lqNorm_top_le_lqNorm hq₁ x
        rw [lqNorm_top] at htop
        exact (div_le_one hS_pos).mpr ((le_ciSup (Set.finite_range _).bddAbove i).trans htop)
      have hterm : ∀ i : Fin d, (|x i| / S) ^ q₂.toReal ≤ (|x i| / S) ^ q₁.toReal := fun i ↦ by
        rcases eq_or_ne (x i) 0 with hxi | hxi
        · simp [hxi, Real.zero_rpow hq₁_rpos.ne', Real.zero_rpow hq₂_rpos.ne']
        · exact Real.rpow_le_rpow_of_exponent_ge (div_pos (abs_pos.mpr hxi) hS_pos)
            (hle_one i) (ENNReal.toReal_mono hq₂_top hq)
      have hS_pow : ∑ i : Fin d, |x i| ^ q₁.toReal = S ^ q₁.toReal := by
        have hdef := lqNorm_of_ne_top hq₁_pos hq₁_top x
        calc ∑ i : Fin d, |x i| ^ q₁.toReal
            = ((∑ i : Fin d, |x i| ^ q₁.toReal) ^ (1 / q₁.toReal)) ^ q₁.toReal := by
                rw [← Real.rpow_mul (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
                  one_div_mul_cancel hq₁_rpos.ne', Real.rpow_one]
          _ = S ^ q₁.toReal := by rw [← hdef]
      have hsum₂ : ∑ i : Fin d, |x i| ^ q₂.toReal ≤ S ^ q₂.toReal := by
        refine (div_le_one (Real.rpow_pos_of_pos hS_pos _)).mp ?_
        calc (∑ i : Fin d, |x i| ^ q₂.toReal) / S ^ q₂.toReal
            = ∑ i : Fin d, (|x i| / S) ^ q₂.toReal := by
                rw [sum_div]
                exact sum_congr rfl fun i _ ↦ (Real.div_rpow (abs_nonneg _) hS_nn _).symm
          _ ≤ ∑ i : Fin d, (|x i| / S) ^ q₁.toReal := sum_le_sum fun i _ ↦ hterm i
          _ = (∑ i : Fin d, |x i| ^ q₁.toReal) / S ^ q₁.toReal := by
                rw [sum_div]; exact sum_congr rfl fun i _ ↦ Real.div_rpow (abs_nonneg _) hS_nn _
          _ = 1 := by rw [hS_pow, div_self (Real.rpow_pos_of_pos hS_pos _).ne']
      rw [lqNorm_of_ne_top hq₂_pos hq₂_top]
      calc (∑ i : Fin d, |x i| ^ q₂.toReal) ^ (1 / q₂.toReal)
          ≤ (S ^ q₂.toReal) ^ (1 / q₂.toReal) :=
              Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum₂
                (one_div_nonneg.mpr hq₂_rpos.le)
        _ = S := by rw [← Real.rpow_mul hS_nn, mul_one_div_cancel hq₂_rpos.ne', Real.rpow_one]

/-- Comparison $\|x\|_q \le \|x\|_1$ ($1 \le q \le \infty$). -/
theorem lqNorm_le_one {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (x : Fin d → ℝ) :
    lqNorm d q x ≤ lqNorm d 1 x := lqNorm_antitone le_rfl hq x

/-- The $\ell_q$ distance between two lattice points $x, y \in \mathbb{Z}^d$. -/
noncomputable def lqDist (d : ℕ) (q : ℝ≥0∞) (x y : Fin d → ℤ) : ℝ :=
  lqNorm d q (fun i ↦ (x i : ℝ) - (y i : ℝ))

theorem lqDist_def (d : ℕ) (q : ℝ≥0∞) (x y : Fin d → ℤ) :
    lqDist d q x y = lqNorm d q (fun i ↦ (x i : ℝ) - (y i : ℝ)) := rfl

@[simp, grind =]
theorem lqDist_self (d : ℕ) (q : ℝ≥0∞) (x : Fin d → ℤ) : lqDist d q x x = 0 := by
  have h : (fun i : Fin d ↦ (x i : ℝ) - (x i : ℝ)) = 0 := funext fun _ ↦ sub_self _
  rw [lqDist, h, lqNorm_zero]

theorem lqDist_comm (d : ℕ) (q : ℝ≥0∞) (x y : Fin d → ℤ) : lqDist d q x y = lqDist d q y x := by
  rw [lqDist, ← lqNorm_neg]; congr 1 with i; simp

theorem lqDist_nonneg (d : ℕ) (q : ℝ≥0∞) (x y : Fin d → ℤ) : 0 ≤ lqDist d q x y :=
  lqNorm_nonneg d q _

/-- Triangle inequality for the $\ell_q$ lattice distance ($1 \le q \le \infty$). -/
theorem lqDist_triangle {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (x y z : Fin d → ℤ) :
    lqDist d q x z ≤ lqDist d q x y + lqDist d q y z := by
  have hsum : (fun i : Fin d ↦ (x i : ℝ) - (z i : ℝ)) =
      (fun i ↦ (x i : ℝ) - (y i : ℝ)) + (fun i ↦ (y i : ℝ) - (z i : ℝ)) := by
    ext i; simp [sub_add_sub_cancel]
  rw [lqDist, hsum]; exact lqNorm_add_le hq _ _

/-- The $\ell_q$ distance $\mathrm{dist}_q(x, A) = \inf_{a \in A} \|x - a\|_q$. -/
noncomputable def lqSetDist (d : ℕ) (q : ℝ≥0∞) (x : Fin d → ℤ) (A : Set (Fin d → ℤ)) : ℝ :=
  sInf ((fun a ↦ lqDist d q x a) '' A)

theorem lqSetDist_def (d : ℕ) (q : ℝ≥0∞) (x : Fin d → ℤ) (A : Set (Fin d → ℤ)) :
    lqSetDist d q x A = sInf ((fun a ↦ lqDist d q x a) '' A) := rfl

theorem lqSetDist_nonneg (d : ℕ) (q : ℝ≥0∞) (x : Fin d → ℤ) (A : Set (Fin d → ℤ)) :
    0 ≤ lqSetDist d q x A :=
  Real.sInf_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ lqDist_nonneg d q x _

theorem lqSetDist_le {d : ℕ} {q : ℝ≥0∞} {x a : Fin d → ℤ} {A : Set (Fin d → ℤ)}
    (ha : a ∈ A) : lqSetDist d q x A ≤ lqDist d q x a :=
  csInf_le ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ lqDist_nonneg d q x _⟩ ⟨a, ha, rfl⟩

/-- For $1 \le q \le \infty$ and nonempty $A \subseteq \mathbb{Z}^d$,
$\mathrm{dist}_q(x, A) > R$ iff $\|x - a\|_q > R$ for all $a \in A$. -/
theorem lqSetDist_gt_iff {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {x : Fin d → ℤ}
    {A : Set (Fin d → ℤ)} (hA : A.Nonempty) (R : ℝ) :
    R < lqSetDist d q x A ↔ ∀ a ∈ A, R < lqDist d q x a := by
  refine ⟨fun hR a ha ↦ hR.trans_le (lqSetDist_le ha), fun hall ↦ ?_⟩
  obtain ⟨a₀, ha₀⟩ := hA
  let M : ℝ := lqDist d q x a₀
  let F : Set (Fin d → ℤ) := {a ∈ A | lqDist d q x a ≤ M}
  have hF_sub : F ⊆ (fun n ↦ x - n) '' boxSet d ⌊M⌋₊ := by
    intro a ha; refine ⟨x - a, ?_, by ext i; simp⟩
    rw [mem_boxSet_iff]; intro i
    have htop := (lqNorm_top_le_lqNorm hq (fun j ↦ (x j : ℝ) - a j)).trans ha.2
    have hi : |(x i : ℝ) - a i| ≤ M := by
      rcases Nat.eq_zero_or_pos d with rfl | _
      · exact i.elim0
      · rw [lqNorm_top] at htop; exact (le_ciSup (Set.finite_range _).bddAbove i).trans htop
    rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hi
    have hi_nat : (x i - a i).natAbs ≤ ⌊M⌋₊ :=
      (Nat.le_floor_iff (lqDist_nonneg d q x a₀)).mpr hi
    dsimp only [Pi.sub_apply]; omega
  have hF_fin : F.Finite := ((boxFinset d ⌊M⌋₊).finite_toSet.image _).subset hF_sub
  let imgF : Finset ℝ := hF_fin.toFinset.image (fun a ↦ lqDist d q x a)
  have himgF_ne : imgF.Nonempty :=
    ⟨lqDist d q x a₀, mem_image_of_mem _ (hF_fin.mem_toFinset.mpr ⟨ha₀, le_rfl⟩)⟩
  obtain ⟨a₁, ha₁_mem, ha₁_eq⟩ := mem_image.mp (imgF.min'_mem himgF_ne)
  have ha₁F : a₁ ∈ F := hF_fin.mem_toFinset.mp ha₁_mem
  have hle_inf : lqDist d q x a₁ ≤ lqSetDist d q x A := by
    refine le_csInf ⟨lqDist d q x a₀, a₀, ha₀, rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    by_cases haM : lqDist d q x a ≤ M
    · rw [ha₁_eq]
      exact Finset.min'_le _ _ (mem_image_of_mem _ (hF_fin.mem_toFinset.mpr ⟨ha, haM⟩))
    · exact ha₁F.2.trans (not_le.mp haM).le
  exact (hall a₁ ha₁F.1).trans_le hle_inf

/-- The finite $\ell_q$-ball window $P_{d,q}(R) = \{n \in \mathbb{Z}^d : \|n\|_q \le R\}$. -/
noncomputable def windowFinset (d : ℕ) (q : ℝ≥0∞) (R : ℝ) : Finset (Fin d → ℤ) := by
  classical
  exact (boxFinset d ⌊R⌋₊).filter (fun n ↦ lqNorm d q (fun i ↦ (n i : ℝ)) ≤ R)

/-- The $\ell_q$-ball window $P_{d,q}(R) \subseteq \mathbb{Z}^d$ as a `Set`. -/
noncomputable def window (d : ℕ) (q : ℝ≥0∞) (R : ℝ) : Set (Fin d → ℤ) :=
  (windowFinset d q R : Set (Fin d → ℤ))

/-- The cardinality $N_{d,q}(R) = \# P_{d,q}(R)$ of the window. -/
noncomputable def windowCount (d : ℕ) (q : ℝ≥0∞) (R : ℝ) : ℕ := (windowFinset d q R).card

theorem windowFinset_def (d : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    windowFinset d q R = @Finset.filter (Fin d → ℤ)
      (fun n ↦ lqNorm d q (fun i ↦ (n i : ℝ)) ≤ R) (Classical.decPred _) (boxFinset d ⌊R⌋₊) := by
  classical rfl

theorem window_def (d : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    window d q R = (windowFinset d q R : Set (Fin d → ℤ)) := rfl

theorem windowCount_def (d : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    windowCount d q R = (windowFinset d q R).card := rfl

@[simp, grind =]
theorem mem_windowFinset_iff {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (R : ℝ) (n : Fin d → ℤ) :
    n ∈ windowFinset d q R ↔ lqNorm d q (fun i ↦ (n i : ℝ)) ≤ R := by
  classical
  simp only [windowFinset, mem_filter, mem_boxFinset_iff_natAbs, and_iff_right_iff_imp]
  intro hnorm i
  have htop := (lqNorm_top_le_lqNorm hq (fun j ↦ (n j : ℝ))).trans hnorm
  have hi : |(n i : ℝ)| ≤ R := by
    rcases Nat.eq_zero_or_pos d with rfl | _
    · exact i.elim0
    · rw [lqNorm_top] at htop; exact (le_ciSup (Set.finite_range _).bddAbove i).trans htop
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hi
  rw [Nat.le_floor_iff ((lqNorm_nonneg d q _).trans hnorm)]; exact_mod_cast hi

@[simp, grind =]
theorem mem_window_iff {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (R : ℝ) (n : Fin d → ℤ) :
    n ∈ window d q R ↔ lqNorm d q (fun i ↦ (n i : ℝ)) ≤ R := by
  rw [window, Finset.mem_coe, mem_windowFinset_iff hq]

/-- Monotonicity of windows in the $\ell_q$ exponent ($1 \le q_1 \le q_2 \le \infty$). -/
theorem windowFinset_mono_q {d : ℕ} {q₁ q₂ : ℝ≥0∞} (hq₁ : 1 ≤ q₁) (hq : q₁ ≤ q₂) (R : ℝ) :
    windowFinset d q₁ R ⊆ windowFinset d q₂ R := fun n hn ↦ by
  rw [mem_windowFinset_iff (hq₁.trans hq)]
  rw [mem_windowFinset_iff hq₁] at hn; exact (lqNorm_antitone hq₁ hq _).trans hn

/-- Monotonicity of windows in the radius $R$. -/
theorem windowFinset_mono_R {d : ℕ} (q : ℝ≥0∞) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    windowFinset d q R₁ ⊆ windowFinset d q R₂ := by
  classical
  intro n hn; simp only [windowFinset, mem_filter] at hn ⊢
  exact ⟨boxFinset_mono (Nat.floor_mono hR) hn.1, hn.2.trans hR⟩

/-- The origin lies in $P_{d,q}(R)$ whenever $R \ge 0$. -/
theorem zero_mem_windowFinset {d : ℕ} {q : ℝ≥0∞} {R : ℝ} (hR : 0 ≤ R) :
    (0 : Fin d → ℤ) ∈ windowFinset d q R := by
  classical
  simp only [windowFinset, mem_filter]
  refine ⟨zero_mem_boxFinset d ⌊R⌋₊, ?_⟩
  have h0 : (fun i : Fin d ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) = 0 := funext fun _ ↦ by simp
  rw [h0, lqNorm_zero]; exact hR

end LqNorm

/-! ### Nearest-neighbor lattice graph and connectivity of windows -/

section LatticeGraph

/-- The nearest-neighbor graph on $\mathbb{Z}^d$, reusing the canonical
`SimpleGraph.intLatticeGraph`. -/
abbrev latticeGraph (d : ℕ) : SimpleGraph (Fin d → ℤ) := SimpleGraph.intLatticeGraph d

theorem latticeGraph_adj_def (d : ℕ) (x y : Fin d → ℤ) :
    (latticeGraph d).Adj x y ↔ ∑ i : Fin d, (x i - y i).natAbs = 1 := by
  rw [latticeGraph, SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
    Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def]
  rfl

private lemma sum_nat_eq_one_iff {ι : Type*} [Fintype ι] {f : ι → ℕ} :
    ∑ i, f i = 1 ↔ ∃ j : ι, f j = 1 ∧ ∀ i ≠ j, f i = 0 := by
  classical
  constructor
  · intro h
    by_cases h0 : ∀ i, f i = 0
    · simp [h0] at h
    · push Not at h0; obtain ⟨j, hj⟩ := h0
      have hsplit := Finset.add_sum_erase Finset.univ f (mem_univ j)
      rw [h] at hsplit
      have hrest0 : ∑ i ∈ Finset.univ.erase j, f i = 0 := by omega
      exact ⟨j, by omega, fun i hij ↦
        (Finset.sum_eq_zero_iff.mp hrest0) i (mem_erase.mpr ⟨hij, mem_univ i⟩)⟩
  · rintro ⟨j, hj, hrest⟩
    rw [Finset.sum_eq_single j (fun i _ hij ↦ hrest i hij) (fun h ↦ absurd (mem_univ j) h), hj]

/-- Nearest-neighbor adjacency holds iff $x - y = \pm e_j$ for some coordinate $j$. -/
theorem latticeGraph_adj_iff_pm_single (d : ℕ) (x y : Fin d → ℤ) :
    (latticeGraph d).Adj x y ↔ ∃ j : Fin d, x - y = Pi.single j 1 ∨ x - y = -Pi.single j 1 := by
  classical
  rw [latticeGraph_adj_def, sum_nat_eq_one_iff]
  constructor
  · rintro ⟨j, hj1, hrest⟩
    refine ⟨j, ?_⟩
    have hj_pm : x j - y j = 1 ∨ x j - y j = -1 := by omega
    rcases hj_pm with h1 | h1
    · left; ext i; by_cases hij : i = j
      · subst hij; simp [h1]
      · have := hrest i hij; simp [Pi.single_eq_of_ne hij]; omega
    · right; ext i; by_cases hij : i = j
      · subst hij; simp [h1]
      · have := hrest i hij; simp [Pi.single_eq_of_ne hij]; omega
  · rintro ⟨j, h | h⟩
    · refine ⟨j, ?_, fun i hij ↦ ?_⟩
      · have := congrFun h j; simp at this; omega
      · have := congrFun h i; simp [Pi.single_eq_of_ne hij] at this; omega
    · refine ⟨j, ?_, fun i hij ↦ ?_⟩
      · have := congrFun h j; simp at this; omega
      · have := congrFun h i; simp [Pi.single_eq_of_ne hij] at this; omega

/-- Nearest-neighbor adjacency holds iff $\|x - y\|_2 = 1$. -/
theorem latticeGraph_adj_iff_lqNorm_two (d : ℕ) (x y : Fin d → ℤ) :
    (latticeGraph d).Adj x y ↔ lqNorm d 2 (fun i ↦ (x i : ℝ) - (y i : ℝ)) = 1 := by
  rw [lqNorm_two, Real.sqrt_eq_iff_eq_sq (sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one, one_pow]
  have hcast : (∑ i : Fin d, ((x i : ℝ) - (y i : ℝ)) ^ 2) =
      (((∑ i : Fin d, (x i - y i).natAbs ^ 2 : ℕ) : ℝ)) := by
    push_cast; refine sum_congr rfl fun i _ ↦ ?_
    rw [← Int.cast_sub, ← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hcast, ← Nat.cast_one, Nat.cast_inj, latticeGraph_adj_def, sum_nat_eq_one_iff,
    sum_nat_eq_one_iff]
  refine ⟨fun ⟨j, hj, hrest⟩ ↦ ⟨j, by simp [hj], fun i hij ↦ by simp [hrest i hij]⟩,
    fun ⟨j, hj, hrest⟩ ↦ ⟨j, ?_, fun i hij ↦ by simpa using hrest i hij⟩⟩
  rcases Nat.lt_trichotomy (x j - y j).natAbs 1 with h0 | h1 | hgt
  · simp [show (x j - y j).natAbs = 0 by omega] at hj
  · exact h1
  · have : 1 < (x j - y j).natAbs ^ 2 := by nlinarith
    omega

theorem latticeGraph_adj_iff_lqDist_two (d : ℕ) (x y : Fin d → ℤ) :
    (latticeGraph d).Adj x y ↔ lqDist d 2 x y = 1 := latticeGraph_adj_iff_lqNorm_two d x y

/-- The nearest-neighbor graph induced on a subset $A \subseteq \mathbb{Z}^d$. -/
def inducedLatticeGraph {d : ℕ} (A : Set (Fin d → ℤ)) : SimpleGraph A :=
  (latticeGraph d).induce A

theorem inducedLatticeGraph_def {d : ℕ} (A : Set (Fin d → ℤ)) :
    inducedLatticeGraph A = (latticeGraph d).induce A := rfl

@[simp, grind =]
theorem inducedLatticeGraph_adj {d : ℕ} {A : Set (Fin d → ℤ)} {x y : A} :
    (inducedLatticeGraph A).Adj x y ↔ (latticeGraph d).Adj x.1 y.1 := Iff.rfl

/-- Every window $P_{d,q}(R)$ ($1 \le q \le \infty$, $R \ge 0$) is nearest-neighbor connected. -/
theorem window_preconnected {d : ℕ} {q : ℝ≥0∞} {R : ℝ} (hq : 1 ≤ q) (hR : 0 ≤ R) :
    (inducedLatticeGraph (window d q R)).Preconnected := by
  classical
  have h0_mem : (0 : Fin d → ℤ) ∈ window d q R := zero_mem_windowFinset hR
  have hreach0 : ∀ (N : ℕ) (x : Fin d → ℤ) (hx : x ∈ window d q R),
      ∑ i : Fin d, (x i).natAbs = N →
        (inducedLatticeGraph (window d q R)).Reachable ⟨x, hx⟩ ⟨0, h0_mem⟩ := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro x hx hN
      rcases eq_or_ne N 0 with rfl | hN0
      · have hx0 : x = 0 := funext fun i ↦
          Int.natAbs_eq_zero.mp (Finset.sum_eq_zero_iff.mp hN i (mem_univ i))
        subst hx0; exact SimpleGraph.Reachable.rfl
      · obtain ⟨j, hj⟩ : ∃ j : Fin d, (x j).natAbs ≠ 0 := by
          by_contra hall; push Not at hall
          exact hN0 (hN ▸ Finset.sum_eq_zero fun i _ ↦ hall i)
        let x' : Fin d → ℤ := Function.update x j (if 0 < x j then x j - 1 else x j + 1)
        have hstep : (x j - x' j).natAbs = 1 := by
          simp only [x', Function.update_self]; split_ifs <;> omega
        have hj_abs : (x' j).natAbs + 1 = (x j).natAbs := by
          simp only [x', Function.update_self]; split_ifs <;> omega
        have hx'_mem : x' ∈ window d q R := by
          rw [mem_window_iff hq] at hx ⊢
          refine (lqNorm_mono q fun i ↦ ?_).trans hx
          by_cases hij : i = j
          · subst hij
            rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
            exact_mod_cast (show (x' i).natAbs ≤ (x i).natAbs by omega)
          · simp [x', Function.update_of_ne hij]
        have hsum' : ∑ i : Fin d, (x' i).natAbs = N - 1 := by
          have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ (x i).natAbs) (mem_univ j)
          have h2 := Finset.add_sum_erase Finset.univ (fun i ↦ (x' i).natAbs) (mem_univ j)
          have hrest : ∑ i ∈ Finset.univ.erase j, (x' i).natAbs =
              ∑ i ∈ Finset.univ.erase j, (x i).natAbs :=
            sum_congr rfl fun i hi ↦ by simp [x', Function.update_of_ne (mem_erase.mp hi).1]
          omega
        have hadj : (inducedLatticeGraph (window d q R)).Adj ⟨x, hx⟩ ⟨x', hx'_mem⟩ := by
          rw [inducedLatticeGraph_adj, latticeGraph_adj_def]
          rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [x', Function.update_of_ne hij])
            (fun h ↦ absurd (mem_univ j) h), hstep]
        exact hadj.reachable.trans (ih (N - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hN0) Nat.one_pos)
          x' hx'_mem hsum')
  intro ⟨x, hx⟩ ⟨y, hy⟩
  exact (hreach0 _ x hx rfl).trans (hreach0 _ y hy rfl).symm

end LatticeGraph

end Papers.arxiv_2609_25457
