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

public import Papers.arxiv_2609_25457.PatternDensity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.Chebyshev
import Papers.arxiv_2609_25457.PrimeEstimates

/-!
# Constructing an $r$-Free Shell and Bounding Its Cost

Formalizes Section 5.2 of Francesco Cellarosi, *Density of large holes among power-free lattice
points* (`arXiv:2609.25457v2`, `power_free_lattice_holes_v56.tex`,
lines 2674–2887), under standard Lean axioms: the box-shaped shell $\Sigma_{d,q}(R)$ and its
interior $I$, lattice-path separation and component confinement, the residue-class bound
$c_\Sigma(p) \le \min\{2d p^{r(d-1)}, (2L+1)^d - (2L-1)^d\}$, Lemma `\label{lem:shell}`, and
Lemma `\label{lem:shell-cost}`.

## Main declarations

- **Shell & interior**: `shellY`, `shellR2`, `shellR3`, `shellInteriorFinset`, `shellInterior`,
  `shellFinset`, `shellSet`, `mem_shellInteriorFinset_iff`,
  `mem_shellInteriorFinset_iff_lqNorm_top`, `mem_shellFinset_iff`, `mem_shellFinset_iff_lqNorm_top`,
  `disjoint_shellInteriorFinset_shellFinset`, `card_shellInteriorFinset`, `card_shellFinset`.
- **Separation & confinement**: `exists_mem_shellFinset_of_walk`,
  `connectedComponent_subset_shellInterior`, `patternModCount_shellFinset_le`.
- **Shell construction**: `exists_shell`, `shell_radius_sub_div_tendsto`.
- **Shell cost**: `shell_ratio_le_half`, `exists_shell_cost_bound`.

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{eq:shell-y}` (L2692–2694): `shellY`.
- `\label{eq:shell-def-step-1}`, `\label{eq:shell-def}` (L2702–2708): `shellInteriorFinset`,
  `shellInterior`, `shellFinset`, `shellSet`.
- `\label{eq:shell-classes}` (L2713–2716): `patternModCount_shellFinset_le`.
- `\label{lem:shell}` (`\label{Sigma-avoids-all-classes-of-small-p}`, L2696–2807):
  `shellR2`, `exists_shell`, `shell_radius_sub_div_tendsto`.
- `\label{lem:shell-cost}` (`\label{eq:wall-product}`, L2810–2887): `shellR3`,
  `shell_ratio_le_half`,
  `exists_shell_cost_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25457

open Filter Finset
open scoped BigOperators ENNReal Topology

/-! ### Shell definitions, cardinalities, and lattice-path separation -/

section ShellBasics

/-- The small-prime cutoff $y(R) = \frac{\log R}{8r}$ from `\label{eq:shell-y}`. -/
noncomputable def shellY (r : ℕ) (R : ℝ) : ℝ := Real.log R / (8 * (r : ℝ))

theorem shellY_def (r : ℕ) (R : ℝ) : shellY r R = Real.log R / (8 * (r : ℝ)) := by rfl

/-- The explicit radius threshold $R_2(r) = \exp(16 r)$ from `\label{eq:shell-prime-threshold}`
(using the unconditional threshold $x_0 = 2$ from `exists_theta_le_two_mul`). -/
noncomputable def shellR2 (r : ℕ) : ℝ := Real.exp (16 * (r : ℝ))

theorem shellR2_def (r : ℕ) : shellR2 r = Real.exp (16 * (r : ℝ)) := by rfl

theorem shellR2_pos (r : ℕ) : 0 < shellR2 r := Real.exp_pos _

/-- The explicit radius threshold $R_3(d,r) = \max\{R_2(r), \exp(8r(4d)^{1/r})\}$ from
`\label{eq:wall-R1}`. -/
noncomputable def shellR3 (d r : ℕ) : ℝ :=
  max (shellR2 r) (Real.exp (8 * (r : ℝ) * (4 * (d : ℝ)) ^ (1 / (r : ℝ))))

theorem shellR3_def (d r : ℕ) :
    shellR3 d r = max (shellR2 r) (Real.exp (8 * (r : ℝ) * (4 * (d : ℝ)) ^ (1 / (r : ℝ)))) := by
  rfl

theorem shellR2_le_shellR3 (d r : ℕ) : shellR2 r ≤ shellR3 d r := le_max_left _ _

theorem shellR3_pos (d r : ℕ) : 0 < shellR3 d r := (shellR2_pos r).trans_le (shellR2_le_shellR3 d r)

/-- The open $\ell_\infty$-box interior $I = \{m \in \mathbb{Z}^d : \|m - z\|_\infty < L\}$ as a
`Finset`. -/
def shellInteriorFinset (d : ℕ) (z : Fin d → ℤ) (L : ℕ) : Finset (Fin d → ℤ) :=
  if L = 0 then ∅
  else (boxFinset d (L - 1)).map (Equiv.addLeft z).toEmbedding

/-- The shell interior $I = \{m \in \mathbb{Z}^d : \|m - z\|_\infty < L\}$ as a `Set`. -/
def shellInterior (d : ℕ) (z : Fin d → ℤ) (L : ℕ) : Set (Fin d → ℤ) :=
  (shellInteriorFinset d z L : Set (Fin d → ℤ))

/-- The box-shaped shell $\Sigma = \{m \in \mathbb{Z}^d : \|m - z\|_\infty = L\}$ as a `Finset`. -/
def shellFinset (d : ℕ) (z : Fin d → ℤ) (L : ℕ) : Finset (Fin d → ℤ) :=
  ((boxFinset d L).map (Equiv.addLeft z).toEmbedding) \ shellInteriorFinset d z L

/-- The box-shaped shell $\Sigma = \{m \in \mathbb{Z}^d : \|m - z\|_\infty = L\}$ as a `Set`. -/
def shellSet (d : ℕ) (z : Fin d → ℤ) (L : ℕ) : Set (Fin d → ℤ) :=
  (shellFinset d z L : Set (Fin d → ℤ))

theorem shellInteriorFinset_def (d : ℕ) (z : Fin d → ℤ) (L : ℕ) :
    shellInteriorFinset d z L =
      if L = 0 then ∅
      else (boxFinset d (L - 1)).map (Equiv.addLeft z).toEmbedding := by rfl

theorem shellInterior_def (d : ℕ) (z : Fin d → ℤ) (L : ℕ) :
    shellInterior d z L = (shellInteriorFinset d z L : Set (Fin d → ℤ)) := by rfl

theorem shellFinset_def (d : ℕ) (z : Fin d → ℤ) (L : ℕ) :
    shellFinset d z L =
      ((boxFinset d L).map (Equiv.addLeft z).toEmbedding) \ shellInteriorFinset d z L := by rfl

theorem shellSet_def (d : ℕ) (z : Fin d → ℤ) (L : ℕ) :
    shellSet d z L = (shellFinset d z L : Set (Fin d → ℤ)) := by rfl

@[simp, grind =]
theorem mem_shellInteriorFinset_iff {d : ℕ} {z : Fin d → ℤ} {L : ℕ} {m : Fin d → ℤ} :
    m ∈ shellInteriorFinset d z L ↔ 0 < L ∧ ∀ i : Fin d, (m i - z i).natAbs < L := by
  rw [shellInteriorFinset_def]
  split_ifs with hL
  · subst hL; simp
  · have hLpos : 0 < L := Nat.pos_of_ne_zero hL
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_addLeft,
      mem_boxFinset_iff_natAbs, hLpos, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩ i
      have := hu i
      simp only [Pi.add_apply, add_sub_cancel_left]
      omega
    · intro hm
      refine ⟨m - z, fun i ↦ ?_, add_sub_cancel z m⟩
      have := hm i
      dsimp only [Pi.sub_apply]; omega

@[simp, grind =]
theorem mem_shellInterior_iff {d : ℕ} {z : Fin d → ℤ} {L : ℕ} {m : Fin d → ℤ} :
    m ∈ shellInterior d z L ↔ 0 < L ∧ ∀ i : Fin d, (m i - z i).natAbs < L := by
  rw [shellInterior_def, Finset.mem_coe, mem_shellInteriorFinset_iff]

private lemma lqNorm_top_sub_lt_nat_iff {d : ℕ} {z m : Fin d → ℤ} {L : ℕ} :
    lqNorm d ⊤ (fun i ↦ (m i : ℝ) - (z i : ℝ)) < (L : ℝ) ↔
      0 < L ∧ ∀ i : Fin d, (m i - z i).natAbs < L := by
  rw [lqNorm_top]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Nat.cast_pos]
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    constructor
    · intro h
      have hpos : (0 : ℝ) < (L : ℝ) :=
        (abs_nonneg ((m ⟨0, hd⟩ : ℝ) - z ⟨0, hd⟩)).trans_lt
          ((le_ciSup (Set.finite_range _).bddAbove ⟨0, hd⟩).trans_lt h)
      refine ⟨Nat.cast_pos.mp hpos, fun i ↦ ?_⟩
      have hi : |(m i : ℝ) - (z i : ℝ)| < (L : ℝ) :=
        (le_ciSup (Set.finite_range _).bddAbove i).trans_lt h
      rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hi
      exact_mod_cast hi
    · rintro ⟨_, hm⟩
      obtain ⟨i₀, _, hi₀⟩ :=
        exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin d)).Nonempty)
          (fun i : Fin d ↦ |(m i : ℝ) - (z i : ℝ)|)
      have hsup : (⨆ i : Fin d, |(m i : ℝ) - (z i : ℝ)|) ≤ |(m i₀ : ℝ) - (z i₀ : ℝ)| :=
        ciSup_le fun i ↦ by
          rw [← hi₀]; exact Finset.le_sup' (fun j : Fin d ↦ |(m j : ℝ) - (z j : ℝ)|) (mem_univ i)
      refine hsup.trans_lt ?_
      rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast hm i₀

theorem mem_shellInteriorFinset_iff_lqNorm_top {d : ℕ} {z : Fin d → ℤ} {L : ℕ} {m : Fin d → ℤ} :
    m ∈ shellInteriorFinset d z L ↔ lqNorm d ⊤ (fun i ↦ (m i : ℝ) - (z i : ℝ)) < (L : ℝ) := by
  rw [mem_shellInteriorFinset_iff, lqNorm_top_sub_lt_nat_iff]

@[simp, grind =]
theorem mem_shellFinset_iff {d : ℕ} {z : Fin d → ℤ} {L : ℕ} (hL : 1 ≤ L) {m : Fin d → ℤ} :
    m ∈ shellFinset d z L ↔
      (∀ i : Fin d, (m i - z i).natAbs ≤ L) ∧ ∃ j : Fin d, (m j - z j).natAbs = L := by
  rw [shellFinset_def, Finset.mem_sdiff, Finset.mem_map, mem_shellInteriorFinset_iff]
  simp only [Equiv.coe_toEmbedding, Equiv.coe_addLeft, mem_boxFinset_iff_natAbs,
    show 0 < L by omega, true_and, not_forall, not_lt]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, j, hj⟩
    have hall : ∀ i : Fin d, (z i + u i - z i).natAbs ≤ L := fun i ↦ by
      simpa using hu i
    exact ⟨hall, j, le_antisymm (hall j) hj⟩
  · rintro ⟨hall, j, hj⟩
    exact ⟨⟨m - z, fun i ↦ hall i, add_sub_cancel z m⟩, j, hj.ge⟩

@[simp, grind =]
theorem mem_shellSet_iff {d : ℕ} {z : Fin d → ℤ} {L : ℕ} (hL : 1 ≤ L) {m : Fin d → ℤ} :
    m ∈ shellSet d z L ↔
      (∀ i : Fin d, (m i - z i).natAbs ≤ L) ∧ ∃ j : Fin d, (m j - z j).natAbs = L := by
  rw [shellSet_def, Finset.mem_coe, mem_shellFinset_iff hL]

theorem mem_shellFinset_iff_lqNorm_top {d : ℕ} {z : Fin d → ℤ} {L : ℕ} (hL : 1 ≤ L)
    {m : Fin d → ℤ} :
    m ∈ shellFinset d z L ↔ lqNorm d ⊤ (fun i ↦ (m i : ℝ) - (z i : ℝ)) = (L : ℝ) := by
  rw [mem_shellFinset_iff hL, lqNorm_top]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    simp [hL0.symm]
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    constructor
    · rintro ⟨hall, j, hj⟩
      refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
      · rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast hall i
      · refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove j)
        rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast hj.ge
    · intro heq
      have hall : ∀ i : Fin d, (m i - z i).natAbs ≤ L := fun i ↦ by
        have hi : |(m i : ℝ) - (z i : ℝ)| ≤ (L : ℝ) :=
          (le_ciSup (Set.finite_range _).bddAbove i).trans_eq heq
        rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hi
        exact_mod_cast hi
      obtain ⟨j, _, hj⟩ :=
        exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin d)).Nonempty)
          (fun i : Fin d ↦ |(m i : ℝ) - (z i : ℝ)|)
      have hsup : (⨆ i : Fin d, |(m i : ℝ) - (z i : ℝ)|) = |(m j : ℝ) - (z j : ℝ)| :=
        le_antisymm
          (ciSup_le fun i ↦ by
            rw [← hj]; exact Finset.le_sup' (fun k : Fin d ↦ |(m k : ℝ) - (z k : ℝ)|) (mem_univ i))
          (le_ciSup (f := fun i : Fin d ↦ |(m i : ℝ) - (z i : ℝ)|) (Set.finite_range _).bddAbove j)
      have hj_eq : |(m j : ℝ) - (z j : ℝ)| = (L : ℝ) := hsup.symm.trans heq
      rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hj_eq
      exact ⟨hall, j, by exact_mod_cast hj_eq⟩

theorem disjoint_shellInteriorFinset_shellFinset (d : ℕ) (z : Fin d → ℤ) (L : ℕ) :
    Disjoint (shellInteriorFinset d z L) (shellFinset d z L) := by
  rw [shellFinset_def]; exact disjoint_sdiff_self_right

theorem card_shellInteriorFinset (d : ℕ) (z : Fin d → ℤ) {L : ℕ} (hL : 1 ≤ L) :
    (shellInteriorFinset d z L).card = (2 * L - 1) ^ d := by
  rw [shellInteriorFinset_def, ite_eq_right_iff.mpr (by omega), Finset.card_map, card_boxFinset]
  congr 1; omega

theorem card_shellFinset (d : ℕ) (z : Fin d → ℤ) {L : ℕ} (hL : 1 ≤ L) :
    (shellFinset d z L).card = (2 * L + 1) ^ d - (2 * L - 1) ^ d := by
  have hsub : shellInteriorFinset d z L ⊆
      (boxFinset d L).map (Equiv.addLeft z).toEmbedding := by
    rw [shellInteriorFinset_def, ite_eq_right_iff.mpr (by omega)]
    exact Finset.map_subset_map.mpr (boxFinset_mono (Nat.sub_le L 1))
  rw [shellFinset_def, Finset.card_sdiff_of_subset hsub, Finset.card_map, card_boxFinset,
    card_shellInteriorFinset d z hL]

/-- Any nearest-neighbor walk from a point in the interior $I$ to a point outside $I$ must visit
a point of the shell $\Sigma$. -/
theorem exists_mem_shellFinset_of_walk {d : ℕ} {z : Fin d → ℤ} {L : ℕ} (hL : 1 ≤ L)
    {u v : Fin d → ℤ} (w : (latticeGraph d).Walk u v) (hu : u ∈ shellInteriorFinset d z L)
    (hv : v ∉ shellInteriorFinset d z L) :
    ∃ m ∈ w.support, m ∈ shellFinset d z L := by
  induction w with
  | nil => exact absurd hu hv
  | @cons x y t hadj p ih =>
    by_cases hy : y ∈ shellInteriorFinset d z L
    · obtain ⟨m, hm_supp, hm_sh⟩ := ih hy hv
      exact ⟨m, List.mem_cons_of_mem x hm_supp, hm_sh⟩
    · refine ⟨y, List.mem_cons_of_mem x p.start_mem_support, ?_⟩
      rw [mem_shellInteriorFinset_iff] at hu hy
      rw [mem_shellFinset_iff hL]
      obtain ⟨j, hj | hj⟩ := (latticeGraph_adj_iff_pm_single d x y).mp hadj
      · have hle : ∀ i : Fin d, (y i - z i).natAbs ≤ L := fun i ↦ by
          have hxi := hu.2 i
          by_cases hij : i = j
          · subst hij; have := congrFun hj i; simp at this; omega
          · have := congrFun hj i; simp [Pi.single_eq_of_ne hij] at this; omega
        push Not at hy
        obtain ⟨k, hk⟩ := hy (by omega)
        exact ⟨hle, k, le_antisymm (hle k) hk⟩
      · have hle : ∀ i : Fin d, (y i - z i).natAbs ≤ L := fun i ↦ by
          have hxi := hu.2 i
          by_cases hij : i = j
          · subst hij; have := congrFun hj i; simp at this; omega
          · have := congrFun hj i; simp [Pi.single_eq_of_ne hij] at this; omega
        push Not at hy
        obtain ⟨k, hk⟩ := hy (by omega)
        exact ⟨hle, k, le_antisymm (hle k) hk⟩

/-- If $W \subseteq \mathbb{Z}^d$ is disjoint from the shell $\Sigma$ and a connected component
$H$ of $W$ meets the interior $I$, then $H \subseteq I$ and $H$ is finite. -/
theorem connectedComponent_subset_shellInterior {d : ℕ} {z : Fin d → ℤ} {L : ℕ} (hL : 1 ≤ L)
    {W : Set (Fin d → ℤ)} (hdisj : Disjoint W (shellSet d z L))
    {H : (inducedLatticeGraph W).ConnectedComponent} {u : Fin d → ℤ}
    (huH : u ∈ Subtype.val '' H.supp) (huI : u ∈ shellInterior d z L) :
    Subtype.val '' H.supp ⊆ shellInterior d z L ∧ H.supp.Finite := by
  have hsub : Subtype.val '' H.supp ⊆ shellInterior d z L := by
    rintro v ⟨⟨v₀, hv₀W⟩, hv₀_supp, rfl⟩
    by_contra hvI
    obtain ⟨⟨u₀, hu₀W⟩, hu₀_supp, rfl⟩ := huH
    have hreach : (inducedLatticeGraph W).Reachable ⟨u₀, hu₀W⟩ ⟨v₀, hv₀W⟩ :=
      SimpleGraph.ConnectedComponent.exact
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hu₀_supp |>.trans
          ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hv₀_supp).symm)
    obtain ⟨w⟩ := hreach
    let w' : (latticeGraph d).Walk u₀ v₀ :=
      w.map ⟨Subtype.val, fun h ↦ h⟩
    obtain ⟨m, hm_supp, hm_sh⟩ :=
      exists_mem_shellFinset_of_walk hL w' (by simpa [shellInterior_def] using huI)
        (by simpa [shellInterior_def] using hvI)
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hm_supp
    obtain ⟨⟨m₀, hm₀W⟩, _, hm_eq⟩ := hm_supp
    have hm_eq' : m₀ = m := hm_eq
    exact Set.disjoint_left.mp hdisj hm₀W (by simpa [shellSet_def, hm_eq'] using hm_sh)
  refine ⟨hsub, ?_⟩
  have hfin_img : (Subtype.val '' H.supp).Finite :=
    (shellInteriorFinset d z L).finite_toSet.subset hsub
  exact hfin_img.of_finite_image (Subtype.val_injective.injOn)

/-- Face-union and cardinality upper bound: for every prime $p$ and
$L \ge 1$, $c_\Sigma(p) \le \min\{2 d p^{r(d-1)}, (2L+1)^d - (2L-1)^d\}$. -/
theorem patternModCount_shellFinset_le (d r : ℕ) (z : Fin d → ℤ) {L : ℕ} (hL : 1 ≤ L)
    (p : Nat.Primes) :
    patternModCount d r (shellFinset d z L) p ≤
      min (2 * d * (p : ℕ) ^ (r * (d - 1))) ((2 * L + 1) ^ d - (2 * L - 1) ^ d) := by
  classical
  refine le_min ?_ ((patternModCount_le_card d r (shellFinset d z L) p).trans_eq
    (card_shellFinset d z hL))
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hemp : shellFinset 0 z L = ∅ := by
      ext m; simp [mem_shellFinset_iff hL]
    simp [hemp]
  · have : NeZero ((p : ℕ) ^ r) := ⟨pow_ne_zero r p.prop.ne_zero⟩
    let face (jb : Fin d × Bool) : Finset (PrimeCoord d r p) :=
      Finset.univ.filter fun u : PrimeCoord d r p ↦
        u jb.1 = ((z jb.1 + if jb.2 then (L : ℤ) else -(L : ℤ) : ℤ) : ZMod ((p : ℕ) ^ r))
    have hsub : (shellFinset d z L).image (fun x i ↦ (x i : ZMod ((p : ℕ) ^ r))) ⊆
        Finset.univ.biUnion face := by
      intro u hu
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨_, j, hj⟩ := (mem_shellFinset_iff hL).mp hm
      have hcases : m j - z j = (L : ℤ) ∨ m j - z j = -(L : ℤ) := by omega
      rcases hcases with hpos | hneg
      · refine Finset.mem_biUnion.mpr ⟨(j, true), mem_univ _, ?_⟩
        simp only [face, mem_filter, mem_univ, true_and, ite_true]
        congr 1; omega
      · refine Finset.mem_biUnion.mpr ⟨(j, false), mem_univ _, ?_⟩
        simp only [face, mem_filter, mem_univ, true_and, Bool.false_eq_true, ite_false]
        congr 1; omega
    have hface_card : ∀ jb : Fin d × Bool, (face jb).card = (p : ℕ) ^ (r * (d - 1)) := by
      rintro ⟨j, b⟩
      set c : ZMod ((p : ℕ) ^ r) :=
        ((z j + if b then (L : ℤ) else -(L : ℤ) : ℤ) : ZMod ((p : ℕ) ^ r))
      let g : ({i : Fin d // i ≠ j} → ZMod ((p : ℕ) ^ r)) → PrimeCoord d r p :=
        fun w i ↦ if hi : i = j then c else w ⟨i, hi⟩
      have hg_inj : Function.Injective g := by
        intro w₁ w₂ hw
        funext ⟨i, hi⟩
        have := congrFun hw i
        simpa [g, hi] using this
      have himg : face (j, b) = Finset.univ.image g := by
        ext u
        simp only [face, mem_filter, mem_univ, true_and, Finset.mem_image]
        refine ⟨fun hu ↦ ⟨fun i ↦ u i.1, by funext i; by_cases hi : i = j <;> simp [g, hi, hu, c]⟩,
          ?_⟩
        rintro ⟨w, rfl⟩; simp [g, c]
      have hsub_card : Fintype.card {i : Fin d // i ≠ j} = d - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
      rw [himg, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fun,
        ZMod.card, hsub_card, ← pow_mul]
    rw [patternModCount_def]
    calc ((shellFinset d z L).image (fun x i ↦ (x i : ZMod ((p : ℕ) ^ r)))).card
        ≤ (Finset.univ.biUnion face).card := Finset.card_le_card hsub
      _ ≤ ∑ jb : Fin d × Bool, (face jb).card := Finset.card_biUnion_le
      _ = ∑ _ : Fin d × Bool, (p : ℕ) ^ (r * (d - 1)) :=
            Finset.sum_congr rfl fun jb _ ↦ hface_card jb
      _ = 2 * d * (p : ℕ) ^ (r * (d - 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_bool, smul_eq_mul]; ring

end ShellBasics

/-! ### Construction of the avoiding shell (`lem:shell`) -/

section ShellConstruction

private lemma sixteen_lt_shellR2 {r : ℕ} (hr : 1 ≤ r) : (16 : ℝ) < shellR2 r := by
  rw [shellR2_def]
  have h16 : (16 : ℝ) ≤ 16 * (r : ℝ) := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hexp : (16 : ℝ) + 1 ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
  exact (by linarith : (16 : ℝ) < 16 + 1).trans_le (hexp.trans (Real.exp_le_exp.mpr h16))

private lemma two_le_shellY {r : ℕ} (hr : 1 ≤ r) {R : ℝ} (hR : shellR2 r ≤ R) :
    2 ≤ shellY r R := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hlog : 16 * (r : ℝ) ≤ Real.log R := by
    rw [← Real.log_exp (16 * (r : ℝ))]
    exact Real.log_le_log (Real.exp_pos _) hR
  rw [shellY_def, le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (r : ℝ))]
  linarith

private lemma two_mul_rpow_quarter_lt {R : ℝ} (hR : 16 < R) :
    2 * R ^ (1 / 4 : ℝ) < R := by
  have hR_pos : 0 < R := by linarith
  have h4_pos : 0 < R ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hR_pos _
  have h4_gt2 : 2 < R ^ (1 / 4 : ℝ) := by
    have hpow : (2 : ℝ) ^ (4 : ℝ) < (R ^ (1 / 4 : ℝ)) ^ (4 : ℝ) := by
      rw [← Real.rpow_mul hR_pos.le, show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one]
      norm_num; linarith
    by_contra hle; push Not at hle
    exact not_lt_of_ge (Real.rpow_le_rpow h4_pos.le hle (by norm_num)) hpow
  have hpow4 : (R ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = R := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
    norm_num
  have hsq : 4 < (R ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
  have hcube : 8 < (R ^ (1 / 4 : ℝ)) ^ 3 := by nlinarith
  nlinarith [hpow4]

private lemma log_prod_primesUpTo_pow {r : ℕ} (Y : ℝ) :
    Real.log ((∏ p ∈ primesUpTo ⌊Y⌋₊, (p : ℕ) ^ r : ℕ) : ℝ) =
      (r : ℝ) * Chebyshev.theta Y := by
  have hprod_eq : (∏ p ∈ primesUpTo ⌊Y⌋₊, (p : ℕ) ^ r : ℕ) =
      (∏ p ∈ Nat.primesLE ⌊Y⌋₊, p) ^ r := by
    rw [Finset.prod_pow]
    congr 1
    refine Finset.prod_bij (fun p _ ↦ (p : ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      exact Nat.mem_primesLE.mpr ⟨mem_primesUpTo_iff.mp hp, p.prop⟩
    · intro p₁ _ p₂ _ h; exact Subtype.ext h
    · intro n hn
      exact ⟨⟨n, (Nat.mem_primesLE.mp hn).2⟩,
        mem_primesUpTo_iff.mpr (Nat.mem_primesLE.mp hn).1, rfl⟩
    · intro _ _; rfl
  rw [hprod_eq, Nat.cast_pow, Real.log_pow, Chebyshev.theta_eq_sum_primesLE, Nat.cast_prod,
    Real.log_prod fun p hp ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE hp).ne_zero]

private lemma prod_primesUpTo_le_rpow_quarter {r : ℕ} (hr : 1 ≤ r) {R : ℝ} (hR : shellR2 r ≤ R) :
    ((∏ p ∈ primesUpTo ⌊shellY r R⌋₊, (p : ℕ) ^ r : ℕ) : ℝ) ≤ R ^ (1 / 4 : ℝ) := by
  have hR_pos : 0 < R := (shellR2_pos r).trans_le hR
  have hy2 : 2 ≤ shellY r R := two_le_shellY hr hR
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hM_pos : (0 : ℝ) < ((∏ p ∈ primesUpTo ⌊shellY r R⌋₊, (p : ℕ) ^ r : ℕ) : ℝ) := by
    exact_mod_cast prod_primeSet_pos r (primesUpTo ⌊shellY r R⌋₊)
  rw [← Real.log_le_log_iff hM_pos (Real.rpow_pos_of_pos hR_pos _),
    log_prod_primesUpTo_pow (shellY r R), Real.log_rpow hR_pos]
  have htheta : Chebyshev.theta (shellY r R) ≤ 2 * shellY r R :=
    theta_le_two_mul (by linarith)
  have hcalc : (r : ℝ) * (2 * shellY r R) = 1 / 4 * Real.log R := by
    rw [shellY_def]; field_simp [hr_pos.ne']; ring
  calc (r : ℝ) * Chebyshev.theta (shellY r R)
      ≤ (r : ℝ) * (2 * shellY r R) := mul_le_mul_of_nonneg_left htheta hr_pos.le
    _ = 1 / 4 * Real.log R := hcalc

private lemma exists_balanced_lift {M : ℕ} (hM : 0 < M) (a : ZMod M) :
    ∃ z : ℤ, (z : ZMod M) = a ∧ |(z : ℝ)| ≤ (M : ℝ) / 2 := by
  have : NeZero M := ⟨hM.ne'⟩
  by_cases h : 2 * a.val ≤ M
  · refine ⟨(a.val : ℤ), by simp, ?_⟩
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    have h' : (2 : ℝ) * (a.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast h
    linarith
  · refine ⟨(a.val : ℤ) - (M : ℤ), by simp, ?_⟩
    have hlt : a.val < M := a.val_lt
    have h' : (M : ℝ) < 2 * (a.val : ℝ) := by exact_mod_cast (not_le.mp h)
    have hlt' : (a.val : ℝ) < (M : ℝ) := by exact_mod_cast hlt
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_of_neg (by linarith)]
    linarith

private lemma exists_cong_one_in_interval {M : ℕ} (hM : 0 < M) (x : ℝ) (hx : 0 ≤ x) :
    ∃ L : ℕ, x < (L : ℝ) ∧ (L : ℝ) ≤ x + (M : ℝ) ∧ L ≡ 1 [MOD M] := by
  let L0 : ℕ := ⌊x⌋₊
  let L : ℕ := (L0 / M) * M + 1 + if L0 % M = 0 then 0 else M
  have hL0_le : (L0 : ℝ) ≤ x := Nat.floor_le hx
  have hx_lt : x < (L0 : ℝ) + 1 := Nat.lt_floor_add_one x
  have hdiv : (L0 / M) * M + L0 % M = L0 := by
    simpa [mul_comm] using Nat.div_add_mod L0 M
  have hmod_lt : L0 % M < M := Nat.mod_lt L0 hM
  have hL_gt : L0 < L := by
    dsimp only [L]; split_ifs with h0 <;> omega
  have hL_le : L ≤ L0 + M := by
    dsimp only [L]; split_ifs with h0 <;> omega
  refine ⟨L, ?_, ?_, ?_⟩
  · have : (L0 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hL_gt
    linarith
  · have : (L : ℝ) ≤ (L0 : ℝ) + (M : ℝ) := by exact_mod_cast hL_le
    linarith
  · change L % M = 1 % M
    dsimp only [L]
    split_ifs with h0
    · rw [add_zero, Nat.mul_add_mod_self_right]
    · rw [add_right_comm, ← Nat.succ_mul, Nat.mul_add_mod_self_right]

/-- Lemma `\label{lem:shell}`: for every $r \ge 1$, $R \ge R_2(r)$, and family of small-prime
residue classes $v = (v_p)_{p \le y(R)}$, there exist $z \in \mathbb{Z}^d$ and $L \in \mathbb{N}$
with $R < L \le R + \tfrac{3}{2} R^{1/4} \le 2R$ such that the interior $I$ contains every window
$P_{d,q}(R)$ ($1 \le q \le \infty$), the shell $\Sigma$ avoids every prescribed class
$v_p + (p^r\mathbb{Z})^d$ ($p \le y(R)$), satisfies `\label{eq:shell-classes}`, and for every prime
with $p^r > 3R$ distinct window points are incongruent modulo $(p^r\mathbb{Z})^d$ and no coset
meets both the window and $\Sigma$. -/
theorem exists_shell {d r : ℕ} (hr : 1 ≤ r) {R : ℝ} (hR : shellR2 r ≤ R)
    (v : ∀ p : Nat.Primes, (p : ℝ) ≤ shellY r R → PrimeCoord d r p) :
    ∃ (z : Fin d → ℤ) (L : ℕ),
      R < (L : ℝ) ∧
      (L : ℝ) ≤ R + (3 / 2 : ℝ) * R ^ (1 / 4 : ℝ) ∧
      (L : ℝ) ≤ 2 * R ∧
      (∀ q : ℝ≥0∞, 1 ≤ q → windowFinset d q R ⊆ shellInteriorFinset d z L) ∧
      (∀ (p : Nat.Primes) (hp : (p : ℝ) ≤ shellY r R) (m : Fin d → ℤ),
        m ∈ shellFinset d z L → ∃ i : Fin d, (m i : ZMod ((p : ℕ) ^ r)) ≠ v p hp i) ∧
      (∀ p : Nat.Primes, patternModCount d r (shellFinset d z L) p ≤
        min (2 * d * (p : ℕ) ^ (r * (d - 1))) ((2 * L + 1) ^ d - (2 * L - 1) ^ d)) ∧
      (∀ p : Nat.Primes, 3 * R < ((p : ℕ) : ℝ) ^ r → ∀ q : ℝ≥0∞, 1 ≤ q →
        (∀ n₁ ∈ window d q R, ∀ n₂ ∈ window d q R,
          (∀ i : Fin d, (n₁ i : ZMod ((p : ℕ) ^ r)) = (n₂ i : ZMod ((p : ℕ) ^ r))) → n₁ = n₂) ∧
        (∀ n ∈ window d q R, ∀ m ∈ shellFinset d z L,
          ∃ i : Fin d, (m i : ZMod ((p : ℕ) ^ r)) ≠ (n i : ZMod ((p : ℕ) ^ r)))) := by
  have hR16 : 16 < R := (sixteen_lt_shellR2 hr).trans_le hR
  have hR_pos : 0 < R := by linarith
  have hy2 : 2 ≤ shellY r R := two_le_shellY hr hR
  let S : Finset Nat.Primes := primesUpTo ⌊shellY r R⌋₊
  let M : ℕ := ∏ p ∈ S, (p : ℕ) ^ r
  have hM_pos : 0 < M := prod_primeSet_pos r S
  have hM_le : (M : ℝ) ≤ R ^ (1 / 4 : ℝ) := prod_primesUpTo_le_rpow_quarter hr hR
  let vS : ∀ p : S, PrimeCoord d r p.1 := fun p ↦
    v p.1 ((Nat.cast_le.mpr (mem_primesUpTo_iff.mp p.2)).trans (Nat.floor_le (by linarith)))
  let a : Fin d → ZMod M := (crtPrimeSetEquiv d r S).symm vS
  have hz_exists : ∀ i : Fin d, ∃ zi : ℤ, (zi : ZMod M) = a i ∧ |(zi : ℝ)| ≤ (M : ℝ) / 2 :=
    fun i ↦ exists_balanced_lift hM_pos (a i)
  choose z hz_mod hz_abs using hz_exists
  have hz_norm : lqNorm d ⊤ (fun i ↦ (z i : ℝ)) ≤ (M : ℝ) / 2 := by
    rw [lqNorm_top]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [Real.iSup_of_isEmpty]; positivity
    · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      exact ciSup_le hz_abs
  have hRz_nn : 0 ≤ R + lqNorm d ⊤ (fun i ↦ (z i : ℝ)) :=
    add_nonneg hR_pos.le (lqNorm_nonneg d ⊤ _)
  obtain ⟨L, hL_gt, hL_le, hL_mod⟩ := exists_cong_one_in_interval hM_pos _ hRz_nn
  have hR_lt_L : R < (L : ℝ) :=
    (le_add_of_nonneg_right (lqNorm_nonneg d ⊤ _)).trans_lt hL_gt
  have hL_ge1 : 1 ≤ L := by
    have : (1 : ℝ) < (L : ℝ) := (by linarith : (1 : ℝ) < R).trans hR_lt_L
    exact_mod_cast this.le
  have hL_le_M : (L : ℝ) ≤ R + (3 / 2 : ℝ) * (M : ℝ) := by linarith
  have hL_le_rpow : (L : ℝ) ≤ R + (3 / 2 : ℝ) * R ^ (1 / 4 : ℝ) := by linarith
  have h2rpow : 2 * R ^ (1 / 4 : ℝ) < R := two_mul_rpow_quarter_lt hR16
  have hL_le_2R : (L : ℝ) ≤ 2 * R := by
    have hq_nn : 0 ≤ R ^ (1 / 4 : ℝ) := Real.rpow_nonneg hR_pos.le _
    linarith
  have hz_prime : ∀ (p : Nat.Primes) (hp : (p : ℝ) ≤ shellY r R) (i : Fin d),
      (z i : ZMod ((p : ℕ) ^ r)) = v p hp i := by
    intro p hp i
    have hpS : p ∈ S := mem_primesUpTo_iff.mpr ((Nat.le_floor_iff (by linarith)).mpr hp)
    have hcrt := crtPrimeSetEquiv_intCast (d := d) (r := r) (S := S) z ⟨p, hpS⟩ i
    have hfun : (fun j : Fin d ↦ (z j : ZMod M)) = a := funext hz_mod
    rw [hfun, Equiv.apply_symm_apply] at hcrt
    exact hcrt.symm
  refine ⟨z, L, hR_lt_L, hL_le_rpow, hL_le_2R, ?_, ?_, ?_, ?_⟩
  · intro q hq n hn
    rw [mem_windowFinset_iff hq] at hn
    rw [mem_shellInteriorFinset_iff_lqNorm_top]
    have htri : lqNorm d ⊤ (fun i ↦ (n i : ℝ) - (z i : ℝ)) ≤
        lqNorm d ⊤ (fun i ↦ (n i : ℝ)) + lqNorm d ⊤ (fun i ↦ (z i : ℝ)) := by
      have heq : (fun i : Fin d ↦ (n i : ℝ) - (z i : ℝ)) =
          (fun i ↦ (n i : ℝ)) + -(fun i ↦ (z i : ℝ)) := by ext i; simp [sub_eq_add_neg]
      rw [heq]
      exact (lqNorm_add_le le_top _ _).trans_eq (by rw [lqNorm_neg])
    have hn_top : lqNorm d ⊤ (fun i ↦ (n i : ℝ)) ≤ R :=
      (lqNorm_top_le_lqNorm hq _).trans hn
    linarith
  · intro p hp m hm
    by_contra hall; push Not at hall
    obtain ⟨_, j, hj⟩ := (mem_shellFinset_iff hL_ge1).mp hm
    have hmz : ((m j - z j : ℤ) : ZMod ((p : ℕ) ^ r)) = 0 := by
      rw [Int.cast_sub, hall j, hz_prime p hp j, sub_self]
    have hdvd_pr : ((p : ℕ) ^ r : ℤ) ∣ m j - z j :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (m j - z j) ((p : ℕ) ^ r)).mp hmz
    have hdvd_nat : (p : ℕ) ^ r ∣ L := by
      rw [← hj]
      exact_mod_cast Int.natCast_dvd.mp hdvd_pr
    have hpS : p ∈ S := mem_primesUpTo_iff.mpr ((Nat.le_floor_iff (by linarith)).mpr hp)
    have hpr_dvd_M : (p : ℕ) ^ r ∣ M :=
      Finset.dvd_prod_of_mem (fun q : Nat.Primes ↦ (q : ℕ) ^ r) hpS
    have hL_mod_pr : L ≡ 1 [MOD (p : ℕ) ^ r] := hL_mod.of_dvd hpr_dvd_M
    have h1_mod : 0 = 1 % (p : ℕ) ^ r := by
      have h0 : L % (p : ℕ) ^ r = 0 := Nat.mod_eq_zero_of_dvd hdvd_nat
      exact h0.symm.trans hL_mod_pr
    have hpr_gt1 : 1 < (p : ℕ) ^ r := one_lt_pow₀ p.prop.one_lt (by omega)
    rw [Nat.mod_eq_of_lt hpr_gt1] at h1_mod
    omega
  · intro p
    exact patternModCount_shellFinset_le d r z hL_ge1 p
  · intro p hp3R q hq
    constructor
    · intro n₁ hn₁ n₂ hn₂ hcong
      rw [mem_window_iff hq] at hn₁ hn₂
      funext i
      have hsub0 : ((n₁ i - n₂ i : ℤ) : ZMod ((p : ℕ) ^ r)) = 0 := by
        rw [Int.cast_sub, hcong i, sub_self]
      have hdvd : (p : ℕ) ^ r ∣ (n₁ i - n₂ i).natAbs := by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd (n₁ i - n₂ i) ((p : ℕ) ^ r)).mp hsub0
        exact Int.natCast_dvd.mp this
      have htop1 : |(n₁ i : ℝ)| ≤ R := by
        have ht := (lqNorm_top_le_lqNorm hq (fun j ↦ (n₁ j : ℝ))).trans hn₁
        rw [lqNorm_top] at ht
        exact (le_ciSup (Set.finite_range _).bddAbove i).trans ht
      have htop2 : |(n₂ i : ℝ)| ≤ R := by
        have ht := (lqNorm_top_le_lqNorm hq (fun j ↦ (n₂ j : ℝ))).trans hn₂
        rw [lqNorm_top] at ht
        exact (le_ciSup (Set.finite_range _).bddAbove i).trans ht
      have hdiff_lt : ((n₁ i - n₂ i).natAbs : ℝ) < ((p : ℕ) : ℝ) ^ r := by
        have habs : |(n₁ i : ℝ) - (n₂ i : ℝ)| ≤ 2 * R := by
          calc |(n₁ i : ℝ) - (n₂ i : ℝ)| ≤ |(n₁ i : ℝ)| + |(n₂ i : ℝ)| := abs_sub _ _
            _ ≤ R + R := add_le_add htop1 htop2
            _ = 2 * R := by ring
        rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at habs
        linarith
      have hdiff_nat : (n₁ i - n₂ i).natAbs < (p : ℕ) ^ r := by exact_mod_cast hdiff_lt
      have hzero : (n₁ i - n₂ i).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hdiff_nat
      omega
    · intro n hn m hm
      by_contra hall; push Not at hall
      have hnI : n ∈ shellInteriorFinset d z L := by
        rw [mem_window_iff hq] at hn
        rw [mem_shellInteriorFinset_iff_lqNorm_top]
        have htri : lqNorm d ⊤ (fun i ↦ (n i : ℝ) - (z i : ℝ)) ≤
            lqNorm d ⊤ (fun i ↦ (n i : ℝ)) + lqNorm d ⊤ (fun i ↦ (z i : ℝ)) := by
          have heq : (fun i : Fin d ↦ (n i : ℝ) - (z i : ℝ)) =
              (fun i ↦ (n i : ℝ)) + -(fun i ↦ (z i : ℝ)) := by ext i; simp [sub_eq_add_neg]
          rw [heq]; exact (lqNorm_add_le le_top _ _).trans_eq (by rw [lqNorm_neg])
        linarith [(lqNorm_top_le_lqNorm hq _).trans hn]
      have hne : m ≠ n := fun hmn ↦
        Finset.disjoint_left.mp (disjoint_shellInteriorFinset_shellFinset d z L) hnI (hmn ▸ hm)
      obtain ⟨i, hi_ne⟩ : ∃ i : Fin d, m i ≠ n i := by
        by_contra hEq; push Not at hEq; exact hne (funext hEq)
      have hsub0 : ((m i - n i : ℤ) : ZMod ((p : ℕ) ^ r)) = 0 := by
        rw [Int.cast_sub, hall i, sub_self]
      have hdvd : (p : ℕ) ^ r ∣ (m i - n i).natAbs :=
        Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (m i - n i) ((p : ℕ) ^ r)).mp hsub0)
      have hm_le : |(m i : ℝ) - (z i : ℝ)| ≤ (L : ℝ) := by
        have := ((mem_shellFinset_iff hL_ge1).mp hm).1 i
        rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast this
      have hn_le : |(n i : ℝ)| ≤ R := by
        rw [mem_window_iff hq] at hn
        have ht := (lqNorm_top_le_lqNorm hq (fun j ↦ (n j : ℝ))).trans hn
        rw [lqNorm_top] at ht
        exact (le_ciSup (Set.finite_range _).bddAbove i).trans ht
      have hdiff_lt : ((m i - n i).natAbs : ℝ) < ((p : ℕ) : ℝ) ^ r := by
        have habs : |(m i : ℝ) - (n i : ℝ)| ≤ (L : ℝ) + (M : ℝ) / 2 + R := by
          have h1 : |(m i : ℝ) - (n i : ℝ)| ≤
              |(m i : ℝ) - (z i : ℝ)| + |(z i : ℝ)| + |(n i : ℝ)| := by
            calc |(m i : ℝ) - (n i : ℝ)|
                = |((m i : ℝ) - (z i : ℝ)) + ((z i : ℝ) - (n i : ℝ))| := by ring_nf
              _ ≤ |(m i : ℝ) - (z i : ℝ)| + |(z i : ℝ) - (n i : ℝ)| := abs_add_le _ _
              _ ≤ |(m i : ℝ) - (z i : ℝ)| + (|(z i : ℝ)| + |(n i : ℝ)|) := by
                    gcongr; exact abs_sub _ _
              _ = |(m i : ℝ) - (z i : ℝ)| + |(z i : ℝ)| + |(n i : ℝ)| := by ring
          linarith [hz_abs i]
        rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at habs
        linarith
      have hdiff_nat : (m i - n i).natAbs < (p : ℕ) ^ r := by exact_mod_cast hdiff_lt
      have hzero : (m i - n i).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hdiff_nat
      exact hi_ne (by omega)

/-- Uniform $L = R + o(R)$ bound: for every $\varepsilon > 0$, eventually for large $R$ any radius
$L$ satisfying $R < L \le R + \tfrac{3}{2} R^{1/4}$ has $|L - R| / R < \varepsilon$. -/
theorem shell_radius_sub_div_tendsto :
    Tendsto (fun R : ℝ ↦ (3 / 2 : ℝ) * R ^ (1 / 4 : ℝ) / R) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ ↦ (3 / 2 : ℝ) * R ^ (-(3 / 4 : ℝ))) atTop (𝓝 ((3 / 2 : ℝ) * 0)) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).const_mul _
  rw [mul_zero] at h1
  refine h1.congr' (eventually_atTop.mpr ⟨1, fun R hR ↦ ?_⟩)
  have hR_pos : 0 < R := by linarith
  dsimp only
  rw [show (-(3 / 4 : ℝ)) = (1 / 4 : ℝ) - 1 by norm_num, Real.rpow_sub hR_pos, Real.rpow_one,
    mul_div_assoc]

end ShellConstruction

/-! ### Bounding the shell-avoidance Euler product (`lem:shell-cost`) -/

section ShellCost

private lemma shell_card_upper_bound {d L : ℕ} (hL : 1 ≤ L) :
    ((2 * L + 1) ^ d - (2 * L - 1) ^ d : ℕ) ≤ 2 * d * 3 ^ (d - 1) * L ^ (d - 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hle : (2 * L - 1) ^ d ≤ (2 * L + 1) ^ d :=
      Nat.pow_le_pow_left (by omega) d
    have hid : ((2 * L + 1 : ℤ) ^ d - (2 * L - 1 : ℤ) ^ d) =
        2 * ∑ k ∈ Finset.range d, (2 * L + 1 : ℤ) ^ k * (2 * L - 1 : ℤ) ^ (d - 1 - k) := by
      have hg := geom_sum₂_mul (2 * (L : ℤ) + 1) (2 * (L : ℤ) - 1) d
      rw [show (2 * (L : ℤ) + 1) - (2 * (L : ℤ) - 1) = 2 by ring, mul_comm] at hg
      exact hg.symm
    have hsum_le :
        (∑ k ∈ Finset.range d, (2 * L + 1 : ℤ) ^ k * (2 * L - 1 : ℤ) ^ (d - 1 - k)) ≤
          (d : ℤ) * (3 * (L : ℤ)) ^ (d - 1) := by
      calc (∑ k ∈ Finset.range d, (2 * L + 1 : ℤ) ^ k * (2 * L - 1 : ℤ) ^ (d - 1 - k))
          ≤ ∑ _ ∈ Finset.range d, (3 * (L : ℤ)) ^ (d - 1) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_lt : k < d := Finset.mem_range.mp hk
            have h1 : (2 * (L : ℤ) + 1) ^ k ≤ (3 * (L : ℤ)) ^ k :=
              pow_le_pow_left₀ (by omega) (by omega) k
            have h2 : (2 * (L : ℤ) - 1) ^ (d - 1 - k) ≤ (3 * (L : ℤ)) ^ (d - 1 - k) :=
              pow_le_pow_left₀ (by omega) (by omega) (d - 1 - k)
            calc (2 * (L : ℤ) + 1) ^ k * (2 * (L : ℤ) - 1) ^ (d - 1 - k)
                ≤ (3 * (L : ℤ)) ^ k * (3 * (L : ℤ)) ^ (d - 1 - k) :=
                  mul_le_mul h1 h2 (pow_nonneg (by omega) _) (pow_nonneg (by omega) _)
              _ = (3 * (L : ℤ)) ^ (k + (d - 1 - k)) := (pow_add _ _ _).symm
              _ = (3 * (L : ℤ)) ^ (d - 1) := by congr 1; omega
        _ = (d : ℤ) * (3 * (L : ℤ)) ^ (d - 1) := by simp
    have hcast : (((2 * L + 1) ^ d - (2 * L - 1) ^ d : ℕ) : ℤ) ≤
        ((2 * d * 3 ^ (d - 1) * L ^ (d - 1) : ℕ) : ℤ) := by
      rw [Int.ofNat_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
        Int.ofNat_sub (by omega : 1 ≤ 2 * L), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hmul : 2 * (d : ℤ) * (3 * (L : ℤ)) ^ (d - 1) =
          ((2 * d * 3 ^ (d - 1) * L ^ (d - 1) : ℕ) : ℤ) := by
        rw [mul_pow]; push_cast; ring
      linarith [hid, hsum_le, hmul]
    exact_mod_cast hcast

private lemma four_mul_dim_le_shellY_rpow {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) {R : ℝ}
    (hR : shellR3 d r ≤ R) :
    4 * (d : ℝ) ≤ (shellY r R) ^ r := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hexp_le : Real.exp (8 * (r : ℝ) * (4 * (d : ℝ)) ^ (1 / (r : ℝ))) ≤ R :=
    (le_max_right _ _).trans hR
  have hlog : 8 * (r : ℝ) * (4 * (d : ℝ)) ^ (1 / (r : ℝ)) ≤ Real.log R := by
    rw [← Real.log_exp (8 * (r : ℝ) * (4 * (d : ℝ)) ^ (1 / (r : ℝ)))]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have hy_ge : (4 * (d : ℝ)) ^ (1 / (r : ℝ)) ≤ shellY r R := by
    rw [shellY_def, le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (r : ℝ))]
    linarith
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hy_ge r
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hr_pos.ne',
    Real.rpow_one] at hpow
  exact hpow

/-- For $R \ge R_3(d,r)$ and any shell $S$ satisfying the face bound
$c_S(p) \le 2 d p^{r(d-1)}$, every prime $p > y(R)$ satisfies $c_S(p) / p^{dr} \le 1/2$. -/
theorem shell_ratio_le_half {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) {R : ℝ} (hR : shellR3 d r ≤ R)
    {S : Finset (Fin d → ℤ)}
    (hc : ∀ p : Nat.Primes, patternModCount d r S p ≤ 2 * d * (p : ℕ) ^ (r * (d - 1)))
    {p : Nat.Primes} (hp : shellY r R < (p : ℝ)) :
    (patternModCount d r S p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) ≤ 1 / 2 := by
  have hy_pos : 0 < shellY r R :=
    lt_of_lt_of_le (by norm_num) (two_le_shellY hr ((shellR2_le_shellR3 d r).trans hR))
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
  have hsplit : ((p : ℕ) : ℝ) ^ (d * r) = ((p : ℕ) : ℝ) ^ (r * (d - 1)) * ((p : ℕ) : ℝ) ^ r := by
    rw [← pow_add]; congr 1; zify [hd]; ring
  have h1 : (patternModCount d r S p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) ≤
      (2 * (d : ℝ)) / ((p : ℕ) : ℝ) ^ r := by
    rw [hsplit, div_le_div_iff₀ (by positivity) (by positivity)]
    have hc_r : (patternModCount d r S p : ℝ) ≤ 2 * (d : ℝ) * ((p : ℕ) : ℝ) ^ (r * (d - 1)) := by
      exact_mod_cast hc p
    nlinarith [pow_pos hp_pos r]
  have hy_pow : (shellY r R) ^ r ≤ ((p : ℕ) : ℝ) ^ r := pow_le_pow_left₀ hy_pos.le hp.le r
  have h4d : 4 * (d : ℝ) ≤ ((p : ℕ) : ℝ) ^ r :=
    (four_mul_dim_le_shellY_rpow hd hr hR).trans hy_pow
  calc (patternModCount d r S p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r)
      ≤ (2 * (d : ℝ)) / ((p : ℕ) : ℝ) ^ r := h1
    _ ≤ (2 * (d : ℝ)) / (4 * (d : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h4d
    _ = 1 / 2 := by
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hd_ne]; ring

private lemma neg_log_one_sub_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ 2 * u := by
  have hpos : 0 < 1 - u := by linarith
  have hlog : -Real.log (1 - u) = Real.log (1 - u)⁻¹ := (Real.log_inv (1 - u)).symm
  rw [hlog]
  calc Real.log (1 - u)⁻¹ ≤ (1 - u)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    _ = u / (1 - u) := by field_simp [hpos.ne']; ring
    _ ≤ u / (1 / 2) := div_le_div_of_nonneg_left hu0 (by norm_num) (by linarith)
    _ = 2 * u := by ring

private lemma one_le_log_log_of_shellR2 {r : ℕ} (hr : 1 ≤ r) {R : ℝ} (hR : shellR2 r ≤ R) :
    1 ≤ Real.log (Real.log R) := by
  have hlogR : 16 ≤ Real.log R := by
    have h16 : (16 : ℝ) ≤ 16 * (r : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hle : Real.exp 16 ≤ R := (Real.exp_le_exp.mpr h16).trans hR
    rw [← Real.log_exp 16]; exact Real.log_le_log (Real.exp_pos _) hle
  have hexp1 : Real.exp 1 ≤ Real.log R := (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hlogR
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) hexp1

private lemma log_log_four_mul_le {r : ℕ} (hr : 1 ≤ r) {R : ℝ} (hR : shellR2 r ≤ R) :
    Real.log (Real.log (4 * R)) ≤ 2 * Real.log (Real.log R) := by
  have hR16 : 16 < R := (sixteen_lt_shellR2 hr).trans_le hR
  have hR_pos : 0 < R := by linarith
  have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith)
  have h4R_le : 4 * R ≤ R ^ 2 := by nlinarith
  have hlog4R : Real.log (4 * R) ≤ 2 * Real.log R := by
    calc Real.log (4 * R) ≤ Real.log (R ^ 2) := Real.log_le_log (by positivity) h4R_le
      _ = 2 * Real.log R := by rw [Real.log_pow]; push_cast; ring
  have hlog2_le1 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have h1 : 1 ≤ Real.log (Real.log R) := one_le_log_log_of_shellR2 hr hR
  calc Real.log (Real.log (4 * R))
      ≤ Real.log (2 * Real.log R) :=
        Real.log_le_log (Real.log_pos (by linarith)) hlog4R
    _ = Real.log 2 + Real.log (Real.log R) := Real.log_mul two_ne_zero hlogR_pos.ne'
    _ ≤ 2 * Real.log (Real.log R) := by linarith

/-- Lemma `\label{lem:shell-cost}`: for every $d \ge 1$ there exists
$C_3(d) > 0$ such that for all $r \ge 1$ with $dr > 1$, all $R \ge R_3(d,r)$, and any radius $L$
and shell $S$ satisfying $R < L \le 2R$ and `\label{eq:shell-classes}`, the shell-avoidance
Euler product over $p > y(R)$ is positive, multipliable, and satisfies
$-\log \prod_{p > y(R)} (1 - c_S(p)/p^{dr}) \le C_3(d) \log\log R$. -/
theorem exists_shell_cost_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ C₃ > 0, ∀ {r : ℕ}, 1 ≤ r → 1 < d * r → ∀ {R : ℝ}, shellR3 d r ≤ R →
      ∀ {L : ℕ} {S : Finset (Fin d → ℤ)},
        R < (L : ℝ) → (L : ℝ) ≤ 2 * R →
        (∀ p : Nat.Primes, patternModCount d r S p ≤
          min (2 * d * (p : ℕ) ^ (r * (d - 1))) ((2 * L + 1) ^ d - (2 * L - 1) ^ d)) →
        let u (p : Nat.Primes) : ℝ :=
          (patternModCount d r S p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r)
        0 < (∏' p : Nat.Primes, if shellY r R < (p : ℝ) then 1 - u p else 1) ∧
        Multipliable (fun p : Nat.Primes ↦ if shellY r R < (p : ℝ) then 1 - u p else 1) ∧
        -Real.log (∏' p : Nat.Primes, if shellY r R < (p : ℝ) then 1 - u p else 1) ≤
          C₃ * Real.log (Real.log R) ∧
        Summable (fun p : Nat.Primes ↦
          if shellY r R < (p : ℝ) then -Real.log (1 - u p) else 0) ∧
        (∑' p : Nat.Primes,
          if shellY r R < (p : ℝ) then -Real.log (1 - u p) else 0) ≤
          C₃ * Real.log (Real.log R) := by
  obtain ⟨c₂, hc₂_pos, hmertens⟩ := exists_mertensSecondSum_le_log_log_add
  let c₅ : ℝ := 2 * (d : ℝ) * (2 + c₂)
  let c₆ : ℝ := 4 * (d : ℝ) * (3 : ℝ) ^ (d - 1)
  refine ⟨2 * (c₅ + c₆), by positivity, ?_⟩
  intro r hr hdr R hR L S hRL hL2R hc u
  have hR2 : shellR2 r ≤ R := (shellR2_le_shellR3 d r).trans hR
  have hR16 : 16 < R := (sixteen_lt_shellR2 hr).trans_le hR2
  have hR_pos : 0 < R := by linarith
  have hL_ge1 : 1 ≤ L := by
    have : (1 : ℝ) < (L : ℝ) := (by linarith : (1 : ℝ) < R).trans hRL
    exact_mod_cast this.le
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_ge1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hs2 : (2 : ℝ) ≤ ((d * r : ℕ) : ℝ) := by exact_mod_cast hdr
  have h1_le_loglog : 1 ≤ Real.log (Real.log R) := one_le_log_log_of_shellR2 hr hR2
  let X : ℝ := (2 * (L : ℝ)) ^ (1 / (r : ℝ))
  have h2L_ge1 : (1 : ℝ) ≤ 2 * (L : ℝ) := by linarith
  have hX_ge1 : 1 ≤ X := Real.one_le_rpow h2L_ge1 (by positivity)
  have hX_le_4R : X ≤ 4 * R := by
    calc X ≤ (2 * (L : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h2L_ge1
            (div_le_one_of_le₀ (by exact_mod_cast hr) hr_pos.le)
      _ = 2 * (L : ℝ) := Real.rpow_one _
      _ ≤ 4 * R := by linarith
  have hu_nn : ∀ p : Nat.Primes, 0 ≤ u p := fun p ↦ by dsimp only [u]; positivity
  have hu_half : ∀ p : Nat.Primes, shellY r R < (p : ℝ) → u p ≤ 1 / 2 := fun p hp ↦
    shell_ratio_le_half hd hr hR (fun q ↦ (hc q).trans (min_le_left _ _)) hp
  have hu_sum : Summable (fun p : Nat.Primes ↦ if shellY r R < (p : ℝ) then u p else 0) :=
    (summable_patternAvoid_ratio hdr S).of_nonneg_of_le
      (fun p ↦ by split_ifs <;> [exact hu_nn p; exact le_rfl])
      (fun p ↦ by split_ifs <;> [exact le_rfl; exact hu_nn p])
  let smallTerm (p : Nat.Primes) : ℝ :=
    if shellY r R < (p : ℝ) ∧ (p : ℝ) ≤ X then u p else 0
  let largeTerm (p : Nat.Primes) : ℝ :=
    if X < (p : ℝ) then u p else 0
  have hsmall_sum : Summable smallTerm :=
    hu_sum.of_nonneg_of_le
      (fun p ↦ by dsimp only [smallTerm]; split_ifs <;> [exact hu_nn p; exact le_rfl])
      (fun p ↦ by
        dsimp only [smallTerm]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd h1.1 h2
        · exact hu_nn p
        · exact le_rfl)
  have hlarge_sum : Summable largeTerm :=
    (summable_patternAvoid_ratio hdr S).of_nonneg_of_le
      (fun p ↦ by dsimp only [largeTerm]; split_ifs <;> [exact hu_nn p; exact le_rfl])
      (fun p ↦ by dsimp only [largeTerm]; split_ifs <;> [exact le_rfl; exact hu_nn p])
  have hsplit_le : ∀ p : Nat.Primes,
      (if shellY r R < (p : ℝ) then u p else 0) ≤ smallTerm p + largeTerm p := fun p ↦ by
    dsimp only [smallTerm, largeTerm]
    by_cases hy : shellY r R < (p : ℝ)
    · by_cases hX : (p : ℝ) ≤ X
      · simp [hy, hX, not_lt.mpr hX]
      · simp [hy, hX, lt_of_not_ge hX]
    · simp only [hy, false_and, ite_false, zero_add]
      split_ifs <;> [exact hu_nn p; exact le_rfl]
  have hsmall_bound : ∑' p : Nat.Primes, smallTerm p ≤ c₅ * Real.log (Real.log R) := by
    have hsupp : Function.support smallTerm ⊆ (primesUpTo ⌊4 * R⌋₊ : Set Nat.Primes) := by
      intro p hp
      simp only [Function.mem_support, smallTerm, ne_eq, ite_eq_right_iff, not_forall] at hp
      obtain ⟨hcond, _⟩ := hp
      rw [Finset.mem_coe, mem_primesUpTo_iff, Nat.le_floor_iff (by linarith)]
      exact hcond.2.trans hX_le_4R
    rw [tsum_eq_sum (s := primesUpTo ⌊4 * R⌋₊) fun p hp ↦
      by_contra fun hne ↦ hp (hsupp (Function.mem_support.mpr hne))]
    have hterm : ∀ p ∈ primesUpTo ⌊4 * R⌋₊, smallTerm p ≤ 2 * (d : ℝ) * ((p : ℕ) : ℝ)⁻¹ := by
      intro p _
      dsimp only [smallTerm]
      split_ifs with hcond
      · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
        have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.one_le
        have hsplit : ((p : ℕ) : ℝ) ^ (d * r) =
            ((p : ℕ) : ℝ) ^ (r * (d - 1)) * ((p : ℕ) : ℝ) ^ r := by
          rw [← pow_add]; congr 1; zify [hd]; ring
        have h1 : u p ≤ (2 * (d : ℝ)) / ((p : ℕ) : ℝ) ^ r := by
          dsimp only [u]
          rw [hsplit, div_le_div_iff₀ (by positivity) (by positivity)]
          have hc_r : (patternModCount d r S p : ℝ) ≤
              2 * (d : ℝ) * ((p : ℕ) : ℝ) ^ (r * (d - 1)) := by
            exact_mod_cast (hc p).trans (min_le_left _ _)
          nlinarith [pow_pos hp_pos r]
        have hp_le_pow : ((p : ℕ) : ℝ) ≤ ((p : ℕ) : ℝ) ^ r := by
          simpa using pow_le_pow_right₀ hp_ge1 hr
        calc u p ≤ (2 * (d : ℝ)) / ((p : ℕ) : ℝ) ^ r := h1
          _ ≤ (2 * (d : ℝ)) / ((p : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hp_pos hp_le_pow
          _ = 2 * (d : ℝ) * ((p : ℕ) : ℝ)⁻¹ := div_eq_mul_inv _ _
      · positivity
    have hsum_eq : ∑ p ∈ primesUpTo ⌊4 * R⌋₊, ((p : ℕ) : ℝ)⁻¹ =
        ∑ p ∈ Nat.primesLE ⌊4 * R⌋₊, (p : ℝ)⁻¹ := by
      refine Finset.sum_bij (fun p _ ↦ (p : ℕ)) ?_ ?_ ?_ ?_
      · intro p hp; exact Nat.mem_primesLE.mpr ⟨mem_primesUpTo_iff.mp hp, p.prop⟩
      · intro p₁ _ p₂ _ h; exact Subtype.ext h
      · intro n hn
        exact ⟨⟨n, (Nat.mem_primesLE.mp hn).2⟩,
          mem_primesUpTo_iff.mpr (Nat.mem_primesLE.mp hn).1, rfl⟩
      · intro _ _; rfl
    calc ∑ p ∈ primesUpTo ⌊4 * R⌋₊, smallTerm p
        ≤ ∑ p ∈ primesUpTo ⌊4 * R⌋₊, 2 * (d : ℝ) * ((p : ℕ) : ℝ)⁻¹ :=
          Finset.sum_le_sum hterm
      _ = 2 * (d : ℝ) * ∑ p ∈ Nat.primesLE ⌊4 * R⌋₊, (p : ℝ)⁻¹ := by
          rw [← Finset.mul_sum, hsum_eq]
      _ ≤ 2 * (d : ℝ) * (Real.log (Real.log (4 * R)) + c₂) :=
          mul_le_mul_of_nonneg_left (hmertens (4 * R) (by linarith)) (by positivity)
      _ ≤ 2 * (d : ℝ) * (2 * Real.log (Real.log R) + c₂ * Real.log (Real.log R)) := by
          have hll := log_log_four_mul_le hr hR2
          have hc2_le : c₂ ≤ c₂ * Real.log (Real.log R) := by nlinarith
          gcongr
      _ = c₅ * Real.log (Real.log R) := by dsimp only [c₅]; ring
  have hlarge_bound : ∑' p : Nat.Primes, largeTerm p ≤ c₆ := by
    let B : ℝ := 2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (L : ℝ) ^ (d - 1)
    have hB_nn : 0 ≤ B := by positivity
    have hterm_le : ∀ p : Nat.Primes,
        largeTerm p ≤ B * (if X < (p : ℝ) then (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ else 0) := by
      intro p
      dsimp only [largeTerm]
      split_ifs with hX
      · dsimp only [u]
        rw [div_eq_mul_inv, Real.rpow_natCast]
        have hc_card : (patternModCount d r S p : ℝ) ≤ B := by
          have h1 := (hc p).trans (min_le_right _ _)
          have h2 := h1.trans (shell_card_upper_bound hL_ge1)
          dsimp only [B]; exact_mod_cast h2
        exact mul_le_mul_of_nonneg_right hc_card (by positivity)
      · simp
    have htail_sum : Summable (fun p : Nat.Primes ↦
        B * (if X < (p : ℝ) then (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ else 0)) :=
      (summable_prime_gt_rpow_inv X (by linarith : (1 : ℝ) < ((d * r : ℕ) : ℝ))).mul_left B
    have htail := tsum_prime_gt_rpow_inv_le_two_mul hX_ge1 hs2
    have hprod_le : (L : ℝ) ^ (d - 1) * X ^ (1 - ((d * r : ℕ) : ℝ)) ≤ 1 := by
      have hX_pow : X ^ (1 - ((d * r : ℕ) : ℝ)) =
          (2 : ℝ) ^ ((1 - ((d * r : ℕ) : ℝ)) / (r : ℝ)) *
            (L : ℝ) ^ ((1 - ((d * r : ℕ) : ℝ)) / (r : ℝ)) := by
        dsimp only [X]
        rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div,
          Real.mul_rpow (by positivity) hL_pos.le]
      rw [hX_pow]
      have h2_le1 : (2 : ℝ) ^ ((1 - ((d * r : ℕ) : ℝ)) / (r : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hr_pos.le)
      have hL_comb : (L : ℝ) ^ (d - 1) * (L : ℝ) ^ ((1 - ((d * r : ℕ) : ℝ)) / (r : ℝ)) ≤ 1 := by
        rw [← Real.rpow_natCast (L : ℝ) (d - 1), ← Real.rpow_add hL_pos]
        have hexp_le0 : ((d - 1 : ℕ) : ℝ) + (1 - ((d * r : ℕ) : ℝ)) / (r : ℝ) ≤ 0 := by
          have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            rw [Nat.cast_sub hd, Nat.cast_one]
          rw [hd_sub, Nat.cast_mul]
          have hEq : (d : ℝ) - 1 + (1 - (d : ℝ) * (r : ℝ)) / (r : ℝ) = 1 / (r : ℝ) - 1 := by
            field_simp [hr_pos.ne']; ring
          rw [hEq]
          have : 1 / (r : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hr) hr_pos.le
          linarith
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hL_ge1) hexp_le0
      calc (L : ℝ) ^ (d - 1) *
            ((2 : ℝ) ^ ((1 - ((d * r : ℕ) : ℝ)) / (r : ℝ)) *
              (L : ℝ) ^ ((1 - ((d * r : ℕ) : ℝ)) / (r : ℝ)))
          = (2 : ℝ) ^ ((1 - ((d * r : ℕ) : ℝ)) / (r : ℝ)) *
              ((L : ℝ) ^ (d - 1) * (L : ℝ) ^ ((1 - ((d * r : ℕ) : ℝ)) / (r : ℝ))) := by ring
        _ ≤ 1 * 1 := mul_le_mul h2_le1 hL_comb (by positivity) zero_le_one
        _ = 1 := one_mul 1
    calc ∑' p : Nat.Primes, largeTerm p
        ≤ ∑' p : Nat.Primes,
            B * (if X < (p : ℝ) then (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ else 0) :=
          hlarge_sum.tsum_le_tsum hterm_le htail_sum
      _ = B * ∑' p : Nat.Primes,
            (if X < (p : ℝ) then (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ else 0) := tsum_mul_left
      _ ≤ B * (2 * X ^ (1 - ((d * r : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left htail hB_nn
      _ = c₆ * ((L : ℝ) ^ (d - 1) * X ^ (1 - ((d * r : ℕ) : ℝ))) := by dsimp only [B, c₆]; ring
      _ ≤ c₆ * 1 := mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = c₆ := mul_one _
  have hsum_u_le : (∑' p : Nat.Primes, if shellY r R < (p : ℝ) then u p else 0) ≤
      c₅ * Real.log (Real.log R) + c₆ := by
    calc (∑' p : Nat.Primes, if shellY r R < (p : ℝ) then u p else 0)
        ≤ ∑' p : Nat.Primes, (smallTerm p + largeTerm p) :=
          hu_sum.tsum_le_tsum hsplit_le (hsmall_sum.add hlarge_sum)
      _ = (∑' p : Nat.Primes, smallTerm p) + ∑' p : Nat.Primes, largeTerm p :=
          hsmall_sum.tsum_add hlarge_sum
      _ ≤ c₅ * Real.log (Real.log R) + c₆ := add_le_add hsmall_bound hlarge_bound
  let f (p : Nat.Primes) : ℝ := if shellY r R < (p : ℝ) then -u p else 0
  have hf_pos : ∀ p : Nat.Primes, 0 < 1 + f p := fun p ↦ by
    dsimp only [f]; split_ifs with hp
    · linarith [hu_half p hp]
    · norm_num
  have hf_sum : Summable f :=
    (hu_sum.neg).congr fun p ↦ by dsimp only [f]; split_ifs <;> ring
  have hlog_sum : Summable (fun p : Nat.Primes ↦ Real.log (1 + f p)) :=
    Real.summable_log_one_add_of_summable hf_sum
  have hneg_log_eq : (fun p : Nat.Primes ↦ -Real.log (1 + f p)) =
      fun p : Nat.Primes ↦ if shellY r R < (p : ℝ) then -Real.log (1 - u p) else 0 := by
    ext p; dsimp only [f]; split_ifs <;> simp [sub_eq_add_neg]
  have hneg_log_sum : Summable (fun p : Nat.Primes ↦
      if shellY r R < (p : ℝ) then -Real.log (1 - u p) else 0) := by
    rw [← hneg_log_eq]; exact hlog_sum.neg
  have hfactor_eq : (fun p : Nat.Primes ↦ 1 + f p) =
      fun p : Nat.Primes ↦ if shellY r R < (p : ℝ) then 1 - u p else 1 := by
    ext p; dsimp only [f]; split_ifs <;> ring
  have hhasProd := Real.hasProd_of_hasSum_log hf_pos hlog_sum.hasSum
  rw [hfactor_eq] at hhasProd
  have htprod_eq : (∏' p : Nat.Primes, if shellY r R < (p : ℝ) then 1 - u p else 1) =
      Real.exp (∑' p : Nat.Primes, Real.log (1 + f p)) := hhasProd.tprod_eq
  have hneg_log_bound : (∑' p : Nat.Primes,
      if shellY r R < (p : ℝ) then -Real.log (1 - u p) else 0) ≤
        2 * (c₅ + c₆) * Real.log (Real.log R) := by
    have hpt : ∀ p : Nat.Primes,
        (if shellY r R < (p : ℝ) then -Real.log (1 - u p) else 0) ≤
          2 * (if shellY r R < (p : ℝ) then u p else 0) := fun p ↦ by
      split_ifs with hp
      · exact neg_log_one_sub_le_two_mul (hu_nn p) (hu_half p hp)
      · norm_num
    calc (∑' p : Nat.Primes, if shellY r R < (p : ℝ) then -Real.log (1 - u p) else 0)
        ≤ ∑' p : Nat.Primes, 2 * (if shellY r R < (p : ℝ) then u p else 0) :=
          hneg_log_sum.tsum_le_tsum hpt (hu_sum.mul_left 2)
      _ = 2 * ∑' p : Nat.Primes, (if shellY r R < (p : ℝ) then u p else 0) := tsum_mul_left
      _ ≤ 2 * (c₅ * Real.log (Real.log R) + c₆) := by gcongr
      _ ≤ 2 * (c₅ + c₆) * Real.log (Real.log R) := by
          have hc₆_nn : 0 ≤ c₆ := by positivity
          nlinarith
  refine ⟨htprod_eq ▸ Real.exp_pos _, ⟨_, hhasProd⟩, ?_, hneg_log_sum, hneg_log_bound⟩
  rw [htprod_eq, Real.log_exp, ← tsum_neg, hneg_log_eq]
  exact hneg_log_bound

end ShellCost

end Papers.arxiv_2609_25457
