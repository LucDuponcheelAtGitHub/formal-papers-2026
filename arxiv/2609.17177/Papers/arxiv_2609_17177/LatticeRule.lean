module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijun Wang, "Finite Borel asymptotic
   dimension of bounded-to-one commutative monoid actions", arXiv:2609.17177,
   https://arxiv.org/abs/2609.17177. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.GreedyMarker
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.PiLex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Window Lattice Rule on $\mathbb{Z}^r$

This module formalizes Section 6, Part 1 (Lemma 6.1) of Ruijun Wang,
*Finite Borel asymptotic dimension of bounded-to-one commutative monoid actions*
(`arXiv:2609.17177`):

1. **Lattice boxes $C_R$ and close graph $H_R$**: `boxFinset`, `card_boxFinset`,
   `latticeCloseGraph`, and the degree bound `ncard_neighborSet_latticeCloseGraph_le`.
2. **Stagewise greedy marker selection**: `greedyLatticeStage`, `greedyLatticeSelected`,
   independence and $2R$-covering for proper colorings of $H_R$ (`greedyLatticeSelected_indep`,
   `greedyLatticeSelected_covering`), radius-$2Rk$ locality
   (`greedyLatticeStage_iff_of_agree_on_ball`), and translation equivariance
   (`greedyLatticeStage_translate`).
3. **Finite-window rule $\mathcal{A}$ and shift $\psi_c$**: `latticeWindowRule` and
   `latticeWindowShift` of window radius $W = 2R(q + 1)$, together with the sub-box partition
   index `boxIdx` and the $3^r$ image cardinality bound `lem_lattice_rule`.
-/

public section

namespace Papers.arxiv_2609_17177

section LatticeBox

/-- The centered integer lattice box $C_R = [-R, R]^r \cap \mathbb{Z}^r$. -/
@[expose] def boxFinset (r R : ℕ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset fun _ : Fin r ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)

/-- Definitional unfolding of `boxFinset`. -/
lemma boxFinset_def (r R : ℕ) :
    boxFinset r R = Fintype.piFinset fun _ : Fin r ↦ Finset.Icc (-(R : ℤ)) (R : ℤ) := rfl

/-- A lattice vector belongs to $C_R$ if and only if its $\ell^\infty$ norm is at most $R$. -/
@[simp, grind =]
theorem mem_boxFinset_iff {r R : ℕ} {v : Fin r → ℤ} :
    v ∈ boxFinset r R ↔ Descriptive.intVecSupNorm v ≤ R := by
  rw [boxFinset_def, Fintype.mem_piFinset, Descriptive.intVecSupNorm_le_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.mem_Icc]
  constructor
  · rintro ⟨hlo, hhi⟩
    omega
  · intro habs
    omega

/-- The cardinality of the lattice box $C_R \subseteq \mathbb{Z}^r$ is $(2R + 1)^r$. -/
theorem card_boxFinset (r R : ℕ) : (boxFinset r R).card = (2 * R + 1) ^ r := by
  rw [boxFinset_def, Fintype.card_piFinset]
  have hcard : (Finset.Icc (-(R : ℤ)) (R : ℤ)).card = 2 * R + 1 := by
    rw [Int.card_Icc]
    omega
  simp [hcard]

/-- The origin $0 \in \mathbb{Z}^r$ lies in $C_R$ for every $R \ge 0$. -/
theorem zero_mem_boxFinset {r R : ℕ} : (0 : Fin r → ℤ) ∈ boxFinset r R := by
  simp

/-- The lattice box $C_R$ is symmetric under negation. -/
theorem neg_mem_boxFinset {r R : ℕ} {v : Fin r → ℤ} (hv : v ∈ boxFinset r R) :
    -v ∈ boxFinset r R := by
  rw [mem_boxFinset_iff] at hv ⊢
  simpa using hv

/-- Minkowski sum inclusion $C_{R_1} + C_{R_2} \subseteq C_{R_1 + R_2}$. -/
theorem add_mem_boxFinset {r R₁ R₂ : ℕ} {u v : Fin r → ℤ}
    (hu : u ∈ boxFinset r R₁) (hv : v ∈ boxFinset r R₂) :
    u + v ∈ boxFinset r (R₁ + R₂) := by
  rw [mem_boxFinset_iff] at hu hv ⊢
  exact (Descriptive.intVecSupNorm_add_le u v).trans (Nat.add_le_add hu hv)

/-- Difference inclusion $C_R - C_R \subseteq C_{2R}$. -/
theorem sub_mem_boxFinset {r R : ℕ} {u v : Fin r → ℤ}
    (hu : u ∈ boxFinset r R) (hv : v ∈ boxFinset r R) :
    u - v ∈ boxFinset r (2 * R) := by
  have hsum : u + -v ∈ boxFinset r (R + R) := add_mem_boxFinset hu (neg_mem_boxFinset hv)
  have h2 : R + R = 2 * R := by ring
  rwa [sub_eq_add_neg, ← h2]

/-- Monotonicity $C_{R_1} \subseteq C_{R_2}$ for $R_1 \le R_2$. -/
theorem boxFinset_mono {r R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) :
    boxFinset r R₁ ⊆ boxFinset r R₂ := by
  intro v hv
  rw [mem_boxFinset_iff] at hv ⊢
  exact hv.trans hR

/-- As a set, `boxFinset r R` coincides with `Descriptive.supBall r R`. -/
theorem coe_boxFinset_eq_supBall (r R : ℕ) :
    (boxFinset r R : Set (Fin r → ℤ)) = Descriptive.supBall r R := by
  ext v
  simp

/-- Removing $0$ from $C_R$ leaves $(2R + 1)^r - 1$ elements. -/
theorem card_erase_zero_boxFinset (r R : ℕ) :
    ((boxFinset r R).erase 0).card = (2 * R + 1) ^ r - 1 := by
  rw [Finset.card_erase_of_mem zero_mem_boxFinset, card_boxFinset]

end LatticeBox

section LatticeCloseGraph

/-- The distance-$2R$ graph $H_R$ on $\mathbb{Z}^r$, joining distinct vertices $g \ne h$ with
$\|g - h\|_\infty \le 2R$. -/
@[expose]
def latticeCloseGraph (r R : ℕ) : SimpleGraph (Fin r → ℤ) where
  Adj g h := g ≠ h ∧ Descriptive.intVecSupDist g h ≤ 2 * R
  symm := ⟨fun _ _ ⟨hne, hdist⟩ ↦ ⟨hne.symm, by rwa [Descriptive.intVecSupDist_comm]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional characterization of adjacency in `latticeCloseGraph r R`. -/
@[simp, grind =]
lemma latticeCloseGraph_adj {r R : ℕ} {g h : Fin r → ℤ} :
    (latticeCloseGraph r R).Adj g h ↔ g ≠ h ∧ Descriptive.intVecSupDist g h ≤ 2 * R :=
  Iff.rfl

/-- Adjacency in $H_R$ is equivalent to $h - g \in C_{2R} \setminus \{0\}$. -/
theorem latticeCloseGraph_adj_iff_sub_mem {r R : ℕ} {g h : Fin r → ℤ} :
    (latticeCloseGraph r R).Adj g h ↔ h - g ∈ (boxFinset r (2 * R)).erase 0 := by
  rw [latticeCloseGraph_adj, Finset.mem_erase, mem_boxFinset_iff, sub_ne_zero, ne_comm,
    Descriptive.intVecSupDist_comm, Descriptive.intVecSupDist_def]

/-- The neighborhood of $g$ in $H_R$ equals the translate $g + (C_{2R} \setminus \{0\})$. -/
theorem neighborSet_latticeCloseGraph_eq_image (r R : ℕ) (g : Fin r → ℤ) :
    (latticeCloseGraph r R).neighborSet g =
      (((boxFinset r (2 * R)).erase 0).image (fun v ↦ g + v) : Set (Fin r → ℤ)) := by
  ext h
  simp only [SimpleGraph.mem_neighborSet, latticeCloseGraph_adj_iff_sub_mem, Finset.coe_image,
    Set.mem_image, Finset.mem_coe]
  constructor
  · intro hh
    exact ⟨h - g, hh, add_sub_cancel g h⟩
  · rintro ⟨v, hv, rfl⟩
    simpa [add_sub_cancel_left] using hv

/-- Every vertex in $H_R$ has a finite neighborhood. -/
theorem finite_neighborSet_latticeCloseGraph (r R : ℕ) (g : Fin r → ℤ) :
    ((latticeCloseGraph r R).neighborSet g).Finite := by
  rw [neighborSet_latticeCloseGraph_eq_image]
  exact Finset.finite_toSet _

/-- For all $r, R \in \mathbb{N}$, every vertex of $H_R$ has degree at most $(4R + 1)^r - 1$. -/
theorem ncard_neighborSet_latticeCloseGraph_le {r R : ℕ} (g : Fin r → ℤ) :
    ((latticeCloseGraph r R).neighborSet g).ncard ≤ (4 * R + 1) ^ r - 1 := by
  rw [neighborSet_latticeCloseGraph_eq_image, Set.ncard_coe_finset]
  calc (((boxFinset r (2 * R)).erase 0).image (fun v ↦ g + v)).card
      ≤ ((boxFinset r (2 * R)).erase 0).card := Finset.card_image_le
    _ = (2 * (2 * R) + 1) ^ r - 1 := card_erase_zero_boxFinset r (2 * R)
    _ = (4 * R + 1) ^ r - 1 := by ring_nf

end LatticeCloseGraph

section GreedyLatticeSelection

/-- Stage $k$ of greedy marker selection on $\mathbb{Z}^r$ with respect to $H_R$ and coloring
$c : \mathbb{Z}^r \to \mathrm{Fin}\,q$: at stage $k + 1$, every vertex of color $k$ with no
neighbor in stage $k$ is added. -/
def greedyLatticeStage (r R q : ℕ) (c : (Fin r → ℤ) → Fin q) : ℕ → (Fin r → ℤ) → Prop
  | 0 => fun _ ↦ False
  | k + 1 => fun g ↦
      greedyLatticeStage r R q c k g ∨
        ((c g).1 = k ∧ ∀ h, (latticeCloseGraph r R).Adj g h → ¬ greedyLatticeStage r R q c k h)

/-- Base stage $k = 0$ of `greedyLatticeStage` is empty. -/
@[simp, grind =]
lemma greedyLatticeStage_zero (r R q : ℕ) (c : (Fin r → ℤ) → Fin q) (g : Fin r → ℤ) :
    greedyLatticeStage r R q c 0 g ↔ False := Iff.rfl

/-- Inductive step $k + 1$ of `greedyLatticeStage`. -/
@[simp, grind =]
lemma greedyLatticeStage_succ (r R q : ℕ) (c : (Fin r → ℤ) → Fin q) (k : ℕ) (g : Fin r → ℤ) :
    greedyLatticeStage r R q c (k + 1) g ↔
      greedyLatticeStage r R q c k g ∨
        ((c g).1 = k ∧ ∀ h, (latticeCloseGraph r R).Adj g h → ¬ greedyLatticeStage r R q c k h) :=
  Iff.rfl

/-- The final selected marker set $D$ obtained after all $q$ color stages. -/
def greedyLatticeSelected (r R q : ℕ) (c : (Fin r → ℤ) → Fin q) (g : Fin r → ℤ) : Prop :=
  greedyLatticeStage r R q c q g

/-- Definitional unfolding of `greedyLatticeSelected`. -/
lemma greedyLatticeSelected_def (r R q : ℕ) (c : (Fin r → ℤ) → Fin q) (g : Fin r → ℤ) :
    greedyLatticeSelected r R q c g ↔ greedyLatticeStage r R q c q g := Iff.rfl

/-- Any vertex selected by stage $k$ has color index strictly less than $k$. -/
theorem greedyLatticeStage_color_lt {r R q : ℕ} {c : (Fin r → ℤ) → Fin q} {k : ℕ} {g : Fin r → ℤ}
    (hg : greedyLatticeStage r R q c k g) : (c g).1 < k := by
  induction k with
  | zero => simp at hg
  | succ k ih =>
    rcases hg with hg | ⟨hc, _⟩
    · exact Nat.lt_succ_of_lt (ih hg)
    · omega

/-- Equivalence between `greedyLatticeStage r R q c k` and
`Descriptive.greedyMarkerStage (2 * R) Set.univ c k`. -/
theorem greedyLatticeStage_iff_mem_greedyMarkerStage (r R q : ℕ)
    (c : (Fin r → ℤ) → Fin q) (k : ℕ) (g : Fin r → ℤ) :
    greedyLatticeStage r R q c k g ↔
      g ∈ Descriptive.greedyMarkerStage (2 * R) Set.univ c k := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [greedyLatticeStage_succ, Descriptive.mem_greedyMarkerStage_succ_iff]
    refine or_congr (ih g) ?_
    simp only [Set.mem_univ, true_and]
    refine and_congr_right fun hcg ↦ ?_
    constructor
    · intro hno w hw
      have hwk : greedyLatticeStage r R q c k w := (ih w).mpr hw
      have hcw : (c w).1 < k := greedyLatticeStage_color_lt hwk
      have hne : g ≠ w := fun heq ↦ by
        rw [heq] at hcg
        omega
      by_contra! hle
      exact hno w ⟨hne, hle⟩ hwk
    · intro hfar h hadj hhk
      have hgt := hfar h ((ih h).mp hhk)
      exact Nat.not_lt.mpr hadj.2 hgt

/-- Equivalence between `greedyLatticeSelected r R q c` and
`Descriptive.greedyMarkerSet (2 * R) Set.univ c`. -/
theorem greedyLatticeSelected_iff_mem_greedyMarkerSet (r R q : ℕ)
    (c : (Fin r → ℤ) → Fin q) (g : Fin r → ℤ) :
    greedyLatticeSelected r R q c g ↔
      g ∈ Descriptive.greedyMarkerSet (2 * R) Set.univ c := by
  rw [greedyLatticeSelected_def, Descriptive.greedyMarkerSet_def]
  exact greedyLatticeStage_iff_mem_greedyMarkerStage r R q c q g

/-- For any proper coloring $c$ of $H_R$, the greedy selected set $D$ is independent in $H_R$. -/
theorem greedyLatticeSelected_indep {r R q : ℕ} {c : (Fin r → ℤ) → Fin q}
    (hc : ∀ {g h}, (latticeCloseGraph r R).Adj g h → c g ≠ c h) :
    ∀ {g h}, greedyLatticeSelected r R q c g → greedyLatticeSelected r R q c h →
      ¬ (latticeCloseGraph r R).Adj g h := by
  have hsep : Descriptive.IsSupSeparatedColoring (2 * R) Set.univ c := by
    intro u v _ _ huv hdist
    exact hc ⟨huv, hdist⟩
  intro g h hg hh hadj
  have hg' := (greedyLatticeSelected_iff_mem_greedyMarkerSet r R q c g).mp hg
  have hh' := (greedyLatticeSelected_iff_mem_greedyMarkerSet r R q c h).mp hh
  have hgt := Descriptive.greedyMarkerSet_sep hsep hg' hh' hadj.1
  exact Nat.not_lt.mpr hadj.2 hgt

/-- Every vertex $g \in \mathbb{Z}^r$ lies within $\ell^\infty$ distance $2R$ of some vertex in the
greedy selected set $D$. -/
theorem greedyLatticeSelected_covering {r R q : ℕ} (c : (Fin r → ℤ) → Fin q) :
    ∀ g : Fin r → ℤ, ∃ d : Fin r → ℤ,
      greedyLatticeSelected r R q c d ∧ Descriptive.intVecSupDist g d ≤ 2 * R := by
  intro g
  obtain ⟨d, hd, hdist⟩ := Descriptive.exists_mem_greedyMarkerSet_dist_le (2 * R) Set.univ c
    (Set.mem_univ g)
  exact ⟨d, (greedyLatticeSelected_iff_mem_greedyMarkerSet r R q c d).mpr hd, hdist⟩

/-- Two-center, two-coloring locality: `greedyLatticeStage` at stage $k$ agrees at $g_1$ and $g_2$
whenever the shifted colorings agree on $C_{2Rk}$. -/
theorem greedyLatticeStage_iff_of_ball_eq (r R q : ℕ)
    (c₁ c₂ : (Fin r → ℤ) → Fin q) (k : ℕ) (g₁ g₂ : Fin r → ℤ)
    (hagree : ∀ v ∈ boxFinset r (2 * R * k), c₁ (g₁ + v) = c₂ (g₂ + v)) :
    greedyLatticeStage r R q c₁ k g₁ ↔ greedyLatticeStage r R q c₂ k g₂ := by
  rw [greedyLatticeStage_iff_mem_greedyMarkerStage, greedyLatticeStage_iff_mem_greedyMarkerStage]
  refine Descriptive.mem_greedyMarkerStage_iff_of_ball_eq (2 * R) k fun v hv ↦ ?_
  refine ⟨by simp, fun _ ↦ hagree v ?_⟩
  rw [mem_boxFinset_iff]
  have hmul : 2 * R * k = k * (2 * R) := Nat.mul_comm _ _
  rwa [hmul]

/-- Radius-$2Rk$ locality of `greedyLatticeStage`: membership of $g$ at stage $k$ depends only on
the coloring on $g + C_{2Rk}$. -/
theorem greedyLatticeStage_iff_of_agree_on_ball (r R q : ℕ)
    (c₁ c₂ : (Fin r → ℤ) → Fin q) (k : ℕ) (g : Fin r → ℤ)
    (hagree : ∀ v ∈ boxFinset r (2 * R * k), c₁ (g + v) = c₂ (g + v)) :
    greedyLatticeStage r R q c₁ k g ↔ greedyLatticeStage r R q c₂ k g :=
  greedyLatticeStage_iff_of_ball_eq r R q c₁ c₂ k g g hagree

/-- Translation equivariance of `greedyLatticeStage` under shifts $x \mapsto g_0 + x$. -/
theorem greedyLatticeStage_translate (r R q : ℕ)
    (c : (Fin r → ℤ) → Fin q) (k : ℕ) (g₀ g : Fin r → ℤ) :
    greedyLatticeStage r R q (fun x ↦ c (g₀ + x)) k g ↔
      greedyLatticeStage r R q c k (g₀ + g) :=
  greedyLatticeStage_iff_of_ball_eq r R q (fun x ↦ c (g₀ + x)) c k g (g₀ + g)
    fun v _ ↦ by rw [add_assoc]

/-- Translation equivariance of `greedyLatticeSelected` under shifts $x \mapsto g_0 + x$. -/
theorem greedyLatticeSelected_translate (r R q : ℕ)
    (c : (Fin r → ℤ) → Fin q) (g₀ g : Fin r → ℤ) :
    greedyLatticeSelected r R q (fun x ↦ c (g₀ + x)) g ↔
      greedyLatticeSelected r R q c (g₀ + g) :=
  greedyLatticeStage_translate r R q c q g₀ g

end GreedyLatticeSelection

section FiniteWindowRule

/-- Extension of a local coloring pattern on $C_{2R(q+1)}$ to all of $\mathbb{Z}^r$ by repeating
the origin color outside $C_{2R(q+1)}$. -/
@[expose] def extendWindowColoring (r R q : ℕ)
    (w : boxFinset r (2 * R * (q + 1)) → Fin q) (x : Fin r → ℤ) : Fin q :=
  if hx : x ∈ boxFinset r (2 * R * (q + 1)) then w ⟨x, hx⟩
  else w ⟨0, zero_mem_boxFinset⟩

/-- Definitional unfolding of `extendWindowColoring`. -/
lemma extendWindowColoring_def (r R q : ℕ)
    (w : boxFinset r (2 * R * (q + 1)) → Fin q) (x : Fin r → ℤ) :
    extendWindowColoring r R q w x =
      if hx : x ∈ boxFinset r (2 * R * (q + 1)) then w ⟨x, hx⟩
      else w ⟨0, zero_mem_boxFinset⟩ := rfl

/-- Inside $C_{2R(q+1)}$, `extendWindowColoring` agrees with the given window coloring `w`. -/
@[simp, grind =]
lemma extendWindowColoring_apply_of_mem {r R q : ℕ}
    (w : boxFinset r (2 * R * (q + 1)) → Fin q) {x : Fin r → ℤ}
    (hx : x ∈ boxFinset r (2 * R * (q + 1))) :
    extendWindowColoring r R q w x = w ⟨x, hx⟩ := by
  simp [extendWindowColoring_def, hx]

/-- The finite-window rule $\mathcal{A} : \{0,\dots,q-1\}^{C_{2R(q+1)}} \to C_{2R}$, selecting
the lexicographically least $v \in C_{2R}$ satisfying `greedyLatticeSelected` for the extended
coloring, or $0 \in C_{2R}$ if no candidate is selected. -/
noncomputable def latticeWindowRule (r R q : ℕ)
    (w : boxFinset r (2 * R * (q + 1)) → Fin q) : boxFinset r (2 * R) := by
  classical
  let candidates : Finset (Fin r → ℤ) :=
    (boxFinset r (2 * R)).filter fun v ↦
      greedyLatticeSelected r R q (extendWindowColoring r R q w) v
  by_cases hne : candidates.Nonempty
  · let m : Lex (Fin r → ℤ) := (candidates.image toLex).min' (hne.image toLex)
    have hm : ofLex m ∈ boxFinset r (2 * R) := by
      have hm_mem : m ∈ candidates.image toLex := Finset.min'_mem _ _
      rcases Finset.mem_image.mp hm_mem with ⟨v, hv, rfl⟩
      exact (Finset.mem_filter.mp hv).1
    exact ⟨ofLex m, hm⟩
  · exact ⟨0, zero_mem_boxFinset⟩

/-- Whenever at least one displacement $v \in C_{2R}$ is selected under the extended window
coloring, `latticeWindowRule r R q w` returns a selected displacement in $C_{2R}$. -/
theorem latticeWindowRule_selected_of_exists {r R q : ℕ}
    (w : boxFinset r (2 * R * (q + 1)) → Fin q)
    (hex : ∃ v ∈ boxFinset r (2 * R),
      greedyLatticeSelected r R q (extendWindowColoring r R q w) v) :
    greedyLatticeSelected r R q (extendWindowColoring r R q w)
      (latticeWindowRule r R q w).1 := by
  classical
  let candidates : Finset (Fin r → ℤ) :=
    (boxFinset r (2 * R)).filter fun v ↦
      greedyLatticeSelected r R q (extendWindowColoring r R q w) v
  have hne : candidates.Nonempty := by
    rcases hex with ⟨v, hv, hsel⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hsel⟩⟩
  have hval : (latticeWindowRule r R q w).1 =
      ofLex ((candidates.image toLex).min' (hne.image toLex)) := by
    simp [latticeWindowRule, candidates, hne]
  rw [hval]
  have hm_mem : (candidates.image toLex).min' (hne.image toLex) ∈ candidates.image toLex :=
    Finset.min'_mem _ _
  rcases Finset.mem_image.mp hm_mem with ⟨v, hv, heq⟩
  have hv_eq : ofLex ((candidates.image toLex).min' (hne.image toLex)) = v := by
    rw [← heq]
    rfl
  rw [hv_eq]
  exact (Finset.mem_filter.mp hv).2

/-- When no candidate in $C_{2R}$ is selected under the extended window coloring,
`latticeWindowRule r R q w` defaults to $0 \in C_{2R}$. -/
theorem latticeWindowRule_eq_zero_of_not_exists {r R q : ℕ}
    (w : boxFinset r (2 * R * (q + 1)) → Fin q)
    (hno : ¬ ∃ v ∈ boxFinset r (2 * R),
      greedyLatticeSelected r R q (extendWindowColoring r R q w) v) :
    latticeWindowRule r R q w = ⟨0, zero_mem_boxFinset⟩ := by
  classical
  let candidates : Finset (Fin r → ℤ) :=
    (boxFinset r (2 * R)).filter fun v ↦
      greedyLatticeSelected r R q (extendWindowColoring r R q w) v
  have hnot : ¬ candidates.Nonempty := by
    rintro ⟨v, hv⟩
    rcases Finset.mem_filter.mp hv with ⟨hvbox, hvsel⟩
    exact hno ⟨v, hvbox, hvsel⟩
  simp [latticeWindowRule, candidates, hnot]

/-- The shifted point $\psi_c(g) = g + \mathcal{A}((c(g + v))_{v \in C_{2R(q+1)}})$. -/
@[expose] noncomputable def latticeWindowShift (r R q : ℕ)
    (c : (Fin r → ℤ) → Fin q) (g : Fin r → ℤ) : Fin r → ℤ :=
  g + (latticeWindowRule r R q (fun v ↦ c (g + v.1)) : Fin r → ℤ)

/-- Definitional unfolding of `latticeWindowShift`. -/
lemma latticeWindowShift_def (r R q : ℕ)
    (c : (Fin r → ℤ) → Fin q) (g : Fin r → ℤ) :
    latticeWindowShift r R q c g =
      g + (latticeWindowRule r R q (fun v ↦ c (g + v.1)) : Fin r → ℤ) := rfl

private lemma extendWindowColoring_selected_iff {r R q : ℕ}
    (c : (Fin r → ℤ) → Fin q) (g : Fin r → ℤ) {v : Fin r → ℤ}
    (hv : v ∈ boxFinset r (2 * R)) :
    greedyLatticeSelected r R q
      (extendWindowColoring r R q (fun u ↦ c (g + u.1))) v ↔
      greedyLatticeSelected r R q c (g + v) := by
  rw [← greedyLatticeSelected_translate r R q c g v, greedyLatticeSelected_def,
    greedyLatticeSelected_def]
  refine greedyLatticeStage_iff_of_agree_on_ball r R q _ _ q v fun u hu ↦ ?_
  have hsum : v + u ∈ boxFinset r (2 * R + 2 * R * q) := add_mem_boxFinset hv hu
  have hrad : 2 * R + 2 * R * q = 2 * R * (q + 1) := by ring
  rw [hrad] at hsum
  simp [hsum]

/-- For every $g \in \mathbb{Z}^r$, the image $\psi_c(g)$ belongs to the greedy selected set $D$. -/
theorem latticeWindowShift_mem_selected {r R q : ℕ}
    (c : (Fin r → ℤ) → Fin q) (g : Fin r → ℤ) :
    greedyLatticeSelected r R q c (latticeWindowShift r R q c g) := by
  obtain ⟨d, hd, hdist⟩ := greedyLatticeSelected_covering c g
  have hv₀ : d - g ∈ boxFinset r (2 * R) := by
    rw [mem_boxFinset_iff, ← Descriptive.intVecSupDist_def, Descriptive.intVecSupDist_comm]
    exact hdist
  have hg_add : g + (d - g) = d := add_sub_cancel g d
  have hex : ∃ v ∈ boxFinset r (2 * R),
      greedyLatticeSelected r R q
        (extendWindowColoring r R q (fun u ↦ c (g + u.1))) v := by
    refine ⟨d - g, hv₀, (extendWindowColoring_selected_iff c g hv₀).mpr ?_⟩
    rwa [hg_add]
  have hrule_sel := latticeWindowRule_selected_of_exists (fun u ↦ c (g + u.1)) hex
  have hrule_box := (latticeWindowRule r R q (fun u ↦ c (g + u.1))).2
  rw [latticeWindowShift_def]
  exact (extendWindowColoring_selected_iff c g hrule_box).mp hrule_sel

/-- If $g \in C_R$, then $\psi_c(g) \in C_{3R}$. -/
theorem latticeWindowShift_mem_boxFinset {r R q : ℕ}
    (c : (Fin r → ℤ) → Fin q) {g : Fin r → ℤ} (hg : g ∈ boxFinset r R) :
    latticeWindowShift r R q c g ∈ boxFinset r (3 * R) := by
  rw [latticeWindowShift_def]
  have hsum := add_mem_boxFinset hg (latticeWindowRule r R q (fun v ↦ c (g + v.1))).2
  have h3 : R + 2 * R = 3 * R := by ring
  rwa [h3] at hsum

end FiniteWindowRule

section LatticeRuleBound

/-- Partition index in $\{0, 1, 2\}^r$ splitting $[-3R, 3R]^r$ into $3^r$ sub-boxes
$[-3R, -R]$, $[-R + 1, R]$, and $[R + 1, 3R]$ along each coordinate. -/
@[expose] def boxIdx (R : ℕ) {r : ℕ} (x : Fin r → ℤ) : Fin r → Fin 3 :=
  fun i ↦ if x i ≤ -(R : ℤ) then 0 else if x i ≤ (R : ℤ) then 1 else 2

/-- Definitional unfolding of `boxIdx`. -/
lemma boxIdx_def (R : ℕ) {r : ℕ} (x : Fin r → ℤ) :
    boxIdx R x = fun i ↦ if x i ≤ -(R : ℤ) then 0 else if x i ≤ (R : ℤ) then 1 else 2 := rfl

/-- Two points in $C_{3R}$ with the same sub-box index lie within $\ell^\infty$ distance $2R$. -/
theorem intVecSupDist_le_of_boxIdx_eq {r R : ℕ} {x y : Fin r → ℤ}
    (hx : x ∈ boxFinset r (3 * R)) (hy : y ∈ boxFinset r (3 * R))
    (hidx : boxIdx R x = boxIdx R y) :
    Descriptive.intVecSupDist x y ≤ 2 * R := by
  rw [mem_boxFinset_iff, Descriptive.intVecSupNorm_le_iff] at hx hy
  rw [Descriptive.intVecSupDist_def, Descriptive.intVecSupNorm_le_iff]
  intro i
  have hxi := hx i
  have hyi := hy i
  have hi := congr_fun hidx i
  simp only [boxIdx_def] at hi
  simp only [Pi.sub_apply]
  split_ifs at hi with hx1 hy1 hy2 hx2 hy3 hy4
  all_goals simp at hi
  all_goals omega

/-- On $D \cap C_{3R}$, the sub-box index map `boxIdx R` is injective whenever $c$ is a proper
coloring of $H_R$. -/
theorem injOn_boxIdx_selected {r R q : ℕ} {c : (Fin r → ℤ) → Fin q}
    (hc : ∀ {g h}, (latticeCloseGraph r R).Adj g h → c g ≠ c h) :
    Set.InjOn (boxIdx R)
      {x : Fin r → ℤ | x ∈ boxFinset r (3 * R) ∧ greedyLatticeSelected r R q c x} := by
  rintro x ⟨hxbox, hxsel⟩ y ⟨hybox, hysel⟩ hidx
  by_contra hne
  have hdist : Descriptive.intVecSupDist x y ≤ 2 * R :=
    intVecSupDist_le_of_boxIdx_eq hxbox hybox hidx
  exact greedyLatticeSelected_indep hc hxsel hysel ⟨hne, hdist⟩

/-- **Finite-window lattice rule bound** (Lemma 6.1, Eq. (10)):
for $r, R, q \in \mathbb{N}$ and any proper $q$-coloring $c$ of $H_R$, the image of $C_R$ under
$\psi_c$ has cardinality at most $3^r$. -/
theorem lem_lattice_rule {r R q : ℕ}
    {c : (Fin r → ℤ) → Fin q} (hc : ∀ {g h}, (latticeCloseGraph r R).Adj g h → c g ≠ c h) :
    (Finset.univ.image (fun g : boxFinset r R ↦ latticeWindowShift r R q c g.1)).card ≤ 3 ^ r := by
  let img : Finset (Fin r → ℤ) :=
    Finset.univ.image (fun g : boxFinset r R ↦ latticeWindowShift r R q c g.1)
  have hinj : Set.InjOn (boxIdx R) (img : Set (Fin r → ℤ)) := by
    refine (injOn_boxIdx_selected hc).mono ?_
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    rcases hx with ⟨g, _, rfl⟩
    exact ⟨latticeWindowShift_mem_boxFinset c g.2, latticeWindowShift_mem_selected c g.1⟩
  calc img.card
      = (img.image (boxIdx R)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin r → Fin 3)).card := Finset.card_le_univ _
    _ = 3 ^ r := by simp

end LatticeRuleBound

end Papers.arxiv_2609_17177
