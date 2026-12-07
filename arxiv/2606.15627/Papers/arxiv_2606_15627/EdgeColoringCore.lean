module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Su Gao, Tianhao Wang, "Strong Marker Sets for Arbitrary Generating Sets", arXiv:2606.15627,
https://arxiv.org/abs/2606.15627. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2606_15627.Prelims
public import PaperLib.Combinatorics.EdgeColoring.Vizing

/-!
# Continuous Proper Edge Coloring from Strong Marker Sets

This module implements the Section 5 (`cor:coloring`, `SMLAG.tex:188-192, 1406-1461`) continuous
proper edge $(2|S| + 1)$-coloring engine for `Descriptive.schreierGraph (A := Bool) S` on
$F(2^{\mathbb{Z}^n})$ from any clopen strong marker set existence theorem:

1. **Symmetric orientation decomposition (`posHalf`)**: given a finite set
   $S \subseteq \mathbb{Z}^n$, forms $S_{\mathrm{sym}} = (S \setminus \{0\}) \cup -(S \setminus
   \{0\})$
   and extracts the lexicographically positive half $S_+ \subseteq S_{\mathrm{sym}}$ with
   $S_+ \sqcup (-S_+) = S_{\mathrm{sym}}$, $|S_+| \le |S|$, and
   `schreierGraph S = schreierGraph S_+`.
2. **Staggered per-direction thresholds (`dirThresh`, `sepThreshold`)**: enumerates $S_+$ as
   $v_0, \dots, v_{m-1}$ and defines recursively even positive thresholds $t_0 = 2$,
   $t_{r+1} = 2((t_r + 1) M_{\mathrm{norm}} + 1)$ so that $(t_r + 1)\|v_r\|_2 < t_s \|v_s\|_2$
   whenever $r < s$, preventing cross-direction collisions on the unique exceptional color $2m$.
3. **Clopen interval coloring (`backDist`, `fwdDist`, `dirEdgeColor`)**: decomposes every
   $v_r$-orbit into intervals between consecutive markers of a $d_0$-separated clopen strong marker
   set $M$, alternates colors $\{2r, 2r + 1\}$ with a single parity-flipping insertion of color $2m$
   at offset $t_r$ in odd-length intervals, and proves both properness and continuity.
4. **Main theorem (`exists_continuous_proper_edgeColoring_of_strongMarker`)**: assembles the
   symmetric edge labeling on `Descriptive.schreierGraph (A := Bool) S` into `Fin (2 * S.card + 1)`.

## Main declarations

- `Papers.arxiv_2606_15627.isLexPos`, `Papers.arxiv_2606_15627.symmClosure`,
  `Papers.arxiv_2606_15627.posHalf`,
  `Papers.arxiv_2606_15627.schreierGraph_eq_schreierGraph_posHalf`: canonical orientation
  decomposition of $S \subseteq \mathbb{Z}^n$.
- `Papers.arxiv_2606_15627.normBound`, `Papers.arxiv_2606_15627.dirThresh`,
  `Papers.arxiv_2606_15627.sepThreshold`: staggered per-direction thresholds and Euclidean
  separation constant $d_0$.
- `Papers.arxiv_2606_15627.backDist`, `Papers.arxiv_2606_15627.fwdDist`,
  `Papers.arxiv_2606_15627.intervalColor`, `Papers.arxiv_2606_15627.dirEdgeColor`:
  clopen distance functions to neighboring markers and directional interval coloring.
- `Papers.arxiv_2606_15627.exists_continuous_proper_edgeColoring_of_strongMarker`: continuous
  proper edge $(2|S| + 1)$-coloring of `Descriptive.schreierGraph (A := Bool) S`.

## Source correspondence

- Source paper: `SMLAG.tex` (`arXiv:2606.15627`)
- Corollary 1.3 and Section 5 (`SMLAG.tex:188-192, 1406-1461`):
  `posHalf`, `dirThresh`, `sepThreshold`, `dirEdgeColor`,
  `exists_continuous_proper_edgeColoring_of_strongMarker`.

## Formalization Notes

- In `SMLAG.tex:1433-1455`, the proof uses a single fixed threshold $a_v = 10$
  across all directions $v \in S$. If two distinct directions $v \ne w$ satisfy $10 v = 11 w$ (e.g.
  $v = (11, 0)$, $w = (10, 0)$ in a non-minimal generating set), edges $(z + 10 v, z + 11 v)$ and
  $(z + 10 w, z + 11 w)$ share the vertex $z + 10 v = z + 11 w$ and both receive the exceptional
  color $2m + 1$. Replacing the fixed threshold $10$ by staggered direction-dependent thresholds
  $t_r$ satisfying $(t_r + 1)\|v_r\|_2 < t_s \|v_s\|_2$ for $r < s$ eliminates this collision
  without changing the theorem statement.
-/

public section

namespace Papers.arxiv_2606_15627

open Set Descriptive SimpleGraph
open scoped ENNReal Sym2

section SymmetricOrientation

/-- A lattice vector $v \in \mathbb{Z}^n$ is *lexicographically positive* if its first nonzero
coordinate is strictly positive. -/
def isLexPos {n : ℕ} (v : Fin n → ℤ) : Prop :=
  ∃ i : Fin n, (∀ j : Fin n, j < i → v j = 0) ∧ 0 < v i

lemma isLexPos_def {n : ℕ} (v : Fin n → ℤ) :
    isLexPos v ↔ ∃ i : Fin n, (∀ j : Fin n, j < i → v j = 0) ∧ 0 < v i := Iff.rfl

lemma isLexPos_ne_zero {n : ℕ} {v : Fin n → ℤ} (hv : isLexPos v) : v ≠ 0 := by
  rcases hv with ⟨i, _, hvi⟩
  intro h0
  simp [h0] at hvi

lemma not_isLexPos_neg_of_isLexPos {n : ℕ} {v : Fin n → ℤ} (hv : isLexPos v) :
    ¬ isLexPos (-v) := by
  rcases hv with ⟨i, hi0, hvi⟩
  rintro ⟨k, hk0, hvk⟩
  rcases lt_trichotomy i k with hik | rfl | hki
  · have := hk0 i hik; simp only [Pi.neg_apply, neg_eq_zero] at this; omega
  · simp only [Pi.neg_apply] at hvk; omega
  · have := hi0 k hki; simp only [Pi.neg_apply, this, neg_zero] at hvk; omega

lemma isLexPos_or_isLexPos_neg {n : ℕ} {v : Fin n → ℤ} (hv : v ≠ 0) :
    isLexPos v ∨ isLexPos (-v) := by
  let supp : Finset (Fin n) := Finset.univ.filter fun i ↦ v i ≠ 0
  have hne : supp.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hv; ext i; by_contra hvi
    have : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩
    simp [hemp] at this
  let i := supp.min' hne
  have hi_mem : v i ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem supp hne)).2
  have hi0 : ∀ j : Fin n, j < i → v j = 0 := by
    intro j hji; by_contra hvj
    exact not_lt_of_ge (Finset.min'_le supp j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩)) hji
  rcases lt_or_gt_of_ne hi_mem with hlt | hgt
  · exact Or.inr ⟨i, fun j hj ↦ by simp [hi0 j hj], by simp [hlt]⟩
  · exact Or.inl ⟨i, hi0, hgt⟩

lemma isLexPos_neg_iff {n : ℕ} {v : Fin n → ℤ} :
    isLexPos (-v) ↔ v ≠ 0 ∧ ¬ isLexPos v :=
  ⟨fun h ↦ ⟨fun h0 ↦ isLexPos_ne_zero h (by simp [h0]), fun hp ↦
    not_isLexPos_neg_of_isLexPos hp h⟩, fun ⟨hv,
      hnp⟩ ↦ (isLexPos_or_isLexPos_neg hv).resolve_left hnp⟩

/-- The symmetrized nonzero set $(S \setminus \{0\}) \cup -(S \setminus \{0\})$. -/
def symmClosure {n : ℕ} (S : Finset (Fin n → ℤ)) : Finset (Fin n → ℤ) :=
  S.erase 0 ∪ (S.erase 0).image Neg.neg

lemma symmClosure_def {n : ℕ} (S : Finset (Fin n → ℤ)) :
    symmClosure S = S.erase 0 ∪ (S.erase 0).image Neg.neg := by
  unfold symmClosure; rfl

lemma mem_symmClosure_iff {n : ℕ} {S : Finset (Fin n → ℤ)} {v : Fin n → ℤ} :
    v ∈ symmClosure S ↔ (v ≠ 0 ∧ v ∈ S) ∨ (-v ≠ 0 ∧ -v ∈ S) := by
  simp only [symmClosure_def, Finset.mem_union, Finset.mem_erase, Finset.mem_image]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨w, ⟨hw0, hwS⟩, rfl⟩; exact ⟨by simpa using hw0, by simpa using hwS⟩
  · rintro ⟨hv0, hvS⟩; exact ⟨-v, ⟨hv0, hvS⟩, neg_neg v⟩

lemma neg_mem_symmClosure {n : ℕ} {S : Finset (Fin n → ℤ)} {v : Fin n → ℤ}
    (hv : v ∈ symmClosure S) : -v ∈ symmClosure S := by
  rw [mem_symmClosure_iff] at hv ⊢; rw [neg_neg]; exact hv.symm

/-- Canonical lexicographically positive orientation $S_+ \subseteq S_{\mathrm{sym}}$ of a finite
subset $S \subseteq \mathbb{Z}^n$. -/
noncomputable def posHalf {n : ℕ} (S : Finset (Fin n → ℤ)) : Finset (Fin n → ℤ) := by
  classical exact (symmClosure S).filter isLexPos

lemma mem_posHalf_iff {n : ℕ} {S : Finset (Fin n → ℤ)} {v : Fin n → ℤ} :
    v ∈ posHalf S ↔ v ∈ symmClosure S ∧ isLexPos v := by
  classical
  unfold posHalf
  simp

lemma ne_zero_of_mem_posHalf {n : ℕ} {S : Finset (Fin n → ℤ)} {v : Fin n → ℤ}
    (hv : v ∈ posHalf S) : v ≠ 0 :=
  isLexPos_ne_zero (mem_posHalf_iff.mp hv).2

lemma disjoint_posHalf_neg {n : ℕ} (S : Finset (Fin n → ℤ)) :
    Disjoint (posHalf S) ((posHalf S).image Neg.neg) := by
  rw [Finset.disjoint_left]
  intro u hu hneg
  rcases Finset.mem_image.mp hneg with ⟨v, hv, rfl⟩
  exact not_isLexPos_neg_of_isLexPos (mem_posHalf_iff.mp hv).2 (mem_posHalf_iff.mp hu).2

lemma posHalf_union_neg_eq_symmClosure {n : ℕ} (S : Finset (Fin n → ℤ)) :
    posHalf S ∪ (posHalf S).image Neg.neg = symmClosure S := by
  ext u
  simp only [Finset.mem_union, Finset.mem_image, mem_posHalf_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨hu, _⟩ | ⟨v, ⟨hv, _⟩, rfl⟩)
    · exact hu
    · exact neg_mem_symmClosure hv
  · intro hu
    have hu0 : u ≠ 0 := by
      rcases mem_symmClosure_iff.mp hu with ⟨h0, _⟩ | ⟨h0, _⟩
      · exact h0
      · exact neg_ne_zero.mp h0
    rcases isLexPos_or_isLexPos_neg hu0 with hp | hnp
    · exact Or.inl ⟨hu, hp⟩
    · exact Or.inr ⟨-u, ⟨neg_mem_symmClosure hu, hnp⟩, neg_neg u⟩

lemma card_posHalf_le {n : ℕ} (S : Finset (Fin n → ℤ)) :
    (posHalf S).card ≤ S.card := by
  classical
  let fold : (Fin n → ℤ) → (Fin n → ℤ) := fun v ↦ if isLexPos v then v else -v
  have hsub : posHalf S ⊆ S.image fold := by
    intro u hu
    obtain ⟨hus, hup⟩ := mem_posHalf_iff.mp hu
    rcases mem_symmClosure_iff.mp hus with ⟨_, huS⟩ | ⟨_, hnuS⟩
    · exact Finset.mem_image.mpr ⟨u, huS, by simp [fold, hup]⟩
    · exact Finset.mem_image.mpr ⟨-u, hnuS, by
        simp [fold, not_isLexPos_neg_of_isLexPos hup]⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma nonempty_posHalf_of_closure_eq_top {n : ℕ} (hn : 1 ≤ n) {S : Finset (Fin n → ℤ)}
    (hgen : AddSubgroup.closure (S : Set (Fin n → ℤ)) = ⊤) :
    (posHalf S).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hsym : symmClosure S = ∅ := by
    rw [← posHalf_union_neg_eq_symmClosure, hemp, Finset.image_empty, Finset.empty_union]
  have hS0 : (S : Set (Fin n → ℤ)) ⊆ ({0} : Set (Fin n → ℤ)) := by
    intro v hv; rw [Set.mem_singleton_iff]; by_contra hv0
    have : v ∈ symmClosure S := mem_symmClosure_iff.mpr (Or.inl ⟨hv0, Finset.mem_coe.mp hv⟩)
    simp [hsym] at this
  have hle : AddSubgroup.closure (S : Set (Fin n → ℤ)) ≤ ⊥ :=
    (AddSubgroup.closure_mono hS0).trans_eq AddSubgroup.closure_singleton_zero
  rw [hgen, top_le_iff] at hle
  let i₀ : Fin n := ⟨0, hn⟩
  have he0 : Combinatorics.Grid.stdBasisVec n i₀ ∈ (⊤ : AddSubgroup (Fin n → ℤ)) := trivial
  rw [← hle, AddSubgroup.mem_bot] at he0
  exact Combinatorics.Grid.stdBasisVec_ne_zero i₀ he0

/-- Replacing $S$ by its lexicographically positive half $S_+$ leaves the Schreier graph on
$F(2^{\mathbb{Z}^n})$ unchanged. -/
theorem schreierGraph_eq_schreierGraph_posHalf {n : ℕ} (S : Finset (Fin n → ℤ)) :
    Descriptive.schreierGraph (A := Bool) (S : Set (Fin n → ℤ)) =
      Descriptive.schreierGraph (A := Bool) (posHalf S : Set (Fin n → ℤ)) := by
  ext x y
  simp only [schreierGraph_adj_iff, Finset.mem_coe]
  refine and_congr_right fun hxy ↦ ⟨?_, ?_⟩
  · rintro ⟨s, hs, hstep⟩
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp only [neg_zero, freeShift_zero] at hstep
      exact hxy (or_self_iff.mp hstep)
    have hsym : s ∈ symmClosure S := mem_symmClosure_iff.mpr (Or.inl ⟨hs0, hs⟩)
    rw [← posHalf_union_neg_eq_symmClosure, Finset.mem_union, Finset.mem_image] at hsym
    rcases hsym with hsp | ⟨v, hvp, rfl⟩
    · exact ⟨s, hsp, hstep⟩
    · refine ⟨v, hvp, ?_⟩; rw [neg_neg] at hstep; exact hstep.symm
  · rintro ⟨v, hvp, hstep⟩
    have hv_sym : v ∈ symmClosure S := by
      classical
      unfold posHalf at hvp
      exact (Finset.filter_subset _ _) hvp
    rcases mem_symmClosure_iff.mp hv_sym with ⟨_, hvS⟩ | ⟨_, hnvS⟩
    · exact ⟨v, hvS, hstep⟩
    · refine ⟨-v, hnvS, ?_⟩; rw [neg_neg]; exact hstep.symm

end SymmetricOrientation

section StaggeredThresholds

/-- Uniform integer upper bound $M_{\mathrm{norm}} \ge 1$ on $\lceil \|v\|_2 \rceil$ over
$v \in S$. -/
noncomputable def normBound {n : ℕ} (S : Finset (Fin n → ℤ)) : ℕ :=
  1 + S.sup fun v ↦ Nat.ceil (euclidNorm v)

lemma one_le_normBound {n : ℕ} (S : Finset (Fin n → ℤ)) : 1 ≤ normBound S :=
  Nat.le_add_right 1 _

lemma euclidNorm_le_normBound {n : ℕ} {S : Finset (Fin n → ℤ)} {v : Fin n → ℤ} (hv : v ∈ S) :
    euclidNorm v ≤ (normBound S : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr
    ((Finset.le_sup (f := fun u ↦ Nat.ceil (euclidNorm u)) hv).trans (Nat.le_add_left _ 1)))

lemma one_le_euclidNorm_of_ne_zero {n : ℕ} {v : Fin n → ℤ} (hv : v ≠ 0) :
    (1 : ℝ) ≤ euclidNorm v := by
  have hne : ∃ i : Fin n, v i ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  rcases hne with ⟨i, hi⟩
  have h1 : 1 ≤ intVecSupNorm v :=
    (Nat.succ_le_of_lt (Int.natAbs_pos.mpr hi)).trans (natAbs_le_intVecSupNorm v i)
  have h1' : (1 : ℝ) ≤ (intVecSupNorm v : ℝ) := by exact_mod_cast h1
  exact h1'.trans (intVecSupNorm_le_euclidNorm v)

/-- Staggered per-direction thresholds $t_0 = 2$, $t_{r+1} = 2((t_r + 1) M + 1)$. -/
def dirThresh (M : ℕ) : ℕ → ℕ
  | 0 => 2
  | r + 1 => 2 * ((dirThresh M r + 1) * M + 1)

lemma even_dirThresh (M r : ℕ) : Even (dirThresh M r) := by
  cases r with
  | zero => exact ⟨1, rfl⟩
  | succ r => exact ⟨(dirThresh M r + 1) * M + 1, two_mul _⟩

lemma two_le_dirThresh (M r : ℕ) : 2 ≤ dirThresh M r := by
  cases r with
  | zero => exact le_rfl
  | succ r => simp only [dirThresh]; omega

lemma dirThresh_mono {M : ℕ} (hM : 1 ≤ M) : Monotone (dirThresh M) := by
  refine monotone_nat_of_le_succ fun r ↦ ?_
  simp only [dirThresh]
  have h1 : dirThresh M r + 1 ≤ (dirThresh M r + 1) * M := Nat.le_mul_of_pos_right _ hM
  omega

lemma dirThresh_strict_norm_sep {n m : ℕ} {S : Finset (Fin n → ℤ)}
    (dir : Fin m ≃ posHalf S) {r s : Fin m} (hrs : r < s) :
    ((dirThresh (normBound (posHalf S)) r.1 + 1 : ℕ) : ℝ) * euclidNorm (dir r).1 <
      ((dirThresh (normBound (posHalf S)) s.1 : ℕ) : ℝ) * euclidNorm (dir s).1 := by
  set M := normBound (posHalf S)
  have hM : 1 ≤ M := one_le_normBound (posHalf S)
  have hnr : euclidNorm (dir r).1 ≤ (M : ℝ) := euclidNorm_le_normBound (dir r).2
  have hns : (1 : ℝ) ≤ euclidNorm (dir s).1 :=
    one_le_euclidNorm_of_ne_zero (ne_zero_of_mem_posHalf (dir s).2)
  have hmono : dirThresh M (r.1 + 1) ≤ dirThresh M s.1 := dirThresh_mono hM hrs
  have hstep : ((dirThresh M r.1 + 1) * M : ℝ) < (dirThresh M (r.1 + 1) : ℝ) := by
    have hnat : (dirThresh M r.1 + 1) * M < dirThresh M (r.1 + 1) := by simp only [dirThresh]; omega
    exact_mod_cast hnat
  calc ((dirThresh M r.1 + 1 : ℕ) : ℝ) * euclidNorm (dir r).1
      ≤ ((dirThresh M r.1 + 1 : ℕ) : ℝ) * (M : ℝ) :=
        mul_le_mul_of_nonneg_left hnr (Nat.cast_nonneg _)
    _ = ((dirThresh M r.1 + 1) * M : ℝ) := by push_cast; rfl
    _ < (dirThresh M (r.1 + 1) : ℝ) := hstep
    _ ≤ (dirThresh M s.1 : ℝ) := Nat.cast_le.mpr hmono
    _ ≤ (dirThresh M s.1 : ℝ) * euclidNorm (dir s).1 :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hns

/-- Global Euclidean separation threshold $d_0$ dominating $2(t_r + 1)\|v_r\|_2$ for all
directions $r$. -/
noncomputable def sepThreshold {n : ℕ} (S : Finset (Fin n → ℤ)) : ℕ :=
  let S_pos := posHalf S
  let M := normBound S_pos
  2 * (dirThresh M S_pos.card + 1) * M + 5

lemma one_le_sepThreshold {n : ℕ} (S : Finset (Fin n → ℤ)) : 1 ≤ sepThreshold S := by
  simp only [sepThreshold]; omega

lemma two_mul_dirThresh_add_one_mul_norm_lt_sepThreshold {n : ℕ} {S : Finset (Fin n → ℤ)}
    (r : Fin (posHalf S).card) :
    2 * ((dirThresh (normBound (posHalf S)) r.1 + 1 : ℕ) : ℝ) *
      euclidNorm ((posHalf S).equivFin.symm r).1 < (sepThreshold S : ℝ) := by
  let S_pos := posHalf S
  let M := normBound S_pos
  have htr : dirThresh M r.1 ≤ dirThresh M S_pos.card :=
    dirThresh_mono (one_le_normBound S_pos) (le_of_lt r.2)
  have hnr : euclidNorm ((posHalf S).equivFin.symm r).1 ≤ (M : ℝ) :=
    euclidNorm_le_normBound ((posHalf S).equivFin.symm r).2
  have hmul : 2 * (dirThresh M r.1 + 1) * M ≤ 2 * (dirThresh M S_pos.card + 1) * M :=
    Nat.mul_le_mul_right M (Nat.mul_le_mul_left 2 (Nat.add_le_add_right htr 1))
  have hnat : 2 * (dirThresh M r.1 + 1) * M < sepThreshold S := by
    change 2 * (dirThresh M r.1 + 1) * M < 2 * (dirThresh M S_pos.card + 1) * M + 5
    omega
  calc 2 * ((dirThresh M r.1 + 1 : ℕ) : ℝ) * euclidNorm ((posHalf S).equivFin.symm r).1
      ≤ 2 * ((dirThresh M r.1 + 1 : ℕ) : ℝ) * (M : ℝ) :=
        mul_le_mul_of_nonneg_left hnr (by positivity)
    _ = ((2 * (dirThresh M r.1 + 1) * M : ℕ) : ℝ) := by push_cast; ring
    _ < (sepThreshold S : ℝ) := Nat.cast_lt.mpr hnat

lemma dirThresh_add_two_mul_norm_lt_sepThreshold {n : ℕ} {S : Finset (Fin n → ℤ)}
    (r : Fin (posHalf S).card) :
    ((dirThresh (normBound (posHalf S)) r.1 + 2 : ℕ) : ℝ) *
      euclidNorm ((posHalf S).equivFin.symm r).1 < (sepThreshold S : ℝ) := by
  have hle : ((dirThresh (normBound (posHalf S)) r.1 + 2 : ℕ) : ℝ) ≤
      2 * ((dirThresh (normBound (posHalf S)) r.1 + 1 : ℕ) : ℝ) := by
    have : dirThresh (normBound (posHalf S)) r.1 + 2 ≤
        2 * (dirThresh (normBound (posHalf S)) r.1 + 1) := by omega
    exact_mod_cast this
  exact (mul_le_mul_of_nonneg_right hle (euclidNorm_nonneg _)).trans_lt
    (two_mul_dirThresh_add_one_mul_norm_lt_sepThreshold r)

end StaggeredThresholds

section IntervalColoring

/-- Least $b \in \mathbb{N}$ such that $(-b \cdot v) +ᵥ x \in M$. -/
noncomputable def backDist {n : ℕ} (M : Set (addFreePart Bool (Fin n → ℤ)))
    (v : Fin n → ℤ) (x : addFreePart Bool (Fin n → ℤ)) : ℕ := by
  classical
  exact if h : ∃ b : ℕ, freeShift (-((b : ℤ) • v)) x ∈ M then Nat.find h else 0

/-- Least $a \ge 1$ such that $(a \cdot v) +ᵥ x \in M$. -/
noncomputable def fwdDist {n : ℕ} (M : Set (addFreePart Bool (Fin n → ℤ)))
    (v : Fin n → ℤ) (x : addFreePart Bool (Fin n → ℤ)) : ℕ := by
  classical
  exact if h : ∃ a : ℕ, 1 ≤ a ∧ freeShift ((a : ℤ) • v) x ∈ M then Nat.find h else 1

lemma backDist_mem {n : ℕ} {M : Set (addFreePart Bool (Fin n → ℤ))} {v : Fin n → ℤ}
    {x : addFreePart Bool (Fin n → ℤ)} (h : ∃ b : ℕ, freeShift (-((b : ℤ) • v)) x ∈ M) :
    freeShift (-((backDist M v x : ℤ) • v)) x ∈ M := by
  classical
  simp only [backDist, h, ↓reduceDIte]
  exact Nat.find_spec h

lemma backDist_le {n : ℕ} {M : Set (addFreePart Bool (Fin n → ℤ))} {v : Fin n → ℤ}
    {x : addFreePart Bool (Fin n → ℤ)} {b : ℕ} (hb : freeShift (-((b : ℤ) • v)) x ∈ M) :
    backDist M v x ≤ b := by
  classical
  have h : ∃ b' : ℕ, freeShift (-((b' : ℤ) • v)) x ∈ M := ⟨b, hb⟩
  simp only [backDist, h, ↓reduceDIte]
  exact Nat.find_le hb

lemma backDist_minimal {n : ℕ} {M : Set (addFreePart Bool (Fin n → ℤ))} {v : Fin n → ℤ}
    {x : addFreePart Bool (Fin n → ℤ)} {k : ℕ} (hk : k < backDist M v x) :
    freeShift (-((k : ℤ) • v)) x ∉ M := by
  classical
  by_cases h : ∃ b : ℕ, freeShift (-((b : ℤ) • v)) x ∈ M
  · simp only [backDist, h, ↓reduceDIte] at hk; exact Nat.find_min h hk
  · simp only [backDist, h, ↓reduceDIte] at hk; omega

lemma backDist_eq_zero_iff {n : ℕ} {M : Set (addFreePart Bool (Fin n → ℤ))} {v : Fin n → ℤ}
    {x : addFreePart Bool (Fin n → ℤ)} (h : ∃ b : ℕ, freeShift (-((b : ℤ) • v)) x ∈ M) :
    backDist M v x = 0 ↔ x ∈ M := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ Nat.eq_zero_of_le_zero (backDist_le (b := 0) (by simpa using hx))⟩
  have hm := backDist_mem h; rw [h0] at hm; simpa using hm

lemma one_le_fwdDist {n : ℕ} (M : Set (addFreePart Bool (Fin n → ℤ)))
    (v : Fin n → ℤ) (x : addFreePart Bool (Fin n → ℤ)) :
    1 ≤ fwdDist M v x := by
  classical
  by_cases h : ∃ a : ℕ, 1 ≤ a ∧ freeShift ((a : ℤ) • v) x ∈ M
  · simp only [fwdDist, h, ↓reduceDIte]; exact (Nat.find_spec h).1
  · simp only [fwdDist, h, ↓reduceDIte, le_rfl]

lemma fwdDist_mem {n : ℕ} {M : Set (addFreePart Bool (Fin n → ℤ))} {v : Fin n → ℤ}
    {x : addFreePart Bool (Fin n → ℤ)}
    (h : ∃ a : ℕ, 1 ≤ a ∧ freeShift ((a : ℤ) • v) x ∈ M) :
    freeShift ((fwdDist M v x : ℤ) • v) x ∈ M := by
  classical
  simp only [fwdDist, h, ↓reduceDIte]
  exact (Nat.find_spec h).2

lemma fwdDist_le {n : ℕ} {M : Set (addFreePart Bool (Fin n → ℤ))} {v : Fin n → ℤ}
    {x : addFreePart Bool (Fin n → ℤ)} {a : ℕ} (ha1 : 1 ≤ a)
    (ha : freeShift ((a : ℤ) • v) x ∈ M) :
    fwdDist M v x ≤ a := by
  classical
  have h : ∃ a' : ℕ, 1 ≤ a' ∧ freeShift ((a' : ℤ) • v) x ∈ M := ⟨a, ha1, ha⟩
  simp only [fwdDist, h, ↓reduceDIte]
  exact Nat.find_le ⟨ha1, ha⟩

lemma fwdDist_minimal {n : ℕ} {M : Set (addFreePart Bool (Fin n → ℤ))} {v : Fin n → ℤ}
    {x : addFreePart Bool (Fin n → ℤ)} {k : ℕ} (hk1 : 1 ≤ k) (hk : k < fwdDist M v x) :
    freeShift ((k : ℤ) • v) x ∉ M := by
  classical
  by_cases h : ∃ a : ℕ, 1 ≤ a ∧ freeShift ((a : ℤ) • v) x ∈ M
  · simp only [fwdDist, h, ↓reduceDIte] at hk; exact fun hm ↦ Nat.find_min h hk ⟨hk1, hm⟩
  · simp only [fwdDist, h, ↓reduceDIte] at hk; omega

private lemma freeShift_neg_natCast_smul_freeShift {n : ℕ} (v : Fin n → ℤ)
    (x : addFreePart Bool (Fin n → ℤ)) (k : ℕ) :
    freeShift (-(((k + 1 : ℕ) : ℤ) • v)) (freeShift v x) =
      freeShift (-((k : ℤ) • v)) x := by
  rw [← freeShift_add]; congr 1; push_cast; module

private lemma freeShift_natCast_smul_freeShift {n : ℕ} (v : Fin n → ℤ)
    (x : addFreePart Bool (Fin n → ℤ)) (k : ℕ) :
    freeShift ((k : ℤ) • v) (freeShift v x) =
      freeShift (((k + 1 : ℕ) : ℤ) • v) x := by
  rw [← freeShift_add]; congr 1; push_cast; module

lemma backDist_freeShift_of_notMem {n : ℕ} {M : Set (addFreePart Bool (Fin n → ℤ))}
    {v : Fin n → ℤ} {x : addFreePart Bool (Fin n → ℤ)}
    (hb : ∃ b : ℕ, freeShift (-((b : ℤ) • v)) x ∈ M) (hx' : freeShift v x ∉ M) :
    backDist M v (freeShift v x) = backDist M v x + 1 := by
  have hb' : ∃ b : ℕ, freeShift (-((b : ℤ) • v)) (freeShift v x) ∈ M := by
    rcases hb with ⟨b, hbm⟩; exact ⟨b + 1, by rwa [freeShift_neg_natCast_smul_freeShift]⟩
  have hpos : 1 ≤ backDist M v (freeShift v x) := by
    by_contra h0; exact hx' ((backDist_eq_zero_iff hb').mp (by omega))
  refine le_antisymm ?_ ?_
  · refine backDist_le ?_; rw [freeShift_neg_natCast_smul_freeShift]; exact backDist_mem hb
  · have hm := backDist_mem hb'
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hk, freeShift_neg_natCast_smul_freeShift] at hm
    have hle : backDist M v x ≤ k := backDist_le hm
    omega

lemma fwdDist_freeShift_of_notMem {n : ℕ} {M : Set (addFreePart Bool (Fin n → ℤ))}
    {v : Fin n → ℤ} {x : addFreePart Bool (Fin n → ℤ)}
    (ha : ∃ a : ℕ, 1 ≤ a ∧ freeShift ((a : ℤ) • v) x ∈ M) (hx' : freeShift v x ∉ M) :
    fwdDist M v (freeShift v x) + 1 = fwdDist M v x := by
  have hge2 : 2 ≤ fwdDist M v x := by
    have h1 := one_le_fwdDist M v x
    by_contra hlt
    have hm := fwdDist_mem ha
    rw [show fwdDist M v x = 1 by omega, Nat.cast_one, one_smul] at hm
    exact hx' hm
  have ha' : ∃ a : ℕ, 1 ≤ a ∧ freeShift ((a : ℤ) • v) (freeShift v x) ∈ M := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fwdDist M v x ≠ 0)
    refine ⟨k, by omega, ?_⟩
    rw [freeShift_natCast_smul_freeShift]
    change freeShift ((k.succ : ℤ) • v) x ∈ M
    rw [← hk]
    exact fwdDist_mem ha
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fwdDist M v x ≠ 0)
    have hle : fwdDist M v (freeShift v x) ≤ k := by
      refine fwdDist_le (by omega) ?_
      rw [freeShift_natCast_smul_freeShift]
      change freeShift ((k.succ : ℤ) • v) x ∈ M
      rw [← hk]
      exact fwdDist_mem ha
    omega
  · refine fwdDist_le (by omega) ?_; rw [← freeShift_natCast_smul_freeShift]; exact fwdDist_mem ha'

lemma fwdDist_eq_one_of_freeShift_mem {n : ℕ} {M : Set (addFreePart Bool (Fin n → ℤ))}
    {v : Fin n → ℤ} {x : addFreePart Bool (Fin n → ℤ)} (hx' : freeShift v x ∈ M) :
    fwdDist M v x = 1 :=
  le_antisymm (fwdDist_le le_rfl (by simpa using hx')) (one_le_fwdDist M v x)

lemma backDist_freeShift_of_mem {n : ℕ} {M : Set (addFreePart Bool (Fin n → ℤ))}
    {v : Fin n → ℤ} {x : addFreePart Bool (Fin n → ℤ)} (hx' : freeShift v x ∈ M) :
    backDist M v (freeShift v x) = 0 :=
  (backDist_eq_zero_iff ⟨0, by simpa using hx'⟩).mpr hx'

lemma dirThresh_add_two_lt_intervalLen {n : ℕ} {S : Finset (Fin n → ℤ)}
    {M : Set (addFreePart Bool (Fin n → ℤ))}
    (hsep : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y →
      (sepThreshold S : ℝ≥0∞) ≤ orbitEuclidDist x y)
    (r : Fin (posHalf S).card) {x : addFreePart Bool (Fin n → ℤ)}
    (hb : ∃ b : ℕ, freeShift (-((b : ℤ) • ((posHalf S).equivFin.symm r).1)) x ∈ M)
    (ha : ∃ a : ℕ, 1 ≤ a ∧ freeShift ((a : ℤ) • ((posHalf S).equivFin.symm r).1) x ∈ M) :
    dirThresh (normBound (posHalf S)) r.1 + 2 <
      backDist M ((posHalf S).equivFin.symm r).1 x +
        fwdDist M ((posHalf S).equivFin.symm r).1 x := by
  let v := ((posHalf S).equivFin.symm r).1
  have hv0 : v ≠ 0 := ne_zero_of_mem_posHalf ((posHalf S).equivFin.symm r).2
  set b := backDist M v x
  set a := fwdDist M v x
  set L := b + a
  have ha1 : 1 ≤ a := one_le_fwdDist M v x
  let z := freeShift (-((b : ℤ) • v)) x
  let z' := freeShift ((a : ℤ) • v) x
  have hshift : z' = freeShift (((L : ℕ) : ℤ) • v) z := by
    dsimp [z, z', L]; rw [← freeShift_add]; congr 1; module
  have hne : z ≠ z' := by
    intro heq
    rcases smul_eq_zero.mp (eq_zero_of_freeShift_eq (hshift.symm.trans heq.symm)) with hL0 | hvz
    · exact absurd (Int.ofNat_eq_zero.mp hL0) (by omega)
    · exact hv0 hvz
  have hdist := hsep z (backDist_mem hb) z' (fwdDist_mem ha) hne ⟨((L : ℕ) : ℤ) • v, hshift.symm⟩
  rw [hshift, orbitEuclidDist_freeShift_eq] at hdist
  have hnorm : euclidNorm (((L : ℕ) : ℤ) • v) = (L : ℝ) * euclidNorm v := by
    rw [euclidNorm_def, intToEuclid_smul, norm_smul, Real.norm_eq_abs,
      ← Int.cast_abs, abs_of_nonneg (Int.natCast_nonneg _), Int.cast_natCast, euclidNorm_def]
  rw [hnorm, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (euclidNorm_nonneg _))] at hdist
  have hlt := (dirThresh_add_two_mul_norm_lt_sepThreshold r).trans_le hdist
  have hvpos : 0 < euclidNorm v := lt_of_lt_of_le zero_lt_one (one_le_euclidNorm_of_ne_zero hv0)
  exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right hlt hvpos.le)

/-- Directional interval edge color index in $\{0, \dots, 2m\}$ for direction $r < m$, threshold
$t$, interval length $L$, and 0-based edge offset $j < L$. -/
def intervalColor (m r t L j : ℕ) : ℕ :=
  if Even L then 2 * r + j % 2
  else if j < t then 2 * r + j % 2
  else if j = t then 2 * m
  else 2 * r + (j + 1) % 2

lemma intervalColor_lt {m r t : ℕ} (hr : r < m) (L j : ℕ) :
    intervalColor m r t L j < 2 * m + 1 := by
  unfold intervalColor; split_ifs <;> omega

lemma intervalColor_eq_exceptional_iff {m r t : ℕ} (hr : r < m) (L j : ℕ) :
    intervalColor m r t L j = 2 * m ↔ ¬ Even L ∧ j = t := by
  unfold intervalColor; split_ifs with hE hlt heq <;> simp_all <;> omega

lemma intervalColor_div_two_eq {m r t L j : ℕ} (hne : intervalColor m r t L j ≠ 2 * m) :
    intervalColor m r t L j / 2 = r := by
  unfold intervalColor at hne ⊢; split_ifs at hne ⊢ <;> omega

lemma intervalColor_zero {m r t L : ℕ} (ht : 2 ≤ t) :
    intervalColor m r t L 0 = 2 * r := by
  unfold intervalColor; split_ifs <;> omega

lemma intervalColor_sub_one {m r t L : ℕ} (hL : t + 3 ≤ L) :
    intervalColor m r t L (L - 1) = 2 * r + 1 := by
  unfold intervalColor
  split_ifs with hE hlt heq
  · rcases hE with ⟨k, rfl⟩; omega
  · omega
  · omega
  · rw [Nat.not_even_iff_odd] at hE; rcases hE with ⟨k, rfl⟩; omega

lemma intervalColor_ne_succ {m r t L j : ℕ} (hr : r < m) :
    intervalColor m r t L j ≠ intervalColor m r t L (j + 1) := by
  unfold intervalColor; split_ifs <;> omega

/-- Edge color in `Fin (2 * |S_+| + 1)` assigned to the directed edge $(x, v_r +ᵥ x)$ along the
$r$-th positive direction $v_r$. -/
noncomputable def dirEdgeColor {n : ℕ} (S : Finset (Fin n → ℤ))
    (M : Set (addFreePart Bool (Fin n → ℤ))) (r : Fin (posHalf S).card)
    (x : addFreePart Bool (Fin n → ℤ)) : Fin (2 * (posHalf S).card + 1) :=
  let v := ((posHalf S).equivFin.symm r).1
  let b := backDist M v x
  let a := fwdDist M v x
  ⟨intervalColor (posHalf S).card r.1 (dirThresh (normBound (posHalf S)) r.1) (b + a) b,
    intervalColor_lt r.2 _ _⟩

lemma dirEdgeColor_ne_freeShift {n : ℕ} {S : Finset (Fin n → ℤ)}
    {M : Set (addFreePart Bool (Fin n → ℤ))}
    (hsep : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y →
      (sepThreshold S : ℝ≥0∞) ≤ orbitEuclidDist x y)
    (r : Fin (posHalf S).card) {x : addFreePart Bool (Fin n → ℤ)}
    (hb : ∃ b : ℕ, freeShift (-((b : ℤ) • ((posHalf S).equivFin.symm r).1)) x ∈ M)
    (ha : ∃ a : ℕ, 1 ≤ a ∧ freeShift ((a : ℤ) • ((posHalf S).equivFin.symm r).1) x ∈ M) :
    dirEdgeColor S M r x ≠ dirEdgeColor S M r (freeShift ((posHalf S).equivFin.symm r).1 x) := by
  let v := ((posHalf S).equivFin.symm r).1
  intro heq
  have hval :
      intervalColor (posHalf S).card r.1 (dirThresh (normBound (posHalf S)) r.1)
        (backDist M v x + fwdDist M v x) (backDist M v x) =
      intervalColor (posHalf S).card r.1 (dirThresh (normBound (posHalf S)) r.1)
        (backDist M v (freeShift v x) + fwdDist M v (freeShift v x))
        (backDist M v (freeShift v x)) :=
    congrArg Fin.val heq
  by_cases hx' : freeShift v x ∈ M
  · have hlen := dirThresh_add_two_lt_intervalLen hsep r hb ha
    change dirThresh (normBound (posHalf S)) r.1 + 2 < backDist M v x + fwdDist M v x at hlen
    have ha1 : fwdDist M v x = 1 := fwdDist_eq_one_of_freeShift_mem hx'
    have hb0 : backDist M v (freeShift v x) = 0 := backDist_freeShift_of_mem hx'
    have hsub : backDist M v x = backDist M v x + fwdDist M v x - 1 := by omega
    nth_rw 2 [hsub] at hval
    rw [intervalColor_sub_one (by omega), hb0,
      intervalColor_zero (two_le_dirThresh _ _)] at hval
    omega
  · have hb' : backDist M v (freeShift v x) = backDist M v x + 1 :=
      backDist_freeShift_of_notMem hb hx'
    have ha' : fwdDist M v (freeShift v x) + 1 = fwdDist M v x :=
      fwdDist_freeShift_of_notMem ha hx'
    have hL' : backDist M v (freeShift v x) + fwdDist M v (freeShift v x) =
        backDist M v x + fwdDist M v x := by omega
    rw [hL', hb'] at hval
    exact intervalColor_ne_succ r.2 hval

lemma exists_marker_of_dirEdgeColor_eq_exceptional {n : ℕ} {S : Finset (Fin n → ℤ)}
    {M : Set (addFreePart Bool (Fin n → ℤ))} (r : Fin (posHalf S).card)
    {x w : addFreePart Bool (Fin n → ℤ)}
    (hb : ∃ b : ℕ, freeShift (-((b : ℤ) • ((posHalf S).equivFin.symm r).1)) x ∈ M)
    (hcol : (dirEdgeColor S M r x).1 = 2 * (posHalf S).card)
    (hw : w = x ∨ w = freeShift ((posHalf S).equivFin.symm r).1 x) :
    ∃ z ∈ M, ∃ α : ℕ,
      dirThresh (normBound (posHalf S)) r.1 ≤ α ∧
      α ≤ dirThresh (normBound (posHalf S)) r.1 + 1 ∧
      w = freeShift ((α : ℤ) • ((posHalf S).equivFin.symm r).1) z := by
  let v := ((posHalf S).equivFin.symm r).1
  have hjb : backDist M v x = dirThresh (normBound (posHalf S)) r.1 :=
    ((intervalColor_eq_exceptional_iff r.2 _ _).mp hcol).2
  refine ⟨freeShift (-((backDist M v x : ℤ) • v)) x, backDist_mem hb, ?_⟩
  rcases hw with hw1 | hw2
  · refine ⟨backDist M v x, by omega, by omega, ?_⟩
    dsimp only [v]; rw [hw1, ← freeShift_add]; simp
  · refine ⟨backDist M v x + 1, by omega, by omega, ?_⟩
    dsimp only [v]; rw [hw2, ← freeShift_add]; congr 1; push_cast; module

lemma isOpen_backDist_eq {n : ℕ} {M : Set (addFreePart Bool (Fin n → ℤ))} (hM : IsClopen M)
    {v : Fin n → ℤ} (hreach : ∀ x : addFreePart Bool (Fin n → ℤ),
      ∃ b : ℕ, freeShift (-((b : ℤ) • v)) x ∈ M) (k : ℕ) :
    IsOpen {x : addFreePart Bool (Fin n → ℤ) | backDist M v x = k} := by
  have heq : {x : addFreePart Bool (Fin n → ℤ) | backDist M v x = k} =
      (freeShift (-((k : ℤ) • v)) ⁻¹' M) ∩
        ⋂ i ∈ Finset.range k, (freeShift (-((i : ℤ) • v)) ⁻¹' Mᶜ) := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, Finset.mem_range,
      mem_compl_iff]
    refine ⟨fun hk ↦ ⟨hk ▸ backDist_mem (hreach x), fun i hi ↦ backDist_minimal (hk ▸ hi)⟩,
      fun ⟨hm, hmin⟩ ↦ le_antisymm (backDist_le hm) ?_⟩
    by_contra hlt
    exact hmin (backDist M v x) (Nat.lt_of_not_ge hlt) (backDist_mem (hreach x))
  rw [heq]
  exact (hM.isOpen.preimage (continuous_freeShift _)).inter
    (isOpen_biInter_finset fun i _ ↦ hM.isClosed.isOpen_compl.preimage (continuous_freeShift _))

lemma continuous_backDist {n : ℕ} {M : Set (addFreePart Bool (Fin n → ℤ))} (hM : IsClopen M)
    {v : Fin n → ℤ} (hreach : ∀ x : addFreePart Bool (Fin n → ℤ),
      ∃ b : ℕ, freeShift (-((b : ℤ) • v)) x ∈ M) :
    Continuous (backDist M v) := by
  rw [continuous_discrete_rng]; exact isOpen_backDist_eq hM hreach

lemma isOpen_fwdDist_eq {n : ℕ} {M : Set (addFreePart Bool (Fin n → ℤ))} (hM : IsClopen M)
    {v : Fin n → ℤ} (hreach : ∀ x : addFreePart Bool (Fin n → ℤ),
      ∃ a : ℕ, 1 ≤ a ∧ freeShift ((a : ℤ) • v) x ∈ M) (k : ℕ) :
    IsOpen {x : addFreePart Bool (Fin n → ℤ) | fwdDist M v x = k} := by
  by_cases hk1 : 1 ≤ k
  · have heq : {x : addFreePart Bool (Fin n → ℤ) | fwdDist M v x = k} =
        (freeShift ((k : ℤ) • v) ⁻¹' M) ∩
          ⋂ i ∈ Finset.Ico 1 k, (freeShift ((i : ℤ) • v) ⁻¹' Mᶜ) := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, Finset.mem_Ico,
        mem_compl_iff]
      refine ⟨fun hk ↦ ⟨hk ▸ fwdDist_mem (hreach x),
        fun i ⟨hi1, hik⟩ ↦ fwdDist_minimal hi1 (hk ▸ hik)⟩,
        fun ⟨hm, hmin⟩ ↦ le_antisymm (fwdDist_le hk1 hm) ?_⟩
      by_contra hlt
      exact hmin (fwdDist M v x) ⟨one_le_fwdDist M v x, Nat.lt_of_not_ge hlt⟩
        (fwdDist_mem (hreach x))
    rw [heq]
    exact (hM.isOpen.preimage (continuous_freeShift _)).inter
      (isOpen_biInter_finset fun i _ ↦ hM.isClosed.isOpen_compl.preimage (continuous_freeShift _))
  · have heq : {x : addFreePart Bool (Fin n → ℤ) | fwdDist M v x = k} = ∅ := by
      ext x; have := one_le_fwdDist M v x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; omega
    rw [heq]; exact isOpen_empty

lemma continuous_fwdDist {n : ℕ} {M : Set (addFreePart Bool (Fin n → ℤ))} (hM : IsClopen M)
    {v : Fin n → ℤ} (hreach : ∀ x : addFreePart Bool (Fin n → ℤ),
      ∃ a : ℕ, 1 ≤ a ∧ freeShift ((a : ℤ) • v) x ∈ M) :
    Continuous (fwdDist M v) := by
  rw [continuous_discrete_rng]; exact isOpen_fwdDist_eq hM hreach

lemma continuous_dirEdgeColor {n : ℕ} {S : Finset (Fin n → ℤ)}
    {M : Set (addFreePart Bool (Fin n → ℤ))} (hM : IsClopen M)
    (r : Fin (posHalf S).card)
    (hb : ∀ x : addFreePart Bool (Fin n → ℤ),
      ∃ b : ℕ, freeShift (-((b : ℤ) • ((posHalf S).equivFin.symm r).1)) x ∈ M)
    (ha : ∀ x : addFreePart Bool (Fin n → ℤ),
      ∃ a : ℕ, 1 ≤ a ∧ freeShift ((a : ℤ) • ((posHalf S).equivFin.symm r).1) x ∈ M) :
    Continuous (dirEdgeColor S M r) := by
  let combine : ℕ × ℕ → Fin (2 * (posHalf S).card + 1) := fun p ↦
    ⟨intervalColor (posHalf S).card r.1 (dirThresh (normBound (posHalf S)) r.1) (p.1 + p.2) p.1,
      intervalColor_lt r.2 _ _⟩
  exact (continuous_of_discreteTopology : Continuous combine).comp
    ((continuous_backDist hM hb).prodMk (continuous_fwdDist hM ha))

end IntervalColoring

section SymmetricEdgeColoring

private lemma dir_shift_unique {n : ℕ} {S : Finset (Fin n → ℤ)}
    {r₁ r₂ : Fin (posHalf S).card} {x₁ x₂ : addFreePart Bool (Fin n → ℤ)}
    (heq : s(x₁, freeShift ((posHalf S).equivFin.symm r₁).1 x₁) =
      s(x₂, freeShift ((posHalf S).equivFin.symm r₂).1 x₂)) :
    r₁ = r₂ ∧ x₁ = x₂ := by
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨hx, hshift⟩ | ⟨hx1, hx2⟩
  · subst hx
    have hv : ((posHalf S).equivFin.symm r₁).1 = ((posHalf S).equivFin.symm r₂).1 :=
      freeShift_eq_iff_eq.mp hshift
    exact ⟨(posHalf S).equivFin.symm.injective (Subtype.ext hv), rfl⟩
  · exfalso
    have hfix : freeShift (((posHalf S).equivFin.symm r₁).1 +
        ((posHalf S).equivFin.symm r₂).1) x₂ = x₂ := by
      rw [freeShift_add, ← hx1, ← hx2]
    have hneg : ((posHalf S).equivFin.symm r₁).1 = -((posHalf S).equivFin.symm r₂).1 :=
      eq_neg_of_add_eq_zero_left (eq_zero_of_freeShift_eq hfix)
    have hdisj := disjoint_posHalf_neg S
    rw [Finset.disjoint_left] at hdisj
    refine hdisj ((posHalf S).equivFin.symm r₁).2 ?_
    rw [hneg]
    exact Finset.mem_image_of_mem _ ((posHalf S).equivFin.symm r₂).2

private lemma exists_dir_shift_of_edge {n : ℕ} {S : Finset (Fin n → ℤ)}
    (e : (Descriptive.schreierGraph (A := Bool) (posHalf S : Set (Fin n → ℤ))).edgeSet) :
    ∃ p : Fin (posHalf S).card × addFreePart Bool (Fin n → ℤ),
      e.1 = s(p.2, freeShift ((posHalf S).equivFin.symm p.1).1 p.2) := by
  rcases e with ⟨u, hu⟩
  induction u using Sym2.ind with
  | _ a b =>
    rw [mem_edgeSet, schreierGraph_adj_iff] at hu
    rcases hu.2 with ⟨v, hv, hstep⟩
    let r : Fin (posHalf S).card := (posHalf S).equivFin ⟨v, Finset.mem_coe.mp hv⟩
    have hvr : ((posHalf S).equivFin.symm r).1 = v := by simp [r]
    rcases hstep with rfl | rfl
    · exact ⟨(r, a), by simp [hvr]⟩
    · exact ⟨(r, freeShift (-v) a), by simp [hvr, Sym2.eq_swap]⟩

/-- Symmetric edge labeling on `Descriptive.schreierGraph (A := Bool) S_+` induced by
`dirEdgeColor`. -/
noncomputable def rawEdgeColor {n : ℕ} (S : Finset (Fin n → ℤ))
    (M : Set (addFreePart Bool (Fin n → ℤ))) :
    (Descriptive.schreierGraph (A := Bool) (posHalf S : Set (Fin n → ℤ))).EdgeLabeling
      (Fin (2 * (posHalf S).card + 1)) :=
  fun e ↦
    let p := Classical.choose (exists_dir_shift_of_edge e)
    dirEdgeColor S M p.1 p.2

private lemma rawEdgeColor_mk_freeShift {n : ℕ} (S : Finset (Fin n → ℤ))
    (M : Set (addFreePart Bool (Fin n → ℤ))) (r : Fin (posHalf S).card)
    (x : addFreePart Bool (Fin n → ℤ))
    (h : (Descriptive.schreierGraph (A := Bool) (posHalf S : Set (Fin n → ℤ))).Adj
      x (freeShift ((posHalf S).equivFin.symm r).1 x)) :
    rawEdgeColor S M ⟨s(x, freeShift ((posHalf S).equivFin.symm r).1 x), h⟩ =
      dirEdgeColor S M r x := by
  dsimp only [rawEdgeColor]
  obtain ⟨hr, hx⟩ := dir_shift_unique (Classical.choose_spec (exists_dir_shift_of_edge
    (⟨s(x, freeShift ((posHalf S).equivFin.symm r).1 x), h⟩ :
      (Descriptive.schreierGraph (A := Bool) (posHalf S : Set (Fin n → ℤ))).edgeSet)))
  rw [← hr, ← hx]

private lemma rawEdgeColor_mk_freeShift_symm {n : ℕ} (S : Finset (Fin n → ℤ))
    (M : Set (addFreePart Bool (Fin n → ℤ))) (r : Fin (posHalf S).card)
    (x : addFreePart Bool (Fin n → ℤ))
    (h : (Descriptive.schreierGraph (A := Bool) (posHalf S : Set (Fin n → ℤ))).Adj
      (freeShift ((posHalf S).equivFin.symm r).1 x) x) :
    rawEdgeColor S M ⟨s(freeShift ((posHalf S).equivFin.symm r).1 x, x), h⟩ =
      dirEdgeColor S M r x := by
  have heq : (⟨s(freeShift ((posHalf S).equivFin.symm r).1 x, x), h⟩ :
      (Descriptive.schreierGraph (A := Bool) (posHalf S : Set (Fin n → ℤ))).edgeSet) =
      ⟨s(x, freeShift ((posHalf S).equivFin.symm r).1 x), h.symm⟩ :=
    Subtype.ext Sym2.eq_swap
  rw [heq]
  exact rawEdgeColor_mk_freeShift S M r x h.symm

private lemma isProperEdgeColoring_rawEdgeColor {n : ℕ} {S : Finset (Fin n → ℤ)}
    {M : Set (addFreePart Bool (Fin n → ℤ))}
    (hsep : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y →
      (sepThreshold S : ℝ≥0∞) ≤ orbitEuclidDist x y)
    (hb : ∀ r : Fin (posHalf S).card, ∀ x : addFreePart Bool (Fin n → ℤ),
      ∃ b : ℕ, freeShift (-((b : ℤ) • ((posHalf S).equivFin.symm r).1)) x ∈ M)
    (ha : ∀ r : Fin (posHalf S).card, ∀ x : addFreePart Bool (Fin n → ℤ),
      ∃ a : ℕ, 1 ≤ a ∧ freeShift ((a : ℤ) • ((posHalf S).equivFin.symm r).1) x ∈ M) :
    (Descriptive.schreierGraph (A := Bool) (posHalf S : Set (Fin n → ℤ))).IsProperEdgeColoring
      (rawEdgeColor S M) := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro w w₁ w₂ h₁ h₂ hcol
  obtain ⟨⟨r₁, x₁⟩, hp₁⟩ := exists_dir_shift_of_edge ⟨s(w, w₁), h₁⟩
  obtain ⟨⟨r₂, x₂⟩, hp₂⟩ := exists_dir_shift_of_edge ⟨s(w, w₂), h₂⟩
  dsimp only at hp₁ hp₂
  have hc₁ : rawEdgeColor S M ⟨s(w, w₁), h₁⟩ = dirEdgeColor S M r₁ x₁ := by
    have heq : (⟨s(w, w₁), h₁⟩ :
        (Descriptive.schreierGraph (A := Bool) (posHalf S : Set (Fin n → ℤ))).edgeSet) =
        ⟨s(x₁, freeShift ((posHalf S).equivFin.symm r₁).1 x₁), hp₁ ▸ h₁⟩ := Subtype.ext hp₁
    rw [heq]; exact rawEdgeColor_mk_freeShift S M r₁ x₁ _
  have hc₂ : rawEdgeColor S M ⟨s(w, w₂), h₂⟩ = dirEdgeColor S M r₂ x₂ := by
    have heq : (⟨s(w, w₂), h₂⟩ :
        (Descriptive.schreierGraph (A := Bool) (posHalf S : Set (Fin n → ℤ))).edgeSet) =
        ⟨s(x₂, freeShift ((posHalf S).equivFin.symm r₂).1 x₂), hp₂ ▸ h₂⟩ := Subtype.ext hp₂
    rw [heq]; exact rawEdgeColor_mk_freeShift S M r₂ x₂ _
  rw [hc₁, hc₂] at hcol
  by_cases hr : r₁ = r₂
  · subst hr
    rw [Sym2.eq_iff] at hp₁ hp₂
    rcases hp₁ with ⟨hx₁, hw₁⟩ | ⟨hx₁, hw₁⟩ <;> rcases hp₂ with ⟨hx₂, hw₂⟩ | ⟨hx₂, hw₂⟩
    · subst hx₁ hx₂; rw [hw₁, hw₂]
    · subst hx₁ hx₂
      exact absurd hcol.symm (dirEdgeColor_ne_freeShift hsep r₁ (hb r₁ x₂) (ha r₁ x₂))
    · subst hx₁ hx₂
      exact absurd hcol (dirEdgeColor_ne_freeShift hsep r₁ (hb r₁ x₁) (ha r₁ x₁))
    · subst hw₁ hw₂; exact freeShift_injective _ (hx₁.symm.trans hx₂)
  · exfalso
    by_cases hexc : (dirEdgeColor S M r₁ x₁).1 = 2 * (posHalf S).card
    · have hexc₂ : (dirEdgeColor S M r₂ x₂).1 = 2 * (posHalf S).card := by rw [← hcol, hexc]
      have hw_mem₁ : w = x₁ ∨ w = freeShift ((posHalf S).equivFin.symm r₁).1 x₁ := by
        rw [Sym2.eq_iff] at hp₁
        rcases hp₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      have hw_mem₂ : w = x₂ ∨ w = freeShift ((posHalf S).equivFin.symm r₂).1 x₂ := by
        rw [Sym2.eq_iff] at hp₂
        rcases hp₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      obtain ⟨z₁, hz₁M, α₁, hα₁_lo, hα₁_hi, hwz₁⟩ :=
        exists_marker_of_dirEdgeColor_eq_exceptional r₁ (hb r₁ x₁) hexc hw_mem₁
      obtain ⟨z₂, hz₂M, α₂, hα₂_lo, hα₂_hi, hwz₂⟩ :=
        exists_marker_of_dirEdgeColor_eq_exceptional r₂ (hb r₂ x₂) hexc₂ hw_mem₂
      let v₁ := ((posHalf S).equivFin.symm r₁).1
      let v₂ := ((posHalf S).equivFin.symm r₂).1
      have hwz₁' : w = freeShift ((α₁ : ℤ) • v₁) z₁ := hwz₁
      have hwz₂' : w = freeShift ((α₂ : ℤ) • v₂) z₂ := hwz₂
      have horb1 : SameOrbit z₁ w := ⟨(α₁ : ℤ) • v₁, hwz₁'.symm⟩
      have horb2 : SameOrbit z₂ w := ⟨(α₂ : ℤ) • v₂, hwz₂'.symm⟩
      have horb : SameOrbit z₁ z₂ := horb1.trans horb2.symm
      have hd₁ : orbitEuclidDist z₁ w = ENNReal.ofReal ((α₁ : ℝ) * euclidNorm v₁) := by
        rw [hwz₁', orbitEuclidDist_freeShift_eq, euclidNorm_def, intToEuclid_smul, norm_smul,
          Real.norm_eq_abs, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), euclidNorm_def]
      have hd₂ : orbitEuclidDist w z₂ = ENNReal.ofReal ((α₂ : ℝ) * euclidNorm v₂) := by
        rw [orbitEuclidDist_symm, hwz₂', orbitEuclidDist_freeShift_eq, euclidNorm_def,
          intToEuclid_smul, norm_smul, Real.norm_eq_abs, Int.cast_natCast,
          abs_of_nonneg (Nat.cast_nonneg _), euclidNorm_def]
      have hlt₁ : (α₁ : ℝ) * euclidNorm v₁ < (sepThreshold S : ℝ) / 2 := by
        have hle : (α₁ : ℝ) ≤ (dirThresh (normBound (posHalf S)) r₁.1 + 1 : ℕ) := by
          exact_mod_cast hα₁_hi
        have hmul := mul_le_mul_of_nonneg_right hle (euclidNorm_nonneg v₁)
        have h2 := two_mul_dirThresh_add_one_mul_norm_lt_sepThreshold r₁
        linarith
      have hlt₂ : (α₂ : ℝ) * euclidNorm v₂ < (sepThreshold S : ℝ) / 2 := by
        have hle : (α₂ : ℝ) ≤ (dirThresh (normBound (posHalf S)) r₂.1 + 1 : ℕ) := by
          exact_mod_cast hα₂_hi
        have hmul := mul_le_mul_of_nonneg_right hle (euclidNorm_nonneg v₂)
        have h2 := two_mul_dirThresh_add_one_mul_norm_lt_sepThreshold r₂
        linarith
      have htri : orbitEuclidDist z₁ z₂ < (sepThreshold S : ℝ≥0∞) := by
        calc orbitEuclidDist z₁ z₂
            ≤ orbitEuclidDist z₁ w + orbitEuclidDist w z₂ := orbitEuclidDist_triangle z₁ w z₂
          _ = ENNReal.ofReal ((α₁ : ℝ) * euclidNorm v₁ + (α₂ : ℝ) * euclidNorm v₂) := by
              rw [hd₁, hd₂, ← ENNReal.ofReal_add
                (mul_nonneg (Nat.cast_nonneg _) (euclidNorm_nonneg _))
                (mul_nonneg (Nat.cast_nonneg _) (euclidNorm_nonneg _))]
          _ < ENNReal.ofReal (sepThreshold S : ℝ) :=
              (ENNReal.ofReal_lt_ofReal_iff
                (Nat.cast_pos.mpr (one_le_sepThreshold S))).mpr (by linarith)
          _ = (sepThreshold S : ℝ≥0∞) := ENNReal.ofReal_natCast _
      have hz12 : z₁ = z₂ := by
        by_contra hzne
        exact not_lt_of_ge (hsep z₁ hz₁M z₂ hz₂M hzne horb) htri
      subst hz12
      have hsmul : (α₁ : ℤ) • v₁ = (α₂ : ℤ) • v₂ :=
        freeShift_eq_iff_eq.mp (hwz₁'.symm.trans hwz₂')
      have hnorm_eq : (α₁ : ℝ) * euclidNorm v₁ = (α₂ : ℝ) * euclidNorm v₂ := by
        have h0 := congrArg euclidNorm hsmul
        have h1 : ‖((α₁ : ℤ) : ℝ)‖ * ‖intToEuclid v₁‖ = ‖((α₂ : ℤ) : ℝ)‖ * ‖intToEuclid v₂‖ := by
          simpa only [euclidNorm_def, intToEuclid_smul, norm_smul] using h0
        simpa only [Int.cast_natCast, Real.norm_natCast, euclidNorm_def] using h1
      rcases lt_or_gt_of_ne hr with hlt | hgt
      · have hsep_dir := dirThresh_strict_norm_sep (posHalf S).equivFin.symm hlt
        have h1 : (α₁ : ℝ) * euclidNorm v₁ ≤
            ((dirThresh (normBound (posHalf S)) r₁.1 + 1 : ℕ) : ℝ) * euclidNorm v₁ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hα₁_hi) (euclidNorm_nonneg v₁)
        have h2 : ((dirThresh (normBound (posHalf S)) r₂.1 : ℕ) : ℝ) * euclidNorm v₂ ≤
            (α₂ : ℝ) * euclidNorm v₂ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hα₂_lo) (euclidNorm_nonneg v₂)
        linarith
      · have hsep_dir := dirThresh_strict_norm_sep (posHalf S).equivFin.symm hgt
        have h1 : ((dirThresh (normBound (posHalf S)) r₁.1 : ℕ) : ℝ) * euclidNorm v₁ ≤
            (α₁ : ℝ) * euclidNorm v₁ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hα₁_lo) (euclidNorm_nonneg v₁)
        have h2 : (α₂ : ℝ) * euclidNorm v₂ ≤
            ((dirThresh (normBound (posHalf S)) r₂.1 + 1 : ℕ) : ℝ) * euclidNorm v₂ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hα₂_hi) (euclidNorm_nonneg v₂)
        linarith
    · have hexc₂ : (dirEdgeColor S M r₂ x₂).1 ≠ 2 * (posHalf S).card := by rw [← hcol]; exact hexc
      have hd₁ := intervalColor_div_two_eq hexc
      have hd₂ := intervalColor_div_two_eq hexc₂
      have hval := congrArg Fin.val hcol
      dsimp only [dirEdgeColor] at hd₁ hd₂ hval
      exact hr (Fin.ext (by omega))

private noncomputable def rawEdgePairColor {n : ℕ} (S : Finset (Fin n → ℤ))
    (M : Set (addFreePart Bool (Fin n → ℤ)))
    (p : {p : addFreePart Bool (Fin n → ℤ) × addFreePart Bool (Fin n → ℤ) //
      (Descriptive.schreierGraph (A := Bool) (posHalf S : Set (Fin n → ℤ))).Adj p.1 p.2}) :
    Fin (2 * (posHalf S).card + 1) :=
  rawEdgeColor S M ⟨s(p.1.1, p.1.2), p.2⟩

private lemma rawEdgePairColor_of_fwd {n : ℕ} {S : Finset (Fin n → ℤ)}
    {M : Set (addFreePart Bool (Fin n → ℤ))} {r : Fin (posHalf S).card}
    {p : {p : addFreePart Bool (Fin n → ℤ) × addFreePart Bool (Fin n → ℤ) //
      (Descriptive.schreierGraph (A := Bool) (posHalf S : Set (Fin n → ℤ))).Adj p.1 p.2}}
    (hp : freeShift ((posHalf S).equivFin.symm r).1 p.1.1 = p.1.2) :
    rawEdgePairColor S M p = dirEdgeColor S M r p.1.1 := by
  have heq : (⟨s(p.1.1, p.1.2), p.2⟩ :
      (Descriptive.schreierGraph (A := Bool) (posHalf S : Set (Fin n → ℤ))).edgeSet) =
      ⟨s(p.1.1, freeShift ((posHalf S).equivFin.symm r).1 p.1.1), by
        rw [hp]; exact p.2⟩ := by
    ext; simp [hp]
  exact (congrArg (rawEdgeColor S M) heq).trans (rawEdgeColor_mk_freeShift S M r p.1.1 _)

private lemma rawEdgePairColor_of_bwd {n : ℕ} {S : Finset (Fin n → ℤ)}
    {M : Set (addFreePart Bool (Fin n → ℤ))} {r : Fin (posHalf S).card}
    {p : {p : addFreePart Bool (Fin n → ℤ) × addFreePart Bool (Fin n → ℤ) //
      (Descriptive.schreierGraph (A := Bool) (posHalf S : Set (Fin n → ℤ))).Adj p.1 p.2}}
    (hp : freeShift ((posHalf S).equivFin.symm r).1 p.1.2 = p.1.1) :
    rawEdgePairColor S M p = dirEdgeColor S M r p.1.2 := by
  have heq : (⟨s(p.1.1, p.1.2), p.2⟩ :
      (Descriptive.schreierGraph (A := Bool) (posHalf S : Set (Fin n → ℤ))).edgeSet) =
      ⟨s(freeShift ((posHalf S).equivFin.symm r).1 p.1.2, p.1.2), by
        rw [hp]; exact p.2⟩ := by
    ext; simp [hp]
  exact (congrArg (rawEdgeColor S M) heq).trans (rawEdgeColor_mk_freeShift_symm S M r p.1.2 _)

private lemma continuous_rawEdgeColor {n : ℕ} {S : Finset (Fin n → ℤ)}
    {M : Set (addFreePart Bool (Fin n → ℤ))} (hM : IsClopen M)
    (hb : ∀ r : Fin (posHalf S).card, ∀ x : addFreePart Bool (Fin n → ℤ),
      ∃ b : ℕ, freeShift (-((b : ℤ) • ((posHalf S).equivFin.symm r).1)) x ∈ M)
    (ha : ∀ r : Fin (posHalf S).card, ∀ x : addFreePart Bool (Fin n → ℤ),
      ∃ a : ℕ, 1 ≤ a ∧ freeShift ((a : ℤ) • ((posHalf S).equivFin.symm r).1) x ∈ M) :
    Continuous (rawEdgePairColor S M) := by
  let E := {p : addFreePart Bool (Fin n → ℤ) × addFreePart Bool (Fin n → ℤ) //
    (Descriptive.schreierGraph (A := Bool) (posHalf S : Set (Fin n → ℤ))).Adj p.1 p.2}
  let Ufwd : Fin (posHalf S).card → Set E := fun r ↦
    {p : E | freeShift ((posHalf S).equivFin.symm r).1 p.1.1 = p.1.2}
  let Ubwd : Fin (posHalf S).card → Set E := fun r ↦
    {p : E | freeShift ((posHalf S).equivFin.symm r).1 p.1.2 = p.1.1}
  have hclosed_fwd : ∀ r, IsClosed (Ufwd r) := fun r ↦
    isClosed_eq ((continuous_freeShift _).comp (continuous_fst.comp continuous_subtype_val))
      (continuous_snd.comp continuous_subtype_val)
  have hclosed_bwd : ∀ r, IsClosed (Ubwd r) := fun r ↦
    isClosed_eq ((continuous_freeShift _).comp (continuous_snd.comp continuous_subtype_val))
      (continuous_fst.comp continuous_subtype_val)
  have hcov : ∀ p : E, ∃ r : Fin (posHalf S).card, p ∈ Ufwd r ∨ p ∈ Ubwd r := by
    intro p
    obtain ⟨⟨r, x⟩, hp⟩ := exists_dir_shift_of_edge ⟨s(p.1.1, p.1.2), p.2⟩
    dsimp only at hp
    rw [Sym2.eq_iff] at hp
    rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨r, Or.inl (by change freeShift _ p.1.1 = p.1.2; rw [hx, hy])⟩
    · exact ⟨r, Or.inr (by change freeShift _ p.1.2 = p.1.1; rw [hx, hy])⟩
  have hdisj_fb : ∀ r₁ r₂, Disjoint (Ufwd r₁) (Ubwd r₂) := by
    intro r₁ r₂
    rw [Set.disjoint_left]
    intro p hr₁ hr₂
    have hfix : freeShift (((posHalf S).equivFin.symm r₂).1 +
        ((posHalf S).equivFin.symm r₁).1) p.1.1 = p.1.1 := by
      rw [freeShift_add, hr₁, hr₂]
    have hneg : ((posHalf S).equivFin.symm r₂).1 = -((posHalf S).equivFin.symm r₁).1 :=
      eq_neg_of_add_eq_zero_left (eq_zero_of_freeShift_eq hfix)
    have hdisj := disjoint_posHalf_neg S
    rw [Finset.disjoint_left] at hdisj
    refine hdisj ((posHalf S).equivFin.symm r₂).2 ?_
    rw [hneg]
    exact Finset.mem_image_of_mem _ ((posHalf S).equivFin.symm r₁).2
  have hopen_fwd : ∀ r : Fin (posHalf S).card, IsOpen (Ufwd r) := by
    intro r
    rw [← isClosed_compl_iff]
    have hcompl : (Ufwd r)ᶜ =
        (⋃ r' ∈ Finset.univ.erase r, Ufwd r') ∪ (⋃ r' : Fin (posHalf S).card, Ubwd r') := by
      ext p
      simp only [mem_compl_iff, mem_union, mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun hnot ↦ ?_, ?_⟩
      · rcases hcov p with ⟨r', hr' | hr'⟩
        · exact Or.inl ⟨r', fun heq ↦ hnot (heq ▸ hr'), hr'⟩
        · exact Or.inr ⟨r', hr'⟩
      · rintro (⟨r', hne, hr'⟩ | ⟨r', hr'⟩)
        · intro hr
          have hv : ((posHalf S).equivFin.symm r').1 = ((posHalf S).equivFin.symm r).1 :=
            freeShift_eq_iff_eq.mp (hr'.trans hr.symm)
          exact hne ((posHalf S).equivFin.symm.injective (Subtype.ext hv))
        · intro hr; exact Set.disjoint_left.mp (hdisj_fb r r') hr hr'
    rw [hcompl]
    exact ((Finset.univ.erase r).finite_toSet.isClosed_biUnion fun r' _ ↦ hclosed_fwd r').union
      (isClosed_iUnion_of_finite hclosed_bwd)
  have hopen_bwd : ∀ r : Fin (posHalf S).card, IsOpen (Ubwd r) := by
    intro r
    rw [← isClosed_compl_iff]
    have hcompl : (Ubwd r)ᶜ =
        (⋃ r' : Fin (posHalf S).card, Ufwd r') ∪ (⋃ r' ∈ Finset.univ.erase r, Ubwd r') := by
      ext p
      simp only [mem_compl_iff, mem_union, mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun hnot ↦ ?_, ?_⟩
      · rcases hcov p with ⟨r', hr' | hr'⟩
        · exact Or.inl ⟨r', hr'⟩
        · exact Or.inr ⟨r', fun heq ↦ hnot (heq ▸ hr'), hr'⟩
      · rintro (⟨r', hr'⟩ | ⟨r', hne, hr'⟩)
        · intro hr; exact Set.disjoint_left.mp (hdisj_fb r' r) hr' hr
        · intro hr
          have hv : ((posHalf S).equivFin.symm r').1 = ((posHalf S).equivFin.symm r).1 :=
            freeShift_eq_iff_eq.mp (hr'.trans hr.symm)
          exact hne ((posHalf S).equivFin.symm.injective (Subtype.ext hv))
    rw [hcompl]
    exact (isClosed_iUnion_of_finite hclosed_fwd).union
      ((Finset.univ.erase r).finite_toSet.isClosed_biUnion fun r' _ ↦ hclosed_bwd r')
  rw [continuous_discrete_rng]
  intro c
  rw [isOpen_iff_mem_nhds]
  intro p₀ hp₀
  rcases hcov p₀ with ⟨r, hr₀ | hr₀⟩
  · have hcont : Continuous (fun p : E ↦ dirEdgeColor S M r p.1.1) :=
      (continuous_dirEdgeColor hM r (hb r) (ha r)).comp (continuous_fst.comp continuous_subtype_val)
    have hopen_nbhd : IsOpen (Ufwd r ∩ {p : E | dirEdgeColor S M r p.1.1 = c}) :=
      (hopen_fwd r).inter (hcont.isOpen_preimage {c} (isOpen_discrete {c}))
    have hmem : p₀ ∈ Ufwd r ∩ {p : E | dirEdgeColor S M r p.1.1 = c} := by
      refine ⟨hr₀, ?_⟩
      change dirEdgeColor S M r p₀.1.1 = c
      rw [← rawEdgePairColor_of_fwd (S := S) hr₀]
      exact hp₀
    refine Filter.mem_of_superset (hopen_nbhd.mem_nhds hmem) ?_
    rintro p ⟨hpU, hpc⟩
    simp only [mem_preimage, mem_singleton_iff, rawEdgePairColor_of_fwd (S := S) hpU]
    exact hpc
  · have hcont : Continuous (fun p : E ↦ dirEdgeColor S M r p.1.2) :=
      (continuous_dirEdgeColor hM r (hb r) (ha r)).comp (continuous_snd.comp continuous_subtype_val)
    have hopen_nbhd : IsOpen (Ubwd r ∩ {p : E | dirEdgeColor S M r p.1.2 = c}) :=
      (hopen_bwd r).inter (hcont.isOpen_preimage {c} (isOpen_discrete {c}))
    have hmem : p₀ ∈ Ubwd r ∩ {p : E | dirEdgeColor S M r p.1.2 = c} := by
      refine ⟨hr₀, ?_⟩
      change dirEdgeColor S M r p₀.1.2 = c
      rw [← rawEdgePairColor_of_bwd (S := S) hr₀]
      exact hp₀
    refine Filter.mem_of_superset (hopen_nbhd.mem_nhds hmem) ?_
    rintro p ⟨hpU, hpc⟩
    simp only [mem_preimage, mem_singleton_iff, rawEdgePairColor_of_bwd (S := S) hpU]
    exact hpc

private lemma exists_coloring_of_graph_eq {V : Type*} [TopologicalSpace V]
    {G₁ G₂ : SimpleGraph V} (hG : G₁ = G₂) {k : ℕ}
    (h : ∃ c : G₁.EdgeLabeling (Fin k), G₁.IsProperEdgeColoring c ∧
      Continuous (fun p : {p : V × V // G₁.Adj p.1 p.2} ↦ c ⟨s(p.1.1, p.1.2), p.2⟩)) :
    ∃ c : G₂.EdgeLabeling (Fin k), G₂.IsProperEdgeColoring c ∧
      Continuous (fun p : {p : V × V // G₂.Adj p.1 p.2} ↦ c ⟨s(p.1.1, p.1.2), p.2⟩) := by
  subst hG; exact h

/-- **Main continuous edge-coloring engine (`cor:coloring`, `SMLAG.tex:188-192, 1406-1461`)**:
given any finite generating set $S \subseteq \mathbb{Z}^n$ ($n \ge 1$) and an oracle producing
clopen strong marker sets $M \subseteq F(2^{\mathbb{Z}^n})$ of arbitrary Euclidean separation $d_0$
and uniform directional reachability $\Delta$, constructs a continuous proper edge
$(2|S| + 1)$-coloring of `Descriptive.schreierGraph (A := Bool) S`. -/
theorem exists_continuous_proper_edgeColoring_of_strongMarker {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin n → ℤ)) (hgen : AddSubgroup.closure (S : Set (Fin n → ℤ)) = ⊤)
    (hmarker : ∀ d₀ : ℕ, 1 ≤ d₀ →
      ∃ (Δ : ℕ) (M : Set (addFreePart Bool (Fin n → ℤ))),
        1 ≤ Δ ∧ IsClopen M ∧
        (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (d₀ : ℝ≥0∞) ≤ orbitEuclidDist x y) ∧
        (∀ v ∈ (S.erase 0 : Set (Fin n → ℤ)), ∀ x : addFreePart Bool (Fin n → ℤ),
          (∃ a : ℕ, a ≤ Δ ∧ freeShift ((a : ℤ) • v) x ∈ M) ∧
          (∃ b : ℕ, b ≤ Δ ∧ freeShift (-((b : ℤ) • v)) x ∈ M))) :
    ∃ c : (Descriptive.schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).EdgeLabeling
        (Fin (2 * S.card + 1)),
      (Descriptive.schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).IsProperEdgeColoring c ∧
      Continuous (fun p : {p : addFreePart Bool (Fin n → ℤ) × addFreePart Bool (Fin n → ℤ) //
          (Descriptive.schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).Adj p.1 p.2} ↦
        c ⟨s(p.1.1, p.1.2), p.2⟩) := by
  have _hne_pos := nonempty_posHalf_of_closure_eq_top hn hgen
  obtain ⟨Δ, M, _, hM_clopen, hM_sep, hM_reach⟩ :=
    hmarker (sepThreshold S) (one_le_sepThreshold S)
  have hpos_sym : ∀ r : Fin (posHalf S).card,
      ((posHalf S).equivFin.symm r).1 ∈ symmClosure S := by
    intro r
    classical
    have hr := ((posHalf S).equivFin.symm r).2
    unfold posHalf at hr
    exact (Finset.filter_subset _ _) hr
  have hb : ∀ r : Fin (posHalf S).card, ∀ x : addFreePart Bool (Fin n → ℤ),
      ∃ b : ℕ, freeShift (-((b : ℤ) • ((posHalf S).equivFin.symm r).1)) x ∈ M := by
    intro r x
    rcases mem_symmClosure_iff.mp (hpos_sym r) with ⟨hv0, hvS⟩ | ⟨hnv0, hnvS⟩
    · obtain ⟨_, b, _, hbm⟩ :=
        hM_reach _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hv0, hvS⟩)) x
      exact ⟨b, hbm⟩
    · obtain ⟨⟨a, _, ham⟩, _⟩ :=
        hM_reach _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hnv0, hnvS⟩)) x
      refine ⟨a, ?_⟩
      have hvec : -((a : ℤ) • ((posHalf S).equivFin.symm r).1) =
          (a : ℤ) • -((posHalf S).equivFin.symm r).1 := by module
      rwa [hvec]
  have ha : ∀ r : Fin (posHalf S).card, ∀ x : addFreePart Bool (Fin n → ℤ),
      ∃ a : ℕ, 1 ≤ a ∧ freeShift ((a : ℤ) • ((posHalf S).equivFin.symm r).1) x ∈ M := by
    intro r x
    let v := ((posHalf S).equivFin.symm r).1
    rcases mem_symmClosure_iff.mp (hpos_sym r) with ⟨hv0, hvS⟩ | ⟨hnv0, hnvS⟩
    · obtain ⟨⟨a₀, _, ham⟩, _⟩ :=
        hM_reach v (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hv0, hvS⟩)) (freeShift v x)
      refine ⟨a₀ + 1, by omega, ?_⟩
      rwa [← freeShift_natCast_smul_freeShift]
    · obtain ⟨_, b₀, _, hbm⟩ :=
        hM_reach (-v) (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hnv0, hnvS⟩)) (freeShift v x)
      refine ⟨b₀ + 1, by omega, ?_⟩
      rw [← freeShift_natCast_smul_freeShift]
      have hvec : (b₀ : ℤ) • v = -((b₀ : ℤ) • -v) := by module
      rwa [hvec]
  have hcard : 2 * (posHalf S).card + 1 ≤ 2 * S.card + 1 := by
    have := card_posHalf_le S; omega
  refine exists_coloring_of_graph_eq (schreierGraph_eq_schreierGraph_posHalf S).symm ?_
  refine ⟨(rawEdgeColor S M).compRight (Fin.castLE hcard),
    (isProperEdgeColoring_rawEdgeColor hM_sep hb ha).compRight_of_injective
      (Fin.castLE_injective hcard),
    (continuous_of_discreteTopology : Continuous (Fin.castLE hcard)).comp
      (continuous_rawEdgeColor hM_clopen hb ha)⟩

end SymmetricEdgeColoring

section Witnesses

/-- Concrete non-vacuity witness on $\mathbb{Z}^1$ with $S = \{1\}$: the Schreier graph on
$F(2^{\mathbb{Z}})$ admits a continuous proper $3$-edge-coloring. -/
theorem exists_continuous_proper_edgeColoring_one_dim_unit :
    let S : Finset (Fin 1 → ℤ) := {fun _ ↦ 1}
    ∃ c : (Descriptive.schreierGraph (A := Bool) (S : Set (Fin 1 → ℤ))).EdgeLabeling (Fin 3),
      (Descriptive.schreierGraph (A := Bool) (S : Set (Fin 1 → ℤ))).IsProperEdgeColoring c ∧
      Continuous (fun p : {p : addFreePart Bool (Fin 1 → ℤ) × addFreePart Bool (Fin 1 → ℤ) //
          (Descriptive.schreierGraph (A := Bool) (S : Set (Fin 1 → ℤ))).Adj p.1 p.2} ↦
        c ⟨s(p.1.1, p.1.2), p.2⟩) := by
  intro S
  have hcard : 2 * S.card + 1 = 3 := by
    have : S.card = 1 := Finset.card_singleton _; omega
  obtain ⟨c, hprop, hcont⟩ := exists_continuous_proper_edgeColoring_of_strongMarker
    (n := 1) le_rfl S
    (by
      rw [eq_top_iff]; intro x _
      have hx : x = (x 0) • (fun _ : Fin 1 ↦ (1 : ℤ)) := by ext i; fin_cases i; simp
      rw [hx]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure
        (Finset.mem_coe.mpr (Finset.mem_singleton_self _))) _)
    (by
      intro d₀ hd₀
      let D := d₀ + 1
      obtain ⟨M, hclop, hsep, hcov⟩ :=
        exists_clopen_marker_euclid_bool_intVec 1 D le_rfl (by omega)
      refine ⟨2 * D, M, by omega, hclop, ?_, ?_⟩
      · intro x hx y hy hne horb
        exact (Nat.cast_le.mpr (by omega : d₀ ≤ D)).trans (hsep x hx y hy hne horb)
      · intro v hv x
        have hv1 : v = fun _ : Fin 1 ↦ (1 : ℤ) :=
          Finset.mem_singleton.mp (Finset.mem_of_mem_erase (Finset.mem_coe.mp hv))
        subst hv1
        have hreach_dir : ∀ (s : ℤ) (_ : s = 1 ∨ s = -1) (y : addFreePart Bool (Fin 1 → ℤ)),
            ∃ k : ℕ, k ≤ 2 * D ∧ freeShift (((k : ℤ) * s) • (fun _ : Fin 1 ↦ (1 : ℤ))) y ∈ M := by
          intro s hs y
          let y₀ := freeShift (((D : ℤ) * s) • (fun _ : Fin 1 ↦ (1 : ℤ))) y
          obtain ⟨z, hzM, hdist⟩ := hcov y₀
          rcases orbitEuclidDist_ne_top_iff.mp (ne_top_of_lt hdist) with ⟨g, rfl⟩
          rw [orbitEuclidDist_freeShift_eq, Nat.cast_one, Real.sqrt_one, one_mul,
            ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (by omega : 0 < D))] at hdist
          have hg0 : (g 0).natAbs < D := Nat.cast_lt.mp
            ((Nat.cast_le.mpr (natAbs_le_intVecSupNorm g 0)).trans_lt
              ((intVecSupNorm_le_euclidNorm g).trans_lt hdist))
          have hlo : -(D : ℤ) ≤ g 0 := by
            by_cases hgn : 0 ≤ g 0
            · omega
            · have hneg : ((g 0).natAbs : ℤ) = -g 0 := Int.ofNat_natAbs_of_nonpos (by omega)
              have hlt : ((g 0).natAbs : ℤ) < (D : ℤ) := Int.ofNat_lt.mpr hg0
              omega
          have hhi : g 0 ≤ (D : ℤ) := by
            by_cases hgn : 0 ≤ g 0
            · have hpos : ((g 0).natAbs : ℤ) = g 0 := Int.ofNat_natAbs_of_nonneg hgn
              have hlt : ((g 0).natAbs : ℤ) < (D : ℤ) := Int.ofNat_lt.mpr hg0
              omega
            · omega
          have hg_eq : g = (g 0) • (fun _ : Fin 1 ↦ (1 : ℤ)) := by ext i; fin_cases i; simp
          rcases hs with rfl | rfl
          · have hk_le : ((D : ℤ) + g 0).toNat ≤ 2 * D := Int.toNat_le.mpr (by omega)
            have hnonneg : 0 ≤ (D : ℤ) + g 0 := by omega
            refine ⟨((D : ℤ) + g 0).toNat, hk_le, ?_⟩
            have hshift_eq : freeShift g y₀ =
                freeShift (((((D : ℤ) + g 0).toNat : ℤ) * 1) • (fun _ : Fin 1 ↦ (1 : ℤ))) y := by
              dsimp only [y₀]
              rw [← freeShift_add, Int.toNat_of_nonneg hnonneg, hg_eq]
              congr 1; ext i; fin_cases i; simp; ring
            rwa [← hshift_eq]
          · have hk_le : ((D : ℤ) - g 0).toNat ≤ 2 * D := Int.toNat_le.mpr (by omega)
            have hnonneg : 0 ≤ (D : ℤ) - g 0 := by omega
            refine ⟨((D : ℤ) - g 0).toNat, hk_le, ?_⟩
            have hshift_eq : freeShift g y₀ =
                freeShift (((((D : ℤ) - g 0).toNat : ℤ) * -1) • (fun _ : Fin 1 ↦ (1 : ℤ))) y := by
              dsimp only [y₀]
              rw [← freeShift_add, Int.toNat_of_nonneg hnonneg, hg_eq]
              congr 1; ext i; fin_cases i; simp; ring
            rwa [← hshift_eq]
        refine ⟨?_, ?_⟩
        · obtain ⟨a, ha_le, ham⟩ := hreach_dir 1 (Or.inl rfl) x
          exact ⟨a, ha_le, by simpa using ham⟩
        · obtain ⟨b, hb_le, hbm⟩ := hreach_dir (-1) (Or.inr rfl) x
          refine ⟨b, hb_le, ?_⟩
          have hvec : -((b : ℤ) • (fun _ : Fin 1 ↦ (1 : ℤ))) =
              ((b : ℤ) * -1) • (fun _ : Fin 1 ↦ (1 : ℤ)) := by module
          rwa [hvec])
  exact ⟨c.compRight (finCongr hcard),
    hprop.compRight_of_injective (finCongr hcard).injective,
    (continuous_of_discreteTopology : Continuous (finCongr hcard)).comp hcont⟩

end Witnesses

end Papers.arxiv_2606_15627
