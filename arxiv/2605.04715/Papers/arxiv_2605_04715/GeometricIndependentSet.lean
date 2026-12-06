module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. M. Emmerich, Ksenia
   Pereverdieva, André Deutz, "On the Complexity of Minimum Riesz s-Energy Subset Selection in
   Euclidean and Ultrametric Spaces", arXiv:2605.04715, https://arxiv.org/abs/2605.04715.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04715.GeometricIndependentSet.Gadgets
import Papers.arxiv_2605_04715.GeometricIndependentSet.GadgetSeparation
import Mathlib.Tactic.NormNum

/-!
# NP-Completeness of Planar Geometric Independent Set (Unit-Disk Independent Set)

Proves from first principles under standard Lean axioms that planar
**Geometric Independent Set** (`GeometricIndependentSet`: given a finite list of rational points
`P ⊆ ℚ²` encoded in binary, a positive rational distance threshold `δ > 0`, and a target size `k`,
decide whether there exists a subset `S ⊆ P` of cardinality `k` with pairwise Euclidean distance
`‖p - q‖₂ ≥ δ` for all distinct `p, q ∈ S`) is **NP-complete**
(`geometricIndependentSet_npComplete`, `geometricIndependentSet_npHard`).

## Proof architecture

Combining the grid-scale-`18` (`δ = 4`, `δ² = 16`) unit-disk variable `C_8`, even-length wire-chain,
and clause-clique gadgets and polynomial-time Turing machine compiler in
`Papers.arxiv_2605_04715.GeometricIndependentSet.Gadgets` with the orthogonal wire-chain and
cross-gadget Euclidean separation theorems in `WireChain` and `GadgetSeparation`:

1. `even_path_pairs` and `even_path_indep` bound independent sets on `2 k`-vertex paths by `k` and
   prove backward parity forcing when the last vertex is excluded.
2. `c8_indep_classification` derives from `even_path_pairs` that every independent set of `C_8` has
   cardinality at most `4`, with equality exclusively on `{0, 2, 4, 6}` or `{1, 3, 5, 7}`.
3. `exists_int_indep_iff_satisfiable` proves the exact equivalence between `4`-separated subsets of
   cardinality `K = 4 n + m + ∑_i k_i` and satisfying assignments of the drawn planar 3-CNF formula.
4. `polyTimeReducible_ThreeSAT_GeometricIndependentSet`, `geometricIndependentSet_npHard`, and
   `geometricIndependentSet_npComplete` compose the reduction with
   `Cslib.Complexity.ThreeSAT_npHard` via `Cslib.Complexity.toDrawnPlanarThreeSAT`.

## References

* B. N. Clark, C. J. Colbourn, and D. S. Johnson, *Unit disk graphs*, Discrete Mathematics **86**
  (1990), no. 1–3, 165–177.
* R. J. Fowler, M. S. Paterson, and S. L. Tanimoto, *Optimal packing and covering in the plane are
  NP-complete*, Information Processing Letters **12** (1981), no. 3, 133–137.
* M. T. M. Emmerich, K. Pereverdieva, and A. Deutz, *On the Complexity of Minimum Riesz s-Energy
  Subset Selection in Euclidean and Ultrametric Spaces*, `arXiv:2605.04715`, Section 4 & Theorem 2.
-/

public section

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Orthogonal Turing.MultiTapeTM

namespace Papers.arxiv_2605_04715

open GISGadget

/-- Pairwise grouping bound on a `2 m`-element path: any subset without consecutive elements has
cardinality at most `m`, and equality selects exactly one vertex from each pair `{2 j, 2 j + 1}`. -/
private theorem even_path_pairs (m : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hind : ∀ r, r + 1 < 2 * m → ¬(P r ∧ P (r + 1))) :
    ({r ∈ Finset.range (2 * m) | P r} : Finset ℕ).card ≤ m ∧
      (({r ∈ Finset.range (2 * m) | P r} : Finset ℕ).card = m →
        ∀ j < m, (P (2 * j) ∧ ¬P (2 * j + 1)) ∨ (¬P (2 * j) ∧ P (2 * j + 1))) := by
  induction m with
  | zero =>
      exact ⟨by simp only [mul_zero, Finset.range_zero, Finset.filter_empty, Finset.card_empty,
        le_rfl], fun _ j hj ↦ (Nat.not_lt_zero j hj).elim⟩
  | succ m ih =>
      obtain ⟨hle, heq⟩ := ih fun r hr ↦ hind r (by omega)
      have hsplit : ({r ∈ Finset.range (2 * (m + 1)) | P r} : Finset ℕ) =
          ({r ∈ Finset.range (2 * m) | P r} : Finset ℕ) ∪
            ({r ∈ ({2 * m, 2 * m + 1} : Finset ℕ) | P r} : Finset ℕ) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hr, hP⟩
          by_cases h : r < 2 * m
          · exact Or.inl ⟨h, hP⟩
          · exact Or.inr ⟨by omega, hP⟩
        · rintro (⟨hr, hP⟩ | ⟨rfl | rfl, hP⟩) <;> exact ⟨by omega, hP⟩
      have hdisj : Disjoint ({r ∈ Finset.range (2 * m) | P r} : Finset ℕ)
          ({r ∈ ({2 * m, 2 * m + 1} : Finset ℕ) | P r} : Finset ℕ) := by
        refine Finset.disjoint_left.mpr fun r h1 h2 ↦ ?_
        have hr1 := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
        have hr2 := (Finset.mem_filter.mp h2).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr2
        omega
      have hnot_both : ¬(P (2 * m) ∧ P (2 * m + 1)) := hind (2 * m) (by omega)
      have hlast_le : ({r ∈ ({2 * m, 2 * m + 1} : Finset ℕ) | P r} : Finset ℕ).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        obtain ⟨ha1, haP⟩ := Finset.mem_filter.mp ha
        obtain ⟨hb1, hbP⟩ := Finset.mem_filter.mp hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 hb1
        rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
        · rfl
        · exact (hnot_both ⟨haP, hbP⟩).elim
        · exact (hnot_both ⟨hbP, haP⟩).elim
        · rfl
      have hcard_eq : ({r ∈ Finset.range (2 * (m + 1)) | P r} : Finset ℕ).card =
          ({r ∈ Finset.range (2 * m) | P r} : Finset ℕ).card +
            ({r ∈ ({2 * m, 2 * m + 1} : Finset ℕ) | P r} : Finset ℕ).card := by
        rw [hsplit, Finset.card_union_of_disjoint hdisj]
      refine ⟨by omega, fun htot j hj ↦ ?_⟩
      have hm_eq : ({r ∈ Finset.range (2 * m) | P r} : Finset ℕ).card = m := by omega
      have hl_eq : ({r ∈ ({2 * m, 2 * m + 1} : Finset ℕ) | P r} : Finset ℕ).card = 1 := by omega
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | hjm
      · exact heq hm_eq j hjm
      · subst j
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hl_eq
        have hxm : x ∈ ({r ∈ ({2 * m, 2 * m + 1} : Finset ℕ) | P r} : Finset ℕ) :=
          hx ▸ Finset.mem_singleton_self x
        obtain ⟨hx1, hxP⟩ := Finset.mem_filter.mp hxm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1 with rfl | rfl
        · exact Or.inl ⟨hxP, fun h2 ↦ hnot_both ⟨hxP, h2⟩⟩
        · exact Or.inr ⟨fun h1 ↦ hnot_both ⟨h1, hxP⟩, hxP⟩

/-- An independent subset of a `2 k`-element path `0, 1, …, 2 k - 1` has cardinality at most `k`,
and if it achieves cardinality `k` while excluding `2 k - 1`, then it must include `0`. -/
private theorem even_path_indep {k : ℕ} (hk : 0 < k) (P : ℕ → Prop) [DecidablePred P]
    (hind : ∀ r, r + 1 < 2 * k → ¬(P r ∧ P (r + 1))) :
    ({r ∈ Finset.range (2 * k) | P r} : Finset ℕ).card ≤ k ∧
      (({r ∈ Finset.range (2 * k) | P r} : Finset ℕ).card = k → ¬P (2 * k - 1) → P 0) := by
  obtain ⟨hle, hfull⟩ := even_path_pairs k P hind
  refine ⟨hle, fun heq hnot_last ↦ ?_⟩
  have hdown : ∀ t : ℕ, t < k → P (2 * (k - 1 - t)) ∧ ¬P (2 * (k - 1 - t) + 1) := by
    intro t
    induction t with
    | zero =>
        intro _
        rcases hfull heq (k - 1) (by omega) with h | ⟨_, hp⟩
        · simpa only [Nat.sub_zero] using h
        · exact (hnot_last (by simpa only [show 2 * (k - 1) + 1 = 2 * k - 1 by omega]
            using hp)).elim
    | succ t iht =>
        intro htk
        have hprev := (iht (by omega)).1
        rcases hfull heq (k - 1 - (t + 1)) (by omega) with h | ⟨_, hp⟩
        · exact h
        · have hadj : 2 * (k - 1 - (t + 1)) + 1 + 1 = 2 * (k - 1 - t) := by omega
          exact (hind (2 * (k - 1 - (t + 1)) + 1) (by omega) ⟨hp, hadj ▸ hprev⟩).elim
  have h0 := hdown (k - 1) (by omega)
  simpa only [Nat.sub_self, mul_zero] using h0.1

/-- An independent subset of an 8-cycle has cardinality at most `4`, and cardinality `4` forces
either all even vertices `{0, 2, 4, 6}` or all odd vertices `{1, 3, 5, 7}`. -/
private theorem c8_indep_classification {A : Finset (Fin 8)}
    (hind : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (i.1 + 1) % 8 ≠ j.1) :
    A.card ≤ 4 ∧
      (A.card = 4 →
        (∀ i : Fin 8, i ∈ A ↔ i.1 % 2 = 0) ∨ (∀ i : Fin 8, i ∈ A ↔ i.1 % 2 = 1)) := by
  let P : ℕ → Prop := fun r ↦ if hr : r < 8 then (⟨r, hr⟩ : Fin 8) ∈ A else False
  have hP_iff : ∀ i : Fin 8, P i.1 ↔ i ∈ A := fun i ↦ by
    simp only [P, i.2, ↓reduceDIte]
  have hcard : A.card = ({r ∈ Finset.range (2 * 4) | P r} : Finset ℕ).card := by
    refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      fun r hr ↦ ?_
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, (hP_iff i).mpr hi⟩
    · obtain ⟨hrr, hPr⟩ := Finset.mem_filter.mp hr
      have hr8 : r < 8 := Finset.mem_range.mp hrr
      exact ⟨⟨r, hr8⟩, (hP_iff ⟨r, hr8⟩).mp hPr, rfl⟩
  have hpath : ∀ r, r + 1 < 2 * 4 → ¬(P r ∧ P (r + 1)) := fun r hr ⟨h1, h2⟩ ↦ by
    have hr1 : r < 8 := by omega
    have hr2 : r + 1 < 8 := by omega
    exact hind ⟨r, hr1⟩ ((hP_iff ⟨r, hr1⟩).mp h1) ⟨r + 1, hr2⟩ ((hP_iff ⟨r + 1, hr2⟩).mp h2)
      (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega) (Nat.mod_eq_of_lt hr2)
  obtain ⟨hle, hfull⟩ := even_path_pairs 4 P hpath
  rw [hcard]
  refine ⟨hle, fun heq ↦ ?_⟩
  have hp0 := hfull heq 0 (by omega)
  have hp1 := hfull heq 1 (by omega)
  have hp2 := hfull heq 2 (by omega)
  have hp3 := hfull heq 3 (by omega)
  have h12 : ¬(P 1 ∧ P 2) := hpath 1 (by omega)
  have h34 : ¬(P 3 ∧ P 4) := hpath 3 (by omega)
  have h56 : ¬(P 5 ∧ P 6) := hpath 5 (by omega)
  have h70 : ¬(P 7 ∧ P 0) := fun ⟨h7, h0⟩ ↦
    hind ⟨7, by omega⟩ ((hP_iff ⟨7, by omega⟩).mp h7) ⟨0, by omega⟩ ((hP_iff ⟨0, by omega⟩).mp h0)
      (fun h ↦ by cases h) (by dsimp only)
  simp only [Nat.reduceMul, Nat.reduceAdd] at hp0 hp1 hp2 hp3
  rcases hp0 with ⟨h0, hn1⟩ | ⟨hn0, h1⟩
  · have h6 : P 6 ∧ ¬P 7 := hp3.resolve_right fun ⟨_, h7⟩ ↦ h70 ⟨h7, h0⟩
    have h4 : P 4 ∧ ¬P 5 := hp2.resolve_right fun ⟨_, h5⟩ ↦ h56 ⟨h5, h6.1⟩
    have h2 : P 2 ∧ ¬P 3 := hp1.resolve_right fun ⟨_, h3⟩ ↦ h34 ⟨h3, h4.1⟩
    left
    intro ⟨r, hr⟩
    rw [← hP_iff ⟨r, hr⟩]
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  · have h2 : ¬P 2 ∧ P 3 := hp1.resolve_left fun ⟨h2, _⟩ ↦ h12 ⟨h1, h2⟩
    have h4 : ¬P 4 ∧ P 5 := hp2.resolve_left fun ⟨h4, _⟩ ↦ h34 ⟨h2.2, h4⟩
    have h6 : ¬P 6 ∧ P 7 := hp3.resolve_left fun ⟨h6, _⟩ ↦ h56 ⟨h4.2, h6⟩
    right
    intro ⟨r, hr⟩
    rw [← hP_iff ⟨r, hr⟩]
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

/-- `varRingPoints q` is duplicate-free for every grid vertex `q`. -/
private theorem nodup_varRingPoints (q : Point) : (varRingPoints q).Nodup := by
  refine List.nodup_iff_injective_get.mpr fun ⟨a, ha⟩ ⟨b, hb⟩ heq ↦ Fin.ext ?_
  have ha' : a < varRingOffsets.length := by
    rw [length_varRingOffsets]; rwa [length_varRingPoints] at ha
  have hb' : b < varRingOffsets.length := by
    rw [length_varRingOffsets]; rwa [length_varRingPoints] at hb
  have hsub : varRingOffsets[a]'ha' = varRingOffsets[b]'hb' := by
    simp only [varRingPoints, List.get_eq_getElem, List.getElem_map, Prod.mk.injEq] at heq
    ext <;> omega
  exact (by decide : varRingOffsets.Nodup).getElem_inj_iff.mp hsub

/-- Any `4`-separated subset of a variable 8-cycle has size at most `4`, and equality forces a
pure even-index or pure odd-index selection determined by membership of index `1`. -/
private theorem varRing_indep_state (q : Point) {S : Finset Point}
    (hSpw : (S : Set Point).Pairwise fun p₁ p₂ ↦ 16 ≤ intDistSq p₁ p₂) :
    have _h1 : 1 < (varRingPoints q).length := by rw [length_varRingPoints]; omega
    (S ∩ (varRingPoints q).toFinset).card ≤ 4 ∧
      ((S ∩ (varRingPoints q).toFinset).card = 4 → ∀ a : Fin 8,
        (((varRingPoints q)[a.1]'(by have := a.2; rwa [length_varRingPoints])) ∈ S) ↔
          (if (varRingPoints q)[1] ∈ S then a.1 % 2 = 1 else a.1 % 2 = 0)) := by
  classical
  have h1_lt : 1 < (varRingPoints q).length := by rw [length_varRingPoints]; omega
  have hnd := nodup_varRingPoints q
  let A : Finset (Fin 8) := Finset.univ.filter fun a : Fin 8 ↦
    ((varRingPoints q)[a.1]'(by have := a.2; rwa [length_varRingPoints])) ∈ S
  have hcard : (S ∩ (varRingPoints q).toFinset).card = A.card := by
    symm
    refine Finset.card_bij
      (fun a _ ↦ (varRingPoints q)[a.1]'(by have := a.2; rwa [length_varRingPoints]))
      (fun a ha ↦ Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2,
        List.mem_toFinset.mpr (List.getElem_mem _)⟩)
      (fun _ _ _ _ heq ↦ Fin.ext (hnd.getElem_inj_iff.mp heq))
      fun p hp ↦ ?_
    obtain ⟨hpS, hpV⟩ := Finset.mem_inter.mp hp
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hpV)
    have ha8 : a < 8 := by rwa [length_varRingPoints] at ha
    exact ⟨⟨a, ha8⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpS⟩, rfl⟩
  obtain ⟨hle, hfull⟩ := c8_indep_classification (A := A) fun a ha b hb hab hmod ↦
    not_lt_of_ge (hSpw (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      (hnd.getElem_inj_iff.not.mpr (Fin.val_ne_of_ne hab)))
      ((varRing_adj_iff q a.2 b.2).mpr (Or.inr (Or.inl hmod)))
  rw [hcard]
  refine ⟨hle, fun heq ↦ ?_⟩
  rcases hfull heq with heven | hodd
  · have h1n : (varRingPoints q)[1]'h1_lt ∉ S := fun h1S ↦ by
      have := (heven ⟨1, by omega⟩).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1S⟩)
      dsimp only at this; omega
    intro a
    simp only [h1n, ↓reduceIte]
    simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and] using heven a
  · have h1y : (varRingPoints q)[1]'h1_lt ∈ S :=
      (Finset.mem_filter.mp ((hodd ⟨1, by omega⟩).mpr rfl)).2
    intro a
    simp only [h1y, ↓reduceIte]
    simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and] using hodd a

/-- Any `4`-separated subset of a duplicate-free wire chain `wc` of length `2 * k` (`k > 0`) with
consecutive squared distances `< 16` has size at most `k`, and if size is `k` and the final point
`wc[2 * k - 1]` is omitted then `wc[0]` belongs to `S`. -/
private theorem wireList_indep_state {wc : List Point} {k : ℕ} {S : Finset Point}
    (hk : 0 < k) (hlen : wc.length = 2 * k) (hnd : wc.Nodup)
    (hadj : ∀ (r : ℕ) (hr : r + 1 < wc.length),
      intDistSq (wc[r]'(Nat.lt_of_succ_lt hr)) wc[r + 1] < 16)
    (hSpw : (S : Set Point).Pairwise fun p₁ p₂ ↦ 16 ≤ intDistSq p₁ p₂) :
    (S ∩ wc.toFinset).card ≤ k ∧
      ((S ∩ wc.toFinset).card = k → wc[2 * k - 1]'(by omega) ∉ S → wc[0]'(by omega) ∈ S) := by
  classical
  let P : ℕ → Prop := fun r ↦ if hr : r < wc.length then wc[r] ∈ S else False
  have hcard : (S ∩ wc.toFinset).card = ({r ∈ Finset.range (2 * k) | P r} : Finset ℕ).card := by
    symm
    refine Finset.card_bij
      (fun r hr ↦ wc[r]'(by have := Finset.mem_range.mp (Finset.mem_filter.mp hr).1; omega))
      (fun r hr ↦ by
        obtain ⟨hrr, hPr⟩ := Finset.mem_filter.mp hr
        have hrlt : r < wc.length := by have := Finset.mem_range.mp hrr; omega
        simp only [P, hrlt, ↓reduceDIte] at hPr
        exact Finset.mem_inter.mpr ⟨hPr, List.mem_toFinset.mpr (List.getElem_mem hrlt)⟩)
      (fun _ _ _ _ heq ↦ hnd.getElem_inj_iff.mp heq)
      fun p hp ↦ by
        obtain ⟨hpS, hpW⟩ := Finset.mem_inter.mp hp
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hpW)
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by simp only [P, hr, ↓reduceDIte]; exact hpS⟩, rfl⟩
  obtain ⟨hle, h0⟩ := even_path_indep hk P fun r hr ⟨h1, h2⟩ ↦ by
    have hr1 : r < wc.length := by omega
    have hr2 : r + 1 < wc.length := by omega
    simp only [P, hr1, hr2, ↓reduceDIte] at h1 h2
    exact not_lt_of_ge (hSpw h1 h2 (hnd.getElem_inj_iff.not.mpr (by omega))) (hadj r hr2)
  rw [hcard]
  refine ⟨hle, fun heq hnlast ↦ ?_⟩
  have hrl : 2 * k - 1 < wc.length := by omega
  have hr0 : 0 < wc.length := by omega
  have hPn : ¬P (2 * k - 1) := by simpa only [P, hrl, ↓reduceDIte] using hnlast
  simpa only [P, hr0, ↓reduceDIte] using h0 heq hPn

/-- Unfolding equation for `occClausePoint hd hB hi`. -/
private theorem occClausePoint_eq {B : ℕ} {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : Graph.drawingWireLength d ≤ B) {i : ℕ}
    (hi : i < (Cslib.Logic.PL.occurrences ψ).length) :
    have _hl : 2 ≤ (occUnitRoute B ψ d i).length := (occUnitRoute_props hd hB hi).1
    occClausePoint hd hB hi =
      placed ((occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 1])
        (((occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 1 - 1]).1 -
          ((occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 1]).1,
         ((occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 1 - 1]).2 -
          ((occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 1]).2)
        (1, 0) := by
  have hli := (occUnitRoute_props hd hB hi).1
  have h1 := (List.cons.inj ((wireClausePoint_occ_eq hd hB hi).symm.trans
    (wireClausePoint_eq_singleton hli))).1
  have hel : (occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 2]'(by omega) =
      (occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 1 - 1]'(by omega) :=
    getElem_eq_of_idx_eq _ (by omega)
  rwa [hel] at h1

/-- Every occurrence wire chain `wireChain pos (occUnitRoute B ψ d i)` is duplicate-free. -/
private theorem nodup_occ_wireChain {B : ℕ} {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : Graph.drawingWireLength d ≤ B) {i : ℕ}
    (hi : i < (Cslib.Logic.PL.occurrences ψ).length) :
    (wireChain (Cslib.Logic.PL.occurrences ψ)[i].lit.2 (occUnitRoute B ψ d i)).Nodup := by
  obtain ⟨hli, hndi, _, _, _, huniti⟩ := occUnitRoute_props hd hB hi
  obtain ⟨_, _, hadj, hnonadj, _, _⟩ :=
    wireChain_geometry (pos := (Cslib.Logic.PL.occurrences ψ)[i].lit.2) hli hndi huniti
  have h16_ne : ∀ {p q : Point}, 16 ≤ intDistSq p q → p ≠ q := fun h heq ↦ by
    subst heq; simp only [intDistSq, sub_self] at h; norm_num at h
  have hlt_ne : ∀ (a b : ℕ) (ha : a < (wireChain (Cslib.Logic.PL.occurrences ψ)[i].lit.2
      (occUnitRoute B ψ d i)).length)
      (hb : b < (wireChain (Cslib.Logic.PL.occurrences ψ)[i].lit.2
      (occUnitRoute B ψ d i)).length), a < b →
      (wireChain (Cslib.Logic.PL.occurrences ψ)[i].lit.2 (occUnitRoute B ψ d i))[a] ≠
        (wireChain (Cslib.Logic.PL.occurrences ψ)[i].lit.2 (occUnitRoute B ψ d i))[b] := by
    intro a b ha hb hlt heq
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | hfar
    · have hpos := (hadj a hb).1
      rw [heq] at hpos; simp only [intDistSq, sub_self] at hpos; norm_num at hpos
    · exact h16_ne (hnonadj a b ha hb hfar) heq
  refine List.nodup_iff_injective_get.mpr fun ⟨a, ha⟩ ⟨b, hb⟩ heq ↦ Fin.ext ?_
  simp only [List.get_eq_getElem] at heq
  by_contra hab
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact hlt_ne a b ha hb hlt heq
  · exact hlt_ne b a hb ha hlt heq.symm

/-- Target-size sum formula and block-partition disjointness for `planarSATIntPoints B ψ d`. -/
private theorem planarSAT_blocks {B : ℕ} {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : Graph.drawingWireLength d ≤ B) :
    let G := SAT.incidenceGraph ψ
    let n := ψ.distinctVars.length
    let m := ψ.length
    let occs := Cslib.Logic.PL.occurrences ψ
    let Vblk (v : Fin n) : Finset Point := (varRingPoints (Graph.drawingPosition G d v.1)).toFinset
    let Cblk (c : Fin m) : Finset Point :=
      (Finset.univ.filter fun i : Fin occs.length ↦ occs[i.1].clause = c.1).image
        fun i ↦ occClausePoint hd hB i.2
    let Wblk (i : Fin occs.length) : Finset Point :=
      (wireChain occs[i.1].lit.2 (occUnitRoute B ψ d i.1)).toFinset
    (planarSATTarget B ψ d = 4 * n + m +
      ∑ i : Fin occs.length, wireHalfLen occs[i.1].lit.2 (occUnitRoute B ψ d i.1)) ∧
    (∀ p : Point, p ∈ planarSATIntPoints B ψ d ↔
      (∃ v : Fin n, p ∈ Vblk v) ∨ (∃ c : Fin m, p ∈ Cblk c) ∨
        (∃ i : Fin occs.length, p ∈ Wblk i)) ∧
    (∀ v₁ v₂ : Fin n, v₁ ≠ v₂ → Disjoint (Vblk v₁) (Vblk v₂)) ∧
    (∀ c₁ c₂ : Fin m, c₁ ≠ c₂ → Disjoint (Cblk c₁) (Cblk c₂)) ∧
    (∀ i₁ i₂ : Fin occs.length, i₁ ≠ i₂ → Disjoint (Wblk i₁) (Wblk i₂)) ∧
    (∀ (v : Fin n) (c : Fin m), Disjoint (Vblk v) (Cblk c)) ∧
    (∀ (v : Fin n) (i : Fin occs.length), Disjoint (Vblk v) (Wblk i)) ∧
    (∀ (c : Fin m) (i : Fin occs.length), Disjoint (Cblk c) (Wblk i)) := by
  classical
  dsimp only
  set occs := Cslib.Logic.PL.occurrences ψ
  have hoccs_def : occs = Cslib.Logic.PL.occurrences ψ := rfl
  let pv (v : ℕ) := Graph.drawingPosition (SAT.incidenceGraph ψ) d v
  obtain ⟨hsep_vv, hsep_vw, hsep_vc, hsep_ww, hsep_wc, hsep_cc⟩ := gadget_separation hd hB
  have h16_ne : ∀ {p q : Point}, 16 ≤ intDistSq p q → p ≠ q := fun h heq ↦ by
    subst heq; simp only [intDistSq, sub_self] at h; norm_num at h
  have hsum_range : ∀ (k : ℕ) (g : ℕ → ℕ),
      ((List.range k).map g).sum = ∑ i ∈ Finset.range k, g i := fun k g ↦ by
    induction k with
    | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Finset.range_zero,
        Finset.sum_empty]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ, ih]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [planarSATTarget, ← hoccs_def]
    congr 1
    let fIdx : ℕ → ℕ := fun i ↦
      if hi : i < occs.length then wireHalfLen occs[i].lit.2 (occUnitRoute B ψ d i) else 0
    have hmap : (occs.zipIdx.map fun oi ↦ wireHalfLen oi.1.lit.2 (occUnitRoute B ψ d oi.2)) =
        (List.range occs.length).map fIdx := by
      refine List.ext_getElem (by simp only [List.length_map, List.length_zipIdx,
        List.length_range]) fun i _ hi2 ↦ ?_
      simp only [List.length_map, List.length_range] at hi2
      simp only [List.getElem_map, List.getElem_zipIdx, zero_add, List.getElem_range, fIdx,
        hi2, ↓reduceDIte]
    rw [hmap, hsum_range, ← Fin.sum_univ_eq_sum_range fIdx]
    exact Finset.sum_congr rfl fun x _ ↦ by simp only [fIdx, x.2, ↓reduceDIte]
  · intro p
    simp only [planarSATIntPoints, ← hoccs_def, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_toFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((⟨v, hv, hp⟩ | ⟨⟨o, i⟩, hoi, hp⟩) | ⟨i, hi, hp⟩)
      · exact Or.inl ⟨⟨v, hv⟩, hp⟩
      · simp only [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hoi
        obtain ⟨hi, heq⟩ := hoi
        exact Or.inr (Or.inr ⟨⟨i, hi⟩, heq.symm ▸ hp⟩)
      · rw [wireClausePoint_occ_eq hd hB hi, List.mem_singleton] at hp
        have hc : occs[i].clause < ψ.length :=
          (Cslib.Logic.PL.mem_occurrences.mp (List.getElem_mem hi)).1
        exact Or.inr (Or.inl ⟨⟨occs[i].clause, hc⟩, ⟨i, hi⟩, rfl, hp.symm⟩)
    · rintro (⟨v, hp⟩ | ⟨_, i, _, rfl⟩ | ⟨i, hp⟩)
      · exact Or.inl (Or.inl ⟨v.1, v.2, hp⟩)
      · exact Or.inr ⟨i.1, i.2, by
          rw [wireClausePoint_occ_eq hd hB i.2]; exact List.mem_singleton_self _⟩
      · refine Or.inl (Or.inr ⟨(occs[i.1], i.1), ?_, hp⟩)
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
        exact ⟨i.2, rfl⟩
  · exact fun v₁ v₂ hne ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦
      h16_ne (hsep_vv v₁.1 v₁.2 v₂.1 v₂.2 (Fin.val_ne_of_ne hne)
        p (List.mem_toFinset.mp h1) p (List.mem_toFinset.mp h2)) rfl
  · intro c₁ c₂ hne
    refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_image.mp h2
    have hci₁ := (Finset.mem_filter.mp hi₁).2
    have hci₂ := (Finset.mem_filter.mp hi₂).2
    have hine : i₁.1 ≠ i₂.1 := fun h ↦ hne (Fin.ext (by simp only [← hci₁, ← hci₂, h]))
    have hlt : intDistSq (occClausePoint hd hB i₂.2) (occClausePoint hd hB i₁.2) < 16 := by
      rw [heq]; simp only [intDistSq, sub_self]; norm_num
    exact hne (Fin.ext (hci₁ ▸ hci₂ ▸ ((hsep_cc i₂.1 i₂.2 i₁.1 i₁.2 hine.symm).mp hlt).symm))
  · exact fun i₁ i₂ hne ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦
      h16_ne (hsep_ww i₁.1 i₁.2 i₂.1 i₂.2 (Fin.val_ne_of_ne hne)
        p (List.mem_toFinset.mp h1) p (List.mem_toFinset.mp h2)) rfl
  · intro v c
    refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
    exact h16_ne (hsep_vc v.1 v.2 _ (List.mem_toFinset.mp h1) i.1 i.2) rfl
  · intro v i
    refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp h1)
    have ha8 : a < 8 := by rwa [length_varRingPoints] at ha
    obtain ⟨r, hr, heq⟩ := List.getElem_of_mem (List.mem_toFinset.mp h2)
    have hlt : intDistSq ((wireChain occs[i.1].lit.2 (occUnitRoute B ψ d i.1))[r]'hr)
        ((varRingPoints (Graph.drawingPosition (SAT.incidenceGraph ψ) d v.1))[a]'ha) < 16 := by
      rw [heq]; simp only [intDistSq, sub_self]; norm_num
    obtain ⟨hveq, rfl, _⟩ := (hsep_vw v.1 v.2 a ha8 i.1 i.2 r hr).mp hlt
    obtain ⟨hli, _, hhi, _, _, _⟩ := occUnitRoute_props hd hB i.2
    have hfirst := wireChain_getElem_zero occs[i.1].lit.2 hli hr
    obtain ⟨hu0, _⟩ := step_segment_subset_support hd hB i.2 (t := 0) (by omega)
    have hsub0_eq : (occUnitRoute B ψ d i.1)[0]'(by omega) =
        Graph.drawingPosition (SAT.incidenceGraph ψ) d v.1 := by
      rw [hveq]; exact route_getElem_zero_of_head? hli hhi
    have hne_off : ∀ u ∈ unitVecList, ∀ pos : Bool, ∀ j : Fin 8,
        orient u ((startStubOffsets pos)[0]'(by cases pos <;> decide)) ≠
          (varRingOffsets[j.1]'(by have := j.2; rwa [length_varRingOffsets])) := by decide
    have hoff_eq : orient (((occUnitRoute B ψ d i.1)[1]).1 - ((occUnitRoute B ψ d i.1)[0]).1,
        ((occUnitRoute B ψ d i.1)[1]).2 - ((occUnitRoute B ψ d i.1)[0]).2)
        ((startStubOffsets occs[i.1].lit.2)[0]'(by cases occs[i.1].lit.2 <;> decide)) =
        varRingOffsets[a]'(by rwa [length_varRingOffsets]) := by
      have ha' : a < varRingOffsets.length := by rwa [length_varRingOffsets]
      have hvr_a : (varRingPoints (Graph.drawingPosition (SAT.incidenceGraph ψ) d v.1))[a]'ha =
          (18 * (Graph.drawingPosition (SAT.incidenceGraph ψ) d v.1).1 + (varRingOffsets[a]'ha').1,
           18 * (Graph.drawingPosition (SAT.incidenceGraph ψ) d v.1).2 +
             (varRingOffsets[a]'ha').2) := by
        simp only [varRingPoints, List.getElem_map]
      rw [hfirst, hvr_a] at heq
      dsimp only [placed] at heq
      rw [hsub0_eq] at heq ⊢
      obtain ⟨hx1, hx2⟩ := Prod.mk.inj heq
      exact Prod.ext (by linarith) (by linarith)
    exact hne_off _ (mem_unitVecList_iff.mpr hu0) occs[i.1].lit.2 ⟨a, ha8⟩ hoff_eq
  · intro c i
    refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1
    by_cases hij : i = j
    · subst hij
      obtain ⟨hli, hndi, _, _, _, huniti⟩ := occUnitRoute_props hd hB i.2
      obtain ⟨_, _, _, _, hciff, howni⟩ :=
        wireChain_geometry (pos := occs[i.1].lit.2) hli hndi huniti
      obtain ⟨r, hr, heq⟩ := List.getElem_of_mem (List.mem_toFinset.mp h2)
      have hceq := occClausePoint_eq hd hB i.2
      have hrlast := (hciff r hr).mp (by
        rw [← hceq, heq]; simp only [intDistSq, sub_self]; norm_num)
      rcases howni r hr with
        ⟨_, _, _, hne, _⟩ | ⟨_, _, _, hne, _⟩ | ⟨_, _, _, _, hne, _, _⟩ |
        ⟨_, _, _, _, hne, _, _⟩ | ⟨x, hx, _, hgr⟩
      · exact hne hrlast
      · exact hne hrlast
      · exact hne hrlast
      · exact hne hrlast
      · obtain ⟨huc, _⟩ := step_segment_rev_subset_support hd hB i.2
          (t := (occUnitRoute B ψ d i.1).length - 1) (by omega) (by omega)
        have hinj := placed_injective huc _ (hgr.symm.trans (heq.trans hceq))
        exact ((by decide : ∀ y ∈ ([6, 4] : List ℤ), y ≠ 1) x hx) (Prod.mk.inj hinj).1
    · exact h16_ne (hsep_wc i.1 i.2 j.1 j.2 (Fin.val_ne_of_ne hij)
        _ (List.mem_toFinset.mp h2)) rfl

/-- In any maximum-cardinality `4`-separated subset `S` of `planarSATIntPoints B ψ d`, every
variable ring contributes `4` points, every clause clique contributes `1` point, and every wire
chain contributes `wireHalfLen` points. -/
private theorem block_cards_of_int_indep {B : ℕ} {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : Graph.drawingWireLength d ≤ B) {S : Finset Point}
    (hSpts : ∀ p ∈ S, p ∈ planarSATIntPoints B ψ d)
    (hScard : S.card = planarSATTarget B ψ d)
    (hSpw : (S : Set Point).Pairwise fun p q ↦ 16 ≤ intDistSq p q) :
    let occs := Cslib.Logic.PL.occurrences ψ
    (∀ v : Fin ψ.distinctVars.length,
      (S ∩ (varRingPoints (Graph.drawingPosition (SAT.incidenceGraph ψ) d v.1)).toFinset).card =
        4) ∧
    (∀ c : Fin ψ.length,
      (S ∩ (Finset.univ.filter fun i : Fin occs.length ↦ occs[i.1].clause = c.1).image
        (fun i ↦ occClausePoint hd hB i.2)).card = 1) ∧
    (∀ i : Fin occs.length,
      (S ∩ (wireChain occs[i.1].lit.2 (occUnitRoute B ψ d i.1)).toFinset).card =
        wireHalfLen occs[i.1].lit.2 (occUnitRoute B ψ d i.1)) := by
  classical
  dsimp only
  set n := ψ.distinctVars.length
  set m := ψ.length
  set occs := Cslib.Logic.PL.occurrences ψ
  let pv (v : ℕ) := Graph.drawingPosition (SAT.incidenceGraph ψ) d v
  let Vblk (v : Fin n) : Finset Point := (varRingPoints (pv v.1)).toFinset
  let Cblk (c : Fin m) : Finset Point :=
    (Finset.univ.filter fun i : Fin occs.length ↦ occs[i.1].clause = c.1).image
      fun i ↦ occClausePoint hd hB i.2
  let Wblk (i : Fin occs.length) : Finset Point :=
    (wireChain occs[i.1].lit.2 (occUnitRoute B ψ d i.1)).toFinset
  obtain ⟨htarget_eq, hpts_mem, hV_disj, hC_disj, hW_disj, hVC_disj, hVW_disj, hCW_disj⟩ :=
    planarSAT_blocks hd hB
  obtain ⟨_, _, _, _, _, hsep_cc⟩ := gadget_separation hd hB
  let SV : Fin n → Finset Point := fun v ↦ S ∩ Vblk v
  let SC : Fin m → Finset Point := fun c ↦ S ∩ Cblk c
  let SW : Fin occs.length → Finset Point := fun i ↦ S ∩ Wblk i
  have hV_le : ∀ v : Fin n, (SV v).card ≤ 4 := fun v ↦ (varRing_indep_state (pv v.1) hSpw).1
  have hC_le : ∀ c : Fin m, (SC c).card ≤ 1 := fun c ↦ by
    refine Finset.card_le_one.mpr fun p hp q hq ↦ ?_
    by_contra hpq
    obtain ⟨hpS, hpC⟩ := Finset.mem_inter.mp hp
    obtain ⟨hqS, hqC⟩ := Finset.mem_inter.mp hq
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hpC
    obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp hqC
    have hine : i₁.1 ≠ i₂.1 := fun h ↦ hpq (by rw [show i₁ = i₂ from Fin.ext h])
    have hcl : occs[i₁.1].clause = occs[i₂.1].clause :=
      (Finset.mem_filter.mp hi₁).2.trans (Finset.mem_filter.mp hi₂).2.symm
    exact not_lt_of_ge (hSpw hpS hqS hpq) ((hsep_cc i₁.1 i₁.2 i₂.1 i₂.2 hine).mpr hcl)
  have hW_le : ∀ i : Fin occs.length,
      (SW i).card ≤ wireHalfLen occs[i.1].lit.2 (occUnitRoute B ψ d i.1) := fun i ↦ by
    obtain ⟨hli, hndi, _, _, _, huniti⟩ := occUnitRoute_props hd hB i.2
    obtain ⟨hwlen, hwpos, hadj, _, _, _⟩ :=
      wireChain_geometry (pos := occs[i.1].lit.2) hli hndi huniti
    exact (wireList_indep_state (by omega) hwlen (nodup_occ_wireChain hd hB i.2)
      (fun r hr ↦ (hadj r hr).2) hSpw).1
  have hS_eq : S = Finset.univ.biUnion SV ∪ Finset.univ.biUnion SC ∪ Finset.univ.biUnion SW := by
    ext p
    simp only [SV, SC, SW, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_inter]
    refine ⟨fun hp ↦ ?_, fun h ↦ by
      rcases h with ((⟨_, hp, _⟩ | ⟨_, hp, _⟩) | ⟨_, hp, _⟩) <;> exact hp⟩
    rcases (hpts_mem p).mp (hSpts p hp) with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi⟩
    · exact Or.inl (Or.inl ⟨v, hp, hv⟩)
    · exact Or.inl (Or.inr ⟨c, hp, hc⟩)
    · exact Or.inr ⟨i, hp, hi⟩
  have hd12 : Disjoint (Finset.univ.biUnion SV) (Finset.univ.biUnion SC) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp h2
      exact Finset.disjoint_left.mp (hVC_disj v c) (Finset.mem_inter.mp hv).2
        (Finset.mem_inter.mp hc).2
  have hd123 :
      Disjoint (Finset.univ.biUnion SV ∪ Finset.univ.biUnion SC) (Finset.univ.biUnion SW) :=
    Finset.disjoint_left.mpr fun p h12 h3 ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h3
      rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp h1
        exact Finset.disjoint_left.mp (hVW_disj v i) (Finset.mem_inter.mp hv).2
          (Finset.mem_inter.mp hi).2
      · obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp h2
        exact Finset.disjoint_left.mp (hCW_disj c i) (Finset.mem_inter.mp hc).2
          (Finset.mem_inter.mp hi).2
  set sumV := ∑ v : Fin n, (SV v).card
  set sumC := ∑ c : Fin m, (SC c).card
  set sumW := ∑ i : Fin occs.length, (SW i).card
  set capW := ∑ i : Fin occs.length, wireHalfLen occs[i.1].lit.2 (occUnitRoute B ψ d i.1)
  have hsum_eq : sumV + sumC + sumW = 4 * n + m + capW := by
    have h1 : (Finset.univ.biUnion SV).card = sumV := Finset.card_biUnion fun v₁ _ v₂ _ hne ↦
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right (hV_disj v₁ v₂ hne))
    have h2 : (Finset.univ.biUnion SC).card = sumC := Finset.card_biUnion fun c₁ _ c₂ _ hne ↦
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right (hC_disj c₁ c₂ hne))
    have h3 : (Finset.univ.biUnion SW).card = sumW := Finset.card_biUnion fun i₁ _ i₂ _ hne ↦
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right (hW_disj i₁ i₂ hne))
    rw [← h1, ← h2, ← h3, ← Finset.card_union_of_disjoint hd12,
      ← Finset.card_union_of_disjoint hd123, ← hS_eq, hScard, htarget_eq]
  have hsumV_le : sumV ≤ 4 * n := by
    simpa only [sumV, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.mul_comm n 4] using Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hV_le v
  have hsumC_le : sumC ≤ m := by
    simpa only [sumC, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] using Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ hC_le c
  have hsumW_le : sumW ≤ capW := Finset.sum_le_sum fun i _ ↦ hW_le i
  exact ⟨fun v ↦ (Finset.sum_eq_sum_iff_of_le fun u (_ : u ∈ Finset.univ) ↦ hV_le u).mp
      (by simpa only [sumV, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Nat.mul_comm n 4] using (show sumV = 4 * n by omega)) v (Finset.mem_univ v),
    fun c ↦ (Finset.sum_eq_sum_iff_of_le fun u (_ : u ∈ Finset.univ) ↦ hC_le u).mp
      (by simpa only [sumC, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] using (show sumC = m by omega)) c (Finset.mem_univ c),
    fun i ↦ (Finset.sum_eq_sum_iff_of_le fun u (_ : u ∈ Finset.univ) ↦ hW_le u).mp
      (show sumW = capW by omega) i (Finset.mem_univ i)⟩

/-- Soundness direction (`⇒`): a `4`-separated subset of `planarSATIntPoints B ψ d` of cardinality
`planarSATTarget B ψ d` yields a satisfying assignment for `ψ`. -/
private theorem satisfiable_of_int_indep {B : ℕ} {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : Graph.drawingWireLength d ≤ B) {S : Finset Point}
    (hSpts : ∀ p ∈ S, p ∈ planarSATIntPoints B ψ d)
    (hScard : S.card = planarSATTarget B ψ d)
    (hSpw : (S : Set Point).Pairwise fun p q ↦ 16 ≤ intDistSq p q) :
    ψ.Satisfiable := by
  classical
  set n := ψ.distinctVars.length
  set occs := Cslib.Logic.PL.occurrences ψ
  let pv (v : ℕ) := Graph.drawingPosition (SAT.incidenceGraph ψ) d v
  obtain ⟨_, _, _, _, _, _, hVW_disj, hCW_disj⟩ := planarSAT_blocks hd hB
  obtain ⟨_, hsep_vw, _, _, _, _⟩ := gadget_separation hd hB
  obtain ⟨hV_eq, hC_eq, hW_eq⟩ := block_cards_of_int_indep hd hB hSpts hScard hSpw
  have h1_lt : ∀ q : Point, 1 < (varRingPoints q).length := fun q ↦ by
    rw [length_varRingPoints]; omega
  let σ : ℕ → Bool := fun x ↦
    decide (((varRingPoints (pv (ψ.distinctVars.idxOf x)))[1]'(h1_lt _)) ∈ S)
  refine ⟨σ, (CNF.eval_eq_true_iff _ _).mpr fun cl hcl ↦ ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hcl
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hC_eq ⟨c, hc⟩]; exact Nat.one_pos)
  obtain ⟨hpS, hpC⟩ := Finset.mem_inter.mp hp
  obtain ⟨i, hi_filt, rfl⟩ := Finset.mem_image.mp hpC
  have hci : occs[i.1].clause = c := (Finset.mem_filter.mp hi_filt).2
  obtain ⟨hli, hndi, _, _, _, huniti⟩ := occUnitRoute_props hd hB i.2
  obtain ⟨hwlen, hwpos, hadj, _, hciff, _⟩ :=
    wireChain_geometry (pos := occs[i.1].lit.2) hli hndi huniti
  have hw0S : (wireChain occs[i.1].lit.2 (occUnitRoute B ψ d i.1))[0]'hwpos ∈ S := by
    refine (wireList_indep_state (k := wireHalfLen occs[i.1].lit.2 (occUnitRoute B ψ d i.1))
      (by omega) hwlen (nodup_occ_wireChain hd hB i.2) (fun r hr ↦ (hadj r hr).2)
      hSpw).2 (hW_eq i) fun hlastS ↦ ?_
    set rLast := 2 * wireHalfLen occs[i.1].lit.2 (occUnitRoute B ψ d i.1) - 1
    have hrl : rLast < (wireChain occs[i.1].lit.2 (occUnitRoute B ψ d i.1)).length := by omega
    have hmemW : (wireChain occs[i.1].lit.2 (occUnitRoute B ψ d i.1))[rLast]'hrl ∈
        (wireChain occs[i.1].lit.2 (occUnitRoute B ψ d i.1)).toFinset :=
      List.mem_toFinset.mpr (List.getElem_mem hrl)
    have hne : (wireChain occs[i.1].lit.2 (occUnitRoute B ψ d i.1))[rLast]'hrl ≠
        occClausePoint hd hB i.2 := fun heq ↦
      Finset.disjoint_right.mp (hCW_disj ⟨c, hc⟩ i) hmemW (by simpa only [heq] using hpC)
    have hlt' := (hciff rLast hrl).mpr (by omega)
    rw [← occClausePoint_eq hd hB i.2] at hlt'
    exact not_lt_of_ge (hSpw hlastS hpS hne) hlt'
  let vIdx := ψ.distinctVars.idxOf occs[i.1].lit.1
  have hvIdx : vIdx < n :=
    List.idxOf_lt_length_of_mem (CNF.mem_distinctVars.mpr
      (variable_mem_of_mem_occurrences (List.getElem_mem i.2)))
  let uStart : Point :=
    (((occUnitRoute B ψ d i.1)[1]).1 - ((occUnitRoute B ψ d i.1)[0]).1,
     ((occUnitRoute B ψ d i.1)[1]).2 - ((occUnitRoute B ψ d i.1)[0]).2)
  let port := varPortIndex occs[i.1].lit.2 uStart
  have hport8 : port < 8 := by simp only [port, varPortIndex, dirIndex]; split_ifs <;> omega
  have hport_lt : port < (varRingPoints (pv vIdx)).length := by rwa [length_varRingPoints]
  have hport_notS : ((varRingPoints (pv vIdx))[port]'hport_lt) ∉ S := fun hp_in ↦ by
    have hne : (wireChain occs[i.1].lit.2 (occUnitRoute B ψ d i.1))[0]'hwpos ≠
        (varRingPoints (pv vIdx))[port]'hport_lt := fun heq ↦
      Finset.disjoint_right.mp (hVW_disj ⟨vIdx, hvIdx⟩ i)
        (List.mem_toFinset.mpr (List.getElem_mem hwpos))
        (by simpa only [← heq] using List.mem_toFinset.mpr (List.getElem_mem hport_lt))
    exact not_lt_of_ge (hSpw hw0S hp_in hne)
      ((hsep_vw vIdx hvIdx port hport8 i.1 i.2 0 hwpos).mpr ⟨rfl, rfl, rfl⟩)
  have hstate :=
    ((varRing_indep_state (pv vIdx) hSpw).2 (hV_eq ⟨vIdx, hvIdx⟩) ⟨port, hport8⟩).not.mp hport_notS
  obtain ⟨_, hpos_lt, hlit_eq⟩ := Cslib.Logic.PL.mem_occurrences.mp (List.getElem_mem i.2)
  rw [Clause.eval_eq_true_iff]
  refine ⟨occs[i.1].lit, by simp only [← hci, occs, hlit_eq]; exact List.getElem_mem hpos_lt, ?_⟩
  simp only [σ, port, varPortIndex, vIdx] at hstate ⊢
  cases hb : occs[i.1].lit.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hstate
  · split_ifs at hstate with h1
    · exact absurd (by omega : (2 * dirIndex uStart + 1) % 2 = 1) hstate
    · exact decide_eq_false h1
  · split_ifs at hstate with h1
    · exact decide_eq_true h1
    · exact absurd (by omega : (2 * dirIndex uStart) % 2 = 0) hstate

/-- Completeness direction (`⇐`): a satisfying assignment for `ψ` yields a `4`-separated subset of
`planarSATIntPoints B ψ d` of cardinality `planarSATTarget B ψ d`. -/
private theorem exists_int_indep_of_satisfiable {B : ℕ} {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : Graph.drawingWireLength d ≤ B) (hSat : ψ.Satisfiable) :
    ∃ S : Finset Point, (∀ p ∈ S, p ∈ planarSATIntPoints B ψ d) ∧
      S.card = planarSATTarget B ψ d ∧
      (S : Set Point).Pairwise fun p q ↦ 16 ≤ intDistSq p q := by
  classical
  obtain ⟨σ, hσ⟩ := hSat
  set n := ψ.distinctVars.length
  set m := ψ.length
  set occs := Cslib.Logic.PL.occurrences ψ
  let pv (v : ℕ) := Graph.drawingPosition (SAT.incidenceGraph ψ) d v
  obtain ⟨htarget_eq, hpts_mem, hV_disj, hC_disj, hW_disj, hVC_disj, hVW_disj, hCW_disj⟩ :=
    planarSAT_blocks hd hB
  obtain ⟨hsep_vv, hsep_vw, hsep_vc, hsep_ww, hsep_wc, hsep_cc⟩ := gadget_separation hd hB
  have hcl_wit : ∀ c : Fin m, ∃ i : Fin occs.length,
      occs[i.1].clause = c.1 ∧ σ occs[i.1].lit.1 = occs[i.1].lit.2 := fun c ↦ by
    obtain ⟨lit, hlit, heval⟩ := (Clause.eval_eq_true_iff _ _).mp
      ((CNF.eval_eq_true_iff _ _).mp hσ ψ[c.1] (List.getElem_mem c.2))
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hlit
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem
      (Cslib.Logic.PL.mem_occurrences.mpr ⟨c.2, hj, rfl⟩ :
        (⟨c.1, j, ψ[c.1][j]⟩ : Occurrence ℕ) ∈ occs)
    exact ⟨⟨i, hi⟩, by rw [heq], by rw [heq]; exact heval⟩
  choose chosen hchosen using hcl_wit
  let isChosen (i : Fin occs.length) : Prop := ∃ c : Fin m, chosen c = i
  let SV (v : Fin n) : Finset Point :=
    (Finset.univ.filter fun a : Fin 8 ↦
      a.1 % 2 = if σ ψ.distinctVars[v.1] then 1 else 0).image
      fun a ↦ (varRingPoints (pv v.1))[a.1]'(by have := a.2; rwa [length_varRingPoints])
  let SC (c : Fin m) : Finset Point := {occClausePoint hd hB (chosen c).2}
  let SW (i : Fin occs.length) : Finset Point :=
    Finset.univ.image fun j : Fin (wireHalfLen occs[i.1].lit.2 (occUnitRoute B ψ d i.1)) ↦
      (wireChain occs[i.1].lit.2 (occUnitRoute B ψ d i.1))[
        if isChosen i then 2 * j.1 else 2 * j.1 + 1]'(by
          have _hw := wireChain_length occs[i.1].lit.2 (occUnitRoute B ψ d i.1)
          have _hj := j.2
          split_ifs <;> omega)
  have hSV_sub : ∀ v : Fin n, SV v ⊆ (varRingPoints (pv v.1)).toFinset := fun v p hp ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  have hSC_sub : ∀ c : Fin m, SC c ⊆
      (Finset.univ.filter fun i : Fin occs.length ↦ occs[i.1].clause = c.1).image
        fun i ↦ occClausePoint hd hB i.2 := fun c p hp ↦ by
    rw [Finset.mem_singleton.mp hp]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hchosen c).1⟩)
  have hSW_sub : ∀ i : Fin occs.length,
      SW i ⊆ (wireChain occs[i.1].lit.2 (occUnitRoute B ψ d i.1)).toFinset := fun i p hp ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  let U1 := Finset.univ.biUnion SV
  let U2 := Finset.univ.biUnion SC
  let U3 := Finset.univ.biUnion SW
  let S := U1 ∪ U2 ∪ U3
  have hSV_card : ∀ v : Fin n, (SV v).card = 4 := fun v ↦ by
    dsimp only [SV]
    rw [Finset.card_image_of_injective _ fun _ _ h ↦
      Fin.ext ((nodup_varRingPoints (pv v.1)).getElem_inj_iff.mp h)]
    cases σ ψ.distinctVars[v.1] <;> decide
  have hSW_card : ∀ i : Fin occs.length,
      (SW i).card = wireHalfLen occs[i.1].lit.2 (occUnitRoute B ψ d i.1) := fun i ↦ by
    dsimp only [SW]
    rw [Finset.card_image_of_injective _ fun j₁ j₂ heq ↦ Fin.ext (by
      have hidx := (nodup_occ_wireChain hd hB i.2).getElem_inj_iff.mp heq
      split_ifs at hidx <;> omega), Finset.card_univ, Fintype.card_fin]
  have hd12 : Disjoint U1 U2 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp h2
    exact Finset.disjoint_left.mp (hVC_disj v c) (hSV_sub v hv) (hSC_sub c hc)
  have hd123 : Disjoint (U1 ∪ U2) U3 := Finset.disjoint_left.mpr fun p h12 h3 ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h3
    rcases Finset.mem_union.mp h12 with h1 | h2
    · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp h1
      exact Finset.disjoint_left.mp (hVW_disj v i) (hSV_sub v hv) (hSW_sub i hi)
    · obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp h2
      exact Finset.disjoint_left.mp (hCW_disj c i) (hSC_sub c hc) (hSW_sub i hi)
  have hScard : S.card = planarSATTarget B ψ d := by
    rw [htarget_eq]
    dsimp only [S, U1, U2, U3]
    rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
      Finset.card_biUnion (fun v₁ _ v₂ _ hne ↦
        Finset.disjoint_of_subset_left (hSV_sub v₁)
          (Finset.disjoint_of_subset_right (hSV_sub v₂) (hV_disj v₁ v₂ hne))),
      Finset.card_biUnion (fun c₁ _ c₂ _ hne ↦
        Finset.disjoint_of_subset_left (hSC_sub c₁)
          (Finset.disjoint_of_subset_right (hSC_sub c₂) (hC_disj c₁ c₂ hne))),
      Finset.card_biUnion (fun i₁ _ i₂ _ hne ↦
        Finset.disjoint_of_subset_left (hSW_sub i₁)
          (Finset.disjoint_of_subset_right (hSW_sub i₂) (hW_disj i₁ i₂ hne)))]
    simp only [hSV_card, SC, Finset.card_singleton, hSW_card, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Nat.mul_comm n 4]
    rfl
  have hSpts : ∀ p ∈ S, p ∈ planarSATIntPoints B ψ d := fun p hp ↦ by
    refine (hpts_mem p).mpr ?_
    rcases Finset.mem_union.mp hp with hp12 | hp3
    · rcases Finset.mem_union.mp hp12 with hp1 | hp2
      · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hp1
        exact Or.inl ⟨v, hSV_sub v hv⟩
      · obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hp2
        exact Or.inr (Or.inl ⟨c, hSC_sub c hc⟩)
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp3
      exact Or.inr (Or.inr ⟨i, hSW_sub i hi⟩)
  have hcheck_vw : ∀ (v : Fin n), ∀ p ∈ SV v, ∀ (i : Fin occs.length), ∀ q ∈ SW i,
      16 ≤ intDistSq q p := fun v p hp i q hq ↦ by
    obtain ⟨a, ha_f, rfl⟩ := Finset.mem_image.mp hp
    have ha_par := (Finset.mem_filter.mp ha_f).2
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    refine not_lt.mp fun hlt ↦ ?_
    obtain ⟨hveq, hr0, ha_port⟩ := (hsep_vw v.1 v.2 a.1 a.2 i.1 i.2 _ _).mp hlt
    split_ifs at hr0 with hch
    obtain ⟨c, rfl⟩ := hch
    have hsat : σ occs[(chosen c).1].lit.1 = occs[(chosen c).1].lit.2 := (hchosen c).2
    have hidx_lt :
        ψ.distinctVars.idxOf (Cslib.Logic.PL.occurrences ψ)[(chosen c).1].lit.1 <
          ψ.distinctVars.length := by
      have hv2 : v.1 < ψ.distinctVars.length := v.2
      rwa [hveq] at hv2
    have hx_eq : ψ.distinctVars[v.1] = occs[(chosen c).1].lit.1 := by
      simp only [hveq]
      exact List.getElem_idxOf hidx_lt
    rw [hx_eq, hsat, ha_port] at ha_par
    dsimp only [varPortIndex, occs] at ha_par
    split_ifs at ha_par <;> omega
  have hcheck_cw : ∀ (c : Fin m), ∀ p ∈ SC c, ∀ (i : Fin occs.length), ∀ q ∈ SW i,
      16 ≤ intDistSq q p := fun c p hp i q hq ↦ by
    rw [Finset.mem_singleton.mp hp]
    by_cases hij : i = chosen c
    · subst hij
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
      have hj' := j.2
      have hch : isChosen (chosen c) := ⟨c, rfl⟩
      obtain ⟨hl, hnd, _, _, _, hunit⟩ := occUnitRoute_props hd hB (chosen c).2
      obtain ⟨hwl, _, _, _, hciff, _⟩ :=
        wireChain_geometry (pos := occs[(chosen c).1].lit.2) hl hnd hunit
      refine not_lt.mp fun hlt ↦ ?_
      rw [occClausePoint_eq hd hB (chosen c).2] at hlt
      have hlast := (hciff _ _).mp hlt
      simp only [hch, ↓reduceIte, hwl] at hlast
      omega
    · exact hsep_wc i.1 i.2 (chosen c).1 (chosen c).2 (Fin.val_ne_of_ne hij) q
        (List.mem_toFinset.mp (hSW_sub i hq))
  refine ⟨S, hSpts, hScard, fun p hp q hq hpq ↦ ?_⟩
  have hdecomp : ∀ x ∈ S, (∃ v, x ∈ SV v) ∨ (∃ c, x ∈ SC c) ∨ (∃ i, x ∈ SW i) := fun x hx ↦ by
    simp only [S, U1, U2, U3, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hx
    exact hx.elim (fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr)
  dsimp only
  rcases hdecomp p hp with ⟨v₁, hv₁⟩ | ⟨c₁, hc₁⟩ | ⟨i₁, hi₁⟩ <;>
  rcases hdecomp q hq with ⟨v₂, hv₂⟩ | ⟨c₂, hc₂⟩ | ⟨i₂, hi₂⟩
  · by_cases hvv : v₁ = v₂
    · subst hvv
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hv₁
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hv₂
      have hp1 := (Finset.mem_filter.mp ha₁).2
      have hp2 := (Finset.mem_filter.mp ha₂).2
      refine not_lt.mp fun hlt ↦ ?_
      rcases (varRing_adj_iff (pv v₁.1) a₁.2 a₂.2).mp hlt with heq | hm1 | hm2
      · exact hpq (by simp only [heq])
      · have := a₁.2; have := a₂.2; omega
      · have := a₁.2; have := a₂.2; omega
    · exact hsep_vv v₁.1 v₁.2 v₂.1 v₂.2 (Fin.val_ne_of_ne hvv)
        p (List.mem_toFinset.mp (hSV_sub v₁ hv₁)) q (List.mem_toFinset.mp (hSV_sub v₂ hv₂))
  · rw [Finset.mem_singleton.mp hc₂, intDistSq_symm]
    exact hsep_vc v₁.1 v₁.2 p (List.mem_toFinset.mp (hSV_sub v₁ hv₁))
      (chosen c₂).1 (chosen c₂).2
  · rw [intDistSq_symm]; exact hcheck_vw v₁ p hv₁ i₂ q hi₂
  · rw [Finset.mem_singleton.mp hc₁]
    exact hsep_vc v₂.1 v₂.2 q (List.mem_toFinset.mp (hSV_sub v₂ hv₂))
      (chosen c₁).1 (chosen c₁).2
  · rw [Finset.mem_singleton.mp hc₁, Finset.mem_singleton.mp hc₂] at hpq ⊢
    have hcc : c₁ ≠ c₂ := fun h ↦ hpq (by rw [h])
    have hcl_ne : occs[(chosen c₁).1].clause ≠ occs[(chosen c₂).1].clause := by
      rw [(hchosen c₁).1, (hchosen c₂).1]; exact Fin.val_ne_of_ne hcc
    have hine : (chosen c₁).1 ≠ (chosen c₂).1 := fun h ↦ hcl_ne (by simp only [h])
    exact not_lt.mp ((hsep_cc _ _ _ _ hine).not.mpr hcl_ne)
  · rw [intDistSq_symm]; exact hcheck_cw c₁ p hc₁ i₂ q hi₂
  · exact hcheck_vw v₂ q hv₂ i₁ p hi₁
  · exact hcheck_cw c₂ q hc₂ i₁ p hi₁
  · by_cases hii : i₁ = i₂
    · subst hii
      obtain ⟨hl, hnd, _, _, _, hunit⟩ := occUnitRoute_props hd hB i₁.2
      obtain ⟨_, _, _, hnonadj, _, _⟩ :=
        wireChain_geometry (pos := occs[i₁.1].lit.2) hl hnd hunit
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hi₁
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hi₂
      have hjn : j₁.1 ≠ j₂.1 := fun h ↦ hpq (by rw [show j₁ = j₂ from Fin.ext h])
      rcases lt_or_gt_of_ne hjn with hlt | hlt
      · exact hnonadj _ _ _ _ (by split_ifs <;> omega)
      · rw [intDistSq_symm]; exact hnonadj _ _ _ _ (by split_ifs <;> omega)
    · exact hsep_ww i₁.1 i₁.2 i₂.1 i₂.2 (Fin.val_ne_of_ne hii)
        p (List.mem_toFinset.mp (hSW_sub i₁ hi₁)) q (List.mem_toFinset.mp (hSW_sub i₂ hi₂))

/-- Main reduction equivalence on any planar orthogonal drawing `(ψ, d)` within wire budget `B`. -/
private theorem exists_int_indep_iff_satisfiable
    {B : ℕ} {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : Graph.drawingWireLength d ≤ B) :
    (∃ S : Finset Point, (∀ p ∈ S, p ∈ planarSATIntPoints B ψ d) ∧
      S.card = planarSATTarget B ψ d ∧
      (S : Set Point).Pairwise fun p q ↦ 16 ≤ intDistSq p q) ↔
      ψ.Satisfiable :=
  ⟨fun ⟨_, h1, h2, h3⟩ ↦ satisfiable_of_int_indep hd hB h1 h2 h3,
    exists_int_indep_of_satisfiable hd hB⟩

/-- Correctness of the reduction `threeSATToGeometricIndependentSet` on every CNF formula `φ`. -/
theorem threeSATToGeometricIndependentSet_mem_iff (φ : CNF ℕ) :
    threeSATToGeometricIndependentSet φ ∈ GeometricIndependentSet ↔ φ ∈ ThreeSAT := by
  have hd : Graph.IsPlanarOrthogonalDrawing
      (SAT.incidenceGraph (toDrawnPlanarThreeSAT φ).formula)
      (toDrawnPlanarThreeSAT φ).drawing :=
    isPlanarOrthogonalDrawing_toDrawnPlanarThreeSAT φ
  have hB : Graph.drawingWireLength (toDrawnPlanarThreeSAT φ).drawing ≤ planarWireBudget φ :=
    (toDrawnPlanarThreeSAT_costs φ).2.2.2.2
  rw [← satisfiable_toPlanarThreeSAT_iff φ]
  change _ ↔ (toDrawnPlanarThreeSAT φ).formula.Satisfiable
  rw [← exists_int_indep_iff_satisfiable hd hB,
    threeSATToGeometricIndependentSet_mem_iff_exists φ]
  dsimp only
  let emb : Point ↪ RatPoint2 := ⟨intToRatPoint, intToRatPoint_injective⟩
  constructor
  · rintro ⟨Sr, hSmem, hSc, hSpw⟩
    classical
    let pts := planarSATIntPoints (planarWireBudget φ) (toDrawnPlanarThreeSAT φ).formula
      (toDrawnPlanarThreeSAT φ).drawing
    let Si : Finset Point := {p ∈ pts.toFinset | intToRatPoint p ∈ Sr}
    have hmap : Si.map emb = Sr := by
      ext q
      simp only [Si, emb, Finset.mem_map, Finset.mem_filter, List.mem_toFinset,
        Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨_, ⟨_, hpS⟩, heq⟩ ↦ heq ▸ hpS, fun hqS ↦ ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hSmem q hqS)
      exact ⟨p, ⟨hp, hqS⟩, rfl⟩
    refine ⟨Si, fun p hp ↦ List.mem_toFinset.mp (Finset.mem_filter.mp hp).1,
      by rw [← Finset.card_map emb, hmap, hSc], fun p hp q hq hpq ↦ ?_⟩
    exact (sixteen_le_ratDistSq2_iff p q).mp
      (hSpw (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 (emb.injective.ne hpq))
  · rintro ⟨Si, hSmem, hSc, hSpw⟩
    refine ⟨Si.map emb, fun q hq ↦ ?_, by rw [Finset.card_map, hSc], fun a ha b hb hab ↦ ?_⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      exact List.mem_map_of_mem (hSmem p hp)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hb
      exact (sixteen_le_ratDistSq2_iff p q).mpr (hSpw hp hq fun h ↦ hab (by rw [h]))

/-- Polynomial-time many-one reduction from `ThreeSAT` to planar `GeometricIndependentSet`. -/
theorem polyTimeReducible_ThreeSAT_GeometricIndependentSet :
    PolyTimeReducible encCNF encGeometricIndependentSetInstance ThreeSAT GeometricIndependentSet :=
  ⟨threeSATToGeometricIndependentSet, computableInPolyTime_threeSATToGIS,
    fun φ ↦ (threeSATToGeometricIndependentSet_mem_iff φ).symm⟩

/-- Planar **Geometric Independent Set** (equal-radius open disk independent set in `ℝ²`) is
NP-hard (Clark, Colbourn, and Johnson 1990; Fowler, Paterson, and Tanimoto 1981). -/
theorem geometricIndependentSet_npHard :
    NPHard encGeometricIndependentSetInstance GeometricIndependentSet :=
  ThreeSAT_npHard.trans polyTimeReducible_ThreeSAT_GeometricIndependentSet

/-- Planar **Geometric Independent Set** is NP-complete. -/
theorem geometricIndependentSet_npComplete :
    NPComplete encGeometricIndependentSetInstance GeometricIndependentSet :=
  ⟨geometricIndependentSet_mem_NP, geometricIndependentSet_npHard⟩

end Papers.arxiv_2605_04715
