module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Pasteka, "One one type of
   ud-preserving mapping", arXiv:2603.18121 (v3), https://arxiv.org/abs/2603.18121. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Papers.arxiv_2603_18121.Mapping

import PaperLib.NumberTheory.Equidistribution.IntervalDensity
import PaperLib.Probability.Exchangeability.AsymptoticDensity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.NumberTheory.PrimeCounting
import TauCeti.Data.Fin.Basic

/-!
# Carry-Free Orbits, Irrational Orbit Locus, and Buck Equidistribution

This module formalizes Section 2 (L189–322) of Milan Paštéka, *On one type of ud-preserving
mapping* (`arXiv:2603.18121v3`), analyzing `(udPermMap m π)^[n] α` on the carry-free locus
`IsOrbitCarryFree`, on the irrational orbit locus `irrationalOrbitSet` ($\mathbb{I} = [0, 1]
\setminus \bigcup_{n=1}^{\infty} T_{\boldsymbol{\pi}}^{-n}(\mathbb{Q})$), and unconditionally on
`[0, 1]` under `IsZeroTailCarryFree` (with full-length cyclic coordinates characterized by
`(π i).cycleType = {m i}`), plus preservation of Weyl uniform distribution modulo `1`.

## Main declarations

- Carry-free locus: `IsOrbitCarryFree`, `isOrbitCarryFree_def`, `isOrbitCarryFree_iff`,
  `countable_not_isOrbitCarryFree`, `volume_not_isOrbitCarryFree_eq_zero`,
  `exists_isOrbitCarryFree`.
- Iteration formula & carry-free Buck equidistribution: `iterate_udPermMap_eq_cantorSeriesSum`,
  `preimage_iterate_cantorCylinder_subset_arithProg`,
  `isBuckEquidistributedModOne_iterate_of_isOrbitCarryFree`,
  `iterate_preimage_singleton_buckMeasurable_zero_of_isOrbitCarryFree`.
- Theorem 2 irrational orbit locus (`𝕀`): `irrationalOrbitSet`, `irrationalOrbitSet_def`,
  `mem_irrationalOrbitSet_iff`, `iterate_udPermMap_eq_cantorSeriesSum_of_mem_irrationalOrbitSet`,
  `irrationalOrbitSet_inter_Ico_subset_isOrbitCarryFree`,
  `countable_Icc_diff_irrationalOrbitSet`, `volume_Icc_diff_irrationalOrbitSet_eq_zero`,
  `exists_mem_irrationalOrbitSet`, `isBuckEquidistributedModOne_iterate_of_mem_irrationalOrbitSet`.
- Zero-tail carry-freeness & unconditional Buck equidistribution on `[0, 1]`:
  `IsZeroTailCarryFree`, `isZeroTailCarryFree_def`, `isZeroTailCarryFree_iff`,
  `isZeroTailCarryFree_finRotate`, `exists_iterate_isOrbitCarryFree_of_isZeroTailCarryFree`,
  `isBuckEquidistributedModOne_iterate_of_isZeroTailCarryFree`,
  `iterate_preimage_singleton_buckMeasurable_zero_of_isZeroTailCarryFree`.
- Weyl equidistribution preservation & prime-radix instantiation:
  `udPermMap_preserves_equidistribution`,
  `isBuckEquidistributedModOne_iterate_nth_prime_finRotate`.

## Source correspondence

Corresponds to `Buckudtiterationsnew.tex` (`arXiv:2603.18121v3`):
- Eq. (4) repaired (L189–192): `IsOrbitCarryFree`, `countable_not_isOrbitCarryFree`,
  `volume_not_isOrbitCarryFree_eq_zero`, `exists_isOrbitCarryFree`,
  `iterate_udPermMap_eq_cantorSeriesSum`.
- Eq. (7) (L282–285): `preimage_iterate_cantorCylinder_subset_arithProg`.
- Theorem 1 repaired (L193–195, L275–305):
  `isBuckEquidistributedModOne_iterate_of_isOrbitCarryFree`, `IsZeroTailCarryFree`,
  `isZeroTailCarryFree_finRotate`, `exists_iterate_isOrbitCarryFree_of_isZeroTailCarryFree`,
  `isBuckEquidistributedModOne_iterate_of_isZeroTailCarryFree`,
  `isBuckEquidistributedModOne_iterate_nth_prime_finRotate`.
- Point 9 repaired (L271–273): `iterate_preimage_singleton_buckMeasurable_zero_of_isOrbitCarryFree`,
  `iterate_preimage_singleton_buckMeasurable_zero_of_isZeroTailCarryFree`.
- Theorem 2 (L307–314): `irrationalOrbitSet`,
  `iterate_udPermMap_eq_cantorSeriesSum_of_mem_irrationalOrbitSet`,
  `irrationalOrbitSet_inter_Ico_subset_isOrbitCarryFree`,
  `countable_Icc_diff_irrationalOrbitSet`, `volume_Icc_diff_irrationalOrbitSet_eq_zero`,
  `exists_mem_irrationalOrbitSet`.
- Point 10 (L321–322): `udPermMap_preserves_equidistribution`.

## Formalization Notes

In `Buckudtiterationsnew.tex` (`arXiv:2603.18121v3`), Eq. (4) (L189–192), Theorem 1 (L193–195),
and Point 9 (L271–273) state coordinatewise Cantor evaluation and Buck equidistribution for every
$\alpha \in [0, 1)$ and full-length cyclic $\pi_i$ (`(π i).cycleType = {m i}`). When
$\pi_j^n(b_j(\alpha)) = m_j - 1$ for all large $j$, carries shift the canonical Cantor digits and
can create periodic orbits on a countable set (`Papers/arxiv_2603_18121/ErrataCounterexamples.lean`,
`README.md#formalization-notes`). Below, Form
A restricts to `IsOrbitCarryFree m π α`, while Form B holds for every $\alpha \in [0, 1]$ under
`IsZeroTailCarryFree m π` (including `finRotate`). In addition, Theorem 2 (L307–314) is formalized
directly on $\mathbb{I} = [0, 1] \setminus \bigcup_{n=1}^{\infty}
T_{\boldsymbol{\pi}}^{-n}(\mathbb{Q})$ (`irrationalOrbitSet`) via Point 1
(`cantor_expansion_frequently_lt_pred_of_irrational`).
-/

public section

namespace Papers.arxiv_2603_18121

open Filter Function MeasureTheory Set PaperLib
open scoped Topology

/-! ### Orbit carry-free locus and generic full-measure properties -/

/-- An initial point `α : ℝ` has a carry-free orbit under `udPermMap m π` if for every iteration
order `n : ℕ`, infinitely many coordinates satisfy
`applyPermDigit m (fun i ↦ π i ^ n) j (Real.cantorDigit m α j) < m j - 1`. -/
def IsOrbitCarryFree (m : ℕ → ℕ) (π : (j : ℕ) → Equiv.Perm (Fin (m j))) (α : ℝ) : Prop :=
  ∀ n : ℕ, ∃ᶠ j in Filter.atTop,
    applyPermDigit m (fun i ↦ π i ^ n) j (Real.cantorDigit m α j) < m j - 1

/-- Definitional equality for `IsOrbitCarryFree`. -/
theorem isOrbitCarryFree_def (m : ℕ → ℕ) (π : (j : ℕ) → Equiv.Perm (Fin (m j))) (α : ℝ) :
    IsOrbitCarryFree m π α = (∀ n : ℕ, ∃ᶠ j in Filter.atTop,
      applyPermDigit m (fun i ↦ π i ^ n) j (Real.cantorDigit m α j) < m j - 1) := by rfl

@[simp]
theorem isOrbitCarryFree_iff {m : ℕ → ℕ} {π : (j : ℕ) → Equiv.Perm (Fin (m j))} {α : ℝ} :
    IsOrbitCarryFree m π α ↔ ∀ n : ℕ, ∃ᶠ j in Filter.atTop,
      applyPermDigit m (fun i ↦ π i ^ n) j (Real.cantorDigit m α j) < m j - 1 := by rfl

private lemma eq_floor_div_add_max_tail {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (σ : (j : ℕ) → Equiv.Perm (Fin (m j))) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (N : ℕ)
    (hmax : ∀ j ≥ N, m j - 1 ≤ applyPermDigit m σ j (Real.cantorDigit m α j)) :
    α = (⌊α * (Real.cantorBaseProd m N : ℝ)⌋₊ : ℝ) / (Real.cantorBaseProd m N : ℝ) +
      ∑' r : ℕ, (((σ (N + r)).symm ⟨m (N + r) - 1,
        Nat.sub_lt (Nat.one_le_of_lt (hm (N + r))) Nat.one_pos⟩).val : ℝ) /
          (Real.cantorBaseProd m (N + r + 1) : ℝ) := by
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  have hdig_tail : ∀ r : ℕ, Real.cantorDigit m α (N + r) =
      ((σ (N + r)).symm ⟨m (N + r) - 1, Nat.sub_lt (hm₁ (N + r)) Nat.one_pos⟩).val := fun r ↦ by
    have hd := Real.cantorDigit_lt hm₁ α (N + r)
    have hge := hmax (N + r) (Nat.le_add_right N r)
    have hlt := applyPermDigit_lt σ hd
    have heq : (σ (N + r) ⟨Real.cantorDigit m α (N + r), hd⟩).val = m (N + r) - 1 := by
      rw [← applyPermDigit_of_lt σ hd]; omega
    exact congrArg Fin.val ((Equiv.eq_symm_apply (σ (N + r))).mpr
      (show σ (N + r) ⟨Real.cantorDigit m α (N + r), hd⟩ =
        ⟨m (N + r) - 1, Nat.sub_lt (hm₁ (N + r)) Nat.one_pos⟩ from Fin.ext heq))
  have hdecomp := Real.cantorSeriesSum_eq_sum_add_tail hm (Real.cantorDigit_lt hm₁ α) N
  rw [Real.cantorSeriesSum_cantorDigit hm ⟨hα.1, hα.2.le⟩,
    Real.sum_cantorDigit_div_eq_floor_div hm₁ hα N] at hdecomp
  simp_rw [← hdig_tail]; exact hdecomp

/-- For radices `2 ≤ m i`, the set of points `α ∈ [0, 1)` whose `udPermMap m π`-orbit fails to be
carry-free is countable. -/
theorem countable_not_isOrbitCarryFree {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) :
    ({α : ℝ | α ∈ Set.Ico (0 : ℝ) 1 ∧ ¬ IsOrbitCarryFree m π α}).Countable := by
  let f : ℕ × ℕ × ℕ → ℝ := fun ⟨n, N, q⟩ ↦ (q : ℝ) / (Real.cantorBaseProd m N : ℝ) +
    ∑' r : ℕ, (((π (N + r) ^ n).symm ⟨m (N + r) - 1,
      Nat.sub_lt (Nat.one_le_of_lt (hm (N + r))) Nat.one_pos⟩).val : ℝ) /
        (Real.cantorBaseProd m (N + r + 1) : ℝ)
  refine (Set.countable_range f).mono fun α ⟨hα, hnot⟩ ↦ ?_
  rw [isOrbitCarryFree_iff] at hnot; push Not at hnot
  obtain ⟨n, hn⟩ := hnot; obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hn
  exact ⟨⟨n, N, ⌊α * (Real.cantorBaseProd m N : ℝ)⌋₊⟩,
    (eq_floor_div_add_max_tail hm (fun i ↦ π i ^ n) hα N hN).symm⟩

/-- For radices `2 ≤ m i`, the complement of the carry-free locus `IsOrbitCarryFree m π` inside
`[0, 1)` has Lebesgue measure zero. -/
theorem volume_not_isOrbitCarryFree_eq_zero {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) :
    MeasureTheory.volume {α : ℝ | α ∈ Set.Ico (0 : ℝ) 1 ∧ ¬ IsOrbitCarryFree m π α} = 0 :=
  (countable_not_isOrbitCarryFree hm π).measure_zero MeasureTheory.volume

/-- For every radix sequence `2 ≤ m i` and coordinatewise permutation family `π`, there exists at
least one carry-free point `α ∈ [0, 1)`. -/
theorem exists_isOrbitCarryFree {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) :
    ∃ α ∈ Set.Ico (0 : ℝ) 1, IsOrbitCarryFree m π α := by
  by_contra hnot; push Not at hnot
  have hsub : Set.Ico (0 : ℝ) 1 ⊆ {α : ℝ | α ∈ Set.Ico (0 : ℝ) 1 ∧ ¬ IsOrbitCarryFree m π α} :=
    fun α hα ↦ ⟨hα, hnot α hα⟩
  have hzero : MeasureTheory.volume (Set.Ico (0 : ℝ) 1) = 0 :=
    measure_mono_null hsub (volume_not_isOrbitCarryFree_eq_zero hm π)
  rw [Real.volume_Ico] at hzero; norm_num at hzero

/-! ### Coordinatewise iteration formula and Buck equidistribution on carry-free orbits -/

private lemma iterate_udPermMap_eq_of_bounded {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {n : ℕ}
    (hcf : ∀ r ≤ n, ∃ᶠ j in Filter.atTop,
      applyPermDigit m (fun i ↦ π i ^ r) j (Real.cantorDigit m α j) < m j - 1) :
    (udPermMap m π)^[n] α =
      Real.cantorSeriesSum m
        (fun j ↦ applyPermDigit m (fun i ↦ π i ^ n) j (Real.cantorDigit m α j)) ∧
      (udPermMap m π)^[n] α ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ j, Real.cantorDigit m ((udPermMap m π)^[n] α) j =
        applyPermDigit m (fun i ↦ π i ^ n) j (Real.cantorDigit m α j) := by
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  induction n with
  | zero =>
    have hrefl : (fun i ↦ π i ^ 0) = fun i ↦ Equiv.refl (Fin (m i)) :=
      funext fun i ↦ pow_zero (π i)
    rw [Function.iterate_zero_apply]
    simp_rw [hrefl, applyPermDigit_refl]
    exact ⟨(Real.cantorSeriesSum_cantorDigit hm ⟨hα.1, hα.2.le⟩).symm, hα, fun _ ↦ trivial⟩
  | succ n ih =>
    obtain ⟨_, _, hdig_n⟩ := ih fun r hr ↦ hcf r (Nat.le_succ_of_le hr)
    let d' : ℕ → ℕ := fun j ↦
      applyPermDigit m (fun i ↦ π i ^ (n + 1)) j (Real.cantorDigit m α j)
    have hstep_dig : ∀ j,
        applyPermDigit m π j (Real.cantorDigit m ((udPermMap m π)^[n] α) j) = d' j := fun j ↦ by
      rw [hdig_n j, applyPermDigit_mul π (fun i ↦ π i ^ n) (Real.cantorDigit_lt hm₁ α j),
        show (fun i ↦ π i * π i ^ n) = fun i ↦ π i ^ (n + 1) from
          funext fun i ↦ (pow_succ' (π i) n).symm]
    have heq_sum : (udPermMap m π)^[n + 1] α = Real.cantorSeriesSum m d' := by
      rw [Function.iterate_succ_apply', udPermMap_def]; simp_rw [hstep_dig]
    obtain ⟨hmem, hdig⟩ := Real.cantorDigit_eq_of_cantorSeriesSum_eq hm
      (fun j ↦ applyPermDigit_lt _ (Real.cantorDigit_lt hm₁ α j)) (hcf (n + 1) le_rfl)
    rw [← heq_sum] at hmem hdig
    exact ⟨heq_sum, hmem, hdig⟩

/-- On any carry-free point `α ∈ [0, 1)`, the `n`-th iterate `(udPermMap m π)^[n] α` lies in
`[0, 1)`, evaluates to the Cantor series with digits `π_j^n(b_j(α))`, and has those exact canonical
Cantor digits at every coordinate `j`. -/
theorem iterate_udPermMap_eq_cantorSeriesSum {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hcf : IsOrbitCarryFree m π α) (n : ℕ) :
    (udPermMap m π)^[n] α =
      Real.cantorSeriesSum m
        (fun j ↦ applyPermDigit m (fun i ↦ π i ^ n) j (Real.cantorDigit m α j)) ∧
      (udPermMap m π)^[n] α ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ j, Real.cantorDigit m ((udPermMap m π)^[n] α) j =
        applyPermDigit m (fun i ↦ π i ^ n) j (Real.cantorDigit m α j) :=
  iterate_udPermMap_eq_of_bounded hm π hα fun r _ ↦ hcf r

private lemma two_le_of_cycleType_eq_singleton {k : ℕ} {σ : Equiv.Perm (Fin k)}
    (hσ : σ.cycleType = {k}) :
    2 ≤ k :=
  Equiv.Perm.two_le_of_mem_cycleType (hσ ▸ Multiset.mem_singleton_self k)

private lemma apply_ne_self_of_cycleType_eq_singleton {k : ℕ} {σ : Equiv.Perm (Fin k)}
    (hσ : σ.cycleType = {k}) (x : Fin k) :
    σ x ≠ x := by
  have hcard : σ.support.card = k := by
    rw [← Equiv.Perm.sum_cycleType, hσ, Multiset.sum_singleton]
  have hsupp : σ.support = Finset.univ :=
    Finset.eq_univ_of_card σ.support (by simpa using hcard)
  exact Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ x)

/-- For pairwise coprime radices `m`, full-length cyclic permutations `π i`
(`(π i).cycleType = {m i}`), and any carry-free initial point `α ∈ [0, 1)`, the visit times of
`n ↦ (udPermMap m π)^[n] α` to any depth-`k` Cantor cylinder `Real.cantorCylinder m k j.val` lie
inside a single arithmetic progression of modulus `Real.cantorBaseProd m k`. -/
theorem preimage_iterate_cantorCylinder_subset_arithProg {m : ℕ → ℕ}
    (hcop : Pairwise (Nat.Coprime on m)) {π : (j : ℕ) → Equiv.Perm (Fin (m j))}
    (hπ : ∀ i, (π i).cycleType = {m i}) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hcf : IsOrbitCarryFree m π α) (k : ℕ) (j : Fin (Real.cantorBaseProd m k)) :
    ∃ r_k : Fin (Real.cantorBaseProd m k),
      (fun n : ℕ ↦ (udPermMap m π)^[n] α) ⁻¹' Real.cantorCylinder m k j.val ⊆
        Nat.arithProg (r_k.val : ℤ) (Real.cantorBaseProd m k) := by
  have hm : ∀ i, 2 ≤ m i := fun i ↦ two_le_of_cycleType_eq_singleton (hπ i)
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  obtain ⟨b, hb, _⟩ := exists_associated_digits_cantorCylinder hm k j
  let r_dig : (i : ℕ) → Fin (m i) := fun i ↦ ⟨Real.cantorDigit m α i, Real.cantorDigit_lt hm₁ α i⟩
  let s_dig : (i : ℕ) → Fin (m i) := fun i ↦ if hi : i < k then b ⟨i, hi⟩ else ⟨0, hm₁ i⟩
  obtain ⟨r_k, hr_k⟩ := setOf_simultaneous_cycle_eq_arithProg hcop hπ k r_dig s_dig
  refine ⟨r_k, fun n hn ↦ ?_⟩
  rw [← hr_k, Set.mem_ofPred_eq]
  intro i hi
  have hcyl := ((hb ((udPermMap m π)^[n] α)).mp hn).2 ⟨i, hi⟩
  have hit := (iterate_udPermMap_eq_cantorSeriesSum hm π hα hcf n).2.2 i
  rw [applyPermDigit_of_lt _ (Real.cantorDigit_lt hm₁ α i)] at hit
  exact Fin.ext (by simp only [r_dig, s_dig, hi, ↓reduceDIte, ← hcyl, hit])

/-- For pairwise coprime radices `m` and full-length cyclic permutations `π i`
(`(π i).cycleType = {m i}`), the orbit `n ↦ (udPermMap m π)^[n] α` of every carry-free point
`α ∈ [0, 1)` is Buck equidistributed modulo `1`. -/
theorem isBuckEquidistributedModOne_iterate_of_isOrbitCarryFree {m : ℕ → ℕ}
    (hcop : Pairwise (Nat.Coprime on m)) {π : (j : ℕ) → Equiv.Perm (Fin (m j))}
    (hπ : ∀ i, (π i).cycleType = {m i}) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hcf : IsOrbitCarryFree m π α) :
    Real.IsBuckEquidistributedModOne (fun n : ℕ ↦ (udPermMap m π)^[n] α) := by
  have hm : ∀ i, 2 ≤ m i := fun i ↦ two_le_of_cycleType_eq_singleton (hπ i)
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  set v : ℕ → ℝ := fun n ↦ (udPermMap m π)^[n] α
  have hv_Ico : ∀ n, v n ∈ Set.Ico (0 : ℝ) 1 :=
    fun n ↦ (iterate_udPermMap_eq_cantorSeriesSum hm π hα hcf n).2.1
  rw [isBuckEquidistributedModOne_iff_subintervals fun n ↦ Set.Ico_subset_Icc_self (hv_Ico n)]
  intro ε hε
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_inv_cantorBaseProd_atTop hm).eventually (gt_mem_nhds hε))
  set s : ℕ := Real.cantorBaseProd m k
  have hs_pos : 1 ≤ s := Real.cantorBaseProd_pos hm₁ k
  have hs_cast_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  let I : Fin s → Set ℝ := fun j ↦ Real.cantorCylinder m k j.val
  have hI_disj : Pairwise (Disjoint on I) :=
    fun _ _ hne ↦ Real.disjoint_cantorCylinder_of_ne m k (Fin.val_ne_of_ne hne)
  have hI_union : (⋃ j : Fin s, I j) = Set.Ico (0 : ℝ) 1 :=
    Real.iUnion_fin_cantorCylinder_eq_Ico hm₁ k
  have hI_vol : ∀ j : Fin s, MeasureTheory.volume.real (I j) = (1 : ℝ) / (s : ℝ) :=
    fun j ↦ Real.volume_real_cantorCylinder hm₁ k j.val
  let A : Fin s → Set ℕ := fun j ↦ v ⁻¹' I j
  have hA_disj : Pairwise (Disjoint on A) := fun _ _ hne ↦ (hI_disj hne).preimage v
  have hA_univ : (⋃ j : Fin s, A j) = Set.univ := by
    rw [← Set.preimage_iUnion, hI_union]; exact Set.eq_univ_of_forall hv_Ico
  have hA_le : ∀ j : Fin s, Nat.buckOuterDensity (A j) ≤ (1 : ℝ) / (s : ℝ) := fun j ↦ by
    obtain ⟨r_k, hr_k⟩ := preimage_iterate_cantorCylinder_subset_arithProg hcop hπ hα hcf k j
    exact (Nat.buckOuterDensity_mono hr_k).trans_eq
      (arithProg_buckMeasurable_and_density hs_pos (r_k.val : ℤ)).2
  have hsum_const : (∑ _j : Fin s, (1 : ℝ) / (s : ℝ)) = 1 := by simp [hs_cast_pos.ne']
  have hsum_le : ∑ j : Fin s, Nat.buckOuterDensity (A j) ≤ 1 :=
    (Finset.sum_le_sum fun j _ ↦ hA_le j).trans_eq hsum_const
  have hA_meas : ∀ j : Fin s, Nat.IsBuckMeasurable (A j) :=
    buckMeasurable_of_disjoint_iUnion_univ hA_disj hA_univ hsum_le
  have hsum_ge : 1 ≤ ∑ j : Fin s, Nat.buckOuterDensity (A j) := by
    have huniv : Nat.arithProg 0 1 = Set.univ :=
      Set.ext fun _ ↦ by simp [Nat.arithProg_def, Int.ModEq]
    calc (1 : ℝ) = Nat.buckOuterDensity (⋃ j : Fin s, A j) := by
          rw [hA_univ, ← huniv, Nat.buckOuterDensity_arithProg le_rfl 0]; norm_num
      _ ≤ ∑ j : Fin s, Nat.buckOuterDensity (A j) := Nat.buckOuterDensity_iUnion_le A
  have hsum_eq : ∑ j : Fin s, Nat.buckOuterDensity (A j) = ∑ _j : Fin s, (1 : ℝ) / (s : ℝ) :=
    (le_antisymm hsum_le hsum_ge).trans hsum_const.symm
  have hA_eq : ∀ j : Fin s, Nat.buckOuterDensity (A j) = (1 : ℝ) / (s : ℝ) :=
    fun j ↦ (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hA_le i).mp hsum_eq j (Finset.mem_univ j)
  exact ⟨s, I, hI_disj, fun j ↦ Real.ordConnected_cantorCylinder m k j.val, hI_union,
    fun j ↦ (hI_vol j).trans_lt (hk k le_rfl),
    fun j ↦ ⟨hA_meas j, (hA_eq j).trans (hI_vol j).symm⟩⟩

/-- For pairwise coprime radices `m`, full-length cyclic permutations `π i`
(`(π i).cycleType = {m i}`), any carry-free initial point `α ∈ [0, 1)`, and every `x ∈ [0, 1]`,
the singleton visit set `{n : ℕ | (udPermMap m π)^[n] α = x}` is Buck measurable with Buck outer
measure density `0`. -/
theorem iterate_preimage_singleton_buckMeasurable_zero_of_isOrbitCarryFree {m : ℕ → ℕ}
    (hcop : Pairwise (Nat.Coprime on m)) {π : (j : ℕ) → Equiv.Perm (Fin (m j))}
    (hπ : ∀ i, (π i).cycleType = {m i}) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hcf : IsOrbitCarryFree m π α) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Nat.IsBuckMeasurable ((fun n : ℕ ↦ (udPermMap m π)^[n] α) ⁻¹' {x}) ∧
      Nat.buckOuterDensity ((fun n : ℕ ↦ (udPermMap m π)^[n] α) ⁻¹' {x}) = 0 := by
  have hm : ∀ i, 2 ≤ m i := fun i ↦ two_le_of_cycleType_eq_singleton (hπ i)
  have hv_Icc : ∀ n, (udPermMap m π)^[n] α ∈ Set.Icc (0 : ℝ) 1 :=
    fun n ↦ Set.Ico_subset_Icc_self (iterate_udPermMap_eq_cantorSeriesSum hm π hα hcf n).2.1
  have hud := isBuckEquidistributedModOne_iterate_of_isOrbitCarryFree hcop hπ hα hcf
  obtain ⟨hmeas, hdens⟩ :=
    (Real.isBuckEquidistributedModOne_iff_preimage_of_mem_Icc hv_Icc).mp hud {x}
      Set.ordConnected_singleton (Set.singleton_subset_iff.mpr hx)
  exact ⟨hmeas, by simpa [MeasureTheory.Measure.real] using hdens⟩

/-! ### Theorem 2: Irrational orbit locus `𝕀` and coordinatewise iteration -/

/-- The irrational orbit locus `𝕀 = [0, 1] \ ⋃_{n ≥ 1} T_π^{-n}(ℚ)` of points in `[0, 1]`
whose positive iterates under `udPermMap m π` are all irrational. -/
noncomputable def irrationalOrbitSet (m : ℕ → ℕ) (π : (j : ℕ) → Equiv.Perm (Fin (m j))) :
    Set ℝ :=
  Set.Icc (0 : ℝ) 1 \
    ⋃ n : ℕ, ⋃ (_ : 1 ≤ n), ((udPermMap m π)^[n]) ⁻¹' Set.range ((↑) : ℚ → ℝ)

/-- Definitional equality for `irrationalOrbitSet`. -/
theorem irrationalOrbitSet_def (m : ℕ → ℕ) (π : (j : ℕ) → Equiv.Perm (Fin (m j))) :
    irrationalOrbitSet m π =
      Set.Icc (0 : ℝ) 1 \
        ⋃ n : ℕ, ⋃ (_ : 1 ≤ n), ((udPermMap m π)^[n]) ⁻¹' Set.range ((↑) : ℚ → ℝ) := by
  rfl

/-- Membership characterization for `irrationalOrbitSet`. -/
theorem mem_irrationalOrbitSet_iff {m : ℕ → ℕ} {π : (j : ℕ) → Equiv.Perm (Fin (m j))}
    {α : ℝ} :
    α ∈ irrationalOrbitSet m π ↔
      α ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ n : ℕ, 1 ≤ n → Irrational ((udPermMap m π)^[n] α) := by
  simp [irrationalOrbitSet, Irrational]

private lemma iterate_udPermMap_succ_eq_and_digits_of_mem_irrationalOrbitSet {m : ℕ → ℕ}
    (hm : ∀ i, 2 ≤ m i) (π : (j : ℕ) → Equiv.Perm (Fin (m j))) {α : ℝ}
    (hα : α ∈ irrationalOrbitSet m π) (k : ℕ) :
    (udPermMap m π)^[k + 1] α =
      Real.cantorSeriesSum m
        (fun j ↦ applyPermDigit m (fun i ↦ π i ^ (k + 1)) j (Real.cantorDigit m α j)) ∧
      (udPermMap m π)^[k + 1] α ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ j, Real.cantorDigit m ((udPermMap m π)^[k + 1] α) j =
        applyPermDigit m (fun i ↦ π i ^ (k + 1)) j (Real.cantorDigit m α j) := by
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  obtain ⟨_, hirr⟩ := mem_irrationalOrbitSet_iff.mp hα
  induction k with
  | zero =>
    let d : ℕ → ℕ := fun j ↦
      applyPermDigit m (fun i ↦ π i ^ 1) j (Real.cantorDigit m α j)
    have hd : ∀ j, d j < m j := fun j ↦ applyPermDigit_lt _ (Real.cantorDigit_lt hm₁ α j)
    have heq : (udPermMap m π)^[1] α = Real.cantorSeriesSum m d := by
      simp [udPermMap_def, d]
    have hirr1 : Irrational ((udPermMap m π)^[1] α) := hirr 1 le_rfl
    obtain ⟨hmem, hdig⟩ :=
      cantorDigit_eq_of_irrational_of_cantorSeriesSum_eq hm hirr1 hd heq.symm
    exact ⟨heq, hmem, hdig⟩
  | succ k ih =>
    obtain ⟨_, _, hdig_k⟩ := ih
    let d : ℕ → ℕ := fun j ↦
      applyPermDigit m (fun i ↦ π i ^ (k + 2)) j (Real.cantorDigit m α j)
    have hd : ∀ j, d j < m j := fun j ↦ applyPermDigit_lt _ (Real.cantorDigit_lt hm₁ α j)
    have hstep_dig : ∀ j,
        applyPermDigit m π j (Real.cantorDigit m ((udPermMap m π)^[k + 1] α) j) = d j :=
      fun j ↦ by
        rw [hdig_k j, applyPermDigit_mul π (fun i ↦ π i ^ (k + 1)) (Real.cantorDigit_lt hm₁ α j),
          show (fun i ↦ π i * π i ^ (k + 1)) = fun i ↦ π i ^ (k + 2) from
            funext fun i ↦ (pow_succ' (π i) (k + 1)).symm]
    have heq : (udPermMap m π)^[k + 2] α = Real.cantorSeriesSum m d := by
      rw [Function.iterate_succ_apply', udPermMap_def]
      simp_rw [hstep_dig]
    have hirr_succ : Irrational ((udPermMap m π)^[k + 2] α) := hirr (k + 2) (by omega)
    obtain ⟨hmem, hdig⟩ :=
      cantorDigit_eq_of_irrational_of_cantorSeriesSum_eq hm hirr_succ hd heq.symm
    exact ⟨heq, hmem, hdig⟩

/-- Theorem 2: For every `α ∈ irrationalOrbitSet m π` (`𝕀 = [0, 1] \ ⋃_{n ≥ 1} T_π^{-n}(ℚ)`),
the `n`-th iterate `(udPermMap m π)^[n] α` equals the coordinatewise Cantor series
`T_π^{(n)}(α)` for all `n : ℕ`. -/
theorem iterate_udPermMap_eq_cantorSeriesSum_of_mem_irrationalOrbitSet {m : ℕ → ℕ}
    (hm : ∀ i, 2 ≤ m i) (π : (j : ℕ) → Equiv.Perm (Fin (m j))) {α : ℝ}
    (hα : α ∈ irrationalOrbitSet m π) (n : ℕ) :
    (udPermMap m π)^[n] α =
      Real.cantorSeriesSum m
        (fun j ↦ applyPermDigit m (fun i ↦ π i ^ n) j (Real.cantorDigit m α j)) := by
  cases n with
  | zero =>
    have hIcc : α ∈ Set.Icc (0 : ℝ) 1 := (mem_irrationalOrbitSet_iff.mp hα).1
    have hrefl : (fun i ↦ π i ^ 0) = fun i ↦ Equiv.refl (Fin (m i)) :=
      funext fun i ↦ pow_zero (π i)
    rw [Function.iterate_zero_apply]
    simp_rw [hrefl, applyPermDigit_refl]
    exact (Real.cantorSeriesSum_cantorDigit hm hIcc).symm
  | succ k =>
    exact (iterate_udPermMap_succ_eq_and_digits_of_mem_irrationalOrbitSet hm π hα k).1

/-- Every point of `irrationalOrbitSet m π ∩ [0, 1)` is orbit carry-free (`IsOrbitCarryFree`). -/
theorem irrationalOrbitSet_inter_Ico_subset_isOrbitCarryFree {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) :
    irrationalOrbitSet m π ∩ Set.Ico (0 : ℝ) 1 ⊆ {α : ℝ | IsOrbitCarryFree m π α} := by
  intro α ⟨hα, hα_Ico⟩ n
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  cases n with
  | zero =>
    have hrefl : (fun i ↦ π i ^ 0) = fun i ↦ Equiv.refl (Fin (m i)) :=
      funext fun i ↦ pow_zero (π i)
    simp_rw [hrefl, applyPermDigit_refl]
    exact Real.frequently_cantorDigit_lt_pred hm hα_Ico
  | succ k =>
    have hirr : Irrational ((udPermMap m π)^[k + 1] α) :=
      (mem_irrationalOrbitSet_iff.mp hα).2 (k + 1) (by omega)
    have heq :=
      (iterate_udPermMap_succ_eq_and_digits_of_mem_irrationalOrbitSet hm π hα k).1
    exact cantor_expansion_frequently_lt_pred_of_irrational hm hirr
      (fun j ↦ applyPermDigit_lt _ (Real.cantorDigit_lt hm₁ α j)) heq.symm

private lemma countable_preimage_udPermMap_singleton {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) (y : ℝ) :
    ({α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ udPermMap m π α = y}).Countable := by
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  let tailFun : ℕ × ℕ → ℝ := fun ⟨N, q⟩ ↦ (q : ℝ) / (Real.cantorBaseProd m N : ℝ) +
    ∑' r : ℕ, (((π (N + r)).symm ⟨m (N + r) - 1,
      Nat.sub_lt (hm₁ (N + r)) Nat.one_pos⟩).val : ℝ) /
        (Real.cantorBaseProd m (N + r + 1) : ℝ)
  let properPoint : ℝ := Real.cantorSeriesSum m (fun j ↦
    ((π j).symm ⟨Real.cantorDigit m y j, Real.cantorDigit_lt hm₁ y j⟩).val)
  have hsub : {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ udPermMap m π α = y} ⊆
      insert 1 (insert properPoint (Set.range tailFun)) := by
    intro α ⟨hα, hy⟩
    rcases eq_or_lt_of_le hα.2 with rfl | hlt
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ?_
      have hα_Ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨hα.1, hlt⟩
      by_cases hfreq : ∃ᶠ j in Filter.atTop,
          applyPermDigit m π j (Real.cantorDigit m α j) < m j - 1
      · left
        have hdig : ∀ j, Real.cantorDigit m y j =
            applyPermDigit m π j (Real.cantorDigit m α j) := by
          have h := (Real.cantorDigit_eq_of_cantorSeriesSum_eq hm
            (fun j ↦ applyPermDigit_lt π (Real.cantorDigit_lt hm₁ α j)) hfreq).2
          rw [← udPermMap_def, hy] at h
          exact h
        have hα_dig : ∀ j, Real.cantorDigit m α j =
            ((π j).symm ⟨Real.cantorDigit m y j, Real.cantorDigit_lt hm₁ y j⟩).val := fun j ↦ by
          have hltj := Real.cantorDigit_lt hm₁ α j
          have heq : π j ⟨Real.cantorDigit m α j, hltj⟩ =
              ⟨Real.cantorDigit m y j, Real.cantorDigit_lt hm₁ y j⟩ :=
            Fin.ext ((applyPermDigit_of_lt π hltj).symm.trans (hdig j).symm)
          exact congrArg Fin.val ((Equiv.eq_symm_apply (π j)).mpr heq)
        rw [← Real.cantorSeriesSum_cantorDigit hm hα]
        exact congrArg (Real.cantorSeriesSum m) (funext hα_dig)
      · right
        rw [Filter.not_frequently, Filter.eventually_atTop] at hfreq
        obtain ⟨N, hN⟩ := hfreq
        exact ⟨⟨N, ⌊α * (Real.cantorBaseProd m N : ℝ)⌋₊⟩,
          (eq_floor_div_add_max_tail hm π hα_Ico N fun j hj ↦ Nat.le_of_not_lt (hN j hj)).symm⟩
  exact (((Set.countable_range tailFun).insert properPoint).insert 1).mono hsub

private lemma countable_preimage_iterate_udPermMap {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) (n : ℕ) {S : Set ℝ} (hS : S.Countable) :
    ({α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ (udPermMap m π)^[n] α ∈ S}).Countable := by
  induction n generalizing S with
  | zero => exact hS.mono fun α ⟨_, hαS⟩ ↦ by simpa using hαS
  | succ n ih =>
    let S' : Set ℝ := {β : ℝ | β ∈ Set.Icc (0 : ℝ) 1 ∧ (udPermMap m π)^[n] β ∈ S}
    have hS' : S'.Countable := ih hS
    have hEq : {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ (udPermMap m π)^[n + 1] α ∈ S} =
        ⋃ y ∈ S', {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ udPermMap m π α = y} := by
      ext α
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, S']
      constructor
      · rintro ⟨hα, hmem⟩
        exact ⟨udPermMap m π α, ⟨udPermMap_mem_Icc hm π α,
          by simpa [Function.iterate_succ_apply] using hmem⟩, hα, rfl⟩
      · rintro ⟨y, ⟨_, hy⟩, hα, rfl⟩
        exact ⟨hα, by simpa [Function.iterate_succ_apply] using hy⟩
    rw [hEq]
    exact hS'.biUnion fun y _ ↦ countable_preimage_udPermMap_singleton hm π y

/-- For radices `2 ≤ m i` and any permutation family `π`, the complement
`[0, 1] \ irrationalOrbitSet m π` is countable. -/
theorem countable_Icc_diff_irrationalOrbitSet {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) :
    (Set.Icc (0 : ℝ) 1 \ irrationalOrbitSet m π).Countable := by
  have hEq : Set.Icc (0 : ℝ) 1 \ irrationalOrbitSet m π =
      ⋃ n : ℕ, {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
        (udPermMap m π)^[n + 1] α ∈ Set.range ((↑) : ℚ → ℝ)} := by
    ext α
    simp only [Set.mem_sdiff, mem_irrationalOrbitSet_iff, Irrational, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    push Not
    constructor
    · rintro ⟨hα, hnot⟩
      obtain ⟨n, hn, hq⟩ := hnot hα
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact ⟨k, hα, hq⟩
    · rintro ⟨k, hα, hq⟩
      exact ⟨hα, fun _ ↦ ⟨k + 1, by omega, hq⟩⟩
  rw [hEq]
  exact Set.countable_iUnion fun n ↦
    countable_preimage_iterate_udPermMap hm π (n + 1) (Set.countable_range ((↑) : ℚ → ℝ))

/-- For radices `2 ≤ m i` and any permutation family `π`, the complement
`[0, 1] \ irrationalOrbitSet m π` has Lebesgue measure zero. -/
theorem volume_Icc_diff_irrationalOrbitSet_eq_zero {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) :
    MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ irrationalOrbitSet m π) = 0 :=
  (countable_Icc_diff_irrationalOrbitSet hm π).measure_zero MeasureTheory.volume

/-- For every radix sequence `2 ≤ m i` and permutation family `π`, the irrational orbit locus
`irrationalOrbitSet m π` is nonempty (even inside `[0, 1)`). -/
theorem exists_mem_irrationalOrbitSet {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) :
    ∃ α ∈ Set.Ico (0 : ℝ) 1, α ∈ irrationalOrbitSet m π := by
  by_contra hnot
  push Not at hnot
  have hsub : Set.Ico (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 \ irrationalOrbitSet m π :=
    fun α hα ↦ ⟨Set.Ico_subset_Icc_self hα, hnot α hα⟩
  have hzero : MeasureTheory.volume (Set.Ico (0 : ℝ) 1) = 0 :=
    measure_mono_null hsub (volume_Icc_diff_irrationalOrbitSet_eq_zero hm π)
  rw [Real.volume_Ico] at hzero
  norm_num at hzero

/-- For pairwise coprime radices `m` and full-length cyclic permutations `π i`
(`(π i).cycleType = {m i}`), the orbit `n ↦ (udPermMap m π)^[n] α` of every point
`α ∈ irrationalOrbitSet m π` is Buck equidistributed modulo `1`. -/
theorem isBuckEquidistributedModOne_iterate_of_mem_irrationalOrbitSet {m : ℕ → ℕ}
    (hcop : Pairwise (Nat.Coprime on m)) {π : (j : ℕ) → Equiv.Perm (Fin (m j))}
    (hπ : ∀ i, (π i).cycleType = {m i}) {α : ℝ} (hα : α ∈ irrationalOrbitSet m π) :
    Real.IsBuckEquidistributedModOne (fun n : ℕ ↦ (udPermMap m π)^[n] α) := by
  have hm : ∀ i, 2 ≤ m i := fun i ↦ two_le_of_cycleType_eq_singleton (hπ i)
  have h1_Ico : udPermMap m π α ∈ Set.Ico (0 : ℝ) 1 := by
    simpa using
      (iterate_udPermMap_succ_eq_and_digits_of_mem_irrationalOrbitSet hm π hα 0).2.1
  have h1_irr : udPermMap m π α ∈ irrationalOrbitSet m π := by
    refine mem_irrationalOrbitSet_iff.mpr ⟨Set.Ico_subset_Icc_self h1_Ico, fun n hn ↦ ?_⟩
    rw [← Function.iterate_succ_apply (udPermMap m π) n α]
    exact (mem_irrationalOrbitSet_iff.mp hα).2 (n + 1) (by omega)
  have h1_cf : IsOrbitCarryFree m π (udPermMap m π α) :=
    irrationalOrbitSet_inter_Ico_subset_isOrbitCarryFree hm π ⟨h1_irr, h1_Ico⟩
  have hshift : Real.IsBuckEquidistributedModOne
      (fun n : ℕ ↦ (udPermMap m π)^[n + 1] α) := by
    simpa [Function.iterate_succ_apply] using
      isBuckEquidistributedModOne_iterate_of_isOrbitCarryFree hcop hπ h1_Ico h1_cf
  exact (Real.isBuckEquidistributedModOne_shift_iff
    (fun n : ℕ ↦ (udPermMap m π)^[n] α) 1).mp hshift

/-! ### Zero-tail carry-freeness and unconditional Buck equidistribution on `[0, 1]` -/

/-- A radix-permutation system `(m, π)` is *zero-tail carry-free* if for every positive iteration
order `1 ≤ k`, infinitely many coordinates satisfy
`applyPermDigit m (fun i ↦ π i ^ k) j 0 < m j - 1`. -/
def IsZeroTailCarryFree (m : ℕ → ℕ) (π : (j : ℕ) → Equiv.Perm (Fin (m j))) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ᶠ j in Filter.atTop, applyPermDigit m (fun i ↦ π i ^ k) j 0 < m j - 1

/-- Definitional equality for `IsZeroTailCarryFree`. -/
theorem isZeroTailCarryFree_def (m : ℕ → ℕ) (π : (j : ℕ) → Equiv.Perm (Fin (m j))) :
    IsZeroTailCarryFree m π = (∀ k : ℕ, 1 ≤ k → ∃ᶠ j in Filter.atTop,
      applyPermDigit m (fun i ↦ π i ^ k) j 0 < m j - 1) := by rfl

@[simp]
theorem isZeroTailCarryFree_iff {m : ℕ → ℕ} {π : (j : ℕ) → Equiv.Perm (Fin (m j))} :
    IsZeroTailCarryFree m π ↔ ∀ k : ℕ, 1 ≤ k → ∃ᶠ j in Filter.atTop,
      applyPermDigit m (fun i ↦ π i ^ k) j 0 < m j - 1 := by rfl

private lemma eventually_lt_of_pairwise_coprime {m : ℕ → ℕ} (hcop : Pairwise (Nat.Coprime on m))
    (hm : ∀ i, 2 ≤ m i) (M : ℕ) : ∀ᶠ j in Filter.atTop, M < m j := by
  classical
  have hinj : Function.Injective m := fun i j hij ↦ by
    by_contra hne
    have h1 : m i = 1 := by simpa [hij] using (hcop hne).gcd_eq_one
    have := hm i; omega
  have hfin : {j : ℕ | m j ≤ M}.Finite := (Set.finite_Iic M).preimage hinj.injOn
  refine Filter.eventually_atTop.mpr ⟨hfin.toFinset.sup id + 1, fun j hj ↦ ?_⟩
  by_contra hle
  have hsup : j ≤ hfin.toFinset.sup id :=
    Finset.le_sup (f := id) (hfin.mem_toFinset.mpr (not_lt.mp hle))
  omega

/-- For pairwise coprime radices `2 ≤ m i`, the standard cyclic rotations `finRotate (m i)`
satisfy `IsZeroTailCarryFree`. -/
theorem isZeroTailCarryFree_finRotate {m : ℕ → ℕ} (hcop : Pairwise (Nat.Coprime on m))
    (hm : ∀ i, 2 ≤ m i) : IsZeroTailCarryFree m (fun i ↦ finRotate (m i)) := by
  intro k _; refine Filter.Eventually.frequently ?_
  filter_upwards [eventually_lt_of_pairwise_coprime hcop hm (k + 1)] with j hj
  rw [applyPermDigit_of_lt _ (by omega : 0 < m j), Fin.coe_finRotate_pow, Fin.val_mk,
    Nat.zero_add, Nat.mod_eq_of_lt (by omega : k < m j)]
  omega

private lemma udPermMap_one_mem_Ico_and_isOrbitCarryFree {m : ℕ → ℕ}
    (hcop : Pairwise (Nat.Coprime on m)) {π : (j : ℕ) → Equiv.Perm (Fin (m j))}
    (hπ : ∀ i, (π i).cycleType = {m i}) :
    udPermMap m π 1 ∈ Set.Ico (0 : ℝ) 1 ∧ IsOrbitCarryFree m π (udPermMap m π 1) := by
  have hm : ∀ i, 2 ≤ m i := fun i ↦ two_le_of_cycleType_eq_singleton (hπ i)
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  let maxFin (j : ℕ) : Fin (m j) := ⟨m j - 1, Nat.sub_lt (hm₁ j) Nat.one_pos⟩
  let d₁ : ℕ → ℕ := fun j ↦ (π j (maxFin j)).val
  have hd₁_eq : udPermMap m π 1 = Real.cantorSeriesSum m d₁ := by
    rw [udPermMap_def]; congr 1; funext j
    rw [Real.cantorDigit_one, show m j - 1 = (maxFin j).val from rfl, applyPermDigit_fin]
  have hd₁_lt_pred : ∀ j, d₁ j < m j - 1 := fun j ↦ by
    have hval_ne : d₁ j ≠ m j - 1 :=
      fun h ↦ apply_ne_self_of_cycleType_eq_singleton (hπ j) (maxFin j) (Fin.ext h)
    have hlt : d₁ j < m j := (π j (maxFin j)).isLt; omega
  obtain ⟨hmem, hdig⟩ := Real.cantorDigit_eq_of_cantorSeriesSum_eq hm
    (fun j ↦ lt_of_lt_of_le (hd₁_lt_pred j) (Nat.sub_le _ _))
    (Filter.Eventually.frequently (Filter.Eventually.of_forall hd₁_lt_pred))
  rw [← hd₁_eq] at hmem hdig
  refine ⟨hmem, fun n ↦ Filter.Eventually.frequently ?_⟩
  filter_upwards [eventually_lt_of_pairwise_coprime hcop hm (n + 1)] with j hj
  rw [hdig j, show d₁ j = (π j (maxFin j)).val from rfl, applyPermDigit_fin,
    show (π j ^ n) (π j (maxFin j)) = (π j ^ (n + 1)) (maxFin j) by
      rw [pow_succ, Equiv.Perm.mul_apply]]
  have hne : (π j ^ (n + 1)) (maxFin j) ≠ maxFin j := by
    intro heq
    obtain ⟨t, ht, _⟩ :=
      existsUnique_modEq_of_cycleType_eq_singleton (hπ j) (maxFin j) (maxFin j)
    have hmod : (n + 1) % m j = 0 := by
      simpa [Nat.ModEq] using ((ht (n + 1)).mp heq).trans ((ht 0).mp rfl).symm
    rw [Nat.mod_eq_of_lt hj] at hmod; omega
  have hval_ne : ((π j ^ (n + 1)) (maxFin j)).val ≠ m j - 1 := fun h ↦ hne (Fin.ext h)
  have hlt := ((π j ^ (n + 1)) (maxFin j)).isLt; omega

/-- Under pairwise coprime radices `m`, full-length cyclic permutations `π i`
(`(π i).cycleType = {m i}`), and `IsZeroTailCarryFree m π`, every starting point `α ∈ [0, 1]`
eventually enters `[0, 1)` on a carry-free orbit
`IsOrbitCarryFree m π ((udPermMap m π)^[n₀] α)`. -/
theorem exists_iterate_isOrbitCarryFree_of_isZeroTailCarryFree {m : ℕ → ℕ}
    (hcop : Pairwise (Nat.Coprime on m)) {π : (j : ℕ) → Equiv.Perm (Fin (m j))}
    (hπ : ∀ i, (π i).cycleType = {m i}) (hzt : IsZeroTailCarryFree m π) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ n₀ : ℕ, (udPermMap m π)^[n₀] α ∈ Set.Ico (0 : ℝ) 1 ∧
      IsOrbitCarryFree m π ((udPermMap m π)^[n₀] α) := by
  classical
  have hm : ∀ i, 2 ≤ m i := fun i ↦ two_le_of_cycleType_eq_singleton (hπ i)
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  rcases eq_or_lt_of_le hα.2 with rfl | hlt_one
  · exact ⟨1, by simpa using udPermMap_one_mem_Ico_and_isOrbitCarryFree hcop hπ⟩
  have hα_Ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨hα.1, hlt_one⟩
  by_cases hcf : IsOrbitCarryFree m π α
  · exact ⟨0, hα_Ico, hcf⟩
  have hex : ∃ n : ℕ, ¬ ∃ᶠ j in Filter.atTop,
      applyPermDigit m (fun i ↦ π i ^ n) j (Real.cantorDigit m α j) < m j - 1 :=
    not_forall.mp (isOrbitCarryFree_iff.not.mp hcf)
  let n₁ : ℕ := Nat.find hex
  have hn₁_spec : ¬ ∃ᶠ j in Filter.atTop,
      applyPermDigit m (fun i ↦ π i ^ n₁) j (Real.cantorDigit m α j) < m j - 1 :=
    Nat.find_spec hex
  have hn₁_pos : 1 ≤ n₁ := by
    by_contra h0
    have hrefl : (fun i ↦ π i ^ 0) = fun i ↦ Equiv.refl (Fin (m i)) :=
      funext fun i ↦ pow_zero (π i)
    rw [show n₁ = 0 by omega] at hn₁_spec; simp only [hrefl, applyPermDigit_refl] at hn₁_spec
    exact hn₁_spec (Real.frequently_cantorDigit_lt_pred hm hα_Ico)
  set m₀ : ℕ := n₁ - 1
  have hm₀_succ : m₀ + 1 = n₁ := Nat.sub_add_cancel hn₁_pos
  have hprev : ∀ r ≤ m₀, ∃ᶠ j in Filter.atTop,
      applyPermDigit m (fun i ↦ π i ^ r) j (Real.cantorDigit m α j) < m j - 1 :=
    fun r hr ↦ by_contra fun hnot ↦ Nat.find_min hex (by omega : r < n₁) hnot
  set β : ℝ := (udPermMap m π)^[m₀] α
  have hβ_dig : ∀ j, Real.cantorDigit m β j =
      applyPermDigit m (fun i ↦ π i ^ m₀) j (Real.cantorDigit m α j) :=
    (iterate_udPermMap_eq_of_bounded hm π hα_Ico hprev).2.2
  have hstep : ∀ j, applyPermDigit m π j (Real.cantorDigit m β j) =
      applyPermDigit m (fun i ↦ π i ^ n₁) j (Real.cantorDigit m α j) := fun j ↦ by
    rw [hβ_dig j, applyPermDigit_mul π (fun i ↦ π i ^ m₀) (Real.cantorDigit_lt hm₁ α j),
      show (fun i ↦ π i * π i ^ m₀) = fun i ↦ π i ^ n₁ from
        funext fun i ↦ (pow_succ' (π i) m₀).symm.trans (by rw [hm₀_succ])]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.not_frequently.mp hn₁_spec)
  have hmax : ∀ k : ℕ, applyPermDigit m π (N + k) (Real.cantorDigit m β (N + k)) = m (N + k) - 1 :=
    fun k ↦ by
      have hge : m (N + k) - 1 ≤ applyPermDigit m π (N + k) (Real.cantorDigit m β (N + k)) := by
        rw [hstep (N + k)]; exact not_lt.mp (hN (N + k) (Nat.le_add_right N k))
      have hlt := applyPermDigit_lt π (Real.cantorDigit_lt hm₁ β (N + k)); omega
  set γ : ℝ := (udPermMap m π)^[n₁] α
  let b : (i : Fin N) → Fin (m i) := fun i ↦
    ⟨applyPermDigit m π i.val (Real.cantorDigit m β i.val),
      applyPermDigit_lt π (Real.cantorDigit_lt hm₁ β i.val)⟩
  set q : ℕ := Real.cantorPrefixEncode m N b + 1
  have hq_le : q ≤ Real.cantorBaseProd m N :=
    Nat.succ_le_of_lt (Real.cantorPrefixEncode_lt hm₁ N b)
  have hBN_pos : (0 : ℝ) < (Real.cantorBaseProd m N : ℝ) :=
    Nat.cast_pos.mpr (Real.cantorBaseProd_pos hm₁ N)
  have hγ_rat : γ = (q : ℝ) / (Real.cantorBaseProd m N : ℝ) := by
    have hγ_eq : γ = udPermMap m π β := by
      dsimp only [γ, β]; rw [← hm₀_succ, Function.iterate_succ_apply']
    rw [hγ_eq, udPermMap_eq_sum_add_tail hm π β N, ← Fin.sum_univ_eq_sum_range,
      Real.sum_div_eq_cantorPrefixEncode_div hm₁ N b]
    simp_rw [hmax]; rw [Real.tsum_cantor_tail_max hm N, ← add_div]
    dsimp only [q]; push_cast; rfl
  rcases eq_or_lt_of_le hq_le with hq_eq | hq_lt
  · refine ⟨n₁ + 1, ?_⟩
    rw [Function.iterate_succ_apply', show (udPermMap m π)^[n₁] α = γ from rfl, hγ_rat, hq_eq,
      div_self hBN_pos.ne']
    exact udPermMap_one_mem_Ico_and_isOrbitCarryFree hcop hπ
  · have hγ_Ico : γ ∈ Set.Ico (0 : ℝ) 1 := by
      rw [hγ_rat]; exact ⟨by positivity, (div_lt_one hBN_pos).mpr (by exact_mod_cast hq_lt)⟩
    have hγ_zero_tail : ∀ j ≥ N, Real.cantorDigit m γ j = 0 := fun j hj ↦ by
      obtain ⟨t, ht⟩ := Real.cantorBaseProd_dvd_of_le m hj
      have hprod : γ * (Real.cantorBaseProd m (j + 1) : ℝ) = ((q * t * m j : ℕ) : ℝ) := by
        rw [hγ_rat, Real.cantorBaseProd_succ, ht]; push_cast; field_simp [hBN_pos.ne']
      rw [Real.cantorDigit_of_ne_one (ne_of_lt hγ_Ico.2) j, hprod, Nat.floor_natCast,
        Nat.mul_mod_left]
    refine ⟨n₁, hγ_Ico, fun k ↦ ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hrefl : (fun i ↦ π i ^ 0) = fun i ↦ Equiv.refl (Fin (m i)) :=
        funext fun i ↦ pow_zero (π i)
      simp only [hrefl, applyPermDigit_refl]
      exact Real.frequently_cantorDigit_lt_pred hm hγ_Ico
    · refine (hzt k hk_pos).mp ?_
      filter_upwards [Filter.eventually_ge_atTop N] with j hj hlt
      rwa [hγ_zero_tail j hj]

/-- For pairwise coprime radices `m`, full-length cyclic permutations `π i`
(`(π i).cycleType = {m i}`), and `IsZeroTailCarryFree m π`, the orbit
`n ↦ (udPermMap m π)^[n] α` is Buck equidistributed modulo `1` for **every** starting point
`α ∈ [0, 1]`. -/
theorem isBuckEquidistributedModOne_iterate_of_isZeroTailCarryFree {m : ℕ → ℕ}
    (hcop : Pairwise (Nat.Coprime on m)) {π : (j : ℕ) → Equiv.Perm (Fin (m j))}
    (hπ : ∀ i, (π i).cycleType = {m i}) (hzt : IsZeroTailCarryFree m π) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Real.IsBuckEquidistributedModOne (fun n : ℕ ↦ (udPermMap m π)^[n] α) := by
  obtain ⟨n₀, hn₀_mem, hn₀_cf⟩ :=
    exists_iterate_isOrbitCarryFree_of_isZeroTailCarryFree hcop hπ hzt hα
  have hshift := isBuckEquidistributedModOne_iterate_of_isOrbitCarryFree hcop hπ hn₀_mem hn₀_cf
  simp_rw [← Function.iterate_add_apply] at hshift
  exact (Real.isBuckEquidistributedModOne_shift_iff (fun n : ℕ ↦ (udPermMap m π)^[n] α) n₀).mp
    hshift

/-- Under `IsZeroTailCarryFree m π` for pairwise coprime radices `m` and full-length cyclic
permutations `π i` (`(π i).cycleType = {m i}`), for every `α ∈ [0, 1]` and `x ∈ [0, 1]` the
singleton visit set `{n : ℕ | (udPermMap m π)^[n] α = x}` is Buck measurable with Buck outer
measure density `0`. -/
theorem iterate_preimage_singleton_buckMeasurable_zero_of_isZeroTailCarryFree {m : ℕ → ℕ}
    (hcop : Pairwise (Nat.Coprime on m)) {π : (j : ℕ) → Equiv.Perm (Fin (m j))}
    (hπ : ∀ i, (π i).cycleType = {m i}) (hzt : IsZeroTailCarryFree m π) {α x : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Nat.IsBuckMeasurable ((fun n : ℕ ↦ (udPermMap m π)^[n] α) ⁻¹' {x}) ∧
      Nat.buckOuterDensity ((fun n : ℕ ↦ (udPermMap m π)^[n] α) ⁻¹' {x}) = 0 := by
  have hm : ∀ i, 2 ≤ m i := fun i ↦ two_le_of_cycleType_eq_singleton (hπ i)
  have hv_Icc : ∀ n, (udPermMap m π)^[n] α ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    rcases n with _ | n
    · exact hα
    · rw [Function.iterate_succ_apply']; exact udPermMap_mem_Icc hm π _
  have hud := isBuckEquidistributedModOne_iterate_of_isZeroTailCarryFree hcop hπ hzt hα
  obtain ⟨hmeas, hdens⟩ :=
    (Real.isBuckEquidistributedModOne_iff_preimage_of_mem_Icc hv_Icc).mp hud {x}
      Set.ordConnected_singleton (Set.singleton_subset_iff.mpr hx)
  exact ⟨hmeas, by simpa [MeasureTheory.Measure.real] using hdens⟩

/-! ### Preservation of Weyl uniform distribution modulo `1` -/

private lemma hasAsymptoticDensity_zero_of_subset {A B : Set ℕ} (hsub : A ⊆ B)
    (hB : ProbabilityTheory.HasAsymptoticDensity B 0) :
    ProbabilityTheory.HasAsymptoticDensity A 0 := by
  rw [ProbabilityTheory.hasAsymptoticDensity_iff] at hB ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (ProbabilityTheory.hasAsymptoticDensity_iff.mp ProbabilityTheory.hasAsymptoticDensity_empty) hB
    (ProbabilityTheory.natInitialDensity_mono_set (Set.empty_subset _))
    (ProbabilityTheory.natInitialDensity_mono_set hsub)

private lemma hasAsymptoticDensity_congr_zero {A B Z : Set ℕ} {d : ℝ}
    (hA : ProbabilityTheory.HasAsymptoticDensity A d)
    (hZ : ProbabilityTheory.HasAsymptoticDensity Z 0)
    (hAB : ∀ n : ℕ, n ∉ Z → (n ∈ A ↔ n ∈ B)) :
    ProbabilityTheory.HasAsymptoticDensity B d := by
  classical
  rw [ProbabilityTheory.hasAsymptoticDensity_iff] at hA hZ ⊢
  have hbound : ∀ {X Y : Set ℕ}, (∀ n, n ∉ Z → n ∈ X → n ∈ Y) → ∀ N,
      ProbabilityTheory.natInitialDensity X N ≤
        ProbabilityTheory.natInitialDensity Y N + ProbabilityTheory.natInitialDensity Z N := by
    intro X Y hXY N
    have hsub : X ⊆ Y ∪ Z := fun n hn ↦ if hnZ : n ∈ Z then Or.inr hnZ else Or.inl (hXY n hnZ hn)
    have h1 := ProbabilityTheory.natInitialDensity_mono_set hsub N
    rw [← Set.union_sdiff_self,
      ProbabilityTheory.natInitialDensity_union_disjoint disjoint_sdiff_self_right] at h1
    linarith [ProbabilityTheory.natInitialDensity_mono_set (Set.sdiff_subset (s := Z) (t := Y)) N]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hA.sub hZ)
    (by simpa using hA.add hZ) (fun N ↦ ?_) (fun N ↦ hbound (fun n hn ↦ (hAB n hn).mpr) N)
  linarith [hbound (fun n hn ↦ (hAB n hn).mp) N]

private lemma hasAsymptoticDensity_preimage_finite_eq_zero {v : ℕ → ℝ}
    (hv_ud : Real.IsEquidistributedModOne v) {E : Set ℝ} (hE : E.Finite) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | v n ∈ E} 0 := by
  classical
  have hunion : {n : ℕ | v n ∈ E} = ⋃ c ∈ hE.toFinset, {n : ℕ | v n = c} := by ext; simp
  have hdisj : (hE.toFinset : Set ℝ).PairwiseDisjoint (fun c : ℝ ↦ {n : ℕ | v n = c}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hn₁ hn₂ ↦ hne (hn₁.symm.trans hn₂)
  rw [hunion]
  simpa using ProbabilityTheory.hasAsymptoticDensity_biUnion_disjoint hE.toFinset hdisj fun c _ ↦
    hasAsymptoticDensity_zero_of_subset (fun _ hn ↦ congrArg Int.fract hn)
      (hv_ud.hasAsymptoticDensity_singleton (Int.fract c))

private lemma udPermMap_cylinder_hasAsymptoticDensity {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) {v : ℕ → ℝ}
    (hv_mem : ∀ n, v n ∈ Set.Icc (0 : ℝ) 1) (hv_ud : Real.IsEquidistributedModOne v)
    (k : ℕ) (j : Fin (Real.cantorBaseProd m k)) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | udPermMap m π (v n) ∈ Real.cantorCylinder m k j.val}
      ((1 : ℝ) / (Real.cantorBaseProd m k : ℝ)) ∧
      ProbabilityTheory.HasAsymptoticDensity {n : ℕ | udPermMap m π (v n) = 1} 0 := by
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  let E_lvl (L : ℕ) : Set ℝ := insert (1 : ℝ) {α : ℝ | α ∈ Set.Ico (0 : ℝ) 1 ∧
    ∀ r ≥ L, applyPermDigit m π r (Real.cantorDigit m α r) = m r - 1}
  have hE_fin : ∀ L : ℕ, (E_lvl L).Finite := fun L ↦ by
    let g : Fin (Real.cantorBaseProd m L) → ℝ := fun q ↦
      (q.val : ℝ) / (Real.cantorBaseProd m L : ℝ) + ∑' t : ℕ, (((π (L + t)).symm ⟨m (L + t) - 1,
        Nat.sub_lt (hm₁ (L + t)) Nat.one_pos⟩).val : ℝ) / (Real.cantorBaseProd m (L + t + 1) : ℝ)
    refine Set.Finite.insert 1 ((Set.finite_range g).subset fun α ⟨hα, hmax⟩ ↦ ?_)
    have hBL_pos : (0 : ℝ) < (Real.cantorBaseProd m L : ℝ) :=
      Nat.cast_pos.mpr (Real.cantorBaseProd_pos hm₁ L)
    have hfl_lt : ⌊α * (Real.cantorBaseProd m L : ℝ)⌋₊ < Real.cantorBaseProd m L := by
      rw [Nat.floor_lt (mul_nonneg hα.1 hBL_pos.le)]
      simpa using mul_lt_mul_of_pos_right hα.2 hBL_pos
    exact ⟨⟨⌊α * (Real.cantorBaseProd m L : ℝ)⌋₊, hfl_lt⟩,
      (eq_floor_div_add_max_tail hm π hα L fun r hr ↦ (hmax r hr).ge).symm⟩
  have hmap_cyl : ∀ (L : ℕ) (b' : (i : Fin L) → Fin (m i)) {α : ℝ}, α ∉ E_lvl L →
      α ∈ Real.cantorCylinder m L (Real.cantorPrefixEncode m L b') →
      udPermMap m π α ∈ Real.cantorCylinder m L
        (Real.cantorPrefixEncode m L (fun i ↦ π i.val (b' i))) := by
    intro L b' α hnotE hcyl
    obtain ⟨hα, hdig⟩ := (Real.mem_cantorCylinder_iff_cantorDigit hm L b' α).mp hcyl
    have hex_lt : ∃ r ≥ L, applyPermDigit m π r (Real.cantorDigit m α r) < m r - 1 := by
      by_contra hnot; push Not at hnot; refine hnotE (Or.inr ⟨hα, fun r hr ↦ ?_⟩)
      have hge := hnot r hr; have hlt := applyPermDigit_lt π (Real.cantorDigit_lt hm₁ α r); omega
    have hpref : (∑ i ∈ Finset.range L, (applyPermDigit m π i (Real.cantorDigit m α i) : ℝ) /
        (Real.cantorBaseProd m (i + 1) : ℝ)) =
        (Real.cantorPrefixEncode m L (fun i ↦ π i.val (b' i)) : ℝ) /
          (Real.cantorBaseProd m L : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range, ← Real.sum_div_eq_cantorPrefixEncode_div hm₁ L]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hdig i, applyPermDigit_fin]
    have htail_nn : 0 ≤ ∑' t : ℕ,
        (applyPermDigit m π (L + t) (Real.cantorDigit m α (L + t)) : ℝ) /
          (Real.cantorBaseProd m (L + t + 1) : ℝ) := tsum_nonneg fun _ ↦ by positivity
    have htail_lt := Real.tsum_cantor_tail_lt hm
      (fun r ↦ applyPermDigit_lt π (Real.cantorDigit_lt hm₁ α r)) hex_lt
    rw [udPermMap_eq_sum_add_tail hm π α L, hpref, Real.cantorCylinder_def]
    refine ⟨by linarith, ?_⟩
    have hadd : (((Real.cantorPrefixEncode m L (fun i ↦ π i.val (b' i)) + 1 : ℕ) : ℝ) /
        (Real.cantorBaseProd m L : ℝ)) =
        (Real.cantorPrefixEncode m L (fun i ↦ π i.val (b' i)) : ℝ) /
          (Real.cantorBaseProd m L : ℝ) + (1 : ℝ) / (Real.cantorBaseProd m L : ℝ) := by
      rw [← add_div]; push_cast; rfl
    linarith
  have hone_dens : ProbabilityTheory.HasAsymptoticDensity {n : ℕ | udPermMap m π (v n) = 1} 0 := by
    refine hasAsymptoticDensity_zero_of_subset (fun n hn ↦ ?_)
      (hasAsymptoticDensity_preimage_finite_eq_zero hv_ud (hE_fin 0))
    by_contra hnotE
    have hα_Ico : v n ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨(hv_mem n).1, lt_of_le_of_ne (hv_mem n).2 fun h1 ↦ hnotE (Or.inl h1)⟩
    have himg := hmap_cyl 0 (fun i : Fin 0 ↦ i.elim0) hnotE
      (by simpa [Real.cantorCylinder_def] using hα_Ico)
    have hn_eq : udPermMap m π (v n) = 1 := hn
    simp [Real.cantorCylinder_def, hn_eq] at himg
  refine ⟨?_, hone_dens⟩
  let c : (i : Fin k) → Fin (m i) := (Real.cantorPrefixEquiv hm₁ k).symm j
  let c' : (i : Fin k) → Fin (m i) := fun i ↦ (π i.val).symm (c i)
  let j' : Fin (Real.cantorBaseProd m k) := Real.cantorPrefixEquiv hm₁ k c'
  have hB_fract : ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | Int.fract (v n) ∈ Real.cantorCylinder m k j'.val}
      ((1 : ℝ) / (Real.cantorBaseProd m k : ℝ)) := by
    rw [← Real.volume_real_cantorCylinder hm₁ k j'.val]
    exact hv_ud.hasAsymptoticDensity_of_ordConnected
      (Real.ordConnected_cantorCylinder m k j'.val) (Real.cantorCylinder_subset_Icc hm₁ j'.isLt)
  have hB : ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | v n ∈ Real.cantorCylinder m k j'.val}
      ((1 : ℝ) / (Real.cantorBaseProd m k : ℝ)) := by
    refine hasAsymptoticDensity_congr_zero hB_fract
      (hasAsymptoticDensity_preimage_finite_eq_zero hv_ud (Set.finite_singleton (1 : ℝ)))
      fun n hn1 ↦ ?_
    have hIco : v n ∈ Set.Ico (0 : ℝ) 1 := ⟨(hv_mem n).1, lt_of_le_of_ne (hv_mem n).2 hn1⟩
    simp [Int.fract_eq_self.mpr hIco]
  refine hasAsymptoticDensity_congr_zero hB
    (hasAsymptoticDensity_preimage_finite_eq_zero hv_ud (hE_fin k)) fun n hnE ↦ ?_
  have hvn_Ico : v n ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(hv_mem n).1, lt_of_le_of_ne (hv_mem n).2 fun h1 ↦ hnE (Or.inl h1)⟩
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · have himg := hmap_cyl k c' hnE (by simpa [j'] using hmem)
    have hc_eq : (fun i : Fin k ↦ π i.val (c' i)) = c :=
      funext fun i ↦ (π i.val).apply_symm_apply _
    rwa [hc_eq, Real.cantorPrefixEncode_cantorPrefixEquiv_symm] at himg
  · obtain ⟨j'', hj''⟩ :=
      Set.mem_iUnion.mp ((Real.iUnion_fin_cantorCylinder_eq_Ico hm₁ k).symm ▸ hvn_Ico)
    let b'' := (Real.cantorPrefixEquiv hm₁ k).symm j''
    have hj''_enc : Real.cantorPrefixEncode m k b'' = j''.val :=
      Real.cantorPrefixEncode_cantorPrefixEquiv_symm hm₁ k j''
    have himg := hmap_cyl k b'' hnE (hj''_enc.symm ▸ hj'')
    have henc_eq : Real.cantorPrefixEncode m k (fun i ↦ π i.val (b'' i)) = j.val :=
      by_contra fun hne ↦ Set.disjoint_left.mp (Real.disjoint_cantorCylinder_of_ne m k hne) himg
        hmem
    have hb''_eq : b'' = c' := by
      have hπb : (fun i : Fin k ↦ π i.val (b'' i)) = c :=
        (Real.cantorPrefixEquiv hm₁ k).injective (Fin.ext (by
          dsimp only [c]; rw [Real.val_cantorPrefixEquiv_apply, Real.val_cantorPrefixEquiv_apply,
            Real.cantorPrefixEncode_cantorPrefixEquiv_symm, henc_eq]))
      funext i; exact (Equiv.eq_symm_apply (π i.val)).mpr (congrFun hπb i)
    rw [← hj''_enc, hb''_eq] at hj''; simpa [j'] using hj''

/-- For any radices `2 ≤ m i` and coordinatewise permutations `π`, the mapping `udPermMap m π`
preserves Weyl equidistribution modulo `1` on `[0, 1]`-valued sequences. -/
theorem udPermMap_preserves_equidistribution {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) {v : ℕ → ℝ}
    (hv_mem : ∀ n, v n ∈ Set.Icc (0 : ℝ) 1) (hv_ud : Real.IsEquidistributedModOne v) :
    Real.IsEquidistributedModOne (fun n ↦ udPermMap m π (v n)) := by
  classical
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  set w : ℕ → ℝ := fun n ↦ udPermMap m π (v n)
  have hw_mem : ∀ n, w n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ udPermMap_mem_Icc hm π (v n)
  have hw_one : ProbabilityTheory.HasAsymptoticDensity {n : ℕ | w n = 1} 0 :=
    (udPermMap_cylinder_hasAsymptoticDensity hm π hv_mem hv_ud 0
      ⟨0, Real.cantorBaseProd_pos hm₁ 0⟩).2
  rw [Real.isEquidistributedModOne_iff_range]; intro a b ha hab hb
  set K : Set ℝ := Set.Icc a b ∩ Set.Ico (0 : ℝ) 1
  suffices hK_dens : ProbabilityTheory.HasAsymptoticDensity {n : ℕ | w n ∈ K} (b - a) by
    have hfract_dens : ProbabilityTheory.HasAsymptoticDensity
        {n : ℕ | Int.fract (w n) ∈ Set.Icc a b} (b - a) := by
      refine hasAsymptoticDensity_congr_zero hK_dens hw_one fun n hn1 ↦ ?_
      have hw_Ico : w n ∈ Set.Ico (0 : ℝ) 1 := ⟨(hw_mem n).1, lt_of_le_of_ne (hw_mem n).2 hn1⟩
      simp only [Set.mem_ofPred_eq, K, Set.mem_inter_iff, Int.fract_eq_self.mpr hw_Ico]
      exact and_iff_left hw_Ico
    refine (ProbabilityTheory.hasAsymptoticDensity_iff.mp hfract_dens).congr fun N ↦ ?_
    rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialCount_eq_card_filter]
    congr 2
  rw [ProbabilityTheory.hasAsymptoticDensity_iff, Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_inv_cantorBaseProd_atTop hm).eventually (gt_mem_nhds (by linarith : 0 < δ / 3)))
  set s : ℕ := Real.cantorBaseProd m k
  have hlt_ε : (1 : ℝ) / (s : ℝ) < δ / 3 := hk k le_rfl
  let I : Fin s → Set ℝ := fun j ↦ Real.cantorCylinder m k j.val
  have hI_disj : Pairwise (Disjoint on I) :=
    fun _ _ hne ↦ Real.disjoint_cantorCylinder_of_ne m k (Fin.val_ne_of_ne hne)
  have hI_union : (⋃ j : Fin s, I j) = Set.Ico (0 : ℝ) 1 :=
    Real.iUnion_fin_cantorCylinder_eq_Ico hm₁ k
  let F_in : Finset (Fin s) := Finset.univ.filter fun j ↦ I j ⊆ K
  let F_out : Finset (Fin s) := Finset.univ.filter fun j ↦ (I j ∩ K).Nonempty
  have hFin_sub : F_in ⊆ F_out := fun j hj ↦ by
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Real.cantorBaseProd_pos hm₁ k)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    rw [Set.inter_eq_left.mpr (Finset.mem_filter.mp hj).2]
    refine ⟨(j.val : ℝ) / (s : ℝ), ?_⟩
    rw [show I j = Real.cantorCylinder m k j.val from rfl, Real.cantorCylinder_def]
    exact ⟨le_rfl, div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self j.val) hs_pos⟩
  set U_in : Set ℝ := ⋃ j ∈ F_in, I j; set U_out : Set ℝ := ⋃ j ∈ F_out, I j
  have hUin_K : U_in ⊆ K := Set.iUnion₂_subset fun _ hj ↦ (Finset.mem_filter.mp hj).2
  have hK_Uout : K ⊆ U_out := fun x hxK ↦ by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hI_union.symm ▸ hxK.2)
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨x, hj, hxK⟩⟩, hj⟩
  have hdens_union : ∀ T : Finset (Fin s), ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | w n ∈ ⋃ j ∈ T, I j} (∑ _j ∈ T, (1 : ℝ) / (s : ℝ)) := fun T ↦ by
    have hpre : {n : ℕ | w n ∈ ⋃ j ∈ T, I j} = ⋃ j ∈ T, {n : ℕ | w n ∈ I j} := by ext; simp
    rw [hpre]; exact ProbabilityTheory.hasAsymptoticDensity_biUnion_disjoint T
      (fun _ _ _ _ hne ↦ (hI_disj hne).preimage w)
      fun j _ ↦ (udPermMap_cylinder_hasAsymptoticDensity hm π hv_mem hv_ud k j).1
  have hvol_union : ∀ T : Finset (Fin s),
      MeasureTheory.volume.real (⋃ j ∈ T, I j) = ∑ _j ∈ T, (1 : ℝ) / (s : ℝ) := fun T ↦ by
    rw [MeasureTheory.measureReal_biUnion_finset (fun _ _ _ _ hne ↦ hI_disj hne)
      (fun j _ ↦ Real.measurableSet_cantorCylinder m k j.val)
      (fun j _ ↦ MeasureTheory.measure_ne_top_of_subset
        (Real.cantorCylinder_subset_Icc hm₁ j.isLt)
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))]
    exact Finset.sum_congr rfl fun j _ ↦ Real.volume_real_cantorCylinder hm₁ k j.val
  set d_in : ℝ := ∑ _j ∈ F_in, (1 : ℝ) / (s : ℝ)
  set d_out : ℝ := ∑ _j ∈ F_out, (1 : ℝ) / (s : ℝ)
  have hd_in_le : d_in ≤ b - a := by
    dsimp only [d_in]; rw [← hvol_union F_in, ← Real.volume_real_Icc_of_le hab.le]
    exact MeasureTheory.measureReal_mono (hUin_K.trans Set.inter_subset_left)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hd_out_ge : b - a ≤ d_out := by
    have hIoo_K : Set.Ioo a b ⊆ K := fun x hx ↦
      ⟨Set.Ioo_subset_Icc_self hx, ha.trans hx.1.le, hx.2.trans_le hb⟩
    dsimp only [d_out]; rw [← hvol_union F_out, ← Real.volume_real_Ioo_of_le hab.le]
    exact MeasureTheory.measureReal_mono (hIoo_K.trans hK_Uout)
      (MeasureTheory.measure_ne_top_of_subset
        (Set.iUnion₂_subset fun j _ ↦ Real.cantorCylinder_subset_Icc hm₁ j.isLt)
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hcard1 (z : ℝ) : (Finset.univ.filter fun j : Fin s ↦ z ∈ I j).card ≤ 1 :=
    Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ by_contra fun hne ↦
      Set.disjoint_left.mp (hI_disj hne) (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2
  have hsdiff_sub : F_out \ F_in ⊆ (Finset.univ.filter fun j : Fin s ↦ a ∈ I j) ∪
      Finset.univ.filter fun j : Fin s ↦ b ∈ I j := fun j hj ↦ by
    obtain ⟨hj_out, hj_in⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨_, x, hxI, hxK⟩ := Finset.mem_filter.mp hj_out
    obtain ⟨y, hyI, hyK⟩ := Set.not_subset.mp fun hsub_j ↦
      hj_in (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsub_j⟩)
    have hy_Ico := Real.cantorCylinder_subset_Ico hm₁ j.isLt hyI
    have hy_out : y ≤ a ∨ b ≤ y := by by_contra! h; exact hyK ⟨⟨h.1.le, h.2.le⟩, hy_Ico⟩
    have hord := Real.ordConnected_cantorCylinder m k j.val
    exact Finset.mem_union.mpr (hy_out.imp
      (fun hya ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hord.out hyI hxI ⟨hya, hxK.1.1⟩⟩)
      (fun hby ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hord.out hxI hyI ⟨hxK.1.2, hby⟩⟩))
  have hcard_le : (F_out \ F_in).card ≤ 2 := by
    have := (Finset.card_le_card hsdiff_sub).trans (Finset.card_union_le _ _)
    have := hcard1 a; have := hcard1 b; omega
  have hdiff_lt : d_out - d_in < 2 * (δ / 3) := by
    rw [show d_out - d_in = ∑ _j ∈ F_out \ F_in, (1 : ℝ) / (s : ℝ) from
      (Finset.sum_sdiff_eq_sub hFin_sub).symm, Finset.sum_const, nsmul_eq_mul]
    have hc : ((F_out \ F_in).card : ℝ) ≤ 2 := by exact_mod_cast hcard_le
    have hs_nn : 0 ≤ (1 : ℝ) / (s : ℝ) := by positivity
    nlinarith
  have hin_ev := (ProbabilityTheory.hasAsymptoticDensity_iff.mp (hdens_union F_in)).eventually
    (Ioo_mem_nhds (by linarith : d_in - δ / 3 < d_in) (by linarith : d_in < d_in + δ / 3))
  have hout_ev := (ProbabilityTheory.hasAsymptoticDensity_iff.mp (hdens_union F_out)).eventually
    (Ioo_mem_nhds (by linarith : d_out - δ / 3 < d_out) (by linarith : d_out < d_out + δ / 3))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hin_ev.and hout_ev)
  refine ⟨N₀, fun N hN ↦ ?_⟩; obtain ⟨hin_N, hout_N⟩ := hN₀ N hN
  have hmono_in : ProbabilityTheory.natInitialDensity {n : ℕ | w n ∈ U_in} N ≤
      ProbabilityTheory.natInitialDensity {n : ℕ | w n ∈ K} N :=
    ProbabilityTheory.natInitialDensity_mono_set (fun _ hn ↦ hUin_K hn) N
  have hmono_out : ProbabilityTheory.natInitialDensity {n : ℕ | w n ∈ K} N ≤
      ProbabilityTheory.natInitialDensity {n : ℕ | w n ∈ U_out} N :=
    ProbabilityTheory.natInitialDensity_mono_set (fun _ hn ↦ hK_Uout hn) N
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hin_N.1], by linarith [hout_N.2]⟩

/-! ### Concrete intended-domain instantiation on odd prime radices -/

/-- Concrete intended-domain instantiation on the odd prime radices
`m i = Nat.nth Nat.Prime (i + 1)` (`3, 5, 7, 11, ...`) and standard cyclic rotations
`finRotate (Nat.nth Nat.Prime (i + 1))` (each having `cycleType = {m i}`): for every `α ∈ [0, 1]`,
the orbit `n ↦ (udPermMap ...)^[n] α` is unconditionally Buck equidistributed modulo `1`. -/
theorem isBuckEquidistributedModOne_iterate_nth_prime_finRotate {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Real.IsBuckEquidistributedModOne
      (fun n : ℕ ↦
        (udPermMap (fun i ↦ Nat.nth Nat.Prime (i + 1))
          (fun i ↦ finRotate (Nat.nth Nat.Prime (i + 1))))^[n] α) := by
  let m : ℕ → ℕ := fun i ↦ Nat.nth Nat.Prime (i + 1)
  have hm : ∀ i, 2 ≤ m i := fun i ↦ (Nat.prime_nth_prime (i + 1)).two_le
  have hcop : Pairwise (Nat.Coprime on m) := fun i j hij ↦ by
    rw [Function.onFun,
      Nat.coprime_primes (Nat.prime_nth_prime (i + 1)) (Nat.prime_nth_prime (j + 1))]
    intro heq
    have hidx : i + 1 = j + 1 := by
      simpa [Nat.primeCounting'_nth_eq] using congrArg Nat.primeCounting' heq
    exact hij (Nat.succ.inj hidx)
  exact isBuckEquidistributedModOne_iterate_of_isZeroTailCarryFree hcop
    (fun i ↦ cycleType_finRotate_of_le (hm i))
    (isZeroTailCarryFree_finRotate hcop hm) hα

end Papers.arxiv_2603_18121
