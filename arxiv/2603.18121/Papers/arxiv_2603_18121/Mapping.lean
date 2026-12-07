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

public import PaperLib.NumberTheory.Equidistribution.BuckDensity
public import PaperLib.NumberTheory.Equidistribution.CantorSeries
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Cycle.Type

import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq

/-!
# Cantor Digit-Permutation Mappings and Simultaneous Cycle Congruences

This module formalizes Section 1 and the foundational mapping, irrational unicity,
cylinder-oscillation, perturbation, and cyclic-permutation congruence machinery of Section 2 of
Milan Paštéka, *On one type of ud-preserving mapping* (`arXiv:2603.18121v3`). Given a sequence of
radices $m : \mathbb{N} \to \mathbb{N}$ with $2 \le m_i$ and a coordinatewise family of
permutations $\pi_j \in \mathrm{Perm}(\mathrm{Fin}(m_j))$, the mapping
$T_{\boldsymbol{\pi}} : [0, 1] \to [0, 1]$ (`udPermMap`) applies $\pi_j$ to each canonical Cantor
digit $b_j(\alpha)$ and re-evaluates the mixed-radix Cantor series.

## Main declarations

- Section 1 Buck measure density criteria: `arithProg_buckMeasurable_and_density`,
  `buckMeasurable_of_disjoint_iUnion_univ`, `isBuckEquidistributedModOne_iff_subintervals`.
- Cantor expansion, irrational condition `(c)` unicity, and digit-permutation mapping:
  `cantor_expansion_exists_unique`, `cantor_expansion_frequently_lt_pred_of_irrational`,
  `cantorDigit_eq_of_irrational_of_cantorSeriesSum_eq`, `applyPermDigit`, `udPermMap`,
  `udPermMap_mem_Icc`, `udPermMap_refl`, `udPermMap_eq_sum_add_tail`.
- Symbolic Cantor cylinders, oscillation, and continuity off Cantor rationals:
  `exists_associated_digits_cantorCylinder`, `abs_udPermMap_sub_le_of_mem_cantorCylinder`,
  `continuousAt_udPermMap_of_frequently_pos`.
- Single-digit Cantor perturbations: `perturbCantorDigit`, `perturbCantorDigit_mem_Ico`,
  `cantorDigit_perturbCantorDigit_same`, `cantorDigit_perturbCantorDigit_of_ne`,
  `sub_perturbCantorDigit`, `udPermMap_sub_perturbCantorDigit`.
- Full-length cyclic permutations and Chinese remainder congruences: `Equiv.Perm.cycleType`,
  `existsUnique_modEq_of_cycleType_eq_singleton`, `simultaneous_cycle_congruence`,
  `setOf_simultaneous_cycle_eq_arithProg`, `infinite_simultaneous_cycle_buckMeasurable_zero`.

## Source correspondence

Corresponds to `Buckudtiterationsnew.tex` (`arXiv:2603.18121v3`):
- Section 1, Eq. (1) (L136–139): `arithProg_buckMeasurable_and_density`.
- Section 2, Eq. (2) and condition (c) (L153–160):
  `cantor_expansion_exists_unique`.
- Section 2, Point 1 (L168–170):
  `cantor_expansion_frequently_lt_pred_of_irrational`,
  `cantorDigit_eq_of_irrational_of_cantorSeriesSum_eq`.
- Section 2, definition of $T_{\boldsymbol{\pi}}$ (L172–183): `applyPermDigit`, `udPermMap`,
  `udPermMap_mem_Icc`, `udPermMap_refl`, `udPermMap_eq_sum_add_tail`.
- Section 2, Point 2 repaired (L185–186): `abs_udPermMap_sub_le_of_mem_cantorCylinder`,
  `continuousAt_udPermMap_of_frequently_pos`.
- Section 2, Point 3 (L200–206): `buckMeasurable_of_disjoint_iUnion_univ`.
- Section 2, Point 4 (L209–216): `isBuckEquidistributedModOne_iff_subintervals`.
- Section 2, Point 5 (L222–225): `exists_associated_digits_cantorCylinder`.
- Section 2, Eq. (5) (L248–250): `Equiv.Perm.cycleType`,
  `existsUnique_modEq_of_cycleType_eq_singleton`.
- Section 2, Point 7 (L252–257): `simultaneous_cycle_congruence`.
- Section 2, Eq. (6) (L259–263): `setOf_simultaneous_cycle_eq_arithProg`.
- Section 2, Point 8 (L265–270): `infinite_simultaneous_cycle_buckMeasurable_zero`.

## Formalization Notes

In `Buckudtiterationsnew.tex` (`arXiv:2603.18121v3`), Point 2 (L185–186) deduces from the
definition of $T_{\boldsymbol{\pi}}$ that $T_{\boldsymbol{\pi}}$ is uniformly continuous on
$[0, 1]$ with respect to the Euclidean topology. While $T_{\boldsymbol{\pi}}$ has uniform
oscillation at most $1 / B_n$ on every depth-$n$ cylinder $I_j^{(n)}$
(`abs_udPermMap_sub_le_of_mem_cantorCylinder`) and is continuous at every $\alpha \in [0, 1)$
having infinitely many nonzero Cantor digits (`continuousAt_udPermMap_of_frequently_pos`), adjacent
cylinders meet at Cantor-rational points $k / B_n \in (0, 1)$ where Euclidean jumps occur under
full-length cyclic permutations (formalized in `Papers/arxiv_2603_18121/ErrataCounterexamples.lean`
and documented in `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2603_18121

open Filter Function MeasureTheory Set PaperLib
open scoped Topology

/-! ### Section 1: Buck measure density criteria -/

/-- Every infinite arithmetic progression `Nat.arithProg r m` of positive modulus `1 ≤ m` is Buck
measurable with Buck outer measure density `1 / m`. -/
theorem arithProg_buckMeasurable_and_density {m : ℕ} (hm : 1 ≤ m) (r : ℤ) :
    Nat.IsBuckMeasurable (Nat.arithProg r m) ∧
      Nat.buckOuterDensity (Nat.arithProg r m) = 1 / (m : ℝ) :=
  ⟨Nat.isBuckMeasurable_arithProg hm r, Nat.buckOuterDensity_arithProg hm r⟩

/-- If `s` pairwise-disjoint subsets `A : Fin s → Set ℕ` cover `Set.univ` and the sum of their Buck
outer measure densities is at most `1`, then each `A i` is Buck measurable. -/
theorem buckMeasurable_of_disjoint_iUnion_univ {s : ℕ} {A : Fin s → Set ℕ}
    (hdisj : Pairwise (Disjoint on A)) (huniv : (⋃ i, A i) = Set.univ)
    (hsum : ∑ i, Nat.buckOuterDensity (A i) ≤ 1) :
    ∀ i, Nat.IsBuckMeasurable (A i) := fun i ↦
  (Nat.isBuckMeasurable_of_disjoint_biUnion_univ Finset.univ (hdisj.pairwiseDisjoint _)
    (by simpa using huniv) hsum).1 i (Finset.mem_univ i)

/-- Subinterval partition criterion for Buck equidistribution modulo `1` of a `[0, 1]`-valued
sequence: `v` is Buck equidistributed modulo `1` if and only if for every `ε > 0`, `[0, 1)` admits a
finite partition into pairwise-disjoint order-connected intervals of length `< ε` whose preimages
under `v` are Buck measurable with Buck outer measure density equal to their Lebesgue measure. -/
theorem isBuckEquidistributedModOne_iff_subintervals {v : ℕ → ℝ}
    (hv : ∀ n, v n ∈ Set.Icc (0 : ℝ) 1) :
    Real.IsBuckEquidistributedModOne v ↔
      ∀ ε : ℝ, 0 < ε → ∃ (s : ℕ) (I : Fin s → Set ℝ),
        Pairwise (Disjoint on I) ∧ (∀ j, (I j).OrdConnected) ∧
        (⋃ j, I j) = Set.Ico (0 : ℝ) 1 ∧
        (∀ j, MeasureTheory.volume.real (I j) < ε) ∧
        ∀ j, Nat.IsBuckMeasurable (v ⁻¹' I j) ∧
          Nat.buckOuterDensity (v ⁻¹' I j) = MeasureTheory.volume.real (I j) :=
  Real.isBuckEquidistributedModOne_iff_partition hv

/-! ### Section 2: Cantor expansions and the digit-permutation mapping `udPermMap` -/

/-- Every `α ∈ [0, 1)` admits a unique proper Cantor digit sequence `d : ℕ → ℕ` satisfying
`d j < m j` for all `j`, `d j < m j - 1` for infinitely many `j`, and
`Real.cantorSeriesSum m d = α`. -/
theorem cantor_expansion_exists_unique {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ∃! d : ℕ → ℕ, (∀ j, d j < m j) ∧ (∃ᶠ j in Filter.atTop, d j < m j - 1) ∧
      Real.cantorSeriesSum m d = α := by
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  refine ⟨Real.cantorDigit m α, ⟨Real.cantorDigit_lt hm₁ α,
    Real.frequently_cantorDigit_lt_pred hm hα,
    Real.cantorSeriesSum_cantorDigit hm ⟨hα.1, hα.2.le⟩⟩, ?_⟩
  rintro d ⟨hd, hfreq, hsum⟩
  have hdig := (Real.cantorDigit_eq_of_cantorSeriesSum_eq hm hd hfreq).2
  rw [hsum] at hdig
  exact funext fun j ↦ (hdig j).symm

/-- For any irrational `α` and any Cantor series expansion `d` of `α` with `d j < m j` for all
`j`, the expansion `d` satisfies condition `(c)` (`d j < m j - 1` infinitely often). -/
theorem cantor_expansion_frequently_lt_pred_of_irrational {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    {α : ℝ} (hα : Irrational α) {d : ℕ → ℕ} (hd : ∀ j, d j < m j)
    (hsum : Real.cantorSeriesSum m d = α) :
    ∃ᶠ j in Filter.atTop, d j < m j - 1 := by
  by_contra hnot
  rw [Filter.not_frequently, Filter.eventually_atTop] at hnot
  obtain ⟨N, hN⟩ := hnot
  have htail :
      (∑' k : ℕ, (d (N + k) : ℝ) / (Real.cantorBaseProd m (N + k + 1) : ℝ)) =
        (1 : ℝ) / (Real.cantorBaseProd m N : ℝ) := by
    rw [← Real.tsum_cantor_tail_max hm N]
    refine tsum_congr fun k ↦ ?_
    have hk : d (N + k) = m (N + k) - 1 := by
      have h1 := hd (N + k)
      have h2 := hN (N + k) (Nat.le_add_right N k)
      omega
    rw [hk]
  have hα_rat : α = ((∑ j ∈ Finset.range N,
      (d j : ℚ) / (Real.cantorBaseProd m (j + 1) : ℚ) +
      1 / (Real.cantorBaseProd m N : ℚ) : ℚ) : ℝ) := by
    rw [← hsum, Real.cantorSeriesSum_eq_sum_add_tail hm hd N, htail]
    push_cast
    rfl
  exact hα ⟨_, hα_rat.symm⟩

/-- For an irrational `α`, any Cantor series expansion `d` of `α` with `d j < m j` places
`α ∈ [0, 1)` and agrees coordinatewise with `Real.cantorDigit m α`. -/
theorem cantorDigit_eq_of_irrational_of_cantorSeriesSum_eq {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    {α : ℝ} (hα : Irrational α) {d : ℕ → ℕ} (hd : ∀ j, d j < m j)
    (hsum : Real.cantorSeriesSum m d = α) :
    α ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ j, Real.cantorDigit m α j = d j := by
  have hfreq := cantor_expansion_frequently_lt_pred_of_irrational hm hα hd hsum
  simpa [hsum] using Real.cantorDigit_eq_of_cantorSeriesSum_eq hm hd hfreq

/-- Applies the `j`-th coordinate permutation `π j : Equiv.Perm (Fin (m j))` to a natural-number
digit `d`, returning `d` unchanged outside `{0, ..., m j - 1}`. -/
def applyPermDigit (m : ℕ → ℕ) (π : (j : ℕ) → Equiv.Perm (Fin (m j))) (j d : ℕ) : ℕ :=
  if hd : d < m j then (π j ⟨d, hd⟩).val else d

/-- Definitional unfolding of `applyPermDigit`. -/
theorem applyPermDigit_def (m : ℕ → ℕ) (π : (j : ℕ) → Equiv.Perm (Fin (m j))) (j d : ℕ) :
    applyPermDigit m π j d = if hd : d < m j then (π j ⟨d, hd⟩).val else d := by
  rfl

/-- On valid digits `d < m j`, `applyPermDigit` evaluates `(π j ⟨d, hd⟩).val`. -/
theorem applyPermDigit_of_lt {m : ℕ → ℕ} (π : (j : ℕ) → Equiv.Perm (Fin (m j))) {j d : ℕ}
    (hd : d < m j) :
    applyPermDigit m π j d = (π j ⟨d, hd⟩).val := by
  simp [applyPermDigit, hd]

@[simp]
theorem applyPermDigit_fin (m : ℕ → ℕ) (π : (j : ℕ) → Equiv.Perm (Fin (m j))) (j : ℕ)
    (x : Fin (m j)) :
    applyPermDigit m π j x.val = (π j x).val := by
  simp [applyPermDigit, x.isLt]

/-- Permuting a valid digit `d < m j` yields a valid digit `< m j`. -/
theorem applyPermDigit_lt {m : ℕ → ℕ} (π : (j : ℕ) → Equiv.Perm (Fin (m j))) {j d : ℕ}
    (hd : d < m j) :
    applyPermDigit m π j d < m j := by
  rw [applyPermDigit_of_lt π hd]
  exact (π j ⟨d, hd⟩).isLt

@[simp]
theorem applyPermDigit_refl (m : ℕ → ℕ) (j d : ℕ) :
    applyPermDigit m (fun i ↦ Equiv.refl (Fin (m i))) j d = d := by
  simp [applyPermDigit]

/-- Composing `applyPermDigit` on valid digits corresponds to coordinatewise group multiplication in
`Equiv.Perm (Fin (m i))`. -/
theorem applyPermDigit_mul {m : ℕ → ℕ} (π₁ π₂ : (j : ℕ) → Equiv.Perm (Fin (m j))) {j d : ℕ}
    (hd : d < m j) :
    applyPermDigit m π₁ j (applyPermDigit m π₂ j d) =
      applyPermDigit m (fun i ↦ π₁ i * π₂ i) j d := by
  rw [applyPermDigit_of_lt π₂ hd, applyPermDigit_fin, applyPermDigit_of_lt _ hd,
    Equiv.Perm.mul_apply]

/-- The Cantor digit-permutation mapping $T_{\boldsymbol{\pi}} : \mathbb{R} \to \mathbb{R}$, sending
$\alpha$ to $\sum_{j=0}^{\infty} \pi_j(b_j(\alpha)) / B_{j+1}(m)$. -/
noncomputable def udPermMap (m : ℕ → ℕ) (π : (j : ℕ) → Equiv.Perm (Fin (m j))) (α : ℝ) : ℝ :=
  Real.cantorSeriesSum m (fun j ↦ applyPermDigit m π j (Real.cantorDigit m α j))

/-- Definitional unfolding of `udPermMap`. -/
theorem udPermMap_def (m : ℕ → ℕ) (π : (j : ℕ) → Equiv.Perm (Fin (m j))) (α : ℝ) :
    udPermMap m π α =
      Real.cantorSeriesSum m (fun j ↦ applyPermDigit m π j (Real.cantorDigit m α j)) := by
  rfl

/-- Nonnegativity of `udPermMap`. -/
theorem udPermMap_nonneg (m : ℕ → ℕ) (π : (j : ℕ) → Equiv.Perm (Fin (m j))) (α : ℝ) :
    0 ≤ udPermMap m π α :=
  Real.cantorSeriesSum_nonneg m _

/-- Upper bound `udPermMap m π α ≤ 1` when `2 ≤ m i` for all `i`. -/
theorem udPermMap_le_one {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) (α : ℝ) :
    udPermMap m π α ≤ 1 := by
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  exact Real.cantorSeriesSum_le_one hm fun j ↦ applyPermDigit_lt π (Real.cantorDigit_lt hm₁ α j)

/-- For radices `2 ≤ m i`, `udPermMap m π` maps every real number into `[0, 1]`. -/
theorem udPermMap_mem_Icc {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) (α : ℝ) :
    udPermMap m π α ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨udPermMap_nonneg m π α, udPermMap_le_one hm π α⟩

/-- Under identity permutations at every coordinate, `udPermMap` is the identity on `[0, 1]`. -/
theorem udPermMap_refl {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    udPermMap m (fun i ↦ Equiv.refl (Fin (m i))) α = α := by
  rw [udPermMap_def]
  simp only [applyPermDigit_refl]
  exact Real.cantorSeriesSum_cantorDigit hm hα

/-- Decomposition of `udPermMap m π α` into its `n`-term prefix sum and infinite tail. -/
theorem udPermMap_eq_sum_add_tail {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) (α : ℝ) (n : ℕ) :
    udPermMap m π α =
      (∑ j ∈ Finset.range n,
        (applyPermDigit m π j (Real.cantorDigit m α j) : ℝ) /
          (Real.cantorBaseProd m (j + 1) : ℝ)) +
        ∑' k : ℕ,
          (applyPermDigit m π (n + k) (Real.cantorDigit m α (n + k)) : ℝ) /
            (Real.cantorBaseProd m (n + k + 1) : ℝ) := by
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  exact Real.cantorSeriesSum_eq_sum_add_tail hm
    (fun j ↦ applyPermDigit_lt π (Real.cantorDigit_lt hm₁ α j)) n

/-! ### Cylinders, oscillation, and continuity at Cantor-irrational points -/

/-- Each cylinder interval `Real.cantorCylinder m n j.val` (`j : Fin (Real.cantorBaseProd m n)`) has
a unique associated digit tuple `b : (i : Fin n) → Fin (m i)` characterizing membership in the
cylinder by the first `n` canonical Cantor digits. -/
theorem exists_associated_digits_cantorCylinder {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (n : ℕ)
    (j : Fin (Real.cantorBaseProd m n)) :
    ∃! b : (i : Fin n) → Fin (m i),
      ∀ α : ℝ, α ∈ Real.cantorCylinder m n j.val ↔
        α ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ i : Fin n, Real.cantorDigit m α i.val = (b i).val := by
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  let b₀ : (i : Fin n) → Fin (m i) := (Real.cantorPrefixEquiv hm₁ n).symm j
  have hb₀ : ∀ α : ℝ, α ∈ Real.cantorCylinder m n j.val ↔
      α ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ i : Fin n, Real.cantorDigit m α i.val = (b₀ i).val := by
    intro α
    simpa [b₀, Real.cantorPrefixEncode_cantorPrefixEquiv_symm hm₁ n j] using
      Real.mem_cantorCylinder_iff_cantorDigit hm n b₀ α
  refine ⟨b₀, hb₀, fun b' hb' ↦ ?_⟩
  have hBn : (0 : ℝ) < (Real.cantorBaseProd m n : ℝ) :=
    Nat.cast_pos.mpr (Real.cantorBaseProd_pos hm₁ n)
  let α₀ : ℝ := (j.val : ℝ) / (Real.cantorBaseProd m n : ℝ)
  have hα₀ : α₀ ∈ Real.cantorCylinder m n j.val := by
    rw [Real.cantorCylinder_def]
    refine ⟨le_rfl, div_lt_div_of_pos_right ?_ hBn⟩
    exact_mod_cast Nat.lt_succ_self j.val
  have h₁ := ((hb₀ α₀).mp hα₀).2
  have h₂ := ((hb' α₀).mp hα₀).2
  funext i
  exact Fin.ext ((h₂ i).symm.trans (h₁ i))

/-- Uniform oscillation bound on depth-`n` Cantor cylinders: for any `j < Real.cantorBaseProd m n`
and `α, β ∈ Real.cantorCylinder m n j`, the values `udPermMap m π α` and `udPermMap m π β` differ by
at most `1 / Real.cantorBaseProd m n`. -/
theorem abs_udPermMap_sub_le_of_mem_cantorCylinder {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) {n j : ℕ} (hj : j < Real.cantorBaseProd m n)
    {α β : ℝ} (hα : α ∈ Real.cantorCylinder m n j) (hβ : β ∈ Real.cantorCylinder m n j) :
    |udPermMap m π α - udPermMap m π β| ≤ (1 : ℝ) / (Real.cantorBaseProd m n : ℝ) := by
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  obtain ⟨b, hb, _⟩ := exists_associated_digits_cantorCylinder hm n ⟨j, hj⟩
  have hα_dig := ((hb α).mp hα).2
  have hβ_dig := ((hb β).mp hβ).2
  have hpref :
      (∑ i ∈ Finset.range n,
        (applyPermDigit m π i (Real.cantorDigit m α i) : ℝ) /
          (Real.cantorBaseProd m (i + 1) : ℝ)) =
      ∑ i ∈ Finset.range n,
        (applyPermDigit m π i (Real.cantorDigit m β i) : ℝ) /
          (Real.cantorBaseProd m (i + 1) : ℝ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    rw [hα_dig ⟨i, hi_lt⟩, hβ_dig ⟨i, hi_lt⟩]
  rw [udPermMap_eq_sum_add_tail hm π α n, udPermMap_eq_sum_add_tail hm π β n, hpref,
    add_sub_add_left_eq_sub]
  have htail_α_nn : 0 ≤ ∑' k : ℕ,
      (applyPermDigit m π (n + k) (Real.cantorDigit m α (n + k)) : ℝ) /
        (Real.cantorBaseProd m (n + k + 1) : ℝ) := tsum_nonneg fun _ ↦ by positivity
  have htail_β_nn : 0 ≤ ∑' k : ℕ,
      (applyPermDigit m π (n + k) (Real.cantorDigit m β (n + k)) : ℝ) /
        (Real.cantorBaseProd m (n + k + 1) : ℝ) := tsum_nonneg fun _ ↦ by positivity
  have htail_α_le := Real.tsum_cantor_tail_le hm
    (fun r ↦ applyPermDigit_lt π (Real.cantorDigit_lt hm₁ α r)) n
  have htail_β_le := Real.tsum_cantor_tail_le hm
    (fun r ↦ applyPermDigit_lt π (Real.cantorDigit_lt hm₁ β r)) n
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- At every `α ∈ [0, 1)` with infinitely many positive canonical Cantor digits, `udPermMap m π` is
continuous in the Euclidean topology. -/
theorem continuousAt_udPermMap_of_frequently_pos {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hpos : ∃ᶠ j in Filter.atTop, 0 < Real.cantorDigit m α j) :
    ContinuousAt (udPermMap m π) α := by
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_inv_cantorBaseProd_atTop hm).eventually (gt_mem_nhds hε))
  have hlt_ε : (1 : ℝ) / (Real.cantorBaseProd m n : ℝ) < ε := hn n le_rfl
  have hBn : (0 : ℝ) < (Real.cantorBaseProd m n : ℝ) :=
    Nat.cast_pos.mpr (Real.cantorBaseProd_pos hm₁ n)
  let j : ℕ := ⌊α * (Real.cantorBaseProd m n : ℝ)⌋₊
  have hj : j < Real.cantorBaseProd m n := by
    rw [Nat.floor_lt (mul_nonneg hα.1 hBn.le)]
    simpa using mul_lt_mul_of_pos_right hα.2 hBn
  have hhi : α < ((j + 1 : ℕ) : ℝ) / (Real.cantorBaseProd m n : ℝ) := by
    rw [lt_div_iff₀ hBn]
    push_cast
    exact Nat.lt_floor_add_one _
  have hα_cyl : α ∈ Real.cantorCylinder m n j := by
    rw [Real.cantorCylinder_def]
    exact ⟨(div_le_iff₀ hBn).mpr (Nat.floor_le (mul_nonneg hα.1 hBn.le)), hhi⟩
  have hlo : (j : ℝ) / (Real.cantorBaseProd m n : ℝ) < α := by
    obtain ⟨r, hrn, hr_pos⟩ := (Filter.frequently_atTop.mp hpos) n
    have hdecomp := Real.cantorSeriesSum_eq_sum_add_tail hm (Real.cantorDigit_lt hm₁ α) n
    rw [Real.cantorSeriesSum_cantorDigit hm ⟨hα.1, hα.2.le⟩,
      Real.sum_cantorDigit_div_eq_floor_div hm₁ hα n] at hdecomp
    have hsum_tail : Summable (fun k : ℕ ↦
        (Real.cantorDigit m α (n + k) : ℝ) / (Real.cantorBaseProd m (n + k + 1) : ℝ)) :=
      (Real.summable_cantorSeries hm (Real.cantorDigit_lt hm₁ α)).comp_injective
        (add_right_injective n)
    have hterm_pos : 0 < (Real.cantorDigit m α (n + (r - n)) : ℝ) /
        (Real.cantorBaseProd m (n + (r - n) + 1) : ℝ) := by
      rw [Nat.add_sub_cancel' hrn]
      exact div_pos (Nat.cast_pos.mpr hr_pos)
        (Nat.cast_pos.mpr (Real.cantorBaseProd_pos hm₁ (r + 1)))
    have hle_tsum : (Real.cantorDigit m α (n + (r - n)) : ℝ) /
        (Real.cantorBaseProd m (n + (r - n) + 1) : ℝ) ≤
        ∑' k : ℕ, (Real.cantorDigit m α (n + k) : ℝ) / (Real.cantorBaseProd m (n + k + 1) : ℝ) :=
      hsum_tail.le_tsum (r - n) fun _ _ ↦ by positivity
    linarith
  filter_upwards [Ioo_mem_nhds hlo hhi] with β hβ
  have hβ_cyl : β ∈ Real.cantorCylinder m n j := by
    rw [Real.cantorCylinder_def]
    exact Set.Ioo_subset_Ico_self hβ
  rw [Real.dist_eq]
  exact (abs_udPermMap_sub_le_of_mem_cantorCylinder hm π hj hβ_cyl hα_cyl).trans_lt hlt_ε

/-! ### Single-digit Cantor perturbation API -/

private lemma cantorSeriesSum_sub_of_eq_off {m d₁ d₂ : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (hd₁ : ∀ j, d₁ j < m j) (hd₂ : ∀ j, d₂ j < m j) (s : ℕ)
    (heq : ∀ j, j ≠ s → d₁ j = d₂ j) :
    Real.cantorSeriesSum m d₁ - Real.cantorSeriesSum m d₂ =
      ((d₁ s : ℝ) - (d₂ s : ℝ)) / (Real.cantorBaseProd m (s + 1) : ℝ) := by
  rw [Real.cantorSeriesSum_eq_sum_add_tail hm hd₁ (s + 1),
    Real.cantorSeriesSum_eq_sum_add_tail hm hd₂ (s + 1)]
  have htail :
      (∑' k : ℕ, (d₁ (s + 1 + k) : ℝ) / (Real.cantorBaseProd m (s + 1 + k + 1) : ℝ)) =
        ∑' k : ℕ, (d₂ (s + 1 + k) : ℝ) / (Real.cantorBaseProd m (s + 1 + k + 1) : ℝ) := by
    refine tsum_congr fun k ↦ ?_
    rw [heq (s + 1 + k) (by omega)]
  have hpref :
      (∑ j ∈ Finset.range s, (d₁ j : ℝ) / (Real.cantorBaseProd m (j + 1) : ℝ)) =
        ∑ j ∈ Finset.range s, (d₂ j : ℝ) / (Real.cantorBaseProd m (j + 1) : ℝ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [heq j (ne_of_lt (Finset.mem_range.mp hj))]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, htail, hpref]
  ring

/-- Perturbs `α` at Cantor coordinate `s` by replacing `Real.cantorDigit m α s` with `ℓ.val`. -/
noncomputable def perturbCantorDigit (m : ℕ → ℕ) (α : ℝ) (s : ℕ) (ℓ : Fin (m s)) : ℝ :=
  α + ((ℓ.val : ℝ) - (Real.cantorDigit m α s : ℝ)) / (Real.cantorBaseProd m (s + 1) : ℝ)

/-- Definitional unfolding of `perturbCantorDigit`. -/
theorem perturbCantorDigit_def (m : ℕ → ℕ) (α : ℝ) (s : ℕ) (ℓ : Fin (m s)) :
    perturbCantorDigit m α s ℓ =
      α + ((ℓ.val : ℝ) - (Real.cantorDigit m α s : ℝ)) / (Real.cantorBaseProd m (s + 1) : ℝ) := by
  rfl

private lemma perturbCantorDigit_eq_cantorSeriesSum {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (s : ℕ) (ℓ : Fin (m s)) :
    perturbCantorDigit m α s ℓ =
      Real.cantorSeriesSum m
        (fun j ↦ if j = s then ℓ.val else Real.cantorDigit m α j) ∧
      perturbCantorDigit m α s ℓ ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ k : ℕ, Real.cantorDigit m (perturbCantorDigit m α s ℓ) k =
        if k = s then ℓ.val else Real.cantorDigit m α k := by
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  let d' : ℕ → ℕ := fun j ↦ if j = s then ℓ.val else Real.cantorDigit m α j
  have hd' : ∀ j, d' j < m j := fun j ↦ by
    dsimp only [d']
    split_ifs with hjs
    · exact hjs ▸ ℓ.isLt
    · exact Real.cantorDigit_lt hm₁ α j
  have hfreq' : ∃ᶠ j in Filter.atTop, d' j < m j - 1 := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨j, hj, hlt⟩ := (Filter.frequently_atTop.mp
      (Real.frequently_cantorDigit_lt_pred hm hα)) (max N (s + 1))
    refine ⟨j, le_trans (le_max_left _ _) hj, ?_⟩
    have hne : j ≠ s := by
      have : s + 1 ≤ j := le_trans (le_max_right _ _) hj
      omega
    simpa [d', hne] using hlt
  have hsub := cantorSeriesSum_sub_of_eq_off hm hd' (Real.cantorDigit_lt hm₁ α) s
    (fun j hj ↦ by simp [d', hj])
  rw [Real.cantorSeriesSum_cantorDigit hm ⟨hα.1, hα.2.le⟩] at hsub
  have heq_sum : perturbCantorDigit m α s ℓ = Real.cantorSeriesSum m d' := by
    rw [perturbCantorDigit_def]
    have hd's : d' s = ℓ.val := by simp [d']
    rw [hd's] at hsub
    linarith
  obtain ⟨hmem, hdig⟩ := Real.cantorDigit_eq_of_cantorSeriesSum_eq hm hd' hfreq'
  rw [← heq_sum] at hmem hdig
  exact ⟨heq_sum, hmem, hdig⟩

/-- Perturbing a single Cantor digit of `α ∈ [0, 1)` produces a point in `[0, 1)`. -/
theorem perturbCantorDigit_mem_Ico {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (s : ℕ) (ℓ : Fin (m s)) :
    perturbCantorDigit m α s ℓ ∈ Set.Ico (0 : ℝ) 1 :=
  (perturbCantorDigit_eq_cantorSeriesSum hm hα s ℓ).2.1

/-- The `s`-th canonical Cantor digit of `perturbCantorDigit m α s ℓ` equals `ℓ.val`. -/
theorem cantorDigit_perturbCantorDigit_same {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (s : ℕ) (ℓ : Fin (m s)) :
    Real.cantorDigit m (perturbCantorDigit m α s ℓ) s = ℓ.val := by
  simpa using (perturbCantorDigit_eq_cantorSeriesSum hm hα s ℓ).2.2 s

/-- At any coordinate `k ≠ s`, `perturbCantorDigit m α s ℓ` preserves `Real.cantorDigit m α k`. -/
theorem cantorDigit_perturbCantorDigit_of_ne {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (s : ℕ) (ℓ : Fin (m s)) {k : ℕ} (hk : k ≠ s) :
    Real.cantorDigit m (perturbCantorDigit m α s ℓ) k = Real.cantorDigit m α k := by
  simpa [hk] using (perturbCantorDigit_eq_cantorSeriesSum hm hα s ℓ).2.2 k

/-- Difference `α - perturbCantorDigit m α s ℓ` in terms of the `s`-th digit increment. -/
theorem sub_perturbCantorDigit {m : ℕ → ℕ} (α : ℝ) (s : ℕ) (ℓ : Fin (m s)) :
    α - perturbCantorDigit m α s ℓ =
      ((Real.cantorDigit m α s : ℝ) - (ℓ.val : ℝ)) / (Real.cantorBaseProd m (s + 1) : ℝ) := by
  rw [perturbCantorDigit_def]
  ring

/-- Difference of `udPermMap m π` between `α ∈ [0, 1)` and its single-digit perturbation
`perturbCantorDigit m α s ℓ`. -/
theorem udPermMap_sub_perturbCantorDigit {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (s : ℕ) (ℓ : Fin (m s)) :
    udPermMap m π α - udPermMap m π (perturbCantorDigit m α s ℓ) =
      ((applyPermDigit m π s (Real.cantorDigit m α s) : ℝ) - ((π s ℓ).val : ℝ)) /
        (Real.cantorBaseProd m (s + 1) : ℝ) := by
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  rw [udPermMap_def, udPermMap_def,
    cantorSeriesSum_sub_of_eq_off hm
      (fun j ↦ applyPermDigit_lt π (Real.cantorDigit_lt hm₁ α j))
      (fun j ↦ applyPermDigit_lt π (Real.cantorDigit_lt hm₁ (perturbCantorDigit m α s ℓ) j)) s
      (fun j hj ↦ by rw [cantorDigit_perturbCantorDigit_of_ne hm hα s ℓ hj]),
    cantorDigit_perturbCantorDigit_same hm hα s ℓ, applyPermDigit_fin]

/-! ### Full-length cyclic permutations and CRT congruences -/

private lemma two_le_of_cycleType_eq_singleton {k : ℕ} {σ : Equiv.Perm (Fin k)}
    (hσ : σ.cycleType = {k}) :
    2 ≤ k :=
  Equiv.Perm.two_le_of_mem_cycleType (hσ ▸ Multiset.mem_singleton_self k)

private lemma isCycle_of_cycleType_eq_singleton {k : ℕ} {σ : Equiv.Perm (Fin k)}
    (hσ : σ.cycleType = {k}) :
    σ.IsCycle :=
  Equiv.Perm.card_cycleType_eq_one.mp (by rw [hσ, Multiset.card_singleton])

private lemma orderOf_of_cycleType_eq_singleton {k : ℕ} {σ : Equiv.Perm (Fin k)}
    (hσ : σ.cycleType = {k}) :
    orderOf σ = k := by
  rw [← Equiv.Perm.lcm_cycleType, hσ, Multiset.lcm_singleton, normalize_eq]

private lemma apply_ne_self_of_cycleType_eq_singleton {k : ℕ} {σ : Equiv.Perm (Fin k)}
    (hσ : σ.cycleType = {k}) (x : Fin k) :
    σ x ≠ x := by
  have hcard : σ.support.card = k := by
    rw [← Equiv.Perm.sum_cycleType, hσ, Multiset.sum_singleton]
  have hsupp : σ.support = Finset.univ :=
    Finset.eq_univ_of_card σ.support (by simpa using hcard)
  exact Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ x)

private lemma sameCycle_of_cycleType_eq_singleton {k : ℕ} {σ : Equiv.Perm (Fin k)}
    (hσ : σ.cycleType = {k}) (x y : Fin k) :
    σ.SameCycle x y :=
  (isCycle_of_cycleType_eq_singleton hσ).sameCycle
    (apply_ne_self_of_cycleType_eq_singleton hσ x)
    (apply_ne_self_of_cycleType_eq_singleton hσ y)

/-- For a full-length cyclic permutation `σ` on `Fin k` (`σ.cycleType = {k}`) and elements
`r, s : Fin k`, there exists a unique residue `t : Fin k` such that
`(σ ^ n) r = s ↔ n ≡ t.val [MOD k]` for all `n : ℕ`. -/
theorem existsUnique_modEq_of_cycleType_eq_singleton {k : ℕ} {σ : Equiv.Perm (Fin k)}
    (hσ : σ.cycleType = {k}) (r s : Fin k) :
    ∃! t : Fin k, ∀ n : ℕ, (σ ^ n) r = s ↔ n ≡ t.val [MOD k] := by
  have hcyc : σ.IsCycle := isCycle_of_cycleType_eq_singleton hσ
  have hord : orderOf σ = k := orderOf_of_cycleType_eq_singleton hσ
  have hne : σ r ≠ r := apply_ne_self_of_cycleType_eq_singleton hσ r
  obtain ⟨i, hi_lt, hi_eq⟩ := (sameCycle_of_cycleType_eq_singleton hσ r s).exists_pow_eq'
  rw [hord] at hi_lt
  let t₀ : Fin k := ⟨i, hi_lt⟩
  have ht₀ : ∀ n : ℕ, (σ ^ n) r = s ↔ n ≡ t₀.val [MOD k] := by
    intro n
    rw [← hi_eq]
    have hpow : (σ ^ n) r = (σ ^ t₀.val) r ↔ σ ^ n = σ ^ t₀.val :=
      ⟨fun h ↦ hcyc.pow_eq_pow_iff.mpr ⟨r, hne, h⟩, fun h ↦ DFunLike.congr_fun h r⟩
    rw [hpow, pow_eq_pow_iff_modEq, hord]
  refine ⟨t₀, ht₀, fun t' ht' ↦ ?_⟩
  have hmod : t₀.val ≡ t'.val [MOD k] := (ht' t₀.val).mp hi_eq
  rw [Nat.ModEq, Nat.mod_eq_of_lt t₀.isLt, Nat.mod_eq_of_lt t'.isLt] at hmod
  exact Fin.ext hmod.symm

/-- Chinese remainder theorem for simultaneous full-length cyclic permutations on pairwise coprime
moduli: for every depth `j` and target digits `r, s : (i : ℕ) → Fin (m i)`, there exists a unique
residue `k_j : Fin (Real.cantorBaseProd m j)` characterizing simultaneous hits across all `i < j`
modulo `Real.cantorBaseProd m j`. -/
theorem simultaneous_cycle_congruence {m : ℕ → ℕ} (hcop : Pairwise (Nat.Coprime on m))
    {π : (i : ℕ) → Equiv.Perm (Fin (m i))} (hπ : ∀ i, (π i).cycleType = {m i})
    (j : ℕ) (r s : (i : ℕ) → Fin (m i)) :
    ∃! k_j : Fin (Real.cantorBaseProd m j),
      ∀ n : ℕ, (∀ i < j, (π i ^ n) (r i) = s i) ↔ n ≡ k_j.val [MOD Real.cantorBaseProd m j] := by
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (two_le_of_cycleType_eq_singleton (hπ i))
  suffices hex : ∃ k_j : Fin (Real.cantorBaseProd m j),
      ∀ n : ℕ, (∀ i < j, (π i ^ n) (r i) = s i) ↔ n ≡ k_j.val [MOD Real.cantorBaseProd m j] by
    obtain ⟨k_j, hk_j⟩ := hex
    refine ⟨k_j, hk_j, fun k' hk' ↦ ?_⟩
    have hself : ∀ i < j, (π i ^ k_j.val) (r i) = s i := (hk_j k_j.val).mpr Nat.ModEq.rfl
    have hmod : k_j.val ≡ k'.val [MOD Real.cantorBaseProd m j] := (hk' k_j.val).mp hself
    rw [Nat.ModEq, Nat.mod_eq_of_lt k_j.isLt, Nat.mod_eq_of_lt k'.isLt] at hmod
    exact Fin.ext hmod.symm
  induction j with
  | zero =>
    refine ⟨⟨0, by simp⟩, fun n ↦ ?_⟩
    simp [Nat.modEq_one]
  | succ j ih =>
    obtain ⟨k_j, hk_j⟩ := ih
    obtain ⟨t_j, ht_j, _⟩ := existsUnique_modEq_of_cycleType_eq_singleton (hπ j) (r j) (s j)
    have hco : (Real.cantorBaseProd m j).Coprime (m j) := by
      rw [Real.cantorBaseProd_def, Nat.coprime_prod_left_iff]
      exact fun i hi ↦ hcop (ne_of_lt (Finset.mem_range.mp hi))
    let c := Nat.chineseRemainder hco k_j.val t_j.val
    have hc_lt : c.val < Real.cantorBaseProd m (j + 1) := by
      rw [Real.cantorBaseProd_succ]
      exact Nat.chineseRemainder_lt_mul hco k_j.val t_j.val
        (Nat.pos_iff_ne_zero.mp (Real.cantorBaseProd_pos hm₁ j))
        (Nat.pos_iff_ne_zero.mp (hm₁ j))
    refine ⟨⟨c.val, hc_lt⟩, fun n ↦ ?_⟩
    have hsplit : (∀ i < j + 1, (π i ^ n) (r i) = s i) ↔
        (∀ i < j, (π i ^ n) (r i) = s i) ∧ (π j ^ n) (r j) = s j :=
      ⟨fun h ↦ ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h j (Nat.lt_succ_self j)⟩,
        fun ⟨h₁, h₂⟩ i hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (h₁ i) (fun heq ↦ heq ▸ h₂)⟩
    dsimp only
    rw [hsplit, hk_j n, ht_j n, Real.cantorBaseProd_succ]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ Nat.chineseRemainder_modEq_unique hco h₁ h₂,
      fun h ↦ ⟨(h.of_mul_right (m j)).trans c.property.1,
        (h.of_mul_left (Real.cantorBaseProd m j)).trans c.property.2⟩⟩

/-- Arithmetic-progression form of `simultaneous_cycle_congruence`: the set of exponents `n : ℕ`
simultaneously sending `r i` to `s i` under `π i ^ n` for all `i < j` is a single infinite
arithmetic progression of modulus `Real.cantorBaseProd m j`. -/
theorem setOf_simultaneous_cycle_eq_arithProg {m : ℕ → ℕ} (hcop : Pairwise (Nat.Coprime on m))
    {π : (i : ℕ) → Equiv.Perm (Fin (m i))} (hπ : ∀ i, (π i).cycleType = {m i})
    (j : ℕ) (r s : (i : ℕ) → Fin (m i)) :
    ∃ r_j : Fin (Real.cantorBaseProd m j),
      {n : ℕ | ∀ i < j, (π i ^ n) (r i) = s i} =
        Nat.arithProg (r_j.val : ℤ) (Real.cantorBaseProd m j) := by
  obtain ⟨k_j, hk_j, _⟩ := simultaneous_cycle_congruence hcop hπ j r s
  refine ⟨k_j, Set.ext fun n ↦ ?_⟩
  rw [Set.mem_ofPred_eq, Nat.mem_arithProg_nat_iff, hk_j n]

/-- For an infinite sequence of pairwise coprime moduli `m` and full-length cyclic permutations
`π i` on `Fin (m i)`, the set of exponents `n : ℕ` satisfying `(π i ^ n) (r i) = s i` for all
`i : ℕ` is Buck measurable with Buck outer measure density `0`. -/
theorem infinite_simultaneous_cycle_buckMeasurable_zero {m : ℕ → ℕ}
    (hcop : Pairwise (Nat.Coprime on m)) {π : (i : ℕ) → Equiv.Perm (Fin (m i))}
    (hπ : ∀ i, (π i).cycleType = {m i}) (r s : (i : ℕ) → Fin (m i)) :
    Nat.IsBuckMeasurable {n : ℕ | ∀ i : ℕ, (π i ^ n) (r i) = s i} ∧
      Nat.buckOuterDensity {n : ℕ | ∀ i : ℕ, (π i ^ n) (r i) = s i} = 0 := by
  have hm : ∀ i, 2 ≤ m i := fun i ↦ two_le_of_cycleType_eq_singleton (hπ i)
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  set A : Set ℕ := {n : ℕ | ∀ i : ℕ, (π i ^ n) (r i) = s i}
  have hle : ∀ j : ℕ, Nat.buckOuterDensity A ≤ (1 : ℝ) / (Real.cantorBaseProd m j : ℝ) := by
    intro j
    obtain ⟨r_j, hr_j⟩ := setOf_simultaneous_cycle_eq_arithProg hcop hπ j r s
    have hsub : A ⊆ Nat.arithProg (r_j.val : ℤ) (Real.cantorBaseProd m j) := by
      rw [← hr_j]
      exact fun n hn i _ ↦ hn i
    exact (Nat.buckOuterDensity_mono hsub).trans_eq
      (Nat.buckOuterDensity_arithProg (Real.cantorBaseProd_pos hm₁ j) (r_j.val : ℤ))
  have hd : Nat.buckOuterDensity A = 0 :=
    le_antisymm
      (le_of_tendsto_of_tendsto' tendsto_const_nhds (Real.tendsto_inv_cantorBaseProd_atTop hm) hle)
      (Nat.buckOuterDensity_nonneg A)
  exact ⟨Nat.isBuckMeasurable_of_buckOuterDensity_eq_zero hd, hd⟩

end Papers.arxiv_2603_18121
