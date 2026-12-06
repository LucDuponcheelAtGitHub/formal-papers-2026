module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anjelin Mariya Johnson and S. N. Fathima,
"On Congruences modulo powers of 3 for Simultaneously l-Regular and t-Distinct Partitions in
k-Colors", arXiv:2607.11499v3, https://arxiv.org/abs/2607.11499.
Original paper copyright (c) 2026 Anjelin Mariya Johnson and S. N. Fathima, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Expand

import PaperLib.NumberTheory.QSeries.RamanujanTheta
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Simultaneously Regular and Distinct Colored Partitions

Combinatorial foundations and formal power series generating functions for Section 1 of Anjelin
Mariya Johnson and S. N. Fathima, *On Congruences modulo powers of 3 for Simultaneously
$l$-Regular and $t$-Distinct Partitions in $k$-Colors* (`arXiv:2607.11499v3`,
https://arxiv.org/abs/2607.11499). All declarations live in `namespace Papers.arxiv_2607_11499`.

1. **Formal Euler products (`eulerProd`)**: $E_r(X) = \prod_{n=1}^{\infty} (1 - X^{nr})$ in
   $R\llbracket X \rrbracket$ for $r \ge 1$, defined over any commutative ring $R$ as the
   $r$-dilation of Euler's pentagonal series, together with unit, ring-homomorphism, dilation,
   infinite-product (`PowerSeries.WithPiTopology`), and `Ring.inverse` / field-inverse APIs.
2. **Simultaneously $l$-regular and $t$-distinct partitions (`IsRegularDistinct`,
   `regularDistinct`, `rdCount`, `rdSeries`)**: single-color enumerative theory, the benchmark
   evaluation $RD^{3,3}(5) = 3$, and Keith's generating function
   $\sum_{n=0}^{\infty} RD^{l,t}(n) X^n = \frac{E_l E_t}{E_1 E_{lt}}$ in denominator-cleared,
   `Ring.inverse`, and field-inverse forms.
3. **$k$-colored simultaneously $l$-regular and $t$-distinct partitions
   (`IsRegularDistinctColored`, `rdColored`, `rdColoredSeries`)**: defined directly on
   `Combinatorics.ColoredPartition`, bijective color-splitting Cauchy convolution, the $k = 1$
   bridge to `rdCount`, the benchmark evaluation $RD_3^{3,3}(2) = 9$, and the $k$-colored
   generating function identity
   $\sum_{n=0}^{\infty} RD_k^{l,t}(n) X^n = \left(\frac{E_l E_t}{E_1 E_{lt}}\right)^k$.

## Main declarations

- **Euler products**: `eulerProd`, `eulerProd_def`, `eulerProd_one`, `constantCoeff_eulerProd`,
  `isUnit_eulerProd`, `eulerProd_ne_zero`, `map_eulerProd`, `expand_eulerProd`,
  `eulerProd_eq_tprod`, `eulerProd_mul_ringInverse`, `ringInverse_mul_eulerProd`,
  `ringInverse_eulerProd_eq_inv`.
- **Single-color $(l, t)$-regular-distinct partitions**: `IsRegularDistinct`,
  `isRegularDistinct_def`, `isRegularDistinct_iff`, `instDecidablePredIsRegularDistinct`,
  `regularDistinct`, `regularDistinct_def`, `mem_regularDistinct_iff`, `regularDistinct_eq_inter`,
  `rdCount`, `rdCount_def`, `rdCount_zero`, `rdCount_three_three_five`, `rdSeries`, `rdSeries_def`,
  `coeff_rdSeries`, `constantCoeff_rdSeries`, `map_rdSeries`, `rdSeries_mul_eulerProd`,
  `rdSeries_eq`, `rdSeries_eq_mul_inv`.
- **$k$-colored $(l, t)$-regular-distinct partitions**: `IsRegularDistinctColored`,
  `isRegularDistinctColored_def`, `isRegularDistinctColored_iff`,
  `instDecidablePredIsRegularDistinctColored`, `rdColored`, `rdColored_def`,
  `card_subtype_isRegularDistinct`, `rdColored_zero_right`, `rdColored_zero_colors`,
  `isRegularDistinct_coloredPartitionConstOneEquiv_iff`, `rdColored_one`, `rdColored_succ`,
  `rdColored_three_three_three_two`, `rdColoredSeries`, `rdColoredSeries_def`,
  `coeff_rdColoredSeries`, `constantCoeff_rdColoredSeries`, `map_rdColoredSeries`,
  `rdColoredSeries_eq_pow`, `rdColoredSeries_mul_eulerProd_pow`, `rdColoredSeries_eq`,
  `rdColoredSeries_eq_mul_inv`.

## Source correspondence

Source file: `Huffing-s_regular_t_distinct_in_3_colors.tex`
(`arXiv:2607.11499v3`, Section 1, lines 144–179):
- Lines 152–155 ($q$-Pochhammer Euler product $E_r := \prod_{n=1}^{\infty} (1 - q^{nr})$ for
  $r \ge 1$): `eulerProd`, `eulerProd_eq_tprod`.
- Lines 145–150 (simultaneously $l$-regular and $t$-distinct partitions $RD^{l,t}(n)$ and Keith's
  generating function $\sum_{n=0}^{\infty} RD^{l,t}(n) q^n = \frac{E_l E_t}{E_1 E_{lt}}$):
  `IsRegularDistinct`, `regularDistinct`, `rdCount`, `rdSeries`, `rdSeries_mul_eulerProd`,
  `rdSeries_eq`, `rdSeries_eq_mul_inv`.
- Lines 156–159 (example $RD^{3,3}(5) = 3$, corresponding to $(5), (4, 1), (2, 2, 1)$):
  `rdCount_three_three_five`.
- Lines 169–173 ($k$-colored $(l, t)$-regular-distinct partitions $RD_k^{l,t}(n)$ and Eq. (1.1),
  $\sum_{n=0}^{\infty} RD_k^{l,t}(n) q^n = (\frac{E_l E_t}{E_1 E_{lt}})^k$):
  `IsRegularDistinctColored`, `rdColored`, `rdColoredSeries`, `rdColoredSeries_eq_pow`,
  `rdColoredSeries_eq`, `rdColoredSeries_eq_mul_inv`.
- Lines 175–178 (example $RD_3^{3,3}(2) = 9$): `rdColored_three_three_three_two`.
-/

public section

namespace Papers.arxiv_2607_11499

open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Formal Euler Product Series $E_r(X)$ -/

section EulerProd

open PowerSeries

/-- The formal Euler product $E_r(X) = \prod_{n=1}^{\infty} (1 - X^{nr})$ in
$R\llbracket X \rrbracket$ for $r \ge 1$, defined over any commutative ring $R$ by expanding
Euler's pentagonal series `pentagonalSeries R` along $X \mapsto X^r$. -/
noncomputable def eulerProd (R : Type*) [CommRing R] (r : ℕ) (hr : 1 ≤ r := by decide) : R⟦X⟧ :=
  expand r (by omega) (pentagonalSeries R)

/-- Definitional unfolding of `eulerProd` in terms of `PowerSeries.expand` and
`PowerSeries.pentagonalSeries`. -/
theorem eulerProd_def (R : Type*) [CommRing R] (r : ℕ) (hr : 1 ≤ r) :
    eulerProd R r hr = expand r (Nat.one_le_iff_ne_zero.mp hr) (pentagonalSeries R) := by
  rfl

@[simp, grind =]
theorem eulerProd_one (R : Type*) [CommRing R] : eulerProd R 1 = pentagonalSeries R := by
  simp [eulerProd]

@[simp, grind =]
theorem constantCoeff_eulerProd (R : Type*) [CommRing R] (r : ℕ) (hr : 1 ≤ r) :
    constantCoeff (eulerProd R r hr) = 1 := by
  rw [eulerProd_def, constantCoeff_expand, constantCoeff_pentagonalSeries]

/-- For every $r \ge 1$, the Euler product `eulerProd R r hr` is a unit in
$R\llbracket X \rrbracket$. -/
theorem isUnit_eulerProd (R : Type*) [CommRing R] (r : ℕ) (hr : 1 ≤ r) :
    IsUnit (eulerProd R r hr) :=
  isUnit_expand_pentagonalSeries R (Nat.one_le_iff_ne_zero.mp hr)

/-- Over any nontrivial commutative ring $R$, the Euler product `eulerProd R r hr` is nonzero. -/
theorem eulerProd_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (r : ℕ) (hr : 1 ≤ r) :
    eulerProd R r hr ≠ 0 :=
  (isUnit_eulerProd R r hr).ne_zero

private theorem map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n
  rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal,
      Int.coe_negOnePow, Int.coe_negOnePow, map_pow, map_neg, map_one]
  · rw [coeff_pentagonalSeries_eq_zero R hn, coeff_pentagonalSeries_eq_zero S hn, map_zero]

/-- Applying `PowerSeries.map φ` along a ring homomorphism $\varphi : R \to+* S$ preserves
`eulerProd`. -/
theorem map_eulerProd {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (r : ℕ)
    (hr : 1 ≤ r) :
    map φ (eulerProd R r hr) = eulerProd S r hr := by
  rw [eulerProd_def, eulerProd_def, map_expand, map_pentagonalSeries]

/-- Expanding `eulerProd R r hr` by $m \ge 1$ yields `eulerProd R (m * r)`. -/
theorem expand_eulerProd (R : Type*) [CommRing R] {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    expand m (by omega) (eulerProd R r hr) = eulerProd R (m * r) (Nat.mul_pos hm hr) := by
  rw [eulerProd_def, eulerProd_def, ← expand_mul m (by omega) r (by omega)]

/-- Infinite product representation $E_r(X) = \prod_{n=0}^{\infty} (1 - X^{(n+1)r})$ in
`PowerSeries.WithPiTopology` over any Hausdorff topological commutative ring $R$. -/
theorem eulerProd_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (r : ℕ) (hr : 1 ≤ r) :
    eulerProd R r hr = ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ ((n + 1) * r)) := by
  rw [eulerProd_def, expand_pentagonalSeries_eq_tprod (Nat.one_le_iff_ne_zero.mp hr)]
  congr 1
  funext n
  rw [mul_comm]

/-- Right inverse cancellation `eulerProd R r hr * Ring.inverse (eulerProd R r hr) = 1`. -/
theorem eulerProd_mul_ringInverse (R : Type*) [CommRing R] (r : ℕ) (hr : 1 ≤ r) :
    eulerProd R r hr * Ring.inverse (eulerProd R r hr) = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_eulerProd R r hr)

/-- Left inverse cancellation `Ring.inverse (eulerProd R r hr) * eulerProd R r hr = 1`. -/
theorem ringInverse_mul_eulerProd (R : Type*) [CommRing R] (r : ℕ) (hr : 1 ≤ r) :
    Ring.inverse (eulerProd R r hr) * eulerProd R r hr = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_eulerProd R r hr)

/-- Over a field $K$, `Ring.inverse (eulerProd K r hr)` coincides with `(eulerProd K r hr)⁻¹`. -/
theorem ringInverse_eulerProd_eq_inv (K : Type*) [Field K] (r : ℕ) (hr : 1 ≤ r) :
    Ring.inverse (eulerProd K r hr) = (eulerProd K r hr)⁻¹ := by
  have hc : constantCoeff (eulerProd K r hr) ≠ 0 := by simp
  apply (isUnit_eulerProd K r hr).mul_left_cancel
  rw [eulerProd_mul_ringInverse, PowerSeries.mul_inv_cancel _ hc]

end EulerProd

/-! ### 2. Single-Color Simultaneously $l$-Regular and $t$-Distinct Partitions -/

section SingleColor

open Nat.Partition

/-- A partition `p : Nat.Partition n` is simultaneously `l`-regular and `t`-distinct if none of
its parts is divisible by `l` and every part appears strictly fewer than `t` times. -/
def IsRegularDistinct (l t : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  (∀ m ∈ p.parts, ¬ l ∣ m) ∧ ∀ m ∈ p.parts, p.parts.count m < t

/-- Definitional unfolding of `IsRegularDistinct`. -/
theorem isRegularDistinct_def (l t : ℕ) {n : ℕ} (p : Nat.Partition n) :
    IsRegularDistinct l t p = ((∀ m ∈ p.parts, ¬ l ∣ m) ∧ ∀ m ∈ p.parts, p.parts.count m < t) := by
  rfl

@[grind =]
lemma isRegularDistinct_iff {l t n : ℕ} {p : Nat.Partition n} :
    IsRegularDistinct l t p ↔ (∀ m ∈ p.parts, ¬ l ∣ m) ∧ ∀ m ∈ p.parts, p.parts.count m < t := by
  exact Iff.rfl

/-- Decidability of `IsRegularDistinct`. -/
instance instDecidablePredIsRegularDistinct (l t n : ℕ) :
    DecidablePred (IsRegularDistinct l t (n := n)) :=
  fun p ↦ inferInstanceAs
    (Decidable ((∀ m ∈ p.parts, ¬ l ∣ m) ∧ ∀ m ∈ p.parts, p.parts.count m < t))

/-- The finite set of simultaneously `l`-regular and `t`-distinct partitions of `n`. -/
def regularDistinct (l t n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (IsRegularDistinct l t)

/-- Definitional unfolding of `regularDistinct`. -/
theorem regularDistinct_def (l t n : ℕ) :
    regularDistinct l t n = Finset.univ.filter (IsRegularDistinct l t) := by
  rfl

@[simp, grind =]
theorem mem_regularDistinct_iff {l t n : ℕ} {p : Nat.Partition n} :
    p ∈ regularDistinct l t n ↔ IsRegularDistinct l t p := by
  simp [regularDistinct]

/-- `regularDistinct l t n` is the intersection of the `l`-regular partitions
`restricted n (¬ l ∣ ·)` and the `t`-distinct partitions `countRestricted n t`. -/
theorem regularDistinct_eq_inter (l t n : ℕ) :
    regularDistinct l t n = restricted n (¬ l ∣ ·) ∩ countRestricted n t := by
  ext p
  simp [isRegularDistinct_iff, restricted, countRestricted]

/-- Counting function $RD^{l,t}(n)$ of simultaneously `l`-regular and `t`-distinct partitions of
`n`. -/
def rdCount (l t n : ℕ) : ℕ :=
  #(regularDistinct l t n)

/-- Definitional unfolding of `rdCount`. -/
theorem rdCount_def (l t n : ℕ) : rdCount l t n = #(regularDistinct l t n) := by
  rfl

@[simp]
theorem rdCount_zero (l t : ℕ) : rdCount l t 0 = 1 := by
  have heq : regularDistinct l t 0 = {default} := by
    ext p
    simp [Subsingleton.elim p default, isRegularDistinct_iff]
  rw [rdCount_def, heq, Finset.card_singleton]

private def ofListParts (n : ℕ) (w : List ℕ) (hw : ∀ a ∈ w, 0 < a) (hs : w.sum = n) :
    Nat.Partition n where
  parts := w
  parts_pos ha := hw _ (Multiset.mem_coe.mp ha)
  parts_sum := (Multiset.sum_coe w).trans hs

private theorem sort_parts_injective_aux {n : ℕ} :
    Function.Injective (fun p : Nat.Partition n ↦ p.parts.sort (· ≥ ·)) := by
  intro p₁ p₂ h
  dsimp only at h
  ext1
  rw [← Multiset.sort_eq p₁.parts (· ≥ ·), h, Multiset.sort_eq]

private theorem sort_coe_eq_of_pairwise {w : List ℕ} (hw : w.Pairwise (· ≥ ·)) :
    (w : Multiset ℕ).sort (· ≥ ·) = w :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
    (Multiset.pairwise_sort _ _) hw (Multiset.coe_eq_coe.mp (Multiset.sort_eq (w : Multiset ℕ) _))

private theorem isRegularDistinct_iff_sort {l t n : ℕ} (p : Nat.Partition n) :
    IsRegularDistinct l t p ↔
      (∀ m ∈ p.parts.sort (· ≥ ·), ¬ l ∣ m) ∧
        ∀ m ∈ p.parts.sort (· ≥ ·), (p.parts.sort (· ≥ ·)).count m < t := by
  have hperm : (p.parts.sort (· ≥ ·) : Multiset ℕ) = p.parts := Multiset.sort_eq _ _
  rw [isRegularDistinct_iff]
  constructor
  · rintro ⟨hd, hc⟩
    refine ⟨fun m hm ↦ hd m (by rwa [← hperm, Multiset.mem_coe]), fun m hm ↦ ?_⟩
    have hm' : m ∈ p.parts := by rwa [← hperm, Multiset.mem_coe]
    simpa [← Multiset.coe_count, hperm] using hc m hm'
  · rintro ⟨hd, hc⟩
    refine ⟨fun m hm ↦ hd m (by rwa [← Multiset.mem_coe, hperm]), fun m hm ↦ ?_⟩
    have hm' : m ∈ p.parts.sort (· ≥ ·) := by rwa [← Multiset.mem_coe, hperm]
    simpa [← Multiset.coe_count, hperm] using hc m hm'

private theorem sort_parts_five (p : Nat.Partition 5) :
    p.parts.sort (· ≥ ·) = [5] ∨ p.parts.sort (· ≥ ·) = [4, 1] ∨
      p.parts.sort (· ≥ ·) = [3, 2] ∨ p.parts.sort (· ≥ ·) = [3, 1, 1] ∨
      p.parts.sort (· ≥ ·) = [2, 2, 1] ∨ p.parts.sort (· ≥ ·) = [2, 1, 1, 1] ∨
      p.parts.sort (· ≥ ·) = [1, 1, 1, 1, 1] := by
  have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
  have hp : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ p.parts_pos (by simpa using hx)
  have hsum : (p.parts.sort (· ≥ ·)).sum = 5 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
  generalize p.parts.sort (· ≥ ·) = u at hs hp hsum ⊢
  rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _⟩⟩⟩⟩⟩⟩ <;>
    simp_all <;> omega

/-- Benchmark evaluation $RD^{3,3}(5) = 3$, corresponding to the partitions
$(5)$, $(4, 1)$, and $(2, 2, 1)$. -/
theorem rdCount_three_three_five : rdCount 3 3 5 = 3 := by
  rw [rdCount_def, ← Finset.card_image_of_injective _ sort_parts_injective_aux]
  have himg : (regularDistinct 3 3 5).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[5], [4, 1], [2, 2, 1]} := by
    ext w
    simp only [Finset.mem_image, mem_regularDistinct_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [isRegularDistinct_iff_sort] at hp
      rcases sort_parts_five p with h | h | h | h | h | h | h <;> rw [h] at hp ⊢
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exfalso; exact hp.1 3 (by decide) (by decide)
      · exfalso; exact hp.1 3 (by decide) (by decide)
      · exact Or.inr (Or.inr rfl)
      · exfalso; exact absurd (hp.2 1 (by decide)) (by decide)
      · exfalso; exact absurd (hp.2 1 (by decide)) (by decide)
    · rintro (rfl | rfl | rfl)
      · refine ⟨ofListParts 5 [5] (by decide) rfl, ?_, sort_coe_eq_of_pairwise (by decide)⟩
        rw [isRegularDistinct_iff_sort, show (ofListParts 5 [5] (by decide) rfl).parts.sort (· ≥ ·)
          = [5] from sort_coe_eq_of_pairwise (by decide)]; decide
      · refine ⟨ofListParts 5 [4, 1] (by decide) rfl, ?_, sort_coe_eq_of_pairwise (by decide)⟩
        rw [isRegularDistinct_iff_sort, show (ofListParts 5 [4, 1] (by decide) rfl).parts.sort
          (· ≥ ·) = [4, 1] from sort_coe_eq_of_pairwise (by decide)]; decide
      · refine ⟨ofListParts 5 [2, 2, 1] (by decide) rfl, ?_, sort_coe_eq_of_pairwise (by decide)⟩
        rw [isRegularDistinct_iff_sort, show (ofListParts 5 [2, 2, 1] (by decide) rfl).parts.sort
          (· ≥ ·) = [2, 2, 1] from sort_coe_eq_of_pairwise (by decide)]; decide
  rw [himg]
  decide

private theorem partition_one_parts : (default : Nat.Partition 1).parts = {1} := by
  rw [Subsingleton.elim (default : Nat.Partition 1) (ofListParts 1 [1] (by decide) rfl)]
  rfl

private theorem rdCount_three_three_one : rdCount 3 3 1 = 1 := by
  have heq : regularDistinct 3 3 1 = {default} := by
    ext p
    rw [Subsingleton.elim p default, mem_regularDistinct_iff, isRegularDistinct_iff,
      partition_one_parts]
    decide
  rw [rdCount_def, heq, Finset.card_singleton]

private theorem rdCount_three_three_two : rdCount 3 3 2 = 2 := by
  rw [rdCount_def, ← Finset.card_image_of_injective _ sort_parts_injective_aux]
  have himg : (regularDistinct 3 3 2).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[2], [1, 1]} := by
    ext w
    simp only [Finset.mem_image, mem_regularDistinct_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, _, rfl⟩
      have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
      have hp : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ p.parts_pos (by simpa using hx)
      have hsum : (p.parts.sort (· ≥ ·)).sum = 2 := by
        rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
      generalize p.parts.sort (· ≥ ·) = u at hs hp hsum ⊢
      rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩ <;> simp_all <;> omega
    · rintro (rfl | rfl)
      · refine ⟨ofListParts 2 [2] (by decide) rfl, ?_, sort_coe_eq_of_pairwise (by decide)⟩
        rw [isRegularDistinct_iff_sort, show (ofListParts 2 [2] (by decide) rfl).parts.sort (· ≥ ·)
          = [2] from sort_coe_eq_of_pairwise (by decide)]; decide
      · refine ⟨ofListParts 2 [1, 1] (by decide) rfl, ?_, sort_coe_eq_of_pairwise (by decide)⟩
        rw [isRegularDistinct_iff_sort, show (ofListParts 2 [1, 1] (by decide) rfl).parts.sort
          (· ≥ ·) = [1, 1] from sort_coe_eq_of_pairwise (by decide)]; decide
  rw [himg]
  decide

/-- Ordinary generating series $\sum_{n=0}^{\infty} RD^{l,t}(n) X^n \in R\llbracket X \rrbracket$
of simultaneously `l`-regular and `t`-distinct partitions. -/
noncomputable def rdSeries (R : Type*) [Semiring R] (l t : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (rdCount l t n : R)

/-- Definitional unfolding of `rdSeries`. -/
theorem rdSeries_def (R : Type*) [Semiring R] (l t : ℕ) :
    rdSeries R l t = PowerSeries.mk fun n ↦ (rdCount l t n : R) := by
  rfl

@[simp, grind =]
theorem coeff_rdSeries (R : Type*) [Semiring R] (l t n : ℕ) :
    (rdSeries R l t).coeff n = (rdCount l t n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_rdSeries (R : Type*) [Semiring R] (l t : ℕ) :
    (rdSeries R l t).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_rdSeries, rdCount_zero, Nat.cast_one]

/-- Mapping coefficients along a semiring homomorphism $f : R \to+* S$ preserves `rdSeries`. -/
@[simp]
theorem map_rdSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (l t : ℕ) :
    PowerSeries.map f (rdSeries R l t) = rdSeries S l t := by
  ext n
  simp

private theorem hasProd_eulerProd {R : Type*} [CommRing R] [TopologicalSpace R]
    (m : ℕ) (hm : 1 ≤ m) :
    HasProd (fun n : ℕ ↦ (1 - (PowerSeries.X : R⟦X⟧) ^ ((n + 1) * m)))
      (eulerProd R m hm) := by
  rw [eulerProd_def]
  refine (PowerSeries.hasProd_expand_comp (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R)
    m (Nat.one_le_iff_ne_zero.mp hm)).congr_fun fun n ↦ ?_
  simp [← pow_mul, mul_comm]

private theorem hasProd_ite_dvd_one_sub_X_pow {R : Type*} [CommRing R] [TopologicalSpace R]
    {l s : ℕ} (hl : 1 ≤ l) (hs : 1 ≤ s) :
    HasProd (fun i : ℕ ↦ if l ∣ i + 1 then (1 - (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * s)) else 1)
      (eulerProd R (l * s) (Nat.mul_pos hl hs)) := by
  let e : ℕ → ℕ := fun n ↦ (n + 1) * l - 1
  have he : Function.Injective e := fun a b hab ↦ by
    have ha : 1 ≤ (a + 1) * l := Nat.mul_pos (Nat.succ_pos a) hl
    have hb : 1 ≤ (b + 1) * l := Nat.mul_pos (Nat.succ_pos b) hl
    have hmul : (a + 1) * l = (b + 1) * l := by dsimp [e] at hab; omega
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (by omega)) hmul)
  have hrange : ∀ i : ℕ, i ∉ Set.range e →
      (if l ∣ i + 1 then (1 - (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * s)) else 1) = 1 := by
    intro i hi
    have hndvd : ¬ l ∣ i + 1 := by
      rintro ⟨k, hk⟩
      have hkpos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hk
      exact hi ⟨k - 1, by dsimp [e]; rw [Nat.sub_add_cancel hkpos, mul_comm, ← hk]; omega⟩
    simp [hndvd]
  rw [← he.hasProd_iff hrange]
  refine (hasProd_eulerProd (l * s) (Nat.mul_pos hl hs)).congr_fun fun n ↦ ?_
  have he1 : e n + 1 = (n + 1) * l := by
    dsimp [e]
    have h1 : 1 ≤ (n + 1) * l := Nat.mul_pos (Nat.succ_pos n) hl
    omega
  have hdvd : l ∣ e n + 1 := ⟨n + 1, by rw [he1, mul_comm]⟩
  rw [Function.comp_apply, ite_eq_left hdvd, he1, mul_assoc]

private theorem hasProd_rdSeries_int {l t : ℕ} (ht : 1 ≤ t) :
    HasProd (fun i : ℕ ↦
      if ¬ l ∣ i + 1 then ∑ k ∈ Finset.range t, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * k) else 1)
      (rdSeries ℤ l t) := by
  let w : ℕ → ℕ → ℤ := fun i c ↦ if ¬ l ∣ i ∧ c < t then 1 else 0
  convert hasProd_genFun w using 1
  · ext1 i
    by_cases hi : ¬ l ∣ i + 1
    · rw [ite_eq_left hi, Finset.sum_range_eq_add_Ico _ ht, Finset.sum_Ico_eq_sum_range]
      simp only [mul_zero, pow_zero]
      congr 1
      have hfin : ∑ b ∈ Finset.range (t - 1), (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (1 + b)) =
          ∑ b ∈ Finset.range (t - 1),
            w (i + 1) (b + 1) • (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (b + 1)) := by
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [Finset.mem_range] at hb
        have hbt : b + 1 < t := by omega
        simp [w, hi, hbt, add_comm 1 b]
      rw [hfin]
      exact (tsum_eq_sum fun b hb ↦ by
        rw [Finset.mem_range] at hb
        have hbt : ¬ b + 1 < t := by omega
        simp [w, hbt]).symm
    · rw [ite_eq_right hi]
      conv_lhs => rw [← add_zero 1]
      congr 1
      symm
      rw [← tsum_zero]
      refine tsum_congr fun j ↦ by simp [w, hi, PowerSeries.smul_eq_C_mul]
  · ext n
    rw [coeff_rdSeries, coeff_genFun, rdCount_def, regularDistinct_def, Finset.card_filter]
    simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply, w,
      Finset.prod_boole, Multiset.mem_toFinset, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
    refine Finset.sum_congr rfl fun p _ ↦ if_congr ?_ rfl rfl
    rw [isRegularDistinct_iff]
    exact ⟨fun ⟨h1, h2⟩ x hx ↦ ⟨h1 x hx, h2 x hx⟩,
      fun h ↦ ⟨fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2⟩⟩

private theorem rdSeries_mul_eulerProd_int {l t : ℕ} (hl : 1 ≤ l) (ht : 1 ≤ t) :
    rdSeries ℤ l t *
        (eulerProd ℤ 1 * eulerProd ℤ (l * t) (Nat.mul_pos hl ht)) =
      eulerProd ℤ l hl * eulerProd ℤ t ht := by
  have hpF := hasProd_rdSeries_int (l := l) ht
  have hp1 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ
  have hplt := hasProd_ite_dvd_one_sub_X_pow (R := ℤ) hl ht
  have h1l : eulerProd ℤ (l * 1) (Nat.mul_pos hl (le_refl 1)) =
      eulerProd ℤ l hl := by
    rw [← expand_eulerProd ℤ hl (le_refl 1), eulerProd_one,
      eulerProd_def]
  have hpl : HasProd (fun i : ℕ ↦
      if l ∣ i + 1 then (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) else 1)
      (eulerProd ℤ l hl) :=
    h1l ▸ (hasProd_ite_dvd_one_sub_X_pow (R := ℤ) hl (le_refl 1)).congr_fun fun _ ↦ by simp
  have hpt := hasProd_eulerProd (R := ℤ) t ht
  rw [eulerProd_one]
  refine (hpF.mul (hp1.mul hplt)).unique ((hpl.mul hpt).congr_fun fun i ↦ ?_)
  by_cases hdvd : l ∣ i + 1
  · simp [hdvd]
  · simp only [hdvd, not_false_eq_true, ↓reduceIte, mul_one, one_mul]
    simpa only [pow_mul] using geom_sum_mul_neg ((PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) t

/-- **Keith's generating function (denominator-cleared form)**: over any commutative ring $R$ and
for $l, t \ge 1$,
$\left(\sum_{n=0}^{\infty} RD^{l,t}(n) X^n\right) E_1(X) E_{lt}(X) = E_l(X) E_t(X)$. -/
theorem rdSeries_mul_eulerProd (R : Type*) [CommRing R] {l t : ℕ} (hl : 1 ≤ l) (ht : 1 ≤ t) :
    rdSeries R l t *
        (eulerProd R 1 * eulerProd R (l * t) (Nat.mul_pos hl ht)) =
      eulerProd R l hl * eulerProd R t ht := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) (rdSeries_mul_eulerProd_int hl ht)
  simpa only [map_mul, map_rdSeries, map_eulerProd] using h

/-- **Keith's generating function (`Ring.inverse` form)**: over any commutative ring $R$ and for
$l, t \ge 1$, $\sum_{n=0}^{\infty} RD^{l,t}(n) X^n = E_l(X) E_t(X) (E_1(X) E_{lt}(X))^{-1}$. -/
theorem rdSeries_eq (R : Type*) [CommRing R] {l t : ℕ} (hl : 1 ≤ l) (ht : 1 ≤ t) :
    rdSeries R l t =
      eulerProd R l hl * eulerProd R t ht *
        Ring.inverse
          (eulerProd R 1 * eulerProd R (l * t) (Nat.mul_pos hl ht)) := by
  have hu : IsUnit (eulerProd R 1 *
      eulerProd R (l * t) (Nat.mul_pos hl ht)) :=
    (isUnit_eulerProd R 1 (by decide)).mul
      (isUnit_eulerProd R (l * t) (Nat.mul_pos hl ht))
  rw [← rdSeries_mul_eulerProd R hl ht, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

/-- **Keith's generating function (field-inverse form)**: over any field $K$ and for $l, t \ge 1$,
$\sum_{n=0}^{\infty} RD^{l,t}(n) X^n = E_l(X) E_t(X) (E_1(X) E_{lt}(X))^{-1}$. -/
theorem rdSeries_eq_mul_inv (K : Type*) [Field K] {l t : ℕ} (hl : 1 ≤ l) (ht : 1 ≤ t) :
    rdSeries K l t =
      (eulerProd K l hl * eulerProd K t ht) *
        (eulerProd K 1 * eulerProd K (l * t) (Nat.mul_pos hl ht))⁻¹ := by
  set D := eulerProd K 1 * eulerProd K (l * t) (Nat.mul_pos hl ht)
  have hu : IsUnit D :=
    (isUnit_eulerProd K 1 (by decide)).mul
      (isUnit_eulerProd K (l * t) (Nat.mul_pos hl ht))
  have hc : D.constantCoeff ≠ 0 := by simp [D]
  have hinv : Ring.inverse D = D⁻¹ := by
    apply hu.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ hu, PowerSeries.mul_inv_cancel _ hc]
  rw [rdSeries_eq K hl ht, hinv]

end SingleColor

/-! ### 3. $k$-Colored Simultaneously $l$-Regular and $t$-Distinct Partitions -/

section Colored

open Combinatorics

/-- A colored partition `Λ : ColoredPartition α n` is simultaneously `l`-regular and `t`-distinct
if none of its part sizes `p.1` is divisible by `l` and every colored part `p = (m, c)` appears
strictly fewer than `t` times in `Λ.parts`. -/
def IsRegularDistinctColored (l t : ℕ) {α : ℕ → ℕ} {n : ℕ}
    (Λ : ColoredPartition α n) : Prop :=
  (∀ p ∈ Λ.parts, ¬ l ∣ p.1) ∧ ∀ p ∈ Λ.parts, Λ.parts.count p < t

/-- Definitional unfolding of `IsRegularDistinctColored`. -/
theorem isRegularDistinctColored_def (l t : ℕ) {α : ℕ → ℕ} {n : ℕ}
    (Λ : ColoredPartition α n) :
    IsRegularDistinctColored l t Λ =
      ((∀ p ∈ Λ.parts, ¬ l ∣ p.1) ∧ ∀ p ∈ Λ.parts, Λ.parts.count p < t) := by
  rfl

@[grind =]
lemma isRegularDistinctColored_iff {l t : ℕ} {α : ℕ → ℕ} {n : ℕ}
    {Λ : ColoredPartition α n} :
    IsRegularDistinctColored l t Λ ↔
      (∀ p ∈ Λ.parts, ¬ l ∣ p.1) ∧ ∀ p ∈ Λ.parts, Λ.parts.count p < t := by
  exact Iff.rfl

/-- Decidability of `IsRegularDistinctColored`. -/
instance instDecidablePredIsRegularDistinctColored (l t : ℕ) (α : ℕ → ℕ) (n : ℕ) :
    DecidablePred (IsRegularDistinctColored l t (α := α) (n := n)) :=
  fun Λ ↦ inferInstanceAs
    (Decidable ((∀ p ∈ Λ.parts, ¬ l ∣ p.1) ∧ ∀ p ∈ Λ.parts, Λ.parts.count p < t))

/-- Counting function $RD_k^{l,t}(n)$ of $k$-colored simultaneously `l`-regular and `t`-distinct
partitions of `n`. -/
noncomputable def rdColored (k l t n : ℕ) : ℕ :=
  #(Finset.univ.filter (IsRegularDistinctColored l t (α := fun _ ↦ k) (n := n)))

/-- Definitional unfolding of `rdColored`. -/
theorem rdColored_def (k l t n : ℕ) :
    rdColored k l t n =
      #(Finset.univ.filter (IsRegularDistinctColored l t (α := fun _ ↦ k) (n := n))) := by
  rfl

/-- Subtype-cardinality formulation of `rdColored`. -/
@[simp]
theorem card_subtype_isRegularDistinct (k l t n : ℕ) :
    Fintype.card {Λ : ColoredPartition (fun _ ↦ k) n // IsRegularDistinctColored l t Λ} =
      rdColored k l t n := by
  rw [Fintype.card_subtype, rdColored_def]

@[simp]
theorem rdColored_zero_right (k l t : ℕ) : rdColored k l t 0 = 1 := by
  have h0 : (default : ColoredPartition (fun _ ↦ k) 0).parts = 0 := by
    rw [ColoredPartition.eq_empty default, ColoredPartition.empty_parts]
  have heq : Finset.univ.filter
      (IsRegularDistinctColored l t (α := fun _ ↦ k) (n := 0)) = {default} := by
    ext Λ
    simp [Subsingleton.elim Λ default, isRegularDistinctColored_iff, h0]
  rw [rdColored_def, heq, Finset.card_singleton]

@[simp]
theorem rdColored_zero_colors (l t : ℕ) {n : ℕ} (hn : 0 < n) : rdColored 0 l t n = 0 := by
  rw [rdColored_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro Λ _ _
  have hempty : Λ.parts = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro p hp
    exact Nat.not_lt_zero _ (Λ.parts_color hp)
  have hsum := Λ.parts_sum
  rw [hempty, Multiset.map_zero, Multiset.sum_zero] at hsum
  omega

/-- Equivalence transfer of `IsRegularDistinct` along `coloredPartitionConstOneEquiv`. -/
theorem isRegularDistinct_coloredPartitionConstOneEquiv_iff (l t n : ℕ)
    (Λ : ColoredPartition (fun _ ↦ 1) n) :
    IsRegularDistinct l t (coloredPartitionConstOneEquiv n Λ) ↔ IsRegularDistinctColored l t Λ := by
  have hΛ : Λ.parts = (coloredPartitionConstOneEquiv n Λ).parts.map (·, 0) := by
    conv_lhs => rw [← (coloredPartitionConstOneEquiv n).symm_apply_apply Λ]
    exact coloredPartitionConstOneEquiv_symm_apply_parts n (coloredPartitionConstOneEquiv n Λ)
  have hinj : Function.Injective (fun m : ℕ ↦ (m, (0 : ℕ))) := fun _ _ h ↦ (Prod.mk.inj h).1
  rw [isRegularDistinct_iff, isRegularDistinctColored_iff, hΛ]
  constructor
  · rintro ⟨hd, hc⟩
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hp
      exact hd m hm
    · obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hp
      rw [Multiset.count_map_eq_count' _ _ hinj]
      exact hc m hm
  · rintro ⟨hd, hc⟩
    refine ⟨fun m hm ↦ hd (m, 0) (Multiset.mem_map_of_mem _ hm), fun m hm ↦ ?_⟩
    have hcnt := hc (m, 0) (Multiset.mem_map_of_mem _ hm)
    rwa [Multiset.count_map_eq_count' _ _ hinj] at hcnt

@[simp]
theorem rdColored_one (l t n : ℕ) : rdColored 1 l t n = rdCount l t n := by
  rw [← card_subtype_isRegularDistinct, rdCount_def,
    regularDistinct_def, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquiv (coloredPartitionConstOneEquiv n) fun Λ ↦
    (isRegularDistinct_coloredPartitionConstOneEquiv_iff l t n Λ).symm)

private theorem parts_decomp_color_lt_eq {k n : ℕ} (Λ : ColoredPartition (fun _ ↦ k + 1) n) :
    Λ.parts = (Λ.parts.filter fun p ↦ p.2 < k) +
      ((Λ.parts.filter fun p ↦ p.2 = k).map Prod.fst).map (·, k) := by
  have hnot : Λ.parts.filter (fun p ↦ ¬ p.2 < k) = Λ.parts.filter (fun p ↦ p.2 = k) := by
    refine Multiset.filter_congr fun p hp ↦ ?_
    have hc := Λ.parts_color hp
    omega
  have hmap : ((Λ.parts.filter fun p ↦ p.2 = k).map Prod.fst).map (·, k) =
      Λ.parts.filter (fun p ↦ p.2 = k) := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' (Λ.parts.filter fun p ↦ p.2 = k)]
    refine Multiset.map_congr rfl fun p hp ↦ ?_
    exact Prod.ext rfl (Multiset.mem_filter.mp hp).2.symm
  rw [hmap, ← hnot, Multiset.filter_add_not]

private theorem isRegularDistinct_add_map_color_iff {k l t : ℕ} {s : Multiset (ℕ × ℕ)}
    {u : Multiset ℕ} (hs : ∀ p ∈ s, p.2 < k) :
    ((∀ p ∈ s + u.map (·, k), ¬ l ∣ p.1) ∧
        ∀ p ∈ s + u.map (·, k), (s + u.map (·, k)).count p < t) ↔
      ((∀ p ∈ s, ¬ l ∣ p.1) ∧ ∀ p ∈ s, s.count p < t) ∧
        ((∀ m ∈ u, ¬ l ∣ m) ∧ ∀ m ∈ u, u.count m < t) := by
  have hinj : Function.Injective (fun m : ℕ ↦ (m, k)) := fun _ _ h ↦ (Prod.mk.inj h).1
  have hcs : ∀ p ∈ s, (u.map (·, k)).count p = 0 := fun p hp ↦
    Multiset.count_eq_zero.mpr fun hm ↦ by
      obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hm
      exact lt_irrefl k (hs _ hp)
  have hcu : ∀ m : ℕ, s.count (m, k) = 0 := fun m ↦
    Multiset.count_eq_zero.mpr fun hm ↦ lt_irrefl k (hs _ hm)
  constructor
  · rintro ⟨hd, hc⟩
    refine ⟨⟨fun p hp ↦ hd p (Multiset.mem_add.mpr (Or.inl hp)), fun p hp ↦ ?_⟩,
      ⟨fun m hm ↦ hd (m, k) (Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ hm))),
        fun m hm ↦ ?_⟩⟩
    · have h1 := hc p (Multiset.mem_add.mpr (Or.inl hp))
      rwa [Multiset.count_add, hcs p hp, add_zero] at h1
    · have h1 := hc (m, k) (Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ hm)))
      rwa [Multiset.count_add, hcu m, zero_add, Multiset.count_map_eq_count' _ _ hinj] at h1
  · rintro ⟨⟨hds, hcs'⟩, ⟨hdu, hcu'⟩⟩
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rcases Multiset.mem_add.mp hp with hps | hpu
      · exact hds p hps
      · obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hpu
        exact hdu m hm
    · rcases Multiset.mem_add.mp hp with hps | hpu
      · rw [Multiset.count_add, hcs p hps, add_zero]
        exact hcs' p hps
      · obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hpu
        rw [Multiset.count_add, hcu m, zero_add, Multiset.count_map_eq_count' _ _ hinj]
        exact hcu' m hm

private def colorSplitFiberEquiv {k l t n a b : ℕ} (hab : a + b = n) :
    {Λ : ColoredPartition (fun _ ↦ k + 1) n //
      IsRegularDistinctColored l t Λ ∧
        ((Λ.parts.filter fun p ↦ p.2 < k).map Prod.fst).sum = a ∧
        ((Λ.parts.filter fun p ↦ p.2 = k).map Prod.fst).sum = b} ≃
    {Λ' : ColoredPartition (fun _ ↦ k) a // IsRegularDistinctColored l t Λ'} ×
      {μ : Nat.Partition b // IsRegularDistinct l t μ} where
  toFun := fun ⟨Λ, hΛ, ha, hb⟩ ↦
    let s := Λ.parts.filter fun p ↦ p.2 < k
    let u := (Λ.parts.filter fun p ↦ p.2 = k).map Prod.fst
    have hs : ∀ p ∈ s, p.2 < k := fun _ hp ↦ (Multiset.mem_filter.mp hp).2
    have hsplit : ((∀ p ∈ s, ¬ l ∣ p.1) ∧ ∀ p ∈ s, s.count p < t) ∧
        ((∀ m ∈ u, ¬ l ∣ m) ∧ ∀ m ∈ u, u.count m < t) := by
      rw [← isRegularDistinct_add_map_color_iff hs]
      have h1 := isRegularDistinctColored_iff.mp hΛ
      rwa [parts_decomp_color_lt_eq Λ] at h1
    (⟨{ parts := s
        parts_pos := fun hp ↦ Λ.parts_pos (Multiset.mem_of_mem_filter hp)
        parts_color := fun hp ↦ (Multiset.mem_filter.mp hp).2
        parts_sum := ha }, hsplit.1⟩,
     ⟨{ parts := u
        parts_pos := fun hm ↦ by
          obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hm
          exact Λ.parts_pos (Multiset.mem_of_mem_filter hp)
        parts_sum := hb }, hsplit.2⟩)
  invFun := fun ⟨⟨Λ', hΛ'⟩, ⟨μ, hμ⟩⟩ ↦
    let M := Λ'.parts + μ.parts.map (·, k)
    have hmap_u : ((μ.parts.map (·, k)).map Prod.fst) = μ.parts := by
      rw [Multiset.map_map]; simp
    have hflt_lt : M.filter (fun p ↦ p.2 < k) = Λ'.parts := by
      rw [Multiset.filter_add, Multiset.filter_eq_self.mpr fun _ hp ↦ Λ'.parts_color hp,
        Multiset.filter_eq_nil.mpr fun p hp ↦ by
          obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hp; exact lt_irrefl k,
        add_zero]
    have hflt_eq : M.filter (fun p ↦ p.2 = k) = μ.parts.map (·, k) := by
      rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr fun _ hp ↦ (Λ'.parts_color hp).ne,
        zero_add, Multiset.filter_eq_self.mpr fun p hp ↦ by
          obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hp; rfl]
    ⟨{ parts := M
       parts_pos := fun hp ↦ by
         rcases Multiset.mem_add.mp hp with h1 | h2
         · exact Λ'.parts_pos h1
         · obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp h2; exact μ.parts_pos hm
       parts_color := fun hp ↦ by
         rcases Multiset.mem_add.mp hp with h1 | h2
         · exact Nat.lt_succ_of_lt (Λ'.parts_color h1)
         · obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp h2; exact Nat.lt_succ_self k
       parts_sum := by
         rw [Multiset.map_add, Multiset.sum_add, Λ'.parts_sum, hmap_u, μ.parts_sum, hab] },
     isRegularDistinctColored_iff.mpr <|
       (isRegularDistinct_add_map_color_iff fun _ hp ↦ Λ'.parts_color hp).mpr
         ⟨isRegularDistinctColored_iff.mp hΛ', isRegularDistinct_iff.mp hμ⟩,
     by rw [hflt_lt, Λ'.parts_sum],
     by rw [hflt_eq, hmap_u, μ.parts_sum]⟩
  left_inv := fun ⟨Λ, _, _, _⟩ ↦ by
    ext1; ext1
    exact (parts_decomp_color_lt_eq Λ).symm
  right_inv := fun ⟨⟨Λ', _⟩, ⟨μ, _⟩⟩ ↦ by
    ext1 <;> ext1 <;> ext1
    · dsimp
      rw [Multiset.filter_add, Multiset.filter_eq_self.mpr fun _ hp ↦ Λ'.parts_color hp,
        Multiset.filter_eq_nil.mpr fun p hp ↦ by
          obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hp; exact lt_irrefl k,
        add_zero]
    · dsimp
      rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr fun _ hp ↦ (Λ'.parts_color hp).ne,
        zero_add, Multiset.filter_eq_self.mpr fun p hp ↦ by
          obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hp; rfl,
        Multiset.map_map]
      simp

/-- Combinatorial color-splitting Cauchy convolution: separating parts of color `k` from parts of
colors `< k` expresses `rdColored (k + 1) l t n` over `Finset.antidiagonal n`. -/
theorem rdColored_succ (k l t n : ℕ) :
    rdColored (k + 1) l t n =
      ∑ ab ∈ Finset.antidiagonal n, rdColored k l t ab.1 * rdCount l t ab.2 := by
  let S := Finset.univ.filter
    (IsRegularDistinctColored l t (α := fun _ ↦ k + 1) (n := n))
  let wt (Λ : ColoredPartition (fun _ ↦ k + 1) n) : ℕ × ℕ :=
    (((Λ.parts.filter fun p ↦ p.2 < k).map Prod.fst).sum,
     ((Λ.parts.filter fun p ↦ p.2 = k).map Prod.fst).sum)
  have hmaps : ∀ Λ ∈ S, wt Λ ∈ Finset.antidiagonal n := by
    intro Λ _
    rw [Finset.mem_antidiagonal]
    have hsum := congrArg (fun M : Multiset (ℕ × ℕ) ↦ (M.map Prod.fst).sum)
      (parts_decomp_color_lt_eq Λ)
    rw [Λ.parts_sum, Multiset.map_add, Multiset.sum_add, Multiset.map_map] at hsum
    simpa [wt] using hsum.symm
  rw [rdColored_def, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  have hfib : #(S.filter fun Λ ↦ wt Λ = (a, b)) =
      Fintype.card {Λ : ColoredPartition (fun _ ↦ k + 1) n //
        IsRegularDistinctColored l t Λ ∧ (wt Λ).1 = a ∧ (wt Λ).2 = b} := by
    rw [Fintype.card_subtype]
    congr 1
    ext Λ
    simp [S, Prod.ext_iff]
  rw [hfib, Fintype.card_congr (colorSplitFiberEquiv hab), Fintype.card_prod,
    card_subtype_isRegularDistinct, rdCount_def, regularDistinct_def,
    Fintype.card_subtype]

/-- Benchmark evaluation $RD_3^{3,3}(2) = 9$, corresponding to the nine $3$-colored partitions
$(2_1), (2_2), (2_3), (1_1, 1_1), (1_2, 1_2), (1_3, 1_3), (1_1, 1_2), (1_1, 1_3), (1_2, 1_3)$. -/
theorem rdColored_three_three_three_two : rdColored 3 3 3 2 = 9 := by
  have h2_1 : rdColored 2 3 3 1 = 2 := by
    rw [rdColored_succ 1 3 3 1, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
      Finset.sum_pair (by decide)]
    simp [rdCount_three_three_one]
  have h2_2 : rdColored 2 3 3 2 = 5 := by
    rw [rdColored_succ 1 3 3 2, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [rdCount_three_three_one, rdCount_three_three_two]
  rw [rdColored_succ 2 3 3 2, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [h2_1, h2_2, rdCount_three_three_one, rdCount_three_three_two]

/-- Ordinary generating series $\sum_{n=0}^{\infty} RD_k^{l,t}(n) X^n \in R\llbracket X \rrbracket$
of $k$-colored simultaneously `l`-regular and `t`-distinct partitions. -/
noncomputable def rdColoredSeries (R : Type*) [Semiring R] (k l t : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (rdColored k l t n : R)

/-- Definitional unfolding of `rdColoredSeries`. -/
theorem rdColoredSeries_def (R : Type*) [Semiring R] (k l t : ℕ) :
    rdColoredSeries R k l t = PowerSeries.mk fun n ↦ (rdColored k l t n : R) := by
  rfl

@[simp, grind =]
theorem coeff_rdColoredSeries (R : Type*) [Semiring R] (k l t n : ℕ) :
    (rdColoredSeries R k l t).coeff n = (rdColored k l t n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_rdColoredSeries (R : Type*) [Semiring R] (k l t : ℕ) :
    (rdColoredSeries R k l t).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_rdColoredSeries, rdColored_zero_right,
    Nat.cast_one]

/-- Mapping coefficients along a semiring homomorphism $\varphi : R \to+* S$ preserves
`rdColoredSeries`. -/
@[simp]
theorem map_rdColoredSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (k l t : ℕ) :
    PowerSeries.map φ (rdColoredSeries R k l t) = rdColoredSeries S k l t := by
  ext n
  simp

/-- **Cauchy power identity for $k$-colored $(l, t)$-regular-distinct partitions**: over any
commutative semiring $R$, `rdColoredSeries R k l t = (rdSeries R l t) ^ k`. -/
theorem rdColoredSeries_eq_pow (R : Type*) [CommSemiring R] (k l t : ℕ) :
    rdColoredSeries R k l t = (rdSeries R l t) ^ k := by
  induction k with
  | zero =>
    ext n
    rw [pow_zero, coeff_rdColoredSeries, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [ hn.ne', rdColored_zero_colors l t hn]
  | succ k ih =>
    rw [pow_succ, ← ih]
    ext n
    rw [coeff_rdColoredSeries, PowerSeries.coeff_mul, rdColored_succ, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [Nat.cast_mul, coeff_rdColoredSeries, coeff_rdSeries]

/-- **Denominator-cleared generating function for $RD_k^{l,t}(n)$**: over any commutative ring $R$
and for $l, t \ge 1$,
$\left(\sum_{n=0}^{\infty} RD_k^{l,t}(n) X^n\right) (E_1(X) E_{lt}(X))^k = (E_l(X) E_t(X))^k$. -/
theorem rdColoredSeries_mul_eulerProd_pow (R : Type*) [CommRing R] (k : ℕ) {l t : ℕ}
    (hl : 1 ≤ l) (ht : 1 ≤ t) :
    rdColoredSeries R k l t *
        (eulerProd R 1 * eulerProd R (l * t) (Nat.mul_pos hl ht)) ^ k =
      (eulerProd R l hl * eulerProd R t ht) ^ k := by
  rw [rdColoredSeries_eq_pow, ← mul_pow, rdSeries_mul_eulerProd R hl ht]

/-- **Generating function for $RD_k^{l,t}(n)$ (`Ring.inverse` form)**: over any commutative ring
$R$ and for $l, t \ge 1$,
$\sum_{n=0}^{\infty} RD_k^{l,t}(n) X^n = (E_l(X) E_t(X) (E_1(X) E_{lt}(X))^{-1})^k$. -/
theorem rdColoredSeries_eq (R : Type*) [CommRing R] (k : ℕ) {l t : ℕ} (hl : 1 ≤ l) (ht : 1 ≤ t) :
    rdColoredSeries R k l t =
      (eulerProd R l hl * eulerProd R t ht *
        Ring.inverse (eulerProd R 1 *
          eulerProd R (l * t) (Nat.mul_pos hl ht))) ^ k := by
  rw [rdColoredSeries_eq_pow, rdSeries_eq R hl ht]

/-- **Generating function for $RD_k^{l,t}(n)$ (field-inverse form)**: over any field $K$ and for
$l, t \ge 1$,
$\sum_{n=0}^{\infty} RD_k^{l,t}(n) X^n = (E_l(X) E_t(X) (E_1(X) E_{lt}(X))^{-1})^k$. -/
theorem rdColoredSeries_eq_mul_inv (K : Type*) [Field K] (k : ℕ) {l t : ℕ} (hl : 1 ≤ l)
    (ht : 1 ≤ t) :
    rdColoredSeries K k l t =
      ((eulerProd K l hl * eulerProd K t ht) *
        (eulerProd K 1 *
          eulerProd K (l * t) (Nat.mul_pos hl ht))⁻¹) ^ k := by
  rw [rdColoredSeries_eq_pow, rdSeries_eq_mul_inv K hl ht]

end Colored

end Papers.arxiv_2607_11499
