module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Amit, Lucas Chen, Christopher
   Housholder, Joshua Im, Joshua Khan, Steven J. Miller, Mateo Palomares, Devayani Pradhan,
   "Product and Quotient Set Dominance in Finite Groups", arXiv:2610.12912v1,
   https://arxiv.org/abs/2610.12912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12912.FirstMoment
public import TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.InvolutionCount
public import TauCeti.RepresentationTheory.CharacterTable.Table

import TauCeti.Algebra.Group.Conj

/-!
# Character-Theoretic Formula for M₁(G) and Higher-Moment Formula

Formalization of Section 7 and the generalized higher-moment
formula from Section 8 (`lines 1256–1265`) of Amit et al.,
*Product and Quotient Set Dominance in Finite Groups* (`arXiv:2610.12912v1`):

1. **Cycle periods of `forbProdPerm`**: divisibility of the minimal period by any iterate
   period (`minimalPeriod_forbProdPerm_dvd_of_iterate_eq`) and by `2 * orderOf g`
   (`minimalPeriod_forbProdPerm_dvd_two_mul_orderOf`).
2. **Fixed-point counts via character theory**: `forbProdFixedCount` for
   `(forbProdPerm G g)^[d]`, its even-iterate formulas via `Subgroup.centralizer {g ^ k}` and
   column orthogonality on `TauCeti.characterTable ℂ G`, and its odd-iterate formulas via
   `squareRootCount` at `g ^ (-(2 * k + 1 : ℤ))` and `TauCeti.frobeniusSchurIndicatorRow`.
3. **Möbius inversion for cycle multiplicities**: exact divisor sums for
   `Digraph.permCycleLengthCount (forbProdPerm G g) m` (`1 ≤ m`) in `ℤ` and over any field `R` of
   characteristic zero.
4. **Automorphism and conjugacy invariance and conjugacy-class formula for `M₁(G)`**:
   `MulEquiv` and `IsConj` invariance of `i(F_P(g))` and `i(F_Q(g))`, the subset-containment
   difference identity, the single-element Lucas formula, and the conjugacy-class sums
   `momentSum_one_eq_sum_conjClasses_rep` and `momentSum_one_eq_sum_conjClasses`.
5. **Higher moments via generalized forbiddance digraphs**: independent-set counting in
   `forbGenDigraph` and the exact expansion of `momentSum G r` over `r ≥ 0`.
6. **Concrete witnesses**: evaluations on `Multiplicative (ZMod 3)` and `DihedralGroup 3`.

## Main declarations

- Cycle divisibility and fixed-point counts:
  `minimalPeriod_forbProdPerm_dvd_of_iterate_eq`,
  `minimalPeriod_forbProdPerm_dvd_two_mul_orderOf`,
  `forbProdFixedCount`, `forbProdFixedCount_def`,
  `forbProdFixedCount_eq_card_filter`.
- Character-theoretic fixed-point formulas:
  `forbProdFixedCount_two_mul_eq_card_centralizer`,
  `forbProdFixedCount_two_mul_eq_sum_characterTable_mul_star`,
  `forbProdFixedCount_two_mul_eq_sum_normSq_characterTable`,
  `forbProdFixedCount_two_mul_add_one_eq_squareRootCount`,
  `forbProdFixedCount_two_mul_add_one_eq_sum_frobeniusSchurIndicatorRow`,
  `forbProdFixedCount_two_mul_add_one_eq_sum_characterTable`.
- Möbius inversion for cycle counts:
  `mul_permCycleLengthCount_forbProdPerm_eq_sum_moebius`,
  `permCycleLengthCount_forbProdPerm_eq_inv_mul_sum_moebius`.
- Automorphism/conjugation invariance and first-moment conjugacy-class formula:
  `mulEquiv_forbProdDigraph_merrifieldSimmonsIndex`,
  `mulEquiv_forbQuotDigraph_merrifieldSimmonsIndex`,
  `forbProdDigraph_merrifieldSimmonsIndex_of_isConj`,
  `forbQuotDigraph_merrifieldSimmonsIndex_of_isConj`,
  `forbQuot_sub_forbProd_merrifieldSimmonsIndex_eq_card_mem`,
  `forbProdDigraph_merrifieldSimmonsIndex_eq_prod_divisors`,
  `forbQuot_sub_forbProd_merrifieldSimmonsIndex_eq`,
  `momentSum_one_eq_sum_conjClasses_rep`,
  `momentSum_one_eq_sum_conjClasses`.
- Higher-moment generalized forbiddance formula:
  `forbGenDigraph_merrifieldSimmonsIndex_eq`,
  `forbGenDigraph_range_merrifieldSimmonsIndex_eq`,
  `momentSum_eq_sum_forbGenDigraph`.
- Concrete witnesses:
  `multiplicative_zmod_three_charFormula_witness`,
  `dihedral_three_forbProdPerm_witness`,
  `dihedral_three_momentSum_one_conjClasses_witness`,
  `multiplicative_zmod_three_higherMoment_witness`,
  `dihedral_three_higherMoment_witness`.

## Source correspondence

`main.tex` (`arXiv:2610.12912v1`):
- Section 7:
  - `\label{lem:divisibility}`: `minimalPeriod_forbProdPerm_dvd_of_iterate_eq`.
  - `\label{lem:poss_lengths}`: `minimalPeriod_forbProdPerm_dvd_two_mul_orderOf`.
  - `\label{lem:Ldg_formula}`, `\label{eq:L_even_d}`:
    `forbProdFixedCount_two_mul_eq_card_centralizer`,
    `forbProdFixedCount_two_mul_eq_sum_characterTable_mul_star`,
    `forbProdFixedCount_two_mul_eq_sum_normSq_characterTable`.
  - `\label{lem:Ldg_formula}`, `\label{eq:L_odd_d}`:
    `forbProdFixedCount_two_mul_add_one_eq_squareRootCount`,
    `forbProdFixedCount_two_mul_add_one_eq_sum_frobeniusSchurIndicatorRow`
    (with `TauCeti.frobeniusSchurIndicatorRow_eq_inv_mul_sum_characterTable` identifying the
    Frobenius–Schur indicator row directly from `TauCeti.characterTable`).
  - `\label{thm:num_of_cycles_prod}`:
    `mul_permCycleLengthCount_forbProdPerm_eq_sum_moebius`,
    `permCycleLengthCount_forbProdPerm_eq_inv_mul_sum_moebius`.
  - `\label{eq:subsetcontainment}`:
    `forbQuot_sub_forbProd_merrifieldSimmonsIndex_eq_card_mem`,
    `mulEquiv_forbProdDigraph_merrifieldSimmonsIndex`,
    `mulEquiv_forbQuotDigraph_merrifieldSimmonsIndex`,
    `forbProdDigraph_merrifieldSimmonsIndex_of_isConj`,
    `forbQuotDigraph_merrifieldSimmonsIndex_of_isConj`.
  - `\label{eq:idiffinlucas}`:
    `forbProdDigraph_merrifieldSimmonsIndex_eq_prod_divisors`,
    `forbQuot_sub_forbProd_merrifieldSimmonsIndex_eq`.
  - `\label{thm:expthm}`, `\label{eq:expecG}`:
    `momentSum_one_eq_sum_conjClasses_rep`,
    `momentSum_one_eq_sum_conjClasses`.
- Section 8 (`lines 1256–1265`):
  - `forbGenDigraph_merrifieldSimmonsIndex_eq`,
    `forbGenDigraph_range_merrifieldSimmonsIndex_eq`,
    `momentSum_eq_sum_forbGenDigraph`.

## Formalization Notes

None.
-/

@[expose] public section


namespace Papers.arxiv_2610_12912
open scoped Finset


section CyclePeriodsAndCharacters

/-- Any iterate period `d` of `x` under `forbProdPerm G g` is divisible by the minimal
period of `x` under `forbProdPerm G g`. -/
theorem minimalPeriod_forbProdPerm_dvd_of_iterate_eq {G : Type*} [Group G] {g x : G} {d : ℕ}
    (hd : (forbProdPerm G g)^[d] x = x) :
    Function.minimalPeriod (forbProdPerm G g) x ∣ d :=
  Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hd

/-- Every vertex `x : G` has minimal period under `forbProdPerm G g` dividing
`2 * orderOf g`. -/
theorem minimalPeriod_forbProdPerm_dvd_two_mul_orderOf {G : Type*} [Group G] (g x : G) :
    Function.minimalPeriod (forbProdPerm G g) x ∣ 2 * orderOf g := by
  refine minimalPeriod_forbProdPerm_dvd_of_iterate_eq ?_
  rw [forbProdPerm_iterate_two_mul, inv_pow, pow_orderOf_eq_one, inv_one, one_mul, mul_one]

/-- The fixed-point count `L(d, g) := #{x ∈ G | (forbProdPerm G g)^[d] x = x}` for the `d`-th
iterate of the product-forbiddance permutation `forbProdPerm G g`. -/
noncomputable def forbProdFixedCount (G : Type*) [Group G] [Fintype G] (d : ℕ) (g : G) : ℕ := by
  classical exact #{x : G | (forbProdPerm G g)^[d] x = x}

/-- Definitional characterization of `forbProdFixedCount`. -/
lemma forbProdFixedCount_def (G : Type*) [Group G] [Fintype G] (d : ℕ) (g : G) :
    forbProdFixedCount G d g = by classical exact #{x : G | (forbProdPerm G g)^[d] x = x} :=
  rfl

/-- Filter-cardinality characterization of `forbProdFixedCount` for any decidable predicate.
-/
theorem forbProdFixedCount_eq_card_filter (G : Type*) [Group G] [Fintype G] (d : ℕ) (g : G)
    [DecidablePred fun x : G ↦ (forbProdPerm G g)^[d] x = x] :
    forbProdFixedCount G d g = #{x : G | (forbProdPerm G g)^[d] x = x} := by
  rw [forbProdFixedCount_def]
  congr

/-- Even-iterate fixed-point count: `L(2 * k, g) = |C_G(g ^ k)|`. -/
theorem forbProdFixedCount_two_mul_eq_card_centralizer {G : Type*} [Group G] [Fintype G]
    (k : ℕ) (g : G) :
    forbProdFixedCount G (2 * k) g = Nat.card (Subgroup.centralizer ({g ^ k} : Set G)) := by
  classical
  rw [forbProdFixedCount_eq_card_filter, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, forbProdPerm_iterate_two_mul,
    Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq, inv_pow]
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm]

/-- Complex character-table formula for `L(2 * k, g)`:
`L(2 * k, g) = ∑ i, χ_i(g ^ k) * star (χ_i(g ^ k))`. -/
theorem forbProdFixedCount_two_mul_eq_sum_characterTable_mul_star {G : Type*} [Group G]
    [Fintype G] (k : ℕ) (g : G) :
    (forbProdFixedCount G (2 * k) g : ℂ) =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        TauCeti.characterTable ℂ G i (ConjClasses.mk (g ^ k)) *
          star (TauCeti.characterTable ℂ G i (ConjClasses.mk (g ^ k))) := by
  have hcent :
      Nat.card (ConjClasses.mk (g ^ k)).carrier *
          Nat.card (Subgroup.centralizer ({g ^ k} : Set G)) =
        Nat.card G := by
    rw [ConjClasses.card_carrier_mk, Subgroup.index_mul_card]
  have horth :=
    TauCeti.card_conjClass_mul_sum_characterTable_mul_characterTable_inv (k := ℂ) (g ^ k) (g ^ k)
  rw [ite_eq_left (IsConj.refl (g ^ k))] at horth
  have hcast :
      (Nat.card (ConjClasses.mk (g ^ k)).carrier : ℂ) *
          (forbProdFixedCount G (2 * k) g : ℂ) =
        (Nat.card G : ℂ) := by
    rw [forbProdFixedCount_two_mul_eq_card_centralizer]
    exact_mod_cast hcent
  have hne : (Nat.card (ConjClasses.mk (g ^ k)).carrier : ℂ) ≠ 0 :=
    ConjClasses.card_carrier_cast_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hsum := mul_left_cancel₀ hne (hcast.trans horth.symm)
  refine hsum.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← TauCeti.conj_characterTable_apply]
  rfl

/-- Real character-table norm-squared formula for `L(2 * k, g)`:
`L(2 * k, g) = ∑ i, ‖χ_i(g ^ k)‖ ^ 2`. -/
theorem forbProdFixedCount_two_mul_eq_sum_normSq_characterTable {G : Type*} [Group G]
    [Fintype G] (k : ℕ) (g : G) :
    (forbProdFixedCount G (2 * k) g : ℝ) =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        ‖TauCeti.characterTable ℂ G i (ConjClasses.mk (g ^ k))‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_natCast, forbProdFixedCount_two_mul_eq_sum_characterTable_mul_star,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

private lemma inv_pow_add_one_mul_inv_pow {G : Type*} [Group G] (k : ℕ) (g : G) :
    (g ^ (k + 1))⁻¹ * g⁻¹ ^ k = g ^ (-(2 * k + 1 : ℤ)) := by
  rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_neg, ← zpow_add]
  congr 1
  push_cast
  ring

/-- Odd-iterate fixed-point count via square roots:
`L(2 * k + 1, g) = squareRootCount G (g ^ (-(2 * k + 1 : ℤ)))`. -/
theorem forbProdFixedCount_two_mul_add_one_eq_squareRootCount {G : Type*} [Group G] [Fintype G]
    (k : ℕ) (g : G) :
    forbProdFixedCount G (2 * k + 1) g = squareRootCount G (g ^ (-(2 * k + 1 : ℤ))) := by
  classical
  rw [forbProdFixedCount_eq_card_filter, squareRootCount_def]
  refine Finset.card_bij (fun x _ ↦ (g ^ (k + 1))⁻¹ * x) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ mul_left_cancel h) (fun y hy ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, forbProdPerm_iterate_two_mul_add_one]
      at hx ⊢
    set y : G := (g ^ (k + 1))⁻¹ * x
    have hxy : x = g ^ (k + 1) * y := by simp [y]
    rw [hxy, mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel, mul_one] at hx
    have hinv : (g ^ (k + 1))⁻¹ * (g⁻¹ ^ k * y⁻¹) = y := by
      rw [hx, inv_mul_cancel_left]
    rw [← mul_assoc, inv_pow_add_one_mul_inv_pow, mul_inv_eq_iff_eq_mul] at hinv
    rw [sq, hinv]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨g ^ (k + 1) * y, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, forbProdPerm_iterate_two_mul_add_one,
      mul_inv_rev]
    rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
    rw [sq, ← inv_pow_add_one_mul_inv_pow] at hy
    have hy' := eq_mul_inv_of_mul_eq hy
    rw [mul_assoc] at hy'
    exact eq_mul_of_inv_mul_eq hy'.symm

/-- Odd-iterate character-table formula via the Frobenius–Schur indicator row:
`L(2 * k + 1, g) = ∑ i, ν₂(χ_i) * χ_i(g ^ (-(2 * k + 1 : ℤ)))`. -/
theorem forbProdFixedCount_two_mul_add_one_eq_sum_frobeniusSchurIndicatorRow {G : Type*}
    [Group G] [Fintype G] (k : ℕ) (g : G) :
    ((forbProdFixedCount G (2 * k + 1) g : ℕ) : ℂ) =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        TauCeti.frobeniusSchurIndicatorRow ℂ i *
          TauCeti.characterTable ℂ G i (ConjClasses.mk (g ^ (-(2 * k + 1 : ℤ)))) := by
  rw [forbProdFixedCount_two_mul_add_one_eq_squareRootCount]
  have hsq :
      squareRootCount G (g ^ (-(2 * k + 1 : ℤ))) =
        Nat.card {y : G // y * y = g ^ (-(2 * k + 1 : ℤ))} := by
    classical
    rw [squareRootCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext y
    simp [sq]
  rw [hsq]
  exact TauCeti.card_squareRoot_eq_sum_frobeniusSchurIndicatorRow_mul_characterTable ℂ G
    (g ^ (-(2 * k + 1 : ℤ)))

/-- Odd-iterate character-table formula expanded purely in terms of `TauCeti.characterTable ℂ G`:
`L(2 * k + 1, g) = ∑ i, (|G|⁻¹ * ∑ h, χ_i(h ^ 2)) * χ_i(g ^ (-(2 * k + 1 : ℤ)))`. -/
theorem forbProdFixedCount_two_mul_add_one_eq_sum_characterTable {G : Type*} [Group G]
    [Fintype G] (k : ℕ) (g : G) :
    ((forbProdFixedCount G (2 * k + 1) g : ℕ) : ℂ) =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        ((Nat.card G : ℂ)⁻¹ *
            ∑ h : G, TauCeti.characterTable ℂ G i (ConjClasses.mk (h ^ 2))) *
          TauCeti.characterTable ℂ G i (ConjClasses.mk (g ^ (-(2 * k + 1 : ℤ)))) := by
  rw [forbProdFixedCount_two_mul_add_one_eq_sum_frobeniusSchurIndicatorRow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.frobeniusSchurIndicatorRow_eq_inv_mul_sum_characterTable]

/-- Möbius inversion cycle-length formula (integral form) for `forbProdPerm`:
for `1 ≤ m`, `m * c(m, g) = ∑ d ∣ m, μ(m / d) * L(d, g)` in `ℤ`. -/
theorem mul_permCycleLengthCount_forbProdPerm_eq_sum_moebius {G : Type*} [Group G] [Fintype G]
    (g : G) {m : ℕ} (hm : 1 ≤ m) :
    ((m * Digraph.permCycleLengthCount (forbProdPerm G g) m : ℕ) : ℤ) =
      ∑ d ∈ m.divisors, ArithmeticFunction.moebius (m / d) * (forbProdFixedCount G d g : ℤ) := by
  classical
  rw [Digraph.mul_permCycleLengthCount_eq_sum_moebius (forbProdPerm G g) hm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [forbProdFixedCount_eq_card_filter]

/-- Möbius inversion cycle-length formula (field form) for `forbProdPerm`:
for `1 ≤ m` over any characteristic-zero field `R`,
`c(m, g) = (1 / m) * ∑ d ∣ m, μ(m / d) * L(d, g)`. -/
theorem permCycleLengthCount_forbProdPerm_eq_inv_mul_sum_moebius {R : Type*} [Field R]
    [CharZero R] {G : Type*} [Group G] [Fintype G] (g : G) {m : ℕ} (hm : 1 ≤ m) :
    (Digraph.permCycleLengthCount (forbProdPerm G g) m : R) =
      (1 / (m : R)) * ∑ d ∈ m.divisors,
        (ArithmeticFunction.moebius (m / d) : R) * (forbProdFixedCount G d g : R) := by
  classical
  simp_rw [forbProdFixedCount_eq_card_filter]
  exact Digraph.permCycleLengthCount_eq_inv_mul_sum_moebius (R := R) (forbProdPerm G g) hm

end CyclePeriodsAndCharacters



/-- Group isomorphisms preserve the Merrifield–Simmons index of `forbProdDigraph`. -/
theorem mulEquiv_forbProdDigraph_merrifieldSimmonsIndex {G H : Type*} [Group G] [Fintype G]
    [Group H] [Fintype H] (e : G ≃* H) (g : G) :
    (forbProdDigraph G g).merrifieldSimmonsIndex =
      (forbProdDigraph H (e g)).merrifieldSimmonsIndex := by
  refine Digraph.Iso.merrifieldSimmonsIndex_eq ⟨e.toEquiv, fun {x y} ↦ ?_⟩
  rw [forbProdDigraph_adj, forbProdDigraph_adj]
  change e x * e y = e g ↔ x * y = g
  rw [← map_mul e]
  exact e.injective.eq_iff

/-- Group isomorphisms preserve the Merrifield–Simmons index of `forbQuotDigraph`. -/
theorem mulEquiv_forbQuotDigraph_merrifieldSimmonsIndex {G H : Type*} [Group G] [Fintype G]
    [Group H] [Fintype H] (e : G ≃* H) (g : G) :
    (forbQuotDigraph G g).merrifieldSimmonsIndex =
      (forbQuotDigraph H (e g)).merrifieldSimmonsIndex := by
  refine Digraph.Iso.merrifieldSimmonsIndex_eq ⟨e.toEquiv, fun {x y} ↦ ?_⟩
  rw [forbQuotDigraph_adj, forbQuotDigraph_adj]
  change e x * (e y)⁻¹ = e g ↔ x * y⁻¹ = g
  rw [← map_inv e, ← map_mul e]
  exact e.injective.eq_iff



section ConjugacyAndFirstMoment

/-- Conjugate elements have equal product-forbiddance Merrifield–Simmons index `i(F_P(g))`. -/
theorem forbProdDigraph_merrifieldSimmonsIndex_of_isConj {G : Type*} [Group G] [Fintype G]
    {g h : G} (hconj : IsConj g h) :
    (forbProdDigraph G g).merrifieldSimmonsIndex =
      (forbProdDigraph G h).merrifieldSimmonsIndex := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  rw [← MulAut.conj_apply c g] at hc
  rw [← hc]
  exact mulEquiv_forbProdDigraph_merrifieldSimmonsIndex (MulAut.conj c) g

/-- Conjugate elements have equal quotient-forbiddance Merrifield–Simmons index `i(F_Q(g))`. -/
theorem forbQuotDigraph_merrifieldSimmonsIndex_of_isConj {G : Type*} [Group G] [Fintype G]
    {g h : G} (hconj : IsConj g h) :
    (forbQuotDigraph G g).merrifieldSimmonsIndex =
      (forbQuotDigraph G h).merrifieldSimmonsIndex := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  rw [← MulAut.conj_apply c g] at hc
  rw [← hc]
  exact mulEquiv_forbQuotDigraph_merrifieldSimmonsIndex (MulAut.conj c) g

/-- Subset-containment form of the single-element index difference:
`i(F_Q(g)) - i(F_P(g)) = #{A ⊆ G | g ∈ AA} - #{A ⊆ G | g ∈ AA⁻¹}`. -/
theorem forbQuot_sub_forbProd_merrifieldSimmonsIndex_eq_card_mem {G : Type*} [Group G]
    [Fintype G] [DecidableEq G] (g : G) :
    ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℤ) -
        ((forbProdDigraph G g).merrifieldSimmonsIndex : ℤ) =
      (#{A : Finset G | g ∈ (prodSet A)} : ℤ) - (#{A : Finset G | g ∈ (quotSet A)} : ℤ) := by
  rw [forbQuotDigraph_merrifieldSimmonsIndex_eq, forbProdDigraph_merrifieldSimmonsIndex_eq]
  have hprod : #{A : Finset G | g ∈ (prodSet A)} + #{A : Finset G | g ∉ (prodSet A)} =
      2 ^ Fintype.card G := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_finset]
  have hquot : #{A : Finset G | g ∈ (quotSet A)} + #{A : Finset G | g ∉ (quotSet A)} =
      2 ^ Fintype.card G := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_finset]
  omega

/-- Divisor-power Lucas product formula for `forbProdDigraph G g`:
`i(F_P(g)) = ∏ m ∣ 2 * orderOf g, L_m ^ c(m, g)`. -/
theorem forbProdDigraph_merrifieldSimmonsIndex_eq_prod_divisors {G : Type*} [Group G] [Fintype G]
    (g : G) :
    (forbProdDigraph G g).merrifieldSimmonsIndex =
      ∏ m ∈ (2 * orderOf g).divisors,
        Nat.lucas m ^ Digraph.permCycleLengthCount (forbProdPerm G g) m := by
  have hk : 1 ≤ 2 * orderOf g := by
    have hord : 0 < orderOf g := orderOf_pos g
    omega
  have hpow : ∀ x : G, (forbProdPerm G g)^[2 * orderOf g] x = x := fun x ↦ by
    rw [forbProdPerm_iterate_two_mul, inv_pow, pow_orderOf_eq_one, inv_one, one_mul, mul_one]
  rw [forbProdDigraph_eq_ofFun]
  exact Digraph.ofFun_merrifieldSimmonsIndex_eq_prod_divisors (forbProdPerm G g) hk hpow

/-- Single-element Lucas difference formula:
`i(F_Q(g)) - i(F_P(g)) = L_{ord(g)}^{|G|/ord(g)} - ∏ m ∣ (2 * ord(g)), L_m^{c(m, g)}`. -/
theorem forbQuot_sub_forbProd_merrifieldSimmonsIndex_eq {G : Type*} [Group G] [Fintype G]
    (g : G) :
    ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℤ) -
        ((forbProdDigraph G g).merrifieldSimmonsIndex : ℤ) =
      (Nat.lucas (orderOf g) ^ (Fintype.card G / orderOf g) : ℤ) -
        (∏ m ∈ (2 * orderOf g).divisors,
          (Nat.lucas m ^ Digraph.permCycleLengthCount (forbProdPerm G g) m : ℕ) : ℤ) := by
  rw [forbQuotDigraph_merrifieldSimmonsIndex_eq_lucas,
    forbProdDigraph_merrifieldSimmonsIndex_eq_prod_divisors]
  push_cast
  rfl

/-- Conjugacy-class formula for the first moment `M₁(G)` with an arbitrary representative map
`rep : ConjClasses G → G` satisfying `ConjClasses.mk (rep c) = c`. -/
theorem momentSum_one_eq_sum_conjClasses_rep (G : Type*) [Group G] [Fintype G]
    [Fintype (ConjClasses G)] (rep : ConjClasses G → G)
    (hrep : ∀ c, ConjClasses.mk (rep c) = c) :
    momentSum G 1 =
      ∑ c : ConjClasses G, (Nat.card c.carrier : ℤ) *
        ((Nat.lucas (orderOf (rep c)) ^ (Fintype.card G / orderOf (rep c)) : ℤ) -
          (∏ m ∈ (2 * orderOf (rep c)).divisors,
            (Nat.lucas m ^ Digraph.permCycleLengthCount (forbProdPerm G (rep c)) m : ℕ) : ℤ)) := by
  classical
  let f : G → ℤ := fun g ↦
    ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℤ) -
      ((forbProdDigraph G g).merrifieldSimmonsIndex : ℤ)
  have hf_conj : ∀ g c, ConjClasses.mk g = c → f g = f (rep c) := by
    intro g c hg
    have hmk : ConjClasses.mk g = ConjClasses.mk (rep c) := hg.trans (hrep c).symm
    have hconj : IsConj g (rep c) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
    dsimp only [f]
    rw [forbQuotDigraph_merrifieldSimmonsIndex_of_isConj hconj,
      forbProdDigraph_merrifieldSimmonsIndex_of_isConj hconj]
  rw [momentSum_one_eq]
  change ∑ g ∈ (Finset.univ : Finset G), f g = _
  rw [← Finset.sum_fiberwise_of_maps_to (g := ConjClasses.mk)
    (t := (Finset.univ : Finset (ConjClasses G))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hfiber :
      ∑ g ∈ Finset.univ.filter (fun g : G ↦ ConjClasses.mk g = c), f g =
        ∑ _g ∈ Finset.univ.filter (fun g : G ↦ ConjClasses.mk g = c), f (rep c) :=
    Finset.sum_congr rfl fun g hg ↦ hf_conj g c (Finset.mem_filter.mp hg).2
  have hcard : #{g : G | ConjClasses.mk g = c} = Nat.card c.carrier := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext g
    simp [ConjClasses.mem_carrier_iff_mk_eq]
  rw [hfiber, Finset.sum_const, nsmul_eq_mul, hcard]
  dsimp only [f]
  rw [forbQuot_sub_forbProd_merrifieldSimmonsIndex_eq]

/-- Canonical `Quotient.out` conjugacy-class formula for the first moment `M₁(G)`. -/
theorem momentSum_one_eq_sum_conjClasses (G : Type*) [Group G] [Fintype G]
    [Fintype (ConjClasses G)] :
    momentSum G 1 =
      ∑ c : ConjClasses G, (Nat.card c.carrier : ℤ) *
        ((Nat.lucas (orderOf (Quotient.out (s := IsConj.setoid G) c)) ^
            (Fintype.card G / orderOf (Quotient.out (s := IsConj.setoid G) c)) : ℤ) -
          (∏ m ∈ (2 * orderOf (Quotient.out (s := IsConj.setoid G) c)).divisors,
            (Nat.lucas m ^
              Digraph.permCycleLengthCount
                (forbProdPerm G (Quotient.out (s := IsConj.setoid G) c)) m : ℕ) : ℤ)) :=
  momentSum_one_eq_sum_conjClasses_rep G (Quotient.out (s := IsConj.setoid G)) fun c ↦ by
    let q : Quotient (IsConj.setoid G) := c
    rw [← ConjClasses.quotient_mk_eq_mk]
    exact Quotient.out_eq q

end ConjugacyAndFirstMoment

section HigherMoments

/-- Independent-set exclusion identity for `forbGenDigraph G U V`:
`i(F(U, V)) = #{A : Finset G | (∀ u ∈ U, u ∉ (prodSet A)) ∧ (∀ v ∈ V, v ∉ (quotSet A))}`. -/
theorem forbGenDigraph_merrifieldSimmonsIndex_eq {G : Type*} [Group G] [Fintype G]
    (U V : Set G)
    [DecidablePred fun A : Finset G ↦ (∀ u ∈ U, u ∉ (prodSet A)) ∧ (∀ v ∈ V, v ∉ (quotSet A))] :
    (forbGenDigraph G U V).merrifieldSimmonsIndex =
      #{A : Finset G | (∀ u ∈ U, u ∉ (prodSet A)) ∧ (∀ v ∈ V, v ∉ (quotSet A))} := by
  rw [Digraph.merrifieldSimmonsIndex_def]
  congr 1
  ext A
  simp only [Digraph.mem_indepFinsets, forbGenDigraph_adj, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_prodSet_iff, mem_quotSet_iff]
  push Not
  constructor
  · intro h
    refine ⟨fun u hu x hx y hy hxy ↦ (h hx hy).1 (hxy ▸ hu),
      fun v hv x hx y hy hxy ↦ (h hx hy).2 (hxy ▸ hv)⟩
  · rintro ⟨hU, hV⟩ x y hx hy
    exact ⟨fun hxy ↦ hU _ hxy _ hx _ hy rfl, fun hxy ↦ hV _ hxy _ hx _ hy rfl⟩

/-- Range-indexed exclusion identity for `forbGenDigraph G (Set.range g) (Set.range h)`:
`i(F(range g, range h)) = #{A : Finset G | (∀ i, g i ∉ (prodSet A)) ∧ (∀ k, h k ∉ (quotSet A))}`. -/
theorem forbGenDigraph_range_merrifieldSimmonsIndex_eq {G : Type*} [Group G] [Fintype G]
    {ι κ : Type*} (g : ι → G) (h : κ → G)
    [DecidablePred fun A : Finset G ↦ (∀ i, g i ∉ (prodSet A)) ∧ (∀ k, h k ∉ (quotSet A))] :
    (forbGenDigraph G (Set.range g) (Set.range h)).merrifieldSimmonsIndex =
      #{A : Finset G | (∀ i, g i ∉ (prodSet A)) ∧ (∀ k, h k ∉ (quotSet A))} := by
  classical
  rw [forbGenDigraph_merrifieldSimmonsIndex_eq]
  congr 1
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.forall_mem_range]

private lemma prod_ite_notMem_prodSet_mul_quotSet {G : Type*} [Group G]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Finset G) (g : ι → G) (h : κ → G) :
    (∏ i : ι, (by classical exact if g i ∉ (prodSet A) then (1 : ℤ) else 0)) *
        (∏ k : κ, (by classical exact if h k ∉ (quotSet A) then (1 : ℤ) else 0)) =
      by classical exact
        if (∀ i, g i ∉ (prodSet A)) ∧ (∀ k, h k ∉ (quotSet A)) then (1 : ℤ) else 0 := by
  classical
  have hP : (∏ i : ι, (if g i ∉ (prodSet A) then (1 : ℤ) else 0)) =
      if ∀ i, g i ∉ (prodSet A) then (1 : ℤ) else 0 := by
    by_cases hp : ∀ i, g i ∉ (prodSet A)
    · rw [ite_eq_left hp]
      exact Finset.prod_eq_one fun i _ ↦ ite_eq_left (hp i)
    · rw [ite_eq_right hp]
      rw [not_forall] at hp
      obtain ⟨i₀, hi₀⟩ := hp
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
  have hQ : (∏ k : κ, (if h k ∉ (quotSet A) then (1 : ℤ) else 0)) =
      if ∀ k, h k ∉ (quotSet A) then (1 : ℤ) else 0 := by
    by_cases hq : ∀ k, h k ∉ (quotSet A)
    · rw [ite_eq_left hq]
      exact Finset.prod_eq_one fun k _ ↦ ite_eq_left (hq k)
    · rw [ite_eq_right hq]
      rw [not_forall] at hq
      obtain ⟨k₀, hk₀⟩ := hq
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right hk₀)
  rw [hP, hQ]
  split_ifs <;> simp_all

/-- Generalized higher-moment formula via `forbGenDigraph`: for all `r : ℕ`,
`M_r(G) = ∑ j = 0..r, C(r, j) * (-1)^(r - j) * ∑ g : Fin (r - j) → G, ∑ h : Fin j → G,
  i(F(range g, range h))`. -/
theorem momentSum_eq_sum_forbGenDigraph (G : Type*) [Group G] [Fintype G] (r : ℕ) :
    momentSum G r =
      ∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℤ) * (-1 : ℤ) ^ (r - j) *
          ∑ g : Fin (r - j) → G, ∑ h : Fin j → G,
            ((forbGenDigraph G (Set.range g) (Set.range h)).merrifieldSimmonsIndex : ℤ) := by
  classical
  let indP : Finset G → G → ℤ := fun A x ↦ if x ∉ (prodSet A) then 1 else 0
  let indQ : Finset G → G → ℤ := fun A x ↦ if x ∉ (quotSet A) then 1 else 0
  let pbar : Finset G → ℤ := fun A ↦ ∑ g : G, indP A g
  let qbar : Finset G → ℤ := fun A ↦ ∑ h : G, indQ A h
  have hpbar : ∀ A : Finset G, pbar A = (Fintype.card G : ℤ) - ((prodSet A).card : ℤ) := fun A ↦ by
    dsimp only [pbar, indP]
    have hsum : (∑ g : G, if g ∉ (prodSet A) then (1 : ℤ) else 0) =
        (#{g : G | g ∉ (prodSet A)} : ℤ) := by simp
    have hpart : #{g : G | g ∈ (prodSet A)} + #{g : G | g ∉ (prodSet A)} = Fintype.card G := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
    have hmem : #{g : G | g ∈ (prodSet A)} = (prodSet A).card := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    omega
  have hqbar : ∀ A : Finset G, qbar A = (Fintype.card G : ℤ) - ((quotSet A).card : ℤ) := fun A ↦ by
    dsimp only [qbar, indQ]
    have hsum : (∑ h : G, if h ∉ (quotSet A) then (1 : ℤ) else 0) =
        (#{h : G | h ∉ (quotSet A)} : ℤ) := by simp
    have hpart : #{h : G | h ∈ (quotSet A)} + #{h : G | h ∉ (quotSet A)} = Fintype.card G := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
    have hmem : #{h : G | h ∈ (quotSet A)} = (quotSet A).card := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    omega
  have hdiff : ∀ A : Finset G, (prodQuotDiff A) = qbar A - pbar A := fun A ↦ by
    rw [prodQuotDiff_def, hpbar A, hqbar A]
    ring
  have hexp : ∀ A : Finset G, (prodQuotDiff A) ^ r =
      ∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℤ) * (-1 : ℤ) ^ (r - j) *
          ∑ g : Fin (r - j) → G, ∑ h : Fin j → G,
            if (∀ i, g i ∉ (prodSet A)) ∧ (∀ k, h k ∉ (quotSet A)) then (1 : ℤ) else 0 := by
    intro A
    rw [hdiff A, sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpowP : pbar A ^ (r - j) =
        ∑ g : Fin (r - j) → G, ∏ i : Fin (r - j), indP A (g i) := by
      dsimp only [pbar]
      rw [Finset.sum_pow', Fintype.piFinset_univ]
    have hpowQ : qbar A ^ j = ∑ h : Fin j → G, ∏ k : Fin j, indQ A (h k) := by
      dsimp only [qbar]
      rw [Finset.sum_pow', Fintype.piFinset_univ]
    rw [neg_eq_neg_one_mul, mul_pow, hpowQ, hpowP]
    calc
      (∑ h : Fin j → G, ∏ k : Fin j, indQ A (h k)) *
          ((-1 : ℤ) ^ (r - j) * ∑ g : Fin (r - j) → G, ∏ i : Fin (r - j), indP A (g i)) *
          (r.choose j : ℤ)
        = (r.choose j : ℤ) * (-1 : ℤ) ^ (r - j) *
            ((∑ g : Fin (r - j) → G, ∏ i : Fin (r - j), indP A (g i)) *
              (∑ h : Fin j → G, ∏ k : Fin j, indQ A (h k))) := by ring
      _ = (r.choose j : ℤ) * (-1 : ℤ) ^ (r - j) *
            ∑ g : Fin (r - j) → G, ∑ h : Fin j → G,
              (∏ i : Fin (r - j), indP A (g i)) * (∏ k : Fin j, indQ A (h k)) := by
          rw [Finset.sum_mul_sum]
      _ = (r.choose j : ℤ) * (-1 : ℤ) ^ (r - j) *
            ∑ g : Fin (r - j) → G, ∑ h : Fin j → G,
              if (∀ i, g i ∉ (prodSet A)) ∧ (∀ k, h k ∉ (quotSet A)) then (1 : ℤ) else 0 := by
          congr 1
          refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
          convert prod_ite_notMem_prodSet_mul_quotSet A g h
  rw [momentSum_def]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [forbGenDigraph_range_merrifieldSimmonsIndex_eq]
  simp

end HigherMoments

section Witnesses

private lemma permCycleLengthCount_zero {V : Type*} [Fintype V] (σ : Equiv.Perm V) :
    Digraph.permCycleLengthCount σ 0 = 0 := by
  classical
  rw [Digraph.permCycleLengthCount_eq_card_filter, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro c _ hc
  have hpos : 0 < Fintype.card
      {v : V | Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) V) v = c} :=
    Fintype.card_pos_iff.mpr ⟨⟨c.out, c.out_eq⟩⟩
  omega

private lemma permCycleLengthCount_forbProdPerm_of_mulEquiv {G H : Type*} [Group G] [Fintype G]
    [Group H] [Fintype H] (e : G ≃* H) (g : G) (m : ℕ) :
    Digraph.permCycleLengthCount (forbProdPerm H (e g)) m =
      Digraph.permCycleLengthCount (forbProdPerm G g) m := by
  classical
  have hcomm : ∀ x : G, e (forbProdPerm G g x) = forbProdPerm H (e g) (e x) := fun x ↦ by
    simp [forbProdPerm_apply, map_mul, map_inv]
  have hit : ∀ (n : ℕ) (x : G),
      e ((forbProdPerm G g)^[n] x) = (forbProdPerm H (e g))^[n] (e x) := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hcomm, ih]
  have hper : ∀ x : G,
      Function.minimalPeriod (forbProdPerm H (e g)) (e x) =
        Function.minimalPeriod (forbProdPerm G g) x := by
    intro x
    have hiff : ∀ n : ℕ, Function.IsPeriodicPt (forbProdPerm H (e g)) n (e x) ↔
        Function.IsPeriodicPt (forbProdPerm G g) n x := fun n ↦ by
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← hit n x]
      exact e.injective.eq_iff
    refine Nat.dvd_antisymm ?_ ?_
    · exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mp
        ((hiff _).mpr (Function.isPeriodicPt_minimalPeriod _ x))
    · exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mp
        ((hiff _).mp (Function.isPeriodicPt_minimalPeriod _ (e x)))
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [permCycleLengthCount_zero, permCycleLengthCount_zero]
  · have h1 := Digraph.mul_permCycleLengthCount_eq (forbProdPerm H (e g)) m
    have h2 := Digraph.mul_permCycleLengthCount_eq (forbProdPerm G g) m
    have hcard :
        #{y : H | Function.minimalPeriod (forbProdPerm H (e g)) y = m} =
          #{x : G | Function.minimalPeriod (forbProdPerm G g) x = m} := by
      refine Finset.card_bij (fun y _ ↦ e.symm y) (fun y hy ↦ ?_)
        (fun _ _ _ _ h ↦ e.symm.injective h) (fun x hx ↦ ⟨e x, ?_, e.symm_apply_apply x⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have hx' := hper (e.symm y)
        rw [e.apply_symm_apply] at hx'
        exact hx'.symm.trans hy
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact (hper x).trans hx
    rw [hcard, ← h2] at h1
    exact Nat.eq_of_mul_eq_mul_left hm h1

private lemma moebius_six : ArithmeticFunction.moebius 6 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide),
    ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three]
  norm_num

private lemma cycleCount_one_eq_of_fixedCount {G : Type*} [Group G] [Fintype G] (g : G)
    {n₁ : ℕ} (h₁ : forbProdFixedCount G 1 g = n₁) :
    Digraph.permCycleLengthCount (forbProdPerm G g) 1 = n₁ := by
  have h := mul_permCycleLengthCount_forbProdPerm_eq_sum_moebius g (m := 1) (by decide)
  rw [show (1 : ℕ).divisors = {1} from by decide, Finset.sum_singleton, Nat.div_self (by decide),
    ArithmeticFunction.moebius_apply_one, h₁] at h
  omega

private lemma cycleCount_two_eq_of_fixedCount {G : Type*} [Group G] [Fintype G] (g : G)
    {n₁ n₂ : ℕ} (h₁ : forbProdFixedCount G 1 g = n₁) (h₂ : forbProdFixedCount G 2 g = n₂) :
    2 * Digraph.permCycleLengthCount (forbProdPerm G g) 2 = n₂ - n₁ := by
  have h := mul_permCycleLengthCount_forbProdPerm_eq_sum_moebius g (m := 2) (by decide)
  rw [show (2 : ℕ).divisors = {1, 2} from by decide, Finset.sum_pair (by decide),
    show (2 / 1 : ℕ) = 2 from rfl, show (2 / 2 : ℕ) = 1 from rfl,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_one, h₁, h₂] at h
  omega

private lemma cycleCount_three_eq_of_fixedCount {G : Type*} [Group G] [Fintype G] (g : G)
    {n₁ n₃ : ℕ} (h₁ : forbProdFixedCount G 1 g = n₁) (h₃ : forbProdFixedCount G 3 g = n₃) :
    3 * Digraph.permCycleLengthCount (forbProdPerm G g) 3 = n₃ - n₁ := by
  have h := mul_permCycleLengthCount_forbProdPerm_eq_sum_moebius g (m := 3) (by decide)
  rw [show (3 : ℕ).divisors = {1, 3} from by decide, Finset.sum_pair (by decide),
    show (3 / 1 : ℕ) = 3 from rfl, show (3 / 3 : ℕ) = 1 from rfl,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three,
    ArithmeticFunction.moebius_apply_one, h₁, h₃] at h
  omega

private lemma cycleCount_four_eq_of_fixedCount {G : Type*} [Group G] [Fintype G] (g : G)
    {n₂ n₄ : ℕ} (h₂ : forbProdFixedCount G 2 g = n₂) (h₄ : forbProdFixedCount G 4 g = n₄) :
    4 * Digraph.permCycleLengthCount (forbProdPerm G g) 4 = n₄ - n₂ := by
  have hm4 : ArithmeticFunction.moebius 4 = 0 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl,
      ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by decide : 2 ≠ 0),
      ite_eq_right (by decide : (2 : ℕ) ≠ 1)]
  have h := mul_permCycleLengthCount_forbProdPerm_eq_sum_moebius g (m := 4) (by decide)
  rw [show (4 : ℕ).divisors = {1, 2, 4} from by decide] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at h
  rw [show (4 / 1 : ℕ) = 4 from rfl, show (4 / 2 : ℕ) = 2 from rfl,
    show (4 / 4 : ℕ) = 1 from rfl, hm4, ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_one, h₂, h₄] at h
  omega

private lemma cycleCount_six_eq_of_fixedCount {G : Type*} [Group G] [Fintype G] (g : G)
    {n₁ n₂ n₃ n₆ : ℕ} (h₁ : forbProdFixedCount G 1 g = n₁)
    (h₂ : forbProdFixedCount G 2 g = n₂) (h₃ : forbProdFixedCount G 3 g = n₃)
    (h₆ : forbProdFixedCount G 6 g = n₆) :
    6 * Digraph.permCycleLengthCount (forbProdPerm G g) 6 = n₆ + n₁ - (n₂ + n₃) := by
  have h := mul_permCycleLengthCount_forbProdPerm_eq_sum_moebius g (m := 6) (by decide)
  rw [show (6 : ℕ).divisors = {1, 2, 3, 6} from by decide] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at h
  rw [show (6 / 1 : ℕ) = 6 from rfl, show (6 / 2 : ℕ) = 3 from rfl,
    show (6 / 3 : ℕ) = 2 from rfl, show (6 / 6 : ℕ) = 1 from rfl,
    moebius_six, ArithmeticFunction.moebius_apply_prime Nat.prime_three,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_one, h₁, h₂, h₃, h₆] at h
  omega

private def dihedralThreeClassIdx : DihedralGroup 3 → Fin 3
  | .r 0 => 0
  | .r 1 => 1
  | .r 2 => 1
  | .sr _ => 2

private lemma dihedralThreeClassIdx_conj {x y : DihedralGroup 3} (h : IsConj x y) :
    dihedralThreeClassIdx x = dihedralThreeClassIdx y := by
  fin_cases x <;> fin_cases y <;> revert h <;> decide

private noncomputable def dihedralThreeConjClassesEquiv :
    ConjClasses (DihedralGroup 3) ≃ Fin 3 where
  toFun := Quotient.lift dihedralThreeClassIdx fun _ _ h ↦ dihedralThreeClassIdx_conj h
  invFun
    | 0 => ConjClasses.mk (DihedralGroup.r 0)
    | 1 => ConjClasses.mk (DihedralGroup.r 1)
    | 2 => ConjClasses.mk (DihedralGroup.sr 0)
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
    change (match dihedralThreeClassIdx x with
      | 0 => ConjClasses.mk (DihedralGroup.r 0)
      | 1 => ConjClasses.mk (DihedralGroup.r 1)
      | 2 => ConjClasses.mk (DihedralGroup.sr 0)) = ConjClasses.mk x
    fin_cases x <;> exact ConjClasses.mk_eq_mk_iff_isConj.mpr (by decide)
  right_inv i := by fin_cases i <;> rfl

private noncomputable def dihedralThreeRep :
    ConjClasses (DihedralGroup 3) → DihedralGroup 3 := fun c ↦
  match dihedralThreeConjClassesEquiv c with
  | 0 => DihedralGroup.r 0
  | 1 => DihedralGroup.r 1
  | 2 => DihedralGroup.sr 0

private lemma dihedralThreeRep_mk (c : ConjClasses (DihedralGroup 3)) :
    ConjClasses.mk (dihedralThreeRep c) = c := by
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
  have heq : dihedralThreeConjClassesEquiv (ConjClasses.mk x) = dihedralThreeClassIdx x := rfl
  rw [dihedralThreeRep, heq]
  fin_cases x <;> exact ConjClasses.mk_eq_mk_iff_isConj.mpr (by decide)

/-- Concrete verification on `Multiplicative (ZMod 3)`: fixed-point counts, Möbius cycle counts,
and evaluation of `momentSum (Multiplicative (ZMod 3)) 1 = 0` via
`momentSum_one_eq_sum_conjClasses_rep`. -/
theorem multiplicative_zmod_three_charFormula_witness :
    let e : Multiplicative (ZMod 3) := 1
    let a : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
    forbProdFixedCount (Multiplicative (ZMod 3)) 1 e = 1 ∧
      forbProdFixedCount (Multiplicative (ZMod 3)) 2 e = 3 ∧
      forbProdFixedCount (Multiplicative (ZMod 3)) 1 a = 1 ∧
      forbProdFixedCount (Multiplicative (ZMod 3)) 2 a = 3 ∧
      forbProdFixedCount (Multiplicative (ZMod 3)) 3 a = 1 ∧
      forbProdFixedCount (Multiplicative (ZMod 3)) 6 a = 3 ∧
      Digraph.permCycleLengthCount (forbProdPerm (Multiplicative (ZMod 3)) a) 1 = 1 ∧
      Digraph.permCycleLengthCount (forbProdPerm (Multiplicative (ZMod 3)) a) 2 = 1 ∧
      Digraph.permCycleLengthCount (forbProdPerm (Multiplicative (ZMod 3)) a) 3 = 0 ∧
      Digraph.permCycleLengthCount (forbProdPerm (Multiplicative (ZMod 3)) a) 6 = 0 ∧
      momentSum (Multiplicative (ZMod 3)) 1 = 0 := by
  classical
  intro e a
  have hf1e : forbProdFixedCount (Multiplicative (ZMod 3)) 1 e = 1 := by
    rw [forbProdFixedCount_eq_card_filter]; decide
  have hf2e : forbProdFixedCount (Multiplicative (ZMod 3)) 2 e = 3 := by
    rw [forbProdFixedCount_eq_card_filter]; decide
  have hf1a : forbProdFixedCount (Multiplicative (ZMod 3)) 1 a = 1 := by
    rw [forbProdFixedCount_eq_card_filter]; decide
  have hf2a : forbProdFixedCount (Multiplicative (ZMod 3)) 2 a = 3 := by
    rw [forbProdFixedCount_eq_card_filter]; decide
  have hf3a : forbProdFixedCount (Multiplicative (ZMod 3)) 3 a = 1 := by
    rw [forbProdFixedCount_eq_card_filter]; decide
  have hf6a : forbProdFixedCount (Multiplicative (ZMod 3)) 6 a = 3 := by
    rw [forbProdFixedCount_eq_card_filter]; decide
  have hc1a : Digraph.permCycleLengthCount (forbProdPerm (Multiplicative (ZMod 3)) a) 1 = 1 :=
    cycleCount_one_eq_of_fixedCount a hf1a
  have hc2a : Digraph.permCycleLengthCount (forbProdPerm (Multiplicative (ZMod 3)) a) 2 = 1 := by
    have h := cycleCount_two_eq_of_fixedCount a hf1a hf2a; omega
  have hc3a : Digraph.permCycleLengthCount (forbProdPerm (Multiplicative (ZMod 3)) a) 3 = 0 := by
    have h := cycleCount_three_eq_of_fixedCount a hf1a hf3a; omega
  have hc6a : Digraph.permCycleLengthCount (forbProdPerm (Multiplicative (ZMod 3)) a) 6 = 0 := by
    have h := cycleCount_six_eq_of_fixedCount a hf1a hf2a hf3a hf6a; omega
  have hmom : momentSum (Multiplicative (ZMod 3)) 1 = 0 := by
    have hrep := momentSum_one_eq_sum_conjClasses_rep (Multiplicative (ZMod 3))
      (fun c ↦ (ConjClasses.mkEquiv (α := Multiplicative (ZMod 3))).symm c)
      (fun c ↦ (ConjClasses.mkEquiv (α := Multiplicative (ZMod 3))).apply_symm_apply c)
    rw [hrep, ← Equiv.sum_comp (ConjClasses.mkEquiv (α := Multiplicative (ZMod 3)))]
    have hcard : ∀ x : Multiplicative (ZMod 3),
        Nat.card (ConjClasses.mk x).carrier = 1 := fun x ↦ by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun y : Multiplicative (ZMod 3) ↦
          y ∈ (ConjClasses.mk x).carrier) = {x} := by
        ext y
        simp [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_injective.eq_iff]
      rw [hfilt, Finset.card_singleton]
    have hc1e : Digraph.permCycleLengthCount (forbProdPerm (Multiplicative (ZMod 3)) e) 1 = 1 :=
      cycleCount_one_eq_of_fixedCount e hf1e
    have hc2e : Digraph.permCycleLengthCount (forbProdPerm (Multiplicative (ZMod 3)) e) 2 = 1 := by
      have h := cycleCount_two_eq_of_fixedCount e hf1e hf2e; omega
    let invAut : Multiplicative (ZMod 3) ≃* Multiplicative (ZMod 3) :=
      { toFun := Inv.inv
        invFun := Inv.inv
        left_inv := inv_inv
        right_inv := inv_inv
        map_mul' := mul_inv }
    have hinv_a : invAut a = Multiplicative.ofAdd (2 : ZMod 3) := by decide
    have hc_b : ∀ m, Digraph.permCycleLengthCount
        (forbProdPerm (Multiplicative (ZMod 3)) (Multiplicative.ofAdd (2 : ZMod 3))) m =
        Digraph.permCycleLengthCount (forbProdPerm (Multiplicative (ZMod 3)) a) m := fun m ↦ by
      rw [← hinv_a]
      exact permCycleLengthCount_forbProdPerm_of_mulEquiv invAut a m
    have hord_e : orderOf e = 1 := orderOf_one
    have hord_a : orderOf a = 3 := by
      rw [show a = Multiplicative.ofAdd (1 : ZMod 3) from rfl,
        orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    have hord_b : orderOf (Multiplicative.ofAdd (2 : ZMod 3)) = 3 := by
      rw [← hinv_a, invAut.orderOf_eq, hord_a]
    have hcardG : Fintype.card (Multiplicative (ZMod 3)) = 3 := by
      rw [Fintype.card_multiplicative, ZMod.card]
    have hmk : ∀ x : Multiplicative (ZMod 3),
        (ConjClasses.mkEquiv (α := Multiplicative (ZMod 3))) x = ConjClasses.mk x := fun _ ↦ rfl
    have hmk_symm : ∀ x : Multiplicative (ZMod 3),
        (ConjClasses.mkEquiv (α := Multiplicative (ZMod 3))).symm (ConjClasses.mk x) = x :=
      fun x ↦ (ConjClasses.mkEquiv (α := Multiplicative (ZMod 3))).symm_apply_apply x
    simp only [hmk, hmk_symm]
    have hL3 : Nat.lucas 3 = 4 := by
      rw [show 3 = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
    have huniv : (Finset.univ : Finset (Multiplicative (ZMod 3))) =
        {e, a, Multiplicative.ofAdd (2 : ZMod 3)} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rw [hcard e, hcard a, hcard (Multiplicative.ofAdd 2), hord_e, hord_a, hord_b, hcardG]
    simp only [show (2 * 1 : ℕ).divisors = {1, 2} from by decide,
      show (2 * 3 : ℕ).divisors = {1, 2, 3, 6} from by decide,
      Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), hc1e, hc2e, hc_b]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, hc1a, hc2a, hc3a,
      hc6a]
    rw [Nat.lucas_one, Nat.lucas_two, hL3]
    norm_num
  exact ⟨hf1e, hf2e, hf1a, hf2a, hf3a, hf6a, hc1a, hc2a, hc3a, hc6a, hmom⟩

/-- Concrete verification on `DihedralGroup 3` (`S₃`): exact fixed-point counts and Möbius cycle
multiplicities for all three conjugacy class representatives `r 0`, `r 1`, and `sr 0`. -/
theorem dihedral_three_forbProdPerm_witness :
    let g0 : DihedralGroup 3 := DihedralGroup.r 0
    let g1 : DihedralGroup 3 := DihedralGroup.r 1
    let g2 : DihedralGroup 3 := DihedralGroup.sr 0
    (forbProdFixedCount (DihedralGroup 3) 1 g0 = 4 ∧
      forbProdFixedCount (DihedralGroup 3) 2 g0 = 6 ∧
      Digraph.permCycleLengthCount (forbProdPerm (DihedralGroup 3) g0) 1 = 4 ∧
      Digraph.permCycleLengthCount (forbProdPerm (DihedralGroup 3) g0) 2 = 1) ∧
    (forbProdFixedCount (DihedralGroup 3) 1 g1 = 1 ∧
      forbProdFixedCount (DihedralGroup 3) 2 g1 = 3 ∧
      forbProdFixedCount (DihedralGroup 3) 3 g1 = 4 ∧
      forbProdFixedCount (DihedralGroup 3) 6 g1 = 6 ∧
      Digraph.permCycleLengthCount (forbProdPerm (DihedralGroup 3) g1) 1 = 1 ∧
      Digraph.permCycleLengthCount (forbProdPerm (DihedralGroup 3) g1) 2 = 1 ∧
      Digraph.permCycleLengthCount (forbProdPerm (DihedralGroup 3) g1) 3 = 1 ∧
      Digraph.permCycleLengthCount (forbProdPerm (DihedralGroup 3) g1) 6 = 0) ∧
    (forbProdFixedCount (DihedralGroup 3) 1 g2 = 0 ∧
      forbProdFixedCount (DihedralGroup 3) 2 g2 = 2 ∧
      forbProdFixedCount (DihedralGroup 3) 4 g2 = 6 ∧
      Digraph.permCycleLengthCount (forbProdPerm (DihedralGroup 3) g2) 1 = 0 ∧
      Digraph.permCycleLengthCount (forbProdPerm (DihedralGroup 3) g2) 2 = 1 ∧
      Digraph.permCycleLengthCount (forbProdPerm (DihedralGroup 3) g2) 4 = 1) := by
  intro g0 g1 g2
  have hf1_0 : forbProdFixedCount (DihedralGroup 3) 1 g0 = 4 := by
    rw [forbProdFixedCount_eq_card_filter]; decide
  have hf2_0 : forbProdFixedCount (DihedralGroup 3) 2 g0 = 6 := by
    rw [forbProdFixedCount_eq_card_filter]; decide
  have hc1_0 : Digraph.permCycleLengthCount (forbProdPerm (DihedralGroup 3) g0) 1 = 4 :=
    cycleCount_one_eq_of_fixedCount g0 hf1_0
  have hc2_0 : Digraph.permCycleLengthCount (forbProdPerm (DihedralGroup 3) g0) 2 = 1 := by
    have h := cycleCount_two_eq_of_fixedCount g0 hf1_0 hf2_0; omega
  have hf1_1 : forbProdFixedCount (DihedralGroup 3) 1 g1 = 1 := by
    rw [forbProdFixedCount_eq_card_filter]; decide
  have hf2_1 : forbProdFixedCount (DihedralGroup 3) 2 g1 = 3 := by
    rw [forbProdFixedCount_eq_card_filter]; decide
  have hf3_1 : forbProdFixedCount (DihedralGroup 3) 3 g1 = 4 := by
    rw [forbProdFixedCount_eq_card_filter]; decide
  have hf6_1 : forbProdFixedCount (DihedralGroup 3) 6 g1 = 6 := by
    rw [forbProdFixedCount_eq_card_filter]; decide
  have hc1_1 : Digraph.permCycleLengthCount (forbProdPerm (DihedralGroup 3) g1) 1 = 1 :=
    cycleCount_one_eq_of_fixedCount g1 hf1_1
  have hc2_1 : Digraph.permCycleLengthCount (forbProdPerm (DihedralGroup 3) g1) 2 = 1 := by
    have h := cycleCount_two_eq_of_fixedCount g1 hf1_1 hf2_1; omega
  have hc3_1 : Digraph.permCycleLengthCount (forbProdPerm (DihedralGroup 3) g1) 3 = 1 := by
    have h := cycleCount_three_eq_of_fixedCount g1 hf1_1 hf3_1; omega
  have hc6_1 : Digraph.permCycleLengthCount (forbProdPerm (DihedralGroup 3) g1) 6 = 0 := by
    have h := cycleCount_six_eq_of_fixedCount g1 hf1_1 hf2_1 hf3_1 hf6_1; omega
  have hf1_2 : forbProdFixedCount (DihedralGroup 3) 1 g2 = 0 := by
    rw [forbProdFixedCount_eq_card_filter]; decide
  have hf2_2 : forbProdFixedCount (DihedralGroup 3) 2 g2 = 2 := by
    rw [forbProdFixedCount_eq_card_filter]; decide
  have hf4_2 : forbProdFixedCount (DihedralGroup 3) 4 g2 = 6 := by
    rw [forbProdFixedCount_eq_card_filter]; decide
  have hc1_2 : Digraph.permCycleLengthCount (forbProdPerm (DihedralGroup 3) g2) 1 = 0 :=
    cycleCount_one_eq_of_fixedCount g2 hf1_2
  have hc2_2 : Digraph.permCycleLengthCount (forbProdPerm (DihedralGroup 3) g2) 2 = 1 := by
    have h := cycleCount_two_eq_of_fixedCount g2 hf1_2 hf2_2; omega
  have hc4_2 : Digraph.permCycleLengthCount (forbProdPerm (DihedralGroup 3) g2) 4 = 1 := by
    have h := cycleCount_four_eq_of_fixedCount g2 hf2_2 hf4_2; omega
  exact ⟨⟨hf1_0, hf2_0, hc1_0, hc2_0⟩,
    ⟨hf1_1, hf2_1, hf3_1, hf6_1, hc1_1, hc2_1, hc3_1, hc6_1⟩,
    ⟨hf1_2, hf2_2, hf4_2, hc1_2, hc2_2, hc4_2⟩⟩

/-- Concrete verification of `momentSum_one_eq_sum_conjClasses` on `DihedralGroup 3`:
the three conjugacy classes contribute `-2 + 8 + 18 = 24`, so `momentSum (DihedralGroup 3) 1 = 24`.
-/
theorem dihedral_three_momentSum_one_conjClasses_witness :
    momentSum (DihedralGroup 3) 1 = 24 ∧
      (∑ c : ConjClasses (DihedralGroup 3), (Nat.card c.carrier : ℤ) *
        ((Nat.lucas (orderOf (Quotient.out (s := IsConj.setoid (DihedralGroup 3)) c)) ^
            (Fintype.card (DihedralGroup 3) /
              orderOf (Quotient.out (s := IsConj.setoid (DihedralGroup 3)) c)) : ℤ) -
          (∏ m ∈ (2 * orderOf (Quotient.out (s := IsConj.setoid (DihedralGroup 3)) c)).divisors,
            (Nat.lucas m ^
              Digraph.permCycleLengthCount
                (forbProdPerm (DihedralGroup 3)
                  (Quotient.out (s := IsConj.setoid (DihedralGroup 3)) c)) m : ℕ) : ℤ))) = 24 := by
  classical
  have hcw := dihedral_three_forbProdPerm_witness
  set g0 : DihedralGroup 3 := DihedralGroup.r 0
  set g1 : DihedralGroup 3 := DihedralGroup.r 1
  set g2 : DihedralGroup 3 := DihedralGroup.sr 0
  have hcard0 : Nat.card (ConjClasses.mk g0).carrier = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun y : DihedralGroup 3 ↦
        y ∈ (ConjClasses.mk g0).carrier) = {g0} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ConjClasses.mem_carrier_iff_mk_eq,
        ConjClasses.mk_eq_mk_iff_isConj, Finset.mem_singleton]
      fin_cases y <;> decide
    rw [hfilt, Finset.card_singleton]
  have hcard1 : Nat.card (ConjClasses.mk g1).carrier = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun y : DihedralGroup 3 ↦
        y ∈ (ConjClasses.mk g1).carrier) = {DihedralGroup.r 1, DihedralGroup.r 2} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ConjClasses.mem_carrier_iff_mk_eq,
        ConjClasses.mk_eq_mk_iff_isConj, Finset.mem_insert, Finset.mem_singleton]
      fin_cases y <;> decide
    rw [hfilt, Finset.card_pair (by decide)]
  have hcard2 : Nat.card (ConjClasses.mk g2).carrier = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun y : DihedralGroup 3 ↦
        y ∈ (ConjClasses.mk g2).carrier) =
          {DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.sr 2} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ConjClasses.mem_carrier_iff_mk_eq,
        ConjClasses.mk_eq_mk_iff_isConj, Finset.mem_insert, Finset.mem_singleton]
      fin_cases y <;> decide
    rw [hfilt]
    decide
  have hord0 : orderOf g0 = 1 := orderOf_one
  have hord1 : orderOf g1 = 3 := DihedralGroup.orderOf_r_one
  have hord2 : orderOf g2 = 2 := DihedralGroup.orderOf_sr 0
  have hcardG : Fintype.card (DihedralGroup 3) = 6 := DihedralGroup.card
  have hL3 : Nat.lucas 3 = 4 := by
    rw [show 3 = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
  have hL4 : Nat.lucas 4 = 7 := by
    rw [show 4 = 2 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_two, hL3]
  have hm1 : momentSum (DihedralGroup 3) 1 = 24 := by
    rw [momentSum_one_eq_sum_conjClasses_rep (DihedralGroup 3) dihedralThreeRep dihedralThreeRep_mk]
    rw [← Equiv.sum_comp dihedralThreeConjClassesEquiv.symm]
    rw [Fin.sum_univ_three]
    dsimp only [dihedralThreeRep]
    simp only [Equiv.apply_symm_apply]
    change (Nat.card (ConjClasses.mk g0).carrier : ℤ) *
        ((Nat.lucas (orderOf g0) ^ (Fintype.card (DihedralGroup 3) / orderOf g0) : ℤ) -
          (∏ m ∈ (2 * orderOf g0).divisors,
            (Nat.lucas m ^ Digraph.permCycleLengthCount (forbProdPerm (DihedralGroup 3) g0) m :
              ℕ) : ℤ)) +
      (Nat.card (ConjClasses.mk g1).carrier : ℤ) *
        ((Nat.lucas (orderOf g1) ^ (Fintype.card (DihedralGroup 3) / orderOf g1) : ℤ) -
          (∏ m ∈ (2 * orderOf g1).divisors,
            (Nat.lucas m ^ Digraph.permCycleLengthCount (forbProdPerm (DihedralGroup 3) g1) m :
              ℕ) : ℤ)) +
      (Nat.card (ConjClasses.mk g2).carrier : ℤ) *
        ((Nat.lucas (orderOf g2) ^ (Fintype.card (DihedralGroup 3) / orderOf g2) : ℤ) -
          (∏ m ∈ (2 * orderOf g2).divisors,
            (Nat.lucas m ^ Digraph.permCycleLengthCount (forbProdPerm (DihedralGroup 3) g2) m :
              ℕ) : ℤ)) = 24
    rw [hcard0, hcard1, hcard2, hord0, hord1, hord2, hcardG]
    simp only [show (2 * 1 : ℕ).divisors = {1, 2} from by decide,
      show (2 * 3 : ℕ).divisors = {1, 2, 3, 6} from by decide,
      show (2 * 2 : ℕ).divisors = {1, 2, 4} from by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
    rw [hcw.1.2.2.1, hcw.1.2.2.2, hcw.2.1.2.2.2.2.1, hcw.2.1.2.2.2.2.2.1, hcw.2.1.2.2.2.2.2.2.1,
      hcw.2.1.2.2.2.2.2.2.2, hcw.2.2.2.2.2.1, hcw.2.2.2.2.2.2.1, hcw.2.2.2.2.2.2.2]
    rw [Nat.lucas_one, Nat.lucas_two, hL3, hL4]
    norm_num
  refine ⟨hm1, ?_⟩
  rw [← momentSum_one_eq_sum_conjClasses (DihedralGroup 3)]
  exact hm1

/-- Concrete verification of `momentSum_eq_sum_forbGenDigraph` on
`Multiplicative (ZMod 3)` at `r = 0` (`M_0 = 8`) and `r = 1` (`M_1 = 0`). -/
theorem multiplicative_zmod_three_higherMoment_witness :
    momentSum (Multiplicative (ZMod 3)) 0 = 8 ∧
      momentSum (Multiplicative (ZMod 3)) 1 = 0 ∧
      (∑ j ∈ Finset.range 1, ((0 : ℕ).choose j : ℤ) * (-1 : ℤ) ^ (0 - j) *
        ∑ g : Fin (0 - j) → Multiplicative (ZMod 3),
          ∑ h : Fin j → Multiplicative (ZMod 3),
            ((forbGenDigraph (Multiplicative (ZMod 3))
              (Set.range g) (Set.range h)).merrifieldSimmonsIndex : ℤ)) = 8 ∧
      (∑ j ∈ Finset.range 2, ((1 : ℕ).choose j : ℤ) * (-1 : ℤ) ^ (1 - j) *
        ∑ g : Fin (1 - j) → Multiplicative (ZMod 3),
          ∑ h : Fin j → Multiplicative (ZMod 3),
            ((forbGenDigraph (Multiplicative (ZMod 3))
              (Set.range g) (Set.range h)).merrifieldSimmonsIndex : ℤ)) = 0 := by
  have hm0 : momentSum (Multiplicative (ZMod 3)) 0 = 8 := by
    rw [momentSum_zero, Fintype.card_multiplicative, ZMod.card]
    norm_num
  have hm1_direct : momentSum (Multiplicative (ZMod 3)) 1 = 0 := by
    rw [momentSum_def]
    simp_rw [pow_one, prodQuotDiff_def, prodSet_def, quotSet_def]
    decide
  have hrhs0 : (∑ j ∈ Finset.range 1, ((0 : ℕ).choose j : ℤ) * (-1 : ℤ) ^ (0 - j) *
      ∑ g : Fin (0 - j) → Multiplicative (ZMod 3),
        ∑ h : Fin j → Multiplicative (ZMod 3),
          ((forbGenDigraph (Multiplicative (ZMod 3))
            (Set.range g) (Set.range h)).merrifieldSimmonsIndex : ℤ)) = 8 := by
    rw [← momentSum_eq_sum_forbGenDigraph (Multiplicative (ZMod 3)) 0]
    exact hm0
  have hrhs1 : (∑ j ∈ Finset.range 2, ((1 : ℕ).choose j : ℤ) * (-1 : ℤ) ^ (1 - j) *
      ∑ g : Fin (1 - j) → Multiplicative (ZMod 3),
        ∑ h : Fin j → Multiplicative (ZMod 3),
          ((forbGenDigraph (Multiplicative (ZMod 3))
            (Set.range g) (Set.range h)).merrifieldSimmonsIndex : ℤ)) = 0 := by
    rw [← momentSum_eq_sum_forbGenDigraph (Multiplicative (ZMod 3)) 1]
    exact hm1_direct
  exact ⟨hm0, hm1_direct, hrhs0, hrhs1⟩

/-- Concrete verification of `momentSum_eq_sum_forbGenDigraph` on `DihedralGroup 3` at
`r = 0` (`M_0 = 64`) and `r = 1` (`M_1 = 24`). -/
theorem dihedral_three_higherMoment_witness :
    momentSum (DihedralGroup 3) 0 = 64 ∧
      momentSum (DihedralGroup 3) 1 = 24 ∧
      (∑ j ∈ Finset.range 1, ((0 : ℕ).choose j : ℤ) * (-1 : ℤ) ^ (0 - j) *
        ∑ g : Fin (0 - j) → DihedralGroup 3, ∑ h : Fin j → DihedralGroup 3,
          ((forbGenDigraph (DihedralGroup 3) (Set.range g) (Set.range h)).merrifieldSimmonsIndex :
            ℤ)) = 64 ∧
      (∑ j ∈ Finset.range 2, ((1 : ℕ).choose j : ℤ) * (-1 : ℤ) ^ (1 - j) *
        ∑ g : Fin (1 - j) → DihedralGroup 3, ∑ h : Fin j → DihedralGroup 3,
          ((forbGenDigraph (DihedralGroup 3) (Set.range g) (Set.range h)).merrifieldSimmonsIndex :
            ℤ)) = 24 := by
  have hm0 : momentSum (DihedralGroup 3) 0 = 64 := by
    rw [momentSum_zero, DihedralGroup.card]
    norm_num
  have hm1 : momentSum (DihedralGroup 3) 1 = 24 :=
    dihedral_three_momentSum_one_conjClasses_witness.1
  refine ⟨hm0, hm1, ?_, ?_⟩
  · rw [← momentSum_eq_sum_forbGenDigraph (DihedralGroup 3) 0]
    exact hm0
  · rw [← momentSum_eq_sum_forbGenDigraph (DihedralGroup 3) 1]
    exact hm1

end Witnesses

end Papers.arxiv_2610_12912
