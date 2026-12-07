module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yotam Svoray, "The Algebraicity Problem for
   Hard-Core Entropy Constants on the Discrete Hypertori", arXiv:2608.28332v2,
   https://arxiv.org/abs/2608.28332. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Ker
public import Papers.arxiv_2608_28332.PrimePowerCongruence

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod

/-!
# Tame Primes, Hyperplane Circulant Reductions, and Small-Prime Congruences

Combinatorial orbit-counting decompositions, hyperplane-to-circulant reductions, small-prime
tameness proofs (`p = 2, 3, 5`), and two-dimensional four-step circulant formulas for discrete
hypertori (`arXiv:2608.28332v2`), verified under standard Lean axioms.

## Main declarations

- **Wall–Sun–Sun primes (`d = 1`)**: `IsWallSunSunPrime`,
  `isWallSunSunPrime_iff_two_le_padicValInt`, `isTamePrime_one_of_not_isWallSunSunPrime`.
- **Translation orbits**: `torusTransOrbit`, `torusTransOrbits`, `torusTransOrbitCount`,
  `card_dvd_pow_of_mem_torusTransOrbits`, `filter_card_eq_one_torusTransOrbits`,
  `indepCountTorus_prime_sub_one_eq_sum_orbitCount`,
  `padicValInt_indepCountTorus_prime_sub_one_eq_one_iff`.
- **Hyperplane & circulant reductions**: `IsGoodFunctional`, `IsBadFunctional`, `indexPSubgroups`,
  `IsGoodHyperplane`, `IsBadHyperplane`, `hyperplaneFixedSets`, `hyperplaneFixedCount`,
  `circulantConnSet`, `circulantIndepCount`, `functionalCirculantCount`,
  `goodFunctionalIndepEquiv`, `hyperplaneFixedCount_eq_one_of_isBadHyperplane`,
  `hyperplaneFixedCount_ker_eq_functionalCirculantCount`, `functionalCirculantCount_eq_of_ker_eq`,
  `circulantIndepCount_image_mul_unit`, `dvd_circulantIndepCount_sub_one`,
  `mul_torusTransOrbitCount_one_eq_sum_indexPSubgroups`,
  `indepCountTorus_prime_modEq_one_add_sum_indexPSubgroups`.
- **Small primes (`p = 2, 3, 5`)**: `indepCountTorus_two_intCast_modEq`,
  `indepCountTorus_two_modEq`, `indepCountTorus_three_intCast_modEq`,
  `indepCountTorus_three_modEq`, `isTamePrime_two`, `isTamePrime_three`,
  `indepCountTorus_five_intCast_modEq`, `indepCountTorus_five_modEq`,
  `padicValInt_indepCountTorus_five_sub_one_eq_one_iff`, `isTamePrime_five_of_not_modEq`.
- **Four-step circulants (`d = 2`)**: `fourStepUnits`, `fourStepCirculantIndepCount`,
  `torusTransOrbitCount_two_mul_prime`, `torusTransOrbitCount_two_eq_div`,
  `torusTransOrbitCount_two_ratCast`, `torusTransOrbitCount_two_three_one`,
  `not_unscaled_mobius_formula_at_three`, `fourStepCirculantIndepCount_neg`,
  `fourStepCirculantIndepCount_inv`, `card_image_fourStepCirculantIndepCount_le`,
  `torusTransOrbitCount_two_eq_two_mul_lucas_quot_add_sum`,
  `padicValInt_indepCountTorus_two_prime_sub_one_eq_one_iff`.

## Source correspondence

Corresponds to `v6.tex` (lines 774–1012): `\label{rem:WSS}`,
`\label{prop:decompgeneral}`, `v6.tex:802–810`, `\label{lem:reduction}`, `\label{thm:p2}`,
`\label{thm:p5}`, `\label{lem:mobius}`, and `v6.tex:997–1011`.

## Formalization notes

In `arXiv:2608.28332v2`, `\label{lem:mobius}` (`v6.tex:935`) omits `1 / p` on the rightmost
sum `2 L_p - (p - 1) + ∑_{r ∈ 𝔽_pˣ \ {±1}} i(Cay(ℤ/pℤ, {±1, ±r}))`, whereas `v6.tex:943` proves
`p * orb_1` equals that expression. At `d = 2, p = 3`, `orb_1 = 2` while the unscaled expression
is `6` (`not_unscaled_mobius_formula_at_three`); the `1 / p`-scaled identity is proved in
`torusTransOrbitCount_two_mul_prime`, `torusTransOrbitCount_two_eq_div`, and
`torusTransOrbitCount_two_ratCast`.
-/

public section

namespace Papers.arxiv_2608_28332

open SimpleGraph

/-! ### 1. Wall–Sun–Sun Primes and One-Dimensional Tameness -/

/-- A prime `p > 5` is a Wall–Sun–Sun prime (in the Lucas formulation) if `L_p ≡ 1 (mod p^2)`. -/
def IsWallSunSunPrime (p : ℕ) : Prop := p.Prime ∧ 5 < p ∧ Nat.lucas p ≡ 1 [MOD p ^ 2]
theorem isWallSunSunPrime_def (p : ℕ) :
    IsWallSunSunPrime p ↔ p.Prime ∧ 5 < p ∧ Nat.lucas p ≡ 1 [MOD p ^ 2] := by rfl
@[simp, grind =] theorem isWallSunSunPrime_iff {p : ℕ} :
    IsWallSunSunPrime p ↔ p.Prime ∧ 5 < p ∧ Nat.lucas p ≡ 1 [MOD p ^ 2] := by rfl
/-- For a prime `p > 5`, `p` is a Wall–Sun–Sun prime if and only if `ν_p(a_1(p) - 1) ≥ 2`. -/
theorem isWallSunSunPrime_iff_two_le_padicValInt {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    IsWallSunSunPrime p ↔ 2 ≤ padicValInt p ((indepCountTorus 1 p : ℤ) - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : ((indepCountTorus 1 p : ℤ) - 1) ≠ 0 := by
    have := two_le_indepCountTorus (d := 1) hp.pos; omega
  rw [isWallSunSunPrime_iff, and_iff_right hp, and_iff_right hp5,
    ← indepCountTorus_one_eq_lucas hp.two_le, ← Int.natCast_modEq_iff, Nat.cast_pow, Nat.cast_one]
  exact ⟨fun h ↦ ((padicValInt_dvd_iff 2 _).mp (Int.modEq_iff_dvd.mp h.symm)).resolve_left hne,
    fun h ↦ (Int.modEq_iff_dvd.mpr ((padicValInt_dvd_iff 2 _).mpr (Or.inr h))).symm⟩
/-- Every prime `p > 5` that is not a Wall–Sun–Sun prime is tame in dimension `d = 1`. -/
theorem isTamePrime_one_of_not_isWallSunSunPrime {p : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hnot : ¬ IsWallSunSunPrime p) : IsTamePrime 1 p := by
  rw [isWallSunSunPrime_iff_two_le_padicValInt hp hp5] at hnot
  have hv1 := one_le_padicValInt_indepCountTorus_prime_sub_one (le_refl 1) hp
  exact mem_tamePrimes_iff.mp (isTamePrime_of_padicValInt_eq_one (le_refl 1) hp (by omega))

/-! ### 2. Translation Orbit Decomposition on `Ind(T_d(p))` -/

private theorem image_add_image_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (I : Finset G) (a b : G) : (I.image (· + a)).image (· + b) = I.image (· + (a + b)) := by
  rw [Finset.image_image]; congr 1; ext x; simp [add_assoc]
private def finsetTransStab {G : Type*} [AddCommGroup G] [DecidableEq G] (I : Finset G) :
    AddSubgroup G where
  carrier := {g | I.image (· + g) = I}
  zero_mem' := by change I.image (· + 0) = I; simp
  add_mem' {a b} ha hb := by change I.image (· + (a + b)) = I; rw [← image_add_image_add, ha, hb]
  neg_mem' {a} ha := by
    change I.image (· + -a) = I; nth_rw 1 [← ha]
    rw [image_add_image_add, add_neg_cancel]; simp
private theorem mem_finsetTransStab_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {I : Finset G} {g : G} : g ∈ finsetTransStab I ↔ I.image (· + g) = I := Iff.rfl
private theorem card_finsetTransOrbit_eq_index {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (I : Finset G) :
    (Finset.univ.image fun g : G ↦ I.image (· + g)).card = (finsetTransStab I).index := by
  let orb := Finset.univ.image fun g : G ↦ I.image (· + g)
  have himg_eq (g₁ g₂ : G) :
      I.image (· + g₁) = I.image (· + g₂) ↔ -g₁ + g₂ ∈ finsetTransStab I := by
    rw [mem_finsetTransStab_iff, add_comm (-g₁) g₂, ← image_add_image_add]
    refine ⟨fun h ↦ by rw [← h, image_add_image_add, add_neg_cancel]; simp, fun h ↦ ?_⟩
    nth_rw 1 [← h]; rw [image_add_image_add, neg_add_cancel]; simp
  let φ : G ⧸ finsetTransStab I → orb :=
    Quotient.lift (fun g ↦ ⟨I.image (· + g), Finset.mem_image_of_mem _ (Finset.mem_univ g)⟩)
      fun g₁ g₂ hq ↦ Subtype.ext ((himg_eq g₁ g₂).mpr (QuotientAddGroup.leftRel_apply.mp hq))
  have hbij : Function.Bijective φ := ⟨fun q₁ q₂ hφ ↦ by
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨g₂, rfl⟩ := Quotient.exists_rep q₂
    exact QuotientAddGroup.eq.mpr ((himg_eq g₁ g₂).mp (congr_arg Subtype.val hφ)),
    fun ⟨_, hJ⟩ ↦ by
      rcases Finset.mem_image.mp hJ with ⟨g, _, rfl⟩; exact ⟨QuotientAddGroup.mk g, rfl⟩⟩
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card,
    ← Nat.card_congr (Equiv.ofBijective φ hbij)]; rfl
private theorem dvd_card_of_trans_invariant {G : Type*} [AddCommGroup G] [Finite G]
    [DecidableEq G] {m : ℕ} (S : Finset (Finset G))
    (hinv : ∀ I ∈ S, ∀ g : G, I.image (· + g) ∈ S)
    (hdvd : ∀ I ∈ S, m ∣ (finsetTransStab I).index) : m ∣ S.card := by
  let _ : Fintype G := Fintype.ofFinite G
  generalize hc : S.card = c
  induction c using Nat.strong_induction_on generalizing S with
  | ind c ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨I₀, hI₀⟩
    · subst hc; exact dvd_zero m
    · let orb := Finset.univ.image fun g : G ↦ I₀.image (· + g)
      have horb_sub : orb ⊆ S := fun _ hJ ↦ by
        rcases Finset.mem_image.mp hJ with ⟨g, _, rfl⟩; exact hinv I₀ hI₀ g
      have horb_pos : 0 < orb.card :=
        Finset.card_pos.mpr ⟨I₀, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩⟩
      have hsdiff_card := Finset.card_sdiff_add_card_eq_card horb_sub
      have hsdiff_inv : ∀ J ∈ S \ orb, ∀ g : G, J.image (· + g) ∈ S \ orb := fun J hJ g ↦ by
        rcases Finset.mem_sdiff.mp hJ with ⟨hJS, hJnot⟩
        refine Finset.mem_sdiff.mpr ⟨hinv J hJS g, fun himg ↦ hJnot ?_⟩
        rcases Finset.mem_image.mp himg with ⟨h, _, hEq⟩
        refine Finset.mem_image.mpr ⟨h + -g, Finset.mem_univ _, ?_⟩
        rw [← image_add_image_add, hEq, image_add_image_add, add_neg_cancel]; simp
      rw [← hc, ← hsdiff_card]
      exact dvd_add (ih (S \ orb).card (by omega) (S \ orb) hsdiff_inv
        (fun J hJ ↦ hdvd J (Finset.mem_sdiff.mp hJ).1) rfl)
        (card_finsetTransOrbit_eq_index I₀ ▸ hdvd I₀ hI₀)
private theorem image_add_mem_indepSets_addCayley {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {D : Set G} {I : Finset G} (hI : I ∈ (SimpleGraph.addCayley D).indepSets)
    (g : G) : I.image (· + g) ∈ (SimpleGraph.addCayley D).indepSets := by
  rw [SimpleGraph.mem_indepSets_iff] at hI ⊢; intro u hu v hv huv hadj
  rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩; rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
  have hxy : x ≠ y := fun heq ↦ huv (by rw [heq])
  rw [SimpleGraph.addCayley_adj] at hadj; rcases hadj with ⟨_, hadj2⟩
  rw [show -(x + g) + (y + g) = -x + y by abel, show -(y + g) + (x + g) = -y + x by abel] at hadj2
  exact hI hx hy hxy ((SimpleGraph.addCayley_adj D x y).mpr ⟨hxy, hadj2⟩)
private theorem image_add_mem_indepSets_torus {d n : ℕ} [NeZero n] {I : Finset (Fin d → ZMod n)}
    (hI : I ∈ (torusGraph d n).indepSets) (g : Fin d → ZMod n) :
    I.image (· + g) ∈ (torusGraph d n).indepSets := by
  rw [torusGraph_def] at hI ⊢; exact image_add_mem_indepSets_addCayley hI g

/-- The `(ℤ/nℤ)^d`-translation orbit `{I + g | g ∈ (ℤ/nℤ)^d}` of a subset `I` of `(ℤ/nℤ)^d`. -/
def torusTransOrbit {d n : ℕ} [NeZero n] (I : Finset (Fin d → ZMod n)) :
    Finset (Finset (Fin d → ZMod n)) :=
  Finset.univ.image fun g : Fin d → ZMod n ↦ I.image (· + g)
theorem torusTransOrbit_def {d n : ℕ} [NeZero n] (I : Finset (Fin d → ZMod n)) :
    torusTransOrbit I = Finset.univ.image fun g : Fin d → ZMod n ↦ I.image (· + g) := by rfl
@[simp, grind =] theorem mem_torusTransOrbit_iff {d n : ℕ} [NeZero n]
    {I J : Finset (Fin d → ZMod n)} :
    J ∈ torusTransOrbit I ↔ ∃ g : Fin d → ZMod n, I.image (· + g) = J := by simp [torusTransOrbit]

private theorem self_mem_torusTransOrbit {d n : ℕ} [NeZero n] (I : Finset (Fin d → ZMod n)) :
    I ∈ torusTransOrbit I := mem_torusTransOrbit_iff.mpr ⟨0, by simp⟩
private theorem torusTransOrbit_eq_of_mem {d n : ℕ} [NeZero n]
    {I J : Finset (Fin d → ZMod n)} (hJ : J ∈ torusTransOrbit I) :
    torusTransOrbit J = torusTransOrbit I := by
  rcases mem_torusTransOrbit_iff.mp hJ with ⟨g, rfl⟩
  ext K; simp only [mem_torusTransOrbit_iff]
  exact ⟨fun ⟨h, hK⟩ ↦ ⟨g + h, (image_add_image_add I g h).symm.trans hK⟩,
    fun ⟨h, hK⟩ ↦ ⟨-g + h, by rw [image_add_image_add, add_neg_cancel_left, hK]⟩⟩
private theorem card_torusTransOrbit_eq_index {d n : ℕ} [NeZero n] (I : Finset (Fin d → ZMod n)) :
    (torusTransOrbit I).card = (finsetTransStab I).index := card_finsetTransOrbit_eq_index I

/-- The finset of all `(ℤ/nℤ)^d`-translation orbits on `Ind(T_d(n))`. -/
noncomputable def torusTransOrbits (d n : ℕ) [NeZero n] :
    Finset (Finset (Finset (Fin d → ZMod n))) :=
  (torusGraph d n).indepSets.image torusTransOrbit
theorem torusTransOrbits_def (d n : ℕ) [NeZero n] :
    torusTransOrbits d n = (torusGraph d n).indepSets.image torusTransOrbit := by rfl
@[simp, grind =] theorem mem_torusTransOrbits_iff {d n : ℕ} [NeZero n]
    {O : Finset (Finset (Fin d → ZMod n))} :
    O ∈ torusTransOrbits d n ↔ ∃ I ∈ (torusGraph d n).indepSets, torusTransOrbit I = O := by
  simp [torusTransOrbits]

/-- The count `orb_j` of `(ℤ/pℤ)^d`-orbits on `Ind(T_d(p))` of size `p^j` (`0` at `p = 0`). -/
noncomputable def torusTransOrbitCount (d p j : ℕ) : ℕ :=
  if hp : p = 0 then 0 else
    let _ : NeZero p := ⟨hp⟩; {O ∈ torusTransOrbits d p | O.card = p ^ j}.card
theorem torusTransOrbitCount_def (d p j : ℕ) :
    torusTransOrbitCount d p j = if hp : p = 0 then 0 else
      let _ : NeZero p := ⟨hp⟩; {O ∈ torusTransOrbits d p | O.card = p ^ j}.card := by rfl
@[simp, grind =] theorem torusTransOrbitCount_zero_middle (d j : ℕ) :
    torusTransOrbitCount d 0 j = 0 := by simp [torusTransOrbitCount]
theorem torusTransOrbitCount_eq_card_filter (d p j : ℕ) [NeZero p] :
    torusTransOrbitCount d p j = {O ∈ torusTransOrbits d p | O.card = p ^ j}.card := by
  rw [torusTransOrbitCount_def, dite_eq_right_of_eq_false (eq_false (NeZero.ne p))]

private theorem pairwiseDisjoint_torusTransOrbits (d n : ℕ) [NeZero n] :
    (torusTransOrbits d n : Set (Finset (Finset (Fin d → ZMod n)))).PairwiseDisjoint id := by
  intro O₁ hO₁ O₂ hO₂ hne; change Disjoint O₁ O₂; rw [Finset.disjoint_left]; intro K hK₁ hK₂
  rcases mem_torusTransOrbits_iff.mp hO₁ with ⟨I₁, _, rfl⟩
  rcases mem_torusTransOrbits_iff.mp hO₂ with ⟨I₂, _, rfl⟩
  exact hne ((torusTransOrbit_eq_of_mem hK₁).symm.trans (torusTransOrbit_eq_of_mem hK₂))
private theorem biUnion_torusTransOrbits (d n : ℕ) [NeZero n] :
    (torusTransOrbits d n).biUnion id = (torusGraph d n).indepSets := by
  ext I; simp only [Finset.mem_biUnion, mem_torusTransOrbits_iff, id_eq]
  refine ⟨?_, fun hI ↦ ⟨torusTransOrbit I, ⟨I, hI, rfl⟩, self_mem_torusTransOrbit I⟩⟩
  rintro ⟨_, ⟨J, hJ, rfl⟩, hIJ⟩; rcases mem_torusTransOrbit_iff.mp hIJ with ⟨g, rfl⟩
  exact image_add_mem_indepSets_torus hJ g

/-- Every translation orbit on `Ind(T_d(n))` has cardinality dividing `n^d`. -/
theorem card_dvd_pow_of_mem_torusTransOrbits {d n : ℕ} [NeZero n]
    {O : Finset (Finset (Fin d → ZMod n))} (hO : O ∈ torusTransOrbits d n) : O.card ∣ n ^ d := by
  rcases mem_torusTransOrbits_iff.mp hO with ⟨I, _, rfl⟩; rw [card_torusTransOrbit_eq_index]
  exact dvd_trans (finsetTransStab I).index_dvd_card (by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ZMod.card])

private theorem eq_empty_of_finsetTransStab_eq_top {d n : ℕ} [NeZero n] (hd : 1 ≤ d) (hn : 2 ≤ n)
    {I : Finset (Fin d → ZMod n)} (hI : I ∈ (torusGraph d n).indepSets)
    (htop : finsetTransStab I = ⊤) : I = ∅ := by
  rcases I.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · exact h0
  · exfalso; have : Fact (1 < n) := ⟨by omega⟩
    have huniv (y : Fin d → ZMod n) : y ∈ I := by
      have hy : I.image (· + (y - x₀)) = I := mem_finsetTransStab_iff.mp (by rw [htop]; trivial)
      rw [← hy, Finset.mem_image]; exact ⟨x₀, hx₀, add_sub_cancel x₀ y⟩
    let i₀ : Fin d := ⟨0, hd⟩; let e₀ : Fin d → ZMod n := Pi.single i₀ 1
    have hne : (0 : Fin d → ZMod n) ≠ e₀ := fun h ↦
      (one_ne_zero (α := ZMod n)) (by simpa [e₀] using (congr_fun h i₀).symm)
    exact (SimpleGraph.mem_indepSets_iff.mp hI) (huniv 0) (huniv e₀) hne
      (torusGraph_adj_iff.mpr ⟨hne, i₀, Or.inr (by simp [e₀])⟩)

/-- For `d ≥ 1` and `n ≥ 2`, `{∅}` is the unique size-`1` translation orbit on `Ind(T_d(n))`. -/
theorem filter_card_eq_one_torusTransOrbits {d n : ℕ} [NeZero n] (hd : 1 ≤ d) (hn : 2 ≤ n) :
    {O ∈ torusTransOrbits d n | O.card = 1} = {{∅}} := by
  have hempty_orb : torusTransOrbit (∅ : Finset (Fin d → ZMod n)) = {∅} := by
    ext J; simp [mem_torusTransOrbit_iff, eq_comm]
  ext O; simp only [Finset.mem_filter, mem_torusTransOrbits_iff, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ h ▸ ⟨⟨∅, (torusGraph d n).empty_mem_indepSets, hempty_orb⟩,
    Finset.card_singleton ∅⟩⟩
  rintro ⟨⟨I, hI, rfl⟩, hcard⟩
  rw [card_torusTransOrbit_eq_index, AddSubgroup.index_eq_one] at hcard
  rw [eq_empty_of_finsetTransStab_eq_top hd hn hI hcard, hempty_orb]

@[simp, grind =] theorem torusTransOrbitCount_zero_right {d p : ℕ} (hd : 1 ≤ d) (hp : 2 ≤ p) :
    torusTransOrbitCount d p 0 = 1 := by
  have : NeZero p := ⟨by omega⟩
  rw [torusTransOrbitCount_eq_card_filter, pow_zero,
    filter_card_eq_one_torusTransOrbits hd hp, Finset.card_singleton]

/-- Natural-number orbit decomposition `a_d(p) - 1 = ∑_{1 ≤ j ≤ d} p^j * orb_j` (`d ≥ 1`). -/
theorem indepCountTorus_prime_sub_one_eq_sum_orbitCount_nat {d p : ℕ} (hd : 1 ≤ d)
    (hp : p.Prime) :
    indepCountTorus d p - 1 = ∑ j ∈ Finset.Icc 1 d, p ^ j * torusTransOrbitCount d p j := by
  have : NeZero p := ⟨hp.ne_zero⟩; have : Fact p.Prime := ⟨hp⟩
  have hp_pow_val (k : ℕ) : padicValNat p (p ^ k) = k := by
    rw [Nat.padicValNat_def, multiplicity_base_pow hp.one_lt k]
  have htotal : indepCountTorus d p = ∑ O ∈ torusTransOrbits d p, O.card := by
    rw [indepCountTorus_eq_card_indepSets, ← biUnion_torusTransOrbits d p,
      Finset.card_biUnion (pairwiseDisjoint_torusTransOrbits d p)]; rfl
  have hexp (O) (hO : O ∈ torusTransOrbits d p) :
      padicValNat p O.card ≤ d ∧ O.card = p ^ padicValNat p O.card := by
    obtain ⟨j, hj, hEq⟩ := (Nat.dvd_prime_pow hp).mp (card_dvd_pow_of_mem_torusTransOrbits hO)
    have hval : padicValNat p O.card = j := by rw [hEq, hp_pow_val]
    exact ⟨hval ▸ hj, hval ▸ hEq⟩
  have hmaps : (torusTransOrbits d p : Set _).MapsTo
      (fun O : Finset (Finset (Fin d → ZMod p)) ↦ padicValNat p O.card) (Finset.Icc 0 d) :=
    fun O hO ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, (hexp O hO).1⟩
  rw [htotal, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ j ∈ Finset.Icc 0 d,
      (∑ O ∈ torusTransOrbits d p with padicValNat p O.card = j, O.card) =
        p ^ j * torusTransOrbitCount d p j := fun j _ ↦ by
    have hfilt : {O ∈ torusTransOrbits d p | padicValNat p O.card = j} =
        {O ∈ torusTransOrbits d p | O.card = p ^ j} := by
      ext O; simp only [Finset.mem_filter]
      exact and_congr_right fun hO ↦
        ⟨fun hv ↦ hv ▸ (hexp O hO).2, fun hEq ↦ by rw [hEq, hp_pow_val]⟩
    rw [hfilt, Finset.sum_congr rfl (fun O hO ↦ (Finset.mem_filter.mp hO).2),
      Finset.sum_const, smul_eq_mul, mul_comm, torusTransOrbitCount_eq_card_filter]
  have hsplit : Finset.Icc 0 d = insert 0 (Finset.Icc 1 d) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [Finset.sum_congr rfl hfiber, hsplit, Finset.sum_insert (by simp), pow_zero, one_mul,
    torusTransOrbitCount_zero_right hd hp.two_le, add_tsub_cancel_left]

/-- Integer orbit-size decomposition `a_d(p) - 1 = ∑_{1 ≤ j ≤ d} p^j * orb_j` (`d ≥ 1`). -/
theorem indepCountTorus_prime_sub_one_eq_sum_orbitCount {d p : ℕ} (hd : 1 ≤ d) (hp : p.Prime) :
    (indepCountTorus d p : ℤ) - 1 =
      ∑ j ∈ Finset.Icc 1 d, (p : ℤ) ^ j * torusTransOrbitCount d p j := by
  have h2 := two_le_indepCountTorus (d := d) hp.pos
  have hnat := congr_arg (Nat.cast (R := ℤ))
    (indepCountTorus_prime_sub_one_eq_sum_orbitCount_nat hd hp)
  rwa [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_sum,
    Finset.sum_congr rfl (fun j _ ↦ by push_cast; rfl)] at hnat

private theorem indepCountTorus_prime_modEq_one_add_mul_orbitCount {d p : ℕ} (hd : 1 ≤ d)
    (hp : p.Prime) :
    (indepCountTorus d p : ℤ) ≡ 1 + (p : ℤ) * torusTransOrbitCount d p 1 [ZMOD (p : ℤ) ^ 2] := by
  have hmem1 : 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨le_rfl, hd⟩
  have hdecomp : ((indepCountTorus d p : ℤ) - (1 + (p : ℤ) * torusTransOrbitCount d p 1)) =
      ∑ j ∈ (Finset.Icc 1 d).erase 1, (p : ℤ) ^ j * torusTransOrbitCount d p j := by
    have h := indepCountTorus_prime_sub_one_eq_sum_orbitCount hd hp
    rw [← Finset.add_sum_erase _ _ hmem1, pow_one] at h; linarith
  symm; rw [Int.modEq_iff_dvd, hdecomp]; refine Finset.dvd_sum fun j hj ↦ ?_
  have hj_ne := (Finset.mem_erase.mp hj).1
  have hj_ge := (Finset.mem_Icc.mp (Finset.mem_erase.mp hj).2).1
  exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega : 2 ≤ j)) _

/-- Valuation criterion `ν_p(a_d(p) - 1) = 1 ↔ ¬ (p ∣ orb_1)` for `d ≥ 1` and prime `p`. -/
theorem padicValInt_indepCountTorus_prime_sub_one_eq_one_iff {d p : ℕ} (hd : 1 ≤ d)
    (hp : p.Prime) :
    padicValInt p ((indepCountTorus d p : ℤ) - 1) = 1 ↔ ¬ (p ∣ torusTransOrbitCount d p 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hv1 := one_le_padicValInt_indepCountTorus_prime_sub_one hd hp
  have hne : ((indepCountTorus d p : ℤ) - 1) ≠ 0 := by
    have := two_le_indepCountTorus (d := d) hp.pos; omega
  have hmod := (indepCountTorus_prime_modEq_one_add_mul_orbitCount hd hp).sub_right 1
  rw [add_sub_cancel_left] at hmod
  rw [show padicValInt p ((indepCountTorus d p : ℤ) - 1) = 1 ↔
      ¬ (2 ≤ padicValInt p ((indepCountTorus d p : ℤ) - 1)) by omega]
  have hdvd2 : 2 ≤ padicValInt p ((indepCountTorus d p : ℤ) - 1) ↔
      ((p : ℤ) ^ 2) ∣ ((indepCountTorus d p : ℤ) - 1) :=
    ⟨fun h ↦ (padicValInt_dvd_iff 2 _).mpr (Or.inr h),
      fun h ↦ ((padicValInt_dvd_iff 2 _).mp h).resolve_left hne⟩
  rw [hdvd2, hmod.dvd_iff, sq, mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.ne_zero),
    Int.ofNat_dvd]

/-! ### 3. Good/Bad Functionals, Hyperplane Fixed Counts, and Circulant Graphs -/

/-- A nonzero linear functional `φ` on `(ℤ/pℤ)^d` is good if `φ(e_i) ≠ 0` for all `i`. -/
def IsGoodFunctional {d p : ℕ} (φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p) : Prop :=
  φ ≠ 0 ∧ ∀ i : Fin d, φ (Pi.single i 1) ≠ 0
theorem isGoodFunctional_def {d p : ℕ} (φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p) :
    IsGoodFunctional φ ↔ φ ≠ 0 ∧ ∀ i : Fin d, φ (Pi.single i 1) ≠ 0 := by rfl
@[simp, grind =] theorem isGoodFunctional_iff {d p : ℕ}
    {φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p} :
    IsGoodFunctional φ ↔ φ ≠ 0 ∧ ∀ i : Fin d, φ (Pi.single i 1) ≠ 0 := by rfl
theorem isGoodFunctional_iff_forall {d p : ℕ} (hd : 1 ≤ d)
    (φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p) :
    IsGoodFunctional φ ↔ ∀ i : Fin d, φ (Pi.single i 1) ≠ 0 := by
  rw [isGoodFunctional_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun h0 ↦ h ⟨0, hd⟩ (by simp [h0]), h⟩⟩
/-- A nonzero linear functional `φ` on `(ℤ/pℤ)^d` is bad if `φ(e_i) = 0` for some `i`. -/
def IsBadFunctional {d p : ℕ} (φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p) : Prop :=
  φ ≠ 0 ∧ ∃ i : Fin d, φ (Pi.single i 1) = 0
theorem isBadFunctional_def {d p : ℕ} (φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p) :
    IsBadFunctional φ ↔ φ ≠ 0 ∧ ∃ i : Fin d, φ (Pi.single i 1) = 0 := by rfl
@[simp, grind =] theorem isBadFunctional_iff {d p : ℕ}
    {φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p} :
    IsBadFunctional φ ↔ φ ≠ 0 ∧ ∃ i : Fin d, φ (Pi.single i 1) = 0 := by rfl
/-- The finset of all additive subgroups of `(ℤ/pℤ)^d` of index `p` (empty at `p = 0`). -/
noncomputable def indexPSubgroups (d p : ℕ) : Finset (AddSubgroup (Fin d → ZMod p)) :=
  if hp : p = 0 then ∅ else let _ : NeZero p := ⟨hp⟩
    (Set.toFinite {H : AddSubgroup (Fin d → ZMod p) | H.index = p}).toFinset
theorem indexPSubgroups_def (d p : ℕ) :
    indexPSubgroups d p = if hp : p = 0 then ∅ else let _ : NeZero p := ⟨hp⟩
      (Set.toFinite {H : AddSubgroup (Fin d → ZMod p) | H.index = p}).toFinset := by rfl
@[simp, grind =] theorem indexPSubgroups_zero_right (d : ℕ) : indexPSubgroups d 0 = ∅ := by
  simp [indexPSubgroups]
@[simp, grind =] theorem mem_indexPSubgroups_iff {d p : ℕ} [NeZero p]
    {H : AddSubgroup (Fin d → ZMod p)} : H ∈ indexPSubgroups d p ↔ H.index = p := by
  rw [indexPSubgroups_def, dite_eq_right_of_eq_false (eq_false (NeZero.ne p))]
  exact Set.Finite.mem_toFinset _
/-- An index-`p` subgroup `H ≤ (ℤ/pℤ)^d` is good if it contains no basis vector `e_i`. -/
def IsGoodHyperplane {d p : ℕ} (H : AddSubgroup (Fin d → ZMod p)) : Prop :=
  H.index = p ∧ ∀ i : Fin d, Pi.single i (1 : ZMod p) ∉ H
theorem isGoodHyperplane_def {d p : ℕ} (H : AddSubgroup (Fin d → ZMod p)) :
    IsGoodHyperplane H ↔ H.index = p ∧ ∀ i : Fin d, Pi.single i (1 : ZMod p) ∉ H := by rfl
@[simp, grind =] theorem isGoodHyperplane_iff {d p : ℕ} {H : AddSubgroup (Fin d → ZMod p)} :
    IsGoodHyperplane H ↔ H.index = p ∧ ∀ i : Fin d, Pi.single i (1 : ZMod p) ∉ H := by rfl
/-- An index-`p` subgroup `H ≤ (ℤ/pℤ)^d` is bad if it contains some basis vector `e_i`. -/
def IsBadHyperplane {d p : ℕ} (H : AddSubgroup (Fin d → ZMod p)) : Prop :=
  H.index = p ∧ ∃ i : Fin d, Pi.single i (1 : ZMod p) ∈ H
theorem isBadHyperplane_def {d p : ℕ} (H : AddSubgroup (Fin d → ZMod p)) :
    IsBadHyperplane H ↔ H.index = p ∧ ∃ i : Fin d, Pi.single i (1 : ZMod p) ∈ H := by rfl
@[simp, grind =] theorem isBadHyperplane_iff {d p : ℕ} {H : AddSubgroup (Fin d → ZMod p)} :
    IsBadHyperplane H ↔ H.index = p ∧ ∃ i : Fin d, Pi.single i (1 : ZMod p) ∈ H := by rfl
/-- The finset `Fix_H(Ind(T_d(p)))` of `H`-invariant independent sets of `T_d(p)`. -/
noncomputable def hyperplaneFixedSets {d p : ℕ} [NeZero p]
    (H : AddSubgroup (Fin d → ZMod p)) : Finset (Finset (Fin d → ZMod p)) :=
  (Set.toFinite {I : Finset (Fin d → ZMod p) |
    I ∈ (torusGraph d p).indepSets ∧ ∀ h ∈ H, I.image (· + h) = I}).toFinset
theorem hyperplaneFixedSets_def {d p : ℕ} [NeZero p] (H : AddSubgroup (Fin d → ZMod p)) :
    hyperplaneFixedSets H = (Set.toFinite {I : Finset (Fin d → ZMod p) |
      I ∈ (torusGraph d p).indepSets ∧ ∀ h ∈ H, I.image (· + h) = I}).toFinset := by rfl
@[simp, grind =] theorem mem_hyperplaneFixedSets_iff {d p : ℕ} [NeZero p]
    {H : AddSubgroup (Fin d → ZMod p)} {I : Finset (Fin d → ZMod p)} :
    I ∈ hyperplaneFixedSets H ↔
      I ∈ (torusGraph d p).indepSets ∧ ∀ h ∈ H, I.image (· + h) = I := Set.Finite.mem_toFinset _
/-- The number `F(H)` of `H`-invariant independent sets of `T_d(p)` (`0` at `p = 0`). -/
noncomputable def hyperplaneFixedCount {d p : ℕ} (H : AddSubgroup (Fin d → ZMod p)) : ℕ :=
  if hp : p = 0 then 0 else let _ : NeZero p := ⟨hp⟩; (hyperplaneFixedSets H).card
theorem hyperplaneFixedCount_def {d p : ℕ} (H : AddSubgroup (Fin d → ZMod p)) :
    hyperplaneFixedCount H = if hp : p = 0 then 0 else
      let _ : NeZero p := ⟨hp⟩; (hyperplaneFixedSets H).card := by rfl
@[simp, grind =] theorem hyperplaneFixedCount_zero {d : ℕ} (H : AddSubgroup (Fin d → ZMod 0)) :
    hyperplaneFixedCount H = 0 := by simp [hyperplaneFixedCount]
theorem hyperplaneFixedCount_eq_card {d p : ℕ} [NeZero p] (H : AddSubgroup (Fin d → ZMod p)) :
    hyperplaneFixedCount H = (hyperplaneFixedSets H).card := by
  rw [hyperplaneFixedCount_def, dite_eq_right_of_eq_false (eq_false (NeZero.ne p))]
/-- The symmetric connection set `D_φ = {±φ(e_i) | i : Fin d} \ {0}` in `ℤ/pℤ` attached to `φ`. -/
def circulantConnSet {d p : ℕ} (φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p) : Set (ZMod p) :=
  {x | ∃ i : Fin d, x = φ (Pi.single i 1) ∨ x = -φ (Pi.single i 1)} \ {0}
theorem circulantConnSet_def {d p : ℕ} (φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p) :
    circulantConnSet φ =
      {x | ∃ i : Fin d, x = φ (Pi.single i 1) ∨ x = -φ (Pi.single i 1)} \ {0} := by rfl
@[simp, grind =] theorem mem_circulantConnSet_iff {d p : ℕ}
    {φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p} {x : ZMod p} :
    x ∈ circulantConnSet φ ↔
      (∃ i : Fin d, x = φ (Pi.single i 1) ∨ x = -φ (Pi.single i 1)) ∧ x ≠ 0 := by
  simp [circulantConnSet]
theorem zero_notMem_circulantConnSet {d p : ℕ} (φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p) :
    (0 : ZMod p) ∉ circulantConnSet φ := by simp
theorem circulantConnSet_eq_of_isGoodFunctional {d p : ℕ}
    {φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p} (hgood : IsGoodFunctional φ) :
    circulantConnSet φ = {x | ∃ i : Fin d, x = φ (Pi.single i 1) ∨ x = -φ (Pi.single i 1)} := by
  ext x; rw [mem_circulantConnSet_iff]; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
  rintro ⟨i, rfl | rfl⟩ <;> [exact hgood.2 i; exact neg_ne_zero.mpr (hgood.2 i)]
/-- The independent-set count `i(Cay(ℤ/pℤ, D))` of the circulant Cayley graph (`0` at `p = 0`). -/
noncomputable def circulantIndepCount (p : ℕ) (D : Set (ZMod p)) : ℕ :=
  if hp : p = 0 then 0 else let _ : NeZero p := ⟨hp⟩; (SimpleGraph.addCayley D).indepSets.card
theorem circulantIndepCount_def (p : ℕ) (D : Set (ZMod p)) :
    circulantIndepCount p D = if hp : p = 0 then 0 else
      let _ : NeZero p := ⟨hp⟩; (SimpleGraph.addCayley D).indepSets.card := by rfl
@[simp, grind =] theorem circulantIndepCount_zero_left (D : Set (ZMod 0)) :
    circulantIndepCount 0 D = 0 := by simp [circulantIndepCount]
theorem circulantIndepCount_eq_card_indepSets (p : ℕ) [NeZero p] (D : Set (ZMod p)) :
    circulantIndepCount p D = (SimpleGraph.addCayley D).indepSets.card := by
  rw [circulantIndepCount_def, dite_eq_right_of_eq_false (eq_false (NeZero.ne p))]
/-- The circulant independent-set count `c(φ) = i(Cay(ℤ/pℤ, D_φ))` attached to `φ`. -/
noncomputable def functionalCirculantCount {d p : ℕ}
    (φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p) : ℕ :=
  circulantIndepCount p (circulantConnSet φ)
theorem functionalCirculantCount_def {d p : ℕ} :
    functionalCirculantCount (d := d) (p := p) =
      fun φ ↦ circulantIndepCount p (circulantConnSet φ) := by rfl
@[simp, grind =] theorem functionalCirculantCount_apply {d p : ℕ}
    (φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p) :
    functionalCirculantCount φ = circulantIndepCount p (circulantConnSet φ) := by rfl

/-! ### 4. Hyperplane Reduction and Congruence Modulo `p^2` -/

private theorem one_le_hyperplaneFixedCount {d p : ℕ} [NeZero p]
    (H : AddSubgroup (Fin d → ZMod p)) : 1 ≤ hyperplaneFixedCount H := by
  rw [hyperplaneFixedCount_eq_card]
  exact Finset.card_pos.mpr ⟨∅, mem_hyperplaneFixedSets_iff.mpr
    ⟨(torusGraph d p).empty_mem_indepSets, fun _ _ ↦ Finset.image_empty _⟩⟩
private theorem surjective_of_ne_zero {d p : ℕ} [Fact p.Prime]
    {φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p} (hφ : φ ≠ 0) : Function.Surjective φ := by
  have ⟨v, hv⟩ : ∃ v : Fin d → ZMod p, φ v ≠ 0 := by
    by_contra hall; push Not at hall; exact hφ (LinearMap.ext hall)
  exact fun c ↦ ⟨(c * (φ v)⁻¹) • v,
    by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one]⟩
private theorem index_ker_eq_of_ne_zero {d p : ℕ} (hp : p.Prime)
    {φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p} (hφ : φ ≠ 0) :
    (LinearMap.ker φ).toAddSubgroup.index = p := by
  have : Fact p.Prime := ⟨hp⟩
  have hsurj : Function.Surjective φ.toAddMonoidHom := surjective_of_ne_zero hφ
  change φ.toAddMonoidHom.ker.index = p
  rw [AddSubgroup.index,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ.toAddMonoidHom hsurj).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card]

theorem isGoodHyperplane_ker_iff {d p : ℕ} (hp : p.Prime)
    (φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p) :
    IsGoodHyperplane (LinearMap.ker φ).toAddSubgroup ↔ IsGoodFunctional φ := by
  rw [isGoodHyperplane_iff, isGoodFunctional_iff]
  refine ⟨fun ⟨hind, hall⟩ ↦ ⟨?_, hall⟩, fun ⟨hφ, hall⟩ ↦ ⟨index_ker_eq_of_ne_zero hp hφ, hall⟩⟩
  rintro rfl; rw [LinearMap.ker_zero] at hind
  exact hp.ne_one (hind.symm.trans AddSubgroup.index_top)

theorem isBadHyperplane_ker_iff {d p : ℕ} (hp : p.Prime)
    (φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p) :
    IsBadHyperplane (LinearMap.ker φ).toAddSubgroup ↔ IsBadFunctional φ := by
  rw [isBadHyperplane_iff, isBadFunctional_iff]
  refine ⟨fun ⟨hind, hex⟩ ↦ ⟨?_, hex⟩, fun ⟨hφ, hex⟩ ↦ ⟨index_ker_eq_of_ne_zero hp hφ, hex⟩⟩
  rintro rfl; rw [LinearMap.ker_zero] at hind
  exact hp.ne_one (hind.symm.trans AddSubgroup.index_top)

private theorem exists_functional_ker_eq_of_index_eq {d p : ℕ} (hp : p.Prime)
    {H : AddSubgroup (Fin d → ZMod p)} (hH : H.index = p) :
    ∃ φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p, φ ≠ 0 ∧ (LinearMap.ker φ).toAddSubgroup = H := by
  have : Fact p.Prime := ⟨hp⟩; have hp1 := hp.one_lt
  let Q := (Fin d → ZMod p) ⧸ H; let _ : Fintype Q := Fintype.ofFinite Q
  have hQ_fintype : Fintype.card Q = p := by rwa [← Nat.card_eq_fintype_card]
  have : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : Q)
  let _ : Module (ZMod p) Q := QuotientAddGroup.zmodModule fun x ↦ by
    have hx : p • x = 0 := by
      ext i; change p • x i = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    exact hx ▸ H.zero_mem
  let ι : ZMod p →+ Q :=
    { toFun := fun c ↦ c • q₀, map_zero' := by simp, map_add' := fun a b ↦ add_smul a b q₀ }
  have hι_inj : Function.Injective ι := fun a b hab ↦ by
    by_contra hne
    have hsub : (a - b) • q₀ = 0 := by change ι (a - b) = 0; rw [map_sub, hab, sub_self]
    have hq0_eq : q₀ = (a - b)⁻¹ • ((a - b) • q₀) := by rw [inv_smul_smul₀ (sub_ne_zero.mpr hne)]
    exact hq₀ (by rwa [hsub, smul_zero] at hq0_eq)
  have hι_bij : Function.Bijective ι :=
    (Fintype.bijective_iff_injective_and_card ι).mpr ⟨hι_inj, by rw [ZMod.card, hQ_fintype]⟩
  let e : Q ≃+ ZMod p := (AddEquiv.ofBijective ι hι_bij).symm
  let φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p :=
    (e.toAddMonoidHom.comp (QuotientAddGroup.mk' H)).toZModLinearMap p
  have hker : (LinearMap.ker φ).toAddSubgroup = H := by
    ext x; change e (QuotientAddGroup.mk' H x) = 0 ↔ x ∈ H
    rw [map_eq_zero_iff e e.injective, ← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
  refine ⟨φ, fun h0 ↦ ?_, hker⟩; rw [h0, LinearMap.ker_zero] at hker
  have hind : H.index = 1 := by rw [← hker]; exact AddSubgroup.index_top
  omega
private theorem exists_unit_smul_of_ker_eq {d p : ℕ} [Fact p.Prime]
    {φ ψ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p} (hφ : φ ≠ 0)
    (hker : LinearMap.ker φ = LinearMap.ker ψ) : ∃ u : (ZMod p)ˣ, ψ = (u : ZMod p) • φ := by
  have ⟨v, hv⟩ : ∃ v : Fin d → ZMod p, φ v ≠ 0 := by
    by_contra hall; push Not at hall; exact hφ (LinearMap.ext hall)
  have hψv : ψ v ≠ 0 := fun h0 ↦ hv (LinearMap.mem_ker.mp (hker.symm ▸ LinearMap.mem_ker.mpr h0))
  refine ⟨Units.mk0 (ψ v * (φ v)⁻¹) (mul_ne_zero hψv (inv_ne_zero hv)), LinearMap.ext fun x ↦ ?_⟩
  have hψ_mem : ψ (x - (φ x * (φ v)⁻¹) • v) = 0 := LinearMap.mem_ker.mp (hker ▸ by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv,
      mul_one, sub_self])
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hψ_mem
  rw [hψ_mem, LinearMap.smul_apply, smul_eq_mul]
  change φ x * (φ v)⁻¹ * ψ v = (ψ v * (φ v)⁻¹) * φ x; ring

/-- If `H` is a bad hyperplane (`p ≥ 2`), the unique `H`-invariant independent set is `∅`. -/
theorem hyperplaneFixedSets_eq_singleton_empty_of_isBadHyperplane {d p : ℕ} [NeZero p]
    (hp : 2 ≤ p) {H : AddSubgroup (Fin d → ZMod p)} (hbad : IsBadHyperplane H) :
    hyperplaneFixedSets H = {∅} := by
  have : Fact (1 < p) := ⟨by omega⟩; rcases hbad with ⟨_, i, hi⟩; ext I
  simp only [mem_hyperplaneFixedSets_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hI_indep, hI_inv⟩ ↦ ?_,
    fun h ↦ by subst h; exact ⟨(torusGraph d p).empty_mem_indepSets, fun _ _ ↦ by simp⟩⟩
  rcases I.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · exact h0
  · exfalso; let e : Fin d → ZMod p := Pi.single i 1
    have hxe : x + e ∈ I := by rw [← hI_inv e hi, Finset.mem_image]; exact ⟨x, hx, rfl⟩
    have hne : x ≠ x + e := fun h ↦
      (one_ne_zero (α := ZMod p)) (by simpa [e] using congr_fun (sub_eq_zero.mpr h.symm) i)
    exact (SimpleGraph.mem_indepSets_iff.mp hI_indep) hx hxe hne
      (torusGraph_adj_iff.mpr ⟨hne, i, Or.inr (by simp [e])⟩)
/-- For any bad hyperplane `H` (`p ≥ 2`), `F(H) = 1`. -/
theorem hyperplaneFixedCount_eq_one_of_isBadHyperplane {d p : ℕ} (hp : 2 ≤ p)
    {H : AddSubgroup (Fin d → ZMod p)} (hbad : IsBadHyperplane H) :
    hyperplaneFixedCount H = 1 := by
  have : NeZero p := ⟨by omega⟩
  rw [hyperplaneFixedCount_eq_card,
    hyperplaneFixedSets_eq_singleton_empty_of_isBadHyperplane hp hbad, Finset.card_singleton]
/-- For a bad functional `φ` (`p` prime), `F(ker φ) = 1`. -/
theorem hyperplaneFixedCount_ker_eq_one_of_isBadFunctional {d p : ℕ} (hp : p.Prime)
    {φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p} (hbad : IsBadFunctional φ) :
    hyperplaneFixedCount (LinearMap.ker φ).toAddSubgroup = 1 :=
  hyperplaneFixedCount_eq_one_of_isBadHyperplane hp.two_le
    ((isBadHyperplane_ker_iff hp φ).mpr hbad)

private theorem filter_ker_image_eq {d p : ℕ} [NeZero p]
    {φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p} {I : Finset (Fin d → ZMod p)}
    (hinv : ∀ h ∈ (LinearMap.ker φ).toAddSubgroup, I.image (· + h) = I) :
    (Finset.univ.filter fun x ↦ φ x ∈ I.image φ) = I := by
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hk : x - y ∈ (LinearMap.ker φ).toAddSubgroup := by
    change φ (x - y) = 0; rw [map_sub, hyx, sub_self]
  rw [← hinv (x - y) hk, Finset.mem_image]; exact ⟨y, hy, add_sub_cancel y x⟩
private theorem image_mem_indepSets_circulant_of_ker_inv {d p : ℕ} [NeZero p]
    {φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p} {I : Finset (Fin d → ZMod p)}
    (hI : I ∈ (torusGraph d p).indepSets)
    (hinv : ∀ h ∈ (LinearMap.ker φ).toAddSubgroup, I.image (· + h) = I) :
    I.image φ ∈ (SimpleGraph.addCayley (circulantConnSet φ)).indepSets := by
  rw [SimpleGraph.mem_indepSets_iff] at hI ⊢; intro u hu v hv huv hadj
  rcases Finset.mem_coe.mp hu |> Finset.mem_image.mp with ⟨x, hx, rfl⟩
  rcases Finset.mem_coe.mp hv |> Finset.mem_image.mp with ⟨y₀, hy₀, hφy₀⟩
  rw [SimpleGraph.addCayley_adj] at hadj
  have hsub_mem : φ x - v ∈ circulantConnSet φ := by
    rcases hadj.2 with h1 | h2
    · rcases mem_circulantConnSet_iff.mp h1 with ⟨⟨i, hi | hi⟩, _⟩
      · exact mem_circulantConnSet_iff.mpr ⟨⟨i, Or.inr (by rw [← hi]; abel)⟩, sub_ne_zero.mpr huv⟩
      · exact mem_circulantConnSet_iff.mpr
          ⟨⟨i, Or.inl (by rw [← neg_neg (φ (Pi.single i 1)), ← hi]; abel)⟩, sub_ne_zero.mpr huv⟩
    · rwa [show -v + φ x = φ x - v by abel] at h2
  have close_step (y : Fin d → ZMod p) (hφy : φ y = v)
      (hsub : ∃ i, x - y = Pi.single i 1 ∨ x - y = -Pi.single i 1) : False := by
    have hk : y - y₀ ∈ (LinearMap.ker φ).toAddSubgroup := by
      change φ (y - y₀) = 0; rw [map_sub, hφy, hφy₀, sub_self]
    have hyI : y ∈ I := by
      rw [← hinv (y - y₀) hk, Finset.mem_image]; exact ⟨y₀, hy₀, add_sub_cancel y₀ y⟩
    have hxy : x ≠ y := fun heq ↦ huv (by rw [← hφy, heq])
    exact hI hx hyI hxy (torusGraph_adj_iff.mpr ⟨hxy, hsub⟩)
  rcases (mem_circulantConnSet_iff.mp hsub_mem).1 with ⟨i, hi | hi⟩
  · exact close_step (x - Pi.single i 1) (by rw [map_sub, ← hi]; abel) ⟨i, Or.inl (by simp)⟩
  · exact close_step (x + Pi.single i 1)
      (by rw [map_add, show φ (Pi.single i 1) = -(φ x - v) by rw [hi, neg_neg]]; abel)
      ⟨i, Or.inr (by simp)⟩
private theorem preimage_mem_indepSets_torus_of_isGoodFunctional {d p : ℕ} [NeZero p]
    {φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p} (hgood : IsGoodFunctional φ)
    {S : Finset (ZMod p)} (hS : S ∈ (SimpleGraph.addCayley (circulantConnSet φ)).indepSets) :
    (Finset.univ.filter fun x ↦ φ x ∈ S) ∈ (torusGraph d p).indepSets := by
  rw [SimpleGraph.mem_indepSets_iff] at hS ⊢; intro x hx y hy _ hadj
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  rcases torusGraph_adj_iff.mp hadj with ⟨_, i, hsub | hsub⟩
  · have hdiff : φ x - φ y = φ (Pi.single i 1) := by rw [← map_sub, hsub]
    have hne : φ x ≠ φ y := sub_ne_zero.mp (hdiff ▸ hgood.2 i)
    exact hS hx hy hne ((SimpleGraph.addCayley_adj _ _ _).mpr ⟨hne, Or.inr <| by
      rw [show -φ y + φ x = φ x - φ y by abel, hdiff]
      exact mem_circulantConnSet_iff.mpr ⟨⟨i, Or.inl rfl⟩, hgood.2 i⟩⟩)
  · have hdiff : φ x - φ y = -φ (Pi.single i 1) := by rw [← map_sub, hsub, map_neg]
    have hne : φ x ≠ φ y := sub_ne_zero.mp (hdiff ▸ neg_ne_zero.mpr (hgood.2 i))
    exact hS hx hy hne ((SimpleGraph.addCayley_adj _ _ _).mpr ⟨hne, Or.inr <| by
      rw [show -φ y + φ x = φ x - φ y by abel, hdiff]
      exact mem_circulantConnSet_iff.mpr ⟨⟨i, Or.inr rfl⟩, neg_ne_zero.mpr (hgood.2 i)⟩⟩)

/-- For a good functional `φ` (`p` prime), `I ↦ I.image φ` is a bijection from `(ker φ)`-invariant
independent sets of `T_d(p)` onto `Ind(Cay(ℤ/pℤ, D_φ))`. -/
noncomputable def goodFunctionalIndepEquiv {d p : ℕ} [NeZero p] (hp : p.Prime)
    {φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p} (hgood : IsGoodFunctional φ) :
    hyperplaneFixedSets (LinearMap.ker φ).toAddSubgroup ≃
      (SimpleGraph.addCayley (circulantConnSet φ)).indepSets where
  toFun I := ⟨I.1.image φ, image_mem_indepSets_circulant_of_ker_inv
    (mem_hyperplaneFixedSets_iff.mp I.2).1 (mem_hyperplaneFixedSets_iff.mp I.2).2⟩
  invFun S := ⟨Finset.univ.filter fun x ↦ φ x ∈ S.1, mem_hyperplaneFixedSets_iff.mpr
    ⟨preimage_mem_indepSets_torus_of_isGoodFunctional hgood S.2, fun h hh ↦ by
      have hh0 : φ h = 0 := hh; ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, hx, hEq⟩ ↦ hEq ▸ by rwa [map_add, hh0, add_zero],
        fun hy ↦ ⟨y - h, by rwa [map_sub, hh0, sub_zero], sub_add_cancel y h⟩⟩⟩⟩
  left_inv I := Subtype.ext (filter_ker_image_eq (mem_hyperplaneFixedSets_iff.mp I.2).2)
  right_inv S := Subtype.ext <| by
    have : Fact p.Prime := ⟨hp⟩; ext c
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hx, hxc⟩ ↦ hxc ▸ hx, fun hc ↦ ?_⟩
    obtain ⟨x, rfl⟩ := surjective_of_ne_zero hgood.1 c; exact ⟨x, hc, rfl⟩
@[simp, grind =] theorem goodFunctionalIndepEquiv_apply_coe {d p : ℕ} [NeZero p] (hp : p.Prime)
    {φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p} (hgood : IsGoodFunctional φ)
    (I : hyperplaneFixedSets (LinearMap.ker φ).toAddSubgroup) :
    (goodFunctionalIndepEquiv hp hgood I).1 = I.1.image φ := by rfl
/-- For a good functional `φ` (`p` prime), `F(ker φ) = c(φ)`. -/
theorem hyperplaneFixedCount_ker_eq_functionalCirculantCount {d p : ℕ} (hp : p.Prime)
    {φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p} (hgood : IsGoodFunctional φ) :
    hyperplaneFixedCount (LinearMap.ker φ).toAddSubgroup = functionalCirculantCount φ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [hyperplaneFixedCount_eq_card, functionalCirculantCount_apply,
    circulantIndepCount_eq_card_indepSets, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (goodFunctionalIndepEquiv hp hgood)

/-- Scaling `D ⊆ ℤ/pℤ` by any unit `u ∈ (ℤ/pℤ)ˣ` preserves `c(u • D) = c(D)`. -/
theorem circulantIndepCount_image_mul_unit (p : ℕ) (u : (ZMod p)ˣ) (D : Set (ZMod p)) :
    circulantIndepCount p ((fun x ↦ (u : ZMod p) * x) '' D) = circulantIndepCount p D := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · have : NeZero p := ⟨hp⟩
    rw [circulantIndepCount_eq_card_indepSets, circulantIndepCount_eq_card_indepSets]
    let D' : Set (ZMod p) := (fun x ↦ (u : ZMod p) * x) '' D
    have hinj : Function.Injective (fun z : ZMod p ↦ (u : ZMod p) * z) := fun a b h ↦ by
      have h' := congr_arg (((u⁻¹ : (ZMod p)ˣ) : ZMod p) * ·) h
      simpa [← mul_assoc] using h'
    have hadj_iff (x y : ZMod p) :
        (SimpleGraph.addCayley D').Adj ((u : ZMod p) * x) ((u : ZMod p) * y) ↔
          (SimpleGraph.addCayley D).Adj x y := by
      rw [SimpleGraph.addCayley_adj, SimpleGraph.addCayley_adj]
      have hmem (z : ZMod p) : (u : ZMod p) * z ∈ D' ↔ z ∈ D :=
        ⟨fun ⟨w, hw, hwu⟩ ↦ hinj hwu ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩
      have h1 : -((u : ZMod p) * x) + (u : ZMod p) * y = (u : ZMod p) * (-x + y) := by ring
      have h2 : -((u : ZMod p) * y) + (u : ZMod p) * x = (u : ZMod p) * (-y + x) := by ring
      rw [hinj.ne_iff, h1, h2, hmem, hmem]
    symm
    refine Finset.card_bij (fun S _ ↦ S.image fun x ↦ (u : ZMod p) * x)
      (fun S hS ↦ by
        rw [SimpleGraph.mem_indepSets_iff] at hS ⊢; intro a ha b hb hab hadj
        rcases Finset.mem_coe.mp ha |> Finset.mem_image.mp with ⟨x, hx, rfl⟩
        rcases Finset.mem_coe.mp hb |> Finset.mem_image.mp with ⟨y, hy, rfl⟩
        exact hS hx hy (fun h ↦ hab (by rw [h])) ((hadj_iff x y).mp hadj))
      (fun _ _ _ _ hEq ↦ Finset.image_injective hinj hEq)
      fun T hT ↦ ⟨T.image fun y ↦ ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * y, by
        rw [SimpleGraph.mem_indepSets_iff] at hT ⊢; intro x hx y hy hxy hadj
        rcases Finset.mem_coe.mp hx |> Finset.mem_image.mp with ⟨a, ha, rfl⟩
        rcases Finset.mem_coe.mp hy |> Finset.mem_image.mp with ⟨b, hb, rfl⟩
        have hadj' := (hadj_iff (((u⁻¹ : (ZMod p)ˣ) : ZMod p) * a)
          (((u⁻¹ : (ZMod p)ˣ) : ZMod p) * b)).mpr hadj
        simp only [← mul_assoc, Units.mul_inv, one_mul] at hadj'
        exact hT ha hb (fun h ↦ hxy (by rw [h])) hadj', by ext y; simp [← mul_assoc]⟩

/-- For prime `p`, the circulant independent-set count `c(φ)` depends only on `ker φ`. -/
theorem functionalCirculantCount_eq_of_ker_eq {d p : ℕ} (hp : p.Prime)
    {φ ψ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p} (hker : LinearMap.ker φ = LinearMap.ker ψ) :
    functionalCirculantCount φ = functionalCirculantCount ψ := by
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne φ 0 with rfl | hφ
  · rw [LinearMap.ker_zero] at hker; rw [LinearMap.ker_eq_top.mp hker.symm]
  · obtain ⟨u, rfl⟩ := exists_unit_smul_of_ker_eq hφ hker
    have hconn : circulantConnSet ((u : ZMod p) • φ) =
        (fun x ↦ (u : ZMod p) * x) '' circulantConnSet φ := by
      ext y
      simp only [mem_circulantConnSet_iff, LinearMap.smul_apply, smul_eq_mul, Set.mem_image]
      refine ⟨fun ⟨⟨i, hi⟩, hy0⟩ ↦ ?_, fun ⟨x, ⟨⟨i, hi⟩, hx0⟩, hxy⟩ ↦ ?_⟩
      · rcases hi with rfl | rfl
        · exact ⟨φ (Pi.single i 1), ⟨⟨i, Or.inl rfl⟩, right_ne_zero_of_mul hy0⟩, rfl⟩
        · exact ⟨-φ (Pi.single i 1), ⟨⟨i, Or.inr rfl⟩,
            neg_ne_zero.mpr (right_ne_zero_of_mul (neg_ne_zero.mp hy0))⟩, by ring⟩
      · subst hxy; rcases hi with rfl | rfl
        · exact ⟨⟨i, Or.inl rfl⟩, mul_ne_zero u.ne_zero hx0⟩
        · exact ⟨⟨i, Or.inr (by ring)⟩, mul_ne_zero u.ne_zero hx0⟩
    rw [functionalCirculantCount_apply, functionalCirculantCount_apply, hconn,
      circulantIndepCount_image_mul_unit]
/-- Kernel-invariance of the normalized circulant quotient `(c(φ) - 1) / p`. -/
theorem div_functionalCirculantCount_sub_one_eq_of_ker_eq {d p : ℕ} (hp : p.Prime)
    {φ ψ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p} (hker : LinearMap.ker φ = LinearMap.ker ψ) :
    (functionalCirculantCount φ - 1) / p = (functionalCirculantCount ψ - 1) / p := by
  rw [functionalCirculantCount_eq_of_ker_eq hp hker]

/-- For prime `p` and nonempty `D ⊆ (ℤ/pℤ) \ {0}`, `p ∣ (c(D) - 1)`. -/
theorem dvd_circulantIndepCount_sub_one {p : ℕ} (hp : p.Prime) {D : Set (ZMod p)}
    (hD : D.Nonempty) (h0 : (0 : ZMod p) ∉ D) : p ∣ (circulantIndepCount p D - 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩; rw [circulantIndepCount_eq_card_indepSets]
  let X := (SimpleGraph.addCayley D).indepSets
  rw [← Finset.card_erase_of_mem ((SimpleGraph.addCayley D).empty_mem_indepSets)]
  refine dvd_card_of_trans_invariant (X.erase ∅)
    (fun I hI g ↦ Finset.mem_erase.mpr ⟨Finset.image_eq_empty.not.mpr (Finset.mem_erase.mp hI).1,
      image_add_mem_indepSets_addCayley (Finset.mem_erase.mp hI).2 g⟩) fun I hI ↦ ?_
  rcases Finset.mem_erase.mp hI with ⟨hne, hIX⟩
  have hdvd : (finsetTransStab I).index ∣ p :=
    dvd_trans (finsetTransStab I).index_dvd_card (by rw [Nat.card_eq_fintype_card, ZMod.card])
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
  · exfalso; rw [AddSubgroup.index_eq_one] at h1
    obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have huniv (y : ZMod p) : y ∈ I := by
      have hy : I.image (· + (y - x₀)) = I := mem_finsetTransStab_iff.mp (by rw [h1]; trivial)
      rw [← hy, Finset.mem_image]; exact ⟨x₀, hx₀, add_sub_cancel x₀ y⟩
    obtain ⟨d₀, hd₀⟩ := hD; have hd₀_ne : d₀ ≠ 0 := fun hEq ↦ h0 (hEq ▸ hd₀)
    exact (SimpleGraph.mem_indepSets_iff.mp hIX) (huniv 0) (huniv d₀) hd₀_ne.symm
      ((SimpleGraph.addCayley_adj D 0 d₀).mpr ⟨hd₀_ne.symm, Or.inl (by simpa using hd₀)⟩)
  · rw [hp_eq]

/-- Exact orbit-sum identity `p * orb_1 = ∑_{[G : H] = p} (F(H) - 1)` (`d ≥ 1`, `p` prime). -/
theorem mul_torusTransOrbitCount_one_eq_sum_indexPSubgroups {d p : ℕ} (hd : 1 ≤ d)
    (hp : p.Prime) :
    p * torusTransOrbitCount d p 1 =
      ∑ H ∈ indexPSubgroups d p, (hyperplaneFixedCount H - 1) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let X := (torusGraph d p).indepSets; let X₁ := {I ∈ X | (finsetTransStab I).index = p}
  have hX₁_eq : X₁ = ({O ∈ torusTransOrbits d p | O.card = p ^ 1}).biUnion id := by
    ext I; simp only [X₁, Finset.mem_filter, Finset.mem_biUnion, mem_torusTransOrbits_iff,
      pow_one, id_eq]
    refine ⟨fun ⟨hI, hind⟩ ↦ ⟨torusTransOrbit I,
      ⟨⟨I, hI, rfl⟩, (card_torusTransOrbit_eq_index I).trans hind⟩,
        self_mem_torusTransOrbit I⟩, ?_⟩
    rintro ⟨_, ⟨⟨J, hJ, rfl⟩, hcard⟩, hIJ⟩
    have hEq := torusTransOrbit_eq_of_mem hIJ; rcases mem_torusTransOrbit_iff.mp hIJ with ⟨g, rfl⟩
    exact ⟨image_add_mem_indepSets_torus hJ g, by rwa [← card_torusTransOrbit_eq_index, hEq]⟩
  have hp_orb : p * torusTransOrbitCount d p 1 = X₁.card := by
    rw [hX₁_eq, Finset.card_biUnion
      ((pairwiseDisjoint_torusTransOrbits d p).subset fun _ hO ↦ (Finset.mem_filter.mp hO).1),
      Finset.sum_congr rfl (fun O hO ↦ by simpa using (Finset.mem_filter.mp hO).2),
      Finset.sum_const, smul_eq_mul, mul_comm, torusTransOrbitCount_eq_card_filter, pow_one]
  have hmaps : (X₁ : Set (Finset (Fin d → ZMod p))).MapsTo finsetTransStab
      (indexPSubgroups d p) := fun I hI ↦ mem_indexPSubgroups_iff.mpr (Finset.mem_filter.mp hI).2
  rw [hp_orb, Finset.card_eq_sum_card_fiberwise hmaps]; refine Finset.sum_congr rfl fun H hH ↦ ?_
  have hH_ind : H.index = p := mem_indexPSubgroups_iff.mp hH
  have hempty_fix : ∅ ∈ hyperplaneFixedSets H := mem_hyperplaneFixedSets_iff.mpr
    ⟨(torusGraph d p).empty_mem_indepSets, fun _ _ ↦ Finset.image_empty _⟩
  have hfiber_eq : {I ∈ X₁ | finsetTransStab I = H} = (hyperplaneFixedSets H).erase ∅ := by
    ext I; simp only [X₁, Finset.mem_filter, Finset.mem_erase, mem_hyperplaneFixedSets_iff]
    refine ⟨fun ⟨⟨hIX, hind⟩, hEq⟩ ↦ ?_, fun ⟨hne, hIX, hinv⟩ ↦ ?_⟩
    · subst hEq; refine ⟨?_, hIX, fun h hh ↦ mem_finsetTransStab_iff.mp hh⟩
      rintro rfl
      have htop : finsetTransStab (∅ : Finset (Fin d → ZMod p)) = ⊤ := by
        ext g; simp [mem_finsetTransStab_iff]
      rw [htop, AddSubgroup.index_top] at hind; exact hp.ne_one hind.symm
    · have hle : H ≤ finsetTransStab I := fun h hh ↦ mem_finsetTransStab_iff.mpr (hinv h hh)
      have hmul : H.relIndex (finsetTransStab I) * (finsetTransStab I).index = p := by
        rw [AddSubgroup.relIndex_mul_index hle, hH_ind]
      have hdvd_p : (finsetTransStab I).index ∣ p := ⟨H.relIndex (finsetTransStab I), by linarith⟩
      rcases hp.eq_one_or_self_of_dvd _ hdvd_p with h1 | hp_eq
      · exfalso; exact hne (eq_empty_of_finsetTransStab_eq_top hd hp.two_le hIX
          (AddSubgroup.index_eq_one.mp h1))
      · rw [hp_eq] at hmul
        have hrel1 := Nat.eq_of_mul_eq_mul_right hp.pos (hmul.trans (one_mul p).symm)
        exact ⟨⟨hIX, hp_eq⟩, le_antisymm (AddSubgroup.relIndex_eq_one.mp hrel1) hle⟩
  rw [hfiber_eq, Finset.card_erase_of_mem hempty_fix, hyperplaneFixedCount_eq_card]

private theorem sum_indexPSubgroups_intCast {d p : ℕ} (hd : 1 ≤ d) (hp : p.Prime) :
    ∑ H ∈ indexPSubgroups d p, ((hyperplaneFixedCount H : ℤ) - 1) =
      (p : ℤ) * torusTransOrbitCount d p 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hnat := congr_arg (Nat.cast (R := ℤ))
    (mul_torusTransOrbitCount_one_eq_sum_indexPSubgroups hd hp).symm
  rwa [Nat.cast_sum, Nat.cast_mul, Finset.sum_congr rfl fun H _ ↦
    by rw [Nat.cast_sub (one_le_hyperplaneFixedCount H), Nat.cast_one]] at hnat
/-- Congruence modulo `p^2`:
`a_d(p) ≡ 1 + ∑_{[G : H] = p} (F(H) - 1) (mod p^2)` for `d ≥ 1` and prime `p`. -/
theorem indepCountTorus_prime_modEq_one_add_sum_indexPSubgroups {d p : ℕ} (hd : 1 ≤ d)
    (hp : p.Prime) :
    (indepCountTorus d p : ℤ) ≡
      1 + ∑ H ∈ indexPSubgroups d p, ((hyperplaneFixedCount H : ℤ) - 1) [ZMOD (p : ℤ) ^ 2] := by
  rw [sum_indexPSubgroups_intCast hd hp]
  exact indepCountTorus_prime_modEq_one_add_mul_orbitCount hd hp

/-! ### 5. Good-Unit Sum Formula and Tameness of `2` and `3` -/

private theorem card_indepSets_top {V : Type*} [Fintype V] :
    (⊤ : SimpleGraph V).indepSets.card = Fintype.card V + 1 := by
  classical
  have heq : (⊤ : SimpleGraph V).indepSets =
      insert ∅ (Finset.univ.image fun v : V ↦ ({v} : Finset V)) := by
    ext S; simp only [SimpleGraph.mem_indepSets_iff, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun hS ↦ ?_, fun h ↦ ?_⟩
    · rcases S.eq_empty_or_nonempty with h0 | ⟨v, hv⟩
      · exact Or.inl h0
      · refine Or.inr ⟨v, Finset.ext_iff.mpr fun w ↦
          ⟨fun hw ↦ (Finset.mem_singleton.mp hw).symm ▸ hv, fun hw ↦ Finset.mem_singleton.mpr ?_⟩⟩
        by_contra hne; exact hS hw hv hne (by simp [hne])
    · rcases h with rfl | ⟨v, rfl⟩
      · exact (SimpleGraph.mem_indepSets_iff).mp (⊤ : SimpleGraph V).empty_mem_indepSets
      · exact (SimpleGraph.mem_indepSets_iff).mp ((⊤ : SimpleGraph V).singleton_mem_indepSets v)
  rw [heq, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ, add_comm]
private theorem circulantIndepCount_eq_succ_of_compl_zero {n : ℕ} [NeZero n] {D : Set (ZMod n)}
    (hD : ∀ x : ZMod n, x ≠ 0 → x ∈ D) : circulantIndepCount n D = n + 1 := by
  have htop : SimpleGraph.addCayley D = ⊤ := by
    ext u v; simp only [SimpleGraph.addCayley_adj, SimpleGraph.top_adj]
    exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, Or.inl (hD (-u + v) fun h0 ↦ hne (by
      linear_combination -h0))⟩⟩
  rw [circulantIndepCount_eq_card_indepSets, htop, card_indepSets_top, ZMod.card]
private theorem circulantIndepCount_one_neg_one {n : ℕ} (hn : 2 ≤ n) :
    circulantIndepCount n {(1 : ZMod n), -1} = Nat.lucas n := by
  have : NeZero n := ⟨by omega⟩
  rw [circulantIndepCount_eq_card_indepSets, ← indepCountTorus_one_eq_lucas hn,
    indepCountTorus_eq_card_indepSets]; symm
  have hsub_iff (x y : Fin 1 → ZMod n) (c : ZMod n) : x - y = Pi.single 0 c ↔ x 0 - y 0 = c :=
    ⟨fun h ↦ by simpa using congr_fun h 0,
      fun h ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; simpa using h⟩
  have hadj (x y : Fin 1 → ZMod n) : (torusGraph 1 n).Adj x y ↔
      (SimpleGraph.addCayley {(1 : ZMod n), -1}).Adj (x 0) (y 0) := by
    rw [torusGraph_adj_iff, SimpleGraph.addCayley_adj]
    have hne_iff : x ≠ y ↔ x 0 ≠ y 0 :=
      ⟨fun h h0 ↦ h (funext fun i ↦ Subsingleton.elim i 0 ▸ h0), fun h hEq ↦ h (congr_fun hEq 0)⟩
    have hneg : (-(Pi.single 0 (1 : ZMod n) : Fin 1 → ZMod n)) = Pi.single 0 (-1) := by
      ext i; fin_cases i; simp
    rw [hne_iff]; refine and_congr_right fun _ ↦ ?_
    simp only [Fin.exists_fin_one, hneg, hsub_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with h | h <;> [exact Or.inr (Or.inl (by rw [← h]; abel));
        exact Or.inr (Or.inr (by rw [← h]; abel))]
    · rcases h with (h | h) | (h | h)
      · exact Or.inr (by rw [← h]; abel)
      · exact Or.inl (by rw [← neg_neg (1 : ZMod n), ← h]; abel)
      · exact Or.inl (by rw [← h]; abel)
      · exact Or.inr (by rw [← h]; abel)
  refine Finset.card_bij (fun I _ ↦ I.image fun x ↦ x 0)
    (fun I hI ↦ by
      rw [SimpleGraph.mem_indepSets_iff] at hI ⊢; intro a ha b hb hab hadj'
      rcases Finset.mem_coe.mp ha |> Finset.mem_image.mp with ⟨x, hx, rfl⟩
      rcases Finset.mem_coe.mp hb |> Finset.mem_image.mp with ⟨y, hy, rfl⟩
      exact hI hx hy (fun h ↦ hab (congr_fun h 0)) ((hadj x y).mpr hadj'))
    (fun _ _ _ _ hEq ↦ Finset.image_injective
      (fun x y h0 ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ h0) hEq)
    fun S hS ↦ ⟨S.image (fun c _ ↦ c), by
      rw [SimpleGraph.mem_indepSets_iff] at hS ⊢; intro x hx y hy hxy hadj'
      rcases Finset.mem_coe.mp hx |> Finset.mem_image.mp with ⟨a, ha, rfl⟩
      rcases Finset.mem_coe.mp hy |> Finset.mem_image.mp with ⟨b, hb, rfl⟩
      exact hS ha hb (fun h ↦ hxy (by rw [h])) ((hadj _ _).mp hadj'), by ext c; simp⟩
private def dotFunctional {d p : ℕ} (c : Fin d → ZMod p) :
    (Fin d → ZMod p) →ₗ[ZMod p] ZMod p where
  toFun x := ∑ i : Fin d, c i * x i
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
private theorem dotFunctional_single {d p : ℕ} (c : Fin d → ZMod p) (i : Fin d) :
    dotFunctional c (Pi.single i 1) = c i := by simp [dotFunctional, Pi.single_apply]
private theorem eq_dotFunctional {d p : ℕ} (φ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p) :
    φ = dotFunctional fun i ↦ φ (Pi.single i 1) := by
  apply LinearMap.ext; intro x
  have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ZMod p) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]; simp only [map_smul, smul_eq_mul, dotFunctional, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
private theorem card_units_zmod_prime {p : ℕ} [NeZero p] (hp : p.Prime) :
    Fintype.card (ZMod p)ˣ = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩; rw [← Finset.card_univ]
  have hcard : ((Finset.univ : Finset (ZMod p)).erase 0).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  rw [← hcard]; exact Finset.card_bij (fun u _ ↦ (u : ZMod p))
    (fun u _ ↦ Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Units.ext h)
    fun x hx ↦ ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩
private theorem mul_pred_sum_hyperplaneFixedCount_eq_sum_units {d p : ℕ} [NeZero p] (hd : 1 ≤ d)
    (hp : p.Prime) :
    (p - 1) * ∑ H ∈ indexPSubgroups d p, (hyperplaneFixedCount H - 1) =
      ∑ u : Fin d → (ZMod p)ˣ,
        (circulantIndepCount p
          {x | ∃ i : Fin d, x = (u i : ZMod p) ∨ x = -(u i : ZMod p)} - 1) := by
  classical
  have : Fact p.Prime := ⟨hp⟩; let goodH := {H ∈ indexPSubgroups d p | IsGoodHyperplane H}
  have hsum_good : ∑ H ∈ indexPSubgroups d p, (hyperplaneFixedCount H - 1) =
      ∑ H ∈ goodH, (hyperplaneFixedCount H - 1) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun H hH hnot ↦ ?_
    have hH_ind : H.index = p := mem_indexPSubgroups_iff.mp hH
    have hnot_good : ¬ IsGoodHyperplane H := fun hg ↦ hnot (Finset.mem_filter.mpr ⟨hH, hg⟩)
    rw [isGoodHyperplane_iff, not_and, not_forall] at hnot_good
    obtain ⟨i, hi⟩ := hnot_good hH_ind; rw [not_not] at hi
    rw [hyperplaneFixedCount_eq_one_of_isBadHyperplane hp.two_le ⟨hH_ind, i, hi⟩]; rfl
  rw [hsum_good]
  let unitΦ (u : Fin d → (ZMod p)ˣ) : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p :=
    dotFunctional fun i ↦ (u i : ZMod p)
  let unitH (u : Fin d → (ZMod p)ˣ) : AddSubgroup (Fin d → ZMod p) :=
    (LinearMap.ker (unitΦ u)).toAddSubgroup
  have hgood_u (u : Fin d → (ZMod p)ˣ) : IsGoodFunctional (unitΦ u) :=
    (isGoodFunctional_iff_forall hd _).mpr fun i ↦ by
      rw [dotFunctional_single]; exact (u i).ne_zero
  have hmaps : (↑(Finset.univ : Finset (Fin d → (ZMod p)ˣ)) : Set (Fin d → (ZMod p)ˣ)).MapsTo
      unitH goodH := fun u _ ↦ by
    have hgH := (isGoodHyperplane_ker_iff hp (unitΦ u)).mpr (hgood_u u)
    exact Finset.mem_filter.mpr ⟨mem_indexPSubgroups_iff.mpr hgH.1, hgH⟩
  have hval_u (u : Fin d → (ZMod p)ˣ) :
      circulantIndepCount p {x | ∃ i : Fin d, x = (u i : ZMod p) ∨ x = -(u i : ZMod p)} =
        hyperplaneFixedCount (unitH u) := by
    rw [hyperplaneFixedCount_ker_eq_functionalCirculantCount hp (hgood_u u),
      functionalCirculantCount_apply, circulantConnSet_eq_of_isGoodFunctional (hgood_u u)]
    simp only [unitΦ, dotFunctional_single]
  simp_rw [hval_u]; rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H hH ↦ ?_
  have hH_good : IsGoodHyperplane H := (Finset.mem_filter.mp hH).2
  obtain ⟨φ, _, hker_φ⟩ := exists_functional_ker_eq_of_index_eq hp hH_good.1
  have hφ_good : IsGoodFunctional φ := (isGoodHyperplane_ker_iff hp φ).mp (hker_φ.symm ▸ hH_good)
  let u₀ : Fin d → (ZMod p)ˣ := fun i ↦ Units.mk0 (φ (Pi.single i 1)) (hφ_good.2 i)
  have hu₀_H : unitH u₀ = H := by
    dsimp [unitH]; rw [show unitΦ u₀ = φ from (eq_dotFunctional φ).symm, hker_φ]
  rw [Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2],
    Finset.sum_const, smul_eq_mul]; congr 1
  have hfiber_img : {u ∈ (Finset.univ : Finset (Fin d → (ZMod p)ˣ)) | unitH u = H} =
      Finset.univ.image (fun a : (ZMod p)ˣ ↦ fun i ↦ a * u₀ i) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun huH ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · rw [← hu₀_H] at huH
      obtain ⟨a, ha⟩ := exists_unit_smul_of_ker_eq (hgood_u u₀).1
        (Submodule.ext fun x ↦ AddSubgroup.ext_iff.mp huH.symm x)
      refine ⟨a, funext fun i ↦ Units.ext ?_⟩
      have hi := LinearMap.congr_fun ha (Pi.single i 1)
      simp only [unitΦ, LinearMap.smul_apply, dotFunctional_single, smul_eq_mul] at hi
      exact hi.symm
    · subst ha; rw [← hu₀_H]; apply AddSubgroup.ext; intro x
      have hsmul : unitΦ (fun i ↦ a * u₀ i) = (a : ZMod p) • unitΦ u₀ := by
        ext y; simp [unitΦ, dotFunctional, Finset.mul_sum, mul_assoc]
      change x ∈ LinearMap.ker (unitΦ (fun i ↦ a * u₀ i)) ↔ x ∈ LinearMap.ker (unitΦ u₀)
      rw [hsmul]; simp [LinearMap.mem_ker, a.ne_zero]
  have hinj_scale : Function.Injective (fun a : (ZMod p)ˣ ↦ fun i : Fin d ↦ a * u₀ i) :=
    fun _ _ hab ↦ mul_right_cancel (congr_fun hab ⟨0, hd⟩)
  rw [hfiber_img, Finset.card_image_of_injective _ hinj_scale, Finset.card_univ,
    card_units_zmod_prime hp]
private theorem torusTransOrbitCount_two_one {d : ℕ} (hd : 1 ≤ d) :
    torusTransOrbitCount d 2 1 = 1 := by
  have hmul := mul_pred_sum_hyperplaneFixedCount_eq_sum_units hd Nat.prime_two
  have huniv : (Finset.univ : Finset (Fin d → (ZMod 2)ˣ)) = {fun _ ↦ 1} := by
    ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact funext fun i ↦ (by decide : ∀ a : (ZMod 2)ˣ, a = 1) (u i)
  have hconn : ∀ x : ZMod 2, x ≠ 0 →
      x ∈ {y : ZMod 2 | ∃ _ : Fin d, y = ((1 : (ZMod 2)ˣ) : ZMod 2) ∨
        y = -((1 : (ZMod 2)ˣ) : ZMod 2)} :=
    fun x hx ↦ ⟨⟨0, hd⟩, Or.inl ((by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) x hx)⟩
  rw [huniv, Finset.sum_singleton, circulantIndepCount_eq_succ_of_compl_zero hconn] at hmul
  have horb := mul_torusTransOrbitCount_one_eq_sum_indexPSubgroups hd Nat.prime_two; omega
private theorem torusTransOrbitCount_three_one {d : ℕ} (hd : 1 ≤ d) :
    torusTransOrbitCount d 3 1 = 2 ^ (d - 1) := by
  have hmul := mul_pred_sum_hyperplaneFixedCount_eq_sum_units hd Nat.prime_three
  have h3_unit : ∀ (a : (ZMod 3)ˣ) (x : ZMod 3), x ≠ 0 → x = a ∨ x = -a := by decide
  have hterm (u : Fin d → (ZMod 3)ˣ) :
      circulantIndepCount 3 {x | ∃ i : Fin d, x = (u i : ZMod 3) ∨ x = -(u i : ZMod 3)} = 4 :=
    circulantIndepCount_eq_succ_of_compl_zero fun x hx ↦ ⟨⟨0, hd⟩, h3_unit (u ⟨0, hd⟩) x hx⟩
  simp_rw [hterm] at hmul
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, card_units_zmod_prime Nat.prime_three, smul_eq_mul] at hmul
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd; rw [Nat.add_sub_cancel]
  rw [show (3 - 1 : ℕ) ^ (m + 1) = 2 * 2 ^ m from pow_succ' 2 m] at hmul
  have horb := mul_torusTransOrbitCount_one_eq_sum_indexPSubgroups (by omega : 1 ≤ m + 1)
    Nat.prime_three
  omega

/-- For every `d ≥ 1`, `a_d(2) ≡ 3 (mod 4)` in `ℤ`. -/
theorem indepCountTorus_two_intCast_modEq {d : ℕ} (hd : 1 ≤ d) :
    (indepCountTorus d 2 : ℤ) ≡ 3 [ZMOD 4] := by
  have hmod := indepCountTorus_prime_modEq_one_add_mul_orbitCount hd Nat.prime_two
  rw [torusTransOrbitCount_two_one hd] at hmod; simpa using hmod
/-- Natural-number congruence `a_d(2) ≡ 3 (mod 4)` for `d ≥ 1`. -/
theorem indepCountTorus_two_modEq {d : ℕ} (hd : 1 ≤ d) : indepCountTorus d 2 ≡ 3 [MOD 4] :=
  Int.natCast_modEq_iff.mp (indepCountTorus_two_intCast_modEq hd)
/-- For every `d ≥ 1`, `a_d(3) ≡ 1 + 3 * 2^{d - 1} (mod 9)` in `ℤ`. -/
theorem indepCountTorus_three_intCast_modEq {d : ℕ} (hd : 1 ≤ d) :
    (indepCountTorus d 3 : ℤ) ≡ 1 + 3 * 2 ^ (d - 1) [ZMOD 9] := by
  have hmod := indepCountTorus_prime_modEq_one_add_mul_orbitCount hd Nat.prime_three
  rw [torusTransOrbitCount_three_one hd] at hmod; simpa using hmod
/-- Natural-number congruence `a_d(3) ≡ 1 + 3 * 2^{d - 1} (mod 9)` for `d ≥ 1`. -/
theorem indepCountTorus_three_modEq {d : ℕ} (hd : 1 ≤ d) :
    indepCountTorus d 3 ≡ 1 + 3 * 2 ^ (d - 1) [MOD 9] := by
  exact_mod_cast indepCountTorus_three_intCast_modEq hd
/-- For every `d ≥ 1`, `ν_2(a_d(2) - 1) = 1`. -/
theorem padicValInt_indepCountTorus_two_sub_one {d : ℕ} (hd : 1 ≤ d) :
    padicValInt 2 ((indepCountTorus d 2 : ℤ) - 1) = 1 := by
  rw [padicValInt_indepCountTorus_prime_sub_one_eq_one_iff hd Nat.prime_two,
    torusTransOrbitCount_two_one hd]; decide
/-- For every `d ≥ 1`, `ν_3(a_d(3) - 1) = 1`. -/
theorem padicValInt_indepCountTorus_three_sub_one {d : ℕ} (hd : 1 ≤ d) :
    padicValInt 3 ((indepCountTorus d 3 : ℤ) - 1) = 1 := by
  rw [padicValInt_indepCountTorus_prime_sub_one_eq_one_iff hd Nat.prime_three,
    torusTransOrbitCount_three_one hd]
  intro hdvd; have := Nat.prime_three.dvd_of_dvd_pow hdvd; omega
/-- The prime `2` is tame in every dimension `d ≥ 1`. -/
theorem isTamePrime_two {d : ℕ} (hd : 1 ≤ d) : IsTamePrime d 2 :=
  mem_tamePrimes_iff.mp (isTamePrime_of_padicValInt_eq_one hd Nat.prime_two
    (padicValInt_indepCountTorus_two_sub_one hd))
theorem two_mem_tamePrimes {d : ℕ} (hd : 1 ≤ d) : 2 ∈ tamePrimes d := isTamePrime_two hd
/-- The prime `3` is tame in every dimension `d ≥ 1`. -/
theorem isTamePrime_three {d : ℕ} (hd : 1 ≤ d) : IsTamePrime d 3 :=
  mem_tamePrimes_iff.mp (isTamePrime_of_padicValInt_eq_one hd Nat.prime_three
    (padicValInt_indepCountTorus_three_sub_one hd))
theorem three_mem_tamePrimes {d : ℕ} (hd : 1 ≤ d) : 3 ∈ tamePrimes d := isTamePrime_three hd

/-! ### 6. Congruence Modulo `25` and Tameness Criterion at `p = 5` -/

private def isSignClassOne (a : (ZMod 5)ˣ) : Bool := (a : ZMod 5) == 1 || (a : ZMod 5) == 4
private theorem pair_iff_of_isSignClassOne :
    ∀ a : (ZMod 5)ˣ, isSignClassOne a = true →
      ∀ x : ZMod 5, (x = a ∨ x = -a) ↔ (x = 1 ∨ x = -1) := by decide
private theorem pair_iff_of_not_isSignClassOne :
    ∀ a : (ZMod 5)ˣ, isSignClassOne a = false →
      ∀ x : ZMod 5, (x = a ∨ x = -a) ↔ (x = 2 ∨ x = -2) := by decide
private theorem card_filter_pi_signClass (d : ℕ) (b : Bool) (hb :
    (Finset.univ.filter fun a : (ZMod 5)ˣ ↦ isSignClassOne a = b).card = 2) :
    (Finset.univ.filter fun u : Fin d → (ZMod 5)ˣ ↦ ∀ i : Fin d, isSignClassOne (u i) = b).card =
      2 ^ d := by
  let S : Finset (ZMod 5)ˣ := Finset.univ.filter fun a ↦ isSignClassOne a = b
  have hbij : (Finset.univ : Finset (Fin d → S)).card =
      (Finset.univ.filter fun u : Fin d → (ZMod 5)ˣ ↦ ∀ i, isSignClassOne (u i) = b).card :=
    Finset.card_bij (fun f _ i ↦ (f i).1)
      (fun f _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun i ↦ (Finset.mem_filter.mp (f i).2).2⟩)
      (fun _ _ _ _ h ↦ funext fun i ↦ Subtype.ext (congr_fun h i))
      fun u hu ↦ ⟨fun i ↦ ⟨u i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hu).2 i⟩⟩, Finset.mem_univ _, rfl⟩
  rw [← hbij, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_coe, hb]
private theorem torusTransOrbitCount_five_one {d : ℕ} (hd : 1 ≤ d) :
    torusTransOrbitCount d 5 1 = 2 ^ (d - 1) + 4 ^ (d - 1) := by
  classical
  have hp5 : Nat.Prime 5 := by decide
  have hl5 : Nat.lucas 5 = 11 := by rw [Nat.lucas_succ_eq_fib_add_fib_add_two]; decide
  have hmul := mul_pred_sum_hyperplaneFixedCount_eq_sum_units hd hp5
  let U : Finset (Fin d → (ZMod 5)ˣ) := Finset.univ
  let UA := U.filter fun u ↦ ∀ i : Fin d, isSignClassOne (u i) = true
  let UB := U.filter fun u ↦ ∀ i : Fin d, isSignClassOne (u i) = false
  let UM := U \ (UA ∪ UB)
  have hdisj_AB : Disjoint UA UB := Finset.disjoint_left.mpr fun u huA huB ↦ by
    have h1 := (Finset.mem_filter.mp huA).2 ⟨0, hd⟩
    have h2 := (Finset.mem_filter.mp huB).2 ⟨0, hd⟩; rw [h1] at h2; exact Bool.noConfusion h2
  have hUA_card : UA.card = 2 ^ d := card_filter_pi_signClass d true (by decide)
  have hUB_card : UB.card = 2 ^ d := card_filter_pi_signClass d false (by decide)
  have hU_card : U.card = 4 ^ d := by
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, card_units_zmod_prime hp5]
  have hsub_U : UA ∪ UB ⊆ U := fun _ _ ↦ Finset.mem_univ _
  have hUM_card : UM.card = 4 ^ d - 2 * 2 ^ d := by
    have hs := Finset.card_sdiff_add_card_eq_card hsub_U
    rw [Finset.card_union_of_disjoint hdisj_AB, hUA_card, hUB_card, hU_card] at hs
    change UM.card + (2 ^ d + 2 ^ d) = 4 ^ d at hs; omega
  let f (u : Fin d → (ZMod 5)ˣ) : ℕ :=
    circulantIndepCount 5 {x | ∃ i : Fin d, x = (u i : ZMod 5) ∨ x = -(u i : ZMod 5)} - 1
  have hf_UA : ∀ u ∈ UA, f u = 10 := fun u hu ↦ by
    have huA := (Finset.mem_filter.mp hu).2
    have hconn : {x | ∃ i : Fin d, x = (u i : ZMod 5) ∨ x = -(u i : ZMod 5)} = {1, -1} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hx⟩ ↦ (pair_iff_of_isSignClassOne (u i) (huA i) x).mp hx,
        fun hx ↦ ⟨⟨0, hd⟩, (pair_iff_of_isSignClassOne (u ⟨0, hd⟩) (huA ⟨0, hd⟩) x).mpr hx⟩⟩
    dsimp [f]; rw [hconn, circulantIndepCount_one_neg_one (by decide), hl5]
  have hf_UB : ∀ u ∈ UB, f u = 10 := fun u hu ↦ by
    have huB := (Finset.mem_filter.mp hu).2
    have hconn : {x | ∃ i : Fin d, x = (u i : ZMod 5) ∨ x = -(u i : ZMod 5)} = {2, -2} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hx⟩ ↦ (pair_iff_of_not_isSignClassOne (u i) (huB i) x).mp hx,
        fun hx ↦ ⟨⟨0, hd⟩, (pair_iff_of_not_isSignClassOne (u ⟨0, hd⟩) (huB ⟨0, hd⟩) x).mpr hx⟩⟩
    let u2 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
    have himg : ({(2 : ZMod 5), -2} : Set (ZMod 5)) = (fun x ↦ (u2 : ZMod 5) * x) '' {1, -1} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, u2]
      exact (by decide : ∀ z : ZMod 5,
        (z = 2 ∨ z = -2) ↔ ∃ y : ZMod 5, (y = 1 ∨ y = -1) ∧ (2 : ZMod 5) * y = z) x
    dsimp [f]
    rw [hconn, himg, circulantIndepCount_image_mul_unit,
      circulantIndepCount_one_neg_one (by decide), hl5]
  have hf_UM : ∀ u ∈ UM, f u = 5 := fun u hu ↦ by
    rcases Finset.mem_sdiff.mp hu with ⟨_, hnotAB⟩; rw [Finset.mem_union, not_or] at hnotAB
    have ⟨iB, hiB⟩ : ∃ i : Fin d, isSignClassOne (u i) = false := by
      by_contra hall; push Not at hall
      exact hnotAB.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i ↦ Bool.eq_true_of_not_eq_false (hall i)⟩)
    have ⟨iA, hiA⟩ : ∃ i : Fin d, isSignClassOne (u i) = true := by
      by_contra hall; push Not at hall
      exact hnotAB.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i ↦ Bool.eq_false_iff.mpr (hall i)⟩)
    have hsplit : ∀ x : ZMod 5, x ≠ 0 → (x = 1 ∨ x = -1) ∨ (x = 2 ∨ x = -2) := by decide
    have hcompl : ∀ x : ZMod 5, x ≠ 0 →
        x ∈ {y | ∃ i : Fin d, y = (u i : ZMod 5) ∨ y = -(u i : ZMod 5)} := fun x hx ↦
      (hsplit x hx).elim (fun h ↦ ⟨iA, (pair_iff_of_isSignClassOne (u iA) hiA x).mpr h⟩)
        (fun h ↦ ⟨iB, (pair_iff_of_not_isSignClassOne (u iB) hiB x).mpr h⟩)
    dsimp [f]; rw [circulantIndepCount_eq_succ_of_compl_zero hcompl]
  have hsum_U : ∑ u ∈ U, f u = 2 ^ d * 10 + 2 ^ d * 10 + (4 ^ d - 2 * 2 ^ d) * 5 := by
    rw [(Finset.union_sdiff_of_subset hsub_U).symm, Finset.sum_union disjoint_sdiff_self_right,
      Finset.sum_union hdisj_AB, Finset.sum_congr rfl hf_UA, Finset.sum_congr rfl hf_UB,
      Finset.sum_congr rfl hf_UM, Finset.sum_const, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hUA_card, hUB_card, hUM_card]
  change (5 - 1) * ∑ H ∈ indexPSubgroups d 5, (hyperplaneFixedCount H - 1) = ∑ u ∈ U, f u at hmul
  rw [hsum_U] at hmul; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd; rw [Nat.add_sub_cancel]
  have hle_pow : 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by decide) m
  rw [pow_succ' 2 m, pow_succ' 4 m] at hmul
  have horb := mul_torusTransOrbitCount_one_eq_sum_indexPSubgroups (by omega : 1 ≤ m + 1) hp5
  omega

/-- For every `d ≥ 1`, `a_d(5) ≡ 1 + 5 * (2^{d - 1} + 4^{d - 1}) (mod 25)` in `ℤ`. -/
theorem indepCountTorus_five_intCast_modEq {d : ℕ} (hd : 1 ≤ d) :
    (indepCountTorus d 5 : ℤ) ≡ 1 + 5 * (2 ^ (d - 1) + 4 ^ (d - 1)) [ZMOD 25] := by
  have hmod := indepCountTorus_prime_modEq_one_add_mul_orbitCount hd (by decide : Nat.Prime 5)
  rw [torusTransOrbitCount_five_one hd] at hmod; push_cast at hmod; simpa using hmod

/-- Natural-number congruence `a_d(5) ≡ 1 + 5 * (2^{d - 1} + 4^{d - 1}) (mod 25)` (`d ≥ 1`). -/
theorem indepCountTorus_five_modEq {d : ℕ} (hd : 1 ≤ d) :
    indepCountTorus d 5 ≡ 1 + 5 * (2 ^ (d - 1) + 4 ^ (d - 1)) [MOD 25] := by
  exact_mod_cast indepCountTorus_five_intCast_modEq hd

/-- For every `d ≥ 1`, `ν_5(a_d(5) - 1) = 1 ↔ ¬ (d ≡ 3 [MOD 4])`. -/
theorem padicValInt_indepCountTorus_five_sub_one_eq_one_iff {d : ℕ} (hd : 1 ≤ d) :
    padicValInt 5 ((indepCountTorus d 5 : ℤ) - 1) = 1 ↔ ¬ (d ≡ 3 [MOD 4]) := by
  rw [padicValInt_indepCountTorus_prime_sub_one_eq_one_iff hd (by decide : Nat.Prime 5),
    torusTransOrbitCount_five_one hd]
  refine not_congr ?_; rw [← ZMod.natCast_eq_zero_iff]; push_cast
  let q := (d - 1) / 4; let r := (d - 1) % 4
  have hdr : d - 1 = 4 * q + r := (Nat.div_add_mod (d - 1) 4).symm
  have hr4 : r < 4 := Nat.mod_lt _ (by decide)
  have h2pow : (2 : ZMod 5) ^ (d - 1) = (2 : ZMod 5) ^ r := by
    rw [hdr, pow_add, pow_mul, show (2 : ZMod 5) ^ 4 = 1 by decide, one_pow, one_mul]
  have h4pow : (4 : ZMod 5) ^ (d - 1) = (4 : ZMod 5) ^ r := by
    rw [hdr, pow_add, pow_mul, show (4 : ZMod 5) ^ 4 = 1 by decide, one_pow, one_mul]
  have hd_mod : d % 4 = (r + 1) % 4 := by
    have hd_eq : d = 4 * q + (r + 1) := by omega
    conv_lhs => rw [hd_eq]; rw [Nat.mul_add_mod]
  rw [h2pow, h4pow, Nat.ModEq, hd_mod]; interval_cases r <;> decide

/-- Whenever `d ≥ 1` and `d ≢ 3 (mod 4)`, `5` is tame in dimension `d`. -/
theorem isTamePrime_five_of_not_modEq {d : ℕ} (hd : 1 ≤ d) (hmod : ¬ (d ≡ 3 [MOD 4])) :
    IsTamePrime d 5 :=
  mem_tamePrimes_iff.mp (isTamePrime_of_padicValInt_eq_one hd (by decide)
    ((padicValInt_indepCountTorus_five_sub_one_eq_one_iff hd).mpr hmod))
theorem five_mem_tamePrimes_of_not_modEq {d : ℕ} (hd : 1 ≤ d) (hmod : ¬ (d ≡ 3 [MOD 4])) :
    5 ∈ tamePrimes d := isTamePrime_five_of_not_modEq hd hmod

/-! ### 7. Two-Dimensional Four-Step Circulants, Errata Witness, and Symmetries -/

/-- The subset `𝔽_pˣ \ {±1}` of nontrivial non-sign units in `(ℤ/pℤ)ˣ` (empty at `p = 0`). -/
def fourStepUnits (p : ℕ) : Finset (ZMod p)ˣ :=
  if hp : p = 0 then ∅ else let _ : NeZero p := ⟨hp⟩; Finset.univ.filter fun r ↦ r ≠ 1 ∧ r ≠ -1
theorem fourStepUnits_def (p : ℕ) :
    fourStepUnits p = if hp : p = 0 then ∅ else
      let _ : NeZero p := ⟨hp⟩; Finset.univ.filter fun r ↦ r ≠ 1 ∧ r ≠ -1 := by rfl
@[simp, grind =] theorem fourStepUnits_zero : fourStepUnits 0 = ∅ := by simp [fourStepUnits]
theorem fourStepUnits_eq_filter (p : ℕ) [NeZero p] :
    fourStepUnits p = Finset.univ.filter fun r ↦ r ≠ 1 ∧ r ≠ -1 := by
  rw [fourStepUnits_def, dite_eq_right_of_eq_false (eq_false (NeZero.ne p))]
@[simp, grind =] theorem mem_fourStepUnits_iff {p : ℕ} [NeZero p] {r : (ZMod p)ˣ} :
    r ∈ fourStepUnits p ↔ r ≠ 1 ∧ r ≠ -1 := by
  rw [fourStepUnits_eq_filter, Finset.mem_filter, and_iff_right (Finset.mem_univ r)]

/-- The independent-set count `i(Cay(ℤ/pℤ, {±1, ±r}))` of a four-step circulant graph. -/
noncomputable def fourStepCirculantIndepCount (p : ℕ) (r : (ZMod p)ˣ) : ℕ :=
  circulantIndepCount p {(1 : ZMod p), -1, (r : ZMod p), -(r : ZMod p)}
theorem fourStepCirculantIndepCount_def (p : ℕ) :
    fourStepCirculantIndepCount p =
      fun r : (ZMod p)ˣ ↦ circulantIndepCount p {(1 : ZMod p), -1, (r : ZMod p), -(r : ZMod p)} :=
  by rfl
@[simp, grind =] theorem fourStepCirculantIndepCount_apply (p : ℕ) (r : (ZMod p)ˣ) :
    fourStepCirculantIndepCount p r =
      circulantIndepCount p {(1 : ZMod p), -1, (r : ZMod p), -(r : ZMod p)} := by rfl

private theorem one_le_fourStepCirculantIndepCount {p : ℕ} [NeZero p] (r : (ZMod p)ˣ) :
    1 ≤ fourStepCirculantIndepCount p r := by
  rw [fourStepCirculantIndepCount_apply, circulantIndepCount_eq_card_indepSets]
  exact Finset.card_pos.mpr ⟨∅, (SimpleGraph.addCayley _).empty_mem_indepSets⟩
private theorem unit_ne_neg_self_of_odd_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (r : (ZMod p)ˣ) : r ≠ -r := by
  have : Fact p.Prime := ⟨hp⟩; intro hEq
  have hval : (r : ZMod p) = -(r : ZMod p) := by simpa using congr_arg Units.val hEq
  have h2r : (2 : ZMod p) * (r : ZMod p) = 0 := by linear_combination hval
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by simpa using (mul_eq_zero.mp h2r).resolve_right r.ne_zero
  have hp2 : p = 2 :=
    le_antisymm (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h2)) hp.two_le
  subst hp2; exact absurd hodd (by decide)
private theorem card_fourStepUnits {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (fourStepUnits p).card = p - 3 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have heq : fourStepUnits p = ((Finset.univ : Finset (ZMod p)ˣ).erase 1).erase (-1) := by
    ext r; simp [mem_fourStepUnits_iff, and_comm]
  have hmem : (-1 : (ZMod p)ˣ) ∈ (Finset.univ : Finset (ZMod p)ˣ).erase 1 :=
    Finset.mem_erase.mpr ⟨(unit_ne_neg_self_of_odd_prime hp hodd 1).symm, Finset.mem_univ _⟩
  rw [heq, Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ 1),
    Finset.card_univ, card_units_zmod_prime hp]; omega
private theorem sum_indexPSubgroups_two_eq_sum_units {p : ℕ} [NeZero p] (hp : p.Prime) :
    ∑ H ∈ indexPSubgroups 2 p, (hyperplaneFixedCount H - 1) =
      ∑ r : (ZMod p)ˣ, (fourStepCirculantIndepCount p r - 1) := by
  have hmul := mul_pred_sum_hyperplaneFixedCount_eq_sum_units (by decide : 1 ≤ 2) hp
  let g (u : Fin 2 → (ZMod p)ˣ) : ℕ :=
    circulantIndepCount p {x | ∃ i : Fin 2, x = (u i : ZMod p) ∨ x = -(u i : ZMod p)} - 1
  have hbij : ∑ u : Fin 2 → (ZMod p)ˣ, g u =
      ∑ ar ∈ (Finset.univ : Finset (ZMod p)ˣ) ×ˢ (Finset.univ : Finset (ZMod p)ˣ),
        g ![ar.1, ar.1 * ar.2] := by
    symm
    refine Finset.sum_bij (fun ar _ ↦ ![ar.1, ar.1 * ar.2]) (fun _ _ ↦ Finset.mem_univ _)
      (fun ⟨a₁, _⟩ _ ⟨a₂, _⟩ _ hEq ↦ by
        have ha : a₁ = a₂ := congr_fun hEq 0; subst ha
        exact Prod.ext rfl (mul_left_cancel (congr_fun hEq 1)))
      (fun u _ ↦ ⟨(u 0, (u 0)⁻¹ * u 1), Finset.mem_univ _, by ext i; fin_cases i <;> simp⟩)
      (fun _ _ ↦ rfl)
  have hg_eval (a r : (ZMod p)ˣ) : g ![a, a * r] = fourStepCirculantIndepCount p r - 1 := by
    have hset : {x | ∃ i : Fin 2, x = ((![a, a * r] i : (ZMod p)ˣ) : ZMod p) ∨
        x = -((![a, a * r] i : (ZMod p)ˣ) : ZMod p)} =
          (fun x ↦ (a : ZMod p) * x) '' {(1 : ZMod p), -1, (r : ZMod p), -(r : ZMod p)} := by
      ext x; simp only [Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Units.val_mul, Set.mem_ofPred_eq, Set.mem_image, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ((rfl | rfl) | (rfl | rfl))
        · exact ⟨1, Or.inl rfl, by ring⟩
        · exact ⟨-1, Or.inr (Or.inl rfl), by ring⟩
        · exact ⟨(r : ZMod p), Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨-(r : ZMod p), Or.inr (Or.inr (Or.inr rfl)), by ring⟩
      · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
        · exact Or.inl (Or.inl (by ring))
        · exact Or.inl (Or.inr (by ring))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by ring))
    dsimp [g]; rw [hset, circulantIndepCount_image_mul_unit, fourStepCirculantIndepCount_apply]
  rw [hbij, Finset.sum_product] at hmul; simp_rw [hg_eval] at hmul
  rw [Finset.sum_const, Finset.card_univ, card_units_zmod_prime hp, smul_eq_mul] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) hmul

/-- Two-dimensional scaled orbit-count formula for an odd prime `p`:
`p * orb_1 = ∑_{[G : H] = p} (F(H) - 1)` and
`p * orb_1 = 2 L_p - (p - 1) + ∑_{r ∈ 𝔽_pˣ \ {±1}} i(Cay(ℤ/pℤ, {±1, ±r}))`. -/
theorem torusTransOrbitCount_two_mul_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    p * torusTransOrbitCount 2 p 1 =
        ∑ H ∈ indexPSubgroups 2 p, (hyperplaneFixedCount H - 1) ∧
      (p : ℤ) * torusTransOrbitCount 2 p 1 =
        2 * (Nat.lucas p : ℤ) - ((p : ℤ) - 1) +
          ∑ r ∈ fourStepUnits p, (fourStepCirculantIndepCount p r : ℤ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h1 := mul_torusTransOrbitCount_one_eq_sum_indexPSubgroups (by decide : 1 ≤ 2) hp
  refine ⟨h1, ?_⟩
  have hcast := congr_arg (Nat.cast (R := ℤ)) (h1.trans (sum_indexPSubgroups_two_eq_sum_units hp))
  rw [Nat.cast_mul, Nat.cast_sum, Finset.sum_congr rfl fun r _ ↦
    by rw [Nat.cast_sub (one_le_fourStepCirculantIndepCount r), Nat.cast_one]] at hcast
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_units_zmod_prime hp,
    nsmul_eq_mul, mul_one, Nat.cast_sub hp.pos, Nat.cast_one] at hcast
  have huniv_split : (Finset.univ : Finset (ZMod p)ˣ) =
      insert 1 (insert (-1) (fourStepUnits p)) := by
    ext r; simp only [Finset.mem_univ, Finset.mem_insert, mem_fourStepUnits_iff, true_iff]; tauto
  rw [huniv_split, Finset.sum_insert (by simp [unit_ne_neg_self_of_odd_prime hp hodd 1]),
    Finset.sum_insert (by simp)] at hcast
  have hc1 : fourStepCirculantIndepCount p 1 = Nat.lucas p := by
    rw [fourStepCirculantIndepCount_apply, Units.val_one,
      show ({(1 : ZMod p), -1, 1, -1} : Set (ZMod p)) = {1, -1} by ext; simp,
      circulantIndepCount_one_neg_one hp.two_le]
  have hc_neg1 : fourStepCirculantIndepCount p (-1) = Nat.lucas p := by
    rw [fourStepCirculantIndepCount_apply, Units.val_neg, Units.val_one, neg_neg,
      show ({(1 : ZMod p), -1, -1, 1} : Set (ZMod p)) = {1, -1} by
        ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
      circulantIndepCount_one_neg_one hp.two_le]
  rw [hc1, hc_neg1] at hcast; linarith

/-- Exact integer division form of the two-dimensional orbit-count formula for odd prime `p`. -/
theorem torusTransOrbitCount_two_eq_div {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (torusTransOrbitCount 2 p 1 : ℤ) =
      (2 * (Nat.lucas p : ℤ) - ((p : ℤ) - 1) +
        ∑ r ∈ fourStepUnits p, (fourStepCirculantIndepCount p r : ℤ)) / (p : ℤ) := by
  rw [← (torusTransOrbitCount_two_mul_prime hp hodd).2,
    Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
/-- Rational `(1 / p)` form of the two-dimensional orbit-count formula for odd prime `p`. -/
theorem torusTransOrbitCount_two_ratCast {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (torusTransOrbitCount 2 p 1 : ℚ) =
        (1 / (p : ℚ)) * ∑ H ∈ indexPSubgroups 2 p, ((hyperplaneFixedCount H : ℚ) - 1) ∧
      (torusTransOrbitCount 2 p 1 : ℚ) =
        (1 / (p : ℚ)) * (2 * (Nat.lucas p : ℚ) - ((p : ℚ) - 1) +
          ∑ r ∈ fourStepUnits p, (fourStepCirculantIndepCount p r : ℚ)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨h1, h2⟩ := torusTransOrbitCount_two_mul_prime hp hodd
  have h1q : (p : ℚ) * torusTransOrbitCount 2 p 1 =
      ∑ H ∈ indexPSubgroups 2 p, ((hyperplaneFixedCount H : ℚ) - 1) := by
    have hq := congr_arg (Nat.cast (R := ℚ)) h1
    rwa [Nat.cast_mul, Nat.cast_sum, Finset.sum_congr rfl fun H _ ↦
      by rw [Nat.cast_sub (one_le_hyperplaneFixedCount H), Nat.cast_one]] at hq
  have h2q : (p : ℚ) * torusTransOrbitCount 2 p 1 =
      2 * (Nat.lucas p : ℚ) - ((p : ℚ) - 1) +
        ∑ r ∈ fourStepUnits p, (fourStepCirculantIndepCount p r : ℚ) := by exact_mod_cast h2
  exact ⟨by rw [← h1q]; field_simp, by rw [← h2q]; field_simp⟩
/-- At `d = 2, p = 3`, the number of size-`3` translation orbits on `Ind(T_2(3))` is `2`. -/
theorem torusTransOrbitCount_two_three_one : torusTransOrbitCount 2 3 1 = 2 := by
  simpa using torusTransOrbitCount_three_one (by decide : 1 ≤ 2)
/-- Real-carrier witness at the odd prime `p = 3` (`d = 2`) showing that the unscaled four-step
circulant expression equals `6`, whereas `orb_1 = 2`. -/
theorem not_unscaled_mobius_formula_at_three :
    (torusTransOrbitCount 2 3 1 : ℤ) ≠
      2 * (Nat.lucas 3 : ℤ) - ((3 : ℤ) - 1) +
        ∑ r ∈ fourStepUnits 3, (fourStepCirculantIndepCount 3 r : ℤ) := by
  have hempty : fourStepUnits 3 = ∅ := by rw [fourStepUnits_eq_filter]; decide
  have hl3 : Nat.lucas 3 = 4 := by rw [Nat.lucas_succ_eq_fib_add_fib_add_two]; decide
  rw [torusTransOrbitCount_two_three_one, hempty, Finset.sum_empty, hl3]; decide
/-- Sign symmetry `i(Cay(ℤ/pℤ, {±1, ±(-r)})) = i(Cay(ℤ/pℤ, {±1, ±r}))`. -/
theorem fourStepCirculantIndepCount_neg (p : ℕ) (r : (ZMod p)ˣ) :
    fourStepCirculantIndepCount p (-r) = fourStepCirculantIndepCount p r := by
  rw [fourStepCirculantIndepCount_apply, fourStepCirculantIndepCount_apply,
    Units.val_neg, neg_neg]
  congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
/-- Inversion symmetry `i(Cay(ℤ/pℤ, {±1, ±r⁻¹})) = i(Cay(ℤ/pℤ, {±1, ±r}))`. -/
theorem fourStepCirculantIndepCount_inv (p : ℕ) (r : (ZMod p)ˣ) :
    fourStepCirculantIndepCount p r⁻¹ = fourStepCirculantIndepCount p r := by
  rw [fourStepCirculantIndepCount_apply, fourStepCirculantIndepCount_apply,
    ← circulantIndepCount_image_mul_unit p r⁻¹ {(1 : ZMod p), -1, (r : ZMod p), -(r : ZMod p)}]
  congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨(r : ZMod p), Or.inr (Or.inr (Or.inl rfl)), Units.inv_mul r⟩
    · exact ⟨-(r : ZMod p), Or.inr (Or.inr (Or.inr rfl)), by rw [mul_neg, Units.inv_mul]⟩
    · exact ⟨1, Or.inl rfl, mul_one _⟩
    · exact ⟨-1, Or.inr (Or.inl rfl), by ring⟩
  · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl (mul_one _)))
    · exact Or.inr (Or.inr (Or.inr (by ring)))
    · exact Or.inl (Units.inv_mul r)
    · rw [mul_neg, Units.inv_mul]; exact Or.inr (Or.inl rfl)
/-- Under the Klein-four symmetry `r ↦ ±r^{±1}`, `fourStepCirculantIndepCount p` takes at most
`⌈(p - 3) / 4⌉` distinct values on `fourStepUnits p` for every odd prime `p`. -/
theorem card_image_fourStepCirculantIndepCount_le {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ((fourStepUnits p).image (fourStepCirculantIndepCount p)).card ≤
      ⌈((p : ℚ) - 3) / 4⌉₊ := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩; have : Fact p.Prime := ⟨hp⟩
  let S := fourStepUnits p; let f := fourStepCirculantIndepCount p; let I := S.image f
  change I.card ≤ _
  rcases Nat.eq_zero_or_pos I.card with hI0 | hI_pos
  · rw [hI0]; exact Nat.zero_le _
  · have hsum_fib : ∑ v ∈ I, {r ∈ S | f r = v}.card = p - 3 :=
      (Finset.card_eq_sum_card_fiberwise fun _ hr ↦ Finset.mem_image_of_mem f hr).symm.trans
        (card_fourStepUnits hp hodd)
    have hklein_sub : ∀ r ∈ S, ({r, -r, r⁻¹, -r⁻¹} : Finset (ZMod p)ˣ) ⊆ {x ∈ S | f x = f r} := by
      intro r hr x hx; have ⟨hr1, hr2⟩ := mem_fourStepUnits_iff.mp hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx; refine Finset.mem_filter.mpr ?_
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨hr, rfl⟩
      · exact ⟨mem_fourStepUnits_iff.mpr ⟨fun h ↦ hr2 (neg_eq_iff_eq_neg.mp h),
          fun h ↦ hr1 (neg_inj.mp h)⟩, fourStepCirculantIndepCount_neg p r⟩
      · exact ⟨mem_fourStepUnits_iff.mpr ⟨fun h ↦ hr1 (inv_eq_one.mp h),
          fun h ↦ hr2 (by rw [← inv_inv r, h, inv_neg, inv_one])⟩,
            fourStepCirculantIndepCount_inv p r⟩
      · exact ⟨mem_fourStepUnits_iff.mpr ⟨fun h ↦ hr2 (by
          rw [← inv_inv r, neg_eq_iff_eq_neg.mp h, inv_neg, inv_one]),
          fun h ↦ hr1 (inv_eq_one.mp (neg_inj.mp h))⟩,
            (fourStepCirculantIndepCount_neg p r⁻¹).trans (fourStepCirculantIndepCount_inv p r)⟩
    have hcard4 : ∀ r ∈ S, r ^ 2 ≠ -1 → 4 ≤ {x ∈ S | f x = f r}.card := fun r hr hr2 ↦ by
      have ⟨hr1, hr_neg1⟩ := mem_fourStepUnits_iff.mp hr
      have h_ne_inv : r ≠ r⁻¹ := fun h ↦ by
        have h1 : r * r = 1 := by nth_rw 2 [h]; exact mul_inv_cancel r
        rcases sq_eq_one_iff.mp (by simpa [sq] using congr_arg Units.val h1) with h0 | h0 <;>
          [exact hr1 (Units.ext h0); exact hr_neg1 (Units.ext h0)]
      have h_ne_neginv : r ≠ -r⁻¹ := fun h ↦ hr2 <| by
        rw [sq]; nth_rw 1 [h]; rw [neg_mul, inv_mul_cancel]
      have h1 : r ∉ ({-r, r⁻¹, -r⁻¹} : Finset (ZMod p)ˣ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨unit_ne_neg_self_of_odd_prime hp hodd r, h_ne_inv, h_ne_neginv⟩
      have h2 : -r ∉ ({r⁻¹, -r⁻¹} : Finset (ZMod p)ˣ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ h_ne_neginv (neg_eq_iff_eq_neg.mp h), fun h ↦ h_ne_inv (neg_inj.mp h)⟩
      have h3 : r⁻¹ ∉ ({-r⁻¹} : Finset (ZMod p)ˣ) :=
        Finset.notMem_singleton.mpr (unit_ne_neg_self_of_odd_prime hp hodd r⁻¹)
      have hc := Finset.card_le_card (hklein_sub r hr)
      rwa [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_insert_of_notMem h3, Finset.card_singleton] at hc
    have hlt_p3 : 4 * (I.card - 1) < p - 3 := by
      by_cases hex : ∃ r₀ ∈ S, r₀ ^ 2 = -1
      · obtain ⟨r₀, hr₀, hsq₀⟩ := hex
        have hv₀ : f r₀ ∈ I := Finset.mem_image_of_mem f hr₀
        have hc2 : 2 ≤ {x ∈ S | f x = f r₀}.card := by
          have hc := Finset.card_le_card (show ({r₀, -r₀} : Finset (ZMod p)ˣ) ⊆
            {x ∈ S | f x = f r₀} from fun _ hx ↦ hklein_sub r₀ hr₀ (by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto))
          rwa [Finset.card_pair (unit_ne_neg_self_of_odd_prime hp hodd r₀)] at hc
        have hc_rest : ∀ v ∈ I.erase (f r₀), 4 ≤ {x ∈ S | f x = v}.card := fun v hv ↦ by
          rcases Finset.mem_erase.mp hv with ⟨hv_ne, hvI⟩
          rcases Finset.mem_image.mp hvI with ⟨r, hr, rfl⟩
          refine hcard4 r hr fun hsq ↦ hv_ne ?_
          have hsq_eq : (r : ZMod p) ^ 2 = (r₀ : ZMod p) ^ 2 :=
            (by simpa using congr_arg Units.val hsq : (r : ZMod p) ^ 2 = -1).trans
              (by simpa using congr_arg Units.val hsq₀ : (r₀ : ZMod p) ^ 2 = -1).symm
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h | h
          · rw [show r = r₀ from Units.ext h]
          · rw [show r = -r₀ from Units.ext (by simpa using h)]
            exact fourStepCirculantIndepCount_neg p r₀
        have hsum_er := Finset.add_sum_erase I (fun v ↦ {r ∈ S | f r = v}.card) hv₀
        have hle_er : (I.erase (f r₀)).card * 4 ≤
            ∑ v ∈ I.erase (f r₀), {r ∈ S | f r = v}.card := by
          simpa [smul_eq_mul] using Finset.card_nsmul_le_sum (I.erase (f r₀)) _ 4 hc_rest
        rw [Finset.card_erase_of_mem hv₀] at hle_er; omega
      · have hall4 : ∀ v ∈ I, 4 ≤ {x ∈ S | f x = v}.card := fun v hv ↦ by
          rcases Finset.mem_image.mp hv with ⟨r, hr, rfl⟩
          exact hcard4 r hr fun hsq ↦ hex ⟨r, hr, hsq⟩
        have hle : I.card * 4 ≤ ∑ v ∈ I, {r ∈ S | f r = v}.card := by
          simpa [smul_eq_mul] using Finset.card_nsmul_le_sum I _ 4 hall4
        omega
    have hp3 : 3 ≤ p := by obtain ⟨k, rfl⟩ := hodd; have := hp.two_le; omega
    have hlt_ceil : I.card - 1 < ⌈((p : ℚ) - 3) / 4⌉₊ := by
      rw [Nat.lt_ceil]
      have hq : 4 * ((I.card - 1 : ℕ) : ℚ) < ((p - 3 : ℕ) : ℚ) := by exact_mod_cast hlt_p3
      rw [Nat.cast_sub hp3, Nat.cast_ofNat] at hq; linarith
    omega
/-- Quotient form `orb_1 = 2 * ((L_p - 1) / p) + ∑_{r ∈ 𝔽_pˣ \ {±1}} ((i(Cay(...)) - 1) / p)`
for every odd prime `p` (`d = 2`). -/
theorem torusTransOrbitCount_two_eq_two_mul_lucas_quot_add_sum {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) :
    (torusTransOrbitCount 2 p 1 : ℤ) =
      2 * (((Nat.lucas p : ℤ) - 1) / (p : ℤ)) +
        ∑ r ∈ fourStepUnits p, (((fourStepCirculantIndepCount p r : ℤ) - 1) / (p : ℤ)) := by
  have : NeZero p := ⟨hp.ne_zero⟩; have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hlucas_dvd : (p : ℤ) ∣ ((Nat.lucas p : ℤ) - 1) := by
    rw [← indepCountTorus_one_eq_lucas hp.two_le]
    exact Int.modEq_iff_dvd.mp (indepCountTorus_prime_intCast_modEq_one (le_refl 1) hp).symm
  have hlucas_eq : (Nat.lucas p : ℤ) = 1 + (p : ℤ) * (((Nat.lucas p : ℤ) - 1) / (p : ℤ)) := by
    have hm := Int.mul_ediv_cancel' hlucas_dvd; linarith
  have hfour_eq : ∀ r ∈ fourStepUnits p,
      (fourStepCirculantIndepCount p r : ℤ) =
        1 + (p : ℤ) * (((fourStepCirculantIndepCount p r : ℤ) - 1) / (p : ℤ)) := fun r _ ↦ by
    have : Fact p.Prime := ⟨hp⟩
    have h0_not : (0 : ZMod p) ∉ ({(1 : ZMod p), -1, (r : ZMod p), -(r : ZMod p)} : Set _) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨zero_ne_one, (neg_ne_zero.mpr one_ne_zero).symm, r.ne_zero.symm,
        (neg_ne_zero.mpr r.ne_zero).symm⟩
    have hdvd_nat := dvd_circulantIndepCount_sub_one hp ⟨1, Set.mem_insert _ _⟩ h0_not
    have h1_le := one_le_fourStepCirculantIndepCount r
    have hdvd : (p : ℤ) ∣ ((fourStepCirculantIndepCount p r : ℤ) - 1) := by
      rw [show ((fourStepCirculantIndepCount p r : ℤ) - 1) =
        ((fourStepCirculantIndepCount p r - 1 : ℕ) : ℤ) by omega]
      exact Int.ofNat_dvd.mpr hdvd_nat
    have hm := Int.mul_ediv_cancel' hdvd; linarith
  have hm := (torusTransOrbitCount_two_mul_prime hp hodd).2
  rw [hlucas_eq, Finset.sum_congr rfl hfour_eq, Finset.sum_add_distrib, Finset.sum_const,
    card_fourStepUnits hp hodd, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hm
  have hp3 : 3 ≤ p := by obtain ⟨k, rfl⟩ := hodd; have := hp.two_le; omega
  rw [Nat.cast_sub hp3] at hm; exact mul_left_cancel₀ hp0 (by push_cast at hm; linarith)
/-- Two-dimensional modular valuation criterion for odd prime `p`:
`ν_p(a_2(p) - 1) = 1 ↔ ¬ (p ∣ 2 ℓ + ∑_{r ≠ ±1} j_r)`. -/
theorem padicValInt_indepCountTorus_two_prime_sub_one_eq_one_iff {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) :
    padicValInt p ((indepCountTorus 2 p : ℤ) - 1) = 1 ↔
      ¬ ((p : ℤ) ∣ 2 * (((Nat.lucas p : ℤ) - 1) / (p : ℤ)) +
        ∑ r ∈ fourStepUnits p, (((fourStepCirculantIndepCount p r : ℤ) - 1) / (p : ℤ))) := by
  rw [padicValInt_indepCountTorus_prime_sub_one_eq_one_iff (by decide : 1 ≤ 2) hp,
    ← Int.ofNat_dvd, torusTransOrbitCount_two_eq_two_mul_lucas_quot_add_sum hp hodd]

end Papers.arxiv_2608_28332
